// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
//! Own a single C-allocated GMP integer without exposing its ABI to callers.
//!
//! This is the only module of the GMP crates that may use `unsafe`
//! (`scripts/check_gmp_boundary.py`). GMP aborts the process when an
//! allocation fails, so every entry point that allocates states the bound its
//! callers check first.

use std::cmp::Ordering;
use std::ffi::{CString, c_char, c_int};
use std::marker::{PhantomData, PhantomPinned};
use std::ptr::NonNull;
use std::sync::OnceLock;

/// The shim's integer object. Rust only holds pointers to it, never its layout.
#[repr(C)]
struct RawMpz {
    _data: [u8; 0],
    _marker: PhantomData<(*mut u8, PhantomPinned)>,
}

unsafe extern "C" {
    #[cfg(feature = "allocation-counts")]
    fn ql_gmp_reset_counts();
    #[cfg(feature = "allocation-counts")]
    fn ql_gmp_counts(owned: *mut usize, temporary: *mut usize);
    fn ql_gmp_free(integer: *mut RawMpz);
    fn ql_gmp_canonical_digits(digits: *const c_char, length: usize) -> *mut RawMpz;
    fn ql_gmp_negate(integer: *const RawMpz) -> *mut RawMpz;
    fn ql_gmp_word(word: u64) -> *mut RawMpz;
    fn ql_gmp_copy(integer: *const RawMpz) -> *mut RawMpz;
    fn ql_gmp_compare_shifted(left: *const RawMpz, shift: u32, right: *const RawMpz) -> c_int;
    fn ql_gmp_add_shifted(left: *const RawMpz, shift: u32, right: *const RawMpz) -> *mut RawMpz;
    fn ql_gmp_linked_version() -> c_int;
    fn ql_gmp_bit_length(integer: *const RawMpz) -> usize;
    fn ql_gmp_export_word(integer: *const RawMpz, word: *mut u64) -> c_int;
    fn ql_gmp_decimal_capacity(integer: *const RawMpz) -> usize;
    fn ql_gmp_write_decimal(integer: *const RawMpz, out: *mut c_char, capacity: usize) -> c_int;
    fn ql_gmp_cancel_twos(integer: *mut RawMpz, exponent: u32) -> u32;
    fn ql_gmp_reduce_half_turn(integer: *mut RawMpz, half_turn_bit: u32) -> c_int;
}

/// Reset the explicit GMP allocation counters for the current thread.
#[cfg(feature = "allocation-counts")]
pub fn reset_counts() {
    // SAFETY: the C counters are local to the calling thread and the call takes no arguments.
    unsafe { ql_gmp_reset_counts() };
}

/// Count owned GMP integers and comparison temporaries on the current thread.
#[cfg(feature = "allocation-counts")]
pub fn counts() -> (usize, usize) {
    let (mut owned, mut temporary) = (0, 0);
    // SAFETY: the C function writes one size_t to each of these two distinct, live slots.
    unsafe { ql_gmp_counts(&mut owned, &mut temporary) };
    (owned, temporary)
}

/// A canonical signed decimal: `0`, or digits without a leading zero after an optional `-`.
///
/// This is the only input GMP parses here. `mpz_set_str` alone would also
/// accept whitespace, `+` and leading zeros; the shim checks the same rule again.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CanonicalDigits<'a>(&'a str);

impl<'a> CanonicalDigits<'a> {
    pub fn new(digits: &'a str) -> Option<Self> {
        let canonical = match digits.strip_prefix('-') {
            Some(magnitude) => nonzero_digits(magnitude),
            None => digits == "0" || nonzero_digits(digits),
        };
        canonical.then_some(Self(digits))
    }

    pub fn as_str(&self) -> &'a str {
        self.0
    }
}

fn nonzero_digits(digits: &str) -> bool {
    digits
        .as_bytes()
        .first()
        .is_some_and(|digit| (b'1'..=b'9').contains(digit))
        && digits.bytes().all(|digit| digit.is_ascii_digit())
}

fn require_version() {
    static LINKED: OnceLock<bool> = OnceLock::new();
    // SAFETY: the version probe takes no arguments and only reads GMP's version string.
    let linked = *LINKED.get_or_init(|| unsafe { ql_gmp_linked_version() } == 1);
    assert!(linked, "linked GMP is not 6.3.0");
}

/// A uniquely owned GMP integer. Safe callers borrow values through this type.
///
/// It is neither `Send` nor `Sync`: the pointer keeps it on its creating thread.
pub struct Integer(NonNull<RawMpz>);

impl Integer {
    fn owned(raw: *mut RawMpz) -> Self {
        Self(NonNull::new(raw).expect("non-null GMP allocation"))
    }

    /// Parse canonical decimal digits.
    ///
    /// Allocates about one bit per 0.3 digits: callers bound the digit count
    /// by the wire limit first.
    pub fn from_canonical_digits(digits: CanonicalDigits<'_>) -> Option<Self> {
        let text = digits.as_str();
        let c_digits = CString::new(text).ok()?;
        require_version();
        // SAFETY: the shim reads exactly `text.len()` bytes and the NUL after them from this
        // live string, and returns a distinct owned integer, or null if it refuses the input.
        let raw = unsafe { ql_gmp_canonical_digits(c_digits.as_ptr(), text.len()) };
        NonNull::new(raw).map(Self)
    }

    /// Allocates one integer of the operand's width.
    pub fn negated(&self) -> Self {
        // SAFETY: the shim borrows this live integer and returns a fresh owner.
        Self::owned(unsafe { ql_gmp_negate(self.0.as_ptr()) })
    }

    /// Allocates one integer of at most 64 bits.
    pub fn from_word(word: u64) -> Self {
        require_version();
        // SAFETY: the word is passed by value and the shim returns a fresh owner.
        Self::owned(unsafe { ql_gmp_word(word) })
    }

    /// Allocates a temporary of `shift` plus this operand's width when `shift > 0`:
    /// callers compare only operands with equal leading positions, so that width is
    /// at most the other operand's.
    pub fn compare_shifted(&self, shift: u32, other: &Self) -> Ordering {
        // SAFETY: both operands stay live and unmodified for the duration of the call.
        unsafe { ql_gmp_compare_shifted(self.0.as_ptr(), shift, other.0.as_ptr()) }.cmp(&0)
    }

    /// Allocates the shifted sum: callers charge its width to the work budget first.
    pub fn add_shifted(&self, shift: u32, other: &Self) -> Self {
        // SAFETY: the shim borrows both live operands and returns a distinct owned sum.
        Self::owned(unsafe { ql_gmp_add_shifted(self.0.as_ptr(), shift, other.0.as_ptr()) })
    }

    pub fn bit_length(&self) -> usize {
        // SAFETY: the shim reads this live integer and does not retain the pointer.
        unsafe { ql_gmp_bit_length(self.0.as_ptr()) }
    }

    pub fn word(&self) -> Option<u64> {
        let mut word = 0;
        // SAFETY: the shim borrows this integer and writes at most one u64 to the live slot.
        let exported = unsafe { ql_gmp_export_word(self.0.as_ptr(), &mut word) };
        (exported == 1).then_some(word)
    }

    /// Allocates at most `limit + 2` bytes, after checking GMP's size bound against `limit`.
    pub fn decimal(&self, limit: usize) -> Option<Vec<u8>> {
        // SAFETY: the shim reads this live integer and does not retain the pointer. GMP's
        // base-10 size is exact or one too high; the bound includes the sign and the NUL.
        let capacity = unsafe { ql_gmp_decimal_capacity(self.0.as_ptr()) };
        if capacity == 0 || capacity > limit.saturating_add(2) {
            return None;
        }
        let mut buffer = vec![0; capacity];
        // SAFETY: the buffer has exactly the writable length passed to the shim, which checks
        // it against the same bound before writing and retains neither pointer.
        let written = unsafe {
            ql_gmp_write_decimal(self.0.as_ptr(), buffer.as_mut_ptr().cast(), buffer.len())
        };
        if written != 1 {
            return None;
        }
        let length = buffer.iter().position(|&byte| byte == 0)?;
        buffer.truncate(length);
        (length <= limit).then_some(buffer)
    }

    pub fn cancel_twos(&mut self, exponent: u32) -> u32 {
        // SAFETY: the exclusive borrow lets the shim update this live integer in place.
        unsafe { ql_gmp_cancel_twos(self.0.as_ptr(), exponent) }
    }

    /// A negative value becomes its floor remainder of up to `bit` bits: callers
    /// check `bit` against the exponent limit first.
    pub fn reduce_half_turn(&mut self, bit: u32) -> bool {
        // SAFETY: the exclusive borrow lets the shim update this live integer in place.
        unsafe { ql_gmp_reduce_half_turn(self.0.as_ptr(), bit) != 0 }
    }
}

impl Clone for Integer {
    /// Allocates one integer of this operand's width.
    fn clone(&self) -> Self {
        // SAFETY: the shim copies this live integer into a distinct owner.
        Self::owned(unsafe { ql_gmp_copy(self.0.as_ptr()) })
    }
}

impl Drop for Integer {
    fn drop(&mut self) {
        // SAFETY: this unique owner calls the matching C destructor exactly once.
        unsafe { ql_gmp_free(self.0.as_ptr()) };
    }
}

#[cfg(test)]
mod tests {
    use super::{CanonicalDigits, Integer, ql_gmp_canonical_digits, ql_gmp_write_decimal};

    #[test]
    fn decimal_output_checks_the_caller_supplied_capacity() {
        let digits = CanonicalDigits::new("-123456").expect("canonical");
        let integer = Integer::from_canonical_digits(digits).expect("signed decimal");
        let mut destination = [b'x'; 32];
        // SAFETY: the backing allocation is larger than the capacity passed, so the regression
        // detects an unexpected write without putting the test itself out of bounds.
        let written =
            unsafe { ql_gmp_write_decimal(integer.0.as_ptr(), destination.as_mut_ptr().cast(), 3) };
        assert_eq!(written, 0);
        assert_eq!(destination, [b'x'; 32]);
        assert_eq!(integer.decimal(6), None);
        assert_eq!(
            integer.decimal(usize::MAX).as_deref(),
            Some(b"-123456".as_slice())
        );
    }

    #[test]
    fn only_canonical_decimals_are_accepted() {
        for accepted in ["0", "7", "-7", "10", "-1000000000000000000000000000000"] {
            assert!(CanonicalDigits::new(accepted).is_some(), "{accepted}");
        }
        for refused in [
            "", "-", "-0", "00", "07", "-07", "+7", " 7", "7 ", "7\n", "1_0", "0x1", "١",
        ] {
            assert!(CanonicalDigits::new(refused).is_none(), "{refused:?}");
        }
    }

    #[test]
    fn the_shim_refuses_what_gmp_alone_would_parse() {
        for refused in [" 7", "+7", "07", "-0", "7 ", "", "-", "1 2"] {
            let text = std::ffi::CString::new(refused).expect("no interior NUL");
            // SAFETY: the shim reads `refused.len()` bytes and the NUL after them; a refusal
            // returns null and allocates nothing.
            let raw = unsafe { ql_gmp_canonical_digits(text.as_ptr(), refused.len()) };
            assert!(raw.is_null(), "{refused:?}");
        }
        let text = std::ffi::CString::new("12").expect("no interior NUL");
        // SAFETY: as above; a length shorter than the string must be refused, not truncated.
        let raw = unsafe { ql_gmp_canonical_digits(text.as_ptr(), 1) };
        assert!(raw.is_null());
    }

    #[test]
    fn round_trips_wide_values() {
        let digits = "-340282366920938463463374607431768211457";
        let integer =
            Integer::from_canonical_digits(CanonicalDigits::new(digits).expect("canonical"))
                .expect("wide decimal");
        assert_eq!(
            integer.decimal(usize::MAX).as_deref(),
            Some(digits.as_bytes())
        );
        assert_eq!(integer.negated().word(), None);
        assert_eq!(Integer::from_word(u64::MAX).word(), Some(u64::MAX));
    }
}
