// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
//! Own a single C-allocated GMP integer without exposing its ABI to callers.

use std::cmp::Ordering;
use std::ffi::{CString, c_char, c_int, c_void};
use std::ptr::NonNull;

unsafe extern "C" {
    #[cfg(feature = "allocation-counts")]
    fn ql_pilot_reset_counts();
    #[cfg(feature = "allocation-counts")]
    fn ql_pilot_counts(owned: *mut usize, temporary: *mut usize);
    fn ql_pilot_free(integer: *mut c_void);
    fn ql_pilot_decimal(digits: *const c_char) -> *mut c_void;
    fn ql_pilot_negate(integer: *const c_void) -> *mut c_void;
    fn ql_pilot_word(word: u64) -> *mut c_void;
    fn ql_pilot_copy(integer: *const c_void) -> *mut c_void;
    fn ql_pilot_compare_shifted(left: *const c_void, shift: u32, right: *const c_void) -> c_int;
    fn ql_pilot_add_shifted(left: *const c_void, shift: u32, right: *const c_void) -> *mut c_void;
    fn ql_pilot_linked_version() -> c_int;
    fn ql_pilot_bit_length(integer: *const c_void) -> usize;
    fn ql_pilot_export_word(integer: *const c_void, word: *mut u64) -> c_int;
    fn ql_pilot_decimal_capacity(integer: *const c_void) -> usize;
    fn ql_pilot_write_decimal(integer: *const c_void, out: *mut c_char, capacity: usize) -> c_int;
    fn ql_pilot_cancel_twos(integer: *mut c_void, exponent: u32) -> u32;
    fn ql_pilot_reduce_half_turn(integer: *mut c_void, half_turn_bit: u32) -> c_int;
}

/// Reset the explicit GMP allocation counters for the current thread.
#[cfg(feature = "allocation-counts")]
pub fn reset_counts() {
    // The C counters are local to the calling thread and take no arguments.
    unsafe { ql_pilot_reset_counts() };
}

/// Count owned GMP integers and comparison temporaries on the current thread.
#[cfg(feature = "allocation-counts")]
pub fn counts() -> (usize, usize) {
    let (mut owned, mut temporary) = (0, 0);
    // The C function writes one size_t to each of these two distinct slots.
    unsafe { ql_pilot_counts(&mut owned, &mut temporary) };
    (owned, temporary)
}

/// A uniquely owned GMP integer. Safe callers borrow values through this type.
pub struct Integer(NonNull<c_void>);

impl Integer {
    fn require_version() {
        // The version probe has no pointer arguments.
        assert_eq!(
            unsafe { ql_pilot_linked_version() },
            1,
            "linked GMP is not 6.3.0"
        );
    }

    fn owned(raw: *mut c_void) -> Self {
        Self(NonNull::new(raw).expect("non-null GMP allocation"))
    }

    pub fn from_decimal(digits: &str) -> Option<Self> {
        let c_digits = CString::new(digits).ok()?;
        Self::require_version();
        // The decimal call borrows the live NUL-terminated input and returns
        // a distinct owned integer, or null if parsing rejected the input.
        let raw = unsafe { ql_pilot_decimal(c_digits.as_ptr()) };
        NonNull::new(raw).map(Self)
    }

    pub fn negated(&self) -> Self {
        // The C function borrows this live integer and allocates a fresh one.
        Self::owned(unsafe { ql_pilot_negate(self.0.as_ptr()) })
    }

    pub fn from_word(word: u64) -> Self {
        Self::require_version();
        // The input is passed by value and the C function returns a fresh owner.
        Self::owned(unsafe { ql_pilot_word(word) })
    }

    pub fn compare_shifted(&self, shift: u32, other: &Self) -> Ordering {
        // Both operands remain live and unmodified for the duration of the call.
        unsafe { ql_pilot_compare_shifted(self.0.as_ptr(), shift, other.0.as_ptr()) }.cmp(&0)
    }

    pub fn add_shifted(&self, shift: u32, other: &Self) -> Self {
        // The C function borrows both operands and returns a distinct owned sum.
        Self::owned(unsafe { ql_pilot_add_shifted(self.0.as_ptr(), shift, other.0.as_ptr()) })
    }

    pub fn bit_length(&self) -> usize {
        // The C function reads this live integer and never retains the pointer.
        unsafe { ql_pilot_bit_length(self.0.as_ptr()) }
    }

    pub fn word(&self) -> Option<u64> {
        let mut word = 0;
        // The C function borrows this integer and writes at most one u64.
        let exported = unsafe { ql_pilot_export_word(self.0.as_ptr(), &mut word) };
        (exported == 1).then_some(word)
    }

    pub fn decimal(&self, limit: usize) -> Option<Vec<u8>> {
        // GMP's base-10 size is exact or one too high. The C bound includes
        // the sign and terminator. Neither call retains the live pointers.
        let capacity = unsafe { ql_pilot_decimal_capacity(self.0.as_ptr()) };
        if capacity == 0 || capacity > limit.saturating_add(2) {
            return None;
        }
        let mut buffer = vec![0; capacity];
        // The allocation has exactly the writable length passed to the shim.
        let written = unsafe {
            ql_pilot_write_decimal(self.0.as_ptr(), buffer.as_mut_ptr().cast(), buffer.len())
        };
        if written != 1 {
            return None;
        }
        let length = buffer.iter().position(|&byte| byte == 0)?;
        buffer.truncate(length);
        (length <= limit).then_some(buffer)
    }

    pub fn cancel_twos(&mut self, exponent: u32) -> u32 {
        // The exclusive borrow permits the C function to update the integer.
        unsafe { ql_pilot_cancel_twos(self.0.as_ptr(), exponent) }
    }

    pub fn reduce_half_turn(&mut self, bit: u32) -> bool {
        // The exclusive borrow permits the C function to update the integer.
        unsafe { ql_pilot_reduce_half_turn(self.0.as_ptr(), bit) != 0 }
    }
}

impl Clone for Integer {
    fn clone(&self) -> Self {
        // The C function copies this live integer into a distinct owner.
        Self::owned(unsafe { ql_pilot_copy(self.0.as_ptr()) })
    }
}

impl Drop for Integer {
    fn drop(&mut self) {
        // This owner calls the matching C destructor exactly once.
        unsafe { ql_pilot_free(self.0.as_ptr()) };
    }
}

#[cfg(test)]
mod tests {
    use super::{Integer, ql_pilot_write_decimal};

    #[test]
    fn decimal_output_checks_the_caller_supplied_capacity() {
        let integer = Integer::from_decimal("-123456").expect("signed decimal");
        let mut destination = [b'x'; 32];
        // Use a larger backing allocation so the regression detects an
        // unexpected write without putting the test itself out of bounds.
        let written = unsafe {
            ql_pilot_write_decimal(integer.0.as_ptr(), destination.as_mut_ptr().cast(), 3)
        };
        assert_eq!(written, 0);
        assert_eq!(destination, [b'x'; 32]);
        assert_eq!(integer.decimal(6), None);
        assert_eq!(
            integer.decimal(usize::MAX).as_deref(),
            Some(b"-123456".as_slice())
        );
    }
}
