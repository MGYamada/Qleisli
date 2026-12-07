// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
//! Own a single C-allocated GMP integer without exposing its ABI to callers.

use std::ffi::{CString, c_char, c_int, c_void};
use std::ptr::NonNull;

unsafe extern "C" {
    fn ql_pilot_free(integer: *mut c_void);
    fn ql_pilot_decimal(digits: *const c_char) -> *mut c_void;
    fn ql_pilot_negate(integer: *const c_void) -> *mut c_void;
    fn ql_pilot_linked_version() -> c_int;
    fn ql_pilot_bit_length(integer: *const c_void) -> usize;
    fn ql_pilot_export_word(integer: *const c_void, word: *mut u64) -> c_int;
    fn ql_pilot_decimal_capacity(integer: *const c_void) -> usize;
    fn ql_pilot_write_decimal(integer: *const c_void, out: *mut c_char);
    fn ql_pilot_cancel_twos(integer: *mut c_void, exponent: u32) -> u32;
    fn ql_pilot_reduce_half_turn(integer: *mut c_void, half_turn_bit: u32) -> c_int;
}

pub(super) struct Integer(NonNull<c_void>);

impl Integer {
    pub(super) fn from_decimal(digits: &str) -> Option<Self> {
        let c_digits = CString::new(digits).ok()?;
        // The version probe has no pointer arguments. The decimal call borrows
        // the live NUL-terminated input and returns a distinct owned integer.
        assert_eq!(
            unsafe { ql_pilot_linked_version() },
            1,
            "linked GMP is not 6.3.0"
        );
        let raw = unsafe { ql_pilot_decimal(c_digits.as_ptr()) };
        NonNull::new(raw).map(Self)
    }

    pub(super) fn negated(&self) -> Self {
        // The C function borrows this live integer and allocates a fresh one.
        let raw = unsafe { ql_pilot_negate(self.0.as_ptr()) };
        Self(NonNull::new(raw).expect("non-null GMP allocation"))
    }

    pub(super) fn bit_length(&self) -> usize {
        // The C function reads this live integer and never retains the pointer.
        unsafe { ql_pilot_bit_length(self.0.as_ptr()) }
    }

    pub(super) fn word(&self) -> Option<u64> {
        let mut word = 0;
        // The C function borrows this integer and writes at most one u64.
        let exported = unsafe { ql_pilot_export_word(self.0.as_ptr(), &mut word) };
        (exported == 1).then_some(word)
    }

    pub(super) fn decimal(&self, limit: usize) -> Option<Vec<u8>> {
        // GMP's base-10 size is exact or one too high. The C bound includes
        // the sign and terminator. Neither call retains the live pointers.
        let capacity = unsafe { ql_pilot_decimal_capacity(self.0.as_ptr()) };
        if capacity > limit + 2 {
            return None;
        }
        let mut buffer = vec![0; capacity];
        // The buffer is writable for the bound returned for this same integer.
        unsafe { ql_pilot_write_decimal(self.0.as_ptr(), buffer.as_mut_ptr().cast()) };
        let length = buffer.iter().position(|&byte| byte == 0)?;
        buffer.truncate(length);
        (length <= limit).then_some(buffer)
    }

    pub(super) fn cancel_twos(&mut self, exponent: u32) -> u32 {
        // The exclusive borrow permits the C function to update the integer.
        unsafe { ql_pilot_cancel_twos(self.0.as_ptr(), exponent) }
    }

    pub(super) fn reduce_half_turn(&mut self, bit: u32) -> bool {
        // The exclusive borrow permits the C function to update the integer.
        unsafe { ql_pilot_reduce_half_turn(self.0.as_ptr(), bit) != 0 }
    }
}

impl Drop for Integer {
    fn drop(&mut self) {
        // This owner calls the matching C destructor exactly once.
        unsafe { ql_pilot_free(self.0.as_ptr()) };
    }
}
