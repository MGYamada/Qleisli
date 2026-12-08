/* Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0. */
#include <gmp.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#if __GNU_MP_VERSION != 6 || __GNU_MP_VERSION_MINOR != 3 || __GNU_MP_VERSION_PATCHLEVEL != 0
#error "The Qleisli phase pilot requires GMP 6.3.0"
#endif

typedef struct {
    mpz_t value;
} ql_pilot_mpz;

#ifdef QL_GMP_ALLOCATION_COUNTS
static _Thread_local size_t owned_integers;
static _Thread_local size_t comparison_temporaries;

void ql_pilot_reset_counts(void) {
    owned_integers = 0;
    comparison_temporaries = 0;
}

void ql_pilot_counts(size_t *owned, size_t *temporary) {
    *owned = owned_integers;
    *temporary = comparison_temporaries;
}
#endif

static ql_pilot_mpz *new_integer(void) {
    ql_pilot_mpz *integer = malloc(sizeof(*integer));
    if (integer == NULL) {
        abort();
    }
    mpz_init(integer->value);
#ifdef QL_GMP_ALLOCATION_COUNTS
    ++owned_integers;
#endif
    return integer;
}

void ql_pilot_free(ql_pilot_mpz *integer) {
    mpz_clear(integer->value);
    free(integer);
}

ql_pilot_mpz *ql_pilot_decimal(const char *digits) {
    ql_pilot_mpz *integer = new_integer();
    if (mpz_set_str(integer->value, digits, 10) != 0) {
        ql_pilot_free(integer);
        return NULL;
    }
    return integer;
}

ql_pilot_mpz *ql_pilot_negate(const ql_pilot_mpz *integer) {
    ql_pilot_mpz *result = new_integer();
    mpz_neg(result->value, integer->value);
    return result;
}

ql_pilot_mpz *ql_pilot_word(uint64_t word) {
    ql_pilot_mpz *result = new_integer();
    mpz_import(result->value, 1, 1, sizeof(word), 0, 0, &word);
    return result;
}

ql_pilot_mpz *ql_pilot_copy(const ql_pilot_mpz *integer) {
    ql_pilot_mpz *result = new_integer();
    mpz_set(result->value, integer->value);
    return result;
}

int ql_pilot_compare_shifted(const ql_pilot_mpz *left, uint32_t shift, const ql_pilot_mpz *right) {
    if (shift == 0) {
        return mpz_cmp(left->value, right->value);
    }
    mpz_t aligned;
    mpz_init(aligned);
#ifdef QL_GMP_ALLOCATION_COUNTS
    ++comparison_temporaries;
#endif
    mpz_mul_2exp(aligned, left->value, shift);
    int order = mpz_cmp(aligned, right->value);
    mpz_clear(aligned);
    return order;
}

ql_pilot_mpz *ql_pilot_add_shifted(
    const ql_pilot_mpz *left, uint32_t shift, const ql_pilot_mpz *right
) {
    ql_pilot_mpz *result = new_integer();
    mpz_mul_2exp(result->value, left->value, shift);
    mpz_add(result->value, result->value, right->value);
    return result;
}

int ql_pilot_linked_version(void) {
    return strcmp(gmp_version, "6.3.0") == 0;
}

size_t ql_pilot_bit_length(const ql_pilot_mpz *integer) {
    return mpz_sgn(integer->value) == 0 ? 0 : mpz_sizeinbase(integer->value, 2);
}

int ql_pilot_export_word(const ql_pilot_mpz *integer, uint64_t *word) {
    if (mpz_sgn(integer->value) < 0 || ql_pilot_bit_length(integer) > 64) {
        return 0;
    }
    *word = 0;
    mpz_export(word, NULL, 1, sizeof(*word), 0, 0, integer->value);
    return 1;
}

size_t ql_pilot_decimal_capacity(const ql_pilot_mpz *integer) {
    size_t digits = mpz_sizeinbase(integer->value, 10);
    size_t overhead = (mpz_sgn(integer->value) < 0) + 1;
    return digits <= SIZE_MAX - overhead ? digits + overhead : 0;
}

int ql_pilot_write_decimal(const ql_pilot_mpz *integer, char *out, size_t capacity) {
    size_t required = ql_pilot_decimal_capacity(integer);
    if (required == 0 || capacity < required) {
        return 0;
    }
    mpz_get_str(out, 10, integer->value);
    return 1;
}

uint32_t ql_pilot_cancel_twos(ql_pilot_mpz *integer, uint32_t exponent) {
    if (mpz_sgn(integer->value) == 0) {
        return 0;
    }
    mp_bitcnt_t zeros = mpz_scan1(integer->value, 0);
    uint32_t cancelled = zeros < exponent ? (uint32_t)zeros : exponent;
    mpz_tdiv_q_2exp(integer->value, integer->value, cancelled);
    return exponent - cancelled;
}

int ql_pilot_reduce_half_turn(ql_pilot_mpz *integer, uint32_t half_turn_bit) {
    int negative = mpz_tstbit(integer->value, half_turn_bit);
    mpz_fdiv_r_2exp(integer->value, integer->value, half_turn_bit);
    return negative;
}
