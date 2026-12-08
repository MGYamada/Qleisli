# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
using Test

include(joinpath(@__DIR__, "..", "examples", "qpe3.jl"))
include(joinpath(@__DIR__, "..", "examples", "amplitude4.jl"))
include(joinpath(@__DIR__, "..", "examples", "walk_c4.jl"))
include(joinpath(@__DIR__, "..", "examples", "qsvt_chebyshev.jl"))

using .Amplitude4Reference.Grover4Reference: grover4, grover_step, verify_candidate, MARKED_11
using .Amplitude4Reference: amplitude4, decode_amplitude4
using .Qpe3Reference: qpe3
using .QsvtChebyshevReference: qsvt_chebyshev
using .WalkC4Reference: walk_c4, transition_amplitude

exact_adjoint(matrix) = permutedims(conj.(matrix))

@testset "QPE controlled powers and inverse Fourier order" begin
    quantum = Qpe3Reference.ExactFiniteQuantum
    S = quantum.RInfScalar
    # The full joint output has only |numerator⟩|1⟩ with coefficient +1.
    for numerator in 0:7
        result = qpe3(numerator)
        @test result.state.amplitudes == [S(label == 2numerator + 1) for label in 0:15]
        @test result.probabilities == [S(y == numerator) for y in 0:7]
        @test sum(result.probabilities) == S(1)
    end
    @test qpe3().probabilities == [S(y == 1) for y in 0:7]
    @test_throws ArgumentError qpe3(8)
    @test_throws quantum.ReferenceCapacityError qpe3(1; limits=quantum.ReferenceLimits(max_basis=8))
end

@testset "Grover oracle, phase-fixed reflection and checked candidate" begin
    quantum = Amplitude4Reference.ExactFiniteQuantum
    S = quantum.RInfScalar
    result = grover4()
    @test result.state.amplitudes == S.([0, 0, 0, 1])
    @test result.probabilities == S.([0, 0, 0, 1])
    @test [verify_candidate(candidate) for candidate in 0:3] == [false, false, false, true]
    @test_throws ArgumentError verify_candidate(4)

    identity = [S(row == column) for row in 0:3, column in 0:3]
    expected = [S((1//2 - (row == column)) * (column == 3 ? -1 : 1))
                for row in 0:3, column in 0:3]
    actual = hcat((grover_step(quantum.basis_state(2, label), MARKED_11).amplitudes
                   for label in 0:3)...)
    @test actual == expected
    @test exact_adjoint(actual) * actual == identity
    small = quantum.basis_state(2; limits=quantum.ReferenceLimits(max_work=8))
    @test_throws quantum.ReferenceCapacityError grover_step(small, MARKED_11)
end

@testset "Amplitude estimation: exact law and endpoint decoding" begin
    quantum = Amplitude4Reference.ExactFiniteQuantum
    S = quantum.RInfScalar
    cases = (
        ((false, false, false, false), [1, 0, 0, 0]),
        (MARKED_11, [3//16, 3//8, 1//16, 3//8]),
        ((false, false, true, true), [0, 1//2, 0, 1//2]),
        ((true, true, true, true), [0, 0, 1, 0]),
    )
    for (marked, expected) in cases
        result = amplitude4(marked)
        @test result.probabilities == S.(expected)
        @test sum(result.probabilities) == S(1)
        # Independent overlap formula. Cₖ = cos(2kθ), cos(2θ) = 1−2a.
        cosine = 1 - 2 * (count(identity, marked)//4)
        overlaps = [1, cosine, 2cosine^2 - 1, 4cosine^3 - 3cosine]
        dft_law = [
            S(1//16) * sum(S(overlaps[abs(k-l)+1]) * quantum.rinf_phase((l-k)*y, 2)
                           for k in 0:3, l in 0:3)
            for y in 0:3
        ]
        @test dft_law == result.probabilities
    end
    @test [decode_amplitude4(y) for y in 0:3] == [0, 1//2, 1, 1//2]
    @test_throws ArgumentError decode_amplitude4(-1)
    @test_throws ArgumentError decode_amplitude4(4)
end

@testset "Exact transition isometry and Szegedy walk on lazy C₄" begin
    S = WalkC4Reference.RInfScalar
    inverse_sqrt_two = WalkC4Reference.INV_SQRT2
    result = walk_c4()
    vertex_identity = [S(row == column) for row in 0:3, column in 0:3]
    pair_identity = [S(row == column) for row in 0:15, column in 0:15]
    for source in 0:3, x in 0:3, y in 0:3
        entry = result.transition[x+4y+1,source+1]
        expected = x != source ? 0 : y == source ? 1//2 :
            isodd(y-source) ? 1//4 : 0
        @test conj(entry)*entry == S(expected)
        @test entry == (expected == 1//2 ? inverse_sqrt_two : S(2expected))
    end
    @test exact_adjoint(result.transition) * result.transition == vertex_identity
    @test result.swap * result.swap == pair_identity
    @test result.reflect_a * result.transition == result.transition
    swapped_transition = result.swap * result.transition
    @test result.reflect_b * swapped_transition == swapped_transition
    for operator in (result.reflect_a, result.reflect_b, result.walk, result.szegedy)
        @test exact_adjoint(operator) * operator == pair_identity
    end
    @test result.walk[:,1] == [x in (1, 3) ? inverse_sqrt_two : S(0) for x in 0:15]
    @test result.szegedy == result.walk * result.walk
    @test_throws ArgumentError transition_amplitude(1//3)
end

@testset "Exact Chebyshev signal and nonzero phase table" begin
    S = QsvtChebyshevReference.RInfScalar
    x = QsvtChebyshevReference.INV_SQRT2
    i = QsvtChebyshevReference.rinf_phase(1, 2)
    identity = S.([1 0; 0 1])
    baseline = qsvt_chebyshev()
    phased = qsvt_chebyshev((0, 1, 0, 0))
    @test baseline.signal == [x i*x; i*x x]
    @test baseline.transform == [-x i*x; i*x -x]
    @test baseline.coefficient == S(4)*x*x*x - S(3)*x == -x
    @test phased.transform == [-i*x i*x; -x -x]
    @test phased.coefficient == -i*x
    for operator in (baseline.signal, baseline.transform, phased.transform)
        @test exact_adjoint(operator) * operator == identity
    end
end
