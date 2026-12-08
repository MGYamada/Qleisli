# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
module Qpe3Reference

include(joinpath(@__DIR__, "..", "src", "ExactFiniteQuantum.jl"))
using .ExactFiniteQuantum

"""Estimate the phase of diag(1, ζ₈^numerator) on the work state |1⟩."""
function qpe3(numerator::Integer=1; limits::ReferenceLimits=ReferenceLimits())
    0 <= numerator <= 7 || throw(ArgumentError("expected an eighth-turn numerator in 0:7"))
    state = basis_state(4, 1; limits)
    for phase_bit in 0:2
        state = hadamard(state, phase_bit + 1)
    end
    for phase_bit in 0:2
        state = phase_gate(state, 0, numerator * (1 << phase_bit), 3;
                           control=phase_bit + 1)
    end
    state = inverse_qft(state; offset=1, width=3)
    return (state=state, probabilities=born_probabilities(state; offset=1, width=3))
end

function main()
    result = qpe3()
    @assert result.probabilities == [RInfScalar(y == 1) for y in 0:7]
    println("Three-bit QPE on |1⟩ finds y = 1 with exact probability 1.")
end

end # module

if abspath(PROGRAM_FILE) == @__FILE__
    Qpe3Reference.main()
end
