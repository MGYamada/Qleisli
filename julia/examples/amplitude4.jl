# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
module Amplitude4Reference

include("grover4.jl")
using .Grover4Reference: ExactFiniteQuantum, MARKED_11, grover_step
using .ExactFiniteQuantum

"""Run two-bit phase estimation of the Grover iterate for the given good set."""
function amplitude4(marked::NTuple{4,Bool}=MARKED_11;
                    limits::ReferenceLimits=ReferenceLimits())
    state = basis_state(4; limits)
    for bit in 0:3
        state = hadamard(state, bit)
    end
    for phase_bit in 0:1
        for _ in 1:(1 << phase_bit)
            state = grover_step(state, marked; control=phase_bit + 2)
        end
    end
    state = inverse_qft(state; offset=2, width=2)
    return (state=state, probabilities=born_probabilities(state; offset=2, width=2))
end

"""Decode sin²(π*y/4) exactly in ordinary integer outcome order."""
function decode_amplitude4(y::Integer)
    0 <= y <= 3 || throw(ArgumentError("expected a two-bit phase outcome in 0:3"))
    return (0//1, 1//2, 1//1, 1//2)[y+1]
end

function main()
    result = amplitude4()
    law = [3//16, 3//8, 1//16, 3//8]
    @assert result.probabilities == RInfScalar.(law)
    println("Two-bit amplitude estimation with one good label out of four")
    for y in 0:3
        println("y=", y, ", probability=", law[y+1],
                ", decoded estimate=", decode_amplitude4(y))
    end
end

end # module

if abspath(PROGRAM_FILE) == @__FILE__
    Amplitude4Reference.main()
end
