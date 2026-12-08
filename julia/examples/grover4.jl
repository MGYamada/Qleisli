# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
module Grover4Reference

include(joinpath(@__DIR__, "..", "src", "ExactFiniteQuantum.jl"))
using .ExactFiniteQuantum

const MARKED_11 = (false, false, false, true)

"""Apply the phase oracle followed by 2|s⟩⟨s|−I on the low two work bits."""
function grover_step(state::ExactState, marked::NTuple{4,Bool};
                     control::Union{Nothing,Int}=nothing)
    state.nqubits >= 2 || throw(ArgumentError("expected two Grover work bits"))
    isnothing(control) || 2 <= control < state.nqubits ||
        throw(ArgumentError("control must be outside the Grover work register"))
    gate_control = isnothing(control) ? 0 : 1 << control
    dimension = length(state.amplitudes)
    6dimension <= state.limits.max_work ||
        throw(ReferenceCapacityError("Grover oracle and reflection work"))
    amplitudes = copy(state.amplitudes)
    half = RInfScalar(1//2)
    # Four consecutive labels share their spectator and control values.
    for base in 0:4:dimension-4
        base & gate_control == gate_control || continue
        signed = ntuple(i -> marked[i] ? -amplitudes[base+i] : amplitudes[base+i], 4)
        twice_mean = half * sum(signed)
        for i in 1:4
            amplitudes[base+i] = twice_mean - signed[i]
        end
    end
    return ExactState(state.nqubits, amplitudes; limits=state.limits)
end

function verify_candidate(candidate::Integer)
    0 <= candidate <= 3 || throw(ArgumentError("expected a two-bit candidate in 0:3"))
    return MARKED_11[candidate+1]
end

function grover4(; limits::ReferenceLimits=ReferenceLimits())
    state = hadamard(hadamard(basis_state(2; limits), 0), 1)
    state = grover_step(state, MARKED_11)
    return (state=state, probabilities=born_probabilities(state))
end

function main()
    result = grover4()
    candidate = only(findall(isone, result.probabilities)) - 1
    @assert verify_candidate(candidate)
    println("One Grover iteration returns the verified label 11 with exact probability 1.")
end

end # module

if abspath(PROGRAM_FILE) == @__FILE__
    Grover4Reference.main()
end
