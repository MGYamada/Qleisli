# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
module WalkC4Reference

include(joinpath(@__DIR__, "..", "src", "ExactFiniteQuantum.jl"))
using .ExactFiniteQuantum: RInfScalar, INV_SQRT2

"""Exact positive square roots of the probabilities in the lazy C₄ profile."""
function transition_amplitude(probability::Rational)
    probability == 0 && return zero(RInfScalar)
    probability == 1//4 && return RInfScalar(1//2)
    probability == 1//2 && return INV_SQRT2
    throw(ArgumentError("unsupported exact transition probability: $probability"))
end

function transition_probability(source, next)
    distance = mod(next - source, 4)
    return (1//2, 1//4, 0//1, 1//4)[distance+1]
end

function walk_c4()
    # Label |x,y⟩ by x + 4*y. A acts on the first register and prepares y.
    transition = [
        x == label % 4 ? transition_amplitude(transition_probability(x, label ÷ 4)) :
        zero(RInfScalar)
        for label in 0:15, x in 0:3
    ]
    identity = [RInfScalar(row == column) for row in 0:15, column in 0:15]
    swap = [RInfScalar(row == (column ÷ 4) + 4*(column % 4))
            for row in 0:15, column in 0:15]
    projector = transition * permutedims(conj.(transition))
    reflect_a = map(entry -> RInfScalar(2) * entry, projector) - identity
    reflect_b = swap * reflect_a * swap
    walk = swap * reflect_a
    szegedy = reflect_b * reflect_a
    return (transition=transition, swap=swap, reflect_a=reflect_a,
            reflect_b=reflect_b, walk=walk, szegedy=szegedy)
end

function main()
    result = walk_c4()
    vertex_identity = [RInfScalar(row == column) for row in 0:3, column in 0:3]
    pair_identity = [RInfScalar(row == column) for row in 0:15, column in 0:15]
    @assert permutedims(conj.(result.transition)) * result.transition == vertex_identity
    @assert permutedims(conj.(result.walk)) * result.walk == pair_identity
    @assert result.szegedy == result.walk * result.walk
    println("Lazy C₄: exact transition isometry and unitary Szegedy walk on 16 pair labels.")
end

end # module

if abspath(PROGRAM_FILE) == @__FILE__
    WalkC4Reference.main()
end
