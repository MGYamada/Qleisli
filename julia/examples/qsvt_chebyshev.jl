# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
module QsvtChebyshevReference

include(joinpath(@__DIR__, "..", "src", "ExactFiniteQuantum.jl"))
using .ExactFiniteQuantum: RInfScalar, INV_SQRT2, rinf_phase

function diagonal_phase(numerator::Integer)
    zero_scalar, one_scalar = zero(RInfScalar), one(RInfScalar)
    return [one_scalar zero_scalar; zero_scalar rinf_phase(numerator, 2)]
end

"""Form D₀ W D₁ W D₂ W D₃ with Dⱼ = diag(1, i^phases[j])."""
function qsvt_chebyshev(phases::NTuple{4,Integer}=(0, 0, 0, 0))
    x = INV_SQRT2
    hadamard = [x x; x -x]
    s = diagonal_phase(1)
    signal = s * hadamard * s
    transform = diagonal_phase(phases[1])
    for numerator in phases[2:end]
        transform = transform * signal * diagonal_phase(numerator)
    end
    return (signal=signal, transform=transform, coefficient=transform[1,1])
end

function main()
    x = INV_SQRT2
    baseline = qsvt_chebyshev()
    @assert baseline.coefficient == RInfScalar(4)*x*x*x - RInfScalar(3)*x == -x
    witness = qsvt_chebyshev((0, 1, 0, 0))
    @assert witness.coefficient == -rinf_phase(1, 2)*x
    println("Degree-three signal transform: T₃(1/√2) = −1/√2.")
    println("Quarter-turn witness (0, 1, 0, 0) gives matrix entry −i/√2.")
end

end # module

if abspath(PROGRAM_FILE) == @__FILE__
    QsvtChebyshevReference.main()
end
