-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Defs
public import HubbardPlane.Pair.Defs
public import HubbardTexture.Pair.Kernel

/-! # Time reversal and the form of Section 5

`Γ` is given by an orthonormal basis `ψ_1, …, ψ_n` of its range, and enters through the Fourier transforms `ψ̂_j`. With
`Γ' = 𝒯 Γ 𝒯⁻¹` and `S = Γ - Γ'` the kernel of `S` is a sum over the `ψ̂_j` and the `(𝒯 ψ_j)^`. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open MeasureTheory
open scoped ENNReal Matrix ComplexConjugate

variable {M : Type*} [AddCommGroup M] [MeasurableSpace M]

/-- `P'(x) = 𝒯 P(x) 𝒯⁻¹ = tr P(x) - P(x)` for a projection of rank at most one. -/
def flipP (P : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := P.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P

end HubbardPlane
