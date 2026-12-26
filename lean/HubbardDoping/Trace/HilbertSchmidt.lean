-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! # The Hilbert--Schmidt norm -/

@[expose] public section

noncomputable section

namespace HubbardDoping

open scoped BigOperators ENNReal

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- `Tr A^* A`, the squared Hilbert--Schmidt norm: the supremum of `∑ ‖A e_i‖²` over finite orthonormal families. For
a self-adjoint `A` it is `Tr A²`. -/
def hsNormSq (A : G →L[ℂ] G) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → G) (_ : Orthonormal ℂ e), ∑ i, ENNReal.ofReal (‖A (e i)‖ ^ 2)

end HubbardDoping
