-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Limit.Rho

/-! # The regularized pair function in terms of vectors

The two points of a pair enter through `q = q(p)`, `q' = q(p')` with `w(p) = ‖q‖²`, `w(p - p') = ‖q - q'‖²`, and through the
corrections `r = j ρ(p)`, `r' = j ρ(p')`, so that `Φ(p) = √θ q + r`. The number `D ≥ 0` is the regularization. -/

@[expose] public section

noncomputable section

namespace HubbardTexture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `𝒰 = |e| + |e'| + D - ‖√θ (q - q') + (r - r')‖²`. -/
def hU (D : ℝ) (q q' r r' : H) : ℝ :=
  |‖q‖ ^ 2 - 1| + |‖q'‖ ^ 2 - 1| + D - ‖Real.sqrt theta0 • (q - q') + (r - r')‖ ^ 2

/-- `𝒱 = e + e' - θ ‖q - q'‖²`. -/
def hE (q q' : H) : ℝ := (‖q‖ ^ 2 - 1) + (‖q'‖ ^ 2 - 1) - theta0 * ‖q - q'‖ ^ 2

/-- `β = e_- + e'_- - (𝒰 - 𝒱)² / (4 𝒰)`. -/
def hB (D : ℝ) (q q' r r' : H) : ℝ :=
  max 0 (1 - ‖q‖ ^ 2) + max 0 (1 - ‖q'‖ ^ 2) - (hU D q q' r r' - hE q q') ^ 2 / (4 * hU D q q' r r')

theorem hU_symm (D : ℝ) (q q' r r' : H) : hU D q q' r r' = hU D q' q r' r := by
  have h : Real.sqrt theta0 • (q - q') + (r - r') = -(Real.sqrt theta0 • (q' - q) + (r' - r)) := by module
  rw [hU, hU, h, norm_neg]; ring

omit [InnerProductSpace ℝ H] in
theorem hE_symm (q q' : H) : hE q q' = hE q' q := by
  rw [hE, hE, norm_sub_rev]; ring

theorem hB_symm (D : ℝ) (q q' r r' : H) : hB D q q' r r' = hB D q' q r' r := by
  rw [hB, hB, hU_symm, hE_symm]; ring

end HubbardTexture
