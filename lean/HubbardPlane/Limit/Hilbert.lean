-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Limit.Rho

/-! # The regularized pair function in terms of vectors

The two points of a pair enter through `q = q(p)`, `q' = q(p')` with `w(p) = ‖q‖²`, `w(p - p') = ‖q - q'‖²`, and through the
corrections `r = j ρ(p)`, `r' = j ρ(p')`, so that `Φ(p) = (θ / 2)^{1/2} (q - r)`. The number `d ≥ 0` is the regularization. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
/-- `F = ½ (e_- + e'_-)`. -/
def hF (q q' : H) : ℝ := (max 0 (1 - ‖q‖ ^ 2) + max 0 (1 - ‖q'‖ ^ 2)) / 2

omit [InnerProductSpace ℝ H] in
/-- `2 b - G = (θ / 4) (‖q - q'‖² - ‖(q - r) - (q' - r')‖²)`. -/
def hM (q q' r r' : H) : ℝ := theta0 / 4 * (‖q - q'‖ ^ 2 - ‖(q - r) - (q' - r')‖ ^ 2)

/-- `D + d = ½ (|e| + |e'|) - (θ / 2) (‖q - r‖² + ‖q' - r'‖² - ⟨q - r, q' - r'⟩) + d`. -/
def hU (d : ℝ) (q q' r r' : H) : ℝ :=
  (|‖q‖ ^ 2 - 1| + |‖q'‖ ^ 2 - 1|) / 2 - theta0 / 2 * (‖q - r‖ ^ 2 + ‖q' - r'‖ ^ 2 - inner ℝ (q - r) (q' - r')) + d

/-- `β = F / 2 - (2 F + 2 b - G + d)² / (8 (D + d))`. -/
def hB (d : ℝ) (q q' r r' : H) : ℝ := hF q q' / 2 - (2 * hF q q' + hM q q' r r' + d) ^ 2 / (8 * hU d q q' r r')

omit [InnerProductSpace ℝ H] in
theorem hF_symm (q q' : H) : hF q q' = hF q' q := by rw [hF, hF, add_comm]

omit [InnerProductSpace ℝ H] in
theorem hM_symm (q q' r r' : H) : hM q q' r r' = hM q' q r' r := by rw [hM, hM, norm_sub_rev, norm_sub_rev (q - r)]

theorem hU_symm (d : ℝ) (q q' r r' : H) : hU d q q' r r' = hU d q' q r' r := by
  rw [hU, hU, real_inner_comm]; ring

theorem hB_symm (d : ℝ) (q q' r r' : H) : hB d q q' r r' = hB d q' q r' r := by
  rw [hB, hB, hU_symm, hF_symm, hM_symm]

/-- `2 b - G = (θ / 4) (2 ⟨q - q', r - r'⟩ - ‖r - r'‖²)`, equation (B.2). -/
theorem hM_eq (q q' r r' : H) : hM q q' r r' = theta0 / 4 * (2 * inner ℝ (q - q') (r - r') - ‖r - r'‖ ^ 2) := by
  have h : (q - r) - (q' - r') = (q - q') - (r - r') := by abel
  rw [hM, h, norm_sub_sq_real (q - q') (r - r')]; ring

/-- `|2 b - G| ≤ (θ / 4) (2 ‖q - q'‖ ‖r - r'‖ + ‖r - r'‖²)`. -/
theorem abs_hM_le (q q' r r' : H) : |hM q q' r r'| ≤ theta0 / 4 * (2 * (‖q - q'‖ * ‖r - r'‖) + ‖r - r'‖ ^ 2) := by
  have h0 : (0 : ℝ) ≤ theta0 / 4 := by norm_num [theta0]
  have h1 := abs_le.1 (abs_real_inner_le_norm (q - q') (r - r'))
  rw [hM_eq, abs_mul, abs_of_nonneg h0]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) h0
  · linarith [h1.1]
  · linarith [h1.2, sq_nonneg ‖r - r'‖]

end HubbardPlane
