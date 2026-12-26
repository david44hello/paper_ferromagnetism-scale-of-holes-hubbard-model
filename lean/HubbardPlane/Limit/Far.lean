-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Limit.Hilbert

/-! # Pairs of points that are both far from the origin -/

@[expose] public section

noncomputable section

namespace HubbardPlane

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
/-- `‖q - r‖² ≤ 1.07 ‖q‖²` if `‖q‖² ≥ 1000` and `‖r‖ ≤ 1`. -/
theorem norm_sub_sq_far {q r : H} (hq : 1000 ≤ ‖q‖ ^ 2) (hr : ‖r‖ ≤ 1) : ‖q - r‖ ^ 2 ≤ 1.07 * ‖q‖ ^ 2 := by
  have h0 := norm_nonneg q
  have h1 : 31 ≤ ‖q‖ := by nlinarith
  have h2 : ‖q - r‖ ≤ ‖q‖ + 1 := (norm_sub_le _ _).trans (by linarith)
  have h3 : ‖q - r‖ ^ 2 ≤ (‖q‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  nlinarith

/-- If both weights are at least `1000`, then `D ≥ 0.07 (w + w')` without regularization. -/
theorem hU_far (q q' r r' : H) (hq : 1000 ≤ ‖q‖ ^ 2) (hq' : 1000 ≤ ‖q'‖ ^ 2) (hr : ‖r‖ ≤ 1) (hr' : ‖r'‖ ≤ 1) :
    0.07 * (‖q‖ ^ 2 + ‖q'‖ ^ 2) ≤ hU 0 q q' r r' := by
  have h1 := norm_sub_sq_far hq hr
  have h2 := norm_sub_sq_far hq' hr'
  have h3 := norm_add_sq_real (q - r) (q' - r')
  have h4 := sq_nonneg ‖(q - r) + (q' - r')‖
  rw [hU, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), theta0]
  linarith

/-- If both weights are at least `1000`, then `β ≥ -(‖r‖² + ‖r'‖²)` without regularization. -/
theorem hB_far (q q' r r' : H) (hq : 1000 ≤ ‖q‖ ^ 2) (hq' : 1000 ≤ ‖q'‖ ^ 2) (hr : ‖r‖ ≤ 1) (hr' : ‖r'‖ ≤ 1) :
    1 ≤ hU 0 q q' r r' ∧ -(‖r‖ ^ 2 + ‖r'‖ ^ 2) ≤ hB 0 q q' r r' := by
  have kU := hU_far q q' r r' hq hq' hr hr'
  have kU1 : 1 ≤ hU 0 q q' r r' := by linarith
  refine ⟨kU1, ?_⟩
  have kF : hF q q' = 0 := by
    rw [hF, max_eq_left (by linarith), max_eq_left (by linarith)]; norm_num
  have hy : ‖q - q'‖ ^ 2 ≤ 2 * (‖q‖ ^ 2 + ‖q'‖ ^ 2) := by
    nlinarith [norm_sub_le q q', norm_nonneg (q - q'), norm_nonneg q, norm_nonneg q', sq_nonneg (‖q‖ - ‖q'‖)]
  have hz : ‖r - r'‖ ^ 2 ≤ 2 * (‖r‖ ^ 2 + ‖r'‖ ^ 2) := by
    nlinarith [norm_sub_le r r', norm_nonneg (r - r'), norm_nonneg r, norm_nonneg r', sq_nonneg (‖r‖ - ‖r'‖)]
  have hz2 : ‖r - r'‖ ^ 2 ≤ 4 := by
    have h1 : ‖r‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hr
    have h2 : ‖r'‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hr'
    linarith
  set y := ‖q - q'‖
  set z := ‖r - r'‖
  have kM : hM q q' r r' ^ 2 ≤ 0.2 * (‖q‖ ^ 2 + ‖q'‖ ^ 2) * z ^ 2 := by
    have h1 : hM q q' r r' ^ 2 ≤ (theta0 / 4 * (2 * (y * z) + z ^ 2)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_hM_le q q' r r') 2
    have h2 : (2 * y + z) ^ 2 ≤ 11 * (‖q‖ ^ 2 + ‖q'‖ ^ 2) := by nlinarith [sq_nonneg (y - 2 * z)]
    have h3 : (theta0 / 4 * (2 * (y * z) + z ^ 2)) ^ 2 = theta0 ^ 2 / 16 * (z ^ 2 * (2 * y + z) ^ 2) := by ring
    have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg z)
    have h5 : theta0 ^ 2 / 16 ≤ 0.018 := by norm_num [theta0]
    have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ z ^ 2 * (2 * y + z) ^ 2)
    have h7 : 0 ≤ z ^ 2 * (‖q‖ ^ 2 + ‖q'‖ ^ 2) := by positivity
    rw [h3] at h1
    linarith
  have hq2 : hM q q' r r' ^ 2 / (8 * hU 0 q q' r r') ≤ z ^ 2 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 := mul_le_mul_of_nonneg_right kU (sq_nonneg z)
    have h7 : 0 ≤ z ^ 2 * (‖q‖ ^ 2 + ‖q'‖ ^ 2) := by positivity
    linarith
  rw [hB, kF, mul_zero, zero_add, add_zero, zero_div]
  linarith

end HubbardPlane
