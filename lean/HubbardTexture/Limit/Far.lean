-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Limit.Hilbert

/-! # Pairs of points that are both far from the origin -/

@[expose] public section

noncomputable section

namespace HubbardTexture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The estimates for the numbers `y = ‖Y‖`, `z = ‖Z‖`, `i = ⟨Y, Z⟩`. -/
theorem far_real {a b y z i : ℝ} (ha : 300 ≤ a) (hb : 300 ≤ b) (hy : 0 ≤ y) (hz : 0 ≤ z) (hyy : y ^ 2 ≤ 0.694 * (a + b))
    (hzz : z ^ 2 ≤ 4) (hi : |i| ≤ y * z) :
    0.1 * (a + b) + 1 ≤ a + b - 2 - (y ^ 2 + 2 * i + z ^ 2) ∧ 0 ≤ a + b ∧
      (2 * i + z ^ 2) ^ 2 ≤ 60 * z ^ 2 * (a + b - 2 - (y ^ 2 + 2 * i + z ^ 2)) := by
  obtain ⟨hi1, hi2⟩ := abs_le.1 hi
  have h1 : 0.1 * (a + b) + 1 ≤ a + b - 2 - (y ^ 2 + 2 * i + z ^ 2) := by
    nlinarith [sq_nonneg (y - 20 * z)]
  refine ⟨h1, by linarith, ?_⟩
  have h2 : |2 * i + z ^ 2| ≤ 2 * (y * z) + z ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg z]
  have h3 : (2 * i + z ^ 2) ^ 2 ≤ (2 * (y * z) + z ^ 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h4 : (2 * y + z) ^ 2 ≤ 6 * (a + b) := by nlinarith [sq_nonneg (2 * y - z)]
  calc (2 * i + z ^ 2) ^ 2 ≤ (2 * (y * z) + z ^ 2) ^ 2 := h3
    _ = z ^ 2 * (2 * y + z) ^ 2 := by ring
    _ ≤ z ^ 2 * (6 * (a + b)) := mul_le_mul_of_nonneg_left h4 (sq_nonneg z)
    _ ≤ z ^ 2 * (60 * (a + b - 2 - (y ^ 2 + 2 * i + z ^ 2))) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg z)
    _ = _ := by ring

/-- If both weights are at least `300`, then `𝒰 ≥ 1` without regularization, and `β ≥ -30 (‖r‖² + ‖r'‖²)`. -/
theorem hB_far (q q' r r' : H) (hq : 300 ≤ ‖q‖ ^ 2) (hq' : 300 ≤ ‖q'‖ ^ 2) (hr : ‖r‖ ≤ 1) (hr' : ‖r'‖ ≤ 1) :
    1 ≤ hU 0 q q' r r' ∧ -(30 * (‖r‖ ^ 2 + ‖r'‖ ^ 2)) ≤ hB 0 q q' r r' := by
  have hθ : Real.sqrt theta0 ^ 2 = 0.347 := by rw [Real.sq_sqrt (by unfold theta0; norm_num)]; rfl
  have hY : ‖Real.sqrt theta0 • (q - q')‖ ^ 2 = 0.347 * ‖q - q'‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), hθ]
  have hpar : ‖q - q'‖ ^ 2 ≤ 2 * (‖q‖ ^ 2 + ‖q'‖ ^ 2) := by
    nlinarith [norm_sub_le q q', norm_nonneg (q - q'), norm_nonneg q, norm_nonneg q', sq_nonneg (‖q‖ - ‖q'‖)]
  have hZ : ‖r - r'‖ ^ 2 ≤ 2 * (‖r‖ ^ 2 + ‖r'‖ ^ 2) := by
    nlinarith [norm_sub_le r r', norm_nonneg (r - r'), norm_nonneg r, norm_nonneg r', sq_nonneg (‖r‖ - ‖r'‖)]
  have hr2 : ‖r‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hr
  have hr2' : ‖r'‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hr'
  have hadd := norm_add_sq_real (Real.sqrt theta0 • (q - q')) (r - r')
  have hin := abs_real_inner_le_norm (Real.sqrt theta0 • (q - q')) (r - r')
  have hU : hU 0 q q' r r' = ‖q‖ ^ 2 + ‖q'‖ ^ 2 - 2 - ‖Real.sqrt theta0 • (q - q') + (r - r')‖ ^ 2 := by
    rw [HubbardTexture.hU, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  have hE : hE q q' = ‖q‖ ^ 2 + ‖q'‖ ^ 2 - 2 - ‖Real.sqrt theta0 • (q - q')‖ ^ 2 := by
    rw [HubbardTexture.hE, hY, theta0]; ring
  have hy0 := norm_nonneg (Real.sqrt theta0 • (q - q'))
  have hz0 := norm_nonneg (r - r')
  obtain ⟨h1, h2, h3⟩ := far_real hq hq' hy0 hz0 (by rw [hY]; linarith) (by linarith) hin
  rw [hadd] at hU
  rw [hB, hU, hE]
  refine ⟨by linarith, ?_⟩
  have hU0 : 0 < ‖q‖ ^ 2 + ‖q'‖ ^ 2 - 2 - (‖Real.sqrt theta0 • (q - q')‖ ^ 2 +
      2 * inner ℝ (Real.sqrt theta0 • (q - q')) (r - r') + ‖r - r'‖ ^ 2) := by linarith
  have h4 := (div_le_iff₀ (by linarith : (0 : ℝ) < 4 * (‖q‖ ^ 2 + ‖q'‖ ^ 2 - 2 - (‖Real.sqrt theta0 • (q - q')‖ ^ 2 +
      2 * inner ℝ (Real.sqrt theta0 • (q - q')) (r - r') + ‖r - r'‖ ^ 2)))).2 (h3.trans (le_of_eq (by ring) :
        _ ≤ 15 * ‖r - r'‖ ^ 2 * (4 * (‖q‖ ^ 2 + ‖q'‖ ^ 2 - 2 - (‖Real.sqrt theta0 • (q - q')‖ ^ 2 +
      2 * inner ℝ (Real.sqrt theta0 • (q - q')) (r - r') + ‖r - r'‖ ^ 2)))))
  have m1 := le_max_left 0 (1 - ‖q‖ ^ 2)
  have m2 := le_max_left 0 (1 - ‖q'‖ ^ 2)
  have h5 : ‖q‖ ^ 2 + ‖q'‖ ^ 2 - 2 - (‖Real.sqrt theta0 • (q - q')‖ ^ 2 +
      2 * inner ℝ (Real.sqrt theta0 • (q - q')) (r - r') + ‖r - r'‖ ^ 2) -
      (‖q‖ ^ 2 + ‖q'‖ ^ 2 - 2 - ‖Real.sqrt theta0 • (q - q')‖ ^ 2) =
      -(2 * inner ℝ (Real.sqrt theta0 • (q - q')) (r - r') + ‖r - r'‖ ^ 2) := by ring
  rw [h5, neg_sq]
  linarith

end HubbardTexture
