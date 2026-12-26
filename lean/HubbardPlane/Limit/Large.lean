-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Limit.Hilbert

/-! # Pairs with one point close to the origin and the other one far away -/

@[expose] public section

noncomputable section

namespace HubbardPlane

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `D ≥ ½ (1 - θ) ‖q'‖² - (A + 3)² ‖q'‖`. -/
theorem large_U_lower {A d : ℝ} {q q' r r' : H} (hA : 1 ≤ A) (hd : 0 ≤ d) (hq : ‖q‖ ≤ A) (hb : 1 ≤ ‖q'‖) (hr : ‖r‖ ≤ 1)
    (hr' : ‖r'‖ ≤ 1) : (1 - theta0) / 2 * ‖q'‖ ^ 2 - (A + 3) ^ 2 * ‖q'‖ ≤ hU d q q' r r' := by
  have x1 : ‖q - r‖ ≤ A + 1 := (norm_sub_le _ _).trans (by linarith)
  have x2 : ‖q' - r'‖ ≤ ‖q'‖ + 1 := (norm_sub_le _ _).trans (by linarith)
  have y1 : ‖q - r‖ ^ 2 ≤ (A + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) x1 2
  have y2 : ‖q' - r'‖ ^ 2 ≤ (‖q'‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) x2 2
  have y3 : ‖q - r‖ * ‖q' - r'‖ ≤ (A + 1) * (‖q'‖ + 1) := mul_le_mul x1 x2 (norm_nonneg _) (by linarith)
  have hi := (abs_le.1 (abs_real_inner_le_norm (q - r) (q' - r'))).1
  have h1 := le_abs_self (‖q'‖ ^ 2 - 1)
  have h2 := abs_nonneg (‖q‖ ^ 2 - 1)
  have h3 : (A + 1) ^ 2 ≤ (A + 1) ^ 2 * ‖q'‖ := le_mul_of_one_le_right (sq_nonneg _) hb
  have h4 : A + 1 ≤ (A + 1) * ‖q'‖ := le_mul_of_one_le_right (by linarith) hb
  rw [hU, theta0]
  nlinarith

/-- `|2 F + 2 b - G + d| ≤ (θ / 2) ‖q'‖ (‖r‖ + ε) + A + 4`. -/
theorem large_N_upper {A ε d : ℝ} {q q' r r' : H} (hA : 1 ≤ A) (hε1 : ε ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hq : ‖q‖ ≤ A) (hb : 1 ≤ ‖q'‖) (hr : ‖r‖ ≤ 1) (hr' : ‖r'‖ ≤ ε) :
    |2 * hF q q' + hM q q' r r' + d| ≤ theta0 / 2 * ‖q'‖ * (‖r‖ + ε) + (A + 4) := by
  have hε0 := (norm_nonneg _).trans hr'
  have hr0 := norm_nonneg r
  have hF0 : 0 ≤ 2 * hF q q' ∧ 2 * hF q q' ≤ 1 := by
    have e : max 0 (1 - ‖q'‖ ^ 2) = 0 := max_eq_left (by nlinarith)
    rw [hF, e]
    refine ⟨by linarith [le_max_left 0 (1 - ‖q‖ ^ 2)], ?_⟩
    have : max 0 (1 - ‖q‖ ^ 2) ≤ 1 := max_le zero_le_one (by linarith [sq_nonneg ‖q‖])
    linarith
  have hz : ‖r - r'‖ ≤ ‖r‖ + ε := (norm_sub_le _ _).trans (by linarith)
  have hz2 : ‖r - r'‖ ≤ 2 := by linarith
  have hzsq : ‖r - r'‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz2 2
  have hy : ‖q - q'‖ ≤ A + ‖q'‖ := (norm_sub_le _ _).trans (by linarith)
  have hyz : ‖q - q'‖ * ‖r - r'‖ ≤ (A + ‖q'‖) * (‖r‖ + ε) := mul_le_mul hy hz (norm_nonneg _) (by linarith)
  have hAz : A * (‖r‖ + ε) ≤ A * 2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  obtain ⟨m1, m2⟩ := abs_le.1 (abs_hM_le q q' r r')
  rw [theta0] at m1 m2 ⊢
  rw [abs_le]
  constructor <;> linarith [hF0.1, hF0.2]

/-- The estimate for the numbers `n = ‖q'‖` and `ρ = ‖r‖`. -/
theorem large_real {ε n ρ c₁ c₂ U N : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hn : 1 ≤ n) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (h1 : 2 * (c₁ + 1) ≤ (1 - theta0) * n) (h2 : 2 * c₂ + c₂ ^ 2 + 16 * c₁ ≤ ε * n)
    (hU : (1 - theta0) / 2 * n ^ 2 - c₁ * n ≤ U) (hN : |N| ≤ theta0 / 2 * n * (ρ + ε) + c₂) :
    1 ≤ U ∧ N ^ 2 / (8 * U) ≤ theta0 ^ 2 / (16 * (1 - theta0)) * ρ ^ 2 + ε := by
  have hn0 : 0 ≤ n := by linarith
  have hU1 : 1 ≤ U := by nlinarith [mul_le_mul_of_nonneg_right h1 hn0]
  refine ⟨hU1, ?_⟩
  set κ : ℝ := theta0 ^ 2 / (16 * (1 - theta0)) with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ]; norm_num [theta0]
  have hκ1 : κ ≤ 1 := by rw [hκ]; norm_num [theta0]
  have hκ2 : 4 * (1 - theta0) * κ = theta0 ^ 2 / 4 := by rw [hκ]; norm_num [theta0]
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0 hρ1
  set v : ℝ := theta0 / 2 * n * (ρ + ε) with hv
  have ht0 : (0 : ℝ) ≤ theta0 := by norm_num [theta0]
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ n := by
    have h3 : theta0 / 2 * (ρ + ε) ≤ 1 := by rw [theta0]; linarith
    calc v = n * (theta0 / 2 * (ρ + ε)) := by rw [hv]; ring
      _ ≤ n * 1 := mul_le_mul_of_nonneg_left h3 hn0
      _ = n := mul_one n
  have hv2 : v ^ 2 ≤ theta0 ^ 2 / 4 * n ^ 2 * (ρ ^ 2 + 3 * ε) := by
    have h3 : (ρ + ε) ^ 2 ≤ ρ ^ 2 + 3 * ε := by nlinarith [mul_le_mul_of_nonneg_right hρ1 hε.le, mul_le_mul_of_nonneg_right hε1 hε.le]
    calc v ^ 2 = theta0 ^ 2 / 4 * n ^ 2 * (ρ + ε) ^ 2 := by rw [hv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hN2 : N ^ 2 ≤ v ^ 2 + (2 * c₂ + c₂ ^ 2) * n := by
    have h3 : N ^ 2 ≤ (v + c₂) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hN 2
    nlinarith [mul_le_mul_of_nonneg_right hv1 hc₂, mul_le_mul_of_nonneg_left hn (sq_nonneg c₂)]
  set K : ℝ := κ * ρ ^ 2 + ε with hK
  have hK0 : 0 ≤ K := by positivity
  have hK2 : K ≤ 2 := by
    have := mul_le_mul hκ1 hρ2 (sq_nonneg ρ) zero_le_one
    rw [hK]; linarith
  rw [div_le_iff₀ (by linarith)]
  have k1 : K * (8 * ((1 - theta0) / 2 * n ^ 2 - c₁ * n)) ≤ K * (8 * U) := mul_le_mul_of_nonneg_left (by linarith) hK0
  have k2 : K * (8 * ((1 - theta0) / 2 * n ^ 2 - c₁ * n)) =
      (4 * (1 - theta0) * κ) * n ^ 2 * ρ ^ 2 + 4 * (1 - theta0) * ε * n ^ 2 - 8 * (c₁ * n) * K := by rw [hK]; ring
  have k3 : 8 * (c₁ * n) * K ≤ 8 * (c₁ * n) * 2 := mul_le_mul_of_nonneg_left hK2 (by positivity)
  have k4 : (2 * c₂ + c₂ ^ 2 + 16 * c₁) * n ≤ ε * n * n := mul_le_mul_of_nonneg_right h2 hn0
  have k5 : 0 ≤ ε * n ^ 2 := by positivity
  have k6 : 4 * (1 - theta0) * ε * n ^ 2 = 1.864 * (ε * n ^ 2) := by rw [theta0]; ring
  have k7 : theta0 ^ 2 / 4 * n ^ 2 * (ρ ^ 2 + 3 * ε) = theta0 ^ 2 / 4 * n ^ 2 * ρ ^ 2 + 0.213867 * (ε * n ^ 2) := by
    rw [theta0]; ring
  rw [hκ2, k6] at k2
  rw [k7] at hv2
  linarith

/-- If `‖q‖ ≤ A` and `‖q'‖` is large, then `D` is about `½ (1 - θ) ‖q'‖²`, and `2 b - G` is about `-(θ / 2) ⟨q', r⟩`. So
`β ≥ ¼ (1 - ‖q‖²)_+ - θ² / (16 (1 - θ)) ‖r‖² - ε`. -/
theorem hB_large (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : ℝ) (q q' r r' : H), 0 ≤ d → d ≤ 2 →
      ‖q‖ ≤ A → M ≤ ‖q'‖ ^ 2 → ‖r‖ ≤ 1 → ‖r'‖ ≤ ε →
      1 ≤ hU d q q' r r' ∧
        max 0 (1 - ‖q‖ ^ 2) / 4 - theta0 ^ 2 / (16 * (1 - theta0)) * ‖r‖ ^ 2 - ε ≤ hB d q q' r r' := by
  set c₁ : ℝ := (A + 3) ^ 2 with hc₁
  set c₂ : ℝ := A + 4 with hc₂
  have h1θ : (0 : ℝ) < 1 - theta0 := by norm_num [theta0]
  set B₁ : ℝ := 2 * (c₁ + 1) / (1 - theta0) with hB₁
  set B₂ : ℝ := (2 * c₂ + c₂ ^ 2 + 16 * c₁) / ε with hB₂
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hB₂0 : 0 ≤ B₂ := by positivity
  refine ⟨(1 + B₁ + B₂) ^ 2, one_le_pow₀ (by linarith), fun H _ _ d q q' r r' hd hd2 hq hM hr hr' => ?_⟩
  have hn : 1 + B₁ + B₂ ≤ ‖q'‖ := le_of_sq_le_sq hM (norm_nonneg _)
  have hn1 : 1 ≤ ‖q'‖ := by linarith
  have key := large_real hε hε1 hn1 (norm_nonneg r) hr (by positivity : 0 ≤ c₁) (by positivity : 0 ≤ c₂)
    (by rw [mul_comm (1 - theta0), ← div_le_iff₀ h1θ]; linarith) (by rw [mul_comm ε, ← div_le_iff₀ hε]; linarith)
    (large_U_lower hA hd hq hn1 hr (hr'.trans hε1)) (large_N_upper hA hε1 hd hd2 hq hn1 hr hr')
  refine ⟨key.1, ?_⟩
  have hF : max 0 (1 - ‖q‖ ^ 2) / 4 ≤ hF q q' / 2 := by
    rw [HubbardPlane.hF]; linarith [le_max_left 0 (1 - ‖q'‖ ^ 2)]
  rw [hB]
  linarith [key.2]

end HubbardPlane
