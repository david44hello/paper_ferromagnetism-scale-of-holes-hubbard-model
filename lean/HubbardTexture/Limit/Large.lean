-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Limit.Hilbert

/-! # Pairs with one point close to the origin and the other one far away -/

@[expose] public section

noncomputable section

namespace HubbardTexture

private lemma large_sqrt_bounds :
    0 ≤ Real.sqrt theta0 ∧ Real.sqrt theta0 ≤ 1 ∧
      (Real.sqrt theta0) ^ 2 = theta0 := by
  have ht0 : 0 ≤ theta0 := by norm_num [theta0]
  have ht1 : theta0 ≤ 1 := by norm_num [theta0]
  have hs := Real.sq_sqrt ht0
  refine ⟨Real.sqrt_nonneg _, ?_, hs⟩
  nlinarith only [hs, ht1, sq_nonneg (Real.sqrt theta0 - 1)]

private lemma large_U_lower
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A ε D : ℝ) (q q' r r' : H)
    (hA : 1 ≤ A) (hε1 : ε ≤ 1) (hD : 0 ≤ D)
    (hq : ‖q‖ ≤ A) (hb : 1 ≤ ‖q'‖)
    (hr : ‖r‖ ≤ 1) (hr' : ‖r'‖ ≤ ε) :
    (1 - theta0) * ‖q'‖ ^ 2 -
        (2 * (A + 2) + (A + 2) ^ 2 + 1) * ‖q'‖ ≤
      hU D q q' r r' := by
  let s : ℝ := Real.sqrt theta0
  have hs0 : 0 ≤ s := large_sqrt_bounds.1
  have hs1 : s ≤ 1 := large_sqrt_bounds.2.1
  have hs2 : s ^ 2 = theta0 := large_sqrt_bounds.2.2
  have hA0 : 0 ≤ A := by linarith
  have hY : ‖s • (q - q')‖ ≤ s * (A + ‖q'‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le q q').trans (add_le_add hq (le_refl ‖q'‖))) hs0
  have hZ : ‖r - r'‖ ≤ 2 := by
    have ht := norm_sub_le r r'
    linarith only [ht, hr, hr', hε1]
  have hsA : s * A ≤ A := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs1 hA0
  have hsum :
      ‖s • (q - q') + (r - r')‖ ≤ s * ‖q'‖ + (A + 2) := by
    calc
      ‖s • (q - q') + (r - r')‖ ≤
          ‖s • (q - q')‖ + ‖r - r'‖ := norm_add_le _ _
      _ ≤ s * (A + ‖q'‖) + 2 := add_le_add hY hZ
      _ ≤ s * ‖q'‖ + (A + 2) := by nlinarith only [hsA]
  have hsum0 : 0 ≤ s * ‖q'‖ + (A + 2) := by positivity
  have hsumSq :
      ‖s • (q - q') + (r - r')‖ ^ 2 ≤
        (s * ‖q'‖ + (A + 2)) ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hsum)
      (add_nonneg hsum0 (norm_nonneg (s • (q - q') + (r - r'))))
    nlinarith only [hp]
  have hsb : s * ‖q'‖ ≤ ‖q'‖ := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hs1 (norm_nonneg q')
  have hcross : s * ‖q'‖ * (A + 2) ≤ ‖q'‖ * (A + 2) :=
    mul_le_mul_of_nonneg_right hsb (by linarith)
  have hsbSq : (s * ‖q'‖) ^ 2 = theta0 * ‖q'‖ ^ 2 := by
    rw [mul_pow, hs2]
  have hnorm :
      ‖s • (q - q') + (r - r')‖ ^ 2 ≤
        theta0 * ‖q'‖ ^ 2 + 2 * ‖q'‖ * (A + 2) + (A + 2) ^ 2 := by
    nlinarith only [hsumSq, hsbSq, hcross]
  have habsorb :
      (A + 2) ^ 2 + 1 ≤ ((A + 2) ^ 2 + 1) * ‖q'‖ := by
    have hp := mul_nonneg
      (show 0 ≤ (A + 2) ^ 2 + 1 by positivity) (sub_nonneg.mpr hb)
    nlinarith only [hp]
  have hb2 : 0 ≤ ‖q'‖ ^ 2 - 1 := by
    nlinarith only [hb, sq_nonneg (‖q'‖ - 1)]
  change (1 - theta0) * ‖q'‖ ^ 2 -
      (2 * (A + 2) + (A + 2) ^ 2 + 1) * ‖q'‖ ≤
    |‖q‖ ^ 2 - 1| + |‖q'‖ ^ 2 - 1| + D -
      ‖s • (q - q') + (r - r')‖ ^ 2
  rw [abs_of_nonneg hb2]
  nlinarith only [hnorm, habsorb, abs_nonneg (‖q‖ ^ 2 - 1), hD]

private lemma large_difference_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A ε D : ℝ) (q q' r r' : H)
    (hA : 1 ≤ A) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hD : 0 ≤ D) (hD2 : D ≤ 2)
    (hq : ‖q‖ ≤ A) (hb : 1 ≤ ‖q'‖)
    (hr : ‖r‖ ≤ 1) (hr' : ‖r'‖ ≤ ε) :
    |hU D q q' r r' - hE q q'| ≤
      2 * Real.sqrt theta0 * ‖q'‖ * (‖r‖ + ε) + (8 + 4 * A) := by
  let s : ℝ := Real.sqrt theta0
  let X : H := s • (q - q')
  let Z : H := r - r'
  have hs0 : 0 ≤ s := large_sqrt_bounds.1
  have hs1 : s ≤ 1 := large_sqrt_bounds.2.1
  have hs2 : s ^ 2 = theta0 := large_sqrt_bounds.2.2
  have hA0 : 0 ≤ A := by linarith
  have hX : ‖X‖ ≤ s * (A + ‖q'‖) := by
    dsimp only [X]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le q q').trans (add_le_add hq (le_refl ‖q'‖))) hs0
  have hZ : ‖Z‖ ≤ ‖r‖ + ε :=
    (norm_sub_le r r').trans (add_le_add (le_refl ‖r‖) hr')
  have hZ2 : ‖Z‖ ≤ 2 := by
    linarith only [hZ, hr, hε1]
  have hZsq : ‖Z‖ ^ 2 ≤ 4 := by
    have hp : 0 ≤ (2 - ‖Z‖) * (2 + ‖Z‖) :=
      mul_nonneg (by linarith only [hZ2]) (by positivity)
    nlinarith only [hp]
  have hXsq : ‖X‖ ^ 2 = theta0 * ‖q - q'‖ ^ 2 := by
    dsimp only [X]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0, mul_pow, hs2]
  have hb2 : 0 ≤ ‖q'‖ ^ 2 - 1 := by
    nlinarith only [hb, sq_nonneg (‖q'‖ - 1)]
  have he0 : 0 ≤ |‖q‖ ^ 2 - 1| - (‖q‖ ^ 2 - 1) :=
    sub_nonneg.mpr (le_abs_self _)
  have he2 : |‖q‖ ^ 2 - 1| - (‖q‖ ^ 2 - 1) ≤ 2 := by
    by_cases ha : 0 ≤ ‖q‖ ^ 2 - 1
    · rw [abs_of_nonneg ha]
      norm_num
    · rw [abs_of_neg (lt_of_not_ge ha)]
      nlinarith only [sq_nonneg ‖q‖]
  have hid :
      hU D q q' r r' - hE q q' =
        (|‖q‖ ^ 2 - 1| - (‖q‖ ^ 2 - 1)) + D -
          2 * inner ℝ X Z - ‖Z‖ ^ 2 := by
    change
      |‖q‖ ^ 2 - 1| + |‖q'‖ ^ 2 - 1| + D - ‖X + Z‖ ^ 2 -
          ((‖q‖ ^ 2 - 1) + (‖q'‖ ^ 2 - 1) -
            theta0 * ‖q - q'‖ ^ 2) = _
    rw [abs_of_nonneg hb2, norm_add_sq_real]
    nlinarith only [hXsq]
  have hi := abs_real_inner_le_norm X Z
  have hiL := (abs_le.mp hi).1
  have hiU := (abs_le.mp hi).2
  have habs :
      |hU D q q' r r' - hE q q'| ≤ 8 + 2 * ‖X‖ * ‖Z‖ := by
    rw [hid]
    apply abs_le.mpr
    constructor <;>
      nlinarith only [he0, he2, hD, hD2, hiL, hiU, hZsq, sq_nonneg ‖Z‖]
  have hpXZ : ‖X‖ * ‖Z‖ ≤ (s * (A + ‖q'‖)) * (‖r‖ + ε) :=
    mul_le_mul hX hZ (norm_nonneg Z) (by positivity)
  have hsA : s * A ≤ A := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs1 hA0
  have hsmall : s * A * (‖r‖ + ε) ≤ 2 * A := by
    calc
      s * A * (‖r‖ + ε) ≤ A * (‖r‖ + ε) :=
        mul_le_mul_of_nonneg_right hsA (by positivity)
      _ ≤ A * 2 := mul_le_mul_of_nonneg_left (by linarith) hA0
      _ = 2 * A := by ring
  change |hU D q q' r r' - hE q q'| ≤
    2 * s * ‖q'‖ * (‖r‖ + ε) + (8 + 4 * A)
  nlinarith only [habs, hpXZ, hsmall]

private lemma large_real_estimate
    (ε b ρ c₁ c₂ U E : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hb1 : 1 ≤ b) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hbC₁ : (c₁ + 1) / (1 - theta0) ≤ b)
    (hbC₃ : (8 * c₂ + c₂ ^ 2 + 44 * c₁) / (21 * ε) ≤ b)
    (hU : (1 - theta0) * b ^ 2 - c₁ * b ≤ U)
    (hdiff : |U - E| ≤ 2 * Real.sqrt theta0 * b * (ρ + ε) + c₂) :
    1 ≤ U ∧
      (U - E) ^ 2 / (4 * U) ≤ theta0 / (1 - theta0) * ρ ^ 2 + 10 * ε := by
  let s : ℝ := Real.sqrt theta0
  have hs0 : 0 ≤ s := large_sqrt_bounds.1
  have hs1 : s ≤ 1 := large_sqrt_bounds.2.1
  have hs2 : s ^ 2 = theta0 := large_sqrt_bounds.2.2
  have ht0 : 0 ≤ theta0 := by norm_num [theta0]
  have hden : 0 < 1 - theta0 := by norm_num [theta0]
  have hκ0 : 0 ≤ theta0 / (1 - theta0) := div_nonneg ht0 hden.le
  have hκ1 : theta0 / (1 - theta0) ≤ 1 := by norm_num [theta0]
  have hb0 : 0 ≤ b := by linarith
  have hC₁ := (div_le_iff₀ hden).mp hbC₁
  have hC₁prod := mul_le_mul_of_nonneg_left hC₁ hb0
  have hU1 : 1 ≤ U := by
    nlinarith only [hC₁prod, hU, hb1]
  let v : ℝ := 2 * s * b * (ρ + ε)
  have hv0 : 0 ≤ v := by
    dsimp only [v]
    positivity
  have hvC0 : 0 ≤ v + c₂ := add_nonneg hv0 hc₂
  have hd : |U - E| ≤ v + c₂ := hdiff
  have hdsq : (U - E) ^ 2 ≤ (v + c₂) ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hd)
      (add_nonneg hvC0 (abs_nonneg (U - E)))
    nlinarith only [hp, sq_abs (U - E)]
  have hρε : ρ * ε ≤ ε := by
    have hp := mul_nonneg (sub_nonneg.mpr hρ1) hε.le
    nlinarith only [hp]
  have hεsq : ε ^ 2 ≤ ε := by
    have hp := mul_nonneg (sub_nonneg.mpr hε1) hε.le
    nlinarith only [hp]
  have hsumSq : (ρ + ε) ^ 2 ≤ ρ ^ 2 + 3 * ε := by
    nlinarith only [hρε, hεsq]
  have hvSq : v ^ 2 = 4 * theta0 * b ^ 2 * (ρ + ε) ^ 2 := by
    calc
      v ^ 2 = 4 * (s ^ 2) * b ^ 2 * (ρ + ε) ^ 2 := by
        dsimp only [v]
        ring
      _ = 4 * theta0 * b ^ 2 * (ρ + ε) ^ 2 := by rw [hs2]
  have hmainSq : v ^ 2 ≤ 4 * theta0 * b ^ 2 * (ρ ^ 2 + 3 * ε) := by
    rw [hvSq]
    exact mul_le_mul_of_nonneg_left hsumSq (by positivity)
  have hR0 : 0 ≤ ρ + ε := by positivity
  have hsR : s * (ρ + ε) ≤ 2 := by
    calc
      s * (ρ + ε) ≤ 1 * (ρ + ε) :=
        mul_le_mul_of_nonneg_right hs1 hR0
      _ ≤ 2 := by linarith only [hρ1, hε1]
  have hv4 : v ≤ 4 * b := by
    have hp := mul_le_mul_of_nonneg_left hsR (show 0 ≤ 2 * b by positivity)
    dsimp only [v]
    nlinarith only [hp]
  have hcross : 2 * v * c₂ ≤ 8 * c₂ * b := by
    have hp := mul_le_mul_of_nonneg_right hv4 (show 0 ≤ 2 * c₂ by positivity)
    nlinarith only [hp]
  have hconst : c₂ ^ 2 ≤ c₂ ^ 2 * b := by
    have hp := mul_nonneg (sq_nonneg c₂) (sub_nonneg.mpr hb1)
    nlinarith only [hp]
  have hnumSq :
      (U - E) ^ 2 ≤
        4 * theta0 * b ^ 2 * (ρ ^ 2 + 3 * ε) + (8 * c₂ + c₂ ^ 2) * b := by
    nlinarith only [hdsq, hmainSq, hcross, hconst]
  have hρsq : ρ ^ 2 ≤ 1 := by
    have hp := mul_nonneg (sub_nonneg.mpr hρ1)
      (show 0 ≤ 1 + ρ by positivity)
    nlinarith only [hp]
  have hkρ : theta0 / (1 - theta0) * ρ ^ 2 ≤ 1 := by
    have hp := mul_le_mul_of_nonneg_right hκ1 (sq_nonneg ρ)
    nlinarith only [hp, hρsq]
  let K : ℝ := theta0 / (1 - theta0) * ρ ^ 2 + 10 * ε
  have hK0 : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hK11 : K ≤ 11 := by
    dsimp only [K]
    nlinarith only [hkρ, hε1]
  have hKcost : 4 * c₁ * b * K ≤ 44 * c₁ * b := by
    have hp := mul_le_mul_of_nonneg_left hK11
      (show 0 ≤ 4 * c₁ * b by positivity)
    nlinarith only [hp]
  have hTh := (div_le_iff₀ (show 0 < 21 * ε by positivity)).mp hbC₃
  have hThb := mul_le_mul_of_nonneg_right hTh hb0
  have hcoef0 : 0 ≤ 40 - 52 * theta0 - 21 := by norm_num [theta0]
  have hgap : 21 * ε * b ^ 2 ≤ (40 - 52 * theta0) * ε * b ^ 2 := by
    have hp := mul_nonneg hcoef0 (mul_nonneg hε.le (sq_nonneg b))
    nlinarith only [hp]
  have hid :
      4 * K * ((1 - theta0) * b ^ 2 - c₁ * b) -
          (4 * theta0 * b ^ 2 * (ρ ^ 2 + 3 * ε) + (8 * c₂ + c₂ ^ 2) * b) =
        (40 - 52 * theta0) * ε * b ^ 2 -
          ((8 * c₂ + c₂ ^ 2) * b + 4 * c₁ * b * K) := by
    dsimp only [K]
    norm_num [theta0] <;> ring
  have hcomp :
      4 * theta0 * b ^ 2 * (ρ ^ 2 + 3 * ε) + (8 * c₂ + c₂ ^ 2) * b ≤
        4 * K * ((1 - theta0) * b ^ 2 - c₁ * b) := by
    nlinarith only [hid, hgap, hKcost, hThb]
  have hUcomp :
      4 * K * ((1 - theta0) * b ^ 2 - c₁ * b) ≤ K * (4 * U) := by
    have hp := mul_le_mul_of_nonneg_left hU (show 0 ≤ 4 * K by positivity)
    nlinarith only [hp]
  have hquot : (U - E) ^ 2 / (4 * U) ≤ K := by
    apply (div_le_iff₀ (show 0 < 4 * U by linarith only [hU1])).mpr
    exact hnumSq.trans (hcomp.trans hUcomp)
  exact ⟨hU1, hquot⟩

/-- If `‖q‖ ≤ A` and `‖q'‖` is large, then `𝒰` is about `(1 - θ) ‖q'‖²`, and `𝒰 - 𝒱` is about `-2 √θ ⟨q', r⟩`. So
`β ≥ (1 - ‖q‖²)_+ - θ / (1 - θ) ‖r‖² - 10 ε`. -/
theorem hB_large (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (D : ℝ) (q q' r r' : H), 0 ≤ D → D ≤ 2 →
      ‖q‖ ≤ A → M ≤ ‖q'‖ ^ 2 → ‖r‖ ≤ 1 → ‖r'‖ ≤ ε →
      1 ≤ hU D q q' r r' ∧
        max 0 (1 - ‖q‖ ^ 2) - theta0 / (1 - theta0) * ‖r‖ ^ 2 - 10 * ε ≤ hB D q q' r r' := by
  let c₁ : ℝ := 2 * (A + 2) + (A + 2) ^ 2 + 1
  let c₂ : ℝ := 8 + 4 * A
  have hA0 : 0 ≤ A := by linarith
  have hc₁ : 0 ≤ c₁ := by
    dsimp only [c₁]
    positivity
  have hc₂ : 0 ≤ c₂ := by
    dsimp only [c₂]
    positivity
  have hden : 0 < 1 - theta0 := by norm_num [theta0]
  have hT0 : 0 ≤ (8 * c₂ + c₂ ^ 2 + 44 * c₁) / (21 * ε) :=
    div_nonneg (by positivity) (by positivity)
  have hS0 : 0 ≤ (c₁ + 1) / (1 - theta0) :=
    div_nonneg (by positivity) hden.le
  let B : ℝ :=
    (8 * c₂ + c₂ ^ 2 + 44 * c₁) / (21 * ε) +
      (c₁ + 1) / (1 - theta0) + 1
  have hB1 : 1 ≤ B := by
    dsimp only [B]
    linarith only [hT0, hS0]
  refine ⟨B ^ 2, ?_, ?_⟩
  · nlinarith only [hB1, sq_nonneg (B - 1)]
  · intro H instN instI D q q' r r' hD hD2 hq hlarge hr hr'
    have hbB : B ≤ ‖q'‖ := by
      by_contra h
      have hlt : ‖q'‖ < B := lt_of_not_ge h
      have hp : 0 < (B - ‖q'‖) * (B + ‖q'‖) :=
        mul_pos (sub_pos.mpr hlt) (by linarith only [hB1, norm_nonneg q'])
      nlinarith only [hp, hlarge]
    have hb1 : 1 ≤ ‖q'‖ := hB1.trans hbB
    have hbC₁ : (c₁ + 1) / (1 - theta0) ≤ ‖q'‖ := by
      dsimp only [B] at hbB
      linarith only [hbB, hT0]
    have hbC₃ : (8 * c₂ + c₂ ^ 2 + 44 * c₁) / (21 * ε) ≤ ‖q'‖ := by
      dsimp only [B] at hbB
      linarith only [hbB, hS0]
    have hUl :
        (1 - theta0) * ‖q'‖ ^ 2 - c₁ * ‖q'‖ ≤ hU D q q' r r' := by
      simpa only [c₁] using
        (large_U_lower A ε D q q' r r' hA hε1 hD hq hb1 hr hr')
    have hdiff :
        |hU D q q' r r' - hE q q'| ≤
          2 * Real.sqrt theta0 * ‖q'‖ * (‖r‖ + ε) + c₂ := by
      simpa only [c₂] using
        (large_difference_bound A ε D q q' r r'
          hA hε hε1 hD hD2 hq hb1 hr hr')
    have hscalar := large_real_estimate ε ‖q'‖ ‖r‖ c₁ c₂
      (hU D q q' r r') (hE q q')
      hε hε1 hb1 (norm_nonneg r) hr hc₁ hc₂ hbC₁ hbC₃ hUl hdiff
    refine ⟨hscalar.1, ?_⟩
    have hm : 0 ≤ max 0 (1 - ‖q'‖ ^ 2) := le_max_left _ _
    unfold hB
    linarith only [hscalar.2, hm]

end HubbardTexture
