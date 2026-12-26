-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.Radial

/-! # Two exact integrals -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set
open scoped ENNReal

private lemma integrable_neg_part :
    Integrable (fun p : Mom 3 => max 0 (1 - ‖p‖ ^ 2)) := by
  have hc : Continuous (fun p : Mom 3 => max 0 (1 - ‖p‖ ^ 2)) := by
    fun_prop
  apply hc.integrable_of_hasCompactSupport
  change IsCompact (closure (Function.support (fun p : Mom 3 => max 0 (1 - ‖p‖ ^ 2))))
  apply (isCompact_closedBall (0 : Mom 3) 1).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro p hp
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  have hn : 1 < ‖p‖ := lt_of_not_ge h
  have hs : 1 ≤ ‖p‖ ^ 2 := by
    nlinarith [sq_nonneg (‖p‖ - 1)]
  have hz : max 0 (1 - ‖p‖ ^ 2) = 0 := max_eq_left (by linarith)
  exact hp hz

private lemma integral_neg_part_interval :
    (∫ r : ℝ in (0 : ℝ)..1, r ^ 2 * (1 - r ^ 2)) = 2 / 15 := by
  have hd (r : ℝ) :
      HasDerivAt (fun x : ℝ => x ^ 3 / 3 - x ^ 5 / 5)
        (r ^ 2 * (1 - r ^ 2)) r := by
    convert
      (((hasDerivAt_id r).pow 3).div_const 3).sub
        (((hasDerivAt_id r).pow 5).div_const 5) using 1 <;>
      norm_num <;> (try funext x) <;>
      (try simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq]) <;> ring
  have hi : IntervalIntegrable (fun r : ℝ => r ^ 2 * (1 - r ^ 2)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) hi
  norm_num at h
  exact h

private lemma integral_neg_part_haar :
    (∫ p : Mom 3, max 0 (1 - ‖p‖ ^ 2)) =
      3 * (Real.pi * 4 / 3) *
        ∫ r : ℝ in Ioi 0, r ^ 2 * max 0 (1 - r ^ 2) := by
  have hb : volume.real (Metric.ball (0 : Mom 3) 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp only [one_pow, mul_one, max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
      ENNReal.ofReal_one, one_mul]
    exact ENNReal.toReal_ofReal (by positivity)
  rw [integral_fun_norm_addHaar (volume : Measure (Mom 3))
    (fun r : ℝ => max 0 (1 - r ^ 2))]
  norm_num [finrank_euclideanSpace_fin, hb, nsmul_eq_mul, smul_eq_mul] <;> ring

private lemma integral_neg_part_radial :
    (∫ p : Mom 3, max 0 (1 - ‖p‖ ^ 2)) =
      4 * Real.pi * ∫ r : ℝ in (0 : ℝ)..1, r ^ 2 * (1 - r ^ 2) := by
  have hr :
      (∫ r : ℝ in Ioi 0, r ^ 2 * max 0 (1 - r ^ 2)) =
        ∫ r : ℝ in (0 : ℝ)..1, r ^ 2 * (1 - r ^ 2) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with r
    by_cases h0 : 0 < r
    · by_cases h1 : r ≤ 1
      · have hn : 0 ≤ 1 - r ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0 ≤ 1 + r)]
        rw [Set.indicator_of_mem (show r ∈ Ioi (0 : ℝ) from h0),
          Set.indicator_of_mem (show r ∈ Ioc (0 : ℝ) 1 from ⟨h0, h1⟩),
          max_eq_right hn]
      · have hn : 1 - r ^ 2 ≤ 0 := by
          have h1' : 1 < r := lt_of_not_ge h1
          nlinarith [sq_nonneg (r - 1)]
        rw [Set.indicator_of_mem (show r ∈ Ioi (0 : ℝ) from h0),
          Set.indicator_of_notMem (show r ∉ Ioc (0 : ℝ) 1 from fun h => h1 h.2),
          max_eq_left hn, mul_zero]
    · rw [Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from h0),
        Set.indicator_of_notMem (show r ∉ Ioc (0 : ℝ) 1 from fun h => h0 h.1)]
  rw [integral_neg_part_haar, hr]
  ring

private lemma integral_neg_part_value :
    (∫ p : Mom 3, max 0 (1 - ‖p‖ ^ 2)) = 8 * Real.pi / 15 := by
  rw [integral_neg_part_radial, integral_neg_part_interval]
  ring

/-- The integral of the negative parts, `2 ∫ (1 - |p|²)₊ dp = 16 π / 15`. -/
theorem integral_neg_parts (K : Mom 3) :
    Integrable (fun p : Mom 3 => max 0 (1 - ‖p‖ ^ 2) + max 0 (1 - ‖p + K‖ ^ 2)) ∧
      ∫ p : Mom 3, (max 0 (1 - ‖p‖ ^ 2) + max 0 (1 - ‖p + K‖ ^ 2)) = 16 * Real.pi / 15 := by
  have hi := integrable_neg_part
  have ht : Integrable (fun p : Mom 3 => max 0 (1 - ‖p + K‖ ^ 2)) :=
    hi.comp_add_right K
  refine ⟨hi.add ht, ?_⟩
  rw [integral_add hi ht]
  rw [integral_add_right_eq_self (fun p : Mom 3 => max 0 (1 - ‖p‖ ^ 2)) K]
  rw [integral_neg_part_value]
  ring

/-- For `|K| ≥ 2` two points inside the ball do not differ by `K`. -/
theorem not_both_inside (κ : ℝ) (h2 : 2 ≤ κ) (z : ℝ × ℝ)
    (hz : z ∈ dSet κ) : ¬ (z.1 < 1 ∧ z.2 < 1) := by
  change 0 < z.1 ∧ (z.2 - z.1 - κ ^ 2) ^ 2 < 4 * κ ^ 2 * z.1 at hz
  rcases hz with ⟨hA, hD⟩
  rintro ⟨ha, hb⟩
  have hk : 4 ≤ κ ^ 2 := by
    nlinarith [sq_nonneg (κ - 2)]
  have hp : 0 ≤ κ ^ 2 * (κ ^ 2 - 4) :=
    mul_nonneg (sq_nonneg κ) (sub_nonneg.mpr hk)
  have hq : 0 < κ ^ 2 * (2 - z.1 - z.2) :=
    mul_pos (by linarith) (by linarith)
  nlinarith [sq_nonneg (z.1 - z.2)]

private def exactInSlice (c A B : ℝ) : ℝ :=
  (c - A) * B - B ^ 2 / 2

private def radialPrimitiveLow (κ c r : ℝ) : ℝ :=
  8 * κ * (c - κ ^ 2) * r ^ 3 / 3 - 16 * κ * r ^ 5 / 5

private def radialPrimitiveHigh (κ c r : ℝ) : ℝ :=
  (2 * c * (1 - κ ^ 2) - 1 + κ ^ 4) * r ^ 2 / 2
    + 4 * κ * (c - κ ^ 2) * r ^ 3 / 3
    + (-2 * c - 2 + 8 * κ ^ 2) * r ^ 4 / 4
    - 8 * κ * r ^ 5 / 5 + r ^ 6 / 2

private lemma hasDerivAt_radialPrimitiveLow (κ c r : ℝ) :
    HasDerivAt (radialPrimitiveLow κ c)
      (2 * r *
        (exactInSlice c (r ^ 2) ((κ + r) ^ 2)
          - exactInSlice c (r ^ 2) ((κ - r) ^ 2))) r := by
  unfold radialPrimitiveLow
  convert
    ((((hasDerivAt_id r).pow 3).const_mul (8 * κ * (c - κ ^ 2))).div_const 3).sub
      ((((hasDerivAt_id r).pow 5).const_mul (16 * κ)).div_const 5) using 1 <;>
    norm_num [exactInSlice] <;> (try funext x) <;>
    (try simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq]) <;> ring

private lemma hasDerivAt_radialPrimitiveHigh (κ c r : ℝ) :
    HasDerivAt (radialPrimitiveHigh κ c)
      (2 * r *
        (exactInSlice c (r ^ 2) 1
          - exactInSlice c (r ^ 2) ((κ - r) ^ 2))) r := by
  unfold radialPrimitiveHigh
  have h1 :=
    (((hasDerivAt_id r).pow 2).const_mul
      (2 * c * (1 - κ ^ 2) - 1 + κ ^ 4)).div_const 2
  have h2 :=
    (((hasDerivAt_id r).pow 3).const_mul (4 * κ * (c - κ ^ 2))).div_const 3
  have h3 :=
    (((hasDerivAt_id r).pow 4).const_mul (-2 * c - 2 + 8 * κ ^ 2)).div_const 4
  have h4 := (((hasDerivAt_id r).pow 5).const_mul (8 * κ)).div_const 5
  have h5 := ((hasDerivAt_id r).pow 6).div_const 2
  convert (((h1.add h2).add h3).sub h4).add h5 using 1 <;>
    norm_num [exactInSlice] <;> (try funext x) <;>
    (try simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq]) <;> ring

private lemma integral_radialPrimitiveLow (κ c a b : ℝ) :
    (∫ r in a..b,
      2 * r *
        (exactInSlice c (r ^ 2) ((κ + r) ^ 2)
          - exactInSlice c (r ^ 2) ((κ - r) ^ 2))) =
      radialPrimitiveLow κ c b - radialPrimitiveLow κ c a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro r _
    exact hasDerivAt_radialPrimitiveLow κ c r
  · apply Continuous.intervalIntegrable
    unfold exactInSlice
    fun_prop

private lemma integral_radialPrimitiveHigh (κ c a b : ℝ) :
    (∫ r in a..b,
      2 * r *
        (exactInSlice c (r ^ 2) 1
          - exactInSlice c (r ^ 2) ((κ - r) ^ 2))) =
      radialPrimitiveHigh κ c b - radialPrimitiveHigh κ c a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro r _
    exact hasDerivAt_radialPrimitiveHigh κ c r
  · apply Continuous.intervalIntegrable
    unfold exactInSlice
    fun_prop

private def exactInClippedSlice (κ c A : ℝ) : ℝ :=
  exactInSlice c A (min 1 ((κ + √A) ^ 2))
    - exactInSlice c A (min 1 ((κ - √A) ^ 2))

private def clippedRadial (κ c r : ℝ) : ℝ :=
  2 * r *
    (exactInSlice c (r ^ 2) (min 1 ((κ + r) ^ 2))
      - exactInSlice c (r ^ 2) (min 1 ((κ - r) ^ 2)))

private lemma integral_exactInClippedSlice (κ c : ℝ) :
    (∫ A : ℝ in (0 : ℝ)..1, exactInClippedSlice κ c A) =
      ∫ r : ℝ in (0 : ℝ)..1, clippedRadial κ c r := by
  have hc : Continuous (exactInClippedSlice κ c) := by
    unfold exactInClippedSlice exactInSlice
    fun_prop
  have hd (r : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    convert (hasDerivAt_id r).pow 2 using 1 <;>
      norm_num <;> (try funext x) <;>
      simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq] <;> ring
  have hs :
      (∫ r : ℝ in (0 : ℝ)..1, exactInClippedSlice κ c (r ^ 2) * (2 * r)) =
        ∫ A : ℝ in (0 : ℝ)..1, exactInClippedSlice κ c A := by
    simpa using
      (intervalIntegral.integral_comp_mul_deriv'
        (a := (0 : ℝ)) (b := 1)
        (f := fun r : ℝ => r ^ 2) (f' := fun r : ℝ => 2 * r)
        (g := exactInClippedSlice κ c)
        (fun r _ => hd r) (by fun_prop) hc.continuousOn)
  rw [← hs]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
  dsimp only [exactInClippedSlice, clippedRadial]
  simp only [Real.sqrt_sq hr.1]
  ring

private lemma exactIn_sq_le_one {x : ℝ} (hlo : -1 ≤ x) (hhi : x ≤ 1) :
    x ^ 2 ≤ 1 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (by linarith : 0 ≤ 1 + x)]

private lemma exactIn_one_le_sq {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ x ^ 2 := by
  nlinarith [sq_nonneg (x - 1)]

private lemma clippedRadial_low (κ c r : ℝ)
    (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 - κ) :
    clippedRadial κ c r =
      2 * r *
        (exactInSlice c (r ^ 2) ((κ + r) ^ 2)
          - exactInSlice c (r ^ 2) ((κ - r) ^ 2)) := by
  have hu : (κ + r) ^ 2 ≤ 1 :=
    exactIn_sq_le_one (by linarith) (by linarith)
  have hl : (κ - r) ^ 2 ≤ 1 :=
    exactIn_sq_le_one (by linarith) (by linarith)
  simp only [clippedRadial, min_eq_right hu, min_eq_right hl]

private lemma clippedRadial_high (κ c r : ℝ)
    (hu : 1 ≤ κ + r) (hl : -1 ≤ κ - r) (hr : κ - r ≤ 1) :
    clippedRadial κ c r =
      2 * r *
        (exactInSlice c (r ^ 2) 1
          - exactInSlice c (r ^ 2) ((κ - r) ^ 2)) := by
  have hu2 : 1 ≤ (κ + r) ^ 2 := exactIn_one_le_sq hu
  have hl2 : (κ - r) ^ 2 ≤ 1 := exactIn_sq_le_one hl hr
  simp only [clippedRadial, min_eq_left hu2, min_eq_right hl2]

private lemma clippedRadial_zero (κ c r : ℝ)
    (hu : 1 ≤ κ + r) (hl : 1 ≤ κ - r) :
    clippedRadial κ c r = 0 := by
  have hu2 : 1 ≤ (κ + r) ^ 2 := exactIn_one_le_sq hu
  have hl2 : 1 ≤ (κ - r) ^ 2 := exactIn_one_le_sq hl
  simp only [clippedRadial, min_eq_left hu2, min_eq_left hl2, sub_self, mul_zero]

private lemma integral_clippedRadial (κ c : ℝ) (h0 : 0 < κ) (h2 : κ ≤ 2) :
    (∫ r : ℝ in (0 : ℝ)..1, clippedRadial κ c r) =
      if κ ≤ 1 then
        (∫ r : ℝ in (0 : ℝ)..(1 - κ),
          2 * r *
            (exactInSlice c (r ^ 2) ((κ + r) ^ 2)
              - exactInSlice c (r ^ 2) ((κ - r) ^ 2)))
          + (∫ r : ℝ in (1 - κ)..1,
              2 * r *
                (exactInSlice c (r ^ 2) 1
                  - exactInSlice c (r ^ 2) ((κ - r) ^ 2)))
      else
        ∫ r : ℝ in (κ - 1)..1,
          2 * r *
            (exactInSlice c (r ^ 2) 1
              - exactInSlice c (r ^ 2) ((κ - r) ^ 2)) := by
  have hi (a b : ℝ) : IntervalIntegrable (clippedRadial κ c) volume a b := by
    apply Continuous.intervalIntegrable
    unfold clippedRadial exactInSlice
    fun_prop
  by_cases hk1 : κ ≤ 1
  · rw [if_pos hk1,
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 - κ)) (hi (1 - κ) 1)]
    congr 1
    · apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 1 - κ)] at hr
      exact clippedRadial_low κ c r h0.le hk1 hr.1 hr.2
    · apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le (by linarith : 1 - κ ≤ (1 : ℝ))] at hr
      apply clippedRadial_high <;> linarith [hr.1, hr.2]
  · have hk : 1 < κ := lt_of_not_ge hk1
    rw [if_neg hk1,
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (κ - 1)) (hi (κ - 1) 1)]
    have hz : (∫ r : ℝ in (0 : ℝ)..(κ - 1), clippedRadial κ c r) = 0 := by
      calc
        _ = ∫ r : ℝ in (0 : ℝ)..(κ - 1), (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro r hr
          rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ κ - 1)] at hr
          apply clippedRadial_zero <;> linarith [hr.1, hr.2]
        _ = 0 := by simp
    rw [hz, zero_add]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (by linarith : κ - 1 ≤ (1 : ℝ))] at hr
    apply clippedRadial_high <;> linarith [hr.1, hr.2]

private lemma exactIn_clipped_le (κ A : ℝ) (hk : 0 ≤ κ) :
    min 1 ((κ - √A) ^ 2) ≤ min 1 ((κ + √A) ^ 2) := by
  have hs : (κ - √A) ^ 2 ≤ (κ + √A) ^ 2 := by
    nlinarith [mul_nonneg hk (Real.sqrt_nonneg A)]
  exact le_min (min_le_left _ _) ((min_le_right _ _).trans hs)

private lemma exactInClippedSlice_nonneg (κ c A : ℝ)
    (hk : 0 ≤ κ) (hc : 2 ≤ c) (hA : A ≤ 1) :
    0 ≤ exactInClippedSlice κ c A := by
  let l : ℝ := min 1 ((κ - √A) ^ 2)
  let u : ℝ := min 1 ((κ + √A) ^ 2)
  have hlu : l ≤ u := exactIn_clipped_le κ A hk
  have hl : l ≤ 1 := min_le_left _ _
  have hu : u ≤ 1 := min_le_left _ _
  change 0 ≤ exactInSlice c A u - exactInSlice c A l
  calc
    0 ≤ (u - l) * (c - A - (u + l) / 2) :=
      mul_nonneg (sub_nonneg.mpr hlu) (by linarith)
    _ = exactInSlice c A u - exactInSlice c A l := by
      dsimp [exactInSlice]
      ring

private lemma lintegral_exactInSlice (c A l u : ℝ)
    (hlu : l ≤ u) (hA : A ≤ 1) (hu : u ≤ 1) (hc : 2 ≤ c) :
    (∫⁻ B : ℝ in Ioc l u, ENNReal.ofReal (c - A - B)) =
      ENNReal.ofReal (exactInSlice c A u - exactInSlice c A l) := by
  have hi : IntervalIntegrable (fun B : ℝ => c - A - B) volume l u := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hnonneg :
      0 ≤ᵐ[volume.restrict (Ioc l u)] (fun B : ℝ => c - A - B) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with B hB
    change 0 ≤ c - A - B
    linarith [hB.2]
  have hd (B : ℝ) : HasDerivAt (exactInSlice c A) (c - A - B) B := by
    unfold exactInSlice
    convert
      ((hasDerivAt_id B).const_mul (c - A)).sub
        (((hasDerivAt_id B).pow 2).div_const 2) using 1 <;>
      norm_num <;> (try funext x) <;>
      simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq] <;> ring
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hnonneg]
  congr 1
  rw [← intervalIntegral.integral_of_le hlu]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun B _ => hd B) hi

private lemma exactIn_sq_interval (x s : ℝ) (hs : 0 ≤ s) :
    x ^ 2 < s ^ 2 ↔ -s < x ∧ x < s := by
  constructor
  · intro h
    constructor
    · by_contra hh
      have hx : x ≤ -s := le_of_not_gt hh
      have hp : 0 ≤ (-s - x) * (s - x) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    · by_contra hh
      have hx : s ≤ x := le_of_not_gt hh
      have hp : 0 ≤ (x - s) * (x + s) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
  · rintro ⟨hl, hu⟩
    have hp : 0 < (x + s) * (s - x) :=
      mul_pos (by linarith) (by linarith)
    nlinarith

private lemma exactIn_discriminant (κ A B : ℝ) (hk : 0 < κ) (hA : 0 ≤ A) :
    (B - A - κ ^ 2) ^ 2 < 4 * κ ^ 2 * A ↔
      (κ - √A) ^ 2 < B ∧ B < (κ + √A) ^ 2 := by
  have hs : 0 ≤ 2 * κ * √A := by positivity
  have hsq : 4 * κ ^ 2 * A = (2 * κ * √A) ^ 2 := by
    calc
      _ = 4 * κ ^ 2 * (√A) ^ 2 := by rw [Real.sq_sqrt hA]
      _ = _ := by ring
  rw [hsq, exactIn_sq_interval _ _ hs]
  have ht : (√A) ^ 2 = A := Real.sq_sqrt hA
  constructor
  · rintro ⟨hl, hu⟩
    constructor <;> nlinarith [ht]
  · rintro ⟨hl, hu⟩
    constructor <;> nlinarith [ht]

private lemma exactIn_mem_clipped (l u B : ℝ) :
    B ∈ Ioo (min 1 l) (min 1 u) ↔ l < B ∧ B < 1 ∧ B < u := by
  constructor
  · rintro ⟨hl, hu⟩
    have hb : B < 1 := hu.trans_le (min_le_left _ _)
    have hbu : B < u := hu.trans_le (min_le_right _ _)
    have hlB : l < B := by
      by_cases h : l ≤ 1
      · simpa only [min_eq_right h] using hl
      · have h' : 1 ≤ l := le_of_not_ge h
        rw [min_eq_left h'] at hl
        linarith
    exact ⟨hlB, hb, hbu⟩
  · rintro ⟨hl, h1, hu⟩
    exact ⟨lt_of_le_of_lt (min_le_right 1 l) hl, lt_min h1 hu⟩

private lemma lintegral_both_inside_fubini (κ : ℝ) (h0 : 0 < κ) :
    ∫⁻ z in dSet κ,
        ENNReal.ofReal (if z.1 < 1 ∧ z.2 < 1 then 2 - z.1 - z.2 + theta0 * κ ^ 2 else 0)
      = ∫⁻ A : ℝ in Ioc (0 : ℝ) 1,
          ∫⁻ B : ℝ in
              Ioc (min 1 ((κ - √A) ^ 2)) (min 1 ((κ + √A) ^ 2)),
            ENNReal.ofReal ((2 + theta0 * κ ^ 2) - A - B) := by
  classical
  have hD : MeasurableSet (dSet κ) := by
    change MeasurableSet
      ({z : ℝ × ℝ | 0 < z.1} ∩
        {z : ℝ × ℝ | (z.2 - z.1 - κ ^ 2) ^ 2 < 4 * κ ^ 2 * z.1})
    exact ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt (by fun_prop) (by fun_prop))).measurableSet
  have hinside : MeasurableSet {z : ℝ × ℝ | z.1 < 1 ∧ z.2 < 1} := by
    exact ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_snd continuous_const)).measurableSet
  let f : ℝ × ℝ → ℝ≥0∞ := fun z =>
    if z ∈ dSet κ ∧ (z.1 < 1 ∧ z.2 < 1) then
      ENNReal.ofReal ((2 + theta0 * κ ^ 2) - z.1 - z.2)
    else 0
  have hf : Measurable f := by
    dsimp only [f]
    apply Measurable.ite (hD.inter hinside)
    · fun_prop
    · exact measurable_const
  have hcond (A B : ℝ) (ha : A ∈ Ioo (0 : ℝ) 1) :
      ((A, B) ∈ dSet κ ∧ (A < 1 ∧ B < 1)) ↔
        B ∈ Ioo (min 1 ((κ - √A) ^ 2)) (min 1 ((κ + √A) ^ 2)) := by
    rw [exactIn_mem_clipped]
    constructor
    · rintro ⟨hz, hAB⟩
      have hq : (B - A - κ ^ 2) ^ 2 < 4 * κ ^ 2 * A := hz.2
      obtain ⟨hl, hu⟩ := (exactIn_discriminant κ A B h0 ha.1.le).mp hq
      exact ⟨hl, hAB.2, hu⟩
    · rintro ⟨hl, hB, hu⟩
      have hq := (exactIn_discriminant κ A B h0 ha.1.le).mpr ⟨hl, hu⟩
      exact ⟨⟨ha.1, hq⟩, ⟨ha.2, hB⟩⟩
  calc
    _ = ∫⁻ z : ℝ × ℝ, f z := by
      rw [← lintegral_indicator hD]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ dSet κ
      · rw [Set.indicator_of_mem hz]
        by_cases hin : z.1 < 1 ∧ z.2 < 1
        · dsimp only [f]
          rw [if_pos hin, if_pos ⟨hz, hin⟩]
          congr 1
          ring
        · simp [f, hz, hin]
      · simp [f, hz]
    _ = ∫⁻ A : ℝ, ∫⁻ B : ℝ, f (A, B) := by
      exact lintegral_prod f hf.aemeasurable
    _ = ∫⁻ A : ℝ in Ioo (0 : ℝ) 1,
        ∫⁻ B : ℝ in
            Ioo (min 1 ((κ - √A) ^ 2)) (min 1 ((κ + √A) ^ 2)),
          ENNReal.ofReal ((2 + theta0 * κ ^ 2) - A - B) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro A
      by_cases ha : A ∈ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem ha]
        rw [← lintegral_indicator measurableSet_Ioo]
        apply lintegral_congr
        intro B
        dsimp only [f]
        by_cases hb :
            B ∈ Ioo (min 1 ((κ - √A) ^ 2)) (min 1 ((κ + √A) ^ 2))
        · have hh := (hcond A B ha).mpr hb
          rw [if_pos hh, Set.indicator_of_mem hb]
        · have hh : ¬ ((A, B) ∈ dSet κ ∧ (A < 1 ∧ B < 1)) :=
            fun hh => hb ((hcond A B ha).mp hh)
          rw [if_neg hh, Set.indicator_of_notMem hb]
      · rw [Set.indicator_of_notMem ha]
        have hz (B : ℝ) : f (A, B) = 0 := by
          have hn : ¬ ((A, B) ∈ dSet κ ∧ (A < 1 ∧ B < 1)) := by
            rintro ⟨hDAB, hAB⟩
            exact ha ⟨hDAB.1, hAB.1⟩
          exact if_neg hn
        simp only [hz, lintegral_zero]
    _ = _ := by
      simp only [restrict_Ioo_eq_restrict_Ioc]

private lemma lintegral_both_inside_sqrt (κ : ℝ) (h0 : 0 < κ) :
    ∫⁻ z in dSet κ,
        ENNReal.ofReal (if z.1 < 1 ∧ z.2 < 1 then 2 - z.1 - z.2 + theta0 * κ ^ 2 else 0)
      = ENNReal.ofReal
          (∫ A : ℝ in (0 : ℝ)..1, exactInClippedSlice κ (2 + theta0 * κ ^ 2) A) := by
  have hc : 2 ≤ 2 + theta0 * κ ^ 2 := by
    have ht : 0 ≤ theta0 := by norm_num [theta0]
    linarith [mul_nonneg ht (sq_nonneg κ)]
  have hi :
      IntervalIntegrable (exactInClippedSlice κ (2 + theta0 * κ ^ 2)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold exactInClippedSlice exactInSlice
    fun_prop
  have hn :
      0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        exactInClippedSlice κ (2 + theta0 * κ ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with A hA
    exact exactInClippedSlice_nonneg κ (2 + theta0 * κ ^ 2) A h0.le hc hA.2
  rw [lintegral_both_inside_fubini κ h0]
  calc
    _ = ∫⁻ A : ℝ in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (exactInClippedSlice κ (2 + theta0 * κ ^ 2) A) := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro A hA
      exact lintegral_exactInSlice (2 + theta0 * κ ^ 2) A
        (min 1 ((κ - √A) ^ 2)) (min 1 ((κ + √A) ^ 2))
        (exactIn_clipped_le κ A h0.le) hA.2 (min_le_left _ _) hc
    _ = ENNReal.ofReal
        (∫ A : ℝ in Ioc (0 : ℝ) 1, exactInClippedSlice κ (2 + theta0 * κ ^ 2) A) :=
      (ofReal_integral_eq_lintegral_ofReal hi.1 hn).symm
    _ = _ := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

private lemma lintegral_both_inside_slices (κ : ℝ) (h0 : 0 < κ) (h2 : κ ≤ 2) :
    ∫⁻ z in dSet κ,
        ENNReal.ofReal (if z.1 < 1 ∧ z.2 < 1 then 2 - z.1 - z.2 + theta0 * κ ^ 2 else 0)
      = ENNReal.ofReal
          (if κ ≤ 1 then
            (∫ r : ℝ in (0 : ℝ)..(1 - κ),
              2 * r *
                (exactInSlice (2 + theta0 * κ ^ 2) (r ^ 2) ((κ + r) ^ 2)
                  - exactInSlice (2 + theta0 * κ ^ 2) (r ^ 2) ((κ - r) ^ 2)))
              + (∫ r : ℝ in (1 - κ)..1,
                  2 * r *
                    (exactInSlice (2 + theta0 * κ ^ 2) (r ^ 2) 1
                      - exactInSlice (2 + theta0 * κ ^ 2) (r ^ 2) ((κ - r) ^ 2)))
          else
            ∫ r : ℝ in (κ - 1)..1,
              2 * r *
                (exactInSlice (2 + theta0 * κ ^ 2) (r ^ 2) 1
                  - exactInSlice (2 + theta0 * κ ^ 2) (r ^ 2) ((κ - r) ^ 2))) := by
  rw [lintegral_both_inside_sqrt κ h0, integral_exactInClippedSlice,
    integral_clippedRadial κ (2 + theta0 * κ ^ 2) h0 h2]

private lemma lintegral_both_inside_expanded (κ : ℝ) (h0 : 0 < κ) (h2 : κ ≤ 2) :
    ∫⁻ z in dSet κ,
        ENNReal.ofReal (if z.1 < 1 ∧ z.2 < 1 then 2 - z.1 - z.2 + theta0 * κ ^ 2 else 0)
      = ENNReal.ofReal
          (32 * κ / 15 - 8 * κ ^ 3 / 3 + 4 * κ ^ 4 / 3 - κ ^ 6 / 15
            + theta0 * (8 * κ ^ 3 / 3 - 2 * κ ^ 4 + κ ^ 6 / 6)) := by
  rw [lintegral_both_inside_slices κ h0 h2]
  congr 1
  split_ifs with hk
  · rw [integral_radialPrimitiveLow, integral_radialPrimitiveHigh]
    dsimp [radialPrimitiveLow, radialPrimitiveHigh]
    ring
  · rw [integral_radialPrimitiveHigh]
    dsimp [radialPrimitiveHigh]
    ring

/-- The integral over the pairs with both points inside the ball. -/
theorem lintegral_both_inside (κ : ℝ) (h0 : 0 < κ) (h2 : κ ≤ 2) :
    ∫⁻ z in dSet κ,
        ENNReal.ofReal (if z.1 < 1 ∧ z.2 < 1 then 2 - z.1 - z.2 + theta0 * κ ^ 2 else 0)
      = ENNReal.ofReal
          (32 * κ / 15 - κ ^ 3 * (652 / 375 - 956 / 1500 * κ + 52 / 6000 * κ ^ 3)) := by
  rw [lintegral_both_inside_expanded κ h0 h2]
  congr 1
  norm_num [theta0] <;> ring

end HubbardFerro.Cert3D
