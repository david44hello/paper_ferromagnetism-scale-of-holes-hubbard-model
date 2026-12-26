-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.TwoRadii
public import HubbardFerro.Cert3D.ExactIn

/-! # The exact part of the integral -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set
open scoped ENNReal

/-- The function on the pairs with both points inside the ball is not negative. -/
private theorem inside_nonneg (κ : ℝ) (z : ℝ × ℝ) :
    (0 : ℝ) ≤ if z.1 < 1 ∧ z.2 < 1 then 2 - z.1 - z.2 + theta0 * κ ^ 2 else 0 := by
  have ht : (0 : ℝ) ≤ theta0 * κ ^ 2 := mul_nonneg (by norm_num [theta0]) (sq_nonneg κ)
  by_cases h : z.1 < 1 ∧ z.2 < 1
  · rw [if_pos h]
    linarith [h.1, h.2]
  · rw [if_neg h]

private theorem inside_measurable (κ : ℝ) :
    Measurable (fun z : ℝ × ℝ => if z.1 < 1 ∧ z.2 < 1 then 2 - z.1 - z.2 + theta0 * κ ^ 2 else (0 : ℝ)) := by
  have h1 : MeasurableSet {z : ℝ × ℝ | z.1 < 1} := measurableSet_lt measurable_fst measurable_const
  have h2 : MeasurableSet {z : ℝ × ℝ | z.2 < 1} := measurableSet_lt measurable_snd measurable_const
  have hs : MeasurableSet {z : ℝ × ℝ | z.1 < 1 ∧ z.2 < 1} := by
    rw [Set.setOf_and]
    exact h1.inter h2
  have hf : Measurable (fun z : ℝ × ℝ => 2 - z.1 - z.2 + theta0 * κ ^ 2) := by fun_prop
  exact Measurable.ite hs hf measurable_const

private theorem measurableSet_dSet_aux (κ : ℝ) : MeasurableSet (dSet κ) := by
  have h1 : MeasurableSet {z : ℝ × ℝ | 0 < z.1} := measurableSet_lt measurable_const measurable_fst
  have hf : Measurable (fun z : ℝ × ℝ => (z.2 - z.1 - κ ^ 2) ^ 2) := by fun_prop
  have hg : Measurable (fun z : ℝ × ℝ => 4 * κ ^ 2 * z.1) := by fun_prop
  have h2 : MeasurableSet {z : ℝ × ℝ | (z.2 - z.1 - κ ^ 2) ^ 2 < 4 * κ ^ 2 * z.1} := measurableSet_lt hf hg
  unfold dSet
  rw [Set.setOf_and]
  exact h1.inter h2

/-- The exact value for `κ ≤ 2` is not negative. -/
private theorem exact_nonneg (κ : ℝ) (h0 : 0 < κ) (h2 : κ ≤ 2) :
    0 ≤ 32 * κ / 15 - κ ^ 3 * (652 / 375 - 956 / 1500 * κ + 52 / 6000 * κ ^ 3) := by
  have e : 32 * κ / 15 - κ ^ 3 * (652 / 375 - 956 / 1500 * κ + 52 / 6000 * κ ^ 3)
      = κ * (κ - 2) ^ 2 * (16 + 16 * κ - 26 / 25 * κ ^ 2 - 13 / 50 * κ ^ 3) / 30 := by ring
  have h3 : κ ^ 2 ≤ 2 * κ := by nlinarith
  have h4 : κ ^ 3 ≤ 4 * κ := by
    have h5 : κ * κ ^ 2 ≤ κ * (2 * κ) := mul_le_mul_of_nonneg_left h3 h0.le
    have h6 : κ ^ 3 = κ * κ ^ 2 := by ring
    have h7 : κ * (2 * κ) = 2 * κ ^ 2 := by ring
    linarith
  have hf : 0 ≤ 16 + 16 * κ - 26 / 25 * κ ^ 2 - 13 / 50 * κ ^ 3 := by linarith
  rw [e]
  exact div_nonneg (mul_nonneg (mul_nonneg h0.le (sq_nonneg _)) hf) (by norm_num)

private theorem sub_aux (a b c d : ℝ) (h : a * b = d) : a * (b - c) = d - a * c := by
  rw [mul_sub, h]

private theorem const_aux (κ : ℝ) (h0 : 0 < κ) :
    Real.pi / (2 * κ) * (32 * κ / 15) = 16 * Real.pi / 15 := by
  have hk : κ * κ⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  calc Real.pi / (2 * κ) * (32 * κ / 15) = 16 * Real.pi / 15 * (κ * κ⁻¹) := by
        rw [div_eq_mul_inv Real.pi, mul_inv]
        ring
    _ = 16 * Real.pi / 15 := by rw [hk, mul_one]

/-- The integral over the pairs with both points inside the ball, for every `κ > 0`. -/
private theorem lintegral_inside (κ : ℝ) (h0 : 0 < κ) :
    ∃ c : ℝ, 0 ≤ c ∧
      (∫⁻ z in dSet κ, ENNReal.ofReal (if z.1 < 1 ∧ z.2 < 1 then 2 - z.1 - z.2 + theta0 * κ ^ 2 else 0)
        = ENNReal.ofReal c) ∧
      Real.pi / (2 * κ) * c = 16 * Real.pi / 15 - Real.pi / (2 * κ) * pInt κ := by
  have hk := const_aux κ h0
  by_cases h2 : κ ≤ 2
  · refine ⟨32 * κ / 15 - κ ^ 3 * (652 / 375 - 956 / 1500 * κ + 52 / 6000 * κ ^ 3),
      exact_nonneg κ h0 h2, lintegral_both_inside κ h0 h2, ?_⟩
    have hp : pInt κ = κ ^ 3 * (652 / 375 - 956 / 1500 * κ + 52 / 6000 * κ ^ 3) := by
      unfold pInt
      rw [if_pos h2]
    rw [hp]
    exact sub_aux _ _ _ _ hk
  · have hp : pInt κ = 32 * κ / 15 := by
      unfold pInt
      rw [if_neg h2]
    refine ⟨0, le_rfl, ?_, ?_⟩
    · have hz : ∀ z ∈ dSet κ,
          ENNReal.ofReal (if z.1 < 1 ∧ z.2 < 1 then 2 - z.1 - z.2 + theta0 * κ ^ 2 else 0) = 0 := by
        intro z hz
        rw [if_neg (not_both_inside κ (not_le.mp h2).le z hz), ENNReal.ofReal_zero]
      calc ∫⁻ z in dSet κ, ENNReal.ofReal (if z.1 < 1 ∧ z.2 < 1 then 2 - z.1 - z.2 + theta0 * κ ^ 2 else 0)
          = ∫⁻ _ in dSet κ, (0 : ℝ≥0∞) :=
            setLIntegral_congr_fun (measurableSet_dSet_aux κ) (fun z hzm => hz z hzm)
        _ = ENNReal.ofReal 0 := by simp
    · rw [hp, hk, mul_zero, sub_self]

/-- The integral of a nonnegative function of the two squared radii. -/
private theorem integral_radii (F : ℝ × ℝ → ℝ) (hF : Measurable F) (h0 : ∀ z, 0 ≤ F z) (K : Mom 3) (hK : K ≠ 0)
    (c : ℝ) (hc : 0 ≤ c) (h : ∫⁻ z in dSet ‖K‖, ENNReal.ofReal (F z) = ENNReal.ofReal c) :
    Integrable (fun p : Mom 3 => F (‖p‖ ^ 2, ‖p + K‖ ^ 2)) ∧
      ∫ p : Mom 3, F (‖p‖ ^ 2, ‖p + K‖ ^ 2) = Real.pi / (2 * ‖K‖) * c := by
  have hpos : 0 ≤ Real.pi / (2 * ‖K‖) :=
    div_nonneg Real.pi_pos.le (mul_nonneg (by norm_num) (norm_nonneg K))
  have hl : ∫⁻ p : Mom 3, ENNReal.ofReal (F (‖p‖ ^ 2, ‖p + K‖ ^ 2))
      = ENNReal.ofReal (Real.pi / (2 * ‖K‖) * c) := by
    calc ∫⁻ p : Mom 3, ENNReal.ofReal (F (‖p‖ ^ 2, ‖p + K‖ ^ 2))
        = ENNReal.ofReal (Real.pi / (2 * ‖K‖)) * ∫⁻ z in dSet ‖K‖, ENNReal.ofReal (F z) :=
          two_radii (fun z => ENNReal.ofReal (F z)) hF.ennreal_ofReal K hK
      _ = ENNReal.ofReal (Real.pi / (2 * ‖K‖) * c) := by rw [h, ← ENNReal.ofReal_mul hpos]
  have hg : Measurable (fun p : Mom 3 => (‖p‖ ^ 2, ‖p + K‖ ^ 2)) := by
    have hgc : Continuous (fun p : Mom 3 => (‖p‖ ^ 2, ‖p + K‖ ^ 2)) := by fun_prop
    exact hgc.measurable
  have hm : Measurable (fun p : Mom 3 => F (‖p‖ ^ 2, ‖p + K‖ ^ 2)) := hF.comp hg
  have hn : 0 ≤ᵐ[volume] (fun p : Mom 3 => F (‖p‖ ^ 2, ‖p + K‖ ^ 2)) :=
    Filter.Eventually.of_forall fun p => h0 (‖p‖ ^ 2, ‖p + K‖ ^ 2)
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩, ?_⟩
  · exact hl.trans_lt ENNReal.ofReal_lt_top
  · exact (integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable).trans
      ((congrArg ENNReal.toReal hl).trans (ENNReal.toReal_ofReal (mul_nonneg hpos hc)))

private theorem pPart_eq (A B k : ℝ) :
    pPart A B k = (max 0 (1 - A) + max 0 (1 - B))
      - (if A < 1 ∧ B < 1 then 2 - A - B + theta0 * k else 0) := by
  unfold pPart
  by_cases h : A < 1 ∧ B < 1
  · have hA : max 0 (1 - A) = 1 - A := max_eq_right (by linarith [h.1])
    have hB : max 0 (1 - B) = 1 - B := max_eq_right (by linarith [h.2])
    rw [if_pos h, if_pos h, hA, hB]
    ring
  · rw [if_neg h, if_neg h, sub_zero]

/-- The integral of `pPart`. -/
theorem integral_pPart (K : Mom 3) (hK : K ≠ 0) :
    Integrable (fun p : Mom 3 => pPart (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)) ∧
      ∫ p : Mom 3, pPart (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) = Real.pi / (2 * ‖K‖) * pInt ‖K‖ := by
  obtain ⟨c, hc, hint, hval⟩ := lintegral_inside ‖K‖ (norm_pos_iff.mpr hK)
  obtain ⟨hmi, hmv⟩ := integral_neg_parts K
  have hq := integral_radii
    (fun z : ℝ × ℝ => if z.1 < 1 ∧ z.2 < 1 then 2 - z.1 - z.2 + theta0 * ‖K‖ ^ 2 else (0 : ℝ))
    (inside_measurable ‖K‖) (fun z => inside_nonneg ‖K‖ z) K hK c hc hint
  have hqi : Integrable (fun p : Mom 3 =>
      if ‖p‖ ^ 2 < 1 ∧ ‖p + K‖ ^ 2 < 1 then 2 - ‖p‖ ^ 2 - ‖p + K‖ ^ 2 + theta0 * ‖K‖ ^ 2 else (0 : ℝ)) := hq.1
  have hqv : ∫ p : Mom 3,
      (if ‖p‖ ^ 2 < 1 ∧ ‖p + K‖ ^ 2 < 1 then 2 - ‖p‖ ^ 2 - ‖p + K‖ ^ 2 + theta0 * ‖K‖ ^ 2 else (0 : ℝ))
        = Real.pi / (2 * ‖K‖) * c := hq.2
  have he : (fun p : Mom 3 => pPart (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2))
      = fun p : Mom 3 => (max 0 (1 - ‖p‖ ^ 2) + max 0 (1 - ‖p + K‖ ^ 2))
        - (if ‖p‖ ^ 2 < 1 ∧ ‖p + K‖ ^ 2 < 1 then 2 - ‖p‖ ^ 2 - ‖p + K‖ ^ 2 + theta0 * ‖K‖ ^ 2 else (0 : ℝ)) :=
    funext fun p => pPart_eq (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)
  constructor
  · rw [he]
    exact hmi.sub hqi
  · rw [he, integral_sub hmi hqi, hmv, hqv, hval]
    exact sub_sub_cancel _ _

end HubbardFerro.Cert3D
