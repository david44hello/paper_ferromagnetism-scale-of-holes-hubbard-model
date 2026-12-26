-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! # An upper bound of `∫ b² / (4 U)` over a rectangle by the values at its corners

The function `(b, U) ↦ b² / (4 U)` is jointly convex for `U > 0`. So if `b` and `U` are bilinear on a rectangle up to an
error, then the integral is at most the area times the mean value of the corners. -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open MeasureTheory Set Finset
open scoped ENNReal

/-- Joint convexity of `b² / (4 u)`. -/
theorem sq_div_le_sum {ι : Type*} (s : Finset ι) (w b u : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hu : ∀ i ∈ s, 0 < u i) {β υ : ℝ} (hβ : |β| ≤ ∑ i ∈ s, w i * b i) (hυ : ∑ i ∈ s, w i * u i ≤ υ) :
    β ^ 2 / (4 * υ) ≤ ∑ i ∈ s, w i * (b i ^ 2 / (4 * u i)) := by
  -- some weight is positive, so the mean of `u` is positive
  have hex : ∃ j ∈ s, 0 < w j := by
    by_contra h
    have h' : ∀ i ∈ s, w i ≤ 0 := fun i hi => not_lt.mp (fun hlt => h ⟨i, hi, hlt⟩)
    have h0 : ∑ i ∈ s, w i ≤ 0 := Finset.sum_nonpos h'
    linarith
  obtain ⟨j, hj, hwj⟩ := hex
  have hnn : ∀ i ∈ s, 0 ≤ w i * u i := fun i hi => mul_nonneg (hw i hi) (hu i hi).le
  have hle : w j * u j ≤ ∑ i ∈ s, w i * u i :=
    Finset.single_le_sum (f := fun i => w i * u i) hnn hj
  have hUpos : 0 < ∑ i ∈ s, w i * u i := lt_of_lt_of_le (mul_pos hwj (hu j hj)) hle
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = ∑ i ∈ s, w i * u i := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ i ∈ s, w i * b i := ⟨_, rfl⟩
  rw [← hU] at hUpos hυ
  rw [← hB] at hβ
  have hsq : β ^ 2 ≤ B ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg β) hβ 2
    rwa [sq_abs] at h
  have h1 : β ^ 2 / (4 * υ) ≤ B ^ 2 / (4 * U) :=
    div_le_div₀ (sq_nonneg B) hsq (by linarith) (by linarith)
  -- the slope of the supporting plane
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, B = τ * U := ⟨B / U, (div_mul_cancel₀ B hUpos.ne').symm⟩
  have hsum : ∑ i ∈ s, w i * ((2 * τ * b i - τ ^ 2 * u i) / 4) = τ / 2 * B - τ ^ 2 / 4 * U := by
    rw [hB, hU, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have h2 : B ^ 2 / (4 * U) = τ / 2 * B - τ ^ 2 / 4 * U := by
    have h4U : 4 * U ≠ 0 := by linarith
    rw [div_eq_iff h4U, hτ]
    ring
  have h3 : ∑ i ∈ s, w i * ((2 * τ * b i - τ ^ 2 * u i) / 4) ≤ ∑ i ∈ s, w i * (b i ^ 2 / (4 * u i)) := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hui : 0 < u i := hu i hi
    have hpt : (2 * τ * b i - τ ^ 2 * u i) / 4 ≤ b i ^ 2 / (4 * u i) := by
      have h4 : (0 : ℝ) < 4 := by norm_num
      have h4u : 0 < 4 * u i := by linarith
      rw [div_le_div_iff₀ h4 h4u]
      nlinarith [sq_nonneg (b i - τ * u i)]
    exact mul_le_mul_of_nonneg_left hpt (hw i hi)
  calc β ^ 2 / (4 * υ) ≤ B ^ 2 / (4 * U) := h1
    _ = ∑ i ∈ s, w i * ((2 * τ * b i - τ ^ 2 * u i) / 4) := by rw [h2, hsum]
    _ ≤ ∑ i ∈ s, w i * (b i ^ 2 / (4 * u i)) := h3

/-- The bilinear function on `[a₀, a₁] × [b₀, b₁]` with the values `t₀₀, t₀₁, t₁₀, t₁₁` at the corners. -/
def bilin (a₀ a₁ b₀ b₁ t₀₀ t₀₁ t₁₀ t₁₁ A B : ℝ) : ℝ :=
  ((a₁ - A) * ((b₁ - B) * t₀₀ + (B - b₀) * t₀₁) + (A - a₀) * ((b₁ - B) * t₁₀ + (B - b₀) * t₁₁)) / ((a₁ - a₀) * (b₁ - b₀))

/-- The integral of the linear function that vanishes at the right end. -/
private lemma integral_right_sub {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ico a b, (b - x) = (b - a) ^ 2 / 2 := by
  have h1 : IntervalIntegrable (fun _ : ℝ => b) volume a b := continuous_const.intervalIntegrable a b
  have h2 : IntervalIntegrable (fun x : ℝ => x) volume a b := continuous_id.intervalIntegrable a b
  have e : ∫ x in a..b, (b - x) = (∫ _x in a..b, b) - ∫ x in a..b, x := intervalIntegral.integral_sub h1 h2
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, e,
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- The integral of the linear function that vanishes at the left end. -/
private lemma integral_sub_left {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ico a b, (x - a) = (b - a) ^ 2 / 2 := by
  have h1 : IntervalIntegrable (fun _ : ℝ => a) volume a b := continuous_const.intervalIntegrable a b
  have h2 : IntervalIntegrable (fun x : ℝ => x) volume a b := continuous_id.intervalIntegrable a b
  have e : ∫ x in a..b, (x - a) = (∫ x in a..b, x) - ∫ _x in a..b, a := intervalIntegral.integral_sub h2 h1
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, e,
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- A continuous function is integrable on a bounded rectangle. -/
private lemma integrable_rect (a₀ a₁ b₀ b₁ : ℝ) {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    Integrable g (volume.restrict (Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁)) := by
  have hK : IsCompact (Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁) := isCompact_Icc.prod isCompact_Icc
  have h1 : IntegrableOn g (Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁) volume := hg.continuousOn.integrableOn_compact hK
  have hsub : Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁ ⊆ Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁ :=
    Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self
  exact h1.mono_set hsub

/-- The integral of a product of two functions of one variable over a rectangle. -/
private lemma integral_rect_mul {a₀ a₁ b₀ b₁ p q : ℝ} (f h : ℝ → ℝ) (hf : ∫ x in Set.Ico a₀ a₁, f x = p)
    (hh : ∫ y in Set.Ico b₀ b₁, h y = q) :
    ∫ z in Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁, f z.1 * h z.2 = p * q := by
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul f h, hf, hh]

/-- The integral of a linear combination of four functions. -/
private lemma integral_four {α : Type*} [MeasurableSpace α] {μ : Measure α} {F₀ F₁ F₂ F₃ : α → ℝ}
    (h₀ : Integrable F₀ μ) (h₁ : Integrable F₁ μ) (h₂ : Integrable F₂ μ) (h₃ : Integrable F₃ μ) (c₀ c₁ c₂ c₃ : ℝ) :
    ∫ z, (c₀ * F₀ z + c₁ * F₁ z + c₂ * F₂ z + c₃ * F₃ z) ∂μ
      = c₀ * (∫ z, F₀ z ∂μ) + c₁ * (∫ z, F₁ z ∂μ) + c₂ * (∫ z, F₂ z ∂μ) + c₃ * (∫ z, F₃ z ∂μ) := by
  have k₀ : Integrable (fun z => c₀ * F₀ z) μ := h₀.const_mul c₀
  have k₁ : Integrable (fun z => c₁ * F₁ z) μ := h₁.const_mul c₁
  have k₂ : Integrable (fun z => c₂ * F₂ z) μ := h₂.const_mul c₂
  have k₃ : Integrable (fun z => c₃ * F₃ z) μ := h₃.const_mul c₃
  have k₀₁ : Integrable (fun z => c₀ * F₀ z + c₁ * F₁ z) μ := k₀.add k₁
  have k₀₂ : Integrable (fun z => c₀ * F₀ z + c₁ * F₁ z + c₂ * F₂ z) μ := k₀₁.add k₂
  have s₁ : ∫ z, (c₀ * F₀ z + c₁ * F₁ z) ∂μ = (∫ z, c₀ * F₀ z ∂μ) + ∫ z, c₁ * F₁ z ∂μ :=
    MeasureTheory.integral_add k₀ k₁
  have s₂ : ∫ z, (c₀ * F₀ z + c₁ * F₁ z + c₂ * F₂ z) ∂μ
      = (∫ z, (c₀ * F₀ z + c₁ * F₁ z) ∂μ) + ∫ z, c₂ * F₂ z ∂μ := MeasureTheory.integral_add k₀₁ k₂
  have s₃ : ∫ z, (c₀ * F₀ z + c₁ * F₁ z + c₂ * F₂ z + c₃ * F₃ z) ∂μ
      = (∫ z, (c₀ * F₀ z + c₁ * F₁ z + c₂ * F₂ z) ∂μ) + ∫ z, c₃ * F₃ z ∂μ := MeasureTheory.integral_add k₀₂ k₃
  have m₀ : ∫ z, c₀ * F₀ z ∂μ = c₀ * ∫ z, F₀ z ∂μ := MeasureTheory.integral_const_mul c₀ F₀
  have m₁ : ∫ z, c₁ * F₁ z ∂μ = c₁ * ∫ z, F₁ z ∂μ := MeasureTheory.integral_const_mul c₁ F₁
  have m₂ : ∫ z, c₂ * F₂ z ∂μ = c₂ * ∫ z, F₂ z ∂μ := MeasureTheory.integral_const_mul c₂ F₂
  have m₃ : ∫ z, c₃ * F₃ z ∂μ = c₃ * ∫ z, F₃ z ∂μ := MeasureTheory.integral_const_mul c₃ F₃
  linarith

/-- The bilinear function is continuous. -/
private lemma continuous_bilin (a₀ a₁ b₀ b₁ t₀₀ t₀₁ t₁₀ t₁₁ : ℝ) :
    Continuous (fun z : ℝ × ℝ => bilin a₀ a₁ b₀ b₁ t₀₀ t₀₁ t₁₀ t₁₁ z.1 z.2) := by
  unfold bilin
  refine Continuous.div_const ?_ _
  fun_prop

/-- The exact integral of a bilinear function over a rectangle. -/
private lemma integral_bilin {a₀ a₁ b₀ b₁ : ℝ} (t₀₀ t₀₁ t₁₀ t₁₁ : ℝ) (ha : a₀ < a₁) (hb : b₀ < b₁) :
    ∫ z in Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁, bilin a₀ a₁ b₀ b₁ t₀₀ t₀₁ t₁₀ t₁₁ z.1 z.2
      = (a₁ - a₀) * (b₁ - b₀) * (t₀₀ + t₀₁ + t₁₀ + t₁₁) / 4 := by
  have hD : (a₁ - a₀) * (b₁ - b₀) ≠ 0 := (mul_pos (sub_pos.2 ha) (sub_pos.2 hb)).ne'
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = ((a₁ - a₀) * (b₁ - b₀))⁻¹ := ⟨_, rfl⟩
  have he1 : (a₁ - a₀) * (b₁ - b₀) * e = 1 := by
    rw [he]
    exact mul_inv_cancel₀ hD
  have hG : ∀ z : ℝ × ℝ, bilin a₀ a₁ b₀ b₁ t₀₀ t₀₁ t₁₀ t₁₁ z.1 z.2
      = t₀₀ * e * ((a₁ - z.1) * (b₁ - z.2)) + t₀₁ * e * ((a₁ - z.1) * (z.2 - b₀))
        + t₁₀ * e * ((z.1 - a₀) * (b₁ - z.2)) + t₁₁ * e * ((z.1 - a₀) * (z.2 - b₀)) := by
    intro z
    unfold bilin
    rw [div_eq_mul_inv, ← he]
    ring
  have i₀₀ : Integrable (fun z : ℝ × ℝ => (a₁ - z.1) * (b₁ - z.2))
      (volume.restrict (Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁)) := integrable_rect a₀ a₁ b₀ b₁ (by fun_prop)
  have i₀₁ : Integrable (fun z : ℝ × ℝ => (a₁ - z.1) * (z.2 - b₀))
      (volume.restrict (Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁)) := integrable_rect a₀ a₁ b₀ b₁ (by fun_prop)
  have i₁₀ : Integrable (fun z : ℝ × ℝ => (z.1 - a₀) * (b₁ - z.2))
      (volume.restrict (Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁)) := integrable_rect a₀ a₁ b₀ b₁ (by fun_prop)
  have i₁₁ : Integrable (fun z : ℝ × ℝ => (z.1 - a₀) * (z.2 - b₀))
      (volume.restrict (Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁)) := integrable_rect a₀ a₁ b₀ b₁ (by fun_prop)
  have j₀₀ : ∫ z in Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁, (a₁ - z.1) * (b₁ - z.2)
      = (a₁ - a₀) ^ 2 / 2 * ((b₁ - b₀) ^ 2 / 2) :=
    integral_rect_mul (fun x => a₁ - x) (fun y => b₁ - y) (integral_right_sub ha.le) (integral_right_sub hb.le)
  have j₀₁ : ∫ z in Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁, (a₁ - z.1) * (z.2 - b₀)
      = (a₁ - a₀) ^ 2 / 2 * ((b₁ - b₀) ^ 2 / 2) :=
    integral_rect_mul (fun x => a₁ - x) (fun y => y - b₀) (integral_right_sub ha.le) (integral_sub_left hb.le)
  have j₁₀ : ∫ z in Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁, (z.1 - a₀) * (b₁ - z.2)
      = (a₁ - a₀) ^ 2 / 2 * ((b₁ - b₀) ^ 2 / 2) :=
    integral_rect_mul (fun x => x - a₀) (fun y => b₁ - y) (integral_sub_left ha.le) (integral_right_sub hb.le)
  have j₁₁ : ∫ z in Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁, (z.1 - a₀) * (z.2 - b₀)
      = (a₁ - a₀) ^ 2 / 2 * ((b₁ - b₀) ^ 2 / 2) :=
    integral_rect_mul (fun x => x - a₀) (fun y => y - b₀) (integral_sub_left ha.le) (integral_sub_left hb.le)
  have key : ∫ z in Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁,
      (t₀₀ * e * ((a₁ - z.1) * (b₁ - z.2)) + t₀₁ * e * ((a₁ - z.1) * (z.2 - b₀))
        + t₁₀ * e * ((z.1 - a₀) * (b₁ - z.2)) + t₁₁ * e * ((z.1 - a₀) * (z.2 - b₀)))
      = t₀₀ * e * (∫ z in Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁, (a₁ - z.1) * (b₁ - z.2))
        + t₀₁ * e * (∫ z in Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁, (a₁ - z.1) * (z.2 - b₀))
        + t₁₀ * e * (∫ z in Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁, (z.1 - a₀) * (b₁ - z.2))
        + t₁₁ * e * (∫ z in Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁, (z.1 - a₀) * (z.2 - b₀)) :=
    integral_four i₀₀ i₀₁ i₁₀ i₁₁ (t₀₀ * e) (t₀₁ * e) (t₁₀ * e) (t₁₁ * e)
  rw [j₀₀, j₀₁, j₁₀, j₁₁] at key
  refine (MeasureTheory.integral_congr_ae (ae_of_all _ hG)).trans (key.trans ?_)
  linear_combination ((a₁ - a₀) * (b₁ - b₀) * (t₀₀ + t₀₁ + t₁₀ + t₁₁) / 4) * he1

/-- The integral of a bilinear function over a rectangle. -/
theorem lintegral_bilin_le {a₀ a₁ b₀ b₁ t₀₀ t₀₁ t₁₀ t₁₁ : ℝ} (ha : a₀ < a₁) (hb : b₀ < b₁) (h₀₀ : 0 ≤ t₀₀)
    (h₀₁ : 0 ≤ t₀₁) (h₁₀ : 0 ≤ t₁₀) (h₁₁ : 0 ≤ t₁₁) (φ : ℝ × ℝ → ℝ)
    (hφ : ∀ z ∈ Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁, φ z ≤ bilin a₀ a₁ b₀ b₁ t₀₀ t₀₁ t₁₀ t₁₁ z.1 z.2) :
    ∫⁻ z in Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁, ENNReal.ofReal (φ z)
      ≤ ENNReal.ofReal ((a₁ - a₀) * (b₁ - b₀) * (t₀₀ + t₀₁ + t₁₀ + t₁₁) / 4) := by
  have hm : MeasurableSet (Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁) := measurableSet_Ico.prod measurableSet_Ico
  have hpos : ∀ z ∈ Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁, 0 ≤ bilin a₀ a₁ b₀ b₁ t₀₀ t₀₁ t₁₀ t₁₁ z.1 z.2 := by
    intro z hz
    have hz' := Set.mem_prod.mp hz
    have q₁ : 0 ≤ z.1 - a₀ := sub_nonneg.2 hz'.1.1
    have q₂ : 0 ≤ a₁ - z.1 := sub_nonneg.2 hz'.1.2.le
    have q₃ : 0 ≤ z.2 - b₀ := sub_nonneg.2 hz'.2.1
    have q₄ : 0 ≤ b₁ - z.2 := sub_nonneg.2 hz'.2.2.le
    have hD : 0 ≤ (a₁ - a₀) * (b₁ - b₀) := (mul_pos (sub_pos.2 ha) (sub_pos.2 hb)).le
    unfold bilin
    exact div_nonneg (add_nonneg
      (mul_nonneg q₂ (add_nonneg (mul_nonneg q₄ h₀₀) (mul_nonneg q₃ h₀₁)))
      (mul_nonneg q₁ (add_nonneg (mul_nonneg q₄ h₁₀) (mul_nonneg q₃ h₁₁)))) hD
  have hint : Integrable (fun z : ℝ × ℝ => bilin a₀ a₁ b₀ b₁ t₀₀ t₀₁ t₁₀ t₁₁ z.1 z.2)
      (volume.restrict (Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁)) :=
    integrable_rect a₀ a₁ b₀ b₁ (continuous_bilin a₀ a₁ b₀ b₁ t₀₀ t₀₁ t₁₀ t₁₁)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁)]
      (fun z : ℝ × ℝ => bilin a₀ a₁ b₀ b₁ t₀₀ t₀₁ t₁₀ t₁₁ z.1 z.2) := ae_restrict_of_forall_mem hm hpos
  calc ∫⁻ z in Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁, ENNReal.ofReal (φ z)
      ≤ ∫⁻ z in Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁,
          ENNReal.ofReal (bilin a₀ a₁ b₀ b₁ t₀₀ t₀₁ t₁₀ t₁₁ z.1 z.2) :=
        setLIntegral_mono' hm (fun z hz => ENNReal.ofReal_le_ofReal (hφ z hz))
    _ = ENNReal.ofReal (∫ z in Set.Ico a₀ a₁ ×ˢ Set.Ico b₀ b₁,
          bilin a₀ a₁ b₀ b₁ t₀₀ t₀₁ t₁₀ t₁₁ z.1 z.2) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ = ENNReal.ofReal ((a₁ - a₀) * (b₁ - b₀) * (t₀₀ + t₀₁ + t₁₀ + t₁₁) / 4) := by
        rw [integral_bilin t₀₀ t₀₁ t₁₀ t₁₁ ha hb]

end HubbardTexture
