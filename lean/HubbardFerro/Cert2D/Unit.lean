-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! # Integrals of products of two bilinear functions over a rectangle -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D

open MeasureTheory Set intervalIntegral
open scoped ENNReal

/-- The bilinear function on the unit square with the values `x₀₀, x₀₁, x₁₀, x₁₁` at the corners. -/
def bl (x₀₀ x₀₁ x₁₀ x₁₁ s t : ℝ) : ℝ := (1 - s) * ((1 - t) * x₀₀ + t * x₀₁) + s * ((1 - t) * x₁₀ + t * x₁₁)

/-- Thirty-six times the integral of the product of two bilinear functions over the unit square. -/
def dotR (x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ : ℝ) : ℝ :=
  (4 * x₀₀ + 2 * x₀₁ + (2 * x₁₀ + x₁₁)) * y₀₀ + (2 * x₀₀ + 4 * x₀₁ + (x₁₀ + 2 * x₁₁)) * y₀₁
    + ((2 * x₀₀ + x₀₁ + (4 * x₁₀ + 2 * x₁₁)) * y₁₀ + (x₀₀ + 2 * x₀₁ + (2 * x₁₀ + 4 * x₁₁)) * y₁₁)

theorem bl_nonneg {x₀₀ x₀₁ x₁₀ x₁₁ s t : ℝ} (h₀₀ : 0 ≤ x₀₀) (h₀₁ : 0 ≤ x₀₁) (h₁₀ : 0 ≤ x₁₀) (h₁₁ : 0 ≤ x₁₁)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ bl x₀₀ x₀₁ x₁₀ x₁₁ s t := by
  have h1 : 0 ≤ 1 - s := by linarith
  have h2 : 0 ≤ 1 - t := by linarith
  unfold bl; positivity

theorem bl_mono {x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ s t : ℝ} (h₀₀ : x₀₀ ≤ y₀₀) (h₀₁ : x₀₁ ≤ y₀₁) (h₁₀ : x₁₀ ≤ y₁₀)
    (h₁₁ : x₁₁ ≤ y₁₁) (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    bl x₀₀ x₀₁ x₁₀ x₁₁ s t ≤ bl y₀₀ y₀₁ y₁₀ y₁₁ s t := by
  have h := bl_nonneg (sub_nonneg.mpr h₀₀) (sub_nonneg.mpr h₀₁) (sub_nonneg.mpr h₁₀) (sub_nonneg.mpr h₁₁) hs hs1 ht ht1
  have e : bl (y₀₀ - x₀₀) (y₀₁ - x₀₁) (y₁₀ - x₁₀) (y₁₁ - x₁₁) s t = bl y₀₀ y₀₁ y₁₀ y₁₁ s t - bl x₀₀ x₀₁ x₁₀ x₁₁ s t := by
    unfold bl; ring
  linarith

private lemma int_cubic (c₀ c₁ c₂ c₃ : ℝ) :
    ∫ t in (0 : ℝ)..1, (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) = c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => c₀ * t + c₁ * (t ^ 2 / 2) + c₂ * (t ^ 3 / 3) + c₃ * (t ^ 4 / 4))
      (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) t := by
    intro t _
    have d := ((((hasDerivAt_id t).const_mul c₀).add (((hasDerivAt_pow 2 t).div_const 2).const_mul c₁)).add
      (((hasDerivAt_pow 3 t).div_const 3).const_mul c₂)).add (((hasDerivAt_pow 4 t).div_const 4).const_mul c₃)
    refine HasDerivAt.congr_deriv d ?_
    norm_num
  rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

/-- The integral over the unit square. -/
theorem unit_int (x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ u v : ℝ) :
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        bl x₀₀ x₀₁ x₁₀ x₁₁ s t * (bl y₀₀ y₀₁ y₁₀ y₁₁ s t + u * (s * (1 - s)) + v * (t * (1 - t)))
      = dotR x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ / 36 + (u + v) / 24 * (x₀₀ + x₀₁ + x₁₀ + x₁₁) := by
  have h1 : ∀ s : ℝ, (∫ t in (0 : ℝ)..1,
        bl x₀₀ x₀₁ x₁₀ x₁₁ s t * (bl y₀₀ y₀₁ y₁₀ y₁₁ s t + u * (s * (1 - s)) + v * (t * (1 - t)))) =
      (x₀₀ + s * (x₁₀ - x₀₀)) * (y₀₀ + s * (y₁₀ - y₀₀) + u * (s * (1 - s)))
      + ((x₀₀ + s * (x₁₀ - x₀₀)) * (y₀₁ - y₀₀ + s * (y₁₁ - y₁₀ - (y₀₁ - y₀₀)) + v)
        + (x₀₁ - x₀₀ + s * (x₁₁ - x₁₀ - (x₀₁ - x₀₀))) * (y₀₀ + s * (y₁₀ - y₀₀) + u * (s * (1 - s)))) / 2
      + (-(x₀₀ + s * (x₁₀ - x₀₀)) * v
        + (x₀₁ - x₀₀ + s * (x₁₁ - x₁₀ - (x₀₁ - x₀₀))) * (y₀₁ - y₀₀ + s * (y₁₁ - y₁₀ - (y₀₁ - y₀₀)) + v)) / 3
      + -(x₀₁ - x₀₀ + s * (x₁₁ - x₁₀ - (x₀₁ - x₀₀))) * v / 4 := by
    intro s
    rw [← int_cubic]
    refine integral_congr fun t _ => ?_
    unfold bl; ring
  simp only [h1]
  obtain ⟨p, hp⟩ : ∃ p, p = x₁₀ - x₀₀ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = x₀₁ - x₀₀ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = x₁₁ - x₁₀ - (x₀₁ - x₀₀) := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p, p = y₁₀ - y₀₀ := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q, q = y₀₁ - y₀₀ := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r, r = y₁₁ - y₁₀ - (y₀₁ - y₀₀) := ⟨_, rfl⟩
  rw [← hr, ← hr', ← hp, ← hp', ← hq, ← hq']
  have h2 : ∀ s : ℝ, (x₀₀ + s * p) * (y₀₀ + s * p' + u * (s * (1 - s)))
      + ((x₀₀ + s * p) * (q' + s * r' + v) + (q + s * r) * (y₀₀ + s * p' + u * (s * (1 - s)))) / 2
      + (-(x₀₀ + s * p) * v + (q + s * r) * (q' + s * r' + v)) / 3 + -(q + s * r) * v / 4
      = (x₀₀ * y₀₀ + (x₀₀ * (q' + v) + q * y₀₀) / 2 + (-x₀₀ * v + q * (q' + v)) / 3 - q * v / 4)
        + (x₀₀ * (p' + u) + p * y₀₀ + (x₀₀ * r' + p * (q' + v) + q * (p' + u) + r * y₀₀) / 2
            + (-p * v + q * r' + r * (q' + v)) / 3 - r * v / 4) * s
        + (-x₀₀ * u + p * (p' + u) + (p * r' - q * u + r * (p' + u)) / 2 + r * r' / 3) * s ^ 2
        + (-p * u - r * u / 2) * s ^ 3 := by
    intro s; ring
  simp only [h2]
  rw [int_cubic, hp, hq, hr, hp', hq', hr']
  unfold dotR; ring

private lemma lint_line {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : Continuous f) :
    ENNReal.ofReal (∫ x in a..b, f x) ≤ ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) := by
  have hg : Continuous fun x => max (f x) 0 := hf.max continuous_const
  have h1 : ∫ x in a..b, f x ≤ ∫ x in a..b, max (f x) 0 :=
    integral_mono_on hab.le (hf.intervalIntegrable a b) (hg.intervalIntegrable a b) (fun x _ => le_max_left _ _)
  have hi : IntegrableOn (fun x => max (f x) 0) (Ioo a b) :=
    (hg.continuousOn.integrableOn_Icc (a := a) (b := b)).mono_set Ioo_subset_Icc_self
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
  rw [integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => le_max_right _ _)]
  refine lintegral_congr fun x => ?_
  rcases le_total (f x) 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

private lemma lint_line_eq {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  have hi : IntegrableOn f (Ioo a b) :=
    (hf.continuousOn.integrableOn_Icc (a := a) (b := b)).mono_set Ioo_subset_Icc_self
  rw [integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall h0))]

private lemma int_scale {b₀ b₁ : ℝ} (hb : b₀ < b₁) (f : ℝ → ℝ) :
    ∫ B in b₀..b₁, f ((B - b₀) / (b₁ - b₀)) = (b₁ - b₀) * ∫ t in (0 : ℝ)..1, f t := by
  have h : b₁ - b₀ ≠ 0 := by linarith
  have e : ∀ B : ℝ, (B - b₀) / (b₁ - b₀) = B / (b₁ - b₀) - b₀ / (b₁ - b₀) := fun B => sub_div _ _ _
  simp only [e]
  rw [integral_comp_div_sub (fun x => f x) h, smul_eq_mul, sub_self, ← sub_div, div_self h]

private lemma rect_facts {a₀ a₁ b₀ b₁ : ℝ} (ha : a₀ < a₁) (hb : b₀ < b₁) {G : ℝ → ℝ → ℝ}
    (hG : Continuous fun z : ℝ × ℝ => G z.1 z.2) :
    (Continuous fun z : ℝ × ℝ => G ((z.1 - a₀) / (a₁ - a₀)) ((z.2 - b₀) / (b₁ - b₀))) ∧
    (Continuous fun A : ℝ => ∫ B in b₀..b₁, G ((A - a₀) / (a₁ - a₀)) ((B - b₀) / (b₁ - b₀))) ∧
    (∫ A in a₀..a₁, ∫ B in b₀..b₁, G ((A - a₀) / (a₁ - a₀)) ((B - b₀) / (b₁ - b₀))) =
      (a₁ - a₀) * (b₁ - b₀) * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G s t := by
  have h1 : Continuous fun z : ℝ × ℝ => G ((z.1 - a₀) / (a₁ - a₀)) ((z.2 - b₀) / (b₁ - b₀)) :=
    hG.comp (f := fun z : ℝ × ℝ => ((z.1 - a₀) / (a₁ - a₀), (z.2 - b₀) / (b₁ - b₀))) (by fun_prop)
  refine ⟨h1, intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 _ _, ?_⟩
  have e : ∀ A : ℝ, (∫ B in b₀..b₁, G ((A - a₀) / (a₁ - a₀)) ((B - b₀) / (b₁ - b₀))) =
      (fun s => (b₁ - b₀) * ∫ t in (0 : ℝ)..1, G s t) ((A - a₀) / (a₁ - a₀)) := fun A =>
    int_scale hb (G ((A - a₀) / (a₁ - a₀)))
  simp only [e]
  rw [int_scale ha (fun s => (b₁ - b₀) * ∫ t in (0 : ℝ)..1, G s t), intervalIntegral.integral_const_mul, mul_assoc]

/-- The lower integral over a rectangle is at least the integral of a continuous function. -/
theorem le_lint_rect {a₀ a₁ b₀ b₁ : ℝ} (ha : a₀ < a₁) (hb : b₀ < b₁) {G : ℝ → ℝ → ℝ} (hG : Continuous fun z : ℝ × ℝ => G z.1 z.2) :
    ENNReal.ofReal ((a₁ - a₀) * (b₁ - b₀) * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G s t) ≤
      ∫⁻ A in Ioo a₀ a₁, ∫⁻ B in Ico b₀ b₁, ENNReal.ofReal (G ((A - a₀) / (a₁ - a₀)) ((B - b₀) / (b₁ - b₀))) := by
  obtain ⟨h1, h2, h3⟩ := rect_facts ha hb hG
  rw [← h3]
  refine (lint_line ha h2).trans (lintegral_mono fun A => ?_)
  refine (lint_line hb (h1.comp (f := fun B : ℝ => (A, B)) (by fun_prop))).trans (le_of_eq ?_)
  exact setLIntegral_congr Ioo_ae_eq_Ico

/-- For a function that is not negative the two are equal. -/
theorem lint_rect_le {a₀ a₁ b₀ b₁ : ℝ} (ha : a₀ < a₁) (hb : b₀ < b₁) {G : ℝ → ℝ → ℝ} (hG : Continuous fun z : ℝ × ℝ => G z.1 z.2)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ G s t) :
    ∫⁻ A in Ioo a₀ a₁, ∫⁻ B in Ico b₀ b₁, ENNReal.ofReal (G ((A - a₀) / (a₁ - a₀)) ((B - b₀) / (b₁ - b₀))) ≤
      ENNReal.ofReal ((a₁ - a₀) * (b₁ - b₀) * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G s t) := by
  obtain ⟨h1, h2, h3⟩ := rect_facts ha hb hG
  have hX : 0 < a₁ - a₀ := by linarith
  have hY : 0 < b₁ - b₀ := by linarith
  have hn : ∀ A ∈ Ioo a₀ a₁, ∀ B ∈ Ioo b₀ b₁, 0 ≤ G ((A - a₀) / (a₁ - a₀)) ((B - b₀) / (b₁ - b₀)) := by
    intro A hA B hB
    refine h0 _ ⟨div_nonneg (by linarith [hA.1]) hX.le, ?_⟩ _ ⟨div_nonneg (by linarith [hB.1]) hY.le, ?_⟩
    · rw [div_le_one hX]; linarith [hA.2]
    · rw [div_le_one hY]; linarith [hB.2]
  have e : ∀ A ∈ Ioo a₀ a₁, ∫⁻ B in Ico b₀ b₁, ENNReal.ofReal (G ((A - a₀) / (a₁ - a₀)) ((B - b₀) / (b₁ - b₀))) =
      ENNReal.ofReal (∫ B in b₀..b₁, G ((A - a₀) / (a₁ - a₀)) ((B - b₀) / (b₁ - b₀))) := by
    intro A hA
    exact (setLIntegral_congr Ioo_ae_eq_Ico).symm.trans
      (lint_line_eq hb (h1.comp (f := fun B : ℝ => (A, B)) (by fun_prop)) (hn A hA))
  rw [setLIntegral_congr_fun measurableSet_Ioo e, lint_line_eq ha h2 ?_, h3]
  intro A hA
  exact intervalIntegral.integral_nonneg hb.le (fun B hB => by
    refine h0 _ ⟨div_nonneg (by linarith [hA.1]) hX.le, ?_⟩ _ ⟨div_nonneg (by linarith [hB.1]) hY.le, ?_⟩
    · rw [div_le_one hX]; linarith [hA.2]
    · rw [div_le_one hY]; linarith [hB.2])

end HubbardFerro.Cert2D
