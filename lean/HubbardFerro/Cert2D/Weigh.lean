-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.Majorant
public import HubbardFerro.Cert2D.Unit

/-! # Bilinear functions with the weight `1 / W` over a cell in the interior of the domain

`W²` is concave in `(A, B)` and in `k`. For every `m > 0` we have `(3 m² - W²) / (2 m³) ≤ 1 / W ≤ (m² + m⁴ / W²) / (2 m³)`. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

open MeasureTheory Set
open scoped ENNReal

theorem weight_lower {m w : ℝ} (hm : 0 < m) (hw : 0 < w) : (3 * m ^ 2 - w) / (2 * m ^ 3) ≤ 1 / √w := by
  have hs := Real.sqrt_pos.mpr hw
  have h2 := Real.sq_sqrt hw.le
  obtain ⟨q, hq⟩ : ∃ q, q = √w := ⟨_, rfl⟩
  rw [← hq] at hs h2 ⊢
  rw [div_le_div_iff₀ (by positivity) hs, ← h2]
  nlinarith [mul_nonneg (sq_nonneg (q - m)) (by linarith : 0 ≤ q + 2 * m)]

theorem weight_upper {m w : ℝ} (hm : 0 < m) (hw : 0 < w) : 1 / √w ≤ (m ^ 2 + m ^ 4 * (1 / w)) / (2 * m ^ 3) := by
  have hs := Real.sqrt_pos.mpr hw
  have h2 := Real.sq_sqrt hw.le
  obtain ⟨q, hq⟩ : ∃ q, q = √w := ⟨_, rfl⟩
  rw [← hq] at hs h2 ⊢
  rw [← h2]
  have e : (m ^ 2 + m ^ 4 * (1 / q ^ 2)) / (2 * m ^ 3) = 1 / q + (m - q) ^ 2 / (2 * m * q ^ 2) := by field_simp; ring
  rw [e]
  have : 0 ≤ (m - q) ^ 2 / (2 * m * q ^ 2) := by positivity
  linarith

/-- `W²` in terms of its values at the corners. -/
theorem w2_tri (a₀ X b₀ Y k₁ k₂ s t l : ℝ) :
    w2 (a₀ + s * X) (b₀ + t * Y) ((1 - l) * k₁ + l * k₂) =
      bl ((1 - l) * w2 a₀ b₀ k₁ + l * w2 a₀ b₀ k₂) ((1 - l) * w2 a₀ (b₀ + Y) k₁ + l * w2 a₀ (b₀ + Y) k₂)
        ((1 - l) * w2 (a₀ + X) b₀ k₁ + l * w2 (a₀ + X) b₀ k₂)
        ((1 - l) * w2 (a₀ + X) (b₀ + Y) k₁ + l * w2 (a₀ + X) (b₀ + Y) k₂) s t
      + X ^ 2 * (s * (1 - s)) + Y ^ 2 * (t * (1 - t)) + l * (1 - l) * (k₂ - k₁) ^ 2 := by
  unfold w2 bl; ring

/-- A cell with an interval of `k`: the corners of the cell are in the interior of the domain for both ends of the interval. -/
structure CellW (a₀ a₁ b₀ b₁ k₁ k₂ l k : ℝ) : Prop where
  ha0 : 0 ≤ a₀
  ha : a₀ < a₁
  hb : b₀ < b₁
  l0 : 0 ≤ l
  l1 : l ≤ 1
  hk : k = (1 - l) * k₁ + l * k₂

namespace CellW

variable {a₀ a₁ b₀ b₁ k₁ k₂ l k : ℝ}

/-- The two coordinates in the unit square. -/
theorem coord (h : CellW a₀ a₁ b₀ b₁ k₁ k₂ l k) {A B : ℝ} (hA : A ∈ Icc a₀ a₁) (hB : B ∈ Icc b₀ b₁) :
    (0 ≤ (A - a₀) / (a₁ - a₀) ∧ (A - a₀) / (a₁ - a₀) ≤ 1) ∧ (0 ≤ (B - b₀) / (b₁ - b₀) ∧ (B - b₀) / (b₁ - b₀) ≤ 1) ∧
      A = a₀ + (A - a₀) / (a₁ - a₀) * (a₁ - a₀) ∧ B = b₀ + (B - b₀) / (b₁ - b₀) * (b₁ - b₀) := by
  have hX : 0 < a₁ - a₀ := by linarith [h.ha]
  have hY : 0 < b₁ - b₀ := by linarith [h.hb]
  refine ⟨⟨div_nonneg (by linarith [hA.1]) hX.le, ?_⟩, ⟨div_nonneg (by linarith [hB.1]) hY.le, ?_⟩, ?_, ?_⟩
  · rw [div_le_one hX]; linarith [hA.2]
  · rw [div_le_one hY]; linarith [hB.2]
  · rw [div_mul_cancel₀ _ hX.ne']; ring
  · rw [div_mul_cancel₀ _ hY.ne']; ring

theorem w2_eq (h : CellW a₀ a₁ b₀ b₁ k₁ k₂ l k) {A B : ℝ} (hA : A ∈ Icc a₀ a₁) (hB : B ∈ Icc b₀ b₁) :
    w2 A B k =
      bl ((1 - l) * w2 a₀ b₀ k₁ + l * w2 a₀ b₀ k₂) ((1 - l) * w2 a₀ b₁ k₁ + l * w2 a₀ b₁ k₂)
        ((1 - l) * w2 a₁ b₀ k₁ + l * w2 a₁ b₀ k₂) ((1 - l) * w2 a₁ b₁ k₁ + l * w2 a₁ b₁ k₂)
        ((A - a₀) / (a₁ - a₀)) ((B - b₀) / (b₁ - b₀))
      + (a₁ - a₀) ^ 2 * ((A - a₀) / (a₁ - a₀) * (1 - (A - a₀) / (a₁ - a₀)))
      + (b₁ - b₀) ^ 2 * ((B - b₀) / (b₁ - b₀) * (1 - (B - b₀) / (b₁ - b₀))) + l * (1 - l) * (k₂ - k₁) ^ 2 := by
  obtain ⟨-, -, eA, eB⟩ := h.coord hA hB
  have e := w2_tri a₀ (a₁ - a₀) b₀ (b₁ - b₀) k₁ k₂ ((A - a₀) / (a₁ - a₀)) ((B - b₀) / (b₁ - b₀)) l
  rw [← eA, ← eB, ← h.hk, add_sub_cancel, add_sub_cancel] at e
  exact e

end CellW

/-- The values of `W²` at the eight corners are positive. -/
structure PosW (a₀ a₁ b₀ b₁ k₁ k₂ : ℝ) : Prop where
  h₀₀ : 0 < w2 a₀ b₀ k₁
  h₀₁ : 0 < w2 a₀ b₁ k₁
  h₁₀ : 0 < w2 a₁ b₀ k₁
  h₁₁ : 0 < w2 a₁ b₁ k₁
  l₀₀ : 0 < w2 a₀ b₀ k₂
  l₀₁ : 0 < w2 a₀ b₁ k₂
  l₁₀ : 0 < w2 a₁ b₀ k₂
  l₁₁ : 0 < w2 a₁ b₁ k₂

theorem mix_pos {x y l : ℝ} (hx : 0 < x) (hy : 0 < y) (l0 : 0 ≤ l) (l1 : l ≤ 1) : 0 < (1 - l) * x + l * y := by
  rcases eq_or_lt_of_le l0 with h | h
  · rw [← h]; simpa using hx
  · have : 0 ≤ (1 - l) * x := mul_nonneg (by linarith) hx.le
    have := mul_pos h hy
    linarith

theorem bl_pos {x₀₀ x₀₁ x₁₀ x₁₁ s t : ℝ} (h₀₀ : 0 < x₀₀) (h₀₁ : 0 < x₀₁) (h₁₀ : 0 < x₁₀) (h₁₁ : 0 < x₁₁)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) : 0 < bl x₀₀ x₀₁ x₁₀ x₁₁ s t :=
  mix_pos (mix_pos h₀₀ h₀₁ ht ht1) (mix_pos h₁₀ h₁₁ ht ht1) hs hs1

/-- `W²` is at least the interpolation of its corner values. -/
theorem w2_ge {a₀ a₁ b₀ b₁ k₁ k₂ l k : ℝ} (h : CellW a₀ a₁ b₀ b₁ k₁ k₂ l k) {A B : ℝ} (hA : A ∈ Icc a₀ a₁)
    (hB : B ∈ Icc b₀ b₁) :
    bl ((1 - l) * w2 a₀ b₀ k₁ + l * w2 a₀ b₀ k₂) ((1 - l) * w2 a₀ b₁ k₁ + l * w2 a₀ b₁ k₂)
        ((1 - l) * w2 a₁ b₀ k₁ + l * w2 a₁ b₀ k₂) ((1 - l) * w2 a₁ b₁ k₁ + l * w2 a₁ b₁ k₂)
        ((A - a₀) / (a₁ - a₀)) ((B - b₀) / (b₁ - b₀)) ≤ w2 A B k := by
  obtain ⟨⟨s0, s1⟩, ⟨t0, t1⟩, -, -⟩ := h.coord hA hB
  rw [h.w2_eq hA hB]
  have h1 := mul_nonneg (sq_nonneg (a₁ - a₀)) (mul_nonneg s0 (sub_nonneg.mpr s1))
  have h2 := mul_nonneg (sq_nonneg (b₁ - b₀)) (mul_nonneg t0 (sub_nonneg.mpr t1))
  have h3 := mul_nonneg (mul_nonneg h.l0 (sub_nonneg.mpr h.l1)) (sq_nonneg (k₂ - k₁))
  linarith

theorem w2_pos {a₀ a₁ b₀ b₁ k₁ k₂ l k : ℝ} (h : CellW a₀ a₁ b₀ b₁ k₁ k₂ l k) (hW : PosW a₀ a₁ b₀ b₁ k₁ k₂) {A B : ℝ}
    (hA : A ∈ Icc a₀ a₁) (hB : B ∈ Icc b₀ b₁) : 0 < w2 A B k := by
  obtain ⟨⟨s0, s1⟩, ⟨t0, t1⟩, -, -⟩ := h.coord hA hB
  exact lt_of_lt_of_le (bl_pos (mix_pos hW.h₀₀ hW.l₀₀ h.l0 h.l1) (mix_pos hW.h₀₁ hW.l₀₁ h.l0 h.l1)
    (mix_pos hW.h₁₀ hW.l₁₀ h.l0 h.l1) (mix_pos hW.h₁₁ hW.l₁₁ h.l0 h.l1) s0 s1 t0 t1) (w2_ge h hA hB)

/-- A function of the two coordinates of a cell. -/
def onCell (a₀ a₁ b₀ b₁ : ℝ) (G : ℝ → ℝ → ℝ) (A B : ℝ) : ℝ := G ((A - a₀) / (a₁ - a₀)) ((B - b₀) / (b₁ - b₀))

theorem continuous_bl (x₀₀ x₀₁ x₁₀ x₁₁ : ℝ) : Continuous fun z : ℝ × ℝ => bl x₀₀ x₀₁ x₁₀ x₁₁ z.1 z.2 := by
  unfold bl; fun_prop

theorem measurable_onCell {a₀ a₁ b₀ b₁ : ℝ} {G : ℝ → ℝ → ℝ} (hG : Continuous fun z : ℝ × ℝ => G z.1 z.2) :
    Measurable fun z : ℝ × ℝ => onCell a₀ a₁ b₀ b₁ G z.1 z.2 := by
  have : Measurable fun z : ℝ × ℝ => ((z.1 - a₀) / (a₁ - a₀), (z.2 - b₀) / (b₁ - b₀)) := by fun_prop
  exact hG.measurable.comp this

/-- **The lower bound.** -/
theorem cell_lower {K : Mom 2} (hK : 0 < ‖K‖) {a₀ a₁ b₀ b₁ k₁ k₂ l m r₀₀ r₀₁ r₁₀ r₁₁ : ℝ}
    (h : CellW a₀ a₁ b₀ b₁ k₁ k₂ l (‖K‖ ^ 2)) (hW : PosW a₀ a₁ b₀ b₁ k₁ k₂) (hm : 0 < m)
    (h₀₀ : 0 ≤ r₀₀) (h₀₁ : 0 ≤ r₀₁) (h₁₀ : 0 ≤ r₁₀) (h₁₁ : 0 ≤ r₁₁) :
    ENNReal.ofReal ((a₁ - a₀) * (b₁ - b₀) / (72 * m ^ 3) * dotR r₀₀ r₀₁ r₁₀ r₁₁
      (3 * m ^ 2 - ((1 - l) * w2 a₀ b₀ k₁ + l * w2 a₀ b₀ k₂) - (((a₁ - a₀) ^ 2 + (b₁ - b₀) ^ 2) / 6 + (k₂ - k₁) ^ 2 / 4))
      (3 * m ^ 2 - ((1 - l) * w2 a₀ b₁ k₁ + l * w2 a₀ b₁ k₂) - (((a₁ - a₀) ^ 2 + (b₁ - b₀) ^ 2) / 6 + (k₂ - k₁) ^ 2 / 4))
      (3 * m ^ 2 - ((1 - l) * w2 a₁ b₀ k₁ + l * w2 a₁ b₀ k₂) - (((a₁ - a₀) ^ 2 + (b₁ - b₀) ^ 2) / 6 + (k₂ - k₁) ^ 2 / 4))
      (3 * m ^ 2 - ((1 - l) * w2 a₁ b₁ k₁ + l * w2 a₁ b₁ k₂) - (((a₁ - a₀) ^ 2 + (b₁ - b₀) ^ 2) / 6 + (k₂ - k₁) ^ 2 / 4)))
      ≤ ∫⁻ p in cellS K a₀ a₁ b₀ b₁, ENNReal.ofReal (onCell a₀ a₁ b₀ b₁ (bl r₀₀ r₀₁ r₁₀ r₁₁) (‖p‖ ^ 2) (‖p + K‖ ^ 2)) := by
  rw [lint_cell hK h.ha0 (fun A hA B hB => w2_pos h hW hA hB)
    (measurable_onCell (continuous_bl r₀₀ r₀₁ r₁₀ r₁₁)).ennreal_ofReal]
  obtain ⟨W₀₀, e₀₀⟩ : ∃ x, x = (1 - l) * w2 a₀ b₀ k₁ + l * w2 a₀ b₀ k₂ := ⟨_, rfl⟩
  obtain ⟨W₀₁, e₀₁⟩ : ∃ x, x = (1 - l) * w2 a₀ b₁ k₁ + l * w2 a₀ b₁ k₂ := ⟨_, rfl⟩
  obtain ⟨W₁₀, e₁₀⟩ : ∃ x, x = (1 - l) * w2 a₁ b₀ k₁ + l * w2 a₁ b₀ k₂ := ⟨_, rfl⟩
  obtain ⟨W₁₁, e₁₁⟩ : ∃ x, x = (1 - l) * w2 a₁ b₁ k₁ + l * w2 a₁ b₁ k₂ := ⟨_, rfl⟩
  have hw := fun A hA B hB => h.w2_eq (A := A) (B := B) hA hB
  rw [← e₀₀, ← e₀₁, ← e₁₀, ← e₁₁] at hw ⊢
  obtain ⟨D, hD⟩ : ∃ D, D = 3 * m ^ 2 - (k₂ - k₁) ^ 2 / 4 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → ℝ, G = fun s t => 1 / (2 * m ^ 3) * (bl r₀₀ r₀₁ r₁₀ r₁₁ s t *
    (bl (D - W₀₀) (D - W₀₁) (D - W₁₀) (D - W₁₁) s t + -(a₁ - a₀) ^ 2 * (s * (1 - s)) + -(b₁ - b₀) ^ 2 * (t * (1 - t)))) := ⟨_, rfl⟩
  have hGc : Continuous fun z : ℝ × ℝ => G z.1 z.2 := by rw [hG]; unfold bl; fun_prop
  have h1 := le_lint_rect h.ha h.hb hGc
  have hI : (a₁ - a₀) * (b₁ - b₀) * (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G s t) =
      (a₁ - a₀) * (b₁ - b₀) / (72 * m ^ 3) * dotR r₀₀ r₀₁ r₁₀ r₁₁
      (3 * m ^ 2 - W₀₀ - (((a₁ - a₀) ^ 2 + (b₁ - b₀) ^ 2) / 6 + (k₂ - k₁) ^ 2 / 4))
      (3 * m ^ 2 - W₀₁ - (((a₁ - a₀) ^ 2 + (b₁ - b₀) ^ 2) / 6 + (k₂ - k₁) ^ 2 / 4))
      (3 * m ^ 2 - W₁₀ - (((a₁ - a₀) ^ 2 + (b₁ - b₀) ^ 2) / 6 + (k₂ - k₁) ^ 2 / 4))
      (3 * m ^ 2 - W₁₁ - (((a₁ - a₀) ^ 2 + (b₁ - b₀) ^ 2) / 6 + (k₂ - k₁) ^ 2 / 4)) := by
    rw [hG]; simp only [intervalIntegral.integral_const_mul]
    rw [unit_int, hD]
    have hm3 : m ^ 3 ≠ 0 := by positivity
    unfold dotR; field_simp; ring
  rw [hI] at h1
  refine h1.trans (setLIntegral_mono' measurableSet_Ioo fun A hA => setLIntegral_mono' measurableSet_Ico fun B hB => ?_)
  have hA' : A ∈ Icc a₀ a₁ := ⟨hA.1.le, hA.2.le⟩
  have hB' : B ∈ Icc b₀ b₁ := ⟨hB.1, hB.2.le⟩
  obtain ⟨⟨s0, s1⟩, ⟨t0, t1⟩, -, -⟩ := h.coord hA' hB'
  have hr := bl_nonneg h₀₀ h₀₁ h₁₀ h₁₁ s0 s1 t0 t1
  show _ ≤ ENNReal.ofReal (onCell a₀ a₁ b₀ b₁ (bl r₀₀ r₀₁ r₁₀ r₁₁) A B) * _
  unfold onCell
  rw [← ENNReal.ofReal_mul hr]
  refine ENNReal.ofReal_le_ofReal ?_
  have hwp := w2_pos h hW hA' hB'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_lower hm hwp) hr)
  rw [hw A hA' B hB', hG]
  simp only
  generalize (A - a₀) / (a₁ - a₀) = s at *
  generalize (B - b₀) / (b₁ - b₀) = t at *
  have hl : l * (1 - l) * (k₂ - k₁) ^ 2 ≤ (k₂ - k₁) ^ 2 / 4 := by
    nlinarith [mul_nonneg (sq_nonneg (2 * l - 1)) (sq_nonneg (k₂ - k₁))]
  have hm3 : 0 < m ^ 3 := by positivity
  have e : 1 / (2 * m ^ 3) * (bl r₀₀ r₀₁ r₁₀ r₁₁ s t *
      (bl (D - W₀₀) (D - W₀₁) (D - W₁₀) (D - W₁₁) s t + -(a₁ - a₀) ^ 2 * (s * (1 - s)) + -(b₁ - b₀) ^ 2 * (t * (1 - t)))) =
      bl r₀₀ r₀₁ r₁₀ r₁₁ s t * ((D - bl W₀₀ W₀₁ W₁₀ W₁₁ s t - (a₁ - a₀) ^ 2 * (s * (1 - s)) - (b₁ - b₀) ^ 2 * (t * (1 - t)))
        / (2 * m ^ 3)) := by
    have : bl (D - W₀₀) (D - W₀₁) (D - W₁₀) (D - W₁₁) s t = D - bl W₀₀ W₀₁ W₁₀ W₁₁ s t := by unfold bl; ring
    rw [this]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) hr
  rw [hD]; linarith

/-- The reciprocal of a mean value. -/
theorem inv_mix {x y l : ℝ} (hx : 0 < x) (hy : 0 < y) (l0 : 0 ≤ l) (l1 : l ≤ 1) :
    1 / ((1 - l) * x + l * y) ≤ (1 - l) * (1 / x) + l * (1 / y) := by
  have hp := mix_pos hx hy l0 l1
  rw [div_le_iff₀ hp]
  have e : ((1 - l) * (1 / x) + l * (1 / y)) * ((1 - l) * x + l * y) = 1 + l * (1 - l) * ((x - y) ^ 2 / (x * y)) := by
    field_simp; ring
  rw [e]
  have : 0 ≤ l * (1 - l) * ((x - y) ^ 2 / (x * y)) :=
    mul_nonneg (mul_nonneg l0 (by linarith)) (div_nonneg (sq_nonneg _) (by positivity))
  linarith

theorem inv_bl {x₀₀ x₀₁ x₁₀ x₁₁ s t : ℝ} (h₀₀ : 0 < x₀₀) (h₀₁ : 0 < x₀₁) (h₁₀ : 0 < x₁₀) (h₁₁ : 0 < x₁₁)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / bl x₀₀ x₀₁ x₁₀ x₁₁ s t ≤ bl (1 / x₀₀) (1 / x₀₁) (1 / x₁₀) (1 / x₁₁) s t := by
  unfold bl
  refine (inv_mix (mix_pos h₀₀ h₀₁ ht ht1) (mix_pos h₁₀ h₁₁ ht ht1) hs hs1).trans ?_
  have h1 := inv_mix h₀₀ h₀₁ ht ht1
  have h2 := inv_mix h₁₀ h₁₁ ht ht1
  have h3 : 0 ≤ 1 - s := by linarith
  gcongr

/-- **The upper bound.** -/
theorem cell_upper {K : Mom 2} (hK : 0 < ‖K‖) {a₀ a₁ b₀ b₁ k₁ k₂ l m h₀₀ h₀₁ h₁₀ h₁₁ : ℝ}
    (h : CellW a₀ a₁ b₀ b₁ k₁ k₂ l (‖K‖ ^ 2)) (hW : PosW a₀ a₁ b₀ b₁ k₁ k₂) (hm : 0 < m)
    (n₀₀ : 0 ≤ h₀₀) (n₀₁ : 0 ≤ h₀₁) (n₁₀ : 0 ≤ h₁₀) (n₁₁ : 0 ≤ h₁₁) :
    ∫⁻ p in cellS K a₀ a₁ b₀ b₁, ENNReal.ofReal (onCell a₀ a₁ b₀ b₁ (bl h₀₀ h₀₁ h₁₀ h₁₁) (‖p‖ ^ 2) (‖p + K‖ ^ 2)) ≤
      ENNReal.ofReal ((a₁ - a₀) * (b₁ - b₀) / (72 * m ^ 3) * dotR h₀₀ h₀₁ h₁₀ h₁₁
      (m ^ 2 + m ^ 4 * ((1 - l) * (1 / w2 a₀ b₀ k₁) + l * (1 / w2 a₀ b₀ k₂)))
      (m ^ 2 + m ^ 4 * ((1 - l) * (1 / w2 a₀ b₁ k₁) + l * (1 / w2 a₀ b₁ k₂)))
      (m ^ 2 + m ^ 4 * ((1 - l) * (1 / w2 a₁ b₀ k₁) + l * (1 / w2 a₁ b₀ k₂)))
      (m ^ 2 + m ^ 4 * ((1 - l) * (1 / w2 a₁ b₁ k₁) + l * (1 / w2 a₁ b₁ k₂)))) := by
  rw [lint_cell hK h.ha0 (fun A hA B hB => w2_pos h hW hA hB)
    (measurable_onCell (continuous_bl h₀₀ h₀₁ h₁₀ h₁₁)).ennreal_ofReal]
  have l0 := h.l0
  have l1 := h.l1
  have p₀₀ := mix_pos hW.h₀₀ hW.l₀₀ l0 l1
  have p₀₁ := mix_pos hW.h₀₁ hW.l₀₁ l0 l1
  have p₁₀ := mix_pos hW.h₁₀ hW.l₁₀ l0 l1
  have p₁₁ := mix_pos hW.h₁₁ hW.l₁₁ l0 l1
  have i₀₀ := inv_mix hW.h₀₀ hW.l₀₀ l0 l1
  have i₀₁ := inv_mix hW.h₀₁ hW.l₀₁ l0 l1
  have i₁₀ := inv_mix hW.h₁₀ hW.l₁₀ l0 l1
  have i₁₁ := inv_mix hW.h₁₁ hW.l₁₁ l0 l1
  have hge := fun A hA B hB => w2_ge h (A := A) (B := B) hA hB
  obtain ⟨W₀₀, e₀₀⟩ : ∃ x, x = (1 - l) * w2 a₀ b₀ k₁ + l * w2 a₀ b₀ k₂ := ⟨_, rfl⟩
  obtain ⟨W₀₁, e₀₁⟩ : ∃ x, x = (1 - l) * w2 a₀ b₁ k₁ + l * w2 a₀ b₁ k₂ := ⟨_, rfl⟩
  obtain ⟨W₁₀, e₁₀⟩ : ∃ x, x = (1 - l) * w2 a₁ b₀ k₁ + l * w2 a₁ b₀ k₂ := ⟨_, rfl⟩
  obtain ⟨W₁₁, e₁₁⟩ : ∃ x, x = (1 - l) * w2 a₁ b₁ k₁ + l * w2 a₁ b₁ k₂ := ⟨_, rfl⟩
  obtain ⟨J₀₀, f₀₀⟩ : ∃ x, x = (1 - l) * (1 / w2 a₀ b₀ k₁) + l * (1 / w2 a₀ b₀ k₂) := ⟨_, rfl⟩
  obtain ⟨J₀₁, f₀₁⟩ : ∃ x, x = (1 - l) * (1 / w2 a₀ b₁ k₁) + l * (1 / w2 a₀ b₁ k₂) := ⟨_, rfl⟩
  obtain ⟨J₁₀, f₁₀⟩ : ∃ x, x = (1 - l) * (1 / w2 a₁ b₀ k₁) + l * (1 / w2 a₁ b₀ k₂) := ⟨_, rfl⟩
  obtain ⟨J₁₁, f₁₁⟩ : ∃ x, x = (1 - l) * (1 / w2 a₁ b₁ k₁) + l * (1 / w2 a₁ b₁ k₂) := ⟨_, rfl⟩
  rw [← e₀₀, ← e₀₁, ← e₁₀, ← e₁₁] at hge
  rw [← e₀₀] at p₀₀ i₀₀
  rw [← e₀₁] at p₀₁ i₀₁
  rw [← e₁₀] at p₁₀ i₁₀
  rw [← e₁₁] at p₁₁ i₁₁
  rw [← f₀₀] at i₀₀ ⊢
  rw [← f₀₁] at i₀₁ ⊢
  rw [← f₁₀] at i₁₀ ⊢
  rw [← f₁₁] at i₁₁ ⊢
  have j₀₀ : 0 ≤ J₀₀ := le_trans (by positivity) i₀₀
  have j₀₁ : 0 ≤ J₀₁ := le_trans (by positivity) i₀₁
  have j₁₀ : 0 ≤ J₁₀ := le_trans (by positivity) i₁₀
  have j₁₁ : 0 ≤ J₁₁ := le_trans (by positivity) i₁₁
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → ℝ, G = fun s t => 1 / (2 * m ^ 3) * (bl h₀₀ h₀₁ h₁₀ h₁₁ s t *
    (bl (m ^ 2 + m ^ 4 * J₀₀) (m ^ 2 + m ^ 4 * J₀₁) (m ^ 2 + m ^ 4 * J₁₀) (m ^ 2 + m ^ 4 * J₁₁) s t
      + 0 * (s * (1 - s)) + 0 * (t * (1 - t)))) := ⟨_, rfl⟩
  have hGc : Continuous fun z : ℝ × ℝ => G z.1 z.2 := by rw [hG]; unfold bl; fun_prop
  have hG0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ G s t := by
    intro s hs t ht
    have h1 := bl_nonneg n₀₀ n₀₁ n₁₀ n₁₁ hs.1 hs.2 ht.1 ht.2
    have h2 : 0 ≤ bl (m ^ 2 + m ^ 4 * J₀₀) (m ^ 2 + m ^ 4 * J₀₁) (m ^ 2 + m ^ 4 * J₁₀) (m ^ 2 + m ^ 4 * J₁₁) s t :=
      bl_nonneg (by positivity) (by positivity) (by positivity) (by positivity) hs.1 hs.2 ht.1 ht.2
    rw [hG]; simp only [zero_mul, add_zero]; positivity
  have h1 := lint_rect_le h.ha h.hb hGc hG0
  have hI : (a₁ - a₀) * (b₁ - b₀) * (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G s t) =
      (a₁ - a₀) * (b₁ - b₀) / (72 * m ^ 3) * dotR h₀₀ h₀₁ h₁₀ h₁₁
        (m ^ 2 + m ^ 4 * J₀₀) (m ^ 2 + m ^ 4 * J₀₁) (m ^ 2 + m ^ 4 * J₁₀) (m ^ 2 + m ^ 4 * J₁₁) := by
    rw [hG]; simp only [intervalIntegral.integral_const_mul]
    rw [unit_int]
    have hm3 : m ^ 3 ≠ 0 := by positivity
    field_simp; ring
  rw [hI] at h1
  refine le_trans (setLIntegral_mono' measurableSet_Ioo fun A hA => setLIntegral_mono' measurableSet_Ico fun B hB => ?_) h1
  have hA' : A ∈ Icc a₀ a₁ := ⟨hA.1.le, hA.2.le⟩
  have hB' : B ∈ Icc b₀ b₁ := ⟨hB.1, hB.2.le⟩
  obtain ⟨⟨s0, s1⟩, ⟨t0, t1⟩, -, -⟩ := h.coord hA' hB'
  have hr := bl_nonneg n₀₀ n₀₁ n₁₀ n₁₁ s0 s1 t0 t1
  show ENNReal.ofReal (onCell a₀ a₁ b₀ b₁ (bl h₀₀ h₀₁ h₁₀ h₁₁) A B) * _ ≤ _
  unfold onCell
  rw [← ENNReal.ofReal_mul hr]
  refine ENNReal.ofReal_le_ofReal ?_
  have hwp := w2_pos h hW hA' hB'
  have hgeAB := hge A hA' B hB'
  refine (mul_le_mul_of_nonneg_left (weight_upper hm hwp) hr).trans ?_
  rw [hG]
  simp only
  generalize (A - a₀) / (a₁ - a₀) = s at *
  generalize (B - b₀) / (b₁ - b₀) = t at *
  have hb0 := bl_pos p₀₀ p₀₁ p₁₀ p₁₁ s0 s1 t0 t1
  have h2 : 1 / w2 A B (‖K‖ ^ 2) ≤ bl J₀₀ J₀₁ J₁₀ J₁₁ s t :=
    (one_div_le_one_div_of_le hb0 hgeAB).trans ((inv_bl p₀₀ p₀₁ p₁₀ p₁₁ s0 s1 t0 t1).trans
      (bl_mono i₀₀ i₀₁ i₁₀ i₁₁ s0 s1 t0 t1))
  have e : 1 / (2 * m ^ 3) * (bl h₀₀ h₀₁ h₁₀ h₁₁ s t *
      (bl (m ^ 2 + m ^ 4 * J₀₀) (m ^ 2 + m ^ 4 * J₀₁) (m ^ 2 + m ^ 4 * J₁₀) (m ^ 2 + m ^ 4 * J₁₁) s t
      + 0 * (s * (1 - s)) + 0 * (t * (1 - t)))) =
      bl h₀₀ h₀₁ h₁₀ h₁₁ s t * ((m ^ 2 + m ^ 4 * bl J₀₀ J₀₁ J₁₀ J₁₁ s t) / (2 * m ^ 3)) := by
    have : bl (m ^ 2 + m ^ 4 * J₀₀) (m ^ 2 + m ^ 4 * J₀₁) (m ^ 2 + m ^ 4 * J₁₀) (m ^ 2 + m ^ 4 * J₁₁) s t
        = m ^ 2 + m ^ 4 * bl J₀₀ J₀₁ J₁₀ J₁₁ s t := by unfold bl; ring
    rw [this]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) hr
  have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ m ^ 4)
  linarith

end HubbardFerro.Cert2D
