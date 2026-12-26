-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.SmallIn

/-! # Small `|K|`

The integral over `A ≤ B` is at most `(0.82 + 0.0253 + 0.0045 + 0.0001 + 0.001) |K|³ = 0.8509 |K|³`: one point inside
and one outside, both outside (three parts), both inside. The exact part is at least `1.7349 |K|³`. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set
open scoped ENNReal

theorem small_half {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 100) :
    ∫⁻ z in dSet κ ∩ {z | z.1 ≤ z.2}, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2)) ≤ ENNReal.ofReal (0.8512 * κ ^ 3) := by
  let T := dSet κ ∩ {z : ℝ × ℝ | z.1 ≤ z.2}
  have hsub : T ⊆ (dSet κ ∩ {z | z.1 < 1 ∧ 1 ≤ z.2}) ∪ (T ∩ {z | z.1 ∈ Icc 1 1.1}) ∪ (T ∩ {z | z.1 ∈ Icc 1.1 κ⁻¹})
      ∪ (dSet κ ∩ {z | κ⁻¹ ≤ z.1 ∧ z.1 ≤ z.2}) ∪ (T ∩ {z | z.2 < 1}) := by
    intro z hz
    rcases lt_or_ge z.2 1 with h1 | h1
    · exact Or.inr ⟨hz, h1⟩
    rcases lt_or_ge z.1 1 with h2 | h2
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hz.1, h2, h1⟩)))
    rcases le_total z.1 1.1 with h3 | h3
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hz, h2, h3⟩)))
    rcases le_total z.1 κ⁻¹ with h4 | h4
    · exact Or.inl (Or.inl (Or.inr ⟨hz, h3, h4⟩))
    · exact Or.inl (Or.inr ⟨hz.1, h4, hz.2⟩)
  calc _ ≤ _ := lintegral_mono_set hsub
    _ ≤ _ := (lintegral_union_le _ _ _).trans (add_le_add_left ((lintegral_union_le _ _ _).trans
        (add_le_add_left ((lintegral_union_le _ _ _).trans (add_le_add_left (lintegral_union_le _ _ _) _)) _)) _)
    _ ≤ ENNReal.ofReal (0.82 * κ ^ 3) + ENNReal.ofReal (0.0256 * κ ^ 3) + ENNReal.ofReal (0.0045 * κ ^ 3)
        + ENNReal.ofReal (0.0001 * κ ^ 3) + ENNReal.ofReal (0.001 * κ ^ 3) := by
        gcongr
        · exact mixed_half hκ0 hκ
        · exact out_near_half hκ0 hκ
        · exact out_mid_half hκ0 hκ
        · exact out_far_half hκ0 hκ
        · exact in_half hκ0 hκ
    _ = ENNReal.ofReal (0.8512 * κ ^ 3) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Small `|K|`. -/
theorem gInt_small : ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 100 →
    gInt κ ≤ ENNReal.ofReal (pInt κ - c * κ ^ 3) := by
  refine ⟨1 / 50, by norm_num, fun κ hκ0 hκ => ?_⟩
  refine (gInt_le_half κ).trans ((mul_le_mul_right (small_half hκ0 hκ) 2).trans ?_)
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : 0 < κ ^ 3 := by positivity
  unfold pInt
  rw [ite_eq_left (by linarith)]
  have h4 : 1.7318 ≤ 652 / 375 - 956 / 1500 * κ + 52 / 6000 * κ ^ 3 := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 h3.le
  linarith

end HubbardFerro.Cert3D
