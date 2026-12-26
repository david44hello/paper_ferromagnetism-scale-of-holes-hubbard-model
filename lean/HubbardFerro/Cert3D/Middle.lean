-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.Ends
public import HubbardFerro.Cert3D.MiddleRange

/-! # The three ranges of `|K|` together -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set
open scoped ENNReal

/-- All `|K|`. -/
theorem gInt_all : ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ →
    gInt κ ≤ ENNReal.ofReal (pInt κ - c * κ ^ 3 * min 1 (κ⁻¹ ^ 2)) := by
  obtain ⟨a, ha, hs⟩ := gInt_small
  obtain ⟨b, hb, hl⟩ := gInt_large
  refine ⟨min a (min b (1 / 6000)), by positivity, ?_⟩
  intro κ hκ
  have c1 : min a (min b (1 / 6000)) ≤ a := min_le_left _ _
  have c2 : min a (min b (1 / 6000)) ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have c3 : min a (min b (1 / 6000)) ≤ 1 / 6000 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min a (min b (1 / 6000)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  rw [← hc] at c1 c2 c3 ⊢
  have h3 : 0 < κ ^ 3 := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min 1 (κ⁻¹ ^ 2) := ⟨_, rfl⟩
  have hm1 : m ≤ 1 := by rw [hm]; exact min_le_left _ _
  have hm2 : m ≤ κ⁻¹ ^ 2 := by rw [hm]; exact min_le_right _ _
  have hm0 : 0 < m := by rw [hm]; positivity
  rw [← hm]
  rcases le_total κ (1 / 100) with h1 | h1
  · refine (hs κ hκ h1).trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : c * κ ^ 3 * m ≤ c * κ ^ 3 * 1 := mul_le_mul_of_nonneg_left hm1 (by positivity)
    have e2 : c * κ ^ 3 ≤ a * κ ^ 3 := mul_le_mul_of_nonneg_right c1 h3.le
    linarith
  rcases lt_or_ge κ 100 with h2 | h2
  · refine (gInt_middle κ h1 h2).trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 := pInt_lower κ hκ
    rw [← hm] at e1
    have e2 : c * (κ ^ 3 * m) ≤ 1 / 6000 * (κ ^ 3 * m) := mul_le_mul_of_nonneg_right c3 (by positivity)
    linarith
  · refine (hl κ h2).trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : κ ^ 3 * m ≤ κ := by
      calc κ ^ 3 * m ≤ κ ^ 3 * κ⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hm2 h3.le
        _ = κ := by field_simp
    have e2 : c * (κ ^ 3 * m) ≤ b * κ := mul_le_mul c2 e1 (by positivity) hb.le
    linarith

end HubbardFerro.Cert3D
