-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Limit.Defs
public import HubbardTexture.Body.Scales

/-! # The side of the cells -/

@[expose] public section

noncomputable section

namespace HubbardPlane

/-- With `l` of the order `ε^{-9/20}` the powers of `ε` and `l` that occur in the lower bound are small. In particular `ε l³ → ∞` and
`ε l² → 0`. -/
theorem scale_choice (D η l₀ : ℝ) (hD : 0 < D) (hη : 0 < η) : ∃ ε₀ C₁ : ℝ, 0 < ε₀ ∧ 0 < C₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ l : ℕ, 1 ≤ l ∧ l₀ ≤ l ∧ D * ε * (l : ℝ) ^ 2 ≤ η ∧ D * ε * l ≤ 1 ∧ D / (l : ℝ) ^ 3 ≤ η * ε ∧ D / (l : ℝ) ^ 5 ≤ η * ε ^ 2 ∧
      ∀ L : ℝ, C₁ / ε ≤ L → D * l ≤ L ∧ l₀ ≤ L := by
  obtain ⟨D', hD', hD1⟩ : ∃ D' : ℝ, D ≤ D' ∧ 1 ≤ D' := ⟨max D 1, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨t, ht, htη, ht1⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ η ∧ t ≤ 1 := ⟨min η 1, lt_min hη one_pos, min_le_left _ _, min_le_right _ _⟩
  have hD0 : 0 < D' := by linarith
  obtain ⟨ε₀, C₁, hε₀, hC₁, H⟩ := HubbardTexture.scale_choice D' t l₀ hD0 ht
  refine ⟨ε₀, C₁, hε₀, hC₁, fun ε hε hle => ?_⟩
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := H ε hε hle
  have hl : (0 : ℝ) < l := by exact_mod_cast h1
  have h5' : D' ≤ t * ε ^ 2 * (l : ℝ) ^ 5 := (div_le_iff₀ (by positivity)).1 h5
  refine ⟨l, h1, h2, ?_, ?_, ?_, ?_, fun L hL => ⟨?_, (h6 L hL).2⟩⟩
  · have : D * ε * (l : ℝ) ^ 2 ≤ D' * ε * (l : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD' hε.le) (by positivity)
    linarith
  · have : D * ε * (l : ℝ) ≤ D' * ε * (l : ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD' hε.le) hl.le
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have e1 : D' ≤ t * ε * (l : ℝ) ^ 3 * (ε * (l : ℝ) ^ 2) := by
      calc D' ≤ t * ε ^ 2 * (l : ℝ) ^ 5 := h5'
        _ = _ := by ring
    have e2 : ε * (l : ℝ) ^ 2 ≤ 1 := by
      have : 1 * (ε * (l : ℝ) ^ 2) ≤ D' * (ε * (l : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hD1 (by positivity)
      linarith
    have e3 : t * ε * (l : ℝ) ^ 3 * (ε * (l : ℝ) ^ 2) ≤ t * ε * (l : ℝ) ^ 3 * 1 := mul_le_mul_of_nonneg_left e2 (by positivity)
    have e4 : t * ε * (l : ℝ) ^ 3 ≤ η * ε * (l : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htη hε.le) (by positivity)
    linarith
  · refine (div_le_div_of_nonneg_right hD' (by positivity)).trans (h5.trans ?_)
    exact mul_le_mul_of_nonneg_right htη (by positivity)
  · exact (mul_le_mul_of_nonneg_right hD' hl.le).trans (h6 L hL).1

end HubbardPlane
