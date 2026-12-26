-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PinnedLocal.Torus
import Mathlib

/-! # Errors that vanish when `R` grows -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Pinned

open MeasureTheory

/-- The lattice ball has as many points as we like. -/
lemma card_ball_large (d : ℕ) (hd : 1 ≤ d) (r : ℝ) (hr : 0 < r) (B : ℝ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      B ≤ ((latticeBall d (R * r)).card : ℝ) ∧ 1 ≤ ((latticeBall d (R * r)).card : ℝ) := by
  set v := (volume (Metric.ball (0 : Space d) r)).toReal with hv
  have hvpos : 0 < v :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  obtain ⟨R₁, hR₁, h⟩ := (ball_count d hd r hr).1 (v / 2) (by positivity)
  refine ⟨max (max R₁ 1) (max B 1 * 2 / v), by positivity, fun R hR => ?_⟩
  have h1 : R₁ ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have h2 : 1 ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have h3 : max B 1 * 2 / v ≤ R := (le_max_right _ _).trans hR
  have h4 := (abs_le.mp (h R h1)).1
  have hRd : 0 < R ^ d := by positivity
  have h5 : v / 2 ≤ ((latticeBall d (R * r)).card : ℝ) / R ^ d := by
    change _ ≤ ((ballSites d R r).card : ℝ) / R ^ d
    linarith
  rw [le_div_iff₀ hRd] at h5
  have h6 : R ≤ R ^ d := le_self_pow₀ h2 (by omega)
  rw [div_le_iff₀ hvpos] at h3
  have h7 : max B 1 ≤ ((latticeBall d (R * r)).card : ℝ) := by nlinarith
  exact ⟨(le_max_left _ _).trans h7, (le_max_right _ _).trans h7⟩

/-- The exchange bonds cut by the boundary of the cube. -/
lemma cut_small {d M k : ℕ} {R r J K ε : ℝ} (hR : 2 ≤ R) (hJ : J = (R ^ (d + 2))⁻¹)
    (hk1 : (r + 2) * R ≤ k) (hk2 : (k : ℝ) ≤ M * R) (hr : 0 < r) (hε : 0 < ε)
    (hRε : 4 * d * (2 * M + 1) ^ d / ε ≤ R) (hK : (2 * k + 1 : ℝ) * K ≤ 4 * d * (2 * k + 1 : ℝ) ^ d) :
    R ^ 2 * (J * K) ≤ ε := by
  have hRpos : 0 < R := by linarith
  have hRd : 0 < R ^ d := by positivity
  have h1 : R ≤ 2 * k + 1 := by nlinarith
  have h2 : (2 * k + 1 : ℝ) ≤ (2 * M + 1) * R := by linarith [add_mul (2 * (M : ℝ)) 1 R]
  have h3 : (2 * k + 1 : ℝ) ^ d ≤ (2 * M + 1) ^ d * R ^ d := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 d
  rw [div_le_iff₀ hε] at hRε
  have e : R ^ 2 * (J * K) = K / R ^ d := by rw [hJ, pow_add]; field_simp
  rw [e, div_le_iff₀ hRd]
  rcases le_or_gt K 0 with h0 | h0
  · exact h0.trans (by positivity)
  have h4 : R * K ≤ 4 * d * ((2 * M + 1) ^ d * R ^ d) :=
    ((mul_le_mul_of_nonneg_right h1 h0.le).trans hK).trans
      (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h5 : 4 * d * ((2 * M + 1) ^ d * R ^ d) ≤ R * (ε * R ^ d) := by
    calc 4 * d * ((2 * M + 1 : ℝ) ^ d * R ^ d) = 4 * d * (2 * M + 1 : ℝ) ^ d * R ^ d := by ring
      _ ≤ R * ε * R ^ d := mul_le_mul_of_nonneg_right hRε hRd.le
      _ = _ := by ring
  exact le_of_mul_le_mul_left (h4.trans h5) hRpos

/-- The energy balance of the localized and normalized state. -/
lemma energy_scalar {R2 E F e₁ E' F' C₁ X Y ε β γ d : ℝ} (hR : 0 ≤ R2) (hε : 0 ≤ ε) (hβ0 : 0 ≤ β)
    (hβ : β ≤ γ) (hγ : γ ≤ 1 / 2) (hd : d ≤ 3)
    (hen : (1 - β) * (E' - F' - X) ≤ E + Y - e₁ * β - F * (1 - β)) (hY : R2 * Y = 16 * d * γ)
    (hup : R2 * (E - F + 2 * d) ≤ C₁ + ε) (hlow : C₁ - ε ≤ R2 * (e₁ - F + 2 * d))
    (hX : R2 * X ≤ ε) : R2 * (E' - F' + 2 * d) ≤ C₁ + 5 * ε + 96 * γ := by
  have hγ0 : 0 ≤ γ := hβ0.trans hβ
  have h1 := mul_le_mul_of_nonneg_left hen hR
  have h2 := mul_le_mul_of_nonneg_left hlow hβ0
  have h3 : d * γ ≤ 3 * γ := mul_le_mul_of_nonneg_right hd hγ0
  have h5 : β * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right (by linarith) hε
  -- the excess without the cut bonds
  set x := R2 * (E' - F' + 2 * d) - R2 * X - C₁ with hx
  have h4 : (1 - β) * x ≤ 2 * ε + 48 * γ := by
    have e2 : (1 - β) * x = R2 * ((1 - β) * (E' - F' - X)) + (1 - β) * (2 * d * R2) -
        (1 - β) * C₁ := by rw [hx]; ring
    have e3 : R2 * (E + Y - e₁ * β - F * (1 - β)) =
        R2 * (E - F + 2 * d) - β * (R2 * (e₁ - F + 2 * d)) - (1 - β) * (2 * d * R2) + R2 * Y := by
      ring
    rw [e3, hY] at h1
    rw [e2]
    linarith
  have h6 : x ≤ 4 * ε + 96 * γ := by
    by_contra h
    push Not at h
    have h7 : 0 ≤ x := le_trans (by positivity) h.le
    have h8 : 1 / 2 * x ≤ (1 - β) * x := mul_le_mul_of_nonneg_right (by linarith) h7
    linarith
  linarith

end HubbardCoexistence.Phys.Pinned
