-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Rotation
import HubbardCoexistence.Phys.Compare.Density
import Mathlib

/-! # Lemma 4.1: energy comparison on a finite bipartite graph of bounded degree -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open Compare

/-- Filling one vacancy of the projected model costs a bounded energy. -/
theorem tj_fill (Δ : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) (r : ℕ),
      DegLe G Δ → 0 ≤ J → J ≤ 1 → r + 1 ≤ Fintype.card V →
      eTJ G J r ≤ eTJ G J (r + 1) + C := by
  refine ⟨Δ + 1, by positivity, ?_⟩
  intro V _ _ G _ J r hG hJ _ hr
  have := tj_fill_one (stdSign V) hG hJ hr
  unfold eTJ
  linarith

/-- The two smallness conditions on `1 / U`. -/
private lemma large_U {C : ℝ} (hC : 0 < C) {Δ : ℕ} {U₀ U : ℝ} (hU₀ : 0 < U₀)
    (hU : U₀ + 1 + 4 * (C + 4 * Δ) ≤ U) : U₀ ≤ U ∧ 0 < U ∧ C / U + 4 * Δ ≤ 3 * U / 8 ∧
      2 * (C / U) + 3 * Δ ≤ 7 * U / 8 := by
  have hΔ : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  have h1 : 1 ≤ U := by linarith
  have h2 : C / U ≤ C := div_le_self hC.le h1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Equation (4.2) for the tagged model. -/
theorem density_tag (Δ : ℕ) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (h : ℕ),
      DegLe G Δ → Bipartite G → U₀ ≤ U → h ≤ Fintype.card V →
      |eTag G U h - U * h / 2 - eTJ G (4 / U) h| ≤ C * Fintype.card V / U ^ 2 := by
  obtain ⟨U₀, C, hU₀, hC, hrot⟩ := rotation_form Δ
  refine ⟨U₀ + 1 + 4 * (C + 4 * Δ), C, by positivity, hC, ?_⟩
  intro V _ _ G _ U h hG hb hU hh
  obtain ⟨hU1, hU2, hU3, _⟩ := large_U hC hU₀ hU
  obtain ⟨W, hW1, hW2, hW3⟩ := hrot V G (stdSign (V × Fin 2)) U hG hU1
  have hW : RotData (stdSign (V × Fin 2)) G U C W := ⟨hW1, hW2, hW3⟩
  obtain ⟨g, hg⟩ := exists_vacGauge G hb (stdSign (V × Fin 2)) (stdSign V)
  have h1 := tag_upper hg hG hW hh
  have h2 := tag_lower hg hG hW hU2 hU3 hh
  unfold eTag eTJ
  rw [abs_le]
  constructor <;> linarith

/-- Equation (4.1) for the physical model. -/
theorem density_hub (Δ : ℕ) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (h : ℕ),
      DegLe G Δ → Bipartite G → U₀ ≤ U → h ≤ Fintype.card V →
      |eHub G U (Fintype.card V - h) - U * h / 2 - eTJ G (4 / U) h| ≤
        C * (Fintype.card V / U ^ 2 + h / U) := by
  obtain ⟨U₀, C, hU₀, hC, hrot⟩ := rotation_form Δ
  refine ⟨U₀ + 1 + 4 * (C + 4 * Δ), C, by positivity, hC, ?_⟩
  intro V _ _ G _ U h hG hb hU hh
  obtain ⟨hU1, hU2, _, hU4⟩ := large_U hC hU₀ hU
  obtain ⟨W, hW1, hW2, hW3⟩ := hrot V G (stdSign (V × Fin 2)) U hG hU1
  have hW : RotData (stdSign (V × Fin 2)) G U C W := ⟨hW1, hW2, hW3⟩
  obtain ⟨g, hg⟩ := exists_vacGauge G hb (stdSign (V × Fin 2)) (stdSign V)
  have h1 := hub_upper hg hG hW hh
  have h2 := hub_lower hg hG hW hU2 hU4 hh
  have e : C * (Fintype.card V / U ^ 2 + h / U) = C * Fintype.card V / U ^ 2 + C / U * h := by ring
  unfold eHub eTJ
  rw [e, abs_le]
  constructor <;> linarith

end HubbardCoexistence.Phys
