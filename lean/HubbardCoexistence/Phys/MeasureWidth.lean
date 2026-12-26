-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseMeasure
public import HubbardCoexistence.Phys.PhaseCells
import Mathlib

/-! # Lemma 6.1 on the torus with a real width of the measurement

`torus_measurement` has an integer number `q` of steps. For a width `0 < w ≤ 1` take `q = ⌈1 / w⌉`, so that
`1 / q ≤ w` and `q ≤ 2 / w`. -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators

/-- The number of steps for a width `w`. -/
theorem exists_steps {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    ∃ q : ℕ, 1 ≤ q ∧ 1 / (q : ℝ) ≤ w ∧ (q : ℝ) ≤ 2 / w := by
  have h1 : 1 ≤ 1 / w := (one_le_div hw).2 hw1
  have hq : 1 ≤ ⌈1 / w⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have hq0 : (0 : ℝ) < ⌈1 / w⌉₊ := by exact_mod_cast hq
  refine ⟨⌈1 / w⌉₊, hq, ?_, ?_⟩
  · rw [div_le_iff₀ hq0, ← div_le_iff₀' hw]
    exact Nat.le_ceil _
  · have h2 := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 1 / w)).le
    have h3 : 2 / w = 1 / w + 1 / w := by ring
    linarith

/-- Lemma 6.1 on the torus for a unit vector and a width `w`. -/
theorem torus_measurement_width (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (l h : ℕ) (w : ℝ) (s : SignRule (Site d L)) (φ : TJConf (Site d L) → ℂ),
      1 ≤ l → 100 * l ≤ L → 0 < w → w ≤ 1 → SuppOn (fun η => (holes η).card = h) φ → nsq φ = 1 →
      ∃ (n : ℕ) (Ψ : Fin n → TJConf (Site d L) → ℂ) (r : Fin n → (Fin d → Fin (L + 1)) → ℝ),
        (∀ ω, SuppOn (fun η => (holes η).card = h) (Ψ ω)) ∧ (∀ ω i, 0 ≤ r ω i) ∧
        (∑ ω, nsq (Ψ ω)) = 1 ∧
        (∀ ω, torEnergy (vacAmp (Ψ ω)) ≤ kin s (torusGraph d L) (Ψ ω)) ∧
        (∑ ω, kin s (torusGraph d L) (Ψ ω)) ≤
          (Real.sqrt (kin s (torusGraph d L) φ) + C * Real.sqrt h / (w * (l : ℝ) ^ d)) ^ 2 ∧
        (∀ i, ∑ ω, cellSinglets l i (Ψ ω) = cellSinglets l i φ) ∧
        (∀ i, ∑ ω, |cellSinglets l i (Ψ ω) - r ω i * cellCard d L l i * nsq (Ψ ω)| ≤
          C * w * cellCard d L l i) ∧
        (∑ ω, ∑ x, vacProb x (Ψ ω) * r ω (torCell l x)) ≤
          C * (l : ℝ) ^ 2 * kin s (torusGraph d L) φ + C * w * h ∧
        ∀ (x : Site d L) (W : Window d) (σ τ : W → Fin 2),
          (Function.Injective fun i : W => toTorus L i.1) →
          ‖∑ ω, windowMat (Ψ ω) x W σ τ - windowMat φ x W σ τ‖ ≤ C * W.card / (w * (l : ℝ) ^ d) := by
  obtain ⟨C, hC, hmain⟩ := torus_measurement d hd
  refine ⟨2 * C, by positivity, fun L _ l h w s φ hl hlL hw hw1 hφ h1 => ?_⟩
  obtain ⟨q, hq, hqw, hq2⟩ := exists_steps hw hw1
  obtain ⟨n, Ψ, r, hΨ, hr, hsum, hkin, hcell, hread, hleak, hwin⟩ := hmain L l q h s φ hl hlL hq hφ
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hk : 0 ≤ kin s (torusGraph d L) φ := Plaquette.kin_nonneg s φ
  have hCq : C / q ≤ 2 * C * w := by
    have h2 : C * (1 / q) ≤ C * w := mul_le_mul_of_nonneg_left hqw hC.le
    have h3 : 0 ≤ C * w := by positivity
    rw [div_eq_mul_one_div]; linarith
  have hqC : ∀ {a : ℝ}, 0 ≤ a → C * q / (l : ℝ) ^ d * a ≤ 2 * C * a / (w * (l : ℝ) ^ d) := by
    intro a ha
    calc C * q / (l : ℝ) ^ d * a ≤ C * (2 / w) / (l : ℝ) ^ d * a := by gcongr
      _ = 2 * C * a / (w * (l : ℝ) ^ d) := by field_simp
  simp only [h1, mul_one] at hsum hkin hread hleak hwin
  refine ⟨n, Ψ, r, hΨ, hr, hsum, fun ω => torEnergy_vacAmp_le (by omega) s (Ψ ω), ?_, hcell,
    fun i => ?_, ?_, fun x W σ τ hW => ?_⟩
  · refine hkin.trans (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ?_) 2)
    exact hqC (Real.sqrt_nonneg _)
  · exact (hread i).trans (mul_le_mul_of_nonneg_right hCq (Nat.cast_nonneg _))
  · refine hleak.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right hCq (Nat.cast_nonneg _)))
    gcongr
    linarith
  · refine (hwin x W σ τ hW).trans (le_of_eq_of_le ?_ (hqC (Nat.cast_nonneg W.card)))
    ring

end HubbardCoexistence.Phys
