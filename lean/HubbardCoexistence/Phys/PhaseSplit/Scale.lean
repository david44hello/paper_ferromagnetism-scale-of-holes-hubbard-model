-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Basic.Real.Basic
import Mathlib

/-! # Section 8: the side of the cells -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Split

/-- A power between two exponents: `l` is about `y ^ p` when `R = y ^ 12`. -/
lemma scale_aux (D p : ℕ) (hp : 1 ≤ p) (h1 : 25 ≤ 2 * D * p) (h2 : p * (D + 1) ≤ 23) (hpp : p ≤ 11)
    {σ y : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hy : 2 ^ (D + 1) / σ ≤ y) :
    ∃ l : ℕ, 1 ≤ l ∧ 1 / (l : ℝ) ≤ σ ∧ (y ^ 12) ^ 2 / (l : ℝ) ^ (2 * D) ≤ σ ∧
      (l : ℝ) ^ (D + 1) / (y ^ 12) ^ 2 ≤ σ ∧ (l : ℝ) ≤ σ * y ^ 12 := by
  have h2pow : (1 : ℝ) ≤ 2 ^ (D + 1) := one_le_pow₀ (by norm_num)
  have h22 : (2 : ℝ) ≤ 2 ^ (D + 1) := by
    rw [pow_succ]
    have : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
    linarith
  have hy1 : 1 ≤ y := by
    refine le_trans ?_ hy
    rw [le_div_iff₀ hσ]; linarith
  have hy0 : 0 < y := by linarith
  have hyσ : 2 ^ (D + 1) ≤ σ * y := by rwa [div_le_iff₀' hσ] at hy
  have hyp : 1 ≤ y ^ p := one_le_pow₀ hy1
  set l := ⌈y ^ p⌉₊ with hl
  have l1 : y ^ p ≤ l := Nat.le_ceil _
  have l2 : (l : ℝ) ≤ 2 * y ^ p := by
    have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ y ^ p)).le
    linarith
  have l0 : (0 : ℝ) < l := by linarith
  have hyl : y ≤ y ^ p := le_self_pow₀ hy1 (by omega)
  refine ⟨l, by exact_mod_cast l0, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ l0]
    have : σ * y ≤ σ * l := by gcongr; linarith
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have e1 : (y ^ p) ^ (2 * D) ≤ (l : ℝ) ^ (2 * D) := by gcongr
    have e2 : y ^ 25 ≤ (y ^ p) ^ (2 * D) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hy1 (by nlinarith)
    calc (y ^ 12) ^ 2 = 1 * y ^ 24 := by ring
      _ ≤ (σ * y) * y ^ 24 := by gcongr; linarith
      _ = σ * y ^ 25 := by ring
      _ ≤ σ * (l : ℝ) ^ (2 * D) := by gcongr; linarith
  · rw [div_le_iff₀ (by positivity)]
    calc (l : ℝ) ^ (D + 1) ≤ (2 * y ^ p) ^ (D + 1) := by gcongr
      _ = 2 ^ (D + 1) * y ^ (p * (D + 1)) := by rw [mul_pow, ← pow_mul]
      _ ≤ (σ * y) * y ^ 23 := by gcongr
      _ = σ * (y ^ 12) ^ 2 := by ring
  · calc (l : ℝ) ≤ 2 * y ^ p := l2
      _ ≤ (σ * y) * y ^ 11 := by gcongr; exact h22.trans hyσ
      _ = σ * y ^ 12 := by ring

/-- For `D = 2, 3` there is a side `l` with `R ≪ l ^ D` and `l ^ (D + 1) ≪ R ^ 2`. -/
theorem exists_scale (D : ℕ) (hD : D = 2 ∨ D = 3) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∃ l : ℕ, 1 ≤ l ∧ 1 / (l : ℝ) ≤ σ ∧
      R ^ 2 / (l : ℝ) ^ (2 * D) ≤ σ ∧ (l : ℝ) ^ (D + 1) / R ^ 2 ≤ σ ∧ (l : ℝ) ≤ σ * R := by
  refine ⟨(2 ^ (D + 1) / σ) ^ 12, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  have e : (R ^ ((1 : ℝ) / 12)) ^ 12 = R := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; norm_num
  have hy : 2 ^ (D + 1) / σ ≤ R ^ ((1 : ℝ) / 12) := by
    refine le_of_pow_le_pow_left₀ (n := 12) (by norm_num) (by positivity) ?_
    rw [e]; exact hR
  rcases hD with rfl | rfl
  · have := scale_aux 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hσ hσ1 hy
    rwa [e] at this
  · have := scale_aux 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hσ hσ1 hy
    rwa [e] at this

end HubbardCoexistence.Phys.Split
