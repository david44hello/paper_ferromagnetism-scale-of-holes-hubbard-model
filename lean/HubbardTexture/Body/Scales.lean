-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! # The choice of the side of the cells -/

@[expose] public section

noncomputable section

namespace HubbardTexture

/-- The bounds in terms of `s = ε^{1/20}` and a real `m` of the order `s^{-9}`. -/
private lemma scale_core (D η l₀ s m : ℝ) (hD : 0 < D) (hη : 0 < η) (hs : 0 < s) (hs1 : s ≤ 1)
    (h4 : 4 * D * s ≤ η) (h2 : 2 * D * s ≤ 1) (h0 : |l₀| * s ≤ 1)
    (hm : 0 < m) (hm1 : 1 ≤ s ^ 9 * m) (hm2 : s ^ 9 * m ≤ 2) :
    l₀ ≤ m ∧ D * s ^ 20 * m ^ 2 ≤ η ∧ D * s ^ 20 * m ≤ 1 ∧ D / m ^ 5 ≤ η * (s ^ 20) ^ 2 ∧
      ∀ L : ℝ, (2 * D + |l₀| + 1) / s ^ 20 ≤ L → D * m ≤ L ∧ l₀ ≤ L := by
  have hp : ∀ n : ℕ, s ^ (n + 1) ≤ s := by
    intro n
    have h : s ^ n ≤ 1 := pow_le_one₀ hs.le hs1
    calc s ^ (n + 1) = s ^ n * s := pow_succ s n
      _ ≤ 1 * s := mul_le_mul_of_nonneg_right h hs.le
      _ = s := one_mul s
  have hs2 : s ^ 2 ≤ s := hp 1
  have hs5 : s ^ 5 ≤ s := hp 4
  have hs9 : s ^ 9 ≤ s := hp 8
  have hs11 : s ^ 11 ≤ s := hp 10
  have hs11' : s ^ 11 ≤ 1 := hs11.trans hs1
  have hs20 : s ^ 20 ≤ 1 := pow_le_one₀ hs.le hs1
  have hε : 0 < s ^ 20 := pow_pos hs 20
  have hm5 : 0 < m ^ 5 := pow_pos hm 5
  have hsm : 0 ≤ s ^ 9 * m := (mul_pos (pow_pos hs 9) hm).le
  have hDs : 0 < D * s := mul_pos hD hs
  have hD11 : 0 ≤ D * s ^ 11 := (mul_pos hD (pow_pos hs 11)).le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : |l₀| * s ≤ m * s := by
      calc |l₀| * s ≤ 1 := h0
        _ ≤ s ^ 9 * m := hm1
        _ ≤ s * m := mul_le_mul_of_nonneg_right hs9 hm.le
        _ = m * s := mul_comm s m
    exact (le_abs_self l₀).trans (le_of_mul_le_mul_right h hs)
  · have hsq : (s ^ 9 * m) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hsm hm2 2
    calc D * s ^ 20 * m ^ 2 = D * s ^ 2 * (s ^ 9 * m) ^ 2 := by ring
      _ ≤ D * s ^ 2 * 2 ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 4 * D * s ^ 2 := by ring
      _ ≤ 4 * D * s := mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ ≤ η := h4
  · calc D * s ^ 20 * m = D * s ^ 11 * (s ^ 9 * m) := by ring
      _ ≤ D * s ^ 11 * 2 := mul_le_mul_of_nonneg_left hm2 hD11
      _ = 2 * D * s ^ 11 := by ring
      _ ≤ 2 * D * s := mul_le_mul_of_nonneg_left hs11 (by positivity)
      _ ≤ 1 := h2
  · rw [div_le_iff₀ hm5]
    have h5 : 1 ≤ (s ^ 9 * m) ^ 5 := one_le_pow₀ hm1
    have hDη : D * s ^ 5 ≤ η := by
      have h : D * s ^ 5 ≤ D * s := mul_le_mul_of_nonneg_left hs5 hD.le
      linarith
    calc D = D * 1 := (mul_one D).symm
      _ ≤ D * (s ^ 9 * m) ^ 5 := mul_le_mul_of_nonneg_left h5 hD.le
      _ = D * s ^ 5 * ((s ^ 20) ^ 2 * m ^ 5) := by ring
      _ ≤ η * ((s ^ 20) ^ 2 * m ^ 5) := mul_le_mul_of_nonneg_right hDη (by positivity)
      _ = η * (s ^ 20) ^ 2 * m ^ 5 := by ring
  · intro L hL
    have habs : 0 ≤ |l₀| := abs_nonneg l₀
    constructor
    · refine le_trans ?_ hL
      rw [le_div_iff₀ hε]
      have h : D * s ^ 11 ≤ D * 1 := mul_le_mul_of_nonneg_left hs11' hD.le
      calc D * m * s ^ 20 = D * s ^ 11 * (s ^ 9 * m) := by ring
        _ ≤ D * s ^ 11 * 2 := mul_le_mul_of_nonneg_left hm2 hD11
        _ ≤ 2 * D + |l₀| + 1 := by linarith
    · refine le_trans ?_ hL
      rw [le_div_iff₀ hε]
      calc l₀ * s ^ 20 ≤ |l₀| * s ^ 20 := mul_le_mul_of_nonneg_right (le_abs_self l₀) hε.le
        _ ≤ |l₀| * 1 := mul_le_mul_of_nonneg_left hs20 habs
        _ ≤ 2 * D + |l₀| + 1 := by linarith

/-- With `l` of the order `ε^{-9/20}` the powers of `ε` and `l` that occur in the lower bound are small. -/
theorem scale_choice (D η l₀ : ℝ) (hD : 0 < D) (hη : 0 < η) : ∃ ε₀ C₁ : ℝ, 0 < ε₀ ∧ 0 < C₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ l : ℕ, 1 ≤ l ∧ l₀ ≤ l ∧ D * ε * (l : ℝ) ^ 2 ≤ η ∧ D * ε * l ≤ 1 ∧ D / (l : ℝ) ^ 5 ≤ η * ε ^ 2 ∧
      ∀ L : ℝ, C₁ / ε ≤ L → D * l ≤ L ∧ l₀ ≤ L := by
  have habs : 0 ≤ |l₀| := abs_nonneg l₀
  have hq : 0 < 4 * D / η := div_pos (by linarith) hη
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 1 + 4 * D / η + 2 * D + |l₀| := ⟨_, rfl⟩
  have hK : 0 < K := by
    rw [hKdef]
    linarith
  have hKinv : 0 < 1 / K := one_div_pos.mpr hK
  refine ⟨(1 / K) ^ 20, 2 * D + |l₀| + 1, pow_pos hKinv 20, by linarith, ?_⟩
  intro ε hε hle
  obtain ⟨s, hs, hsε⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 20 = ε :=
    ⟨ε ^ (((20 : ℕ) : ℝ)⁻¹), Real.rpow_pos_of_pos hε _,
      Real.rpow_inv_natCast_pow hε.le (by norm_num)⟩
  subst hsε
  have hsK : s ≤ 1 / K := by
    refine not_lt.mp fun h => ?_
    exact absurd hle (not_le.mpr (pow_lt_pow_left₀ h hKinv.le (by norm_num)))
  have hsK' : s * K ≤ 1 := (le_div_iff₀ hK).mp hsK
  have hexp : s * K = s + 4 * D / η * s + 2 * D * s + |l₀| * s := by
    rw [hKdef]
    ring
  have a1 : 0 ≤ 4 * D / η * s := (mul_pos hq hs).le
  have a2 : 0 ≤ 2 * D * s := by positivity
  have a3 : 0 ≤ |l₀| * s := mul_nonneg habs hs.le
  have hs1 : s ≤ 1 := by linarith
  have h2 : 2 * D * s ≤ 1 := by linarith
  have h0 : |l₀| * s ≤ 1 := by linarith
  have h4 : 4 * D * s ≤ η := by
    have h : 4 * D / η * s ≤ 1 := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hη] at h
    linarith
  have hs9 : 0 < s ^ 9 := pow_pos hs 9
  have hs9' : s ^ 9 ≤ 1 := pow_le_one₀ hs.le hs1
  have hinv0 : 0 ≤ (s ^ 9)⁻¹ := (inv_pos.mpr hs9).le
  have hinv : s ^ 9 * (s ^ 9)⁻¹ = 1 := mul_inv_cancel₀ hs9.ne'
  have ha1 : 1 ≤ (s ^ 9)⁻¹ := (one_le_inv₀ hs9).mpr hs9'
  obtain ⟨l, hc1, hc2⟩ : ∃ l : ℕ, (s ^ 9)⁻¹ ≤ (l : ℝ) ∧ (l : ℝ) < (s ^ 9)⁻¹ + 1 :=
    ⟨⌈(s ^ 9)⁻¹⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one hinv0⟩
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := ha1.trans hc1
  have hl0 : (0 : ℝ) < (l : ℝ) := lt_of_lt_of_le one_pos hl1
  have hm1 : 1 ≤ s ^ 9 * (l : ℝ) := by
    calc (1 : ℝ) = s ^ 9 * (s ^ 9)⁻¹ := hinv.symm
      _ ≤ s ^ 9 * (l : ℝ) := mul_le_mul_of_nonneg_left hc1 hs9.le
  have hm2 : s ^ 9 * (l : ℝ) ≤ 2 := by
    calc s ^ 9 * (l : ℝ) ≤ s ^ 9 * ((s ^ 9)⁻¹ + 1) := mul_le_mul_of_nonneg_left hc2.le hs9.le
      _ = 1 + s ^ 9 := by rw [mul_add, hinv, mul_one]
      _ ≤ 2 := by linarith
  obtain ⟨c1, c2, c3, c4, c5⟩ :=
    scale_core D η l₀ s (l : ℝ) hD hη hs hs1 h4 h2 h0 hl0 hm1 hm2
  exact ⟨l, by exact_mod_cast hl1, c1, c2, c3, c4, c5⟩

end HubbardTexture
