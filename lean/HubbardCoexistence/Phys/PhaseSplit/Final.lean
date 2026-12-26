-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseSplit.Numbers
public import HubbardCoexistence.Phys.PhaseSplit.Params
import Mathlib

/-! # Section 8: the error terms are small for good parameters -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Split

variable {a c η c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ cl τ ε₀ θ σ δ₀ : ℝ} {K q D l : ℕ} {P R N : ℝ}

/-- The number of holes at density close to `c / R^D`. -/
lemma hole_count (hc : 0 < c) (hδ : δ₀ ≤ c / 2) (hN : 0 < N) (hR : 0 < R) (hPN : P * (R ^ D * R ^ 2) = N)
    {h : ℕ} (hd : |(h : ℝ) * R ^ D / N - c| ≤ δ₀) :
    c / 2 * N ≤ (h : ℝ) * R ^ D ∧ (h : ℝ) * R ^ D ≤ 2 * c * N ∧ 1 ≤ h ∧
      (h : ℝ) ≤ 2 * c * (P * R ^ 2) := by
  obtain ⟨hd1, hd2⟩ := abs_le.mp hd
  have hh1 : c / 2 * N ≤ (h : ℝ) * R ^ D := by
    rw [← le_div_iff₀ hN]; linarith
  have hh2 : (h : ℝ) * R ^ D ≤ 2 * c * N := by
    rw [← div_le_iff₀ hN]; linarith
  refine ⟨hh1, hh2, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos h with h0 | h0
    · rw [h0] at hh1
      have : 0 < c / 2 * N := by positivity
      rw [Nat.cast_zero, zero_mul] at hh1
      linarith
    · exact h0
  · refine le_of_mul_le_mul_right ?_ (by positivity : 0 < R ^ D)
    calc _ ≤ 2 * c * N := hh2
      _ = 2 * c * (P * (R ^ D * R ^ 2)) := by rw [hPN]
      _ = _ := by ring

/-- The total number of vacancies. -/
lemma vac_count {h x : ℝ} (h0 : 0 ≤ x) (hh : 0 ≤ h) (hδ : δ₀ ≤ 1) (hx : x ≤ δ₀ * h)
    (hb : h ≤ 2 * c * (P * R ^ 2)) : h ≤ h + x ∧ h + x ≤ 4 * c * (P * R ^ 2) := by
  have : δ₀ * h ≤ 1 * h := by gcongr
  constructor <;> linarith

/-- The amplitude threshold. -/
lemma threshold (hR : 0 < R) (hε : 0 < ε₀) (hε1 : ε₀ ≤ 1) (K : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ^ 2 = ε₀ ^ 2 / R ^ D ∧ 0 < ε * Real.exp (-K) ∧
      1 / (ε * Real.exp (-K)) ^ 2 = Real.exp K ^ 2 / ε₀ ^ 2 * R ^ D ∧
      (ε * Real.exp (-K)) ^ 2 ≤ ε₀ / R ^ D := by
  have hq : 0 < ε₀ ^ 2 / R ^ D := by positivity
  have hs := Real.sq_sqrt hq.le
  have hp := Real.sqrt_pos.mpr hq
  refine ⟨Real.sqrt (ε₀ ^ 2 / R ^ D), hp, hs, by positivity, ?_, ?_⟩
  · rw [mul_pow, hs, Real.exp_neg]
    have := Real.exp_pos (K : ℝ)
    field_simp
  · rw [mul_pow, hs]
    have h1 : Real.exp (-(K : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
    have h2 : Real.exp (-(K : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ (Real.exp_pos _).le h1
    have h3 : ε₀ ^ 2 ≤ ε₀ := by nlinarith
    calc ε₀ ^ 2 / R ^ D * Real.exp (-(K : ℝ)) ^ 2 ≤ ε₀ ^ 2 / R ^ D * 1 := by gcongr
      _ = ε₀ ^ 2 / R ^ D := mul_one _
      _ ≤ _ := by gcongr

/-- A side between `R / 2` and `R` that is a multiple of `l`. -/
lemma macro_side (hl : 1 ≤ l) (hlR : (l : ℝ) ≤ R) :
    ∃ m : ℕ, 1 ≤ m ∧ R / 2 ≤ ((l * m : ℕ) : ℝ) ∧ ((l * m : ℕ) : ℝ) ≤ R := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have h1 : 1 ≤ R / l := by rwa [le_div_iff₀ hl0, one_mul]
  have h2 : 1 ≤ ⌊R / l⌋₊ := Nat.le_floor (by simpa using h1)
  have h3 := Nat.floor_le (by linarith : 0 ≤ R / l)
  have h4 := Nat.lt_floor_add_one (R / l)
  have h5 : (1 : ℝ) ≤ ⌊R / l⌋₊ := by exact_mod_cast h2
  refine ⟨⌊R / l⌋₊, h2, ?_, ?_⟩
  · push_cast
    rw [div_lt_iff₀ hl0] at h4
    nlinarith
  · push_cast
    rw [le_div_iff₀ hl0] at h3
    linarith

/-- A box side between `b R / 2` and `b R`. -/
lemma box_side {b : ℝ} {L : ℕ} (hb1 : b ≤ 1) (hR : 0 < R) (hbR : 2 ≤ b * R) (hRL : R ≤ L) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ L ∧ b * R / 2 ≤ m ∧ (m : ℝ) ≤ b * R := by
  have f1 := Nat.floor_le (by linarith : 0 ≤ b * R)
  have f2 := Nat.lt_floor_add_one (b * R)
  refine ⟨⌊b * R⌋₊, Nat.le_floor (by push_cast; linarith), ?_, by linarith, f1⟩
  have : ((⌊b * R⌋₊ : ℕ) : ℝ) ≤ L := by nlinarith
  exact_mod_cast this

section Good

variable (hp : GoodParams a c η c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ cl τ ε₀ θ σ δ₀ K q)
include hp

lemma final_kin (hc : 0 < c) (hP : 0 ≤ P) (hl : 1 ≤ l) (h1 : R ^ 2 / (l : ℝ) ^ (2 * D) ≤ σ)
    {KΦ KΨ H : ℝ} (hΦ : KΦ ≤ (c₈ * c + δ₀) * P) (hH : H ≤ 4 * c * (P * R ^ 2))
    (h : KΨ ≤ (1 + θ) * KΦ + (1 + 1 / θ) * (c₅ * q / (l : ℝ) ^ D) ^ 2 * H) :
    KΦ ≤ 2 * (c₈ * c) * P ∧ KΨ ≤ 5 * (c₈ * c) * P ∧
      KΨ ≤ KΦ + (2 * (c₈ * c) * θ + (1 + 1 / θ) * (c₅ * q) ^ 2 * (4 * c) * σ) * P := by
  have hθ := hp.θ_pos
  have hx := kin_extra (g := c₅ * q) hl hP h1 (by positivity : 0 ≤ 1 + 1 / θ) hc.le hH
  have h2 : KΦ ≤ 2 * (c₈ * c) * P := by
    refine hΦ.trans ?_
    gcongr
    linarith [hp.δ_τ, hp.τ_c, hp.τ_pos]
  have h3 : θ * KΦ ≤ 2 * (c₈ * c) * θ * P := by
    calc θ * KΦ ≤ θ * (2 * (c₈ * c) * P) := by gcongr
      _ = _ := by ring
  have h4 : KΨ ≤ KΦ + (2 * (c₈ * c) * θ + (1 + 1 / θ) * (c₅ * q) ^ 2 * (4 * c) * σ) * P := by linarith
  refine ⟨h2, h4.trans ?_, h4⟩
  have h5 : 0 ≤ c₈ * c := by linarith [hp.τ_c, hp.τ_pos]
  have h6 : 2 * (c₈ * c) * θ ≤ 2 * (c₈ * c) * 1 := by gcongr; exact hp.θ_one
  have h7 : (2 * (c₈ * c) * θ + (1 + 1 / θ) * (c₅ * q) ^ 2 * (4 * c) * σ) * P ≤
      (2 * (c₈ * c) * 1 + c₈ * c) * P :=
    mul_le_mul_of_nonneg_right (add_le_add h6 hp.σ_kin) hP
  linarith

lemma final_small (hR : 0 < R) (hN : 0 ≤ N) (hc₆ : 0 < c₆) (hc₈ : 0 < c₈) (hc : 0 < c) {J : ℝ} (hJ : 0 < J)
    (hJR : J * (R ^ D * R ^ 2) = 1) {m : ℕ} (hm : R / 2 ≤ m) (hm' : (m : ℝ) ≤ R) {ε X k A : ℝ}
    (hε : ε ^ 2 = ε₀ ^ 2 / R ^ D)
    (hX : X ≤ (2 * (c₈ * c) * θ + (1 + 1 / θ) * (c₅ * q) ^ 2 * (4 * c) * σ) * (J * N) +
      δ₀ * (J * N) + c₂ * σ * (J * N)) (hk : k ≤ 5 * (c₈ * c) * (J * N)) (hy : N / l ≤ σ * N)
    (h : J * A ≤ c₆ * X + c₆ * (k / (K : ℝ) ^ 2 + ε ^ 2 * N / (m : ℝ) ^ 2) +
      c₆ * J * (ε ^ 2 * (m : ℝ) ^ D * N + N / l)) : A ≤ 5 * τ * N := by
  have h1 := small_bound hR hN hJ rfl hJR hm hm' hc₆.le hε (hX.trans (le_of_eq (by ring :
    _ = (2 * (c₈ * c) * θ + (1 + 1 / θ) * (c₅ * q) ^ 2 * (4 * c) * σ + δ₀ + c₂ * σ) * (J * N)))) hk hy h
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hN)
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hp.K_one
  have h2 : c₆ * (5 * (c₈ * c) / (K : ℝ) ^ 2) ≤ τ := by
    refine le_trans ?_ hp.K_cut
    rw [← mul_div_assoc]
    gcongr
    nlinarith
  have h3 : c₆ * (5 * ε₀ ^ 2) ≤ τ := by
    refine le_trans ?_ hp.ε_cut
    have := hp.ε_pos
    have := hp.ε_one
    gcongr
    nlinarith
  have h4 := hp.θ_cut
  have h5 := hp.σ_cut
  have h6 := hp.δ_cut
  linarith

lemma final_leak (hl : 1 ≤ l) (hD : 1 ≤ D) (hR : 0 < R) (hN : 0 ≤ N) (hPN : P * (R ^ D * R ^ 2) = N)
    (hc : 0 < c) (hc₅ : 0 < c₅) (hc₈ : 0 < c₈)
    (h2 : (l : ℝ) ^ (D + 1) / R ^ 2 ≤ σ) {k H δ B S : ℝ}
    (hδ : 1 / δ ^ 2 = Real.exp K ^ 2 / ε₀ ^ 2 * R ^ D) (hk : k ≤ 2 * (c₈ * c) * P)
    (hH : H ≤ 4 * c * (P * R ^ 2)) (hB : B ≤ 4 / δ ^ 2 * S)
    (hS : S ≤ c₅ * (l : ℝ) ^ 2 * k + c₅ / q * H) : B ≤ 2 * τ * N := by
  have h1 := leak_bound hl hD hR hN hPN h2 (by positivity : 0 ≤ Real.exp K ^ 2 / ε₀ ^ 2) hc₅.le hc.le
    hc₈.le (by positivity : 0 ≤ c₅ / q) hδ hk hH
  have h3 : B ≤ 4 / δ ^ 2 * (c₅ * (l : ℝ) ^ 2 * k + c₅ / q * H) := hB.trans (by gcongr)
  refine h3.trans (h1.trans ?_)
  gcongr
  have h4 := hp.σ_leak
  have h5 := hp.q_leak
  have h6 : 16 * (Real.exp K ^ 2 / ε₀ ^ 2) * c * (c₅ / q) =
    16 * (Real.exp K ^ 2 / ε₀ ^ 2) * c * c₅ / q := by ring
  rw [h6]
  linarith

lemma final_mixed (hR : 0 < R) (hN : 0 ≤ N) (hPN : P * (R ^ D * R ^ 2) = N)
    (hc : 0 < c) (hc₄ : 0 < c₄) (hc₈ : 0 < c₈) (ha : 0 < a)
    (h2 : (l : ℝ) ^ (D + 1) / R ^ 2 ≤ σ) {k δ C : ℝ}
    (hδ : 1 / δ ^ 2 = Real.exp K ^ 2 / ε₀ ^ 2 * R ^ D) (hk : k ≤ 5 * (c₈ * c) * P)
    (hC : C ≤ c₄ * (l : ℝ) ^ (D + 1) / δ ^ 2 * k) : C ≤ τ * N ∧ a * C ≤ τ * N := by
  have h1 := hC.trans (mixed_bound hR hN hPN h2 (by positivity : 0 ≤ Real.exp K ^ 2 / ε₀ ^ 2) hc₄.le
    (by positivity : 0 ≤ c₈ * c) hδ hk)
  constructor
  · refine h1.trans ?_
    gcongr
    exact hp.σ_mix
  · calc a * C ≤ a * (c₄ * (Real.exp K ^ 2 / ε₀ ^ 2) * (5 * (c₈ * c)) * σ * N) := by gcongr
      _ = a * (c₄ * (Real.exp K ^ 2 / ε₀ ^ 2) * (5 * (c₈ * c))) * σ * N := by ring
      _ ≤ _ := by gcongr; exact hp.σ_mix'

/-- The total exchange deficit of the cells. -/
lemma final_all (hN : 0 ≤ N) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) {L X M S : ℝ} (hy : N / l ≤ σ * N)
    (hy' : N / L ≤ σ * N) (h1 : M - X ≤ (c₈ * c + δ₀) * N) (h2 : |M - a * N| ≤ c₃ * N / L)
    (h3 : X ≤ S + c₂ * N / l) : a * N - S ≤ (c₈ * c + 2 * τ) * N := by
  have h4 := (abs_le.mp h2).1
  have h5 : c₃ * N / L ≤ c₃ * (σ * N) := by rw [mul_div_assoc]; gcongr
  have h6 : c₂ * N / l ≤ c₂ * (σ * N) := by rw [mul_div_assoc]; gcongr
  have h7 : (c₃ + c₂) * σ * N ≤ τ * N := by gcongr; exact hp.σ_max
  have h8 : 1 * δ₀ * N ≤ τ * N := by gcongr; exact hp.δ_τ
  linarith

lemma final_vac (hc : 0 < c) (hN : 0 ≤ N) (hR : 1 ≤ σ * R) (hR0 : 0 < R) (hD : 1 ≤ D)
    (hPN : P * (R ^ D * R ^ 2) = N) (hP : 0 ≤ P) {H : ℝ}
    (hH : H ≤ 4 * c * (P * R ^ 2)) : H ≤ η * N := by
  have hR1 : 1 ≤ R := by nlinarith [hp.σ_one, hp.σ_pos]
  have h1 : R ≤ R ^ D := le_self_pow₀ hR1 (by omega)
  have h2 : 1 ≤ σ * R ^ D := hR.trans (by gcongr; exact hp.σ_pos.le)
  calc H ≤ 4 * c * (P * R ^ 2) := hH
    _ = 4 * c * (P * R ^ 2) * 1 := (mul_one _).symm
    _ ≤ 4 * c * (P * R ^ 2) * (σ * R ^ D) := by gcongr
    _ = 4 * c * σ * (P * (R ^ D * R ^ 2)) := by ring
    _ ≤ η * N := by rw [hPN]; gcongr; exact hp.σ_vac

lemma final_window (hη : 0 < η) (hc₅ : 0 < c₅) (hl : 1 ≤ l) (hD : 1 ≤ D) (hs : 1 / (l : ℝ) ≤ σ) {w : ℝ}
    (hw : w ≤ 1 / η) : c₅ * w * q / (l : ℝ) ^ D ≤ η := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h1 : (l : ℝ) ≤ (l : ℝ) ^ D := le_self_pow₀ hl1 (by omega)
  have h2 : 1 / (l : ℝ) ^ D ≤ σ := le_trans (by gcongr) hs
  calc c₅ * w * q / (l : ℝ) ^ D = c₅ * w * q * (1 / (l : ℝ) ^ D) := by ring
    _ ≤ c₅ * (1 / η) * q * σ := by gcongr
    _ ≤ η := hp.σ_win

end Good

end HubbardCoexistence.Phys.Split
