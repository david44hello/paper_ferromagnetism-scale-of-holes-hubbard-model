-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Winding.Background
import Mathlib

/-!
# The background estimate summed over all words
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Wind

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Hops of the unmarked background. -/
def fBg (Ψ : Finset (V × V) → Finset V → Conf V → ℝ) (A : Finset (V × V)) (Y : Finset V)
    (S' : Conf V) (a b : V) (σ : Fin 2) : ℝ :=
  if a ∉ pairSites A ∧ b ∉ pairSites A ∧ b ∉ Y then Ψ A Y (pre S' a b σ) else 0

/-- Moves of a mark. -/
def fMk (Ψ : Finset (V × V) → Finset V → Conf V → ℝ) (A : Finset (V × V)) (Y : Finset V)
    (S' : Conf V) (a b : V) (σ : Fin 2) : ℝ :=
  if b ∈ Y ∧ Sgl S' a then Ψ A (insert a (Y.erase b)) (pre S' a b σ) else 0

lemma tag_iter {G : SimpleGraph V} [DecidableRel G.Adj] {U c : ℝ}
    (hT : ∀ j < Fintype.card V, eTag G U (j + 1) ≤ eTag G U j + (U / 2 + c)) {h : ℕ}
    (hh : h ≤ Fintype.card V) :
    ∀ j ≤ h, eTag G U h ≤ eTag G U (h - j) + j * (U / 2 + c) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hT (h - (j + 1)) (by omega)
    rw [show h - (j + 1) + 1 = h - j by omega] at h2
    push_cast
    linarith

section

variable {G : SimpleGraph V} [DecidableRel G.Adj] {U C c : ℝ} {K : V → V → ℝ} {h : ℕ}
  {Ψ : Finset (V × V) → Finset V → Conf V → ℝ}

/-- One set of active marks and one set of pairs. -/
lemma bg_part (s : SignRule (V × Fin 2)) (k : Ker G C K) (hΨ : ∀ A Y S, ¬Compat h A Y S → Ψ A Y S = 0)
    (hc : 0 ≤ c) (hh : h ≤ Fintype.card V)
    (hT : ∀ j < Fintype.card V, eTag G U (j + 1) ≤ eTag G U j + (U / 2 + c))
    (A : Finset (V × V)) (B : Finset V) :
    ∑ Y, ∑ S, (eTag G U h + (U - c) * A.card) * (wB K A Y B * Ψ A Y S ^ 2) ≤
      ∑ Y, ∑ S', (U / 2 * defects S' * (wB K A Y B * Ψ A Y S' ^ 2) - ∑ a, ∑ b, ∑ σ : Fin 2,
        if HopOK G S' a b σ then amp s S' a b σ * (Ψ A Y S' * (wB K A Y B * fBg Ψ A Y S' a b σ +
          (if b ∈ B then 0 else wB K A Y B) * fMk Ψ A Y S' a b σ)) else 0) := by
  have hΨ' : ∀ {A Y S}, Ψ A Y S ≠ 0 → Compat h A Y S := fun {A Y S} h1 => by
    by_contra h2; exact h1 (hΨ A Y S h2)
  let g : Finset V → Conf V → ℝ := fun Y S => Real.sqrt (wB K A Y B) * Ψ A Y S
  have hgB : ∀ Y S, g Y S ≠ 0 → wB K A Y B ≠ 0 ∧ Ψ A Y S ≠ 0 := by
    intro Y S h1
    refine ⟨fun h2 => h1 ?_, right_ne_zero_of_mul h1⟩
    simp [g, h2]
  have hg : ∀ Y S, g Y S ≠ 0 → Compat h A Y S ∧ B ⊆ Y := fun Y S h1 =>
    ⟨hΨ' (hgB Y S h1).2, (wB_ne_zero (hgB Y S h1).1).1⟩
  have hsq : ∀ Y S, g Y S ^ 2 = wB K A Y B * Ψ A Y S ^ 2 := fun Y S => by
    simp only [g, mul_pow, Real.sq_sqrt (wB_nonneg k.pos A Y B)]
  have key := bg_form s G U hg
  simp only [hsq] at key
  have hleft : ∑ Y, ∑ S, (eTag G U h + (U - c) * A.card) * (wB K A Y B * Ψ A Y S ^ 2) ≤
      (eTag G U (h - B.card) + U / 2 * (B.card + 2 * A.card)) *
        ∑ Y, ∑ S, wB K A Y B * Ψ A Y S ^ 2 := by
    have e0 : ∑ Y, ∑ S, (eTag G U h + (U - c) * A.card) * (wB K A Y B * Ψ A Y S ^ 2) =
        (eTag G U h + (U - c) * A.card) * ∑ Y, ∑ S, wB K A Y B * Ψ A Y S ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun Y _ => (Finset.mul_sum _ _ _).symm
    rw [e0]
    by_cases h0 : ∀ Y S, g Y S = 0
    · have : ∑ Y, ∑ S, wB K A Y B * Ψ A Y S ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun Y _ => Finset.sum_eq_zero fun S _ => ?_
        rw [← hsq, h0]; simp
      rw [this]; simp
    · push_neg at h0
      obtain ⟨Y₀, S₀, h0⟩ := h0
      have h1 := (wB_ne_zero (hgB _ _ h0).1).2
      have h2 : B.card ≤ h := (hg _ _ h0).1.card ▸ Finset.card_le_card (hg _ _ h0).2
      have h3 := tag_iter hT hh _ h2
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun Y _ => Finset.sum_nonneg fun S _ =>
        mul_nonneg (wB_nonneg k.pos A Y B) (sq_nonneg _))
      have h4 : (B.card : ℝ) ≤ A.card := by exact_mod_cast h1
      nlinarith [mul_le_mul_of_nonneg_left h4 hc]
  refine hleft.trans (key.trans (le_of_eq ?_))
  refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun S' _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with hhop hbB
  · -- `b` is active
    congr 1
    have e : bgTerm g A B Y S' a b σ = Real.sqrt (wB K A Y B) * fBg Ψ A Y S' a b σ := by
      unfold bgTerm fBg
      simp [hbB, g]
    rw [e]
    simp only [g]
    linear_combination (Ψ A Y S' * fBg Ψ A Y S' a b σ) * Real.mul_self_sqrt (wB_nonneg k.pos A Y B)
  · congr 1
    by_cases h0 : g Y S' = 0
    · rw [h0, zero_mul]
      rcases mul_eq_zero.mp h0 with h1 | h1
      · have := (Real.sqrt_eq_zero (wB_nonneg k.pos A Y B)).mp h1
        simp [this]
      · simp [h1]
    obtain ⟨hco, hBY⟩ := hg _ _ h0
    have e : bgTerm g A B Y S' a b σ =
        Real.sqrt (wB K A Y B) * (fBg Ψ A Y S' a b σ + fMk Ψ A Y S' a b σ) := by
      unfold bgTerm fBg fMk
      rw [mul_add]
      congr 1
      · simp [g]
      · by_cases h1 : b ∈ Y ∧ Sgl S' a
        · rw [if_pos ⟨h1.1, hbB, h1.2⟩, if_pos h1]
          have haY := (hco.sgl_free h1.2).2
          simp only [g]
          rw [wB_move K h1.1 hbB haY fun h2 => haY (hBY h2)]
        · rw [if_neg h1, if_neg fun h2 => h1 ⟨h2.1, h2.2.2⟩, mul_zero]
    rw [e]
    simp only [g]
    linear_combination (Ψ A Y S' * (fBg Ψ A Y S' a b σ + fMk Ψ A Y S' a b σ)) *
      Real.mul_self_sqrt (wB_nonneg k.pos A Y B)
  · rfl

theorem bg_total (s : SignRule (V × Fin 2)) (k : Ker G C K)
    (hΨ : ∀ A Y S, ¬Compat h A Y S → Ψ A Y S = 0)
    (hc : 0 ≤ c) (hh : h ≤ Fintype.card V)
    (hT : ∀ j < Fintype.card V, eTag G U (j + 1) ≤ eTag G U j + (U / 2 + c)) :
    ∑ A, ∑ Y, ∑ S, (eTag G U h + (U - c) * A.card) * (wA K A Y * Ψ A Y S ^ 2) ≤
      ∑ A, ∑ Y, ∑ S', (U / 2 * defects S' * (wA K A Y * Ψ A Y S' ^ 2) - ∑ a, ∑ b, ∑ σ : Fin 2,
        if HopOK G S' a b σ then amp s S' a b σ * (Ψ A Y S' * (wA K A Y * fBg Ψ A Y S' a b σ +
          (wA K A Y - wC K A Y b) * fMk Ψ A Y S' a b σ)) else 0) := by
  refine Finset.sum_le_sum fun A _ => ?_
  have key := Finset.sum_le_sum fun B (_ : B ∈ Finset.univ) => bg_part s k hΨ hc hh hT A B
  have hinact : ∀ Y b, ∑ B, (if b ∈ B then 0 else wB K A Y B) = wA K A Y - wC K A Y b := by
    intro Y b
    rw [← sum_wB, ← sum_wB_mem, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    split_ifs <;> simp
  have e1 : ∑ B, ∑ Y, ∑ S, (eTag G U h + (U - c) * A.card) * (wB K A Y B * Ψ A Y S ^ 2) =
      ∑ Y, ∑ S, (eTag G U h + (U - c) * A.card) * (wA K A Y * Ψ A Y S ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, sum_wB]
  rw [e1] at key
  refine key.trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S' _ => ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_wB]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      sum_wB, hinact]
  · simp

end

end HubbardCoexistence.Phys.Wind
