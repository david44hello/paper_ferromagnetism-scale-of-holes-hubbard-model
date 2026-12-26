-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Winding.BackgroundSum
public import HubbardCoexistence.Phys.Winding.Schur
import Mathlib

/-!
# Indices of the marginals, recovery of a configuration from its source, and neighbour counts
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Wind

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Index of a marginal: designated pairs, marks, occupation set. -/
abbrev St (V : Type*) : Type _ := Finset (V × V) × Finset V × Conf V

/-! ### Recovering a configuration from its source -/

section Recover

variable {α : Type*} [DecidableEq α]

lemma rec_swap {A : Finset α} {p q : α} (hp : p ∈ A) (hq : q ∉ A) :
    insert p ((insert q (A.erase p)).erase q) = A := by
  rw [Finset.erase_insert (fun h => hq (Finset.mem_of_mem_erase h)), Finset.insert_erase hp]

lemma rec_join {A : Finset α} {p q₁ q₂ : α} (hp : p ∈ A) (h1 : q₁ ∉ A) (h2 : q₂ ∉ A) (h : q₁ ≠ q₂) :
    insert p (((insert q₁ (insert q₂ (A.erase p))).erase q₁).erase q₂) = A := by
  rw [Finset.erase_insert, Finset.erase_insert (fun h => h2 (Finset.mem_of_mem_erase h)),
    Finset.insert_erase hp]
  rw [Finset.mem_insert, not_or]
  exact ⟨h, fun h => h1 (Finset.mem_of_mem_erase h)⟩

end Recover

lemma pre_back {G : SimpleGraph V} {S' : Conf V} {a b : V} {σ : Fin 2} (h : HopOK G S' a b σ) :
    hopTo (a, σ) (b, σ) (pre S' a b σ) = S' := hopTo_back h.2.1 h.2.2

/-! ### Counting neighbours -/

section Count

variable {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}

omit [DecidableEq V] in
lemma nbr_const (hG : DegLe G Δ) {e : ℝ} (he : 0 ≤ e) (x : V) :
    ∑ y, (if G.Adj x y then e else 0) ≤ Δ * e := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG x) he

lemma pair_nbr (hG : DegLe G Δ) {e : ℝ} (he : 0 ≤ e) (A : Finset (V × V)) (q : V × V → V) :
    ∑ l : (V × V) × V × Fin 2, (if l.1 ∈ A ∧ G.Adj (q l.1) l.2.1 then e else 0) ≤
      2 * Δ * A.card * e := by
  have h0 : ∑ l : (V × V) × V × Fin 2, (if l.1 ∈ A ∧ G.Adj (q l.1) l.2.1 then e else 0) =
      ∑ p : V × V, if p ∈ A then ∑ y : V, (if G.Adj (q p) y then 2 * e else 0) else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_prod_type]
    by_cases hp : p ∈ A
    · rw [if_pos hp]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : G.Adj (q p) y <;> simp [hp, hy, two_mul]
    · simp [hp]
  rw [h0]
  calc _ = ∑ p ∈ A, ∑ y, (if G.Adj (q p) y then 2 * e else 0) := by simp
    _ ≤ ∑ p ∈ A, Δ * (2 * e) := Finset.sum_le_sum fun p _ => nbr_const hG (by positivity) _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end Count

/-- Weight of a marginal. -/
def wS (K : V → V → ℝ) (x : St V) : ℝ := wA K x.1 x.2.1

end HubbardCoexistence.Phys.Wind
