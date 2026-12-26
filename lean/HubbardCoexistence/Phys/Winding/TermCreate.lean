-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Winding.Count
import Mathlib

/-! # Creation of designated pairs -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Wind

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {U C : ℝ} {K : V → V → ℝ} {h Δ : ℕ}
  {Φ : St V → ℝ}

/-- Creation of designated pairs. -/
lemma term_create (k : Ker G C K) (hG : DegLe G Δ) (hU : 0 < U)
    (hΦ : ∀ x, Φ x ≠ 0 → Compat h x.1 x.2.1 x.2.2) :
    ∑ x : St V, ∑ l : (V × V) × Fin 2,
      (if HopOK G x.2.2 l.1.1 l.1.2 l.2 ∧ l.1 ∈ x.1 then
        wS K x * (|Φ x| * |Φ (x.1.erase l.1, x.2.1, pre x.2.2 l.1.1 l.1.2 l.2)|) else 0) ≤
      ∑ x : St V, (U / 16 * x.1.card + 16 / U * (Δ * C ^ 3 * (h + x.1.card + 1))) *
        (wS K x * Φ x ^ 2) := by
  have hC := k.C_pos.le
  have hw : ∀ x, 0 ≤ wS K x := fun x => wA_nonneg k.pos _ _
  refine schur (X := St V) (L := (V × V) × Fin 2) (L' := (V × V) × Fin 2) Φ (wS K) (fun x l => HopOK G x.2.2 l.1.1 l.1.2 l.2 ∧ l.1 ∈ x.1)
    (fun x l => wS K x) (fun _ _ => U / 32)
    (fun x l => (x.1.erase l.1, x.2.1, pre x.2.2 l.1.1 l.1.2 l.2))
    (fun x l => l)
    (fun x l => if G.Adj l.1.1 l.1.2 ∧ l.1 ∉ x.1 then 8 / U * wA K (insert l.1 x.1) x.2.1 else 0)
    _ _ (fun x l => hw x) (fun _ _ _ => by positivity) ?_ ?_ ?_ ?_ ?_
  · intro x _
    calc _ ≤ ∑ l : (V × V) × Fin 2, (if l.1 ∈ x.1 then wS K x * (U / 32) else 0) := by
          refine Finset.sum_le_sum fun l _ => ?_
          have := mul_nonneg (hw x) (show 0 ≤ U / 32 by positivity)
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exact absurd h1.2 h2
          · exact this
          · exact le_rfl
      _ = _ := by
          rw [Fintype.sum_prod_type]
          have h2 : ∀ p : V × V, ∑ _σ : Fin 2, (if p ∈ x.1 then wS K x * (U / 32) else 0) =
              if p ∈ x.1 then wS K x * (U / 16) else 0 := by
            intro p
            rw [Fin.sum_univ_two]
            split_ifs <;> ring
          simp only [h2]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          ring
  · rintro ⟨A, Y, S'⟩ ⟨⟨a, b⟩, σ⟩ ⟨hop, hp⟩ h1 _
    simp only at hop hp h1 ⊢
    rw [if_pos ⟨hop.1, Finset.notMem_erase _ _⟩, Finset.insert_erase hp]
    unfold wS
    simp only
    refine le_of_eq ?_
    field_simp
    ring
  · intro x l
    split_ifs
    · exact mul_nonneg (by positivity) (wA_nonneg k.pos _ _)
    · exact le_rfl
  · intro x hx
    have h1 := k.wA_insert hG x.1 x.2.1
    rw [(hΦ x hx).card] at h1
    calc _ = 16 / U * ∑ a, ∑ b, (if G.Adj a b ∧ (a, b) ∉ x.1 then wA K (insert (a, b) x.1) x.2.1
            else 0) := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Fin.sum_univ_two]
          split_ifs <;> ring
      _ ≤ 16 / U * (Δ * C ^ 3 * (h + x.1.card + 1) * wA K x.1 x.2.1) := by gcongr
      _ = _ := by unfold wS; ring
  · rintro ⟨A, Y, S'⟩ ⟨⟨a, b⟩, σ⟩ ⟨A₁, Y₁, S₁⟩ ⟨⟨a₁, b₁⟩, σ₁⟩ ⟨hop, hp⟩ ⟨hop₁, hp₁⟩ h1 h2 _ e1 e2
    simp only [Prod.mk.injEq] at hop hp hop₁ hp₁ e1 e2 ⊢
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e2
    obtain ⟨e3, rfl, e4⟩ := e1
    refine ⟨⟨?_, rfl, ?_⟩, ⟨rfl, rfl⟩, rfl⟩
    · rw [← Finset.insert_erase hp, e3, Finset.insert_erase hp₁]
    · rw [← pre_back hop, e4, pre_back hop₁]

end HubbardCoexistence.Phys.Wind
