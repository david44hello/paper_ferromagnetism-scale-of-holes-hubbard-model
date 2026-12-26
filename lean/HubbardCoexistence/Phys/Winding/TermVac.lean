-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Winding.Count
import Mathlib

/-! # Moves of designated vacancies -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Wind

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {U C : ℝ} {K : V → V → ℝ} {h Δ : ℕ}
  {Φ : St V → ℝ}

/-- Moves of designated vacancies. -/
lemma term_vac (k : Ker G C K) (hG : DegLe G Δ) (hΦ : ∀ x, Φ x ≠ 0 → Compat h x.1 x.2.1 x.2.2) :
    ∑ x : St V, ∑ l : (V × V) × V × Fin 2,
      (if HopOK G x.2.2 l.2.1 l.1.2 l.2.2 ∧ l.1 ∈ x.1 ∧ Sgl x.2.2 l.2.1 then
        wS K x * (|Φ x| *
          |Φ (insert (l.1.1, l.2.1) (x.1.erase l.1), x.2.1, pre x.2.2 l.2.1 l.1.2 l.2.2)|) else 0) ≤
      ∑ x : St V, (Δ * x.1.card + C ^ 2 * Δ * x.1.card) * (wS K x * Φ x ^ 2) := by
  have hC := k.C_pos.le
  have hw : ∀ x, 0 ≤ wS K x := fun x => wA_nonneg k.pos _ _
  have hnew : ∀ (x : St V) (z a : V), Φ x ≠ 0 → Sgl x.2.2 a → (z, a) ∉ x.1 := fun x z a h1 h2 h3 =>
    ((hΦ x h1).sgl_free h2).1 (mem_pairSites.mpr (Or.inr ⟨_, h3, rfl⟩))
  refine schur (X := St V) (L := (V × V) × V × Fin 2) (L' := (V × V) × V × Fin 2) Φ (wS K)
    (fun x l => HopOK G x.2.2 l.2.1 l.1.2 l.2.2 ∧ l.1 ∈ x.1 ∧ Sgl x.2.2 l.2.1)
    (fun x l => wS K x) (fun _ _ => 1 / 2)
    (fun x l => (insert (l.1.1, l.2.1) (x.1.erase l.1), x.2.1, pre x.2.2 l.2.1 l.1.2 l.2.2))
    (fun x l => ((l.1.1, l.2.1), l.1.2, l.2.2))
    (fun x l => if l.1 ∈ x.1 ∧ G.Adj l.1.2 l.2.1 then C ^ 2 / 2 * wS K x else 0)
    _ _ (fun x l => hw x) (fun _ _ _ => by norm_num) ?_ ?_ ?_ ?_ ?_
  · intro x _
    refine (Finset.sum_le_sum fun l _ => ?_).trans ((pair_nbr hG (e := wS K x * (1 / 2))
      (mul_nonneg (hw x) (by norm_num)) x.1 Prod.snd).trans (le_of_eq (by ring)))
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd ⟨h1.2.1, h1.1.1.symm⟩ h2
    · exact mul_nonneg (hw x) (by norm_num)
    · exact le_rfl
  · rintro ⟨A, Y, S'⟩ ⟨⟨z, b⟩, a, σ⟩ ⟨hop, hp, hs⟩ h1 _
    have h3 := hnew _ z a h1 hs
    simp only at hop hp hs h1 h3 ⊢
    rw [if_pos ⟨Finset.mem_insert_self _ _, hop.1⟩]
    have := k.wA_vac Y hop.1 hp h3
    unfold wS
    simp only
    linarith
  · intro x l
    split_ifs
    · exact mul_nonneg (by positivity) (hw x)
    · exact le_rfl
  · intro x _
    exact (pair_nbr hG (mul_nonneg (by positivity) (hw x)) x.1 Prod.snd).trans (le_of_eq (by ring))
  · rintro ⟨A, Y, S'⟩ ⟨⟨z, b⟩, a, σ⟩ ⟨A₁, Y₁, S₁⟩ ⟨⟨z₁, b₁⟩, a₁, σ₁⟩ ⟨hop, hp, hs⟩ ⟨hop₁, hp₁, hs₁⟩
      h1 h2 _ e1 e2
    have h3 := hnew _ z a h1 hs
    have h4 := hnew _ z₁ a₁ h2 hs₁
    simp only [Prod.mk.injEq] at hop hp hs hop₁ hp₁ hs₁ h3 h4 e1 e2 ⊢
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e2
    obtain ⟨e3, rfl, e4⟩ := e1
    refine ⟨⟨?_, rfl, ?_⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
    · rw [← rec_swap hp h3, e3, rec_swap hp₁ h4]
    · rw [← pre_back hop, e4, pre_back hop₁]

end HubbardCoexistence.Phys.Wind
