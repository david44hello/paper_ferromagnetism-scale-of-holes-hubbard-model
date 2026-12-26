-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Winding.Count
import Mathlib

/-! # Moves of active marks -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Wind

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {U C : ℝ} {K : V → V → ℝ} {h Δ : ℕ}
  {Φ : St V → ℝ}

/-- Moves of active marks. -/
lemma term_mark (k : Ker G C K) (hG : DegLe G Δ) (hΦ : ∀ x, Φ x ≠ 0 → Compat h x.1 x.2.1 x.2.2) :
    ∑ x : St V, ∑ l : V × V × Fin 2,
      (if HopOK G x.2.2 l.1 l.2.1 l.2.2 ∧ l.2.1 ∈ x.2.1 ∧ Sgl x.2.2 l.1 then
        wC K x.1 x.2.1 l.2.1 * (|Φ x| *
          |Φ (x.1, insert l.1 (x.2.1.erase l.2.1), pre x.2.2 l.1 l.2.1 l.2.2)|) else 0) ≤
      ∑ x : St V, (Δ * x.1.card + C * Δ * x.1.card) * (wS K x * Φ x ^ 2) := by
  have hC := k.C_pos.le
  have hcount : ∀ (A : Finset (V × V)) (Y : Finset V) (e : ℝ), 0 ≤ e →
      ∑ l : V × V × Fin 2, (if G.Adj l.1 l.2.1 then e * wC K A Y l.2.1 else 0) ≤
        2 * (Δ * (e * (A.card * wA K A Y))) := by
    intro A Y e he
    have h0 : ∑ l : V × V × Fin 2, (if G.Adj l.1 l.2.1 then e * wC K A Y l.2.1 else 0) =
        ∑ b, ∑ a, (if G.Adj b a then 2 * (e * wC K A Y b) else 0) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ)
        (by simp), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hab : G.Adj a b
      · simp [hab, hab.symm, two_mul]
      · have hba : ¬G.Adj b a := fun h1 => hab h1.symm
        simp [hab, hba]
    rw [h0]
    calc _ ≤ Δ * ∑ b, 2 * (e * wC K A Y b) := sum_nbr_le hG
          (fun b => mul_nonneg two_pos.le (mul_nonneg he (wC_nonneg k.pos A Y b))) fun _ _ _ => le_rfl
      _ = 2 * (Δ * (e * ∑ b, wC K A Y b)) := by simp_rw [← Finset.mul_sum]; ring
      _ ≤ _ := by gcongr; exact sum_wC k.pos A Y
  refine schur (X := St V) (L := V × V × Fin 2) (L' := V × V × Fin 2) Φ (wS K) (fun x l => HopOK G x.2.2 l.1 l.2.1 l.2.2 ∧ l.2.1 ∈ x.2.1 ∧ Sgl x.2.2 l.1)
    (fun x l => wC K x.1 x.2.1 l.2.1) (fun _ _ => 1 / 2)
    (fun x l => (x.1, insert l.1 (x.2.1.erase l.2.1), pre x.2.2 l.1 l.2.1 l.2.2))
    (fun x l => (l.2.1, l.1, l.2.2))
    (fun x l => if G.Adj l.1 l.2.1 then C / 2 * wC K x.1 x.2.1 l.2.1 else 0)
    _ _ (fun x l => wC_nonneg k.pos _ _ _) (fun _ _ _ => by norm_num) ?_ ?_ ?_ ?_ ?_
  · intro x _
    refine (Finset.sum_le_sum fun l _ => ?_).trans ((hcount x.1 x.2.1 (1 / 2) (by norm_num)).trans
      (le_of_eq (by unfold wS; ring)))
    split_ifs with h1 h2 h2
    · linarith
    · exact absurd h1.1.1 h2
    · exact mul_nonneg (by norm_num) (wC_nonneg k.pos _ _ _)
    · exact le_rfl
  · rintro ⟨A, Y, S'⟩ ⟨a, b, σ⟩ ⟨hop, hb, hs⟩ h1 _
    simp only at hop hb hs h1 ⊢
    rw [if_pos hop.1.symm]
    have := k.wC_move hop.1 (A := A) hb ((hΦ _ h1).sgl_free hs).2
    linarith
  · intro x l
    split_ifs
    · exact mul_nonneg (by positivity) (wC_nonneg k.pos _ _ _)
    · exact le_rfl
  · intro x _
    refine (hcount x.1 x.2.1 (C / 2) (by positivity)).trans (le_of_eq (by unfold wS; ring))
  · rintro ⟨A, Y, S'⟩ ⟨a, b, σ⟩ ⟨A₁, Y₁, S₁⟩ ⟨a₁, b₁, σ₁⟩ ⟨hop, hb, hs⟩ ⟨hop₁, hb₁, hs₁⟩ h1 h2 _ e1 e2
    simp only [Prod.mk.injEq] at hop hb hs hop₁ hb₁ hs₁ e1 e2 ⊢
    obtain ⟨rfl, rfl, rfl⟩ := e2
    obtain ⟨rfl, e3, e4⟩ := e1
    refine ⟨⟨rfl, ?_, ?_⟩, rfl, rfl, rfl⟩
    · rw [← rec_swap hb ((hΦ _ h1).sgl_free hs).2, e3, rec_swap hb₁ ((hΦ _ h2).sgl_free hs₁).2]
    · rw [← pre_back hop, e4, pre_back hop₁]

end HubbardCoexistence.Phys.Wind
