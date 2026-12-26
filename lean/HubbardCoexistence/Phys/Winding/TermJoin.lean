-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Winding.Count
import Mathlib

/-! # Joining of two designated pairs -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Wind

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {U C : ℝ} {K : V → V → ℝ} {h Δ : ℕ}
  {Φ : St V → ℝ}

/-- Weight ratio of a joined pair `(z, x)` to the two pairs `(z, a), (b, x)`. -/
def rJ (K : V → V → ℝ) (p : V × V) (a b : V) : ℝ := K p.1 a * K b p.2 / (K p.1 p.2 * K a b)

omit [Fintype V] [DecidableEq V] in
lemma rJ_pos {K : V → V → ℝ} (hK : ∀ a b, 0 < K a b) (p : V × V) (a b : V) : 0 < rJ K p a b :=
  div_pos (mul_pos (hK _ _) (hK _ _)) (mul_pos (hK _ _) (hK _ _))

omit [DecidableEq V] in
lemma sum_rJ (k : Ker G C K) (hG : DegLe G Δ) (p : V × V) :
    ∑ a, ∑ b, (if G.Adj a b then rJ K p a b else 0) ≤ Δ * C ^ 3 := by
  have hC := k.C_pos.le
  have hp := k.pos p.1 p.2
  refine (sum_nbr_le hG (g := fun a => K p.1 a * K a p.2 * (C ^ 2 * (K p.1 p.2)⁻¹)) (fun a => ?_)
    fun a b hab => ?_).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  · have h1 := (k.pos p.1 a).le
    have h2 := (k.pos a p.2).le
    positivity
  · unfold rJ
    have h1 := (k.pos p.1 a).le
    have h2 := (k.pos b p.2).le
    have h3 := k.shift a b p.2 hab
    have h4 := k.inv_le hab
    have h5 := (inv_pos.mpr (k.pos a b)).le
    have h6 := (inv_pos.mpr hp).le
    have h7 := (k.pos a p.2).le
    rw [div_eq_mul_inv, mul_inv]
    calc _ ≤ K p.1 a * (C * K a p.2) * ((K p.1 p.2)⁻¹ * C) := by gcongr
      _ = _ := by ring
  · rw [← Finset.sum_mul]
    calc _ ≤ (C * K p.1 p.2) * (C ^ 2 * (K p.1 p.2)⁻¹) :=
          mul_le_mul_of_nonneg_right (k.conv_le _ _) (by positivity)
      _ = C ^ 3 := by field_simp

/-- Joining of two designated pairs. -/
lemma term_join (k : Ker G C K) (hG : DegLe G Δ) (hU : 0 < U)
    (hΦ : ∀ x, Φ x ≠ 0 → Compat h x.1 x.2.1 x.2.2) :
    ∑ x : St V, ∑ l : (V × V) × V × V × Fin 2,
      (if HopOK G x.2.2 l.2.1 l.2.2.1 l.2.2.2 ∧ l.1 ∈ x.1 ∧ Sgl x.2.2 l.2.1 ∧ Sgl x.2.2 l.2.2.1 then
        wS K x * (|Φ x| * |Φ (insert (l.1.1, l.2.1) (insert (l.2.2.1, l.1.2) (x.1.erase l.1)), x.2.1,
          pre x.2.2 l.2.1 l.2.2.1 l.2.2.2)|) else 0) ≤
      ∑ x : St V, (16 / U * (Δ * C ^ 3) * x.1.card + U / 16 * x.1.card) * (wS K x * Φ x ^ 2) := by
  have hC := k.C_pos.le
  have hw : ∀ x, 0 ≤ wS K x := fun x => wA_nonneg k.pos _ _
  have hnew : ∀ (x : St V) (p : V × V) (a b : V), Φ x ≠ 0 → p ∈ x.1 → Sgl x.2.2 a → Sgl x.2.2 b →
      (p.1, a) ∉ x.1 ∧ (b, p.2) ∉ x.1 ∧ (p.1, a) ≠ (b, p.2) := fun x p a b h1 hp ha hb =>
    ⟨fun h3 => ((hΦ x h1).sgl_free ha).1 (mem_pairSites.mpr (Or.inr ⟨_, h3, rfl⟩)),
      fun h3 => ((hΦ x h1).sgl_free hb).1 (mem_pairSites.mpr (Or.inl ⟨_, h3, rfl⟩)),
      fun h3 => ((hΦ x h1).sgl_free hb).1 (mem_pairSites.mpr (Or.inl ⟨_, hp, congrArg Prod.fst h3⟩))⟩
  refine schur (X := St V) (L := (V × V) × V × V × Fin 2) (L' := (V × V) × (V × V) × Fin 2) Φ (wS K)
    (fun x l => HopOK G x.2.2 l.2.1 l.2.2.1 l.2.2.2 ∧ l.1 ∈ x.1 ∧ Sgl x.2.2 l.2.1 ∧
      Sgl x.2.2 l.2.2.1)
    (fun x l => wS K x) (fun _ l => 8 / U * rJ K l.1 l.2.1 l.2.2.1)
    (fun x l => (insert (l.1.1, l.2.1) (insert (l.2.2.1, l.1.2) (x.1.erase l.1)), x.2.1,
          pre x.2.2 l.2.1 l.2.2.1 l.2.2.2))
    (fun x l => ((l.1.1, l.2.1), (l.2.2.1, l.1.2), l.2.2.2))
    (fun x l => if l.1 ∈ x.1 ∧ l.2.1 ∈ x.1 ∧ l.1 ≠ l.2.1 then
      U / 32 * (wA K (insert (l.1.1, l.2.1.2) ((x.1.erase l.1).erase l.2.1)) x.2.1 *
        (K l.1.1 l.2.1.2 * K l.1.2 l.2.1.1 / (K l.1.1 l.1.2 * K l.2.1.1 l.2.1.2))) else 0)
    _ _ (fun x l => hw x) (fun _ l _ => mul_pos (by positivity) (rJ_pos k.pos _ _ _)) ?_ ?_ ?_ ?_ ?_
  · intro x _
    have h1 : ∀ p : V × V, p ∈ x.1 → ∑ l : V × V × Fin 2,
        (if G.Adj l.1 l.2.1 then wS K x * (8 / U * rJ K p l.1 l.2.1) else 0) ≤
        wS K x * (16 / U * (Δ * C ^ 3)) := by
      intro p _
      calc _ = wS K x * (16 / U * ∑ a, ∑ b, (if G.Adj a b then rJ K p a b else 0)) := by
            rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Fin.sum_univ_two]
            split_ifs <;> ring
        _ ≤ _ := by
            have := hw x
            gcongr
            exact sum_rJ k hG p
    calc _ ≤ ∑ p : V × V, if p ∈ x.1 then ∑ l : V × V × Fin 2,
          (if G.Adj l.1 l.2.1 then wS K x * (8 / U * rJ K p l.1 l.2.1) else 0) else 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun p _ => ?_
          by_cases hp : p ∈ x.1
          · rw [if_pos hp]
            refine Finset.sum_le_sum fun l _ => ?_
            have := mul_nonneg (hw x) (mul_nonneg (show 0 ≤ 8 / U by positivity)
              (rJ_pos k.pos p l.1 l.2.1).le)
            by_cases h2 : G.Adj l.1 l.2.1
            · rw [if_pos h2]
              split_ifs
              · exact le_rfl
              · exact this
            · rw [if_neg h2, if_neg fun h3 => h2 h3.1.1]
          · simp [hp]
      _ = ∑ p ∈ x.1, ∑ l : V × V × Fin 2,
          (if G.Adj l.1 l.2.1 then wS K x * (8 / U * rJ K p l.1 l.2.1) else 0) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ ≤ ∑ p ∈ x.1, wS K x * (16 / U * (Δ * C ^ 3)) := Finset.sum_le_sum h1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · rintro ⟨A, Y, S'⟩ ⟨⟨z, x⟩, a, b, σ⟩ ⟨hop, hp, ha, hb⟩ h1 _
    obtain ⟨h3, h4, h5⟩ := hnew _ _ a b h1 hp ha hb
    have h6 := rec_join hp h3 h4 h5
    simp only at hop hp ha hb h1 h3 h4 h5 h6 ⊢
    rw [if_pos ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h5⟩,
      h6]
    unfold wS rJ
    simp only
    have a1 := (k.pos z a).ne'
    have a2 := (k.pos b x).ne'
    have a3 := (k.pos z x).ne'
    have a4 := (k.pos a b).ne'
    refine le_of_eq ?_
    field_simp
    ring
  · intro x l
    split_ifs
    · have a1 := (k.pos l.1.1 l.2.1.2).le
      have a2 := (k.pos l.1.2 l.2.1.1).le
      have a3 := (k.pos l.1.1 l.1.2).le
      have a4 := (k.pos l.2.1.1 l.2.1.2).le
      have a5 := wA_nonneg k.pos (insert (l.1.1, l.2.1.2) ((x.1.erase l.1).erase l.2.1)) x.2.1
      positivity
    · exact le_rfl
  · intro x hx
    have h1 := k.wA_join (A := x.1) x.2.1 (hΦ x hx).match
    calc _ = U / 16 * ∑ p ∈ x.1, ∑ q ∈ x.1, (if p ≠ q then
          wA K (insert (p.1, q.2) ((x.1.erase p).erase q)) x.2.1 *
            (K p.1 q.2 * K p.2 q.1 / (K p.1 p.2 * K q.1 q.2)) else 0) := by
          rw [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ x.1)]
          · refine Finset.sum_congr rfl fun p hp => ?_
            rw [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ x.1)]
            · refine Finset.sum_congr rfl fun q hq => ?_
              rw [Fin.sum_univ_two]
              by_cases hpq : p = q
              · simp [hpq]
              · simp only [hp, hq, ne_eq, hpq, not_false_eq_true, and_self, if_true]
                ring
            · intro q _ hq
              simp [hq]
          · intro p _ hp
            simp [hp]
      _ ≤ U / 16 * (x.1.card * wA K x.1 x.2.1) := by gcongr
      _ = _ := by unfold wS; ring
  · rintro ⟨A, Y, S'⟩ ⟨⟨z, x⟩, a, b, σ⟩ ⟨A₁, Y₁, S₁⟩ ⟨⟨z₁, x₁⟩, a₁, b₁, σ₁⟩ ⟨hop, hp, ha, hb⟩
      ⟨hop₁, hp₁, ha₁, hb₁⟩ h1 h2 _ e1 e2
    obtain ⟨h3, h4, h5⟩ := hnew _ _ a b h1 hp ha hb
    obtain ⟨g3, g4, g5⟩ := hnew _ _ a₁ b₁ h2 hp₁ ha₁ hb₁
    have h6 := rec_join hp h3 h4 h5
    have g6 := rec_join hp₁ g3 g4 g5
    simp only [Prod.mk.injEq] at hop hop₁ h6 g6 e1 e2 ⊢
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := e2
    obtain ⟨e3, rfl, e4⟩ := e1
    refine ⟨⟨?_, rfl, ?_⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    · rw [← h6, e3, g6]
    · rw [← pre_back hop, e4, pre_back hop₁]

end HubbardCoexistence.Phys.Wind
