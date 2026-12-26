-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Winding.Count
import Mathlib

/-! # Replacement of a killed mark -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Wind

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {U C : ℝ} {K : V → V → ℝ} {h Δ : ℕ}
  {Φ : St V → ℝ}

omit [DecidableEq V] in
lemma sum_rR (k : Ker G C K) (hG : DegLe G Δ) (x : V) :
    ∑ a, ∑ b, (if G.Adj a b then K b x / K a b else 0) ≤ Δ * C ^ 3 := by
  have hC := k.C_pos.le
  refine (sum_nbr_le hG (g := fun a => K x a * C ^ 2) (fun a => ?_)
    fun a b hab => ?_).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  · have h1 := (k.pos x a).le
    positivity
  · have h2 := (k.pos b x).le
    have h3 := k.shift a b x hab
    have h4 := k.inv_le hab
    have h5 := (inv_pos.mpr (k.pos a b)).le
    have h6 := (k.pos a x).le
    rw [div_eq_mul_inv, k.symm x a]
    calc _ ≤ (C * K a x) * C := by gcongr
      _ = _ := by ring
  · rw [← Finset.sum_mul]
    calc _ ≤ C * C ^ 2 := mul_le_mul_of_nonneg_right (k.sum_le _) (by positivity)
      _ = C ^ 3 := by ring

/-- Replacement of a killed mark by the partner of its killer. -/
lemma term_repl (k : Ker G C K) (hG : DegLe G Δ) (hU : 0 < U)
    (hΦ : ∀ x, Φ x ≠ 0 → Compat h x.1 x.2.1 x.2.2) :
    ∑ x : St V, ∑ l : V × V × V × Fin 2,
      (if HopOK G x.2.2 l.2.1 l.2.2.1 l.2.2.2 ∧ l.1 ∈ x.2.1 ∧ Sgl x.2.2 l.2.1 ∧
          Sgl x.2.2 l.2.2.1 then
        wS K x * (|Φ x| * |Φ (insert (l.2.2.1, l.1) x.1, insert l.2.1 (x.2.1.erase l.1),
          pre x.2.2 l.2.1 l.2.2.1 l.2.2.2)|) else 0) ≤
      ∑ x : St V, (16 / U * (Δ * C ^ 3) * h + U / 16 * x.1.card) * (wS K x * Φ x ^ 2) := by
  have hC := k.C_pos.le
  have hw : ∀ x, 0 ≤ wS K x := fun x => wA_nonneg k.pos _ _
  have hnew : ∀ (x : St V) (y a b : V), Φ x ≠ 0 → y ∈ x.2.1 → Sgl x.2.2 a → Sgl x.2.2 b →
      a ∉ x.2.1 ∧ (b, y) ∉ x.1 := fun x y a b h1 hy ha hb =>
    ⟨((hΦ x h1).sgl_free ha).2,
      fun h3 => ((hΦ x h1).sgl_free hb).1 (mem_pairSites.mpr (Or.inl ⟨_, h3, rfl⟩))⟩
  refine schur (X := St V) (L := V × V × V × Fin 2) (L' := V × (V × V) × Fin 2) Φ (wS K)
    (fun x l => HopOK G x.2.2 l.2.1 l.2.2.1 l.2.2.2 ∧ l.1 ∈ x.2.1 ∧ Sgl x.2.2 l.2.1 ∧
      Sgl x.2.2 l.2.2.1)
    (fun x l => wS K x) (fun _ l => 8 / U * (K l.2.2.1 l.1 / K l.2.1 l.2.2.1))
    (fun x l => (insert (l.2.2.1, l.1) x.1, insert l.2.1 (x.2.1.erase l.1),
          pre x.2.2 l.2.1 l.2.2.1 l.2.2.2))
    (fun x l => (l.2.1, (l.2.2.1, l.1), l.2.2.2))
    (fun x l => if l.1 ∈ x.2.1 ∧ l.2.1 ∈ x.1 ∧ l.2.1.2 ∉ x.2.1 then
      U / 32 * (wA K (x.1.erase l.2.1) (insert l.2.1.2 (x.2.1.erase l.1)) *
        (K l.1 l.2.1.1 / K l.2.1.1 l.2.1.2)) else 0)
    _ _ (fun x l => hw x) (fun _ l _ => mul_pos (by positivity) (div_pos (k.pos _ _) (k.pos _ _)))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have h1 : ∀ y : V, y ∈ x.2.1 → ∑ l : V × V × Fin 2,
        (if G.Adj l.1 l.2.1 then wS K x * (8 / U * (K l.2.1 y / K l.1 l.2.1)) else 0) ≤
        wS K x * (16 / U * (Δ * C ^ 3)) := by
      intro y _
      calc _ = wS K x * (16 / U * ∑ a, ∑ b, (if G.Adj a b then K b y / K a b else 0)) := by
            rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Fin.sum_univ_two]
            split_ifs <;> ring
        _ ≤ _ := by
            have := hw x
            gcongr
            exact sum_rR k hG y
    calc _ ≤ ∑ y : V, if y ∈ x.2.1 then ∑ l : V × V × Fin 2,
          (if G.Adj l.1 l.2.1 then wS K x * (8 / U * (K l.2.1 y / K l.1 l.2.1)) else 0) else 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hy : y ∈ x.2.1
          · rw [if_pos hy]
            refine Finset.sum_le_sum fun l _ => ?_
            have := mul_nonneg (hw x) (mul_nonneg (show 0 ≤ 8 / U by positivity)
              (div_pos (k.pos l.2.1 y) (k.pos l.1 l.2.1)).le)
            by_cases h2 : G.Adj l.1 l.2.1
            · rw [if_pos h2]
              split_ifs
              · exact le_rfl
              · exact this
            · rw [if_neg h2, if_neg fun h3 => h2 h3.1.1]
          · simp [hy]
      _ = ∑ y ∈ x.2.1, ∑ l : V × V × Fin 2,
          (if G.Adj l.1 l.2.1 then wS K x * (8 / U * (K l.2.1 y / K l.1 l.2.1)) else 0) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ ≤ ∑ y ∈ x.2.1, wS K x * (16 / U * (Δ * C ^ 3)) := Finset.sum_le_sum h1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, (hΦ x hx).card]; ring
  · rintro ⟨A, Y, S'⟩ ⟨y, a, b, σ⟩ ⟨hop, hy, ha, hb⟩ h1 _
    obtain ⟨h3, h4⟩ := hnew _ _ a b h1 hy ha hb
    simp only at hop hy ha hb h1 h3 h4 ⊢
    have h5 : y ∉ insert a (Y.erase y) := by
      rw [Finset.mem_insert, not_or]
      exact ⟨fun e => h3 (e ▸ hy), Finset.notMem_erase _ _⟩
    rw [if_pos ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _, h5⟩, rec_swap hy h3,
      Finset.erase_insert h4]
    unfold wS
    simp only
    have a1 := (k.pos b y).ne'
    have a2 := (k.pos a b).ne'
    refine le_of_eq ?_
    field_simp
    ring
  · intro x l
    split_ifs
    · have a1 := (k.pos l.1 l.2.1.1).le
      have a2 := (k.pos l.2.1.1 l.2.1.2).le
      have a5 := wA_nonneg k.pos (x.1.erase l.2.1) (insert l.2.1.2 (x.2.1.erase l.1))
      positivity
    · exact le_rfl
  · intro x hx
    have h1 := k.wA_repl x.1 x.2.1
    calc _ = U / 16 * ∑ a ∈ x.2.1, ∑ p ∈ x.1, (if p.2 ∉ x.2.1 then
          wA K (x.1.erase p) (insert p.2 (x.2.1.erase a)) * (K a p.1 / K p.1 p.2) else 0) := by
          rw [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ x.2.1)]
          · refine Finset.sum_congr rfl fun a ha => ?_
            rw [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ x.1)]
            · refine Finset.sum_congr rfl fun p hp => ?_
              rw [Fin.sum_univ_two]
              by_cases h2 : p.2 ∈ x.2.1
              · simp [h2]
              · simp only [ha, hp, h2, not_false_eq_true, and_self, if_true]
                ring
            · intro q _ hq
              simp [hq]
          · intro p _ hp
            simp [hp]
      _ ≤ U / 16 * (x.1.card * wA K x.1 x.2.1) := by gcongr
      _ = _ := by unfold wS; ring
  · rintro ⟨A, Y, S'⟩ ⟨y, a, b, σ⟩ ⟨A₁, Y₁, S₁⟩ ⟨y₁, a₁, b₁, σ₁⟩ ⟨hop, hy, ha, hb⟩
      ⟨hop₁, hy₁, ha₁, hb₁⟩ h1 h2 _ e1 e2
    obtain ⟨h3, h4⟩ := hnew _ _ a b h1 hy ha hb
    obtain ⟨g3, g4⟩ := hnew _ _ a₁ b₁ h2 hy₁ ha₁ hb₁
    simp only [Prod.mk.injEq] at hop hop₁ hy hy₁ h3 h4 g3 g4 e1 e2 ⊢
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := e2
    obtain ⟨e3, e5, e4⟩ := e1
    refine ⟨⟨?_, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
    · rw [← Finset.erase_insert h4, e3, Finset.erase_insert g4]
    · rw [← rec_swap hy h3, e5, rec_swap hy₁ g3]
    · rw [← pre_back hop, e4, pre_back hop₁]

end HubbardCoexistence.Phys.Wind
