-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Tensor.Product
public import Mathlib.Data.Finset.Sum
public import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Occupation sets on a lattice made of two regions

The regions are given by an equivalence `e : V₁ ⊕ V₂ ≃ V`. A sign rule in which all orbitals of the
second region compare in the same way with all orbitals of the first region makes a hop inside one
region independent of the configuration of the other region.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Tensor

open scoped BigOperators InnerProductSpace

section Orbitals

variable {α β ι : Type*} (E : α ⊕ β ≃ ι)

/-- Union of an occupation set of the first part and one of the second part. -/
def joinS (S : Finset α) (T : Finset β) : Finset ι := (S.disjSum T).map E.toEmbedding

@[simp] lemma inl_mem_joinS {S : Finset α} {T : Finset β} {a : α} :
    E (Sum.inl a) ∈ joinS E S T ↔ a ∈ S := by simp [joinS]

@[simp] lemma inr_mem_joinS {S : Finset α} {T : Finset β} {b : β} :
    E (Sum.inr b) ∈ joinS E S T ↔ b ∈ T := by simp [joinS]

lemma ext_split {R R' : Finset ι} (hl : ∀ a, E (Sum.inl a) ∈ R ↔ E (Sum.inl a) ∈ R')
    (hr : ∀ b, E (Sum.inr b) ∈ R ↔ E (Sum.inr b) ∈ R') : R = R' := by
  ext k
  obtain ⟨k, rfl⟩ := E.surjective k
  rcases k with a | b
  · exact hl a
  · exact hr b

@[simp] lemma joinS_inj {S S' : Finset α} {T T' : Finset β} :
    joinS E S T = joinS E S' T' ↔ S = S' ∧ T = T' := by
  constructor
  · intro h
    constructor
    · ext a; rw [← inl_mem_joinS E (T := T), h, inl_mem_joinS]
    · ext b; rw [← inr_mem_joinS E (S := S), h, inr_mem_joinS]
  · rintro ⟨rfl, rfl⟩; rfl

lemma exists_joinS [Fintype α] [Fintype β] (R : Finset ι) : ∃ S T, joinS E S T = R := by
  classical
  refine ⟨Finset.univ.filter fun a => E (Sum.inl a) ∈ R,
    Finset.univ.filter fun b => E (Sum.inr b) ∈ R, ext_split E ?_ ?_⟩ <;> simp

lemma card_joinS (S : Finset α) (T : Finset β) : (joinS E S T).card = S.card + T.card := by
  simp [joinS]

lemma prod_joinS (S : Finset α) (T : Finset β) (F : ι → ℝ) :
    ∏ k ∈ joinS E S T, F k = (∏ a ∈ S, F (E (Sum.inl a))) * ∏ b ∈ T, F (E (Sum.inr b)) := by
  simp [joinS, Finset.prod_disjSum]

/-- Glued sign rule: the first part comes before the second part. -/
def glue (s₁ : SignRule α) (s₂ : SignRule β) : SignRule ι where
  sgn k i := match E.symm k, E.symm i with
    | Sum.inl a, Sum.inl b => s₁.sgn a b
    | Sum.inr a, Sum.inr b => s₂.sgn a b
    | Sum.inl _, Sum.inr _ => -1
    | Sum.inr _, Sum.inl _ => 1
  sq_one k i := by
    rcases E.symm k with a | a <;> rcases E.symm i with b | b
    · exact s₁.sq_one a b
    · norm_num
    · norm_num
    · exact s₂.sq_one a b
  anti k i h := by
    obtain ⟨k, rfl⟩ := E.surjective k
    obtain ⟨i, rfl⟩ := E.surjective i
    rw [E.symm_apply_apply, E.symm_apply_apply]
    rcases k with a | a <;> rcases i with b | b
    · exact s₁.anti a b fun hab => h (by rw [hab])
    · norm_num
    · norm_num
    · exact s₂.anti a b fun hab => h (by rw [hab])

variable (s₁ : SignRule α) (s₂ : SignRule β)

@[simp] lemma glue_ll (a b : α) :
    (glue E s₁ s₂).sgn (E (Sum.inl a)) (E (Sum.inl b)) = s₁.sgn a b := by simp [glue]

@[simp] lemma glue_rr (a b : β) :
    (glue E s₁ s₂).sgn (E (Sum.inr a)) (E (Sum.inr b)) = s₂.sgn a b := by simp [glue]

@[simp] lemma glue_lr (a : α) (b : β) :
    (glue E s₁ s₂).sgn (E (Sum.inl a)) (E (Sum.inr b)) = -1 := by simp [glue]

@[simp] lemma glue_rl (a : β) (b : α) :
    (glue E s₁ s₂).sgn (E (Sum.inr a)) (E (Sum.inl b)) = 1 := by simp [glue]

section Moves

variable [DecidableEq α] [DecidableEq β] [DecidableEq ι]

omit [DecidableEq β] in
lemma erase_left (S : Finset α) (T : Finset β) (a : α) :
    (joinS E S T).erase (E (Sum.inl a)) = joinS E (S.erase a) T := by
  refine ext_split E ?_ ?_ <;> simp

omit [DecidableEq α] in
lemma erase_right (S : Finset α) (T : Finset β) (b : β) :
    (joinS E S T).erase (E (Sum.inr b)) = joinS E S (T.erase b) := by
  refine ext_split E ?_ ?_ <;> simp

omit [DecidableEq β] in
lemma insert_left (S : Finset α) (T : Finset β) (a : α) :
    insert (E (Sum.inl a)) (joinS E S T) = joinS E (insert a S) T := by
  refine ext_split E ?_ ?_ <;> simp

omit [DecidableEq α] in
lemma insert_right (S : Finset α) (T : Finset β) (b : β) :
    insert (E (Sum.inr b)) (joinS E S T) = joinS E S (insert b T) := by
  refine ext_split E ?_ ?_ <;> simp

omit [DecidableEq β] in
lemma hopAmp_left (a b : α) (S : Finset α) (T : Finset β) :
    hopAmp (glue E s₁ s₂) (E (Sum.inl a)) (E (Sum.inl b)) (joinS E S T) = hopAmp s₁ a b S := by
  simp [hopAmp, erase_left, prod_joinS]

omit [DecidableEq α] in
lemma hopAmp_right (a b : β) (S : Finset α) (T : Finset β) :
    hopAmp (glue E s₁ s₂) (E (Sum.inr a)) (E (Sum.inr b)) (joinS E S T) = hopAmp s₂ a b T := by
  simp [hopAmp, erase_right, prod_joinS]

omit [DecidableEq β] in
lemma hopTo_left (a b : α) (S : Finset α) (T : Finset β) :
    hopTo (E (Sum.inl a)) (E (Sum.inl b)) (joinS E S T) = joinS E (hopTo a b S) T := by
  rw [hopTo, erase_left, insert_left, hopTo]

omit [DecidableEq α] in
lemma hopTo_right (a b : β) (S : Finset α) (T : Finset β) :
    hopTo (E (Sum.inr a)) (E (Sum.inr b)) (joinS E S T) = joinS E S (hopTo a b T) := by
  rw [hopTo, erase_right, insert_right, hopTo]

lemma hopTo_lr (a : α) (b : β) (S : Finset α) (T : Finset β) :
    hopTo (E (Sum.inl a)) (E (Sum.inr b)) (joinS E S T) = joinS E (insert a S) (T.erase b) := by
  rw [hopTo, erase_right, insert_left]

lemma hopTo_rl (a : β) (b : α) (S : Finset α) (T : Finset β) :
    hopTo (E (Sum.inr a)) (E (Sum.inl b)) (joinS E S T) = joinS E (S.erase b) (insert a T) := by
  rw [hopTo, erase_left, insert_right]

end Moves

end Orbitals

/-! ### Sums over sites -/

section Sites

variable {V V₁ V₂ : Type*} [Fintype V] [Fintype V₁] [Fintype V₂] (e : V₁ ⊕ V₂ ≃ V)

lemma sum_split (F : V → ℝ) :
    ∑ x, F x = ∑ a, F (e (Sum.inl a)) + ∑ b, F (e (Sum.inr b)) := by
  rw [← e.sum_comp, Fintype.sum_sum_type]

/-- A sum over pairs without crossing terms. -/
lemma sum_split₂ (F : V → V → ℝ) (hlr : ∀ a b, F (e (Sum.inl a)) (e (Sum.inr b)) = 0)
    (hrl : ∀ a b, F (e (Sum.inr b)) (e (Sum.inl a)) = 0) :
    ∑ x, ∑ y, F x y = ∑ a, ∑ a', F (e (Sum.inl a)) (e (Sum.inl a')) +
      ∑ b, ∑ b', F (e (Sum.inr b)) (e (Sum.inr b')) := by
  simp [sum_split e, hlr, hrl]

/-- Orbitals of the two regions. -/
def orb : (V₁ × Fin 2) ⊕ (V₂ × Fin 2) ≃ V × Fin 2 :=
  (Equiv.sumProdDistrib V₁ V₂ (Fin 2)).symm.trans (e.prodCongr (Equiv.refl _))

omit [Fintype V] [Fintype V₁] [Fintype V₂] in
lemma orb_inl (a : V₁) (σ : Fin 2) : (e (Sum.inl a), σ) = orb e (Sum.inl (a, σ)) := rfl

omit [Fintype V] [Fintype V₁] [Fintype V₂] in
lemma orb_inr (b : V₂) (σ : Fin 2) : (e (Sum.inr b), σ) = orb e (Sum.inr (b, σ)) := rfl

variable [DecidableEq V] [DecidableEq V₁] [DecidableEq V₂]

lemma defects_joinS (S : Conf V₁) (T : Conf V₂) :
    (defects (joinS (orb e) S T) : ℝ) = defects S + defects T := by
  unfold defects
  simp only [Finset.card_filter, Nat.cast_sum]
  rw [sum_split e]
  simp only [IsDefect, orb_inl, orb_inr, inl_mem_joinS, inr_mem_joinS]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
  {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
  (h₁ : ∀ x y, G.Adj (e (Sum.inl x)) (e (Sum.inl y)) ↔ G₁.Adj x y)
  (h₂ : ∀ x y, G.Adj (e (Sum.inr x)) (e (Sum.inr y)) ↔ G₂.Adj x y)
  (s₁ : SignRule (V₁ × Fin 2)) (s₂ : SignRule (V₂ × Fin 2))

include h₁ h₂

/-- The Hubbard matrix on configurations with fixed electron number in each region. -/
theorem hubMat_joinS (U : ℝ) {S' S : Conf V₁} {T' T : Conf V₂} (hS : S'.card = S.card)
    (hT : T'.card = T.card) :
    hubMat (glue (orb e) s₁ s₂) G U (joinS (orb e) S' T') (joinS (orb e) S T) =
      prodMat (hubMat s₁ G₁ U) (hubMat s₂ G₂ U) S' T' S T := by
  unfold hubMat prodMat
  rw [sum_split₂ e]
  · simp only [orb_inl, orb_inr, inl_mem_joinS, inr_mem_joinS, hopTo_left, hopTo_right,
      hopAmp_left, hopAmp_right, joinS_inj, h₁, h₂, defects_joinS]
    by_cases hs : S' = S <;> by_cases ht : T' = T
    · simp [hs, ht]; ring
    · simp [hs, ht]
    · simp [hs, ht]
    · simp [hs, ht]
  · intro a b
    refine Finset.sum_eq_zero fun σ _ => ite_eq_right ?_
    rintro ⟨-, -, hx, h⟩
    rw [orb_inl, orb_inr, hopTo_lr, joinS_inj] at h
    rw [orb_inl, inl_mem_joinS] at hx
    rw [h.1, Finset.card_insert_of_notMem hx] at hS
    omega
  · intro a b
    refine Finset.sum_eq_zero fun σ _ => ite_eq_right ?_
    rintro ⟨-, -, hx, h⟩
    rw [orb_inl, orb_inr, hopTo_rl, joinS_inj] at h
    rw [orb_inr, inr_mem_joinS] at hx
    rw [h.2, Finset.card_insert_of_notMem hx] at hT
    omega

omit h₁ h₂ [Fintype V] [Fintype V₁] [Fintype V₂] [DecidableEq V₂] in
lemma tagMove_left (x y : V₁) (σ : Fin 2) (Y' Y : Finset V₁) (S : Conf V₁) (T : Conf V₂) :
    TagMove (e (Sum.inl x)) (e (Sum.inl y)) σ (joinS e Y' ∅) (joinS e Y ∅) (joinS (orb e) S T) ↔
      TagMove x y σ Y' Y S := by
  simp [TagMove, orb_inl, erase_left, insert_left]

omit h₁ h₂ [Fintype V] [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] in
lemma tagMove_right (x y : V₂) (σ : Fin 2) (Y' Y : Finset V₁) (R : Conf V) :
    TagMove (e (Sum.inr x)) (e (Sum.inr y)) σ (joinS e Y' ∅) (joinS e Y ∅) R ↔ Y' = Y := by
  simp [TagMove]

/-- The tagged matrix without bonds across, with all marks in the first region. -/
theorem tagMat_joinS (hc : ∀ x y, ¬G.Adj (e (Sum.inl x)) (e (Sum.inr y))) (U : ℝ)
    (c' c : TagConf V₁) (T' T : Conf V₂) :
    tagMat (glue (orb e) s₁ s₂) G U (joinS e c'.1 ∅, joinS (orb e) c'.2 T')
        (joinS e c.1 ∅, joinS (orb e) c.2 T) =
      prodMat (tagMat s₁ G₁ U) (hubMat s₂ G₂ U) c' T' c T := by
  obtain ⟨Y', S'⟩ := c'
  obtain ⟨Y, S⟩ := c
  unfold tagMat hubMat prodMat
  rw [sum_split₂ e]
  · simp only [tagMove_left, tagMove_right]
    simp only [orb_inl, orb_inr, inl_mem_joinS, inr_mem_joinS, hopTo_left, hopTo_right,
      hopAmp_left, hopAmp_right, joinS_inj, h₁, h₂, defects_joinS, Prod.mk.injEq, and_true]
    by_cases hs : S' = S <;> by_cases ht : T' = T <;> by_cases hy : Y' = Y
    · simp [hs, ht, hy]; ring
    all_goals simp [hs, ht, hy]
  · intro a b
    simp [hc]
  · intro a b
    have : ¬G.Adj (e (Sum.inr b)) (e (Sum.inl a)) := fun h => hc _ _ h.symm
    simp [this]

end Sites

end HubbardCoexistence.Phys.Tensor
