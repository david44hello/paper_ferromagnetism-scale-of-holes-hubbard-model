-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Rotation.Hop
import Mathlib.Tactic

/-!
# Defects created and removed by a hop, and where they sit
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Rot

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

variable {V : Type*} [DecidableEq V]

/-- `z` is an unmarked defect. -/
def Ud (z : V) (c : TagConf V) : Prop := z ∉ c.1 ∧ IsDefect c.2 z

/-- `z` is doubly occupied. -/
def Dbl (z : V) (c : TagConf V) : Prop := (z, 0) ∈ c.2 ∧ (z, 1) ∈ c.2

instance (z : V) : DecidablePred (Ud z) := fun c => by unfold Ud; infer_instance

instance (z : V) : DecidablePred (Dbl z) := fun c => by unfold Dbl; infer_instance

omit [DecidableEq V] in
lemma isDefect_iff (σ : Fin 2) (S : Conf V) (z : V) :
    IsDefect S z ↔ ((z, σ) ∈ S ↔ (z, 1 - σ) ∈ S) := by
  fin_cases σ
  · simp [IsDefect]
  · simp [IsDefect, iff_comm]

omit [DecidableEq V] in
lemma dbl_iff (σ : Fin 2) (z : V) (c : TagConf V) :
    Dbl z c ↔ (z, σ) ∈ c.2 ∧ (z, 1 - σ) ∈ c.2 := by
  fin_cases σ
  · simp [Dbl]
  · simp [Dbl, and_comm]

lemma sum_two [Fintype V] {x y : V} (hxy : x ≠ y) {f g : V → ℤ}
    (h : ∀ z, z ≠ x → z ≠ y → f z = g z) : ∑ z, f z = ∑ z, g z + (f x - g x) + (f y - g y) := by
  have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ x), ← Finset.add_sum_erase _ g (Finset.mem_univ x),
    ← Finset.add_sum_erase _ f hy, ← Finset.add_sum_erase _ g hy]
  have : ∑ z ∈ (Finset.univ.erase x).erase y, f z = ∑ z ∈ (Finset.univ.erase x).erase y, g z := by
    refine Finset.sum_congr rfl fun z hz => ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz
    exact h z hz.2 hz.1
  rw [this]; ring

variable [Fintype V]

/-- The number of unmarked defects. -/
def udf (c : TagConf V) : ℕ := (Finset.univ.filter fun z => Ud z c).card

/-- Change of the number of defects in a hop. -/
lemma defects_hopMap {ε : SignType} {b : Bond V} {c : TagConf V} (h : HopCond ε b c) :
    (defects (hopMap b c).2 : ℤ) = defects c.2 + 2 * (ε : ℤ) := by
  have hne := h.ne
  obtain ⟨x, y, σ⟩ := b
  have hs := spin_ne σ
  have hs' := hs.symm
  have hyx : y ≠ x := Ne.symm hne
  simp only [defects, Finset.card_filter, Nat.cast_sum]
  rw [sum_two (x := x) (y := y) hne (g := fun z => ((if IsDefect c.2 z then 1 else 0 : ℕ) : ℤ))]
  · simp only [isDefect_iff σ, HopCond, hopMap, mem_hopTo, ne_eq, Prod.mk.injEq] at h hne ⊢
    obtain ⟨h1, h2, h3, ⟨rfl, h4, h5, h6⟩ | ⟨rfl, h4, h5, h6⟩ | ⟨rfl, h4, h5, h6⟩ |
      ⟨rfl, h4, h5⟩⟩ := h <;> simp_all <;> ring
  · intro z hx hy
    simp [IsDefect, hopMap, mem_hopTo, hx, hy]

/-- Change of the number of unmarked defects in a hop. -/
lemma udf_hopMap {ε : SignType} {b : Bond V} {c : TagConf V} (h : HopCond ε b c)
    (hv : ∀ z ∈ c.1, ∀ σ : Fin 2, (z, σ) ∉ c.2) :
    (udf (hopMap b c) : ℤ) = udf c + 2 * (ε : ℤ) := by
  have hne := h.ne
  obtain ⟨x, y, σ⟩ := b
  have hs := spin_ne σ
  have hs' := hs.symm
  have hyx : y ≠ x := Ne.symm hne
  simp only [udf, Finset.card_filter, Nat.cast_sum]
  rw [sum_two (x := x) (y := y) hne (g := fun z => ((if Ud z c then 1 else 0 : ℕ) : ℤ))]
  · have hvx := hv x
    simp only [Ud, isDefect_iff σ, HopCond, hopMap, mem_hopTo, mem_markMove, ne_eq,
      Prod.mk.injEq] at h hne ⊢
    have hx1 := fun hx => hvx hx σ
    have hx2 := fun hx => hvx hx (1 - σ)
    clear hvx hv
    obtain ⟨h1, h2, h3, ⟨rfl, h4, h5, h6⟩ | ⟨rfl, h4, h5, h6⟩ | ⟨rfl, h4, h5, h6⟩ |
      ⟨rfl, h4, h5⟩⟩ := h <;> by_cases hx : x ∈ c.1 <;> simp_all <;> ring
  · intro z hx hy
    have : Ud z (hopMap (x, y, σ) c) ↔ Ud z c := by
      simp only [Ud, IsDefect, hopMap, mem_hopTo, mem_markMove, ne_eq, Prod.mk.injEq, hx, hy]
      by_cases h1 : x ∈ c.1 <;> simp [h1]
    simp only [this]

omit [Fintype V] in
/-- Marks and validity are kept by a hop, and so is the number of electrons. -/
lemma card_marks_hopMap {ε : SignType} {b : Bond V} {c : TagConf V} (h : HopCond ε b c) :
    (hopMap b c).1.card = c.1.card := by
  simp only [hopMap, markMove]
  split_ifs with hx
  · rw [Finset.card_insert_of_notMem (fun hy => h.2.2.1 (Finset.mem_of_mem_erase hy)),
      Finset.card_erase_add_one hx]
  · rfl

omit [Fintype V] in
lemma card_electrons_hopMap {ε : SignType} {b : Bond V} {c : TagConf V} (h : HopCond ε b c) :
    (hopMap b c).2.card = c.2.card := by
  simp only [hopMap, hopTo]
  rw [Finset.card_insert_of_notMem (fun hy => h.2.1 (Finset.mem_of_mem_erase hy)),
    Finset.card_erase_add_one h.1]

omit [Fintype V] in
lemma valid_hopMap {ε : SignType} {b : Bond V} {c : TagConf V} (h : HopCond ε b c)
    (hv : ∀ z ∈ c.1, ∀ σ : Fin 2, (z, σ) ∉ c.2) :
    ∀ z ∈ (hopMap b c).1, ∀ σ : Fin 2, (z, σ) ∉ (hopMap b c).2 := by
  have hne := h.ne
  obtain ⟨x, y, σ⟩ := b
  intro z hz τ
  have hvz := fun h => hv z h σ
  have hvz' := fun h => hv z h (1 - σ)
  clear hv
  have hτ : τ = σ ∨ τ = 1 - σ := by
    fin_cases σ <;> fin_cases τ <;> simp
  have hs := spin_ne σ
  simp only [HopCond, hopMap, mem_hopTo, mem_markMove, ne_eq, Prod.mk.injEq] at h hne hz ⊢
  by_cases e1 : z = x <;> by_cases e2 : z = y <;> by_cases e3 : x ∈ c.1 <;>
    rcases hτ with rfl | rfl <;> simp_all

omit [Fintype V] in
lemma tagValid_hopMap {ε : SignType} {b : Bond V} {c : TagConf V} (h : HopCond ε b c) {m : ℕ}
    (hv : TagValid m c) : TagValid m (hopMap b c) :=
  ⟨(card_marks_hopMap h).trans hv.1, valid_hopMap h hv.2⟩

omit [Fintype V] in
lemma tagValid_hopMap_iff {ε : SignType} {b : Bond V} {c : TagConf V} (h : HopCond ε b c) {m : ℕ} :
    TagValid m (hopMap b c) ↔ TagValid m c := by
  refine ⟨fun hv => ?_, tagValid_hopMap h⟩
  have := tagValid_hopMap (hopCond_rev h) hv
  rwa [hopMap_rev h] at this

/-! ### Location of defects -/

omit [Fintype V]

/-- The two hops exchange the same pair of sites in opposite directions. -/
def Opp (b b' : Bond V) : Prop := b'.1 = b.2.1 ∧ b'.2.1 = b.1

instance : DecidableRel (Opp (V := V)) := fun b b' => by unfold Opp; infer_instance

omit [DecidableEq V] in
lemma ud_of_lower {b : Bond V} {c : TagConf V} (h : HopCond (-1) b c) : Ud b.1 c := by
  obtain ⟨x, y, σ⟩ := b
  simp only [HopCond, Ud, isDefect_iff σ] at h ⊢
  simp_all

lemma ud_of_raise {b : Bond V} {c : TagConf V} (h : HopCond 1 b c) : Ud b.1 (hopMap b c) := by
  have hne := h.ne
  obtain ⟨x, y, σ⟩ := b
  have hs := spin_ne σ
  simp only [HopCond, Ud, isDefect_iff σ, hopMap, mem_hopTo, mem_markMove] at h hne ⊢
  simp_all

/-- Lowering after raising on another bond: a defect was there before. -/
lemma ud_before {b b' : Bond V} {c : TagConf V} (hb : ¬Opp b b') (h : HopCond 1 b c)
    (h' : HopCond (-1) b' (hopMap b c)) : Ud b'.1 c ∨ Ud b'.2.1 c := by
  have hne := h.ne
  have hne' := h'.ne
  obtain ⟨x, y, σ⟩ := b
  obtain ⟨x', y', σ'⟩ := b'
  have hs := spin_ne σ
  have hσ : σ' = σ ∨ σ' = 1 - σ := by fin_cases σ <;> fin_cases σ' <;> simp
  simp only [Opp, HopCond, Ud, isDefect_iff σ, hopMap, mem_hopTo, mem_markMove, ne_eq,
    Prod.mk.injEq] at h h' hne hne' hb ⊢
  by_cases e1 : x' = y
  · have e2 : y' ≠ x := fun e => hb ⟨e1, e⟩
    right
    rcases hσ with rfl | rfl <;> simp_all
  · left
    rcases hσ with rfl | rfl <;> simp_all

lemma dbl_after_left {b b' : Bond V} {c : TagConf V} (h : HopCond 1 b (hopMap b' c)) :
    Dbl b.1 (hopMap b (hopMap b' c)) := by
  have hne := h.ne
  generalize hopMap b' c = d at h
  obtain ⟨x, y, σ⟩ := b
  have hs := spin_ne σ
  simp only [HopCond, dbl_iff σ, hopMap, mem_hopTo] at h hne ⊢
  simp_all

lemma dbl_after_right {b b' : Bond V} {c : TagConf V} (h : HopCond 1 b c)
    (h' : HopCond 0 b' (hopMap b c)) :
    Dbl b.1 (hopMap b' (hopMap b c)) ∨ Dbl b'.1 (hopMap b' (hopMap b c)) := by
  have hne := h.ne
  have hne' := h'.ne
  obtain ⟨x, y, σ⟩ := b
  obtain ⟨x', y', σ'⟩ := b'
  have hs := spin_ne σ
  have hs' := spin_ne σ'
  have hσ : σ' = σ ∨ σ' = 1 - σ := by fin_cases σ <;> fin_cases σ' <;> simp
  simp only [HopCond, dbl_iff σ, hopMap, mem_hopTo, ne_eq, Prod.mk.injEq] at h h' hne hne' ⊢
  by_cases e1 : y' = x
  · right
    rcases hσ with rfl | rfl <;> simp_all
  · left
    have e1' := Ne.symm e1
    rcases hσ with rfl | rfl <;> simp_all

end HubbardCoexistence.Phys.Rot
