-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.ExchangeDensity.Matrix
import Mathlib

/-! # Exchange maxima of finite lattice regions

Splitting a region along the fibres of a map, and the exact tilings of a box by smaller boxes. -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators

namespace ExDensity

variable {d : ℕ}

/-- Exchange maximum of a finite lattice region. -/
abbrev regMax (S : Finset (Fin d → ℤ)) : ℝ := exMax (regionGraph S)

/-- Number of directions leading from `x` out of `Q`. -/
def outDeg (Q : Finset (Fin d → ℤ)) (x : Fin d → ℤ) : ℝ :=
  ∑ j : Fin d, ((if x + Pi.single j 1 ∉ Q then 1 else 0) + if x - Pi.single j 1 ∉ Q then 1 else 0)

lemma outDeg_nonneg (Q : Finset (Fin d → ℤ)) (x : Fin d → ℤ) : 0 ≤ outDeg Q x :=
  Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num

lemma latBoundary_eq (Q : Finset (Fin d → ℤ)) : (latBoundary Q : ℝ) = ∑ x ∈ Q, outDeg Q x := by
  unfold latBoundary outDeg
  push_cast
  rfl

/-- Counting neighbours by their direction. -/
lemma sum_dir_le {β γ : Type*} [Fintype β] [DecidableEq γ] (π : β → γ) (hπ : Function.Injective π)
    (R : β → Prop) [DecidablePred R] (u w : Fin d → γ) (A B : Fin d → Prop) [DecidablePred A]
    [DecidablePred B] (h : ∀ y, R y → ∃ j, π y = u j ∧ A j ∨ π y = w j ∧ B j) :
    ∑ y, (if R y then (1 : ℝ) else 0) ≤ ∑ j, ((if A j then 1 else 0) + if B j then 1 else 0) := by
  have h1 : ∀ y, (if R y then (1 : ℝ) else 0) ≤
      ∑ j, ((if π y = u j ∧ A j then 1 else 0) + if π y = w j ∧ B j then 1 else 0) := by
    intro y
    have h0 : ∀ j, (0 : ℝ) ≤ (if π y = u j ∧ A j then 1 else 0) + if π y = w j ∧ B j then 1 else 0 :=
      fun j => by split_ifs <;> norm_num
    split_ifs with hR
    · obtain ⟨j, hj⟩ := h y hR
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ j))
      rcases hj with hj | hj
      · rw [ite_eq_left hj]; split_ifs <;> norm_num
      · rw [ite_eq_left hj]; split_ifs <;> norm_num
    · exact Finset.sum_nonneg fun j _ => h0 j
  have h2 : ∀ (z : γ) (C : Prop) [Decidable C],
      ∑ y, (if π y = z ∧ C then (1 : ℝ) else 0) ≤ if C then 1 else 0 := by
    intro z C _
    by_cases hC : C
    · simp only [hC, and_true, ite_true, Finset.sum_boole]
      have : (Finset.univ.filter fun y => π y = z).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact hπ (ha.trans hb.symm)
      exact_mod_cast this
    · simp [hC]
  calc ∑ y, (if R y then (1 : ℝ) else 0)
      ≤ ∑ y, ∑ j, ((if π y = u j ∧ A j then 1 else 0) + if π y = w j ∧ B j then 1 else 0) :=
        Finset.sum_le_sum fun y _ => h1 y
    _ = ∑ j, (∑ y, (if π y = u j ∧ A j then 1 else 0) + ∑ y, if π y = w j ∧ B j then 1 else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_add_distrib
    _ ≤ _ := Finset.sum_le_sum fun j _ => add_le_add (h2 _ _) (h2 _ _)

lemma regMax_le_card (S : Finset (Fin d → ℤ)) : regMax S ≤ 2 * d * S.card := by
  have h0 : exMax (⊥ : SimpleGraph {x // x ∈ S}) = 0 := by
    obtain ⟨ψ, -, -, h⟩ := exists_exMax (⊥ : SimpleGraph {x // x ∈ S})
    rw [← h, qf_exchangeMat]
    simp
  refine (exMax_le_add (⊥ : SimpleGraph {x // x ∈ S}) (regionGraph S)).trans ?_
  rw [h0, zero_add]
  have h1 : ∀ x : {x // x ∈ S}, ∑ y : {x // x ∈ S}, (if (regionGraph S).Adj x y ∧
      ¬(⊥ : SimpleGraph {x // x ∈ S}).Adj x y then (1 : ℝ) else 0) ≤ 2 * d := by
    intro x
    refine (sum_dir_le Subtype.val Subtype.val_injective _ (fun j => x.1 + Pi.single j 1)
      (fun j => x.1 - Pi.single j 1) (fun _ => True) (fun _ => True) ?_).trans ?_
    · rintro y ⟨⟨j, hj | hj⟩, -⟩
      · exact ⟨j, Or.inl ⟨hj, trivial⟩⟩
      · exact ⟨j, Or.inr ⟨by rw [hj, add_sub_cancel_right], trivial⟩⟩
    · simp; linarith
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  simp [mul_comm]

/-! ### Splitting along a predicate -/

lemma regMax_filter (U : Finset (Fin d → ℤ)) (p : (Fin d → ℤ) → Prop) [DecidablePred p] :
    exMax (subGraph (regionGraph U) fun x => p x.1) = regMax (U.filter p) := by
  refine exMax_congr
    { toFun := fun x => ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.2⟩⟩
      invFun := fun x => ⟨⟨x.1, (Finset.mem_filter.mp x.2).1⟩, (Finset.mem_filter.mp x.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } fun x y => Iff.rfl

lemma regMax_split_le (U : Finset (Fin d → ℤ)) (p : (Fin d → ℤ) → Prop) [DecidablePred p] :
    regMax (U.filter p) + regMax (U.filter fun x => ¬p x) ≤ regMax U := by
  rw [← regMax_filter U p, ← regMax_filter U fun x => ¬p x]
  exact exMax_sub_add_le (regionGraph U) fun x => p x.1

lemma regMax_mono {S T : Finset (Fin d → ℤ)} (h : S ⊆ T) : regMax S ≤ regMax T := by
  have h1 := regMax_split_le T (· ∈ S)
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr h] at h1
  have h2 := exMax_nonneg (regionGraph (T.filter fun x => ¬x ∈ S))
  linarith

/-- The bonds that leave a piece contained in `Q` for sites outside `Q`. -/
lemma cut_half_le (U Q : Finset (Fin d → ℤ)) (p : (Fin d → ℤ) → Prop) [DecidablePred p]
    (h1 : ∀ x ∈ U, p x → x ∈ Q) (h2 : ∀ x ∈ U, x ∈ Q → p x) :
    ∑ x : {x // x ∈ U}, ∑ y : {x // x ∈ U},
      (if (regionGraph U).Adj x y ∧ p x.1 ∧ ¬p y.1 then (1 : ℝ) else 0) ≤ latBoundary Q := by
  have h3 : ∀ x : {x // x ∈ U}, ∑ y : {x // x ∈ U},
      (if (regionGraph U).Adj x y ∧ p x.1 ∧ ¬p y.1 then (1 : ℝ) else 0) ≤
        if p x.1 then outDeg Q x.1 else 0 := by
    intro x
    by_cases hx : p x.1
    · rw [ite_eq_left hx]
      refine sum_dir_le Subtype.val Subtype.val_injective _ (fun j => x.1 + Pi.single j 1)
        (fun j => x.1 - Pi.single j 1) (fun j => x.1 + Pi.single j 1 ∉ Q)
        (fun j => x.1 - Pi.single j 1 ∉ Q) ?_
      rintro y ⟨⟨j, hj⟩, -, hy⟩
      have hyQ : y.1 ∉ Q := fun h => hy (h2 _ y.2 h)
      rcases hj with hj | hj
      · exact ⟨j, Or.inl ⟨hj, hj ▸ hyQ⟩⟩
      · have : y.1 = x.1 - Pi.single j 1 := by rw [hj, add_sub_cancel_right]
        exact ⟨j, Or.inr ⟨this, this ▸ hyQ⟩⟩
    · simp [hx]
  refine (Finset.sum_le_sum fun x _ => h3 x).trans ?_
  rw [latBoundary_eq, Finset.sum_coe_sort U fun x => if p x then outDeg Q x else 0,
    ← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => outDeg_nonneg Q x
  intro x hx
  rw [Finset.mem_filter] at hx
  exact h1 x hx.1 hx.2

lemma regMax_le_split (U Q : Finset (Fin d → ℤ)) (p : (Fin d → ℤ) → Prop) [DecidablePred p]
    (h1 : ∀ x ∈ U, p x → x ∈ Q) (h2 : ∀ x ∈ U, x ∈ Q → p x) :
    regMax U ≤ regMax (U.filter p) + regMax (U.filter fun x => ¬p x) + 2 * latBoundary Q := by
  rw [← regMax_filter U p, ← regMax_filter U fun x => ¬p x]
  refine (exMax_le_sub_add (regionGraph U) fun x => p x.1).trans ?_
  have h3 := cut_half_le U Q p h1 h2
  have h4 : (cutSize (regionGraph U) (fun x => p x.1) : ℝ) =
      ∑ x : {x // x ∈ U}, ∑ y : {x // x ∈ U},
        (if (regionGraph U).Adj x y ∧ p x.1 ∧ ¬p y.1 then (1 : ℝ) else 0) +
      ∑ x : {x // x ∈ U}, ∑ y : {x // x ∈ U},
        (if (regionGraph U).Adj x y ∧ p x.1 ∧ ¬p y.1 then (1 : ℝ) else 0) := by
    conv_rhs => rw [Finset.sum_comm (γ := {x // x ∈ U})]
    rw [Finset.sum_comm (γ := {x // x ∈ U})]
    unfold cutSize
    rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    nth_rw 2 [Finset.sum_comm (γ := {x // x ∈ U})]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hs := (regionGraph U).adj_comm x y
    by_cases ha : (regionGraph U).Adj x y <;> by_cases hx : p x.1 <;> by_cases hy : p y.1 <;>
      simp [ha, hx, hy, ← hs]
  rw [h4]
  linarith

/-! ### Splitting along the fibres of a map -/

variable {α : Type*} [DecidableEq α]

lemma sum_fibre_le (φ : (Fin d → ℤ) → α) (I : Finset α) (U : Finset (Fin d → ℤ)) :
    ∑ i ∈ I, regMax (U.filter fun x => φ x = i) ≤ regMax U := by
  induction I using Finset.induction_on generalizing U with
  | empty => simpa using exMax_nonneg _
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    have h1 := ih (U.filter fun x => ¬φ x = i)
    have h2 := regMax_split_le U fun x => φ x = i
    have h3 : ∀ i' ∈ I, (U.filter fun x => ¬φ x = i).filter (fun x => φ x = i') =
        U.filter fun x => φ x = i' := by
      intro i' hi'
      ext x
      simp only [Finset.mem_filter]
      refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
      rintro rfl
      exact hi (h.2 ▸ hi')
    rw [Finset.sum_congr rfl fun i' hi' => by rw [h3 i' hi']] at h1
    linarith

lemma le_sum_fibre (φ : (Fin d → ℤ) → α) (Q : α → Finset (Fin d → ℤ))
    (hQ : ∀ i x, x ∈ Q i ↔ φ x = i) (I : Finset α) (U : Finset (Fin d → ℤ))
    (hU : ∀ x ∈ U, φ x ∈ I) :
    regMax U ≤ ∑ i ∈ I, (regMax (U.filter fun x => φ x = i) + 2 * latBoundary (Q i)) := by
  induction I using Finset.induction_on generalizing U with
  | empty =>
    have : U = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by simpa using hU x hx
    subst this
    simpa using regMax_le_card (∅ : Finset (Fin d → ℤ))
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    have h1 := ih (U.filter fun x => ¬φ x = i) (by
      intro x hx
      rw [Finset.mem_filter] at hx
      exact (Finset.mem_insert.mp (hU x hx.1)).resolve_left hx.2)
    have h2 := regMax_le_split U (Q i) (fun x => φ x = i) (fun x _ h => (hQ i x).mpr h)
      (fun x _ h => (hQ i x).mp h)
    have h3 : ∀ i' ∈ I, (U.filter fun x => ¬φ x = i).filter (fun x => φ x = i') =
        U.filter fun x => φ x = i' := by
      intro i' hi'
      ext x
      simp only [Finset.mem_filter]
      refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
      rintro rfl
      exact hi (h.2 ▸ hi')
    rw [Finset.sum_congr rfl fun i' hi' => by rw [h3 i' hi']] at h1
    linarith

/-! ### Boxes -/

lemma mem_latBox {c : Fin d → ℤ} {ℓ : Fin d → ℕ} {x : Fin d → ℤ} :
    x ∈ latBox c ℓ ↔ ∀ j, c j ≤ x j ∧ x j < c j + ℓ j := by
  simp [latBox, Fintype.mem_piFinset]

lemma card_latBox (c : Fin d → ℤ) (ℓ : Fin d → ℕ) : (latBox c ℓ).card = ∏ j, ℓ j := by
  simp [latBox, Fintype.card_piFinset]

lemma regMax_translate (c c' : Fin d → ℤ) (ℓ : Fin d → ℕ) :
    regMax (latBox c ℓ) = regMax (latBox c' ℓ) := by
  refine exMax_congr ((Equiv.addRight (c' - c)).subtypeEquiv fun x => ?_) fun x y => ?_
  · simp only [mem_latBox, Equiv.coe_addRight, Pi.add_apply, Pi.sub_apply]
    refine forall_congr' fun j => ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · change (∃ j, _ ∨ _) ↔ ∃ j, _ ∨ _
    refine exists_congr fun j => ?_
    simp only [Equiv.subtypeEquiv_apply, Equiv.coe_addRight]
    rw [add_right_comm x.1, add_right_comm y.1, add_left_inj, add_left_inj]

lemma latBoundary_translate (c c' : Fin d → ℤ) (ℓ : Fin d → ℕ) :
    latBoundary (latBox c ℓ) = latBoundary (latBox c' ℓ) := by
  have hmem : ∀ x, x ∈ latBox c ℓ ↔ x + (c' - c) ∈ latBox c' ℓ := by
    intro x
    simp only [mem_latBox, Pi.add_apply, Pi.sub_apply]
    refine forall_congr' fun j => ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  unfold latBoundary
  refine Finset.sum_equiv (Equiv.addRight (c' - c)) hmem fun x _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Equiv.coe_addRight]
  refine congrArg₂ _ (if_congr (not_congr ?_) rfl rfl) (if_congr (not_congr ?_) rfl rfl)
  · rw [hmem, add_right_comm]
  · rw [hmem, sub_add_eq_add_sub]

/-- The cell of side lengths `ℓ` with index `i`, counted from the corner `c`. -/
def cell (c : Fin d → ℤ) (ℓ : Fin d → ℕ) (i : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  latBox (fun j => c j + i j * ℓ j) ℓ

/-- Index of the cell that contains `x`. -/
def cellIdx (c : Fin d → ℤ) (ℓ : Fin d → ℕ) (x : Fin d → ℤ) : Fin d → ℤ :=
  fun j => (x j - c j) / ℓ j

lemma mem_cell (c : Fin d → ℤ) {ℓ : Fin d → ℕ} (hℓ : ∀ j, 1 ≤ ℓ j) (i x : Fin d → ℤ) :
    x ∈ cell c ℓ i ↔ cellIdx c ℓ x = i := by
  rw [cell, mem_latBox, funext_iff]
  refine forall_congr' fun j => ?_
  have hpos : (0 : ℤ) < ℓ j := by exact_mod_cast hℓ j
  unfold cellIdx
  constructor
  · rintro ⟨h1, h2⟩
    refine le_antisymm (Int.lt_add_one_iff.mp ?_) ?_
    · rw [Int.ediv_lt_iff_lt_mul hpos]; linarith
    · rw [Int.le_ediv_iff_mul_le hpos]; linarith
  · intro h
    have h1 := (Int.le_ediv_iff_mul_le hpos).mp h.ge
    have h2 := (Int.ediv_lt_iff_lt_mul hpos).mp (Int.lt_add_one_iff.mpr h.le)
    constructor <;> linarith

lemma cellIdx_mem (c : Fin d → ℤ) {ℓ : Fin d → ℕ} (hℓ : ∀ j, 1 ≤ ℓ j) (m : Fin d → ℕ)
    (x : Fin d → ℤ) : cellIdx c ℓ x ∈ latBox 0 m ↔ x ∈ latBox c fun j => ℓ j * m j := by
  rw [mem_latBox, mem_latBox]
  refine forall_congr' fun j => ?_
  have hpos : (0 : ℤ) < ℓ j := by exact_mod_cast hℓ j
  unfold cellIdx
  rw [Pi.zero_apply, zero_add, Int.le_ediv_iff_mul_le hpos, Int.ediv_lt_iff_lt_mul hpos]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma filter_cellIdx (c : Fin d → ℤ) {ℓ : Fin d → ℕ} (hℓ : ∀ j, 1 ≤ ℓ j) (m : Fin d → ℕ)
    {i : Fin d → ℤ} (hi : i ∈ latBox 0 m) :
    ((latBox c fun j => ℓ j * m j).filter fun x => cellIdx c ℓ x = i) = cell c ℓ i := by
  ext x
  rw [Finset.mem_filter, mem_cell c hℓ, ← cellIdx_mem c hℓ]
  exact ⟨And.right, fun h => ⟨h ▸ hi, h⟩⟩

/-- Exact tiling, lower bound. -/
lemma tile_le (c : Fin d → ℤ) {ℓ : Fin d → ℕ} (hℓ : ∀ j, 1 ≤ ℓ j) (m : Fin d → ℕ) :
    (∏ j, m j : ℕ) * regMax (latBox c ℓ) ≤ regMax (latBox c fun j => ℓ j * m j) := by
  refine le_trans (le_of_eq ?_) (sum_fibre_le (cellIdx c ℓ) (latBox 0 m) _)
  rw [Finset.sum_congr rfl fun i hi => by rw [filter_cellIdx c hℓ m hi, cell,
    regMax_translate _ c ℓ], Finset.sum_const, card_latBox, nsmul_eq_mul]

/-- Exact tiling, upper bound. -/
lemma le_tile (c : Fin d → ℤ) {ℓ : Fin d → ℕ} (hℓ : ∀ j, 1 ≤ ℓ j) (m : Fin d → ℕ) :
    regMax (latBox c fun j => ℓ j * m j) ≤
      (∏ j, m j : ℕ) * (regMax (latBox c ℓ) + 2 * latBoundary (latBox c ℓ)) := by
  refine (le_sum_fibre (cellIdx c ℓ) (cell c ℓ) (mem_cell c hℓ) (latBox 0 m) _
    fun x hx => (cellIdx_mem c hℓ m x).mpr hx).trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun i hi => by rw [filter_cellIdx c hℓ m hi, cell,
    regMax_translate _ c ℓ, latBoundary_translate _ c ℓ], Finset.sum_const, card_latBox, nsmul_eq_mul]

/-- Two boxes compared through a common exact tiling. -/
lemma box_compare (c c' : Fin d → ℤ) {ℓ ℓ' : Fin d → ℕ} (hℓ : ∀ j, 1 ≤ ℓ j) (hℓ' : ∀ j, 1 ≤ ℓ' j) :
    (latBox c' ℓ').card * regMax (latBox c ℓ) ≤
      (latBox c ℓ).card * (regMax (latBox c' ℓ') + 2 * latBoundary (latBox c' ℓ')) := by
  have h1 := tile_le c hℓ ℓ'
  have h2 := le_tile c' hℓ' ℓ
  simp_rw [mul_comm (ℓ' _) (ℓ _)] at h2
  rw [regMax_translate c' c] at h2
  rw [card_latBox, card_latBox]
  exact h1.trans h2

/-- Each face of a box is at most the fraction `1 / l` of it. -/
lemma face_le (c : Fin d → ℤ) {ℓ : Fin d → ℕ} {l : ℕ} (hℓ : ∀ j, l ≤ ℓ j) (j : Fin d) :
    l * ((latBox c ℓ).filter fun x => x + Pi.single j 1 ∉ latBox c ℓ).card ≤ (latBox c ℓ).card ∧
    l * ((latBox c ℓ).filter fun x => x - Pi.single j 1 ∉ latBox c ℓ).card ≤ (latBox c ℓ).card := by
  have hinj : ∀ (F : Finset (Fin d → ℤ)) (a s : ℤ), s ≠ 0 → (∀ x ∈ F, x j = a) →
      Set.InjOn (fun q : ℕ × (Fin d → ℤ) => q.2 + Pi.single j (s * q.1))
        (Finset.range l ×ˢ F : Finset _) := by
    rintro F a s hs hF ⟨i, x⟩ hx ⟨i', x'⟩ hx' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hx hx'
    simp only at h
    have hj := congrFun h j
    simp only [Pi.add_apply, Pi.single_eq_same, hF x hx.2, hF x' hx'.2] at hj
    have hi : (i : ℤ) = i' := mul_left_cancel₀ hs (add_left_cancel hj)
    rw [hi] at h
    rw [add_right_cancel h, Nat.cast_injective hi]
  have hmem : ∀ (x : Fin d → ℤ) (r : ℤ), x ∈ latBox c ℓ → c j ≤ x j + r → x j + r < c j + ℓ j →
      x + Pi.single j r ∈ latBox c ℓ := by
    intro x r hx h1 h2
    rw [mem_latBox] at hx ⊢
    intro k
    by_cases hk : k = j
    · subst hk; simpa using ⟨h1, h2⟩
    · simpa [hk] using hx k
  constructor
  · have hF : ∀ x ∈ (latBox c ℓ).filter (fun x => x + Pi.single j 1 ∉ latBox c ℓ),
        x j = c j + ℓ j - 1 := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have h1 := mem_latBox.mp hx.1 j
      by_contra hne
      exact hx.2 (hmem x 1 hx.1 (by linarith) (by omega))
    nth_rw 1 [← Finset.card_range l]
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn _ ?_ (hinj _ _ (-1) (by norm_num) hF)
    rintro ⟨i, x⟩ hx
    have hx' := Finset.mem_product.mp hx
    have h1 := hF x hx'.2
    have h2 := Finset.mem_range.mp hx'.1
    have h3 := hℓ j
    exact hmem x _ (Finset.mem_filter.mp hx'.2).1 (by simp only at *; omega) (by simp only at *; omega)
  · have hF : ∀ x ∈ (latBox c ℓ).filter (fun x => x - Pi.single j 1 ∉ latBox c ℓ), x j = c j := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have h1 := mem_latBox.mp hx.1 j
      by_contra hne
      refine hx.2 ?_
      rw [sub_eq_add_neg, ← Pi.single_neg]
      exact hmem x (-1) hx.1 (by omega) (by omega)
    nth_rw 1 [← Finset.card_range l]
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn _ ?_ (hinj _ _ 1 (by norm_num) hF)
    rintro ⟨i, x⟩ hx
    have hx' := Finset.mem_product.mp hx
    have h1 := hF x hx'.2
    have h2 := Finset.mem_range.mp hx'.1
    have h3 := hℓ j
    exact hmem x _ (Finset.mem_filter.mp hx'.2).1 (by simp only at *; omega) (by simp only at *; omega)

/-- The boundary of a box with sides at least `l` is at most the fraction `2 d / l` of it. -/
lemma latBoundary_box_le (c : Fin d → ℤ) {ℓ : Fin d → ℕ} {l : ℕ} (hℓ : ∀ j, l ≤ ℓ j) :
    (l : ℝ) * latBoundary (latBox c ℓ) ≤ 2 * d * (latBox c ℓ).card := by
  have h : l * latBoundary (latBox c ℓ) ≤ 2 * d * (latBox c ℓ).card := by
    unfold latBoundary
    rw [Finset.sum_comm, Finset.mul_sum]
    refine (Finset.sum_le_sum (g := fun _ => 2 * (latBox c ℓ).card) fun j _ => ?_).trans ?_
    · rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter]
      have := face_le c hℓ j
      linarith [this.1, this.2]
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact le_of_eq (by ring)
  exact_mod_cast h

end ExDensity

end HubbardCoexistence.Phys
