-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Kinetic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Partition of the torus into boxes with sides between `q` and `2q` -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Crossover

open scoped BigOperators InnerProductSpace

/-! ### One axis -/

/-- Index of the interval containing `z`: intervals `[iq, (i+1)q)`, the last one extended to `L`. -/
def cellIdx {L : ℕ} (q : ℕ) (z : ZMod L) : ℕ := min (z.val / q) (L / q - 1)

/-- Length of the interval `i`. -/
def cellLen (L q i : ℕ) : ℕ := if i + 1 = L / q then L - i * q else q

lemma cellLen_bounds {L q i : ℕ} (hq : 1 ≤ q) (hi : i < L / q) :
    q ≤ cellLen L q i ∧ cellLen L q i ≤ 2 * q ∧ i * q + cellLen L q i ≤ L := by
  have h1 : L / q * q ≤ L := Nat.div_mul_le_self L q
  have h2 : L < (L / q + 1) * q := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hq
  have h3 : (i + 1) * q ≤ L / q * q := Nat.mul_le_mul_right q hi
  unfold cellLen
  split_ifs with h
  · rw [← h] at h1 h2
    have e1 : (i + 1) * q = i * q + q := by ring
    have e2 : (i + 1 + 1) * q = i * q + 2 * q := by ring
    omega
  · have e1 : (i + 1) * q = i * q + q := by ring
    omega

section OneAxis

variable {L : ℕ} [NeZero L] {q : ℕ}

omit [NeZero L] in
lemma cellIdx_lt (hq : 1 ≤ q) (hqL : q ≤ L) (z : ZMod L) : cellIdx q z < L / q := by
  have : 1 ≤ L / q := (Nat.one_le_div_iff hq).mpr hqL
  unfold cellIdx
  omega

lemma cellIdx_eq_iff (hq : 1 ≤ q) {i : ℕ} (hi : i < L / q) (z : ZMod L) :
    cellIdx q z = i ↔ i * q ≤ z.val ∧ z.val < i * q + cellLen L q i := by
  have hz : z.val < L := ZMod.val_lt z
  have hle : i ≤ z.val / q ↔ i * q ≤ z.val := Nat.le_div_iff_mul_le hq
  have hlt : z.val / q < i + 1 ↔ z.val < (i + 1) * q := Nat.div_lt_iff_lt_mul hq
  have e1 : (i + 1) * q = i * q + q := by ring
  have h1 : L / q * q ≤ L := Nat.div_mul_le_self L q
  unfold cellIdx cellLen
  split_ifs with h
  · rw [← h] at h1
    omega
  · omega

omit [NeZero L] in
lemma cell_val (hq : 1 ≤ q) {i v : ℕ} (hi : i < L / q) (hv : v < cellLen L q i) :
    (((i * q : ℕ) : ZMod L) + (v : ZMod L)).val = i * q + v := by
  have h := (cellLen_bounds hq hi).2.2
  rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- The interval `i` as a set of residues. -/
def axisCell (L q i : ℕ) [NeZero L] : Finset (ZMod L) := Finset.univ.filter fun z => cellIdx q z = i

lemma axisCell_eq (hq : 1 ≤ q) {i : ℕ} (hi : i < L / q) :
    axisCell L q i = (Finset.range (cellLen L q i)).image fun v : ℕ => ((i * q : ℕ) : ZMod L) + (v : ZMod L) := by
  ext z
  simp only [axisCell, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (cellIdx_eq_iff hq hi z).mp h
    refine ⟨z.val - i * q, by omega, ?_⟩
    rw [← Nat.cast_add, Nat.add_sub_cancel' h1, ZMod.natCast_zmod_val]
  · rintro ⟨v, hv, rfl⟩
    rw [cellIdx_eq_iff hq hi, cell_val hq hi hv]
    omega

lemma card_axisCell (hq : 1 ≤ q) {i : ℕ} (hi : i < L / q) :
    (axisCell L q i).card = cellLen L q i := by
  rw [axisCell_eq hq hi, Finset.card_image_of_injOn, Finset.card_range]
  intro v hv w hw h
  have h' := congrArg ZMod.val h
  simp only [Finset.coe_range, Set.mem_Iio] at hv hw
  simp only [cell_val hq hi hv, cell_val hq hi hw] at h'
  omega

lemma val_add_one' {z : ZMod L} (h : z.val + 1 < L) : (z + 1).val = z.val + 1 := by
  have h1 : (z + 1) = ((z.val + 1 : ℕ) : ZMod L) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt h]

lemma val_sub_one' {z : ZMod L} (h : 1 ≤ z.val) : (z - 1).val = z.val - 1 := by
  have hz : z.val < L := ZMod.val_lt z
  have h1 : (z - 1) = ((z.val - 1 : ℕ) : ZMod L) := by
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- At most one point of an interval leaves it under a unit step. -/
lemma card_leave_le (hq : 1 ≤ q) {i : ℕ} (hi : i < L / q) {u : ZMod L} (hu : u = 1 ∨ u = -1) :
    (Finset.univ.filter fun z : ZMod L => cellIdx q z = i ∧ cellIdx q (z + u) ≠ i).card ≤ 1 := by
  have hb := (cellLen_bounds hq hi).2.2
  rw [Finset.card_le_one]
  intro z hz w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, cellIdx_eq_iff hq hi] at hz hw
  apply ZMod.val_injective L
  rcases hu with rfl | rfl
  · have key : ∀ z : ZMod L, (i * q ≤ z.val ∧ z.val < i * q + cellLen L q i) →
        ¬(i * q ≤ (z + 1).val ∧ (z + 1).val < i * q + cellLen L q i) →
        z.val + 1 = i * q + cellLen L q i := by
      intro z h1 h2
      by_contra h3
      rw [val_add_one' (by omega)] at h2
      omega
    have := key z hz.1 hz.2
    have := key w hw.1 hw.2
    omega
  · have key : ∀ z : ZMod L, (i * q ≤ z.val ∧ z.val < i * q + cellLen L q i) →
        ¬(i * q ≤ (z + -1).val ∧ (z + -1).val < i * q + cellLen L q i) → z.val = i * q := by
      intro z h1 h2
      by_contra h3
      rw [← sub_eq_add_neg, val_sub_one' (by omega)] at h2
      omega
    have := key z hz.1 hz.2
    have := key w hw.1 hw.2
    omega

end OneAxis

/-! ### Boxes -/

/-- Index of the box containing `x`. -/
def cell {d L : ℕ} (q : ℕ) (x : Site d L) : Fin d → ℕ := fun j => cellIdx q (x j)

/-- All box indices. -/
def cells (d L q : ℕ) : Finset (Fin d → ℕ) := Fintype.piFinset fun _ => Finset.range (L / q)

/-- Lowest corner of a box. -/
def corner {d : ℕ} (L q : ℕ) (B : Fin d → ℕ) : Site d L := fun j => ((B j * q : ℕ) : ZMod L)

/-- Side lengths of a box. -/
def sides {d : ℕ} (L q : ℕ) (B : Fin d → ℕ) : Fin d → ℕ := fun j => cellLen L q (B j)

lemma mem_cells {d L q : ℕ} {B : Fin d → ℕ} : B ∈ cells d L q ↔ ∀ j, B j < L / q := by
  simp [cells]

lemma card_cells (d L q : ℕ) : (cells d L q).card = (L / q) ^ d := by simp [cells]

section Boxes

variable {d L : ℕ} [NeZero L] {q : ℕ}

omit [NeZero L] in
lemma cell_mem_cells (hq : 1 ≤ q) (hqL : q ≤ L) (x : Site d L) : cell q x ∈ cells d L q :=
  mem_cells.mpr fun j => cellIdx_lt hq hqL (x j)

lemma mem_boxIdx {ℓ v : Fin d → ℕ} : v ∈ boxIdx ℓ ↔ ∀ j, v j < ℓ j := by simp [boxIdx]

omit [NeZero L] in
lemma pt_val (hq : 1 ≤ q) {B : Fin d → ℕ} (hB : B ∈ cells d L q) {v : Fin d → ℕ}
    (hv : v ∈ boxIdx (sides L q B)) (j : Fin d) :
    (boxPt (corner L q B) v j).val = B j * q + v j :=
  cell_val hq (mem_cells.mp hB j) (mem_boxIdx.mp hv j)

omit [NeZero L] in
lemma pt_injOn (hq : 1 ≤ q) {B : Fin d → ℕ} (hB : B ∈ cells d L q) :
    Set.InjOn (boxPt (corner L q B)) (boxIdx (sides L q B) : Set (Fin d → ℕ)) := by
  intro v hv w hw h
  funext j
  have h' := congrArg (fun x : Site d L => (x j).val) h
  simp only [pt_val hq hB hv, pt_val hq hB hw] at h'
  omega

lemma cell_pt (hq : 1 ≤ q) {B : Fin d → ℕ} (hB : B ∈ cells d L q) {v : Fin d → ℕ}
    (hv : v ∈ boxIdx (sides L q B)) : cell q (boxPt (corner L q B) v) = B := by
  funext j
  refine (cellIdx_eq_iff hq (mem_cells.mp hB j) _).mpr ?_
  rw [pt_val hq hB hv]
  have := mem_boxIdx.mp hv j
  simp only [sides] at this
  omega

lemma image_pt (hq : 1 ≤ q) {B : Fin d → ℕ} (hB : B ∈ cells d L q) :
    (boxIdx (sides L q B)).image (boxPt (corner L q B)) = Finset.univ.filter fun x => cell q x = B := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact cell_pt hq hB hv
  · rintro hx
    have h := fun j => (cellIdx_eq_iff hq (mem_cells.mp hB j) (x j)).mp (congrFun hx j)
    refine ⟨fun j => (x j).val - B j * q, mem_boxIdx.mpr fun j => ?_, ?_⟩
    · have := h j; simp only [sides]; omega
    · funext j
      simp only [boxPt, corner]
      rw [← Nat.cast_add, Nat.add_sub_cancel' (h j).1, ZMod.natCast_zmod_val]

lemma boxHoles_eq (hq : 1 ≤ q) {B : Fin d → ℕ} (hB : B ∈ cells d L q) (η : TJConf (Site d L)) :
    boxHoles (corner L q B) (sides L q B) η = ((holes η).filter fun x => cell q x = B).card := by
  unfold boxHoles
  rw [← Finset.card_image_of_injOn ((pt_injOn hq hB).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  congr 1
  ext x
  have h := Finset.ext_iff.mp (image_pt hq hB) x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, holes] at h ⊢
  rw [← h]
  constructor
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩; exact ⟨h2, v, h1, rfl⟩
  · rintro ⟨h2, v, h1, rfl⟩; exact ⟨v, ⟨h1, h2⟩, rfl⟩

lemma sum_boxHoles (hq : 1 ≤ q) (hqL : q ≤ L) (η : TJConf (Site d L)) :
    ∑ B ∈ cells d L q, boxHoles (corner L q B) (sides L q B) η = (holes η).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := cell q) (t := cells d L q)
    fun x _ => cell_mem_cells hq hqL x]
  exact Finset.sum_congr rfl fun B hB => boxHoles_eq hq hB η

lemma card_cell (hq : 1 ≤ q) {B : Fin d → ℕ} (hB : B ∈ cells d L q) :
    q ^ d ≤ (Finset.univ.filter fun x : Site d L => cell q x = B).card := by
  have h : (Finset.univ.filter fun x : Site d L => cell q x = B) =
      Fintype.piFinset fun j => axisCell L q (B j) := by
    ext x; simp [axisCell, cell, funext_iff]
  rw [h, Fintype.card_piFinset]
  calc q ^ d = ∏ _j : Fin d, q := by simp
    _ ≤ _ := Finset.prod_le_prod fun j _ => by
      rw [card_axisCell hq (mem_cells.mp hB j)]
      exact (cellLen_bounds hq (mem_cells.mp hB j)).1

/-- Few points of a box leave it under a unit step. -/
lemma card_leave_box (hq : 1 ≤ q) {B : Fin d → ℕ} (hB : B ∈ cells d L q) (j : Fin d) {u : ZMod L}
    (hu : u = 1 ∨ u = -1) :
    (Finset.univ.filter fun x : Site d L => cell q x = B ∧ cell q (x + Pi.single j u) ≠ B).card ≤
      (2 * q) ^ (d - 1) := by
  classical
  let S : Fin d → Finset (ZMod L) := fun k =>
    if k = j then Finset.univ.filter fun z : ZMod L => cellIdx q z = B k ∧ cellIdx q (z + u) ≠ B k
    else axisCell L q (B k)
  have hsub : (Finset.univ.filter fun x : Site d L =>
      cell q x = B ∧ cell q (x + Pi.single j u) ≠ B) ⊆ Fintype.piFinset S := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨h1, h2⟩ := hx
    refine Fintype.mem_piFinset.mpr fun k => ?_
    have hk : cellIdx q (x k) = B k := congrFun h1 k
    by_cases hkj : k = j
    · subst hkj
      simp only [S, ite_eq_left, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hk, fun h3 => h2 (funext fun i => ?_)⟩
      by_cases hik : i = k
      · subst hik; simpa [cell] using h3
      · simpa [cell, hik] using congrFun h1 i
    · simp [S, hkj, axisCell, hk]
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  calc ∏ k, (S k).card ≤ ∏ k : Fin d, if k = j then 1 else 2 * q := by
        refine Finset.prod_le_prod fun k _ => ?_
        have hBk := mem_cells.mp hB k
        by_cases hkj : k = j
        · simp only [S, hkj, ite_eq_left]
          exact card_leave_le hq (hkj ▸ hBk) hu
        · simp only [S, hkj, ite_eq_right, not_false_eq_true]
          rw [card_axisCell hq hBk]
          exact (cellLen_bounds hq hBk).2.1
    _ = (2 * q) ^ (d - 1) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl, one_mul,
          Finset.prod_congr rfl (g := fun _ => 2 * q) fun k hk => ite_eq_right (Finset.ne_of_mem_erase hk)]
        simp

/-- Points of the same box are near each other. -/
lemma near_of_cell (hq : 1 ≤ q) (hqL : q ≤ L) {x y : Site d L} (h : cell q x = cell q y) :
    ∃ v : Fin d → ℤ, (∀ j, |v j| ≤ ((2 * q : ℕ) : ℤ)) ∧ y = fun j => x j + (v j : ZMod L) := by
  refine ⟨fun j => ((y j).val : ℤ) - ((x j).val : ℤ), fun j => ?_, ?_⟩
  · have hi := cellIdx_lt hq hqL (x j)
    have h1 := (cellIdx_eq_iff hq hi (x j)).mp rfl
    have h2 := (cellIdx_eq_iff hq hi (y j)).mp (congrFun h j).symm
    have h3 := (cellLen_bounds hq hi).2.1
    rw [abs_le]
    push_cast
    constructor <;> omega
  · funext j
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring

end Boxes

end HubbardCoexistence.Phys.Crossover
