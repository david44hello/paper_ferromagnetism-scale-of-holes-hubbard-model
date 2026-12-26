-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Measurement
public import HubbardCoexistence.Phys.FreeDomain
import Mathlib

/-! # Cells of the open cube: sites next to a cell wall are rare -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.OneHole

open scoped BigOperators

variable {d : ℕ}

/-- The cube `[0, m)^d`. -/
abbrev cube (d m : ℕ) : Finset (Fin d → ℤ) := latBox (0 : Fin d → ℤ) fun _ => m

lemma mem_cube {m : ℕ} {x : Fin d → ℤ} : x ∈ cube d m ↔ ∀ j, 0 ≤ x j ∧ x j < m := by
  simp [cube, latBox]

lemma card_cube (d m : ℕ) : (cube d m).card = m ^ d := by
  simp [cube, latBox, Fintype.card_piFinset]

/-- Coordinates within distance two of a wall between intervals, or of an end of `[0, m)`. -/
def seamCoord (l m : ℕ) : Finset ℤ :=
  ((Finset.range (m / l + 1)).biUnion fun q => Finset.Icc ((q : ℤ) * l - 2) (q * l + 1)) ∪
    Finset.Icc ((m : ℤ) - 2) (m + 1)

/-- Sites near the cube with a coordinate next to a wall. -/
def seam (d l m : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Ico (-2 : ℤ) (m + 2)).filter fun y => ∃ j, y j ∈ seamCoord l m

lemma mem_seamCoord_of_wall {l m q : ℕ} (hq : q ≤ m / l) {t : ℤ} (h1 : (q : ℤ) * l - 2 ≤ t)
    (h2 : t ≤ q * l + 1) : t ∈ seamCoord l m :=
  Finset.mem_union_left _ (Finset.mem_biUnion.mpr
    ⟨q, Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨h1, h2⟩⟩)

lemma mem_seamCoord_of_end {l m : ℕ} {t : ℤ} (h1 : (m : ℤ) - 2 ≤ t) (h2 : t ≤ m + 1) :
    t ∈ seamCoord l m :=
  Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨h1, h2⟩)

lemma card_seamCoord_le (l m : ℕ) : (seamCoord l m).card ≤ 4 * (m / l + 2) := by
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : ((Finset.range (m / l + 1)).biUnion fun q =>
      Finset.Icc ((q : ℤ) * l - 2) (q * l + 1)).card ≤ (m / l + 1) * 4 := by
    refine (Finset.card_biUnion_le_card_mul _ _ 4 fun q _ => ?_).trans (by simp)
    rw [Int.card_Icc]
    omega
  have h2 : (Finset.Icc ((m : ℤ) - 2) (m + 1)).card = 4 := by
    rw [Int.card_Icc]
    omega
  omega

lemma card_seam_le (d l m : ℕ) : (seam d l m).card ≤ d * (4 * (m / l + 2) * (m + 4) ^ (d - 1)) := by
  classical
  let I : Finset ℤ := Finset.Ico (-2 : ℤ) (m + 2)
  have hI : I.card = m + 4 := by
    rw [Int.card_Ico]
    omega
  have hsub : seam d l m ⊆ (Finset.univ : Finset (Fin d)).biUnion fun j =>
      Fintype.piFinset fun i => if i = j then seamCoord l m else I := by
    intro y hy
    obtain ⟨hy1, j, hj⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Fintype.mem_piFinset.mpr fun i => ?_⟩
    by_cases hij : i = j
    · subst hij
      simpa using hj
    · rw [ite_eq_right hij]
      exact Fintype.mem_piFinset.mp hy1 i
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_biUnion_le_card_mul _ _ (4 * (m / l + 2) * (m + 4) ^ (d - 1)) fun j _ => ?_).trans
    (by simp)
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have h1 : ∏ i ∈ Finset.univ.erase j, (if i = j then seamCoord l m else I).card =
      (m + 4) ^ (d - 1) := by
    rw [Finset.prod_congr rfl fun i hi => by rw [ite_eq_right (Finset.ne_of_mem_erase hi), hI],
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin]
  rw [h1]
  refine Nat.mul_le_mul_right _ ?_
  simpa using card_seamCoord_le l m

/-- The sites next to walls are a fraction `O(1/l)` of the cube. -/
lemma card_seam_le_real (d l m : ℕ) (hl : 1 ≤ l) (hlm : l ≤ m) :
    ((seam d l m).card : ℝ) ≤ (12 * d * 5 ^ (d - 1) : ℝ) * ((m : ℝ) ^ d / l) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hl.trans hlm
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 := card_seam_le 0 l m
    simp only [Nat.zero_mul, Nat.le_zero] at h0
    simp [h0]
  have h1 : ((seam d l m).card : ℝ) ≤ d * (4 * (((m / l : ℕ) : ℝ) + 2) * ((m : ℝ) + 4) ^ (d - 1)) := by
    exact_mod_cast card_seam_le d l m
  have h2 : ((m / l : ℕ) : ℝ) ≤ (m : ℝ) / l := Nat.cast_div_le
  have h3 : 1 ≤ (m : ℝ) / l := (one_le_div hl').mpr (by exact_mod_cast hlm)
  have h4 : 4 * (((m / l : ℕ) : ℝ) + 2) ≤ 12 * ((m : ℝ) / l) := by linarith
  have h5 : ((m : ℝ) + 4) ^ (d - 1) ≤ (5 * m) ^ (d - 1) := by
    gcongr
    linarith
  calc ((seam d l m).card : ℝ) ≤ d * (4 * (((m / l : ℕ) : ℝ) + 2) * ((m : ℝ) + 4) ^ (d - 1)) := h1
    _ ≤ d * (12 * ((m : ℝ) / l) * (5 * m) ^ (d - 1)) := by gcongr
    _ = 12 * d * 5 ^ (d - 1) * ((m : ℝ) ^ (d - 1 + 1) / l) := by rw [mul_pow, pow_succ]; ring
    _ = _ := by rw [Nat.sub_add_cancel hd]

/-- Two close coordinates in different intervals are next to a wall. -/
lemma mem_seamCoord_of_ne {l m : ℕ} (hl : 1 ≤ l) {s t : ℤ} (hs : 0 ≤ s) (hsm : s < m) (ht : 0 ≤ t)
    (htm : t < m) (h1 : s ≤ t + 2) (h2 : t ≤ s + 2) (hne : cellIdx l m s ≠ cellIdx l m t) :
    s ∈ seamCoord l m := by
  lift s to ℕ using hs
  lift t to ℕ using ht
  have hst : s / l ≠ t / l := by
    intro h
    exact hne (by simp [cellIdx, h])
  have hs' : s < m := by exact_mod_cast hsm
  have ht' : t < m := by exact_mod_cast htm
  rcases lt_or_gt_of_ne hst with h | h
  · have a1 : t / l * l ≤ t := Nat.div_mul_le_self t l
    have a2 : s < t / l * l := (Nat.div_lt_iff_lt_mul hl).mp h
    have a3 : t / l ≤ m / l := Nat.div_le_div_right ht'.le
    refine mem_seamCoord_of_wall a3 ?_ ?_ <;> zify at a1 a2 <;> push_cast <;> linarith
  · have a1 : s / l * l ≤ s := Nat.div_mul_le_self s l
    have a2 : t < s / l * l := (Nat.div_lt_iff_lt_mul hl).mp h
    have a3 : s / l ≤ m / l := Nat.div_le_div_right hs'.le
    refine mem_seamCoord_of_wall a3 ?_ ?_ <;> zify at a1 a2 <;> push_cast <;> linarith

lemma exists_cellIdx_ne {l m : ℕ} {x y : Fin d → ℤ} (h : cellOf l m x ≠ cellOf l m y) :
    ∃ j, cellIdx l m (x j) ≠ cellIdx l m (y j) := by
  by_contra hcon
  push Not at hcon
  refine h (funext fun j => Fin.ext ?_)
  simp [cellOf, hcon j]

/-- Two close sites of the cube in different cells are next to a wall. -/
lemma mem_seam_of_cell_ne {l m : ℕ} (hl : 1 ≤ l) {x y : Fin d → ℤ} (hx : x ∈ cube d m)
    (hy : y ∈ cube d m) (h1 : ∀ j, x j ≤ y j + 2) (h2 : ∀ j, y j ≤ x j + 2)
    (hne : cellOf l m x ≠ cellOf l m y) : x ∈ seam d l m := by
  rw [mem_cube] at hx hy
  obtain ⟨j, hj⟩ := exists_cellIdx_ne hne
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, j, ?_⟩
  · have := hx i
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · exact mem_seamCoord_of_ne hl (hx j).1 (hx j).2 (hy j).1 (hy j).2 (h1 j) (h2 j) hj

/-- A union of cells has a small boundary layer. -/
lemma card_thicken_le {l m : ℕ} (hl : 1 ≤ l) (P : (Fin d → Fin (m + 1)) → Prop) [DecidablePred P] :
    (thicken ((cube d m).filter fun x => P (cellOf l m x))).card ≤
      ((cube d m).filter fun x => P (cellOf l m x)).card + (seam d l m).card := by
  classical
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro y hy
  obtain ⟨x, hxB, hxy⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨hx, hPx⟩ := Finset.mem_filter.mp hxB
  have hxy' : ∀ j, x j - 2 ≤ y j ∧ y j ≤ x j + 2 := fun j =>
    Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hxy j)
  have hx' := mem_cube.mp hx
  rw [Finset.mem_union]
  by_cases hyc : y ∈ cube d m
  · by_cases hP : P (cellOf l m y)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hyc, hP⟩)
    · refine Or.inr (mem_seam_of_cell_ne hl hyc hx (fun j => (hxy' j).2)
        (fun j => by have := (hxy' j).1; omega) fun h => hP (h ▸ hPx))
  · right
    rw [mem_cube] at hyc
    push Not at hyc
    obtain ⟨j, hj⟩ := hyc
    have hxj := hx' j
    have hyj := hxy' j
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, j, ?_⟩
    · have := hx' i
      have := hxy' i
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · by_cases h0 : 0 ≤ y j
      · have := hj h0
        exact mem_seamCoord_of_end (by omega) (by omega)
      · exact mem_seamCoord_of_wall (q := 0) (Nat.zero_le _) (by push_cast; omega) (by push_cast; omega)

end HubbardCoexistence.Phys.OneHole
