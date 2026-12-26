-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseCells.Geometry
import Mathlib

/-! # Singlet numbers of the cells of the torus -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.PhaseCells

open scoped BigOperators

variable {d L l : ℕ} [NeZero L]

/-- The torus bonds between the sites of a lattice set `B`. -/
def wrapGraph (L : ℕ) (B : Finset (Fin d → ℤ)) : SimpleGraph {x // x ∈ B} where
  Adj x y := (torusGraph d L).Adj (toTorus L x.1) (toTorus L y.1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => (torusGraph d L).loopless.irrefl _ h⟩

instance (L : ℕ) (B : Finset (Fin d → ℤ)) : DecidableRel (wrapGraph L B).Adj := fun x y => by
  unfold wrapGraph; infer_instance

/-- A bond of the torus that is not a lattice bond of `B` leaves `B` in the lattice. -/
lemma exMax_wrap_le {B : Finset (Fin d → ℤ)} (hB : B ⊆ latBox (0 : Fin d → ℤ) fun _ => L) :
    exMax (wrapGraph L B) ≤ ExDensity.regMax B + latBoundary B := by
  classical
  have hinj : Function.Injective fun x : {x // x ∈ B} => toTorus L x.1 := fun x y h =>
    Subtype.ext (toTorus_injOn (hB x.2) (hB y.2) h)
  have hadd : ∀ (z : Fin d → ℤ) (j : Fin d), toTorus L (z + Pi.single j 1) =
      toTorus L z + Pi.single j 1 := fun z j => by rw [toTorus_add, toTorus_single, Int.cast_one]
  refine (ExDensity.exMax_le_add (regionGraph B) (wrapGraph L B)).trans (add_le_add le_rfl ?_)
  rw [ExDensity.latBoundary_eq, ← Finset.sum_coe_sort B]
  refine Finset.sum_le_sum fun x _ => ?_
  refine ExDensity.sum_dir_le (fun x : {x // x ∈ B} => toTorus L x.1) hinj _
    (fun j => toTorus L x.1 + Pi.single j 1) (fun j => toTorus L x.1 - Pi.single j 1)
    (fun j => x.1 + Pi.single j 1 ∉ B) (fun j => x.1 - Pi.single j 1 ∉ B) ?_
  rintro y ⟨⟨-, j, hj | hj⟩, hno⟩
  · refine ⟨j, Or.inl ⟨hj, fun hmem => hno ?_⟩⟩
    have h1 : toTorus L (x.1 + Pi.single j 1) = toTorus L y.1 := (hadd x.1 j).trans hj.symm
    exact ⟨j, Or.inl (toTorus_injOn (hB hmem) (hB y.2) h1).symm⟩
  · refine ⟨j, Or.inr ⟨eq_sub_of_add_eq hj.symm, fun hmem => hno ?_⟩⟩
    have h1 : toTorus L (x.1 - Pi.single j 1) = toTorus L y.1 := by
      refine add_right_cancel (b := (Pi.single j 1 : Site d L)) ?_
      rw [← hadd, sub_add_cancel]; exact hj
    have h2 := toTorus_injOn (hB hmem) (hB y.2) h1
    exact ⟨j, Or.inr (by rw [← h2, sub_add_cancel])⟩

lemma exMax_wrap_cell_le (hl : 1 ≤ l) (hlL : l ≤ L) {i : Fin d → Fin (L + 1)}
    (h : (cellSites d l L i).Nonempty) :
    exMax (wrapGraph L (cellSites d l L i)) ≤
      (exchangeDensity d + 2 * d / l) * (cellSites d l L i).card := by
  have hsub : cellSites d l L i ⊆ latBox (0 : Fin d → ℤ) fun _ => L := Finset.filter_subset _ _
  refine (exMax_wrap_le hsub).trans ?_
  obtain ⟨h1, h2⟩ := Measurement.cellSites_eq hl hlL h
  have hpos : (0 : ℝ) < l := by exact_mod_cast hl
  rw [h2, exchangeDensity_eq, add_mul]
  refine add_le_add (ExDensity.regMax_box_le _ fun j => hl.trans (h1 j).1) ?_
  have h3 := ExDensity.latBoundary_box_le (fun j => (((i j : ℕ) * l : ℕ) : ℤ)) fun j => (h1 j).1
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm]
  exact h3

lemma cellSinglets_nonneg (i : Fin d → Fin (L + 1)) (φ : TJConf (Site d L) → ℂ) :
    0 ≤ cellSinglets l i φ := by
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
  split_ifs
  · exact Crossover.sngl_nonneg _ _ _
  · exact le_rfl

/-- The sites of a torus cell are the sites of the lattice cell. -/
def cellEquiv (l : ℕ) (i : Fin d → Fin (L + 1)) :
    {x : Site d L // torCell l x = i} ≃ {z // z ∈ cellSites d l L i} where
  toFun x := ⟨valPt x.1, valPt_mem_cellSites.mpr x.2⟩
  invFun z := ⟨toTorus L z.1, torCell_toTorus z.2⟩
  left_inv x := Subtype.ext (toTorus_valPt x.1)
  right_inv z := Subtype.ext (valPt_toTorus (Finset.mem_filter.mp z.2).1)

lemma cellSinglets_le_exMax (i : Fin d → Fin (L + 1)) (φ : TJConf (Site d L) → ℂ) :
    cellSinglets l i φ ≤ exMax (wrapGraph L (cellSites d l L i)) * nsq φ := by
  let G := subGraph (torusGraph d L) fun x => torCell l x = i
  have h1 := Measurement.region_exchange_le (fun x : Site d L => torCell l x = i) G φ
  have h2 : exMax G = exMax (wrapGraph L (cellSites d l L i)) := by
    refine Measurement.exMax_congr (cellEquiv l i) _ _ fun x y => ?_
    change (torusGraph d L).Adj x.1 y.1 ↔
      (torusGraph d L).Adj (toTorus L (valPt x.1)) (toTorus L (valPt y.1))
    rw [toTorus_valPt, toTorus_valPt]
  rw [← h2]
  refine le_trans (le_of_eq ?_) h1
  unfold cellSinglets
  congr 1
  symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun u hu => ?_) fun u => ?_
  · exact Finset.sum_eq_zero fun v _ => ite_eq_right fun h => hu ⟨⟨u, h.2.1⟩, rfl⟩
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun v hv => ?_) fun v => ?_
  · exact ite_eq_right fun h => hv ⟨⟨v, h.2.2⟩, rfl⟩
  · exact if_congr ⟨fun h => ⟨h, u.2, v.2⟩, fun h => h.1⟩ rfl rfl

lemma cellSinglets_le_aux (hl : 1 ≤ l) (hlL : l ≤ L) (i : Fin d → Fin (L + 1))
    (φ : TJConf (Site d L) → ℂ) :
    cellSinglets l i φ ≤ (exchangeDensity d + 2 * d / l) * cellCard d L l i * nsq φ := by
  rcases (cellSites d l L i).eq_empty_or_nonempty with h | h
  · have h1 : ∀ x : Site d L, torCell l x ≠ i := fun x hx => by
      have := valPt_mem_cellSites.mpr hx
      rw [h] at this
      exact absurd this (Finset.notMem_empty _)
    rw [cellCard_eq, h]
    simp [cellSinglets, h1]
  · refine (cellSinglets_le_exMax i φ).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · rw [cellCard_eq]; exact exMax_wrap_cell_le hl hlL h
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ### Bonds between different cells -/

lemma sum_cellSinglets_eq (φ : TJConf (Site d L) → ℂ) : ∑ i, cellSinglets l i φ =
    1 / 2 * ∑ x, ∑ y, if (torusGraph d L).Adj x y ∧ torCell l y = torCell l x then
      Crossover.sngl x y φ else 0 := by
  unfold cellSinglets
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (torCell l x)]
  · exact if_congr (by simp) rfl rfl
  · intro i _ hi
    exact ite_eq_right fun h => hi h.2.1.symm
  · simp

lemma card_cross_le (hl : 1 ≤ l) (hlL : l ≤ L) :
    ∑ x : Site d L, ∑ y : Site d L, (if (torusGraph d L).Adj x y then
      (if torCell l y ≠ torCell l x then (1 : ℝ) else 0) else 0) ≤ 4 * d * (L : ℝ) ^ d / l := by
  have h1 : ∀ x : Site d L, ∑ y : Site d L, (if (torusGraph d L).Adj x y then
      (if torCell l y ≠ torCell l x then (1 : ℝ) else 0) else 0) ≤
        ∑ p : Fin d × Bool, if torCell l (Crossover.stepBy p x) ≠ torCell l x then (1 : ℝ) else 0 :=
    fun x => Crossover.sum_adj_le x (g := fun y => if torCell l y ≠ torCell l x then (1 : ℝ) else 0)
      fun y => by split_ifs <;> norm_num
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ p : Fin d × Bool,
      ∑ x : Site d L, (if torCell l (Crossover.stepBy p x) ≠ torCell l x then (1 : ℝ) else 0) ≤
        2 * (L : ℝ) ^ d / l := by
    intro p
    let v : Fin d → ℤ := Pi.single p.1 (if p.2 then 1 else -1)
    have h3 : ∀ x : Site d L, Crossover.stepBy p x = x + toTorus L v := by
      intro x
      simp only [v]
      rw [toTorus_single]
      unfold Crossover.stepBy
      cases p.2 <;> simp
    have h4 : ∑ j, |(v j : ℝ)| = 1 := by
      rw [Finset.sum_eq_single p.1]
      · simp only [v, Pi.single_eq_same]
        cases p.2 <;> simp
      · intro j _ hj
        simp [v, hj]
      · simp
    have h5 := card_leave_aux hl hlL v
    rw [h4, mul_one] at h5
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simpa only [h3] using h5
  refine (Finset.sum_le_sum fun p _ => h2 p).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  push_cast; ring

lemma sum_cellSinglets_aux (hl : 1 ≤ l) (hlL : l ≤ L) (φ : TJConf (Site d L) → ℂ) :
    ∑ i, cellSinglets l i φ ≤ qf (exchangeMat (torusGraph d L)) φ ∧
      qf (exchangeMat (torusGraph d L)) φ ≤
        ∑ i, cellSinglets l i φ + 2 * d * (L : ℝ) ^ d / l * nsq φ := by
  rw [Crossover.qf_exchangeMat, sum_cellSinglets_eq]
  constructor
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_)
      (by norm_num)
    have := Crossover.sngl_nonneg x y φ
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd h1.1 h2
    · exact this
    · exact le_rfl
  · have h1 : ∑ x : Site d L, ∑ y : Site d L,
        (if (torusGraph d L).Adj x y then Crossover.sngl x y φ else 0) ≤
        ∑ x : Site d L, ∑ y : Site d L, (if (torusGraph d L).Adj x y ∧ torCell l y = torCell l x then
          Crossover.sngl x y φ else 0) +
        (∑ x : Site d L, ∑ y : Site d L, (if (torusGraph d L).Adj x y then
          (if torCell l y ≠ torCell l x then (1 : ℝ) else 0) else 0)) * nsq φ := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      have := Crossover.sngl_le_nsq x y φ
      by_cases h2 : (torusGraph d L).Adj x y <;> by_cases h3 : torCell l y = torCell l x <;>
        simp [h2, h3, this]
    have h2 := mul_le_mul_of_nonneg_right (card_cross_le (d := d) hl hlL)
      (show 0 ≤ nsq φ from Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h3 : 4 * d * (L : ℝ) ^ d / l * nsq φ = 2 * (2 * d * (L : ℝ) ^ d / l * nsq φ) := by ring
    linarith

lemma torus_exMax_aux (d L : ℕ) [NeZero L] :
    |exMax (torusGraph d L) - exchangeDensity d * (L : ℝ) ^ d| ≤ 4 * d * (L : ℝ) ^ d / L := by
  have h := ExDensity.torus_density_bound d L
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hpow : (0 : ℝ) < (L : ℝ) ^ d := pow_pos hL d
  rw [exchangeDensity_eq]
  rw [div_sub' hpow.ne', abs_div, abs_of_pos hpow, div_le_iff₀ hpow, mul_comm (_ ^ d)] at h
  refine h.trans (le_of_eq ?_)
  ring

end HubbardCoexistence.Phys.PhaseCells
