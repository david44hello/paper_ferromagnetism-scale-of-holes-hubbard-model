-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseDefs
public import HubbardCoexistence.Phys.Measurement.Cells
import Mathlib

/-! # The cells of the torus as lattice boxes, and sites that leave their cell -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.PhaseCells

open scoped BigOperators

variable {d L l : ℕ}

/-- The representative of a torus site in `[0, L)^d`. -/
def valPt (x : Site d L) : Fin d → ℤ := fun j => ((x j).val : ℤ)

lemma toTorus_add (z w : Fin d → ℤ) : toTorus L (z + w) = toTorus L z + toTorus L w := by
  funext j; simp [toTorus]

lemma toTorus_single (j : Fin d) (n : ℤ) :
    toTorus L (Pi.single j n) = Pi.single j (n : ZMod L) := by
  funext k
  by_cases hk : k = j
  · subst hk; simp [toTorus]
  · simp [toTorus, hk]

variable [NeZero L]

lemma toTorus_valPt (x : Site d L) : toTorus L (valPt x) = x := by
  funext j; simp [toTorus, valPt]

lemma valPt_injective : Function.Injective (valPt : Site d L → Fin d → ℤ) := fun x y h => by
  rw [← toTorus_valPt x, h, toTorus_valPt]

lemma valPt_mem (x : Site d L) : valPt x ∈ latBox (0 : Fin d → ℤ) fun _ => L := by
  rw [ExDensity.mem_latBox]
  intro j
  have h := ZMod.val_lt (x j)
  simp only [valPt, Pi.zero_apply, zero_add]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast h⟩

lemma valPt_toTorus {z : Fin d → ℤ} (hz : z ∈ latBox (0 : Fin d → ℤ) fun _ => L) :
    valPt (toTorus L z) = z := by
  funext j
  have h := ExDensity.mem_latBox.mp hz j
  simp only [Pi.zero_apply, zero_add] at h
  simp only [valPt, toTorus, ZMod.val_intCast]
  exact Int.emod_eq_of_lt h.1 h.2

lemma toTorus_injOn {x y : Fin d → ℤ} (hx : x ∈ latBox (0 : Fin d → ℤ) fun _ => L)
    (hy : y ∈ latBox (0 : Fin d → ℤ) fun _ => L) (h : toTorus L x = toTorus L y) : x = y := by
  rw [← valPt_toTorus hx, h, valPt_toTorus hy]

omit [NeZero L] in
lemma torCell_eq (x : Site d L) : torCell l x = cellOf l L (valPt x) := rfl

lemma valPt_mem_cellSites {x : Site d L} {i : Fin d → Fin (L + 1)} :
    valPt x ∈ cellSites d l L i ↔ torCell l x = i := by
  unfold cellSites
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨valPt_mem x, h⟩⟩

lemma torCell_toTorus {z : Fin d → ℤ} {i : Fin d → Fin (L + 1)} (hz : z ∈ cellSites d l L i) :
    torCell l (toTorus L z) = i := by
  rw [← valPt_mem_cellSites, valPt_toTorus (Finset.mem_filter.mp hz).1]
  exact hz

/-- Sums over a cell of the torus are sums over the lattice cell. -/
lemma sum_cellSites (i : Fin d → Fin (L + 1)) (g : Site d L → ℝ) :
    ∑ z ∈ cellSites d l L i, g (toTorus L z) =
      ∑ x ∈ Finset.univ.filter (fun x : Site d L => torCell l x = i), g x := by
  symm
  refine Finset.sum_nbij' valPt (toTorus L) (fun x hx => ?_) (fun z hz => ?_)
    (fun x _ => toTorus_valPt x) (fun z hz => valPt_toTorus (Finset.mem_filter.mp hz).1)
    fun x _ => by rw [toTorus_valPt]
  · exact valPt_mem_cellSites.mpr (Finset.mem_filter.mp hx).2
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, torCell_toTorus hz⟩

lemma cellCard_eq (i : Fin d → Fin (L + 1)) : cellCard d L l i = (cellSites d l L i).card := by
  have h := sum_cellSites (l := l) i fun _ : Site d L => (1 : ℝ)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h.symm

lemma cellSites_nonempty (x : Site d L) : (cellSites d l L (torCell l x)).Nonempty :=
  ⟨valPt x, valPt_mem_cellSites.mpr rfl⟩

lemma cellCard_bounds_aux (hl : 1 ≤ l) (hlL : l ≤ L) (x : Site d L) :
    l ^ d ≤ cellCard d L l (torCell l x) ∧ cellCard d L l (torCell l x) ≤ (2 * l) ^ d := by
  rw [cellCard_eq]
  refine ⟨Measurement.cellSites_card hl hlL (cellSites_nonempty x), ?_⟩
  obtain ⟨h1, h2⟩ := Measurement.cellSites_eq hl hlL (cellSites_nonempty x)
  rw [h2, Measurement.card_latBox]
  calc _ ≤ ∏ _j : Fin d, 2 * l := Finset.prod_le_prod fun j _ => (h1 j).2
    _ = _ := by simp

/-! ### Sites that leave their cell -/

section Shift

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] {β : Type*} [DecidableEq β]

/-- Number of points where `f` changes under the translation by `a`. -/
def jumps (f : A → β) (a : A) : ℕ := (Finset.univ.filter fun t => f (t + a) ≠ f t).card

omit [DecidableEq A] in
lemma jumps_neg (f : A → β) (a : A) : jumps f (-a) = jumps f a := by
  unfold jumps
  refine Finset.card_bij' (fun t _ => t + -a) (fun t _ => t + a) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rw [neg_add_cancel_right]; exact ht.symm
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rw [add_neg_cancel_right]; exact ht.symm
  · intro t _; simp
  · intro t _; simp

lemma jumps_add_le (f : A → β) (a b : A) : jumps f (a + b) ≤ jumps f a + jumps f b := by
  have h1 : (Finset.univ.filter fun t => f (t + (a + b)) ≠ f t) ⊆
      (Finset.univ.filter fun t => f (t + a + b) ≠ f (t + a)) ∪
        Finset.univ.filter fun t => f (t + a) ≠ f t := by
    intro t ht
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    by_contra hc
    push Not at hc
    exact ht (by rw [← add_assoc, hc.1, hc.2])
  have h2 : (Finset.univ.filter fun t => f (t + a + b) ≠ f (t + a)).card = jumps f b := by
    unfold jumps
    refine Finset.card_equiv (Equiv.addRight a) fun t => ?_
    simp
  refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
  rw [h2, add_comm]; rfl

lemma jumps_nsmul_le (f : A → β) (a : A) (n : ℕ) : jumps f (n • a) ≤ n * jumps f a := by
  induction n with
  | zero => simp [jumps]
  | succ n ih =>
    rw [succ_nsmul]
    refine (jumps_add_le f _ _).trans ?_
    rw [add_mul, one_mul]; exact Nat.add_le_add_right ih _

lemma jumps_zsmul_le (f : A → β) (a : A) (n : ℤ) : jumps f (n • a) ≤ n.natAbs * jumps f a := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using jumps_nsmul_le f a m
  · rw [neg_smul, jumps_neg]; simpa using jumps_nsmul_le f a m

end Shift

/-- Index of the interval of one coordinate. -/
def cIdx (l L : ℕ) (t : ZMod L) : Fin (L + 1) := ⟨min (cellIdx l L (t.val : ℤ)) L, by omega⟩

omit [NeZero L] in
lemma torCell_apply (x : Site d L) (j : Fin d) : torCell l x j = cIdx l L (x j) := rfl

/-- An interval ends at a multiple of `l` or at `L`. -/
lemma jumps_cIdx_le (hlL : l ≤ L) : l * jumps (cIdx l L) 1 ≤ 2 * L := by
  have hsub : (Finset.univ.filter fun t : ZMod L => cIdx l L (t + 1) ≠ cIdx l L t) ⊆
      (Finset.range (L / l + 1)).image fun k : ℕ => ((k * l : ℕ) : ZMod L) - 1 := by
    intro t ht
    rw [Finset.mem_filter] at ht
    have h1 := ZMod.val_lt t
    rw [Finset.mem_image]
    by_cases h2 : t.val + 1 < L
    · have h3 : (t + 1).val = t.val + 1 := by
        have h : ((t.val + 1 : ℕ) : ZMod L) = t + 1 := by push_cast; rw [ZMod.natCast_zmod_val]
        rw [← h, ZMod.val_natCast_of_lt h2]
      have h4 : (t.val + 1) / l ≠ t.val / l := by
        intro h
        apply ht.2
        unfold cIdx cellIdx
        simp only [Int.toNat_natCast, h3, h]
      have h5 : l ∣ t.val + 1 := by
        by_contra hc
        exact h4 (Nat.succ_div_of_not_dvd hc)
      refine ⟨(t.val + 1) / l, Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right h2.le)), ?_⟩
      rw [Nat.div_mul_cancel h5]
      push_cast
      rw [ZMod.natCast_zmod_val, add_sub_cancel_right]
    · refine ⟨0, by simp, ?_⟩
      have h3 : t.val + 1 = L := by omega
      have h : ((t.val + 1 : ℕ) : ZMod L) = t + 1 := by push_cast; rw [ZMod.natCast_zmod_val]
      rw [h3, ZMod.natCast_self] at h
      simp only [zero_mul, Nat.cast_zero]
      rw [h, add_sub_cancel_right]
  have h1 : jumps (cIdx l L) 1 ≤ L / l + 1 := by
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    simp
  have h2 := Nat.div_mul_le_self L l
  calc l * jumps (cIdx l L) 1 ≤ l * (L / l + 1) := Nat.mul_le_mul_left l h1
    _ = L / l * l + l := by ring
    _ ≤ 2 * L := by omega

/-- Sites with a prescribed set of values of one coordinate. -/
lemma card_coord (j : Fin d) (T : Finset (ZMod L)) :
    (Finset.univ.filter fun x : Site d L => x j ∈ T).card * L = T.card * L ^ d := by
  have h1 : (Finset.univ.filter fun x : Site d L => x j ∈ T) =
      Fintype.piFinset (Function.update (fun _ => Finset.univ) j T) := by
    ext x
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨-, h⟩ k
      by_cases hk : k = j
      · subst hk; simpa using h
      · simp [hk]
    · intro h
      have := h j
      simp only [Function.update_self] at this
      exact ⟨Finset.mem_univ _, this⟩
  have h2 : ∀ k, (Function.update (fun _ : Fin d => (Finset.univ : Finset (ZMod L))) j T k).card =
      Function.update (fun _ : Fin d => L) j T.card k := by
    intro k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk, ZMod.card]
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact j.elim0
  rw [h1, Fintype.card_piFinset, Finset.prod_congr rfl fun k _ => h2 k,
    Finset.prod_update_of_mem (Finset.mem_univ j), Finset.prod_const, mul_assoc, ← pow_succ]
  congr 2
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
  omega

lemma card_leave_coord (hl : 1 ≤ l) (hlL : l ≤ L) (v : Fin d → ℤ) (j : Fin d) :
    ((Finset.univ.filter fun x : Site d L => cIdx l L (x j + (v j : ZMod L)) ≠ cIdx l L (x j)).card : ℝ) ≤
      2 * |(v j : ℝ)| * (L : ℝ) ^ d / l := by
  set T : Finset (ZMod L) := Finset.univ.filter fun t => cIdx l L (t + (v j : ZMod L)) ≠ cIdx l L t with hT
  have hF : (Finset.univ.filter fun x : Site d L => cIdx l L (x j + (v j : ZMod L)) ≠ cIdx l L (x j)) =
      Finset.univ.filter fun x : Site d L => x j ∈ T := by
    ext x; simp [hT]
  have h1 : T.card ≤ (v j).natAbs * jumps (cIdx l L) 1 := by
    have := jumps_zsmul_le (cIdx l L) 1 (v j)
    rw [zsmul_one] at this
    exact this
  have h2 := jumps_cIdx_le hlL
  have h3 := card_coord j T
  rw [hF]
  have hL : (0 : ℝ) < L := by exact_mod_cast hl.trans hlL
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have h1' : (T.card : ℝ) ≤ |(v j : ℝ)| * jumps (cIdx l L) 1 := by
    have : ((v j).natAbs : ℝ) = |(v j : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [← this]; exact_mod_cast h1
  have h2' : (l : ℝ) * jumps (cIdx l L) 1 ≤ 2 * L := by exact_mod_cast h2
  have h3' : ((Finset.univ.filter fun x : Site d L => x j ∈ T).card : ℝ) * L = T.card * (L : ℝ) ^ d := by
    exact_mod_cast h3
  rw [le_div_iff₀ hl']
  refine le_of_mul_le_mul_right ?_ hL
  have hpow : (0 : ℝ) ≤ (L : ℝ) ^ d := by positivity
  calc _ = (T.card * (L : ℝ) ^ d) * l := by rw [← h3']; ring
    _ ≤ (|(v j : ℝ)| * jumps (cIdx l L) 1 * (L : ℝ) ^ d) * l := by gcongr
    _ = |(v j : ℝ)| * (L : ℝ) ^ d * (l * jumps (cIdx l L) 1) := by ring
    _ ≤ |(v j : ℝ)| * (L : ℝ) ^ d * (2 * L) := by gcongr
    _ = _ := by ring

lemma card_leave_aux (hl : 1 ≤ l) (hlL : l ≤ L) (v : Fin d → ℤ) :
    ((Finset.univ.filter fun x : Site d L => torCell l (x + toTorus L v) ≠ torCell l x).card : ℝ) ≤
      2 * (∑ j, |(v j : ℝ)|) * (L : ℝ) ^ d / l := by
  have hsub : (Finset.univ.filter fun x : Site d L => torCell l (x + toTorus L v) ≠ torCell l x) ⊆
      Finset.univ.biUnion fun j => Finset.univ.filter fun x : Site d L =>
        cIdx l L (x j + (v j : ZMod L)) ≠ cIdx l L (x j) := by
    intro x hx
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ((Finset.univ.filter fun x : Site d L => torCell l (x + toTorus L v) ≠ torCell l x).card : ℝ) ≤
      ∑ j, ((Finset.univ.filter fun x : Site d L =>
        cIdx l L (x j + (v j : ZMod L)) ≠ cIdx l L (x j)).card : ℝ) := by exact_mod_cast h1
  refine h2.trans ((Finset.sum_le_sum fun j _ => card_leave_coord hl hlL v j).trans (le_of_eq ?_))
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]

end HubbardCoexistence.Phys.PhaseCells
