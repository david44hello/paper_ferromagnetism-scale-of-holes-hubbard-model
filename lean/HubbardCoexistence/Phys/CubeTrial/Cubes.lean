-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.CubeTrial.Polarized
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Disjoint cubes on the torus and their first Dirichlet mode
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.CubeTrial

open scoped BigOperators

/-! ### The one-dimensional mode -/

section Wave

/-- First Dirichlet mode on `{1, ..., t}`; it vanishes at `0` and at `t + 1`. -/
def wave (t k : ℕ) : ℝ := Real.sin (Real.pi * k / (t + 1))

theorem wave_zero (t : ℕ) : wave t 0 = 0 := by simp [wave]

theorem wave_last (t : ℕ) : wave t (t + 1) = 0 := by
  have h : (0 : ℝ) < t + 1 := by positivity
  unfold wave
  rw [Nat.cast_add, Nat.cast_one, mul_div_assoc, div_self h.ne', mul_one, Real.sin_pi]

theorem wave_nonneg {t k : ℕ} (hk : k ≤ t + 1) : 0 ≤ wave t k := by
  have h : (0 : ℝ) < t + 1 := by positivity
  have hk' : (k : ℝ) ≤ t + 1 := by exact_mod_cast hk
  refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
  rw [div_le_iff₀ h]
  exact mul_le_mul_of_nonneg_left hk' Real.pi_pos.le

theorem wave_one_pos {t : ℕ} (ht : 1 ≤ t) : 0 < wave t 1 := by
  have h : (0 : ℝ) < t + 1 := by positivity
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ h]
  refine mul_lt_mul_of_pos_left ?_ Real.pi_pos
  push_cast
  linarith

theorem wave_rec (t k : ℕ) :
    wave t (k + 2) + wave t k = 2 * Real.cos (Real.pi / (t + 1)) * wave t (k + 1) := by
  have h : (0 : ℝ) < t + 1 := by positivity
  unfold wave
  have h1 : Real.pi * ((k + 2 : ℕ) : ℝ) / (t + 1) =
      Real.pi * ((k + 1 : ℕ) : ℝ) / (t + 1) + Real.pi / (t + 1) := by
    push_cast; field_simp; ring
  have h2 : Real.pi * (k : ℝ) / (t + 1) =
      Real.pi * ((k + 1 : ℕ) : ℝ) / (t + 1) - Real.pi / (t + 1) := by
    push_cast; field_simp; ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

end Wave

/-! ### Cubes -/

section Cubes

variable {d L : ℕ} {h t : ℕ}

/-- The union of the cubes of side `t` with corners `t * c i`. -/
def inCubes (t : ℕ) (c : Fin h → Fin d → ℕ) (x : Site d L) : Prop :=
  ∃ i, ∀ j, (x j).val / t = c i j

instance (t : ℕ) (c : Fin h → Fin d → ℕ) : DecidablePred (inCubes (L := L) t c) := fun x => by
  unfold inCubes; infer_instance

/-- The cube containing a site. -/
def cubeLab (t : ℕ) (c : Fin h → Fin d → ℕ) (x : {x : Site d L // inCubes t c x}) : Fin h :=
  x.2.choose

theorem cubeLab_spec {c : Fin h → Fin d → ℕ} (x : {x : Site d L // inCubes t c x}) (j : Fin d) :
    (x.1 j).val / t = c (cubeLab t c x) j := x.2.choose_spec j

theorem cubeLab_eq {c : Fin h → Fin d → ℕ} (hc : Function.Injective c)
    (x : {x : Site d L // inCubes t c x}) {i : Fin h} (hi : ∀ j, (x.1 j).val / t = c i j) :
    cubeLab t c x = i :=
  hc (funext fun j => by rw [← cubeLab_spec x j, hi j])

/-- Product of the one-dimensional modes. -/
def cubeAmp (t : ℕ) (x : Site d L) : ℝ := ∏ j, wave t ((x j).val % t + 1)

theorem cubeAmp_nonneg (ht : 1 ≤ t) (x : Site d L) : 0 ≤ cubeAmp t x :=
  Finset.prod_nonneg fun j _ => wave_nonneg (by have := Nat.mod_lt (x j).val ht; omega)

/-- Neighbour of `x` in direction `s.1`, forward or backward. -/
def nbr (x : Site d L) (s : Fin d × Bool) : Site d L :=
  Function.update x s.1 (if s.2 then x s.1 + 1 else x s.1 - 1)

/-- The step `s` from `x` stays in the cube of `x`. -/
def Stays (t : ℕ) (x : Site d L) (s : Fin d × Bool) : Prop :=
  if s.2 then (x s.1).val % t + 1 < t else 1 ≤ (x s.1).val % t

instance (t : ℕ) (x : Site d L) : DecidablePred (Stays t x) := fun s => by
  unfold Stays; infer_instance

theorem one_ne_zero_zmod (hL : 3 ≤ L) : (1 : ZMod L) ≠ 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  exact one_ne_zero

theorem two_ne_zero_zmod (hL : 3 ≤ L) : (1 : ZMod L) + 1 ≠ 0 := by
  intro e
  have h2 : ((2 : ℕ) : ZMod L) = 0 := by push_cast; rw [← one_add_one_eq_two]; exact e
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 L).mp h2)
  omega

theorem val_succ (hL : 3 ≤ L) (a : ZMod L) (ha : a.val + 1 < L) : (a + 1).val = a.val + 1 := by
  have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
  rw [ZMod.val_add_of_lt (by rw [h1]; exact ha), h1]

theorem nbr_adj (hL : 3 ≤ L) (x : Site d L) (s : Fin d × Bool) : (torusGraph d L).Adj x (nbr x s) := by
  obtain ⟨j, b⟩ := s
  have h1 := one_ne_zero_zmod hL
  refine ⟨fun e => ?_, j, ?_⟩
  · have := congrFun e j
    cases b
    · simp only [nbr, Function.update_self, Bool.false_eq_true, ite_false] at this
      exact h1 (sub_eq_self.mp this.symm)
    · simp [nbr] at this
      exact h1 this
  · cases b
    · right
      funext i
      by_cases hi : i = j
      · subst hi; simp [nbr]
      · simp [nbr, hi]
    · left
      funext i
      by_cases hi : i = j
      · subst hi; simp [nbr]
      · simp [nbr, hi]

theorem nbr_injective (hL : 3 ≤ L) (x : Site d L) : Function.Injective (nbr x) := by
  have h1 := one_ne_zero_zmod hL
  have h2 := two_ne_zero_zmod hL
  rintro ⟨j, b⟩ ⟨j', b'⟩ e
  have hj : j = j' := by
    by_contra hne
    have := congrFun e j
    cases b
    · simp [nbr, hne, sub_eq_self] at this
      exact h1 this
    · simp [nbr, hne] at this
      exact h1 this
  subst hj
  have h3 := congrFun e j
  have hpm : x j + 1 ≠ x j - 1 := fun h => h2 (by
    have h4 : x j + 1 - (x j - 1) = 0 := sub_eq_zero.mpr h
    rw [← h4]; ring)
  cases b <;> cases b'
  · rfl
  · simp only [nbr, Function.update_self, ite_true, Bool.false_eq_true, ite_false] at h3
    exact absurd h3.symm hpm
  · simp only [nbr, Function.update_self, ite_true, Bool.false_eq_true, ite_false] at h3
    exact absurd h3 hpm
  · rfl

variable [NeZero L]

theorem val_pred (hL : 3 ≤ L) (a : ZMod L) (ha : 1 ≤ a.val) : (a - 1).val = a.val - 1 := by
  have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
  rw [ZMod.val_sub (by rw [h1]; exact ha), h1]

/-- Quotient and remainder of the moved coordinate. -/
theorem nbr_coord (hL : 3 ≤ L) (ht : 1 ≤ t) (x : Site d L) (s : Fin d × Bool)
    (hx : (x s.1).val / t * t + t ≤ L) (hs : Stays t x s) :
    (nbr x s s.1).val / t = (x s.1).val / t ∧
      (nbr x s s.1).val % t + 1 = if s.2 then (x s.1).val % t + 2 else (x s.1).val % t := by
  obtain ⟨j, b⟩ := s
  have hdm := Nat.div_add_mod' (x j).val t
  cases b
  · simp only [Stays, Bool.false_eq_true, ite_false] at hs
    simp only [nbr, Function.update_self, Bool.false_eq_true, ite_false]
    have hlt := Nat.mod_lt (x j).val ht
    rw [val_pred hL _ (by omega)]
    have := (Nat.div_mod_unique (a := (x j).val - 1) (c := (x j).val % t - 1) (d := (x j).val / t)
      ht).mpr ⟨by rw [mul_comm]; omega, by omega⟩
    rw [this.1, this.2]
    exact ⟨rfl, by omega⟩
  · simp only [Stays, ite_true] at hs
    simp only at hx
    simp only [nbr, Function.update_self, ite_true]
    rw [val_succ hL _ (by omega)]
    have := (Nat.div_mod_unique (a := (x j).val + 1) (c := (x j).val % t + 1) (d := (x j).val / t)
      ht).mpr ⟨by rw [mul_comm]; omega, hs⟩
    rw [this.1, this.2]
    exact ⟨rfl, rfl⟩

/-- Value of the product mode extended by zero to the neighbour in direction `s`. -/
def stepAmp (t : ℕ) (x : Site d L) (s : Fin d × Bool) : ℝ :=
  (∏ i ∈ Finset.univ.erase s.1, wave t ((x i).val % t + 1)) *
    wave t (if s.2 then (x s.1).val % t + 2 else (x s.1).val % t)

theorem stepAmp_eq (hL : 3 ≤ L) (ht : 1 ≤ t) (x : Site d L) (s : Fin d × Bool)
    (hx : (x s.1).val / t * t + t ≤ L) (hs : Stays t x s) : stepAmp t x s = cubeAmp t (nbr x s) := by
  unfold stepAmp cubeAmp
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ s.1), (nbr_coord hL ht x s hx hs).2]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [nbr, Function.update_of_ne (Finset.ne_of_mem_erase hi)]

omit [NeZero L] in
theorem stepAmp_eq_zero (ht : 1 ≤ t) (x : Site d L) (s : Fin d × Bool) (hs : ¬Stays t x s) :
    stepAmp t x s = 0 := by
  unfold stepAmp
  obtain ⟨j, b⟩ := s
  have hlt := Nat.mod_lt (x j).val ht
  cases b
  · simp only [Stays, Bool.false_eq_true, ite_false] at hs
    simp only [Bool.false_eq_true, ite_false]
    rw [show (x j).val % t = 0 by omega, wave_zero, mul_zero]
  · simp only [Stays, ite_true] at hs
    simp only [ite_true]
    rw [show (x j).val % t + 2 = t + 1 by omega, wave_last, mul_zero]

omit [NeZero L] in
/-- The eigenvalue equation of the product mode, before restriction to the steps in the cube. -/
theorem sum_stepAmp (x : Site d L) :
    ∑ s, stepAmp t x s = 2 * d * Real.cos (Real.pi / (t + 1)) * cubeAmp t x := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ j, ∑ b, stepAmp t x (j, b) = 2 * Real.cos (Real.pi / (t + 1)) * cubeAmp t x := by
    intro j
    rw [Fintype.sum_bool]
    unfold stepAmp cubeAmp
    simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [← mul_add, wave_rec, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    ring
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- The product mode is a subsolution of the adjacency operator inside the cubes. -/
theorem cube_eigen (hL : 3 ≤ L) (ht : 1 ≤ t) {c : Fin h → Fin d → ℕ} (hc : Function.Injective c)
    (hfit : ∀ i j, c i j * t + t ≤ L) (x : {x : Site d L // inCubes t c x}) :
    2 * d * Real.cos (Real.pi / (t + 1)) * cubeAmp t x.1 ≤
      ∑ y, if (subGraph (torusGraph d L) (inCubes t c)).Adj x y ∧ cubeLab t c y = cubeLab t c x
        then cubeAmp t y.1 else 0 := by
  have hx : ∀ j, (x.1 j).val / t * t + t ≤ L := fun j => by rw [cubeLab_spec x j]; exact hfit _ _
  have hcube : ∀ s, Stays t x.1 s → ∀ j, (nbr x.1 s j).val / t = c (cubeLab t c x) j := by
    intro s hs j
    rw [← cubeLab_spec x j]
    by_cases hj : j = s.1
    · subst hj; exact (nbr_coord hL ht x.1 s (hx _) hs).1
    · rw [nbr, Function.update_of_ne hj]
  let φ : Fin d × Bool → {x : Site d L // inCubes t c x} := fun s =>
    if hs : Stays t x.1 s then ⟨nbr x.1 s, cubeLab t c x, hcube s hs⟩ else x
  have hφ : ∀ s, Stays t x.1 s → (φ s).1 = nbr x.1 s := fun s hs => by simp [φ, hs]
  set F : {x : Site d L // inCubes t c x} → ℝ := fun y =>
    if (subGraph (torusGraph d L) (inCubes t c)).Adj x y ∧ cubeLab t c y = cubeLab t c x
      then cubeAmp t y.1 else 0 with hF
  have hF0 : ∀ y, 0 ≤ F y := fun y => by
    simp only [hF]; split_ifs
    · exact cubeAmp_nonneg ht _
    · exact le_rfl
  have hFφ : ∀ s, Stays t x.1 s → F (φ s) = stepAmp t x.1 s := by
    intro s hs
    have h1 : (subGraph (torusGraph d L) (inCubes t c)).Adj x (φ s) := by
      change (torusGraph d L).Adj x.1 (φ s).1
      rw [hφ s hs]; exact nbr_adj hL _ _
    have h2 : cubeLab t c (φ s) = cubeLab t c x :=
      cubeLab_eq hc _ fun j => by rw [hφ s hs]; exact hcube s hs j
    simp only [hF]
    rw [ite_eq_left ⟨h1, h2⟩, hφ s hs, stepAmp_eq hL ht x.1 s (hx _) hs]
  rw [← sum_stepAmp, ← Finset.sum_filter_of_ne (p := Stays t x.1) fun s _ hne => by
    by_contra hs; exact hne (stepAmp_eq_zero ht x.1 s hs)]
  calc ∑ s ∈ Finset.univ.filter (Stays t x.1), stepAmp t x.1 s
      = ∑ s ∈ Finset.univ.filter (Stays t x.1), F (φ s) :=
        Finset.sum_congr rfl fun s hs => (hFφ s (Finset.mem_filter.mp hs).2).symm
    _ = ∑ y ∈ (Finset.univ.filter (Stays t x.1)).image φ, F y := by
        rw [Finset.sum_image]
        intro s hs s' hs' e
        have hs1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
        have hs2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs')).2
        refine nbr_injective hL x.1 ?_
        rw [← hφ s hs1, ← hφ s' hs2, e]
    _ ≤ ∑ y, F y := Finset.sum_le_univ_sum_of_nonneg hF0

omit [NeZero L] in
/-- The corner of a cube. -/
theorem exists_corner (ht : 1 ≤ t) {c : Fin h → Fin d → ℕ} (hc : Function.Injective c)
    (hfit : ∀ i j, c i j * t + t ≤ L) (i : Fin h) :
    ∃ x : {x : Site d L // inCubes t c x}, cubeLab t c x = i ∧ 0 < cubeAmp t x.1 := by
  have hval : ∀ j, ((c i j * t : ℕ) : ZMod L).val = c i j * t := fun j =>
    ZMod.val_cast_of_lt (by have := hfit i j; omega)
  have hq : ∀ j, ((c i j * t : ℕ) : ZMod L).val / t = c i j := fun j => by
    rw [hval, Nat.mul_div_cancel _ ht]
  refine ⟨⟨fun j => ((c i j * t : ℕ) : ZMod L), i, hq⟩, cubeLab_eq hc _ hq, ?_⟩
  refine Finset.prod_pos fun j _ => ?_
  rw [hval, Nat.mul_mod_left]
  exact wave_one_pos ht

theorem card_inCubes_le (ht : 1 ≤ t) (c : Fin h → Fin d → ℕ) :
    Fintype.card {x : Site d L // inCubes t c x} ≤ h * t ^ d := by
  let f : {x : Site d L // inCubes t c x} → Fin h × (Fin d → Fin t) := fun x =>
    (cubeLab t c x, fun j => ⟨(x.1 j).val % t, Nat.mod_lt _ ht⟩)
  have hf : Function.Injective f := by
    intro x y e
    have h1 : cubeLab t c x = cubeLab t c y := congrArg Prod.fst e
    have h2 : ∀ j, (x.1 j).val % t = (y.1 j).val % t := fun j =>
      congrArg Fin.val (congrFun (congrArg Prod.snd e) j)
    refine Subtype.ext (funext fun j => ZMod.val_injective L ?_)
    rw [← Nat.div_add_mod (x.1 j).val t, ← Nat.div_add_mod (y.1 j).val t, cubeLab_spec x j,
      cubeLab_spec y j, h1, h2]
  refine (Fintype.card_le_of_injective f hf).trans (le_of_eq ?_)
  simp

theorem le_card_inCubes (ht : 1 ≤ t) {c : Fin h → Fin d → ℕ} (hc : Function.Injective c)
    (hfit : ∀ i j, c i j * t + t ≤ L) : h ≤ Fintype.card {x : Site d L // inCubes t c x} := by
  choose r hr _ using fun i => exists_corner (L := L) ht hc hfit i
  have := Fintype.card_le_of_injective r fun i j e => by rw [← hr i, ← hr j, e]
  simpa using this

/-- Energy of `h` polarized cubes with one vacancy each. -/
theorem eTJ_cubes_le (hL : 3 ≤ L) (ht : 1 ≤ t) {c : Fin h → Fin d → ℕ} (hc : Function.Injective c)
    (hfit : ∀ i j, c i j * t + t ≤ L) (J : ℝ) :
    eTJ (subGraph (torusGraph d L) (inCubes t c)) J h ≤
      -(2 * d * Real.cos (Real.pi / (t + 1)) * h) := by
  choose r hr hpos using fun i => exists_corner (L := L) ht hc hfit i
  exact eTJ_le_polarized _ J (cubeLab t c) (fun x => cubeAmp t x.1) _
    (fun x => cubeAmp_nonneg ht x.1) r hr hpos (cube_eigen hL ht hc hfit)

end Cubes

end HubbardCoexistence.Phys.CubeTrial
