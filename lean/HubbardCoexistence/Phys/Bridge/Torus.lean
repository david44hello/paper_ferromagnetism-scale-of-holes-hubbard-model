-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Core
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The torus graph: two-colouring and degree -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

theorem torus_bipartite_aux (d L : ℕ) [NeZero L] (hL : Even L) : Bipartite (torusGraph d L) := by
  let f : ZMod L →+* ZMod 2 := ZMod.castHom hL.two_dvd (ZMod 2)
  let p : Site d L → ZMod 2 := fun x => ∑ j, f (x j)
  have hstep : ∀ (x : Site d L) (j : Fin d), p (x + Pi.single j 1) = p x + 1 := by
    intro x j
    simp only [p, Pi.add_apply, map_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hflip : ∀ a : ZMod 2, decide (a = 0) ≠ decide (a + 1 = 0) := by decide
  refine ⟨fun x => decide (p x = 0), ?_⟩
  rintro x y ⟨_, j, rfl | rfl⟩
  · simpa only [hstep] using hflip (p x)
  · simpa only [hstep] using (hflip (p y)).symm

/-- The neighbours of `x`, labelled by a direction and an orientation. -/
def torusNbr {d L : ℕ} (x : Site d L) (p : Fin d × Bool) : Site d L :=
  if p.2 then x + Pi.single p.1 1 else x - Pi.single p.1 1

theorem torus_nbr_subset (d L : ℕ) [NeZero L] (x : Site d L) :
    (Finset.univ.filter fun y => (torusGraph d L).Adj x y) ⊆ Finset.univ.image (torusNbr x) := by
  intro y hy
  rw [Finset.mem_filter] at hy
  obtain ⟨_, _, j, h | h⟩ := hy
  · exact Finset.mem_image.mpr ⟨(j, true), Finset.mem_univ _, by simp [torusNbr, h]⟩
  · exact Finset.mem_image.mpr ⟨(j, false), Finset.mem_univ _, by simp [torusNbr, h]⟩

theorem torus_degLe_aux (d L : ℕ) [NeZero L] : DegLe (torusGraph d L) (2 * d) := by
  intro x
  refine (Finset.card_le_card (torus_nbr_subset d L x)).trans (Finset.card_image_le.trans ?_)
  simp [mul_comm]

theorem torus_degree_aux (d L : ℕ) [NeZero L] (hL : 3 ≤ L) (x : Site d L) :
    (Finset.univ.filter fun y => (torusGraph d L).Adj x y).card = 2 * d := by
  have h1 : (1 : ZMod L) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 1 L).mp (by simpa using h)
    exact absurd (Nat.le_of_dvd one_pos this) (by omega)
  have h2 : (1 : ZMod L) ≠ -1 := by
    intro h
    have h3 : ((2 : ℕ) : ZMod L) = 0 := by
      push_cast
      linear_combination h
    exact absurd (Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 L).mp h3)) (by omega)
  let v : Fin d × Bool → Site d L := fun p => Pi.single p.1 (if p.2 then 1 else -1)
  have hv : ∀ p, torusNbr x p = x + v p := by
    rintro ⟨j, b⟩
    cases b <;> simp [torusNbr, v, sub_eq_add_neg, Pi.single_neg]
  have hc : ∀ b : Bool, (if b then (1 : ZMod L) else -1) ≠ 0 := by
    intro b; cases b <;> simp [h1]
  have hv0 : ∀ p, v p ≠ 0 := by
    intro p h
    have := congrFun h p.1
    simp only [v, Pi.single_eq_same, Pi.zero_apply] at this
    exact hc _ this
  have hinj : Function.Injective (torusNbr x) := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    rw [hv, hv] at h
    have h' : v (i, b) = v (j, c) := add_left_cancel h
    have hij : i = j := by
      by_contra hij
      have := congrFun h' i
      simp only [v, Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
      exact hc _ this
    subst hij
    have h3 := congrFun h' i
    simp only [v, Pi.single_eq_same] at h3
    cases b <;> cases c <;> simp_all [eq_comm]
  have hsub : Finset.univ.image (torusNbr x) ⊆
      Finset.univ.filter fun y => (torusGraph d L).Adj x y := by
    intro y hy
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, p.1, ?_⟩
    · rw [hv]
      intro h
      exact hv0 p (by simpa using h.symm)
    · obtain ⟨j, b⟩ := p
      cases b
      · right; simp [torusNbr]
      · left; simp [torusNbr]
  rw [(torus_nbr_subset d L x).antisymm hsub, Finset.card_image_of_injective _ hinj]
  simp [mul_comm]

end HubbardCoexistence.Phys
