-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Boxes
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The lattice Dirichlet energy as a sum over the bonds of a finite region
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.BallTrial

open scoped BigOperators

section Energy

variable {d : ℕ}

theorem single_ne_zero_int (j : Fin d) : (Pi.single j 1 : Fin d → ℤ) ≠ 0 := by
  intro h
  have := congrFun h j
  simp at this

theorem single_injective_int {i j : Fin d}
    (h : (Pi.single i 1 : Fin d → ℤ) = Pi.single j 1) : i = j := by
  by_contra hne
  have := congrFun h i
  simp [hne] at this

theorem single_add_single_ne_zero (i j : Fin d) :
    (Pi.single i 1 : Fin d → ℤ) + Pi.single j 1 ≠ 0 := by
  intro h
  have := congrFun h i
  by_cases hij : i = j
  · subst hij; simp at this
  · simp [hij] at this

/-- Adjacency as a sum over directions. -/
theorem lat_adj_ite (x y : Fin d → ℤ) (t : ℝ) :
    (if (latGraph d).Adj x y then t else 0) =
      ∑ j : Fin d, ((if y = x + Pi.single j 1 then t else 0) + if x = y + Pi.single j 1 then t else 0) := by
  by_cases h : (latGraph d).Adj x y
  · rw [ite_eq_left h]
    obtain ⟨j, rfl | rfl⟩ := h
    · rw [Finset.sum_eq_single j]
      · rw [ite_eq_left rfl, ite_eq_right, add_zero]
        intro e
        rw [add_assoc] at e
        exact single_add_single_ne_zero j j (by simpa using e)
      · intro i _ hi
        rw [ite_eq_right, ite_eq_right, add_zero]
        · intro e
          rw [add_assoc] at e
          exact single_add_single_ne_zero j i (by simpa using e)
        · intro e
          exact hi (single_injective_int (add_left_cancel e)).symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single j]
      · rw [ite_eq_left rfl, ite_eq_right, zero_add]
        intro e
        rw [add_assoc] at e
        exact single_add_single_ne_zero j j (by simpa using e)
      · intro i _ hi
        rw [ite_eq_right, ite_eq_right, add_zero]
        · intro e
          exact hi (single_injective_int (add_left_cancel e)).symm
        · intro e
          rw [add_assoc] at e
          exact single_add_single_ne_zero j i (by simpa using e)
      · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    rw [ite_eq_right fun e => h ⟨j, Or.inl e⟩, ite_eq_right fun e => h ⟨j, Or.inr e⟩, add_zero]

variable {S : Finset (Fin d → ℤ)} {v : (Fin d → ℤ) →₀ ℝ}

theorem eq_zero_of_notMem (hv : v.support ⊆ S) {x : Fin d → ℤ} (hx : x ∉ S) : v x = 0 :=
  Finsupp.notMem_support_iff.mp fun h => hx (hv h)

/-- Bond products in one direction. -/
theorem sum_bond_dir (hv : v.support ⊆ S) (j : Fin d) :
    ∑ x ∈ S, ∑ y ∈ S, (if y = x + Pi.single j 1 then v x * v y else 0) =
      ∑ x ∈ S, v (x + Pi.single j 1) * v x := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · ring
  · rw [eq_zero_of_notMem hv h, zero_mul]

/-- The bond products inside the region. -/
theorem sum_bonds (hv : v.support ⊆ S) :
    ∑ x : {x // x ∈ S}, ∑ y : {x // x ∈ S}, (if (regionGraph S).Adj x y then v x * v y else 0) =
      2 * ∑ j : Fin d, ∑ x ∈ S, v (x + Pi.single j 1) * v x := by
  have h1 : ∑ x : {x // x ∈ S}, ∑ y : {x // x ∈ S},
      (if (regionGraph S).Adj x y then v x * v y else 0) =
        ∑ x ∈ S, ∑ y ∈ S, if (latGraph d).Adj x y then v x * v y else 0 := by
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_coe_sort S]
    rfl
  have h2 : ∀ j : Fin d, ∑ x ∈ S, ∑ y ∈ S, (if x = y + Pi.single j 1 then v x * v y else 0) =
      ∑ x ∈ S, v (x + Pi.single j 1) * v x := by
    intro j
    rw [Finset.sum_comm, ← sum_bond_dir hv j]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [mul_comm]
  rw [h1]
  simp_rw [lat_adj_ite]
  calc _ = ∑ j : Fin d, (∑ x ∈ S, ∑ y ∈ S, (if y = x + Pi.single j 1 then v x * v y else 0) +
        ∑ x ∈ S, ∑ y ∈ S, (if x = y + Pi.single j 1 then v x * v y else 0)) := by
        simp_rw [← Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        simp_rw [sum_bond_dir hv, h2]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

theorem hasSum_sq (hv : v.support ⊆ S) :
    HasSum (fun x : Fin d → ℤ => v x ^ 2) (∑ x ∈ S, v x ^ 2) := by
  refine hasSum_sum_of_ne_finset_zero fun x hx => ?_
  rw [eq_zero_of_notMem hv hx, zero_pow two_ne_zero]

theorem hasSum_sq_shift (hv : v.support ⊆ S) (e : Fin d → ℤ) :
    HasSum (fun x : Fin d → ℤ => v (x + e) ^ 2) (∑ x ∈ S, v x ^ 2) := by
  have h := (Equiv.hasSum_iff (Equiv.addRight e)).mpr (hasSum_sq hv)
  exact h

theorem hasSum_cross (hv : v.support ⊆ S) (e : Fin d → ℤ) :
    HasSum (fun x : Fin d → ℤ => v (x + e) * v x) (∑ x ∈ S, v (x + e) * v x) := by
  refine hasSum_sum_of_ne_finset_zero fun x hx => ?_
  rw [eq_zero_of_notMem hv hx, mul_zero]

/-- One direction of the Dirichlet energy. -/
theorem tsum_dir (hv : v.support ⊆ S) (e : Fin d → ℤ) :
    HasSum (fun x : Fin d → ℤ => (v (x + e) - v x) ^ 2)
      (2 * ∑ x ∈ S, v x ^ 2 - 2 * ∑ x ∈ S, v (x + e) * v x) := by
  have h := ((hasSum_sq_shift hv e).add (hasSum_sq hv)).sub ((hasSum_cross hv e).mul_left 2)
  rw [← two_mul] at h
  refine h.congr_fun ?_
  intro x
  ring

/-- The Dirichlet energy: `2 d` per unit mass minus the bond products inside the region. -/
theorem latEnergy_eq (hv : v.support ⊆ S) :
    latEnergy v = 2 * d * ∑ x ∈ S, v x ^ 2 -
      ∑ x : {x // x ∈ S}, ∑ y : {x // x ∈ S}, if (regionGraph S).Adj x y then v x * v y else 0 := by
  unfold latEnergy
  rw [(hasSum_sum fun j _ => tsum_dir hv (Pi.single j 1)).tsum_eq, sum_bonds hv, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

end Energy

end HubbardCoexistence.Phys.BallTrial
