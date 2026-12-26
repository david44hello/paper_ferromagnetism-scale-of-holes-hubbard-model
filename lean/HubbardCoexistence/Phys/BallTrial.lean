-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Boxes
public import HubbardCoexistence.Phys.Bridge
public import HubbardCoexistence.Phys.BallTrial.Trial
public import HubbardCoexistence.Phys.BallTrial.Region
public import HubbardCoexistence.Phys.BallTrial.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Polarized trial states with one and two vacancies (Section 6.3)

The torus is split into the image of the region `S` and its complement. The region carries a polarized state
with the vacancies (`BallTrial.Trial`), whose energy is the lattice Dirichlet energy (`BallTrial.Energy`). The
complement carries no vacancy and loses at most the exchange constant of `S` and the bonds cut by the boundary
(`BallTrial.Region`). -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators

namespace BallTrial

section Transport

variable {d L n : ℕ} [NeZero L] {c : Fin d → ℤ} {S : Finset (Fin d → ℤ)}

/-- A function on the lattice read on the image of the region in the torus. -/
def onRegion (hL : n + 2 ≤ L) (hS : S ⊆ latBox c fun _ => n) (f : (Fin d → ℤ) → ℝ)
    (a : {a : Site d L // InRegion L S a}) : ℝ := f ((regionEquiv hL hS).symm a).1

theorem sum_onRegion (hL : n + 2 ≤ L) (hS : S ⊆ latBox c fun _ => n) (f : (Fin d → ℤ) → ℝ) :
    ∑ a, onRegion hL hS f a = ∑ x ∈ S, f x := by
  rw [← (regionEquiv hL hS).sum_comp, ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun x _ => by rw [onRegion, Equiv.symm_apply_apply]

/-- The hopping energy of a normalized amplitude in the image of the region. -/
theorem hop_onRegion (hL : n + 2 ≤ L) (hS : S ⊆ latBox c fun _ => n) {v : (Fin d → ℤ) →₀ ℝ}
    (hv : v.support ⊆ S) (h1 : ∑ x ∈ S, v x ^ 2 = 1) :
    (∑ a, ∑ b, if (subGraph (torusGraph d L) (InRegion L S)).Adj a b then
      onRegion hL hS v a * onRegion hL hS v b else 0) = 2 * d - latEnergy v := by
  rw [latEnergy_eq hv, h1, mul_one, sub_sub_cancel, ← (regionEquiv hL hS).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← (regionEquiv hL hS).sum_comp]
  refine Finset.sum_congr rfl fun y _ => if_congr (regionEquiv_adj hL hS x y) ?_ rfl
  rw [onRegion, onRegion, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- A state with `m` vacancies in the region, continued by an undoped exterior. -/
theorem eTJ_torus_le (hL : n + 2 ≤ L) (hS : S ⊆ latBox c fun _ => n) {J : ℝ} (hJ : 0 ≤ J) {m : ℕ}
    (hm : m ≤ Fintype.card {a : Site d L // InRegion L S a}) :
    eTJ (torusGraph d L) J m ≤ eTJ (subGraph (torusGraph d L) (InRegion L S)) J m +
      eTJ (torusGraph d L) J 0 + J * (exMax (regionGraph S) + 2 * latBoundary S) := by
  have h1 := tj_split_upper (torusGraph d L) (InRegion L S) J hJ m 0 hm (Nat.zero_le _)
  have h2 := eTJ_compl_le (torusGraph d L) (InRegion L S) hJ
  have h3 : (cutSize (torusGraph d L) (InRegion L S) : ℝ) ≤ 2 * latBoundary S := by
    exact_mod_cast cutSize_region_le (L := L) S
  have h4 := mul_le_mul_of_nonneg_left h3 hJ
  rw [Nat.add_zero] at h1
  rw [exMax_region hL hS] at h2
  linarith

end Transport

end BallTrial

open BallTrial in
/-- One vacancy with amplitude `v₁`, or two vacancies in the antisymmetric product of `v₁` and `v₂`, in a
polarized region `S` of the torus, with an undoped exterior. -/
theorem polarized_trial (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (J : ℝ) (n : ℕ) (c : Fin d → ℤ) (S : Finset (Fin d → ℤ))
      (v₁ v₂ : (Fin d → ℤ) →₀ ℝ),
      4 ≤ L → Even L → 0 ≤ J → n + 2 ≤ L → S ⊆ latBox c (fun _ => n) →
      v₁.support ⊆ S → v₂.support ⊆ S → (∑ x ∈ S, v₁ x ^ 2) = 1 → (∑ x ∈ S, v₂ x ^ 2) = 1 →
      (∑ x ∈ S, v₁ x * v₂ x) = 0 →
      eTJ (torusGraph d L) J 1 - eTJ (torusGraph d L) J 0 + 2 * d ≤
          latEnergy v₁ + J * (exMax (regionGraph S) + C * latBoundary S) ∧
      eTJ (torusGraph d L) J 2 - eTJ (torusGraph d L) J 0 + 4 * d ≤
          latEnergy v₁ + latEnergy v₂ + J * (exMax (regionGraph S) + C * latBoundary S) := by
  refine ⟨2, two_pos, fun L _ J n c S v₁ v₂ _ _ hJ hL hS hv₁ hv₂ h₁ h₂ h₁₂ => ?_⟩
  have n₁ : ∑ a, onRegion hL hS v₁ a ^ 2 = 1 :=
    (sum_onRegion hL hS fun x => v₁ x ^ 2).trans h₁
  have n₂ : ∑ a, onRegion hL hS v₂ a ^ 2 = 1 :=
    (sum_onRegion hL hS fun x => v₂ x ^ 2).trans h₂
  have n₁₂ : ∑ a, onRegion hL hS v₁ a * onRegion hL hS v₂ a = 0 :=
    (sum_onRegion hL hS fun x => v₁ x * v₂ x).trans h₁₂
  have e₁ := hop_onRegion hL hS hv₁ h₁
  have e₂ := hop_onRegion hL hS hv₂ h₂
  constructor
  · obtain ⟨hc, hq⟩ := eTJ_one_le (subGraph (torusGraph d L) (InRegion L S)) J _ n₁
    have := eTJ_torus_le hL hS hJ hc
    rw [e₁] at hq
    linarith
  · obtain ⟨hc, hq⟩ := eTJ_two_le (subGraph (torusGraph d L) (InRegion L S)) J n₁ n₂ n₁₂
    have := eTJ_torus_le hL hS hJ hc
    rw [e₁, e₂] at hq
    linarith

end HubbardCoexistence.Phys
