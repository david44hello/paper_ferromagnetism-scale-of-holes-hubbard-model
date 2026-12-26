-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Kinetic
import Mathlib

/-! # The projected hopping as a sum of squares: auxiliary lemmas -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Exclusion

open scoped BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [DecidableEq V] in
lemma mem_holes {η : TJConf V} {x : V} : x ∈ holes η ↔ η x = none := by simp [holes]

lemma holeSign_mul_self (s : SignRule V) (x y : V) (η : TJConf V) :
    holeSign s x y η * holeSign s x y η = 1 := by
  unfold holeSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun z _ => ?_
  linear_combination (s.sgn z y * s.sgn z y) * s.sq_one z x + s.sq_one z y

omit [Fintype V] in
lemma swapAt_swapAt (x y : V) (η : TJConf V) : swapAt x y (swapAt x y η) = η := by
  funext v; simp [swapAt]

/-- Exchanging the contents of two sites, as an equivalence. -/
def swapEquiv (x y : V) : TJConf V ≃ TJConf V where
  toFun := swapAt x y
  invFun := swapAt x y
  left_inv := swapAt_swapAt x y
  right_inv := swapAt_swapAt x y

omit [Fintype V] in
lemma swapAt_left (x y : V) (η : TJConf V) : swapAt x y η x = η y := by simp [swapAt]

omit [Fintype V] in
lemma swapAt_right (x y : V) (η : TJConf V) : swapAt x y η y = η x := by simp [swapAt]

/-- One summand of `ordCost`. -/
def ordTerm (s : SignRule V) (x y : V) (ψ : TJConf V → H) (η : TJConf V) : ℝ :=
  if η x = none then
      (if η y = none then ‖ψ η‖ ^ 2
       else (1 / 2) * ‖ψ (swapAt x y η) - holeSign s x y η • ψ η‖ ^ 2)
    else 0

lemma ordCost_eq (s : SignRule V) (x y : V) (ψ : TJConf V → H) :
    ordCost s x y ψ = ∑ η, ordTerm s x y ψ η := rfl

lemma ordTerm_nonneg (s : SignRule V) (x y : V) (ψ : TJConf V → H) (η : TJConf V) :
    0 ≤ ordTerm s x y ψ η := by
  unfold ordTerm; split_ifs <;> positivity

/-- Weight of a vacancy at `x` next to an electron at `y`. -/
def edgeWt (ψ : TJConf V → H) (x y : V) : ℝ :=
  ∑ η, if η x = none ∧ η y ≠ none then ‖ψ η‖ ^ 2 else 0

/-- Matrix element of one vacancy move. -/
def edgeHop (s : SignRule V) (ψ : TJConf V → H) (x y : V) : ℝ :=
  ∑ η, if η x = none ∧ η y ≠ none then holeSign s x y η * ⟪ψ (swapAt x y η), ψ η⟫_ℝ else 0

/-- Weight of a vacancy at `x`. -/
def siteWt (ψ : TJConf V → H) (x : V) : ℝ := ∑ η, if η x = none then ‖ψ η‖ ^ 2 else 0

omit [InnerProductSpace ℝ H] in
lemma edgeWt_swap (ψ : TJConf V → H) (x y : V) :
    ∑ η, (if η x = none ∧ η y ≠ none then ‖ψ (swapAt x y η)‖ ^ 2 else 0) = edgeWt ψ y x := by
  unfold edgeWt
  rw [← (swapEquiv x y).sum_comp]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [swapEquiv, Equiv.coe_fn_mk, swapAt_left, swapAt_right, swapAt_swapAt]

lemma ordCost_expand (s : SignRule V) (x y : V) (ψ : TJConf V → H) :
    ordCost s x y ψ = siteWt ψ x + (1 / 2) * edgeWt ψ y x - (1 / 2) * edgeWt ψ x y -
      edgeHop s ψ x y := by
  rw [← edgeWt_swap, ordCost_eq]
  unfold siteWt edgeWt edgeHop
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun η _ => ?_
  unfold ordTerm
  by_cases h1 : η x = none
  · by_cases h2 : η y = none
    · simp [h1, h2]
    · have h3 := holeSign_mul_self s x y η
      simp only [h1, h2, ite_true, ite_false, ne_eq, not_false_eq_true, and_self]
      rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
        sq (holeSign s x y η), h3]
      ring
  · simp [h1]

lemma qf_tjHopMat (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : TJConf V → H) :
    qf (tjHopMat s G) ψ = -∑ x, ∑ y, if G.Adj x y then edgeHop s ψ x y else 0 := by
  unfold qf tjHopMat
  simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  congr 1
  calc _ = ∑ η : TJConf V, ∑ η' : TJConf V, ∑ x : V, ∑ y : V,
        (if G.Adj x y ∧ η x = none ∧ η y ≠ none ∧ η' = swapAt x y η then holeSign s x y η else 0) *
          ⟪ψ η', ψ η⟫_ℝ := Finset.sum_comm
    _ = ∑ η : TJConf V, ∑ x : V, ∑ y : V, ∑ η' : TJConf V,
        (if G.Adj x y ∧ η x = none ∧ η y ≠ none ∧ η' = swapAt x y η then holeSign s x y η else 0) *
          ⟪ψ η', ψ η⟫_ℝ := by
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ η : TJConf V, ∑ x : V, ∑ y : V, (if G.Adj x y then
          (if η x = none ∧ η y ≠ none then holeSign s x y η * ⟪ψ (swapAt x y η), ψ η⟫_ℝ else 0)
          else 0) := by
        refine Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single (swapAt x y η)]
        · by_cases h1 : G.Adj x y <;> by_cases h2 : η x = none <;> by_cases h3 : η y = none <;>
            simp [h1, h2, h3]
        · intro η' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h1 : G.Adj x y <;> simp [h1, edgeHop]

omit [InnerProductSpace ℝ H] in
lemma degree_sum (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : TJConf V → H) :
    ∑ η, (∑ x ∈ holes η, ((Finset.univ.filter fun y => G.Adj x y).card : ℝ)) * ‖ψ η‖ ^ 2 =
      ∑ x, ∑ y, if G.Adj x y then siteWt ψ x else 0 := by
  have h1 : ∀ x, (∑ y, if G.Adj x y then siteWt ψ x else 0) =
      ((Finset.univ.filter fun y => G.Adj x y).card : ℝ) * siteWt ψ x := fun x => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun x _ => h1 x]
  simp only [siteWt, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [holes, Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h2 : η x = none <;> simp [h2]

omit [InnerProductSpace ℝ H] in
lemma edgeWt_symm_sum (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : TJConf V → H) :
    (∑ x, ∑ y, if G.Adj x y then edgeWt ψ y x else 0) =
      ∑ x, ∑ y, if G.Adj x y then edgeWt ψ x y else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [G.adj_comm y x]

end HubbardCoexistence.Phys.Exclusion
