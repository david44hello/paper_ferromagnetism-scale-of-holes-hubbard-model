-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Conjugation by the exponential of a skew-adjoint element

Taylor expansion of `t ↦ exp (tS) X exp (-tS)` with remainders controlled by nested commutators, and
the Schrieffer--Wolff form that follows from it.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Rot

open NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [CStarRing A] [StarModule ℝ A]

/-- The commutator. -/
def cm {R : Type*} [Ring R] (X Y : R) : R := X * Y - Y * X

/-- The conjugated element `exp (tS) X exp (-tS)`. -/
def cexp (S X : A) (t : ℝ) : A := exp (t • S) * X * exp (t • (-S))

omit [CompleteSpace A] [StarRing A] [CStarRing A] [StarModule ℝ A] in
lemma cexp_zero (S X : A) : cexp S X 0 = X := by simp [cexp]

omit [StarRing A] [CStarRing A] [StarModule ℝ A] in
lemma hasDerivAt_cexp (S X : A) (t : ℝ) : HasDerivAt (cexp S X) (cexp S (cm S X) t) t := by
  have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) S t).mul_const X
  have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-S) t
  have h := h1.mul h2
  refine h.congr_deriv ?_
  simp only [cexp, cm]
  noncomm_ring

lemma norm_cexp_le {S : A} (hS : star S = -S) (X : A) (t : ℝ) : ‖cexp S X t‖ ≤ ‖X‖ := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have key : ∀ T : A, star T = -T → exp T ∈ unitary A := fun T hT =>
    exp_mem_unitary_of_mem_skewAdjoint (by rw [skewAdjoint.mem_iff, hT])
  have h1 := key (t • S) (by rw [star_smul, hS, smul_neg, star_trivial])
  have h2 := key (t • (-S)) (by rw [star_smul, star_neg, hS, star_trivial]; simp)
  have e1 := CStarRing.norm_mul_coe_unitary (exp (t • S) * X) ⟨_, h2⟩
  have e2 := CStarRing.norm_coe_unitary_mul ⟨_, h1⟩ X
  simp only at e1 e2
  rw [cexp, e1, e2]

/-- Remainder of order one. -/
lemma cexp_taylor_one {S : A} (hS : star S = -S) (X : A) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖cexp S X t - X‖ ≤ ‖cm S X‖ := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun u => cexp S X (u * t))
    (f' := fun u => t • cexp S (cm S X) (u * t)) (C := ‖cm S X‖) ?_ ?_
  · simpa [cexp_zero] using h
  · intro u _
    have h1 : HasDerivAt (fun u : ℝ => u * t) t u := by simpa using (hasDerivAt_id u).mul_const t
    exact ((hasDerivAt_cexp S X (u * t)).scomp u h1).hasDerivWithinAt
  · intro u _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖cexp S (cm S X) (u * t)‖ ≤ 1 * ‖cm S X‖ :=
          mul_le_mul ht.2 (norm_cexp_le hS _ _) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

/-- Remainder of order two. -/
lemma cexp_taylor_two {S : A} (hS : star S = -S) (X : A) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖cexp S X t - X - t • cm S X‖ ≤ ‖cm S (cm S X)‖ := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun u => cexp S X (u * t) - (u * t) • cm S X)
    (f' := fun u => t • cexp S (cm S X) (u * t) - t • cm S X) (C := ‖cm S (cm S X)‖) ?_ ?_
  · have e : cexp S X t - X - t • cm S X = cexp S X (1 * t) - (1 * t) • cm S X -
        (cexp S X (0 * t) - (0 * t) • cm S X) := by
      simp only [one_mul, zero_mul, zero_smul, cexp_zero, sub_zero]; abel
    rw [e]; exact h
  · intro u _
    have h1 : HasDerivAt (fun u : ℝ => u * t) t u := by simpa using (hasDerivAt_id u).mul_const t
    exact (((hasDerivAt_cexp S X (u * t)).scomp u h1).sub (h1.smul_const _)).hasDerivWithinAt
  · intro u hu
    have hut : u * t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hu.1 ht.1, (mul_le_mul hu.2.le ht.2 ht.1 zero_le_one).trans_eq (one_mul 1)⟩
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖cexp S (cm S X) (u * t) - cm S X‖ ≤ 1 * ‖cm S (cm S X)‖ :=
          mul_le_mul ht.2 (cexp_taylor_one hS _ hut) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

/-- Remainder of order three, at `t = 1`. -/
lemma cexp_taylor_three {S : A} (hS : star S = -S) (X : A) :
    ‖cexp S X 1 - X - cm S X - (1 / 2 : ℝ) • cm S (cm S X)‖ ≤ ‖cm S (cm S (cm S X))‖ := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun u => cexp S X u - u • cm S X - (u ^ 2 / 2) • cm S (cm S X))
    (f' := fun u => cexp S (cm S X) u - (1 : ℝ) • cm S X - u • cm S (cm S X))
    (C := ‖cm S (cm S (cm S X))‖) ?_ ?_
  · have e : cexp S X 1 - X - cm S X - (1 / 2 : ℝ) • cm S (cm S X) =
        cexp S X 1 - (1 : ℝ) • cm S X - ((1 : ℝ) ^ 2 / 2) • cm S (cm S X) -
          (cexp S X 0 - (0 : ℝ) • cm S X - ((0 : ℝ) ^ 2 / 2) • cm S (cm S X)) := by
      simp only [cexp_zero, one_smul, one_pow, zero_smul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div]
      abel
    rw [e]; exact h
  · intro u _
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) u u := by
      have := ((hasDerivAt_id u).pow 2).div_const 2
      refine this.congr_deriv ?_
      simp
    exact (((hasDerivAt_cexp S X u).sub ((hasDerivAt_id u).smul_const _)).sub
      (h1.smul_const _)).hasDerivWithinAt
  · intro u hu
    rw [one_smul]
    exact cexp_taylor_two hS _ ⟨hu.1, hu.2.le⟩

/-- The rotated Hamiltonian. If `S` is skew and `[S, H] = -(P + M)`, then
`exp S (H + (Z + P + M)) exp (-S)` equals `H + Z + [S, Z] + ½ [S, P + M]` up to second-order
nested commutators. -/
theorem cexp_rotated {S H Z P M : A} (hS : star S = -S) (hSH : cm S H = -(P + M)) :
    ‖cexp S (H + (Z + P + M)) 1 - (H + Z + cm S Z + (1 / 2 : ℝ) • cm S (P + M))‖ ≤
      ‖cm S (cm S (P + M))‖ + ‖cm S (cm S (Z + P + M))‖ := by
  have h1 := cexp_taylor_three hS H
  have h2 := cexp_taylor_two hS (Z + P + M) (t := 1) ⟨zero_le_one, le_rfl⟩
  have e0 : cexp S (H + (Z + P + M)) 1 = cexp S H 1 + cexp S (Z + P + M) 1 := by
    simp only [cexp]; noncomm_ring
  have e1 : ∀ X : A, cm S (-X) = -cm S X := fun X => by simp only [cm]; noncomm_ring
  have e2 : cm S (Z + P + M) = cm S Z + cm S (P + M) := by simp only [cm]; noncomm_ring
  have e3 : cexp S (H + (Z + P + M)) 1 - (H + Z + cm S Z + (1 / 2 : ℝ) • cm S (P + M)) =
      (cexp S H 1 - H - cm S H - (1 / 2 : ℝ) • cm S (cm S H)) +
        (cexp S (Z + P + M) 1 - (Z + P + M) - (1 : ℝ) • cm S (Z + P + M)) := by
    have e4 : cm S (P + M) = (1 / 2 : ℝ) • cm S (P + M) + (1 / 2 : ℝ) • cm S (P + M) := by
      rw [← add_smul]; norm_num
    rw [e0, hSH, e1, one_smul, e2, smul_neg]
    nth_rewrite 3 [e4]
    abel
  rw [e3]
  refine (norm_add_le _ _).trans (add_le_add ?_ h2)
  rw [hSH, e1, e1, norm_neg] at h1
  rw [hSH, e1]
  exact h1

end HubbardCoexistence.Phys.Rot
