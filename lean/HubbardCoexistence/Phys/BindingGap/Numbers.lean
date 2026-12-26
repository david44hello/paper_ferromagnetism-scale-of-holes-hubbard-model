-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.BindingGap.Cutoff
import Mathlib

/-! # Rational bounds for the first two eigenvalues of the unit ball in dimensions two and three -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.BindingGap

open scoped BigOperators ContDiff
open MeasureTheory

/-! ### Upper bounds for the second eigenvalue: the profile `(1 - s)(1 - 3 s / 5)` -/

lemma integral_poly (m : ℕ) (c0 c1 c2 c3 c4 c5 : ℝ) :
    ∫ y in (0 : ℝ)..1, (c0 * y ^ m + c1 * y ^ (m + 2) + c2 * y ^ (m + 4) + c3 * y ^ (m + 6) +
      c4 * y ^ (m + 8) + c5 * y ^ (m + 10)) =
      c0 / (m + 1) + c1 / (m + 3) + c2 / (m + 5) + c3 / (m + 7) + c4 / (m + 9) + c5 / (m + 11) := by
  have h : ∀ (c : ℝ) (k : ℕ), IntervalIntegrable (fun y : ℝ => c * y ^ k) volume 0 1 :=
    fun c k => Continuous.intervalIntegrable (by fun_prop) _ _
  have e : ∀ (c : ℝ) (k : ℕ), ∫ y in (0 : ℝ)..1, c * y ^ k = c / (k + 1) := fun c k => by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp
    ring
  rw [intervalIntegral.integral_add ((((h _ _).add (h _ _)).add (h _ _)).add (h _ _) |>.add (h _ _))
      (h _ _),
    intervalIntegral.integral_add (((h _ _).add (h _ _)).add (h _ _) |>.add (h _ _)) (h _ _),
    intervalIntegral.integral_add ((h _ _).add (h _ _) |>.add (h _ _)) (h _ _),
    intervalIntegral.integral_add ((h _ _).add (h _ _)) (h _ _),
    intervalIntegral.integral_add (h _ _) (h _ _)]
  simp only [e]
  push_cast
  ring

/-- The second factor of the profile. -/
def prof (s : ℝ) : ℝ := 1 - 3 / 5 * s

lemma prof_hasDerivAt (s : ℝ) : HasDerivAt prof (-(3 / 5)) s := by
  have h := ((hasDerivAt_id s).const_mul (3 / 5 : ℝ)).const_sub 1
  exact h.congr_deriv (by ring)

lemma prof_contDiff : ContDiff ℝ ∞ prof := by unfold prof; fun_prop

lemma eig_two_le_of_integrals {d : ℕ} [NeZero d] {ν : ℝ}
    (hA : 0 < ∫ y in (0 : ℝ)..1, y ^ (d - 1) * (ν * ((1 - y ^ 2) * prof (y ^ 2)) ^ 2 -
      4 * y ^ 2 * ((1 - y ^ 2) * (-(3 / 5)) - prof (y ^ 2)) ^ 2))
    (hB : 0 < ∫ y in (0 : ℝ)..1, y ^ (d - 1) * (ν * y ^ 2 * ((1 - y ^ 2) * prof (y ^ 2)) ^ 2 -
      d * ((1 - y ^ 2) * prof (y ^ 2)) ^ 2 -
      4 * y ^ 2 * ((1 - y ^ 2) * prof (y ^ 2)) * ((1 - y ^ 2) * (-(3 / 5)) - prof (y ^ 2)) -
        4 * (y ^ 2) ^ 2 * ((1 - y ^ 2) * (-(3 / 5)) - prof (y ^ 2)) ^ 2)) :
    dirichletEig 2 (Metric.ball (0 : Space d) 1) ≤ ν :=
  eig_two_le_profile (p1 := fun _ => -(3 / 5)) prof_contDiff continuous_const prof_hasDerivAt
    (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num [prof]) hA hB

theorem eig_two_le_dim_two : dirichletEig 2 (Metric.ball (0 : Space 2) 1) ≤ 15 := by
  refine eig_two_le_of_integrals ?_ ?_
  · rw [intervalIntegral.integral_congr (g := fun y : ℝ => 15 * y ^ 1 + (-1456 / 25) * y ^ (1 + 2) +
      1794 / 25 * y ^ (1 + 4) + (-864 / 25) * y ^ (1 + 6) + 27 / 5 * y ^ (1 + 8) +
      0 * y ^ (1 + 10)) (fun y _ => by simp only [prof]; ring), integral_poly]
    norm_num
  · rw [intervalIntegral.integral_congr (g := fun y : ℝ => (-2) * y ^ 1 + 139 / 5 * y ^ (1 + 2) +
      (-404 / 5) * y ^ (1 + 4) + 2178 / 25 * y ^ (1 + 6) + (-954 / 25) * y ^ (1 + 8) +
      27 / 5 * y ^ (1 + 10)) (fun y _ => by simp only [prof]; push_cast; ring), integral_poly]
    norm_num

theorem eig_two_le_dim_three : dirichletEig 2 (Metric.ball (0 : Space 3) 1) ≤ 102 / 5 := by
  refine eig_two_le_of_integrals ?_ ?_
  · rw [intervalIntegral.integral_congr (g := fun y : ℝ => 102 / 5 * y ^ 2 +
      (-1888 / 25) * y ^ (2 + 2) + 11508 / 125 * y ^ (2 + 4) + (-5616 / 125) * y ^ (2 + 6) +
      918 / 125 * y ^ (2 + 8) + 0 * y ^ (2 + 10)) (fun y _ => by simp only [prof]; ring),
      integral_poly]
    norm_num
  · rw [intervalIntegral.integral_congr (g := fun y : ℝ => (-3) * y ^ 2 + 182 / 5 * y ^ (2 + 2) +
      (-2546 / 25) * y ^ (2 + 4) + 13668 / 125 * y ^ (2 + 6) + (-6111 / 125) * y ^ (2 + 8) +
      918 / 125 * y ^ (2 + 10)) (fun y _ => by simp only [prof]; push_cast; ring), integral_poly]
    norm_num

/-! ### Lower bounds for the first eigenvalue: truncated Bessel series -/

/-- A cubic supersolution in the variable `|x|^2`. -/
lemma le_eig_one_of_cubic {d : ℕ} (hpos1 : 0 < dirichletEig 1 (Metric.ball (0 : Space d) 1))
    {μ c1 c2 c3 : ℝ} (hpos : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < 1 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3)
    (hsup : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 4 * s * (2 * c2 + 6 * c3 * s) +
      2 * d * (c1 + 2 * c2 * s + 3 * c3 * s ^ 2) + μ * (1 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3) ≤ 0) :
    μ ≤ dirichletEig 1 (Metric.ball (0 : Space d) 1) := by
  refine le_eig_one hpos1 fun u hu => supersolution_bound
    (g := fun s => 1 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3)
    (g1 := fun s => c1 + 2 * c2 * s + 3 * c3 * s ^ 2) (g2 := fun s => 2 * c2 + 6 * c3 * s)
    (by fun_prop) (by fun_prop) (fun s => ?_) (fun s => ?_) hpos hsup hu
  · have h := ((((hasDerivAt_id s).const_mul c1).const_add 1).add
      ((hasDerivAt_pow 2 s).const_mul c2)).add ((hasDerivAt_pow 3 s).const_mul c3)
    refine h.congr_deriv ?_
    norm_num
    ring
  · have h := (((hasDerivAt_id s).const_mul (2 * c2)).const_add c1).add
      ((hasDerivAt_pow 2 s).const_mul (3 * c3))
    refine h.congr_deriv ?_
    norm_num
    ring

theorem le_eig_one_dim_two (hpos1 : 0 < dirichletEig 1 (Metric.ball (0 : Space 2) 1)) :
    11 / 2 ≤ dirichletEig 1 (Metric.ball (0 : Space 2) 1) := by
  refine le_eig_one_of_cubic hpos1 (c1 := -(11 / 8)) (c2 := 121 / 256) (c3 := -(1331 / 18432))
    (fun s h0 h1 => ?_) (fun s h0 h1 => ?_)
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1),
      sq_nonneg (1 - s)]
  · have : 0 ≤ s ^ 3 := by positivity
    push_cast
    nlinarith

theorem le_eig_one_dim_three (hpos1 : 0 < dirichletEig 1 (Metric.ball (0 : Space 3) 1)) :
    47 / 5 ≤ dirichletEig 1 (Metric.ball (0 : Space 3) 1) := by
  refine le_eig_one_of_cubic hpos1 (c1 := -((47 / 5) / 6)) (c2 := (47 / 5) ^ 2 / 120)
    (c3 := -((47 / 5) ^ 3 / 5040)) (fun s h0 h1 => ?_) (fun s h0 h1 => ?_)
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1),
      sq_nonneg (1 - s)]
  · have : 0 ≤ s ^ 3 := by positivity
    push_cast
    nlinarith

end HubbardCoexistence.Phys.BindingGap
