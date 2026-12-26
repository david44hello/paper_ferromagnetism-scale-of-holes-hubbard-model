-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib

/-! # The radial profile of the first Dirichlet mode

The entire function `g(s) = ∑ (-s)^m / (m! ∏_{k < m} 2 (ν + 2 k))` satisfies
`4 s g'' + 2 ν g' + g = 0`, so in dimension `ν` the function `g(|x|^2)` solves `Δ u = -u`.
For `ν = 2` it is `J_0(√s)`, for `ν = 3` it is `sin √s / √s`. -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.GroundMode

open scoped BigOperators ContDiff

/-- Coefficients of the profile. -/
def coef (ν : ℝ) (m : ℕ) : ℝ :=
  (-1) ^ m / (m.factorial * ∏ k ∈ Finset.range m, (2 * (ν + 2 * k)))

/-- The radial profile in the variable `s = |x|^2`. -/
def rad (ν s : ℝ) : ℝ := ∑' m : ℕ, coef ν m * s ^ m

lemma coef_zero (ν : ℝ) : coef ν 0 = 1 := by simp [coef]

lemma prod_pos {ν : ℝ} (hν : 1 ≤ ν) (m : ℕ) : 0 < ∏ k ∈ Finset.range m, (2 * (ν + 2 * k)) :=
  Finset.prod_pos fun k _ => by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith

/-- Recurrence from differentiation. -/
lemma coef_shift {ν : ℝ} (hν : 1 ≤ ν) (m : ℕ) :
    coef ν (m + 1) * (m + 1) = -(1 / (2 * ν)) * coef (ν + 2) m := by
  have h1 : ∏ k ∈ Finset.range (m + 1), (2 * (ν + 2 * (k : ℝ))) =
      (∏ k ∈ Finset.range m, (2 * (ν + 2 + 2 * (k : ℝ)))) * (2 * ν) := by
    rw [Finset.prod_range_succ']
    congr 1
    · exact Finset.prod_congr rfl fun k _ => by push_cast; ring
    · simp
  have h2 := (prod_pos (ν := ν + 2) (by linarith) m).ne'
  have h3 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have h4 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h5 : ν ≠ 0 := by linarith
  rw [coef, coef, h1, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

/-- Recurrence between consecutive coefficients. -/
lemma coef_succ {ν : ℝ} (hν : 1 ≤ ν) (m : ℕ) :
    coef ν (m + 1) * ((m + 1) * (2 * (ν + 2 * m))) = -coef ν m := by
  have h2 := (prod_pos hν m).ne'
  have h3 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have h4 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h5 : ν + 2 * (m : ℝ) ≠ 0 := by positivity
  rw [coef, coef, Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

lemma abs_coef_le {ν : ℝ} (hν : 1 ≤ ν) (m : ℕ) : |coef ν m| ≤ 1 / m.factorial := by
  have h1 : (1 : ℝ) ≤ ∏ k ∈ Finset.range m, (2 * (ν + 2 * k)) := by
    induction m with
    | zero => simp
    | succ k ih =>
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [Finset.prod_range_succ]
      exact one_le_mul_of_one_le_of_one_le ih (by linarith)
  have h3 : (0 : ℝ) < m.factorial := Nat.cast_pos.2 (Nat.factorial_pos m)
  rw [coef, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le h3 (le_mul_of_one_le_right h3.le h1)

lemma term_bound {ν : ℝ} (hν : 1 ≤ ν) (m : ℕ) {s T : ℝ} (hs : |s| ≤ T) :
    ‖coef ν m * s ^ m‖ ≤ T ^ m / m.factorial := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, div_eq_mul_one_div, mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg s) hs m) (abs_coef_le hν m) (abs_nonneg _)
    (pow_nonneg ((abs_nonneg s).trans hs) m)

lemma summable_term {ν : ℝ} (hν : 1 ≤ ν) (s : ℝ) : Summable fun m : ℕ => coef ν m * s ^ m :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial |s|) fun m => term_bound hν m le_rfl

lemma rad_zero (ν : ℝ) : rad ν 0 = 1 := by
  rw [rad, tsum_eq_single 0 fun m hm => by rw [zero_pow hm, mul_zero], coef_zero]
  simp

/-- The terms of the derivative. -/
private def dterm (ν : ℝ) (m : ℕ) (s : ℝ) : ℝ := coef ν m * (m * s ^ (m - 1))

private lemma dterm_succ {ν : ℝ} (hν : 1 ≤ ν) (m : ℕ) (s : ℝ) :
    dterm ν (m + 1) s = -(1 / (2 * ν)) * (coef (ν + 2) m * s ^ m) := by
  have h := coef_shift hν m
  rw [dterm, Nat.add_sub_cancel, ← mul_assoc, ← mul_assoc, ← h]
  push_cast
  ring

/-- Differentiation shifts the dimension by two. -/
theorem hasDerivAt_rad {ν : ℝ} (hν : 1 ≤ ν) (s : ℝ) :
    HasDerivAt (rad ν) (-(1 / (2 * ν)) * rad (ν + 2) s) s := by
  set T : ℝ := |s| + 1 with hT
  have hT0 : 0 < T := by positivity
  set u : ℕ → ℝ := fun m => Nat.casesOn m 0 fun k => (1 / (2 * ν)) * (T ^ k / k.factorial) with hu'
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_pow_div_factorial T).mul_left _
  have hν2 : 1 ≤ ν + 2 := by linarith
  have hb : ∀ (m : ℕ) (y : ℝ), y ∈ Set.Ioo (-T) T → ‖dterm ν m y‖ ≤ u m := by
    intro m y hy
    cases m with
    | zero => simp [dterm, hu']
    | succ k =>
      have h1 : 0 ≤ 1 / (2 * ν) := by positivity
      rw [dterm_succ hν, norm_mul, norm_neg, Real.norm_of_nonneg h1]
      exact mul_le_mul_of_nonneg_left (term_bound hν2 k (abs_lt.2 hy).le) h1
  have hsm : s ∈ Set.Ioo (-T) T := abs_lt.1 (by rw [hT]; linarith)
  have hd := hasDerivAt_tsum_of_isPreconnected (g := fun m y => coef ν m * y ^ m)
    (g' := dterm ν) (y₀ := 0) hu isOpen_Ioo (convex_Ioo (-T) T).isPreconnected
    (fun m y _ => (hasDerivAt_pow m y).const_mul (coef ν m)) hb ⟨by linarith, hT0⟩
    (summable_term hν 0) hsm
  have hv : ∑' m, dterm ν m s = -(1 / (2 * ν)) * rad (ν + 2) s := by
    rw [(Summable.of_norm_bounded hu fun m => hb m s hsm).tsum_eq_zero_add]
    simp_rw [dterm_succ hν]
    rw [tsum_mul_left, rad]
    simp [dterm]
  rw [hv] at hd
  exact hd

/-- The first derivative. -/
def rad1 (ν s : ℝ) : ℝ := -(1 / (2 * ν)) * rad (ν + 2) s

/-- The second derivative. -/
def rad2 (ν s : ℝ) : ℝ := -(1 / (2 * ν)) * (-(1 / (2 * (ν + 2))) * rad (ν + 2 + 2) s)

lemma rad_deriv {ν : ℝ} (hν : 1 ≤ ν) (s : ℝ) : HasDerivAt (rad ν) (rad1 ν s) s :=
  hasDerivAt_rad hν s

lemma rad1_deriv {ν : ℝ} (hν : 1 ≤ ν) (s : ℝ) : HasDerivAt (rad1 ν) (rad2 ν s) s :=
  (hasDerivAt_rad (ν := ν + 2) (by linarith) s).const_mul _

lemma rad_contDiff_nat (n : ℕ) : ∀ {ν : ℝ}, 1 ≤ ν → ContDiff ℝ n (rad ν) := by
  induction n with
  | zero =>
    intro ν hν
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s => (hasDerivAt_rad hν s).continuousAt)
  | succ n ih =>
    intro ν hν
    push_cast
    refine contDiff_succ_iff_deriv.2 ⟨fun s => (hasDerivAt_rad hν s).differentiableAt, by simp, ?_⟩
    rw [show deriv (rad ν) = fun s => -(1 / (2 * ν)) * rad (ν + 2) s from
      funext fun s => (hasDerivAt_rad hν s).deriv]
    exact contDiff_const.mul (ih (by linarith))

theorem rad_contDiff {ν : ℝ} (hν : 1 ≤ ν) : ContDiff ℝ ∞ (rad ν) :=
  contDiff_infty.2 fun n => rad_contDiff_nat n hν

theorem rad1_contDiff {ν : ℝ} (hν : 1 ≤ ν) : ContDiff ℝ ∞ (rad1 ν) :=
  contDiff_const.mul (rad_contDiff (by linarith))

/-- The radial eigenvalue equation in the variable `s = |x|^2`. -/
theorem rad_ode {ν : ℝ} (hν : 1 ≤ ν) (s : ℝ) :
    4 * s * rad2 ν s + 2 * ν * rad1 ν s + rad ν s = 0 := by
  have h2 : 1 ≤ ν + 2 := by linarith
  have h4 : 1 ≤ ν + 2 + 2 := by linarith
  have hν0 : ν ≠ 0 := by linarith
  have hν2 : ν + 2 ≠ 0 := by linarith
  have e : ∀ {μ : ℝ}, 1 ≤ μ → rad μ s = 1 + ∑' m : ℕ, coef μ (m + 1) * s ^ (m + 1) := by
    intro μ hμ
    rw [rad, (summable_term hμ s).tsum_eq_zero_add, coef_zero]
    simp
  have hs : ∀ {μ : ℝ}, 1 ≤ μ → Summable fun m : ℕ => coef μ (m + 1) * s ^ (m + 1) := fun hμ =>
    (summable_nat_add_iff 1).2 (summable_term hμ s)
  have key : ∀ m : ℕ, coef ν (m + 1) * s ^ (m + 1) =
      coef (ν + 2) (m + 1) * s ^ (m + 1) - s / (ν * (ν + 2)) * (coef (ν + 2 + 2) m * s ^ m) := by
    intro m
    have a1 := coef_shift hν m
    have a2 := coef_shift h2 m
    have a3 := coef_succ h2 m
    have b1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have b2 : ν + 2 + 2 * (m : ℝ) ≠ 0 := by positivity
    have c1 : coef ν (m + 1) = coef (ν + 2) (m + 1) * ((ν + 2 + 2 * m) / ν) := by
      refine mul_right_cancel₀ b1 ?_
      rw [a1]
      have : coef (ν + 2) m = -(coef (ν + 2) (m + 1) * ((m + 1) * (2 * (ν + 2 + 2 * m)))) := by
        rw [a3, neg_neg]
      rw [this]
      field_simp
    have c2 : coef (ν + 2 + 2) m = -(2 * (ν + 2)) * (coef (ν + 2) (m + 1) * (m + 1)) := by
      rw [a2]; field_simp
    rw [c1, c2, pow_succ]
    field_simp
    ring
  have h : rad ν s = rad (ν + 2) s - s / (ν * (ν + 2)) * rad (ν + 2 + 2) s := by
    rw [e hν, e h2, tsum_congr key, (hs h2).tsum_sub ((summable_term h4 s).mul_left _), tsum_mul_left,
      rad]
    ring
  rw [rad2, rad1, h]
  field_simp
  ring

end HubbardCoexistence.Phys.GroundMode
