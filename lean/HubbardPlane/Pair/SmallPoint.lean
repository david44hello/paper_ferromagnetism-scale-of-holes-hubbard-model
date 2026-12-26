-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Pair.EndsTools

/-! # Small `|K|` in two dimensions: lower bounds for the integrand

We use polar coordinates around the midpoint of `p` and `p + K`. With `κ = |K| |cos φ|` the smaller one of the two squared
radii is `A = r² + |K|²/4 - κ r` and the larger one is `B = r² + |K|²/4 + κ r`. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open Set

theorem hh_of_lt {A : ℝ} (h : A < 1) : hh A = 0 := by unfold hh; rw [ite_eq_right (not_le.2 h)]

theorem hh_of_le {A : ℝ} (h : 1 ≤ A) : hh A = 1 - 1 / A ^ 2 := by unfold hh; rw [ite_eq_left h]

/-- Both points inside. -/
theorem q4_in {A B k : ℝ} (hA : A < 1) (hB : B < 1) :
    q4 theta0 A B k = -(0.267 * k) - (0.1335 * k) ^ 2 / (2 - A - B) := by
  have h : 0 < 2 - A - B := by linarith
  unfold q4 nF dF fF gF iF
  rw [hh_of_lt hA, hh_of_lt hB, max_eq_right (by linarith), max_eq_right (by linarith), abs_of_neg (by linarith),
    abs_of_neg (by linarith)]
  have e : 2 * ((-(A - 1) + -(B - 1)) / 2 - theta0 / 2 * (A * 0 ^ 2) - theta0 / 2 * (B * 0 ^ 2)
    + theta0 / 2 * (0 * 0 * ((A + B - k) / 2))) = 2 - A - B := by ring
  rw [e]
  norm_num [theta0]
  field_simp
  ring

/-- One point inside. -/
theorem q4_mixed {A B k : ℝ} (hA : A < 1) (hB : 1 ≤ B) :
    q4 theta0 A B k = (1 - A) - ((1 - A) + 0.1335 * k - gF theta0 B / 2) ^ 2 / (2 * ((B - A) / 2 - gF theta0 B)) := by
  have hg : gF theta0 A = 0 := by unfold gF; rw [hh_of_lt hA]; ring
  have hi : iF theta0 A B k = 0 := by unfold iF; rw [hh_of_lt hA]; ring
  have hF : fF A B = 1 - A := by
    unfold fF; rw [max_eq_right (by linarith), max_eq_left (by linarith), add_zero]
  have hD : dF theta0 A B k = (B - A) / 2 - gF theta0 B := by
    unfold dF; rw [hg, hi, abs_of_neg (by linarith), abs_of_nonneg (by linarith)]; ring
  have hN : nF theta0 A B k = (1 - A) + 0.1335 * k - gF theta0 B / 2 := by
    have h1 : theta0 / 4 = 0.1335 := by norm_num [theta0]
    unfold nF; rw [hF, hg, hi, h1]; ring
  unfold q4
  rw [hF, hD, hN]

/-- `|Φ₀(p')|² ≤ 2 θ (|p'|² - 1)²`. -/
theorem gF_le_sq {B : ℝ} (hB : 1 ≤ B) : gF theta0 B ≤ 1.068 * (B - 1) ^ 2 := by
  have hB0 : 0 < B := by linarith
  unfold gF
  rw [hh_of_le hB]
  have e : B * (1 - 1 / B ^ 2) ^ 2 = (B - 1) ^ 2 * ((B + 1) ^ 2 / B ^ 3) := by field_simp; ring
  have h : (B + 1) ^ 2 / B ^ 3 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hB) (sq_nonneg B), mul_nonneg (sub_nonneg.2 hB) hB0.le]
  rw [e]
  have := mul_le_mul_of_nonneg_left h (sq_nonneg (B - 1))
  norm_num [theta0]
  linarith

end HubbardPlane
