-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.FreeDomain
import HubbardCoexistence.Phys.BindingGap.Numbers
import Mathlib

/-! # The strict binding inequality between continuum constants (Section 6.3) -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open MeasureTheory

/-- The volume of a ball scales like the `d`-th power of its radius. -/
private lemma ball_volume (d : ℕ) {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball (0 : Space d) r)).toReal =
      r ^ d * (volume (Metric.ball (0 : Space d) 1)).toReal := by
  rw [Measure.addHaar_ball_of_pos volume _ hr, ENNReal.toReal_mul, finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal (by positivity)]

/-- If the second eigenvalue of the unit ball is small enough, one ball of twice the optimal volume
beats two optimal balls. -/
private lemma gap_of_eig (d : ℕ) (hd : 1 ≤ d) (a : ℝ) (ha : 0 < a) (s : ℝ) (hs : 0 < s)
    (hsd : s ^ d = 2)
    (h : dirichletEig 2 (Metric.ball (0 : Space d) 1) <
      (2 * s ^ 2 - 1) * dirichletEig 1 (Metric.ball (0 : Space d) 1)) :
    ∃ r : ℝ, 0 < r ∧
      dirichletEig 1 (Metric.ball (0 : Space d) r) + dirichletEig 2 (Metric.ball (0 : Space d) r) +
        a * (volume (Metric.ball (0 : Space d) r)).toReal < 2 * ballConst d a := by
  obtain ⟨-, r₀, hr₀, hmin⟩ := ballConst_attained d hd a ha
  have hr : 0 < s * r₀ := mul_pos hs hr₀
  refine ⟨s * r₀, hr, ?_⟩
  rw [← hmin, ball_scaling d hd 1 le_rfl _ hr, ball_scaling d hd 2 one_le_two _ hr,
    ball_scaling d hd 1 le_rfl _ hr₀, ball_volume d hr, ball_volume d hr₀, mul_pow s r₀ d, hsd]
  set l1 := dirichletEig 1 (Metric.ball (0 : Space d) 1)
  set l2 := dirichletEig 2 (Metric.ball (0 : Space d) 1)
  have h1 : l1 / (s * r₀) ^ 2 + l2 / (s * r₀) ^ 2 < 2 * (l1 / r₀ ^ 2) := by
    rw [← add_div, div_lt_iff₀ (by positivity)]
    have h2 : 2 * (l1 / r₀ ^ 2) * (s * r₀) ^ 2 = 2 * s ^ 2 * l1 := by
      field_simp
    rw [h2]
    linarith
  linarith

/-- Two orbitals in one ball cost strictly less than two separate balls, in dimensions two and three. -/
theorem binding_gap (d : ℕ) (hd : d = 2 ∨ d = 3) (a : ℝ) (ha : 0 < a) :
    ∃ r : ℝ, 0 < r ∧
      dirichletEig 1 (Metric.ball (0 : Space d) r) + dirichletEig 2 (Metric.ball (0 : Space d) r) +
        a * (volume (Metric.ball (0 : Space d) r)).toReal < 2 * ballConst d a := by
  rcases hd with rfl | rfl
  · have hs : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
    refine gap_of_eig 2 one_le_two a ha √2 (by positivity) hs ?_
    have h1 := BindingGap.le_eig_one_dim_two (ball_eig_pos 2 one_le_two 1 le_rfl)
    have h2 := BindingGap.eig_two_le_dim_two
    rw [hs]
    linarith
  · set s : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ) with hsdef
    have hs0 : 0 < s := by positivity
    have hs : s ^ 3 = 2 := by
      rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      norm_num
    have hs2 : 1587 / 1000 ≤ s ^ 2 := by
      by_contra hlt
      push Not at hlt
      have h3 : (s ^ 2) ^ 3 < (1587 / 1000) ^ 3 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
      have h4 : (s ^ 2) ^ 3 = 4 := by
        rw [← pow_mul, mul_comm, pow_mul, hs]; norm_num
      rw [h4] at h3
      norm_num at h3
    refine gap_of_eig 3 (by norm_num) a ha s hs0 hs ?_
    have h1 := BindingGap.le_eig_one_dim_three (ball_eig_pos 3 (by norm_num) 1 le_rfl)
    have h2 := BindingGap.eig_two_le_dim_three
    nlinarith

end HubbardCoexistence.Phys
