-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib

/-! # Sine weights on a finite cycle and the reading of a phase -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Measurement

open scoped BigOperators

variable {N : ℕ} [NeZero N]

/-- The angle `2 π t / N ∈ [0, 2π)`. -/
def angle (t : ZMod N) : ℝ := 2 * Real.pi * t.val / N

lemma stdAddChar_eq_exp (t : ZMod N) : ZMod.stdAddChar t = Complex.exp (angle t * Complex.I) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 1
  unfold angle
  push_cast
  ring

lemma stdAddChar_re (t : ZMod N) : (ZMod.stdAddChar t).re = Real.cos (angle t) := by
  rw [stdAddChar_eq_exp, Complex.exp_ofReal_mul_I_re]

/-- Sine weights, normalized in square. -/
def sineWt (t : ZMod N) : ℝ := Real.sqrt (2 / N) * Real.sin (Real.pi * t.val / N)

lemma sum_stdAddChar (hN : 2 ≤ N) : ∑ t : ZMod N, (ZMod.stdAddChar t : ℂ) = 0 := by
  have h := AddChar.sum_mulShift (1 : ZMod N) (ZMod.isPrimitive_stdAddChar N)
  have : Fact (1 < N) := ⟨hN⟩
  simpa using h

lemma sum_cos_angle (hN : 2 ≤ N) (h : ℝ) : ∑ t : ZMod N, Real.cos (angle t + h) = 0 := by
  have h1 : ∀ t : ZMod N, Real.cos (angle t + h) =
      ((ZMod.stdAddChar t : ℂ) * Complex.exp (h * Complex.I)).re := by
    intro t
    rw [stdAddChar_eq_exp, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      Complex.exp_ofReal_mul_I_re]
  simp_rw [h1]
  rw [← Complex.re_sum, ← Finset.sum_mul, sum_stdAddChar hN]
  simp

lemma sum_sineWt_sq (hN : 2 ≤ N) : ∑ t : ZMod N, sineWt t ^ 2 = 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : ∀ t : ZMod N, sineWt t ^ 2 = (1 / N) * (1 - Real.cos (angle t + 0)) := by
    intro t
    unfold sineWt
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sin_sq_eq_half_sub,
      show 2 * (Real.pi * t.val / N) = angle t + 0 by unfold angle; ring]
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_cos_angle hN]
  simp [ZMod.card, hN0.ne']

/-- The last weight has no successor in the cycle. -/
lemma sineWt_add_one (hN : 2 ≤ N) (t : ZMod N) :
    sineWt (t + 1) = Real.sqrt (2 / N) * Real.sin (Real.pi * t.val / N + Real.pi / N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have : Fact (1 < N) := ⟨hN⟩
  unfold sineWt
  congr 1
  by_cases h : t.val + 1 < N
  · rw [ZMod.val_add_of_lt (by rwa [ZMod.val_one]), ZMod.val_one]
    congr 1; push_cast; ring
  · have h1 : t.val + 1 = N := by have := ZMod.val_lt t; omega
    have h2 : t + 1 = 0 := by
      rw [← ZMod.natCast_zmod_val t]
      have : ((t.val + 1 : ℕ) : ZMod N) = 0 := by rw [h1]; simp
      simpa using this
    have h3 : (t.val : ℝ) = N - 1 := by
      have : ((t.val + 1 : ℕ) : ℝ) = N := by rw [h1]
      push_cast at this; linarith
    rw [h2, h3, show Real.pi * (N - 1 : ℝ) / N + Real.pi / N = Real.pi by field_simp; ring]
    simp

lemma sineWt_add_one_eq_zero {t : ZMod N} (h : ¬t.val + 1 < N) : sineWt (t + 1) = 0 := by
  have h1 : t.val + 1 = N := by have := ZMod.val_lt t; omega
  have h2 : t + 1 = 0 := by
    rw [← ZMod.natCast_zmod_val t]
    have : ((t.val + 1 : ℕ) : ZMod N) = 0 := by rw [h1]; simp
    simpa using this
  simp [h2, sineWt]

lemma sum_sineWt_shift (hN : 2 ≤ N) :
    ∑ t : ZMod N, sineWt t * sineWt (t + 1) = Real.cos (Real.pi / N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : ∀ t : ZMod N, sineWt t * sineWt (t + 1) =
      (1 / N) * (Real.cos (Real.pi / N) - Real.cos (angle t + Real.pi / N)) := by
    intro t
    rw [sineWt_add_one hN]
    unfold sineWt
    have h2 : Real.sqrt (2 / N) * Real.sqrt (2 / N) = 2 / N := Real.mul_self_sqrt (by positivity)
    have h3 : Real.sin (Real.pi * t.val / N) * Real.sin (Real.pi * t.val / N + Real.pi / N) =
        (Real.cos (Real.pi / N) - Real.cos (angle t + Real.pi / N)) / 2 := by
      have h4 : angle t + Real.pi / N = Real.pi * t.val / N + (Real.pi * t.val / N + Real.pi / N) := by
        unfold angle; ring
      have h5 : Real.pi / N = (Real.pi * t.val / N + Real.pi / N) - Real.pi * t.val / N := by ring
      rw [h4, Real.cos_add]
      conv_rhs => rw [h5, Real.cos_sub]
      ring_nf
    calc _ = (Real.sqrt (2 / N) * Real.sqrt (2 / N)) *
          (Real.sin (Real.pi * t.val / N) * Real.sin (Real.pi * t.val / N + Real.pi / N)) := by ring
      _ = _ := by rw [h2, h3]; ring
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_cos_angle hN]
  simp [ZMod.card, hN0.ne']

/-- The angle, with the upper half of the circle read as zero. -/
def readAngle (t : ZMod N) : ℝ := if angle t ≤ Real.pi then angle t else 0

omit [NeZero N] in
lemma angle_nonneg (t : ZMod N) : 0 ≤ angle t := by unfold angle; positivity

lemma angle_lt (t : ZMod N) : angle t < 2 * Real.pi := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h : (t.val : ℝ) < N := by exact_mod_cast ZMod.val_lt t
  unfold angle
  rw [div_lt_iff₀ hN0]
  exact mul_lt_mul_of_pos_left h (by positivity)

omit [NeZero N] in
lemma readAngle_nonneg (t : ZMod N) : 0 ≤ readAngle t := by
  unfold readAngle; split_ifs
  · exact angle_nonneg t
  · exact le_rfl

lemma sq_le_one_sub_cos {x : ℝ} (hx : |x| ≤ Real.pi) : 2 / Real.pi ^ 2 * x ^ 2 ≤ 1 - Real.cos x := by
  have := Real.cos_le_one_sub_mul_cos_sq hx
  linarith

/-- The squared reading error is controlled by the cosine of the phase error. -/
lemma readAngle_err {t : ZMod N} {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    2 / Real.pi ^ 2 * (readAngle t - μ) ^ 2 ≤ 1 - Real.cos (angle t - μ) := by
  have hpi := Real.pi_gt_three
  have ha := angle_nonneg t
  have hb := angle_lt t
  unfold readAngle
  split_ifs with h
  · exact sq_le_one_sub_cos (by rw [abs_le]; constructor <;> linarith)
  · push Not at h
    have hc : (0 : ℝ) ≤ 2 / Real.pi ^ 2 := by positivity
    by_cases h2 : angle t - μ ≤ Real.pi
    · refine le_trans ?_ (sq_le_one_sub_cos (x := angle t - μ) (by rw [abs_le]; constructor <;> linarith))
      refine mul_le_mul_of_nonneg_left ?_ hc
      nlinarith
    · push Not at h2
      have h3 : Real.cos (angle t - μ) = Real.cos (2 * Real.pi - (angle t - μ)) :=
        (Real.cos_two_pi_sub _).symm
      rw [h3]
      refine le_trans ?_ (sq_le_one_sub_cos (x := 2 * Real.pi - (angle t - μ))
        (by rw [abs_le]; constructor <;> linarith))
      refine mul_le_mul_of_nonneg_left ?_ hc
      nlinarith

end HubbardCoexistence.Phys.Measurement
