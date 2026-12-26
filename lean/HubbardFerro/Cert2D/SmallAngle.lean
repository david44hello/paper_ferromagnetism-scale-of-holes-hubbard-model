-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.EndsTools

/-! # Small `|K|` in two dimensions: the integral over the angle -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ENNReal Real

private theorem periodic_log_sin : Function.Periodic (fun x : ℝ => Real.log (Real.sin x)) π := fun x => by
  simp only [Real.sin_add_pi, Real.log_neg_eq_log]

theorem integral_log_cos_full : ∫ x in (-π)..π, Real.log (Real.cos x) = -(2 * π * Real.log 2) := by
  have h1 : ∀ x : ℝ, Real.log (Real.cos x) = (fun y => Real.log (Real.sin y)) (x + π / 2) := fun x => by
    simp only [Real.sin_add_pi_div_two]
  simp only [h1]
  rw [intervalIntegral.integral_comp_add_right (fun y => Real.log (Real.sin y)),
    ← integral_add_adjacent_intervals (b := -π + π / 2 + π) (by exact intervalIntegrable_log_sin)
      (by exact intervalIntegrable_log_sin)]
  have h2 := periodic_log_sin.intervalIntegral_add_eq (-π + π / 2) 0
  have h3 := periodic_log_sin.intervalIntegral_add_eq (-π + π / 2 + π) 0
  have e : -π + π / 2 + π + π = π + π / 2 := by ring
  rw [e] at h3
  rw [h2, h3, zero_add]
  rw [integral_log_sin_zero_pi]; ring

theorem integral_cos_sq_full : ∫ x in (-π)..π, Real.cos x ^ 2 = π := by
  rw [integral_cos_sq]; simp

theorem integral_cos_four_full : ∫ x in (-π)..π, Real.cos x ^ 4 = 3 * π / 4 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, integral_cos_pow, integral_cos_sq_full]; simp; ring

/-- The integral over the angle of the bound for the integral over the radius. -/
theorem lint_angle {z₀ zL z₄ z₂ : ℝ} (hL : 0 ≤ zL) (h0 : 0 ≤ z₀ - |z₄| - |z₂|) :
    ∫⁻ x in Ioo (-π) π, ENNReal.ofReal
        (z₀ + zL * (-Real.log (Real.cos x)) + z₄ * Real.cos x ^ 4 + z₂ * Real.cos x ^ 2)
      = ENNReal.ofReal (π * (2 * z₀ + 2 * Real.log 2 * zL + 3 / 4 * z₄ + z₂)) := by
  have hpi := Real.pi_pos
  have hle : -π ≤ π := by linarith
  have i0 : IntervalIntegrable (fun _ : ℝ => z₀) volume (-π) π := intervalIntegrable_const
  have i1 : IntervalIntegrable (fun x : ℝ => zL * (-Real.log (Real.cos x))) volume (-π) π :=
    (IntervalIntegrable.neg (by exact intervalIntegrable_log_cos)).const_mul zL
  have i2 : IntervalIntegrable (fun x : ℝ => z₄ * Real.cos x ^ 4) volume (-π) π :=
    (by fun_prop : Continuous fun x : ℝ => z₄ * Real.cos x ^ 4).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun x : ℝ => z₂ * Real.cos x ^ 2) volume (-π) π :=
    (by fun_prop : Continuous fun x : ℝ => z₂ * Real.cos x ^ 2).intervalIntegrable _ _
  have hi := ((i0.add i1).add i2).add i3
  have hint : ∫ x in (-π)..π, (z₀ + zL * (-Real.log (Real.cos x)) + z₄ * Real.cos x ^ 4 + z₂ * Real.cos x ^ 2)
      = π * (2 * z₀ + 2 * Real.log 2 * zL + 3 / 4 * z₄ + z₂) := by
    rw [intervalIntegral.integral_add ((i0.add i1).add i2) i3, intervalIntegral.integral_add (i0.add i1) i2,
      intervalIntegral.integral_add i0 i1, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, integral_log_cos_full, integral_cos_sq_full,
      integral_cos_four_full, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← hint, intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hi).mono_set Ioo_subset_Ioc_self
  · refine Filter.Eventually.of_forall fun x => ?_
    have h1 : 0 ≤ zL * (-Real.log (Real.cos x)) := by
      refine mul_nonneg hL ?_
      rw [← Real.log_abs]
      exact neg_nonneg.2 (Real.log_nonpos (abs_nonneg _) (Real.abs_cos_le_one x))
    have hc : Real.cos x ^ 2 ≤ 1 := Real.cos_sq_le_one x
    have hc0 : 0 ≤ Real.cos x ^ 2 := sq_nonneg _
    have hc4 : Real.cos x ^ 4 ≤ 1 := by
      calc Real.cos x ^ 4 = (Real.cos x ^ 2) ^ 2 := by ring
        _ ≤ 1 := pow_le_one₀ hc0 hc
    have hc40 : 0 ≤ Real.cos x ^ 4 := by positivity
    have h2 : -|z₄| ≤ z₄ * Real.cos x ^ 4 := by
      refine neg_le_of_abs_le ?_
      rw [abs_mul, abs_of_nonneg hc40]
      exact mul_le_of_le_one_right (abs_nonneg _) hc4
    have h3 : -|z₂| ≤ z₂ * Real.cos x ^ 2 := by
      refine neg_le_of_abs_le ?_
      rw [abs_mul, abs_of_nonneg hc0]
      exact mul_le_of_le_one_right (abs_nonneg _) hc
    show 0 ≤ z₀ + zL * (-Real.log (Real.cos x)) + z₄ * Real.cos x ^ 4 + z₂ * Real.cos x ^ 2
    linarith

theorem ae_cos_ne_zero : ∀ᵐ x : ℝ, Real.cos x ≠ 0 := by
  have h : {x : ℝ | Real.cos x = 0} ⊆ range fun n : ℤ => (2 * n + 1) * π / 2 := by
    intro x hx
    obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.1 hx
    exact ⟨n, hn.symm⟩
  exact ((countable_range _).mono h).ae_notMem volume

end HubbardFerro.Cert2D
