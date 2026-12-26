-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Limit.Rho
public import HubbardPlane.Limit.Defs

/-! # The square integral of `ρ`

`∫ (1 - |p|²)_+ dp = L_{1,2} = 1 / (8π)` and `∫ |ρ|² dp = 1 / (4π)`. The Cauchy-Schwarz bound for the pairs with large `K` needs
`θ² / (16 (1 - θ)) ∫ |ρ|² dp ≤ L_{1,2} / 4`. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open MeasureTheory

/-- Radial integrals in the plane. -/
theorem radial_integral (f : ℝ → ℝ) :
    ∫ p : Mom 2, f ‖p‖ ∂momMeasure 2 = 1 / (2 * Real.pi) * ∫ r in Set.Ioi (0 : ℝ), r * f r := by
  have hd : Module.finrank ℝ (Mom 2) = 2 := finrank_euclideanSpace_fin
  have hball : (volume : Measure (Mom 2)).real (Metric.ball 0 1) = Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
    simpa using Real.pi_pos.le
  have hr : ∫ p : Mom 2, f ‖p‖ = 2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r * f r := by
    have h := integral_fun_norm_addHaar (volume : Measure (Mom 2)) f
    simp only [hd, hball, nsmul_eq_mul, smul_eq_mul] at h
    rw [h]
    norm_num
    ring
  rw [momMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, hr]
  have := Real.pi_pos.ne'
  field_simp

theorem radial_integrable (f : ℝ → ℝ) (hf : IntegrableOn (fun r => r * f r) (Set.Ioi (0 : ℝ))) :
    Integrable (fun p : Mom 2 => f ‖p‖) (momMeasure 2) := by
  have hv : Integrable (fun p : Mom 2 => f ‖p‖) (volume : Measure (Mom 2)) := by
    apply (integrable_fun_norm_addHaar (volume : Measure (Mom 2))).2
    simpa [Mom, smul_eq_mul] using hf
  unfold momMeasure
  exact hv.smul_measure ENNReal.ofReal_ne_top

/-- An integral over `(0, ∞)` of a function with different formulas on `(0, 1]` and `(1, ∞)`. -/
private theorem split_Ioi {f g h : ℝ → ℝ} {A B : ℝ} (hg : IntegrableOn g (Set.Ioc (0 : ℝ) 1)) (hh : IntegrableOn h (Set.Ioi (1 : ℝ)))
    (h1 : ∀ r ∈ Set.Ioc (0 : ℝ) 1, f r = g r) (h2 : ∀ r ∈ Set.Ioi (1 : ℝ), f r = h r)
    (a1 : ∫ r in Set.Ioc (0 : ℝ) 1, g r = A) (a2 : ∫ r in Set.Ioi (1 : ℝ), h r = B) :
    IntegrableOn f (Set.Ioi (0 : ℝ)) ∧ ∫ r in Set.Ioi (0 : ℝ), f r = A + B := by
  have f1 : IntegrableOn f (Set.Ioc (0 : ℝ) 1) := hg.congr_fun (fun r hr => (h1 r hr).symm) measurableSet_Ioc
  have f2 : IntegrableOn f (Set.Ioi (1 : ℝ)) := hh.congr_fun (fun r hr => (h2 r hr).symm) measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine ⟨f1.union f2, ?_⟩
  rw [setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi f1 f2, setIntegral_congr_fun measurableSet_Ioc h1,
    setIntegral_congr_fun measurableSet_Ioi h2, a1, a2]

private theorem integrableOn_Ioc_of_continuous {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (Set.Ioc (0 : ℝ) 1) :=
  hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

/-- `∫ r (1 - r²)_+ dr = 1 / 4`. -/
private theorem radial_negPart :
    IntegrableOn (fun r : ℝ => r * max 0 (1 - r ^ 2)) (Set.Ioi (0 : ℝ)) ∧
      ∫ r in Set.Ioi (0 : ℝ), r * max 0 (1 - r ^ 2) = 1 / 4 := by
  have h := split_Ioi (f := fun r : ℝ => r * max 0 (1 - r ^ 2)) (g := fun r : ℝ => r - r ^ 3) (h := fun _ => 0) (A := 1 / 4) (B := 0)
    (integrableOn_Ioc_of_continuous (by fun_prop)) integrableOn_zero (fun r hr => ?_) (fun r hr => ?_) ?_ (by simp)
  · rwa [add_zero] at h
  · have h1 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    rw [max_eq_right h1]; ring
  · have h0 : (1 : ℝ) < r := hr
    have h1 : 1 - r ^ 2 ≤ 0 := by nlinarith
    rw [max_eq_left h1, mul_zero]
  · have e : ∫ r in (0 : ℝ)..1, (r - r ^ 3) = (∫ r in (0 : ℝ)..1, r) - ∫ r in (0 : ℝ)..1, r ^ 3 :=
      intervalIntegral.integral_sub (continuous_id.intervalIntegrable 0 1) ((continuous_id.pow 3).intervalIntegrable 0 1)
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), e]
    norm_num [integral_pow]

open Classical in
/-- `|ρ|²` as a function of the radius. -/
def rhoRad (r : ℝ) : ℝ := if 1 ≤ r then 1 / r ^ 6 else r ^ 2

theorem norm_rho_sq (p : Mom 2) : ‖rho p‖ ^ 2 = rhoRad ‖p‖ := by
  by_cases h : 1 ≤ ‖p‖
  · rw [norm_rho_out h, rhoRad, ite_eq_left h, div_pow, one_pow, ← pow_mul]
  · rw [rho_in h, rhoRad, ite_eq_right h]

/-- `∫ r |ρ|² dr = 1 / 4 + 1 / 4`. -/
private theorem radial_rho :
    IntegrableOn (fun r : ℝ => r * rhoRad r) (Set.Ioi (0 : ℝ)) ∧ ∫ r in Set.Ioi (0 : ℝ), r * rhoRad r = 1 / 2 := by
  have h := split_Ioi (f := fun r : ℝ => r * rhoRad r) (g := fun r : ℝ => r ^ 3) (h := fun r => r ^ (-5 : ℝ)) (A := 1 / 4)
    (B := 1 / 4) (integrableOn_Ioc_of_continuous (by fun_prop))
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) one_pos) (fun r hr => ?_) (fun r hr => ?_) ?_ ?_
  · refine ⟨h.1, h.2.trans (by norm_num)⟩
  · rcases hr.2.lt_or_eq with h1 | h1
    · rw [rhoRad, ite_eq_right (not_le.2 h1)]; ring
    · rw [rhoRad, h1, ite_eq_left le_rfl]; norm_num
  · have h0 : (1 : ℝ) < r := hr
    have h1 : 0 < r := by linarith
    rw [rhoRad, ite_eq_left h0.le, show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1.le, Real.rpow_natCast]
    field_simp
  · rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    norm_num [integral_pow]
  · rw [integral_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) one_pos]
    norm_num

theorem integrable_rho_sq : Integrable (fun p => ‖rho p‖ ^ 2) (momMeasure 2) := by
  simp only [norm_rho_sq]
  exact radial_integrable rhoRad radial_rho.1

/-- `∫ |ρ|² dp = 1 / (4π)`. -/
theorem integral_rho_sq : ∫ p, ‖rho p‖ ^ 2 ∂momMeasure 2 = 1 / (4 * Real.pi) := by
  simp only [norm_rho_sq]
  rw [radial_integral rhoRad, radial_rho.2]
  have := Real.pi_pos.ne'
  field_simp
  norm_num

theorem integrable_negPart : Integrable (fun p : Mom 2 => max 0 (1 - ‖p‖ ^ 2)) (momMeasure 2) :=
  radial_integrable (fun r : ℝ => max 0 (1 - r ^ 2)) radial_negPart.1

/-- `∫ (1 - |p|²)_+ dp = L_{1,2}`. -/
theorem integral_negPart : ∫ p : Mom 2, max 0 (1 - ‖p‖ ^ 2) ∂momMeasure 2 = L12 := by
  rw [radial_integral (fun r : ℝ => max 0 (1 - r ^ 2)), radial_negPart.2, L12]
  have := Real.pi_pos.ne'
  field_simp
  norm_num

/-- `θ² / (16 (1 - θ)) ∫ |ρ|² dp ≤ L_{1,2} / 4`. -/
theorem integral_rho_sq_le : theta0 ^ 2 / (16 * (1 - theta0)) * ∫ p, ‖rho p‖ ^ 2 ∂momMeasure 2 ≤ L12 / 4 := by
  have hπ := Real.pi_pos
  have h1 : theta0 ^ 2 / (16 * (1 - theta0)) ≤ 1 / 8 := by norm_num [theta0]
  have h2 : (0 : ℝ) ≤ 1 / (4 * Real.pi) := by positivity
  rw [integral_rho_sq, L12]
  exact (mul_le_mul_of_nonneg_right h1 h2).trans (le_of_eq (by field_simp))

end HubbardPlane
