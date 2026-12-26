-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Limit.Coord

/-! # Integrals over the torus in the coordinates `x = 2π t / √μ` -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardTexture (TorMom)

open MeasureTheory
open scoped ENNReal

variable {μ : ℝ} {g : Mom 2 → ℝ}

theorem aesm_map_tx (hμ : 0 < μ) (hg : AEStronglyMeasurable g (momMeasure 2)) :
    AEStronglyMeasurable g (Measure.map (tx μ) (volume : Measure (TorMom 2))) := by
  rw [map_tx hμ]
  exact (hg.mono_measure Measure.restrict_le_self).smul_measure _

theorem integrable_tx (hμ : 0 < μ) (hg : Integrable g (momMeasure 2)) :
    Integrable (fun t : TorMom 2 => g (tx μ t)) := by
  refine Integrable.comp_measurable ?_ (measurable_tx μ)
  rw [map_tx hμ]
  exact (hg.mono_measure Measure.restrict_le_self).smul_measure ENNReal.ofReal_ne_top

theorem integral_tx_eq (hμ : 0 < μ) (hg : AEStronglyMeasurable g (momMeasure 2)) :
    ∫ t : TorMom 2, g (tx μ t) = μ * ∫ x in boxS μ, g x ∂momMeasure 2 := by
  rw [← integral_map (measurable_tx μ).aemeasurable (aesm_map_tx hμ hg), map_tx hμ, integral_smul_measure,
    ENNReal.toReal_ofReal hμ.le, smul_eq_mul]

/-- The integral of a function that vanishes outside of the box. -/
theorem integral_tx (hμ : 0 < μ) (hg : AEStronglyMeasurable g (momMeasure 2)) (h0 : ∀ x, x ∉ boxS μ → g x = 0) :
    ∫ t : TorMom 2, g (tx μ t) = μ * ∫ x, g x ∂momMeasure 2 := by
  rw [integral_tx_eq hμ hg, setIntegral_eq_integral_of_forall_compl_eq_zero h0]

/-- An upper bound for the integral of a nonnegative function. -/
theorem integral_tx_le (hμ : 0 < μ) (hg : Integrable g (momMeasure 2)) (h0 : ∀ x, 0 ≤ g x) :
    ∫ t : TorMom 2, g (tx μ t) ≤ μ * ∫ x, g x ∂momMeasure 2 := by
  rw [integral_tx_eq hμ hg.aestronglyMeasurable]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hg (Filter.Eventually.of_forall h0)) hμ.le

/-- Translations do not change integrals over the torus. -/
theorem integral_tx_add (k : TorMom 2) (G : TorMom 2 → ℝ) : ∫ t, G (t + k) = ∫ t, G t :=
  integral_add_right_eq_self G k

theorem integrable_tx_add {G : TorMom 2 → ℝ} (hG : Integrable G) (k : TorMom 2) : Integrable fun t => G (t + k) :=
  hG.comp_add_right k

/-- Points on the sphere `|x| = 1` have measure zero. -/
theorem ae_norm_tx_ne_one (hμ : 0 < μ) : ∀ᵐ t : TorMom 2, ‖tx μ t‖ ≠ 1 := by
  have h1 : (momMeasure 2) (Metric.sphere (0 : Mom 2) 1) = 0 := by
    rw [momMeasure, Measure.smul_apply, Measure.addHaar_sphere, smul_zero]
  have h2 : (Measure.map (tx μ) (volume : Measure (TorMom 2))) (Metric.sphere (0 : Mom 2) 1) = 0 := by
    rw [map_tx hμ, Measure.smul_apply]
    have : (momMeasure 2).restrict (boxS μ) (Metric.sphere (0 : Mom 2) 1) = 0 :=
      nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans h1.le)
    rw [this, smul_zero]
  rw [Measure.map_apply (measurable_tx μ) Metric.isClosed_sphere.measurableSet] at h2
  rw [ae_iff]
  convert h2 using 2
  ext t
  simp

theorem mem_boxS_of_norm_lt {x : Mom 2} (h : ‖x‖ < Real.pi / Real.sqrt μ) : x ∈ boxS μ := by
  intro a
  have h1 : |x a| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x a
  have h2 := abs_lt.1 (h1.trans_lt h)
  exact ⟨h2.1, h2.2.le⟩

instance isNegInvariant_torMom2 : (volume : Measure (TorMom 2)).IsNegInvariant := by
  have h : (volume : Measure UnitAddCircle).IsNegInvariant := inferInstance
  exact inferInstanceAs (Measure.pi fun _ : Fin 2 => (volume : Measure UnitAddCircle)).IsNegInvariant

instance isFiniteMeasureOnCompacts_momMeasure2 : IsFiniteMeasureOnCompacts (momMeasure 2) := by
  unfold momMeasure
  exact ⟨fun K hK => by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top⟩

end HubbardPlane
