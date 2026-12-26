-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.Integrand

/-! # Tools for small and for large `|K|` in two dimensions

The fundamental theorem of calculus for lower integrals, polar coordinates with the direction of `K` as axis, and the
passage from a bound for `∫ (U - 4 β₀)` with a simple majorant `U` to a lower bound for `H(K)`. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

/-- The fundamental theorem of calculus for a nonnegative derivative, as a lower integral. -/
theorem lint_ftc {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) (h0 : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) = ENNReal.ofReal (F b - F a) := by
  have hi : IntegrableOn f (Ioc a b) := intervalIntegral.integrableOn_deriv_of_nonneg hc hd h0
  have hi' : IntervalIntegrable f volume a b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hi
  have h1 : ∫ x in a..b, f x = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi'
  rw [← h1, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  refine (ofReal_integral_eq_lintegral_ofReal (hi.mono_set Ioo_subset_Ioc_self) ?_).symm
  exact (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall h0)

/-- The same on a half line. -/
theorem lint_ftc_Ioi {F f : ℝ → ℝ} {a l : ℝ} (hd : ∀ x ∈ Ici a, HasDerivAt F (f x) x) (h0 : ∀ x ∈ Ioi a, 0 ≤ f x)
    (hl : Tendsto F atTop (𝓝 l)) : ∫⁻ x in Ioi a, ENNReal.ofReal (f x) = ENNReal.ofReal (l - F a) := by
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd h0 hl
  rw [← integral_Ioi_of_hasDerivAt_of_nonneg' hd h0 hl]
  exact (ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall h0))).symm

/-- A measurable function below an integrable `U`, with a bound for the integral of the difference. -/
theorem integrable_of_lint {α : Type*} [MeasurableSpace α] {ν : Measure α} {f U : α → ℝ} (hf : Measurable f)
    (hU : Integrable U ν) (hfU : ∀ x, f x ≤ U x) {I₀ : ℝ} (h0 : 0 ≤ ∫ x, U x ∂ν - I₀)
    (h : ∫⁻ x, ENNReal.ofReal (U x - f x) ∂ν ≤ ENNReal.ofReal (∫ x, U x ∂ν - I₀)) :
    Integrable f ν ∧ I₀ ≤ ∫ x, f x ∂ν := by
  have hn : 0 ≤ᵐ[ν] fun x => U x - f x := Filter.Eventually.of_forall fun x => sub_nonneg.2 (hfU x)
  have hm : AEStronglyMeasurable (fun x => U x - f x) ν := hU.aestronglyMeasurable.sub hf.aestronglyMeasurable
  have hW : Integrable (fun x => U x - f x) ν :=
    (lintegral_ofReal_ne_top_iff_integrable hm hn).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  have hfi : Integrable f ν := by
    have := hU.sub hW
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp
  refine ⟨hfi, ?_⟩
  have h1 : ∫ x, (U x - f x) ∂ν ≤ ∫ x, U x ∂ν - I₀ := by
    rw [integral_eq_lintegral_of_nonneg_ae hn hm]
    exact ENNReal.toReal_le_of_le_ofReal h0 h
  rw [integral_sub hU hfi] at h1
  linarith

/-! ### Polar coordinates -/

private theorem measurePreserving_coord :
    MeasurePreserving (fun q : Mom 2 => (q 0, q 1)) volume (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private theorem exists_rot (K : Mom 2) : ∃ R : Mom 2 ≃ₗᵢ[ℝ] Mom 2, R K = EuclideanSpace.single 0 ‖K‖ :=
  ⟨_, Submodule.reflection_sub (v := K) (w := EuclideanSpace.single 0 ‖K‖) (by simp)⟩

private theorem norm_two (q : Mom 2) : ‖q‖ = √((q 0) ^ 2 + (q 1) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp

/-- Polar coordinates with the direction of `K` as axis. -/
theorem lint_plane (K : Mom 2) {f : ℝ → ℝ → ℝ≥0∞} (hf : Measurable fun z : ℝ × ℝ => f z.1 z.2) :
    ∫⁻ q : Mom 2, f ‖q‖ ⟪q, K⟫ = ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal r * f r (r * Real.cos φ * ‖K‖) := by
  obtain ⟨R, hR⟩ := exists_rot K
  let G : ℝ × ℝ → ℝ≥0∞ := fun z => f (√(z.1 ^ 2 + z.2 ^ 2)) (z.1 * ‖K‖)
  have hG : Measurable G :=
    hf.comp (f := fun z : ℝ × ℝ => (√(z.1 ^ 2 + z.2 ^ 2), z.1 * ‖K‖)) (by fun_prop)
  have h1 : ∀ q : Mom 2, f ‖q‖ ⟪q, K⟫ = (fun q : Mom 2 => G (q 0, q 1)) (R q) := by
    intro q
    have e : ⟪q, K⟫ = (R q) 0 * ‖K‖ := by
      rw [← R.inner_map_map, hR, EuclideanSpace.inner_single_right]
      simp [mul_comm]
    simp only [G]
    rw [← norm_two, R.norm_map, e]
  calc ∫⁻ q : Mom 2, f ‖q‖ ⟪q, K⟫ = ∫⁻ q : Mom 2, (fun q : Mom 2 => G (q 0, q 1)) (R q) := lintegral_congr h1
    _ = ∫⁻ q : Mom 2, G (q 0, q 1) :=
        R.measurePreserving.lintegral_comp (hG.comp (f := fun q : Mom 2 => (q 0, q 1)) (by fun_prop))
    _ = ∫⁻ z : ℝ × ℝ, G z := measurePreserving_coord.lintegral_comp hG
    _ = ∫⁻ z in polarCoord.target, ENNReal.ofReal z.1 • G (polarCoord.symm z) :=
        (lintegral_comp_polarCoord_symm G).symm
    _ = ∫⁻ z in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal z.1 * f z.1 (z.1 * Real.cos z.2 * ‖K‖) := by
        rw [polarCoord_target]
        refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun z hz => ?_
        have hz1 : 0 < z.1 := hz.1
        have e : √((z.1 * Real.cos z.2) ^ 2 + (z.1 * Real.sin z.2) ^ 2) = z.1 := by
          rw [show (z.1 * Real.cos z.2) ^ 2 + (z.1 * Real.sin z.2) ^ 2
            = z.1 ^ 2 * (Real.sin z.2 ^ 2 + Real.cos z.2 ^ 2) by ring, Real.sin_sq_add_cos_sq, mul_one,
            Real.sqrt_sq hz1.le]
        simp only [G, polarCoord_symm_apply, smul_eq_mul]
        rw [e]
    _ = _ := by
        rw [Measure.volume_eq_prod, setLIntegral_prod_symm]
        exact (Measurable.mul (by fun_prop) (hf.comp (f := fun z : ℝ × ℝ => (z.1, z.1 * Real.cos z.2 * ‖K‖))
          (by fun_prop))).aemeasurable

/-! ### `H(K)` -/

/-- `H(K) = 2 I / (π |K|²)` with the integral `I` of `4 β₀`. -/
theorem Hfun_eq {θ : ℝ} (hθ : 0 ≤ θ) (K : Mom 2) :
    Hfun θ K = 2 * (∫ p : Mom 2, q4 θ (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)) / (Real.pi * ‖K‖ ^ 2) := by
  have h1 : ∀ p : Mom 2, beta0 θ K p = q4 θ (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) / 4 := fun p => by
    rw [← beta0_eq hθ]; ring
  have hpi := Real.pi_pos
  unfold Hfun J0 momMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  simp only [h1]
  rw [integral_div, smul_eq_mul]
  field_simp
  ring

/-- From a lower bound for the integral of `4 β₀` to one for `H(K)`. -/
theorem ends_of_int {K : Mom 2} (hK : 0 < ‖K‖) {I₀ h : ℝ}
    (hI : Integrable (fun p : Mom 2 => q4 theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)) ∧
      I₀ ≤ ∫ p : Mom 2, q4 theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2))
    (hh : h * (Real.pi * ‖K‖ ^ 2) ≤ 2 * I₀) : Integrable (beta0 theta1 K) ∧ h ≤ Hfun theta1 K := by
  have hθ : 0 ≤ theta1 := by norm_num [theta1]
  have hpi := Real.pi_pos
  constructor
  · refine (hI.1.div_const 4).congr (Filter.Eventually.of_forall fun p => ?_)
    show q4 theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) / 4 = beta0 theta1 K p
    rw [← beta0_eq hθ]; ring
  · rw [Hfun_eq hθ, le_div_iff₀ (by positivity)]
    linarith [hI.2]

end HubbardFerro.Cert2D
