-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.Continuum
import HubbardCoexistence.Phys.FreeDomain.Eig
import Mathlib

/-! # The first eigenvalue of a ball bounds Lipschitz functions -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.FaberKrahn

open MeasureTheory
open scoped NNReal ContDiff Convolution

variable {d : ℕ}

/-! ### Lipschitz functions with compact support -/

/-- A function that vanishes outside a ball has compact support. -/
private theorem hasCompactSupport_of_vanish {g : Space d → ℝ} {r : ℝ} (h0 : ∀ x, r ≤ ‖x‖ → g x = 0) :
    HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space d) r) fun x hx => h0 x (by
    rw [mem_closedBall_zero_iff, not_le] at hx; exact hx.le)

/-- The squared gradient of a Lipschitz function with compact support is integrable. -/
private theorem integrable_fderiv_sq {g : Space d → ℝ} {K : ℝ≥0} (hgL : LipschitzWith K g)
    (hgc : HasCompactSupport g) : Integrable fun x => ‖fderiv ℝ g x‖ ^ 2 := by
  have hm : Measurable fun x => ‖fderiv ℝ g x‖ ^ 2 := (measurable_fderiv ℝ g).norm.pow_const 2
  have hsupp : Function.support (fun x => ‖fderiv ℝ g x‖ ^ 2) ⊆ tsupport g := fun x hx => by
    refine support_fderiv_subset ℝ ?_
    simp only [Function.mem_support] at hx ⊢
    intro h; exact hx (by simp [h])
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  refine Measure.integrableOn_of_bounded (M := (K : ℝ) ^ 2) hgc.isCompact.measure_lt_top.ne
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  gcongr
  exact norm_fderiv_le_of_lipschitz ℝ hgL

/-- Jensen's inequality for the square with a probability density. -/
private theorem sq_integral_mul_le {φ h : Space d → ℝ} (hφ0 : ∀ t, 0 ≤ φ t) (hφ1 : ∫ t, φ t = 1)
    (hφ : Integrable φ) (h1 : Integrable fun t => φ t * h t) (h2 : Integrable fun t => φ t * h t ^ 2) :
    (∫ t, φ t * h t) ^ 2 ≤ ∫ t, φ t * h t ^ 2 := by
  set a := ∫ t, φ t * h t with ha
  have h3 : 0 ≤ ∫ t, φ t * (h t - a) ^ 2 :=
    integral_nonneg fun t => mul_nonneg (hφ0 t) (sq_nonneg _)
  have h4 : ∫ t, φ t * (h t - a) ^ 2 = (∫ t, φ t * h t ^ 2) - 2 * a * a + a ^ 2 := by
    have : ∀ t, φ t * (h t - a) ^ 2 = φ t * h t ^ 2 - 2 * a * (φ t * h t) + a ^ 2 * φ t :=
      fun t => by ring
    have h5 : Integrable fun t => φ t * h t ^ 2 - 2 * a * (φ t * h t) := h2.sub (h1.const_mul _)
    simp only [this]
    rw [integral_add h5 (hφ.const_mul _), integral_sub h2 (h1.const_mul _),
      integral_const_mul, integral_const_mul, hφ1, ← ha]
    ring
  rw [h4] at h3
  nlinarith

/-! ### Mollification -/

/-- Convolution with a smooth bump of integral one. -/
private def mollify (φ : ContDiffBump (0 : Space d)) (g : Space d → ℝ) (x : Space d) : ℝ :=
  ∫ t, φ.normed volume t * g (x - t)

private theorem mollify_eq (φ : ContDiffBump (0 : Space d)) (g : Space d → ℝ) :
    mollify φ g = (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) := by
  ext x
  simp [mollify, convolution_def]

private theorem normed_integrable (φ : ContDiffBump (0 : Space d)) : Integrable (φ.normed volume) :=
  φ.continuous_normed.integrable_of_hasCompactSupport φ.hasCompactSupport_normed

private theorem mollify_contDiff (φ : ContDiffBump (0 : Space d)) {g : Space d → ℝ} (hg : Continuous g) :
    ContDiff ℝ ∞ (mollify φ g) := by
  rw [mollify_eq]
  exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
    hg.locallyIntegrable

private theorem mollify_dist_le (φ : ContDiffBump (0 : Space d)) {g : Space d → ℝ} {K : ℝ≥0}
    (hgL : LipschitzWith K g) (x : Space d) : |mollify φ g x - g x| ≤ K * φ.rOut := by
  rw [mollify_eq, ← Real.dist_eq]
  refine φ.dist_normed_convolution_le hgL.continuous.aestronglyMeasurable fun y hy => ?_
  refine (hgL.dist_le_mul y x).trans ?_
  gcongr
  exact (Metric.mem_ball.1 hy).le

private theorem mollify_vanish (φ : ContDiffBump (0 : Space d)) {g : Space d → ℝ} {r : ℝ}
    (h0 : ∀ x, r ≤ ‖x‖ → g x = 0) {x : Space d} (hx : r + φ.rOut ≤ ‖x‖) : mollify φ g x = 0 := by
  unfold mollify
  refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans (integral_zero _ _)
  by_cases ht : t ∈ Function.support (φ.normed volume)
  · rw [φ.support_normed_eq, mem_ball_zero_iff] at ht
    rw [h0 (x - t) (by linarith [norm_sub_norm_le x t]), mul_zero]
  · rw [Function.notMem_support.1 ht, zero_mul]

private theorem integrable_bump_mul (φ : ContDiffBump (0 : Space d)) {h : Space d → ℝ} (hm : Measurable h)
    {M : ℝ} (hM : ∀ t, |h t| ≤ M) : Integrable fun t => φ.normed volume t * h t :=
  (normed_integrable φ).mul_bdd hm.aestronglyMeasurable (Filter.Eventually.of_forall hM)

/-- The derivative of the mollified function is the average of the derivative. -/
private theorem mollify_hasFDerivAt (φ : ContDiffBump (0 : Space d)) {g : Space d → ℝ} {K : ℝ≥0}
    (hgL : LipschitzWith K g) {M : ℝ} (hM : ∀ t, |g t| ≤ M) (x : Space d) :
    HasFDerivAt (mollify φ g) (∫ t, φ.normed volume t • fderiv ℝ g (x - t)) x := by
  have hms : ∀ y : Space d, Measurable fun t => y - t := fun y => measurable_const.sub measurable_id
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ) (s := Set.univ)
    (F := fun y t => φ.normed volume t * g (y - t)) (bound := fun t => φ.normed volume t * K)
    Filter.univ_mem (Filter.Eventually.of_forall fun y => ?_) ?_ ?_ ?_ ?_ ?_).2
  · exact (φ.continuous_normed.mul
      (hgL.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · exact integrable_bump_mul φ (hgL.continuous.measurable.comp (hms x)) fun t => hM _
  · exact (φ.continuous_normed.measurable.smul
      ((measurable_fderiv ℝ g).comp (hms x))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => LipschitzWith.lipschitzOnWith ?_
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    have h1 := φ.nonneg_normed (μ := volume) t
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg h1, Real.coe_nnabs,
      abs_of_nonneg (mul_nonneg h1 K.coe_nonneg), mul_assoc]
    gcongr
    have := hgL.dist_le_mul (y - t) (z - t)
    rwa [dist_sub_right, Real.dist_eq] at this
  · exact (normed_integrable φ).mul_const _
  · have h1 := (Measure.measurePreserving_sub_left (volume : Measure (Space d)) x).quasiMeasurePreserving.ae
      (hgL.ae_differentiableAt (μ := volume))
    filter_upwards [h1] with t ht
    have h2 : HasFDerivAt (fun y => g (y - t)) (fderiv ℝ g (x - t)) x :=
      (hasFDerivAt_comp_sub t).2 ht.hasFDerivAt
    exact h2.const_mul _

/-- Mollification does not increase the Dirichlet energy. -/
private theorem mollify_energy_le (φ : ContDiffBump (0 : Space d)) {g : Space d → ℝ} {K : ℝ≥0}
    (hgL : LipschitzWith K g) (hgc : HasCompactSupport g) (hmc : HasCompactSupport (mollify φ g)) :
    dirichletEnergy (mollify φ g) ≤ ∫ x, ‖fderiv ℝ g x‖ ^ 2 := by
  obtain ⟨M, hM⟩ := hgL.continuous.bounded_above_of_compact_support hgc
  have hE := integrable_fderiv_sq hgL hgc
  have hφ := normed_integrable φ
  set D : Space d → ℝ := fun x => ‖fderiv ℝ g x‖ with hD
  have hDm : Measurable D := (measurable_fderiv ℝ g).norm
  have hDK : ∀ x, D x ≤ K := fun x => norm_fderiv_le_of_lipschitz ℝ hgL
  have hD0 : ∀ x, 0 ≤ D x := fun x => norm_nonneg _
  have hms : ∀ y : Space d, Measurable fun t => y - t := fun y => measurable_const.sub measurable_id
  have hpt : ∀ x, ‖fderiv ℝ (mollify φ g) x‖ ^ 2 ≤
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y => D y ^ 2) x := fun x => by
    rw [(mollify_hasFDerivAt φ hgL hM x).fderiv]
    have h1 : ‖∫ t, φ.normed volume t • fderiv ℝ g (x - t)‖ ≤ ∫ t, φ.normed volume t * D (x - t) := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed t)]
    have h2 := sq_integral_mul_le (h := fun t => D (x - t)) (φ.nonneg_normed (μ := volume))
      φ.integral_normed hφ
      (integrable_bump_mul φ (hDm.comp (hms x)) (M := K) fun t => by
        rw [abs_of_nonneg (hD0 _)]; exact hDK _)
      (integrable_bump_mul φ ((hDm.comp (hms x)).pow_const 2) (M := (K : ℝ) ^ 2) fun t => by
        rw [abs_of_nonneg (sq_nonneg _)]; have := hDK (x - t); have := hD0 (x - t); gcongr)
    calc _ ≤ (∫ t, φ.normed volume t * D (x - t)) ^ 2 := by gcongr
      _ ≤ _ := h2
      _ = _ := by simp [convolution_def]
  have h3 := integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (μ := (volume : Measure (Space d)))
    (ν := volume) hφ hE
  rw [φ.integral_normed] at h3
  unfold dirichletEnergy
  calc _ ≤ ∫ x, (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y => D y ^ 2) x :=
        integral_mono (FreeDomain.integrable_energy (mollify_contDiff φ hgL.continuous) hmc)
          (hφ.integrable_convolution _ hE) hpt
    _ = _ := by rw [h3]; simp

/-! ### The eigenvalue bound -/

/-- Lower bound for the mass of a uniform approximation. -/
private theorem mass_ge_of_close {g u : Space d → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hu : Integrable fun x => u x ^ 2) {η : ℝ} (h : ∀ x, |u x - g x| ≤ η) :
    (∫ x, g x ^ 2) - η * (2 * ∫ x, |g x|) ≤ ∫ x, u x ^ 2 := by
  have h0 : HasCompactSupport fun x => g x ^ 2 := hgc.mono fun x hx => by
    simp only [Function.mem_support] at hx ⊢
    intro h; exact hx (by simp [h])
  have h1 : Integrable fun x => g x ^ 2 := (hg.pow 2).integrable_of_hasCompactSupport h0
  have h2 : Integrable fun x => |g x| := (hg.integrable_of_hasCompactSupport hgc).abs
  have h3 : ∫ x, (g x ^ 2 - η * 2 * |g x|) ≤ ∫ x, u x ^ 2 := by
    refine integral_mono (h1.sub (h2.const_mul _)) hu fun x => ?_
    dsimp only
    have h4 : |g x * (u x - g x)| ≤ |g x| * η := by
      rw [abs_mul]; gcongr; exact h x
    nlinarith [neg_abs_le (g x * (u x - g x)), sq_nonneg (u x - g x)]
  rw [integral_sub h1 (h2.const_mul _), integral_const_mul] at h3
  linarith

/-- The bound for functions that vanish outside a strictly smaller ball. -/
private theorem eig_ball_lipschitz_aux {g : Space d → ℝ} {K : ℝ≥0} (hgL : LipschitzWith K g) {r s : ℝ}
    (hs : s < r) (h0 : ∀ x, s ≤ ‖x‖ → g x = 0) :
    dirichletEig 1 (Metric.ball (0 : Space d) r) * ∫ x, g x ^ 2 ≤ ∫ x, ‖fderiv ℝ g x‖ ^ 2 := by
  have hgc := hasCompactSupport_of_vanish h0
  set l := dirichletEig 1 (Metric.ball (0 : Space d) r) with hl
  have hl0 : 0 ≤ l := FreeDomain.dirichletEig_nonneg le_rfl _
  set I := 2 * ∫ x, |g x|
  have key : ∀ δ, 0 < δ → δ < r - s →
      l * ((∫ x, g x ^ 2) - K * δ * I) ≤ ∫ x, ‖fderiv ℝ g x‖ ^ 2 := fun δ hδ hδr => by
    let φ : ContDiffBump (0 : Space d) := ⟨δ / 2, δ, by positivity, by linarith⟩
    have hφ : φ.rOut = δ := rfl
    have hv : ∀ x, s + δ ≤ ‖x‖ → mollify φ g x = 0 := fun x hx => mollify_vanish φ h0 hx
    have hmc := hasCompactSupport_of_vanish hv
    have hms := mollify_contDiff φ hgL.continuous
    have ht : IsTest (Metric.ball (0 : Space d) r) (mollify φ g) := by
      refine ⟨hms, hmc, fun x hx => ?_⟩
      have h1 : tsupport (mollify φ g) ⊆ Metric.closedBall 0 (s + δ) :=
        closure_minimal (fun y hy => by
          rw [mem_closedBall_zero_iff]
          by_contra h
          exact hy (hv y (not_le.1 h).le)) Metric.isClosed_closedBall
      have h2 := mem_closedBall_zero_iff.1 (h1 hx)
      rw [mem_ball_zero_iff]; linarith
    have h1 := FreeDomain.eig_one_mul_le ht
    have h2 := mollify_energy_le φ hgL hgc hmc
    have h3 := mass_ge_of_close hgL.continuous hgc (FreeDomain.integrable_sq hms hmc)
      (mollify_dist_le φ hgL)
    rw [hφ] at h3
    calc _ ≤ l * l2Mass (mollify φ g) := by gcongr; exact h3
      _ ≤ _ := h1.trans h2
  have hlim : Filter.Tendsto (fun δ : ℝ => l * ((∫ x, g x ^ 2) - K * δ * I)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (l * ((∫ x, g x ^ 2) - K * 0 * I))) :=
    ((by fun_prop : Continuous fun δ : ℝ => l * ((∫ x, g x ^ 2) - K * δ * I)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have := le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r - s by linarith)] with δ hδ
    exact key δ hδ.1 hδ.2)
  simpa using this

/-- The Rayleigh quotient of a Lipschitz function that vanishes outside a ball is at least the first Dirichlet
eigenvalue of the ball, which is defined with smooth test functions. -/
theorem eig_ball_lipschitz (hd : 1 ≤ d) {g : Space d → ℝ} {K : ℝ≥0} (hgL : LipschitzWith K g) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ x, r ≤ ‖x‖ → g x = 0) :
    dirichletEig 1 (Metric.ball (0 : Space d) r) * ∫ x, g x ^ 2 ≤ ∫ x, ‖fderiv ℝ g x‖ ^ 2 := by
  set l := dirichletEig 1 (Metric.ball (0 : Space d) r) with hl
  have key : ∀ a : ℝ, 1 < a → l * l2Mass g ≤ a ^ 2 * dirichletEnergy g := fun a ha => by
    have ha0 : 0 < a := by linarith
    have hL : LipschitzWith (K * ‖a‖₊) fun x => g (a • x) := hgL.comp (lipschitzWith_smul a)
    have h1 := eig_ball_lipschitz_aux hL (div_lt_self hr ha) fun x hx => h0 (a • x) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha0]
      rwa [div_le_iff₀' ha0] at hx)
    have h2 := FreeDomain.l2Mass_scale ha0 g
    have h3 := FreeDomain.dirichletEnergy_scale ha0 g
    unfold l2Mass at h2 ⊢
    unfold dirichletEnergy at h3 ⊢
    rw [h2, h3] at h1
    have h4 : (0 : ℝ) < a ^ d := by positivity
    have h5 := mul_le_mul_of_nonneg_left h1 h4.le
    have h6 : a ^ d * (a ^ d)⁻¹ = 1 := mul_inv_cancel₀ h4.ne'
    calc _ = a ^ d * (a ^ d)⁻¹ * (l * ∫ x, g x ^ 2) := by rw [h6, one_mul]
      _ = a ^ d * (l * ((a ^ d)⁻¹ * ∫ x, g x ^ 2)) := by ring
      _ ≤ _ := h5
      _ = a ^ d * (a ^ d)⁻¹ * (a ^ 2 * ∫ x, ‖fderiv ℝ g x‖ ^ 2) := by ring
      _ = _ := by rw [h6, one_mul]
  have hlim : Filter.Tendsto (fun a : ℝ => a ^ 2 * dirichletEnergy g) (nhdsWithin 1 (Set.Ioi 1))
      (nhds (1 ^ 2 * dirichletEnergy g)) :=
    ((by fun_prop : Continuous fun a : ℝ => a ^ 2 * dirichletEnergy g).tendsto 1).mono_left
      nhdsWithin_le_nhds
  have := ge_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact key a ha)
  simpa [l2Mass, dirichletEnergy] using this

end HubbardCoexistence.Phys.FaberKrahn
