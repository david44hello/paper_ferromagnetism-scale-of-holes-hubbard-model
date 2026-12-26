-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.Continuum
import Mathlib

/-! # Derivatives of functions of `|x|^2` and a lower bound for the first Dirichlet eigenvalue -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.BindingGap

open scoped BigOperators ContDiff
open MeasureTheory

variable {d : ℕ}

/-- Coordinate vector. -/
abbrev ev (i : Fin d) : Space d := EuclideanSpace.single i (1 : ℝ)

lemma inner_ev (x : Space d) (i : Fin d) : inner ℝ x (ev i) = x i := by
  rw [EuclideanSpace.inner_single_right]; simp

/-- The square norm of a functional is the sum of the squares of its coordinates. -/
lemma norm_sq_clm (ℓ : Space d →L[ℝ] ℝ) : ‖ℓ‖ ^ 2 = ∑ i, (ℓ (ev i)) ^ 2 := by
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ (Space d)).surjective ℓ
  rw [LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
  simp

lemma sum_coord_sq (x : Space d) : ∑ i, x i ^ 2 = ‖x‖ ^ 2 :=
  (EuclideanSpace.real_norm_sq_eq x).symm

lemma hasFDerivAt_radial {Q : ℝ → ℝ} {q : ℝ} (x : Space d) (h : HasDerivAt Q q (‖x‖ ^ 2)) :
    HasFDerivAt (fun x : Space d => Q (‖x‖ ^ 2)) (q • (2 • innerSL ℝ x)) x :=
  h.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt

lemma radial_deriv_apply (q : ℝ) (x : Space d) (i : Fin d) :
    (q • (2 • innerSL ℝ x)) (ev i) = 2 * q * x i := by
  simp only [smul_apply, innerSL_apply_apply, inner_ev, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

lemma hasFDerivAt_coord (i : Fin d) (x : Space d) :
    HasFDerivAt (fun x : Space d => x i) (EuclideanSpace.proj i : Space d →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj i : Space d →L[ℝ] ℝ).hasFDerivAt

lemma contDiff_radial {Q : ℝ → ℝ} (h : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (fun x : Space d => Q (‖x‖ ^ 2)) :=
  h.comp (contDiff_norm_sq ℝ)

lemma contDiff_coord (i : Fin d) : ContDiff ℝ ∞ (fun x : Space d => x i) :=
  (EuclideanSpace.proj i : Space d →L[ℝ] ℝ).contDiff

/-- Integration by parts with one compactly supported factor. -/
lemma parts {f φ : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (v : Space d) :
    Integrable (fun x => f x * fderiv ℝ φ x v) ∧ Integrable (fun x => fderiv ℝ f x v * φ x) ∧
      ∫ x, f x * fderiv ℝ φ x v = -∫ x, fderiv ℝ f x v * φ x := by
  have h1 : Integrable (fun x => f x * fderiv ℝ φ x v) :=
    (hf.continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((hs.fderiv_apply ℝ v).mul_left)
  have h2 : Integrable (fun x => fderiv ℝ f x v * φ x) :=
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hφ.continuous).integrable_of_hasCompactSupport hs.mul_left
  have h3 : Integrable (fun x => f x * φ x) :=
    (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left
  exact ⟨h1, h2, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2 h1 h3
    (fun x _ => (hf.differentiable (by simp)) x) (fun x _ => (hφ.differentiable (by simp)) x)⟩

lemma integrable_energy {u : Space d → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) := by
  have h1 : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have h2 : Continuous fun x => ‖fderiv ℝ u x‖ ^ 2 := h1.norm.pow 2
  have h3 : HasCompactSupport fun x => ‖fderiv ℝ u x‖ ^ 2 :=
    HasCompactSupport.intro (hc.fderiv ℝ) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, zero_pow two_ne_zero]
  exact h2.integrable_of_hasCompactSupport h3

lemma integrable_mass {u : Space d → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Integrable (fun x => u x ^ 2) := by
  have h3 : HasCompactSupport fun x => u x ^ 2 :=
    HasCompactSupport.intro hc fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_pow two_ne_zero]
  exact (hu.continuous.pow 2).integrable_of_hasCompactSupport h3

/-- Integration of a pointwise estimate through integration by parts. -/
lemma energy_ge_of_pointwise {u φ : Space d → ℝ} {P : Fin d → Space d → ℝ} {μ : ℝ}
    (hus : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) (hφs : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hPs : ∀ i, ContDiff ℝ ∞ (P i))
    (hgrad : ∀ x, ∑ i, P i x * fderiv ℝ φ x (ev i) ≤ ‖fderiv ℝ u x‖ ^ 2)
    (hpt : ∀ x, μ * u x ^ 2 ≤ -∑ i, fderiv ℝ (P i) x (ev i) * φ x) :
    μ * l2Mass u ≤ dirichletEnergy u := by
  have hint : ∀ i, Integrable (fun x => P i x * fderiv ℝ φ x (ev i)) ∧
      Integrable (fun x => fderiv ℝ (P i) x (ev i) * φ x) ∧
      ∫ x, P i x * fderiv ℝ φ x (ev i) = -∫ x, fderiv ℝ (P i) x (ev i) * φ x :=
    fun i => parts (hPs i) hφs hφc _
  have hI1 := integrable_energy hus huc
  have hI2 := (integrable_mass hus huc).const_mul μ
  have hI3 : Integrable (fun x => ∑ i, fderiv ℝ (P i) x (ev i) * φ x) :=
    integrable_finsetSum _ fun i _ => (hint i).2.1
  have hI4 : Integrable (fun x => ∑ i, P i x * fderiv ℝ φ x (ev i)) :=
    integrable_finsetSum _ fun i _ => (hint i).1
  have hI5 : Integrable (fun x => -∑ i, fderiv ℝ (P i) x (ev i) * φ x) := hI3.neg
  have e1 : μ * l2Mass u = ∫ x, μ * u x ^ 2 := by rw [l2Mass, integral_const_mul]
  have e2 : ∫ x, μ * u x ^ 2 ≤ ∫ x, -∑ i, fderiv ℝ (P i) x (ev i) * φ x :=
    integral_mono hI2 hI5 hpt
  have e3 : ∫ x, -∑ i, fderiv ℝ (P i) x (ev i) * φ x = ∑ i, ∫ x, P i x * fderiv ℝ φ x (ev i) := by
    rw [integral_neg, integral_finsetSum _ fun i _ => (hint i).2.1, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (hint i).2.2.symm
  have e4 : ∑ i, ∫ x, P i x * fderiv ℝ φ x (ev i) = ∫ x, ∑ i, P i x * fderiv ℝ φ x (ev i) :=
    (integral_finsetSum _ fun i _ => (hint i).1).symm
  have e5 : ∫ x, ∑ i, P i x * fderiv ℝ φ x (ev i) ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 :=
    integral_mono hI4 hI1 hgrad
  rw [e1]
  exact (e2.trans_eq (e3.trans e4)).trans e5

/-- A positive supersolution on the unit ball bounds the Dirichlet energy from below. -/
theorem supersolution_bound {g g1 g2 : ℝ → ℝ} {μ : ℝ} (hg : ContDiff ℝ ∞ g)
    (hg1 : ContDiff ℝ ∞ g1) (h1 : ∀ s, HasDerivAt g (g1 s) s) (h2 : ∀ s, HasDerivAt g1 (g2 s) s)
    (hpos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < g s)
    (hsup : ∀ s, 0 ≤ s → s ≤ 1 → 4 * s * g2 s + 2 * d * g1 s + μ * g s ≤ 0)
    {u : Space d → ℝ} (hu : IsTest (Metric.ball 0 1) u) :
    μ * l2Mass u ≤ dirichletEnergy u := by
  obtain ⟨hus, huc, hub⟩ := hu
  set G : Space d → ℝ := fun x => g (‖x‖ ^ 2) with hG
  have hGs : ContDiff ℝ ∞ G := contDiff_radial hg
  have hball : ∀ x ∈ tsupport u, ‖x‖ ^ 2 ≤ 1 := by
    intro x hx
    have := hub hx
    rw [mem_ball_zero_iff] at this
    nlinarith [norm_nonneg x]
  have hu0 : ∀ x, ¬ ‖x‖ ^ 2 ≤ 1 → u x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hball x h)
  set w : Space d → ℝ := fun x => u x * (G x)⁻¹ with hw
  have hwc : HasCompactSupport w := huc.mul_right
  have hws : ContDiff ℝ ∞ w := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport w
    swap
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 hx)
    have hx' : x ∈ tsupport u := closure_mono (by
      intro y hy hy'
      exact hy (by simp [hw, hy'])) hx
    exact hus.contDiffAt.mul (hGs.contDiffAt.inv (hpos _ (sq_nonneg _) (hball x hx')).ne')
  have huw : ∀ x, u x = G x * w x := by
    intro x
    by_cases hx : ‖x‖ ^ 2 ≤ 1
    · have := (hpos _ (sq_nonneg ‖x‖) hx).ne'
      simp only [hw, hG]; field_simp
    · simp [hw, hu0 x hx]
  set φ : Space d → ℝ := fun x => G x * w x ^ 2 with hφ
  have hφs : ContDiff ℝ ∞ φ := hGs.mul (hws.pow 2)
  have hφc : HasCompactSupport φ := by
    refine HasCompactSupport.mul_left ?_
    have : (fun x => w x ^ 2) = fun x => w x * w x := by ext; ring
    rw [this]; exact hwc.mul_right
  set P : Fin d → Space d → ℝ := fun i x => 2 * g1 (‖x‖ ^ 2) * x i with hP
  have hPs : ∀ i, ContDiff ℝ ∞ (P i) := fun i =>
    (contDiff_const.mul (contDiff_radial hg1)).mul (contDiff_coord i)
  have hdG : ∀ x i, fderiv ℝ G x (ev i) = P i x := by
    intro x i
    rw [(hasFDerivAt_radial x (h1 _)).fderiv, radial_deriv_apply]
  have hdP : ∀ x i, fderiv ℝ (P i) x (ev i) = 2 * g1 (‖x‖ ^ 2) + 4 * g2 (‖x‖ ^ 2) * x i ^ 2 := by
    intro x i
    have h := ((hasFDerivAt_radial x (h2 (‖x‖ ^ 2))).const_mul 2).mul (hasFDerivAt_coord i x)
    have h' : fderiv ℝ (P i) x = _ := h.fderiv
    rw [h']
    simp only [add_apply, smul_apply, innerSL_apply_apply,
      inner_ev, smul_eq_mul, nsmul_eq_mul]
    simp
    ring
  have hdw : ∀ x, HasFDerivAt w (fderiv ℝ w x) x := fun x =>
    ((hws.differentiable (by simp)) x).hasFDerivAt
  have hdG' : ∀ x, HasFDerivAt G (fderiv ℝ G x) x := fun x =>
    ((hGs.differentiable (by simp)) x).hasFDerivAt
  have hdu : ∀ x i, fderiv ℝ u x (ev i) = G x * fderiv ℝ w x (ev i) + w x * P i x := by
    intro x i
    have h := (((hdG' x).mul (hdw x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => huw y)).fderiv
    rw [h, ← hdG]; simp
  have hdφ : ∀ x i, fderiv ℝ φ x (ev i) =
      w x ^ 2 * P i x + 2 * G x * w x * fderiv ℝ w x (ev i) := by
    intro x i
    have h : fderiv ℝ φ x = _ := ((hdG' x).mul ((hdw x).pow 2)).fderiv
    rw [h, ← hdG]; simp; ring
  -- pointwise lower bound for the gradient
  have hgrad : ∀ x, ∑ i, P i x * fderiv ℝ φ x (ev i) ≤ ‖fderiv ℝ u x‖ ^ 2 := by
    intro x
    rw [norm_sq_clm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hdu, hdφ]
    nlinarith [sq_nonneg (G x * fderiv ℝ w x (ev i))]
  have hpt : ∀ x, μ * u x ^ 2 ≤ -∑ i, fderiv ℝ (P i) x (ev i) * φ x := by
    intro x
    by_cases hx : ‖x‖ ^ 2 ≤ 1
    · have hsum : ∑ i, fderiv ℝ (P i) x (ev i) * φ x =
          (4 * ‖x‖ ^ 2 * g2 (‖x‖ ^ 2) + 2 * d * g1 (‖x‖ ^ 2)) * φ x := by
        rw [← Finset.sum_mul]
        congr 1
        simp_rw [hdP]
        have h6 : ∑ i, 4 * g2 (‖x‖ ^ 2) * x i ^ 2 = 4 * g2 (‖x‖ ^ 2) * ‖x‖ ^ 2 := by
          rw [← Finset.mul_sum, sum_coord_sq]
        rw [Finset.sum_add_distrib, h6]
        simp
        ring
      rw [hsum]
      have h3 := hsup _ (sq_nonneg ‖x‖) hx
      have h4 : 0 ≤ φ x := mul_nonneg (hpos _ (sq_nonneg _) hx).le (sq_nonneg _)
      have h5 : u x ^ 2 = g (‖x‖ ^ 2) * φ x := by rw [huw]; simp only [hφ, hG]; ring
      rw [h5]
      nlinarith [mul_le_mul_of_nonneg_right h3 h4]
    · have h0 := hu0 x hx
      have : φ x = 0 := by simp [hφ, hw, h0]
      simp [h0, this]
  exact energy_ge_of_pointwise hus huc hφs hφc hPs hgrad hpt

end HubbardCoexistence.Phys.BindingGap
