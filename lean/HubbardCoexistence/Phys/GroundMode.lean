-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.Pinned
public import HubbardCoexistence.Phys.FreeDomain
public import HubbardCoexistence.Phys.GroundMode.Eigen
import HubbardCoexistence.Phys.BindingGap.Radial
import Mathlib

/-! # The first Dirichlet mode of a ball in dimensions two and three

The mode is `x ↦ c g(z |x|^2 / r^2)`, where `g` is the entire radial profile of `GroundMode.Series` and `z`
its first zero (`g(s) = J_0(√s)` for `d = 2`, `g(s) = sin √s / √s` for `d = 3`). By `GroundMode.Eigen` the
number `z` is the first Dirichlet eigenvalue of the unit ball. -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators ContDiff InnerProductSpace Laplacian
open MeasureTheory

namespace GroundMode

open BindingGap

variable {d : ℕ}

/-- The Laplacian of a function of `|x|^2`. -/
theorem laplacian_radial {g g1 g2 : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (h1 : ∀ s, HasDerivAt g (g1 s) s)
    (h2 : ∀ s, HasDerivAt g1 (g2 s) s) (x : Space d) :
    (Δ fun x : Space d => g (‖x‖ ^ 2)) x =
      4 * ‖x‖ ^ 2 * g2 (‖x‖ ^ 2) + 2 * d * g1 (‖x‖ ^ 2) := by
  set G : Space d → ℝ := fun x => g (‖x‖ ^ 2) with hG
  have hGs : ContDiff ℝ ∞ G := contDiff_radial hg
  have hd1 : Differentiable ℝ (fderiv ℝ G) :=
    (hGs.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have hdG : ∀ (i : Fin d) (y : Space d), fderiv ℝ G y (ev i) = 2 * g1 (‖y‖ ^ 2) * y i :=
    fun i y => by rw [(hasFDerivAt_radial y (h1 _)).fderiv, radial_deriv_apply]
  have hterm : ∀ i : Fin d, fderiv ℝ (fderiv ℝ G) x (ev i) (ev i) =
      2 * g1 (‖x‖ ^ 2) + 4 * g2 (‖x‖ ^ 2) * x i ^ 2 := by
    intro i
    have e1 : fderiv ℝ (fun y => fderiv ℝ G y (ev i)) x (ev i) =
        fderiv ℝ (fderiv ℝ G) x (ev i) (ev i) := by
      have h := (hd1 x).hasFDerivAt.clm_apply (hasFDerivAt_const (ev i) x)
      rw [h.fderiv]
      simp
    have h := ((hasFDerivAt_radial x (h2 (‖x‖ ^ 2))).const_mul 2).mul (hasFDerivAt_coord i x)
    have h' : fderiv ℝ (fun y : Space d => 2 * g1 (‖y‖ ^ 2) * y i) x = _ := h.fderiv
    rw [← e1, funext (hdG i), h']
    simp only [add_apply, smul_apply, innerSL_apply_apply, inner_ev, smul_eq_mul, nsmul_eq_mul]
    simp
    ring
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis G (EuclideanSpace.basisFun (Fin d) ℝ)]
  have e : ∀ i : Fin d, iteratedFDeriv ℝ 2 G x
      ![EuclideanSpace.basisFun (Fin d) ℝ i, EuclideanSpace.basisFun (Fin d) ℝ i] =
        2 * g1 (‖x‖ ^ 2) + 4 * g2 (‖x‖ ^ 2) * x i ^ 2 := by
    intro i
    rw [iteratedFDeriv_two_apply]
    simpa using hterm i
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum _ _ (4 * g2 (‖x‖ ^ 2)), sum_coord_sq]
  simp
  ring

/-- The unnormalized mode, equal to the profile in the ball and zero outside. -/
def mode (d : ℕ) (z r : ℝ) (x : Space d) : ℝ := if ‖x‖ ≤ r then rad d (z / r ^ 2 * ‖x‖ ^ 2) else 0

section Mode

variable {z r : ℝ}

lemma mode_continuous (hd : 1 ≤ d) (hr : 0 < r) (h0 : rad d z = 0) : Continuous (mode d z r) := by
  have hν : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine Continuous.if_le ((rad_contDiff hν).continuous.comp (by fun_prop)) continuous_const
    continuous_norm continuous_const fun x hx => ?_
  rw [hx, div_mul_cancel₀ _ (by positivity), h0]

lemma mode_eq_zero (hr : 0 < r) (h0 : rad d z = 0) {x : Space d} (hx : r ≤ ‖x‖) :
    mode d z r x = 0 := by
  rw [mode]
  split_ifs with h
  · rw [le_antisymm h hx, div_mul_cancel₀ _ (by positivity), h0]
  · rfl

lemma mode_pos (hz : 0 < z) (hr : 0 < r) (hpos : ∀ s, 0 ≤ s → s < z → 0 < rad d s) {x : Space d}
    (hx : ‖x‖ < r) : 0 < mode d z r x := by
  rw [mode, ite_eq_left hx.le]
  refine hpos _ (by positivity) ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (by gcongr) hz

lemma mode_eventuallyEq {x : Space d} (hx : ‖x‖ < r) :
    mode d z r =ᶠ[nhds x] fun x => rad d (z / r ^ 2 * ‖x‖ ^ 2) := by
  filter_upwards [continuous_norm.continuousAt.eventually_lt_const hx] with y hy
  rw [mode, ite_eq_left (le_of_lt hy)]

lemma mode_contDiffAt (hd : 1 ≤ d) {x : Space d} (hx : ‖x‖ < r) : ContDiffAt ℝ 2 (mode d z r) x := by
  have hν : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h : ContDiff ℝ ∞ fun x : Space d => rad d (z / r ^ 2 * ‖x‖ ^ 2) :=
    contDiff_radial (scaled_contDiff hν (z / r ^ 2))
  exact ((h.of_le (by simp)).contDiffAt).congr_of_eventuallyEq (mode_eventuallyEq hx)

lemma mode_laplacian (hd : 1 ≤ d) {x : Space d} (hx : ‖x‖ < r) :
    (Δ (mode d z r)) x = -(z / r ^ 2) * mode d z r x := by
  have hν : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [(InnerProductSpace.laplacian_congr_nhds (mode_eventuallyEq hx)).eq_of_nhds,
    laplacian_radial (scaled_contDiff hν (z / r ^ 2)) (scaled_deriv hν _) (scaled1_deriv hν _), mode,
    ite_eq_left hx.le]
  linear_combination scaled_ode hν (z / r ^ 2) (‖x‖ ^ 2)

lemma mode_mass_pos (hd : 1 ≤ d) (hz : 0 < z) (hr : 0 < r) (h0 : rad d z = 0)
    (hpos : ∀ s, 0 ≤ s → s < z → 0 < rad d s) : 0 < ∫ x, mode d z r x ^ 2 := by
  refine ((mode_continuous hd hr h0).pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.intro (isCompact_closedBall (0 : Space d) r) fun x hx => ?_)
    (fun x => sq_nonneg _) (x := 0) (pow_ne_zero 2 (mode_pos hz hr hpos (by simpa using hr)).ne')
  rw [mem_closedBall_zero_iff, not_le] at hx
  rw [mode_eq_zero hr h0 hx.le, zero_pow two_ne_zero]

end Mode

/-- The ground mode exists in every dimension. -/
theorem exists_mode (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) : ∃ φ : Space d → ℝ, IsGroundMode r φ := by
  obtain ⟨z, hz, h0, hpos⟩ := exists_first_zero hd
  have hI := mode_mass_pos hd hz hr h0 hpos
  set I := ∫ x, mode d z r x ^ 2 with hIdef
  have hc : 0 < (√I)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hI)
  have heig : dirichletEig 1 (Metric.ball (0 : Space d) r) = z / r ^ 2 := by
    rw [ball_scaling d hd 1 le_rfl r hr, eig_eq_zero hd hz h0 hpos]
  refine ⟨(√I)⁻¹ • mode d z r, (mode_continuous hd hr h0).const_smul (√I)⁻¹, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · exact mul_pos hc (mode_pos hz hr hpos (mem_ball_zero_iff.1 hx))
  · rw [Pi.smul_apply, mode_eq_zero hr h0 (not_lt.1 fun h => hx (mem_ball_zero_iff.2 h)), smul_zero]
  · exact ((mode_contDiffAt hd (mem_ball_zero_iff.1 hx)).const_smul (√I)⁻¹).contDiffWithinAt
  · have hx' := mem_ball_zero_iff.1 hx
    rw [InnerProductSpace.laplacian_smul _ (mode_contDiffAt hd hx'), mode_laplacian hd hx', heig]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [integral_const_mul, ← hIdef, inv_pow, Real.sq_sqrt hI.le, inv_mul_cancel₀ hI.ne']

end GroundMode

/-- The positive normalized ground mode exists. -/
theorem ground_mode_exists (d : ℕ) (hd : d = 2 ∨ d = 3) (r : ℝ) (hr : 0 < r) :
    ∃ φ : Space d → ℝ, IsGroundMode r φ :=
  GroundMode.exists_mode (by omega) hr

end HubbardCoexistence.Phys
