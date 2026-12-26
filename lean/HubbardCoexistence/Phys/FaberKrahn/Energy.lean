-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.FaberKrahn.SupConv
import Mathlib

/-! # Dirichlet energy and sup-convolution -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.FaberKrahn

open MeasureTheory Filter Topology
open scoped NNReal ContDiff

variable {d : ℕ}

namespace Energy

/-! ### Pointwise bounds for the sup-convolution -/

/-- Every competitor is a lower bound for the sup-convolution of a function that is bounded above. -/
theorem le_supConv {g : Space d → ℝ} {C : ℝ} (hC : ∀ x, g x ≤ C) {ε : ℝ} (hε : 0 < ε) (x y : Space d) :
    g y - ‖x - y‖ ^ 2 / (2 * ε) ≤ supConv ε g x := by
  refine le_ciSup (f := fun y => g y - ‖x - y‖ ^ 2 / (2 * ε)) ⟨C, ?_⟩ y
  rintro _ ⟨z, rfl⟩
  have h1 : 0 ≤ ‖x - z‖ ^ 2 / (2 * ε) := by positivity
  have h2 := hC z
  show g z - ‖x - z‖ ^ 2 / (2 * ε) ≤ C
  linarith

theorem self_le_supConv {g : Space d → ℝ} {C : ℝ} (hC : ∀ x, g x ≤ C) {ε : ℝ} (hε : 0 < ε) (x : Space d) :
    g x ≤ supConv ε g x := by
  simpa using le_supConv hC hε x x

/-- The step along a vector `v` of length `ε ‖v‖`. -/
theorem quotient_le_supConv {g : Space d → ℝ} {C : ℝ} (hC : ∀ x, g x ≤ C) {ε : ℝ} (hε : 0 < ε)
    (x v : Space d) :
    ε⁻¹ * (g (x + ε • v) - g x) - ‖v‖ ^ 2 / 2 ≤ ε⁻¹ * (supConv ε g x - g x) := by
  have h := le_supConv hC hε x (x + ε • v)
  have h1 : ‖x - (x + ε • v)‖ ^ 2 / (2 * ε) = ε * (‖v‖ ^ 2 / 2) := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
  rw [h1] at h
  have h2 : ε⁻¹ * (g (x + ε • v) - g x) - ‖v‖ ^ 2 / 2
      = ε⁻¹ * (g (x + ε • v) - ε * (‖v‖ ^ 2 / 2) - g x) := by
    field_simp
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hε.le)

/-- A continuous linear functional on Euclidean space attains its norm in the form `L v = ‖L‖ ^ 2`, `‖v‖ = ‖L‖`. -/
theorem exists_gradient (L : Space d →L[ℝ] ℝ) : ∃ v : Space d, ‖v‖ = ‖L‖ ∧ L v = ‖L‖ ^ 2 := by
  refine ⟨(InnerProductSpace.toDual ℝ (Space d)).symm L, LinearIsometryEquiv.norm_map _ _, ?_⟩
  rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]

/-- At a point of differentiability the difference quotients of the sup-convolution are at least
`‖∇g‖ ^ 2 / 2` in the limit. -/
theorem le_liminf_supConv {g : Space d → ℝ} {C : ℝ} (hC : ∀ x, g x ≤ C) {e : ℕ → ℝ} (he : ∀ n, 0 < e n)
    (he0 : Tendsto e atTop (𝓝 0)) {x : Space d} (hx : DifferentiableAt ℝ g x) :
    ENNReal.ofReal (‖fderiv ℝ g x‖ ^ 2 / 2) ≤
      liminf (fun n => ENNReal.ofReal ((e n)⁻¹ * (supConv (e n) g x - g x))) atTop := by
  obtain ⟨v, hv, hLv⟩ := exists_gradient (fderiv ℝ g x)
  have h1 : Tendsto (fun n => (e n)⁻¹ * (g (x + e n • v) - g x)) atTop (𝓝 (‖fderiv ℝ g x‖ ^ 2)) := by
    have h2 := (hx.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
    rw [hLv] at h2
    exact h2.comp (tendsto_nhdsWithin_iff.2 ⟨he0, Eventually.of_forall fun n => (he n).ne'⟩)
  have h3 : Tendsto (fun n => ENNReal.ofReal ((e n)⁻¹ * (g (x + e n • v) - g x) - ‖v‖ ^ 2 / 2)) atTop
      (𝓝 (ENNReal.ofReal (‖fderiv ℝ g x‖ ^ 2 / 2))) := by
    refine ENNReal.tendsto_ofReal ?_
    have h4 := h1.sub_const (‖v‖ ^ 2 / 2)
    rw [hv] at h4 ⊢
    convert h4 using 2
    ring
  rw [← h3.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n =>
    ENNReal.ofReal_le_ofReal (quotient_le_supConv hC (he n) x v))

/-! ### The energy bound -/

/-- The scales `1 / (n + 1 + M)`. -/
theorem exists_scales {M : ℝ} (hM : 0 ≤ M) :
    ∃ e : ℕ → ℝ, (∀ n, 0 < e n) ∧ (∀ n, e n * M < 1) ∧ Tendsto e atTop (𝓝 0) := by
  refine ⟨fun n => 1 / ((n : ℝ) + 1 + M), fun n => by positivity, fun n => ?_, ?_⟩
  · have h : (0 : ℝ) < (n : ℝ) + 1 + M := by positivity
    show 1 / ((n : ℝ) + 1 + M) * M < 1
    rw [one_div, inv_mul_lt_iff₀ h]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  · refine squeeze_zero (fun n => by positivity) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

end Energy

/-- An upper bound for the sup-convolution at small scales bounds the Dirichlet energy of a Lipschitz function. -/
theorem energy_le_of_supConv {g : Space d → ℝ} {K : ℝ≥0} (hgL : LipschitzWith K g) (hgc : HasCompactSupport g)
    {E M : ℝ} (hM : 0 ≤ M)
    (h : ∀ ε, 0 < ε → ε * M < 1 → Integrable (supConv ε g) ∧
      ∫ x, supConv ε g x ≤ (∫ x, g x) + ε / (2 * (1 - ε * M)) * E) :
    ∫ x, ‖fderiv ℝ g x‖ ^ 2 ≤ E := by
  obtain ⟨C, hC'⟩ := hgL.continuous.bounded_above_of_compact_support hgc
  have hC : ∀ x, g x ≤ C := fun x => (le_abs_self _).trans (hC' x)
  have hgi : Integrable g := hgL.continuous.integrable_of_hasCompactSupport hgc
  obtain ⟨e, he, heM, he0⟩ := Energy.exists_scales hM
  have hqi : ∀ n, Integrable fun x => (e n)⁻¹ * (supConv (e n) g x - g x) := fun n =>
    ((h (e n) (he n) (heM n)).1.sub hgi).const_mul _
  have hq0 : ∀ n x, 0 ≤ (e n)⁻¹ * (supConv (e n) g x - g x) := fun n x =>
    mul_nonneg (inv_nonneg.2 (he n).le) (sub_nonneg.2 (Energy.self_le_supConv hC (he n) x))
  have hq : ∀ n, ∫ x, (e n)⁻¹ * (supConv (e n) g x - g x) ≤ E / (2 * (1 - e n * M)) := by
    intro n
    obtain ⟨h1, h2⟩ := h (e n) (he n) (heM n)
    rw [integral_const_mul, integral_sub h1 hgi, inv_mul_le_iff₀ (he n)]
    calc _ ≤ e n / (2 * (1 - e n * M)) * E := by linarith
      _ = _ := by ring
  have hE : 0 ≤ E := by
    have h1 := (integral_nonneg (hq0 0)).trans (hq 0)
    have h2 : 0 < 2 * (1 - e 0 * M) := by linarith [heM 0]
    by_contra h3
    exact absurd h1 (not_le.2 (div_neg_of_neg_of_pos (not_le.1 h3) h2))
  have hlim : Tendsto (fun n => ENNReal.ofReal (E / (2 * (1 - e n * M)))) atTop
      (𝓝 (ENNReal.ofReal (E / 2))) := by
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun n => 2 * (1 - e n * M)) atTop (𝓝 2) := by
      simpa using ((he0.mul_const M).const_sub 1).const_mul 2
    exact tendsto_const_nhds.div h1 two_ne_zero
  have hfatou : ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ g x‖ ^ 2 / 2) ≤ ENNReal.ofReal (E / 2) := by
    calc ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ g x‖ ^ 2 / 2)
        ≤ ∫⁻ x, liminf (fun n => ENNReal.ofReal ((e n)⁻¹ * (supConv (e n) g x - g x))) atTop :=
          lintegral_mono_ae (hgL.ae_differentiableAt.mono fun x hx => Energy.le_liminf_supConv hC he he0 hx)
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal ((e n)⁻¹ * (supConv (e n) g x - g x))) atTop :=
          lintegral_liminf_le' fun n => (hqi n).1.aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun n => ENNReal.ofReal (E / (2 * (1 - e n * M)))) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          show ∫⁻ x, ENNReal.ofReal ((e n)⁻¹ * (supConv (e n) g x - g x)) ≤ _
          rw [← ofReal_integral_eq_lintegral_ofReal (hqi n) (Eventually.of_forall (hq0 n))]
          exact ENNReal.ofReal_le_ofReal (hq n)
      _ = _ := hlim.liminf_eq
  have hhalf : ∫ x, ‖fderiv ℝ g x‖ ^ 2 / 2 ≤ E / 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity)
      (((measurable_fderiv ℝ g).norm.pow_const 2).div_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hfatou
  rw [integral_div] at hhalf
  linarith

namespace Energy

/-! ### The majorant for smooth functions -/

/-- First-order Taylor expansion with a quadratic error, uniform in both points. -/
theorem exists_taylor_bound {u : Space d → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∃ C : ℝ≥0, ∀ x y, |u y - u x - fderiv ℝ u x (y - x)| ≤ C * ‖x - y‖ ^ 2 := by
  have hd : Differentiable ℝ u := hu.differentiable (by simp)
  have h1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_cast)
  obtain ⟨C, hC⟩ := h1.lipschitzWith_of_hasCompactSupport (hc.fderiv ℝ) one_ne_zero
  refine ⟨C, fun x y => ?_⟩
  have h2 := (convex_segment (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_fderiv_le' (f := u)
    (φ := fderiv ℝ u x) (C := C * ‖x - y‖) (fun z _ => hd z) (fun z hz => ?_)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  · rw [Real.norm_eq_abs, norm_sub_rev y x] at h2
    calc _ ≤ _ := h2
      _ = _ := by ring
  · refine (hC.norm_sub_le z x).trans (mul_le_mul_of_nonneg_left ?_ C.2)
    have := norm_sub_le_of_mem_segment hz
    rwa [norm_sub_rev y x] at this

/-- Maximum of a concave quadratic polynomial. -/
theorem quadratic_max {ε M p τ : ℝ} (hε : 0 < ε) (hM : ε * M < 1) :
    p * τ + M / 2 * τ ^ 2 - τ ^ 2 / (2 * ε) ≤ ε / (2 * (1 - ε * M)) * p ^ 2 := by
  have h1 : 0 < 1 - ε * M := by linarith
  have h2 : ε / (2 * (1 - ε * M)) * p ^ 2 - (p * τ + M / 2 * τ ^ 2 - τ ^ 2 / (2 * ε))
      = (ε * p - (1 - ε * M) * τ) ^ 2 / (2 * ε * (1 - ε * M)) := by
    field_simp
    ring
  have h3 : 0 ≤ (ε * p - (1 - ε * M) * τ) ^ 2 / (2 * ε * (1 - ε * M)) := by positivity
  linarith

end Energy

/-- The sup-convolution of `|u|` for a smooth function `u` with compact support. -/
theorem abs_test_majorant {u : Space d → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε, 0 < ε → ε * M < 1 → ∀ x y,
      |u y| - ‖x - y‖ ^ 2 / (2 * ε) ≤ |u x| + ε / (2 * (1 - ε * M)) * ‖fderiv ℝ u x‖ ^ 2 := by
  obtain ⟨C, hC⟩ := Energy.exists_taylor_bound hu hc
  refine ⟨2 * C, by positivity, fun ε hε hM x y => ?_⟩
  have h1 := hC x y
  have h2 : |fderiv ℝ u x (y - x)| ≤ ‖fderiv ℝ u x‖ * ‖x - y‖ := by
    rw [norm_sub_rev x y]
    exact (fderiv ℝ u x).le_opNorm (y - x)
  have h3 : |u y| ≤ |u x| + |fderiv ℝ u x (y - x)| + |u y - u x - fderiv ℝ u x (y - x)| := by
    calc |u y| = |u x + fderiv ℝ u x (y - x) + (u y - u x - fderiv ℝ u x (y - x))| := by
          congr 1; ring
      _ ≤ _ := abs_add_three _ _ _
  have h4 := Energy.quadratic_max (p := ‖fderiv ℝ u x‖) (τ := ‖x - y‖) hε hM
  linarith

end HubbardCoexistence.Phys.FaberKrahn
