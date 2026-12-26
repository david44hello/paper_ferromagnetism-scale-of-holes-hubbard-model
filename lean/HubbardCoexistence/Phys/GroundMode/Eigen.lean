-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.FreeDomain
public import HubbardCoexistence.Phys.GroundMode.Series
public import HubbardCoexistence.Phys.BindingGap.Cutoff
import Mathlib

/-! # The first Dirichlet eigenvalue of the unit ball is the first zero of the radial profile -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.GroundMode

open scoped BigOperators ContDiff Topology
open MeasureTheory Filter BindingGap

variable {d : ℕ}

/-! ### Dilated profiles -/

lemma scaled_deriv {ν : ℝ} (hν : 1 ≤ ν) (μ s : ℝ) :
    HasDerivAt (fun s => rad ν (μ * s)) (μ * rad1 ν (μ * s)) s := by
  have h := (rad_deriv hν (μ * s)).comp s ((hasDerivAt_id s).const_mul μ)
  exact h.congr_deriv (by ring)

lemma scaled1_deriv {ν : ℝ} (hν : 1 ≤ ν) (μ s : ℝ) :
    HasDerivAt (fun s => μ * rad1 ν (μ * s)) (μ ^ 2 * rad2 ν (μ * s)) s := by
  have h := ((rad1_deriv hν (μ * s)).comp s ((hasDerivAt_id s).const_mul μ)).const_mul μ
  exact h.congr_deriv (by ring)

lemma scaled_contDiff {ν : ℝ} (hν : 1 ≤ ν) (μ : ℝ) : ContDiff ℝ ∞ fun s => rad ν (μ * s) :=
  (rad_contDiff hν).comp (contDiff_const.mul contDiff_id)

lemma scaled1_contDiff {ν : ℝ} (hν : 1 ≤ ν) (μ : ℝ) : ContDiff ℝ ∞ fun s => μ * rad1 ν (μ * s) :=
  contDiff_const.mul ((rad1_contDiff hν).comp (contDiff_const.mul contDiff_id))

lemma scaled_ode {ν : ℝ} (hν : 1 ≤ ν) (μ s : ℝ) :
    4 * s * (μ ^ 2 * rad2 ν (μ * s)) + 2 * ν * (μ * rad1 ν (μ * s)) + μ * rad ν (μ * s) = 0 := by
  linear_combination μ * rad_ode hν (μ * s)

/-- Positivity of the profile up to `μ` bounds the first eigenvalue from below by `μ`. -/
lemma le_eig_of_pos (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 ≤ μ)
    (hpos : ∀ s, 0 ≤ s → s ≤ μ → 0 < rad d s) :
    μ ≤ dirichletEig 1 (Metric.ball (0 : Space d) 1) := by
  have hν : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine le_eig_one (ball_eig_pos d hd 1 le_rfl) fun u hu => ?_
  exact supersolution_bound (scaled_contDiff hν μ) (scaled1_contDiff hν μ) (scaled_deriv hν μ)
    (scaled1_deriv hν μ)
    (fun s h0 h1 => hpos _ (mul_nonneg hμ h0) (mul_le_of_le_one_right hμ h1))
    (fun s _ _ => (scaled_ode hν μ s).le) hu

/-- The profile has a first positive zero. -/
theorem exists_first_zero (hd : 1 ≤ d) :
    ∃ z : ℝ, 0 < z ∧ rad d z = 0 ∧ ∀ s, 0 ≤ s → s < z → 0 < rad d s := by
  have hν : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : Continuous (rad d) := (rad_contDiff hν).continuous
  have ivt : ∀ s, 0 ≤ s → rad d s ≤ 0 → ∃ t, 0 ≤ t ∧ t ≤ s ∧ rad d t = 0 := by
    intro s h0 hs
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' h0 hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (rad d s) (rad d 0) from ⟨hs, by rw [rad_zero]; exact zero_le_one⟩)
    exact ⟨t, ht.1, ht.2, ht0⟩
  set Z : Set ℝ := {s | 0 ≤ s ∧ rad d s = 0} with hZ
  have hne : Z.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hpos : ∀ s, 0 ≤ s → 0 < rad d s := fun s h0 => by
      by_contra h
      obtain ⟨t, ht, -, ht0⟩ := ivt s h0 (not_lt.1 h)
      have : t ∈ Z := ⟨ht, ht0⟩
      rw [hne] at this
      exact this
    have h := le_eig_of_pos hd (μ := dirichletEig 1 (Metric.ball (0 : Space d) 1) + 1)
      (by linarith [ball_eig_pos d hd 1 le_rfl]) fun s h0 _ => hpos s h0
    linarith
  have hbd : BddBelow Z := ⟨0, fun s hs => hs.1⟩
  have hcl : IsClosed Z :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_eq hc continuous_const)
  have hz : sInf Z ∈ Z := hcl.csInf_mem hne hbd
  refine ⟨sInf Z, lt_of_le_of_ne hz.1 fun h => ?_, hz.2, fun s h0 hs => ?_⟩
  · have := hz.2
    rw [← h, rad_zero] at this
    exact one_ne_zero this
  · by_contra h
    obtain ⟨t, ht, hts, ht0⟩ := ivt s h0 (not_lt.1 h)
    exact absurd (csInf_le hbd (show t ∈ Z from ⟨ht, ht0⟩)) (not_le.2 (hts.trans_lt hs))

/-! ### Radial trial functions for the first eigenvalue -/

/-- A radial profile with a one-dimensional inequality bounds the first eigenvalue. -/
theorem eig_one_le [NeZero d] {Q Q1 : ℝ → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (h1 : ∀ s, HasDerivAt Q (Q1 s) s) {ρ : ℝ} (hρ : ρ < 1) (hz : ∀ s, ρ < s → Q s = 0)
    (hQ0 : Q 0 ≠ 0) {ν : ℝ}
    (hA : 0 ≤ ∫ y in (0 : ℝ)..1, y ^ (d - 1) *
      (ν * Q (y ^ 2) ^ 2 - 4 * y ^ 2 * Q1 (y ^ 2) ^ 2)) :
    dirichletEig 1 (Metric.ball (0 : Space d) 1) ≤ ν := by
  have hz1 : ∀ s, ρ < s → Q1 s = 0 := fun s hs => by
    have h : Q =ᶠ[nhds s] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hs] with r hr using hz r hr
    exact ((h1 s).congr_of_eventuallyEq h.symm).unique (hasDerivAt_const s (0 : ℝ))
  have hρ1 : ∀ y : ℝ, 1 < y → ρ < y ^ 2 := fun y hy => by nlinarith
  have pA : 0 ≤ ∫ x : Space d, (ν * Q (‖x‖ ^ 2) ^ 2 - 4 * ‖x‖ ^ 2 * Q1 (‖x‖ ^ 2) ^ 2) :=
    integral_radial_nonneg (fun y => ν * Q (y ^ 2) ^ 2 - 4 * y ^ 2 * Q1 (y ^ 2) ^ 2)
      (fun y hy => by simp [hz _ (hρ1 y hy), hz1 _ (hρ1 y hy)]) hA
  set i : Fin d := 0
  have hne : trialFun Q i 1 0 ≠ 0 := fun h => hQ0 (by
    have := congrFun h 0
    simpa [trialFun] using this)
  have hW : ∀ w ∈ Submodule.span ℝ {trialFun Q i 1 0}, ∃ c : ℝ, w = trialFun Q i c 0 := by
    intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact ⟨c, by ext x; simp [trialFun]⟩
  refine eig_le_of_trial le_rfl (Submodule.span ℝ {trialFun Q i 1 0}) (finrank_span_singleton hne)
    ?_ ?_
  · intro w hw
    obtain ⟨c, rfl⟩ := hW w hw
    exact trialFun_isTest hQ hρ hz i _ _
  · intro w hw
    obtain ⟨c, rfl⟩ := hW w hw
    have ht : IsTest (Metric.ball 0 1) (trialFun Q i c 0) := trialFun_isTest hQ hρ hz i _ _
    have key : ν * l2Mass (trialFun Q i c 0) - dirichletEnergy (trialFun Q i c 0) =
        c ^ 2 * ∫ x : Space d, (ν * Q (‖x‖ ^ 2) ^ 2 - 4 * ‖x‖ ^ 2 * Q1 (‖x‖ ^ 2) ^ 2) := by
      rw [l2Mass, dirichletEnergy, ← integral_const_mul, ← integral_const_mul,
        ← integral_sub ((integrable_mass ht.1 ht.2.1).const_mul ν) (integrable_energy ht.1 ht.2.1)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [trialFun_grad h1, trialFun]
      ring
    nlinarith [mul_nonneg (sq_nonneg c) pA]

/-! ### Smooth truncation of a profile that vanishes at one -/

/-- The profile `f`, set to zero near `s = 1` by a smooth transition on the scale `1/n`. -/
def trunc (f : ℝ → ℝ) (n : ℕ) (s : ℝ) : ℝ := Real.smoothTransition (n * (1 - s) - 1) * f s

/-- The derivative of `trunc`. -/
def trunc' (f f1 : ℝ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  Real.smoothTransition (n * (1 - s) - 1) * f1 s -
    n * deriv Real.smoothTransition (n * (1 - s) - 1) * f s

lemma trunc_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) : ContDiff ℝ ∞ (trunc f n) := by
  have h : ContDiff ℝ ∞ (fun s : ℝ => (n : ℝ) * (1 - s) - 1) := by fun_prop
  exact (Real.smoothTransition.contDiff.comp h).mul hf

lemma trunc_hasDerivAt {f f1 : ℝ → ℝ} (h : ∀ s, HasDerivAt f (f1 s) s) (n : ℕ) (s : ℝ) :
    HasDerivAt (trunc f n) (trunc' f f1 n s) s := by
  have h0 : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub 1
  have h1 : HasDerivAt (fun s : ℝ => (n : ℝ) * (1 - s) - 1) (n * (-1)) s :=
    (h0.const_mul _).sub_const 1
  have h2 := ((smooth_hasDerivAt (n * (1 - s) - 1)).comp s h1).mul (h s)
  refine h2.congr_deriv ?_
  simp only [trunc', Function.comp]
  ring

lemma trunc'_continuous {f f1 : ℝ → ℝ} (hf : Continuous f) (hf1 : Continuous f1) (n : ℕ) :
    Continuous (trunc' f f1 n) := by
  have h1 : Continuous fun s : ℝ => Real.smoothTransition (n * (1 - s) - 1) :=
    Real.smoothTransition.continuous.comp (by fun_prop)
  have h2 : Continuous fun s : ℝ => deriv Real.smoothTransition (n * (1 - s) - 1) :=
    smooth_deriv_continuous.comp (by fun_prop)
  unfold trunc'
  fun_prop

lemma trunc_eq_zero (f : ℝ → ℝ) {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 1 - 1 / (n : ℝ) < s) :
    trunc f n s = 0 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have : (n : ℝ) * (1 - s) - 1 ≤ 0 := by
    have h : 1 - s < 1 / n := by linarith
    rw [lt_div_iff₀ hn'] at h
    linarith
  rw [trunc, Real.smoothTransition.zero_of_nonpos this, zero_mul]

/-- Below `s = 1` the truncation is eventually inactive. -/
lemma trunc_eventually (f f1 : ℝ → ℝ) {s : ℝ} (hs : s < 1) :
    ∀ᶠ n : ℕ in atTop, trunc f n s = f s ∧ trunc' f f1 n s = f1 s := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (1 - s))
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : 1 < (n : ℝ) * (1 - s) - 1 := by
    have h2 : 2 / (1 - s) < n := hN.trans_le (Nat.cast_le.2 hn)
    rw [div_lt_iff₀ (by linarith)] at h2
    linarith
  rw [trunc, trunc', Real.smoothTransition.one_of_one_le h1.le, smooth_deriv_eq_zero h1]
  constructor <;> ring

lemma trunc_bounded {f f1 : ℝ → ℝ} (h : ∀ s, HasDerivAt f (f1 s) s) (hf1 : Continuous f1)
    (h1 : f 1 = 0) :
    ∃ M : ℝ, ∀ (n : ℕ) (s : ℝ), 0 ≤ s → s ≤ 1 → |trunc f n s| ≤ M ∧ |trunc' f f1 n s| ≤ M := by
  obtain ⟨K, hK⟩ := smooth_deriv_bound
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := f1) hf1.continuousOn
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 ⟨le_rfl, zero_le_one⟩)
  have hlip : ∀ s, 0 ≤ s → s ≤ 1 → |f s| ≤ L * (1 - s) := by
    intro s h0 hs1
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (h y).hasDerivWithinAt) hL (x := 1) (y := s) ⟨zero_le_one, le_rfl⟩ ⟨h0, hs1⟩
    rw [h1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s)] at this
    exact this
  have hS : ∀ x, |Real.smoothTransition x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]; exact Real.smoothTransition.le_one x
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 le_rfl)
  refine ⟨L + K * L, fun n s hs0 hs1 => ⟨?_, ?_⟩⟩
  · rw [trunc, abs_mul]
    have h2 : |f s| ≤ L := (hlip s hs0 hs1).trans (mul_le_of_le_one_right hL0 (by linarith))
    exact ((mul_le_of_le_one_left (abs_nonneg _) (hS _)).trans h2).trans
      (le_add_of_nonneg_right (mul_nonneg hK0 hL0))
  · rw [trunc']
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hS _)).trans (hL s ⟨hs0, hs1⟩)
    · have hK' := hK (n * (1 - s)) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      rw [abs_mul]
      calc _ ≤ |(n : ℝ) * deriv Real.smoothTransition (n * (1 - s) - 1)| * (L * (1 - s)) :=
            mul_le_mul_of_nonneg_left (hlip s hs0 hs1) (abs_nonneg _)
        _ = |(n : ℝ) * (1 - s) * deriv Real.smoothTransition (n * (1 - s) - 1)| * L := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s)]; ring
        _ ≤ K * L := mul_le_mul_of_nonneg_right hK' hL0

/-- Removing the truncation in a one-dimensional integral. -/
lemma trunc_tendsto {f f1 : ℝ → ℝ} (h : ∀ s, HasDerivAt f (f1 s) s) (hf : ContDiff ℝ ∞ f)
    (hf1 : Continuous f1) (h1 : f 1 = 0) {F : ℝ × ℝ × ℝ → ℝ} (hF : Continuous F) :
    Tendsto (fun n : ℕ => ∫ y in (0 : ℝ)..1, F (y, trunc f n (y ^ 2), trunc' f f1 n (y ^ 2))) atTop
      (𝓝 (∫ y in (0 : ℝ)..1, F (y, f (y ^ 2), f1 (y ^ 2)))) := by
  obtain ⟨M, hM⟩ := trunc_bounded h hf1 h1
  obtain ⟨K, hK⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    ((isCompact_Icc (a := -M) (b := M)).prod
      (isCompact_Icc (a := -M) (b := M)))).exists_bound_of_continuousOn hF.continuousOn
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => K) ?_ ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun n => Continuous.aestronglyMeasurable ?_
    have h2 : Continuous (trunc f n) := (trunc_contDiff hf n).continuous
    have h3 : Continuous (trunc' f f1 n) := trunc'_continuous hf.continuous hf1 n
    fun_prop
  · refine Eventually.of_forall fun n => Eventually.of_forall fun y hy => ?_
    rw [Set.uIoc_of_le zero_le_one] at hy
    have h := hM n (y ^ 2) (sq_nonneg _) (by nlinarith [hy.1, hy.2])
    exact hK _ ⟨⟨hy.1.le, hy.2⟩, abs_le.1 h.1, abs_le.1 h.2⟩
  · have h1 : ∀ᵐ y : ℝ, y ≠ 1 := compl_mem_ae_iff.2 (measure_singleton 1)
    filter_upwards [h1] with y hy1 hy
    rw [Set.uIoc_of_le zero_le_one] at hy
    have hy2 : y < 1 := lt_of_le_of_ne hy.2 hy1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [trunc_eventually f f1 (s := y ^ 2) (by nlinarith [hy.1])] with n hn
    rw [hn.1, hn.2]

/-! ### The first eigenvalue -/

/-- The virial identity on the unit ball, in one variable. -/
lemma integral_ode (hd : 1 ≤ d) {f f1 f2 : ℝ → ℝ} {z : ℝ} (h1 : ∀ s, HasDerivAt f (f1 s) s)
    (h2 : ∀ s, HasDerivAt f1 (f2 s) s) (hode : ∀ s, 4 * s * f2 s + 2 * d * f1 s + z * f s = 0)
    (hf : f 1 = 0) :
    ∫ y in (0 : ℝ)..1, y ^ (d - 1) * (z * f (y ^ 2) ^ 2 - 4 * y ^ 2 * f1 (y ^ 2) ^ 2) = 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun s => (h1 s).continuousAt
  have hc1 : Continuous f1 := continuous_iff_continuousAt.2 fun s => (h2 s).continuousAt
  have hD : ∀ y : ℝ, HasDerivAt (fun y : ℝ => -(y ^ d * (2 * f (y ^ 2) * f1 (y ^ 2))))
      (y ^ (d - 1) * (z * f (y ^ 2) ^ 2 - 4 * y ^ 2 * f1 (y ^ 2) ^ 2)) y := by
    intro y
    have e1 := (h1 (y ^ 2)).comp y (hasDerivAt_pow 2 y)
    have e2 := (h2 (y ^ 2)).comp y (hasDerivAt_pow 2 y)
    have h := ((hasDerivAt_pow d y).mul ((e1.const_mul 2).mul e2)).neg
    refine h.congr_deriv ?_
    have hp : y ^ d = y ^ (d - 1) * y := by rw [← pow_succ, Nat.sub_add_cancel hd]
    simp only [Function.comp, Pi.mul_apply]
    rw [hp]
    push_cast
    linear_combination (-(y ^ (d - 1) * f (y ^ 2))) * hode (y ^ 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hD y)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have : (0 : ℝ) ^ d = 0 := zero_pow (by omega)
  simp [hf, this]

/-- A smooth profile that solves the radial equation and vanishes at one bounds the first eigenvalue
from above. -/
lemma eig_le_of_ode (hd : 1 ≤ d) {f f1 f2 : ℝ → ℝ} {z : ℝ} (hs : ContDiff ℝ ∞ f)
    (h1 : ∀ s, HasDerivAt f (f1 s) s) (h2 : ∀ s, HasDerivAt f1 (f2 s) s)
    (hode : ∀ s, 4 * s * f2 s + 2 * d * f1 s + z * f s = 0) (hf : f 1 = 0) (hf0 : f 0 ≠ 0) :
    dirichletEig 1 (Metric.ball (0 : Space d) 1) ≤ z := by
  have : NeZero d := ⟨by omega⟩
  have hc : Continuous f := hs.continuous
  have hc1 : Continuous f1 := continuous_iff_continuousAt.2 fun s => (h2 s).continuousAt
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have t := trunc_tendsto h1 hs hc1 hf (F := fun p : ℝ × ℝ × ℝ =>
    p.1 ^ (d - 1) * ((z + ε) * p.2.1 ^ 2 - 4 * p.1 ^ 2 * p.2.2 ^ 2)) (by fun_prop)
  have hpos : 0 < ∫ y in (0 : ℝ)..1, y ^ (d - 1) * ((z + ε) * f (y ^ 2) ^ 2 -
      4 * y ^ 2 * f1 (y ^ 2) ^ 2) := by
    have e : ∀ y : ℝ, y ^ (d - 1) * ((z + ε) * f (y ^ 2) ^ 2 - 4 * y ^ 2 * f1 (y ^ 2) ^ 2) =
        y ^ (d - 1) * (z * f (y ^ 2) ^ 2 - 4 * y ^ 2 * f1 (y ^ 2) ^ 2) +
          ε * (y ^ (d - 1) * f (y ^ 2) ^ 2) := fun y => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_ode hd h1 h2 hode hf, zero_add,
      intervalIntegral.integral_const_mul]
    refine mul_pos hε ?_
    -- the integrand is continuous, nonnegative and positive near zero
    obtain ⟨δ, hδ, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, |y| < δ → f (y ^ 2) ≠ 0 := by
      have hc' : ContinuousAt (fun y : ℝ => f (y ^ 2)) 0 := by fun_prop
      have hne := hc'.eventually_ne (y := 0) (by simpa using hf0)
      obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hne
      exact ⟨δ, hδ, fun y hy => h (by simpa using hy)⟩
    refine intervalIntegral.integral_pos zero_lt_one (by fun_prop)
      (fun y hy => mul_nonneg (pow_nonneg hy.1.le _) (sq_nonneg _))
      ⟨min (δ / 2) 1, ⟨by positivity, min_le_right _ _⟩, ?_⟩
    have h0 : 0 < min (δ / 2) 1 := by positivity
    refine mul_pos (pow_pos h0 _) (sq_pos_of_ne_zero ?_)
    refine hδ1 _ ?_
    rw [abs_of_pos h0]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨n, hn, hn1⟩ := ((t.eventually (lt_mem_nhds hpos)).and (eventually_ge_atTop 2)).exists
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn1
  refine eig_one_le (Q := trunc f n) (Q1 := trunc' f f1 n) (ρ := 1 - 1 / (n : ℝ))
    (trunc_contDiff hs n) (trunc_hasDerivAt h1 n) ?_
    (fun s hs => trunc_eq_zero f (by omega) hs) ?_ hn.le
  · have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  · rw [trunc, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
    exact hf0

/-- The first zero of the profile is the first Dirichlet eigenvalue of the unit ball. -/
theorem eig_eq_zero (hd : 1 ≤ d) {z : ℝ} (hz : 0 < z) (h0 : rad d z = 0)
    (hpos : ∀ s, 0 ≤ s → s < z → 0 < rad d s) :
    dirichletEig 1 (Metric.ball (0 : Space d) 1) = z := by
  have hν : (1 : ℝ) ≤ d := by exact_mod_cast hd
  apply le_antisymm
  · refine eig_le_of_ode hd (scaled_contDiff hν z) (scaled_deriv hν z) (scaled1_deriv hν z)
      (scaled_ode hν z) (by simpa using h0) ?_
    simp [rad_zero]
  · refine le_of_forall_lt fun μ hμ => ?_
    have h1 : max ((μ + z) / 2) 0 < z := max_lt (by linarith) hz
    have h2 := le_eig_of_pos hd (le_max_right ((μ + z) / 2) 0) fun s hs hsm =>
      hpos s hs (hsm.trans_lt h1)
    linarith [le_max_left ((μ + z) / 2) 0]

end HubbardCoexistence.Phys.GroundMode
