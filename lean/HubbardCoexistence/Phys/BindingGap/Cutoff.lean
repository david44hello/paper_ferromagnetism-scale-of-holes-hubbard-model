-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.BindingGap.Trial
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib

/-! # Smooth cutoff of a profile that vanishes on the unit sphere -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.BindingGap

open scoped BigOperators ContDiff Topology
open MeasureTheory Filter

variable {d : ℕ}

/-- The profile `(1 - s) p(s)`, set to zero near `s = 1` by a smooth transition on the scale `1/n`. -/
def cut (p : ℝ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  Real.smoothTransition (n * (1 - s) - 1) * ((1 - s) * p s)

/-- The derivative of `cut`. -/
def cut' (p p1 : ℝ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  Real.smoothTransition (n * (1 - s) - 1) * ((1 - s) * p1 s - p s) -
    (n * (1 - s)) * deriv Real.smoothTransition (n * (1 - s) - 1) * p s

lemma smooth_deriv_continuous : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl

lemma smooth_hasDerivAt (x : ℝ) :
    HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) x).hasDerivAt

lemma smooth_deriv_eq_zero {x : ℝ} (hx : 1 < x) : deriv Real.smoothTransition x = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using Real.smoothTransition.one_of_one_le (le_of_lt hy)
  rw [h.deriv_eq, deriv_const]

/-- `t S'(t-1)` is bounded for `t ≥ 0`. -/
lemma smooth_deriv_bound : ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t →
    |t * deriv Real.smoothTransition (t - 1)| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (f := fun t : ℝ => t * deriv Real.smoothTransition (t - 1))
    (continuous_id.mul (smooth_deriv_continuous.comp (by fun_prop))).continuousOn
  refine ⟨K, fun t ht => ?_⟩
  by_cases h : t ≤ 2
  · simpa using hK t ⟨ht, h⟩
  · rw [smooth_deriv_eq_zero (by linarith), mul_zero, abs_zero]
    exact (norm_nonneg _).trans (hK 0 ⟨le_rfl, zero_le_two⟩)

lemma cut_contDiff {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (n : ℕ) : ContDiff ℝ ∞ (cut p n) := by
  have h : ContDiff ℝ ∞ (fun s : ℝ => (n : ℝ) * (1 - s) - 1) := by fun_prop
  exact (Real.smoothTransition.contDiff.comp h).mul ((contDiff_const.sub contDiff_id).mul hp)

lemma cut_hasDerivAt {p p1 : ℝ → ℝ} (h : ∀ s, HasDerivAt p (p1 s) s) (n : ℕ) (s : ℝ) :
    HasDerivAt (cut p n) (cut' p p1 n s) s := by
  have h0 : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub 1
  have h1 : HasDerivAt (fun s : ℝ => (n : ℝ) * (1 - s) - 1) (n * (-1)) s :=
    (h0.const_mul _).sub_const 1
  have h2 := ((smooth_hasDerivAt (n * (1 - s) - 1)).comp s h1).mul (h0.mul (h s))
  refine h2.congr_deriv ?_
  simp only [cut', Function.comp, Pi.mul_apply]
  ring

lemma cut'_continuous {p p1 : ℝ → ℝ} (hp : Continuous p) (hp1 : Continuous p1) (n : ℕ) :
    Continuous (cut' p p1 n) := by
  have h1 : Continuous fun s : ℝ => Real.smoothTransition (n * (1 - s) - 1) :=
    Real.smoothTransition.continuous.comp (by fun_prop)
  have h2 : Continuous fun s : ℝ => deriv Real.smoothTransition (n * (1 - s) - 1) :=
    smooth_deriv_continuous.comp (by fun_prop)
  unfold cut'
  fun_prop

lemma cut_eq_zero (p : ℝ → ℝ) {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 1 - 1 / (n : ℝ) < s) :
    cut p n s = 0 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have : (n : ℝ) * (1 - s) - 1 ≤ 0 := by
    have h : 1 - s < 1 / n := by linarith
    rw [lt_div_iff₀ hn'] at h
    linarith
  rw [cut, Real.smoothTransition.zero_of_nonpos this, zero_mul]

/-- Below the sphere the cutoff is eventually inactive. -/
lemma cut_eventually (p p1 : ℝ → ℝ) {s : ℝ} (hs : s < 1) :
    ∀ᶠ n : ℕ in atTop, cut p n s = (1 - s) * p s ∧ cut' p p1 n s = (1 - s) * p1 s - p s := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (1 - s))
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : 1 < (n : ℝ) * (1 - s) - 1 := by
    have h2 : 2 / (1 - s) < n := hN.trans_le (Nat.cast_le.2 hn)
    rw [div_lt_iff₀ (by linarith)] at h2
    linarith
  rw [cut, cut', Real.smoothTransition.one_of_one_le h1.le, smooth_deriv_eq_zero h1]
  constructor <;> ring

lemma cut_bounded {p p1 : ℝ → ℝ} (hp : Continuous p) (hp1 : Continuous p1) :
    ∃ M : ℝ, ∀ (n : ℕ) (s : ℝ), 0 ≤ s → s ≤ 1 → |cut p n s| ≤ M ∧ |cut' p p1 n s| ≤ M := by
  obtain ⟨K, hK⟩ := smooth_deriv_bound
  obtain ⟨M1, h1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun s : ℝ => (1 - s) * p s) (by fun_prop)
  obtain ⟨M2, h2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun s : ℝ => (1 - s) * p1 s - p s) (by fun_prop)
  obtain ⟨M3, h3⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := p) hp.continuousOn
  have hS : ∀ x, |Real.smoothTransition x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]; exact Real.smoothTransition.le_one x
  refine ⟨max M1 (M2 + K * M3), fun n s hs0 hs1 => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (le_max_left _ _)
    rw [cut, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hS _)).trans (h1 s ⟨hs0, hs1⟩)
  · refine le_trans ?_ (le_max_right _ _)
    rw [cut']
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hS _)).trans (h2 s ⟨hs0, hs1⟩)
    · rw [abs_mul]
      have hK' := hK (n * (1 - s)) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      exact mul_le_mul hK' (h3 s ⟨hs0, hs1⟩) (abs_nonneg _) ((abs_nonneg _).trans hK')

/-- Removing the cutoff in a one-dimensional integral. -/
lemma cut_tendsto {p p1 : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hp1 : Continuous p1)
    {F : ℝ × ℝ × ℝ → ℝ} (hF : Continuous F) :
    Tendsto (fun n : ℕ => ∫ y in (0 : ℝ)..1, F (y, cut p n (y ^ 2), cut' p p1 n (y ^ 2))) atTop
      (𝓝 (∫ y in (0 : ℝ)..1,
        F (y, (1 - y ^ 2) * p (y ^ 2), (1 - y ^ 2) * p1 (y ^ 2) - p (y ^ 2)))) := by
  obtain ⟨M, hM⟩ := cut_bounded hp.continuous hp1
  obtain ⟨K, hK⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    ((isCompact_Icc (a := -M) (b := M)).prod
      (isCompact_Icc (a := -M) (b := M)))).exists_bound_of_continuousOn hF.continuousOn
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => K) ?_ ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun n => Continuous.aestronglyMeasurable ?_
    have h1 : Continuous (cut p n) := (cut_contDiff hp n).continuous
    have h2 : Continuous (cut' p p1 n) := cut'_continuous hp.continuous hp1 n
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
    filter_upwards [cut_eventually p p1 (s := y ^ 2) (by nlinarith [hy.1])] with n hn
    rw [hn.1, hn.2]

/-- A profile `(1 - s) p(s)` with two strict one-dimensional inequalities bounds the second
eigenvalue of the unit ball. -/
theorem eig_two_le_profile [NeZero d] {p p1 : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hp1 : Continuous p1)
    (h : ∀ s, HasDerivAt p (p1 s) s) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (hpt : p (t ^ 2) ≠ 0) {ν : ℝ}
    (hA : 0 < ∫ y in (0 : ℝ)..1, y ^ (d - 1) * (ν * ((1 - y ^ 2) * p (y ^ 2)) ^ 2 -
      4 * y ^ 2 * ((1 - y ^ 2) * p1 (y ^ 2) - p (y ^ 2)) ^ 2))
    (hB : 0 < ∫ y in (0 : ℝ)..1, y ^ (d - 1) * (ν * y ^ 2 * ((1 - y ^ 2) * p (y ^ 2)) ^ 2 -
      d * ((1 - y ^ 2) * p (y ^ 2)) ^ 2 -
      4 * y ^ 2 * ((1 - y ^ 2) * p (y ^ 2)) * ((1 - y ^ 2) * p1 (y ^ 2) - p (y ^ 2)) -
        4 * (y ^ 2) ^ 2 * ((1 - y ^ 2) * p1 (y ^ 2) - p (y ^ 2)) ^ 2)) :
    dirichletEig 2 (Metric.ball (0 : Space d) 1) ≤ ν := by
  have tA := cut_tendsto (p := p) (p1 := p1) hp hp1 (F := fun z : ℝ × ℝ × ℝ =>
    z.1 ^ (d - 1) * (ν * z.2.1 ^ 2 - 4 * z.1 ^ 2 * z.2.2 ^ 2)) (by fun_prop)
  have tB := cut_tendsto (p := p) (p1 := p1) hp hp1 (F := fun z : ℝ × ℝ × ℝ =>
    z.1 ^ (d - 1) * (ν * z.1 ^ 2 * z.2.1 ^ 2 - d * z.2.1 ^ 2 - 4 * z.1 ^ 2 * z.2.1 * z.2.2 -
      4 * (z.1 ^ 2) ^ 2 * z.2.2 ^ 2)) (by fun_prop)
  have ht2 : t ^ 2 < 1 := by nlinarith
  obtain ⟨n, hnA, hnB, hnt, hn⟩ := ((tA.eventually (lt_mem_nhds hA)).and
    ((tB.eventually (lt_mem_nhds hB)).and ((cut_eventually p p1 ht2).and
      (eventually_gt_atTop 0)))).exists
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine eig_two_le (Q := cut p n) (Q1 := cut' p p1 n) (ρ := 1 - 1 / (n : ℝ)) (t := t)
    (cut_contDiff hp n) (cut'_continuous hp.continuous hp1 n) (cut_hasDerivAt h n) ?_
    (fun s hs => cut_eq_zero p hn hs) ht ?_ hnA.le hnB.le
  · have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  · rw [hnt.1]
    exact mul_ne_zero (by linarith) hpt

end HubbardCoexistence.Phys.BindingGap
