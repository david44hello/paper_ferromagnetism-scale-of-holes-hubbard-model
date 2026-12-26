-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib

/-! # One-variable functions: the smooth truncation and the smooth hat -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.FreeDomain

open scoped BigOperators ContDiff
open MeasureTheory Real

/-! ### Smooth truncation -/

/-- Smooth cutoff, `0` on `[-1, 1]` and `1` outside `[-2, 2]`. -/
def cutFun (s : ℝ) : ℝ := smoothTransition (s - 1) + smoothTransition (-s - 1)

theorem cutFun_contDiff : ContDiff ℝ ∞ cutFun :=
  (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).add
    (smoothTransition.contDiff.comp (contDiff_neg.sub contDiff_const))

theorem cutFun_nonneg (s : ℝ) : 0 ≤ cutFun s :=
  add_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

theorem cutFun_le_one (s : ℝ) : cutFun s ≤ 1 := by
  unfold cutFun
  rcases le_total 0 s with h | h
  · rw [smoothTransition.zero_of_nonpos (x := -s - 1) (by linarith), add_zero]
    exact smoothTransition.le_one _
  · rw [smoothTransition.zero_of_nonpos (x := s - 1) (by linarith), zero_add]
    exact smoothTransition.le_one _

theorem cutFun_zero {s : ℝ} (hs : |s| ≤ 1) : cutFun s = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  unfold cutFun
  rw [smoothTransition.zero_of_nonpos (by linarith), smoothTransition.zero_of_nonpos (by linarith),
    add_zero]

theorem cutFun_one {s : ℝ} (hs : 2 ≤ s) : cutFun s = 1 := by
  unfold cutFun
  rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.zero_of_nonpos (by linarith),
    add_zero]

theorem cutFun_neg (s : ℝ) : cutFun (-s) = cutFun s := by
  unfold cutFun; rw [neg_neg, add_comm]

/-- Smooth truncation, `0` on `[-1, 1]`, with slope in `[0, 1]`. -/
def truncOne (s : ℝ) : ℝ := ∫ x in (0 : ℝ)..s, cutFun x

theorem truncOne_hasDerivAt (s : ℝ) : HasDerivAt truncOne (cutFun s) s :=
  intervalIntegral.integral_hasDerivAt_right (cutFun_contDiff.continuous.intervalIntegrable _ _)
    cutFun_contDiff.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    cutFun_contDiff.continuous.continuousAt

theorem truncOne_contDiff : ContDiff ℝ ∞ truncOne := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (truncOne_hasDerivAt s).differentiableAt, ?_⟩
  rw [show deriv truncOne = cutFun from funext fun s => (truncOne_hasDerivAt s).deriv]
  exact cutFun_contDiff

theorem truncOne_zero {s : ℝ} (hs : |s| ≤ 1) : truncOne s = 0 := by
  unfold truncOne
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro x hx
    apply cutFun_zero
    have : |x| ≤ |s| := by
      have := Set.abs_sub_left_of_mem_uIcc hx
      simpa using this
    exact this.trans hs

theorem truncOne_neg (s : ℝ) : truncOne (-s) = -truncOne s := by
  unfold truncOne
  have := intervalIntegral.integral_comp_neg (a := 0) (b := s) (fun x => cutFun x)
  simp only [cutFun_neg, neg_zero] at this
  rw [this, intervalIntegral.integral_symm]

theorem truncOne_ge_of_nonneg {s : ℝ} (hs : 0 ≤ s) : s - 2 ≤ truncOne s := by
  have hmono : Monotone truncOne := monotone_of_deriv_nonneg
    (fun s => (truncOne_hasDerivAt s).differentiableAt) fun s => by
      rw [(truncOne_hasDerivAt s).deriv]; exact cutFun_nonneg s
  have h0 : truncOne 0 = 0 := truncOne_zero (by simp)
  rcases le_total s 2 with h | h
  · have := hmono hs
    rw [h0] at this; linarith
  · have h2 : truncOne s = truncOne 2 + ∫ x in (2 : ℝ)..s, cutFun x := by
      unfold truncOne
      exact (intervalIntegral.integral_add_adjacent_intervals
        (cutFun_contDiff.continuous.intervalIntegrable _ _)
        (cutFun_contDiff.continuous.intervalIntegrable _ _)).symm
    have h3 : ∫ x in (2 : ℝ)..s, cutFun x = s - 2 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
      · simp
      · intro x hx
        rw [Set.uIcc_of_le h] at hx
        exact cutFun_one hx.1
    have := hmono (show (0 : ℝ) ≤ 2 by norm_num)
    rw [h0] at this
    linarith

theorem truncOne_abs_ge (s : ℝ) : |s| - 2 ≤ |truncOne s| := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h]
    exact (truncOne_ge_of_nonneg h).trans (le_abs_self _)
  · rw [abs_of_nonpos h, ← abs_neg, ← truncOne_neg]
    exact (truncOne_ge_of_nonneg (by linarith)).trans (le_abs_self _)

/-- Truncation at height `t`. -/
theorem exists_trunc {t : ℝ} (ht : 0 < t) : ∃ T : ℝ → ℝ, ContDiff ℝ ∞ T ∧
    (∀ s, |s| ≤ t → T s = 0) ∧ (∀ s, |deriv T s| ≤ 1) ∧ ∀ s, |s| - 2 * t ≤ |T s| := by
  have hd : ∀ s, HasDerivAt (fun s => t * truncOne (s / t)) (cutFun (s / t)) s := fun s => by
    have := ((truncOne_hasDerivAt (s / t)).comp s ((hasDerivAt_id s).div_const t)).const_mul t
    refine this.congr_deriv ?_
    field_simp
  refine ⟨fun s => t * truncOne (s / t), ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul (truncOne_contDiff.comp (contDiff_id.div_const t))
  · intro s hs
    dsimp only
    rw [truncOne_zero, mul_zero]
    rw [abs_div, abs_of_pos ht, div_le_one ht]; exact hs
  · intro s
    rw [(hd s).deriv, abs_of_nonneg (cutFun_nonneg _)]
    exact cutFun_le_one _
  · intro s
    dsimp only
    have := truncOne_abs_ge (s / t)
    rw [abs_div, abs_of_pos ht] at this
    rw [abs_mul, abs_of_pos ht]
    calc |s| - 2 * t = t * (|s| / t - 2) := by field_simp
      _ ≤ _ := by gcongr

/-! ### The smooth hat -/

/-- Smooth nonnegative function supported in `[-1, 1]` whose integer translates sum to one. -/
def bumpFun (s : ℝ) : ℝ := smoothTransition (s + 1) - smoothTransition s

/-- The average of `bumpFun` over the unit interval to the left. -/
def hatFun (s : ℝ) : ℝ := ∫ x in (s - 1)..s, bumpFun x

theorem bumpFun_contDiff : ContDiff ℝ ∞ bumpFun :=
  (smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub smoothTransition.contDiff

theorem bumpFun_nonneg (s : ℝ) : 0 ≤ bumpFun s :=
  sub_nonneg.2 (smoothTransition.monotone (by linarith))

theorem bumpFun_zero_left {s : ℝ} (hs : s ≤ -1) : bumpFun s = 0 := by
  unfold bumpFun
  rw [smoothTransition.zero_of_nonpos (by linarith), smoothTransition.zero_of_nonpos (by linarith),
    sub_zero]

theorem bumpFun_zero_right {s : ℝ} (hs : 1 ≤ s) : bumpFun s = 0 := by
  unfold bumpFun
  rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith),
    sub_self]

theorem bumpFun_intervalIntegrable (a b : ℝ) : IntervalIntegrable bumpFun volume a b :=
  bumpFun_contDiff.continuous.intervalIntegrable _ _

/-- Telescoping sum of translates over a run of integers. -/
theorem sum_bumpFun (s : ℝ) (a : ℤ) (n : ℕ) : ∑ k ∈ Finset.Ico a (a + n), bumpFun (s - k) =
    smoothTransition (s - a + 1) - smoothTransition (s - a - n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : Finset.Ico a (a + ((n + 1 : ℕ) : ℤ)) = insert (a + n) (Finset.Ico a (a + n)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
    rw [this, Finset.sum_insert (by simp), ih]
    unfold bumpFun
    push_cast
    have h1 : s - (a + n) + 1 = s - a - n + 1 := by ring
    have h2 : s - (a + n) = s - a - (n + 1) + 1 := by ring
    rw [h1, h2]; ring

theorem hatFun_hasDerivAt (s : ℝ) : HasDerivAt hatFun (bumpFun s - bumpFun (s - 1)) s := by
  have hF : ∀ s, HasDerivAt (fun s => ∫ x in (0 : ℝ)..s, bumpFun x) (bumpFun s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (bumpFun_intervalIntegrable _ _)
      bumpFun_contDiff.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      bumpFun_contDiff.continuous.continuousAt
  have h : hatFun = fun s => (∫ x in (0 : ℝ)..s, bumpFun x) - ∫ x in (0 : ℝ)..(s - 1), bumpFun x := by
    funext s
    unfold hatFun
    rw [intervalIntegral.integral_interval_sub_left (bumpFun_intervalIntegrable _ _)
      (bumpFun_intervalIntegrable _ _)]
  rw [h]
  have h2 := (hF (s - 1)).comp s ((hasDerivAt_id s).sub_const 1)
  exact ((hF s).sub h2).congr_deriv (by simp)

theorem hatFun_contDiff : ContDiff ℝ ∞ hatFun := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (hatFun_hasDerivAt s).differentiableAt, ?_⟩
  rw [show deriv hatFun = fun s => bumpFun s - bumpFun (s - 1) from
    funext fun s => (hatFun_hasDerivAt s).deriv]
  exact bumpFun_contDiff.sub (bumpFun_contDiff.comp (contDiff_id.sub contDiff_const))

theorem hatFun_nonneg (s : ℝ) : 0 ≤ hatFun s :=
  intervalIntegral.integral_nonneg (by linarith) fun x _ => bumpFun_nonneg x

theorem hatFun_zero_left {s : ℝ} (hs : s ≤ -1) : hatFun s = 0 := by
  unfold hatFun
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact bumpFun_zero_left (hx.2.trans hs)

theorem hatFun_zero_right {s : ℝ} (hs : 2 ≤ s) : hatFun s = 0 := by
  unfold hatFun
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact bumpFun_zero_right (by linarith [hx.1])

theorem bumpFun_hasCompactSupport : HasCompactSupport bumpFun :=
  HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx => by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    exact hx.elim (fun h => bumpFun_zero_left h.le) fun h => bumpFun_zero_right h.le

theorem hatFun_hasCompactSupport : HasCompactSupport hatFun :=
  HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 2)) fun x hx => by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    exact hx.elim (fun h => hatFun_zero_left h.le) fun h => hatFun_zero_right h.le

/-- Integer translates of the bump sum to at most one. -/
theorem sum_bumpFun_le (s : ℝ) (a : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.Ico a (a + n), bumpFun (s - k) ≤ 1 := by
  rw [sum_bumpFun]
  linarith [smoothTransition.le_one (s - a + 1), smoothTransition.nonneg (s - a - n + 1)]

theorem hatFun_shift (s : ℝ) (k : ℤ) : hatFun (s - k) = ∫ x in (s - 1)..s, bumpFun (x - k) := by
  unfold hatFun
  rw [intervalIntegral.integral_comp_sub_right (fun x => bumpFun x) (k : ℝ)]
  congr 1; ring

theorem sum_hatFun (s : ℝ) (F : Finset ℤ) :
    ∑ k ∈ F, hatFun (s - k) = ∫ x in (s - 1)..s, ∑ k ∈ F, bumpFun (x - k) := by
  simp only [hatFun_shift]
  rw [intervalIntegral.integral_finsetSum]
  intro k _
  exact (bumpFun_contDiff.continuous.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _

theorem sum_hatFun_le (s : ℝ) (a : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.Ico a (a + n), hatFun (s - k) ≤ 1 := by
  rw [sum_hatFun]
  have hc : Continuous fun x : ℝ => ∑ k ∈ Finset.Ico a (a + n), bumpFun (x - k) :=
    continuous_finsetSum _ fun k _ =>
      bumpFun_contDiff.continuous.comp (continuous_id.sub continuous_const)
  calc _ ≤ ∫ x in (s - 1)..s, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
          (by simp) fun x _ => sum_bumpFun_le x a n
    _ = 1 := by simp

/-- Exact partition of unity well inside the run of integers. -/
theorem sum_hatFun_eq {s : ℝ} {a : ℤ} {n : ℕ} (h1 : a + 1 ≤ s) (h2 : s ≤ a + n - 1) :
    ∑ k ∈ Finset.Ico a (a + n), hatFun (s - k) = 1 := by
  rw [sum_hatFun, intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
  · simp
  · intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    dsimp only
    rw [sum_bumpFun, smoothTransition.one_of_one_le (by linarith [hx.1]),
      smoothTransition.zero_of_nonpos (by linarith [hx.2]), sub_zero]

theorem integral_bumpFun : ∫ x, bumpFun x = 1 := by
  have h1 : ∫ x, bumpFun x = ∫ x in (-1 : ℝ)..1, bumpFun x := by
    symm
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    rw [Function.mem_support] at hx
    by_contra h
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at h
    exact hx (h.elim bumpFun_zero_left fun h => bumpFun_zero_right h.le)
  have h2 : ∫ x in (-1 : ℝ)..1, bumpFun x =
      (∫ x in (-1 : ℝ)..0, bumpFun x) + ∫ x in (0 : ℝ)..1, bumpFun x :=
    (intervalIntegral.integral_add_adjacent_intervals (bumpFun_intervalIntegrable _ _)
      (bumpFun_intervalIntegrable _ _)).symm
  have h3 : ∫ x in (-1 : ℝ)..0, bumpFun x = ∫ x in (0 : ℝ)..1, bumpFun (x - 1) := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => bumpFun x) (1 : ℝ)]
    norm_num
  have hc : Continuous fun x : ℝ => bumpFun (x - 1) :=
    bumpFun_contDiff.continuous.comp (continuous_id.sub continuous_const)
  rw [h1, h2, h3, ← intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    (bumpFun_intervalIntegrable _ _), intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
  · simp
  · intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    unfold bumpFun
    dsimp only
    rw [smoothTransition.one_of_one_le (x := x + 1) (by linarith [hx.1]),
      smoothTransition.zero_of_nonpos (x := x - 1) (by linarith [hx.2])]
    ring_nf

theorem integral_hatFun : ∫ x, hatFun x = 1 := by
  have hF : ∀ s, HasDerivAt (fun s => ∫ x in (0 : ℝ)..s, bumpFun x) (bumpFun s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (bumpFun_intervalIntegrable _ _)
      bumpFun_contDiff.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      bumpFun_contDiff.continuous.continuousAt
  -- `hatFun` is a sum over translates integrated over a unit interval
  have h1 : ∫ x, hatFun x = ∫ x in (-1 : ℝ)..2, hatFun x := by
    symm
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    rw [Function.mem_support] at hx
    by_contra h
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at h
    exact hx (h.elim hatFun_zero_left fun h => hatFun_zero_right h.le)
  have hci : ∀ a b, IntervalIntegrable hatFun volume a b := fun a b =>
    hatFun_contDiff.continuous.intervalIntegrable _ _
  have hc : ∀ c : ℝ, Continuous fun x : ℝ => hatFun (x - c) := fun c =>
    hatFun_contDiff.continuous.comp (continuous_id.sub continuous_const)
  have h2 : ∫ x in (-1 : ℝ)..2, hatFun x = (∫ x in (0 : ℝ)..1, hatFun (x - 1)) +
      (∫ x in (0 : ℝ)..1, hatFun x) + ∫ x in (0 : ℝ)..1, hatFun (x - (-1)) := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => hatFun x) (1 : ℝ),
      intervalIntegral.integral_comp_sub_right (fun x => hatFun x) (-1 : ℝ)]
    norm_num
    rw [intervalIntegral.integral_add_adjacent_intervals (hci _ _) (hci _ _),
      intervalIntegral.integral_add_adjacent_intervals (hci _ _) (hci _ _)]
  have hc2 : Continuous fun x : ℝ => hatFun (x - 1) + hatFun x :=
    (hc 1).add hatFun_contDiff.continuous
  rw [h1, h2, ← intervalIntegral.integral_add ((hc 1).intervalIntegrable _ _) (hci _ _),
    ← intervalIntegral.integral_add (hc2.intervalIntegrable _ _) ((hc (-1)).intervalIntegrable _ _),
    intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
  · simp
  · intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    dsimp only
    have h3 := sum_hatFun_eq (s := x) (a := -2) (n := 5) (by push_cast; linarith [hx.1])
      (by push_cast; linarith [hx.2])
    have h4 : Finset.Ico (-2 : ℤ) (-2 + (5 : ℕ)) = {-2, -1, 0, 1, 2} := by decide
    rw [h4] at h3
    simp only [Finset.sum_insert (show (-2 : ℤ) ∉ ({-1, 0, 1, 2} : Finset ℤ) by decide),
      Finset.sum_insert (show (-1 : ℤ) ∉ ({0, 1, 2} : Finset ℤ) by decide),
      Finset.sum_insert (show (0 : ℤ) ∉ ({1, 2} : Finset ℤ) by decide),
      Finset.sum_insert (show (1 : ℤ) ∉ ({2} : Finset ℤ) by decide), Finset.sum_singleton] at h3
    push_cast at h3
    rw [hatFun_zero_right (s := x - -2) (by linarith [hx.1]),
      hatFun_zero_left (s := x - 2) (by linarith [hx.2]), sub_zero] at h3
    linarith

end HubbardCoexistence.Phys.FreeDomain
