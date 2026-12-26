-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.FaberKrahn.BrunnMinkowski
import HubbardCoexistence.Phys.FreeDomain.Eig
import Mathlib

/-! # The radially decreasing rearrangement of a Lipschitz function

The rearrangement `g` of `f` is defined by comparing volumes: `g x` is the supremum of the levels `t ≥ 0` such that
the ball of radius `‖x‖` has a smaller volume than `{f > t}`. So `{g > t}` is the ball with the volume of `{f > t}`.
The Lipschitz bound comes from `ball_enlargement`: the `s`-neighbourhood of `{f > t + K s}` lies in `{f > t}`. -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.FaberKrahn

open MeasureTheory
open scoped NNReal ContDiff

variable {d : ℕ}

namespace Rearr

/-! ### Volumes of centred balls -/

theorem volume_ball_lt_of_lt (hd : 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    volume (Metric.ball (0 : Space d) a) < volume (Metric.ball (0 : Space d) b) := by
  rw [← ENNReal.toReal_lt_toReal measure_ball_lt_top.ne measure_ball_lt_top.ne,
    FreeDomain.volume_ball_toReal hd ha, FreeDomain.volume_ball_toReal hd (ha.trans hab.le)]
  exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hab ha (by omega)) FreeDomain.volume_unit_ball_pos

theorem lt_of_volume_ball_lt {a b : ℝ}
    (h : volume (Metric.ball (0 : Space d) a) < volume (Metric.ball (0 : Space d) b)) : a < b := by
  by_contra hab
  exact absurd h (not_lt.2 (measure_mono (Metric.ball_subset_ball (not_lt.1 hab))))

/-! ### Superlevel sets -/

/-- Superlevel sets at nonnegative levels lie in every ball that contains the support. -/
theorem superlevel_subset {f : Space d → ℝ} {R : ℝ} (hR : tsupport f ⊆ Metric.ball 0 R) {t : ℝ} (ht : 0 ≤ t) :
    {x | t < f x} ⊆ Metric.ball 0 R := fun _ hx =>
  hR (subset_tsupport f (ht.trans_lt hx).ne')

/-- The volume of the superlevel sets is continuous from the right in the level. -/
theorem exists_level_gt {f : Space d → ℝ} {t : ℝ} {c : ENNReal} (h : c < volume {x | t < f x}) :
    ∃ t', t < t' ∧ c < volume {x | t' < f x} := by
  have hU : {x | t < f x} = ⋃ n : ℕ, {x | t + 1 / ((n : ℝ) + 1) < f x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hmono : Monotone fun n : ℕ => {x | t + 1 / ((n : ℝ) + 1) < f x} := by
    intro m n hmn x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := Nat.one_div_le_one_div hmn
    linarith
  rw [hU, hmono.measure_iUnion, lt_iSup_iff] at h
  obtain ⟨n, hn⟩ := h
  exact ⟨_, lt_add_of_pos_right t (by positivity), hn⟩

/-! ### The rearrangement -/

/-- The levels `t ≥ 0` with a superlevel set of `f` larger than the ball of radius `‖x‖`. -/
def rearrLevels (f : Space d → ℝ) (x : Space d) : Set ℝ :=
  {t | 0 ≤ t ∧ volume (Metric.ball (0 : Space d) ‖x‖) < volume {y | t < f y}}

/-- The radially decreasing rearrangement. The supremum of the empty set is `0`. -/
def rearr (f : Space d → ℝ) (x : Space d) : ℝ := sSup (rearrLevels f x)

theorem rearr_nonneg (f : Space d → ℝ) (x : Space d) : 0 ≤ rearr f x :=
  Real.sSup_nonneg fun _ ht => ht.1

theorem rearrLevels_bddAbove {f : Space d → ℝ} {M : ℝ} (hM : ∀ y, f y ≤ M) (x : Space d) :
    BddAbove (rearrLevels f x) := by
  refine ⟨M, fun t ht => ?_⟩
  by_contra h
  have h0 : {y | t < f y} = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy => absurd ((hM y).trans_lt (not_le.1 h)) (not_lt.2 (le_of_lt hy))
  exact absurd ht.2 (by simp [h0])

theorem lt_rearr_iff {f : Space d → ℝ} {M : ℝ} (hM : ∀ y, f y ≤ M) {t : ℝ} (ht : 0 ≤ t) (x : Space d) :
    t < rearr f x ↔ volume (Metric.ball (0 : Space d) ‖x‖) < volume {y | t < f y} := by
  constructor
  · intro h
    have hne : (rearrLevels f x).Nonempty := by
      by_contra hE
      rw [rearr, Set.not_nonempty_iff_eq_empty.1 hE, Real.sSup_empty] at h
      exact absurd h (not_lt.2 ht)
    obtain ⟨t', ht', htt⟩ := exists_lt_of_lt_csSup hne h
    exact ht'.2.trans_le (measure_mono fun y hy => htt.trans hy)
  · intro h
    obtain ⟨t', htt, h'⟩ := exists_level_gt h
    exact htt.trans_le (le_csSup (rearrLevels_bddAbove hM x) ⟨ht.trans htt.le, h'⟩)

theorem rearr_anti {f : Space d → ℝ} {M : ℝ} (hM : ∀ y, f y ≤ M) {x y : Space d} (hxy : ‖x‖ ≤ ‖y‖) :
    rearr f y ≤ rearr f x := by
  by_contra h
  have h1 := (lt_rearr_iff hM (rearr_nonneg f x) y).1 (not_le.1 h)
  exact lt_irrefl _ ((lt_rearr_iff hM (rearr_nonneg f x) x).2
    ((measure_mono (Metric.ball_subset_ball hxy)).trans_lt h1))

/-- A superlevel set of the rearrangement is a ball with the same volume. -/
theorem volume_superlevel_rearr (hd : 1 ≤ d) {f : Space d → ℝ} {M R : ℝ} (hM : ∀ y, f y ≤ M)
    (hR : tsupport f ⊆ Metric.ball 0 R) {t : ℝ} (ht : 0 ≤ t) :
    volume {x | t < rearr f x} = volume {x | t < f x} := by
  simp only [lt_rearr_iff hM ht]
  have hfin : volume {x | t < f x} ≠ ⊤ :=
    ((measure_mono (superlevel_subset hR ht)).trans_lt measure_ball_lt_top).ne
  by_cases h0 : volume {x | t < f x} = 0
  · simp [h0]
  obtain ⟨ρ, _, hρV⟩ := FreeDomain.exists_ball_volume hd h0 hfin
  rw [← hρV]
  congr 1
  ext x
  rw [Set.mem_ofPred_eq, mem_ball_zero_iff]
  exact ⟨lt_of_volume_ball_lt, volume_ball_lt_of_lt hd (norm_nonneg x)⟩

theorem rearr_eq_zero {f : Space d → ℝ} {M R : ℝ} (hM : ∀ y, f y ≤ M) (hR : tsupport f ⊆ Metric.ball 0 R)
    {x : Space d} (hx : R ≤ ‖x‖) : rearr f x = 0 := by
  refine le_antisymm (not_lt.1 fun h => ?_) (rearr_nonneg f x)
  have h1 := (lt_rearr_iff hM le_rfl x).1 h
  exact absurd h1 (not_lt.2 (measure_mono
    ((superlevel_subset hR le_rfl).trans (Metric.ball_subset_ball hx))))

theorem rearr_lipschitz (hd : 1 ≤ d) {f : Space d → ℝ} {K : ℝ≥0} (hfL : LipschitzWith K f) {M R : ℝ}
    (hM : ∀ y, f y ≤ M) (hR : tsupport f ⊆ Metric.ball 0 R) : LipschitzWith K (rearr f) := by
  refine LipschitzWith.of_le_add_mul K fun x y => ?_
  by_contra h
  rw [not_le] at h
  obtain ⟨t', h1, h2⟩ := exists_between h
  have hKs : 0 ≤ (K : ℝ) * dist x y := by positivity
  have hy0 := rearr_nonneg f y
  have hs : 0 < dist x y := by
    rw [dist_pos]
    rintro rfl
    simp at h
  have ht' : 0 ≤ t' := by linarith
  have ht : 0 ≤ t' - K * dist x y := by linarith
  have hx := (lt_rearr_iff hM ht' x).1 h2
  have hfin : volume {z | t' < f z} ≠ ⊤ :=
    ((measure_mono (superlevel_subset hR ht')).trans_lt measure_ball_lt_top).ne
  obtain ⟨ρ, hρ, hρV⟩ := FreeDomain.exists_ball_volume hd (pos_of_gt hx).ne' hfin
  have hxρ : ‖x‖ < ρ := lt_of_volume_ball_lt (hx.trans_eq hρV.symm)
  have henl : volume (Metric.ball (0 : Space d) (ρ + dist x y)) ≤ volume {z | t' - K * dist x y < f z} := by
    refine ball_enlargement hd (isOpen_lt continuous_const hfL.continuous) hρ hs hρV.symm fun a ha z hz => ?_
    have h3 : f a ≤ f z + K * dist a z := hfL.le_add_mul a z
    have h4 : (K : ℝ) * dist a z ≤ K * dist x y := by
      rw [dist_comm a z]; gcongr
    simp only [Set.mem_ofPred_eq] at ha ⊢
    linarith
  have hyρ : ‖y‖ < ρ + dist x y := by
    have : ‖y‖ ≤ ‖x‖ + dist x y := by
      rw [dist_eq_norm']
      simpa using norm_add_le x (y - x)
    linarith
  have h5 := (lt_rearr_iff hM ht y).2 ((volume_ball_lt_of_lt hd (norm_nonneg y) hyρ).trans_le henl)
  linarith

end Rearr

open Rearr in
/-- A nonnegative Lipschitz function with compact support has a radially decreasing rearrangement with the same
Lipschitz constant. -/
theorem exists_rearrangement (hd : 1 ≤ d) {f : Space d → ℝ} {K : ℝ≥0} (hf0 : ∀ x, 0 ≤ f x)
    (hfL : LipschitzWith K f) (hfc : HasCompactSupport f) :
    ∃ g : Space d → ℝ, (∀ x, 0 ≤ g x) ∧ LipschitzWith K g ∧ HasCompactSupport g ∧
      (∀ x y : Space d, ‖x‖ ≤ ‖y‖ → g y ≤ g x) ∧
      ∀ t, 0 ≤ t → volume {x | t < g x} = volume {x | t < f x} := by
  obtain ⟨M, hM'⟩ := hfc.exists_bound_of_continuous hfL.continuous
  have hM : ∀ y, f y ≤ M := fun y => (Real.le_norm_self _).trans (hM' y)
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_ball (0 : Space d)
  refine ⟨rearr f, rearr_nonneg f, rearr_lipschitz hd hfL hM hR, ?_, fun x y => rearr_anti hM,
    fun t ht => volume_superlevel_rearr hd hM hR ht⟩
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space d) R) fun x hx => rearr_eq_zero hM hR ?_
  rw [mem_closedBall_zero_iff, not_le] at hx
  exact hx.le

end HubbardCoexistence.Phys.FaberKrahn
