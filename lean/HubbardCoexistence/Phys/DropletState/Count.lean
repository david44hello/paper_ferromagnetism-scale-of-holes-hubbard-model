-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Droplet
public import HubbardCoexistence.Phys.BallModes.Riemann
import Mathlib

/-! # Lattice balls, cubes and Riemann sums -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Droplet

open scoped BigOperators Topology
open MeasureTheory Filter Modes

variable {d : ℕ}

lemma norm_latPt_sq (R : ℝ) (x : Fin d → ℤ) : ‖latPt R x‖ ^ 2 = (∑ j, (x j : ℝ) ^ 2) / R ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by rw [latPt_apply, Real.norm_eq_abs, sq_abs, div_pow]

lemma mem_latticeBall {ρ : ℝ} (hρ : 0 ≤ ρ) {x : Fin d → ℤ} :
    x ∈ latticeBall d ρ ↔ ∑ j, (x j : ℝ) ^ 2 < ρ ^ 2 := by
  unfold latticeBall
  rw [Finset.mem_filter, and_iff_right_iff_imp, Fintype.mem_piFinset]
  intro h j
  have h1 : (x j : ℝ) ^ 2 < ρ ^ 2 :=
    (Finset.single_le_sum (f := fun j => (x j : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans_lt h
  have h2 := abs_lt.mp (abs_lt_of_sq_lt_sq h1 hρ)
  have h3 := Int.le_ceil ρ
  rw [Finset.mem_Icc]
  constructor
  · have : ((-⌈ρ⌉ : ℤ) : ℝ) ≤ (x j : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((x j : ℤ) : ℝ) ≤ (⌈ρ⌉ : ℤ) := by linarith
    exact_mod_cast this

lemma mem_latticeBall_iff {R ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) {x : Fin d → ℤ} :
    x ∈ latticeBall d (R * ρ) ↔ ‖latPt R x‖ < ρ := by
  rw [mem_latticeBall (by positivity), mul_pow, ← abs_of_nonneg hρ, ← abs_norm (latPt R x),
    ← sq_lt_sq, abs_of_nonneg hρ, norm_latPt_sq, div_lt_iff₀ (by positivity), mul_comm (R ^ 2)]

lemma mem_ctrCube {k : ℕ} {x : Fin d → ℤ} : x ∈ ctrCube d k ↔ ∀ j, |x j| ≤ k := by
  unfold ctrCube latBox
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun j => ?_
  rw [Finset.mem_Ico, abs_le]
  push_cast
  omega

lemma abs_coord_lt {ρ : ℝ} (hρ : 0 ≤ ρ) {x : Fin d → ℤ} (hx : x ∈ latticeBall d ρ) (j : Fin d) :
    |(x j : ℝ)| < ρ := by
  have h := (mem_latticeBall hρ).mp hx
  have h1 : (x j : ℝ) ^ 2 < ρ ^ 2 :=
    (Finset.single_le_sum (f := fun j => (x j : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans_lt h
  exact abs_lt_of_sq_lt_sq h1 hρ

lemma latticeBall_subset_ctrCube {ρ : ℝ} (hρ : 0 ≤ ρ) {k : ℕ} (hk : ρ ≤ k) :
    latticeBall d ρ ⊆ ctrCube d k := by
  intro x hx
  rw [mem_ctrCube]
  intro j
  have h := ((abs_coord_lt hρ hx j).trans_le hk).le
  exact_mod_cast h

lemma latticeBall_mono {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ ρ') : latticeBall d ρ ⊆ latticeBall d ρ' := by
  intro x hx
  rw [mem_latticeBall (hρ.trans h)]
  exact ((mem_latticeBall hρ).mp hx).trans_le (pow_le_pow_left₀ hρ h 2)

lemma card_Ico_ctr (k : ℕ) : (Finset.Ico (-(k : ℤ)) (-(k : ℤ) + (2 * k + 1 : ℕ))).card = 2 * k + 1 := by
  rw [Int.card_Ico]; omega

lemma card_ctrCube (k : ℕ) : (ctrCube d k).card = (2 * k + 1) ^ d := by
  unfold ctrCube latBox
  rw [Fintype.card_piFinset, Finset.prod_congr rfl fun j _ => card_Ico_ctr k]
  simp

/-- Points of the cube with one coordinate in a finite set. -/
lemma card_slab_le (k : ℕ) (i : Fin d) (A : Finset ℤ) :
    (((ctrCube d k).filter fun x => x i ∈ A).card : ℝ) ≤ A.card * (2 * k + 1 : ℝ) ^ (d - 1) := by
  classical
  let F : Fin d → Finset ℤ := fun j => if j = i then A else Finset.Ico (-(k : ℤ)) (-(k : ℤ) + (2 * k + 1 : ℕ))
  have hsub : ((ctrCube d k).filter fun x => x i ∈ A) ⊆ Fintype.piFinset F := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    rw [Fintype.mem_piFinset]
    intro j
    by_cases hj : j = i
    · subst hj; simpa [F] using h2
    · simp only [F, hj, ite_false]
      exact Fintype.mem_piFinset.mp h1 j
  have hcard : (Fintype.piFinset F).card = A.card * (2 * k + 1) ^ (d - 1) := by
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [F]
    · rw [Finset.prod_congr rfl (g := fun _ => 2 * k + 1) fun j hj => by
        simp only [F, Finset.ne_of_mem_erase hj, ite_false]; exact card_Ico_ctr k, Finset.prod_const, Finset.card_erase_of_mem
        (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  calc _ ≤ ((Fintype.piFinset F).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = _ := by rw [hcard]; push_cast; ring

/-- The number of lattice points of a ball. -/
theorem tendsto_card_latticeBall {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun R : ℝ => ((latticeBall d (R * ρ)).card : ℝ) / R ^ d) atTop
      (𝓝 (volume.real (Metric.ball (0 : Space d) ρ))) := by
  classical
  have h := tendsto_lattice_sum (d := d) (M := ρ) (K := 1)
    (G := fun R x => if ‖latPt R x‖ < ρ then 1 else 0)
    (g := (Metric.ball (0 : Space d) ρ).indicator fun _ => (1 : ℝ)) ?_ ?_ ?_
  · rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    congr 1
    rw [tsum_eq_sum (s := latticeBall d (R * ρ))]
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun x hx =>
        ite_eq_left ((mem_latticeBall_iff hR hρ.le).mp hx)]
      simp
    · intro x hx
      exact ite_eq_right fun h => hx ((mem_latticeBall_iff hR hρ.le).mpr h)
  · filter_upwards [eventually_gt_atTop 0] with R hR x hx j
    have hx' : ‖latPt R x‖ < ρ := by
      by_contra h; exact hx (ite_eq_right h)
    have h1 := (PiLp.norm_apply_le (latPt R x) j).trans hx'.le
    rwa [latPt_apply, Real.norm_eq_abs, abs_div, abs_of_pos hR, div_le_iff₀ hR, mul_comm] at h1
  · refine Eventually.of_forall fun R x => ?_
    split_ifs <;> simp
  · have hs : ∀ᵐ y : Space d, y ∉ Metric.sphere (0 : Space d) ρ := by
      rw [← measure_eq_zero_iff_ae_notMem]
      exact Measure.addHaar_sphere_of_ne_zero _ _ hρ.ne'
    filter_upwards [hs] with y hy
    have hy' : ‖y‖ ≠ ρ := fun h => hy (by simpa using h)
    have hlim : Tendsto (fun R : ℝ => ‖latPt R (latFloor R y)‖) atTop (𝓝 ‖y‖) :=
      (tendsto_latPt_floor y).norm
    rcases lt_or_gt_of_ne hy' with h | h
    · rw [Set.indicator_of_mem (by simpa using h)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim.eventually_lt_const h] with R hR
      exact (ite_eq_left hR).symm
    · rw [Set.indicator_of_notMem (by simpa using h.le)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim.eventually_const_lt h] with R hR
      exact (ite_eq_right hR.not_gt).symm

/-- Riemann sums of the squared mode. -/
theorem tendsto_mode_sum {r : ℝ} (hr : 0 < r) {φ : Space d → ℝ} (hφ : IsGroundMode r φ) :
    Tendsto (fun R : ℝ => (∑ x ∈ latticeBall d (R * r), φ (latPt R x) ^ 2) / R ^ d) atTop (𝓝 1) := by
  obtain ⟨hcont, -, hzero, -, -, hone⟩ := hφ
  have hsupp : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall (0 : Space d) r)
    fun x hx => hzero x fun h => hx (Metric.ball_subset_closedBall h)
  obtain ⟨K, hK⟩ := hsupp.exists_bound_of_continuous hcont
  have h := tendsto_lattice_sum (d := d) (M := r) (K := K ^ 2)
    (G := fun R x => φ (latPt R x) ^ 2) (g := fun y => φ y ^ 2) ?_ ?_ ?_
  · rw [hone] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    congr 1
    refine tsum_eq_sum fun x hx => ?_
    rw [hzero _ fun h => hx ((mem_latticeBall_iff hR hr.le).mpr (by simpa using h))]
    simp
  · filter_upwards [eventually_gt_atTop 0] with R hR x hx j
    have hx' : ‖latPt R x‖ < r := by
      by_contra h
      exact hx (by rw [hzero _ fun h' => h (by simpa using h')]; simp)
    have h1 := (PiLp.norm_apply_le (latPt R x) j).trans hx'.le
    rwa [latPt_apply, Real.norm_eq_abs, abs_div, abs_of_pos hR, div_le_iff₀ hR, mul_comm] at h1
  · refine Eventually.of_forall fun R x => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hK _) 2
  · refine Eventually.of_forall fun y => ?_
    exact ((hcont.tendsto y).comp (tendsto_latPt_floor y)).pow 2

end HubbardCoexistence.Phys.Droplet
