-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.BallModes.Riemann
import Mathlib

/-! # Sampling test functions on the scaled lattice -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators ContDiff Topology
open MeasureTheory Filter

namespace Modes

variable {d : ℕ}

theorem latPt_add (R : ℝ) (x : Fin d → ℤ) (j : Fin d) :
    latPt R (x + Pi.single j 1) = latPt R x + R⁻¹ • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  by_cases h : i = j
  · subst h; simp [add_div]
  · simp [h]

theorem test_ne_zero {r : ℝ} {u : Space d → ℝ} (hu : IsTest (Metric.ball 0 r) u) {y : Space d}
    (h : u y ≠ 0) : ‖y‖ < r :=
  mem_ball_zero_iff.1 (hu.2.2 (subset_tsupport u h))

theorem coord_le {r R : ℝ} (hR : 0 < R) {x : Fin d → ℤ} (h : ‖latPt R x‖ < r) (j : Fin d) :
    |(x j : ℝ)| ≤ R * r := by
  have h1 := (PiLp.norm_apply_le (latPt R x) j).trans h.le
  rwa [latPt_apply, Real.norm_eq_abs, abs_div, abs_of_pos hR, div_le_iff₀ hR, mul_comm] at h1

theorem test_bounded {r : ℝ} {u : Space d → ℝ} (hu : IsTest (Metric.ball 0 r) u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y, |u y| ≤ K := by
  obtain ⟨K, hK⟩ := hu.2.1.exists_bound_of_continuous hu.1.continuous
  exact ⟨K, (norm_nonneg _).trans (hK 0), hK⟩

/-- Inner products of samples. -/
theorem tendsto_sample_inner {r : ℝ} {u w : Space d → ℝ} (hu : IsTest (Metric.ball 0 r) u)
    (hw : IsTest (Metric.ball 0 r) w) :
    Tendsto (fun R : ℝ => (∑' x : Fin d → ℤ, u (latPt R x) * w (latPt R x)) / R ^ d) atTop
      (𝓝 (∫ y, u y * w y)) := by
  obtain ⟨K, hK0, hK⟩ := test_bounded hu
  obtain ⟨K', hK0', hK'⟩ := test_bounded hw
  refine tendsto_lattice_sum (M := r) (K := K * K')
    (G := fun R x => u (latPt R x) * w (latPt R x)) ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with R hR x hx j
    exact coord_le hR (test_ne_zero hu (left_ne_zero_of_mul hx)) j
  · refine Eventually.of_forall fun R x => ?_
    rw [abs_mul]
    exact mul_le_mul (hK _) (hK' _) (abs_nonneg _) hK0
  · refine Eventually.of_forall fun y => ?_
    exact ((hu.1.continuous.tendsto y).comp (tendsto_latPt_floor y)).mul
      ((hw.1.continuous.tendsto y).comp (tendsto_latPt_floor y))

theorem norm_dual_sq (L : Space d →L[ℝ] ℝ) :
    ∑ j, (L (EuclideanSpace.single j 1)) ^ 2 = ‖L‖ ^ 2 := by
  have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_norm_inner_left
    ((InnerProductSpace.toDual ℝ (Space d)).symm L)
  rw [LinearIsometryEquiv.norm_map] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.basisFun_apply, InnerProductSpace.toDual_symm_apply, Real.norm_eq_abs, sq_abs]

/-- Difference quotients at moving points converge to partial derivatives. -/
theorem tendsto_diffQuot {u : Space d → ℝ} (hu : ContDiff ℝ ∞ u) (y : Space d) (j : Fin d) :
    Tendsto (fun R : ℝ => R * (u (latPt R (latFloor R y + Pi.single j 1)) - u (latPt R (latFloor R y))))
      atTop (𝓝 (fderiv ℝ u y (EuclideanSpace.single j 1))) := by
  have hs : HasStrictFDerivAt u (fderiv ℝ u y) y := hu.contDiffAt.hasStrictFDerivAt (by simp)
  set e : Space d := EuclideanSpace.single j 1 with he
  have hp := tendsto_latPt_floor y
  have hq : Tendsto (fun R : ℝ => latPt R (latFloor R y) + R⁻¹ • e) atTop (𝓝 y) := by
    have := hp.add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const e)
    simpa using this
  have h1 := (hs.isLittleO.comp_tendsto (hq.prodMk_nhds hp))
  have h2 : (fun R : ℝ => u (latPt R (latFloor R y) + R⁻¹ • e) - u (latPt R (latFloor R y)) -
      fderiv ℝ u y (R⁻¹ • e)) =o[atTop] fun R : ℝ => R⁻¹ := by
    refine (h1.congr_left fun R => ?_).trans_isBigO ?_
    · simp
    · refine Asymptotics.IsBigO.of_bound ‖e‖ (Eventually.of_forall fun R => ?_)
      simp [norm_smul, mul_comm]
  have h3 := h2.tendsto_div_nhds_zero
  have h4 := h3.add_const (fderiv ℝ u y e)
  rw [zero_add] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [latPt_add, map_smul, smul_eq_mul]
  field_simp
  ring

/-- Energies of samples. -/
theorem tendsto_sample_energy {r : ℝ} {u : Space d → ℝ} (hu : IsTest (Metric.ball 0 r) u) :
    Tendsto (fun R : ℝ => (∑' x : Fin d → ℤ, ∑ j : Fin d,
      (R * (u (latPt R (x + Pi.single j 1)) - u (latPt R x))) ^ 2) / R ^ d) atTop
      (𝓝 (dirichletEnergy u)) := by
  obtain ⟨K, hK⟩ := hu.1.lipschitzWith_of_hasCompactSupport hu.2.1 (by simp)
  refine tendsto_lattice_sum (M := r + 1) (K := d * (K : ℝ) ^ 2)
    (G := fun R x => ∑ j : Fin d, (R * (u (latPt R (x + Pi.single j 1)) - u (latPt R x))) ^ 2) ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with R hR x hx i
    have hR0 : 0 < R := by linarith
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    by_cases h : u (latPt R x) = 0
    · have h1 : u (latPt R (x + Pi.single j 1)) ≠ 0 := fun h2 => hj (by simp [h, h2])
      have h2 := coord_le hR0 (test_ne_zero hu h1) i
      have h3 : |((Pi.single j 1 : Fin d → ℤ) i : ℝ)| ≤ 1 := by
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      have h4 := abs_sub (((x + Pi.single j 1 : Fin d → ℤ) i : ℤ) : ℝ) ((Pi.single j 1 : Fin d → ℤ) i : ℝ)
      have h5 : (((x + Pi.single j 1 : Fin d → ℤ) i : ℤ) : ℝ) - ((Pi.single j 1 : Fin d → ℤ) i : ℝ) = x i := by
        push_cast [Pi.add_apply]; ring
      rw [h5] at h4
      nlinarith
    · have := coord_le hR0 (test_ne_zero hu h) i
      nlinarith
  · filter_upwards [eventually_gt_atTop 0] with R hR x
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    calc _ ≤ ∑ _j : Fin d, (K : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          have h := hK.dist_le_mul (latPt R (x + Pi.single j 1)) (latPt R x)
          rw [Real.dist_eq, latPt_add, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
            Real.norm_eq_abs, abs_of_pos hR, PiLp.norm_single, norm_one, mul_one] at h
          rw [abs_mul, abs_of_pos hR, latPt_add]
          calc _ ≤ R * (K * R⁻¹) := mul_le_mul_of_nonneg_left h hR.le
            _ = K := by field_simp
      _ = d * (K : ℝ) ^ 2 := by simp
  · refine Eventually.of_forall fun y => ?_
    rw [← norm_dual_sq]
    exact tendsto_finsetSum _ fun j _ => (tendsto_diffQuot hu.1 y j).pow 2

/-! ### Energies of finitely supported functions -/

theorem latEnergy_summable (v : (Fin d → ℤ) →₀ ℝ) :
    Summable fun x : Fin d → ℤ => ∑ j : Fin d, (v (x + Pi.single j 1) - v x) ^ 2 := by
  refine summable_sum fun j _ => ?_
  refine summable_of_ne_finset_zero (s := v.support ∪ v.support.image fun x => x - Pi.single j 1) ?_
  intro x hx
  rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finset.mem_image] at hx
  have h : v (x + Pi.single j 1) = 0 := by
    by_contra h
    exact hx.2 ⟨_, Finsupp.mem_support_iff.2 h, by simp⟩
  simp [h, hx.1]

theorem latEnergy_nonneg (v : (Fin d → ℤ) →₀ ℝ) : 0 ≤ latEnergy v :=
  tsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem latEnergy_smul (c : ℝ) (v : (Fin d → ℤ) →₀ ℝ) : latEnergy (c • v) = c ^ 2 * latEnergy v := by
  unfold latEnergy
  rw [← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finsupp.smul_apply, smul_eq_mul]
  ring

theorem latEnergy_sub_smul_le (t : ℝ) (a b : (Fin d → ℤ) →₀ ℝ) :
    latEnergy (b - t • a) ≤ (1 + |t|) * latEnergy b + (|t| + t ^ 2) * latEnergy a := by
  unfold latEnergy
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← ((latEnergy_summable b).mul_left _).tsum_add ((latEnergy_summable a).mul_left _)]
  refine (latEnergy_summable (b - t • a)).tsum_le_tsum (fun x => ?_)
    (((latEnergy_summable b).mul_left _).add ((latEnergy_summable a).mul_left _))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  generalize b (x + Pi.single j 1) = p
  generalize b x = p'
  generalize a (x + Pi.single j 1) = q
  generalize a x = q'
  rcases abs_cases t with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
  · nlinarith [mul_nonneg h' (sq_nonneg ((p - p') + (q - q')))]
  · nlinarith [mul_nonneg (neg_nonneg.2 h'.le) (sq_nonneg ((p - p') - (q - q')))]

/-- Gram--Schmidt for two finitely supported functions, with energies. -/
theorem gram_schmidt (S : Finset (Fin d → ℤ)) (a b : (Fin d → ℤ) →₀ ℝ) (ha : a.support ⊆ S)
    (hb : b.support ⊆ S) {A B C : ℝ} (hA : ∑ x ∈ S, a x * a x = A) (hB : ∑ x ∈ S, b x * b x = B)
    (hC : ∑ x ∈ S, a x * b x = C) (hA0 : 0 < A) (hD : 0 < B - C ^ 2 / A) :
    ∃ v₁ v₂ : (Fin d → ℤ) →₀ ℝ, v₁.support ⊆ S ∧ v₂.support ⊆ S ∧
      (∑ x ∈ S, v₁ x ^ 2) = 1 ∧ (∑ x ∈ S, v₂ x ^ 2) = 1 ∧ (∑ x ∈ S, v₁ x * v₂ x) = 0 ∧
      latEnergy v₁ = latEnergy a / A ∧
      latEnergy v₂ ≤ ((1 + |C / A|) * latEnergy b + (|C / A| + (C / A) ^ 2) * latEnergy a) /
        (B - C ^ 2 / A) := by
  have hsA : (√A)⁻¹ ^ 2 = A⁻¹ := by rw [inv_pow, Real.sq_sqrt hA0.le]
  have hsD : (√(B - C ^ 2 / A))⁻¹ ^ 2 = (B - C ^ 2 / A)⁻¹ := by rw [inv_pow, Real.sq_sqrt hD.le]
  refine ⟨(√A)⁻¹ • a, (√(B - C ^ 2 / A))⁻¹ • (b - (C / A) • a), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finsupp.support_smul.trans ha
  · refine Finsupp.support_smul.trans (Finsupp.support_sub.trans (Finset.union_subset hb ?_))
    exact Finsupp.support_smul.trans ha
  · calc _ = (√A)⁻¹ ^ 2 * ∑ x ∈ S, a x * a x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Finsupp.smul_apply, smul_eq_mul]; ring
      _ = 1 := by rw [hsA, hA, inv_mul_cancel₀ hA0.ne']
  · calc _ = (√(B - C ^ 2 / A))⁻¹ ^ 2 * (∑ x ∈ S, b x * b x - 2 * (C / A) * ∑ x ∈ S, a x * b x +
            (C / A) ^ 2 * ∑ x ∈ S, a x * a x) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]; ring
      _ = (B - C ^ 2 / A)⁻¹ * (B - C ^ 2 / A) := by
          rw [hsD, hA, hB, hC]; congr 1; field_simp; ring
      _ = 1 := inv_mul_cancel₀ hD.ne'
  · calc _ = (√A)⁻¹ * (√(B - C ^ 2 / A))⁻¹ * (∑ x ∈ S, a x * b x - (C / A) * ∑ x ∈ S, a x * a x) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]; ring
      _ = 0 := by rw [hA, hC, div_mul_cancel₀ _ hA0.ne', sub_self, mul_zero]
  · rw [latEnergy_smul, hsA, inv_mul_eq_div]
  · rw [latEnergy_smul, hsD, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (latEnergy_sub_smul_le _ _ _) hD.le

end Modes

end HubbardCoexistence.Phys
