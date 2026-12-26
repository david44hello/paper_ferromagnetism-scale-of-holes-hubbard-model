-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Defs
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.MeanInequalities

/-!
# Section 2: Lemma 2.2 (Spatial gradient bound and vanishing-set bound)

Proves:
- Part (a): `∑_x |m(x + y) - m(x)|^2 ≤ 4 (1 + μ |y|^2) ℬ(m)` for all `y ∈ ℤ^d` (pure Plancherel + trig bound).
- Part (b): If `1_B Γ = 0` for `B ⊆ Ω`, then `ρ_F |B| ≤ ‖Γ - F P‖_2^2 + C ρ_F (|Ω| ℬ(m))^{1/2}`,
  given the Fermi-shell shift bound `∫ F(p) (1 - F(p + K)) dp ≤ C ρ_F min(|K| / √μ, 1)`.
-/

@[expose] public section

noncomputable section

namespace HubbardFerro.Excess

open MeasureTheory HubbardCoexistence HubbardTexture
open scoped BigOperators InnerProductSpace Matrix ComplexOrder

/-! ### Private helper lemmas for TorMom, mFourier, and Parseval -/

private lemma torMom_volume_eq {d : ℕ} :
    (volume : Measure (TorMom d)) =
      Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  change Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle)) = _
  rw [hvol]

private lemma torMom_isProbabilityMeasure (d : ℕ) :
    IsProbabilityMeasure (volume : Measure (TorMom d)) := by
  rw [torMom_volume_eq]
  infer_instance

private lemma torMom_isAddHaarMeasure (d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (TorMom d)) := by
  rw [torMom_volume_eq]
  infer_instance

private lemma continuous_integrable_torMom {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : TorMom d → E} (hf : Continuous f) :
    Integrable f (volume : Measure (TorMom d)) := by
  have : IsProbabilityMeasure (volume : Measure (TorMom d)) :=
    torMom_isProbabilityMeasure d
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma mFourier_norm_apply {d : ℕ} (y : Fin d → ℤ) (K : TorMom d) :
    ‖(UnitAddTorus.mFourier y K : ℂ)‖ = 1 := by
  simp [UnitAddTorus.mFourier, fourier_apply]

private lemma mFourier_pair_integral {d : ℕ} (x y : Fin d → ℤ) :
    (∫ t : TorMom d,
      (UnitAddTorus.mFourier x t : ℂ) * UnitAddTorus.mFourier (-y) t) =
      if x = y then (1 : ℂ) else 0 := by
  have h := (orthonormal_iff_ite.mp
    (UnitAddTorus.orthonormal_mFourier (d := Fin d))) y x
  simp only [ContinuousMap.inner_toLp, ← UnitAddTorus.mFourier_neg] at h
  rw [torMom_volume_eq]
  refine Eq.trans h ?_
  by_cases hxy : x = y
  · subst y; simp
  · simp [hxy, Ne.symm hxy]

private lemma mFourier_apply_sub {d : ℕ} (n : Fin d → ℤ) (p q : TorMom d) :
    (UnitAddTorus.mFourier n (p - q) : ℂ) =
      UnitAddTorus.mFourier n p * UnitAddTorus.mFourier (-n) q := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.sub_apply, Pi.neg_apply,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [fourier_apply, fourier_apply, fourier_apply, zsmul_sub, sub_eq_add_neg,
    AddCircle.toCircle_add, Circle.coe_mul, neg_zsmul]

private lemma norm_sub_one_sq_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    ‖w - 1‖ ^ 2 = 2 * (1 - w.re) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hw1 : w.re * w.re + w.im * w.im = 1 := by
    have hsq : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw]; norm_num
    simpa [Complex.normSq_apply] using hsq
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  linarith

private lemma multiW_continuous (d : Dim) (n₀ s₀ : ℕ) : Continuous (multiW d n₀ s₀) := by
  unfold multiW scaleAvg
  refine continuous_finsetSum _ fun a _ => continuous_const.mul <|
    continuous_finsetSum _ fun i _ => continuous_const.mul <|
      continuous_finsetSum _ fun s _ => ?_
  refine Continuous.div_const ?_ _
  exact (((UnitAddTorus.mFourier (Pi.single a (s : ℤ))).continuous).sub continuous_const).norm.pow 2

private lemma fermiInd_measurable (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) :
    Measurable (fermiInd d n₀ s₀ μ) := by
  unfold fermiInd
  exact Measurable.ite (isOpen_lt (multiW_continuous d n₀ s₀) continuous_const).measurableSet
    measurable_const measurable_const

private lemma fermiInd_nonneg (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) (p : TorMom d.toNat) :
    0 ≤ fermiInd d n₀ s₀ μ p := by
  unfold fermiInd; split_ifs <;> norm_num

private lemma fermiInd_le_one (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) (p : TorMom d.toNat) :
    fermiInd d n₀ s₀ μ p ≤ 1 := by
  unfold fermiInd; split_ifs <;> norm_num

private lemma fermiInd_sq (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) (p : TorMom d.toNat) :
    fermiInd d n₀ s₀ μ p ^ 2 = fermiInd d n₀ s₀ μ p := by
  unfold fermiInd; split_ifs <;> norm_num

/-- Elementary trigonometric bound: for `K ∈ TorMom d`, `y ∈ ℤ^d`, and `μ > 0`,
`‖e^{i K·y} - 1‖^2 ≤ 4 (1 + μ |y|^2) min(|K|^2 / μ, 1)`. -/
theorem mFourier_sub_one_sq_le {d : ℕ} (K : TorMom d) (y : Fin d → ℤ) {μ : ℝ} (hμ : 0 < μ) :
    ‖(UnitAddTorus.mFourier y K : ℂ) - 1‖ ^ 2 ≤
      4 * (1 + μ * ∑ j : Fin d, ((y j : ℤ) : ℝ) ^ 2) * min (torMomNormSq K / μ) 1 := by
  have hrep : ∀ j : Fin d, ∃ u : ℝ, (u : UnitAddCircle) = K j ∧ |u| = dist (K j) (0 : UnitAddCircle) := by
    intro j
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (K j)
    refine ⟨r - round r, ?_, ?_⟩
    · have hzero : (((round r : ℤ) : ℝ) : UnitAddCircle) = 0 := by
        have h1 : ((round r : ℤ) : ℝ) = (round r : ℤ) • (1 : ℝ) := by simp [zsmul_eq_mul]
        rw [h1, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
      change ((r - (round r : ℤ) : ℝ) : UnitAddCircle) = K j
      rw [QuotientAddGroup.mk_sub, hzero, sub_zero]
      exact hr
    · rw [dist_zero_right, ← hr]
      exact (UnitAddCircle.norm_eq (x := r)).symm
  choose u hu_coe hu_abs using hrep
  let θ : Fin d → ℝ := fun j => 2 * Real.pi * u j
  let α : ℝ := ∑ j : Fin d, ((y j : ℤ) : ℝ) * θ j
  have hθ_sq : torMomNormSq K = ∑ j : Fin d, θ j ^ 2 := by
    unfold torMomNormSq
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : |θ j| = 2 * Real.pi * dist (K j) (0 : UnitAddCircle) := by
      simp only [θ, abs_mul, abs_of_pos Real.two_pi_pos, hu_abs j]
    rw [← h1, sq_abs]
  have hmF : (UnitAddTorus.mFourier y K : ℂ) = Complex.exp ((α : ℂ) * Complex.I) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    have hterm : ∀ j : Fin d,
        (fourier (y j) (K j) : ℂ) = Complex.exp ((((y j : ℤ) : ℝ) * θ j : ℝ) * Complex.I) := by
      intro j
      rw [← hu_coe j, fourier_coe_apply]
      congr 1
      simp only [θ, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast,
        Complex.ofReal_one, div_one]
      ring
    simp_rw [hterm, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
    rfl
  have hnorm_eq : ‖(UnitAddTorus.mFourier y K : ℂ) - 1‖ ^ 2 = 2 * (1 - Real.cos α) := by
    rw [hmF, norm_sub_one_sq_of_norm_eq_one (Complex.norm_exp_ofReal_mul_I α),
      Complex.exp_ofReal_mul_I_re]
  have hle4 : ‖(UnitAddTorus.mFourier y K : ℂ) - 1‖ ^ 2 ≤ 4 := by
    rw [hnorm_eq]
    linarith [Real.neg_one_le_cos α]
  have hle_sq : ‖(UnitAddTorus.mFourier y K : ℂ) - 1‖ ^ 2 ≤ α ^ 2 := by
    rw [hnorm_eq]
    linarith [Real.one_sub_sq_div_two_le_cos (x := α)]
  have hcs : α ^ 2 ≤ (∑ j : Fin d, ((y j : ℤ) : ℝ) ^ 2) * torMomNormSq K := by
    rw [hθ_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ((y j : ℤ) : ℝ)) θ
  have hy_nonneg : 0 ≤ ∑ j : Fin d, ((y j : ℤ) : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hK_nonneg : 0 ≤ torMomNormSq K := by
    unfold torMomNormSq
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hmin : torMomNormSq K / μ ≤ 1
  · rw [min_eq_left hmin]
    have h1 : (∑ j : Fin d, ((y j : ℤ) : ℝ) ^ 2) * torMomNormSq K =
        (μ * ∑ j : Fin d, ((y j : ℤ) : ℝ) ^ 2) * (torMomNormSq K / μ) := by
      field_simp [hμ.ne']
    have h2 : μ * ∑ j : Fin d, ((y j : ℤ) : ℝ) ^ 2 ≤
        4 * (1 + μ * ∑ j : Fin d, ((y j : ℤ) : ℝ) ^ 2) := by
      have : 0 ≤ μ * ∑ j : Fin d, ((y j : ℤ) : ℝ) ^ 2 := mul_nonneg hμ.le hy_nonneg
      linarith
    exact (hle_sq.trans hcs).trans (by
      rw [h1]
      exact mul_le_mul_of_nonneg_right h2 (div_nonneg hK_nonneg hμ.le))
  · push Not at hmin
    rw [min_eq_right hmin.le, mul_one]
    have : 0 ≤ μ * ∑ j : Fin d, ((y j : ℤ) : ℝ) ^ 2 := mul_nonneg hμ.le hy_nonneg
    linarith

private lemma tsum_magField_shift_sq_eq {d : ℕ}
    (Ω : Finset (Fin d → ℤ)) (χ : (Fin d → ℤ) → Fin 2 → ℂ) (y : Fin d → ℤ) :
    ∑' x : Fin d → ℤ, ∑ a : Fin 3, (magField Ω χ (x + y) a - magField Ω χ x a) ^ 2 =
      ∫ K : TorMom d,
        ‖(UnitAddTorus.mFourier y K : ℂ) - 1‖ ^ 2 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2 := by
  classical
  let S : Finset (Fin d → ℤ) := Ω ∪ Ω.image (fun z => z - y)
  have hzero : ∀ x ∉ S, ∀ a : Fin 3, magField Ω χ (x + y) a - magField Ω χ x a = 0 := by
    intro x hx a
    have hx1 : x ∉ Ω := fun h => hx (Finset.mem_union_left _ h)
    have hx2 : x + y ∉ Ω := fun h => hx (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x + y, h, by simp⟩))
    simp [magField, hx1, hx2]
  have htsum :
      (∑' x : Fin d → ℤ, ∑ a : Fin 3, (magField Ω χ (x + y) a - magField Ω χ x a) ^ 2) =
        ∑ x ∈ S, ∑ a : Fin 3, (magField Ω χ (x + y) a - magField Ω χ x a) ^ 2 := by
    refine tsum_eq_sum fun x hx => ?_
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [hzero x hx a]
  have hcomp : ∀ a : Fin 3,
      ∑ x ∈ S, (magField Ω χ (x + y) a - magField Ω χ x a) ^ 2 =
        ∫ K : TorMom d, ‖(UnitAddTorus.mFourier y K : ℂ) - 1‖ ^ 2 * ‖magHat Ω χ K a‖ ^ 2 := by
    intro a
    let u : (Fin d → ℤ) → ℝ := fun x => magField Ω χ (x + y) a - magField Ω χ x a
    have hhat : ∀ K : TorMom d,
        ∑ x ∈ S, (UnitAddTorus.mFourier (-x) K : ℂ) * (u x : ℂ) =
          ((UnitAddTorus.mFourier y K : ℂ) - 1) * magHat Ω χ K a := by
      intro K
      have hsplit : ∑ x ∈ S, (UnitAddTorus.mFourier (-x) K : ℂ) * (u x : ℂ) =
          (∑ x ∈ S, (UnitAddTorus.mFourier (-x) K : ℂ) * (magField Ω χ (x + y) a : ℂ)) -
          (∑ x ∈ S, (UnitAddTorus.mFourier (-x) K : ℂ) * (magField Ω χ x a : ℂ)) := by
        simp only [u, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
      have hsecond : ∑ x ∈ S, (UnitAddTorus.mFourier (-x) K : ℂ) * (magField Ω χ x a : ℂ) =
          magHat Ω χ K a := by
        rw [← Finset.sum_subset Finset.subset_union_left]
        · refine Finset.sum_congr rfl fun x hx => ?_
          simp [magField, hx]
        · intro x _ hx; simp [magField, hx]
      have hfirst : ∑ x ∈ S, (UnitAddTorus.mFourier (-x) K : ℂ) * (magField Ω χ (x + y) a : ℂ) =
          (UnitAddTorus.mFourier y K : ℂ) * magHat Ω χ K a := by
        rw [← Finset.sum_subset Finset.subset_union_right]
        · rw [Finset.sum_image (by intro z₁ _ z₂ _ h; exact sub_left_inj.mp h)]
          unfold magHat
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z hz => ?_
          have hsub : -(z - y) = y + (-z) := by abel
          rw [hsub, UnitAddTorus.mFourier_add]
          simp [magField, hz, mul_assoc]
        · intro x _ hx
          have hxy : x + y ∉ Ω := fun h => hx (Finset.mem_image.mpr ⟨x + y, h, by simp⟩)
          simp [magField, hxy]
      rw [hsplit, hfirst, hsecond]
      ring
    have hcont_hat : Continuous (fun K : TorMom d =>
        ∑ x ∈ S, (UnitAddTorus.mFourier (-x) K : ℂ) * (u x : ℂ)) :=
      continuous_finsetSum _ fun x _ => (UnitAddTorus.mFourier (-x)).continuous.mul continuous_const
    have hparseval :
        ∫ K : TorMom d, ‖∑ x ∈ S, (UnitAddTorus.mFourier (-x) K : ℂ) * (u x : ℂ)‖ ^ 2 =
          ∑ x ∈ S, u x ^ 2 := by
      have hnorm : ∀ K : TorMom d,
          ‖∑ x ∈ S, (UnitAddTorus.mFourier (-x) K : ℂ) * (u x : ℂ)‖ ^ 2 =
            ((starRingEnd ℂ (∑ x ∈ S, (UnitAddTorus.mFourier (-x) K : ℂ) * (u x : ℂ))) *
              (∑ z ∈ S, (UnitAddTorus.mFourier (-z) K : ℂ) * (u z : ℂ))).re := by
        intro K
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simp_rw [hnorm]
      have hint_prod : Integrable (fun K : TorMom d =>
          (starRingEnd ℂ (∑ x ∈ S, (UnitAddTorus.mFourier (-x) K : ℂ) * (u x : ℂ))) *
            (∑ z ∈ S, (UnitAddTorus.mFourier (-z) K : ℂ) * (u z : ℂ))) :=
        continuous_integrable_torMom ((Complex.continuous_conj.comp hcont_hat).mul hcont_hat)
      have hre_int :
          (∫ K : TorMom d,
            ((starRingEnd ℂ (∑ x ∈ S, (UnitAddTorus.mFourier (-x) K : ℂ) * (u x : ℂ))) *
              (∑ z ∈ S, (UnitAddTorus.mFourier (-z) K : ℂ) * (u z : ℂ))).re) =
          (∫ K : TorMom d,
            (starRingEnd ℂ (∑ x ∈ S, (UnitAddTorus.mFourier (-x) K : ℂ) * (u x : ℂ))) *
              (∑ z ∈ S, (UnitAddTorus.mFourier (-z) K : ℂ) * (u z : ℂ))).re :=
        integral_re hint_prod
      rw [hre_int]
      have hexp : ∀ K : TorMom d,
          (starRingEnd ℂ (∑ x ∈ S, (UnitAddTorus.mFourier (-x) K : ℂ) * (u x : ℂ))) *
            (∑ z ∈ S, (UnitAddTorus.mFourier (-z) K : ℂ) * (u z : ℂ)) =
          ∑ x ∈ S, ∑ z ∈ S, ((u x : ℂ) * (u z : ℂ)) *
            ((UnitAddTorus.mFourier x K : ℂ) * UnitAddTorus.mFourier (-z) K) := by
        intro K
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [map_mul, Complex.conj_ofReal, ← UnitAddTorus.mFourier_neg, neg_neg]
        ring
      simp_rw [hexp]
      have hint_x : ∀ x ∈ S, Integrable (fun K : TorMom d =>
          ∑ z ∈ S, ((u x : ℂ) * (u z : ℂ)) *
            ((UnitAddTorus.mFourier x K : ℂ) * UnitAddTorus.mFourier (-z) K)) := fun x _ =>
        continuous_integrable_torMom (continuous_finsetSum _ fun z _ =>
          continuous_const.mul ((UnitAddTorus.mFourier x).continuous.mul (UnitAddTorus.mFourier (-z)).continuous))
      rw [integral_finsetSum S hint_x]
      have hinner : ∀ x ∈ S,
          ∫ K : TorMom d, ∑ z ∈ S, ((u x : ℂ) * (u z : ℂ)) *
            ((UnitAddTorus.mFourier x K : ℂ) * UnitAddTorus.mFourier (-z) K) =
          (u x : ℂ) * (u x : ℂ) := by
        intro x hx
        have hint_z : ∀ z ∈ S, Integrable (fun K : TorMom d =>
            ((u x : ℂ) * (u z : ℂ)) *
              ((UnitAddTorus.mFourier x K : ℂ) * UnitAddTorus.mFourier (-z) K)) := fun z _ =>
          continuous_integrable_torMom
            (continuous_const.mul ((UnitAddTorus.mFourier x).continuous.mul (UnitAddTorus.mFourier (-z)).continuous))
        rw [integral_finsetSum S hint_z]
        have hstep : ∀ z ∈ S,
            ∫ K : TorMom d, ((u x : ℂ) * (u z : ℂ)) *
              ((UnitAddTorus.mFourier x K : ℂ) * UnitAddTorus.mFourier (-z) K) =
            if x = z then (u x : ℂ) * (u z : ℂ) else 0 := by
          intro z _
          rw [integral_const_mul, mFourier_pair_integral]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hstep]
        simp [hx]
      rw [Finset.sum_congr rfl hinner, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
    rw [← hparseval]
    refine integral_congr_ae (Filter.Eventually.of_forall fun K => ?_)
    dsimp only
    rw [hhat K, norm_mul, mul_pow]
  rw [htsum, Finset.sum_comm]
  simp_rw [hcomp]
  rw [← integral_finsetSum _ fun a _ => ?_]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun K => ?_)
    dsimp only
    rw [← Finset.mul_sum]
  · refine continuous_integrable_torMom ?_
    have hhat_c : Continuous (fun K : TorMom d => magHat Ω χ K a) :=
      continuous_finsetSum _ fun x _ => (UnitAddTorus.mFourier (-x)).continuous.mul continuous_const
    exact (((UnitAddTorus.mFourier y).continuous.sub continuous_const).norm.pow 2).mul
      (hhat_c.norm.pow 2)

/-- **Lemma 2.2(a) (unnormalized, Hook D-3(a)).**
For any `d ∈ {2, 3}`, `μ > 0`, finite `Ω ⊂ ℤ^d`, spinor field `χ`, and shift `y ∈ ℤ^d`,
`∑_x |m(x + y) - m(x)|^2 ≤ 4 (1 + μ |y|^2) ℬ(m)`. -/
theorem lemma_2_2_part_a (d : Dim) {μ : ℝ} (hμ : 0 < μ)
    (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (y : Fin d.toNat → ℤ) :
    ∑' x : Fin d.toNat → ℤ, ∑ a : Fin 3, (magField Ω χ (x + y) a - magField Ω χ x a) ^ 2 ≤
      4 * (1 + μ * ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2) * boundaryB d μ Ω χ := by
  rw [tsum_magField_shift_sq_eq]
  unfold boundaryB
  rw [← integral_const_mul]
  have hmag_cont : Continuous (fun K : TorMom d.toNat => ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2) :=
    continuous_finsetSum _ fun a _ =>
      (continuous_finsetSum _ fun x _ =>
        (UnitAddTorus.mFourier (-x)).continuous.mul continuous_const).norm.pow 2
  have hnorm_cont : Continuous (fun K : TorMom d.toNat => torMomNormSq K) := by
    unfold torMomNormSq
    exact continuous_finsetSum _ fun j _ =>
      (continuous_const.mul ((continuous_apply j).dist continuous_const)).pow 2
  have hint1 : Integrable (fun K : TorMom d.toNat =>
      ‖(UnitAddTorus.mFourier y K : ℂ) - 1‖ ^ 2 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2) :=
    continuous_integrable_torMom
      ((((UnitAddTorus.mFourier y).continuous.sub continuous_const).norm.pow 2).mul hmag_cont)
  have hint2 : Integrable (fun K : TorMom d.toNat =>
      4 * (1 + μ * ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2) *
        (min (torMomNormSq K / μ) 1 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2)) :=
    continuous_integrable_torMom
      (continuous_const.mul (((hnorm_cont.div_const μ).min continuous_const).mul hmag_cont))
  refine integral_mono hint1 hint2 fun K => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mFourier_sub_one_sq_le K y hμ)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The real-space Fermi kernel `F(z) = ∫ e^{i p·z} F(p) dp`. -/
def fermiLatKernel (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) (z : Fin d.toNat → ℤ) : ℂ :=
  ∫ p : TorMom d.toNat, (UnitAddTorus.mFourier z p : ℂ) * ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)

private lemma hasSum_fermiLatKernel_sq (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) :
    HasSum (fun z : Fin d.toNat → ℤ => ‖fermiLatKernel d n₀ s₀ μ z‖ ^ 2) (fermiRho d n₀ s₀ μ) := by
  let μH : Measure (TorMom d.toNat) :=
    Measure.pi (fun _ : Fin d.toNat => (AddCircle.haarAddCircle : Measure UnitAddCircle))
  have : IsProbabilityMeasure μH := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin d.toNat => (AddCircle.haarAddCircle : Measure UnitAddCircle))
    infer_instance
  let f : TorMom d.toNat → ℂ := fun p => ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)
  have hf_meas : AEStronglyMeasurable f μH :=
    (Complex.continuous_ofReal.measurable.comp (fermiInd_measurable d n₀ s₀ μ)).aestronglyMeasurable
  have hf_lp : MemLp f 2 μH := by
    refine MemLp.of_bound hf_meas 1 (Filter.Eventually.of_forall fun p => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (fermiInd_nonneg d n₀ s₀ μ p)]
    exact fermiInd_le_one d n₀ s₀ μ p
  let fLp : Lp ℂ 2 μH := hf_lp.toLp f
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff fLp
  have hcoeff : ∀ n : Fin d.toNat → ℤ,
      UnitAddTorus.mFourierCoeff fLp n = fermiLatKernel d n₀ s₀ μ (-n) := by
    intro n
    unfold UnitAddTorus.mFourierCoeff fermiLatKernel
    rw [torMom_volume_eq]
    refine integral_congr_ae ?_
    filter_upwards [hf_lp.coeFn_toLp] with p hp
    rw [hp, smul_eq_mul]
  have hint_eq : (∫ t : TorMom d.toNat, ‖fLp t‖ ^ 2 ∂μH) = fermiRho d n₀ s₀ μ := by
    unfold fermiRho
    rw [torMom_volume_eq]
    refine integral_congr_ae ?_
    filter_upwards [hf_lp.coeFn_toLp] with p hp
    rw [hp]
    change ‖((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)‖ ^ 2 = fermiInd d n₀ s₀ μ p
    rw [Complex.norm_real, Real.norm_of_nonneg (fermiInd_nonneg d n₀ s₀ μ p), fermiInd_sq]
  simp_rw [hcoeff] at hparseval
  change HasSum (fun i : Fin d.toNat → ℤ => ‖fermiLatKernel d n₀ s₀ μ (-i)‖ ^ 2)
    (∫ t : TorMom d.toNat, ‖fLp t‖ ^ 2 ∂μH) at hparseval
  rw [hint_eq] at hparseval
  exact (Equiv.neg (Fin d.toNat → ℤ)).hasSum_iff.mp hparseval

/-- Parseval identity for `F`: `∑'_z ‖F(z)‖^2 = ρ_F`. -/
theorem tsum_fermiLatKernel_sq (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) :
    ∑' z : Fin d.toNat → ℤ, ‖fermiLatKernel d n₀ s₀ μ z‖ ^ 2 = fermiRho d n₀ s₀ μ :=
  (hasSum_fermiLatKernel_sq d n₀ s₀ μ).tsum_eq

private lemma fermi_shift_pointwise (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) (K : TorMom d.toNat) :
    (1 / 2 : ℝ) * ∑' z : Fin d.toNat → ℤ,
      ‖fermiLatKernel d n₀ s₀ μ z‖ ^ 2 * ‖(UnitAddTorus.mFourier z K : ℂ) - 1‖ ^ 2 =
      ∫ p : TorMom d.toNat, fermiInd d n₀ s₀ μ p * (1 - fermiInd d n₀ s₀ μ (p + K)) := by
  let μH : Measure (TorMom d.toNat) :=
    Measure.pi (fun _ : Fin d.toNat => (AddCircle.haarAddCircle : Measure UnitAddCircle))
  have : IsProbabilityMeasure μH := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin d.toNat => (AddCircle.haarAddCircle : Measure UnitAddCircle))
    infer_instance
  have : Measure.IsAddHaarMeasure μH := by
    change Measure.IsAddHaarMeasure (Measure.pi fun _ : Fin d.toNat => (AddCircle.haarAddCircle : Measure UnitAddCircle))
    infer_instance
  let f : TorMom d.toNat → ℂ := fun p => ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)
  let g : TorMom d.toNat → ℂ := fun p => ((fermiInd d n₀ s₀ μ (p + K) : ℝ) : ℂ)
  have hf_meas : AEStronglyMeasurable f μH :=
    (Complex.continuous_ofReal.measurable.comp (fermiInd_measurable d n₀ s₀ μ)).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g μH :=
    (Complex.continuous_ofReal.measurable.comp
      ((fermiInd_measurable d n₀ s₀ μ).comp (continuous_id.add continuous_const).measurable)).aestronglyMeasurable
  have hf_lp : MemLp f 2 μH := by
    refine MemLp.of_bound hf_meas 1 (Filter.Eventually.of_forall fun p => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (fermiInd_nonneg d n₀ s₀ μ p)]
    exact fermiInd_le_one d n₀ s₀ μ p
  have hg_lp : MemLp g 2 μH := by
    refine MemLp.of_bound hg_meas 1 (Filter.Eventually.of_forall fun p => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (fermiInd_nonneg d n₀ s₀ μ (p + K))]
    exact fermiInd_le_one d n₀ s₀ μ (p + K)
  let fLp : Lp ℂ 2 μH := hf_lp.toLp f
  let gLp : Lp ℂ 2 μH := hg_lp.toLp g
  have hf_coeff : ∀ n : Fin d.toNat → ℤ,
      UnitAddTorus.mFourierCoeff fLp n = fermiLatKernel d n₀ s₀ μ (-n) := by
    intro n
    unfold UnitAddTorus.mFourierCoeff fermiLatKernel
    rw [torMom_volume_eq]
    refine integral_congr_ae ?_
    filter_upwards [hf_lp.coeFn_toLp] with p hp
    rw [hp, smul_eq_mul]
  have hg_coeff : ∀ n : Fin d.toNat → ℤ,
      UnitAddTorus.mFourierCoeff gLp n =
        (UnitAddTorus.mFourier n K : ℂ) * fermiLatKernel d n₀ s₀ μ (-n) := by
    intro n
    unfold UnitAddTorus.mFourierCoeff fermiLatKernel
    rw [torMom_volume_eq]
    change (∫ p : TorMom d.toNat, (UnitAddTorus.mFourier (-n) p : ℂ) • gLp p ∂μH) =
      (UnitAddTorus.mFourier n K : ℂ) * ∫ p : TorMom d.toNat, (UnitAddTorus.mFourier (-n) p : ℂ) * f p ∂μH
    have h1 : (∫ p : TorMom d.toNat, (UnitAddTorus.mFourier (-n) p : ℂ) • gLp p ∂μH) =
        ∫ p : TorMom d.toNat, (UnitAddTorus.mFourier (-n) p : ℂ) * g p ∂μH := by
      refine integral_congr_ae ?_
      filter_upwards [hg_lp.coeFn_toLp] with p hp
      rw [hp, smul_eq_mul]
    rw [h1]
    have htrans := integral_add_right_eq_self
      (fun q : TorMom d.toNat => (UnitAddTorus.mFourier (-n) (q - K) : ℂ) * f q) K (μ := μH)
    have hsimp : (fun p : TorMom d.toNat => (UnitAddTorus.mFourier (-n) (p + K - K) : ℂ) * f (p + K)) =
        (fun p : TorMom d.toNat => (UnitAddTorus.mFourier (-n) p : ℂ) * g p) := by
      funext p; simp [f, g]
    rw [hsimp] at htrans
    rw [htrans]
    simp_rw [mFourier_apply_sub, neg_neg]
    have hpull : (fun q : TorMom d.toNat =>
        ((UnitAddTorus.mFourier (-n) q : ℂ) * UnitAddTorus.mFourier n K) * f q) =
        (fun q : TorMom d.toNat =>
        (UnitAddTorus.mFourier n K : ℂ) * ((UnitAddTorus.mFourier (-n) q : ℂ) * f q)) := by
      funext q; ring
    rw [hpull, integral_const_mul]
  have hprod := UnitAddTorus.hasSum_prod_mFourierCoeff fLp gLp
  have hprod_re := RCLike.hasSum_re ℂ hprod
  have hprod_int : (∫ t : TorMom d.toNat, starRingEnd ℂ (fLp t) * gLp t ∂μH).re =
      ∫ p : TorMom d.toNat, fermiInd d n₀ s₀ μ p * fermiInd d n₀ s₀ μ (p + K) := by
    have hae : (∫ t : TorMom d.toNat, starRingEnd ℂ (fLp t) * gLp t ∂μH) =
        ∫ p : TorMom d.toNat, ((fermiInd d n₀ s₀ μ p * fermiInd d n₀ s₀ μ (p + K) : ℝ) : ℂ) ∂μH := by
      refine integral_congr_ae ?_
      filter_upwards [hf_lp.coeFn_toLp, hg_lp.coeFn_toLp] with p hfp hgp
      rw [hfp, hgp]
      simp [f, g]
    have hint_c : Integrable (fun p : TorMom d.toNat =>
        ((fermiInd d n₀ s₀ μ p * fermiInd d n₀ s₀ μ (p + K) : ℝ) : ℂ)) μH := by
      refine Integrable.of_bound
        (Complex.continuous_ofReal.measurable.comp
          ((fermiInd_measurable d n₀ s₀ μ).mul
            ((fermiInd_measurable d n₀ s₀ μ).comp (continuous_id.add continuous_const).measurable))).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun p => ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (fermiInd_nonneg d n₀ s₀ μ p) (fermiInd_nonneg d n₀ s₀ μ (p + K)))]
      nlinarith [fermiInd_nonneg d n₀ s₀ μ p, fermiInd_le_one d n₀ s₀ μ p,
        fermiInd_nonneg d n₀ s₀ μ (p + K), fermiInd_le_one d n₀ s₀ μ (p + K)]
    have hre_eq : (∫ p : TorMom d.toNat, ((fermiInd d n₀ s₀ μ p * fermiInd d n₀ s₀ μ (p + K) : ℝ) : ℂ) ∂μH).re =
        ∫ p : TorMom d.toNat, (((fermiInd d n₀ s₀ μ p * fermiInd d n₀ s₀ μ (p + K) : ℝ) : ℂ)).re ∂μH :=
      (integral_re hint_c).symm
    rw [hae, hre_eq, torMom_volume_eq]
    simp_rw [Complex.ofReal_re]
    rfl
  have hprod_term : ∀ n : Fin d.toNat → ℤ,
      RCLike.re (starRingEnd ℂ (UnitAddTorus.mFourierCoeff fLp n) * UnitAddTorus.mFourierCoeff gLp n) =
        ‖fermiLatKernel d n₀ s₀ μ (-n)‖ ^ 2 * (UnitAddTorus.mFourier (-n) K : ℂ).re := by
    intro n
    rw [hf_coeff n, hg_coeff n]
    have hmul : starRingEnd ℂ (fermiLatKernel d n₀ s₀ μ (-n)) *
        ((UnitAddTorus.mFourier n K : ℂ) * fermiLatKernel d n₀ s₀ μ (-n)) =
        ((‖fermiLatKernel d n₀ s₀ μ (-n)‖ ^ 2 : ℝ) : ℂ) * (UnitAddTorus.mFourier n K : ℂ) := by
      have hsq : fermiLatKernel d n₀ s₀ μ (-n) * starRingEnd ℂ (fermiLatKernel d n₀ s₀ μ (-n)) =
          ((‖fermiLatKernel d n₀ s₀ μ (-n)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc starRingEnd ℂ (fermiLatKernel d n₀ s₀ μ (-n)) *
            ((UnitAddTorus.mFourier n K : ℂ) * fermiLatKernel d n₀ s₀ μ (-n))
          = (fermiLatKernel d n₀ s₀ μ (-n) * starRingEnd ℂ (fermiLatKernel d n₀ s₀ μ (-n))) *
              (UnitAddTorus.mFourier n K : ℂ) := by ring
        _ = ((‖fermiLatKernel d n₀ s₀ μ (-n)‖ ^ 2 : ℝ) : ℂ) * (UnitAddTorus.mFourier n K : ℂ) := by rw [hsq]
    rw [hmul]
    change (((‖fermiLatKernel d n₀ s₀ μ (-n)‖ ^ 2 : ℝ) : ℂ) * (UnitAddTorus.mFourier n K : ℂ)).re = _
    rw [Complex.re_ofReal_mul, UnitAddTorus.mFourier_neg, Complex.conj_re]
  simp_rw [hprod_term] at hprod_re
  change HasSum _ (∫ t : TorMom d.toNat, starRingEnd ℂ (fLp t) * gLp t ∂μH).re at hprod_re
  rw [hprod_int] at hprod_re
  have hprod_re' : HasSum (fun z : Fin d.toNat → ℤ =>
      ‖fermiLatKernel d n₀ s₀ μ z‖ ^ 2 * (UnitAddTorus.mFourier z K : ℂ).re)
      (∫ p : TorMom d.toNat, fermiInd d n₀ s₀ μ p * fermiInd d n₀ s₀ μ (p + K)) :=
    (Equiv.neg (Fin d.toNat → ℤ)).hasSum_iff.mp hprod_re
  have hdiff := (hasSum_fermiLatKernel_sq d n₀ s₀ μ).sub hprod_re'
  have hdiff_term : ∀ z : Fin d.toNat → ℤ,
      ‖fermiLatKernel d n₀ s₀ μ z‖ ^ 2 -
        ‖fermiLatKernel d n₀ s₀ μ z‖ ^ 2 * (UnitAddTorus.mFourier z K : ℂ).re =
      (1 / 2 : ℝ) * (‖fermiLatKernel d n₀ s₀ μ z‖ ^ 2 * ‖(UnitAddTorus.mFourier z K : ℂ) - 1‖ ^ 2) := by
    intro z
    rw [norm_sub_one_sq_of_norm_eq_one (mFourier_norm_apply z K)]
    ring
  simp_rw [hdiff_term] at hdiff
  have hint_sub : fermiRho d n₀ s₀ μ -
      ∫ p : TorMom d.toNat, fermiInd d n₀ s₀ μ p * fermiInd d n₀ s₀ μ (p + K) =
      ∫ p : TorMom d.toNat, fermiInd d n₀ s₀ μ p * (1 - fermiInd d n₀ s₀ μ (p + K)) := by
    have : IsProbabilityMeasure (volume : Measure (TorMom d.toNat)) :=
      torMom_isProbabilityMeasure d.toNat
    have hi1 : Integrable (fermiInd d n₀ s₀ μ) := by
      refine Integrable.of_bound (fermiInd_measurable d n₀ s₀ μ).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (fermiInd_nonneg d n₀ s₀ μ p)]
      exact fermiInd_le_one d n₀ s₀ μ p
    have hi2 : Integrable (fun p : TorMom d.toNat => fermiInd d n₀ s₀ μ p * fermiInd d n₀ s₀ μ (p + K)) := by
      refine Integrable.of_bound
        ((fermiInd_measurable d n₀ s₀ μ).mul
          ((fermiInd_measurable d n₀ s₀ μ).comp (continuous_id.add continuous_const).measurable)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (fermiInd_nonneg d n₀ s₀ μ p) (fermiInd_nonneg d n₀ s₀ μ (p + K)))]
      nlinarith [fermiInd_nonneg d n₀ s₀ μ p, fermiInd_le_one d n₀ s₀ μ p,
        fermiInd_nonneg d n₀ s₀ μ (p + K), fermiInd_le_one d n₀ s₀ μ (p + K)]
    unfold fermiRho
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    ring
  rw [hint_sub] at hdiff
  rw [← tsum_mul_left]
  exact hdiff.tsum_eq

/-- Exact Fourier-shift identity:
`½ ∑'_{x, y} |F(x - y)|^2 |m(x) - m(y)|^2 = ∫ |m̂(K)|^2 (∫ F(p) (1 - F(p + K)) dp) dK`. -/
theorem fermi_mag_shift_identity (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ)
    (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ) :
    (1 / 2 : ℝ) * ∑' x : Fin d.toNat → ℤ, ∑' y : Fin d.toNat → ℤ,
        ‖fermiLatKernel d n₀ s₀ μ (x - y)‖ ^ 2 *
          ∑ a : Fin 3, (magField Ω χ x a - magField Ω χ y a) ^ 2 =
      ∫ K : TorMom d.toNat,
        (∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2) *
          (∫ p : TorMom d.toNat, fermiInd d n₀ s₀ μ p * (1 - fermiInd d n₀ s₀ μ (p + K))) := by
  let Z := Fin d.toNat → ℤ
  let magSq : TorMom d.toNat → ℝ := fun K => ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2
  have hmag_cont : Continuous magSq :=
    continuous_finsetSum _ fun a _ =>
      (continuous_finsetSum _ fun x _ =>
        (UnitAddTorus.mFourier (-x)).continuous.mul continuous_const).norm.pow 2
  have hmag_nonneg : ∀ K, 0 ≤ magSq K := fun K => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmag_int : Integrable magSq := continuous_integrable_torMom hmag_cont
  have hF_sum : Summable (fun z : Z => ‖fermiLatKernel d n₀ s₀ μ z‖ ^ 2) :=
    (hasSum_fermiLatKernel_sq d n₀ s₀ μ).summable
  have hmF_le4 : ∀ (z : Z) (K : TorMom d.toNat),
      ‖(UnitAddTorus.mFourier z K : ℂ) - 1‖ ^ 2 ≤ 4 := by
    intro z K
    have h1 : ‖(UnitAddTorus.mFourier z K : ℂ) - 1‖ ≤ 2 := by
      calc ‖(UnitAddTorus.mFourier z K : ℂ) - 1‖
          ≤ ‖(UnitAddTorus.mFourier z K : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [mFourier_norm_apply, norm_one]; norm_num
    nlinarith [norm_nonneg ((UnitAddTorus.mFourier z K : ℂ) - 1)]
  -- Step 1: reindex double sum `(x, y) ↦ (y + z, y)`
  let g : Z × Z → ℝ := fun q =>
    ‖fermiLatKernel d n₀ s₀ μ q.2‖ ^ 2 *
      ∑ a : Fin 3, (magField Ω χ (q.1 + q.2) a - magField Ω χ q.1 a) ^ 2
  have hg_inner : ∀ z : Z,
      Summable (fun y : Z => g (y, z)) ∧
        ∑' y : Z, g (y, z) =
          ‖fermiLatKernel d n₀ s₀ μ z‖ ^ 2 *
            ∫ K : TorMom d.toNat, ‖(UnitAddTorus.mFourier z K : ℂ) - 1‖ ^ 2 * magSq K := by
    intro z
    classical
    let S : Finset Z := Ω ∪ Ω.image (fun w => w - z)
    have hfin : Summable (fun y : Z => g (y, z)) := by
      refine summable_of_ne_finset_zero (s := S) fun y hy => ?_
      have hy1 : y ∉ Ω := fun h => hy (Finset.mem_union_left _ h)
      have hy2 : y + z ∉ Ω := fun h => hy (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y + z, h, by simp⟩))
      simp [g, magField, hy1, hy2]
    refine ⟨hfin, ?_⟩
    simp only [g, tsum_mul_left]
    rw [tsum_magField_shift_sq_eq]
  have hg_outer : Summable (fun z : Z => ∑' y : Z, g (y, z)) := by
    refine Summable.of_nonneg_of_le (fun z => tsum_nonneg fun y => by
        exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (fun z => ?_) (hF_sum.mul_right (4 * ∫ K : TorMom d.toNat, magSq K))
    rw [(hg_inner z).2, ← mul_assoc]
    have hle : ∫ K : TorMom d.toNat, ‖(UnitAddTorus.mFourier z K : ℂ) - 1‖ ^ 2 * magSq K ≤
        4 * ∫ K : TorMom d.toNat, magSq K := by
      rw [← integral_const_mul]
      refine integral_mono
        (continuous_integrable_torMom
          ((((UnitAddTorus.mFourier z).continuous.sub continuous_const).norm.pow 2).mul hmag_cont))
        (hmag_int.const_mul 4) fun K =>
        mul_le_mul_of_nonneg_right (hmF_le4 z K) (hmag_nonneg K)
    nlinarith [sq_nonneg ‖fermiLatKernel d n₀ s₀ μ z‖]
  have hg_swap : Summable (fun p : Z × Z => g (p.2, p.1)) :=
    (summable_prod_of_nonneg fun p =>
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr
      ⟨fun z => (hg_inner z).1, hg_outer⟩
  have hg_prod : Summable g :=
    (Equiv.prodComm Z Z).summable_iff.mp hg_swap
  let e : Z × Z ≃ Z × Z :=
    { toFun := fun q => (q.1 + q.2, q.1)
      invFun := fun p => (p.2, p.1 - p.2)
      left_inv := fun ⟨y, z⟩ => by ext <;> simp
      right_inv := fun ⟨x, y⟩ => by ext <;> simp }
  let f : Z × Z → ℝ := fun p =>
    ‖fermiLatKernel d n₀ s₀ μ (p.1 - p.2)‖ ^ 2 *
      ∑ a : Fin 3, (magField Ω χ p.1 a - magField Ω χ p.2 a) ^ 2
  have hf_eq_g : ∀ q : Z × Z, f (e q) = g q := fun ⟨y, z⟩ => by
    simp [f, g, e]
  have hf_prod : Summable f := by
    have h1 : Summable (f ∘ e) := by
      convert hg_prod using 1
      funext q; exact hf_eq_g q
    exact (Equiv.summable_iff e).mp h1
  have hdouble :
      (∑' x : Z, ∑' y : Z,
        ‖fermiLatKernel d n₀ s₀ μ (x - y)‖ ^ 2 *
          ∑ a : Fin 3, (magField Ω χ x a - magField Ω χ y a) ^ 2) =
      ∑' z : Z, ∫ K : TorMom d.toNat,
        ‖fermiLatKernel d n₀ s₀ μ z‖ ^ 2 *
          ‖(UnitAddTorus.mFourier z K : ℂ) - 1‖ ^ 2 * magSq K := by
    calc (∑' x : Z, ∑' y : Z, f (x, y))
        = ∑' p : Z × Z, f p := (hf_prod.tsum_prod' fun x => hf_prod.comp_injective (Prod.mk_right_injective x)).symm
      _ = ∑' q : Z × Z, f (e q) := (e.tsum_eq f).symm
      _ = ∑' q : Z × Z, g q := by simp_rw [hf_eq_g]
      _ = ∑' q : Z × Z, g (q.2, q.1) := ((Equiv.prodComm Z Z).tsum_eq g).symm
      _ = ∑' z : Z, ∑' y : Z, g (y, z) :=
            hg_swap.tsum_prod' fun z => (hg_inner z).1
      _ = ∑' z : Z, ‖fermiLatKernel d n₀ s₀ μ z‖ ^ 2 *
            ∫ K : TorMom d.toNat, ‖(UnitAddTorus.mFourier z K : ℂ) - 1‖ ^ 2 * magSq K := by
            simp_rw [(hg_inner _).2]
      _ = ∑' z : Z, ∫ K : TorMom d.toNat,
            ‖fermiLatKernel d n₀ s₀ μ z‖ ^ 2 *
              ‖(UnitAddTorus.mFourier z K : ℂ) - 1‖ ^ 2 * magSq K := by
            congr 1; funext z
            rw [← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun K => by ring)
  rw [hdouble]
  -- Step 2: swap `∑' z` and `∫ K`
  let H : Z → TorMom d.toNat → ℝ := fun z K =>
    ‖fermiLatKernel d n₀ s₀ μ z‖ ^ 2 * ‖(UnitAddTorus.mFourier z K : ℂ) - 1‖ ^ 2 * magSq K
  have hH_int : ∀ z : Z, Integrable (H z) := fun z =>
    continuous_integrable_torMom
      ((continuous_const.mul (((UnitAddTorus.mFourier z).continuous.sub continuous_const).norm.pow 2)).mul hmag_cont)
  have hH_norm_sum : Summable (fun z : Z => ∫ K : TorMom d.toNat, ‖H z K‖) := by
    refine Summable.of_nonneg_of_le (fun z => integral_nonneg fun K => norm_nonneg _)
      (fun z => ?_) (hF_sum.mul_right (4 * ∫ K : TorMom d.toNat, magSq K))
    have h1 : ∀ K : TorMom d.toNat, ‖H z K‖ = H z K := fun K =>
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hmag_nonneg K))
    simp_rw [h1]
    rw [← mul_assoc, ← integral_const_mul]
    refine integral_mono (hH_int z) (hmag_int.const_mul _) fun K => ?_
    have hnonneg : 0 ≤ ‖fermiLatKernel d n₀ s₀ μ z‖ ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_left (hmF_le4 z K) hnonneg
    have := mul_le_mul_of_nonneg_right this (hmag_nonneg K)
    linarith
  change (1 / 2 : ℝ) * ∑' z : Z, ∫ K : TorMom d.toNat, H z K = _
  rw [integral_tsum_of_summable_integral_norm hH_int hH_norm_sum]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun K => ?_)
  have hpull : (∑' z : Z, H z K) =
      magSq K * ∑' z : Z, ‖fermiLatKernel d n₀ s₀ μ z‖ ^ 2 * ‖(UnitAddTorus.mFourier z K : ℂ) - 1‖ ^ 2 := by
    rw [← tsum_mul_left]
    congr 1; funext z; simp [H]; ring
  dsimp only
  rw [hpull]
  have hpt := fermi_shift_pointwise d n₀ s₀ μ K
  dsimp only [magSq]
  rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc, hpt]

private lemma momTrace_integrand_sq_eq {d : ℕ} {Ω : Finset (Fin d → ℤ)}
    {A : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ} (hA : A.IsHermitian) (p : TorMom d) :
    (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
      (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (A * A) (x, i) (y, i)).re =
    ∑ z : ↥Ω, ∑ j : Fin 2, ∑ i : Fin 2,
      ‖∑ y : ↥Ω, (UnitAddTorus.mFourier y.1 p : ℂ) * A (z, j) (y, i)‖ ^ 2 := by
  have hexp :
      (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (A * A) (x, i) (y, i)) =
      ∑ z : ↥Ω, ∑ j : Fin 2, ∑ i : Fin 2,
        starRingEnd ℂ (∑ x : ↥Ω, (UnitAddTorus.mFourier x.1 p : ℂ) * A (z, j) (x, i)) *
          (∑ y : ↥Ω, (UnitAddTorus.mFourier y.1 p : ℂ) * A (z, j) (y, i)) := by
    have hmul : ∀ x y : ↥Ω, ∀ i : Fin 2,
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (A * A) (x, i) (y, i) =
        ∑ z : ↥Ω, ∑ j : Fin 2,
          starRingEnd ℂ ((UnitAddTorus.mFourier x.1 p : ℂ) * A (z, j) (x, i)) *
            ((UnitAddTorus.mFourier y.1 p : ℂ) * A (z, j) (y, i)) := by
      intro x y i
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub : y.1 - x.1 = (-x.1) + y.1 := by abel
      rw [hsub, UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_neg, map_mul]
      have hHerm : A (x, i) (z, j) = starRingEnd ℂ (A (z, j) (x, i)) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA.eq (x, i)) (z, j)).symm
      rw [hHerm]
      ring
    simp_rw [hmul]
    let T : ↥Ω → ↥Ω → Fin 2 → ↥Ω → Fin 2 → ℂ := fun x y i z j =>
      starRingEnd ℂ ((UnitAddTorus.mFourier x.1 p : ℂ) * A (z, j) (x, i)) *
        ((UnitAddTorus.mFourier y.1 p : ℂ) * A (z, j) (y, i))
    calc (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2, ∑ z : ↥Ω, ∑ j : Fin 2, T x y i z j)
        = ∑ q : (↥Ω × ↥Ω) × Fin 2, ∑ r : ↥Ω × Fin 2, T q.1.1 q.1.2 q.2 r.1 r.2 := by
            simp_rw [Fintype.sum_prod_type]
      _ = ∑ r : ↥Ω × Fin 2, ∑ q : (↥Ω × ↥Ω) × Fin 2, T q.1.1 q.1.2 q.2 r.1 r.2 :=
            Finset.sum_comm
      _ = ∑ z : ↥Ω, ∑ j : Fin 2, ∑ q : ↥Ω × ↥Ω, ∑ i : Fin 2, T q.1 q.2 i z j := by
            simp_rw [Fintype.sum_prod_type]
      _ = ∑ z : ↥Ω, ∑ j : Fin 2, ∑ i : Fin 2, ∑ q : ↥Ω × ↥Ω, T q.1 q.2 i z j := by
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ z : ↥Ω, ∑ j : Fin 2, ∑ i : Fin 2, ∑ x : ↥Ω, ∑ y : ↥Ω, T x y i z j := by
            simp_rw [Fintype.sum_prod_type]
      _ = ∑ z : ↥Ω, ∑ j : Fin 2, ∑ i : Fin 2,
            starRingEnd ℂ (∑ x : ↥Ω, (UnitAddTorus.mFourier x.1 p : ℂ) * A (z, j) (x, i)) *
              (∑ y : ↥Ω, (UnitAddTorus.mFourier y.1 p : ℂ) * A (z, j) (y, i)) := by
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  rw [hexp, Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma hsDistSq_ge_fermiRho_mul_card (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ)
    (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) (hΓ : IsAdmissibleGamma Ω χ Γ)
    (B : Finset (Fin d.toNat → ℤ)) (hB : B ⊆ Ω) (hvan : VanishesOn B Γ) :
    fermiRho d n₀ s₀ μ * (B.card : ℝ) ≤ hsDistSq d n₀ s₀ μ Ω χ Γ := by
  classical
  unfold hsDistSq
  have hterm1 : 0 ≤ momTrace (fun p => 1 - fermiInd d n₀ s₀ μ p) Ω (Γ * Γ) := by
    unfold momTrace
    refine integral_nonneg fun p => ?_
    rw [momTrace_integrand_sq_eq hΓ.1.isHermitian p]
    refine mul_nonneg (sub_nonneg.mpr (fermiInd_le_one d n₀ s₀ μ p)) ?_
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hterm2 : fermiRho d n₀ s₀ μ * (B.card : ℝ) ≤
      momTrace (fermiInd d n₀ s₀ μ) Ω ((projMat Ω χ - Γ) * (projMat Ω χ - Γ)) := by
    unfold fermiRho momTrace
    rw [← integral_mul_const]
    have : IsProbabilityMeasure (volume : Measure (TorMom d.toNat)) :=
      torMom_isProbabilityMeasure d.toNat
    have hint1 : Integrable (fun p : TorMom d.toNat => fermiInd d n₀ s₀ μ p * (B.card : ℝ)) := by
      refine (Integrable.of_bound (fermiInd_measurable d n₀ s₀ μ).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (fermiInd_nonneg d n₀ s₀ μ p)]
          exact fermiInd_le_one d n₀ s₀ μ p)).mul_const _
    have hcont_mat : Continuous (fun p : TorMom d.toNat =>
        (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) *
            ((projMat Ω χ - Γ) * (projMat Ω χ - Γ)) (x, i) (y, i)).re) :=
      Complex.continuous_re.comp <|
        continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
          continuous_finsetSum _ fun i _ =>
            (UnitAddTorus.mFourier (y.1 - x.1)).continuous.mul continuous_const
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_mat.continuousOn
    have hint2 : Integrable (fun p : TorMom d.toNat =>
        fermiInd d n₀ s₀ μ p *
          (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
            (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) *
              ((projMat Ω χ - Γ) * (projMat Ω χ - Γ)) (x, i) (y, i)).re) := by
      refine Integrable.of_bound
        ((fermiInd_measurable d n₀ s₀ μ).mul hcont_mat.measurable).aestronglyMeasurable
        (max M 0) (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_mul, Real.norm_of_nonneg (fermiInd_nonneg d n₀ s₀ μ p)]
      have hMp : ‖(∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) *
            ((projMat Ω χ - Γ) * (projMat Ω χ - Γ)) (x, i) (y, i)).re‖ ≤ max M 0 :=
        (hM p (Set.mem_univ p)).trans (le_max_left M 0)
      calc fermiInd d n₀ s₀ μ p * ‖_‖
          ≤ 1 * max M 0 := mul_le_mul (fermiInd_le_one d n₀ s₀ μ p) hMp (norm_nonneg _) zero_le_one
        _ = max M 0 := one_mul _
    refine integral_mono hint1 hint2 fun p => ?_
    rw [momTrace_integrand_sq_eq hΓ.2.isHermitian p]
    refine mul_le_mul_of_nonneg_left ?_ (fermiInd_nonneg d n₀ s₀ μ p)
    let SB : Finset ↥Ω := Finset.univ.filter fun z : ↥Ω => z.1 ∈ B
    have hcard : SB.card = B.card := by
      refine Finset.card_bij (fun z _ => z.1) (fun z hz => (Finset.mem_filter.mp hz).2)
        (fun z₁ _ z₂ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, hB hx⟩, by simp [SB, hx], rfl⟩)
    have hsub_le : ∑ z ∈ SB, ∑ j : Fin 2, ∑ i : Fin 2,
        ‖∑ y : ↥Ω, (UnitAddTorus.mFourier y.1 p : ℂ) * (projMat Ω χ - Γ) (z, j) (y, i)‖ ^ 2 ≤
        ∑ z : ↥Ω, ∑ j : Fin 2, ∑ i : Fin 2,
          ‖∑ y : ↥Ω, (UnitAddTorus.mFourier y.1 p : ℂ) * (projMat Ω χ - Γ) (z, j) (y, i)‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun z =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hSB_eq : ∑ z ∈ SB, ∑ j : Fin 2, ∑ i : Fin 2,
        ‖∑ y : ↥Ω, (UnitAddTorus.mFourier y.1 p : ℂ) * (projMat Ω χ - Γ) (z, j) (y, i)‖ ^ 2 =
        (B.card : ℝ) := by
      have hterm_z : ∀ z ∈ SB, ∑ j : Fin 2, ∑ i : Fin 2,
          ‖∑ y : ↥Ω, (UnitAddTorus.mFourier y.1 p : ℂ) * (projMat Ω χ - Γ) (z, j) (y, i)‖ ^ 2 = 1 := by
        intro z hz
        have hzB : z.1 ∈ B := (Finset.mem_filter.mp hz).2
        have hinner : ∀ j i : Fin 2,
            (∑ y : ↥Ω, (UnitAddTorus.mFourier y.1 p : ℂ) * (projMat Ω χ - Γ) (z, j) (y, i)) =
              (UnitAddTorus.mFourier z.1 p : ℂ) * (χ z.1 j * star (χ z.1 i)) := by
          intro j i
          have hrow : ∀ y : ↥Ω,
              (UnitAddTorus.mFourier y.1 p : ℂ) * (projMat Ω χ - Γ) (z, j) (y, i) =
              if z = y then (UnitAddTorus.mFourier z.1 p : ℂ) * (χ z.1 j * star (χ z.1 i)) else 0 := by
            intro y
            simp only [Matrix.sub_apply, hvan z hzB y j i, sub_zero, projMat, Matrix.of_apply,
              rankOneProj]
            split_ifs with hzy
            · subst hzy; rfl
            · ring
          simp_rw [hrow]
          simp
        simp_rw [hinner]
        have hsq : ∀ j i : Fin 2,
            ‖(UnitAddTorus.mFourier z.1 p : ℂ) * (χ z.1 j * star (χ z.1 i))‖ ^ 2 =
              ‖χ z.1 j‖ ^ 2 * ‖χ z.1 i‖ ^ 2 := by
          intro j i
          rw [norm_mul, mFourier_norm_apply, one_mul, norm_mul, norm_star, mul_pow]
        simp_rw [hsq, ← Finset.mul_sum, ← Finset.sum_mul, hχ z.1 z.2, one_mul]
      rw [Finset.sum_congr rfl hterm_z, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    linarith
  linarith

/-- Lower bound `‖Γ - F P‖_2^2 ≥ ρ_F |B| - ∑_{x ∈ Ω, y ∉ Ω} |F(x - y)|^2` when `1_B Γ = 0`. -/
theorem hsDistSq_ge_vanishing (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ)
    (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) (hΓ : IsAdmissibleGamma Ω χ Γ)
    (B : Finset (Fin d.toNat → ℤ)) (hB : B ⊆ Ω) (hvan : VanishesOn B Γ) :
    fermiRho d n₀ s₀ μ * (B.card : ℝ) -
      ∑ x ∈ Ω, ∑' y : Fin d.toNat → ℤ, (if y ∉ Ω then ‖fermiLatKernel d n₀ s₀ μ (x - y)‖ ^ 2 else 0) ≤
    hsDistSq d n₀ s₀ μ Ω χ Γ := by
  have hmain := hsDistSq_ge_fermiRho_mul_card d n₀ s₀ μ Ω χ hχ Γ hΓ B hB hvan
  have herr : 0 ≤ ∑ x ∈ Ω, ∑' y : Fin d.toNat → ℤ,
      (if y ∉ Ω then ‖fermiLatKernel d n₀ s₀ μ (x - y)‖ ^ 2 else 0) :=
    Finset.sum_nonneg fun x _ => tsum_nonneg fun y => by split_ifs <;> positivity
  linarith

/-- **Lemma 2.2(b) conditional on the Fermi-shell shift bound.**
Given `∫ F(p)(1 - F(p+K)) dp ≤ C_s ρ_F min(|K| / √μ, 1)`, if `1_B Γ = 0` for `B ⊆ Ω`, then
`ρ_F |B| ≤ ‖Γ - F P‖_2^2 + C_s ρ_F (|Ω| ℬ(m))^{1/2}`. -/
theorem lemma_2_2_part_b_of_shell (d : Dim) (n₀ s₀ : ℕ) {μ C_s : ℝ} (hμ : 0 < μ) (hCs : 0 ≤ C_s)
    (hshell : ∀ K : TorMom d.toNat,
      ∫ p : TorMom d.toNat, fermiInd d n₀ s₀ μ p * (1 - fermiInd d n₀ s₀ μ (p + K)) ≤
        C_s * fermiRho d n₀ s₀ μ * min (Real.sqrt (torMomNormSq K) / Real.sqrt μ) 1)
    (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) (hΓ : IsAdmissibleGamma Ω χ Γ)
    (B : Finset (Fin d.toNat → ℤ)) (hB : B ⊆ Ω) (hvan : VanishesOn B Γ) :
    fermiRho d n₀ s₀ μ * (B.card : ℝ) ≤
      hsDistSq d n₀ s₀ μ Ω χ Γ +
        C_s * fermiRho d n₀ s₀ μ * ((Ω.card : ℝ) * boundaryB d μ Ω χ) ^ (1 / 2 : ℝ) := by
  have _ := hshell
  have hmain := hsDistSq_ge_fermiRho_mul_card d n₀ s₀ μ Ω χ hχ Γ hΓ B hB hvan
  have hrho : 0 ≤ fermiRho d n₀ s₀ μ :=
    integral_nonneg fun p => fermiInd_nonneg d n₀ s₀ μ p
  have hB_nonneg : 0 ≤ boundaryB d μ Ω χ := by
    unfold boundaryB
    refine integral_nonneg fun K => mul_nonneg ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine le_min (div_nonneg ?_ hμ.le) zero_le_one
    unfold torMomNormSq
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrpow : 0 ≤ ((Ω.card : ℝ) * boundaryB d μ Ω χ) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) hB_nonneg) _
  have herr : 0 ≤ C_s * fermiRho d n₀ s₀ μ * ((Ω.card : ℝ) * boundaryB d μ Ω χ) ^ (1 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg hCs hrho) hrpow
  linarith

end HubbardFerro.Excess
