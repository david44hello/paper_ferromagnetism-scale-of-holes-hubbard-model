-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Defs
public import HubbardPlane.Pair.TimeCore
public import HubbardPlane.Pair.TimeFactsR
public import HubbardPlane.Pair.TimeFactsZ

/-! # Theorem 5.3 for `ℝ^d` and for `ℤ^d` -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open MeasureTheory
open HubbardTexture (IsProj hatMat hatVec IsFrame TorMom latHatMat latHatVec IsLatFrame pairZsq)
open scoped Matrix

private theorem momentum_weight {M : Type*} [AddCommGroup M] {G : Type*} [NormedAddCommGroup G] {q : M → G}
    {w : M → ℝ} (hqw : IsMomentumMap q w) (p : M) : w p = ‖q p‖ ^ 2 := by
  have h := hqw.2 p 0
  rw [hqw.1, sub_zero, sub_zero] at h
  exact h.symm

private theorem momentum_nonneg {M : Type*} [AddCommGroup M] {G : Type*} [NormedAddCommGroup G] {q : M → G}
    {w : M → ℝ} (hqw : IsMomentumMap q w) (p : M) : 0 ≤ w p := by
  rw [momentum_weight hqw p]
  exact sq_nonneg _

private theorem momentum_symm {M : Type*} [AddCommGroup M] {G : Type*} [NormedAddCommGroup G] {q : M → G}
    {w : M → ℝ} (hqw : IsMomentumMap q w) (p : M) : w (-p) = w p := by
  have h := hqw.2 0 p
  rw [hqw.1, zero_sub, norm_neg, zero_sub] at h
  rw [← h, momentum_weight hqw p]

private theorem momentum_sub {M : Type*} [AddCommGroup M] {G : Type*} [NormedAddCommGroup G] {q : M → G}
    {w : M → ℝ} (hqw : IsMomentumMap q w) (p p' : M) : w (p - p') ≤ 4 * ((1 + w p) * (1 + w p')) := by
  rw [← hqw.2 p p', momentum_weight hqw p, momentum_weight hqw p']
  have h1 : ‖q p - q p'‖ ^ 2 ≤ (‖q p‖ + ‖q p'‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
  nlinarith [h1, sq_nonneg (‖q p‖ - ‖q p'‖), sq_nonneg ‖q p‖, sq_nonneg ‖q p'‖, sq_nonneg (‖q p‖ * ‖q p'‖)]

private theorem momentum_continuous {M : Type*} [AddCommGroup M] [TopologicalSpace M] {G : Type*}
    [NormedAddCommGroup G] {q : M → G} {w : M → ℝ} (hq : Continuous q) (hqw : IsMomentumMap q w) :
    Continuous w := by
  have h : w = fun p => ‖q p‖ ^ 2 := funext (momentum_weight hqw)
  rw [h]
  exact hq.norm.pow 2

/-- `dp / (2π)^d` is a Haar measure. -/
private theorem momMeasure_haar (d : ℕ) : (momMeasure d).IsAddHaarMeasure := by
  have h0 : ENNReal.ofReal ((2 * Real.pi) ^ d)⁻¹ ≠ 0 := by
    have hpos : (0 : ℝ) < ((2 * Real.pi) ^ d)⁻¹ := inv_pos.mpr (pow_pos Real.two_pi_pos d)
    exact (ENNReal.ofReal_pos.mpr hpos).ne'
  unfold momMeasure
  exact Measure.IsAddHaarMeasure.smul _ h0 ENNReal.ofReal_ne_top

/-- A Haar measure on a compact commutative group is invariant under `p ↦ -p`. -/
private theorem neg_of_compact {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (ν : Measure K) (h : ν.IsAddHaarMeasure) :
    ν.IsNegInvariant := by
  haveI : ν.IsAddHaarMeasure := h
  first
    | infer_instance
    | exact Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular ν
    | exact Measure.IsAddHaarMeasure.isNegInvariant_of_regular ν

/-- The measure on `ℝ/ℤ` is invariant under `p ↦ -p`. -/
private theorem circle_neg : (volume : Measure UnitAddCircle).IsNegInvariant := by
  first
    | exact neg_of_compact (K := UnitAddCircle) volume inferInstance
    | infer_instance
    | (refine ⟨?_⟩
       have hmp := AddCircle.measurePreserving_mk (1 : ℝ) (0 : ℝ)
       have hmp' := AddCircle.measurePreserving_mk (1 : ℝ) (-1 : ℝ)
       have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
         (measurableSet_Ico (a := (-1 : ℝ)) (b := 0))
       have h2 : (Neg.neg ⁻¹' Set.Ico (-1 : ℝ) 0) = Set.Ioc (0 : ℝ) (0 + 1) := by
         ext x
         simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
         constructor
         · intro hx
           exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
         · intro hx
           exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
       rw [h2] at h1
       have h3 : (volume : Measure ℝ).restrict (Set.Ico (-1) 0) = volume.restrict (Set.Ioc (-1) (-1 + 1)) := by
         rw [show (-1 : ℝ) + 1 = 0 by norm_num]
         exact Measure.restrict_congr_set Ico_ae_eq_Ioc
       calc Measure.map Neg.neg (volume : Measure UnitAddCircle)
           = Measure.map Neg.neg (Measure.map (fun x : ℝ => (x : UnitAddCircle))
               (volume.restrict (Set.Ioc (0 : ℝ) (0 + 1)))) := by rw [hmp.map_eq]
         _ = Measure.map (fun x : ℝ => -(x : UnitAddCircle)) (volume.restrict (Set.Ioc (0 : ℝ) (0 + 1))) :=
             Measure.map_map measurable_neg hmp.measurable
         _ = Measure.map (fun x : ℝ => (x : UnitAddCircle))
               (Measure.map Neg.neg (volume.restrict (Set.Ioc (0 : ℝ) (0 + 1)))) :=
             (Measure.map_map hmp.measurable measurable_neg).symm
         _ = Measure.map (fun x : ℝ => (x : UnitAddCircle)) (volume.restrict (Set.Ioc (-1 : ℝ) (-1 + 1))) := by
             rw [h1.map_eq, h3]
         _ = volume := hmp'.map_eq)

/-- The invariance under `p ↦ -p` goes over to finite powers. -/
private theorem pi_neg_invariant {K : Type*} [AddCommGroup K] [MeasureSpace K] [MeasurableNeg K]
    [SigmaFinite (volume : Measure K)] (h : (volume : Measure K).IsNegInvariant) (d : ℕ) :
    (volume : Measure (Fin d → K)).IsNegInvariant := by
  haveI : (volume : Measure K).IsNegInvariant := h
  first
    | infer_instance
    | exact Measure.pi.isNegInvariant (fun _ : Fin d => (volume : Measure K))

/-- The measure on the torus is invariant under `p ↦ -p`. -/
private theorem torus_neg (d : ℕ) : (volume : Measure (TorMom d)).IsNegInvariant := by
  first
    | exact pi_neg_invariant (K := UnitAddCircle) circle_neg d
    | exact neg_of_compact (K := TorMom d) volume inferInstance

/-- If `{0}` has measure zero, then `K ≠ 0` holds almost everywhere. -/
private theorem ae_ne_zero {M : Type*} [Zero M] [MeasurableSpace M] {ν : Measure M} (h0 : ν {0} = 0) :
    ∀ᵐ K ∂ν, K ≠ 0 := by
  rw [ae_iff]
  have h : {K : M | ¬ K ≠ 0} = {0} := by
    ext K
    simp
  rw [h]
  exact h0

/-- For `d ≥ 1`, `{0}` has measure zero under `dp / (2π)^d`. -/
private theorem momMeasure_singleton_zero {d : ℕ} (hd : 0 < d) :
    momMeasure d ({0} : Set (Mom d)) = 0 := by
  haveI : (momMeasure d).IsAddHaarMeasure := momMeasure_haar d
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : Nontrivial (Mom d) := by
    first
      | infer_instance
      | (refine ⟨WithLp.toLp 2 (fun _ : Fin d => (1 : ℝ)), 0, ?_⟩
         intro h
         have h1 := congrFun (congrArg WithLp.ofLp h) ⟨0, hd⟩
         simp at h1)
  obtain ⟨v, hv⟩ := exists_ne (0 : Mom d)
  let x : ℕ → Mom d := fun k => ((k : ℝ) + 1)⁻¹ • v
  have hx_inj : Function.Injective x := by
    intro k j h
    have hsub : (((k : ℝ) + 1)⁻¹ - ((j : ℝ) + 1)⁻¹) • v = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr h
    rcases smul_eq_zero.mp hsub with h1 | h1
    · have h2 : ((k : ℝ) + 1)⁻¹ = ((j : ℝ) + 1)⁻¹ := sub_eq_zero.mp h1
      have h3 : (k : ℝ) + 1 = (j : ℝ) + 1 := by
        rw [← inv_inv ((k : ℝ) + 1), h2, inv_inv]
      exact Nat.cast_injective (by linarith : (k : ℝ) = (j : ℝ))
    · exact absurd h1 hv
  have hmem : ∀ k : ℕ, x k ∈ Metric.closedBall (0 : Mom d) ‖v‖ := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs]
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hinv : |((k : ℝ) + 1)⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_eq_one_div, div_le_one hpos]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    calc |((k : ℝ) + 1)⁻¹| * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hinv (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  have hsing : ∀ a : Mom d, momMeasure d {a} = momMeasure d {0} := by
    intro a
    have hpre : (fun p : Mom d => a + p) ⁻¹' {a} = {0} := by
      ext p
      simp
    rw [← hpre, measure_preimage_add]
  have hfin : momMeasure d (Metric.closedBall (0 : Mom d) ‖v‖) ≠ ⊤ :=
    ((isCompact_closedBall (0 : Mom d) ‖v‖).measure_lt_top (μ := momMeasure d)).ne
  have hbound : ∀ N : ℕ,
      (N : ENNReal) * momMeasure d {0} ≤ momMeasure d (Metric.closedBall (0 : Mom d) ‖v‖) := by
    intro N
    have hsub : (⋃ k ∈ Finset.range N, ({x k} : Set (Mom d))) ⊆ Metric.closedBall (0 : Mom d) ‖v‖ :=
      Set.iUnion₂_subset fun k _ => Set.singleton_subset_iff.mpr (hmem k)
    have hdisj : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint (fun k => ({x k} : Set (Mom d))) := by
      intro i _ j _ hij
      exact Set.disjoint_singleton.mpr (fun h => hij (hx_inj h))
    calc (N : ENNReal) * momMeasure d {0}
        = ∑ _k ∈ Finset.range N, momMeasure d {0} := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ k ∈ Finset.range N, momMeasure d {x k} :=
            Finset.sum_congr rfl fun k _ => (hsing (x k)).symm
      _ = momMeasure d (⋃ k ∈ Finset.range N, ({x k} : Set (Mom d))) :=
            (measure_biUnion_finset hdisj (fun k _ => measurableSet_singleton (x k))).symm
      _ ≤ momMeasure d (Metric.closedBall (0 : Mom d) ‖v‖) := measure_mono hsub
  by_contra ha
  have ha_top : momMeasure d {0} ≠ ⊤ := by
    have h1 := hbound 1
    simp only [Nat.cast_one, one_mul] at h1
    exact ne_top_of_le_ne_top hfin h1
  have ha_pos : 0 < (momMeasure d {0}).toReal := ENNReal.toReal_pos ha ha_top
  obtain ⟨N, hN⟩ :=
    exists_nat_gt ((momMeasure d (Metric.closedBall (0 : Mom d) ‖v‖)).toReal / (momMeasure d {0}).toReal)
  have hle := ENNReal.toReal_mono hfin (hbound N)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle
  have hlt : (momMeasure d (Metric.closedBall (0 : Mom d) ‖v‖)).toReal <
      (N : ℝ) * (momMeasure d {0}).toReal :=
    (div_lt_iff₀ ha_pos).mp hN
  linarith

/-- Every singleton in `ℝ/ℤ` has measure zero. -/
private theorem circle_singleton_zero (y : UnitAddCircle) :
    (volume : Measure UnitAddCircle) {y} = 0 := by
  have hmp := AddCircle.measurePreserving_mk (1 : ℝ) (0 : ℝ)
  rw [← hmp.map_eq, Measure.map_apply hmp.measurable (measurableSet_singleton y)]
  obtain ⟨x0, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hsub : (fun x : ℝ => (x : UnitAddCircle)) ⁻¹' {(x0 : UnitAddCircle)} ⊆
      Set.range (fun k : ℤ => x0 + (k : ℝ)) := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hx
    obtain ⟨k, hk⟩ := hx
    refine ⟨-k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    simp only [Int.cast_neg]
    linarith
  exact le_antisymm
    ((Measure.restrict_apply_le _ _).trans
      (measure_mono_null hsub ((Set.countable_range _).measure_zero volume)).le)
    zero_le

/-- For `d ≥ 1`, every singleton in the torus `(ℝ/ℤ)^d` has measure zero. -/
private theorem torus_singleton_zero {d : ℕ} (hd : 0 < d) (x : TorMom d) :
    (volume : Measure (TorMom d)) {x} = 0 := by
  have hsub : ({x} : Set (TorMom d)) ⊆
      Set.univ.pi (fun i : Fin d => if i = ⟨0, hd⟩ then {x i} else Set.univ) := by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    intro i _
    dsimp only
    by_cases hi : i = ⟨0, hd⟩ <;> simp [hi]
  have hmeas : (volume : Measure (TorMom d))
      (Set.univ.pi (fun i : Fin d => if i = ⟨0, hd⟩ then {x i} else Set.univ)) = 0 := by
    change Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle)) _ = 0
    rw [Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) ?_
    rw [if_pos rfl]
    exact circle_singleton_zero (x ⟨0, hd⟩)
  exact measure_mono_null hsub hmeas

/-- The bound on `‖Φ‖²` from the linear bound on `‖Φ‖`. -/
private theorem growth_sq {a C s : ℝ} (ha : 0 ≤ a) (h : a ≤ C * (1 + s)) :
    a ^ 2 ≤ 2 * C ^ 2 * (1 + s ^ 2) := by
  have h1 : a ^ 2 ≤ (C * (1 + s)) ^ 2 := pow_le_pow_left₀ ha h 2
  nlinarith [h1, sq_nonneg (C * (1 - s))]

/-- For a finite measure the negative part `(w - μ)_-` is integrable. -/
private theorem negE_integrable {M : Type*} [AddCommGroup M] [MeasurableSpace M] {ν : Measure M} [IsFiniteMeasure ν]
    {w : M → ℝ} (hw : Measurable w) (hw0 : ∀ p, 0 ≤ w p) {μ : ℝ} (hμ : 0 < μ) : Integrable (negE w μ) ν := by
  have hm : Measurable (negE w μ) := by
    show Measurable fun p => max 0 (μ - w p)
    exact measurable_const.max (measurable_const.sub hw)
  refine Integrable.of_bound hm.aestronglyMeasurable μ (Filter.Eventually.of_forall fun p => ?_)
  show ‖max 0 (μ - w p)‖ ≤ μ
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le hμ.le (by linarith [hw0 p])

variable {d n : ℕ} {G : Type*} [NormedAddCommGroup G] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]

/-- **Theorem 5.3**, for `X = ℝ^d` with `d ≥ 1`. Here `q` is a continuous map to a normed group with the identities
(5.1) for `w`, and `w(p) ≤ C (1 + |p|²)`. The matrices `P(x)` are orthogonal projections in `ℂ²` of rank at most one,
measurable in `x`, with `|Ω| = ∫ tr P(x) dx < ∞`, where `Ω` is the set with `P(x) ≠ 0`, and `ψ_1, …, ψ_n` is an
orthonormal basis of the range of the projection `Γ ≤ P`, with rapidly decreasing Fourier transforms. Further, `Φ` is
a measurable map to a separable real Hilbert space with `‖Φ(p)‖ ≤ C (1 + |p|)`, `0 ≤ θ < 1`, `μ > 0`, `e_-` is
integrable, and for every `K ≠ 0` one has `𝓓(p, p + K) > 0` for almost every `p`. In the second part `Ξ(K) ≥ 0` is
asked for almost every `K` only. -/
theorem theorem_5_3_continuum (hd : 0 < d) (q : Mom d → G) (w : Mom d → ℝ) (hq : Continuous q) (hqw : IsMomentumMap q w)
    (hw1 : ∃ C, ∀ p, w p ≤ C * (1 + ‖p‖ ^ 2)) (P : Mom d → Matrix (Fin 2) (Fin 2) ℂ) (hP : Measurable P)
    (hproj : ∀ x, IsProj (P x) ∧ (P x).trace.re ≤ 1) (htr : Integrable fun x => (P x).trace.re) (ψ : Fin n → Mom d → Fin 2 → ℂ)
    (hψ : IsFrame P ψ) (Φ : Mom d → F) (hΦ : Measurable Φ) (hΦ1 : ∃ C, ∀ p, ‖Φ p‖ ≤ C * (1 + ‖p‖))
    (θ μ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hμ : 0 < μ) (hint : Integrable (negE w μ) (momMeasure d))
    (hD : ∀ K, K ≠ 0 → ∀ᵐ p ∂momMeasure d, 0 < pairD w μ Φ p (p + K)) :
    eintegral (momMeasure d) (fun K => (pairZsq (hatMat fun x => signN (P x)) K : EReal) * pairJ (momMeasure d) θ w μ Φ K) ≤
      ((timeQ (momMeasure d) θ w (hatMat fun x => signN (P x)) (fun j => hatVec (ψ j)) - μ * n +
        (∫ x, (P x).trace.re) * ∫ p, negE w μ p ∂momMeasure d : ℝ) : EReal) ∧
    ((∀ᵐ K ∂momMeasure d, 0 ≤ pairJ (momMeasure d) θ w μ Φ K) →
      -((∫ x, (P x).trace.re) * ∫ p, negE w μ p ∂momMeasure d) ≤
        timeQ (momMeasure d) θ w (hatMat fun x => signN (P x)) (fun j => hatVec (ψ j)) - μ * n) := by
  haveI : (momMeasure d).IsAddHaarMeasure := momMeasure_haar d
  have hW : Measurable (fun p : Mom d => ‖p‖ ^ 2) := (continuous_norm.pow 2).measurable
  have hW0 : ∀ p : Mom d, 0 ≤ ‖p‖ ^ 2 := fun p => sq_nonneg ‖p‖
  have hW1 : ∃ C, ∀ p : Mom d, ‖p‖ ^ 2 ≤ C * (1 + ‖p‖ ^ 2) := ⟨1, fun p => by linarith⟩
  have hw : Measurable w := (momentum_continuous hq hqw).measurable
  have hw0 : ∀ p, 0 ≤ w p := momentum_nonneg hqw
  have hws : ∀ p, w (-p) = w p := momentum_symm hqw
  have hwd : ∃ C, ∀ p p' : Mom d, w (p - p') ≤ C * ((1 + ‖p‖ ^ 2) * (1 + ‖p'‖ ^ 2)) := by
    obtain ⟨C, hC⟩ := hw1
    have hC0 : 0 ≤ C := by
      have h0 : w 0 ≤ C := by simpa using hC 0
      linarith [hw0 0]
    refine ⟨2 * C, fun p p' => ?_⟩
    have h1 : ‖p - p'‖ ^ 2 ≤ (‖p‖ + ‖p'‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le p p') 2
    have h2 : 1 + ‖p - p'‖ ^ 2 ≤ 2 * ((1 + ‖p‖ ^ 2) * (1 + ‖p'‖ ^ 2)) := by
      nlinarith [h1, sq_nonneg (‖p‖ - ‖p'‖), mul_nonneg (sq_nonneg ‖p‖) (sq_nonneg ‖p'‖)]
    calc w (p - p')
        ≤ C * (1 + ‖p - p'‖ ^ 2) := hC (p - p')
      _ ≤ C * (2 * ((1 + ‖p‖ ^ 2) * (1 + ‖p'‖ ^ 2))) := mul_le_mul_of_nonneg_left h2 hC0
      _ = 2 * C * ((1 + ‖p‖ ^ 2) * (1 + ‖p'‖ ^ 2)) := by ring
  have hΦ2 : ∃ C, ∀ p : Mom d, ‖Φ p‖ ^ 2 ≤ C * (1 + ‖p‖ ^ 2) := by
    obtain ⟨C, hC⟩ := hΦ1
    exact ⟨2 * C ^ 2, fun p => growth_sq (norm_nonneg _) (hC p)⟩
  have hD' : ∀ᵐ K ∂momMeasure d, ∀ᵐ p ∂momMeasure d, 0 < pairD w μ Φ p (p + K) :=
    (ae_ne_zero (momMeasure_singleton_zero hd)).mono fun K hK => hD K hK
  obtain ⟨hT, hN⟩ := timeData_continuum P hP hproj htr ψ hψ (fun p => ‖p‖ ^ 2) hW hW0 hW1
  rw [hN]
  exact time_core hW hW0 hw hw0 hws hw1 hwd hT Φ hΦ hΦ2 θ μ hμ hint hD'

/-- **Theorem 5.3**, for `X = ℤ^d` with `d ≥ 1`, with sums over `x` and the torus of momenta with its probability
measure. Here `q` is a continuous map to a normed group with the identities (5.1) for `w`. The matrices `P(x)` are
orthogonal projections in `ℂ²` of rank at most one with `|Ω| = ∑_x tr P(x) < ∞`, where `Ω` is the set with `P(x) ≠ 0`,
and `ψ_1, …, ψ_n` is an orthonormal basis in `ℓ²` of the range of the projection `Γ ≤ P`. Further, `Φ` is a bounded
measurable map to a separable real Hilbert space, `0 ≤ θ < 1`, `μ > 0`, and for every `K ≠ 0` one has
`𝓓(p, p + K) > 0` for almost every `p`. In the second part `Ξ(K) ≥ 0` is asked for almost every `K` only. -/
theorem theorem_5_3_lattice (hd : 0 < d) (q : TorMom d → G) (w : TorMom d → ℝ) (hq : Continuous q) (hqw : IsMomentumMap q w)
    (P : (Fin d → ℤ) → Matrix (Fin 2) (Fin 2) ℂ) (hproj : ∀ x, IsProj (P x) ∧ (P x).trace.re ≤ 1)
    (htr : Summable fun x => (P x).trace.re) (ψ : Fin n → (Fin d → ℤ) → Fin 2 → ℂ) (hψ : IsLatFrame P ψ) (Φ : TorMom d → F)
    (hΦ : Measurable Φ) (hΦ1 : ∃ C, ∀ p, ‖Φ p‖ ≤ C) (θ μ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hμ : 0 < μ)
    (hD : ∀ K, K ≠ 0 → ∀ᵐ p, 0 < pairD w μ Φ p (p + K)) :
    eintegral volume (fun K => (pairZsq (latHatMat fun x => signN (P x)) K : EReal) * pairJ volume θ w μ Φ K) ≤
      ((timeQ volume θ w (latHatMat fun x => signN (P x)) (fun j => latHatVec (ψ j)) - μ * n +
        (∑' x, (P x).trace.re) * ∫ p, negE w μ p : ℝ) : EReal) ∧
    ((∀ᵐ K, 0 ≤ pairJ volume θ w μ Φ K) →
      -((∑' x, (P x).trace.re) * ∫ p, negE w μ p) ≤
        timeQ volume θ w (latHatMat fun x => signN (P x)) (fun j => latHatVec (ψ j)) - μ * n) := by
  haveI : (volume : Measure (TorMom d)).IsNegInvariant := torus_neg d
  have hwc : Continuous w := momentum_continuous hq hqw
  have hw : Measurable w := hwc.measurable
  have hw0 : ∀ p, 0 ≤ w p := momentum_nonneg hqw
  have hws : ∀ p, w (-p) = w p := momentum_symm hqw
  have hwB : ∃ C, ∀ p, w p ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := TorMom d)).exists_bound_of_continuousOn hwc.continuousOn
    exact ⟨C, fun p => (Real.le_norm_self _).trans (hC p (Set.mem_univ p))⟩
  have hw1 : ∃ C, ∀ p, w p ≤ C * (1 + w p) := ⟨1, fun p => by linarith⟩
  have hwd : ∃ C, ∀ p p', w (p - p') ≤ C * ((1 + w p) * (1 + w p')) := ⟨4, momentum_sub hqw⟩
  have hΦ2 : ∃ C, ∀ p, ‖Φ p‖ ^ 2 ≤ C * (1 + w p) := by
    obtain ⟨C, hC⟩ := hΦ1
    refine ⟨C ^ 2, fun p => ?_⟩
    have h1 : ‖Φ p‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC p) 2
    nlinarith [h1, mul_nonneg (sq_nonneg C) (hw0 p)]
  have hint : Integrable (negE w μ) (volume : Measure (TorMom d)) := negE_integrable hw hw0 hμ
  have hD' : ∀ᵐ K, ∀ᵐ p, 0 < pairD w μ Φ p (p + K) :=
    (ae_ne_zero (torus_singleton_zero hd 0)).mono fun K hK => hD K hK
  obtain ⟨hT, hN⟩ := timeData_lattice P hproj htr ψ hψ w hw hw0 hwB
  rw [hN]
  exact time_core hw hw0 hw hw0 hws hw1 hwd hT Φ hΦ hΦ2 θ μ hμ hint hD'

end HubbardPlane
