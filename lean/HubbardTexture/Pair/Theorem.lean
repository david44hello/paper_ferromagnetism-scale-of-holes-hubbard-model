-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Defs
public import HubbardTexture.Pair.Core
public import HubbardTexture.Pair.Continuum
public import HubbardTexture.Pair.Lattice

/-! # Theorem 5.3 -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open MeasureTheory
open scoped ENNReal Matrix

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
    {w : M → ℝ} (hqw : IsMomentumMap q w) (p p' : M) : w (p - p') ≤ 4 * (1 + w p) * (1 + w p') := by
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

/-- Both parts of Theorem 5.3 for the kernels, for a weight that comes from a momentum map. The invariance under `p ↦ -p`
is an explicit argument, so that it is matched by unification and not by instance search. -/
private theorem pair_both {M : Type*} [AddCommGroup M] [MeasurableSpace M] [MeasurableAdd₂ M] [MeasurableNeg M]
    {ν : Measure M} [SigmaFinite ν] [ν.IsAddLeftInvariant] {m n : ℕ} {w : M → ℝ}
    {Ph : M → Matrix (Fin m) (Fin m) ℂ} {ψ : Fin n → M → Fin m → ℂ} {V : ℝ}
    {G : Type*} [NormedAddCommGroup G] {q : M → G}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    (hqw : IsMomentumMap q w) (hw : Measurable w) (D : PairData ν w Ph ψ V)
    (Φ : M → F) (hΦ : Measurable Φ) (hΦ' : ∃ C, ∀ p, ‖Φ p‖ ^ 2 ≤ C * (1 + w p)) {θ μ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hμ : 0 < μ) (hint : Integrable (negE w μ) ν) (hU : ∀ p p', 0 ≤ pairU w μ Φ p p') (hneg : ν.IsNegInvariant) :
    eintegral ν (fun K => (pairZsq Ph K : EReal) * pairJ ν θ w μ Φ K) ≤
      ((pairQ ν θ w Ph ψ - μ * n + V * ∫ p, negE w μ p ∂ν : ℝ) : EReal) ∧
    ((∀ᵐ K ∂ν, 0 ≤ pairJ ν θ w μ Φ K) →
      -(V * ∫ p, negE w μ p ∂ν) ≤ pairQ ν θ w Ph ψ - μ * n) := by
  haveI : ν.IsNegInvariant := hneg
  exact ⟨pair_core hw (momentum_nonneg hqw) (momentum_symm hqw) ⟨4, momentum_sub hqw⟩ D Φ hΦ hΦ' hθ hθ1 hμ hint hU,
    fun hJ => pair_core_nonneg hw (momentum_nonneg hqw) (momentum_symm hqw) ⟨4, momentum_sub hqw⟩ D Φ hΦ hΦ'
      hθ hθ1 hμ hint hU hJ⟩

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

/-- The measure on `ℝ/ℤ` is invariant under `p ↦ -p`. The last alternative goes through the interval `(0, 1]`. -/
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

/-- The bound on `‖Φ‖²` from the bound on `‖Φ‖`. -/
private theorem growth_sq {a C v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (h : a ≤ C * (1 + Real.sqrt v)) :
    a ^ 2 ≤ 2 * C ^ 2 * (1 + v) := by
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, s ^ 2 = v ∧ a ≤ C * (1 + s) := ⟨Real.sqrt v, Real.sq_sqrt hv, h⟩
  have h1 : a ^ 2 ≤ (C * (1 + s)) ^ 2 := pow_le_pow_left₀ ha hs' 2
  rw [← hs]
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

variable {d m n : ℕ} {G F : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F] [MeasurableSpace F]
  [BorelSpace F]

/-- **Theorem 5.3**, for `X = ℝ^d`. Here `q` is a continuous map to a real inner product space with the identities
(5.1) for `w`, and `w(p) ≤ C (1 + |p|²)`. The matrices `P(x)` are orthogonal projections in `ℂ^m`, measurable in `x`,
with `vol(P) = ∫ tr P(x) dx < ∞`, and `ψ_1, …, ψ_n` is a frame of the range of `Γ ≤ P`. Further, `Φ` is a measurable
map to a separable real Hilbert space, `𝒰 ≥ 0`, `0 ≤ θ < 1`, `μ > 0`, and `e_-` is integrable. The paper has
projections of rank at most one, the proof does not need that. The bound for `Φ` follows from `𝒰 ≥ 0`. In the second
part `Ξ(K) ≥ 0` is asked for almost every `K` only. -/
theorem theorem_5_3_continuum (q : Mom d → G) (w : Mom d → ℝ) (hq : Continuous q) (hqw : IsMomentumMap q w)
    (hw1 : ∃ C, ∀ p, w p ≤ C * (1 + ‖p‖ ^ 2)) (P : Mom d → Matrix (Fin m) (Fin m) ℂ) (hP : Measurable P)
    (hproj : ∀ x, IsProj (P x)) (htr : Integrable fun x => (P x).trace.re) (ψ : Fin n → Mom d → Fin m → ℂ)
    (hψ : IsFrame P ψ) (Φ : Mom d → F) (hΦ : Measurable Φ) (hΦ1 : ∃ C, ∀ p, ‖Φ p‖ ≤ C * (1 + Real.sqrt (w p)))
    (θ μ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hμ : 0 < μ) (hint : Integrable (negE w μ) (momMeasure d))
    (hU : ∀ p p', 0 ≤ pairU w μ Φ p p') :
    eintegral (momMeasure d) (fun K => (pairZsq (hatMat P) K : EReal) * pairJ (momMeasure d) θ w μ Φ K) ≤
      ((pairQ (momMeasure d) θ w (hatMat P) (fun j => hatVec (ψ j)) - μ * n +
        (∫ x, (P x).trace.re) * ∫ p, negE w μ p ∂momMeasure d : ℝ) : EReal) ∧
    ((∀ᵐ K ∂momMeasure d, 0 ≤ pairJ (momMeasure d) θ w μ Φ K) →
      -((∫ x, (P x).trace.re) * ∫ p, negE w μ p ∂momMeasure d) ≤
        pairQ (momMeasure d) θ w (hatMat P) (fun j => hatVec (ψ j)) - μ * n) := by
  haveI : (momMeasure d).IsAddHaarMeasure := momMeasure_haar d
  have hw : Measurable w := (momentum_continuous hq hqw).measurable
  have hw0 : ∀ p, 0 ≤ w p := momentum_nonneg hqw
  have hΦ2 : ∃ C, ∀ p, ‖Φ p‖ ^ 2 ≤ C * (1 + w p) := by
    obtain ⟨C, hC⟩ := hΦ1
    exact ⟨2 * C ^ 2, fun p => growth_sq (norm_nonneg _) (hw0 p) (hC p)⟩
  have D := pairData_continuum P hP hproj htr ψ hψ w hw hw0 hw1
  exact pair_both hqw hw D Φ hΦ hΦ2 hθ hθ1 hμ hint hU inferInstance

/-- **Theorem 5.3**, for `X = ℤ^d`, with sums over `x` and the torus of momenta with its probability measure. Here `q`
is a continuous map to a real inner product space with the identities (5.1) for `w`, `vol(P) = ∑_x tr P(x) < ∞`, and
`ψ_1, …, ψ_n` is a frame in `ℓ²` of the range of `Γ ≤ P`. Further, `Φ` is a measurable map to a separable real Hilbert
space, `𝒰 ≥ 0`, `0 ≤ θ < 1`, and `μ > 0`. The bound for `Φ` follows from `𝒰 ≥ 0`. As for `ℝ^d`, the projections `P(x)`
may have any rank, and in the second part `Ξ(K) ≥ 0` is asked for almost every `K` only. -/
theorem theorem_5_3_lattice (q : TorMom d → G) (w : TorMom d → ℝ) (hq : Continuous q) (hqw : IsMomentumMap q w)
    (P : (Fin d → ℤ) → Matrix (Fin m) (Fin m) ℂ) (hproj : ∀ x, IsProj (P x)) (htr : Summable fun x => (P x).trace.re)
    (ψ : Fin n → (Fin d → ℤ) → Fin m → ℂ) (hψ : IsLatFrame P ψ) (Φ : TorMom d → F) (hΦ : Measurable Φ)
    (hΦ1 : ∃ C, ∀ p, ‖Φ p‖ ≤ C) (θ μ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hμ : 0 < μ)
    (hU : ∀ p p', 0 ≤ pairU w μ Φ p p') :
    eintegral volume (fun K => (pairZsq (latHatMat P) K : EReal) * pairJ volume θ w μ Φ K) ≤
      ((pairQ volume θ w (latHatMat P) (fun j => latHatVec (ψ j)) - μ * n +
        (∑' x, (P x).trace.re) * ∫ p, negE w μ p : ℝ) : EReal) ∧
    ((∀ᵐ K, 0 ≤ pairJ volume θ w μ Φ K) →
      -((∑' x, (P x).trace.re) * ∫ p, negE w μ p) ≤
        pairQ volume θ w (latHatMat P) (fun j => latHatVec (ψ j)) - μ * n) := by
  have hwc : Continuous w := momentum_continuous hq hqw
  have hw : Measurable w := hwc.measurable
  have hw0 : ∀ p, 0 ≤ w p := momentum_nonneg hqw
  have hw1 : ∃ C, ∀ p, w p ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := TorMom d)).exists_bound_of_continuousOn hwc.continuousOn
    exact ⟨C, fun p => (Real.le_norm_self _).trans (hC p (Set.mem_univ p))⟩
  have hΦ2 : ∃ C, ∀ p, ‖Φ p‖ ^ 2 ≤ C * (1 + w p) := by
    obtain ⟨C, hC⟩ := hΦ1
    refine ⟨C ^ 2, fun p => ?_⟩
    have h1 : ‖Φ p‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC p) 2
    nlinarith [h1, mul_nonneg (sq_nonneg C) (hw0 p)]
  have hint : Integrable (negE w μ) (volume : Measure (TorMom d)) := negE_integrable hw hw0 hμ
  have D := pairData_lattice P hproj htr ψ hψ w hw hw0 hw1
  exact pair_both hqw hw D Φ hΦ hΦ2 hθ hθ1 hμ hint hU (torus_neg d)

end HubbardTexture
