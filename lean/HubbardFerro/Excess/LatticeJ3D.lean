-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Defs
public import HubbardFerro.Excess.Lemma21Core
public import HubbardFerro.Cert3D.Certificate
public import HubbardTexture.Pair.Theorem
public import HubbardTexture.Limit.Weight
public import HubbardTexture.Limit.Coercive
public import HubbardTexture.Limit.Coord
public import HubbardTexture.Limit.Transfer
public import HubbardTexture.Limit.RhoInt
public import HubbardTexture.Limit.JBound

/-!
# Section 2 (3D): Retained Lattice `J(K)` Lower Bound at `θ' = 0.348`

Follows `HubbardTexture` (3D pair-function reduction) and Lemma 2.1(ii) for `d = 3`:
uses the kernel-verified continuum lower bound `Cert3D.prop_5_5` (`θ' = 0.348`) together with
`HubbardTexture.theorem_5_3_lattice` (retaining `pairZsq * pairJ`) and `Lemma21Core.pairZsq_proj_ge_half_magHat`
to prove `shifted_pair_bound_proj_3D`.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace HubbardFerro.Excess

open MeasureTheory HubbardCoexistence HubbardTexture
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ENNReal

/-! ## Section 1: Basic setup, constants, and `eintegral` lower bounds -/

private instance prob_unitAddCircle_3D : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

private instance prob_torMom3 : IsProbabilityMeasure (volume : Measure (TorMom 3)) :=
  inferInstanceAs (IsProbabilityMeasure (volume : Measure (Fin 3 → UnitAddCircle)))

private lemma thetaVal_d3_add : thetaVal .d3 + 0.001 = 0.348 := by
  unfold thetaVal
  norm_num

private lemma cert3d_theta0_eq : HubbardFerro.Cert3D.theta0 = 0.348 := rfl

private lemma dim_d3_exp (μ : ℝ) : μ ^ (1 + Dim.d3.toReal / 2) = μ ^ (5 / 2 : ℝ) := by
  have h : (1 + Dim.d3.toReal / 2 : ℝ) = (5 / 2 : ℝ) := by
    unfold Dim.toReal
    norm_num
  rw [h]

private lemma multiW_d3_eq_latW (n₀ s₀ : ℕ) (t : TorMom 3) :
    multiW .d3 n₀ s₀ t = latW n₀ s₀ t := by
  rfl

private lemma negPartE_d3_eq_negE (n₀ s₀ : ℕ) (μ : ℝ) (t : TorMom 3) :
    negPartE .d3 n₀ s₀ μ t = HubbardTexture.negE (latW n₀ s₀) μ t := by
  rfl

private lemma torMomNormSq_div_eq_norm_tx_sq {μ : ℝ} (hμ : 0 < μ) (K : TorMom 3) :
    torMomNormSq K / μ = ‖tx μ K‖ ^ 2 := by
  have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  rw [torMomNormSq, Finset.sum_div, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  have habs : |tx μ K a| = 2 * Real.pi / Real.sqrt μ * dist (K a) (0 : UnitAddCircle) := by
    have hrep := AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (-1 / 2 : ℝ)) (y := K a)
    have hmem := Set.mem_Ioc.mp (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (K a)).2
    set r := (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (K a)).1
    have htx : tx μ K a = 2 * Real.pi / Real.sqrt μ * r := rfl
    have hn : ‖(r : UnitAddCircle)‖ = |r| := by
      refine (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr ?_
      rw [abs_one]
      exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hdist : dist (K a) (0 : UnitAddCircle) = |r| := by
      rw [dist_zero_right, ← hrep, hn]
    rw [htx, hdist, abs_mul, abs_of_pos (div_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.mpr hμ))]
  rw [← sq_abs (tx μ K a), habs]
  conv_rhs => rw [mul_pow, div_pow, hsq]
  rw [mul_pow]
  ring

private def siteProj3 (Ω : Finset (Fin 3 → ℤ)) (χ : (Fin 3 → ℤ) → Fin 2 → ℂ)
    (x : Fin 3 → ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if x ∈ Ω then rankOneProj (χ x) else 0

private lemma rankOneProj_conjTranspose_3D (v : Fin 2 → ℂ) :
    (rankOneProj v)ᴴ = rankOneProj v := by
  ext i j
  simp [rankOneProj, Matrix.conjTranspose_apply, mul_comm]

private lemma rankOneProj_mul_self_3D (v : Fin 2 → ℂ) (hv : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1) :
    rankOneProj v * rankOneProj v = rankOneProj v := by
  ext i j
  simp only [rankOneProj, Matrix.mul_apply, Matrix.of_apply]
  have hsum : ∑ k : Fin 2, v i * star (v k) * (v k * star (v j)) =
      v i * star (v j) * ∑ k : Fin 2, (star (v k) * v k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  have hnorm : ∑ k : Fin 2, star (v k) * v k = (1 : ℂ) := by
    have h1 : ∀ k : Fin 2, star (v k) * v k = ((‖v k‖ ^ 2 : ℝ) : ℂ) := fun k => by
      rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [h1, ← Complex.ofReal_sum, hv, Complex.ofReal_one]
  rw [hnorm, mul_one]

private lemma rankOneProj_trace_re_3D (v : Fin 2 → ℂ) (hv : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1) :
    (rankOneProj v).trace.re = 1 := by
  have h1 : ∀ k : Fin 2, (rankOneProj v k k).re = ‖v k‖ ^ 2 := fun k => by
    simp only [rankOneProj, Matrix.of_apply]
    have hc : v k * star (v k) = ((‖v k‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hc, Complex.ofReal_re]
  simp only [Matrix.trace, Matrix.diag]
  rw [Complex.re_sum]
  simp_rw [h1]
  exact hv

private lemma siteProj3_isProj (Ω : Finset (Fin 3 → ℤ)) (χ : (Fin 3 → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) (x : Fin 3 → ℤ) :
    IsProj (siteProj3 Ω χ x) := by
  unfold siteProj3
  by_cases hx : x ∈ Ω
  · simp only [hx, ↓reduceIte]
    exact ⟨rankOneProj_conjTranspose_3D _, rankOneProj_mul_self_3D _ (hχ x hx)⟩
  · simp only [hx, ↓reduceIte]
    exact ⟨Matrix.conjTranspose_zero, mul_zero 0⟩

private lemma siteProj3_trace_summable (Ω : Finset (Fin 3 → ℤ)) (χ : (Fin 3 → ℤ) → Fin 2 → ℂ) :
    Summable fun x => (siteProj3 Ω χ x).trace.re := by
  refine summable_of_ne_finset_zero (s := Ω) fun x hx => ?_
  simp [siteProj3, hx]

private lemma siteProj3_tsum_trace (Ω : Finset (Fin 3 → ℤ)) (χ : (Fin 3 → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) :
    (∑' x, (siteProj3 Ω χ x).trace.re) = (Ω.card : ℝ) := by
  rw [tsum_eq_sum (s := Ω) (fun x hx => by simp [siteProj3, hx])]
  have hterm : ∀ x ∈ Ω, (siteProj3 Ω χ x).trace.re = (1 : ℝ) := fun x hx => by
    simp only [siteProj3, hx, ↓reduceIte]
    exact rankOneProj_trace_re_3D _ (hχ x hx)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Lower bound on `HubbardTexture.eintegral` when integrand is a.e. bounded below by a nonnegative integrable real function. -/
private lemma eintegral_ge_of_ae_ge_3D {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {g : α → ℝ} {f : α → EReal}
    (hg_int : Integrable g ν) (hg_nn : ∀ x, 0 ≤ g x)
    (hle : ∀ᵐ x ∂ν, (g x : EReal) ≤ f x) :
    ((∫ x, g x ∂ν : ℝ) : EReal) ≤ HubbardTexture.eintegral ν f := by
  unfold HubbardTexture.eintegral
  have hae_neg : (fun x => (-f x).toENNReal) =ᵐ[ν] fun _ => (0 : ℝ≥0∞) := by
    filter_upwards [hle] with x hx
    have h0 : (0 : EReal) ≤ f x := le_trans (EReal.coe_nonneg.mpr (hg_nn x)) hx
    have hneg : -f x ≤ 0 := by
      have h1 : -f x ≤ -(0 : EReal) := EReal.neg_le_neg_iff.mpr h0
      simpa using h1
    exact EReal.toENNReal_eq_zero_iff.mpr hneg
  have hlint_neg : ∫⁻ x, (-f x).toENNReal ∂ν = 0 := by
    rw [lintegral_congr_ae hae_neg, lintegral_zero]
  rw [hlint_neg, EReal.coe_ennreal_zero, sub_zero]
  have hae_pos : ∀ᵐ x ∂ν, ENNReal.ofReal (g x) ≤ (f x).toENNReal := by
    filter_upwards [hle] with x hx
    have hgx : ((ENNReal.ofReal (g x) : ℝ≥0∞) : EReal) = (g x : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (hg_nn x)]
    have hgx' : ENNReal.ofReal (g x) = ((g x : EReal)).toENNReal := by
      rw [← hgx, EReal.toENNReal_coe]
    rw [hgx']
    exact EReal.toENNReal_le_toENNReal hx
  have hlint_pos : ∫⁻ x, ENNReal.ofReal (g x) ∂ν ≤ ∫⁻ x, (f x).toENNReal ∂ν :=
    lintegral_mono_ae hae_pos
  have hint_eq : ∫ x, g x ∂ν = (∫⁻ x, ENNReal.ofReal (g x) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg_nn) hg_int.aestronglyMeasurable
  have hfin : ∫⁻ x, ENNReal.ofReal (g x) ∂ν ≠ ⊤ := by
    have hlt : ∫⁻ x, ‖g x‖₊ ∂ν < ⊤ := hg_int.2
    have heq : (fun x => ENNReal.ofReal (g x)) = fun x => (‖g x‖₊ : ℝ≥0∞) := by
      ext x
      rw [← Real.enorm_eq_ofReal (hg_nn x)]
      rfl
    rw [heq]
    exact ne_of_lt hlt
  rw [hint_eq, EReal.coe_ennreal_toReal hfin]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlint_pos

/-- Lower bound on `HubbardTexture.eintegral` for signed integrable `g ≤ f` a.e. -/
private lemma eintegral_ge_of_ae_ge_signed {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {g : α → ℝ} {f : α → EReal}
    (hg_int : Integrable g ν)
    (hle : ∀ᵐ x ∂ν, (g x : EReal) ≤ f x) :
    ((∫ x, g x ∂ν : ℝ) : EReal) ≤ HubbardTexture.eintegral ν f := by
  unfold HubbardTexture.eintegral
  have hg_pos_int : Integrable (fun x => max (g x) 0) ν := hg_int.pos_part
  have hg_neg_int : Integrable (fun x => max (-g x) 0) ν := hg_int.neg.pos_part
  have hpos_le : ∫⁻ x, ENNReal.ofReal (max (g x) 0) ∂ν ≤ ∫⁻ x, (f x).toENNReal ∂ν := by
    refine lintegral_mono_ae ?_
    filter_upwards [hle] with x hx
    have h1 : ENNReal.ofReal (max (g x) 0) = ((g x : EReal)).toENNReal := by
      by_cases h : 0 ≤ g x
      · rw [max_eq_left h]
        have hcoe : ((ENNReal.ofReal (g x) : ℝ≥0∞) : EReal) = (g x : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left h]
        rw [← hcoe, EReal.toENNReal_coe]
      · rw [max_eq_right (le_of_not_ge h), ENNReal.ofReal_zero, eq_comm, EReal.toENNReal_eq_zero_iff]
        exact EReal.coe_nonpos.mpr (le_of_not_ge h)
    rw [h1]
    exact EReal.toENNReal_le_toENNReal hx
  have hneg_le : ∫⁻ x, (-f x).toENNReal ∂ν ≤ ∫⁻ x, ENNReal.ofReal (max (-g x) 0) ∂ν := by
    refine lintegral_mono_ae ?_
    filter_upwards [hle] with x hx
    have h1 : ENNReal.ofReal (max (-g x) 0) = (-(g x : EReal)).toENNReal := by
      rw [← EReal.coe_neg]
      by_cases h : 0 ≤ -g x
      · rw [max_eq_left h]
        have hcoe : ((ENNReal.ofReal (-g x) : ℝ≥0∞) : EReal) = ((-g x : ℝ) : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left h]
        rw [← hcoe, EReal.toENNReal_coe]
      · rw [max_eq_right (le_of_not_ge h), ENNReal.ofReal_zero, eq_comm, EReal.toENNReal_eq_zero_iff]
        exact EReal.coe_nonpos.mpr (le_of_not_ge h)
    rw [h1]
    exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr hx)
  have hpos_fin : ∫⁻ x, ENNReal.ofReal (max (g x) 0) ∂ν ≠ ⊤ := by
    have hlt := hg_pos_int.2
    have heq : (fun x => ENNReal.ofReal (max (g x) 0)) = fun x => (‖max (g x) 0‖₊ : ℝ≥0∞) := by
      ext x; rw [← Real.enorm_eq_ofReal (le_max_right _ _)]; rfl
    rw [heq]; exact ne_of_lt hlt
  have hneg_fin : ∫⁻ x, ENNReal.ofReal (max (-g x) 0) ∂ν ≠ ⊤ := by
    have hlt := hg_neg_int.2
    have heq : (fun x => ENNReal.ofReal (max (-g x) 0)) = fun x => (‖max (-g x) 0‖₊ : ℝ≥0∞) := by
      ext x; rw [← Real.enorm_eq_ofReal (le_max_right _ _)]; rfl
    rw [heq]; exact ne_of_lt hlt
  have hdecomp : ∫ x, g x ∂ν =
      (∫⁻ x, ENNReal.ofReal (max (g x) 0) ∂ν).toReal - (∫⁻ x, ENNReal.ofReal (max (-g x) 0) ∂ν).toReal := by
    have hsub : g = fun x => max (g x) 0 - max (-g x) 0 := by
      funext x
      by_cases h : 0 ≤ g x
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
    have h1 : ∫ x, max (g x) 0 ∂ν = (∫⁻ x, ENNReal.ofReal (max (g x) 0) ∂ν).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => le_max_right _ _) hg_pos_int.1
    have h2 : ∫ x, max (-g x) 0 ∂ν = (∫⁻ x, ENNReal.ofReal (max (-g x) 0) ∂ν).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => le_max_right _ _) hg_neg_int.1
    conv_lhs => rw [hsub]
    rw [integral_sub hg_pos_int hg_neg_int, h1, h2]
  rw [hdecomp, EReal.coe_sub, EReal.coe_ennreal_toReal hpos_fin, EReal.coe_ennreal_toReal hneg_fin]
  exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpos_le)
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hneg_le)

private lemma boundaryB_integrable_3D (μ : ℝ) (Ω : Finset (Fin 3 → ℤ))
    (χ : (Fin 3 → ℤ) → Fin 2 → ℂ) :
    Integrable (fun K : TorMom 3 =>
      min (torMomNormSq K / μ) 1 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2) volume := by
  have hcont : Continuous (fun K : TorMom 3 =>
      min (torMomNormSq K / μ) 1 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2) := by
    refine Continuous.mul ?_ ?_
    · refine Continuous.min ?_ continuous_const
      unfold torMomNormSq
      refine (continuous_finset_sum _ fun j _ => ?_).div_const μ
      exact ((continuous_const.mul ((continuous_apply j).dist continuous_const)).pow 2)
    · refine continuous_finset_sum _ fun a _ => ?_
      unfold magHat
      refine (continuous_finset_sum _ fun x _ => ?_).norm.pow 2
      exact (UnitAddTorus.mFourier (-x)).continuous.mul continuous_const
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma ae_torMom3_ne_zero : ∀ᵐ K : TorMom 3, K ≠ 0 := by
  have hmap := HubbardTexture.map_tx (μ := 1) zero_lt_one
  have h0 : (volume : Measure (TorMom 3)) ({0} : Set (TorMom 3)) = 0 := by
    have hsub : ({0} : Set (TorMom 3)) ⊆ (tx 1) ⁻¹' ({tx 1 0} : Set (Mom 3)) := by
      intro K hK
      rw [Set.mem_singleton_iff] at hK
      subst hK
      simp
    refine measure_mono_null hsub ?_
    rw [← Measure.map_apply (measurable_tx 1) (MeasurableSet.singleton _), hmap]
    rw [Measure.smul_apply, Measure.restrict_apply (MeasurableSet.singleton _)]
    have hvol0 : (volume : Measure (Mom 3)) ({tx 1 0} : Set (Mom 3)) = 0 := by
      haveI : Nontrivial (Mom 3) := ⟨0, EuclideanSpace.single 0 1, fun h => by
        have h1 := congrFun (congrArg WithLp.ofLp h) 0
        simp at h1⟩
      exact measure_singleton (tx 1 0)
    have hm0 : HubbardTexture.momMeasure 3 ({tx 1 0} ∩ boxS 1 : Set (Mom 3)) = 0 := by
      refine measure_mono_null Set.inter_subset_left ?_
      unfold HubbardTexture.momMeasure
      rw [Measure.smul_apply, hvol0, smul_zero]
    rw [hm0, smul_zero]
  rw [ae_iff]
  have hset : {K : TorMom 3 | ¬K ≠ 0} = ({0} : Set (TorMom 3)) := by ext K; simp
  rw [hset]
  exact h0

private lemma ereal_mul_le_mul_of_nonneg_left_3D {a b : EReal} {c : ℝ} (hc : 0 ≤ c) (hab : a ≤ b) :
    (c : EReal) * a ≤ (c : EReal) * b :=
  mul_le_mul_of_nonneg_left hab (EReal.coe_nonneg.mpr hc)

private lemma pairU_scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n₀ s₀ : ℕ} {μ : ℝ} (hμ : 0 < μ) (Φ : TorMom 3 → F) (p p' : TorMom 3) :
    pairU (latW n₀ s₀) μ (fun t => Real.sqrt μ • Φ t) p p' =
      μ * pairU (wS n₀ s₀ μ) 1 Φ p p' := by
  have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have hw : ∀ t, latW n₀ s₀ t = μ * wS n₀ s₀ μ t := fun t => by
    unfold wS; field_simp [hμ.ne']
  unfold pairU
  rw [hw p, hw p', ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, hsq]
  have h1 : |μ * wS n₀ s₀ μ p - μ| = μ * |wS n₀ s₀ μ p - 1| := by
    rw [show μ * wS n₀ s₀ μ p - μ = μ * (wS n₀ s₀ μ p - 1) by ring, abs_mul, abs_of_pos hμ]
  have h2 : |μ * wS n₀ s₀ μ p' - μ| = μ * |wS n₀ s₀ μ p' - 1| := by
    rw [show μ * wS n₀ s₀ μ p' - μ = μ * (wS n₀ s₀ μ p' - 1) by ring, abs_mul, abs_of_pos hμ]
  rw [h1, h2]
  ring

private lemma pairE_scale {n₀ s₀ : ℕ} {μ : ℝ} (hμ : 0 < μ) (θ : ℝ) (p p' : TorMom 3) :
    pairE θ (latW n₀ s₀) μ p p' = μ * pairE θ (wS n₀ s₀ μ) 1 p p' := by
  have hw : ∀ t, latW n₀ s₀ t = μ * wS n₀ s₀ μ t := fun t => by
    unfold wS; field_simp [hμ.ne']
  unfold pairE
  rw [hw p, hw p', hw (p - p')]
  ring

private lemma negE_scale {n₀ s₀ : ℕ} {μ : ℝ} (hμ : 0 < μ) (p : TorMom 3) :
    HubbardTexture.negE (latW n₀ s₀) μ p = μ * HubbardTexture.negE (wS n₀ s₀ μ) 1 p := by
  have hw : latW n₀ s₀ p = μ * wS n₀ s₀ μ p := by unfold wS; field_simp [hμ.ne']
  unfold HubbardTexture.negE
  rw [hw, mul_max_of_nonneg _ _ hμ.le, mul_zero]
  congr 1; ring

private lemma pairBeta_scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n₀ s₀ : ℕ} {μ : ℝ} (hμ : 0 < μ) (θ : ℝ) (Φ : TorMom 3 → F) (p p' : TorMom 3) :
    pairBeta θ (latW n₀ s₀) μ (fun t => Real.sqrt μ • Φ t) p p' =
      μ * pairBeta θ (wS n₀ s₀ μ) 1 Φ p p' := by
  unfold pairBeta
  rw [negE_scale hμ, negE_scale hμ, pairU_scale hμ, pairE_scale hμ]
  by_cases hU : pairU (wS n₀ s₀ μ) 1 Φ p p' = 0
  · simp [hU]; ring
  · field_simp [hμ.ne', hU]

private lemma pairBetaE_scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n₀ s₀ : ℕ} {μ : ℝ} (hμ : 0 < μ) (θ : ℝ) (Φ : TorMom 3 → F) (p p' : TorMom 3) :
    pairBetaE θ (latW n₀ s₀) μ (fun t => Real.sqrt μ • Φ t) p p' =
      (μ : EReal) * pairBetaE θ (wS n₀ s₀ μ) 1 Φ p p' := by
  unfold pairBetaE
  rw [pairU_scale hμ, pairE_scale hμ, pairBeta_scale hμ]
  have hiff : (μ * pairU (wS n₀ s₀ μ) 1 Φ p p' = 0 ∧ μ * pairE θ (wS n₀ s₀ μ) 1 p p' ≠ 0) ↔
      (pairU (wS n₀ s₀ μ) 1 Φ p p' = 0 ∧ pairE θ (wS n₀ s₀ μ) 1 p p' ≠ 0) := by
    simp [mul_eq_zero, hμ.ne']
  by_cases h : pairU (wS n₀ s₀ μ) 1 Φ p p' = 0 ∧ pairE θ (wS n₀ s₀ μ) 1 p p' ≠ 0
  · rw [if_pos (hiff.mpr h), if_pos h, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hμ)]
  · rw [if_neg (mt hiff.mp h), if_neg h, EReal.coe_mul]

/-! ## Section 2: Frame decomposition and `pairQ = formQ` for 3D projections -/

private lemma finsupp_quad_eq_dot_3D {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (v : ι →₀ ℂ) :
    (v.sum fun i xi => v.sum fun j xj => star xi * A i j * xj) = star (⇑v) ⬝ᵥ A *ᵥ (⇑v) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma psd_re_quad_nonneg_3D {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (v : ι → ℂ) :
    0 ≤ (star v ⬝ᵥ A *ᵥ v).re := by
  have h := hA.2 (Finsupp.equivFunOnFinite.symm v)
  rw [finsupp_quad_eq_dot_3D] at h
  exact (Complex.le_def.mp h).1

private lemma projMat_herm_3D (Ω : Finset (Fin 3 → ℤ)) (χ : (Fin 3 → ℤ) → Fin 2 → ℂ) :
    (projMat Ω χ)ᴴ = projMat Ω χ := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [Matrix.conjTranspose_apply, projMat, Matrix.of_apply, rankOneProj]
  by_cases h : y = x
  · subst h; simp only [↓reduceIte, star_mul', star_star]; ring
  · have h' : x ≠ y := Ne.symm h; simp [h, h']

private lemma projMat_idem_3D (Ω : Finset (Fin 3 → ℤ)) (χ : (Fin 3 → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) :
    projMat Ω χ * projMat Ω χ = projMat Ω χ := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [Matrix.mul_apply, projMat, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  have hsum : ∀ z : ↥Ω,
      (∑ k : Fin 2, (if x = z then rankOneProj (χ x.1) i k else 0) *
        (if z = y then rankOneProj (χ z.1) k j else 0)) =
      if z = x ∧ x = y then rankOneProj (χ x.1) i j else 0 := by
    intro z
    by_cases hxz : z = x
    · subst hxz
      by_cases hxy : z = y
      · subst hxy
        simp only [↓reduceIte, and_self]
        have hsq := congrFun (congrFun (rankOneProj_mul_self_3D (χ z.1) (hχ z.1 z.2)) i) j
        simpa [Matrix.mul_apply] using hsq
      · simp [hxy]
    · have hzx : x ≠ z := Ne.symm hxz; simp [hxz, hzx]
  simp_rw [hsum]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy]

private lemma mF_sub_3D (n : Z3) (p q : TorMom 3) :
    (UnitAddTorus.mFourier n (p - q) : ℂ) = UnitAddTorus.mFourier n p * UnitAddTorus.mFourier (-n) q := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.sub_apply, Pi.neg_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [fourier_apply, sub_eq_add_neg, zsmul_add, zsmul_neg, neg_zsmul, AddCircle.toCircle_add, Circle.coe_mul]

private lemma mF_norm_3D (k : Z3) (p : TorMom 3) :
    ((‖(UnitAddTorus.mFourier k p : ℂ) - 1‖ ^ 2 : ℝ) : ℂ) =
      2 - UnitAddTorus.mFourier k p - UnitAddTorus.mFourier (-k) p := by
  have h1 : (UnitAddTorus.mFourier k p : ℂ) * UnitAddTorus.mFourier (-k) p = 1 := by
    rw [← UnitAddTorus.mFourier_add, add_neg_cancel, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply]
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sub, map_one, ← UnitAddTorus.mFourier_neg]
  linear_combination h1

private lemma int_circle_3D (n : ℤ) : ∫ t : UnitAddCircle, (fourier n t : ℂ) = if n = 0 then 1 else 0 := by
  by_cases h : n = 0
  · rw [ite_eq_left h, h]
    have h1 : ∀ t : UnitAddCircle, (fourier 0 t : ℂ) = 1 := fun _ => fourier_zero
    simp only [h1]
    simp [measureReal_def]
  · rw [ite_eq_right h]
    exact integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index h one_pos)

private lemma int_mFourier_3D (n : Z3) :
    ∫ p : TorMom 3, (UnitAddTorus.mFourier n p : ℂ) = if n = 0 then 1 else 0 := by
  have h1 : ∫ p : TorMom 3, (UnitAddTorus.mFourier n p : ℂ) = ∏ i, ∫ t : UnitAddCircle, (fourier (n i) t : ℂ) :=
    integral_fintype_prod_volume_eq_prod (fun (i : Fin 3) (t : UnitAddCircle) => (fourier (n i) t : ℂ))
  rw [h1]
  simp only [int_circle_3D]
  by_cases h : n = 0
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun i _ => ite_eq_left (by rw [h]; rfl)
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private lemma latHat_finset_3D (Ω : Finset Z3) (f : Z3 → ℂ) (hf : ∀ x, x ∉ Ω → f x = 0) (p : TorMom 3) :
    latHat f p = ∑ x ∈ Ω, (UnitAddTorus.mFourier (-x) p : ℂ) * f x := by
  unfold latHat
  exact tsum_eq_sum fun x hx => by rw [hf x hx, mul_zero]

private lemma hat_int_3D (Ω : Finset Z3) (f : Z3 → ℂ) (hf : ∀ x, x ∉ Ω → f x = 0) (n : Z3) :
    ∫ p : TorMom 3, (UnitAddTorus.mFourier n p : ℂ) * latHat f p = f n := by
  have h : (fun p : TorMom 3 => (UnitAddTorus.mFourier n p : ℂ) * latHat f p) =
      fun p => ∑ x ∈ Ω, (UnitAddTorus.mFourier (n + -x) p : ℂ) * f x := by
    funext p
    rw [latHat_finset_3D Ω f hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [UnitAddTorus.mFourier_add, mul_assoc]
  rw [h, integral_finsetSum Ω (f := fun x (p : TorMom 3) => (UnitAddTorus.mFourier (n + -x) p : ℂ) * f x) fun x _ =>
    ((UnitAddTorus.mFourier (n + -x)).continuous.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  simp only [integral_mul_const, int_mFourier_3D]
  by_cases hn : n ∈ Ω
  · rw [Finset.sum_eq_single_of_mem n hn]
    · simp
    · intro x _ hxn
      have hne : n + -x ≠ 0 := fun e => hxn (add_neg_eq_zero.mp e).symm
      rw [ite_eq_right hne, zero_mul]
  · rw [hf n hn]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hne : n + -x ≠ 0 := fun e => hn (by rw [add_neg_eq_zero.mp e]; exact hx)
    rw [ite_eq_right hne, zero_mul]

private lemma hat_int_star_3D (Ω : Finset Z3) (f : Z3 → ℂ) (hf : ∀ x, x ∉ Ω → f x = 0) (n : Z3) :
    ∫ p : TorMom 3, (UnitAddTorus.mFourier n p : ℂ) * star (latHat f p) = star (f (-n)) := by
  have h : (fun p : TorMom 3 => (UnitAddTorus.mFourier n p : ℂ) * star (latHat f p)) =
      fun p => ∑ x ∈ Ω, (UnitAddTorus.mFourier (n + x) p : ℂ) * star (f x) := by
    funext p
    rw [latHat_finset_3D Ω f hf, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hst : star (UnitAddTorus.mFourier (-x) p : ℂ) = UnitAddTorus.mFourier x p := by
      have h1 := UnitAddTorus.mFourier_neg (n := -x) (x := p)
      rw [neg_neg] at h1; exact h1.symm
    rw [star_mul', hst, UnitAddTorus.mFourier_add, mul_assoc]
  rw [h, integral_finsetSum Ω (f := fun x (p : TorMom 3) => (UnitAddTorus.mFourier (n + x) p : ℂ) * star (f x)) fun x _ =>
    ((UnitAddTorus.mFourier (n + x)).continuous.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  simp only [integral_mul_const, int_mFourier_3D]
  by_cases hn : -n ∈ Ω
  · rw [Finset.sum_eq_single_of_mem (-n) hn]
    · simp
    · intro x _ hxn
      have hne : n + x ≠ 0 := fun e => hxn (neg_eq_of_add_eq_zero_right e).symm
      rw [ite_eq_right hne, zero_mul]
  · rw [hf (-n) hn, star_zero]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hne : n + x ≠ 0 := fun e => hn (by rw [neg_eq_of_add_eq_zero_right e]; exact hx)
    rw [ite_eq_right hne, zero_mul]

private lemma mFourier_shift_kerX_int (Ω : Finset Z3) (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hP : ∀ x, x ∉ Ω → P x = 0) (ψ : Z3 → Fin 2 → ℂ) (hψ : ∀ x, x ∉ Ω → ψ x = 0) (k : Z3) :
    ∫ z : TorMom 3 × TorMom 3,
      (UnitAddTorus.mFourier k (z.1 - z.2) : ℂ) *
        (star (latHatVec ψ z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec ψ z.1)
      ∂((volume : Measure (TorMom 3)).prod volume) =
      ∑ x ∈ Ω, star (ψ x) ⬝ᵥ P (x - k) *ᵥ ψ x := by
  have hexp : ∀ z : TorMom 3 × TorMom 3,
      (UnitAddTorus.mFourier k (z.1 - z.2) : ℂ) *
        (star (latHatVec ψ z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec ψ z.1) =
      ∑ b : Fin 2, ∑ c : Fin 2, ∑ y ∈ Ω,
        P y b c *
          (((UnitAddTorus.mFourier (k + y) z.1 : ℂ) * latHat (fun x => ψ x c) z.1) *
           ((UnitAddTorus.mFourier (-k + -y) z.2 : ℂ) * star (latHat (fun x => ψ x b) z.2))) := by
    intro z
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, latHatVec, latHatMat, Matrix.of_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [latHat_finset_3D Ω (fun x => P x b c) (fun x hx => by simp [hP x hx]),
      Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mF_sub_3D k, mF_sub_3D (-y), neg_neg, UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_add]
    ring
  have hcont : ∀ (b c : Fin 2) (y : Z3), Continuous fun z : TorMom 3 × TorMom 3 =>
      P y b c *
        (((UnitAddTorus.mFourier (k + y) z.1 : ℂ) * latHat (fun x => ψ x c) z.1) *
         ((UnitAddTorus.mFourier (-k + -y) z.2 : ℂ) * star (latHat (fun x => ψ x b) z.2))) := by
    intro b c y
    have hlat : ∀ d : Fin 2, Continuous (latHat (fun x => ψ x d)) := fun d => by
      have : latHat (fun x => ψ x d) = fun p => ∑ x ∈ Ω, (UnitAddTorus.mFourier (-x) p : ℂ) * ψ x d :=
        funext (latHat_finset_3D Ω _ (fun x hx => by simp [hψ x hx]))
      rw [this]
      exact continuous_finset_sum _ fun x _ => (UnitAddTorus.mFourier (-x)).continuous.mul continuous_const
    refine continuous_const.mul (Continuous.mul ?_ ?_)
    · exact ((UnitAddTorus.mFourier (k + y)).continuous.comp continuous_fst).mul ((hlat c).comp continuous_fst)
    · exact ((UnitAddTorus.mFourier (-k + -y)).continuous.comp continuous_snd).mul
        (continuous_star.comp ((hlat b).comp continuous_snd))
  simp_rw [hexp]
  rw [integral_finset_sum _ fun b _ => integrable_finset_sum _ fun c _ => integrable_finset_sum _ fun y _ =>
    (hcont b c y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  have hterm : ∀ b c : Fin 2,
      (∫ z : TorMom 3 × TorMom 3, ∑ y ∈ Ω, P y b c *
        (((UnitAddTorus.mFourier (k + y) z.1 : ℂ) * latHat (fun x => ψ x c) z.1) *
         ((UnitAddTorus.mFourier (-k + -y) z.2 : ℂ) * star (latHat (fun x => ψ x b) z.2)))
        ∂((volume : Measure (TorMom 3)).prod volume)) =
      ∑ y ∈ Ω, star (ψ (y + k) b) * P y b c * ψ (y + k) c := by
    intro b c
    rw [integral_finset_sum _ fun y _ =>
      (hcont b c y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_const_mul,
      integral_prod_mul
        (fun p : TorMom 3 => (UnitAddTorus.mFourier (k + y) p : ℂ) * latHat (fun x => ψ x c) p)
        (fun q : TorMom 3 => (UnitAddTorus.mFourier (-k + -y) q : ℂ) * star (latHat (fun x => ψ x b) q)),
      hat_int_3D Ω (fun x => ψ x c) (fun x hx => by simp [hψ x hx]),
      hat_int_star_3D Ω (fun x => ψ x b) (fun x hx => by simp [hψ x hx])]
    have h1 : k + y = y + k := add_comm k y
    have h2 : -(-k + -y) = y + k := by abel
    rw [h1, h2]
    ring
  have hstep : ∀ b : Fin 2,
      (∫ z : TorMom 3 × TorMom 3, ∑ c : Fin 2, ∑ y ∈ Ω, P y b c *
        (((UnitAddTorus.mFourier (k + y) z.1 : ℂ) * latHat (fun x => ψ x c) z.1) *
         ((UnitAddTorus.mFourier (-k + -y) z.2 : ℂ) * star (latHat (fun x => ψ x b) z.2)))
        ∂((volume : Measure (TorMom 3)).prod volume)) =
      ∑ c : Fin 2, ∑ y ∈ Ω, star (ψ (y + k) b) * P y b c * ψ (y + k) c := by
    intro b
    rw [integral_finset_sum _ fun c _ => integrable_finset_sum _ fun y _ =>
      (hcont b c y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    exact Finset.sum_congr rfl fun c _ => hterm b c
  simp_rw [hstep]
  have hsum_y : ∑ b : Fin 2, ∑ c : Fin 2, ∑ y ∈ Ω, star (ψ (y + k) b) * P y b c * ψ (y + k) c =
      ∑ y ∈ Ω, star (ψ (y + k)) ⬝ᵥ P y *ᵥ ψ (y + k) := by
    rw [Finset.sum_comm]
    have : ∀ c : Fin 2, ∑ b : Fin 2, ∑ y ∈ Ω, star (ψ (y + k) b) * P y b c * ψ (y + k) c =
        ∑ y ∈ Ω, ∑ b : Fin 2, star (ψ (y + k) b) * P y b c * ψ (y + k) c := fun c => Finset.sum_comm
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  rw [hsum_y]
  have htsum1 : (∑ y ∈ Ω, star (ψ (y + k)) ⬝ᵥ P y *ᵥ ψ (y + k)) =
      ∑' y : Z3, star (ψ (y + k)) ⬝ᵥ P y *ᵥ ψ (y + k) :=
    (tsum_eq_sum fun y hy => by simp [hP y hy]).symm
  have htsum2 : (∑ x ∈ Ω, star (ψ x) ⬝ᵥ P (x - k) *ᵥ ψ x) =
      ∑' x : Z3, star (ψ x) ⬝ᵥ P (x - k) *ᵥ ψ x :=
    (tsum_eq_sum fun x hx => by simp [hψ x hx]).symm
  rw [htsum1, htsum2]
  have heq := (Equiv.addRight k).tsum_eq (fun x : Z3 => star (ψ x) ⬝ᵥ P (x - k) *ᵥ ψ x)
  rw [← heq]
  exact tsum_congr fun y => by simp

/-- Frame decomposition and `pairQ = formQ` identity for a 3D admissible projection `Γ`. -/
private lemma exists_frame_of_admissible_proj_3D
    (n₀ s₀ : ℕ) (θ : ℝ)
    (Ω : Finset (Fin 3 → ℤ)) (χ : (Fin 3 → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ)
    (hΓ : IsAdmissibleGamma Ω χ Γ) (hΓidem : Γ * Γ = Γ) :
    ∃ (n : ℕ) (ψ : Fin n → (Fin 3 → ℤ) → Fin 2 → ℂ),
      IsLatFrame (siteProj3 Ω χ) ψ ∧
      Γ.trace.re = (n : ℝ) ∧
      pairQ volume θ (latW n₀ s₀) (latHatMat (siteProj3 Ω χ)) (fun j => latHatVec (ψ j)) =
        formQ .d3 θ n₀ s₀ Ω χ Γ := by
  classical
  let hΓh := hΓ.1.isHermitian
  let ι := ↥Ω × Fin 2
  let e : ι → ι → ℂ := fun k => (hΓh.eigenvectorBasis k).ofLp
  let lam : ι → ℝ := fun k => hΓh.eigenvalues k
  have hon : ∀ k l : ι, star (e k) ⬝ᵥ e l = if k = l then 1 else 0 := by
    intro k l
    have h1 := orthonormal_iff_ite.mp hΓh.eigenvectorBasis.orthonormal k l
    rw [← h1]
    exact ((EuclideanSpace.inner_eq_star_dotProduct _ _).trans (dotProduct_comm _ _)).symm
  have heig : ∀ k : ι, Γ *ᵥ e k = (lam k : ℂ) • e k := fun k => by
    have h := hΓh.mulVec_eigenvectorBasis k
    ext a
    simpa [e, lam, Complex.real_smul] using congrFun h a
  -- Eigenvalues of a projection are 0 or 1
  have hlam01 : ∀ k : ι, lam k = 0 ∨ lam k = 1 := by
    intro k
    have hsq : Γ *ᵥ (Γ *ᵥ e k) = Γ *ᵥ e k := by rw [Matrix.mulVec_mulVec, hΓidem]
    rw [heig k, Matrix.mulVec_smul, heig k, smul_smul] at hsq
    have hdot := congrArg (star (e k) ⬝ᵥ ·) hsq
    rw [dotProduct_smul, dotProduct_smul, hon k k, if_pos rfl] at hdot
    simp only [smul_eq_mul, mul_one] at hdot
    have hre : lam k * lam k = lam k := by
      have := congrArg Complex.re hdot
      simpa using this
    rcases mul_eq_zero.mp (show lam k * (lam k - 1) = 0 by linarith) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  -- Spectral expansion `Γ = ∑ k, lam k • |e k⟩⟨e k|`
  have hdecomp : ∀ a b : ι, Γ a b = ∑ k : ι, (lam k : ℂ) * (e k a * star (e k b)) := by
    let S : Matrix ι ι ℂ := Matrix.of fun a b => ∑ k : ι, (lam k : ℂ) * (e k a * star (e k b))
    have hmul_eig : ∀ j : ι, Γ *ᵥ e j = S *ᵥ e j := by
      intro j
      rw [heig j]
      ext a
      simp only [S, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      calc (lam j : ℂ) * e j a
          = ∑ k : ι, (lam k : ℂ) * e k a * (star (e k) ⬝ᵥ e j) := by
              rw [Finset.sum_eq_single j]
              · rw [hon j j, ite_eq_left rfl, mul_one]
              · intro k _ hkj; rw [hon k j, ite_eq_right hkj, mul_zero]
              · intro hj; exact absurd (Finset.mem_univ j) hj
        _ = ∑ b : ι, (∑ k : ι, (lam k : ℂ) * (e k a * star (e k b))) * e j b := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
    have hmul_all : ∀ x : ι → ℂ, Γ *ᵥ x = S *ᵥ x := by
      intro x
      let x' : EuclideanSpace ℂ ι := WithLp.toLp 2 x
      have hx : x = ∑ j : ι, hΓh.eigenvectorBasis.repr x' j • e j := by
        have hrepr := (hΓh.eigenvectorBasis.sum_repr x').symm
        simpa [x', e] using congrArg WithLp.ofLp hrepr
      rw [hx, Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hmul_eig j]
    intro a b
    have hmul := congrFun (hmul_all (Pi.single b 1)) a
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, S, Matrix.of_apply] at hmul
    rw [Finset.sum_eq_single b (fun c _ hcb => by simp [hcb]) (fun h => absurd (Finset.mem_univ b) h),
      Finset.sum_eq_single b (fun c _ hcb => by simp [hcb]) (fun h => absurd (Finset.mem_univ b) h)] at hmul
    simpa using hmul
  -- Eigenvectors with eigenvalue 1 are fixed by `projMat Ω χ`
  have hfix : ∀ k : ι, lam k = 1 → projMat Ω χ *ᵥ e k = e k := by
    intro k hk1
    let P := projMat Ω χ
    have hPh : Pᴴ = P := projMat_herm_3D Ω χ
    have hPp : P * P = P := projMat_idem_3D Ω χ hχ
    let w : ι → ℂ := (1 - P) *ᵥ e k
    have hPw : P *ᵥ w = 0 := by
      simp only [w, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hPp, sub_self,
        Matrix.zero_mulVec]
    have hle : (star w ⬝ᵥ Γ *ᵥ w).re ≤ 0 := by
      have h := psd_re_quad_nonneg_3D hΓ.2 w
      rw [Matrix.sub_mulVec, hPw, zero_sub, dotProduct_neg, Complex.neg_re] at h
      linarith
    have hquad : (star w ⬝ᵥ Γ *ᵥ w).re = ∑ j : ι, lam j * ‖star (e j) ⬝ᵥ w‖ ^ 2 := by
      have h1 : star w ⬝ᵥ Γ *ᵥ w =
          ∑ j : ι, (lam j : ℂ) * (star (star (e j) ⬝ᵥ w) * (star (e j) ⬝ᵥ w)) := by
        calc star w ⬝ᵥ Γ *ᵥ w
            = ∑ a : ι, ∑ b : ι, ∑ j : ι, star (w a) * ((lam j : ℂ) * (e j a * star (e j b)) * w b) := by
                simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hdecomp]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ a : ι, ∑ j : ι, ∑ b : ι, star (w a) * ((lam j : ℂ) * (e j a * star (e j b)) * w b) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j : ι, ∑ a : ι, ∑ b : ι, star (w a) * ((lam j : ℂ) * (e j a * star (e j b)) * w b) :=
                Finset.sum_comm
          _ = ∑ j : ι, (lam j : ℂ) * (star (star (e j) ⬝ᵥ w) * (star (e j) ⬝ᵥ w)) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                have hdot : star (star (e j) ⬝ᵥ w) * (star (e j) ⬝ᵥ w) =
                    ∑ a : ι, ∑ b : ι, star (w a) * (e j a * star (e j b)) * w b := by
                  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
                rw [hdot, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => by ring
      rw [h1, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.re_ofReal_mul]
      congr 1
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hquad] at hle
    have hlam_nn : ∀ j : ι, 0 ≤ lam j := fun j => by
      rcases hlam01 j with h | h <;> linarith
    have hterm : lam k * ‖star (e k) ⬝ᵥ w‖ ^ 2 ≤ 0 := by
      have hsub := Finset.single_le_sum (f := fun j => lam j * ‖star (e j) ⬝ᵥ w‖ ^ 2)
        (fun j _ => mul_nonneg (hlam_nn j) (sq_nonneg _)) (Finset.mem_univ k)
      linarith
    rw [hk1, one_mul] at hterm
    have hdot0 : star (e k) ⬝ᵥ w = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hterm (sq_nonneg _)))
    have hww : star w ⬝ᵥ w = 0 := by
      have h1Ph : (1 - P)ᴴ = 1 - P := by simp [Matrix.conjTranspose_sub, hPh]
      have h1Pp : (1 - P) * (1 - P) = 1 - P := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPp]; abel
      calc star w ⬝ᵥ w
          = (star (e k) ᵥ* (1 - P)ᴴ) ⬝ᵥ ((1 - P) *ᵥ e k) := by simp [w, Matrix.star_mulVec]
        _ = star (e k) ⬝ᵥ ((1 - P)ᴴ * (1 - P)) *ᵥ e k := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = star (e k) ⬝ᵥ w := by rw [h1Ph, h1Pp]
        _ = 0 := hdot0
    have hw0 : w = 0 := by
      have hre : ∑ a : ι, ‖w a‖ ^ 2 = 0 := by
        have h0 := congrArg Complex.re hww
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at h0
        convert h0 using 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.sq_norm, Complex.normSq_apply]; ring
      ext a
      have ha : ‖w a‖ ^ 2 = 0 := by
        have hle' := Finset.single_le_sum (f := fun b => ‖w b‖ ^ 2)
          (fun b _ => sq_nonneg ‖w b‖) (Finset.mem_univ a)
        linarith [sq_nonneg ‖w a‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ha)
    have hsub : e k - P *ᵥ e k = 0 := by simpa [w, Matrix.sub_mulVec, Matrix.one_mulVec] using hw0
    exact (sub_eq_zero.mp hsub).symm
  -- Build the frame from the eigenvalue-1 eigenvectors
  let S : Finset ι := Finset.univ.filter fun k => lam k = 1
  let n : ℕ := S.card
  let idx : Fin n ≃ ↥S := S.equivFin.symm
  let ψ : Fin n → Z3 → Fin 2 → ℂ := fun j x i =>
    if hx : x ∈ Ω then e (idx j).1 (⟨x, hx⟩, i) else 0
  have hψ_out : ∀ j x, x ∉ Ω → ψ j x = 0 := fun j x hx => by ext i; simp [ψ, hx]
  have hP_out : ∀ x, x ∉ Ω → siteProj3 Ω χ x = 0 := fun x hx => by simp [siteProj3, hx]
  have hΓ_frame : ∀ (x y : ↥Ω) (i l : Fin 2),
      Γ (x, i) (y, l) = ∑ j : Fin n, ψ j x.1 i * star (ψ j y.1 l) := by
    intro x y i l
    rw [hdecomp (x, i) (y, l)]
    have hfilt : ∑ k : ι, (lam k : ℂ) * (e k (x, i) * star (e k (y, l))) =
        ∑ k ∈ S, e k (x, i) * star (e k (y, l)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => lam k = 1)]
      have hzero : ∑ k ∈ Finset.univ.filter (fun k => ¬lam k = 1),
          (lam k : ℂ) * (e k (x, i) * star (e k (y, l))) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : lam k ≠ 1 := (Finset.mem_filter.mp hk).2
        have h0 : lam k = 0 := (hlam01 k).resolve_right hne
        simp [h0]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]; simp
    rw [hfilt, ← Finset.sum_coe_sort S]
    refine (Equiv.sum_comp idx (fun k : ↥S => e k.1 (x, i) * star (e k.1 (y, l)))).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ => by simp [ψ, x.2, y.2]
  have hframe : IsLatFrame (siteProj3 Ω χ) ψ := by
    refine ⟨?_, ?_, ?_⟩
    · intro j c
      exact summable_of_ne_finset_zero (s := Ω) fun x hx => by simp [hψ_out j x hx]
    · intro j₁ j₂
      rw [tsum_eq_sum (s := Ω) fun x hx => by simp [hψ_out j₁ x hx]]
      have hsum : ∑ x ∈ Ω, star (ψ j₁ x) ⬝ᵥ ψ j₂ x = star (e (idx j₁).1) ⬝ᵥ e (idx j₂).1 := by
        rw [← Finset.sum_coe_sort Ω, dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [dotProduct, Pi.star_apply, ψ, x.2, ↓reduceDIte]
      rw [hsum, hon]
      by_cases h : j₁ = j₂
      · subst h; simp
      · have hne : (idx j₁).1 ≠ (idx j₂).1 := fun heq => h (idx.injective (Subtype.ext heq))
        rw [if_neg hne, if_neg h]
    · intro j x
      by_cases hx : x ∈ Ω
      · have hk1 : lam (idx j).1 = 1 := (Finset.mem_filter.mp (idx j).2).2
        have hfx := hfix (idx j).1 hk1
        ext i
        have hi := congrFun hfx (⟨x, hx⟩, i)
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, projMat, Matrix.of_apply] at hi
        rw [Finset.sum_eq_single (⟨x, hx⟩ : ↥Ω)] at hi
        · simp only [↓reduceIte] at hi
          simpa [siteProj3, hx, ψ, Matrix.mulVec, dotProduct] using hi
        · intro y _ hy
          have hxy : (⟨x, hx⟩ : ↥Ω) ≠ y := hy.symm
          simp [hxy]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp [hP_out x hx, hψ_out j x hx]
  have htr : Γ.trace.re = (n : ℝ) := by
    have htr1 : Γ.trace = ∑ j : Fin n, (1 : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, hΓ_frame]
      calc ∑ x : ↥Ω, ∑ i : Fin 2, ∑ j : Fin n, ψ j x.1 i * star (ψ j x.1 i)
          = ∑ x : ↥Ω, ∑ j : Fin n, ∑ i : Fin 2, ψ j x.1 i * star (ψ j x.1 i) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j : Fin n, ∑ x : ↥Ω, ∑ i : Fin 2, star (ψ j x.1 i) * ψ j x.1 i := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ =>
                Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = ∑ j : Fin n, (1 : ℂ) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have h1 := hon (idx j).1 (idx j).1
              rw [if_pos rfl, dotProduct, Fintype.sum_prod_type] at h1
              simpa [ψ, Pi.star_apply] using h1
    rw [htr1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    simp
  refine ⟨n, ψ, hframe, htr, ?_⟩
  -- Prove `pairQ volume θ (latW n₀ s₀) (latHatMat (siteProj3 Ω χ)) (latHatVec ∘ ψ) = formQ .d3 θ n₀ s₀ Ω χ Γ`
  let P := siteProj3 Ω χ
  have hcont_lat : ∀ (j : Fin n) (d : Fin 2), Continuous (latHat (fun x => ψ j x d)) := fun j d => by
    have : latHat (fun x => ψ j x d) = fun p => ∑ x ∈ Ω, (UnitAddTorus.mFourier (-x) p : ℂ) * ψ j x d :=
      funext (latHat_finset_3D Ω _ (fun x hx => by simp [hψ_out j x hx]))
    rw [this]
    exact continuous_finset_sum _ fun x _ => (UnitAddTorus.mFourier (-x)).continuous.mul continuous_const
  have hcont_P : ∀ a b : Fin 2, Continuous (latHat (fun x => P x a b)) := fun a b => by
    have : latHat (fun x => P x a b) = fun p => ∑ x ∈ Ω, (UnitAddTorus.mFourier (-x) p : ℂ) * P x a b :=
      funext (latHat_finset_3D Ω _ (fun x hx => by have h0 := hP_out x hx; simp [P, h0]))
    rw [this]
    exact continuous_finsetSum _ fun x _ => (UnitAddTorus.mFourier (-x)).continuous.mul continuous_const
  have hcont_w : Continuous (latW n₀ s₀) := by
    unfold latW HubbardTexture.scaleAvg
    refine continuous_finset_sum _ fun a _ => continuous_const.mul <|
      continuous_finset_sum _ fun i _ => continuous_const.mul <|
        continuous_finset_sum _ fun s _ => ?_
    exact (((UnitAddTorus.mFourier (stepZ s a)).continuous.sub continuous_const).norm.pow 2).div_const _
  have hcont_X : Continuous fun z : TorMom 3 × TorMom 3 =>
      pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2 := by
    unfold pairX
    refine Complex.continuous_re.comp (continuous_finset_sum _ fun j _ => ?_)
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, latHatVec, latHatMat, Matrix.of_apply]
    refine continuous_finset_sum _ fun b _ => (continuous_star.comp ((hcont_lat j b).comp continuous_snd)).mul ?_
    refine continuous_finset_sum _ fun c _ => ?_
    exact ((hcont_P b c).comp (continuous_snd.sub continuous_fst)).mul ((hcont_lat j c).comp continuous_fst)
  -- Integrating the second momentum gives the momentum density at the first.
  have hD := pairData_lattice P (siteProj3_isProj Ω χ hχ) (siteProj3_trace_summable Ω χ) ψ hframe
    (fun _ => 0) measurable_const (fun _ => le_rfl) ⟨0, fun _ => le_rfl⟩
  have hint_p' : ∀ p : TorMom 3,
      ∫ p' : TorMom 3, pairX (latHatMat P) (fun j => latHatVec (ψ j)) p p' =
        (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ (x, i) (y, i)).re := by
    intro p
    have hcont_j : ∀ j : Fin n, Continuous fun p' : TorMom 3 =>
        star (latHatVec (ψ j) p') ⬝ᵥ latHatMat P (p' - p) *ᵥ latHatVec (ψ j) p := fun j => by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, latHatVec, latHatMat, Matrix.of_apply]
      refine continuous_finset_sum _ fun b _ => (continuous_star.comp (hcont_lat j b)).mul ?_
      exact continuous_finset_sum _ fun c _ =>
        ((hcont_P b c).comp (continuous_id.sub continuous_const)).mul continuous_const
    have hre : (∫ p' : TorMom 3, pairX (latHatMat P) (fun j => latHatVec (ψ j)) p p') =
        (∫ p' : TorMom 3, ∑ j : Fin n,
          star (latHatVec (ψ j) p') ⬝ᵥ latHatMat P (p' - p) *ᵥ latHatVec (ψ j) p).re :=
      Complex.reCLM.integral_comp_comm (integrable_finsetSum Finset.univ fun j _ =>
        (hcont_j j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [hre, integral_finsetSum Finset.univ fun j _ =>
      (hcont_j j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    have hcar : ∀ j : Fin n,
        (∫ p' : TorMom 3, star (latHatVec (ψ j) p') ⬝ᵥ latHatMat P (p' - p) *ᵥ latHatVec (ψ j) p) =
        ∑ i : Fin 2, star (latHatVec (ψ j) p i) * latHatVec (ψ j) p i := by
      intro j
      have h1 : ∀ p' : TorMom 3,
          star (latHatVec (ψ j) p') ⬝ᵥ latHatMat P (p' - p) *ᵥ latHatVec (ψ j) p =
          ∑ c : Fin 2, star ((latHatMat P (p - p') *ᵥ latHatVec (ψ j) p') c) * latHatVec (ψ j) p c := by
        intro p'
        have hherm : (latHatMat P (p - p'))ᴴ = latHatMat P (p' - p) := by
          have h0 := hD.herm (p' - p)
          rw [neg_sub] at h0
          rw [h0, Matrix.conjTranspose_conjTranspose]
        rw [← hherm, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
        rfl
      simp_rw [h1]
      rw [integral_finsetSum Finset.univ fun c _ => ?_]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [integral_mul_const]
        congr 1
        have hst : (∫ p' : TorMom 3, star ((latHatMat P (p - p') *ᵥ latHatVec (ψ j) p') c)) =
            star (∫ p' : TorMom 3, (latHatMat P (p - p') *ᵥ latHatVec (ψ j) p') c) := integral_conj
        rw [hst]
        congr 1
        exact hD.reproducing j p c
      · refine ((continuous_star.comp ?_).mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
        simp only [Matrix.mulVec, dotProduct, latHatMat, Matrix.of_apply, latHatVec]
        exact continuous_finset_sum _ fun b _ =>
          ((hcont_P c b).comp (continuous_const.sub continuous_id)).mul (hcont_lat j b)
    simp_rw [hcar]
    congr 1
    calc ∑ j : Fin n, ∑ i : Fin 2, star (latHatVec (ψ j) p i) * latHatVec (ψ j) p i
        = ∑ j : Fin n, ∑ i : Fin 2,
            (∑ y ∈ Ω, (UnitAddTorus.mFourier y p : ℂ) * star (ψ j y i)) *
            (∑ x ∈ Ω, (UnitAddTorus.mFourier (-x) p : ℂ) * ψ j x i) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            congr 1
            · rw [latHatVec, latHat_finset_3D Ω _ (fun x hx => by simp [hψ_out j x hx]), star_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              have hst : star (UnitAddTorus.mFourier (-y) p : ℂ) = UnitAddTorus.mFourier y p := by
                have h1 := UnitAddTorus.mFourier_neg (n := -y) (x := p)
                rw [neg_neg] at h1; exact h1.symm
              rw [star_mul', hst]
            · exact latHat_finset_3D Ω _ (fun x hx => by simp [hψ_out j x hx]) p
      _ = ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
            (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ (x, i) (y, i) := by
            simp_rw [hΓ_frame, ← Finset.sum_coe_sort Ω, Finset.sum_mul, Finset.mul_sum]
            -- Reorder sums cleanly
            calc ∑ j : Fin n, ∑ i : Fin 2, ∑ y : ↥Ω, ∑ x : ↥Ω,
                    (UnitAddTorus.mFourier y.1 p : ℂ) * star (ψ j y.1 i) *
                      ((UnitAddTorus.mFourier (-x.1) p : ℂ) * ψ j x.1 i)
                = ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2, ∑ j : Fin n,
                    (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (ψ j x.1 i * star (ψ j y.1 i)) := by
                  have hterm : ∀ (j : Fin n) (i : Fin 2) (y x : ↥Ω),
                      (UnitAddTorus.mFourier y.1 p : ℂ) * star (ψ j y.1 i) *
                        ((UnitAddTorus.mFourier (-x.1) p : ℂ) * ψ j x.1 i) =
                      (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (ψ j x.1 i * star (ψ j y.1 i)) := by
                    intro j i y x
                    have hm : (UnitAddTorus.mFourier y.1 p : ℂ) * UnitAddTorus.mFourier (-x.1) p =
                        UnitAddTorus.mFourier (y.1 - x.1) p := by
                      rw [← UnitAddTorus.mFourier_add, sub_eq_add_neg]
                    rw [← hm]; ring
                  simp_rw [hterm]
                  rw [Finset.sum_comm]
                  have s1 : ∀ i : Fin 2,
                      ∑ j : Fin n, ∑ y : ↥Ω, ∑ x : ↥Ω,
                        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (ψ j x.1 i * star (ψ j y.1 i)) =
                      ∑ y : ↥Ω, ∑ x : ↥Ω, ∑ j : Fin n,
                        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (ψ j x.1 i * star (ψ j y.1 i)) := by
                    intro i
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
                  simp_rw [s1]
                  rw [Finset.sum_comm]
                  have s2 : ∀ y : ↥Ω,
                      ∑ i : Fin 2, ∑ x : ↥Ω, ∑ j : Fin n,
                        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (ψ j x.1 i * star (ψ j y.1 i)) =
                      ∑ x : ↥Ω, ∑ i : Fin 2, ∑ j : Fin n,
                        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (ψ j x.1 i * star (ψ j y.1 i)) :=
                    fun y => Finset.sum_comm
                  simp_rw [s2]
                  exact Finset.sum_comm
              _ = _ := rfl
  -- Term 1: `∫∫ w(z.1) * pairX(z.1, z.2) = momTrace (latW n₀ s₀) Ω Γ`
  have hI1 : ∫ z : TorMom 3 × TorMom 3,
      latW n₀ s₀ z.1 * pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2
      ∂((volume : Measure (TorMom 3)).prod volume) =
      momTrace (multiW .d3 n₀ s₀) Ω Γ := by
    have hi_prod : Integrable (fun z : TorMom 3 × TorMom 3 =>
        latW n₀ s₀ z.1 * pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2)
        ((volume : Measure (TorMom 3)).prod volume) :=
      ((hcont_w.comp continuous_fst).mul hcont_X).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_prod _ hi_prod]
    unfold momTrace
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [integral_const_mul, hint_p' p]
    rfl
  -- Term 2: `∫∫ w(z.2) * pairX(z.1, z.2) = momTrace (latW n₀ s₀) Ω Γ`
  have hX_symm : ∀ p p' : TorMom 3,
      pairX (latHatMat P) (fun j => latHatVec (ψ j)) p' p =
        pairX (latHatMat P) (fun j => latHatVec (ψ j)) p p' := by
    intro p p'
    unfold pairX
    rw [Complex.re_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hherm : (latHatMat P (p' - p))ᴴ = latHatMat P (p - p') := by
      have h0 := hD.herm (p - p')
      rw [neg_sub] at h0
      rw [h0, Matrix.conjTranspose_conjTranspose]
    have hconj : star (star (latHatVec (ψ j) p') ⬝ᵥ latHatMat P (p' - p) *ᵥ latHatVec (ψ j) p) =
        star (latHatVec (ψ j) p) ⬝ᵥ latHatMat P (p - p') *ᵥ latHatVec (ψ j) p' := by
      rw [← hherm]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
        Matrix.conjTranspose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [← hconj, Complex.star_def, Complex.conj_re]
  have hI2 : ∫ z : TorMom 3 × TorMom 3,
      latW n₀ s₀ z.2 * pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2
      ∂((volume : Measure (TorMom 3)).prod volume) =
      momTrace (multiW .d3 n₀ s₀) Ω Γ := by
    have hswap := integral_prod_symm
      (μ := (volume : Measure (TorMom 3))) (ν := (volume : Measure (TorMom 3)))
      (fun z : TorMom 3 × TorMom 3 => latW n₀ s₀ z.2 * pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2)
      (((hcont_w.comp continuous_snd).mul hcont_X).integrable_of_hasCompactSupport
        (μ := (volume : Measure (TorMom 3)).prod volume) (HasCompactSupport.of_compactSpace _))
    rw [hswap]
    simp_rw [hX_symm]
    rw [← integral_prod
      (fun z : TorMom 3 × TorMom 3 => latW n₀ s₀ z.1 * pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2)
      (((hcont_w.comp continuous_fst).mul hcont_X).integrable_of_hasCompactSupport
        (μ := (volume : Measure (TorMom 3)).prod volume) (HasCompactSupport.of_compactSpace _))]
    exact hI1
  -- Term 3: `1/2 * ∫∫ w(z.1 - z.2) * pairX(z.1, z.2) = turnW .d3 n₀ s₀ Ω χ Γ`
  have hshift_sum : ∀ k : Z3,
      ∫ z : TorMom 3 × TorMom 3,
        ‖(UnitAddTorus.mFourier k (z.1 - z.2) : ℂ) - 1‖ ^ 2 *
          pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2
        ∂((volume : Measure (TorMom 3)).prod volume) =
      ∑ x : ↥Ω, (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P (x.1 + k) - P (x.1 - k)) *
        Matrix.of fun r c => Γ (x, r) (x, c)).trace.re := by
    intro k
    have hpt : ∀ z : TorMom 3 × TorMom 3,
        ‖(UnitAddTorus.mFourier k (z.1 - z.2) : ℂ) - 1‖ ^ 2 *
          pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2 =
        (∑ j : Fin n,
          (2 * (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1) -
           (UnitAddTorus.mFourier k (z.1 - z.2) : ℂ) *
             (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1) -
           (UnitAddTorus.mFourier (-k) (z.1 - z.2) : ℂ) *
             (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1))).re := by
      intro z
      unfold pairX
      rw [← Complex.re_ofReal_mul, mF_norm_3D, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hpt]
    have hcont_term : ∀ (m : Z3) (j : Fin n), Continuous fun z : TorMom 3 × TorMom 3 =>
        (UnitAddTorus.mFourier m (z.1 - z.2) : ℂ) *
          (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1) := by
      intro m j
      refine ((UnitAddTorus.mFourier m).continuous.comp (continuous_fst.sub continuous_snd)).mul ?_
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, latHatVec, latHatMat, Matrix.of_apply]
      refine continuous_finset_sum _ fun b _ => (continuous_star.comp ((hcont_lat j b).comp continuous_snd)).mul ?_
      exact continuous_finset_sum _ fun c _ =>
        ((hcont_P b c).comp (continuous_snd.sub continuous_fst)).mul ((hcont_lat j c).comp continuous_fst)
    have hcont_0 : ∀ j : Fin n, Continuous fun z : TorMom 3 × TorMom 3 =>
        star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1 := fun j => by
      have h := hcont_term 0 j
      simpa [UnitAddTorus.mFourier_zero] using h
    have hint_j : ∀ j : Fin n, Integrable (fun z : TorMom 3 × TorMom 3 =>
        2 * (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1) -
        (UnitAddTorus.mFourier k (z.1 - z.2) : ℂ) *
          (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1) -
        (UnitAddTorus.mFourier (-k) (z.1 - z.2) : ℂ) *
          (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1))
        ((volume : Measure (TorMom 3)).prod volume) := fun j =>
      ((((continuous_const.mul (hcont_0 j)).sub (hcont_term k j)).sub
        (hcont_term (-k) j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hint_sum : Integrable (fun z : TorMom 3 × TorMom 3 => ∑ j : Fin n,
        (2 * (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1) -
        (UnitAddTorus.mFourier k (z.1 - z.2) : ℂ) *
          (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1) -
        (UnitAddTorus.mFourier (-k) (z.1 - z.2) : ℂ) *
          (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1)))
        ((volume : Measure (TorMom 3)).prod volume) :=
      integrable_finsetSum Finset.univ fun j _ => hint_j j
    have hre_comm : (∫ z : TorMom 3 × TorMom 3,
        (∑ j : Fin n,
          (2 * (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1) -
          (UnitAddTorus.mFourier k (z.1 - z.2) : ℂ) *
            (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1) -
          (UnitAddTorus.mFourier (-k) (z.1 - z.2) : ℂ) *
            (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1))).re
        ∂((volume : Measure (TorMom 3)).prod volume)) =
        (∫ z : TorMom 3 × TorMom 3,
          ∑ j : Fin n,
            (2 * (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1) -
            (UnitAddTorus.mFourier k (z.1 - z.2) : ℂ) *
              (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1) -
            (UnitAddTorus.mFourier (-k) (z.1 - z.2) : ℂ) *
              (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1))
          ∂((volume : Measure (TorMom 3)).prod volume)).re :=
      Complex.reCLM.integral_comp_comm hint_sum
    rw [hre_comm, integral_finsetSum Finset.univ fun j _ => hint_j j]
    have hval_j : ∀ j : Fin n,
        (∫ z : TorMom 3 × TorMom 3,
          (2 * (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1) -
           (UnitAddTorus.mFourier k (z.1 - z.2) : ℂ) *
             (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1) -
           (UnitAddTorus.mFourier (-k) (z.1 - z.2) : ℂ) *
             (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1))
          ∂((volume : Measure (TorMom 3)).prod volume)) =
        ∑ x ∈ Ω, star (ψ j x) ⬝ᵥ ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P (x + k) - P (x - k)) *ᵥ ψ j x := by
      intro j
      have hcont_20 : Continuous (fun z : TorMom 3 × TorMom 3 =>
          (2 : ℂ) * (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1)) :=
        continuous_const.mul (hcont_0 j)
      have i0 := hcont_20.integrable_of_hasCompactSupport
        (μ := (volume : Measure (TorMom 3)).prod volume) (HasCompactSupport.of_compactSpace _)
      have ik := (hcont_term k j).integrable_of_hasCompactSupport
        (μ := (volume : Measure (TorMom 3)).prod volume) (HasCompactSupport.of_compactSpace _)
      have imk := (hcont_term (-k) j).integrable_of_hasCompactSupport
        (μ := (volume : Measure (TorMom 3)).prod volume) (HasCompactSupport.of_compactSpace _)
      have i0k : Integrable (fun z : TorMom 3 × TorMom 3 =>
          2 * (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1) -
          (UnitAddTorus.mFourier k (z.1 - z.2) : ℂ) *
            (star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1))
          ((volume : Measure (TorMom 3)).prod volume) := i0.sub ik
      rw [integral_sub i0k imk, integral_sub i0 ik, integral_const_mul]
      have h0 : (∫ z : TorMom 3 × TorMom 3,
          star (latHatVec (ψ j) z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec (ψ j) z.1
          ∂((volume : Measure (TorMom 3)).prod volume)) =
          ∑ x ∈ Ω, star (ψ j x) ⬝ᵥ ψ j x := by
        have hm0 := mFourier_shift_kerX_int Ω P hP_out (ψ j) (hψ_out j) 0
        simp only [UnitAddTorus.mFourier_zero, ContinuousMap.coe_one, Pi.one_apply, one_mul, sub_zero] at hm0
        rw [hm0]
        exact Finset.sum_congr rfl fun x _ => by rw [hframe.carried j x]
      rw [h0, mFourier_shift_kerX_int Ω P hP_out (ψ j) (hψ_out j) k,
        mFourier_shift_kerX_int Ω P hP_out (ψ j) (hψ_out j) (-k),
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [sub_neg_eq_add, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    simp_rw [hval_j]
    rw [Finset.sum_comm, ← Finset.sum_coe_sort Ω, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    set M := (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P (x.1 + k) - P (x.1 - k)
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, hΓ_frame,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
  have hI3 : 1 / 2 * ∫ z : TorMom 3 × TorMom 3,
      latW n₀ s₀ (z.1 - z.2) * pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2
      ∂((volume : Measure (TorMom 3)).prod volume) =
      turnW .d3 n₀ s₀ Ω χ Γ := by
    have hW_exp : ∀ t : TorMom 3, latW n₀ s₀ t =
        ∑ a : Fin 3, ∑ z ∈ scaleSet n₀ s₀,
          scaleC n₀ s₀ z.1 * (1 / (z.2 : ℝ) ^ 2) * ‖(UnitAddTorus.mFourier (stepZ z.2 a) t : ℂ) - 1‖ ^ 2 := by
      intro t
      unfold latW
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [scaleAvg_eq]
      refine Finset.sum_congr rfl fun z _ => by ring
    have hpt : ∀ z : TorMom 3 × TorMom 3,
        latW n₀ s₀ (z.1 - z.2) * pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2 =
        ∑ a : Fin 3, ∑ q ∈ scaleSet n₀ s₀,
          (scaleC n₀ s₀ q.1 * (1 / (q.2 : ℝ) ^ 2)) *
            (‖(UnitAddTorus.mFourier (stepZ q.2 a) (z.1 - z.2) : ℂ) - 1‖ ^ 2 *
              pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2) := by
      intro z
      rw [hW_exp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => mul_assoc _ _ _
    have hint_aq : ∀ (a : Fin 3) (q : Σ _ : ℕ, ℕ),
        Integrable (fun z : TorMom 3 × TorMom 3 =>
          (scaleC n₀ s₀ q.1 * (1 / (q.2 : ℝ) ^ 2)) *
            (‖(UnitAddTorus.mFourier (stepZ q.2 a) (z.1 - z.2) : ℂ) - 1‖ ^ 2 *
              pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2))
          ((volume : Measure (TorMom 3)).prod volume) := fun a q =>
      ((continuous_const.mul ((((UnitAddTorus.mFourier (stepZ q.2 a)).continuous.comp
        (continuous_fst.sub continuous_snd)).sub continuous_const).norm.pow 2 |>.mul hcont_X)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    simp_rw [hpt]
    rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun q _ => hint_aq a q]
    have hinner : ∀ a : Fin 3,
        (∫ z : TorMom 3 × TorMom 3, ∑ q ∈ scaleSet n₀ s₀,
          (scaleC n₀ s₀ q.1 * (1 / (q.2 : ℝ) ^ 2)) *
            (‖(UnitAddTorus.mFourier (stepZ q.2 a) (z.1 - z.2) : ℂ) - 1‖ ^ 2 *
              pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2)
          ∂((volume : Measure (TorMom 3)).prod volume)) =
        HubbardFerro.scaleAvg n₀ s₀ fun s =>
          (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ω,
            (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P (x.1 + Pi.single a (s : ℤ)) -
              P (x.1 - Pi.single a (s : ℤ))) * Matrix.of fun r c => Γ (x, r) (x, c)).trace.re := by
      intro a
      rw [integral_finset_sum _ fun q _ => hint_aq a q]
      have hsc : HubbardFerro.scaleAvg n₀ s₀ = HubbardTexture.scaleAvg n₀ s₀ := rfl
      rw [hsc, scaleAvg_eq]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [integral_const_mul, hshift_sum (stepZ q.2 a)]
      unfold stepZ
      ring
    simp_rw [hinner]
    unfold turnW
    simp only [↓reduceIte, P, siteProj3]
    rfl
  -- Combine the three terms
  have hi1 : Integrable (fun z : TorMom 3 × TorMom 3 =>
      latW n₀ s₀ z.1 * pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2)
      ((volume : Measure (TorMom 3)).prod volume) :=
    ((hcont_w.comp continuous_fst).mul hcont_X).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun z : TorMom 3 × TorMom 3 =>
      latW n₀ s₀ z.2 * pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2)
      ((volume : Measure (TorMom 3)).prod volume) :=
    ((hcont_w.comp continuous_snd).mul hcont_X).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi3 : Integrable (fun z : TorMom 3 × TorMom 3 =>
      θ * (latW n₀ s₀ (z.1 - z.2) * pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2))
      ((volume : Measure (TorMom 3)).prod volume) :=
    ((continuous_const.mul ((hcont_w.comp (continuous_fst.sub continuous_snd)).mul hcont_X)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  unfold pairQ formQ
  have hsplit : (fun z : TorMom 3 × TorMom 3 =>
      (latW n₀ s₀ z.1 + latW n₀ s₀ z.2 - θ * latW n₀ s₀ (z.1 - z.2)) *
        pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2) =
      fun z =>
        (latW n₀ s₀ z.1 * pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2 +
         latW n₀ s₀ z.2 * pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2) -
        θ * (latW n₀ s₀ (z.1 - z.2) * pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2) := by
    funext z; ring
  have h12 : Integrable (fun z : TorMom 3 × TorMom 3 =>
      latW n₀ s₀ z.1 * pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2 +
      latW n₀ s₀ z.2 * pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2)
      ((volume : Measure (TorMom 3)).prod volume) := hi1.add hi2
  rw [hsplit, integral_sub h12 hi3, integral_add hi1 hi2, integral_const_mul, hI1, hI2]
  have halg : 1 / 2 * (momTrace (multiW .d3 n₀ s₀) Ω Γ + momTrace (multiW .d3 n₀ s₀) Ω Γ -
      θ * ∫ z : TorMom 3 × TorMom 3,
        latW n₀ s₀ (z.1 - z.2) * pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2
        ∂((volume : Measure (TorMom 3)).prod volume)) =
      momTrace (multiW .d3 n₀ s₀) Ω Γ -
        θ * (1 / 2 * ∫ z : TorMom 3 × TorMom 3,
          latW n₀ s₀ (z.1 - z.2) * pairX (latHatMat P) (fun j => latHatVec (ψ j)) z.1 z.2
          ∂((volume : Measure (TorMom 3)).prod volume)) := by ring
  rw [halg, hI3]

/-! ## Section 3: Continuum `ρ` at `θ = 0.348`, far/large bounds, and `L¹` bound on `Cert3D.beta0` -/

private def rho348 (p : Mom 3) : Mom 3 :=
  Cert3D.Phi0 p - Real.sqrt Cert3D.theta0 • p

private lemma measurable_rho348 : Measurable rho348 := by
  have hxi : Measurable Cert3D.xi := by
    unfold Cert3D.xi
    exact Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop)
  have hlin : Measurable (fun p : Mom 3 => Real.sqrt Cert3D.theta0 • p) :=
    (continuous_id.const_smul (Real.sqrt Cert3D.theta0)).measurable
  change Measurable (fun p : Mom 3 => (Cert3D.xi ‖p‖ / ‖p‖) • p - Real.sqrt Cert3D.theta0 • p)
  exact (((hxi.comp measurable_norm).div measurable_norm).smul measurable_id).sub hlin

private lemma rho348_norm_radial (p : Mom 3) :
    ‖rho348 p‖ = |Cert3D.xi ‖p‖ - Real.sqrt Cert3D.theta0 * ‖p‖| := by
  by_cases hp : p = 0
  · subst p; norm_num [rho348, Cert3D.Phi0, Cert3D.xi]
  · have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
    calc ‖rho348 p‖
        = |Cert3D.xi ‖p‖ / ‖p‖ - Real.sqrt Cert3D.theta0| * ‖p‖ := by
            rw [rho348, Cert3D.Phi0, ← sub_smul, norm_smul, Real.norm_eq_abs]
      _ = |(Cert3D.xi ‖p‖ / ‖p‖ - Real.sqrt Cert3D.theta0) * ‖p‖| := by
            rw [abs_mul, abs_of_nonneg (norm_nonneg p)]
      _ = |Cert3D.xi ‖p‖ - Real.sqrt Cert3D.theta0 * ‖p‖| := by
            congr 1; field_simp [hn]

private lemma norm_rho348_inside (p : Mom 3) (hp : ‖p‖ ≤ 1) :
    ‖rho348 p‖ ≤ (Real.sqrt Cert3D.theta0 + 0.195) * ‖p‖ := by
  rw [rho348_norm_radial p]
  have hxi : Cert3D.xi ‖p‖ = -0.195 * ‖p‖ * Real.sqrt (1 - ‖p‖ ^ 2) := by
    unfold Cert3D.xi
    split_ifs with h
    · have heq : ‖p‖ = 1 := le_antisymm hp h
      rw [heq]; norm_num
    · rfl
  have hs1 : Real.sqrt (1 - ‖p‖ ^ 2) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖p‖] : 1 - ‖p‖ ^ 2 ≤ 1)
  have hn : -0.195 * ‖p‖ * Real.sqrt (1 - ‖p‖ ^ 2) - Real.sqrt Cert3D.theta0 * ‖p‖ ≤ 0 := by
    have h1 : 0 ≤ ‖p‖ * Real.sqrt (1 - ‖p‖ ^ 2) := mul_nonneg (norm_nonneg p) (Real.sqrt_nonneg _)
    have h2 : 0 ≤ Real.sqrt Cert3D.theta0 * ‖p‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg p)
    nlinarith
  rw [hxi, abs_of_nonpos hn]
  nlinarith [mul_le_mul_of_nonneg_left hs1 (norm_nonneg p)]

private lemma norm_rho348_outside (p : Mom 3) (hp : 1 ≤ ‖p‖) :
    ‖rho348 p‖ ≤ Real.sqrt Cert3D.theta0 / ‖p‖ ^ 3 := by
  rw [rho348_norm_radial p]
  set r := ‖p‖
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hp
  have hrne : r ≠ 0 := ne_of_gt hrpos
  have hr2ge : (1 : ℝ) ≤ r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
  let v : ℝ := 1 / r ^ 2
  let g : ℝ := 1 + v / 2 - 0.5355 * v ^ 2
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ 1 := (div_le_iff₀ (pow_pos hrpos 2)).2 (by nlinarith)
  have hv2le : v ^ 2 ≤ v := by nlinarith [mul_nonneg hv0 (sub_nonneg.mpr hv1)]
  have hv32 : v ^ 3 ≤ v ^ 2 := by nlinarith [mul_nonneg (pow_nonneg hv0 2) (sub_nonneg.mpr hv1)]
  have hv42 : v ^ 4 ≤ v ^ 2 := by nlinarith [hv32, mul_nonneg (pow_nonneg hv0 3) (sub_nonneg.mpr hv1)]
  have hg0 : 0 ≤ g := by dsimp [g]; nlinarith [hv0, hv2le, hv1]
  have hpoly1 : (1 - v) * g ^ 2 ≤ 1 := by
    dsimp [g]; nlinarith [hv32, hv42, sq_nonneg v, pow_nonneg hv0 5]
  have hpoly2 : (1 - v ^ 2) ^ 2 ≤ (1 - v) * g ^ 2 := by
    have hbase : (1 - v) * (1 + v) ^ 2 ≤ g ^ 2 := by
      dsimp [g]; nlinarith [sq_nonneg v, pow_nonneg hv0 3, pow_nonneg hv0 4]
    nlinarith [mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr hv1)]
  have hsqr : Real.sqrt ((1 - v) * g ^ 2) = Real.sqrt (1 - v) * g := by
    rw [Real.sqrt_mul (sub_nonneg.mpr hv1), Real.sqrt_sq hg0]
  have hu : Real.sqrt (1 - v) * g ≤ 1 := by
    rw [← hsqr]; exact (Real.sqrt_le_sqrt hpoly1).trans_eq Real.sqrt_one
  have hl : 1 - v ^ 2 ≤ Real.sqrt (1 - v) * g := by
    rw [← hsqr, ← Real.sqrt_sq (by nlinarith : 0 ≤ 1 - v ^ 2)]
    exact Real.sqrt_le_sqrt hpoly2
  have hg_eq : 1 + 1 / (2 * r ^ 2) - 0.5355 / r ^ 4 = g := by dsimp [g, v]; field_simp [hrne]
  have hroot : Real.sqrt (Cert3D.theta0 * (r ^ 2 - 1)) = Real.sqrt Cert3D.theta0 * r * Real.sqrt (1 - v) := by
    have hr_sq : r ^ 2 - 1 = r ^ 2 * (1 - v) := by dsimp [v]; field_simp [hrne]
    rw [hr_sq, Real.sqrt_mul (by norm_num [Cert3D.theta0]), Real.sqrt_mul (sq_nonneg r),
      Real.sqrt_sq hrpos.le]; ring
  have hxi : Cert3D.xi r = (Real.sqrt Cert3D.theta0 * r) * (Real.sqrt (1 - v) * g) := by
    rw [Cert3D.xi, ite_eq_left hp, hg_eq, hroot]; ring
  have hA : 0 ≤ Real.sqrt Cert3D.theta0 * r := mul_nonneg (Real.sqrt_nonneg _) hrpos.le
  have hnonpos : (Real.sqrt Cert3D.theta0 * r) * (Real.sqrt (1 - v) * g) - Real.sqrt Cert3D.theta0 * r ≤ 0 := by
    apply sub_nonpos.mpr; simpa only [mul_one] using mul_le_mul_of_nonneg_left hu hA
  calc |Cert3D.xi r - Real.sqrt Cert3D.theta0 * r|
      = (Real.sqrt Cert3D.theta0 * r) * (1 - Real.sqrt (1 - v) * g) := by
          rw [hxi, abs_of_nonpos hnonpos]; ring
    _ ≤ (Real.sqrt Cert3D.theta0 * r) * v ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hA
    _ = Real.sqrt Cert3D.theta0 / r ^ 3 := by dsimp [v]; field_simp [hrne]

private lemma norm_rho348_le_one (p : Mom 3) : ‖rho348 p‖ ≤ 1 := by
  have hs : Real.sqrt Cert3D.theta0 ≤ (0.6 : ℝ) := by
    calc Real.sqrt Cert3D.theta0 ≤ Real.sqrt ((0.6 : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by norm_num [Cert3D.theta0])
      _ = 0.6 := Real.sqrt_sq (by norm_num)
  by_cases hp : ‖p‖ ≤ 1
  · calc ‖rho348 p‖ ≤ (Real.sqrt Cert3D.theta0 + 0.195) * ‖p‖ := norm_rho348_inside p hp
      _ ≤ (Real.sqrt Cert3D.theta0 + 0.195) * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ 1 := by linarith
  · have hp' : 1 ≤ ‖p‖ := le_of_lt (lt_of_not_ge hp)
    have h3 : (1 : ℝ) ≤ ‖p‖ ^ 3 := one_le_pow₀ hp'
    calc ‖rho348 p‖ ≤ Real.sqrt Cert3D.theta0 / ‖p‖ ^ 3 := norm_rho348_outside p hp'
      _ ≤ Real.sqrt Cert3D.theta0 / 1 := div_le_div_of_nonneg_left (Real.sqrt_nonneg _) zero_lt_one h3
      _ ≤ 1 := by linarith

private lemma radial_integral_3D (f : ℝ → ℝ) :
    (∫ p : Mom 3, f ‖p‖ ∂momMeasure 3) =
      (1 / (2 * Real.pi ^ 2)) * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r := by
  have hd : Module.finrank ℝ (Mom 3) = 3 := by simp [Mom]
  have hball : (volume : Measure (Mom 3)).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    norm_num [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  have hr : (∫ p : Mom 3, f ‖p‖) = (3 : ℝ) * (Real.pi * 4 / 3) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r) := by
    simpa [hd, hball, nsmul_eq_mul, smul_eq_mul, mul_assoc] using
      (integral_fun_norm_addHaar (volume : Measure (Mom 3)) f)
  rw [momMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, hr]
  field_simp [ne_of_gt Real.pi_pos]; ring

private lemma radial_integrable_3D (f : ℝ → ℝ)
    (hf : IntegrableOn (fun r => r ^ 2 * f r) (Set.Ioi (0 : ℝ))) :
    Integrable (fun p : Mom 3 => f ‖p‖) (momMeasure 3) := by
  have hv : Integrable (fun p : Mom 3 => f ‖p‖) (volume : Measure (Mom 3)) :=
    (integrable_fun_norm_addHaar (volume : Measure (Mom 3))).2 (by simpa [Mom, smul_eq_mul] using hf)
  exact hv.smul_measure ENNReal.ofReal_ne_top

private lemma rho348_sq_integrable_and_gap :
    Integrable (fun p : Mom 3 => ‖rho348 p‖ ^ 2) (momMeasure 3) ∧
      Cert3D.theta0 / (1 - Cert3D.theta0) * (∫ p : Mom 3, ‖rho348 p‖ ^ 2 ∂momMeasure 3) +
        1 / (400 * Real.pi ^ 2) ≤ L13 := by
  let A : ℝ := (Real.sqrt Cert3D.theta0 + 0.195) ^ 2
  let M : ℝ → ℝ := fun r => if r ≤ 1 then A * r ^ 2 else Cert3D.theta0 / r ^ 6
  have hle : ∀ p : Mom 3, ‖rho348 p‖ ^ 2 ≤ M ‖p‖ := fun p => by
    dsimp only [M]
    by_cases hp : ‖p‖ ≤ 1
    · rw [if_pos hp]
      calc ‖rho348 p‖ ^ 2 ≤ ((Real.sqrt Cert3D.theta0 + 0.195) * ‖p‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_rho348_inside p hp) 2
        _ = A * ‖p‖ ^ 2 := by dsimp [A]; ring
    · rw [if_neg hp]
      have hp1 : 1 ≤ ‖p‖ := le_of_lt (lt_of_not_ge hp)
      calc ‖rho348 p‖ ^ 2 ≤ (Real.sqrt Cert3D.theta0 / ‖p‖ ^ 3) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_rho348_outside p hp1) 2
        _ = Cert3D.theta0 / ‖p‖ ^ 6 := by
            rw [div_pow, Real.sq_sqrt (by norm_num [Cert3D.theta0]), ← pow_mul]
  have hhead_int : IntegrableOn (fun r : ℝ => r ^ 2 * M r) (Set.Ioc (0 : ℝ) 1) := by
    have h1 : IntegrableOn (fun r : ℝ => A * r ^ 4) (Set.Ioc (0 : ℝ) 1) :=
      ((continuous_const.mul (continuous_id.pow 4)).integrableOn_Icc).mono_set
        (fun r hr => ⟨le_of_lt hr.1, hr.2⟩)
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    dsimp only [M]; rw [if_pos hr.2]; ring
  have htail_int : IntegrableOn (fun r : ℝ => r ^ 2 * M r) (Set.Ioi (1 : ℝ)) := by
    have h1 : IntegrableOn (fun r : ℝ => Cert3D.theta0 * r ^ (-4 : ℝ)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) zero_lt_one).const_mul _
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := lt_trans zero_lt_one hr
    dsimp only [M]; rw [if_neg (not_le.mpr hr)]
    rw [show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    field_simp [hr0.ne']
  have hsets : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := by
    ext r; constructor
    · rintro (hr | hr)
      · exact hr.1
      · exact lt_trans zero_lt_one hr
    · intro hr; by_cases h : r ≤ 1; exact Or.inl ⟨hr, h⟩; exact Or.inr (lt_of_not_ge h)
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
  have hM_int_Ioi : IntegrableOn (fun r : ℝ => r ^ 2 * M r) (Set.Ioi (0 : ℝ)) := by
    rw [← hsets]; exact hhead_int.union htail_int
  have hM_int : Integrable (fun p : Mom 3 => M ‖p‖) (momMeasure 3) := radial_integrable_3D M hM_int_Ioi
  have hrho_int : Integrable (fun p : Mom 3 => ‖rho348 p‖ ^ 2) (momMeasure 3) := by
    refine hM_int.mono' (((continuous_norm.pow 2).measurable.comp measurable_rho348).aestronglyMeasurable) ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle p
  refine ⟨hrho_int, ?_⟩
  have hhead_val : ∫ r in Set.Ioc (0 : ℝ) 1, r ^ 2 * M r = A / 5 := by
    calc ∫ r in Set.Ioc (0 : ℝ) 1, r ^ 2 * M r
        = ∫ r in Set.Ioc (0 : ℝ) 1, A * r ^ 4 :=
            setIntegral_congr_fun measurableSet_Ioc fun r hr => by dsimp [M]; rw [if_pos hr.2]; ring
      _ = A * ∫ r in (0 : ℝ)..1, r ^ 4 := by
            rw [integral_const_mul, intervalIntegral.integral_of_le (by norm_num)]
      _ = A / 5 := by norm_num [integral_pow]; ring
  have htail_val : ∫ r in Set.Ioi (1 : ℝ), r ^ 2 * M r = Cert3D.theta0 / 3 := by
    calc ∫ r in Set.Ioi (1 : ℝ), r ^ 2 * M r
        = ∫ r in Set.Ioi (1 : ℝ), Cert3D.theta0 * r ^ (-4 : ℝ) :=
            setIntegral_congr_fun measurableSet_Ioi fun r hr => by
              have hr0 : 0 < r := lt_trans zero_lt_one hr
              dsimp [M]; rw [if_neg (not_le.mpr hr), show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
              field_simp [hr0.ne']
      _ = Cert3D.theta0 * ∫ r in Set.Ioi (1 : ℝ), r ^ (-4 : ℝ) := integral_const_mul _ _
      _ = Cert3D.theta0 / 3 := by
            rw [integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) zero_lt_one]; norm_num; ring
  have hM_val : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * M r = A / 5 + Cert3D.theta0 / 3 := by
    rw [← hsets, setIntegral_union hdisj measurableSet_Ioi hhead_int htail_int, hhead_val, htail_val]
  have hint_le : ∫ p : Mom 3, ‖rho348 p‖ ^ 2 ∂momMeasure 3 ≤
      (1 / (2 * Real.pi ^ 2)) * (A / 5 + Cert3D.theta0 / 3) := by
    calc ∫ p : Mom 3, ‖rho348 p‖ ^ 2 ∂momMeasure 3
        ≤ ∫ p : Mom 3, M ‖p‖ ∂momMeasure 3 := integral_mono hrho_int hM_int hle
      _ = (1 / (2 * Real.pi ^ 2)) * (A / 5 + Cert3D.theta0 / 3) := by
            rw [radial_integral_3D M, hM_val]
  -- Numerical gap: `0.348 / 0.652 * ((√0.348 + 0.195)^2 / 5 + 0.348 / 3) + 1/200 ≤ 2/15`
  have hnum : Cert3D.theta0 / (1 - Cert3D.theta0) * (A / 5 + Cert3D.theta0 / 3) + 1 / 200 ≤ 2 / 15 := by
    have hs : Real.sqrt Cert3D.theta0 ^ 2 = 0.348 := Real.sq_sqrt (by norm_num [Cert3D.theta0])
    have hu : Real.sqrt Cert3D.theta0 ≤ 0.59 := by
      by_contra h
      have hgt : 0.59 < Real.sqrt Cert3D.theta0 := lt_of_not_ge h
      nlinarith
    have hA : A ≤ (0.59 + 0.195) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    norm_num [Cert3D.theta0] at hA ⊢
    nlinarith
  have hcoeff_nn : 0 ≤ Cert3D.theta0 / (1 - Cert3D.theta0) := by norm_num [Cert3D.theta0]
  have hpi_nn : 0 ≤ 1 / (2 * Real.pi ^ 2) := by positivity
  have hstep := mul_le_mul_of_nonneg_left hint_le hcoeff_nn
  have hmul := mul_le_mul_of_nonneg_left hnum hpi_nn
  have hL13 : (1 / (2 * Real.pi ^ 2)) * (2 / 15) = L13 := by
    unfold L13; field_simp [Real.pi_pos.ne']
  have h400 : (1 / (2 * Real.pi ^ 2)) * (1 / 200) = 1 / (400 * Real.pi ^ 2) := by ring
  linarith

/-- Far-pair bound at `θ = 0.348`: if both weights are `≥ 300` and `‖r‖, ‖r'‖ ≤ 1`, then
`𝒰 ≥ 1` and `β ≥ -15 ‖r - r'‖²`. -/
private lemma hB_far_348 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (q q' r r' : H) (hq : 300 ≤ ‖q‖ ^ 2) (hq' : 300 ≤ ‖q'‖ ^ 2) (hr : ‖r‖ ≤ 1) (hr' : ‖r'‖ ≤ 1) :
    let U := |‖q‖ ^ 2 - 1| + |‖q'‖ ^ 2 - 1| - ‖Real.sqrt Cert3D.theta0 • (q - q') + (r - r')‖ ^ 2
    let E := (‖q‖ ^ 2 - 1) + (‖q'‖ ^ 2 - 1) - Cert3D.theta0 * ‖q - q'‖ ^ 2
    1 ≤ U ∧ -(15 * ‖r - r'‖ ^ 2) ≤ max 0 (1 - ‖q‖ ^ 2) + max 0 (1 - ‖q'‖ ^ 2) - (U - E) ^ 2 / (4 * U) := by
  intro U E
  set a := ‖q‖ ^ 2
  set b := ‖q'‖ ^ 2
  set Y := Real.sqrt Cert3D.theta0 • (q - q')
  set Z := r - r'
  have hθ : Real.sqrt Cert3D.theta0 ^ 2 = 0.348 := Real.sq_sqrt (by norm_num [Cert3D.theta0])
  have hY : ‖Y‖ ^ 2 = 0.348 * ‖q - q'‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), hθ]
  have hpar : ‖q - q'‖ ^ 2 ≤ 2 * (a + b) := by
    nlinarith [norm_sub_le q q', norm_nonneg (q - q'), norm_nonneg q, norm_nonneg q', sq_nonneg (‖q‖ - ‖q'‖)]
  have hyy : ‖Y‖ ^ 2 ≤ 0.696 * (a + b) := by linarith
  have hzz : ‖Z‖ ^ 2 ≤ 4 := by
    have h1 : ‖Z‖ ≤ 2 := (norm_sub_le r r').trans (by linarith)
    nlinarith [norm_nonneg Z]
  have hin := abs_real_inner_le_norm Y Z
  obtain ⟨hi1, hi2⟩ := abs_le.1 hin
  have hadd := norm_add_sq_real Y Z
  have hUeq : U = a + b - 2 - (‖Y‖ ^ 2 + 2 * inner ℝ Y Z + ‖Z‖ ^ 2) := by
    dsimp only [U, Y, Z, a, b]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), hadd]; ring
  have hEeq : E = a + b - 2 - ‖Y‖ ^ 2 := by
    dsimp only [E, a, b]; rw [hY, Cert3D.theta0]; ring
  have hUlo : 0.1 * (a + b) + 1 ≤ U := by
    rw [hUeq]
    nlinarith [sq_nonneg (‖Y‖ - 20 * ‖Z‖), norm_nonneg Y, norm_nonneg Z]
  refine ⟨by linarith, ?_⟩
  have hU0 : 0 < U := by linarith
  have h2 : |2 * inner ℝ Y Z + ‖Z‖ ^ 2| ≤ 2 * (‖Y‖ * ‖Z‖) + ‖Z‖ ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖Z‖, norm_nonneg Y, norm_nonneg Z]
  have h3 : (2 * inner ℝ Y Z + ‖Z‖ ^ 2) ^ 2 ≤ ‖Z‖ ^ 2 * (2 * ‖Y‖ + ‖Z‖) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at this
    calc (2 * inner ℝ Y Z + ‖Z‖ ^ 2) ^ 2 ≤ (2 * (‖Y‖ * ‖Z‖) + ‖Z‖ ^ 2) ^ 2 := this
      _ = ‖Z‖ ^ 2 * (2 * ‖Y‖ + ‖Z‖) ^ 2 := by ring
  have h4 : (2 * ‖Y‖ + ‖Z‖) ^ 2 ≤ 6 * (a + b) := by
    nlinarith [sq_nonneg (2 * ‖Y‖ - ‖Z‖), norm_nonneg Y, norm_nonneg Z]
  have h5 : (U - E) ^ 2 ≤ 15 * ‖Z‖ ^ 2 * (4 * U) := by
    have hdiff : U - E = -(2 * inner ℝ Y Z + ‖Z‖ ^ 2) := by rw [hUeq, hEeq]; ring
    rw [hdiff, neg_sq]
    calc (2 * inner ℝ Y Z + ‖Z‖ ^ 2) ^ 2
        ≤ ‖Z‖ ^ 2 * (2 * ‖Y‖ + ‖Z‖) ^ 2 := h3
      _ ≤ ‖Z‖ ^ 2 * (6 * (a + b)) := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      _ ≤ ‖Z‖ ^ 2 * (60 * U) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = 15 * ‖Z‖ ^ 2 * (4 * U) := by ring
  have hdiv : (U - E) ^ 2 / (4 * U) ≤ 15 * ‖Z‖ ^ 2 := (div_le_iff₀ (by linarith)).2 h5
  have m1 := le_max_left (0 : ℝ) (1 - a)
  have m2 := le_max_left (0 : ℝ) (1 - b)
  linarith

/-- Large-pair bound at `θ = 0.348` (analogous to `HubbardTexture.hB_large`). -/
private lemma hB_large_348 (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (q q' r r' : H),
      ‖q‖ ≤ A → M ≤ ‖q'‖ ^ 2 → ‖r‖ ≤ 1 → ‖r'‖ ≤ ε →
      let U := |‖q‖ ^ 2 - 1| + |‖q'‖ ^ 2 - 1| - ‖Real.sqrt Cert3D.theta0 • (q - q') + (r - r')‖ ^ 2
      let E := (‖q‖ ^ 2 - 1) + (‖q'‖ ^ 2 - 1) - Cert3D.theta0 * ‖q - q'‖ ^ 2
      1 ≤ U ∧
        max 0 (1 - ‖q‖ ^ 2) - Cert3D.theta0 / (1 - Cert3D.theta0) * ‖r‖ ^ 2 - 10 * ε ≤
          max 0 (1 - ‖q‖ ^ 2) + max 0 (1 - ‖q'‖ ^ 2) - (U - E) ^ 2 / (4 * U) := by
  let s : ℝ := Real.sqrt Cert3D.theta0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = Cert3D.theta0 := Real.sq_sqrt (by norm_num [Cert3D.theta0])
  have hs1 : s ≤ 1 := by nlinarith [hs2, show Cert3D.theta0 ≤ 1 by norm_num [Cert3D.theta0], sq_nonneg (s - 1)]
  let c₁ : ℝ := 2 * (A + 2) + (A + 2) ^ 2 + 1
  let c₂ : ℝ := 8 + 4 * A
  have hA0 : 0 ≤ A := by linarith
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
  have hden : 0 < 1 - Cert3D.theta0 := by norm_num [Cert3D.theta0]
  let B : ℝ := (8 * c₂ + c₂ ^ 2 + 44 * c₁) / (21 * ε) + (c₁ + 1) / (1 - Cert3D.theta0) + 1
  have hB1 : 1 ≤ B := by
    have t1 : 0 ≤ (8 * c₂ + c₂ ^ 2 + 44 * c₁) / (21 * ε) := by positivity
    have t2 : 0 ≤ (c₁ + 1) / (1 - Cert3D.theta0) := by positivity
    dsimp [B]; linarith
  refine ⟨B ^ 2, by nlinarith [sq_nonneg (B - 1)], ?_⟩
  intro H _ _ q q' r r' hq hlarge hr hr' U E
  have hbB : B ≤ ‖q'‖ := by
    by_contra h
    have hlt : ‖q'‖ < B := lt_of_not_ge h
    nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith [norm_nonneg q'] : 0 < B + ‖q'‖)]
  have hb1 : 1 ≤ ‖q'‖ := hB1.trans hbB
  have hb0 : 0 ≤ ‖q'‖ := by linarith
  have hbC₁ : (c₁ + 1) / (1 - Cert3D.theta0) ≤ ‖q'‖ := by
    dsimp [B] at hbB; linarith [show 0 ≤ (8 * c₂ + c₂ ^ 2 + 44 * c₁) / (21 * ε) by positivity]
  have hbC₃ : (8 * c₂ + c₂ ^ 2 + 44 * c₁) / (21 * ε) ≤ ‖q'‖ := by
    dsimp [B] at hbB; linarith [show 0 ≤ (c₁ + 1) / (1 - Cert3D.theta0) by positivity]
  -- Lower bound on U
  have hUl : (1 - Cert3D.theta0) * ‖q'‖ ^ 2 - c₁ * ‖q'‖ ≤ U := by
    have hY : ‖s • (q - q')‖ ≤ s * (A + ‖q'‖) := by
      rw [norm_smul, Real.norm_of_nonneg hs0]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le q q').trans (add_le_add hq le_rfl)) hs0
    have hZ : ‖r - r'‖ ≤ 2 := (norm_sub_le r r').trans (by linarith)
    have hsum : ‖s • (q - q') + (r - r')‖ ≤ s * ‖q'‖ + (A + 2) := by
      calc ‖s • (q - q') + (r - r')‖ ≤ ‖s • (q - q')‖ + ‖r - r'‖ := norm_add_le _ _
        _ ≤ s * (A + ‖q'‖) + 2 := add_le_add hY hZ
        _ ≤ s * ‖q'‖ + (A + 2) := by nlinarith [mul_le_mul_of_nonneg_right hs1 hA0]
    have hsumSq : ‖s • (q - q') + (r - r')‖ ^ 2 ≤ (s * ‖q'‖ + (A + 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hsum 2
    have hsb : s * ‖q'‖ ≤ ‖q'‖ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs1 hb0
    have hnorm : ‖s • (q - q') + (r - r')‖ ^ 2 ≤
        Cert3D.theta0 * ‖q'‖ ^ 2 + 2 * ‖q'‖ * (A + 2) + (A + 2) ^ 2 := by
      have hsbSq : (s * ‖q'‖) ^ 2 = Cert3D.theta0 * ‖q'‖ ^ 2 := by rw [mul_pow, hs2]
      have hcross : s * ‖q'‖ * (A + 2) ≤ ‖q'‖ * (A + 2) := mul_le_mul_of_nonneg_right hsb (by linarith)
      nlinarith
    have habsorb : (A + 2) ^ 2 + 1 ≤ ((A + 2) ^ 2 + 1) * ‖q'‖ := by
      nlinarith [mul_nonneg (show 0 ≤ (A + 2) ^ 2 + 1 by positivity) (sub_nonneg.mpr hb1)]
    have hb2 : 0 ≤ ‖q'‖ ^ 2 - 1 := by nlinarith [sq_nonneg (‖q'‖ - 1)]
    dsimp only [U, c₁]
    rw [abs_of_nonneg hb2]
    nlinarith [abs_nonneg (‖q‖ ^ 2 - 1)]
  -- Bound on |U - E|
  have hdiff : |U - E| ≤ 2 * s * ‖q'‖ * (‖r‖ + ε) + c₂ := by
    let X : H := s • (q - q')
    let Z : H := r - r'
    have hX : ‖X‖ ≤ s * (A + ‖q'‖) := by
      rw [norm_smul, Real.norm_of_nonneg hs0]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le q q').trans (add_le_add hq le_rfl)) hs0
    have hZ : ‖Z‖ ≤ ‖r‖ + ε := (norm_sub_le r r').trans (add_le_add le_rfl hr')
    have hZ2 : ‖Z‖ ≤ 2 := by linarith only [hZ, hr, hε1]
    have hZsq : ‖Z‖ ^ 2 ≤ 4 := by nlinarith only [hZ2, norm_nonneg Z]
    have hXsq : ‖X‖ ^ 2 = Cert3D.theta0 * ‖q - q'‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hs0, mul_pow, hs2]
    have hb2 : 0 ≤ ‖q'‖ ^ 2 - 1 := by nlinarith only [hb1, sq_nonneg (‖q'‖ - 1)]
    have he0 : 0 ≤ |‖q‖ ^ 2 - 1| - (‖q‖ ^ 2 - 1) := sub_nonneg.mpr (le_abs_self _)
    have he2 : |‖q‖ ^ 2 - 1| - (‖q‖ ^ 2 - 1) ≤ 2 := by
      by_cases ha : 0 ≤ ‖q‖ ^ 2 - 1
      · rw [abs_of_nonneg ha]; norm_num
      · rw [abs_of_neg (lt_of_not_ge ha)]; nlinarith only [sq_nonneg ‖q‖]
    have hid : U - E = (|‖q‖ ^ 2 - 1| - (‖q‖ ^ 2 - 1)) - 2 * inner ℝ X Z - ‖Z‖ ^ 2 := by
      dsimp only [U, E, X, Z]
      rw [abs_of_nonneg hb2, norm_add_sq_real]; nlinarith only [hXsq]
    obtain ⟨hiL, hiU⟩ := abs_le.mp (abs_real_inner_le_norm X Z)
    have habs : |U - E| ≤ 8 + 2 * ‖X‖ * ‖Z‖ := by
      rw [hid, abs_le]; constructor <;> nlinarith only [he0, he2, hiL, hiU, hZsq, sq_nonneg ‖Z‖]
    have hpXZ : ‖X‖ * ‖Z‖ ≤ (s * (A + ‖q'‖)) * (‖r‖ + ε) :=
      mul_le_mul hX hZ (norm_nonneg Z) (by positivity)
    have hsmall : s * A * (‖r‖ + ε) ≤ 2 * A := by
      have hsA : s * A ≤ A := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs1 hA0
      calc s * A * (‖r‖ + ε) ≤ A * (‖r‖ + ε) := mul_le_mul_of_nonneg_right hsA (by positivity)
        _ ≤ A * 2 := mul_le_mul_of_nonneg_left (by linarith only [hr, hε1]) hA0
        _ = 2 * A := by ring
    dsimp only [c₂]; nlinarith only [habs, hpXZ, hsmall]
  -- Scalar algebra
  have hC₁ := (div_le_iff₀ hden).mp hbC₁
  have hU1 : 1 ≤ U := by nlinarith only [mul_le_mul_of_nonneg_left hC₁ hb0, hUl, hb1]
  refine ⟨hU1, ?_⟩
  let v : ℝ := 2 * s * ‖q'‖ * (‖r‖ + ε)
  have hdsq : (U - E) ^ 2 ≤ (v + c₂) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    rwa [sq_abs] at this
  have hsumSq : (‖r‖ + ε) ^ 2 ≤ ‖r‖ ^ 2 + 3 * ε := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) hε.le, mul_nonneg (sub_nonneg.mpr hε1) hε.le]
  have hvSq : v ^ 2 = 4 * Cert3D.theta0 * ‖q'‖ ^ 2 * (‖r‖ + ε) ^ 2 := by
    dsimp [v]; rw [mul_pow, mul_pow, mul_pow, hs2]; ring
  have hmainSq : v ^ 2 ≤ 4 * Cert3D.theta0 * ‖q'‖ ^ 2 * (‖r‖ ^ 2 + 3 * ε) := by
    rw [hvSq]
    exact mul_le_mul_of_nonneg_left hsumSq (mul_nonneg (by norm_num [Cert3D.theta0]) (sq_nonneg _))
  have hv4 : v ≤ 4 * ‖q'‖ := by
    have hsR : s * (‖r‖ + ε) ≤ 2 := by
      calc s * (‖r‖ + ε) ≤ 1 * (‖r‖ + ε) := mul_le_mul_of_nonneg_right hs1 (by linarith only [norm_nonneg r, hε])
        _ ≤ 2 := by linarith only [hr, hε1]
    dsimp [v]; nlinarith only [mul_le_mul_of_nonneg_left hsR (show 0 ≤ 2 * ‖q'‖ by positivity)]
  have hnumSq : (U - E) ^ 2 ≤
      4 * Cert3D.theta0 * ‖q'‖ ^ 2 * (‖r‖ ^ 2 + 3 * ε) + (8 * c₂ + c₂ ^ 2) * ‖q'‖ := by
    have hcross : 2 * v * c₂ ≤ 8 * c₂ * ‖q'‖ := by
      nlinarith only [mul_le_mul_of_nonneg_right hv4 (show 0 ≤ 2 * c₂ by positivity)]
    have hconst : c₂ ^ 2 ≤ c₂ ^ 2 * ‖q'‖ := by
      nlinarith only [mul_nonneg (sq_nonneg c₂) (sub_nonneg.mpr hb1)]
    nlinarith only [hdsq, hmainSq, hcross, hconst]
  let K : ℝ := Cert3D.theta0 / (1 - Cert3D.theta0) * ‖r‖ ^ 2 + 10 * ε
  have hK0 : 0 ≤ K := add_nonneg (mul_nonneg (by norm_num [Cert3D.theta0]) (sq_nonneg _)) (by linarith only [hε])
  have hK11 : K ≤ 11 := by
    have hκ1 : Cert3D.theta0 / (1 - Cert3D.theta0) ≤ 1 := by norm_num [Cert3D.theta0]
    have hρsq : ‖r‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg r) hr
    dsimp [K]
    nlinarith only [mul_le_mul_of_nonneg_right hκ1 (sq_nonneg ‖r‖), hρsq, hε1]
  have hKcost : 4 * c₁ * ‖q'‖ * K ≤ 44 * c₁ * ‖q'‖ := by
    nlinarith only [mul_le_mul_of_nonneg_left hK11 (show 0 ≤ 4 * c₁ * ‖q'‖ by positivity)]
  have hTh := (div_le_iff₀ (show 0 < 21 * ε by positivity)).mp hbC₃
  have hThb := mul_le_mul_of_nonneg_right hTh hb0
  have hgap : 21 * ε * ‖q'‖ ^ 2 ≤ (40 - 52 * Cert3D.theta0) * ε * ‖q'‖ ^ 2 := by
    have hcoef : 0 ≤ 40 - 52 * Cert3D.theta0 - 21 := by norm_num [Cert3D.theta0]
    nlinarith only [mul_nonneg hcoef (mul_nonneg hε.le (sq_nonneg ‖q'‖))]
  have hid : 4 * K * ((1 - Cert3D.theta0) * ‖q'‖ ^ 2 - c₁ * ‖q'‖) -
      (4 * Cert3D.theta0 * ‖q'‖ ^ 2 * (‖r‖ ^ 2 + 3 * ε) + (8 * c₂ + c₂ ^ 2) * ‖q'‖) =
      (40 - 52 * Cert3D.theta0) * ε * ‖q'‖ ^ 2 - ((8 * c₂ + c₂ ^ 2) * ‖q'‖ + 4 * c₁ * ‖q'‖ * K) := by
    dsimp [K]; norm_num [Cert3D.theta0]; ring
  have hquot : (U - E) ^ 2 / (4 * U) ≤ K := by
    rw [div_le_iff₀ (by linarith only [hU1])]
    have hUcomp : 4 * K * ((1 - Cert3D.theta0) * ‖q'‖ ^ 2 - c₁ * ‖q'‖) ≤ K * (4 * U) := by
      nlinarith only [mul_le_mul_of_nonneg_left hUl (show 0 ≤ 4 * K by positivity)]
    linarith only [hnumSq, hid, hgap, hKcost, hThb, hUcomp]
  have hm := le_max_left (0 : ℝ) (1 - ‖q'‖ ^ 2)
  dsimp [K] at hquot
  linarith only [hquot, hm]

private lemma beta0_nonpos_348 (K x : Mom 3) (h : 1 ≤ ‖x‖) (h' : 1 ≤ ‖x + K‖) :
    Cert3D.beta0 K x ≤ 0 := by
  have h1 : HubbardTexture.negE Cert3D.wSq 1 x = 0 := max_eq_left (by unfold Cert3D.wSq; nlinarith)
  have h2 : HubbardTexture.negE Cert3D.wSq 1 (x + K) = 0 := max_eq_left (by unfold Cert3D.wSq; nlinarith)
  have h3 : 0 ≤ pairU Cert3D.wSq 1 Cert3D.Phi0 x (x + K) :=
    le_trans (by positivity) (Cert3D.lemma_5_4 x (x + K))
  rw [Cert3D.beta0, pairBeta, h1, h2]
  have := div_nonneg (sq_nonneg (pairU Cert3D.wSq 1 Cert3D.Phi0 x (x + K) -
      pairE Cert3D.theta0 Cert3D.wSq 1 x (x + K)))
    (by linarith : (0 : ℝ) ≤ 4 * pairU Cert3D.wSq 1 Cert3D.Phi0 x (x + K))
  linarith

/-- Global `L¹` bound `∫ |Cert3D.beta0 K p| dm₃(p) ≤ C₀ min(‖K‖², 1)` for all `K ≠ 0`. -/
private lemma beta0_L1_bound :
    ∀ K : Mom 3, K ≠ 0 →
      ∫ p : Mom 3, |Cert3D.beta0 K p| ∂momMeasure 3 ≤ 10 * min (‖K‖ ^ 2) 1 := by
  intro K hK
  obtain ⟨h₀, hh₀, h55⟩ := Cert3D.prop_5_5
  obtain ⟨hbeta_int, hH⟩ := h55 K hK
  obtain ⟨hp_int, hp_val⟩ := Cert3D.integral_pPart K hK
  have hκ : 0 < ‖K‖ := norm_pos_iff.mpr hK
  -- Express `phi` via `pPart - beta0`
  have hbeta_eq : ∀ p : Mom 3, Cert3D.beta0 K p =
      Cert3D.pPart (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) -
        Cert3D.phi (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := Cert3D.beta0_eq K
  have hphi_eq : ∀ p : Mom 3, Cert3D.phi (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) =
      Cert3D.pPart (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) - Cert3D.beta0 K p := fun p => by
    linarith [hbeta_eq p]
  have hp_int_m : Integrable (fun p : Mom 3 => Cert3D.pPart (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)) (momMeasure 3) :=
    hp_int.smul_measure ENNReal.ofReal_ne_top
  have hphi_int_m : Integrable (fun p : Mom 3 => Cert3D.phi (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)) (momMeasure 3) := by
    have heq : (fun p : Mom 3 => Cert3D.phi (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)) =
        fun p => Cert3D.pPart (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) - Cert3D.beta0 K p := funext hphi_eq
    rw [heq]
    exact hp_int_m.sub hbeta_int
  -- `∫ beta0 ≥ 0` from `prop_5_5`
  have hbeta_nn : 0 ≤ ∫ p : Mom 3, Cert3D.beta0 K p ∂momMeasure 3 := by
    have h0 : 0 ≤ Cert3D.Hfun K := le_trans (by positivity) hH
    unfold Cert3D.Hfun Cert3D.J0 at h0
    by_contra hlt
    push Not at hlt
    have : (1 / 2 * ∫ p : Mom 3, Cert3D.beta0 K p ∂momMeasure 3) /
        (1 / 2 * (1 / (6 * Real.pi ^ 2)) * ‖K‖ ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith
  have hphi_le_p : ∫ p : Mom 3, Cert3D.phi (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) ∂momMeasure 3 ≤
      ∫ p : Mom 3, Cert3D.pPart (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) ∂momMeasure 3 := by
    have heq : (fun p : Mom 3 => Cert3D.phi (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)) =
        fun p => Cert3D.pPart (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) - Cert3D.beta0 K p := funext hphi_eq
    rw [heq, integral_sub hp_int_m hbeta_int]; linarith
  -- Bound `|pPart| ≤ pPart + 2 * theta0 * ‖K‖^2 * 1_{‖p‖ ≤ 1 ∧ ‖K‖ ≤ 2}`
  let g_in : Mom 3 → ℝ := fun p =>
    if ‖K‖ ≤ 2 ∧ ‖p‖ ≤ 1 then 2 * Cert3D.theta0 * ‖K‖ ^ 2 else 0
  have hg_in_int : Integrable g_in (momMeasure 3) := by
    by_cases h2 : ‖K‖ ≤ 2
    · have : g_in = fun p => (2 * Cert3D.theta0 * ‖K‖ ^ 2) * ballInd 1 p := by
        funext p; dsimp [g_in, ballInd]; split_ifs <;> simp_all
      rw [this]
      exact (integrable_ballInd 1).const_mul _
    · have : g_in = fun _ => 0 := by funext p; simp [g_in, h2]
      rw [this]; exact integrable_zero _ _ _
  have habs_le : ∀ p : Mom 3, |Cert3D.beta0 K p| ≤
      Cert3D.pPart (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) + g_in p +
        Cert3D.phi (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := by
    intro p
    rw [hbeta_eq p]
    have hphi0 := Cert3D.phi_nonneg K p
    have hp_abs : |Cert3D.pPart (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)| ≤
        Cert3D.pPart (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) + g_in p := by
      unfold Cert3D.pPart
      by_cases h : ‖p‖ ^ 2 < 1 ∧ ‖p + K‖ ^ 2 < 1
      · rw [if_pos h]
        have hp1 : ‖p‖ ≤ 1 := by nlinarith [norm_nonneg p]
        have hpK1 : ‖p + K‖ ≤ 1 := by nlinarith [norm_nonneg (p + K)]
        have hK2 : ‖K‖ ≤ 2 := by
          have : K = (p + K) - p := by abel
          rw [this]; exact (norm_sub_le _ _).trans (by linarith)
        have hgin : g_in p = 2 * Cert3D.theta0 * ‖K‖ ^ 2 := if_pos ⟨hK2, hp1⟩
        rw [hgin, abs_neg, abs_of_nonneg (by unfold Cert3D.theta0; positivity)]
        linarith
      · rw [if_neg h]
        have hnn : 0 ≤ max 0 (1 - ‖p‖ ^ 2) + max 0 (1 - ‖p + K‖ ^ 2) :=
          add_nonneg (le_max_left _ _) (le_max_left _ _)
        have hgnn : 0 ≤ g_in p := by dsimp [g_in]; split_ifs <;> [unfold Cert3D.theta0; rfl] <;> positivity
        rw [abs_of_nonneg hnn]; linarith
    have htri := abs_sub (Cert3D.pPart (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2))
      (Cert3D.phi (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2))
    rw [abs_of_nonneg hphi0] at htri
    linarith
  have hint_le : ∫ p : Mom 3, |Cert3D.beta0 K p| ∂momMeasure 3 ≤
      2 * (∫ p : Mom 3, Cert3D.pPart (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) ∂momMeasure 3) +
        ∫ p : Mom 3, g_in p ∂momMeasure 3 := by
    have hp_g : Integrable (fun p : Mom 3 =>
        Cert3D.pPart (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) + g_in p) (momMeasure 3) := hp_int_m.add hg_in_int
    have h1 := integral_mono hbeta_int.abs (hp_g.add hphi_int_m) habs_le
    simp only [Pi.add_apply] at h1
    have h2 : ∫ p : Mom 3,
        (Cert3D.pPart (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) + g_in p +
          Cert3D.phi (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)) ∂momMeasure 3 =
        (∫ p : Mom 3, Cert3D.pPart (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) ∂momMeasure 3) +
        (∫ p : Mom 3, g_in p ∂momMeasure 3) +
        (∫ p : Mom 3, Cert3D.phi (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) ∂momMeasure 3) := by
      rw [integral_add hp_g hphi_int_m, integral_add hp_int_m hg_in_int]
    linarith only [h1, h2, hphi_le_p]
  -- Bound `∫ pPart ∂momMeasure 3`
  have hp_m_val : ∫ p : Mom 3, Cert3D.pPart (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) ∂momMeasure 3 =
      ((2 * Real.pi) ^ 3)⁻¹ * (Real.pi / (2 * ‖K‖) * Cert3D.pInt ‖K‖) := by
    unfold momMeasure
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, hp_val]
  have hp_bound : ∫ p : Mom 3, Cert3D.pPart (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) ∂momMeasure 3 ≤
      1 * min (‖K‖ ^ 2) 1 := by
    rw [hp_m_val]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hfac : ((2 * Real.pi) ^ 3)⁻¹ * (Real.pi / 2) = 1 / (16 * Real.pi ^ 2) := by
      field_simp [Real.pi_pos.ne']; ring
    have hrew : ((2 * Real.pi) ^ 3)⁻¹ * (Real.pi / (2 * ‖K‖) * Cert3D.pInt ‖K‖) =
        1 / (16 * Real.pi ^ 2) * (Cert3D.pInt ‖K‖ / ‖K‖) := by
      rw [← hfac]; ring
    rw [hrew]
    by_cases h2 : ‖K‖ ≤ 2
    · unfold Cert3D.pInt
      rw [if_pos h2]
      have hdiv : ‖K‖ ^ 3 * (652 / 375 - 956 / 1500 * ‖K‖ + 52 / 6000 * ‖K‖ ^ 3) / ‖K‖ =
          ‖K‖ ^ 2 * (652 / 375 - 956 / 1500 * ‖K‖ + 52 / 6000 * ‖K‖ ^ 3) := by
        field_simp [hκ.ne']
      rw [hdiv]
      have hpoly : 652 / 375 - 956 / 1500 * ‖K‖ + 52 / 6000 * ‖K‖ ^ 3 ≤ 2 := by
        have h3 : ‖K‖ ^ 3 ≤ 4 * ‖K‖ := by nlinarith [sq_nonneg ‖K‖]
        linarith
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
      have hmin : ‖K‖ ^ 2 ≤ 4 * min (‖K‖ ^ 2) 1 := by
        rcases le_total (‖K‖ ^ 2) 1 with h | h
        · rw [min_eq_left h]; nlinarith
        · rw [min_eq_right h]; nlinarith
      have h1 : ‖K‖ ^ 2 * (652 / 375 - 956 / 1500 * ‖K‖ + 52 / 6000 * ‖K‖ ^ 3) ≤ 2 * ‖K‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hpoly (sq_nonneg _) |>.trans (le_of_eq (by ring))
      have h2' : 1 / (16 * Real.pi ^ 2) ≤ 1 / 144 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h3' : 1 / (16 * Real.pi ^ 2) * (‖K‖ ^ 2 * (652 / 375 - 956 / 1500 * ‖K‖ + 52 / 6000 * ‖K‖ ^ 3)) ≤
          1 / 144 * (2 * ‖K‖ ^ 2) := by
        have hpoly_nn : 0 ≤ ‖K‖ ^ 2 * (652 / 375 - 956 / 1500 * ‖K‖ + 52 / 6000 * ‖K‖ ^ 3) := by
          have : 0 ≤ 652 / 375 - 956 / 1500 * ‖K‖ + 52 / 6000 * ‖K‖ ^ 3 := by
            have : 0 ≤ ‖K‖ ^ 3 := by positivity
            nlinarith
          exact mul_nonneg (sq_nonneg _) this
        exact mul_le_mul h2' h1 hpoly_nn (by norm_num)
      have hmin_nn : 0 ≤ min (‖K‖ ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
      linarith only [h3', hmin, hmin_nn]
    · unfold Cert3D.pInt
      rw [if_neg h2]
      have hdiv : 32 * ‖K‖ / 15 / ‖K‖ = 32 / 15 := by field_simp [hκ.ne']
      rw [hdiv]
      have hmin : min (‖K‖ ^ 2) 1 = 1 := min_eq_right (by nlinarith [not_le.mp h2])
      rw [hmin]
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
      have h2' : 1 / (16 * Real.pi ^ 2) ≤ 1 / 144 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      nlinarith
  -- Bound `∫ g_in ∂momMeasure 3`
  have hg_bound : ∫ p : Mom 3, g_in p ∂momMeasure 3 ≤ 4 * min (‖K‖ ^ 2) 1 := by
    by_cases h2 : ‖K‖ ≤ 2
    · have : g_in = fun p => (2 * Cert3D.theta0 * ‖K‖ ^ 2) * ballInd 1 p := by
        funext p; dsimp [g_in, ballInd]; split_ifs <;> simp_all
      rw [this, integral_const_mul]
      have hbv : ∫ p : Mom 3, ballInd 1 p ∂momMeasure 3 ≤ 1 := by
        have hle1 : ∫ p : Mom 3, ballInd 1 p ∂momMeasure 3 =
            (1 / (2 * Real.pi ^ 2)) * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (if r ≤ 1 then (1 : ℝ) else 0) := by
          have hb : (ballInd 1 : Mom 3 → ℝ) = fun p => (fun r => if r ≤ 1 then (1 : ℝ) else 0) ‖p‖ := rfl
          rw [hb, radial_integral_3D]
        rw [hle1]
        have hint1 : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (if r ≤ 1 then (1 : ℝ) else 0) = 1 / 3 := by
          have hsets : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := by
            ext r; constructor
            · rintro (hr | hr); exact hr.1; exact lt_trans zero_lt_one hr
            · intro hr; by_cases h : r ≤ 1; exact Or.inl ⟨hr, h⟩; exact Or.inr (lt_of_not_ge h)
          have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
            Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
          have hi1 : IntegrableOn (fun r : ℝ => r ^ 2 * (if r ≤ 1 then (1 : ℝ) else 0)) (Set.Ioc 0 1) := by
            refine (((continuous_id.pow 2).integrableOn_Icc).mono_set
              (fun r hr => ⟨le_of_lt hr.1, hr.2⟩)).congr ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr; simp [hr.2]
          have hi2 : IntegrableOn (fun r : ℝ => r ^ 2 * (if r ≤ 1 then (1 : ℝ) else 0)) (Set.Ioi 1) := by
            refine (integrableOn_zero (μ := volume) (s := Set.Ioi (1 : ℝ))).congr ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr; simp [not_le.mpr hr]
          rw [← hsets, setIntegral_union hdisj measurableSet_Ioi hi1 hi2]
          have htail0 : ∫ r in Set.Ioi (1 : ℝ), r ^ 2 * (if r ≤ 1 then (1 : ℝ) else 0) = 0 := by
            calc ∫ r in Set.Ioi (1 : ℝ), r ^ 2 * (if r ≤ 1 then (1 : ℝ) else 0)
                = ∫ _ in Set.Ioi (1 : ℝ), (0 : ℝ) :=
                    setIntegral_congr_fun measurableSet_Ioi fun r hr => by
                      have hnr : ¬r ≤ 1 := not_le.mpr hr
                      simp [hnr]
              _ = 0 := integral_zero _ _
          have hhead : ∫ r in Set.Ioc (0 : ℝ) 1, r ^ 2 * (if r ≤ 1 then (1 : ℝ) else 0) = 1 / 3 := by
            calc ∫ r in Set.Ioc (0 : ℝ) 1, r ^ 2 * (if r ≤ 1 then (1 : ℝ) else 0)
                = ∫ r in Set.Ioc (0 : ℝ) 1, r ^ 2 :=
                    setIntegral_congr_fun measurableSet_Ioc fun r hr => by simp [hr.2]
              _ = ∫ r in (0 : ℝ)..1, r ^ 2 := (intervalIntegral.integral_of_le (by norm_num)).symm
              _ = 1 / 3 := by norm_num [integral_pow]
          rw [htail0, hhead, add_zero]
        rw [hint1]
        have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        have h1 : 1 / (2 * Real.pi ^ 2) ≤ 1 / 18 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        nlinarith
      have hmin : ‖K‖ ^ 2 ≤ 4 * min (‖K‖ ^ 2) 1 := by
        rcases le_total (‖K‖ ^ 2) 1 with h | h
        · rw [min_eq_left h]; nlinarith
        · rw [min_eq_right h]; nlinarith
      have hθ : 2 * Cert3D.theta0 ≤ 1 := by norm_num [Cert3D.theta0]
      nlinarith [mul_le_mul_of_nonneg_left hbv (show 0 ≤ 2 * Cert3D.theta0 * ‖K‖ ^ 2 by unfold Cert3D.theta0; positivity),
        sq_nonneg ‖K‖]
    · have : g_in = fun _ => 0 := by funext p; simp [g_in, h2]
      rw [this, integral_zero]
      exact mul_nonneg (by norm_num) (le_min (sq_nonneg _) zero_le_one)
  have hmin0 : 0 ≤ min (‖K‖ ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
  linarith

/-- Elementary algebraic Hölder/Lipschitz bound for `Cert3D.Phi0` on the same side of the unit sphere. -/
private lemma norm_Phi0_sub_same_side (x y : Mom 3)
    (hsame : (‖x‖ ^ 2 < 1 ↔ ‖y‖ ^ 2 < 1)) (hy : ‖y‖ ^ 2 ≠ 1) :
    ‖Cert3D.Phi0 x - Cert3D.Phi0 y‖ ≤
      2 * ‖x - y‖ + 2 * |‖x‖ ^ 2 - ‖y‖ ^ 2| +
        2 * |‖x‖ ^ 2 - ‖y‖ ^ 2| / Real.sqrt |‖y‖ ^ 2 - 1| := by
  set A := ‖x‖ ^ 2
  set B := ‖y‖ ^ 2
  have hb_pos : 0 < Real.sqrt |B - 1| := Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hy))
  by_cases hlt : B < 1
  · have hltA : A < 1 := hsame.mpr hlt
    have hx_eq : Cert3D.Phi0 x = (-Cert3D.yIn A) • x := by rw [Cert3D.Phi0_eq, if_pos hltA]
    have hy_eq : Cert3D.Phi0 y = (-Cert3D.yIn B) • y := by rw [Cert3D.Phi0_eq, if_pos hlt]
    rw [hx_eq, hy_eq]
    have hsplit : (-Cert3D.yIn A) • x - (-Cert3D.yIn B) • y =
        (Cert3D.yIn B - Cert3D.yIn A) • x + (-Cert3D.yIn B) • (x - y) := by module
    rw [hsplit]
    have h1 : ‖(-Cert3D.yIn B) • (x - y)‖ ≤ 2 * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      have hyIn_le : |Cert3D.yIn B| ≤ 2 := by
        unfold Cert3D.yIn
        rw [abs_of_nonneg (by positivity)]
        have hs1 : Real.sqrt (1 - B) ≤ 1 := by
          simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖] : 1 - B ≤ 1)
        nlinarith
      exact mul_le_mul_of_nonneg_right hyIn_le (norm_nonneg _)
    have h2 : ‖(Cert3D.yIn B - Cert3D.yIn A) • x‖ ≤ 2 * |A - B| / Real.sqrt |B - 1| := by
      rw [norm_smul, Real.norm_eq_abs]
      have hx1 : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
      have hden_pos : 0 < Real.sqrt (1 - B) + Real.sqrt (1 - A) :=
        add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_nonneg _)
      have hdiff : Cert3D.yIn B - Cert3D.yIn A =
          0.195 * (A - B) / (Real.sqrt (1 - B) + Real.sqrt (1 - A)) := by
        unfold Cert3D.yIn
        rw [eq_div_iff hden_pos.ne']
        have hsqB : Real.sqrt (1 - B) ^ 2 = 1 - B := Real.sq_sqrt (by linarith)
        have hsqA : Real.sqrt (1 - A) ^ 2 = 1 - A := Real.sq_sqrt (by linarith)
        nlinarith
      rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.195), abs_of_pos hden_pos]
      have hBabs : |B - 1| = 1 - B := by rw [abs_of_neg (by linarith)]; ring
      rw [hBabs]
      calc 0.195 * |A - B| / (Real.sqrt (1 - B) + Real.sqrt (1 - A)) * ‖x‖
          ≤ 0.195 * |A - B| / (Real.sqrt (1 - B) + Real.sqrt (1 - A)) * 1 :=
            mul_le_mul_of_nonneg_left hx1 (by positivity)
        _ ≤ 0.195 * |A - B| / Real.sqrt (1 - B) := by
            rw [mul_one]
            exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by linarith))
              (le_add_of_nonneg_right (Real.sqrt_nonneg _))
        _ ≤ 2 * |A - B| / Real.sqrt (1 - B) :=
            div_le_div_of_nonneg_right (by nlinarith [abs_nonneg (A - B)]) (Real.sqrt_nonneg _)
    have htri := norm_add_le ((Cert3D.yIn B - Cert3D.yIn A) • x) ((-Cert3D.yIn B) • (x - y))
    linarith [abs_nonneg (A - B)]
  · have hgeB : 1 < B := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hy)
    have hgeA : 1 ≤ A := le_of_not_gt (mt hsame.mp hlt)
    have hx_eq : Cert3D.Phi0 x = (Cert3D.yOut A) • x := by rw [Cert3D.Phi0_eq, if_neg (not_lt.mpr hgeA)]
    have hy_eq : Cert3D.Phi0 y = (Cert3D.yOut B) • y := by rw [Cert3D.Phi0_eq, if_neg hlt]
    rw [hx_eq, hy_eq]
    have hsplit : Cert3D.yOut A • x - Cert3D.yOut B • y =
        (Cert3D.yOut A - Cert3D.yOut B) • x + Cert3D.yOut B • (x - y) := by module
    rw [hsplit]
    let g : ℝ → ℝ := fun t => 1 + 1 / (2 * t) - 0.5355 / t ^ 2
    let h : ℝ → ℝ := fun t => Real.sqrt (1 - 1 / t)
    have hg_bounds : ∀ t : ℝ, 1 ≤ t → 0 ≤ g t ∧ g t ≤ 2 := fun t ht => by
      have ht0 : 0 < t := by linarith
      have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht
      have h1 : 1 / (2 * t) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h2 : 0.5355 / t ^ 2 ≤ 0.5355 := div_le_self (by norm_num) ht2
      dsimp [g]; constructor <;> linarith [show 0 ≤ 1 / (2 * t) by positivity, show 0 ≤ 0.5355 / t ^ 2 by positivity]
    have hh_bounds : ∀ t : ℝ, 1 ≤ t → 0 ≤ h t ∧ h t ≤ 1 := fun t ht => by
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      dsimp only [h]
      calc Real.sqrt (1 - 1 / t) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith [show 0 ≤ 1 / t by positivity])
        _ = 1 := Real.sqrt_one
    have hyOut_eq : ∀ t : ℝ, 1 ≤ t → Cert3D.yOut t = Real.sqrt Cert3D.theta0 * h t * g t := fun t _ => by
      unfold Cert3D.yOut; dsimp [h, g]; rw [Real.sqrt_mul (by norm_num [Cert3D.theta0])]
    have hs1 : Real.sqrt Cert3D.theta0 ≤ 1 :=
      Real.sqrt_le_one.mpr (by norm_num [Cert3D.theta0])
    have h1 : ‖Cert3D.yOut B • (x - y)‖ ≤ 2 * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, hyOut_eq B hgeB.le]
      have hnn : 0 ≤ Real.sqrt Cert3D.theta0 * h B * g B :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hh_bounds B hgeB.le).1) (hg_bounds B hgeB.le).1
      rw [abs_of_nonneg hnn]
      have hle2 : Real.sqrt Cert3D.theta0 * h B * g B ≤ 2 := by
        have h1' : Real.sqrt Cert3D.theta0 * h B ≤ 1 :=
          (mul_le_mul hs1 (hh_bounds B hgeB.le).2 (hh_bounds B hgeB.le).1 zero_le_one).trans_eq (mul_one _)
        exact (mul_le_mul h1' (hg_bounds B hgeB.le).2 (hg_bounds B hgeB.le).1 zero_le_one).trans_eq (one_mul 2)
      exact mul_le_mul_of_nonneg_right hle2 (norm_nonneg _)
    have hA0 : 0 < A := by linarith
    have hB0 : 0 < B := by linarith
    have hg_diff : |g A - g B| ≤ 2 * |A - B| / (A * B) := by
      have hid : g A - g B = (B - A) * (1 / (2 * A * B) - 0.5355 * (A + B) / (A ^ 2 * B ^ 2)) := by
        dsimp [g]; field_simp [hA0.ne', hB0.ne']; ring
      rw [hid, abs_mul, abs_sub_comm B A]
      have hfac : |1 / (2 * A * B) - 0.5355 * (A + B) / (A ^ 2 * B ^ 2)| ≤ 2 / (A * B) := by
        have h1' : 0 ≤ 1 / (2 * A * B) := by positivity
        have h2' : 0 ≤ 0.5355 * (A + B) / (A ^ 2 * B ^ 2) := by positivity
        have h3' : 1 / (2 * A * B) ≤ 2 / (A * B) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_pos hA0 hB0]
        have h4' : 0.5355 * (A + B) / (A ^ 2 * B ^ 2) ≤ 2 / (A * B) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : A + B ≤ 2 * (A * B) := by nlinarith
          nlinarith [mul_pos hA0 hB0]
        rw [abs_le]; constructor <;> linarith only [h1', h2', h3', h4']
      calc |A - B| * |1 / (2 * A * B) - 0.5355 * (A + B) / (A ^ 2 * B ^ 2)|
          ≤ |A - B| * (2 / (A * B)) := mul_le_mul_of_nonneg_left hfac (abs_nonneg _)
        _ = 2 * |A - B| / (A * B) := by ring
    have hh_diff : |h A - h B| ≤ |A - B| / (A * Real.sqrt B * Real.sqrt (B - 1)) := by
      have hden_pos : 0 < h A + h B :=
        add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
          (Real.sqrt_pos.mpr (by rw [sub_pos, div_lt_one hB0]; exact hgeB))
      have hsqA : h A ^ 2 = 1 - 1 / A := Real.sq_sqrt (by rw [sub_nonneg, div_le_one hA0]; exact hgeA)
      have hsqB : h B ^ 2 = 1 - 1 / B := Real.sq_sqrt (by rw [sub_nonneg, div_le_one hB0]; exact hgeB.le)
      have hid : h A - h B = (A - B) / (A * B * (h A + h B)) := by
        rw [eq_div_iff (by positivity)]
        have h1' : (h A - h B) * (h A + h B) = 1 / B - 1 / A := by nlinarith
        have h2' : A * B * (1 / B - 1 / A) = A - B := by field_simp [hA0.ne', hB0.ne']
        calc (h A - h B) * (A * B * (h A + h B)) = A * B * ((h A - h B) * (h A + h B)) := by ring
          _ = A * B * (1 / B - 1 / A) := by rw [h1']
          _ = A - B := h2'
      rw [hid, abs_div, abs_of_pos (by positivity : 0 < A * B * (h A + h B))]
      have hBsq : Real.sqrt (B - 1) / Real.sqrt B ≤ h A + h B := by
        have : h B = Real.sqrt (B - 1) / Real.sqrt B := by
          dsimp [h]
          rw [show 1 - 1 / B = (B - 1) / B by field_simp [hB0.ne'], Real.sqrt_div (by linarith)]
        linarith [Real.sqrt_nonneg (1 - 1 / A)]
      have hmul_den : A * Real.sqrt B * Real.sqrt (B - 1) ≤ A * B * (h A + h B) := by
        have := mul_le_mul_of_nonneg_left hBsq (show 0 ≤ A * B by positivity)
        have hsimp : A * B * (Real.sqrt (B - 1) / Real.sqrt B) = A * Real.sqrt B * Real.sqrt (B - 1) := by
          have hsb : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB0.le
          have hsbne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB0).ne'
          field_simp [hsbne]; nlinarith
        linarith
      exact div_le_div_of_nonneg_left (abs_nonneg _)
        (mul_pos (mul_pos hA0 (Real.sqrt_pos.mpr hB0)) (Real.sqrt_pos.mpr (by linarith))) hmul_den
    have h2 : ‖(Cert3D.yOut A - Cert3D.yOut B) • x‖ ≤
        2 * |A - B| + 2 * |A - B| / Real.sqrt |B - 1| := by
      rw [norm_smul, Real.norm_eq_abs, hyOut_eq A hgeA, hyOut_eq B hgeB.le]
      have hfac : Real.sqrt Cert3D.theta0 * h A * g A - Real.sqrt Cert3D.theta0 * h B * g B =
          Real.sqrt Cert3D.theta0 * ((h A - h B) * g A + h B * (g A - g B)) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have htri := abs_add_le ((h A - h B) * g A) (h B * (g A - g B))
      rw [abs_mul, abs_mul, abs_of_nonneg (hg_bounds A hgeA).1, abs_of_nonneg (hh_bounds B hgeB.le).1] at htri
      have hterm1 : |h A - h B| * g A * ‖x‖ ≤ 2 * |A - B| / Real.sqrt |B - 1| := by
        have hBabs : |B - 1| = B - 1 := abs_of_pos (by linarith)
        rw [hBabs]
        have hxA : ‖x‖ ≤ A := by nlinarith [norm_nonneg x]
        have hsb1 : 1 ≤ Real.sqrt B := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hgeB.le
        calc |h A - h B| * g A * ‖x‖
            ≤ (|A - B| / (A * Real.sqrt B * Real.sqrt (B - 1))) * 2 * A := by
                have p1 := mul_le_mul hh_diff (hg_bounds A hgeA).2 (hg_bounds A hgeA).1 (by positivity)
                exact mul_le_mul p1 hxA (norm_nonneg x) (by positivity)
          _ = 2 * |A - B| / (Real.sqrt B * Real.sqrt (B - 1)) := by
                field_simp [hA0.ne', (Real.sqrt_pos.mpr hB0).ne', (Real.sqrt_pos.mpr (by linarith : 0 < B - 1)).ne']
          _ ≤ 2 * |A - B| / Real.sqrt (B - 1) := by
                refine div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by linarith)) ?_
                nlinarith [Real.sqrt_nonneg (B - 1)]
      have hterm2 : h B * |g A - g B| * ‖x‖ ≤ 2 * |A - B| := by
        have hxA : ‖x‖ ≤ A := by nlinarith [norm_nonneg x]
        calc h B * |g A - g B| * ‖x‖
            ≤ 1 * (2 * |A - B| / (A * B)) * A := by
                have p1 := mul_le_mul (hh_bounds B hgeB.le).2 hg_diff (abs_nonneg _) zero_le_one
                exact mul_le_mul p1 hxA (norm_nonneg x) (by positivity)
          _ = 2 * |A - B| / B := by field_simp [hA0.ne', hB0.ne']
          _ ≤ 2 * |A - B| := div_le_self (by positivity) hgeB.le
      calc Real.sqrt Cert3D.theta0 * |(h A - h B) * g A + h B * (g A - g B)| * ‖x‖
          ≤ 1 * (|h A - h B| * g A + h B * |g A - g B|) * ‖x‖ := by
              have p1 := mul_le_mul hs1 htri (abs_nonneg _) zero_le_one
              exact mul_le_mul_of_nonneg_right p1 (norm_nonneg x)
        _ = |h A - h B| * g A * ‖x‖ + h B * |g A - g B| * ‖x‖ := by ring
        _ ≤ 2 * |A - B| / Real.sqrt |B - 1| + 2 * |A - B| := add_le_add hterm1 hterm2
        _ = 2 * |A - B| + 2 * |A - B| / Real.sqrt |B - 1| := add_comm _ _
    exact (norm_add_le _ _).trans (by linarith)

/-- Outside-ball decay Lipschitz bound for `rho348`: for `‖x‖, ‖y‖ ≥ r ≥ 2`,
`‖rho348 x - rho348 y‖ ≤ 40 / r^4 * ‖x - y‖`. -/
private lemma norm_rho348_sub_outside (x y : Mom 3) {r : ℝ} (hr : 2 ≤ r)
    (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) :
    ‖rho348 x - rho348 y‖ ≤ 40 / r ^ 4 * ‖x - y‖ := by
  set A := ‖x‖ ^ 2
  set B := ‖y‖ ^ 2
  have hr0 : 0 < r := by linarith
  have hA1 : 1 ≤ A := by nlinarith [sq_nonneg (‖x‖ - 1)]
  have hB1 : 1 ≤ B := by nlinarith [sq_nonneg (‖y‖ - 1)]
  have hA4 : r ^ 2 ≤ A := pow_le_pow_left₀ hr0.le hx 2
  have hB4 : r ^ 2 ≤ B := pow_le_pow_left₀ hr0.le hy 2
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  -- Write `rho348 z = f(‖z‖^2) • z` where `f(t) = yOut t - √θ`
  let f : ℝ → ℝ := fun t => Cert3D.yOut t - Real.sqrt Cert3D.theta0
  have hfx : rho348 x = f A • x := by
    rw [rho348, Cert3D.Phi0_eq, if_neg (not_lt.mpr hA1), ← sub_smul]
  have hfy : rho348 y = f B • y := by
    rw [rho348, Cert3D.Phi0_eq, if_neg (not_lt.mpr hB1), ← sub_smul]
  have hf_bound : ∀ z : Mom 3, 1 ≤ ‖z‖ → |f (‖z‖ ^ 2)| ≤ 1 / ‖z‖ ^ 4 := by
    intro z hz
    have hzn : 0 < ‖z‖ := by linarith
    have h1 : ‖rho348 z‖ = |f (‖z‖ ^ 2)| * ‖z‖ := by
      have hz1 : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ hz
      rw [rho348, Cert3D.Phi0_eq, if_neg (not_lt.mpr hz1), ← sub_smul, norm_smul, Real.norm_eq_abs]
    have h2 := norm_rho348_outside z hz
    have hs1 : Real.sqrt Cert3D.theta0 ≤ 1 := Real.sqrt_le_one.mpr (by norm_num [Cert3D.theta0])
    rw [h1] at h2
    rw [le_div_iff₀ (pow_pos hzn 4)]
    have h3 : |f (‖z‖ ^ 2)| * ‖z‖ * ‖z‖ ^ 3 ≤ Real.sqrt Cert3D.theta0 := by
      have := mul_le_mul_of_nonneg_right h2 (pow_nonneg hzn.le 3)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 3 hzn.ne')] at this
    have : |f (‖z‖ ^ 2)| * ‖z‖ ^ 4 = |f (‖z‖ ^ 2)| * ‖z‖ * ‖z‖ ^ 3 := by ring
    linarith
  -- Wait: bound `|f A - f B|`: write `f(t) = √θ * (√(1 - 1/t) * g(t) - 1)`
  -- Use `|f A - f B| = |yOut A - yOut B|`, and refine using `√(1-v) * g(v) - 1 = v^2 * ...`?
  -- Even simpler: compute `|(√(1 - u) g(u) - 1) - (√(1 - v) g(v) - 1)|` via MVT on `u, v ∈ [0, 1/r^2]`!
  let F : ℝ → ℝ := fun v => Real.sqrt (1 - v) * (1 + v / 2 - 0.5355 * v ^ 2)
  have hF_deriv : ∀ v ∈ Set.Icc (0 : ℝ) (1 / 4),
      HasDerivAt F (-(1 / (2 * Real.sqrt (1 - v))) * (1 + v / 2 - 0.5355 * v ^ 2) +
        Real.sqrt (1 - v) * (1 / 2 - 1.071 * v)) v := by
    intro v hv
    have hv1 : 0 < 1 - v := by linarith [hv.2]
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) v := by
      simpa using (hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id v)
    have h2 : HasDerivAt (fun t => Real.sqrt (1 - t)) ((-1) / (2 * Real.sqrt (1 - v))) v :=
      h1.sqrt hv1.ne'
    have h3 : HasDerivAt (fun t => 1 + t / 2 - 0.5355 * t ^ 2) (1 / 2 - 1.071 * v) v := by
      have ha : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) v := by
        simpa using (hasDerivAt_id v).div_const (2 : ℝ)
      have hb : HasDerivAt (fun t : ℝ => 0.5355 * t ^ 2) (0.5355 * (2 * v)) v := by
        simpa using ((hasDerivAt_id v).pow 2).const_mul (0.5355 : ℝ)
      convert ((hasDerivAt_const v (1 : ℝ)).add ha).sub hb using 1; ring
    convert h2.mul h3 using 1; ring
  have hF_deriv_le : ∀ v ∈ Set.Icc (0 : ℝ) (1 / r ^ 2),
      |-(1 / (2 * Real.sqrt (1 - v))) * (1 + v / 2 - 0.5355 * v ^ 2) +
        Real.sqrt (1 - v) * (1 / 2 - 1.071 * v)| ≤ 4 / r ^ 2 := by
    intro v hv
    have hr2 : (4 : ℝ) ≤ r ^ 2 := by nlinarith
    have hv14 : v ≤ 1 / 4 := hv.2.trans (one_div_le_one_div_of_le (by norm_num) hr2)
    have hs_ge : 1 / 2 ≤ Real.sqrt (1 - v) := by
      calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
            rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt (1 - v) := Real.sqrt_le_sqrt (by linarith)
    have hs_pos : 0 < Real.sqrt (1 - v) := by linarith
    have hsq : Real.sqrt (1 - v) ^ 2 = 1 - v := Real.sq_sqrt (by linarith)
    have hcomb : -(1 / (2 * Real.sqrt (1 - v))) * (1 + v / 2 - 0.5355 * v ^ 2) +
        Real.sqrt (1 - v) * (1 / 2 - 1.071 * v) =
        (-(1 + v / 2 - 0.5355 * v ^ 2) + (1 - v) * (1 - 2.142 * v)) / (2 * Real.sqrt (1 - v)) := by
      field_simp [hs_pos.ne']; rw [hsq]; ring
    rw [hcomb, abs_div, abs_of_pos (show 0 < 2 * Real.sqrt (1 - v) by linarith)]
    have hnum : -(1 + v / 2 - 0.5355 * v ^ 2) + (1 - v) * (1 - 2.142 * v) =
        v * (-3.642 + 2.6775 * v) := by ring
    rw [hnum, abs_mul, abs_of_nonneg hv.1]
    have hfac : |-3.642 + 2.6775 * v| ≤ 4 := by
      rw [abs_le]; constructor <;> nlinarith [hv.1, hv14]
    calc v * |-3.642 + 2.6775 * v| / (2 * Real.sqrt (1 - v))
        ≤ v * 4 / (2 * (1 / 2)) := by
          have h1 := mul_le_mul_of_nonneg_left hfac hv.1
          exact (div_le_div_of_nonneg_right h1 (by linarith)).trans
            (div_le_div_of_nonneg_left (by linarith [hv.1]) (by norm_num) (by linarith))
      _ = 4 * v := by ring
      _ ≤ 4 * (1 / r ^ 2) := mul_le_mul_of_nonneg_left hv.2 (by norm_num)
      _ = 4 / r ^ 2 := by ring
  have hF_lip : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) (1 / r ^ 2) → v ∈ Set.Icc (0 : ℝ) (1 / r ^ 2) →
      |F u - F v| ≤ 4 / r ^ 2 * |u - v| := by
    intro u v hu hv
    have hr2 : (4 : ℝ) ≤ r ^ 2 := by nlinarith
    have hsub : Set.Icc (0 : ℝ) (1 / r ^ 2) ⊆ Set.Icc (0 : ℝ) (1 / 4) :=
      Set.Icc_subset_Icc_right (one_div_le_one_div_of_le (by norm_num) hr2)
    have h := (convex_Icc (0 : ℝ) (1 / r ^ 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := F)
      (f' := fun w => -(1 / (2 * Real.sqrt (1 - w))) * (1 + w / 2 - 0.5355 * w ^ 2) +
        Real.sqrt (1 - w) * (1 / 2 - 1.071 * w))
      (fun w hw => (hF_deriv w (hsub hw)).hasDerivWithinAt)
      (fun w hw => by simpa [Real.norm_eq_abs] using hF_deriv_le w hw) hv hu
    simpa [Real.norm_eq_abs] using h
  have hf_eq : ∀ t : ℝ, 1 ≤ t → f t = Real.sqrt Cert3D.theta0 * (F (1 / t) - 1) := fun t ht => by
    have ht0 : 0 < t := by linarith
    dsimp [f, F, Cert3D.yOut]
    rw [Real.sqrt_mul (by norm_num [Cert3D.theta0])]
    have h1 : 1 / (2 * t) = (1 / t) / 2 := by ring
    have h2 : 0.5355 / t ^ 2 = 0.5355 * (1 / t) ^ 2 := by ring
    rw [h1, h2]; ring
  have hAux : ∀ p q : Mom 3, r ≤ ‖p‖ → ‖p‖ ≤ ‖q‖ →
      ‖rho348 p - rho348 q‖ ≤ 40 / r ^ 4 * ‖p - q‖ := by
    intro p q hp hpq
    have hq : r ≤ ‖q‖ := hp.trans hpq
    have hp0 : 0 < ‖p‖ := by linarith
    have hq0 : 0 < ‖q‖ := by linarith
    have hp1 : 1 ≤ ‖p‖ ^ 2 := by nlinarith [sq_nonneg (‖p‖ - 1)]
    have hq1 : 1 ≤ ‖q‖ ^ 2 := by nlinarith [sq_nonneg (‖q‖ - 1)]
    have hp2 : r ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ hr0.le hp 2
    have hq2 : r ^ 2 ≤ ‖q‖ ^ 2 := pow_le_pow_left₀ hr0.le hq 2
    have hfp : rho348 p = f (‖p‖ ^ 2) • p := by
      rw [rho348, Cert3D.Phi0_eq, if_neg (not_lt.mpr hp1), ← sub_smul]
    have hfq : rho348 q = f (‖q‖ ^ 2) • q := by
      rw [rho348, Cert3D.Phi0_eq, if_neg (not_lt.mpr hq1), ← sub_smul]
    rw [hfp, hfq]
    have hsplit : f (‖p‖ ^ 2) • p - f (‖q‖ ^ 2) • q =
        (f (‖p‖ ^ 2) - f (‖q‖ ^ 2)) • p + f (‖q‖ ^ 2) • (p - q) := by module
    rw [hsplit]
    have hterm2 : ‖f (‖q‖ ^ 2) • (p - q)‖ ≤ 1 / r ^ 4 * ‖p - q‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := (hf_bound q (by linarith)).trans
        (div_le_div_of_nonneg_left zero_le_one (pow_pos hr0 4) (pow_le_pow_left₀ hr0.le hq 4))
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hterm1 : ‖(f (‖p‖ ^ 2) - f (‖q‖ ^ 2)) • p‖ ≤ 8 / r ^ 4 * ‖p - q‖ := by
      rw [norm_smul, Real.norm_eq_abs, hf_eq _ hp1, hf_eq _ hq1]
      have hsub_eq : Real.sqrt Cert3D.theta0 * (F (1 / ‖p‖ ^ 2) - 1) -
          Real.sqrt Cert3D.theta0 * (F (1 / ‖q‖ ^ 2) - 1) =
          Real.sqrt Cert3D.theta0 * (F (1 / ‖p‖ ^ 2) - F (1 / ‖q‖ ^ 2)) := by ring
      rw [hsub_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hs1 : Real.sqrt Cert3D.theta0 ≤ 1 := Real.sqrt_le_one.mpr (by norm_num [Cert3D.theta0])
      have hu : 1 / ‖p‖ ^ 2 ∈ Set.Icc (0 : ℝ) (1 / r ^ 2) :=
        ⟨by positivity, one_div_le_one_div_of_le (pow_pos hr0 2) hp2⟩
      have hv : 1 / ‖q‖ ^ 2 ∈ Set.Icc (0 : ℝ) (1 / r ^ 2) :=
        ⟨by positivity, one_div_le_one_div_of_le (pow_pos hr0 2) hq2⟩
      have hF := hF_lip _ _ hu hv
      have hdiff_inv : |1 / ‖p‖ ^ 2 - 1 / ‖q‖ ^ 2| ≤ 2 * ‖q‖ * ‖p - q‖ / (‖p‖ ^ 2 * ‖q‖ ^ 2) := by
        have hid : 1 / ‖p‖ ^ 2 - 1 / ‖q‖ ^ 2 = (‖q‖ ^ 2 - ‖p‖ ^ 2) / (‖p‖ ^ 2 * ‖q‖ ^ 2) := by
          field_simp [(pow_pos hp0 2).ne', (pow_pos hq0 2).ne']
        rw [hid, abs_div, abs_of_pos (by positivity : 0 < ‖p‖ ^ 2 * ‖q‖ ^ 2)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hsqd : ‖q‖ ^ 2 - ‖p‖ ^ 2 = (‖q‖ - ‖p‖) * (‖q‖ + ‖p‖) := by ring
        rw [hsqd, abs_mul, abs_of_pos (show 0 < ‖q‖ + ‖p‖ by linarith)]
        have h1 : |‖q‖ - ‖p‖| ≤ ‖p - q‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le p q
        have h2 : ‖q‖ + ‖p‖ ≤ 2 * ‖q‖ := by linarith
        calc |‖q‖ - ‖p‖| * (‖q‖ + ‖p‖) ≤ ‖p - q‖ * (2 * ‖q‖) :=
              mul_le_mul h1 h2 (by linarith) (norm_nonneg _)
          _ = 2 * ‖q‖ * ‖p - q‖ := by ring
      calc Real.sqrt Cert3D.theta0 * |F (1 / ‖p‖ ^ 2) - F (1 / ‖q‖ ^ 2)| * ‖p‖
          ≤ 1 * (4 / r ^ 2 * (2 * ‖q‖ * ‖p - q‖ / (‖p‖ ^ 2 * ‖q‖ ^ 2))) * ‖p‖ := by
            have h1 := hF.trans (mul_le_mul_of_nonneg_left hdiff_inv (by positivity))
            have h2 := mul_le_mul hs1 h1 (abs_nonneg _) zero_le_one
            exact mul_le_mul_of_nonneg_right h2 hp0.le
        _ = 8 / (r ^ 2 * (‖p‖ * ‖q‖)) * ‖p - q‖ := by
            field_simp [hp0.ne', hq0.ne', hr0.ne']; ring
        _ ≤ 8 / r ^ 4 * ‖p - q‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            refine div_le_div_of_nonneg_left (by norm_num) (pow_pos hr0 4) ?_
            have hmul : r ^ 2 ≤ ‖p‖ * ‖q‖ := by nlinarith
            nlinarith [pow_pos hr0 2]
    refine (norm_add_le _ _).trans ?_
    have : 8 / r ^ 4 * ‖p - q‖ + 1 / r ^ 4 * ‖p - q‖ ≤ 40 / r ^ 4 * ‖p - q‖ := by
      have : (0 : ℝ) ≤ ‖p - q‖ / r ^ 4 := by positivity
      linarith [show 8 / r ^ 4 * ‖p - q‖ = 8 * (‖p - q‖ / r ^ 4) by ring,
        show 1 / r ^ 4 * ‖p - q‖ = 1 * (‖p - q‖ / r ^ 4) by ring,
        show 40 / r ^ 4 * ‖p - q‖ = 40 * (‖p - q‖ / r ^ 4) by ring]
    linarith
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact hAux x y hx hxy
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact hAux y x hy hyx

/-! ## Section 4: 1D dispersion `w₁`, coordinate map `T`, change of variables, and `S = q - j ∘ T` -/

private lemma two_sub_two_cos_nonneg (y : ℝ) : 0 ≤ 2 - 2 * Real.cos y := by
  linarith [Real.cos_le_one y]

private lemma two_sub_two_cos_le_sq (y : ℝ) : 2 - 2 * Real.cos y ≤ y ^ 2 := by
  rw [HubbardTexture.two_sub_cos y]
  have h1 : |Real.sin (y / 2)| ≤ |y / 2| := Real.abs_sin_le_abs
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, sq_abs] at h2
  nlinarith

private lemma abs_cos_sub_one_le (y : ℝ) : |Real.cos y - 1| ≤ y ^ 2 / 2 := by
  have h1 := two_sub_two_cos_le_sq y
  have h2 := Real.cos_le_one y
  rw [abs_of_nonpos (by linarith)]
  linarith

private lemma sin_ge_sub_cube_nonneg {y : ℝ} (hy : 0 ≤ y) : y - y ^ 3 / 6 ≤ Real.sin y := by
  let g : ℝ → ℝ := fun t => Real.sin t - t + t ^ 3 / 6
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.cos t - 1 + t ^ 2 / 2) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => Real.sin s - s) (Real.cos t - 1) t :=
      (Real.hasDerivAt_sin t).fun_sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
        simpa using (hasDerivAt_id t).fun_pow 3
      have hd := hp.div_const (6 : ℝ)
      have heq : 3 * t ^ 2 / 6 = t ^ 2 / 2 := by ring
      rwa [heq] at hd
    exact h1.fun_add h2
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_sin.sub continuous_id |>.add ((continuous_id.pow 3).div_const 6)).continuousOn
    · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hg_deriv t).deriv]
      have := two_sub_two_cos_le_sq t
      linarith
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hy hy
  dsimp [g] at h0
  simp only [Real.sin_zero, sub_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero] at h0
  linarith

private lemma abs_sin_sub_le (y : ℝ) : |Real.sin y - y| ≤ |y| ^ 3 / 6 := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    have h1 : Real.sin y ≤ y := Real.sin_le hy
    have h2 := sin_ge_sub_cube_nonneg hy
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hny : 0 ≤ -y := by linarith
    have h1 : Real.sin (-y) ≤ -y := Real.sin_le hny
    have h2 := sin_ge_sub_cube_nonneg hny
    rw [Real.sin_neg] at h1 h2
    rw [abs_of_nonpos hy, abs_of_nonneg (by linarith)]
    have : (-y) ^ 3 = -(y ^ 3) := by ring
    linarith

private lemma two_sub_two_cos_ge (y : ℝ) : y ^ 2 - y ^ 4 / 12 ≤ 2 - 2 * Real.cos y := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → t ^ 2 - t ^ 4 / 12 ≤ 2 - 2 * Real.cos t := by
    intro t ht
    let g : ℝ → ℝ := fun s => 2 - 2 * Real.cos s - s ^ 2 + s ^ 4 / 12
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (2 * Real.sin s - 2 * s + s ^ 3 / 3) s := fun s => by
      have h1 : HasDerivAt (fun x : ℝ => 2 - 2 * Real.cos x) (2 * Real.sin s) s := by
        have hc : HasDerivAt (fun x : ℝ => 2 * Real.cos x) (2 * -Real.sin s) s :=
          (Real.hasDerivAt_cos s).const_mul 2
        have hd := (hasDerivAt_const s (2 : ℝ)).fun_sub hc
        have heq : 0 - 2 * -Real.sin s = 2 * Real.sin s := by ring
        rwa [heq] at hd
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
        simpa using (hasDerivAt_id s).fun_pow 2
      have h3 : HasDerivAt (fun x : ℝ => x ^ 4 / 12) (s ^ 3 / 3) s := by
        have hp : HasDerivAt (fun x : ℝ => x ^ 4) (4 * s ^ 3) s := by
          simpa using (hasDerivAt_id s).fun_pow 4
        have hd := hp.div_const (12 : ℝ)
        have heq : 4 * s ^ 3 / 12 = s ^ 3 / 3 := by ring
        rwa [heq] at hd
      exact (h1.fun_sub h2).fun_add h3
    have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (continuous_const.sub (continuous_const.mul Real.continuous_cos) |>.sub
          (continuous_id.pow 2) |>.add ((continuous_id.pow 4).div_const 12)).continuousOn
      · exact fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        rw [(hg_deriv s).deriv]
        have := sin_ge_sub_cube_nonneg hs.le
        linarith
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp [g] at h0
    simp only [Real.cos_zero, mul_one, sub_self, zero_pow (by norm_num : 2 ≠ 0),
      zero_pow (by norm_num : 4 ≠ 0), zero_div, add_zero] at h0
    linarith
  rcases le_total 0 y with hy | hy
  · exact hnonneg y hy
  · have h := hnonneg (-y) (by linarith)
    rw [Real.cos_neg] at h
    have e1 : (-y) ^ 2 = y ^ 2 := by ring
    have e2 : (-y) ^ 4 = y ^ 4 := by ring
    rw [e1, e2] at h
    exact h

/-- 1D multiscale dispersion `w₁(u)` in rescaled units `μ = 1`. -/
private def w1 (n₀ s₀ : ℕ) (μ u : ℝ) : ℝ :=
  HubbardTexture.scaleAvg n₀ s₀ fun s =>
    (2 - 2 * Real.cos ((s : ℝ) * Real.sqrt μ * u)) / ((s : ℝ) * Real.sqrt μ) ^ 2

private def w1' (n₀ s₀ : ℕ) (μ u : ℝ) : ℝ :=
  HubbardTexture.scaleAvg n₀ s₀ fun s =>
    2 * Real.sin ((s : ℝ) * Real.sqrt μ * u) / ((s : ℝ) * Real.sqrt μ)

private def w1'' (n₀ s₀ : ℕ) (μ u : ℝ) : ℝ :=
  HubbardTexture.scaleAvg n₀ s₀ fun s =>
    2 * Real.cos ((s : ℝ) * Real.sqrt μ * u)

private lemma wS_eq_sum_w1 {n₀ s₀ : ℕ} {μ : ℝ} (hμ : 0 < μ) (t : TorMom 3) :
    wS n₀ s₀ μ t = ∑ a : Fin 3, w1 n₀ s₀ μ (tx μ t a) := by
  have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  rw [wS, latW, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [w1, scaleAvg_eq, scaleAvg_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [norm_mFourier_step hμ t z.2 a]
  have hmul : (z.2 : ℝ) * (Real.sqrt μ * tx μ t a) = (z.2 : ℝ) * Real.sqrt μ * tx μ t a := by ring
  rw [hmul, mul_pow, hsq]
  ring

private lemma w1_zero (n₀ s₀ : ℕ) (μ : ℝ) : w1 n₀ s₀ μ 0 = 0 := by
  rw [w1, scaleAvg_eq]
  refine Finset.sum_eq_zero fun z _ => ?_
  simp

private lemma w1_even (n₀ s₀ : ℕ) (μ u : ℝ) : w1 n₀ s₀ μ (-u) = w1 n₀ s₀ μ u := by
  rw [w1, w1, scaleAvg_eq, scaleAvg_eq]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_neg, Real.cos_neg]

private lemma w1_nonneg (n₀ s₀ : ℕ) (μ u : ℝ) : 0 ≤ w1 n₀ s₀ μ u := by
  rw [w1, scaleAvg_eq]
  exact Finset.sum_nonneg fun z _ =>
    mul_nonneg (scaleC_nonneg _ _ _) (div_nonneg (two_sub_two_cos_nonneg _) (sq_nonneg _))

private lemma w1_le_sq {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ : ℝ} (hμ : 0 < μ) (u : ℝ) :
    w1 n₀ s₀ μ u ≤ u ^ 2 := by
  rw [w1, ← scaleAvg_const hn hs (u ^ 2), scaleAvg_eq, scaleAvg_eq]
  refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (scaleC_nonneg _ _ _)
  obtain ⟨hz1, -⟩ := mem_scaleSet hs hz
  have hσ : 0 < (z.2 : ℝ) * Real.sqrt μ := mul_pos (by exact_mod_cast hz1) (Real.sqrt_pos.mpr hμ)
  rw [div_le_iff₀ (pow_pos hσ 2)]
  calc 2 - 2 * Real.cos ((z.2 : ℝ) * Real.sqrt μ * u)
      ≤ ((z.2 : ℝ) * Real.sqrt μ * u) ^ 2 := two_sub_two_cos_le_sq _
    _ = u ^ 2 * ((z.2 : ℝ) * Real.sqrt μ) ^ 2 := by ring

private lemma w1_ge_sub {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (u : ℝ) :
    u ^ 2 - η ^ 2 / 12 * u ^ 4 ≤ w1 n₀ s₀ μ u := by
  rw [w1, ← scaleAvg_const hn hs (u ^ 2 - η ^ 2 / 12 * u ^ 4), scaleAvg_eq, scaleAvg_eq]
  refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (scaleC_nonneg _ _ _)
  obtain ⟨hz1, hz2⟩ := mem_scaleSet hs hz
  set σ : ℝ := (z.2 : ℝ) * Real.sqrt μ
  have hσ : 0 < σ := mul_pos (by exact_mod_cast hz1) (Real.sqrt_pos.mpr hμ)
  have hση : σ ≤ η := by
    have h2 : (z.2 : ℝ) ≤ (2 : ℝ) ^ n₀ * s₀ := by exact_mod_cast hz2
    calc σ = Real.sqrt μ * (z.2 : ℝ) := by dsimp [σ]; ring
      _ ≤ Real.sqrt μ * ((2 : ℝ) ^ n₀ * s₀) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ ≤ η := hη
  have hσ2 : σ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hσ.le hση 2
  rw [le_div_iff₀ (pow_pos hσ 2)]
  have hge := two_sub_two_cos_ge (σ * u)
  have h4 : (σ * u) ^ 4 / 12 ≤ η ^ 2 / 12 * u ^ 4 * σ ^ 2 := by
    have e1 : (σ * u) ^ 4 / 12 = σ ^ 2 * (u ^ 4 * σ ^ 2 / 12) := by ring
    have e2 : η ^ 2 / 12 * u ^ 4 * σ ^ 2 = η ^ 2 * (u ^ 4 * σ ^ 2 / 12) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hσ2 (by positivity)
  have e0 : (σ * u) ^ 2 = u ^ 2 * σ ^ 2 := by ring
  linarith

private lemma hasDerivAt_w1 {n₀ s₀ : ℕ} (hs : 1 ≤ s₀) {μ : ℝ} (hμ : 0 < μ) (u : ℝ) :
    HasDerivAt (w1 n₀ s₀ μ) (w1' n₀ s₀ μ u) u := by
  have heq1 : w1 n₀ s₀ μ = fun t => ∑ z ∈ scaleSet n₀ s₀,
      scaleC n₀ s₀ z.1 * ((2 - 2 * Real.cos ((z.2 : ℝ) * Real.sqrt μ * t)) / ((z.2 : ℝ) * Real.sqrt μ) ^ 2) :=
    funext fun t => scaleAvg_eq n₀ s₀ _
  have heq2 : w1' n₀ s₀ μ u = ∑ z ∈ scaleSet n₀ s₀,
      scaleC n₀ s₀ z.1 * (2 * Real.sin ((z.2 : ℝ) * Real.sqrt μ * u) / ((z.2 : ℝ) * Real.sqrt μ)) :=
    scaleAvg_eq n₀ s₀ _
  rw [heq1, heq2]
  refine HasDerivAt.fun_sum fun z hz => ?_
  obtain ⟨hz1, -⟩ := mem_scaleSet hs hz
  set σ : ℝ := (z.2 : ℝ) * Real.sqrt μ
  have hσ : 0 < σ := mul_pos (by exact_mod_cast hz1) (Real.sqrt_pos.mpr hμ)
  have hlin : HasDerivAt (fun t : ℝ => σ * t) σ u := by
    simpa using (hasDerivAt_id u).const_mul σ
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (σ * t)) (-Real.sin (σ * u) * σ) u :=
    (Real.hasDerivAt_cos (σ * u)).comp u hlin
  have hnum : HasDerivAt (fun t : ℝ => 2 - 2 * Real.cos (σ * t)) (2 * Real.sin (σ * u) * σ) u := by
    convert (hasDerivAt_const u (2 : ℝ)).sub (hcos.const_mul 2) using 1; ring
  have hdiv : HasDerivAt (fun t : ℝ => (2 - 2 * Real.cos (σ * t)) / σ ^ 2) (2 * Real.sin (σ * u) / σ) u := by
    convert hnum.div_const (σ ^ 2) using 1
    field_simp [hσ.ne']
  exact hdiv.const_mul (scaleC n₀ s₀ z.1)

private lemma hasDerivAt_w1' {n₀ s₀ : ℕ} (hs : 1 ≤ s₀) {μ : ℝ} (hμ : 0 < μ) (u : ℝ) :
    HasDerivAt (w1' n₀ s₀ μ) (w1'' n₀ s₀ μ u) u := by
  have heq1 : w1' n₀ s₀ μ = fun t => ∑ z ∈ scaleSet n₀ s₀,
      scaleC n₀ s₀ z.1 * (2 * Real.sin ((z.2 : ℝ) * Real.sqrt μ * t) / ((z.2 : ℝ) * Real.sqrt μ)) :=
    funext fun t => scaleAvg_eq n₀ s₀ _
  have heq2 : w1'' n₀ s₀ μ u = ∑ z ∈ scaleSet n₀ s₀,
      scaleC n₀ s₀ z.1 * (2 * Real.cos ((z.2 : ℝ) * Real.sqrt μ * u)) :=
    scaleAvg_eq n₀ s₀ _
  rw [heq1, heq2]
  refine HasDerivAt.fun_sum fun z hz => ?_
  obtain ⟨hz1, -⟩ := mem_scaleSet hs hz
  set σ : ℝ := (z.2 : ℝ) * Real.sqrt μ
  have hσ : 0 < σ := mul_pos (by exact_mod_cast hz1) (Real.sqrt_pos.mpr hμ)
  have hlin : HasDerivAt (fun t : ℝ => σ * t) σ u := by
    simpa using (hasDerivAt_id u).const_mul σ
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (σ * t)) (Real.cos (σ * u) * σ) u :=
    (Real.hasDerivAt_sin (σ * u)).comp u hlin
  have hdiv : HasDerivAt (fun t : ℝ => 2 * Real.sin (σ * t) / σ) (2 * Real.cos (σ * u)) u := by
    convert (hsin.const_mul 2).div_const σ using 1
    field_simp [hσ.ne']
  exact hdiv.const_mul (scaleC n₀ s₀ z.1)

private lemma abs_w1'_sub {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (u : ℝ) :
    |w1' n₀ s₀ μ u - 2 * u| ≤ η ^ 2 / 3 * |u| ^ 3 := by
  rw [w1', ← scaleAvg_const hn hs (2 * u), scaleAvg_eq, scaleAvg_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← scaleAvg_const hn hs (η ^ 2 / 3 * |u| ^ 3), scaleAvg_eq]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (scaleC_nonneg _ _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (scaleC_nonneg _ _ _)
  obtain ⟨hz1, hz2⟩ := mem_scaleSet hs hz
  set σ : ℝ := (z.2 : ℝ) * Real.sqrt μ
  have hσ : 0 < σ := mul_pos (by exact_mod_cast hz1) (Real.sqrt_pos.mpr hμ)
  have hση : σ ≤ η := by
    have h2 : (z.2 : ℝ) ≤ (2 : ℝ) ^ n₀ * s₀ := by exact_mod_cast hz2
    calc σ = Real.sqrt μ * (z.2 : ℝ) := by dsimp [σ]; ring
      _ ≤ Real.sqrt μ * ((2 : ℝ) ^ n₀ * s₀) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ ≤ η := hη
  have hσ2 : σ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hσ.le hση 2
  have hid : 2 * Real.sin (σ * u) / σ - 2 * u = 2 * (Real.sin (σ * u) - σ * u) / σ := by
    field_simp [hσ.ne']
  rw [hid, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hσ, div_le_iff₀ hσ]
  have hsin := abs_sin_sub_le (σ * u)
  rw [abs_mul, abs_of_pos hσ, mul_pow] at hsin
  have hmul : σ ^ 3 * |u| ^ 3 / 3 ≤ η ^ 2 / 3 * |u| ^ 3 * σ := by
    have e1 : σ ^ 3 * |u| ^ 3 / 3 = σ ^ 2 * (|u| ^ 3 * σ / 3) := by ring
    have e2 : η ^ 2 / 3 * |u| ^ 3 * σ = η ^ 2 * (|u| ^ 3 * σ / 3) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hσ2 (by positivity)
  linarith

private lemma w1''_bounds {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (u : ℝ) :
    2 - η ^ 2 * u ^ 2 ≤ w1'' n₀ s₀ μ u ∧ w1'' n₀ s₀ μ u ≤ 2 := by
  constructor
  · rw [w1'', ← scaleAvg_const hn hs (2 - η ^ 2 * u ^ 2), scaleAvg_eq, scaleAvg_eq]
    refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (scaleC_nonneg _ _ _)
    obtain ⟨hz1, hz2⟩ := mem_scaleSet hs hz
    set σ : ℝ := (z.2 : ℝ) * Real.sqrt μ
    have hσ : 0 < σ := mul_pos (by exact_mod_cast hz1) (Real.sqrt_pos.mpr hμ)
    have hση : σ ≤ η := by
      have h2 : (z.2 : ℝ) ≤ (2 : ℝ) ^ n₀ * s₀ := by exact_mod_cast hz2
      calc σ = Real.sqrt μ * (z.2 : ℝ) := by dsimp [σ]; ring
        _ ≤ Real.sqrt μ * ((2 : ℝ) ^ n₀ * s₀) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
        _ ≤ η := hη
    have hσ2 : σ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hσ.le hση 2
    have hc := two_sub_two_cos_le_sq (σ * u)
    rw [mul_pow] at hc
    nlinarith [mul_le_mul_of_nonneg_right hσ2 (sq_nonneg u)]
  · rw [w1'']
    conv_rhs => rw [← scaleAvg_const hn hs 2]
    rw [scaleAvg_eq, scaleAvg_eq]
    refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (scaleC_nonneg _ _ _)
    linarith [Real.cos_le_one ((z.2 : ℝ) * Real.sqrt μ * u)]

private lemma abs_w1''_sub {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hR : 0 ≤ R) {u v : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R) :
    |w1'' n₀ s₀ μ u - w1'' n₀ s₀ μ v| ≤ 2 * η ^ 2 * R * |u - v| := by
  have hd : ∀ t : ℝ, HasDerivAt (w1'' n₀ s₀ μ)
      (HubbardTexture.scaleAvg n₀ s₀ fun s =>
        -2 * ((s : ℝ) * Real.sqrt μ) * Real.sin ((s : ℝ) * Real.sqrt μ * t)) t := fun t => by
    have e1 : w1'' n₀ s₀ μ = fun x => ∑ z ∈ scaleSet n₀ s₀,
        scaleC n₀ s₀ z.1 * (2 * Real.cos ((z.2 : ℝ) * Real.sqrt μ * x)) := funext fun x => scaleAvg_eq n₀ s₀ _
    rw [e1, scaleAvg_eq]
    refine HasDerivAt.fun_sum fun z _ => ?_
    set σ : ℝ := (z.2 : ℝ) * Real.sqrt μ
    have hlin : HasDerivAt (fun x : ℝ => σ * x) σ t := by simpa using (hasDerivAt_id t).const_mul σ
    have hcos : HasDerivAt (fun x : ℝ => Real.cos (σ * x)) (-Real.sin (σ * t) * σ) t :=
      (Real.hasDerivAt_cos (σ * t)).comp t hlin
    have hd := (hcos.const_mul 2).const_mul (scaleC n₀ s₀ z.1)
    have heq : scaleC n₀ s₀ z.1 * (2 * (-Real.sin (σ * t) * σ)) =
        scaleC n₀ s₀ z.1 * (-2 * σ * Real.sin (σ * t)) := by ring
    rwa [heq] at hd
  have hbd : ∀ t ∈ Set.Icc (-R) R,
      ‖HubbardTexture.scaleAvg n₀ s₀ fun s =>
        -2 * ((s : ℝ) * Real.sqrt μ) * Real.sin ((s : ℝ) * Real.sqrt μ * t)‖ ≤ 2 * η ^ 2 * R := by
    intro t ht
    rw [Real.norm_eq_abs, scaleAvg_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← scaleAvg_const hn hs (2 * η ^ 2 * R), scaleAvg_eq]
    refine Finset.sum_le_sum fun z hz => ?_
    rw [abs_mul, abs_of_nonneg (scaleC_nonneg _ _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (scaleC_nonneg _ _ _)
    obtain ⟨hz1, hz2⟩ := mem_scaleSet hs hz
    set σ : ℝ := (z.2 : ℝ) * Real.sqrt μ
    have hσ : 0 < σ := mul_pos (by exact_mod_cast hz1) (Real.sqrt_pos.mpr hμ)
    have hση : σ ≤ η := by
      have h2 : (z.2 : ℝ) ≤ (2 : ℝ) ^ n₀ * s₀ := by exact_mod_cast hz2
      calc σ = Real.sqrt μ * (z.2 : ℝ) := by dsimp [σ]; ring
        _ ≤ Real.sqrt μ * ((2 : ℝ) ^ n₀ * s₀) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
        _ ≤ η := hη
    have hσ2 : σ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hσ.le hση 2
    have htR : |t| ≤ R := abs_le.mpr ht
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hσ]
    have hsin : |Real.sin (σ * t)| ≤ σ * R :=
      (Real.abs_sin_le_abs).trans (by rw [abs_mul, abs_of_pos hσ]; exact mul_le_mul_of_nonneg_left htR hσ.le)
    calc 2 * σ * |Real.sin (σ * t)| ≤ 2 * σ * (σ * R) := mul_le_mul_of_nonneg_left hsin (by positivity)
      _ = 2 * σ ^ 2 * R := by ring
      _ ≤ 2 * η ^ 2 * R := by nlinarith
  have hmvt := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) hbd (abs_le.mp hv) (abs_le.mp hu)
  simpa [Real.norm_eq_abs] using hmvt

/-- 1D exact-dispersion coordinate map `T₁(u) = sign(u) √w₁(u)`. -/
private def T1 (n₀ s₀ : ℕ) (μ u : ℝ) : ℝ :=
  (if 0 ≤ u then (1 : ℝ) else -1) * Real.sqrt (w1 n₀ s₀ μ u)

/-- 3D exact-dispersion coordinate map `T(x)_a = T₁(x_a)`. -/
private def Tmap (n₀ s₀ : ℕ) (μ : ℝ) (x : Mom 3) : Mom 3 :=
  WithLp.toLp 2 fun a => T1 n₀ s₀ μ (x a)

private lemma T1_sq (n₀ s₀ : ℕ) (μ u : ℝ) : T1 n₀ s₀ μ u ^ 2 = w1 n₀ s₀ μ u := by
  unfold T1
  rw [mul_pow, Real.sq_sqrt (w1_nonneg n₀ s₀ μ u)]
  split_ifs <;> norm_num

private lemma T1_zero (n₀ s₀ : ℕ) (μ : ℝ) : T1 n₀ s₀ μ 0 = 0 := by
  simp [T1, w1_zero]

private lemma T1_neg (n₀ s₀ : ℕ) (μ u : ℝ) : T1 n₀ s₀ μ (-u) = -T1 n₀ s₀ μ u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · unfold T1
    rw [w1_even, ite_eq_left (by linarith : 0 ≤ -u), ite_eq_right (not_le.mpr hu)]; ring
  · simp [T1_zero]
  · unfold T1
    rw [w1_even, ite_eq_right (by linarith : ¬0 ≤ -u), ite_eq_left hu.le]; ring

private lemma norm_Tmap_sq {n₀ s₀ : ℕ} {μ : ℝ} (hμ : 0 < μ) (t : TorMom 3) :
    ‖Tmap n₀ s₀ μ (tx μ t)‖ ^ 2 = wS n₀ s₀ μ t := by
  rw [EuclideanSpace.real_norm_sq_eq, wS_eq_sum_w1 hμ]
  refine Finset.sum_congr rfl fun a _ => T1_sq n₀ s₀ μ (tx μ t a)

private lemma abs_T1_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ : ℝ} (hμ : 0 < μ) (u : ℝ) :
    |T1 n₀ s₀ μ u| ≤ |u| := by
  refine le_of_sq_le_sq ?_ (abs_nonneg u)
  rw [sq_abs, sq_abs, T1_sq]
  exact w1_le_sq hn hs hμ u

private lemma norm_Tmap_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ : ℝ} (hμ : 0 < μ) (x : Mom 3) :
    ‖Tmap n₀ s₀ μ x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun a _ => ?_
  change T1 n₀ s₀ μ (x a) ^ 2 ≤ x a ^ 2
  rw [T1_sq]
  exact w1_le_sq hn hs hμ (x a)

private lemma continuous_w1 (n₀ s₀ : ℕ) (μ : ℝ) : Continuous (w1 n₀ s₀ μ) := by
  have heq : w1 n₀ s₀ μ = fun u => ∑ z ∈ scaleSet n₀ s₀,
      scaleC n₀ s₀ z.1 * ((2 - 2 * Real.cos ((z.2 : ℝ) * Real.sqrt μ * u)) / ((z.2 : ℝ) * Real.sqrt μ) ^ 2) :=
    funext fun u => scaleAvg_eq n₀ s₀ _
  rw [heq]
  refine continuous_finsetSum _ fun z _ => continuous_const.mul <|
    (continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).div_const _

private lemma continuous_T1 (n₀ s₀ : ℕ) (μ : ℝ) : Continuous (T1 n₀ s₀ μ) := by
  rw [continuous_iff_continuousAt]
  intro u
  have hsqrt : Continuous fun t => Real.sqrt (w1 n₀ s₀ μ t) := (continuous_w1 n₀ s₀ μ).sqrt
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : T1 n₀ s₀ μ =ᶠ[nhds u] fun t => -Real.sqrt (w1 n₀ s₀ μ t) := by
      filter_upwards [Iio_mem_nhds hu] with t ht
      unfold T1; rw [ite_eq_right (not_le.mpr ht)]; ring
    exact hsqrt.neg.continuousAt.congr hev.symm
  · rw [ContinuousAt, T1_zero]
    have h0 : Filter.Tendsto (fun t => Real.sqrt (w1 n₀ s₀ μ t)) (nhds 0) (nhds 0) := by
      have hc := hsqrt.continuousAt (x := (0 : ℝ))
      rw [ContinuousAt, w1_zero, Real.sqrt_zero] at hc
      exact hc
    refine squeeze_zero_norm (fun t => ?_) h0
    rw [Real.norm_eq_abs]
    unfold T1
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    split_ifs <;> simp
  · have hev : T1 n₀ s₀ μ =ᶠ[nhds u] fun t => Real.sqrt (w1 n₀ s₀ μ t) := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      unfold T1; rw [ite_eq_left (le_of_lt ht), one_mul]
    exact hsqrt.continuousAt.congr hev.symm

private lemma continuous_Tmap (n₀ s₀ : ℕ) (μ : ℝ) : Continuous (Tmap n₀ s₀ μ) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => (continuous_T1 n₀ s₀ μ).comp (PiLp.continuous_apply 2 _ a))

private lemma abs_T1_sub {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 ≤ η) (hηR : η * R ≤ 1 / 2)
    {u : ℝ} (hu : |u| ≤ R) :
    |T1 n₀ s₀ μ u - u| ≤ η ^ 2 / 12 * |u| ^ 3 := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → t ≤ R → |T1 n₀ s₀ μ t - t| ≤ η ^ 2 / 12 * t ^ 3 := by
    intro t ht htR
    have hT : T1 n₀ s₀ μ t = Real.sqrt (w1 n₀ s₀ μ t) := by unfold T1; rw [ite_eq_left ht, one_mul]
    rw [hT]
    have hle : Real.sqrt (w1 n₀ s₀ μ t) ≤ t := by
      conv_rhs => rw [← Real.sqrt_sq ht]
      exact Real.sqrt_le_sqrt (w1_le_sq hn hs hμ t)
    have hηt : η * t ≤ 1 / 2 := (mul_le_mul_of_nonneg_left htR hη0).trans hηR
    have hηt0 : 0 ≤ η * t := mul_nonneg hη0 ht
    have hα : 0 ≤ 1 - η ^ 2 / 12 * t ^ 2 := by
      have : (η * t) ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith [show (η * t) ^ 2 = η ^ 2 * t ^ 2 by ring]
    have hge : t * (1 - η ^ 2 / 12 * t ^ 2) ≤ Real.sqrt (w1 n₀ s₀ μ t) := by
      have hsq1 : (t * (1 - η ^ 2 / 12 * t ^ 2)) ^ 2 ≤ t ^ 2 - η ^ 2 / 12 * t ^ 4 := by
        have : 1 - η ^ 2 / 12 * t ^ 2 ≤ 1 := by nlinarith [sq_nonneg η, sq_nonneg t]
        have : (1 - η ^ 2 / 12 * t ^ 2) ^ 2 ≤ 1 - η ^ 2 / 12 * t ^ 2 := by nlinarith
        nlinarith [sq_nonneg t]
      have hge1 := w1_ge_sub hn hs hμ hη t
      calc t * (1 - η ^ 2 / 12 * t ^ 2)
          = Real.sqrt ((t * (1 - η ^ 2 / 12 * t ^ 2)) ^ 2) := (Real.sqrt_sq (mul_nonneg ht hα)).symm
        _ ≤ Real.sqrt (w1 n₀ s₀ μ t) := Real.sqrt_le_sqrt (by linarith)
    rw [abs_of_nonpos (by linarith)]
    linarith
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hu ⊢; exact hnonneg u hu0 hu
  · have h := hnonneg (-u) (by linarith) (by rwa [abs_of_nonpos hu0] at hu)
    rw [T1_neg, show -T1 n₀ s₀ μ u - -u = -(T1 n₀ s₀ μ u - u) by ring, abs_neg] at h
    rwa [abs_of_nonpos hu0]

private def T1' (n₀ s₀ : ℕ) (μ u : ℝ) : ℝ :=
  if u = 0 then 1 else w1' n₀ s₀ μ u / (2 * T1 n₀ s₀ μ u)

private lemma T1_ne_zero_of_ne_zero {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 ≤ η) (hηR : η * R ≤ 1 / 2)
    {u : ℝ} (hu : |u| ≤ R) (hu0 : u ≠ 0) :
    T1 n₀ s₀ μ u ≠ 0 := by
  have h1 := abs_T1_sub hn hs hμ hη hη0 hηR hu
  have hηu : η * |u| ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hu hη0).trans hηR
  have hηu0 : 0 ≤ η * |u| := mul_nonneg hη0 (abs_nonneg u)
  have h2 : η ^ 2 / 12 * |u| ^ 3 ≤ |u| / 4 := by
    have : (η * |u|) ^ 2 ≤ 1 / 4 := by nlinarith
    have e : η ^ 2 / 12 * |u| ^ 3 = (η * |u|) ^ 2 / 12 * |u| := by ring
    rw [e]; nlinarith [abs_nonneg u]
  intro h0
  rw [h0, zero_sub, abs_neg] at h1
  have : 0 < |u| := abs_pos.mpr hu0
  linarith

private lemma hasDerivAt_T1 {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 ≤ η) (hηR : η * R ≤ 1 / 2)
    {u : ℝ} (hu : |u| ≤ R) :
    HasDerivAt (T1 n₀ s₀ μ) (T1' n₀ s₀ μ u) u := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · have hTne := T1_ne_zero_of_ne_zero hn hs hμ hη hη0 hηR hu hlt.ne
    have hw0 : w1 n₀ s₀ μ u ≠ 0 := by
      intro h; apply hTne; unfold T1; rw [h, Real.sqrt_zero, mul_zero]
    have hsqrt : HasDerivAt (fun t => -Real.sqrt (w1 n₀ s₀ μ t))
        (-(w1' n₀ s₀ μ u / (2 * Real.sqrt (w1 n₀ s₀ μ u)))) u :=
      ((hasDerivAt_w1 hs hμ u).sqrt hw0).neg
    have hev : T1 n₀ s₀ μ =ᶠ[nhds u] fun t => -Real.sqrt (w1 n₀ s₀ μ t) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      unfold T1; rw [ite_eq_right (not_le.mpr ht)]; ring
    have hd := hsqrt.congr_of_eventuallyEq hev
    have hval : -(w1' n₀ s₀ μ u / (2 * Real.sqrt (w1 n₀ s₀ μ u))) = T1' n₀ s₀ μ u := by
      unfold T1' T1
      rw [ite_eq_right hlt.ne, ite_eq_right (not_le.mpr hlt)]
      ring
    rwa [hval] at hd
  · unfold T1'
    rw [ite_eq_left rfl, hasDerivAt_iff_tendsto_slope]
    let R' := 1 / (2 * (η + 1))
    have hR'pos : 0 < R' := by dsimp [R']; positivity
    have hηR' : η * R' ≤ 1 / 2 := by
      dsimp [R']; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hηpos : 0 < η ^ 2 / 12 + 1 := by positivity
    let δ := min R' (Real.sqrt (ε / (η ^ 2 / 12 + 1)))
    have hδ : 0 < δ := lt_min hR'pos (Real.sqrt_pos.mpr (div_pos hε hηpos))
    filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)) self_mem_nhdsWithin] with t ht
    have htne : t ≠ 0 := ht.2
    have htabs : |t| < δ := by simpa [Real.dist_eq] using ht.1
    have htR : |t| ≤ R' := (htabs.le).trans (min_le_left _ _)
    have hsub := abs_T1_sub hn hs hμ hη hη0 hηR' htR
    rw [Real.dist_eq, slope_def_field, T1_zero, sub_zero, sub_zero]
    have h1 : T1 n₀ s₀ μ t / t - 1 = (T1 n₀ s₀ μ t - t) / t := by field_simp [htne]
    rw [h1, abs_div]
    have h2 : |T1 n₀ s₀ μ t - t| / |t| ≤ η ^ 2 / 12 * |t| ^ 2 := by
      rw [div_le_iff₀ (abs_pos.mpr htne)]
      calc |T1 n₀ s₀ μ t - t| ≤ η ^ 2 / 12 * |t| ^ 3 := hsub
        _ = η ^ 2 / 12 * |t| ^ 2 * |t| := by ring
    have h3 : |t| ^ 2 < ε / (η ^ 2 / 12 + 1) := by
      have hlt1 : |t| < Real.sqrt (ε / (η ^ 2 / 12 + 1)) := lt_of_lt_of_le htabs (min_le_right _ _)
      have hsq := pow_lt_pow_left₀ hlt1 (abs_nonneg t) two_ne_zero
      rwa [Real.sq_sqrt (div_pos hε hηpos).le] at hsq
    have h4 : η ^ 2 / 12 * |t| ^ 2 < (η ^ 2 / 12 + 1) * (ε / (η ^ 2 / 12 + 1)) := by
      nlinarith [sq_nonneg |t|, sq_nonneg η]
    rw [mul_div_cancel₀ _ hηpos.ne'] at h4
    linarith
  · have hTne := T1_ne_zero_of_ne_zero hn hs hμ hη hη0 hηR hu hgt.ne'
    have hw0 : w1 n₀ s₀ μ u ≠ 0 := by
      intro h; apply hTne; unfold T1; rw [h, Real.sqrt_zero, mul_zero]
    have hsqrt : HasDerivAt (fun t => Real.sqrt (w1 n₀ s₀ μ t))
        (w1' n₀ s₀ μ u / (2 * Real.sqrt (w1 n₀ s₀ μ u))) u :=
      (hasDerivAt_w1 hs hμ u).sqrt hw0
    have hev : T1 n₀ s₀ μ =ᶠ[nhds u] fun t => Real.sqrt (w1 n₀ s₀ μ t) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      unfold T1; rw [ite_eq_left (le_of_lt ht), one_mul]
    have hd := hsqrt.congr_of_eventuallyEq hev
    have hval : w1' n₀ s₀ μ u / (2 * Real.sqrt (w1 n₀ s₀ μ u)) = T1' n₀ s₀ μ u := by
      unfold T1' T1
      rw [ite_eq_right hgt.ne', ite_eq_left hgt.le, one_mul]
    rwa [hval] at hd

private lemma abs_T1'_sub {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 ≤ η) (hηR : η * R ≤ 1 / 2)
    {u : ℝ} (hu : |u| ≤ R) :
    |T1' n₀ s₀ μ u - 1| ≤ η ^ 2 * u ^ 2 / 3 := by
  by_cases hu0 : u = 0
  · subst hu0; simp [T1']
  · unfold T1'
    rw [ite_eq_right hu0]
    have hTne := T1_ne_zero_of_ne_zero hn hs hμ hη hη0 hηR hu hu0
    have hid : w1' n₀ s₀ μ u / (2 * T1 n₀ s₀ μ u) - 1 =
        ((w1' n₀ s₀ μ u - 2 * u) - 2 * (T1 n₀ s₀ μ u - u)) / (2 * T1 n₀ s₀ μ u) := by
      field_simp [hTne]; ring
    have hden_abs : |2 * T1 n₀ s₀ μ u| = 2 * |T1 n₀ s₀ μ u| := by
      rw [abs_mul, abs_of_pos two_pos]
    rw [hid, abs_div, hden_abs]
    have h1 := abs_w1'_sub hn hs hμ hη u
    have h2 := abs_T1_sub hn hs hμ hη hη0 hηR hu
    have hnum : |(w1' n₀ s₀ μ u - 2 * u) - 2 * (T1 n₀ s₀ μ u - u)| ≤ η ^ 2 / 2 * |u| ^ 3 := by
      have htri := abs_sub (w1' n₀ s₀ μ u - 2 * u) (2 * (T1 n₀ s₀ μ u - u))
      have h2abs : |2 * (T1 n₀ s₀ μ u - u)| = 2 * |T1 n₀ s₀ μ u - u| := by
        rw [abs_mul, abs_of_pos two_pos]
      linarith
    have hηu : η * |u| ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hu hη0).trans hηR
    have hηu0 : 0 ≤ η * |u| := mul_nonneg hη0 (abs_nonneg u)
    have hTlo : 3 / 4 * |u| ≤ |T1 n₀ s₀ μ u| := by
      have htri := abs_sub_abs_le_abs_sub u (T1 n₀ s₀ μ u)
      rw [abs_sub_comm] at htri
      have hηu2 : η ^ 2 / 12 * |u| ^ 3 ≤ |u| / 4 := by
        have : (η * |u|) ^ 2 ≤ 1 / 4 := by nlinarith
        have e : η ^ 2 / 12 * |u| ^ 3 = (η * |u|) ^ 2 / 12 * |u| := by ring
        rw [e]; nlinarith [abs_nonneg u]
      linarith
    have habsu : 0 < |u| := abs_pos.mpr hu0
    calc |(w1' n₀ s₀ μ u - 2 * u) - 2 * (T1 n₀ s₀ μ u - u)| / (2 * |T1 n₀ s₀ μ u|)
        ≤ (η ^ 2 / 2 * |u| ^ 3) / (2 * (3 / 4 * |u|)) :=
          div_le_div₀ (by positivity) hnum (by positivity) (by linarith)
      _ = η ^ 2 * |u| ^ 2 / 3 := by field_simp [habsu.ne']; ring
      _ = η ^ 2 * u ^ 2 / 3 := by rw [sq_abs]

private lemma abs_T1_sub_T1_sub {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 ≤ η) (hR : 0 ≤ R) (hηR : η * R ≤ 1 / 2)
    {u v : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R) :
    |(T1 n₀ s₀ μ u - T1 n₀ s₀ μ v) - (u - v)| ≤ η ^ 2 * R ^ 2 / 3 * |u - v| := by
  let h : ℝ → ℝ := fun t => T1 n₀ s₀ μ t - t
  have hd : ∀ t ∈ Set.Icc (-R) R, HasDerivWithinAt h (T1' n₀ s₀ μ t - 1) (Set.Icc (-R) R) t :=
    fun t ht => ((hasDerivAt_T1 hn hs hμ hη hη0 hηR (abs_le.mpr ht)).sub (hasDerivAt_id t)).hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Icc (-R) R, ‖T1' n₀ s₀ μ t - 1‖ ≤ η ^ 2 * R ^ 2 / 3 := fun t ht => by
    rw [Real.norm_eq_abs]
    have htR : |t| ≤ R := abs_le.mpr ht
    have h1 := abs_T1'_sub hn hs hμ hη hη0 hηR htR
    have ht2 : t ^ 2 ≤ R ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) htR 2
    nlinarith [sq_nonneg η]
  have hmvt := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd (abs_le.mp hv) (abs_le.mp hu)
  have heq : h u - h v = (T1 n₀ s₀ μ u - T1 n₀ s₀ μ v) - (u - v) := by dsimp [h]; ring
  simpa [Real.norm_eq_abs, heq] using hmvt

private lemma norm_Tmap_sub_sub {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 ≤ η) (hR : 0 ≤ R) (hηR : η * R ≤ 1 / 2)
    {x y : Mom 3} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖(Tmap n₀ s₀ μ x - Tmap n₀ s₀ μ y) - (x - y)‖ ≤ η ^ 2 * R ^ 2 / 3 * ‖x - y‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hxa : |x a| ≤ R := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x a : |x a| ≤ ‖x‖).trans hx
  have hya : |y a| ≤ R := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y a : |y a| ≤ ‖y‖).trans hy
  have h1 := abs_T1_sub_T1_sub hn hs hμ hη hη0 hR hηR hxa hya
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, sq_abs] at hsq
  exact hsq

/-- Strictly increasing property of `T₁` on `[-R, R]` when `η R ≤ 1/2`. -/
private lemma T1_strictMonoOn {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 ≤ η) (hR : 0 ≤ R) (hηR : η * R ≤ 1 / 2) :
    StrictMonoOn (T1 n₀ s₀ μ) (Set.Icc (-R) R) := by
  intro u hu v hv huv
  have h1 := abs_T1_sub_T1_sub hn hs hμ hη hη0 hR hηR (abs_le.mpr hu) (abs_le.mpr hv)
  have hηR0 : 0 ≤ η * R := mul_nonneg hη0 hR
  have hη2 : η ^ 2 * R ^ 2 / 3 ≤ 1 / 12 := by
    have : (η * R) ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [show (η * R) ^ 2 = η ^ 2 * R ^ 2 by ring]
  have hlt : 0 < v - u := sub_pos.mpr huv
  have habs : |u - v| = v - u := by rw [abs_sub_comm, abs_of_pos hlt]
  rw [habs, abs_le] at h1
  nlinarith

/-- 3D change-of-variables for the product diffeomorphism `Tmap` on the cube `[-R, R]³`. -/
private lemma lintegral_Tmap_cube {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 ≤ η) (hR : 0 ≤ R) (hηR : η * R ≤ 1 / 2)
    (f : Mom 3 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y in Tmap n₀ s₀ μ '' {x : Mom 3 | ∀ a : Fin 3, x a ∈ Set.Icc (-R) R}, f y) =
      ∫⁻ x in {x : Mom 3 | ∀ a : Fin 3, x a ∈ Set.Icc (-R) R},
        ENNReal.ofReal (∏ a : Fin 3, T1' n₀ s₀ μ (x a)) * f (Tmap n₀ s₀ μ x) := by
  let I : Set ℝ := Set.Icc (-R) R
  let J : Set ℝ := T1 n₀ s₀ μ '' I
  have hmono := T1_strictMonoOn hn hs hμ hη hη0 hR hηR
  have hinj : Set.InjOn (T1 n₀ s₀ μ) I := hmono.injOn
  have hderiv_pos : ∀ u ∈ I, 0 < T1' n₀ s₀ μ u := fun u hu => by
    have h1 := abs_T1'_sub hn hs hμ hη hη0 hηR (abs_le.mpr hu)
    have hu2 : u ^ 2 ≤ R ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) (abs_le.mpr hu) 2
    have hηR0 : 0 ≤ η * R := mul_nonneg hη0 hR
    have hη2 : η ^ 2 * R ^ 2 ≤ 1 / 4 := by nlinarith [show (η * R) ^ 2 = η ^ 2 * R ^ 2 by ring]
    have := (abs_le.mp h1).1
    nlinarith [sq_nonneg η]
  have h1D : ∀ (g : ℝ → ℝ≥0∞),
      (∫⁻ y in J, g y) = ∫⁻ u in I, ENNReal.ofReal (T1' n₀ s₀ μ u) * g (T1 n₀ s₀ μ u) := by
    intro g
    have hc := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
      (fun u hu => (hasDerivAt_T1 hn hs hμ hη hη0 hηR (abs_le.mpr hu)).hasDerivWithinAt) hinj g
    rw [hc]
    refine setLIntegral_congr_fun measurableSet_Icc fun u hu => ?_
    rw [abs_of_pos (hderiv_pos u hu)]
  have hJmeas : MeasurableSet J := by
    have heq : J = Set.Icc (T1 n₀ s₀ μ (-R)) (T1 n₀ s₀ μ R) := by
      ext y; constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hmono.monotoneOn (Set.left_mem_Icc.mpr (by linarith)) hu hu.1,
          hmono.monotoneOn hu (Set.right_mem_Icc.mpr (by linarith)) hu.2⟩
      · intro hy
        have him := intermediate_value_Icc (by linarith : -R ≤ R) (continuous_T1 n₀ s₀ μ).continuousOn hy
        exact him
    rw [heq]; exact measurableSet_Icc
  -- Identify the image of the cube in `Mom 3` with the product of `J`
  have himg : Tmap n₀ s₀ μ '' {x : Mom 3 | ∀ a : Fin 3, x a ∈ I} =
      {y : Mom 3 | ∀ a : Fin 3, y a ∈ J} := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩ a; exact ⟨x a, hx a, rfl⟩
    · intro hy
      choose x hx hxT using hy
      refine ⟨WithLp.toLp 2 x, hx, ?_⟩
      ext a; exact hxT a
  rw [himg]
  -- Pull both sides to `ℝ × (ℝ × ℝ)` via `MeasurePreserving`
  let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))
  have hmp1 : MeasurePreserving (fun p : Mom 3 => (fun a : Fin 3 => p a)) volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hmp2 : MeasurePreserving (fun p : Fin 3 → ℝ => (p 0, (p 1, p 2))) volume volume := by
    have h1 : MeasurePreserving (fun p : Fin 3 → ℝ => (p 0, fun i : Fin 2 => p i.succ)) volume volume := by
      have h0 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
      have heq : (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) : (Fin 3 → ℝ) → ℝ × (Fin 2 → ℝ)) =
          fun p => (p 0, fun i : Fin 2 => p i.succ) := by
        funext p; ext
        · rfl
        · rfl
      rwa [heq] at h0
    have h2 : MeasurePreserving (fun q : ℝ × (Fin 2 → ℝ) => (q.1, (q.2 0, q.2 1))) volume volume :=
      (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
    exact h2.comp h1
  have hmp : MeasurePreserving (fun p : Mom 3 => (p 0, (p 1, p 2))) volume volume := hmp2.comp hmp1
  let mk3 : ℝ × ℝ × ℝ → Mom 3 := fun q => WithLp.toLp 2 ![q.1, q.2.1, q.2.2]
  have hmk_left : ∀ p : Mom 3, mk3 (p 0, (p 1, p 2)) = p := fun p => by
    ext a; fin_cases a <;> rfl
  have hmk_meas : Measurable mk3 := by
    refine (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp (measurable_pi_iff.mpr fun a => ?_)
    fin_cases a
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd
  have hcube_ind : ∀ (S : Set ℝ) (F : Mom 3 → ℝ≥0∞), MeasurableSet S → Measurable F →
      (∫⁻ x in {x : Mom 3 | ∀ a : Fin 3, x a ∈ S}, F x) =
        ∫⁻ x0 in S, ∫⁻ x1 in S, ∫⁻ x2 in S, F (mk3 (x0, (x1, x2))) := by
    intro S F hS hF
    have hset : MeasurableSet {x : Mom 3 | ∀ a : Fin 3, x a ∈ S} := by
      have : {x : Mom 3 | ∀ a : Fin 3, x a ∈ S} = ⋂ a : Fin 3, (fun x : Mom 3 => x a) ⁻¹' S := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun a => (PiLp.continuous_apply 2 _ a).measurable hS
    rw [← lintegral_indicator hset]
    let G : ℝ × ℝ × ℝ → ℝ≥0∞ := (S ×ˢ (S ×ˢ S)).indicator (fun q => F (mk3 q))
    have hG_meas : Measurable G := (hF.comp hmk_meas).indicator (hS.prod (hS.prod hS))
    have hcomp : (fun x : Mom 3 => {x : Mom 3 | ∀ a : Fin 3, x a ∈ S}.indicator F x) =
        fun x => G (x 0, (x 1, x 2)) := by
      funext x
      have hiff : x ∈ {x : Mom 3 | ∀ a : Fin 3, x a ∈ S} ↔ (x 0, (x 1, x 2)) ∈ S ×ˢ (S ×ˢ S) := by
        constructor
        · intro h; exact ⟨h 0, h 1, h 2⟩
        · rintro ⟨h0, h1, h2⟩ a; fin_cases a <;> assumption
      by_cases h : x ∈ {x : Mom 3 | ∀ a : Fin 3, x a ∈ S}
      · rw [Set.indicator_of_mem h]
        dsimp only [G]
        rw [Set.indicator_of_mem (hiff.mp h), hmk_left]
      · rw [Set.indicator_of_notMem h]
        dsimp only [G]
        rw [Set.indicator_of_notMem (mt hiff.mpr h)]
    rw [hcomp, ← lintegral_map hG_meas hmp.measurable, hmp.map_eq]
    rw [Measure.volume_eq_prod, lintegral_prod _ hG_meas.aemeasurable]
    have hstep1 : ∀ x0 : ℝ,
        (∫⁻ q : ℝ × ℝ, G (x0, q)) =
          S.indicator (fun x0 => ∫⁻ x1 in S, ∫⁻ x2 in S, F (mk3 (x0, (x1, x2)))) x0 := by
      intro x0
      by_cases hx0 : x0 ∈ S
      · rw [Set.indicator_of_mem hx0, Measure.volume_eq_prod]
        have hmeas_inner : Measurable fun q : ℝ × ℝ => (S ×ˢ S).indicator (fun p : ℝ × ℝ => F (mk3 (x0, p))) q :=
          (hF.comp (hmk_meas.comp (measurable_const.prodMk measurable_id))).indicator (hS.prod hS)
        have heq_inner : (fun q : ℝ × ℝ => G (x0, q)) =
            fun q => (S ×ˢ S).indicator (fun p : ℝ × ℝ => F (mk3 (x0, p))) q := by
          funext q; dsimp [G]
          by_cases hq : q ∈ S ×ˢ S
          · rw [Set.indicator_of_mem (Set.mk_mem_prod hx0 hq), Set.indicator_of_mem hq]
          · rw [Set.indicator_of_notMem (fun h => hq h.2), Set.indicator_of_notMem hq]
        rw [heq_inner, lintegral_prod _ hmeas_inner.aemeasurable]
        rw [← lintegral_indicator hS]
        refine lintegral_congr fun x1 => ?_
        by_cases hx1 : x1 ∈ S
        · rw [Set.indicator_of_mem hx1, ← lintegral_indicator hS]
          refine lintegral_congr fun x2 => ?_
          by_cases hx2 : x2 ∈ S
          · rw [Set.indicator_of_mem (Set.mk_mem_prod hx1 hx2), Set.indicator_of_mem hx2]
          · rw [Set.indicator_of_notMem (fun h => hx2 h.2), Set.indicator_of_notMem hx2]
        · rw [Set.indicator_of_notMem hx1]
          have : (fun x2 : ℝ => (S ×ˢ S).indicator (fun p : ℝ × ℝ => F (mk3 (x0, p))) (x1, x2)) = fun _ => 0 := by
            funext x2
            exact Set.indicator_of_notMem (f := fun p : ℝ × ℝ => F (mk3 (x0, p)))
              (fun (h : (x1, x2) ∈ S ×ˢ S) => hx1 h.1)
          rw [this, lintegral_zero]
      · rw [Set.indicator_of_notMem hx0]
        have : (fun q : ℝ × ℝ => G (x0, q)) = fun _ => 0 := by
          funext q
          dsimp only [G]
          exact Set.indicator_of_notMem (f := fun p : ℝ × ℝ × ℝ => F (mk3 p))
            (fun (h : (x0, q) ∈ S ×ˢ (S ×ˢ S)) => hx0 h.1)
        rw [this, lintegral_zero]
    simp_rw [hstep1]
    exact lintegral_indicator hS _
  -- Measurability of the Jacobian integrand
  have hT1'_meas : Measurable (T1' n₀ s₀ μ) := by
    unfold T1'
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    have hw1'_cont : Continuous (w1' n₀ s₀ μ) := by
      have : w1' n₀ s₀ μ = fun t => ∑ z ∈ scaleSet n₀ s₀,
          scaleC n₀ s₀ z.1 * (2 * Real.sin ((z.2 : ℝ) * Real.sqrt μ * t) / ((z.2 : ℝ) * Real.sqrt μ)) :=
        funext fun t => scaleAvg_eq n₀ s₀ _
      rw [this]
      exact continuous_finsetSum _ fun z _ => continuous_const.mul <|
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).div_const _
    exact hw1'_cont.measurable.div (measurable_const.mul (continuous_T1 n₀ s₀ μ).measurable)
  have hjac_meas : Measurable fun x : Mom 3 =>
      ENNReal.ofReal (∏ a : Fin 3, T1' n₀ s₀ μ (x a)) * f (Tmap n₀ s₀ μ x) := by
    have hp : Measurable fun x : Mom 3 => ∏ a : Fin 3, T1' n₀ s₀ μ (x a) :=
      Finset.measurable_prod _ fun a _ => hT1'_meas.comp (PiLp.continuous_apply 2 _ a).measurable
    exact hp.ennreal_ofReal.mul (hf.comp (continuous_Tmap n₀ s₀ μ).measurable)
  rw [hcube_ind J f hJmeas hf, hcube_ind I _ measurableSet_Icc hjac_meas]
  -- Apply `h1D` three times!
  rw [h1D]
  refine setLIntegral_congr_fun measurableSet_Icc fun x0 hx0 => ?_
  rw [h1D, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Icc fun x1 hx1 => ?_
  rw [h1D, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Icc fun x2 hx2 => ?_
  have hmkT : mk3 (T1 n₀ s₀ μ x0, (T1 n₀ s₀ μ x1, T1 n₀ s₀ μ x2)) = Tmap n₀ s₀ μ (mk3 (x0, (x1, x2))) := by
    ext a; fin_cases a <;> rfl
  rw [hmkT, Fin.prod_univ_three]
  have h0 := (hderiv_pos x0 hx0).le
  have h1 := (hderiv_pos x1 hx1).le
  have h2 := (hderiv_pos x2 hx2).le
  have he : (mk3 (x0, (x1, x2)) 0, mk3 (x0, (x1, x2)) 1, mk3 (x0, (x1, x2)) 2) = (x0, x1, x2) := rfl
  change ENNReal.ofReal (T1' n₀ s₀ μ x0) *
      (ENNReal.ofReal (T1' n₀ s₀ μ x1) *
        (ENNReal.ofReal (T1' n₀ s₀ μ x2) * f (Tmap n₀ s₀ μ (mk3 (x0, (x1, x2)))))) =
    ENNReal.ofReal (T1' n₀ s₀ μ x0 * T1' n₀ s₀ μ x1 * T1' n₀ s₀ μ x2) * f (Tmap n₀ s₀ μ (mk3 (x0, (x1, x2))))
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (mul_nonneg h0 h1)]

/-- The remainder map `S(t) = q(t) - j(T(tx μ t))` in `EuclideanSpace ℝ (ScaleIdx n₀ s₀)`. -/
private def Smap (n₀ s₀ : ℕ) (μ : ℝ) (t : TorMom 3) : EuclideanSpace ℝ (ScaleIdx n₀ s₀) :=
  scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (Tmap n₀ s₀ μ (tx μ t))

private lemma norm_Smap_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 ≤ η) (hηR : η * R ≤ 1 / 2)
    (t : TorMom 3) (ht : ‖tx μ t‖ ≤ R) :
    ‖Smap n₀ s₀ μ t‖ ≤ 3 * η * ‖tx μ t‖ ^ 2 := by
  have hsplit : Smap n₀ s₀ μ t =
      (scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (tx μ t)) +
        scaleJ n₀ s₀ (tx μ t - Tmap n₀ s₀ μ (tx μ t)) := by
    unfold Smap; rw [map_sub]; abel
  rw [hsplit]
  have h1 : ‖scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (tx μ t)‖ ≤ 2 * η * ‖tx μ t‖ ^ 2 := by
    -- Direct proof mirroring `Weight.momentum_map`
    refine le_of_sq_le_sq ?_ (by positivity)
    change ‖scaleVec n₀ s₀ (scaleG μ t) - scaleVec n₀ s₀ fun a _ => Complex.I * ((tx μ t) a : ℂ)‖ ^ 2 ≤ _
    rw [scaleVec_sub, norm_scaleVec]
    have ha : ∀ a : Fin 3, ∑ z ∈ scaleSet n₀ s₀,
        scaleC n₀ s₀ z.1 * ‖scaleG μ t a z - Complex.I * ((tx μ t) a : ℂ)‖ ^ 2 ≤
        (2 * η * tx μ t a ^ 2) ^ 2 := by
      intro a
      refine le_trans ?_ (scaleAvg_const hn hs ((2 * η * tx μ t a ^ 2) ^ 2)).le
      rw [scaleAvg_eq]
      refine Finset.sum_le_sum fun z hz =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (scaleC_nonneg _ _ _)
      obtain ⟨hz1, hz2⟩ := mem_scaleSet hs hz
      set σ : ℝ := z.2 * Real.sqrt μ
      have hσ0 : 0 < σ := mul_pos (by exact_mod_cast hz1) (Real.sqrt_pos.mpr hμ)
      have hσ1 : σ ≤ η := by
        have h2 : (z.2 : ℝ) ≤ (2 : ℝ) ^ n₀ * s₀ := by exact_mod_cast hz2
        calc σ = Real.sqrt μ * (z.2 : ℝ) := by dsimp [σ]; ring
          _ ≤ Real.sqrt μ * ((2 : ℝ) ^ n₀ * s₀) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
          _ ≤ η := hη
      have h2 : scaleG μ t a z - Complex.I * ((tx μ t) a : ℂ) =
          (Complex.exp (Complex.I * ((σ * tx μ t a : ℝ) : ℂ)) - 1 - Complex.I * ((σ * tx μ t a : ℝ) : ℂ)) / (σ : ℂ) := by
        rw [scaleG, mFourier_step hμ t z.2 a]
        have hσeq : (z.2 : ℝ) * Real.sqrt μ = σ := rfl
        rw [hσeq]
        have : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ0.ne'
        push_cast; field_simp
      rw [h2, norm_div, Complex.norm_real, Real.norm_of_nonneg hσ0.le, div_le_iff₀ hσ0]
      refine (exp_sub_le _).trans ?_
      have h3 : σ * (σ * tx μ t a ^ 2) ≤ η * (σ * tx μ t a ^ 2) := mul_le_mul_of_nonneg_right hσ1 (by positivity)
      calc 2 * (σ * tx μ t a) ^ 2 = 2 * (σ * (σ * tx μ t a ^ 2)) := by ring
        _ ≤ 2 * (η * (σ * tx μ t a ^ 2)) := by linarith
        _ = _ := by ring
    refine (Finset.sum_le_sum fun a _ => ha a).trans ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    have e : ∀ x y z : ℝ, (2 * η * x ^ 2) ^ 2 + (2 * η * y ^ 2) ^ 2 + (2 * η * z ^ 2) ^ 2 ≤
        (2 * η * (x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 := fun x y z => by
      have : 0 ≤ 8 * η ^ 2 * (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2) := by positivity
      linarith [show (2 * η * (x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 =
        (2 * η * x ^ 2) ^ 2 + (2 * η * y ^ 2) ^ 2 + (2 * η * z ^ 2) ^ 2 +
        8 * η ^ 2 * (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2) by ring]
    exact e _ _ _
  have h2 : ‖scaleJ n₀ s₀ (tx μ t - Tmap n₀ s₀ μ (tx μ t))‖ ≤ η * ‖tx μ t‖ ^ 2 := by
    rw [norm_scaleJ hn hs]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow]
    have hsum : ∑ a : Fin 3, (tx μ t a - T1 n₀ s₀ μ (tx μ t a)) ^ 2 ≤
        ∑ a : Fin 3, (η * tx μ t a ^ 2) ^ 2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      have hxa : |tx μ t a| ≤ R :=
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (tx μ t) a : |tx μ t a| ≤ ‖tx μ t‖).trans ht
      have hsub := abs_T1_sub hn hs hμ hη hη0 hηR hxa
      rw [abs_sub_comm] at hsub
      have hηa : η * |tx μ t a| ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hxa hη0).trans hηR
      have hle : |tx μ t a - T1 n₀ s₀ μ (tx μ t a)| ≤ η * tx μ t a ^ 2 := by
        calc |tx μ t a - T1 n₀ s₀ μ (tx μ t a)|
            ≤ η ^ 2 / 12 * |tx μ t a| ^ 3 := hsub
          _ = (η * |tx μ t a|) / 12 * (η * |tx μ t a| ^ 2) := by ring
          _ ≤ (1 / 2) / 12 * (η * |tx μ t a| ^ 2) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ η * |tx μ t a| ^ 2 := by nlinarith [show 0 ≤ η * |tx μ t a| ^ 2 by positivity]
          _ = η * tx μ t a ^ 2 := by rw [sq_abs]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
      rwa [sq_abs] at hsq
    refine hsum.trans ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    have : 0 ≤ 2 * η ^ 2 * (tx μ t 0 ^ 2 * tx μ t 1 ^ 2 + tx μ t 0 ^ 2 * tx μ t 2 ^ 2 +
        tx μ t 1 ^ 2 * tx μ t 2 ^ 2) := by positivity
    nlinarith [show (η * (tx μ t 0 ^ 2 + tx μ t 1 ^ 2 + tx μ t 2 ^ 2)) ^ 2 =
      (η * tx μ t 0 ^ 2) ^ 2 + (η * tx μ t 1 ^ 2) ^ 2 + (η * tx μ t 2 ^ 2) ^ 2 +
      2 * η ^ 2 * (tx μ t 0 ^ 2 * tx μ t 1 ^ 2 + tx μ t 0 ^ 2 * tx μ t 2 ^ 2 +
        tx μ t 1 ^ 2 * tx μ t 2 ^ 2) by ring]
  exact (norm_add_le _ _).trans (by linarith)

private lemma norm_Smap_sub_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 ≤ η) (hR : 0 ≤ R) (hηR : η * R ≤ 1 / 2)
    (t t' : TorMom 3) (ht : ‖tx μ t‖ ≤ R) (ht' : ‖tx μ t'‖ ≤ R) :
    ‖Smap n₀ s₀ μ t - Smap n₀ s₀ μ t'‖ ≤ 2 * η * R * ‖tx μ t - tx μ t'‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have hvec : Smap n₀ s₀ μ t - Smap n₀ s₀ μ t' =
      scaleVec n₀ s₀ fun a z =>
        (scaleG μ t a z - Complex.I * (T1 n₀ s₀ μ (tx μ t a) : ℂ)) -
        (scaleG μ t' a z - Complex.I * (T1 n₀ s₀ μ (tx μ t' a) : ℂ)) := by
    unfold Smap
    change (scaleVec n₀ s₀ (scaleG μ t) - scaleVec n₀ s₀ fun a _ => Complex.I * (T1 n₀ s₀ μ (tx μ t a) : ℂ)) -
      (scaleVec n₀ s₀ (scaleG μ t') - scaleVec n₀ s₀ fun a _ => Complex.I * (T1 n₀ s₀ μ (tx μ t' a) : ℂ)) = _
    rw [scaleVec_sub, scaleVec_sub, scaleVec_sub]
  rw [hvec, norm_scaleVec, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  refine le_trans ?_ (scaleAvg_const hn hs ((2 * η * R) ^ 2 * (tx μ t a - tx μ t' a) ^ 2)).le
  rw [scaleAvg_eq]
  refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (scaleC_nonneg _ _ _)
  obtain ⟨hz1, hz2⟩ := mem_scaleSet hs hz
  set σ : ℝ := (z.2 : ℝ) * Real.sqrt μ
  have hσ : 0 < σ := mul_pos (by exact_mod_cast hz1) (Real.sqrt_pos.mpr hμ)
  have hση : σ ≤ η := by
    have h2 : (z.2 : ℝ) ≤ (2 : ℝ) ^ n₀ * s₀ := by exact_mod_cast hz2
    calc σ = Real.sqrt μ * (z.2 : ℝ) := by dsimp [σ]; ring
      _ ≤ Real.sqrt μ * ((2 : ℝ) ^ n₀ * s₀) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ ≤ η := hη
  have hu : |tx μ t a| ≤ R :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (tx μ t) a : |tx μ t a| ≤ ‖tx μ t‖).trans ht
  have hv : |tx μ t' a| ≤ R :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (tx μ t') a : |tx μ t' a| ≤ ‖tx μ t'‖).trans ht'
  -- Express real and imaginary parts of `scaleG - I * T1`
  have hre : ∀ s : TorMom 3, (scaleG μ s a z - Complex.I * (T1 n₀ s₀ μ (tx μ s a) : ℂ)).re =
      (Real.cos (σ * tx μ s a) - 1) / σ := fun s => by
    rw [scaleG, mFourier_step hμ s z.2 a]
    have hσeq : (z.2 : ℝ) * Real.sqrt μ = σ := rfl
    rw [hσeq, show Complex.I * ((σ * tx μ s a : ℝ) : ℂ) = ((σ * tx μ s a : ℝ) : ℂ) * Complex.I by ring]
    rw [Complex.sub_re, Complex.div_ofReal_re, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
    simp
  have him : ∀ s : TorMom 3, (scaleG μ s a z - Complex.I * (T1 n₀ s₀ μ (tx μ s a) : ℂ)).im =
      Real.sin (σ * tx μ s a) / σ - T1 n₀ s₀ μ (tx μ s a) := fun s => by
    rw [scaleG, mFourier_step hμ s z.2 a]
    have hσeq : (z.2 : ℝ) * Real.sqrt μ = σ := rfl
    rw [hσeq, show Complex.I * ((σ * tx μ s a : ℝ) : ℂ) = ((σ * tx μ s a : ℝ) : ℂ) * Complex.I by ring]
    rw [Complex.sub_im, Complex.div_ofReal_im, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im]
    simp
  -- MVT for real part: derivative is `-sin(σ u)` with `|-sin(σ u)| ≤ η R`
  have hre_diff : |(Real.cos (σ * tx μ t a) - 1) / σ - (Real.cos (σ * tx μ t' a) - 1) / σ| ≤
      η * R * |tx μ t a - tx μ t' a| := by
    let f1 : ℝ → ℝ := fun x => (Real.cos (σ * x) - 1) / σ
    have hd1 : ∀ x ∈ Set.Icc (-R) R, HasDerivWithinAt f1 (-Real.sin (σ * x)) (Set.Icc (-R) R) x := fun x _ => by
      have hlin : HasDerivAt (fun y : ℝ => σ * y) σ x := by simpa using (hasDerivAt_id x).const_mul σ
      have hcos0 : HasDerivAt (fun y : ℝ => Real.cos (σ * y)) (-Real.sin (σ * x) * σ) x :=
        (Real.hasDerivAt_cos (σ * x)).comp x hlin
      have hcos : HasDerivAt (fun y : ℝ => Real.cos (σ * y) - 1) (-Real.sin (σ * x) * σ) x := by
        simpa using hcos0.fun_sub (hasDerivAt_const x (1 : ℝ))
      have hd0 := hcos.div_const σ
      have heq : -Real.sin (σ * x) * σ / σ = -Real.sin (σ * x) := by field_simp [hσ.ne']
      rw [heq] at hd0
      exact hd0.hasDerivWithinAt
    have hb1 : ∀ x ∈ Set.Icc (-R) R, ‖-Real.sin (σ * x)‖ ≤ η * R := fun x hx => by
      rw [Real.norm_eq_abs, abs_neg]
      calc |Real.sin (σ * x)| ≤ |σ * x| := Real.abs_sin_le_abs
        _ = σ * |x| := by rw [abs_mul, abs_of_pos hσ]
        _ ≤ η * R := mul_le_mul hση (abs_le.mpr hx) (abs_nonneg x) hη0
    simpa [Real.norm_eq_abs, f1] using
      (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le hd1 hb1 (abs_le.mp hv) (abs_le.mp hu)
  -- MVT for imag part: derivative is `cos(σ u) - T1'(u)` with `|cos(σ u) - T1'(u)| ≤ η R`
  have him_diff : |(Real.sin (σ * tx μ t a) / σ - T1 n₀ s₀ μ (tx μ t a)) -
      (Real.sin (σ * tx μ t' a) / σ - T1 n₀ s₀ μ (tx μ t' a))| ≤
      η * R * |tx μ t a - tx μ t' a| := by
    let f2 : ℝ → ℝ := fun x => Real.sin (σ * x) / σ - T1 n₀ s₀ μ x
    have hd2 : ∀ x ∈ Set.Icc (-R) R, HasDerivWithinAt f2 (Real.cos (σ * x) - T1' n₀ s₀ μ x) (Set.Icc (-R) R) x :=
      fun x hx => by
        have hlin : HasDerivAt (fun y : ℝ => σ * y) σ x := by simpa using (hasDerivAt_id x).const_mul σ
        have hsin0 : HasDerivAt (fun y : ℝ => Real.sin (σ * y)) (Real.cos (σ * x) * σ) x :=
          (Real.hasDerivAt_sin (σ * x)).comp x hlin
        have hsin1 := hsin0.div_const σ
        have heq : Real.cos (σ * x) * σ / σ = Real.cos (σ * x) := by field_simp [hσ.ne']
        rw [heq] at hsin1
        exact (hsin1.fun_sub (hasDerivAt_T1 hn hs hμ hη hη0 hηR (abs_le.mpr hx))).hasDerivWithinAt
    have hb2 : ∀ x ∈ Set.Icc (-R) R, ‖Real.cos (σ * x) - T1' n₀ s₀ μ x‖ ≤ η * R := fun x hx => by
      rw [Real.norm_eq_abs]
      have hxR : |x| ≤ R := abs_le.mpr hx
      have hx2 : x ^ 2 ≤ R ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hxR 2
      have hc := abs_cos_sub_one_le (σ * x)
      rw [mul_pow] at hc
      have hT := abs_T1'_sub hn hs hμ hη hη0 hηR hxR
      have htri : |Real.cos (σ * x) - T1' n₀ s₀ μ x| ≤ |Real.cos (σ * x) - 1| + |T1' n₀ s₀ μ x - 1| := by
        have : Real.cos (σ * x) - T1' n₀ s₀ μ x = (Real.cos (σ * x) - 1) - (T1' n₀ s₀ μ x - 1) := by ring
        rw [this]; exact abs_sub _ _
      have hσ2 : σ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hσ.le hση 2
      have h1 : σ ^ 2 * x ^ 2 / 2 + η ^ 2 * x ^ 2 / 3 ≤ η ^ 2 * R ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hσ2 (sq_nonneg x), sq_nonneg η]
      have h2 : η ^ 2 * R ^ 2 ≤ η * R := by
        have e : η ^ 2 * R ^ 2 = (η * R) * (η * R) := by ring
        rw [e]; nlinarith [mul_nonneg hη0 hR]
      linarith
    simpa [Real.norm_eq_abs, f2] using
      (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le hd2 hb2 (abs_le.mp hv) (abs_le.mp hu)
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre, hre, him, him]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hre_diff 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) him_diff 2
  rw [sq_abs, mul_pow, sq_abs] at h1 h2
  nlinarith [sq_nonneg (η * R * (tx μ t a - tx μ t' a))]

/-! ## Section 5: Lattice shell measure bound (Lemma 11.2) and layer-cake corollary -/

/-- Rescaled 3D dispersion `W₃(x) = ∑_a w₁(x_a)` on `Mom 3`. -/
private def W3 (n₀ s₀ : ℕ) (μ : ℝ) (x : Mom 3) : ℝ :=
  ∑ a : Fin 3, w1 n₀ s₀ μ (x a)

private lemma W3_tx_eq_wS {n₀ s₀ : ℕ} {μ : ℝ} (hμ : 0 < μ) (t : TorMom 3) :
    W3 n₀ s₀ μ (tx μ t) = wS n₀ s₀ μ t :=
  (wS_eq_sum_w1 hμ t).symm

private lemma continuous_W3 (n₀ s₀ : ℕ) (μ : ℝ) : Continuous (W3 n₀ s₀ μ) :=
  continuous_finsetSum _ fun a _ => (continuous_w1 n₀ s₀ μ).comp (PiLp.continuous_apply 2 _ a)

/-- 1D second-derivative lower bound for convex combinations on `[-M, M]`. -/
private lemma convex_combo_lower_of_deriv2_ge {f f' f'' : ℝ → ℝ} {M c : ℝ}
    (hd1 : ∀ x ∈ Set.Icc (-M) M, HasDerivAt f (f' x) x)
    (hd2 : ∀ x ∈ Set.Icc (-M) M, HasDerivAt f' (f'' x) x)
    (hge : ∀ x ∈ Set.Icc (-M) M, c ≤ f'' x)
    {u v l : ℝ} (hu : u ∈ Set.Icc (-M) M) (hv : v ∈ Set.Icc (-M) M) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    c / 2 * l * (1 - l) * (u - v) ^ 2 ≤ (1 - l) * f u + l * f v - f ((1 - l) * u + l * v) := by
  set w := (1 - l) * u + l * v
  have hw : w ∈ Set.Icc (-M) M := by
    constructor <;> nlinarith [hu.1, hu.2, hv.1, hv.2]
  have hphi : ∀ x ∈ Set.Icc (-M) M, c / 2 * (x - w) ^ 2 ≤ f x - f w - f' w * (x - w) := by
    intro x hx
    let φ : ℝ → ℝ := fun t => f t - f w - f' w * (t - w) - c / 2 * (t - w) ^ 2
    let φ' : ℝ → ℝ := fun t => f' t - f' w - c * (t - w)
    have hφ1 : ∀ t ∈ Set.Icc (-M) M, HasDerivAt φ (φ' t) t := fun t ht => by
      have ha : HasDerivAt (fun s : ℝ => f s - f w) (f' t) t := by
        simpa using (hd1 t ht).fun_sub (hasDerivAt_const t (f w))
      have hb : HasDerivAt (fun s : ℝ => f' w * (s - w)) (f' w) t := by
        have hlin : HasDerivAt (fun s : ℝ => s - w) 1 t := by
          simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_const t w)
        simpa using hlin.const_mul (f' w)
      have hc' : HasDerivAt (fun s : ℝ => c / 2 * (s - w) ^ 2) (c * (t - w)) t := by
        have hlin : HasDerivAt (fun s : ℝ => s - w) 1 t := by
          simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_const t w)
        have hsq : HasDerivAt (fun s : ℝ => (s - w) ^ 2) (2 * (t - w)) t := by
          simpa using hlin.fun_pow 2
        have hm := hsq.const_mul (c / 2)
        have heq : c / 2 * (2 * (t - w)) = c * (t - w) := by ring
        rwa [heq] at hm
      exact (ha.fun_sub hb).fun_sub hc'
    have hφ2 : ∀ t ∈ Set.Icc (-M) M, HasDerivAt φ' (f'' t - c) t := fun t ht => by
      have ha : HasDerivAt (fun s : ℝ => f' s - f' w) (f'' t) t := by
        simpa using (hd2 t ht).fun_sub (hasDerivAt_const t (f' w))
      have hb : HasDerivAt (fun s : ℝ => c * (s - w)) c t := by
        have hlin : HasDerivAt (fun s : ℝ => s - w) 1 t := by
          simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_const t w)
        simpa using hlin.const_mul c
      exact ha.fun_sub hb
    have hφ'_mono : MonotoneOn φ' (Set.Icc (-M) M) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (-M) M) ?_ ?_ ?_
      · exact fun t ht => (hφ2 t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hφ2 t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hφ2 t (interior_subset ht)).deriv]
        linarith [hge t (interior_subset ht)]
    have hφ'w : φ' w = 0 := by dsimp [φ']; ring
    have hφw : φ w = 0 := by dsimp [φ]; ring
    rcases le_total w x with hwx | hxw
    · have hsub : Set.Icc w x ⊆ Set.Icc (-M) M := Set.Icc_subset_Icc hw.1 hx.2
      have hmono : MonotoneOn φ (Set.Icc w x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc w x) ?_ ?_ ?_
        · exact fun t ht => (hφ1 t (hsub ht)).continuousAt.continuousWithinAt
        · exact fun t ht => (hφ1 t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt
        · intro t ht
          have htI : t ∈ Set.Icc w x := interior_subset ht
          rw [(hφ1 t (hsub htI)).deriv]
          have := hφ'_mono hw (hsub htI) htI.1
          linarith
      have h0 := hmono (Set.left_mem_Icc.mpr hwx) (Set.right_mem_Icc.mpr hwx) hwx
      dsimp [φ] at h0; linarith
    · have hsub : Set.Icc x w ⊆ Set.Icc (-M) M := Set.Icc_subset_Icc hx.1 hw.2
      have hanti : AntitoneOn φ (Set.Icc x w) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x w) ?_ ?_ ?_
        · exact fun t ht => (hφ1 t (hsub ht)).continuousAt.continuousWithinAt
        · exact fun t ht => (hφ1 t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt
        · intro t ht
          have htI : t ∈ Set.Icc x w := interior_subset ht
          rw [(hφ1 t (hsub htI)).deriv]
          have := hφ'_mono (hsub htI) hw htI.2
          linarith
      have h0 := hanti (Set.left_mem_Icc.mpr hxw) (Set.right_mem_Icc.mpr hxw) hxw
      dsimp [φ] at h0; linarith
  have h1 := mul_le_mul_of_nonneg_left (hphi u hu) (sub_nonneg.mpr hl1)
  have h2 := mul_le_mul_of_nonneg_left (hphi v hv) hl0
  have hid1 : (1 - l) * (u - w) + l * (v - w) = 0 := by dsimp [w]; ring
  have hid2 : (1 - l) * (u - w) ^ 2 + l * (v - w) ^ 2 = l * (1 - l) * (u - v) ^ 2 := by dsimp [w]; ring
  nlinarith only [h1, h2, hid1, hid2]

/-- 1D second-derivative upper bound on the Jensen defect on `[-M, M]`. -/
private lemma convex_combo_abs_le_of_deriv2_le {f f' f'' : ℝ → ℝ} {M B : ℝ}
    (hd1 : ∀ x ∈ Set.Icc (-M) M, HasDerivAt f (f' x) x)
    (hd2 : ∀ x ∈ Set.Icc (-M) M, HasDerivAt f' (f'' x) x)
    (hle : ∀ x ∈ Set.Icc (-M) M, |f'' x| ≤ B)
    {u v l : ℝ} (hu : u ∈ Set.Icc (-M) M) (hv : v ∈ Set.Icc (-M) M) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    |(1 - l) * f u + l * f v - f ((1 - l) * u + l * v)| ≤ B / 2 * l * (1 - l) * (u - v) ^ 2 := by
  have hlo := convex_combo_lower_of_deriv2_ge hd1 hd2
    (fun x hx => (abs_le.mp (hle x hx)).1) hu hv hl0 hl1
  have hhi := convex_combo_lower_of_deriv2_ge
    (f := fun x => -f x) (f' := fun x => -f' x) (f'' := fun x => -f'' x) (c := -B)
    (fun x hx => (hd1 x hx).neg) (fun x hx => (hd2 x hx).neg)
    (fun x hx => by linarith [(abs_le.mp (hle x hx)).2]) hu hv hl0 hl1
  rw [abs_le]
  constructor <;> linarith

/-- Any subset of `ℝ` of diameter `≤ L` has Lebesgue measure `≤ ENNReal.ofReal L`. -/
private lemma volume_le_of_diam_le {A : Set ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, x - y ≤ L) :
    (volume : Measure ℝ) A ≤ ENNReal.ofReal L := by
  by_cases hne : A.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hsub : A ⊆ Set.Icc (sInf A) (sInf A + L) := by
      have hbdd : BddBelow A := ⟨x₀ - L, fun y hy => by linarith [hdiam x₀ hx₀ y hy]⟩
      intro x hx
      refine ⟨csInf_le hbdd hx, ?_⟩
      have hle : x - L ≤ sInf A := le_csInf ⟨x₀, hx₀⟩ fun y hy => by linarith [hdiam x hx y hy]
      linarith
    exact (measure_mono hsub).trans (by rw [Real.volume_Icc]; simp)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact bot_le

/-- Area of a thin level-set `{w ∈ D | |G w - 1| ≤ t}` for a `1/4`-strongly convex continuous
function `G` on the closed disk `D = {w | w.1² + w.2² ≤ R²}` in `ℝ × ℝ`. -/
private lemma area_level_set_of_strongly_convex {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    (G : ℝ × ℝ → ℝ) (hG_cont : ContinuousOn G {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ R ^ 2})
    (hG_sc : ∀ w₁ ∈ {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ R ^ 2},
      ∀ w₂ ∈ {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ R ^ 2}, ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
        1 / 4 * l * (1 - l) * ((w₁.1 - w₂.1) ^ 2 + (w₁.2 - w₂.2) ^ 2) ≤
          (1 - l) * G w₁ + l * G w₂ - G ((1 - l) • w₁ + l • w₂)) :
    (volume : Measure (ℝ × ℝ)) {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ R ^ 2 ∧ |G w - 1| ≤ t} ≤
      ENNReal.ofReal (16 * Real.pi * t) := by
  let D : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ R ^ 2}
  have hD_compact : IsCompact D := by
    have hcl : IsClosed D := isClosed_le (by fun_prop) continuous_const
    have hbd : D ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
      intro w hw
      change w.1 ^ 2 + w.2 ^ 2 ≤ R ^ 2 at hw
      have h1 : w.1 ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg w.2]
      have h2 : w.2 ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg w.1]
      exact ⟨abs_le.mp (le_of_sq_le_sq (by rwa [sq_abs]) hR.le),
        abs_le.mp (le_of_sq_le_sq (by rwa [sq_abs]) hR.le)⟩
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hbd
  have hD_ne : D.Nonempty := ⟨(0, 0), by dsimp [D]; nlinarith⟩
  obtain ⟨a, haD, ha_min⟩ := hD_compact.exists_isMinOn hD_ne hG_cont
  -- Translate by `a` and switch to polar coordinates
  let E : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ R ^ 2 ∧ |G w - 1| ≤ t}
  let E' : Set (ℝ × ℝ) := {v : ℝ × ℝ | a + v ∈ E}
  have hvol_eq : (volume : Measure (ℝ × ℝ)) E = (volume : Measure (ℝ × ℝ)) E' := by
    have hpre : E' = (fun v : ℝ × ℝ => a + v) ⁻¹' E := rfl
    rw [hpre, measure_preimage_add]
  rw [hvol_eq]
  -- Evaluate via polarCoord: `∫⁻ v, E'.indicator 1 v = ∫⁻ φ in Ioo (-π) π, ∫⁻ r in Ioi 0, r * 1_{r e_φ ∈ E'}`
  have hE'_meas : MeasurableSet E' := by
    have hE_closed : IsClosed E := by
      have h1 : IsClosed D := hD_compact.isClosed
      have h2 : E = D ∩ (fun w => |G w - 1|) ⁻¹' Set.Iic t := rfl
      -- Since G is continuous on closed D, E is closed
      have hsub : IsClosed {x : ↥D | |G x.1 - 1| ≤ t} :=
        isClosed_le ((hG_cont.comp_continuous continuous_subtype_val (fun x => x.2)).sub continuous_const |>.abs)
          continuous_const
      have hval : E = Subtype.val '' {x : ↥D | |G x.1 - 1| ≤ t} := by
        ext w; constructor
        · intro hw; exact ⟨⟨w, hw.1⟩, hw.2, rfl⟩
        · rintro ⟨⟨w, hw1⟩, hw2, rfl⟩; exact ⟨hw1, hw2⟩
      rw [hval]
      exact hD_compact.isClosed.isClosedMap_subtype_val _ hsub
    exact (hE_closed.preimage (continuous_const.add continuous_id)).measurableSet
  have hpolar : (volume : Measure (ℝ × ℝ)) E' =
      ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi,
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * E'.indicator (fun _ => (1 : ℝ≥0∞)) (r * Real.cos φ, r * Real.sin φ) := by
    rw [← lintegral_indicator_one hE'_meas]
    change (∫⁻ p : ℝ × ℝ, E'.indicator (fun _ => (1 : ℝ≥0∞)) p) = _
    have hc := lintegral_comp_polarCoord_symm (f := E'.indicator (fun _ => (1 : ℝ≥0∞)))
    rw [← hc]
    have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
    rw [htarget, Measure.volume_eq_prod]
    have hm : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal p.1 * E'.indicator (fun _ => (1 : ℝ≥0∞)) (polarCoord.symm p)) := by
      have hc_symm : Continuous (fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) := by fun_prop
      exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
        ((measurable_const.indicator hE'_meas).comp hc_symm.measurable)
    have hswap := setLIntegral_prod_symm (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := fun p : ℝ × ℝ => ENNReal.ofReal p.1 * E'.indicator (fun _ => (1 : ℝ≥0∞)) (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
      (s := Set.Ioi (0 : ℝ)) (t := Set.Ioo (-Real.pi) Real.pi) hm.aemeasurable
    simpa only [smul_eq_mul, polarCoord_symm_apply] using hswap
  rw [hpolar]
  -- For each angle `φ`, substitute `u = r^2` (so `du = 2 r dr`, `r dr = 1/2 du`)!
  have hray : ∀ φ : ℝ,
      (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * E'.indicator (fun _ => (1 : ℝ≥0∞)) (r * Real.cos φ, r * Real.sin φ)) ≤
        ENNReal.ofReal (8 * t) := by
    intro φ
    let Aφ : Set ℝ := {u : ℝ | 0 < u ∧ (Real.sqrt u * Real.cos φ, Real.sqrt u * Real.sin φ) ∈ E'}
    have hdiam : ∀ u₁ ∈ Aφ, ∀ u₂ ∈ Aφ, u₂ - u₁ ≤ 16 * t := by
      intro u₁ hu₁ u₂ hu₂
      rcases le_total u₂ u₁ with hle | hle
      · linarith
      · have hu2pos : 0 < u₂ := hu₂.1
        have hr2pos : 0 < Real.sqrt u₂ := Real.sqrt_pos.mpr hu2pos
        have hr1nn : 0 ≤ Real.sqrt u₁ := Real.sqrt_nonneg u₁
        set l := Real.sqrt u₁ / Real.sqrt u₂
        have hl0 : 0 ≤ l := div_nonneg hr1nn hr2pos.le
        have hl1 : l ≤ 1 := (div_le_one hr2pos).mpr (Real.sqrt_le_sqrt hle)
        let w₂ : ℝ × ℝ := a + (Real.sqrt u₂ * Real.cos φ, Real.sqrt u₂ * Real.sin φ)
        let w₁ : ℝ × ℝ := a + (Real.sqrt u₁ * Real.cos φ, Real.sqrt u₁ * Real.sin φ)
        have hw₁E : w₁ ∈ E := hu₁.2
        have hw₂E : w₂ ∈ E := hu₂.2
        have hconv : (1 - l) • a + l • w₂ = w₁ := by
          have hl2 : l * Real.sqrt u₂ = Real.sqrt u₁ := div_mul_cancel₀ _ hr2pos.ne'
          ext
          · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, w₂, w₁]
            have : (1 - l) * a.1 + l * (a.1 + Real.sqrt u₂ * Real.cos φ) =
                a.1 + (l * Real.sqrt u₂) * Real.cos φ := by ring
            rw [this, hl2]
          · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, w₂, w₁]
            have : (1 - l) * a.2 + l * (a.2 + Real.sqrt u₂ * Real.sin φ) =
                a.2 + (l * Real.sqrt u₂) * Real.sin φ := by ring
            rw [this, hl2]
        have hsc := hG_sc a haD w₂ hw₂E.1 l hl0 hl1
        rw [hconv] at hsc
        have hdist : (a.1 - w₂.1) ^ 2 + (a.2 - w₂.2) ^ 2 = u₂ := by
          have h1 : a.1 - w₂.1 = -(Real.sqrt u₂ * Real.cos φ) := by simp [w₂]
          have h2 : a.2 - w₂.2 = -(Real.sqrt u₂ * Real.sin φ) := by simp [w₂]
          rw [h1, h2]
          calc (-(Real.sqrt u₂ * Real.cos φ)) ^ 2 + (-(Real.sqrt u₂ * Real.sin φ)) ^ 2
              = Real.sqrt u₂ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
            _ = u₂ := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.sq_sqrt hu2pos.le]
        rw [hdist] at hsc
        have hmin : G a ≤ G w₁ := ha_min hw₁E.1
        have hdiff_G : G w₂ - G w₁ ≤ 2 * t := by
          have h1 := abs_le.mp hw₁E.2
          have h2 := abs_le.mp hw₂E.2
          linarith
        have hstep : 1 / 4 * l * (1 - l) * u₂ ≤ l * (G w₂ - G w₁) := by nlinarith
        have hpos_l : 0 < l := div_pos (Real.sqrt_pos.mpr hu₁.1) hr2pos
        have hdiv : 1 / 4 * (1 - l) * u₂ ≤ G w₂ - G w₁ := by
          have : l * (1 / 4 * (1 - l) * u₂) ≤ l * (G w₂ - G w₁) := by linarith
          exact le_of_mul_le_mul_left this hpos_l
        have h1ml : (1 - l) * u₂ = Real.sqrt u₂ * (Real.sqrt u₂ - Real.sqrt u₁) := by
          dsimp [l]
          have hsq2 : Real.sqrt u₂ ^ 2 = u₂ := Real.sq_sqrt hu2pos.le
          field_simp [hr2pos.ne']; nlinarith
        have hdiff_u : u₂ - u₁ ≤ 2 * Real.sqrt u₂ * (Real.sqrt u₂ - Real.sqrt u₁) := by
          have hsq1 : Real.sqrt u₁ ^ 2 = u₁ := Real.sq_sqrt hu₁.1.le
          have hsq2 : Real.sqrt u₂ ^ 2 = u₂ := Real.sq_sqrt hu2pos.le
          have hle_r : Real.sqrt u₁ ≤ Real.sqrt u₂ := Real.sqrt_le_sqrt hle
          nlinarith
        linarith
    have hvol_Aφ : (volume : Measure ℝ) Aφ ≤ ENNReal.ofReal (16 * t) :=
      volume_le_of_diam_le (by positivity) fun x hx y hy => hdiam y hy x hx
    -- Change of variables `u = r^2` on `Ioi 0`
    have hcov : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * r) * Aφ.indicator (fun _ => (1 : ℝ≥0∞)) (r ^ 2) =
        ∫⁻ u in Set.Ioi (0 : ℝ), Aφ.indicator (fun _ => (1 : ℝ≥0∞)) u := by
      have himage : (fun r : ℝ => r ^ 2) '' Set.Ioi 0 = Set.Ioi 0 := by
        ext u; constructor
        · rintro ⟨r, hr, rfl⟩; exact pow_pos hr 2
        · intro hu; exact ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩
      have hd : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * r) (Set.Ioi 0) r := fun r _ =>
        (by simpa using (hasDerivAt_id r).fun_pow 2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r).hasDerivWithinAt
      have hinj : Set.InjOn (fun r : ℝ => r ^ 2) (Set.Ioi 0) := fun x hx y hy hxy => by
        have hx0 : 0 < x := hx; have hy0 : 0 < y := hy
        rcases mul_eq_zero.mp (show (x - y) * (x + y) = 0 by nlinarith) with h | h <;> linarith
      have hc := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj
        (Aφ.indicator (fun _ => (1 : ℝ≥0∞)))
      rw [himage] at hc
      rw [hc]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [abs_of_pos (mul_pos two_pos hr)]
    have hmatch : ∀ r ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal r * E'.indicator (fun _ => (1 : ℝ≥0∞)) (r * Real.cos φ, r * Real.sin φ) =
        ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (2 * r) * Aφ.indicator (fun _ => (1 : ℝ≥0∞)) (r ^ 2)) := by
      intro r hr
      have hr0 : 0 < r := hr
      have hhalf : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * r) = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      have hmem : (r * Real.cos φ, r * Real.sin φ) ∈ E' ↔ r ^ 2 ∈ Aφ := by
        dsimp [Aφ]; rw [Real.sqrt_sq hr0.le]; exact ⟨fun h => ⟨pow_pos hr0 2, h⟩, fun h => h.2⟩
      rw [← mul_assoc, hhalf]
      by_cases h : (r * Real.cos φ, r * Real.sin φ) ∈ E'
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mp h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mpr h)]
    calc ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * E'.indicator (fun _ => (1 : ℝ≥0∞)) (r * Real.cos φ, r * Real.sin φ)
        = ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / 2) *
            (ENNReal.ofReal (2 * r) * Aφ.indicator (fun _ => (1 : ℝ≥0∞)) (r ^ 2)) :=
          setLIntegral_congr_fun measurableSet_Ioi hmatch
      _ = ENNReal.ofReal (1 / 2) *
            ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * r) * Aφ.indicator (fun _ => (1 : ℝ≥0∞)) (r ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (1 / 2) * ∫⁻ u in Set.Ioi (0 : ℝ), Aφ.indicator (fun _ => (1 : ℝ≥0∞)) u := by rw [hcov]
      _ ≤ ENNReal.ofReal (1 / 2) * ∫⁻ u : ℝ, Aφ.indicator (fun _ => (1 : ℝ≥0∞)) u :=
          mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le
      _ ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (16 * t) := by
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          have hA_meas : MeasurableSet Aφ := by
            have h1 : Aφ = Set.Ioi 0 ∩ (fun u : ℝ => (Real.sqrt u * Real.cos φ, Real.sqrt u * Real.sin φ)) ⁻¹' E' := rfl
            rw [h1]
            exact measurableSet_Ioi.inter ((by fun_prop : Continuous fun u : ℝ =>
              (Real.sqrt u * Real.cos φ, Real.sqrt u * Real.sin φ)).measurable hE'_meas)
          change (∫⁻ u : ℝ, Aφ.indicator (1 : ℝ → ℝ≥0∞) u) ≤ _
          rw [lintegral_indicator_one hA_meas]
          exact hvol_Aφ
      _ = ENNReal.ofReal (8 * t) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  calc ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi,
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * E'.indicator (fun _ => (1 : ℝ≥0∞)) (r * Real.cos φ, r * Real.sin φ)
      ≤ ∫⁻ _ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (8 * t) :=
        setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun φ _ => hray φ)
    _ = ENNReal.ofReal (8 * t) * ENNReal.ofReal (2 * Real.pi) := by
        rw [setLIntegral_const, Real.volume_Ioo]; congr 2; ring
    _ = ENNReal.ofReal (16 * Real.pi * t) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

private lemma sq_convex_combo (a b τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    ((1 - τ) * a + τ * b) ^ 2 ≤ (1 - τ) * a ^ 2 + τ * b ^ 2 := by
  have h : (1 - τ) * a ^ 2 + τ * b ^ 2 - ((1 - τ) * a + τ * b) ^ 2 = τ * (1 - τ) * (a - b) ^ 2 := by ring
  have hnn : 0 ≤ τ * (1 - τ) * (a - b) ^ 2 := mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg _)
  linarith

/-- Helper bundling the directional derivative, `e₀`-derivative, `u = 0` estimate, and monotonicity
of `h(q) = W₃(L⁻¹ q + K) - W₃(L⁻¹ q)` for Lemma 11.2. -/
private lemma shell_h_props {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R : ℝ}
    (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 < η) (hR : 1 ≤ R)
    (hηR : 1024 * η ^ 2 * R ^ 2 ≤ 1)
    (K : Mom 3) (hK0 : K ≠ 0) (hKR : ‖K‖ ≤ R) (L : Mom 3 ≃ₗᵢ[ℝ] Mom 3)
    (hL : L K = EuclideanSpace.single 0 ‖K‖) :
    let h : Mom 3 → ℝ := fun q => W3 n₀ s₀ μ (L.symm q + K) - W3 n₀ s₀ μ (L.symm q)
    let mk3 : ℝ × (ℝ × ℝ) → Mom 3 := fun q => WithLp.toLp 2 ![q.1, q.2.1, q.2.2]
    let D : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ R ^ 2}
    (∀ (q v : Mom 3), ‖q‖ ≤ 4 * R →
      ∃ d : ℝ, HasDerivAt (fun τ : ℝ => h (q + τ • v)) d 0 ∧
        |d - 2 * inner ℝ K (L.symm v)| ≤ η ^ 2 * (5 * R) ^ 2 * ‖K‖ * ‖v‖) ∧
    (∀ (u : ℝ) (w : ℝ × ℝ), |u| ≤ 3 * R → w ∈ D →
      ∃ d : ℝ, HasDerivAt (fun x : ℝ => h (mk3 (x, w))) d u ∧ 3 / 2 * ‖K‖ ≤ d) ∧
    (∀ w ∈ D, -(R * ‖K‖ / 4) ≤ h (mk3 (0, w)) ∧ h (mk3 (0, w)) ≤ 5 / 4 * R * ‖K‖) ∧
    (∀ w ∈ D, ∀ u₁ u₂ : ℝ, |u₁| ≤ 3 * R → |u₂| ≤ 3 * R → u₁ ≤ u₂ →
      3 / 2 * ‖K‖ * (u₂ - u₁) ≤ h (mk3 (u₂, w)) - h (mk3 (u₁, w))) := by
  intro h mk3 D
  have hKpos : 0 < ‖K‖ := norm_pos_iff.mpr hK0
  have hRpos : 0 < R := by linarith
  set M := 5 * R
  have hηM2 : η ^ 2 * M ^ 2 ≤ 1 / 40 := by dsimp [M]; nlinarith
  have hmk_norm_sq : ∀ (u : ℝ) (w : ℝ × ℝ), ‖mk3 (u, w)‖ ^ 2 = u ^ 2 + (w.1 ^ 2 + w.2 ^ 2) := fun u w => by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [mk3, add_assoc]
  have hmk_le_4R : ∀ (u : ℝ) (w : ℝ × ℝ), |u| ≤ 3 * R → w ∈ D → ‖mk3 (u, w)‖ ≤ 4 * R := fun u w hu hw => by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [hmk_norm_sq]
    have hu2 : u ^ 2 ≤ (3 * R) ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2
    dsimp [D] at hw; nlinarith
  have hh_deriv_dir : ∀ (q v : Mom 3), ‖q‖ ≤ 4 * R →
      ∃ d : ℝ, HasDerivAt (fun τ : ℝ => h (q + τ • v)) d 0 ∧
        |d - 2 * inner ℝ K (L.symm v)| ≤ η ^ 2 * M ^ 2 * ‖K‖ * ‖v‖ := by
    intro q v hq
    let p := L.symm q
    let u := L.symm v
    have hp : ‖p‖ ≤ 4 * R := by simpa [p, L.symm.norm_map] using hq
    have hfun : (fun τ : ℝ => h (q + τ • v)) =
        fun τ => ∑ a : Fin 3, (w1 n₀ s₀ μ (p a + K a + τ * u a) - w1 n₀ s₀ μ (p a + τ * u a)) := by
      funext τ
      dsimp only [h, W3, p, u]
      rw [map_add, map_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring_nf
    let d : ℝ := ∑ a : Fin 3, (w1' n₀ s₀ μ (p a + K a) - w1' n₀ s₀ μ (p a)) * u a
    refine ⟨d, ?_, ?_⟩
    · rw [hfun]
      refine HasDerivAt.fun_sum fun a _ => ?_
      have hl1 : HasDerivAt (fun τ : ℝ => p a + K a + τ * u a) (u a) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (p a + K a)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (u a))
      have hl2 : HasDerivAt (fun τ : ℝ => p a + τ * u a) (u a) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (p a)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (u a))
      have hd1 : HasDerivAt (fun τ : ℝ => w1 n₀ s₀ μ (p a + K a + τ * u a)) (w1' n₀ s₀ μ (p a + K a) * u a) 0 := by
        have hw := hasDerivAt_w1 (n₀ := n₀) hs hμ (p a + K a + 0 * u a)
        have hc := HasDerivAt.comp (0 : ℝ) hw hl1
        rw [zero_mul, add_zero] at hc
        exact hc
      have hd2 : HasDerivAt (fun τ : ℝ => w1 n₀ s₀ μ (p a + τ * u a)) (w1' n₀ s₀ μ (p a) * u a) 0 := by
        have hw := hasDerivAt_w1 (n₀ := n₀) hs hμ (p a + 0 * u a)
        have hc := HasDerivAt.comp (0 : ℝ) hw hl2
        rw [zero_mul, add_zero] at hc
        exact hc
      have hsub := hd1.fun_sub hd2
      have heq : w1' n₀ s₀ μ (p a + K a) * u a - w1' n₀ s₀ μ (p a) * u a =
          (w1' n₀ s₀ μ (p a + K a) - w1' n₀ s₀ μ (p a)) * u a := by ring
      rwa [heq] at hsub
    · have hinner : 2 * inner ℝ K u = ∑ a : Fin 3, 2 * K a * u a := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_; simp [mul_comm, mul_assoc]
      rw [hinner]
      dsimp only [d]
      rw [← Finset.sum_sub_distrib]
      have hcoord : ∀ a : Fin 3,
          |(w1' n₀ s₀ μ (p a + K a) - w1' n₀ s₀ μ (p a)) * u a - 2 * K a * u a| ≤
            η ^ 2 * M ^ 2 * |K a| * |u a| := by
        intro a
        have hpa : |p a| ≤ 4 * R := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p a : |p a| ≤ ‖p‖).trans hp
        have hKa : |K a| ≤ R := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le K a : |K a| ≤ ‖K‖).trans hKR
        have hpKa : |p a + K a| ≤ M := (abs_add_le _ _).trans (by dsimp [M]; linarith)
        have hpaM : |p a| ≤ M := hpa.trans (by dsimp [M]; linarith)
        let φ : ℝ → ℝ := fun x => w1' n₀ s₀ μ x - 2 * x
        have hφd : ∀ x ∈ Set.Icc (-M) M, HasDerivWithinAt φ (w1'' n₀ s₀ μ x - 2) (Set.Icc (-M) M) x := fun x _ => by
          have h1 := hasDerivAt_w1' (n₀ := n₀) hs hμ x
          have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
          exact (h1.fun_sub h2).hasDerivWithinAt
        have hφb : ∀ x ∈ Set.Icc (-M) M, ‖w1'' n₀ s₀ μ x - 2‖ ≤ η ^ 2 * M ^ 2 := fun x hx => by
          rw [Real.norm_eq_abs]
          have hb := w1''_bounds hn hs hμ hη x
          have hx2 : x ^ 2 ≤ M ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
          rw [abs_of_nonpos (by linarith [hb.2])]
          nlinarith [sq_nonneg η, hb.1]
        have hmvt := (convex_Icc (-M) M).norm_image_sub_le_of_norm_hasDerivWithin_le hφd hφb
          (abs_le.mp hpaM) (abs_le.mp hpKa)
        have hdiff : |(w1' n₀ s₀ μ (p a + K a) - w1' n₀ s₀ μ (p a)) - 2 * K a| ≤ η ^ 2 * M ^ 2 * |K a| := by
          have e1 : φ (p a + K a) - φ (p a) = (w1' n₀ s₀ μ (p a + K a) - w1' n₀ s₀ μ (p a)) - 2 * K a := by
            dsimp [φ]; ring
          have e2 : p a + K a - p a = K a := by ring
          simpa [Real.norm_eq_abs, e1, e2] using hmvt
        have e3 : (w1' n₀ s₀ μ (p a + K a) - w1' n₀ s₀ μ (p a)) * u a - 2 * K a * u a =
            ((w1' n₀ s₀ μ (p a + K a) - w1' n₀ s₀ μ (p a)) - 2 * K a) * u a := by ring
        rw [e3, abs_mul]
        exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
      calc |∑ a : Fin 3, ((w1' n₀ s₀ μ (p a + K a) - w1' n₀ s₀ μ (p a)) * u a - 2 * K a * u a)|
          ≤ ∑ a : Fin 3, |(w1' n₀ s₀ μ (p a + K a) - w1' n₀ s₀ μ (p a)) * u a - 2 * K a * u a| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin 3, η ^ 2 * M ^ 2 * |K a| * |u a| := Finset.sum_le_sum fun a _ => hcoord a
        _ = η ^ 2 * M ^ 2 * ∑ a : Fin 3, |K a| * |u a| := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ η ^ 2 * M ^ 2 * (‖K‖ * ‖u‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a : Fin 3 => |K a|) (fun a : Fin 3 => |u a|)
            simp_rw [sq_abs] at hcs
            have hKeq : Real.sqrt (∑ a : Fin 3, K a ^ 2) = ‖K‖ := by
              rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg K)]
            have hueq : Real.sqrt (∑ a : Fin 3, u a ^ 2) = ‖u‖ := by
              rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg u)]
            rwa [hKeq, hueq] at hcs
        _ = η ^ 2 * M ^ 2 * ‖K‖ * ‖v‖ := by rw [L.symm.norm_map]; ring
  have hh_deriv0 : ∀ (u : ℝ) (w : ℝ × ℝ), |u| ≤ 3 * R → w ∈ D →
      ∃ d : ℝ, HasDerivAt (fun x : ℝ => h (mk3 (x, w))) d u ∧ 3 / 2 * ‖K‖ ≤ d := by
    intro u w hu hw
    let e0 : Mom 3 := EuclideanSpace.single 0 (1 : ℝ)
    obtain ⟨d, hd, hdb⟩ := hh_deriv_dir (mk3 (u, w)) e0 (hmk_le_4R u w hu hw)
    have hshift : (fun τ : ℝ => h (mk3 (u, w) + τ • e0)) = fun τ => h (mk3 (u + τ, w)) := by
      funext τ; congr 1; ext a; fin_cases a <;> simp [mk3, e0]
    rw [hshift] at hd
    have hd' : HasDerivAt (fun x : ℝ => h (mk3 (x, w))) d u := by
      have hsub : HasDerivAt (fun x : ℝ => x - u) 1 u := by
        simpa using (hasDerivAt_id u).fun_sub (hasDerivAt_const u u)
      have hd0 : HasDerivAt (fun τ : ℝ => h (mk3 (u + τ, w))) d (u - u) := by rwa [sub_self]
      have hc := HasDerivAt.comp (h := fun x : ℝ => x - u) u hd0 hsub
      have hfun : ((fun τ : ℝ => h (mk3 (u + τ, w))) ∘ fun x : ℝ => x - u) = fun x => h (mk3 (x, w)) := by
        funext x; simp
      rw [hfun, mul_one] at hc
      exact hc
    have hinn : inner ℝ K (L.symm e0) = ‖K‖ := by
      calc inner ℝ K (L.symm e0)
          = inner ℝ (L K) (L (L.symm e0)) := (L.inner_map_map _ _).symm
        _ = inner ℝ (EuclideanSpace.single 0 ‖K‖ : Mom 3) e0 := by rw [hL, L.apply_symm_apply]
        _ = ‖K‖ := by simp [e0, EuclideanSpace.inner_single_left]
    have hnorm1 : ‖e0‖ = 1 := by simp [e0]
    rw [hinn, hnorm1, mul_one] at hdb
    refine ⟨d, hd', ?_⟩
    have := (abs_le.mp hdb).1
    nlinarith
  have hh_at_zero : ∀ w ∈ D, -(R * ‖K‖ / 4) ≤ h (mk3 (0, w)) ∧ h (mk3 (0, w)) ≤ 5 / 4 * R * ‖K‖ := by
    intro w hw
    let p := L.symm (mk3 (0, w))
    have hp : ‖p‖ ≤ R := by
      rw [L.symm.norm_map]
      refine le_of_sq_le_sq ?_ hRpos.le
      rw [hmk_norm_sq]; dsimp [D] at hw; nlinarith
    have hpK_orth : inner ℝ p K = 0 := by
      calc inner ℝ p K = inner ℝ (L p) (L K) := (L.inner_map_map _ _).symm
        _ = inner ℝ (mk3 (0, w)) (EuclideanSpace.single 0 ‖K‖ : Mom 3) := by rw [L.apply_symm_apply, hL]
        _ = 0 := by simp [EuclideanSpace.inner_single_right, mk3]
    let ψ : ℝ → ℝ := fun τ => W3 n₀ s₀ μ (p + τ • K) - ‖p + τ • K‖ ^ 2
    have hψd : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt ψ (∑ a : Fin 3, (w1' n₀ s₀ μ (p a + τ * K a) - 2 * (p a + τ * K a)) * K a)
          (Set.Icc 0 1) τ := fun τ _ => by
      have heq : ψ = fun s => ∑ a : Fin 3, (w1 n₀ s₀ μ (p a + s * K a) - (p a + s * K a) ^ 2) := by
        funext s; dsimp [ψ, W3]; rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => by simp
      rw [heq]
      refine (HasDerivAt.fun_sum fun a _ => ?_).hasDerivWithinAt
      have hlin : HasDerivAt (fun s : ℝ => p a + s * K a) (K a) τ := by
        simpa using (hasDerivAt_const τ (p a)).fun_add ((hasDerivAt_id τ).mul_const (K a))
      have hd1 : HasDerivAt (fun s : ℝ => w1 n₀ s₀ μ (p a + s * K a)) (w1' n₀ s₀ μ (p a + τ * K a) * K a) τ := by
        have hc := HasDerivAt.comp τ (hasDerivAt_w1 (n₀ := n₀) hs hμ (p a + τ * K a)) hlin
        exact hc
      have hd2 : HasDerivAt (fun s : ℝ => (p a + s * K a) ^ 2) (2 * (p a + τ * K a) * K a) τ := by
        simpa [mul_assoc] using hlin.fun_pow 2
      have hsub := hd1.fun_sub hd2
      have e : w1' n₀ s₀ μ (p a + τ * K a) * K a - 2 * (p a + τ * K a) * K a =
          (w1' n₀ s₀ μ (p a + τ * K a) - 2 * (p a + τ * K a)) * K a := by ring
      rwa [e] at hsub
    have hψb : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        ‖∑ a : Fin 3, (w1' n₀ s₀ μ (p a + τ * K a) - 2 * (p a + τ * K a)) * K a‖ ≤ R * ‖K‖ / 4 := fun τ hτ => by
      rw [Real.norm_eq_abs]
      have hsum : |∑ a : Fin 3, (w1' n₀ s₀ μ (p a + τ * K a) - 2 * (p a + τ * K a)) * K a| ≤
          ∑ a : Fin 3, (η ^ 2 / 3 * (2 * R) ^ 3) * |K a| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hpa : |p a| ≤ R := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p a : |p a| ≤ ‖p‖).trans hp
        have hKa : |K a| ≤ R := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le K a : |K a| ≤ ‖K‖).trans hKR
        have hbound : |p a + τ * K a| ≤ 2 * R := by
          calc |p a + τ * K a| ≤ |p a| + |τ * K a| := abs_add_le _ _
            _ = |p a| + τ * |K a| := by rw [abs_mul, abs_of_nonneg hτ.1]
            _ ≤ R + 1 * R := add_le_add hpa (mul_le_mul hτ.2 hKa (abs_nonneg _) zero_le_one)
            _ = 2 * R := by ring
        exact (abs_w1'_sub hn hs hμ hη _).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hbound 3) (by positivity))
      have hKsum : ∑ a : Fin 3, |K a| ≤ 3 * ‖K‖ := by
        calc ∑ a : Fin 3, |K a| ≤ ∑ _a : Fin 3, ‖K‖ :=
              Finset.sum_le_sum fun a _ => by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le K a
          _ = 3 * ‖K‖ := by simp
      calc |∑ a : Fin 3, (w1' n₀ s₀ μ (p a + τ * K a) - 2 * (p a + τ * K a)) * K a|
          ≤ (η ^ 2 / 3 * (2 * R) ^ 3) * ∑ a : Fin 3, |K a| := by rw [Finset.mul_sum]; exact hsum
        _ ≤ (η ^ 2 / 3 * (2 * R) ^ 3) * (3 * ‖K‖) := mul_le_mul_of_nonneg_left hKsum (by positivity)
        _ = 8 * (η ^ 2 * R ^ 2) * (R * ‖K‖) := by ring
        _ ≤ R * ‖K‖ / 4 := by nlinarith [mul_pos hRpos hKpos]
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hψd hψb
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    have hψ10 : ψ 1 - ψ 0 = h (mk3 (0, w)) - ‖K‖ ^ 2 := by
      dsimp only [ψ, h, p]
      rw [one_smul, zero_smul, add_zero, norm_add_sq_real, hpK_orth]
      ring
    rw [hψ10, sub_zero, Real.norm_eq_abs, norm_one, mul_one, abs_le] at hmvt
    have hK2 : ‖K‖ ^ 2 ≤ R * ‖K‖ := by nlinarith [norm_nonneg K]
    constructor <;> nlinarith [sq_nonneg ‖K‖]
  have hh_mono : ∀ w ∈ D, ∀ u₁ u₂ : ℝ, |u₁| ≤ 3 * R → |u₂| ≤ 3 * R → u₁ ≤ u₂ →
      3 / 2 * ‖K‖ * (u₂ - u₁) ≤ h (mk3 (u₂, w)) - h (mk3 (u₁, w)) := by
    intro w hw u₁ u₂ hu₁ hu₂ hle
    let φ : ℝ → ℝ := fun x => h (mk3 (x, w)) - 3 / 2 * ‖K‖ * x
    have hmono : MonotoneOn φ (Set.Icc (-(3 * R)) (3 * R)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (-(3 * R)) (3 * R)) ?_ ?_ ?_
      · intro x hx
        obtain ⟨d, hd, _⟩ := hh_deriv0 x w (abs_le.mpr hx) hw
        exact (hd.fun_sub ((hasDerivAt_id x).const_mul (3 / 2 * ‖K‖))).continuousAt.continuousWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc (-(3 * R)) (3 * R) := interior_subset hx
        obtain ⟨d, hd, _⟩ := hh_deriv0 x w (abs_le.mpr hx') hw
        exact (hd.fun_sub ((hasDerivAt_id x).const_mul (3 / 2 * ‖K‖))).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc (-(3 * R)) (3 * R) := interior_subset hx
        obtain ⟨d, hd, hdge⟩ := hh_deriv0 x w (abs_le.mpr hx') hw
        have hd' : HasDerivAt φ (d - 3 / 2 * ‖K‖) x := by
          simpa using hd.fun_sub ((hasDerivAt_id x).const_mul (3 / 2 * ‖K‖))
        rw [hd'.deriv]; linarith
    have hstep := hmono (abs_le.mp hu₁) (abs_le.mp hu₂) hle
    dsimp [φ] at hstep; linarith
  exact ⟨hh_deriv_dir, hh_deriv0, hh_at_zero, hh_mono⟩

set_option maxHeartbeats 600000 in
/-- **Lemma 11.2 (Lattice shell measure bound):**
For `0 < ‖K‖ ≤ R` and `0 < t ≤ R ‖K‖`, when `1024 η² R² ≤ 1`:
`vol {x ∈ B_R | |W₃(x) - 1| ≤ t ∧ |W₃(x + K) - 1| ≤ t} ≤ 64 π t² / ‖K‖`. -/
private lemma shell_measure_bound_3D {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R : ℝ}
    (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 < η) (hR : 1 ≤ R)
    (hηR : 1024 * η ^ 2 * R ^ 2 ≤ 1)
    (K : Mom 3) (hK0 : K ≠ 0) (hKR : ‖K‖ ≤ R) (t : ℝ) (ht0 : 0 < t) (htR : t ≤ R * ‖K‖) :
    (volume : Measure (Mom 3))
      {x : Mom 3 | ‖x‖ ≤ R ∧ |W3 n₀ s₀ μ x - 1| ≤ t ∧ |W3 n₀ s₀ μ (x + K) - 1| ≤ t} ≤
      ENNReal.ofReal (64 * Real.pi * t ^ 2 / ‖K‖) := by
  have hKpos : 0 < ‖K‖ := norm_pos_iff.mpr hK0
  have hRpos : 0 < R := by linarith
  obtain ⟨L, hL⟩ := Cert3D.exists_rotation K
  let g : Mom 3 → ℝ := fun q => W3 n₀ s₀ μ (L.symm q)
  let h : Mom 3 → ℝ := fun q => W3 n₀ s₀ μ (L.symm q + K) - W3 n₀ s₀ μ (L.symm q)
  let E : Set (Mom 3) := {q : Mom 3 | ‖q‖ ≤ R ∧ |g q - 1| ≤ t ∧ |h q| ≤ 2 * t}
  have hrot : (volume : Measure (Mom 3))
      {x : Mom 3 | ‖x‖ ≤ R ∧ |W3 n₀ s₀ μ x - 1| ≤ t ∧ |W3 n₀ s₀ μ (x + K) - 1| ≤ t} ≤
      (volume : Measure (Mom 3)) E := by
    have hpre : {x : Mom 3 | ‖x‖ ≤ R ∧ |W3 n₀ s₀ μ x - 1| ≤ t ∧ |W3 n₀ s₀ μ (x + K) - 1| ≤ t} ⊆ L ⁻¹' E := by
      intro x hx
      refine ⟨by simpa [L.norm_map] using hx.1, by simpa [g] using hx.2.1, ?_⟩
      dsimp only [h]
      rw [L.symm_apply_apply]
      have h1 := abs_le.mp hx.2.1
      have h2 := abs_le.mp hx.2.2
      rw [abs_le]; constructor <;> linarith
    refine (measure_mono hpre).trans ?_
    have hE_meas : MeasurableSet E := by
      have hg_cont : Continuous g := (continuous_W3 n₀ s₀ μ).comp L.symm.continuous
      have hh_cont : Continuous h := ((continuous_W3 n₀ s₀ μ).comp (L.symm.continuous.add continuous_const)).sub hg_cont
      have hcl : IsClosed E :=
        (isClosed_le continuous_norm continuous_const).inter <|
          (isClosed_le (hg_cont.sub continuous_const |>.abs) continuous_const).inter
            (isClosed_le hh_cont.abs continuous_const)
      exact hcl.measurableSet
    rw [← Measure.map_apply L.continuous.measurable hE_meas, L.measurePreserving.map_eq]
  refine hrot.trans ?_
  set M := 5 * R
  have hηM2 : η ^ 2 * M ^ 2 ≤ 1 / 40 := by dsimp [M]; nlinarith
  have hη2R2 : η ^ 2 * R ^ 2 ≤ 1 / 1024 := by linarith
  let mk3 : ℝ × (ℝ × ℝ) → Mom 3 := fun q => WithLp.toLp 2 ![q.1, q.2.1, q.2.2]
  have hmk_norm_sq : ∀ (u : ℝ) (w : ℝ × ℝ), ‖mk3 (u, w)‖ ^ 2 = u ^ 2 + (w.1 ^ 2 + w.2 ^ 2) := fun u w => by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [mk3, add_assoc]
  let D : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ R ^ 2}
  have hmk_le_4R : ∀ (u : ℝ) (w : ℝ × ℝ), |u| ≤ 3 * R → w ∈ D → ‖mk3 (u, w)‖ ≤ 4 * R := fun u w hu hw => by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [hmk_norm_sq]
    have hu2 : u ^ 2 ≤ (3 * R) ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2
    dsimp [D] at hw; nlinarith
  obtain ⟨hh_deriv_dir, hh_deriv0, hh_at_zero, hh_mono⟩ :=
    shell_h_props hn hs hμ hη hη0 hR hηR K hK0 hKR L hL
  have hex_q0 : ∀ s ∈ Set.Icc (-(2 * t)) (2 * t), ∀ w ∈ D,
      ∃ u ∈ Set.Icc (-(3 * R)) (3 * R), h (mk3 (u, w)) = s := by
    intro s hs w hw
    have h0 := hh_at_zero w hw
    have hhi := hh_mono w hw 0 (3 * R) (by simp; linarith) (by rw [abs_of_pos (by linarith)]) (by linarith)
    have hlo := hh_mono w hw (-(3 * R)) 0 (by rw [abs_neg, abs_of_pos (by linarith)]) (by simp; linarith) (by linarith)
    have hmem : s ∈ Set.Icc (h (mk3 (-(3 * R), w))) (h (mk3 (3 * R, w))) := by
      constructor <;> linarith [hs.1, hs.2]
    have hcont : Continuous fun x : ℝ => h (mk3 (x, w)) := by
      have hm : Continuous fun x : ℝ => mk3 (x, w) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => by fin_cases a <;> fun_prop)
      exact (((continuous_W3 n₀ s₀ μ).comp (L.symm.continuous.add continuous_const)).sub
        ((continuous_W3 n₀ s₀ μ).comp L.symm.continuous)).comp hm
    exact intermediate_value_Icc (by linarith : -(3 * R) ≤ 3 * R) hcont.continuousOn hmem
  let q0 : ℝ → ℝ × ℝ → ℝ := fun s w =>
    if hsw : s ∈ Set.Icc (-(2 * t)) (2 * t) ∧ w ∈ D then
      (hex_q0 s hsw.1 w hsw.2).choose
    else 0
  have hq0_spec : ∀ s ∈ Set.Icc (-(2 * t)) (2 * t), ∀ w ∈ D,
      q0 s w ∈ Set.Icc (-(3 * R)) (3 * R) ∧ h (mk3 (q0 s w, w)) = s := fun s hs w hw => by
    dsimp only [q0]; rw [dite_eq_left ⟨hs, hw⟩]; exact (hex_q0 s hs w hw).choose_spec
  have hq0_uniq : ∀ s ∈ Set.Icc (-(2 * t)) (2 * t), ∀ w ∈ D, ∀ u ∈ Set.Icc (-(3 * R)) (3 * R),
      h (mk3 (u, w)) = s → u = q0 s w := by
    intro s hs w hw u hu hus
    obtain ⟨hqm, hqs⟩ := hq0_spec s hs w hw
    rcases le_total u (q0 s w) with hle | hle
    · have := hh_mono w hw u (q0 s w) (abs_le.mpr hu) (abs_le.mpr hqm) hle
      nlinarith
    · have := hh_mono w hw (q0 s w) u (abs_le.mpr hqm) (abs_le.mpr hu) hle
      nlinarith
  have hq0_lip : ∀ s ∈ Set.Icc (-(2 * t)) (2 * t), ∀ w₁ ∈ D, ∀ w₂ ∈ D,
      |q0 s w₁ - q0 s w₂| ≤ 1 / 60 * Real.sqrt ((w₁.1 - w₂.1) ^ 2 + (w₁.2 - w₂.2) ^ 2) := by
    intro s hs w₁ hw₁ w₂ hw₂
    obtain ⟨hm1, he1⟩ := hq0_spec s hs w₁ hw₁
    obtain ⟨hm2, he2⟩ := hq0_spec s hs w₂ hw₂
    let v : Mom 3 := mk3 (0, (w₂.1 - w₁.1, w₂.2 - w₁.2))
    have hv_norm : ‖v‖ = Real.sqrt ((w₁.1 - w₂.1) ^ 2 + (w₁.2 - w₂.2) ^ 2) := by
      have hsq : ‖v‖ ^ 2 = (w₁.1 - w₂.1) ^ 2 + (w₁.2 - w₂.2) ^ 2 := by
        rw [hmk_norm_sq]; ring
      rw [← hsq, Real.sqrt_sq (norm_nonneg v)]
    have hv_orth : inner ℝ K (L.symm v) = 0 := by
      calc inner ℝ K (L.symm v) = inner ℝ (L K) (L (L.symm v)) := (L.inner_map_map _ _).symm
        _ = inner ℝ (EuclideanSpace.single 0 ‖K‖ : Mom 3) v := by rw [hL, L.apply_symm_apply]
        _ = 0 := by simp [EuclideanSpace.inner_single_left, v, mk3]
    let ψ : ℝ → ℝ := fun τ => h (mk3 (q0 s w₁, w₁) + τ • v)
    have hψ_bdd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∃ d : ℝ, HasDerivAt ψ d τ ∧ |d| ≤ η ^ 2 * M ^ 2 * ‖K‖ * ‖v‖ := by
      intro τ hτ
      have hseg : mk3 (q0 s w₁, w₁) + τ • v =
          mk3 (q0 s w₁, ((1 - τ) * w₁.1 + τ * w₂.1, (1 - τ) * w₁.2 + τ * w₂.2)) := by
        ext a; fin_cases a <;> simp [mk3, v] <;> ring
      have hwτ : ((1 - τ) * w₁.1 + τ * w₂.1, (1 - τ) * w₁.2 + τ * w₂.2) ∈ D := by
        dsimp [D] at hw₁ hw₂ ⊢
        have h1 := sq_convex_combo w₁.1 w₂.1 τ hτ.1 hτ.2
        have h2 := sq_convex_combo w₁.2 w₂.2 τ hτ.1 hτ.2
        nlinarith [hτ.1, hτ.2]
      have hnorm4 : ‖mk3 (q0 s w₁, w₁) + τ • v‖ ≤ 4 * R := by
        rw [hseg]; exact hmk_le_4R _ _ (abs_le.mpr hm1) hwτ
      obtain ⟨d, hd, hdb⟩ := hh_deriv_dir (mk3 (q0 s w₁, w₁) + τ • v) v hnorm4
      rw [hv_orth, mul_zero, sub_zero] at hdb
      have hd' : HasDerivAt ψ d τ := by
        have hshift : (fun σ : ℝ => h ((mk3 (q0 s w₁, w₁) + τ • v) + σ • v)) = fun σ => ψ (τ + σ) := by
          funext σ; dsimp [ψ]; congr 1; module
        rw [hshift] at hd
        have hsub : HasDerivAt (fun x : ℝ => x - τ) 1 τ := by
          simpa using (hasDerivAt_id τ).fun_sub (hasDerivAt_const τ τ)
        have hd0 : HasDerivAt (fun σ : ℝ => ψ (τ + σ)) d (τ - τ) := by rwa [sub_self]
        have hc := HasDerivAt.comp (h := fun x : ℝ => x - τ) τ hd0 hsub
        have hfun : ((fun σ : ℝ => ψ (τ + σ)) ∘ fun x : ℝ => x - τ) = ψ := by funext x; simp
        rw [hfun, mul_one] at hc
        exact hc
      exact ⟨d, hd', hdb⟩
    have hψ_mvt : |ψ 1 - ψ 0| ≤ η ^ 2 * M ^ 2 * ‖K‖ * ‖v‖ := by
      have hderiv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt ψ (deriv ψ τ) (Set.Icc 0 1) τ ∧ ‖deriv ψ τ‖ ≤ η ^ 2 * M ^ 2 * ‖K‖ * ‖v‖ := by
        intro τ hτ
        obtain ⟨d, hd, hdb⟩ := hψ_bdd τ hτ
        rw [hd.deriv]
        exact ⟨hd.hasDerivWithinAt, by simpa [Real.norm_eq_abs] using hdb⟩
      have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun τ hτ => (hderiv τ hτ).1) (fun τ hτ => (hderiv τ hτ).2)
        (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      simpa [Real.norm_eq_abs] using hmvt
    have hψ0 : ψ 0 = s := by dsimp [ψ]; rw [zero_smul, add_zero, he1]
    have hψ1 : ψ 1 = h (mk3 (q0 s w₁, w₂)) := by
      dsimp [ψ]; congr 1; ext a; fin_cases a <;> simp [mk3, v]
    have hdiff_h : |h (mk3 (q0 s w₁, w₂)) - h (mk3 (q0 s w₂, w₂))| ≤ η ^ 2 * M ^ 2 * ‖K‖ * ‖v‖ := by
      calc |h (mk3 (q0 s w₁, w₂)) - h (mk3 (q0 s w₂, w₂))|
          = |ψ 1 - ψ 0| := by rw [hψ1, hψ0, he2]
        _ ≤ η ^ 2 * M ^ 2 * ‖K‖ * ‖v‖ := hψ_mvt
    have hmono_abs : 3 / 2 * ‖K‖ * |q0 s w₁ - q0 s w₂| ≤ |h (mk3 (q0 s w₁, w₂)) - h (mk3 (q0 s w₂, w₂))| := by
      rcases le_total (q0 s w₁) (q0 s w₂) with hle | hle
      · rw [abs_of_nonpos (by linarith), abs_sub_comm]
        have hstep := hh_mono w₂ hw₂ (q0 s w₁) (q0 s w₂) (abs_le.mpr hm1) (abs_le.mpr hm2) hle
        exact (by linarith : 3 / 2 * ‖K‖ * -(q0 s w₁ - q0 s w₂) ≤ h (mk3 (q0 s w₂, w₂)) - h (mk3 (q0 s w₁, w₂))).trans
          (le_abs_self _)
      · rw [abs_of_nonneg (by linarith)]
        have hstep := hh_mono w₂ hw₂ (q0 s w₂) (q0 s w₁) (abs_le.mpr hm2) (abs_le.mpr hm1) hle
        exact hstep.trans (le_abs_self _)
    rw [hv_norm] at hdiff_h
    have hmul : η ^ 2 * M ^ 2 * ‖K‖ * Real.sqrt ((w₁.1 - w₂.1) ^ 2 + (w₁.2 - w₂.2) ^ 2) ≤
        1 / 40 * ‖K‖ * Real.sqrt ((w₁.1 - w₂.1) ^ 2 + (w₁.2 - w₂.2) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_right hηM2 hKpos.le
      exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    have hchain : 3 / 2 * ‖K‖ * |q0 s w₁ - q0 s w₂| ≤
        3 / 2 * ‖K‖ * (1 / 60 * Real.sqrt ((w₁.1 - w₂.1) ^ 2 + (w₁.2 - w₂.2) ^ 2)) := by
      linarith only [hmono_abs, hdiff_h, hmul]
    exact le_of_mul_le_mul_left hchain (by positivity)
  let G : ℝ → ℝ × ℝ → ℝ := fun s w => g (mk3 (q0 s w, w))
  have hG_sc : ∀ s ∈ Set.Icc (-(2 * t)) (2 * t),
      ContinuousOn (G s) D ∧
      ∀ w₁ ∈ D, ∀ w₂ ∈ D, ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
        1 / 4 * l * (1 - l) * ((w₁.1 - w₂.1) ^ 2 + (w₁.2 - w₂.2) ^ 2) ≤
          (1 - l) * G s w₁ + l * G s w₂ - G s ((1 - l) • w₁ + l • w₂) := by
    intro s hs_mem
    constructor
    · have hq0_cont : ContinuousOn (q0 s) D := by
        rw [Metric.continuousOn_iff]
        intro w₁ hw₁ ε hε
        refine ⟨30 * ε, by positivity, fun w₂ hw₂ hdist => ?_⟩
        have hlip := hq0_lip s hs_mem w₂ hw₂ w₁ hw₁
        have hd1 : |w₂.1 - w₁.1| < 30 * ε := (le_max_left _ _).trans_lt hdist
        have hd2 : |w₂.2 - w₁.2| < 30 * ε := (le_max_right _ _).trans_lt hdist
        rw [Real.dist_eq]
        have hsq' : (w₂.1 - w₁.1) ^ 2 + (w₂.2 - w₁.2) ^ 2 < (60 * ε) ^ 2 := by
          have s1 : (w₂.1 - w₁.1) ^ 2 < (30 * ε) ^ 2 := by
            rw [← sq_abs]; exact pow_lt_pow_left₀ hd1 (abs_nonneg _) two_ne_zero
          have s2 : (w₂.2 - w₁.2) ^ 2 < (30 * ε) ^ 2 := by
            rw [← sq_abs]; exact pow_lt_pow_left₀ hd2 (abs_nonneg _) two_ne_zero
          have h30 : (30 * ε) ^ 2 + (30 * ε) ^ 2 < (60 * ε) ^ 2 := by
            have : 0 < ε ^ 2 := sq_pos_of_pos hε
            linarith only [this, show (30 * ε) ^ 2 + (30 * ε) ^ 2 = 1800 * ε ^ 2 by ring,
              show (60 * ε) ^ 2 = 3600 * ε ^ 2 by ring]
          linarith only [s1, s2, h30]
        have hrt : Real.sqrt ((w₂.1 - w₁.1) ^ 2 + (w₂.2 - w₁.2) ^ 2) < 60 * ε := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 60 * ε)]
          exact Real.sqrt_lt_sqrt (by positivity) hsq'
        linarith only [hlip, hrt]
      have hmk_cont : ContinuousOn (fun w : ℝ × ℝ => mk3 (q0 s w, w)) D :=
        (PiLp.continuous_toLp 2 _).continuousOn.comp
          (continuousOn_pi.mpr fun a => by
            fin_cases a
            · exact hq0_cont
            · exact continuous_fst.continuousOn
            · exact continuous_snd.continuousOn)
          (fun _ _ => Set.mem_univ _)
      exact ((continuous_W3 n₀ s₀ μ).comp L.symm.continuous).continuousOn.comp hmk_cont (fun _ _ => Set.mem_univ _)
    · intro w₁ hw₁ w₂ hw₂ l hl0 hl1
      let wm : ℝ × ℝ := (1 - l) • w₁ + l • w₂
      have hwmD : wm ∈ D := by
        change ((1 - l) * w₁.1 + l * w₂.1) ^ 2 + ((1 - l) * w₁.2 + l * w₂.2) ^ 2 ≤ R ^ 2
        change w₁.1 ^ 2 + w₁.2 ^ 2 ≤ R ^ 2 at hw₁
        change w₂.1 ^ 2 + w₂.2 ^ 2 ≤ R ^ 2 at hw₂
        have h1 := sq_convex_combo w₁.1 w₂.1 l hl0 hl1
        have h2 := sq_convex_combo w₁.2 w₂.2 l hl0 hl1
        have h3 : (1 - l) * (w₁.1 ^ 2 + w₁.2 ^ 2) + l * (w₂.1 ^ 2 + w₂.2 ^ 2) ≤ (1 - l) * R ^ 2 + l * R ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hw₁ (sub_nonneg.mpr hl1)) (mul_le_mul_of_nonneg_left hw₂ hl0)
        linarith only [h1, h2, h3]
      obtain ⟨hm1, he1⟩ := hq0_spec s hs_mem w₁ hw₁
      obtain ⟨hm2, he2⟩ := hq0_spec s hs_mem w₂ hw₂
      obtain ⟨hmm, hem⟩ := hq0_spec s hs_mem wm hwmD
      let q₁ : Mom 3 := mk3 (q0 s w₁, w₁)
      let q₂ : Mom 3 := mk3 (q0 s w₂, w₂)
      let qbar : Mom 3 := (1 - l) • q₁ + l • q₂
      let qm : Mom 3 := mk3 (q0 s wm, wm)
      have hqbar_eq : qbar = mk3 ((1 - l) * q0 s w₁ + l * q0 s w₂, wm) := by
        ext a; fin_cases a <;> simp [qbar, q₁, q₂, mk3, wm]
      have hqbar_u : |(1 - l) * q0 s w₁ + l * q0 s w₂| ≤ 3 * R := by
        have hlo1 := mul_le_mul_of_nonneg_left hm1.1 (sub_nonneg.mpr hl1)
        have hhi1 := mul_le_mul_of_nonneg_left hm1.2 (sub_nonneg.mpr hl1)
        have hlo2 := mul_le_mul_of_nonneg_left hm2.1 hl0
        have hhi2 := mul_le_mul_of_nonneg_left hm2.2 hl0
        rw [abs_le]; constructor <;> linarith only [hlo1, hhi1, hlo2, hhi2]
      have hg_sc : 3 / 4 * l * (1 - l) * ‖q₁ - q₂‖ ^ 2 ≤ (1 - l) * g q₁ + l * g q₂ - g qbar := by
        let p₁ := L.symm q₁; let p₂ := L.symm q₂
        have hp1 : ‖p₁‖ ≤ 4 * R := by rw [L.symm.norm_map]; exact hmk_le_4R _ _ (abs_le.mpr hm1) hw₁
        have hp2 : ‖p₂‖ ≤ 4 * R := by rw [L.symm.norm_map]; exact hmk_le_4R _ _ (abs_le.mpr hm2) hw₂
        have hcomb : L.symm qbar = (1 - l) • p₁ + l • p₂ := by dsimp [qbar, p₁, p₂]; rw [map_add, map_smul, map_smul]
        have hdist : ‖q₁ - q₂‖ ^ 2 = ∑ a : Fin 3, (p₁ a - p₂ a) ^ 2 := by
          rw [← L.symm.norm_map, map_sub, EuclideanSpace.real_norm_sq_eq]; rfl
        rw [hdist]
        have hrhs : (1 - l) * g q₁ + l * g q₂ - g qbar =
            ∑ a : Fin 3, ((1 - l) * w1 n₀ s₀ μ (p₁ a) + l * w1 n₀ s₀ μ (p₂ a) -
              w1 n₀ s₀ μ ((1 - l) * p₁ a + l * p₂ a)) := by
          dsimp only [g, W3]; rw [hcomb, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => rfl
        rw [hrhs, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        have h1a : p₁ a ∈ Set.Icc (-M) M := abs_le.mp <|
          ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p₁ a : |p₁ a| ≤ ‖p₁‖).trans hp1).trans (by dsimp [M]; linarith)
        have h2a : p₂ a ∈ Set.Icc (-M) M := abs_le.mp <|
          ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p₂ a : |p₂ a| ≤ ‖p₂‖).trans hp2).trans (by dsimp [M]; linarith)
        have hge : ∀ x ∈ Set.Icc (-M) M, (3 / 2 : ℝ) ≤ w1'' n₀ s₀ μ x := fun x hx => by
          have hb := (w1''_bounds hn hs hμ hη x).1
          have hx2 : x ^ 2 ≤ M ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
          nlinarith only [hb, hx2, hηM2, sq_nonneg η]
        have hstep := convex_combo_lower_of_deriv2_ge
          (fun x _ => hasDerivAt_w1 (n₀ := n₀) hs hμ x) (fun x _ => hasDerivAt_w1' (n₀ := n₀) hs hμ x) hge h1a h2a hl0 hl1
        linarith only [hstep]
      have hh_err : |h qbar - s| ≤ 5 * η ^ 2 * R * ‖K‖ * l * (1 - l) * ‖q₁ - q₂‖ ^ 2 := by
        have hs_eq : s = (1 - l) * h q₁ + l * h q₂ := by rw [he1, he2]; ring
        rw [hs_eq, abs_sub_comm]
        let p₁ := L.symm q₁; let p₂ := L.symm q₂
        have hp1 : ‖p₁‖ ≤ 4 * R := by rw [L.symm.norm_map]; exact hmk_le_4R _ _ (abs_le.mpr hm1) hw₁
        have hp2 : ‖p₂‖ ≤ 4 * R := by rw [L.symm.norm_map]; exact hmk_le_4R _ _ (abs_le.mpr hm2) hw₂
        have hcomb : L.symm qbar = (1 - l) • p₁ + l • p₂ := by dsimp [qbar, p₁, p₂]; rw [map_add, map_smul, map_smul]
        have hdist : ‖q₁ - q₂‖ ^ 2 = ∑ a : Fin 3, (p₁ a - p₂ a) ^ 2 := by
          rw [← L.symm.norm_map, map_sub, EuclideanSpace.real_norm_sq_eq]; rfl
        rw [hdist, Finset.mul_sum]
        have hrew : (1 - l) * h q₁ + l * h q₂ - h qbar =
            ∑ a : Fin 3, ((1 - l) * (w1 n₀ s₀ μ (p₁ a + K a) - w1 n₀ s₀ μ (p₁ a)) +
              l * (w1 n₀ s₀ μ (p₂ a + K a) - w1 n₀ s₀ μ (p₂ a)) -
              (w1 n₀ s₀ μ ((1 - l) * p₁ a + l * p₂ a + K a) - w1 n₀ s₀ μ ((1 - l) * p₁ a + l * p₂ a))) := by
          dsimp only [h, W3]
          rw [hcomb, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
            Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => rfl
        rw [hrew]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        have h1a : p₁ a ∈ Set.Icc (-(4 * R)) (4 * R) := abs_le.mp <|
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p₁ a : |p₁ a| ≤ ‖p₁‖).trans hp1
        have h2a : p₂ a ∈ Set.Icc (-(4 * R)) (4 * R) := abs_le.mp <|
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p₂ a : |p₂ a| ≤ ‖p₂‖).trans hp2
        have hKa : |K a| ≤ ‖K‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le K a
        let fa : ℝ → ℝ := fun x => w1 n₀ s₀ μ (x + K a) - w1 n₀ s₀ μ x
        let fa' : ℝ → ℝ := fun x => w1' n₀ s₀ μ (x + K a) - w1' n₀ s₀ μ x
        let fa'' : ℝ → ℝ := fun x => w1'' n₀ s₀ μ (x + K a) - w1'' n₀ s₀ μ x
        have hd1 : ∀ x ∈ Set.Icc (-(4 * R)) (4 * R), HasDerivAt fa (fa' x) x := fun x _ => by
          have hsh : HasDerivAt (fun y : ℝ => y + K a) 1 x := by
            simpa using (hasDerivAt_id x).fun_add (hasDerivAt_const x (K a))
          have h1 := HasDerivAt.comp x (hasDerivAt_w1 (n₀ := n₀) hs hμ (x + K a)) hsh
          rw [mul_one] at h1
          exact h1.fun_sub (hasDerivAt_w1 (n₀ := n₀) hs hμ x)
        have hd2 : ∀ x ∈ Set.Icc (-(4 * R)) (4 * R), HasDerivAt fa' (fa'' x) x := fun x _ => by
          have hsh : HasDerivAt (fun y : ℝ => y + K a) 1 x := by
            simpa using (hasDerivAt_id x).fun_add (hasDerivAt_const x (K a))
          have h1 := HasDerivAt.comp x (hasDerivAt_w1' (n₀ := n₀) hs hμ (x + K a)) hsh
          rw [mul_one] at h1
          exact h1.fun_sub (hasDerivAt_w1' (n₀ := n₀) hs hμ x)
        have hle2 : ∀ x ∈ Set.Icc (-(4 * R)) (4 * R), |fa'' x| ≤ 10 * η ^ 2 * R * ‖K‖ := fun x hx => by
          have hxM : |x| ≤ M := (abs_le.mpr hx).trans (by dsimp [M]; linarith)
          have hxKM : |x + K a| ≤ M := (abs_add_le _ _).trans (by dsimp [M]; linarith [abs_le.mpr hx])
          have hsub := abs_w1''_sub hn hs hμ hη (by dsimp [M]; linarith) hxKM hxM
          have e1 : x + K a - x = K a := by ring
          rw [e1] at hsub
          calc |fa'' x| ≤ 2 * η ^ 2 * M * |K a| := hsub
            _ ≤ 2 * η ^ 2 * M * ‖K‖ := mul_le_mul_of_nonneg_left hKa (by dsimp [M]; positivity)
            _ = 10 * η ^ 2 * R * ‖K‖ := by dsimp [M]; ring
        have hstep := convex_combo_abs_le_of_deriv2_le hd1 hd2 hle2 h1a h2a hl0 hl1
        have heq_B : 10 * η ^ 2 * R * ‖K‖ / 2 * l * (1 - l) * (p₁ a - p₂ a) ^ 2 =
            5 * η ^ 2 * R * ‖K‖ * l * (1 - l) * (p₁ a - p₂ a) ^ 2 := by ring
        rw [heq_B] at hstep
        exact hstep
      have hq_diff : |q0 s wm - ((1 - l) * q0 s w₁ + l * q0 s w₂)| ≤
          4 * η ^ 2 * R * l * (1 - l) * ‖q₁ - q₂‖ ^ 2 := by
        have hmono_abs : 3 / 2 * ‖K‖ * |q0 s wm - ((1 - l) * q0 s w₁ + l * q0 s w₂)| ≤ |h qm - h qbar| := by
          rw [hqbar_eq]
          rcases le_total (q0 s wm) ((1 - l) * q0 s w₁ + l * q0 s w₂) with hle | hle
          · rw [abs_of_nonpos (by linarith), abs_sub_comm]
            have hstep := hh_mono wm hwmD _ _ (abs_le.mpr hmm) hqbar_u hle
            exact (by linarith : 3 / 2 * ‖K‖ * -(q0 s wm - ((1 - l) * q0 s w₁ + l * q0 s w₂)) ≤
              h (mk3 ((1 - l) * q0 s w₁ + l * q0 s w₂, wm)) - h qm).trans (le_abs_self _)
          · rw [abs_of_nonneg (by linarith)]
            have hstep := hh_mono wm hwmD _ _ hqbar_u (abs_le.mpr hmm) hle
            exact hstep.trans (le_abs_self _)
        have hqm_eq : h qm = s := hem
        rw [hqm_eq, abs_sub_comm s] at hmono_abs
        have hpos_fac : 0 ≤ η ^ 2 * R * l * (1 - l) * ‖q₁ - q₂‖ ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg η) hRpos.le) hl0) (sub_nonneg.mpr hl1)) (sq_nonneg _)
        have hchain : 3 / 2 * ‖K‖ * |q0 s wm - ((1 - l) * q0 s w₁ + l * q0 s w₂)| ≤
            3 / 2 * ‖K‖ * (4 * η ^ 2 * R * l * (1 - l) * ‖q₁ - q₂‖ ^ 2) := by
          have h56 : 5 * η ^ 2 * R * ‖K‖ * l * (1 - l) * ‖q₁ - q₂‖ ^ 2 ≤
              6 * η ^ 2 * R * ‖K‖ * l * (1 - l) * ‖q₁ - q₂‖ ^ 2 := by
            have : 0 ≤ ‖K‖ * (η ^ 2 * R * l * (1 - l) * ‖q₁ - q₂‖ ^ 2) := mul_nonneg hKpos.le hpos_fac
            linarith only [this,
              show 5 * η ^ 2 * R * ‖K‖ * l * (1 - l) * ‖q₁ - q₂‖ ^ 2 =
                5 * (‖K‖ * (η ^ 2 * R * l * (1 - l) * ‖q₁ - q₂‖ ^ 2)) by ring,
              show 6 * η ^ 2 * R * ‖K‖ * l * (1 - l) * ‖q₁ - q₂‖ ^ 2 =
                6 * (‖K‖ * (η ^ 2 * R * l * (1 - l) * ‖q₁ - q₂‖ ^ 2)) by ring]
          have h6eq : 3 / 2 * ‖K‖ * (4 * η ^ 2 * R * l * (1 - l) * ‖q₁ - q₂‖ ^ 2) =
              6 * η ^ 2 * R * ‖K‖ * l * (1 - l) * ‖q₁ - q₂‖ ^ 2 := by ring
          linarith only [hmono_abs, hh_err, h56, h6eq]
        exact le_of_mul_le_mul_left hchain (by positivity)
      have hg_diff : |g qm - g qbar| ≤ 12 * R * |q0 s wm - ((1 - l) * q0 s w₁ + l * q0 s w₂)| := by
        rw [hqbar_eq]
        let φ : ℝ → ℝ := fun u => g (mk3 (u, wm))
        have hφd : ∀ u ∈ Set.Icc (-(3 * R)) (3 * R),
            ∃ d : ℝ, HasDerivAt φ d u ∧ |d| ≤ 12 * R := by
          intro u hu
          let p := L.symm (mk3 (u, wm))
          let e0 := L.symm (EuclideanSpace.single 0 (1 : ℝ))
          have hp : ‖p‖ ≤ 4 * R := by rw [L.symm.norm_map]; exact hmk_le_4R u wm (abs_le.mpr hu) hwmD
          have he0 : ‖e0‖ = 1 := by simp [e0, L.symm.norm_map]
          have hfun : φ = fun x => ∑ a : Fin 3, w1 n₀ s₀ μ (p a + (x - u) * e0 a) := by
            funext x; dsimp [φ, g, W3]
            have hpt : mk3 (x, wm) = mk3 (u, wm) + (x - u) • (EuclideanSpace.single 0 (1 : ℝ) : Mom 3) := by
              ext a; fin_cases a <;> simp [mk3]
            rw [hpt, map_add, map_smul]
            refine Finset.sum_congr rfl fun a _ => by simp [p, e0]
          refine ⟨∑ a : Fin 3, w1' n₀ s₀ μ (p a) * e0 a, ?_, ?_⟩
          · rw [hfun]
            refine HasDerivAt.fun_sum fun a _ => ?_
            have hl : HasDerivAt (fun x : ℝ => p a + (x - u) * e0 a) (e0 a) u := by
              have h1 : HasDerivAt (fun x : ℝ => x - u) 1 u := by
                simpa using (hasDerivAt_id u).fun_sub (hasDerivAt_const u u)
              simpa using (hasDerivAt_const u (p a)).fun_add (h1.mul_const (e0 a))
            have hw := hasDerivAt_w1 (n₀ := n₀) hs hμ (p a + (u - u) * e0 a)
            have hd := HasDerivAt.comp u hw hl
            rw [sub_self, zero_mul, add_zero] at hd
            exact hd
          · have hcoord : ∀ a : Fin 3, |w1' n₀ s₀ μ (p a)| ≤ 3 * |p a| := fun a => by
              have hpa : |p a| ≤ M := ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p a : |p a| ≤ ‖p‖).trans hp).trans
                (by dsimp [M]; linarith)
              have hw1' := abs_w1'_sub hn hs hμ hη (p a)
              have hcube : η ^ 2 / 3 * |p a| ^ 3 ≤ |p a| := by
                have hp2 : |p a| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hpa 2
                have h1 : η ^ 2 * |p a| ^ 2 ≤ 1 / 40 := (mul_le_mul_of_nonneg_left hp2 (sq_nonneg η)).trans hηM2
                have e : η ^ 2 / 3 * |p a| ^ 3 = (η ^ 2 * |p a| ^ 2) / 3 * |p a| := by ring
                rw [e]; nlinarith only [h1, abs_nonneg (p a)]
              have htri := abs_sub_abs_le_abs_sub (w1' n₀ s₀ μ (p a)) (2 * p a)
              have h2a : |2 * p a| = 2 * |p a| := by rw [abs_mul, abs_of_pos two_pos]
              linarith only [hw1', hcube, htri, h2a]
            calc |∑ a : Fin 3, w1' n₀ s₀ μ (p a) * e0 a|
                ≤ ∑ a : Fin 3, |w1' n₀ s₀ μ (p a)| * |e0 a| := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by rw [abs_mul])
              _ ≤ ∑ a : Fin 3, (3 * |p a|) * |e0 a| :=
                  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hcoord a) (abs_nonneg _)
              _ = 3 * ∑ a : Fin 3, |p a| * |e0 a| := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
              _ ≤ 3 * (‖p‖ * ‖e0‖) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a : Fin 3 => |p a|) (fun a : Fin 3 => |e0 a|)
                  simp_rw [sq_abs] at hcs
                  have hpeq : Real.sqrt (∑ a : Fin 3, p a ^ 2) = ‖p‖ := by
                    rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg p)]
                  have heeq : Real.sqrt (∑ a : Fin 3, e0 a ^ 2) = ‖e0‖ := by
                    rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg e0)]
                  rwa [hpeq, heeq] at hcs
              _ ≤ 12 * R := by rw [he0, mul_one]; linarith
        have hmvt := (convex_Icc (-(3 * R)) (3 * R)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := φ) (f' := deriv φ)
          (fun u hu => by obtain ⟨d, hd, _⟩ := hφd u hu; rw [hd.deriv]; exact hd.hasDerivWithinAt)
          (fun u hu => by obtain ⟨d, hd, hdb⟩ := hφd u hu; rw [hd.deriv, Real.norm_eq_abs]; exact hdb)
          (abs_le.mp hqbar_u) hmm
        simpa [Real.norm_eq_abs, φ] using hmvt
      have hnorm_ge : (w₁.1 - w₂.1) ^ 2 + (w₁.2 - w₂.2) ^ 2 ≤ ‖q₁ - q₂‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp [PiLp.sub_apply, q₁, q₂, mk3]
        nlinarith only [sq_nonneg (q0 s w₁ - q0 s w₂)]
      have hcomb : |g qm - g qbar| ≤ 48 * (η ^ 2 * R ^ 2) * l * (1 - l) * ‖q₁ - q₂‖ ^ 2 := by
        calc |g qm - g qbar| ≤ 12 * R * (4 * η ^ 2 * R * l * (1 - l) * ‖q₁ - q₂‖ ^ 2) :=
              hg_diff.trans (mul_le_mul_of_nonneg_left hq_diff (by positivity))
          _ = 48 * (η ^ 2 * R ^ 2) * l * (1 - l) * ‖q₁ - q₂‖ ^ 2 := by ring
      have h48 : 48 * (η ^ 2 * R ^ 2) ≤ 1 / 2 := by linarith
      have hfactor : 0 ≤ l * (1 - l) * ‖q₁ - q₂‖ ^ 2 := mul_nonneg (mul_nonneg hl0 (sub_nonneg.mpr hl1)) (sq_nonneg _)
      have h14 : 1 / 4 * l * (1 - l) * ((w₁.1 - w₂.1) ^ 2 + (w₁.2 - w₂.2) ^ 2) ≤
          1 / 4 * l * (1 - l) * ‖q₁ - q₂‖ ^ 2 := by
        nlinarith [mul_nonneg hl0 (sub_nonneg.mpr hl1)]
      have hgab := (abs_le.mp hcomb).2
      dsimp only [G]
      nlinarith only [hg_sc, hgab, h48, hfactor, h14]
  have hmp1 : MeasurePreserving (fun p : Mom 3 => (fun a : Fin 3 => p a)) volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hmp2 : MeasurePreserving (fun p : Fin 3 → ℝ => (p 0, (p 1, p 2))) volume volume := by
    have h1 : MeasurePreserving (fun p : Fin 3 → ℝ => (p 0, fun i : Fin 2 => p i.succ)) volume volume := by
      have h0 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
      have heq : (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) : (Fin 3 → ℝ) → ℝ × (Fin 2 → ℝ)) =
          fun p => (p 0, fun i : Fin 2 => p i.succ) := by funext p; ext <;> rfl
      rwa [heq] at h0
    exact ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp h1
  have hmp : MeasurePreserving (fun p : Mom 3 => (p 0, (p 1, p 2))) volume volume := hmp2.comp hmp1
  have hE_meas : MeasurableSet E := by
    have hg_cont : Continuous g := (continuous_W3 n₀ s₀ μ).comp L.symm.continuous
    have hh_cont : Continuous h := ((continuous_W3 n₀ s₀ μ).comp (L.symm.continuous.add continuous_const)).sub hg_cont
    exact ((isClosed_le continuous_norm continuous_const).inter <|
      (isClosed_le (hg_cont.sub continuous_const |>.abs) continuous_const).inter
        (isClosed_le hh_cont.abs continuous_const)).measurableSet
  let E_prod : Set (ℝ × (ℝ × ℝ)) := mk3 ⁻¹' E
  have hmk_meas : Measurable mk3 := by
    refine (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp (measurable_pi_iff.mpr fun a => ?_)
    fin_cases a
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd
  have hEp_meas : MeasurableSet E_prod := hmk_meas hE_meas
  have hvol_E : (volume : Measure (Mom 3)) E =
      ∫⁻ w : ℝ × ℝ, ∫⁻ u : ℝ, E_prod.indicator (fun _ => (1 : ℝ≥0∞)) (u, w) := by
    rw [← lintegral_indicator_one hE_meas]
    have hcomp : E.indicator (1 : Mom 3 → ℝ≥0∞) =
        fun q => E_prod.indicator (fun _ => (1 : ℝ≥0∞)) (q 0, (q 1, q 2)) := by
      funext q
      have hmk_l : mk3 (q 0, (q 1, q 2)) = q := by ext a; fin_cases a <;> rfl
      have hiff : q ∈ E ↔ (q 0, (q 1, q 2)) ∈ E_prod := by dsimp [E_prod]; rw [Set.mem_preimage, hmk_l]
      by_cases hq : q ∈ E
      · rw [Set.indicator_of_mem hq, Pi.one_apply, Set.indicator_of_mem (hiff.mp hq)]
      · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (mt hiff.mpr hq)]
    rw [hcomp, ← lintegral_map (measurable_const.indicator hEp_meas) hmp.measurable, hmp.map_eq,
      Measure.volume_eq_prod]
    exact lintegral_prod_symm _ (measurable_const.indicator hEp_meas).aemeasurable
  let F_sw : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun p =>
    if p.1 ∈ Set.Icc (-(2 * t)) (2 * t) ∧ p.2 ∈ D ∧ |G p.1 p.2 - 1| ≤ t then 1 else 0
  have hF_meas : Measurable F_sw := by
    have hq0_joint : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => q0 p.1 p.2) (Set.Icc (-(2 * t)) (2 * t) ×ˢ D) := by
      rw [Metric.continuousOn_iff]
      intro p₁ hp₁ ε hε
      let δ := min (ε * ‖K‖ / 2) (15 * ε)
      refine ⟨δ, by positivity, fun p₂ hp₂ hdist => ?_⟩
      have hd_s : |p₂.1 - p₁.1| < δ := (le_max_left _ _).trans_lt hdist
      have hd_w : dist p₂.2 p₁.2 < δ := (le_max_right _ _).trans_lt hdist
      have h1 : |q0 p₂.1 p₂.2 - q0 p₂.1 p₁.2| < ε / 2 := by
        have hlip := hq0_lip p₂.1 hp₂.1 p₂.2 hp₂.2 p₁.2 hp₁.2
        have h1a : |p₂.2.1 - p₁.2.1| < 15 * ε := ((le_max_left _ _).trans_lt hd_w).trans_le (min_le_right _ _)
        have h1b : |p₂.2.2 - p₁.2.2| < 15 * ε := ((le_max_right _ _).trans_lt hd_w).trans_le (min_le_right _ _)
        have hsq : (p₂.2.1 - p₁.2.1) ^ 2 + (p₂.2.2 - p₁.2.2) ^ 2 < (30 * ε) ^ 2 := by
          have s1 : (p₂.2.1 - p₁.2.1) ^ 2 < (15 * ε) ^ 2 := by
            rw [← sq_abs]; exact pow_lt_pow_left₀ h1a (abs_nonneg _) two_ne_zero
          have s2 : (p₂.2.2 - p₁.2.2) ^ 2 < (15 * ε) ^ 2 := by
            rw [← sq_abs]; exact pow_lt_pow_left₀ h1b (abs_nonneg _) two_ne_zero
          have h15 : (15 * ε) ^ 2 + (15 * ε) ^ 2 < (30 * ε) ^ 2 := by
            have : 0 < ε ^ 2 := sq_pos_of_pos hε
            linarith only [this, show (15 * ε) ^ 2 + (15 * ε) ^ 2 = 450 * ε ^ 2 by ring,
              show (30 * ε) ^ 2 = 900 * ε ^ 2 by ring]
          linarith only [s1, s2, h15]
        have hrt : Real.sqrt ((p₂.2.1 - p₁.2.1) ^ 2 + (p₂.2.2 - p₁.2.2) ^ 2) < 30 * ε := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 30 * ε)]
          exact Real.sqrt_lt_sqrt (by positivity) hsq
        linarith only [hlip, hrt]
      have h2 : |q0 p₂.1 p₁.2 - q0 p₁.1 p₁.2| < ε / 2 := by
        obtain ⟨hm1, he1⟩ := hq0_spec p₁.1 hp₁.1 p₁.2 hp₁.2
        obtain ⟨hm2, he2⟩ := hq0_spec p₂.1 hp₂.1 p₁.2 hp₁.2
        have hmono_abs : 3 / 2 * ‖K‖ * |q0 p₂.1 p₁.2 - q0 p₁.1 p₁.2| ≤ |p₂.1 - p₁.1| := by
          calc 3 / 2 * ‖K‖ * |q0 p₂.1 p₁.2 - q0 p₁.1 p₁.2|
              ≤ |h (mk3 (q0 p₂.1 p₁.2, p₁.2)) - h (mk3 (q0 p₁.1 p₁.2, p₁.2))| := by
                rcases le_total (q0 p₂.1 p₁.2) (q0 p₁.1 p₁.2) with hle | hle
                · rw [abs_of_nonpos (by linarith only [hle]), abs_sub_comm]
                  have hstep := hh_mono p₁.2 hp₁.2 (q0 p₂.1 p₁.2) (q0 p₁.1 p₁.2) (abs_le.mpr hm2) (abs_le.mpr hm1) hle
                  exact (by linarith only [hstep] : 3 / 2 * ‖K‖ * -(q0 p₂.1 p₁.2 - q0 p₁.1 p₁.2) ≤
                    h (mk3 (q0 p₁.1 p₁.2, p₁.2)) - h (mk3 (q0 p₂.1 p₁.2, p₁.2))).trans (le_abs_self _)
                · rw [abs_of_nonneg (by linarith only [hle])]
                  exact (hh_mono p₁.2 hp₁.2 (q0 p₁.1 p₁.2) (q0 p₂.1 p₁.2) (abs_le.mpr hm1) (abs_le.mpr hm2) hle).trans (le_abs_self _)
            _ = |p₂.1 - p₁.1| := by rw [he1, he2]
        have hds : |p₂.1 - p₁.1| < ε * ‖K‖ / 2 := hd_s.trans_le (min_le_left _ _)
        nlinarith
      rw [Real.dist_eq]
      have htri := abs_add_le (q0 p₂.1 p₂.2 - q0 p₂.1 p₁.2) (q0 p₂.1 p₁.2 - q0 p₁.1 p₁.2)
      have e : q0 p₂.1 p₂.2 - q0 p₂.1 p₁.2 + (q0 p₂.1 p₁.2 - q0 p₁.1 p₁.2) = q0 p₂.1 p₂.2 - q0 p₁.1 p₁.2 := by ring
      rw [e] at htri; linarith
    have hK_closed : IsClosed (Set.Icc (-(2 * t)) (2 * t) ×ˢ D) :=
      isClosed_Icc.prod (isClosed_le (by fun_prop) continuous_const)
    have hG_joint : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2) (Set.Icc (-(2 * t)) (2 * t) ×ˢ D) := by
      have hmk_c : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => mk3 (q0 p.1 p.2, p.2)) (Set.Icc (-(2 * t)) (2 * t) ×ˢ D) :=
        (PiLp.continuous_toLp 2 _).continuousOn.comp
          (continuousOn_pi.mpr fun a => by
            fin_cases a
            · exact hq0_joint
            · exact (continuous_fst.comp continuous_snd).continuousOn
            · exact (continuous_snd.comp continuous_snd).continuousOn)
          (fun _ _ => Set.mem_univ _)
      exact ((continuous_W3 n₀ s₀ μ).comp L.symm.continuous).continuousOn.comp hmk_c (fun _ _ => Set.mem_univ _)
    have hset_closed : IsClosed {p : ℝ × (ℝ × ℝ) | p.1 ∈ Set.Icc (-(2 * t)) (2 * t) ∧ p.2 ∈ D ∧ |G p.1 p.2 - 1| ≤ t} := by
      let S0 := Set.Icc (-(2 * t)) (2 * t) ×ˢ D
      have hsub : IsClosed {x : ↥S0 | |G x.1.1 x.1.2 - 1| ≤ t} :=
        isClosed_le ((hG_joint.comp_continuous continuous_subtype_val (fun x => x.2)).sub continuous_const |>.abs)
          continuous_const
      have heq : {p : ℝ × (ℝ × ℝ) | p.1 ∈ Set.Icc (-(2 * t)) (2 * t) ∧ p.2 ∈ D ∧ |G p.1 p.2 - 1| ≤ t} =
          Subtype.val '' {x : ↥S0 | |G x.1.1 x.1.2 - 1| ≤ t} := by
        ext p; constructor
        · intro hp; exact ⟨⟨p, ⟨hp.1, hp.2.1⟩⟩, hp.2.2, rfl⟩
        · rintro ⟨⟨p, hp1⟩, hp2, rfl⟩; exact ⟨hp1.1, hp1.2, hp2⟩
      rw [heq]
      exact hK_closed.isClosedMap_subtype_val _ hsub
    exact Measurable.ite hset_closed.measurableSet measurable_const measurable_const
  have hinner_u : ∀ w : ℝ × ℝ,
      (∫⁻ u : ℝ, E_prod.indicator (fun _ => (1 : ℝ≥0∞)) (u, w)) ≤
        ENNReal.ofReal (2 / (3 * ‖K‖)) * ∫⁻ s : ℝ, F_sw (s, w) := by
    intro w
    by_cases hwD : w ∈ D
    · have hle_ind : ∀ u : ℝ, E_prod.indicator (fun _ => (1 : ℝ≥0∞)) (u, w) ≤
          (Set.Icc (-(3 * R)) (3 * R)).indicator
            (fun u => ENNReal.ofReal (2 / (3 * ‖K‖)) *
              (ENNReal.ofReal |deriv (fun x : ℝ => h (mk3 (x, w))) u| * F_sw (h (mk3 (u, w)), w))) u := by
        intro u
        by_cases hu : (u, w) ∈ E_prod
        · have huE : mk3 (u, w) ∈ E := hu
          have huR : |u| ≤ R := by
            have h1 := huE.1
            have h2 : u ^ 2 ≤ R ^ 2 := by
              have := hmk_norm_sq u w
              have hn2 : ‖mk3 (u, w)‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
              nlinarith [sq_nonneg w.1, sq_nonneg w.2]
            exact le_of_sq_le_sq (by rwa [sq_abs]) hRpos.le
          have hu3R : u ∈ Set.Icc (-(3 * R)) (3 * R) := abs_le.mp (huR.trans (by linarith))
          rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu3R]
          have hs_mem : h (mk3 (u, w)) ∈ Set.Icc (-(2 * t)) (2 * t) := abs_le.mp huE.2.2
          have hu_eq : u = q0 (h (mk3 (u, w))) w := hq0_uniq _ hs_mem w hwD u hu3R rfl
          have hF1 : F_sw (h (mk3 (u, w)), w) = 1 := by
            dsimp only [F_sw]
            refine ite_eq_left ⟨hs_mem, hwD, ?_⟩
            dsimp only [G]; rw [← hu_eq]; exact huE.2.1
          rw [hF1, mul_one]
          obtain ⟨d, hd, hdge⟩ := hh_deriv0 u w (abs_le.mpr hu3R) hwD
          rw [hd.deriv, abs_of_pos (by linarith : 0 < d), ← ENNReal.ofReal_mul (by positivity)]
          have hge1 : 1 ≤ 2 / (3 * ‖K‖) * d := by
            rw [div_mul_eq_mul_div, one_le_div (by positivity)]; linarith
          simpa using ENNReal.ofReal_le_ofReal hge1
        · rw [Set.indicator_of_notMem hu]; exact bot_le
      refine (lintegral_mono hle_ind).trans ?_
      rw [lintegral_indicator measurableSet_Icc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      have hinj : Set.InjOn (fun x : ℝ => h (mk3 (x, w))) (Set.Icc (-(3 * R)) (3 * R)) := by
        intro x₁ hx₁ x₂ hx₂ heq
        rcases le_total x₁ x₂ with hle | hle
        · have := hh_mono w hwD x₁ x₂ (abs_le.mpr hx₁) (abs_le.mpr hx₂) hle; nlinarith
        · have := hh_mono w hwD x₂ x₁ (abs_le.mpr hx₂) (abs_le.mpr hx₁) hle; nlinarith
      have hcov := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
        (f := fun x : ℝ => h (mk3 (x, w))) (f' := deriv fun x : ℝ => h (mk3 (x, w)))
        (fun x hx => by obtain ⟨d, hd, _⟩ := hh_deriv0 x w (abs_le.mpr hx) hwD; rw [hd.deriv]; exact hd.hasDerivWithinAt)
        hinj (fun s => F_sw (s, w))
      rw [← hcov]
      exact setLIntegral_le_lintegral _ _
    · have h0 : ∀ u : ℝ, E_prod.indicator (fun _ => (1 : ℝ≥0∞)) (u, w) = 0 := fun u => by
        refine Set.indicator_of_notMem (fun hu => hwD ?_) _
        have h1 : ‖mk3 (u, w)‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu.1 2
        rw [hmk_norm_sq] at h1
        dsimp [D]; nlinarith [sq_nonneg u]
      simp_rw [h0, lintegral_zero]; exact bot_le
  rw [hvol_E]
  calc (∫⁻ w : ℝ × ℝ, ∫⁻ u : ℝ, E_prod.indicator (fun _ => (1 : ℝ≥0∞)) (u, w))
      ≤ ∫⁻ w : ℝ × ℝ, ENNReal.ofReal (2 / (3 * ‖K‖)) * ∫⁻ s : ℝ, F_sw (s, w) := lintegral_mono hinner_u
    _ = ENNReal.ofReal (2 / (3 * ‖K‖)) * ∫⁻ w : ℝ × ℝ, ∫⁻ s : ℝ, F_sw (s, w) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (2 / (3 * ‖K‖)) * ∫⁻ s : ℝ, ∫⁻ w : ℝ × ℝ, F_sw (s, w) := by
        congr 1; exact (lintegral_lintegral_swap hF_meas.aemeasurable).symm
    _ ≤ ENNReal.ofReal (2 / (3 * ‖K‖)) *
          ∫⁻ s in Set.Icc (-(2 * t)) (2 * t), ENNReal.ofReal (16 * Real.pi * t) := by
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        rw [← lintegral_indicator measurableSet_Icc]
        refine lintegral_mono fun s => ?_
        by_cases hs : s ∈ Set.Icc (-(2 * t)) (2 * t)
        · rw [Set.indicator_of_mem hs]
          obtain ⟨hGc, hGsc⟩ := hG_sc s hs
          have harea := area_level_set_of_strongly_convex hRpos ht0 (G s) hGc hGsc
          let Sw : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ R ^ 2 ∧ |G s w - 1| ≤ t}
          have heq : (fun w : ℝ × ℝ => F_sw (s, w)) = Sw.indicator (1 : ℝ × ℝ → ℝ≥0∞) := by
            funext w; dsimp only [F_sw, D]
            by_cases h : w ∈ Sw
            · rw [ite_eq_left ⟨hs, h.1, h.2⟩, Set.indicator_of_mem h, Pi.one_apply]
            · rw [ite_eq_right (fun h' => h ⟨h'.2.1, h'.2.2⟩), Set.indicator_of_notMem h]
          rw [heq]
          have hmeas : MeasurableSet Sw := by
            have h1 := hF_meas.comp (measurable_const.prodMk measurable_id : Measurable fun w : ℝ × ℝ => (s, w))
            have hset : Sw = (fun w : ℝ × ℝ => F_sw (s, w)) ⁻¹' {1} := by
              ext w; dsimp only [F_sw, D, Sw, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
              by_cases h : w.1 ^ 2 + w.2 ^ 2 ≤ R ^ 2 ∧ |G s w - 1| ≤ t
              · simp [hs, h]
              · have hnot : ¬(s ∈ Set.Icc (-(2 * t)) (2 * t) ∧ (w.1 ^ 2 + w.2 ^ 2 ≤ R ^ 2) ∧ |G s w - 1| ≤ t) :=
                  fun h' => h ⟨h'.2.1, h'.2.2⟩
                rw [Set.mem_preimage, Set.mem_singleton_iff]
                rw [ite_eq_right hnot]; simp [h]
            rw [hset]; exact h1 (measurableSet_singleton 1)
          rw [lintegral_indicator_one hmeas]
          exact harea
        · rw [Set.indicator_of_notMem hs]
          have h0 : ∀ w : ℝ × ℝ, F_sw (s, w) = 0 := fun w => by dsimp [F_sw]; exact ite_eq_right fun h => hs h.1
          simp_rw [h0, lintegral_zero]; exact le_rfl
    _ = ENNReal.ofReal (2 / (3 * ‖K‖)) * (ENNReal.ofReal (16 * Real.pi * t) * ENNReal.ofReal (4 * t)) := by
        rw [setLIntegral_const, Real.volume_Icc]; congr 3; ring
    _ ≤ ENNReal.ofReal (64 * Real.pi * t ^ 2 / ‖K‖) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 2 / (3 * ‖K‖) * (16 * Real.pi * t * (4 * t)) = 128 / 3 * (Real.pi * t ^ 2 / ‖K‖) := by ring
        have h2 : 64 * Real.pi * t ^ 2 / ‖K‖ = 64 * (Real.pi * t ^ 2 / ‖K‖) := by ring
        have hnn : 0 ≤ Real.pi * t ^ 2 / ‖K‖ := by positivity
        linarith

/-- Layer-cake corollary of Lemma 11.2:
`∫⁻_{‖x‖ ≤ R, |e(x)| ≤ t₀, |e(x+K)| ≤ t₀} (|e(x)| + |e(x+K)|)⁻¹ dx ≤ 128 π t₀ / ‖K‖`. -/
private lemma lintegral_inv_shell_bound {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R : ℝ}
    (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 < η) (hR : 1 ≤ R)
    (hηR : 1024 * η ^ 2 * R ^ 2 ≤ 1)
    (K : Mom 3) (hK0 : K ≠ 0) (hKR : ‖K‖ ≤ R) (t₀ : ℝ) (ht₀ : 0 < t₀) (ht₀R : t₀ ≤ R * ‖K‖) :
    (∫⁻ x in {x : Mom 3 | ‖x‖ ≤ R ∧ |W3 n₀ s₀ μ x - 1| ≤ t₀ ∧ |W3 n₀ s₀ μ (x + K) - 1| ≤ t₀},
        ENNReal.ofReal (1 / (|W3 n₀ s₀ μ x - 1| + |W3 n₀ s₀ μ (x + K) - 1|))) ≤
      ENNReal.ofReal (128 * Real.pi * t₀ / ‖K‖) := by
  have hKpos : 0 < ‖K‖ := norm_pos_iff.mpr hK0
  let S : Set (Mom 3) := {x : Mom 3 | ‖x‖ ≤ R ∧ |W3 n₀ s₀ μ x - 1| ≤ t₀ ∧ |W3 n₀ s₀ μ (x + K) - 1| ≤ t₀}
  let f : Mom 3 → ℝ := fun x => 1 / (|W3 n₀ s₀ μ x - 1| + |W3 n₀ s₀ μ (x + K) - 1|)
  have hf_meas : Measurable f := by
    have hc1 : Continuous fun x : Mom 3 => |W3 n₀ s₀ μ x - 1| :=
      ((continuous_W3 n₀ s₀ μ).sub continuous_const).abs
    have hc2 : Continuous fun x : Mom 3 => |W3 n₀ s₀ μ (x + K) - 1| :=
      (((continuous_W3 n₀ s₀ μ).comp (continuous_id.add continuous_const)).sub continuous_const).abs
    exact measurable_const.div (hc1.add hc2).measurable
  have hS_meas : MeasurableSet S := by
    have hc1 : Continuous fun x : Mom 3 => |W3 n₀ s₀ μ x - 1| :=
      ((continuous_W3 n₀ s₀ μ).sub continuous_const).abs
    have hc2 : Continuous fun x : Mom 3 => |W3 n₀ s₀ μ (x + K) - 1| :=
      (((continuous_W3 n₀ s₀ μ).comp (continuous_id.add continuous_const)).sub continuous_const).abs
    exact ((isClosed_le continuous_norm continuous_const).inter <|
      (isClosed_le hc1 continuous_const).inter (isClosed_le hc2 continuous_const)).measurableSet
  -- Layer-cake on `ν = volume.restrict S`
  have hlc := lintegral_eq_lintegral_meas_lt (volume.restrict S)
    (Filter.Eventually.of_forall fun x => by dsimp [f]; positivity) hf_meas.aemeasurable
  rw [hlc]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 (1 / t₀) ∪ Set.Ioi (1 / t₀) := by
    ext y; constructor
    · intro hy; by_cases h : y ≤ 1 / t₀; exact Or.inl ⟨hy, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (h | h); exact h.1; exact lt_trans (by positivity) h
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1 / t₀)) (Set.Ioi (1 / t₀)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
  rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
  -- Part 1: `y ∈ (0, 1/t₀]`, measure `≤ vol(S) ≤ 64 π t₀² / ‖K‖`
  have hpart1 : (∫⁻ y in Set.Ioc (0 : ℝ) (1 / t₀), (volume.restrict S) {x : Mom 3 | y < f x}) ≤
      ENNReal.ofReal (64 * Real.pi * t₀ / ‖K‖) := by
    have hbd : ∀ y ∈ Set.Ioc (0 : ℝ) (1 / t₀), (volume.restrict S) {x : Mom 3 | y < f x} ≤
        ENNReal.ofReal (64 * Real.pi * t₀ ^ 2 / ‖K‖) := fun y _ => by
      calc (volume.restrict S) {x : Mom 3 | y < f x}
          ≤ (volume.restrict S) Set.univ := measure_mono (Set.subset_univ _)
        _ = volume S := by rw [Measure.restrict_apply_univ]
        _ ≤ ENNReal.ofReal (64 * Real.pi * t₀ ^ 2 / ‖K‖) :=
            shell_measure_bound_3D hn hs hμ hη hη0 hR hηR K hK0 hKR t₀ ht₀ ht₀R
    calc (∫⁻ y in Set.Ioc (0 : ℝ) (1 / t₀), (volume.restrict S) {x : Mom 3 | y < f x})
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) (1 / t₀), ENNReal.ofReal (64 * Real.pi * t₀ ^ 2 / ‖K‖) :=
          setLIntegral_mono_ae' measurableSet_Ioc (Filter.Eventually.of_forall hbd)
      _ = ENNReal.ofReal (64 * Real.pi * t₀ ^ 2 / ‖K‖) * ENNReal.ofReal (1 / t₀) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      _ = ENNReal.ofReal (64 * Real.pi * t₀ / ‖K‖) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [ht₀.ne', hKpos.ne']
  -- Part 2: `y > 1/t₀`, `y < f x` implies `|e(x)| + |e(x+K)| < 1/y ≤ t₀`, so measure `≤ 64 π / (y² ‖K‖)`
  have hpart2 : (∫⁻ y in Set.Ioi (1 / t₀), (volume.restrict S) {x : Mom 3 | y < f x}) ≤
      ENNReal.ofReal (64 * Real.pi * t₀ / ‖K‖) := by
    have hbd : ∀ y ∈ Set.Ioi (1 / t₀), (volume.restrict S) {x : Mom 3 | y < f x} ≤
        ENNReal.ofReal (64 * Real.pi / ‖K‖) * ENNReal.ofReal (y ^ (-2 : ℝ)) := fun y hy => by
      have hy0 : 0 < y := lt_trans (by positivity) hy
      have hiy_le : 1 / y ≤ t₀ := by
        rw [div_le_iff₀ hy0]
        have := (div_lt_iff₀ ht₀).mp hy
        linarith
      have hsub : {x : Mom 3 | y < f x} ∩ S ⊆
          {x : Mom 3 | ‖x‖ ≤ R ∧ |W3 n₀ s₀ μ x - 1| ≤ 1 / y ∧ |W3 n₀ s₀ μ (x + K) - 1| ≤ 1 / y} := by
        intro x ⟨hxf, hxS⟩
        refine ⟨hxS.1, ?_, ?_⟩
        · have hpos : 0 < |W3 n₀ s₀ μ x - 1| + |W3 n₀ s₀ μ (x + K) - 1| := by
            by_contra h0
            have heq0 : |W3 n₀ s₀ μ x - 1| + |W3 n₀ s₀ μ (x + K) - 1| = 0 :=
              le_antisymm (le_of_not_gt h0) (add_nonneg (abs_nonneg _) (abs_nonneg _))
            dsimp [f] at hxf; rw [heq0, div_zero] at hxf; linarith
          have hlt : |W3 n₀ s₀ μ x - 1| + |W3 n₀ s₀ μ (x + K) - 1| < 1 / y := by
            dsimp [f] at hxf
            rw [lt_div_iff₀ hpos] at hxf
            rw [lt_div_iff₀ hy0]; linarith
          linarith [abs_nonneg (W3 n₀ s₀ μ (x + K) - 1)]
        · have hpos : 0 < |W3 n₀ s₀ μ x - 1| + |W3 n₀ s₀ μ (x + K) - 1| := by
            by_contra h0
            have heq0 : |W3 n₀ s₀ μ x - 1| + |W3 n₀ s₀ μ (x + K) - 1| = 0 :=
              le_antisymm (le_of_not_gt h0) (add_nonneg (abs_nonneg _) (abs_nonneg _))
            dsimp [f] at hxf; rw [heq0, div_zero] at hxf; linarith
          have hlt : |W3 n₀ s₀ μ x - 1| + |W3 n₀ s₀ μ (x + K) - 1| < 1 / y := by
            dsimp [f] at hxf
            rw [lt_div_iff₀ hpos] at hxf
            rw [lt_div_iff₀ hy0]; linarith
          linarith [abs_nonneg (W3 n₀ s₀ μ x - 1)]
      rw [Measure.restrict_apply (measurableSet_lt measurable_const hf_meas)]
      refine (measure_mono hsub).trans ?_
      have hsh := shell_measure_bound_3D hn hs hμ hη hη0 hR hηR K hK0 hKR (1 / y) (by positivity) (hiy_le.trans ht₀R)
      refine hsh.trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      field_simp [hy0.ne', hKpos.ne']
    calc (∫⁻ y in Set.Ioi (1 / t₀), (volume.restrict S) {x : Mom 3 | y < f x})
        ≤ ∫⁻ y in Set.Ioi (1 / t₀), ENNReal.ofReal (64 * Real.pi / ‖K‖) * ENNReal.ofReal (y ^ (-2 : ℝ)) :=
          setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall hbd)
      _ = ENNReal.ofReal (64 * Real.pi / ‖K‖) * ∫⁻ y in Set.Ioi (1 / t₀), ENNReal.ofReal (y ^ (-2 : ℝ)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (64 * Real.pi / ‖K‖) * ENNReal.ofReal t₀ := by
          congr 1
          have hi : IntegrableOn (fun y : ℝ => y ^ (-2 : ℝ)) (Set.Ioi (1 / t₀)) :=
            integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by positivity)
          have hval : ∫ y in Set.Ioi (1 / t₀), y ^ (-2 : ℝ) = t₀ := by
            rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by positivity)]
            have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
            rw [h1, Real.rpow_neg_one, one_div, inv_inv]; ring
          rw [← ofReal_integral_eq_lintegral_ofReal hi
            (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => Real.rpow_nonneg (lt_trans (by positivity) hy).le _),
            hval]
      _ = ENNReal.ofReal (64 * Real.pi * t₀ / ‖K‖) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  calc (∫⁻ y in Set.Ioc (0 : ℝ) (1 / t₀), (volume.restrict S) {x : Mom 3 | y < f x}) +
        (∫⁻ y in Set.Ioi (1 / t₀), (volume.restrict S) {x : Mom 3 | y < f x})
      ≤ ENNReal.ofReal (64 * Real.pi * t₀ / ‖K‖) + ENNReal.ofReal (64 * Real.pi * t₀ / ‖K‖) :=
        add_le_add hpart1 hpart2
    _ = ENNReal.ofReal (128 * Real.pi * t₀ / ‖K‖) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-! ## Section 6.1: Cutoff `ψ`, rescaled map `Φ₁`, and everywhere `𝒰 ≥ 0` -/

private def psi1 (r : ℝ) : ℝ := max 0 (min 1 (2 - r))

private lemma psi1_mem (r : ℝ) : 0 ≤ psi1 r ∧ psi1 r ≤ 1 := by
  unfold psi1
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma psi1_eq_one {r : ℝ} (hr : r ≤ 1) : psi1 r = 1 := by
  unfold psi1
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma psi1_eq_zero {r : ℝ} (hr : 2 ≤ r) : psi1 r = 0 := by
  unfold psi1
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma abs_psi1_sub (r s : ℝ) : |psi1 r - psi1 s| ≤ |r - s| := by
  unfold psi1
  calc |max 0 (min 1 (2 - r)) - max 0 (min 1 (2 - s))|
      ≤ |min 1 (2 - r) - min 1 (2 - s)| := by
        rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ 0
    _ ≤ |(2 - r) - (2 - s)| := by
        rw [abs_le]
        rcases le_total 1 (2 - r) with hr | hr <;> rcases le_total 1 (2 - s) with hs | hs
        · rw [min_eq_left hr, min_eq_left hs, sub_self]; constructor <;> linarith [abs_nonneg ((2 - r) - (2 - s))]
        · rw [min_eq_left hr, min_eq_right hs]; constructor <;> linarith [le_abs_self ((2 - r) - (2 - s)), neg_le_abs ((2 - r) - (2 - s))]
        · rw [min_eq_right hr, min_eq_left hs]; constructor <;> linarith [le_abs_self ((2 - r) - (2 - s)), neg_le_abs ((2 - r) - (2 - s))]
        · rw [min_eq_right hr, min_eq_right hs]; exact abs_le.mp le_rfl
    _ = |r - s| := by rw [show (2 - r) - (2 - s) = -(r - s) by ring, abs_neg]

private lemma continuous_psi1 : Continuous psi1 :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))

private def psiCut (R : ℝ) (x : Mom 3) : ℝ := psi1 (‖x‖ / R)

private lemma psiCut_mem (R : ℝ) (x : Mom 3) : 0 ≤ psiCut R x ∧ psiCut R x ≤ 1 := psi1_mem _

private lemma psiCut_eq_one {R : ℝ} (hR : 0 < R) {x : Mom 3} (hx : ‖x‖ ≤ R) : psiCut R x = 1 :=
  psi1_eq_one ((div_le_one hR).mpr hx)

private lemma psiCut_eq_zero {R : ℝ} (hR : 0 < R) {x : Mom 3} (hx : 2 * R ≤ ‖x‖) : psiCut R x = 0 :=
  psi1_eq_zero (by rw [le_div_iff₀ hR]; exact hx)

private lemma abs_psiCut_sub {R : ℝ} (hR : 0 < R) (x y : Mom 3) :
    |psiCut R x - psiCut R y| ≤ ‖x - y‖ / R := by
  calc |psiCut R x - psiCut R y|
      ≤ |‖x‖ / R - ‖y‖ / R| := abs_psi1_sub _ _
    _ = |‖x‖ - ‖y‖| / R := by rw [← sub_div, abs_div, abs_of_pos hR]
    _ ≤ ‖x - y‖ / R := div_le_div_of_nonneg_right (abs_norm_sub_norm_le x y) hR.le

private lemma continuous_psiCut (R : ℝ) : Continuous (psiCut R) :=
  continuous_psi1.comp (continuous_norm.div_const R)

/-- The correction vector `r(t) = ψ(|x|/Rcut) (j(ρ₃₄₈(T(x))) - √θ S(t))`. -/
private def rMap (n₀ s₀ : ℕ) (μ Rcut : ℝ) (t : TorMom 3) : EuclideanSpace ℝ (ScaleIdx n₀ s₀) :=
  psiCut Rcut (tx μ t) •
    (scaleJ n₀ s₀ (rho348 (Tmap n₀ s₀ μ (tx μ t))) - Real.sqrt Cert3D.theta0 • Smap n₀ s₀ μ t)

/-- The rescaled map `Φ₁(t) = √θ q(t) + r(t)`. -/
private def phi1 (n₀ s₀ : ℕ) (μ Rcut : ℝ) (t : TorMom 3) : EuclideanSpace ℝ (ScaleIdx n₀ s₀) :=
  Real.sqrt Cert3D.theta0 • scaleVec n₀ s₀ (scaleG μ t) + rMap n₀ s₀ μ Rcut t

private lemma phi1_in {n₀ s₀ : ℕ} {μ Rcut : ℝ} (hR : 0 < Rcut) {t : TorMom 3} (ht : ‖tx μ t‖ ≤ Rcut) :
    phi1 n₀ s₀ μ Rcut t = scaleJ n₀ s₀ (Cert3D.Phi0 (Tmap n₀ s₀ μ (tx μ t))) := by
  unfold phi1 rMap Smap rho348
  rw [psiCut_eq_one hR ht, one_smul, map_sub, map_smul, smul_sub]
  abel

private lemma rMap_out {n₀ s₀ : ℕ} {μ Rcut : ℝ} (hR : 0 < Rcut) {t : TorMom 3} (ht : 2 * Rcut ≤ ‖tx μ t‖) :
    rMap n₀ s₀ μ Rcut t = 0 := by
  unfold rMap
  rw [psiCut_eq_zero hR ht, zero_smul]

private lemma norm_rho348_le_08 (p : Mom 3) : ‖rho348 p‖ ≤ 0.8 := by
  have hs : Real.sqrt Cert3D.theta0 ≤ 0.59 := by
    have hsq : Real.sqrt Cert3D.theta0 ^ 2 = 0.348 := Real.sq_sqrt (by norm_num [Cert3D.theta0])
    by_contra h
    have hgt : 0.59 < Real.sqrt Cert3D.theta0 := lt_of_not_ge h
    nlinarith
  by_cases hp : ‖p‖ ≤ 1
  · calc ‖rho348 p‖ ≤ (Real.sqrt Cert3D.theta0 + 0.195) * ‖p‖ := norm_rho348_inside p hp
      _ ≤ (0.59 + 0.195) * 1 := mul_le_mul (by linarith) hp (norm_nonneg p) (by norm_num)
      _ ≤ 0.8 := by norm_num
  · have hp1 : 1 ≤ ‖p‖ := le_of_lt (lt_of_not_ge hp)
    have h3 : (1 : ℝ) ≤ ‖p‖ ^ 3 := one_le_pow₀ hp1
    calc ‖rho348 p‖ ≤ Real.sqrt Cert3D.theta0 / ‖p‖ ^ 3 := norm_rho348_outside p hp1
      _ ≤ 0.59 / 1 := div_le_div₀ (by norm_num) hs zero_lt_one h3
      _ ≤ 0.8 := by norm_num

private lemma norm_Tmap_ge_half {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 ≤ η) (hηR : η * R ≤ 1 / 2)
    {x : Mom 3} (hx : ‖x‖ ≤ R) :
    3 / 4 * ‖x‖ ≤ ‖Tmap n₀ s₀ μ x‖ := by
  have hR0 : 0 ≤ R := (norm_nonneg x).trans hx
  have h0R : ‖(0 : Mom 3)‖ ≤ R := by simpa using hR0
  have h1 := norm_Tmap_sub_sub hn hs hμ hη hη0 hR0 hηR hx h0R
  have hT0 : Tmap n₀ s₀ μ 0 = 0 := by ext a; exact T1_zero n₀ s₀ μ
  rw [hT0, sub_zero, sub_zero] at h1
  have htri : ‖x‖ - ‖Tmap n₀ s₀ μ x‖ ≤ ‖Tmap n₀ s₀ μ x - x‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le x (Tmap n₀ s₀ μ x)
  have hηR0 : 0 ≤ η * R := mul_nonneg hη0 ((norm_nonneg x).trans hx)
  have hη2 : η ^ 2 * R ^ 2 / 3 ≤ 1 / 12 := by
    have : (η * R) ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [show (η * R) ^ 2 = η ^ 2 * R ^ 2 by ring]
  nlinarith [norm_nonneg x]

private lemma norm_rMap_le_one {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η Rcut : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 ≤ η) (hR : 1 ≤ Rcut)
    (hηR : η * (2 * Rcut) ≤ 1 / 2) (hηS : 12 * η * Rcut ^ 2 ≤ 0.2) (t : TorMom 3) :
    ‖rMap n₀ s₀ μ Rcut t‖ ≤ 1 := by
  by_cases ht : 2 * Rcut ≤ ‖tx μ t‖
  · rw [rMap_out (by linarith) ht, norm_zero]; exact zero_le_one
  · have htlt : ‖tx μ t‖ ≤ 2 * Rcut := le_of_not_ge ht
    unfold rMap
    rw [norm_smul, Real.norm_of_nonneg (psiCut_mem Rcut (tx μ t)).1]
    have hψ1 : psiCut Rcut (tx μ t) ≤ 1 := (psiCut_mem Rcut (tx μ t)).2
    have h1 : ‖scaleJ n₀ s₀ (rho348 (Tmap n₀ s₀ μ (tx μ t)))‖ ≤ 0.8 := by
      rw [norm_scaleJ hn hs]; exact norm_rho348_le_08 _
    have h2 : ‖Real.sqrt Cert3D.theta0 • Smap n₀ s₀ μ t‖ ≤ 0.2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hs1 : Real.sqrt Cert3D.theta0 ≤ 1 := Real.sqrt_le_one.mpr (by norm_num [Cert3D.theta0])
      have hS := norm_Smap_le hn hs hμ hη hη0 hηR t htlt
      have hsq : ‖tx μ t‖ ^ 2 ≤ (2 * Rcut) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htlt 2
      have hS' : ‖Smap n₀ s₀ μ t‖ ≤ 0.2 := by
        calc ‖Smap n₀ s₀ μ t‖ ≤ 3 * η * ‖tx μ t‖ ^ 2 := hS
          _ ≤ 3 * η * (2 * Rcut) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 12 * η * Rcut ^ 2 := by ring
          _ ≤ 0.2 := hηS
      exact (mul_le_mul hs1 hS' (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have htri : ‖scaleJ n₀ s₀ (rho348 (Tmap n₀ s₀ μ (tx μ t))) - Real.sqrt Cert3D.theta0 • Smap n₀ s₀ μ t‖ ≤ 1 :=
      (norm_sub_le _ _).trans (by linarith)
    exact (mul_le_mul hψ1 htri (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma norm_rMap_le_eps {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η Rcut Rfar ε : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 ≤ η) (hR : 1 ≤ Rcut)
    (hηR : η * (2 * Rcut) ≤ 1 / 2) (hε : 0 < ε) (hRfar : 4 / ε ≤ Rfar) (hRfar2 : 2 ≤ Rfar)
    (hηS : 12 * η * Rcut ^ 2 ≤ ε / 2) {t : TorMom 3} (ht : Rfar ≤ ‖tx μ t‖) :
    ‖rMap n₀ s₀ μ Rcut t‖ ≤ ε := by
  by_cases h2R : 2 * Rcut ≤ ‖tx μ t‖
  · rw [rMap_out (by linarith) h2R, norm_zero]; exact hε.le
  · have htlt : ‖tx μ t‖ ≤ 2 * Rcut := le_of_not_ge h2R
    unfold rMap
    rw [norm_smul, Real.norm_of_nonneg (psiCut_mem Rcut (tx μ t)).1]
    have hψ1 : psiCut Rcut (tx μ t) ≤ 1 := (psiCut_mem Rcut (tx μ t)).2
    have hTge : 3 / 4 * Rfar ≤ ‖Tmap n₀ s₀ μ (tx μ t)‖ :=
      (by linarith : 3 / 4 * Rfar ≤ 3 / 4 * ‖tx μ t‖).trans (norm_Tmap_ge_half hn hs hμ hη hη0 hηR htlt)
    have hT1 : 1 ≤ ‖Tmap n₀ s₀ μ (tx μ t)‖ := by linarith
    have h1 : ‖scaleJ n₀ s₀ (rho348 (Tmap n₀ s₀ μ (tx μ t)))‖ ≤ ε / 2 := by
      rw [norm_scaleJ hn hs]
      have hout := norm_rho348_outside _ hT1
      have hs1 : Real.sqrt Cert3D.theta0 ≤ 1 := Real.sqrt_le_one.mpr (by norm_num [Cert3D.theta0])
      have h3 : (3 / 4 * Rfar) ^ 3 ≤ ‖Tmap n₀ s₀ μ (tx μ t)‖ ^ 3 := pow_le_pow_left₀ (by linarith) hTge 3
      have hdiv : Real.sqrt Cert3D.theta0 / ‖Tmap n₀ s₀ μ (tx μ t)‖ ^ 3 ≤ 1 / (3 / 4 * Rfar) ^ 3 :=
        div_le_div₀ zero_le_one hs1 (by positivity) h3
      have hR3 : 2 / ε ≤ (3 / 4 * Rfar) ^ 3 := by
        have h1' : 3 / ε ≤ 3 / 4 * Rfar := by
          have : 3 / 4 * (4 / ε) = 3 / ε := by ring
          linarith
        have h2' : 1 ≤ 3 / 4 * Rfar := by linarith
        have h3' : 3 / 4 * Rfar ≤ (3 / 4 * Rfar) ^ 3 := by
          have : 1 ≤ (3 / 4 * Rfar) ^ 2 := one_le_pow₀ h2'
          nlinarith
        have h23 : 2 / ε ≤ 3 / ε := div_le_div_of_nonneg_right (by norm_num) hε.le
        linarith
      have hinv : 1 / (3 / 4 * Rfar) ^ 3 ≤ ε / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hR3 (show 0 ≤ ε / 2 by positivity)
        have hcancel : ε / 2 * (2 / ε) = 1 := by field_simp [hε.ne']
        linarith
      linarith
    have h2 : ‖Real.sqrt Cert3D.theta0 • Smap n₀ s₀ μ t‖ ≤ ε / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hs1 : Real.sqrt Cert3D.theta0 ≤ 1 := Real.sqrt_le_one.mpr (by norm_num [Cert3D.theta0])
      have hS := norm_Smap_le hn hs hμ hη hη0 hηR t htlt
      have hsq : ‖tx μ t‖ ^ 2 ≤ (2 * Rcut) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htlt 2
      have hS' : ‖Smap n₀ s₀ μ t‖ ≤ ε / 2 := by
        calc ‖Smap n₀ s₀ μ t‖ ≤ 3 * η * ‖tx μ t‖ ^ 2 := hS
          _ ≤ 3 * η * (2 * Rcut) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 12 * η * Rcut ^ 2 := by ring
          _ ≤ ε / 2 := hηS
      exact (mul_le_mul hs1 hS' (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have htri : ‖scaleJ n₀ s₀ (rho348 (Tmap n₀ s₀ μ (tx μ t))) - Real.sqrt Cert3D.theta0 • Smap n₀ s₀ μ t‖ ≤ ε :=
      (norm_sub_le _ _).trans (by linarith)
    exact (mul_le_mul hψ1 htri (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma continuous_scaleVec_scaleG (n₀ s₀ : ℕ) (μ : ℝ) :
    Continuous fun t : TorMom 3 => scaleVec n₀ s₀ (scaleG μ t) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun x => ?_)
  obtain ⟨a, z, b⟩ := x
  have h : Continuous fun t : TorMom 3 => scaleG μ t a z.1 := by
    unfold scaleG
    exact ((UnitAddTorus.mFourier (stepZ z.1.2 a)).continuous.sub continuous_const).div_const _
  refine continuous_const.mul ?_
  fin_cases b
  · exact Complex.continuous_re.comp h
  · exact Complex.continuous_im.comp h

private lemma measurable_phi1 (n₀ s₀ : ℕ) (μ Rcut : ℝ) : Measurable (phi1 n₀ s₀ μ Rcut) := by
  have hq : Measurable fun t : TorMom 3 => scaleVec n₀ s₀ (scaleG μ t) :=
    (continuous_scaleVec_scaleG n₀ s₀ μ).measurable
  have hT : Measurable fun t : TorMom 3 => Tmap n₀ s₀ μ (tx μ t) :=
    (continuous_Tmap n₀ s₀ μ).measurable.comp (measurable_tx μ)
  have hJ : Continuous (scaleJ n₀ s₀) := (scaleJ n₀ s₀).continuous_of_finiteDimensional
  have hS : Measurable (Smap n₀ s₀ μ) := hq.sub (hJ.measurable.comp hT)
  have hpsi : Measurable fun t : TorMom 3 => psiCut Rcut (tx μ t) :=
    (continuous_psiCut Rcut).measurable.comp (measurable_tx μ)
  have hrho : Measurable fun t : TorMom 3 => scaleJ n₀ s₀ (rho348 (Tmap n₀ s₀ μ (tx μ t))) :=
    hJ.measurable.comp (measurable_rho348.comp hT)
  exact (hq.const_smul (Real.sqrt Cert3D.theta0)).add (hpsi.smul (hrho.sub (hS.const_smul (Real.sqrt Cert3D.theta0))))

private lemma norm_scaleVec_scaleG_sq {n₀ s₀ : ℕ} {μ : ℝ} (hμ : 0 < μ) (t : TorMom 3) :
    ‖scaleVec n₀ s₀ (scaleG μ t)‖ ^ 2 = wS n₀ s₀ μ t := by
  rw [norm_scaleVec, wS_eq n₀ s₀ hμ]

private lemma norm_scaleVec_scaleG_sub_sq {n₀ s₀ : ℕ} {μ : ℝ} (hμ : 0 < μ) (t t' : TorMom 3) :
    ‖scaleVec n₀ s₀ (scaleG μ t) - scaleVec n₀ s₀ (scaleG μ t')‖ ^ 2 = wS n₀ s₀ μ (t - t') := by
  rw [scaleVec_sub, norm_scaleVec, wS_eq n₀ s₀ hμ]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
  have h : ‖scaleG μ t a z - scaleG μ t' a z‖ = ‖scaleG μ (t - t') a z‖ := by
    rw [scaleG, scaleG, scaleG, ← sub_div, sub_sub_sub_cancel_right, norm_div, norm_div, mFourier_sub_norm]
  rw [h]

/-- Helper: `pairU` and `pairBeta` of `phi1` written in terms of `q = scaleVec (scaleG)` and `r = rMap`. -/
private lemma pairU_phi1_eq {n₀ s₀ : ℕ} {μ : ℝ} (hμ : 0 < μ) (Rcut : ℝ) (t t' : TorMom 3) :
    pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t t' =
      |‖scaleVec n₀ s₀ (scaleG μ t)‖ ^ 2 - 1| + |‖scaleVec n₀ s₀ (scaleG μ t')‖ ^ 2 - 1| -
        ‖Real.sqrt Cert3D.theta0 • (scaleVec n₀ s₀ (scaleG μ t) - scaleVec n₀ s₀ (scaleG μ t')) +
          (rMap n₀ s₀ μ Rcut t - rMap n₀ s₀ μ Rcut t')‖ ^ 2 := by
  unfold pairU phi1
  rw [norm_scaleVec_scaleG_sq hμ t, norm_scaleVec_scaleG_sq hμ t']
  have hsub : Real.sqrt Cert3D.theta0 • scaleVec n₀ s₀ (scaleG μ t) + rMap n₀ s₀ μ Rcut t -
      (Real.sqrt Cert3D.theta0 • scaleVec n₀ s₀ (scaleG μ t') + rMap n₀ s₀ μ Rcut t') =
      Real.sqrt Cert3D.theta0 • (scaleVec n₀ s₀ (scaleG μ t) - scaleVec n₀ s₀ (scaleG μ t')) +
        (rMap n₀ s₀ μ Rcut t - rMap n₀ s₀ μ Rcut t') := by module
  rw [hsub]

private lemma pairE_wS_eq {n₀ s₀ : ℕ} {μ : ℝ} (hμ : 0 < μ) (t t' : TorMom 3) :
    pairE Cert3D.theta0 (wS n₀ s₀ μ) 1 t t' =
      (‖scaleVec n₀ s₀ (scaleG μ t)‖ ^ 2 - 1) + (‖scaleVec n₀ s₀ (scaleG μ t')‖ ^ 2 - 1) -
        Cert3D.theta0 * ‖scaleVec n₀ s₀ (scaleG μ t) - scaleVec n₀ s₀ (scaleG μ t')‖ ^ 2 := by
  unfold pairE
  rw [norm_scaleVec_scaleG_sq hμ t, norm_scaleVec_scaleG_sq hμ t', norm_scaleVec_scaleG_sub_sq hμ t t']

/-- On pairs inside `B_{Rcut} × B_{Rcut}`, `pairU (wS) 1 phi1 t t' = U₀(T(x), T(x')) ≥ 0.131 (|e| + |e'|)`. -/
private lemma pairU_phi1_in {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ Rcut : ℝ} (hμ : 0 < μ) (hR : 0 < Rcut)
    {t t' : TorMom 3} (ht : ‖tx μ t‖ ≤ Rcut) (ht' : ‖tx μ t'‖ ≤ Rcut) :
    pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t t' =
      pairU Cert3D.wSq 1 Cert3D.Phi0 (Tmap n₀ s₀ μ (tx μ t)) (Tmap n₀ s₀ μ (tx μ t')) := by
  unfold pairU Cert3D.wSq
  rw [phi1_in hR ht, phi1_in hR ht', ← map_sub, norm_scaleJ hn hs, norm_Tmap_sq hμ t, norm_Tmap_sq hμ t']

/-- Measure-zero sphere preimage under `Tmap ∘ tx`: a.e. `t : TorMom 3` satisfies `wS t ≠ 1`. -/
private lemma ae_wS_ne_one {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η Rcut : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 ≤ η) (hR : 1 ≤ Rcut) (hηR : η * Rcut ≤ 1 / 2)
    (hfar : ∀ t : TorMom 3, Rcut < ‖tx μ t‖ → 300 ≤ wS n₀ s₀ μ t) :
    ∀ᵐ t : TorMom 3, wS n₀ s₀ μ t ≠ 1 := by
  rw [ae_iff]
  have hsub : {t : TorMom 3 | ¬wS n₀ s₀ μ t ≠ 1} ⊆
      tx μ ⁻¹' ({x : Mom 3 | (∀ a : Fin 3, x a ∈ Set.Icc (-Rcut) Rcut) ∧ ‖Tmap n₀ s₀ μ x‖ = 1}) := by
    intro t ht
    simp only [Set.mem_setOf_eq, not_not] at ht
    have htR : ‖tx μ t‖ ≤ Rcut := by
      by_contra hgt
      have := hfar t (lt_of_not_ge hgt)
      linarith
    refine ⟨fun a => abs_le.mp ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (tx μ t) a :
        |tx μ t a| ≤ ‖tx μ t‖).trans htR), ?_⟩
    have hsq : ‖Tmap n₀ s₀ μ (tx μ t)‖ ^ 2 = 1 := by rw [norm_Tmap_sq hμ t, ht]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq
  let S0 : Set (Mom 3) := {x : Mom 3 | (∀ a : Fin 3, x a ∈ Set.Icc (-Rcut) Rcut) ∧ ‖Tmap n₀ s₀ μ x‖ = 1}
  have hS0_meas : MeasurableSet S0 := by
    have hcube : MeasurableSet {x : Mom 3 | ∀ a : Fin 3, x a ∈ Set.Icc (-Rcut) Rcut} := by
      have : {x : Mom 3 | ∀ a : Fin 3, x a ∈ Set.Icc (-Rcut) Rcut} =
          ⋂ a : Fin 3, (fun x : Mom 3 => x a) ⁻¹' Set.Icc (-Rcut) Rcut := by ext x; simp
      rw [this]; exact MeasurableSet.iInter fun a => (PiLp.continuous_apply 2 _ a).measurable measurableSet_Icc
    have hsph : MeasurableSet {x : Mom 3 | ‖Tmap n₀ s₀ μ x‖ = 1} :=
      ((continuous_Tmap n₀ s₀ μ).norm.measurable) (measurableSet_singleton 1)
    exact hcube.inter hsph
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply (measurable_tx μ) hS0_meas, map_tx hμ, Measure.smul_apply]
  suffices hvol : (volume : Measure (Mom 3)) S0 = 0 by
    have hm0 : (momMeasure 3) S0 = 0 := by unfold momMeasure; rw [Measure.smul_apply, hvol, smul_zero]
    have hres : (momMeasure 3).restrict (boxS μ) S0 = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hm0.le)
    rw [hres, smul_zero]
  -- By `lintegral_Tmap_cube` on `1_{Metric.sphere 0 1}`:
  have hcov := lintegral_Tmap_cube hn hs hμ hη hη0 (by linarith) hηR
    ((Metric.sphere (0 : Mom 3) 1).indicator fun _ => (1 : ℝ≥0∞))
    (measurable_const.indicator Metric.isClosed_sphere.measurableSet)
  have hzero : (∫⁻ y in Tmap n₀ s₀ μ '' {x : Mom 3 | ∀ a : Fin 3, x a ∈ Set.Icc (-Rcut) Rcut},
      (Metric.sphere (0 : Mom 3) 1).indicator (fun _ => (1 : ℝ≥0∞)) y) = 0 := by
    have hle : (∫⁻ y in Tmap n₀ s₀ μ '' {x : Mom 3 | ∀ a : Fin 3, x a ∈ Set.Icc (-Rcut) Rcut},
        (Metric.sphere (0 : Mom 3) 1).indicator (fun _ => (1 : ℝ≥0∞)) y) ≤
        ∫⁻ y : Mom 3, (Metric.sphere (0 : Mom 3) 1).indicator (fun _ => (1 : ℝ≥0∞)) y :=
      setLIntegral_le_lintegral _ _
    have hs0 : (∫⁻ y : Mom 3, (Metric.sphere (0 : Mom 3) 1).indicator (fun _ => (1 : ℝ≥0∞)) y) = 0 := by
      change (∫⁻ y : Mom 3, (Metric.sphere (0 : Mom 3) 1).indicator (1 : Mom 3 → ℝ≥0∞) y) = 0
      rw [lintegral_indicator_one Metric.isClosed_sphere.measurableSet, Measure.addHaar_sphere]
    exact nonpos_iff_eq_zero.mp (hle.trans hs0.le)
  rw [hzero] at hcov
  have hjac_ge : ∀ x ∈ {x : Mom 3 | ∀ a : Fin 3, x a ∈ Set.Icc (-Rcut) Rcut},
      (1 / 2 : ℝ) ≤ ∏ a : Fin 3, T1' n₀ s₀ μ (x a) := fun x hx => by
    have hfac : ∀ a : Fin 3, (11 / 12 : ℝ) ≤ T1' n₀ s₀ μ (x a) := fun a => by
      have h1 := abs_T1'_sub hn hs hμ hη hη0 hηR (abs_le.mpr (hx a))
      have hxa2 : x a ^ 2 ≤ Rcut ^ 2 := by
        rw [← sq_abs (x a)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hx a)) 2
      have hηR0 : 0 ≤ η * Rcut := mul_nonneg hη0 (by linarith)
      have hη2 : η ^ 2 * Rcut ^ 2 ≤ 1 / 4 := by nlinarith [show (η * Rcut) ^ 2 = η ^ 2 * Rcut ^ 2 by ring]
      have := (abs_le.mp h1).1
      nlinarith [sq_nonneg η]
    rw [Fin.prod_univ_three]
    have h0 := hfac 0; have h1 := hfac 1; have h2 := hfac 2
    nlinarith [mul_le_mul h0 h1 (by norm_num) (by linarith)]
  have hle_S0 : ENNReal.ofReal (1 / 2) * volume S0 ≤ 0 := by
    rw [← lintegral_indicator_one hS0_meas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hcov]
    have hcube_meas : MeasurableSet {x : Mom 3 | ∀ a : Fin 3, x a ∈ Set.Icc (-Rcut) Rcut} := by
      have : {x : Mom 3 | ∀ a : Fin 3, x a ∈ Set.Icc (-Rcut) Rcut} =
          ⋂ a : Fin 3, (fun x : Mom 3 => x a) ⁻¹' Set.Icc (-Rcut) Rcut := by ext x; simp
      rw [this]; exact MeasurableSet.iInter fun a => (PiLp.continuous_apply 2 _ a).measurable measurableSet_Icc
    rw [← lintegral_indicator hcube_meas]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ S0
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ {x : Mom 3 | ∀ a : Fin 3, x a ∈ Set.Icc (-Rcut) Rcut} from hx.1)]
      have hsph : Tmap n₀ s₀ μ x ∈ Metric.sphere (0 : Mom 3) 1 := by simpa [Metric.mem_sphere] using hx.2
      rw [Set.indicator_of_mem hsph, Pi.one_apply, mul_one, mul_one]
      exact ENNReal.ofReal_le_ofReal (hjac_ge x hx.1)
    · rw [Set.indicator_of_notMem hx, mul_zero]; exact bot_le
  have hmul0 : ENNReal.ofReal (1 / 2) * volume S0 = 0 := nonpos_iff_eq_zero.mp hle_S0
  rcases mul_eq_zero.mp hmul0 with h1 | h2
  · exfalso; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne' h1
  · exact h2

/-! ## Section 6.2: Elementary 1D/2D `dSet` and radial tail integral helpers -/

/-- Radial tail bound: `∫_{‖p‖ > r} ‖p‖^{-6} dm₃(p) ≤ 1 / r³` for `r ≥ 1`. -/
private lemma radial_tail_r6 {r : ℝ} (hr : 1 ≤ r) :
    Integrable (fun p : Mom 3 => if r < ‖p‖ then (1 : ℝ) / ‖p‖ ^ 6 else 0) (momMeasure 3) ∧
      ∫ p : Mom 3, (if r < ‖p‖ then (1 : ℝ) / ‖p‖ ^ 6 else 0) ∂momMeasure 3 ≤ 1 / r ^ 3 := by
  have hr0 : 0 < r := by linarith
  let f : ℝ → ℝ := fun u => if r < u then 1 / u ^ 6 else 0
  have hpow : IntegrableOn (fun u : ℝ => u ^ (-4 : ℝ)) (Set.Ioi r) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hr0
  have hf_tail : IntegrableOn (fun u : ℝ => u ^ 2 * f u) (Set.Ioi r) := by
    refine hpow.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_gt : r < u := hu
    have hu0 : 0 < u := lt_trans hr0 hu_gt
    dsimp [f]; rw [ite_eq_left hu_gt, show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    field_simp [hu0.ne']
  have hf_head : IntegrableOn (fun u : ℝ => u ^ 2 * f u) (Set.Ioc 0 r) := by
    refine (integrableOn_zero (μ := volume) (s := Set.Ioc 0 r)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    dsimp [f]; rw [ite_eq_right (not_lt.mpr hu.2), mul_zero]
  have hsets : Set.Ioc 0 r ∪ Set.Ioi r = Set.Ioi 0 := by
    ext u; constructor
    · rintro (h | h); exact h.1; exact lt_trans hr0 h
    · intro hu; by_cases h : u ≤ r; exact Or.inl ⟨hu, h⟩; exact Or.inr (lt_of_not_ge h)
  have hdisj : Disjoint (Set.Ioc 0 r) (Set.Ioi r) := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
  have hf_Ioi : IntegrableOn (fun u : ℝ => u ^ 2 * f u) (Set.Ioi 0) := by
    rw [← hsets]; exact hf_head.union hf_tail
  refine ⟨radial_integrable_3D f hf_Ioi, ?_⟩
  change ∫ p : Mom 3, f ‖p‖ ∂momMeasure 3 ≤ 1 / r ^ 3
  rw [radial_integral_3D f, ← hsets, setIntegral_union hdisj measurableSet_Ioi hf_head hf_tail]
  have hhead0 : ∫ u in Set.Ioc 0 r, u ^ 2 * f u = 0 := by
    calc ∫ u in Set.Ioc 0 r, u ^ 2 * f u = ∫ _ in Set.Ioc 0 r, (0 : ℝ) :=
          setIntegral_congr_fun measurableSet_Ioc fun u hu => by dsimp [f]; rw [ite_eq_right (not_lt.mpr hu.2), mul_zero]
      _ = 0 := integral_zero _ _
  have htail_val : ∫ u in Set.Ioi r, u ^ 2 * f u = 1 / (3 * r ^ 3) := by
    calc ∫ u in Set.Ioi r, u ^ 2 * f u
        = ∫ u in Set.Ioi r, u ^ (-4 : ℝ) :=
          setIntegral_congr_fun measurableSet_Ioi fun u hu => by
            have hu_gt : r < u := hu
            have hu0 : 0 < u := lt_trans hr0 hu_gt
            dsimp [f]; rw [ite_eq_left hu_gt, show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
            field_simp [hu0.ne']
      _ = -r ^ ((-4 : ℝ) + 1) / (-4 + 1) := integral_Ioi_rpow_of_lt (by norm_num) hr0
      _ = 1 / (3 * r ^ 3) := by
          rw [show (-4 : ℝ) + 1 = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
          field_simp [hr0.ne']; ring
  rw [hhead0, zero_add, htail_val]
  have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h1 : 1 / (2 * Real.pi ^ 2) * (1 / (3 * r ^ 3)) = (1 / (6 * Real.pi ^ 2)) * (1 / r ^ 3) := by ring
  rw [h1]
  have h2 : 1 / (6 * Real.pi ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (one_mul _)

/-- Radial tail bound: `∫_{‖p‖ > r} ‖p‖^{-8} dm₃(p) ≤ 1 / r⁵` for `r ≥ 1`. -/
private lemma radial_tail_r8 {r : ℝ} (hr : 1 ≤ r) :
    Integrable (fun p : Mom 3 => if r < ‖p‖ then (1 : ℝ) / ‖p‖ ^ 8 else 0) (momMeasure 3) ∧
      ∫ p : Mom 3, (if r < ‖p‖ then (1 : ℝ) / ‖p‖ ^ 8 else 0) ∂momMeasure 3 ≤ 1 / r ^ 5 := by
  have hr0 : 0 < r := by linarith
  let f : ℝ → ℝ := fun u => if r < u then 1 / u ^ 8 else 0
  have hpow : IntegrableOn (fun u : ℝ => u ^ (-6 : ℝ)) (Set.Ioi r) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-6 : ℝ) < -1) hr0
  have hf_tail : IntegrableOn (fun u : ℝ => u ^ 2 * f u) (Set.Ioi r) := by
    refine hpow.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_gt : r < u := hu
    have hu0 : 0 < u := lt_trans hr0 hu_gt
    dsimp [f]; rw [ite_eq_left hu_gt, show (-6 : ℝ) = ((-6 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    field_simp [hu0.ne']
  have hf_head : IntegrableOn (fun u : ℝ => u ^ 2 * f u) (Set.Ioc 0 r) := by
    refine (integrableOn_zero (μ := volume) (s := Set.Ioc 0 r)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    dsimp [f]; rw [ite_eq_right (not_lt.mpr hu.2), mul_zero]
  have hsets : Set.Ioc 0 r ∪ Set.Ioi r = Set.Ioi 0 := by
    ext u; constructor
    · rintro (h | h); exact h.1; exact lt_trans hr0 h
    · intro hu; by_cases h : u ≤ r; exact Or.inl ⟨hu, h⟩; exact Or.inr (lt_of_not_ge h)
  have hdisj : Disjoint (Set.Ioc 0 r) (Set.Ioi r) := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
  have hf_Ioi : IntegrableOn (fun u : ℝ => u ^ 2 * f u) (Set.Ioi 0) := by
    rw [← hsets]; exact hf_head.union hf_tail
  refine ⟨radial_integrable_3D f hf_Ioi, ?_⟩
  change ∫ p : Mom 3, f ‖p‖ ∂momMeasure 3 ≤ 1 / r ^ 5
  rw [radial_integral_3D f, ← hsets, setIntegral_union hdisj measurableSet_Ioi hf_head hf_tail]
  have hhead0 : ∫ u in Set.Ioc 0 r, u ^ 2 * f u = 0 := by
    calc ∫ u in Set.Ioc 0 r, u ^ 2 * f u = ∫ _ in Set.Ioc 0 r, (0 : ℝ) :=
          setIntegral_congr_fun measurableSet_Ioc fun u hu => by dsimp [f]; rw [ite_eq_right (not_lt.mpr hu.2), mul_zero]
      _ = 0 := integral_zero _ _
  have htail_val : ∫ u in Set.Ioi r, u ^ 2 * f u = 1 / (5 * r ^ 5) := by
    calc ∫ u in Set.Ioi r, u ^ 2 * f u
        = ∫ u in Set.Ioi r, u ^ (-6 : ℝ) :=
          setIntegral_congr_fun measurableSet_Ioi fun u hu => by
            have hu_gt : r < u := hu
            have hu0 : 0 < u := lt_trans hr0 hu_gt
            dsimp [f]; rw [ite_eq_left hu_gt, show (-6 : ℝ) = ((-6 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
            field_simp [hu0.ne']
      _ = -r ^ ((-6 : ℝ) + 1) / (-6 + 1) := integral_Ioi_rpow_of_lt (by norm_num) hr0
      _ = 1 / (5 * r ^ 5) := by
          rw [show (-6 : ℝ) + 1 = ((-5 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
          field_simp [hr0.ne']; ring
  rw [hhead0, zero_add, htail_val]
  have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h1 : 1 / (2 * Real.pi ^ 2) * (1 / (5 * r ^ 5)) = (1 / (10 * Real.pi ^ 2)) * (1 / r ^ 5) := by ring
  rw [h1]
  have h2 : 1 / (10 * Real.pi ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (one_mul _)

/-- Helper: `∫⁻ x : ℝ, (if s₀ < |x - 1| ∧ |x - 1| ≤ M then ofReal (|x - 1|⁻¹) else 0) ≤ ofReal (2 * log (M / s₀))`. -/
private lemma lintegral_abs_sub_one_inv {s₀ M : ℝ} (hs₀ : 0 < s₀) (hM : s₀ ≤ M) :
    (∫⁻ x : ℝ, if s₀ < |x - 1| ∧ |x - 1| ≤ M then ENNReal.ofReal (1 / |x - 1|) else 0) ≤
      ENNReal.ofReal (2 * Real.log (M / s₀)) := by
  -- Shift `x ↦ x + 1`
  have hsh : (∫⁻ x : ℝ, if s₀ < |x - 1| ∧ |x - 1| ≤ M then ENNReal.ofReal (1 / |x - 1|) else 0) =
      ∫⁻ u : ℝ, if s₀ < |u| ∧ |u| ≤ M then ENNReal.ofReal (1 / |u|) else 0 := by
    have := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun u : ℝ => if s₀ < |u| ∧ |u| ≤ M then ENNReal.ofReal (1 / |u|) else 0) (-1 : ℝ)
    simpa only [sub_eq_add_neg] using this
  rw [hsh]
  -- Split into `u ∈ Ioc s₀ M` and `-u ∈ Ioc s₀ M`
  have hle : ∀ u : ℝ, (if s₀ < |u| ∧ |u| ≤ M then ENNReal.ofReal (1 / |u|) else 0) ≤
      (Set.Ioc s₀ M).indicator (fun t => ENNReal.ofReal (1 / t)) u +
      (Set.Ioc s₀ M).indicator (fun t => ENNReal.ofReal (1 / t)) (-u) := by
    intro u
    by_cases h : s₀ < |u| ∧ |u| ≤ M
    · rw [ite_eq_left h]
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu] at h ⊢
        rw [Set.indicator_of_mem (show u ∈ Set.Ioc s₀ M from h)]; exact le_self_add
      · rw [abs_of_nonpos hu] at h ⊢
        rw [Set.indicator_of_mem (show -u ∈ Set.Ioc s₀ M from h)]; exact le_add_self
    · rw [ite_eq_right h]; exact bot_le
  have h1D : (∫⁻ u : ℝ, (Set.Ioc s₀ M).indicator (fun t => ENNReal.ofReal (1 / t)) u) =
      ENNReal.ofReal (Real.log (M / s₀)) := by
    rw [lintegral_indicator measurableSet_Ioc]
    have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / t) (Set.Icc s₀ M) :=
      continuousOn_const.div continuousOn_id fun t ht => (lt_of_lt_of_le hs₀ ht.1).ne'
    have hi : IntegrableOn (fun t : ℝ => (1 : ℝ) / t) (Set.Ioc s₀ M) :=
      hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hval : ∫ t in Set.Ioc s₀ M, (1 : ℝ) / t = Real.log (M / s₀) := by
      rw [← intervalIntegral.integral_of_le hM]
      simpa only [one_div] using integral_inv_of_pos hs₀ (lt_of_lt_of_le hs₀ hM)
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
        have ht0 : 0 < t := lt_trans hs₀ ht.1; positivity), hval]
  have h1D_neg : (∫⁻ u : ℝ, (Set.Ioc s₀ M).indicator (fun t => ENNReal.ofReal (1 / t)) (-u)) =
      ENNReal.ofReal (Real.log (M / s₀)) := by
    rw [lintegral_neg_eq_self, h1D]
  have hm1 : Measurable fun u : ℝ => (Set.Ioc s₀ M).indicator (fun t => ENNReal.ofReal (1 / t)) u :=
    (ENNReal.measurable_ofReal.comp (measurable_const.div measurable_id)).indicator measurableSet_Ioc
  have hm2 : Measurable fun u : ℝ => (Set.Ioc s₀ M).indicator (fun t => ENNReal.ofReal (1 / t)) (-u) :=
    hm1.comp measurable_neg
  calc (∫⁻ u : ℝ, if s₀ < |u| ∧ |u| ≤ M then ENNReal.ofReal (1 / |u|) else 0)
      ≤ ∫⁻ u : ℝ, ((Set.Ioc s₀ M).indicator (fun t => ENNReal.ofReal (1 / t)) u +
          (Set.Ioc s₀ M).indicator (fun t => ENNReal.ofReal (1 / t)) (-u)) := lintegral_mono hle
    _ = ENNReal.ofReal (Real.log (M / s₀)) + ENNReal.ofReal (Real.log (M / s₀)) := by
        rw [lintegral_add_left hm1, h1D, h1D_neg]
    _ = ENNReal.ofReal (2 * Real.log (M / s₀)) := by
        have hnn : 0 ≤ Real.log (M / s₀) := Real.log_nonneg ((one_le_div hs₀).mpr hM)
        rw [← ENNReal.ofReal_add hnn hnn]; congr 1; ring

/-- Helper: `∫⁻ x : ℝ, (if |x - 1| ≤ M then ofReal (1 / (|x - 1| + s₀)) else 0) ≤ ofReal (2 * log (1 + M / s₀))`. -/
private lemma lintegral_abs_sub_one_add_inv {s₀ M : ℝ} (hs₀ : 0 < s₀) (hM : 0 ≤ M) :
    (∫⁻ x : ℝ, if |x - 1| ≤ M then ENNReal.ofReal (1 / (|x - 1| + s₀)) else 0) ≤
      ENNReal.ofReal (2 * Real.log (1 + M / s₀)) := by
  have hsh : (∫⁻ x : ℝ, if |x - 1| ≤ M then ENNReal.ofReal (1 / (|x - 1| + s₀)) else 0) =
      ∫⁻ u : ℝ, if |u| ≤ M then ENNReal.ofReal (1 / (|u| + s₀)) else 0 := by
    have := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun u : ℝ => if |u| ≤ M then ENNReal.ofReal (1 / (|u| + s₀)) else 0) (-1 : ℝ)
    simpa only [sub_eq_add_neg] using this
  rw [hsh]
  have hle : ∀ u : ℝ, (if |u| ≤ M then ENNReal.ofReal (1 / (|u| + s₀)) else 0) ≤
      (Set.Icc (0 : ℝ) M).indicator (fun t => ENNReal.ofReal (1 / (t + s₀))) u +
      (Set.Icc (0 : ℝ) M).indicator (fun t => ENNReal.ofReal (1 / (t + s₀))) (-u) := by
    intro u
    by_cases h : |u| ≤ M
    · rw [ite_eq_left h]
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu] at h ⊢
        rw [Set.indicator_of_mem (show u ∈ Set.Icc (0 : ℝ) M from ⟨hu, h⟩)]; exact le_self_add
      · rw [abs_of_nonpos hu] at h ⊢
        rw [Set.indicator_of_mem (show -u ∈ Set.Icc (0 : ℝ) M from ⟨neg_nonneg.mpr hu, h⟩)]; exact le_add_self
    · rw [ite_eq_right h]; exact bot_le
  have h1D : (∫⁻ u : ℝ, (Set.Icc (0 : ℝ) M).indicator (fun t => ENNReal.ofReal (1 / (t + s₀))) u) =
      ENNReal.ofReal (Real.log (1 + M / s₀)) := by
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_congr Ioc_ae_eq_Icc.symm]
    have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (t + s₀)) (Set.Icc 0 M) :=
      continuousOn_const.div (continuousOn_id.add continuousOn_const) fun t ht => by linarith [ht.1]
    have hi : IntegrableOn (fun t : ℝ => (1 : ℝ) / (t + s₀)) (Set.Ioc 0 M) :=
      hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hval : ∫ t in Set.Ioc (0 : ℝ) M, (1 : ℝ) / (t + s₀) = Real.log (1 + M / s₀) := by
      rw [← intervalIntegral.integral_of_le hM]
      have hcomp := intervalIntegral.integral_comp_add_right (f := fun y : ℝ => (1 : ℝ) / y) (a := 0) (b := M) s₀
      rw [zero_add] at hcomp
      rw [hcomp]
      have hinv := integral_inv_of_pos hs₀ (show 0 < M + s₀ by linarith)
      simp only [one_div] at hinv ⊢
      rw [hinv]; congr 1; field_simp [hs₀.ne']; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
        have hpos : 0 < t + s₀ := by linarith only [ht.1, hs₀]
        positivity), hval]
  have hm1 : Measurable fun u : ℝ => (Set.Icc (0 : ℝ) M).indicator (fun t => ENNReal.ofReal (1 / (t + s₀))) u :=
    (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_id.add_const s₀))).indicator measurableSet_Icc
  calc (∫⁻ u : ℝ, if |u| ≤ M then ENNReal.ofReal (1 / (|u| + s₀)) else 0)
      ≤ ∫⁻ u : ℝ, ((Set.Icc (0 : ℝ) M).indicator (fun t => ENNReal.ofReal (1 / (t + s₀))) u +
          (Set.Icc (0 : ℝ) M).indicator (fun t => ENNReal.ofReal (1 / (t + s₀))) (-u)) := lintegral_mono hle
    _ = ENNReal.ofReal (Real.log (1 + M / s₀)) + ENNReal.ofReal (Real.log (1 + M / s₀)) := by
        rw [lintegral_add_left hm1, h1D, lintegral_neg_eq_self, h1D]
    _ = ENNReal.ofReal (2 * Real.log (1 + M / s₀)) := by
        have hnn : 0 ≤ Real.log (1 + M / s₀) := Real.log_nonneg (by linarith [div_nonneg hM hs₀.le])
        rw [← ENNReal.ofReal_add hnn hnn]; congr 1; ring

/-- Helper: for `p > 1`, `∫⁻ x : ℝ, (if s₀ ≤ |x - 1| then ofReal (|x - 1| ^ (-p)) else 0) ≤ ofReal (2 * s₀ ^ (1 - p) / (p - 1))`. -/
private lemma lintegral_abs_sub_one_rpow {s₀ p : ℝ} (hs₀ : 0 < s₀) (hp : 1 < p) :
    (∫⁻ x : ℝ, if s₀ ≤ |x - 1| then ENNReal.ofReal (|x - 1| ^ (-p)) else 0) ≤
      ENNReal.ofReal (2 * s₀ ^ (1 - p) / (p - 1)) := by
  have hsh : (∫⁻ x : ℝ, if s₀ ≤ |x - 1| then ENNReal.ofReal (|x - 1| ^ (-p)) else 0) =
      ∫⁻ u : ℝ, if s₀ ≤ |u| then ENNReal.ofReal (|u| ^ (-p)) else 0 := by
    have := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun u : ℝ => if s₀ ≤ |u| then ENNReal.ofReal (|u| ^ (-p)) else 0) (-1 : ℝ)
    simpa only [sub_eq_add_neg] using this
  rw [hsh]
  have hle : ∀ u : ℝ, (if s₀ ≤ |u| then ENNReal.ofReal (|u| ^ (-p)) else 0) ≤
      (Set.Ici s₀).indicator (fun t => ENNReal.ofReal (t ^ (-p))) u +
      (Set.Ici s₀).indicator (fun t => ENNReal.ofReal (t ^ (-p))) (-u) := by
    intro u
    by_cases h : s₀ ≤ |u|
    · rw [ite_eq_left h]
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu] at h ⊢; rw [Set.indicator_of_mem (show u ∈ Set.Ici s₀ from h)]; exact le_self_add
      · rw [abs_of_nonpos hu] at h ⊢; rw [Set.indicator_of_mem (show -u ∈ Set.Ici s₀ from h)]; exact le_add_self
    · rw [ite_eq_right h]; exact bot_le
  have h1D : (∫⁻ u : ℝ, (Set.Ici s₀).indicator (fun t => ENNReal.ofReal (t ^ (-p))) u) =
      ENNReal.ofReal (s₀ ^ (1 - p) / (p - 1)) := by
    rw [lintegral_indicator measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm]
    have hi : IntegrableOn (fun t : ℝ => t ^ (-p)) (Set.Ioi s₀) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hs₀
    have hval : ∫ t in Set.Ioi s₀, t ^ (-p) = s₀ ^ (1 - p) / (p - 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) hs₀]
      have e1 : -p + 1 = 1 - p := by ring
      rw [e1]
      have hne1 : (1 - p : ℝ) ≠ 0 := by linarith
      have hne2 : (p - 1 : ℝ) ≠ 0 := by linarith
      field_simp [hne1, hne2]; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => Real.rpow_nonneg (lt_trans hs₀ ht).le _), hval]
  have hm1 : Measurable fun u : ℝ => (Set.Ici s₀).indicator (fun t => ENNReal.ofReal (t ^ (-p))) u :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-p))).indicator measurableSet_Ici
  calc (∫⁻ u : ℝ, if s₀ ≤ |u| then ENNReal.ofReal (|u| ^ (-p)) else 0)
      ≤ ∫⁻ u : ℝ, ((Set.Ici s₀).indicator (fun t => ENNReal.ofReal (t ^ (-p))) u +
          (Set.Ici s₀).indicator (fun t => ENNReal.ofReal (t ^ (-p))) (-u)) := lintegral_mono hle
    _ = ENNReal.ofReal (s₀ ^ (1 - p) / (p - 1)) + ENNReal.ofReal (s₀ ^ (1 - p) / (p - 1)) := by
        rw [lintegral_add_left hm1, h1D, lintegral_neg_eq_self, h1D]
    _ = ENNReal.ofReal (2 * s₀ ^ (1 - p) / (p - 1)) := by
        have hnn : 0 ≤ s₀ ^ (1 - p) / (p - 1) := div_nonneg (Real.rpow_nonneg hs₀.le _) (sub_pos.mpr hp).le
        rw [← ENNReal.ofReal_add hnn hnn]; congr 1; ring

/-- Helper: `∫⁻ A : ℝ, ofReal ((|A - 1| + b) ^ (-p)) ≤ ofReal (2 * b ^ (1 - p) / (p - 1))` for `b > 0, p > 1`. -/
private lemma lintegral_abs_add_rpow {b p : ℝ} (hb : 0 < b) (hp : 1 < p) :
    (∫⁻ A : ℝ, ENNReal.ofReal ((|A - 1| + b) ^ (-p))) ≤ ENNReal.ofReal (2 * b ^ (1 - p) / (p - 1)) := by
  have hsh : (∫⁻ A : ℝ, ENNReal.ofReal ((|A - 1| + b) ^ (-p))) =
      ∫⁻ u : ℝ, ENNReal.ofReal ((|u| + b) ^ (-p)) := by
    have := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun u : ℝ => ENNReal.ofReal ((|u| + b) ^ (-p))) (-1 : ℝ)
    simpa only [sub_eq_add_neg] using this
  rw [hsh]
  have hle : ∀ u : ℝ, ENNReal.ofReal ((|u| + b) ^ (-p)) ≤
      (Set.Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal ((t + b) ^ (-p))) u +
      (Set.Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal ((t + b) ^ (-p))) (-u) := by
    intro u
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, Set.indicator_of_mem (show u ∈ Set.Ici (0 : ℝ) from hu)]; exact le_self_add
    · rw [abs_of_nonpos hu, Set.indicator_of_mem (show -u ∈ Set.Ici (0 : ℝ) from neg_nonneg.mpr hu)]; exact le_add_self
  have h1D : (∫⁻ u : ℝ, (Set.Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal ((t + b) ^ (-p))) u) =
      ENNReal.ofReal (b ^ (1 - p) / (p - 1)) := by
    rw [lintegral_indicator measurableSet_Ici]
    have himage : (fun t : ℝ => t + b) '' Set.Ioi 0 = Set.Ioi b := by
      ext y; constructor
      · rintro ⟨t, ht, rfl⟩; change 0 < t at ht; change b < t + b; linarith
      · intro hy; exact ⟨y - b, sub_pos.mpr hy, by ring⟩
    rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
    have hcov := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi (a := (0 : ℝ)))
      (f := fun t : ℝ => t + b) (f' := fun _ => 1)
      (fun t _ => (by simpa using (hasDerivAt_id t).fun_add (hasDerivAt_const t b) : HasDerivAt (fun x : ℝ => x + b) 1 t).hasDerivWithinAt)
      (fun x _ y _ hxy => by linarith) (fun y => ENNReal.ofReal (y ^ (-p)))
    rw [himage] at hcov
    have heq : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((t + b) ^ (-p))) =
        ∫⁻ y in Set.Ioi b, ENNReal.ofReal (y ^ (-p)) := by
      rw [hcov]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => by simp
    rw [heq]
    have hi : IntegrableOn (fun y : ℝ => y ^ (-p)) (Set.Ioi b) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hb
    have hval : ∫ y in Set.Ioi b, y ^ (-p) = b ^ (1 - p) / (p - 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) hb]
      have e1 : -p + 1 = 1 - p := by ring
      rw [e1]
      have hne1 : (1 - p : ℝ) ≠ 0 := by linarith
      have hne2 : (p - 1 : ℝ) ≠ 0 := by linarith
      field_simp [hne1, hne2]; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => Real.rpow_nonneg (lt_trans hb hy).le _), hval]
  have hm1 : Measurable fun u : ℝ => (Set.Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal ((t + b) ^ (-p))) u :=
    (ENNReal.measurable_ofReal.comp ((measurable_id.add_const b).pow_const (-p))).indicator measurableSet_Ici
  calc (∫⁻ u : ℝ, ENNReal.ofReal ((|u| + b) ^ (-p)))
      ≤ ∫⁻ u : ℝ, ((Set.Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal ((t + b) ^ (-p))) u +
          (Set.Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal ((t + b) ^ (-p))) (-u)) := lintegral_mono hle
    _ = ENNReal.ofReal (b ^ (1 - p) / (p - 1)) + ENNReal.ofReal (b ^ (1 - p) / (p - 1)) := by
        rw [lintegral_add_left hm1, h1D, lintegral_neg_eq_self, h1D]
    _ = ENNReal.ofReal (2 * b ^ (1 - p) / (p - 1)) := by
        have hnn : 0 ≤ b ^ (1 - p) / (p - 1) := div_nonneg (Real.rpow_nonneg hb.le _) (sub_pos.mpr hp).le
        rw [← ENNReal.ofReal_add hnn hnn]; congr 1; ring

/-- Elementary log bound `log x ≤ 2 * √x` for `x > 0` (so `δ * log(L/δ) ≤ 2 * √(L * δ)`). -/
private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x := (Real.log_le_sub_one_of_pos hs).trans (by linarith)
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]; ring
  linarith

/-! ## Section 6.3: Large-`K` lower bound (`‖tx μ K‖ > S`) -/

set_option maxHeartbeats 600000 in
private lemma pairJ_large_K_3D {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R₀ M S Rcut ε : ℝ}
    (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 < η)
    (hR₀ : 10 ≤ R₀) (hε : 0 < ε) (hε1 : ε ≤ 1 / 100)
    (hS : max (2 * R₀) (max 1 (R₀ + 4 / ε)) ≤ S) (hRcut : 2 * S ≤ Rcut)
    (hηR : η * (2 * Rcut) ≤ 1 / 2)
    (hηS : 12 * η * Rcut ^ 2 ≤ ε / 2)
    (hηVol : (1 + 1 / ε) * (12 * η * Rcut ^ 2) ^ 2 * ballVol (2 * Rcut) ≤ 1 / (6400 * Real.pi ^ 2))
    (hηJac : 4 * η ^ 2 * R₀ ^ 2 * L13 ≤ 1 / (6400 * Real.pi ^ 2))
    (hR₀tail : 200 / R₀ ^ 3 ≤ 1 / (6400 * Real.pi ^ 2))
    (hεVol : 12 * ε * (ballVol R₀ + L13 + 1) ≤ 1 / (3200 * Real.pi ^ 2))
    (hBox : 2 * Rcut < Real.pi / Real.sqrt μ)
    (h300 : ∀ t : TorMom 3, R₀ ≤ ‖tx μ t‖ → 300 ≤ wS n₀ s₀ μ t)
    (hM : ∀ t : TorMom 3, S - R₀ < ‖tx μ t‖ → M ≤ wS n₀ s₀ μ t)
    (hHM : ∀ (q q' r r' : EuclideanSpace ℝ (ScaleIdx n₀ s₀)),
      ‖q‖ ≤ R₀ → M ≤ ‖q'‖ ^ 2 → ‖r‖ ≤ 1 → ‖r'‖ ≤ ε →
      let U := |‖q‖ ^ 2 - 1| + |‖q'‖ ^ 2 - 1| - ‖Real.sqrt Cert3D.theta0 • (q - q') + (r - r')‖ ^ 2
      let E := (‖q‖ ^ 2 - 1) + (‖q'‖ ^ 2 - 1) - Cert3D.theta0 * ‖q - q'‖ ^ 2
      1 ≤ U ∧
        max 0 (1 - ‖q‖ ^ 2) - Cert3D.theta0 / (1 - Cert3D.theta0) * ‖r‖ ^ 2 - 10 * ε ≤
          max 0 (1 - ‖q‖ ^ 2) + max 0 (1 - ‖q'‖ ^ 2) - (U - E) ^ 2 / (4 * U))
    {K : TorMom 3} (hK : S < ‖tx μ K‖) :
    ((1 / (800 * Real.pi ^ 2) * μ ^ (3 / 2 : ℝ) : ℝ) : EReal) ≤
      pairJ volume Cert3D.theta0 (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) K := by
  have hRcut1 : 1 ≤ Rcut := by linarith [le_max_left (2 * R₀) (max 1 (R₀ + 4 / ε))]
  have hSR₀ : R₀ + 4 / ε ≤ S :=
    (le_max_right (1 : ℝ) (R₀ + 4 / ε)).trans ((le_max_right (2 * R₀) (max 1 (R₀ + 4 / ε))).trans hS)
  have hS2R : 2 * R₀ ≤ S := (le_max_left (2 * R₀) (max 1 (R₀ + 4 / ε))).trans hS
  have hRcut_R₀ : R₀ ≤ Rcut := by linarith
  have hηS02 : 12 * η * Rcut ^ 2 ≤ 0.2 := by linarith
  have hκ0 : 0 ≤ Cert3D.theta0 / (1 - Cert3D.theta0) := by norm_num [Cert3D.theta0]
  have hκ1 : Cert3D.theta0 / (1 - Cert3D.theta0) ≤ 1 := by norm_num [Cert3D.theta0]
  -- Define the pointwise lower bound `Lval (t)` so that `Lval t + Lval (t + K) ≤ pairBeta ... t (t + K)` everywhere!
  let Lval : TorMom 3 → ℝ := fun t =>
    if ‖tx μ t‖ ≤ R₀ then
      max 0 (1 - ‖tx μ t‖ ^ 2) - Cert3D.theta0 / (1 - Cert3D.theta0) * (1 + ε) * ‖rho348 (Tmap n₀ s₀ μ (tx μ t))‖ ^ 2 -
        (1 + 1 / ε) * (12 * η * Rcut ^ 2) ^ 2 - 10 * ε
    else if ‖tx μ t‖ ≤ 2 * Rcut then
      -(60 * (‖rho348 (Tmap n₀ s₀ μ (tx μ t))‖ ^ 2 + (12 * η * Rcut ^ 2) ^ 2))
    else 0
  -- Pointwise check: `0 < pairU t (t + K)` and `Lval t + Lval (t + K) ≤ pairBeta t (t + K)`!
  have hpt_pair : ∀ t : TorMom 3,
      0 < pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K) ∧
      Lval t + Lval (t + K) ≤ pairBeta Cert3D.theta0 (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K) := by
    have h1side : ∀ (t t' : TorMom 3), ‖tx μ t‖ ≤ R₀ → S - R₀ < ‖tx μ t'‖ →
        1 ≤ pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t t' ∧
        Lval t + Lval t' ≤ pairBeta Cert3D.theta0 (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t t' := by
      intro t t' ht ht'
      have hq : ‖scaleVec n₀ s₀ (scaleG μ t)‖ ≤ R₀ := by
        refine le_of_sq_le_sq ?_ (by linarith)
        rw [norm_scaleVec_scaleG_sq hμ t]
        exact (wS_le hn hs hμ t).trans (pow_le_pow_left₀ (norm_nonneg _) ht 2)
      have hq' : M ≤ ‖scaleVec n₀ s₀ (scaleG μ t')‖ ^ 2 := by
        rw [norm_scaleVec_scaleG_sq hμ t']; exact hM t' ht'
      have hr : ‖rMap n₀ s₀ μ Rcut t‖ ≤ 1 := norm_rMap_le_one hn hs hμ hη hη0.le hRcut1 hηR hηS02 t
      have hr' : ‖rMap n₀ s₀ μ Rcut t'‖ ≤ ε :=
        norm_rMap_le_eps hn hs hμ hη hη0.le hRcut1 hηR hε (by linarith) (by linarith) hηS ht'.le
      have hkey := hHM (scaleVec n₀ s₀ (scaleG μ t)) (scaleVec n₀ s₀ (scaleG μ t'))
        (rMap n₀ s₀ μ Rcut t) (rMap n₀ s₀ μ Rcut t') hq hq' hr hr'
      rw [← pairU_phi1_eq hμ Rcut t t', ← pairE_wS_eq hμ t t'] at hkey
      refine ⟨hkey.1, ?_⟩
      -- Bound `‖rMap t‖^2 ≤ (1 + ε) ‖rho348 (T x)‖^2 + (1 + 1/ε) (12 η Rcut^2)^2`
      have hr_sq : ‖rMap n₀ s₀ μ Rcut t‖ ^ 2 ≤
          (1 + ε) * ‖rho348 (Tmap n₀ s₀ μ (tx μ t))‖ ^ 2 + (1 + 1 / ε) * (12 * η * Rcut ^ 2) ^ 2 := by
        have hψ : psiCut Rcut (tx μ t) = 1 := psiCut_eq_one (by linarith) (ht.trans hRcut_R₀)
        have htri : ‖rMap n₀ s₀ μ Rcut t‖ ≤ ‖rho348 (Tmap n₀ s₀ μ (tx μ t))‖ + 12 * η * Rcut ^ 2 := by
          unfold rMap; rw [hψ, one_smul]
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_scaleJ hn hs]
          · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            have hs1 : Real.sqrt Cert3D.theta0 ≤ 1 := Real.sqrt_le_one.mpr (by norm_num [Cert3D.theta0])
            have hS := norm_Smap_le hn hs hμ hη hη0.le hηR t (by linarith)
            have hsq : ‖tx μ t‖ ^ 2 ≤ (2 * Rcut) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
            have hS' : ‖Smap n₀ s₀ μ t‖ ≤ 12 * η * Rcut ^ 2 := by
              calc ‖Smap n₀ s₀ μ t‖ ≤ 3 * η * ‖tx μ t‖ ^ 2 := hS
                _ ≤ 3 * η * (2 * Rcut) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
                _ = 12 * η * Rcut ^ 2 := by ring
            exact (mul_le_mul hs1 hS' (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        set a := ‖rho348 (Tmap n₀ s₀ μ (tx μ t))‖
        set b := 12 * η * Rcut ^ 2
        have hcs : 2 * a * b ≤ ε * a ^ 2 + (1 / ε) * b ^ 2 := by
          have : 0 ≤ (Real.sqrt ε * a - b / Real.sqrt ε) ^ 2 := sq_nonneg _
          have hsqε : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
          have hεne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
          have hexp : (Real.sqrt ε * a - b / Real.sqrt ε) ^ 2 = ε * a ^ 2 + (1 / ε) * b ^ 2 - 2 * a * b := by
            field_simp [hεne]; rw [hsqε]; ring
          linarith
        nlinarith only [hsq, hcs]
      have hneg_ge : max 0 (1 - ‖tx μ t‖ ^ 2) ≤ max 0 (1 - ‖scaleVec n₀ s₀ (scaleG μ t)‖ ^ 2) := by
        rw [norm_scaleVec_scaleG_sq hμ t]
        exact max_le_max le_rfl (by linarith [wS_le hn hs hμ t])
      have hLt'_nonpos : Lval t' ≤ 0 := by
        have hnt' : ¬‖tx μ t'‖ ≤ R₀ := by linarith
        dsimp only [Lval]; rw [ite_eq_right hnt']
        split_ifs
        · linarith only [show 0 ≤ 60 * (‖rho348 (Tmap n₀ s₀ μ (tx μ t'))‖ ^ 2 + (12 * η * Rcut ^ 2) ^ 2) by positivity]
        · exact le_rfl
      have hLt : Lval t = max 0 (1 - ‖tx μ t‖ ^ 2) -
          Cert3D.theta0 / (1 - Cert3D.theta0) * (1 + ε) * ‖rho348 (Tmap n₀ s₀ μ (tx μ t))‖ ^ 2 -
          (1 + 1 / ε) * (12 * η * Rcut ^ 2) ^ 2 - 10 * ε := by
        dsimp only [Lval]; exact ite_eq_left ht
      have hβeq : pairBeta Cert3D.theta0 (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t t' =
          max 0 (1 - ‖scaleVec n₀ s₀ (scaleG μ t)‖ ^ 2) + max 0 (1 - ‖scaleVec n₀ s₀ (scaleG μ t')‖ ^ 2) -
            (pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t t' - pairE Cert3D.theta0 (wS n₀ s₀ μ) 1 t t') ^ 2 /
              (4 * pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t t') := by
        unfold pairBeta HubbardTexture.negE
        rw [norm_scaleVec_scaleG_sq hμ t, norm_scaleVec_scaleG_sq hμ t']
      rw [hLt, hβeq]
      have hκr := mul_le_mul_of_nonneg_left hr_sq hκ0
      have hκb : Cert3D.theta0 / (1 - Cert3D.theta0) * ((1 + 1 / ε) * (12 * η * Rcut ^ 2) ^ 2) ≤
          (1 + 1 / ε) * (12 * η * Rcut ^ 2) ^ 2 := by
        exact (mul_le_mul_of_nonneg_right hκ1 (by positivity)).trans_eq (one_mul _)
      linarith only [hkey.2, hneg_ge, hLt'_nonpos, hκr, hκb]
    intro t
    have htri : ‖tx μ K‖ ≤ ‖tx μ (t + K)‖ + ‖tx μ t‖ := by
      have := norm_tx_add_le hμ (t + K) (-t)
      rw [norm_tx_neg hμ] at this
      rwa [show t + K + -t = K by abel] at this
    by_cases ht : ‖tx μ t‖ ≤ R₀
    · have ht' : S - R₀ < ‖tx μ (t + K)‖ := by linarith
      obtain ⟨hU1, hB⟩ := h1side t (t + K) ht ht'
      exact ⟨by linarith, hB⟩
    by_cases ht' : ‖tx μ (t + K)‖ ≤ R₀
    · have ht'' : S - R₀ < ‖tx μ t‖ := by linarith
      obtain ⟨hU1, hB⟩ := h1side (t + K) t ht' ht''
      have hUsym : pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) (t + K) t =
          pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K) := by
        unfold pairU; rw [norm_sub_rev]; ring
      have hBsym : pairBeta Cert3D.theta0 (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) (t + K) t =
          pairBeta Cert3D.theta0 (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K) := by
        unfold pairBeta pairE
        rw [hUsym]
        have hw : wS n₀ s₀ μ (t + K - t) = wS n₀ s₀ μ (t - (t + K)) := by
          rw [← norm_scaleVec_scaleG_sub_sq hμ, ← norm_scaleVec_scaleG_sub_sq hμ, norm_sub_rev]
        rw [hw]; ring
      rw [hUsym] at hU1; rw [hBsym] at hB
      exact ⟨by linarith, by linarith⟩
    · -- Both outside `R₀`: apply `hB_far_348`!
      have hq : 300 ≤ ‖scaleVec n₀ s₀ (scaleG μ t)‖ ^ 2 := by
        rw [norm_scaleVec_scaleG_sq hμ t]; exact h300 t (le_of_not_ge ht)
      have hq' : 300 ≤ ‖scaleVec n₀ s₀ (scaleG μ (t + K))‖ ^ 2 := by
        rw [norm_scaleVec_scaleG_sq hμ (t + K)]; exact h300 (t + K) (le_of_not_ge ht')
      have hr : ‖rMap n₀ s₀ μ Rcut t‖ ≤ 1 := norm_rMap_le_one hn hs hμ hη hη0.le hRcut1 hηR hηS02 t
      have hr' : ‖rMap n₀ s₀ μ Rcut (t + K)‖ ≤ 1 := norm_rMap_le_one hn hs hμ hη hη0.le hRcut1 hηR hηS02 (t + K)
      have hfar := hB_far_348 (scaleVec n₀ s₀ (scaleG μ t)) (scaleVec n₀ s₀ (scaleG μ (t + K)))
        (rMap n₀ s₀ μ Rcut t) (rMap n₀ s₀ μ Rcut (t + K)) hq hq' hr hr'
      rw [← pairU_phi1_eq hμ Rcut t (t + K), ← pairE_wS_eq hμ t (t + K)] at hfar
      refine ⟨by linarith [hfar.1], ?_⟩
      have hr_bd : ∀ s : TorMom 3, ¬‖tx μ s‖ ≤ R₀ → -(30 * ‖rMap n₀ s₀ μ Rcut s‖ ^ 2) ≥ Lval s := by
        intro s hs_out
        dsimp only [Lval]; rw [ite_eq_right hs_out]
        by_cases h2R : ‖tx μ s‖ ≤ 2 * Rcut
        · rw [ite_eq_left h2R]
          have htri : ‖rMap n₀ s₀ μ Rcut s‖ ≤ ‖rho348 (Tmap n₀ s₀ μ (tx μ s))‖ + 12 * η * Rcut ^ 2 := by
            unfold rMap
            rw [norm_smul, Real.norm_of_nonneg (psiCut_mem Rcut (tx μ s)).1]
            have hψ1 := (psiCut_mem Rcut (tx μ s)).2
            have h1 : ‖scaleJ n₀ s₀ (rho348 (Tmap n₀ s₀ μ (tx μ s))) - Real.sqrt Cert3D.theta0 • Smap n₀ s₀ μ s‖ ≤
                ‖rho348 (Tmap n₀ s₀ μ (tx μ s))‖ + 12 * η * Rcut ^ 2 := by
              refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_scaleJ hn hs]) ?_)
              rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
              have hs1 : Real.sqrt Cert3D.theta0 ≤ 1 := Real.sqrt_le_one.mpr (by norm_num [Cert3D.theta0])
              have hS := norm_Smap_le hn hs hμ hη hη0.le hηR s h2R
              have hsq : ‖tx μ s‖ ^ 2 ≤ (2 * Rcut) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2R 2
              have hS' : ‖Smap n₀ s₀ μ s‖ ≤ 12 * η * Rcut ^ 2 := by
                calc ‖Smap n₀ s₀ μ s‖ ≤ 3 * η * ‖tx μ s‖ ^ 2 := hS
                  _ ≤ 3 * η * (2 * Rcut) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
                  _ = 12 * η * Rcut ^ 2 := by ring
              exact (mul_le_mul hs1 hS' (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
            exact (mul_le_mul hψ1 h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖rho348 (Tmap n₀ s₀ μ (tx μ s))‖ - 12 * η * Rcut ^ 2)]
        · rw [ite_eq_right h2R, rMap_out (by linarith) (le_of_not_ge h2R), norm_zero]; norm_num
      have hZsq : ‖rMap n₀ s₀ μ Rcut t - rMap n₀ s₀ μ Rcut (t + K)‖ ^ 2 ≤
          2 * ‖rMap n₀ s₀ μ Rcut t‖ ^ 2 + 2 * ‖rMap n₀ s₀ μ Rcut (t + K)‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (rMap n₀ s₀ μ Rcut t) (rMap n₀ s₀ μ Rcut (t + K))) 2
        nlinarith [sq_nonneg (‖rMap n₀ s₀ μ Rcut t‖ - ‖rMap n₀ s₀ μ Rcut (t + K)‖)]
      have hβeq : pairBeta Cert3D.theta0 (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K) =
          max 0 (1 - ‖scaleVec n₀ s₀ (scaleG μ t)‖ ^ 2) + max 0 (1 - ‖scaleVec n₀ s₀ (scaleG μ (t + K))‖ ^ 2) -
            (pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K) - pairE Cert3D.theta0 (wS n₀ s₀ μ) 1 t (t + K)) ^ 2 /
              (4 * pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K)) := by
        unfold pairBeta HubbardTexture.negE
        rw [norm_scaleVec_scaleG_sq hμ t, norm_scaleVec_scaleG_sq hμ (t + K)]
      rw [hβeq]
      linarith [hfar.2, hZsq, hr_bd t ht, hr_bd (t + K) ht']
  -- Integrate `Lval` on `TorMom 3`!
  let Lx : Mom 3 → ℝ := fun x =>
    if ‖x‖ ≤ R₀ then
      max 0 (1 - ‖x‖ ^ 2) - Cert3D.theta0 / (1 - Cert3D.theta0) * (1 + ε) * ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 -
        (1 + 1 / ε) * (12 * η * Rcut ^ 2) ^ 2 - 10 * ε
    else if ‖x‖ ≤ 2 * Rcut then
      -(60 * (‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 + (12 * η * Rcut ^ 2) ^ 2))
    else 0
  have hLx_eq : Lval = fun t => Lx (tx μ t) := rfl
  have hLx_meas : Measurable Lx := by
    have h1 : Measurable fun x : Mom 3 => ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 :=
      ((continuous_norm.pow 2).measurable.comp measurable_rho348).comp (continuous_Tmap n₀ s₀ μ).measurable
    have h2 : Measurable fun x : Mom 3 => max (0 : ℝ) (1 - ‖x‖ ^ 2) :=
      measurable_const.max (measurable_const.sub (continuous_norm.pow 2).measurable)
    refine Measurable.ite (measurableSet_le measurable_norm measurable_const) ?_ ?_
    · exact (((h2.sub (h1.const_mul _)).sub measurable_const).sub measurable_const)
    · exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
        (((h1.add measurable_const).const_mul 60).neg) measurable_const
  have hLx_int : Integrable Lx (momMeasure 3) := by
    have hbdd : ∀ x : Mom 3, ‖Lx x‖ ≤ (100 + (1 + 1 / ε) * (12 * η * Rcut ^ 2) ^ 2 + 10 * ε) * ballInd (2 * Rcut) x := by
      intro x
      dsimp only [Lx, ballInd]
      by_cases h1 : ‖x‖ ≤ R₀
      · have h2 : ‖x‖ ≤ 2 * Rcut := by linarith only [h1, hRcut_R₀, hR₀]
        rw [ite_eq_left h1, ite_eq_left h2, mul_one, Real.norm_eq_abs]
        have hr1 : ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_rho348_le_one _)
        have hm1 : 0 ≤ max (0 : ℝ) (1 - ‖x‖ ^ 2) := le_max_left _ _
        have hm2 : max (0 : ℝ) (1 - ‖x‖ ^ 2) ≤ 1 := max_le zero_le_one (by nlinarith only [sq_nonneg ‖x‖])
        have hκr : 0 ≤ Cert3D.theta0 / (1 - Cert3D.theta0) * (1 + ε) * ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 := by positivity
        have hκr' : Cert3D.theta0 / (1 - Cert3D.theta0) * (1 + ε) * ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 ≤ 2 := by
          have : Cert3D.theta0 / (1 - Cert3D.theta0) * (1 + ε) ≤ 2 := by nlinarith only [hκ1, hε1, hκ0, hε]
          nlinarith only [this, hr1, hκ0, hε]
        rw [abs_le]; constructor <;> linarith only [hm1, hm2, hκr, hκr', hε,
          show 0 ≤ (1 + 1 / ε) * (12 * η * Rcut ^ 2) ^ 2 by positivity]
      · by_cases h2 : ‖x‖ ≤ 2 * Rcut
        · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2, mul_one, Real.norm_eq_abs, abs_neg]
          have hr1 : ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_rho348_le_one _)
          rw [abs_of_nonneg (by positivity)]
          have hS1 : (12 * η * Rcut ^ 2) ^ 2 ≤ 1 / 10 := by nlinarith only [hηS02, show 0 ≤ 12 * η * Rcut ^ 2 by positivity]
          nlinarith only [hr1, hS1, hε, show 0 ≤ (1 + 1 / ε) * (12 * η * Rcut ^ 2) ^ 2 by positivity]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, mul_zero, norm_zero]
    exact ((integrable_ballInd (2 * Rcut)).const_mul _).mono' hLx_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hbdd)
  have hLval_int : Integrable Lval := integrable_tx hμ hLx_int
  have hLval_int_sum : Integrable (fun t : TorMom 3 => 1 / 2 * (Lval t + Lval (t + K))) :=
    (hLval_int.add (integrable_tx_add hLval_int K)).const_mul (1 / 2)
  have hae_le : ∀ᵐ t : TorMom 3,
      ((1 / 2 * (Lval t + Lval (t + K)) : ℝ) : EReal) ≤
        ((1 / 2 : ℝ) : EReal) * pairBetaE Cert3D.theta0 (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K) := by
    filter_upwards with t
    obtain ⟨hUpos, hBle⟩ := hpt_pair t
    unfold pairBetaE
    rw [ite_eq_right (fun h => hUpos.ne' h.1), ← EReal.coe_mul, EReal.coe_le_coe_iff]
    linarith
  have heint := eintegral_ge_of_ae_ge_signed volume hLval_int_sum hae_le
  -- Compute `∫ 1/2 * (Lval t + Lval (t + K)) = ∫ Lval t = μ^(3/2) * ∫ Lx ∂momMeasure 3`
  have hint_eq : ∫ t : TorMom 3, 1 / 2 * (Lval t + Lval (t + K)) = μ ^ (3 / 2 : ℝ) * ∫ x : Mom 3, Lx x ∂momMeasure 3 := by
    rw [integral_const_mul, integral_add hLval_int (integrable_tx_add hLval_int K), integral_tx_add K Lval]
    have h2 : 1 / 2 * ((∫ t : TorMom 3, Lval t) + ∫ t : TorMom 3, Lval t) = ∫ t : TorMom 3, Lval t := by ring
    rw [h2, hLx_eq]
    refine integral_tx hμ hLx_int.aestronglyMeasurable fun x hx => ?_
    have hgt : 2 * Rcut < ‖x‖ := by
      by_contra hle
      exact hx (mem_boxS_of_norm_lt ((le_of_not_gt hle).trans_lt hBox))
    dsimp only [Lx]; rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hgt)]
  rw [hint_eq] at heint
  refine le_trans ?_ heint
  rw [EReal.coe_le_coe_iff]
  have hμ32 : 0 ≤ μ ^ (3 / 2 : ℝ) := Real.rpow_nonneg hμ.le _
  rw [mul_comm (1 / (800 * Real.pi ^ 2))]
  refine mul_le_mul_of_nonneg_left ?_ hμ32
  -- Lower bound `∫ Lx ∂momMeasure 3 ≥ 1 / (800 * π²)`!
  -- Bound the two `‖rho348 (Tmap x)‖^2` integrals using `lintegral_Tmap_cube` and `radial_tail_r6`:
  -- (1) On `‖x‖ ≤ R₀`: `∫_{‖x‖ ≤ R₀} ‖rho348 (Tmap x)‖^2 ≤ (1 + 4 η^2 R₀^2) ∫ ‖rho348 y‖^2`
  have hrho_in_bound : ∫ x : Mom 3, (if ‖x‖ ≤ R₀ then ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 else 0) ∂momMeasure 3 ≤
      (1 + 4 * η ^ 2 * R₀ ^ 2) * ∫ y : Mom 3, ‖rho348 y‖ ^ 2 ∂momMeasure 3 := by
    have hηR₀ : η * R₀ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (by linarith) hη0.le).trans hηR
    have hη2R₀ : η ^ 2 * R₀ ^ 2 ≤ 1 / 4 := by
      have h0 : 0 ≤ η * R₀ := by positivity
      nlinarith [show (η * R₀) ^ 2 = η ^ 2 * R₀ ^ 2 by ring]
    have hjac_ge : ∀ x ∈ {x : Mom 3 | ∀ a : Fin 3, x a ∈ Set.Icc (-R₀) R₀},
        1 - 2 * η ^ 2 * R₀ ^ 2 ≤ ∏ a : Fin 3, T1' n₀ s₀ μ (x a) := fun x hx => by
      have hfac : ∀ a : Fin 3, 1 - η ^ 2 * R₀ ^ 2 / 3 ≤ T1' n₀ s₀ μ (x a) := fun a => by
        have h1 := abs_T1'_sub hn hs hμ hη hη0.le hηR₀ (abs_le.mpr (hx a))
        have hx2 : x a ^ 2 ≤ R₀ ^ 2 := by rw [← sq_abs (x a)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hx a)) 2
        have := (abs_le.mp h1).1
        nlinarith [sq_nonneg η]
      rw [Fin.prod_univ_three]
      have h0 := hfac 0; have h1 := hfac 1; have h2 := hfac 2
      have h01 : (1 - η ^ 2 * R₀ ^ 2 / 3) ^ 2 ≤ T1' n₀ s₀ μ (x 0) * T1' n₀ s₀ μ (x 1) := by
        have := mul_le_mul h0 h1 (by linarith only [hη2R₀]) (by linarith only [h0, hη2R₀])
        linarith only [this, show (1 - η ^ 2 * R₀ ^ 2 / 3) ^ 2 = (1 - η ^ 2 * R₀ ^ 2 / 3) * (1 - η ^ 2 * R₀ ^ 2 / 3) by ring]
      have h012 : (1 - η ^ 2 * R₀ ^ 2 / 3) ^ 3 ≤ T1' n₀ s₀ μ (x 0) * T1' n₀ s₀ μ (x 1) * T1' n₀ s₀ μ (x 2) := by
        have := mul_le_mul h01 h2 (by linarith only [hη2R₀]) (by nlinarith only [h01, sq_nonneg (1 - η ^ 2 * R₀ ^ 2 / 3)])
        linarith only [this, show (1 - η ^ 2 * R₀ ^ 2 / 3) ^ 3 = (1 - η ^ 2 * R₀ ^ 2 / 3) ^ 2 * (1 - η ^ 2 * R₀ ^ 2 / 3) by ring]
      have hcube : 1 - 2 * η ^ 2 * R₀ ^ 2 ≤ (1 - η ^ 2 * R₀ ^ 2 / 3) ^ 3 := by
        let u := η ^ 2 * R₀ ^ 2
        have hu0 : 0 ≤ u := by positivity
        have hu2 : u ^ 2 ≤ u := by nlinarith only [hu0, hη2R₀]
        have hu3 : u ^ 3 ≤ u := by nlinarith only [hu0, hη2R₀, hu2]
        have hgoal : 1 - 2 * u ≤ (1 - u / 3) ^ 3 := by
          linarith only [hu0, hu2, hu3, sq_nonneg u, show (1 - u / 3) ^ 3 = 1 - u + u ^ 2 / 3 - u ^ 3 / 27 by ring]
        exact hgoal.trans_eq rfl |> fun h => (le_of_eq (by dsimp [u]; ring)).trans h
      linarith only [h012, hcube]
    have hinv : 1 / (1 - 2 * η ^ 2 * R₀ ^ 2) ≤ 1 + 4 * η ^ 2 * R₀ ^ 2 := by
      rw [div_le_iff₀ (by linarith only [hη2R₀])]
      have hu0 : 0 ≤ η ^ 2 * R₀ ^ 2 := by positivity
      nlinarith only [hu0, hη2R₀]
    have hcov := lintegral_Tmap_cube hn hs hμ hη hη0.le (by linarith) hηR₀
      (fun y => ENNReal.ofReal (‖rho348 y‖ ^ 2))
      (ENNReal.measurable_ofReal.comp ((continuous_norm.pow 2).measurable.comp measurable_rho348))
    have hle_lint : (∫⁻ x : Mom 3, ENNReal.ofReal (if ‖x‖ ≤ R₀ then ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 else 0)) ≤
        ENNReal.ofReal (1 + 4 * η ^ 2 * R₀ ^ 2) * ∫⁻ y : Mom 3, ENNReal.ofReal (‖rho348 y‖ ^ 2) := by
      have hcube_meas : MeasurableSet {x : Mom 3 | ∀ a : Fin 3, x a ∈ Set.Icc (-R₀) R₀} := by
        have : {x : Mom 3 | ∀ a : Fin 3, x a ∈ Set.Icc (-R₀) R₀} =
            ⋂ a : Fin 3, (fun x : Mom 3 => x a) ⁻¹' Set.Icc (-R₀) R₀ := by ext x; simp
        rw [this]; exact MeasurableSet.iInter fun a => (PiLp.continuous_apply 2 _ a).measurable measurableSet_Icc
      have hpt : ∀ x : Mom 3, ENNReal.ofReal (if ‖x‖ ≤ R₀ then ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 else 0) ≤
          ENNReal.ofReal (1 + 4 * η ^ 2 * R₀ ^ 2) *
            {x : Mom 3 | ∀ a : Fin 3, x a ∈ Set.Icc (-R₀) R₀}.indicator
              (fun x => ENNReal.ofReal (∏ a : Fin 3, T1' n₀ s₀ μ (x a)) * ENNReal.ofReal (‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2)) x := by
        intro x
        by_cases hx : ‖x‖ ≤ R₀
        · have hxC : x ∈ {x : Mom 3 | ∀ a : Fin 3, x a ∈ Set.Icc (-R₀) R₀} := fun a =>
            abs_le.mp ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x a : |x a| ≤ ‖x‖).trans hx)
          rw [ite_eq_left hx, Set.indicator_of_mem hxC, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          refine le_mul_of_one_le_left bot_le ?_
          have h1 : 1 ≤ (1 + 4 * η ^ 2 * R₀ ^ 2) * ∏ a : Fin 3, T1' n₀ s₀ μ (x a) := by
            have := hjac_ge x hxC
            have hmul := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 + 4 * η ^ 2 * R₀ ^ 2 by positivity)
            have hge1 : 1 ≤ (1 + 4 * η ^ 2 * R₀ ^ 2) * (1 - 2 * η ^ 2 * R₀ ^ 2) := by
              rw [← div_le_iff₀ (by linarith)]; exact hinv
            linarith
          simpa using ENNReal.ofReal_le_ofReal h1
        · rw [ite_eq_right hx, ENNReal.ofReal_zero]; exact bot_le
      calc (∫⁻ x : Mom 3, ENNReal.ofReal (if ‖x‖ ≤ R₀ then ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 else 0))
          ≤ ENNReal.ofReal (1 + 4 * η ^ 2 * R₀ ^ 2) *
              ∫⁻ x in {x : Mom 3 | ∀ a : Fin 3, x a ∈ Set.Icc (-R₀) R₀},
                ENNReal.ofReal (∏ a : Fin 3, T1' n₀ s₀ μ (x a)) * ENNReal.ofReal (‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2) := by
            rw [← lintegral_indicator hcube_meas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_mono hpt
        _ = ENNReal.ofReal (1 + 4 * η ^ 2 * R₀ ^ 2) *
              ∫⁻ y in Tmap n₀ s₀ μ '' {x : Mom 3 | ∀ a : Fin 3, x a ∈ Set.Icc (-R₀) R₀}, ENNReal.ofReal (‖rho348 y‖ ^ 2) := by
            rw [hcov]
        _ ≤ ENNReal.ofReal (1 + 4 * η ^ 2 * R₀ ^ 2) * ∫⁻ y : Mom 3, ENNReal.ofReal (‖rho348 y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le
    -- Convert `lintegral` back to `momMeasure 3` integral
    have hi_lhs : Integrable (fun x : Mom 3 => if ‖x‖ ≤ R₀ then ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 else 0) (momMeasure 3) := by
      refine (integrable_ballInd R₀).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · exact (Measurable.ite (measurableSet_le measurable_norm measurable_const)
          (((continuous_norm.pow 2).measurable.comp measurable_rho348).comp (continuous_Tmap n₀ s₀ μ).measurable)
          measurable_const).aestronglyMeasurable
      · dsimp [ballInd]; split_ifs with h
        · rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (norm_nonneg _) (norm_rho348_le_one _)
        · simp
    have hi_rhs : Integrable (fun y : Mom 3 => ‖rho348 y‖ ^ 2) (momMeasure 3) := rho348_sq_integrable_and_gap.1
    have h_to_vol : ∀ (F : Mom 3 → ℝ), Integrable F (momMeasure 3) → (∀ x, 0 ≤ F x) →
        ∫ x : Mom 3, F x ∂momMeasure 3 = ((2 * Real.pi) ^ 3)⁻¹ * (∫⁻ x : Mom 3, ENNReal.ofReal (F x)).toReal := by
      intro F hF hF0
      unfold momMeasure at hF ⊢
      have hFv : Integrable F (volume : Measure (Mom 3)) :=
        (integrable_smul_measure (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top).mp hF
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hF0) hFv.aestronglyMeasurable]
    rw [h_to_vol _ hi_lhs (fun x => by split_ifs <;> positivity),
      h_to_vol _ hi_rhs (fun y => sq_nonneg _)]
    have hfin_rhs : ∫⁻ y : Mom 3, ENNReal.ofReal (‖rho348 y‖ ^ 2) ≠ ⊤ := by
      have hFv : Integrable (fun y : Mom 3 => ‖rho348 y‖ ^ 2) (volume : Measure (Mom 3)) :=
        (integrable_smul_measure (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top).mp hi_rhs
      have hlt := hFv.2
      have heq : (fun y : Mom 3 => ENNReal.ofReal (‖rho348 y‖ ^ 2)) = fun y => (‖‖rho348 y‖ ^ 2‖₊ : ℝ≥0∞) := by
        ext y; rw [← Real.enorm_eq_ofReal (sq_nonneg _)]; rfl
      rw [heq]; exact ne_of_lt hlt
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_rhs) hle_lint
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal
    have hmul := mul_le_mul_of_nonneg_left htoReal (show 0 ≤ ((2 * Real.pi) ^ 3)⁻¹ by positivity)
    linarith
  -- (2) On `R₀ < ‖x‖ ≤ 2 * Rcut`: `‖rho348 (Tmap x)‖^2 ≤ 3 / ‖x‖^6`, integrated `≤ 3 / R₀^3`!
  have hrho_out_bound : ∫ x : Mom 3, (if R₀ < ‖x‖ ∧ ‖x‖ ≤ 2 * Rcut then ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 else 0) ∂momMeasure 3 ≤
      3 / R₀ ^ 3 := by
    obtain ⟨ht_int, ht_val⟩ := radial_tail_r6 (r := R₀) (by linarith)
    have hle : ∀ x : Mom 3, (if R₀ < ‖x‖ ∧ ‖x‖ ≤ 2 * Rcut then ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 else 0) ≤
        3 * (if R₀ < ‖x‖ then (1 : ℝ) / ‖x‖ ^ 6 else 0) := by
      intro x
      by_cases h : R₀ < ‖x‖ ∧ ‖x‖ ≤ 2 * Rcut
      · rw [ite_eq_left h, ite_eq_left h.1]
        have hTge : 3 / 4 * ‖x‖ ≤ ‖Tmap n₀ s₀ μ x‖ := norm_Tmap_ge_half hn hs hμ hη hη0.le hηR h.2
        have hT1 : 1 ≤ ‖Tmap n₀ s₀ μ x‖ := by linarith [h.1]
        have hout := norm_rho348_outside _ hT1
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hout 2
        rw [div_pow, Real.sq_sqrt (by norm_num [Cert3D.theta0]), ← pow_mul] at hsq
        have hx0 : 0 < ‖x‖ := by linarith only [hR₀, h.1]
        have h6 : (3 / 4 * ‖x‖) ^ 6 ≤ ‖Tmap n₀ s₀ μ x‖ ^ 6 := pow_le_pow_left₀ (by positivity) hTge 6
        have hdiv : Cert3D.theta0 / ‖Tmap n₀ s₀ μ x‖ ^ 6 ≤ Cert3D.theta0 / (3 / 4 * ‖x‖) ^ 6 :=
          div_le_div_of_nonneg_left (by norm_num [Cert3D.theta0]) (by positivity) h6
        have hnum : Cert3D.theta0 / (3 / 4 * ‖x‖) ^ 6 ≤ 3 * (1 / ‖x‖ ^ 6) := by
          have hx6 : 0 < ‖x‖ ^ 6 := pow_pos (by linarith [h.1]) 6
          rw [mul_pow, show Cert3D.theta0 / ((3 / 4) ^ 6 * ‖x‖ ^ 6) = (Cert3D.theta0 / (3 / 4) ^ 6) * (1 / ‖x‖ ^ 6) by ring]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          norm_num [Cert3D.theta0]
        linarith
      · rw [ite_eq_right h]; split_ifs <;> positivity
    have hi_lhs : Integrable (fun x : Mom 3 => if R₀ < ‖x‖ ∧ ‖x‖ ≤ 2 * Rcut then ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 else 0) (momMeasure 3) := by
      refine (ht_int.const_mul 3).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · have hs1 : MeasurableSet {x : Mom 3 | R₀ < ‖x‖ ∧ ‖x‖ ≤ 2 * Rcut} :=
          (measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
        exact (Measurable.ite hs1 (((continuous_norm.pow 2).measurable.comp measurable_rho348).comp
          (continuous_Tmap n₀ s₀ μ).measurable) measurable_const).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]; exact hle x
    calc ∫ x : Mom 3, (if R₀ < ‖x‖ ∧ ‖x‖ ≤ 2 * Rcut then ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 else 0) ∂momMeasure 3
        ≤ ∫ x : Mom 3, 3 * (if R₀ < ‖x‖ then (1 : ℝ) / ‖x‖ ^ 6 else 0) ∂momMeasure 3 :=
          integral_mono hi_lhs (ht_int.const_mul 3) hle
      _ = 3 * ∫ x : Mom 3, (if R₀ < ‖x‖ then (1 : ℝ) / ‖x‖ ^ 6 else 0) ∂momMeasure 3 := integral_const_mul _ _
      _ ≤ 3 * (1 / R₀ ^ 3) := mul_le_mul_of_nonneg_left ht_val (by norm_num)
      _ = 3 / R₀ ^ 3 := by ring
  -- Assemble lower bound on `∫ Lx ∂momMeasure 3`!
  have hLx_ge : ∀ x : Mom 3,
      max 0 (1 - ‖x‖ ^ 2) -
        Cert3D.theta0 / (1 - Cert3D.theta0) * (1 + ε) * (if ‖x‖ ≤ R₀ then ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 else 0) -
        60 * (if R₀ < ‖x‖ ∧ ‖x‖ ≤ 2 * Rcut then ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 else 0) -
        ((1 + 1 / ε) * (12 * η * Rcut ^ 2) ^ 2) * ballInd (2 * Rcut) x -
        (10 * ε) * ballInd R₀ x ≤ Lx x := by
    intro x
    dsimp only [Lx, ballInd]
    by_cases h1 : ‖x‖ ≤ R₀
    · have h2 : ‖x‖ ≤ 2 * Rcut := by linarith
      have h1' : ¬(R₀ < ‖x‖ ∧ ‖x‖ ≤ 2 * Rcut) := fun h => not_lt_of_ge h1 h.1
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h1', ite_eq_left h2, ite_eq_left h1]
      ring_nf; exact le_rfl
    · have h1lt : R₀ < ‖x‖ := lt_of_not_ge h1
      have hneg0 : max (0 : ℝ) (1 - ‖x‖ ^ 2) = 0 := max_eq_left (by nlinarith only [h1lt, hR₀])
      rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1, hneg0]
      by_cases h2 : ‖x‖ ≤ 2 * Rcut
      · rw [ite_eq_left h2, ite_eq_left ⟨h1lt, h2⟩, ite_eq_left h2]
        have h60 : 60 ≤ 1 + 1 / ε := by
          have : 100 ≤ 1 / ε := (le_div_iff₀ hε).mpr (by linarith only [hε1])
          linarith only [this]
        nlinarith only [h60, sq_nonneg (12 * η * Rcut ^ 2)]
      · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2), ite_eq_right h2]
        norm_num
  -- Integrate `hLx_ge` term by term!
  have hi_rho_in : Integrable (fun x : Mom 3 => if ‖x‖ ≤ R₀ then ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 else 0) (momMeasure 3) := by
    refine (integrable_ballInd R₀).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (Measurable.ite (measurableSet_le measurable_norm measurable_const)
        (((continuous_norm.pow 2).measurable.comp measurable_rho348).comp (continuous_Tmap n₀ s₀ μ).measurable)
        measurable_const).aestronglyMeasurable
    · dsimp [ballInd]; split_ifs with h
      · rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (norm_nonneg _) (norm_rho348_le_one _)
      · simp
  have hi_rho_out : Integrable (fun x : Mom 3 => if R₀ < ‖x‖ ∧ ‖x‖ ≤ 2 * Rcut then ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 else 0) (momMeasure 3) := by
    refine (integrable_ballInd (2 * Rcut)).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · have hs1 : MeasurableSet {x : Mom 3 | R₀ < ‖x‖ ∧ ‖x‖ ≤ 2 * Rcut} :=
        (measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
      exact (Measurable.ite hs1 (((continuous_norm.pow 2).measurable.comp measurable_rho348).comp
        (continuous_Tmap n₀ s₀ μ).measurable) measurable_const).aestronglyMeasurable
    · dsimp [ballInd]; split_ifs with h h2
      · rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (norm_nonneg _) (norm_rho348_le_one _)
      · exact absurd h.2 h2
      · simp
      · simp
  have hi_low := (((integrable_negPart.sub (hi_rho_in.const_mul (Cert3D.theta0 / (1 - Cert3D.theta0) * (1 + ε)))).sub
      (hi_rho_out.const_mul 60)).sub ((integrable_ballInd (2 * Rcut)).const_mul ((1 + 1 / ε) * (12 * η * Rcut ^ 2) ^ 2))).sub
      ((integrable_ballInd R₀).const_mul (10 * ε))
  have hmono := integral_mono hi_low hLx_int hLx_ge
  simp only [Pi.sub_apply] at hmono
  have hi_1 : Integrable (fun x : Mom 3 => max (0 : ℝ) (1 - ‖x‖ ^ 2) -
      Cert3D.theta0 / (1 - Cert3D.theta0) * (1 + ε) * (if ‖x‖ ≤ R₀ then ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 else 0)) (momMeasure 3) :=
    integrable_negPart.sub (hi_rho_in.const_mul _)
  have hi_2 : Integrable (fun x : Mom 3 => (max (0 : ℝ) (1 - ‖x‖ ^ 2) -
      Cert3D.theta0 / (1 - Cert3D.theta0) * (1 + ε) * (if ‖x‖ ≤ R₀ then ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 else 0)) -
      60 * (if R₀ < ‖x‖ ∧ ‖x‖ ≤ 2 * Rcut then ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 else 0)) (momMeasure 3) :=
    hi_1.sub (hi_rho_out.const_mul 60)
  have hi_3 : Integrable (fun x : Mom 3 => ((max (0 : ℝ) (1 - ‖x‖ ^ 2) -
      Cert3D.theta0 / (1 - Cert3D.theta0) * (1 + ε) * (if ‖x‖ ≤ R₀ then ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 else 0)) -
      60 * (if R₀ < ‖x‖ ∧ ‖x‖ ≤ 2 * Rcut then ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 else 0)) -
      ((1 + 1 / ε) * (12 * η * Rcut ^ 2) ^ 2) * ballInd (2 * Rcut) x) (momMeasure 3) :=
    hi_2.sub ((integrable_ballInd (2 * Rcut)).const_mul _)
  rw [integral_sub hi_3 ((integrable_ballInd R₀).const_mul (10 * ε)),
    integral_sub hi_2 ((integrable_ballInd (2 * Rcut)).const_mul _),
    integral_sub hi_1 (hi_rho_out.const_mul 60),
    integral_sub integrable_negPart (hi_rho_in.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_negPart] at hmono
  change L13 - Cert3D.theta0 / (1 - Cert3D.theta0) * (1 + ε) * _ - 60 * _ -
      ((1 + 1 / ε) * (12 * η * Rcut ^ 2) ^ 2) * ballVol (2 * Rcut) - (10 * ε) * ballVol R₀ ≤ _ at hmono
  have hgap := rho348_sq_integrable_and_gap.2
  have hrho_le_L13 : Cert3D.theta0 / (1 - Cert3D.theta0) * ∫ y : Mom 3, ‖rho348 y‖ ^ 2 ∂momMeasure 3 ≤ L13 := by
    linarith [show (0 : ℝ) < 1 / (400 * Real.pi ^ 2) by positivity]
  have hrho_in_mul : Cert3D.theta0 / (1 - Cert3D.theta0) * (1 + ε) *
      (∫ x : Mom 3, (if ‖x‖ ≤ R₀ then ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 else 0) ∂momMeasure 3) ≤
      Cert3D.theta0 / (1 - Cert3D.theta0) * (∫ y : Mom 3, ‖rho348 y‖ ^ 2 ∂momMeasure 3) +
        (ε + 4 * η ^ 2 * R₀ ^ 2 * (1 + ε)) * L13 := by
    have h1 := mul_le_mul_of_nonneg_left hrho_in_bound (show 0 ≤ Cert3D.theta0 / (1 - Cert3D.theta0) * (1 + ε) by positivity)
    have h2 : Cert3D.theta0 / (1 - Cert3D.theta0) * (1 + ε) *
        ((1 + 4 * η ^ 2 * R₀ ^ 2) * ∫ y : Mom 3, ‖rho348 y‖ ^ 2 ∂momMeasure 3) =
        Cert3D.theta0 / (1 - Cert3D.theta0) * (∫ y : Mom 3, ‖rho348 y‖ ^ 2 ∂momMeasure 3) +
        (ε + 4 * η ^ 2 * R₀ ^ 2 * (1 + ε)) *
          (Cert3D.theta0 / (1 - Cert3D.theta0) * ∫ y : Mom 3, ‖rho348 y‖ ^ 2 ∂momMeasure 3) := by ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left hrho_le_L13 (show 0 ≤ ε + 4 * η ^ 2 * R₀ ^ 2 * (1 + ε) by positivity)
    linarith
  have hL13_nn : 0 ≤ L13 := by unfold L13; positivity
  have hηJac' : 4 * η ^ 2 * R₀ ^ 2 * (1 + ε) * L13 ≤ 2 / (6400 * Real.pi ^ 2) := by
    have h1 : 4 * η ^ 2 * R₀ ^ 2 * (1 + ε) * L13 ≤ 2 * (4 * η ^ 2 * R₀ ^ 2 * L13) := by
      have hnn : 0 ≤ 4 * η ^ 2 * R₀ ^ 2 * L13 := by positivity
      nlinarith only [hε1, hnn]
    linarith only [h1, hηJac, show 2 * (1 / (6400 * Real.pi ^ 2)) = 2 / (6400 * Real.pi ^ 2) by ring]
  have hε_part : ε * L13 + 10 * ε * ballVol R₀ ≤ 1 / (3200 * Real.pi ^ 2) := by
    have hbv0 := ballVol_nonneg R₀
    nlinarith only [hεVol, hε, hbv0, hL13_nn]
  have h60_out : 60 * ∫ x : Mom 3, (if R₀ < ‖x‖ ∧ ‖x‖ ≤ 2 * Rcut then ‖rho348 (Tmap n₀ s₀ μ x)‖ ^ 2 else 0) ∂momMeasure 3 ≤
      1 / (6400 * Real.pi ^ 2) := by
    have h1 : 60 * (3 / R₀ ^ 3) = 180 / R₀ ^ 3 := by ring
    have h2 : 180 / R₀ ^ 3 ≤ 200 / R₀ ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith only [h1, h2, hR₀tail, mul_le_mul_of_nonneg_left hrho_out_bound (by norm_num : (0 : ℝ) ≤ 60)]
  have hpi_le : 1 / (800 * Real.pi ^ 2) ≤ 1 / (400 * Real.pi ^ 2) - 1 / (3200 * Real.pi ^ 2) - 2 / (6400 * Real.pi ^ 2) -
      1 / (6400 * Real.pi ^ 2) - 1 / (6400 * Real.pi ^ 2) := by
    have hnn : 0 ≤ 1 / Real.pi ^ 2 := by positivity
    linarith only [hnn,
      show 1 / (400 * Real.pi ^ 2) - 1 / (3200 * Real.pi ^ 2) - 2 / (6400 * Real.pi ^ 2) -
        1 / (6400 * Real.pi ^ 2) - 1 / (6400 * Real.pi ^ 2) = (1 / 640) * (1 / Real.pi ^ 2) by ring,
      show 1 / (800 * Real.pi ^ 2) = (1 / 800) * (1 / Real.pi ^ 2) by ring]
  linarith only [hmono, hgap, hrho_in_mul, hηJac', hε_part, h60_out, hηVol, hpi_le]

/-! ## Section 6.4: Small and moderate `K` lower bound (`0 < ‖tx μ K‖ ≤ S`) -/

/-- Convert a `volume`-`lintegral` bound into `momMeasure 3` integrability and integral bound. -/
private lemma integrable_mom3_of_lintegral {F : Mom 3 → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    {B : ℝ} (hB : 0 ≤ B) (hl : ∫⁻ x : Mom 3, ENNReal.ofReal (F x) ≤ ENNReal.ofReal B) :
    Integrable F (momMeasure 3) ∧ ∫ x : Mom 3, F x ∂momMeasure 3 ≤ B := by
  have hFv : Integrable F (volume : Measure (Mom 3)) := by
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hF0)]
    exact hl.trans_lt ENNReal.ofReal_lt_top
  have hFm : Integrable F (momMeasure 3) := hFv.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hFm, ?_⟩
  unfold momMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hF0) hF.aestronglyMeasurable]
  have htoR : (∫⁻ x : Mom 3, ENNReal.ofReal (F x)).toReal ≤ B := ENNReal.toReal_le_of_le_ofReal hB hl
  have hinv : ((2 * Real.pi) ^ 3)⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    have h1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    exact one_le_pow₀ h1
  calc ((2 * Real.pi) ^ 3)⁻¹ * (∫⁻ x : Mom 3, ENNReal.ofReal (F x)).toReal
      ≤ 1 * B := mul_le_mul hinv htoR ENNReal.toReal_nonneg zero_le_one
    _ = B := one_mul B

/-- Lipschitz bound for the radial cutoff `psiCut R`: `|psiCut R x - psiCut R y| ≤ ‖x - y‖ / R`. -/
private lemma psiCut_lip {R : ℝ} (hR : 0 < R) (x y : Mom 3) :
    |psiCut R x - psiCut R y| ≤ ‖x - y‖ / R := by
  have hpsi1 : ∀ u v : ℝ, |psi1 u - psi1 v| ≤ |u - v| := fun u v => by
    have hmax : ∀ a b c : ℝ, |max c a - max c b| ≤ |a - b| := fun a b c => by
      rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    have hmin : ∀ a b c : ℝ, |min c a - min c b| ≤ |a - b| := fun a b c => by
      rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
      · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right ha, min_eq_right hb]
    calc |psi1 u - psi1 v| ≤ |min (1 : ℝ) (2 - u) - min 1 (2 - v)| := hmax _ _ 0
      _ ≤ |(2 - u) - (2 - v)| := hmin _ _ 1
      _ = |u - v| := by rw [show (2 - u) - (2 - v) = -(u - v) by ring, abs_neg]
  have h1 := hpsi1 (‖x‖ / R) (‖y‖ / R)
  have h2 : |‖x‖ / R - ‖y‖ / R| = |‖x‖ - ‖y‖| / R := by
    rw [← sub_div, abs_div, abs_of_pos hR]
  have h3 : |‖x‖ - ‖y‖| / R ≤ ‖x - y‖ / R :=
    div_le_div_of_nonneg_right (abs_norm_sub_norm_le x y) hR.le
  exact h1.trans (h2.le.trans h3)

set_option maxHeartbeats 600000 in
/-- Outer-region error bound for `0 < ‖tx μ K‖ ≤ S`, `L ≥ max (2 * S) (S + R₀)`, `Rcut = 2 * L`. -/
private lemma outer_error_small_moderate_K {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀)
    {μ η R₀ S L Rcut : ℝ} (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 < η)
    (hR₀ : 10 ≤ R₀) (hS : 1 ≤ S) (hL : max (2 * S) (S + R₀) ≤ L) (hRcut : Rcut = 2 * L)
    (hη5L : η * (5 * L) ≤ 1 / 2)
    (hηS : 12 * η * Rcut ^ 2 ≤ 0.2)
    (hBox : 6 * L < Real.pi / Real.sqrt μ)
    (h300 : ∀ t : TorMom 3, R₀ ≤ ‖tx μ t‖ → 300 ≤ wS n₀ s₀ μ t)
    {K : TorMom 3} (hKS : ‖tx μ K‖ ≤ S) :
    ∃ errOut : Mom 3 → ℝ,
      Integrable errOut (momMeasure 3) ∧
      ((∀ x : Mom 3, 0 ≤ errOut x) ∧ (∀ x : Mom 3, 5 * L < ‖x‖ → errOut x = 0)) ∧
      (∀ t : TorMom 3, L < ‖tx μ t‖ →
        1 ≤ pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K) ∧
        -errOut (tx μ t) ≤ pairBeta Cert3D.theta0 (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K)) ∧
      ∫ x : Mom 3, errOut x ∂momMeasure 3 ≤
        (10 ^ 9 / L ^ 5 + 10 ^ 6 * η ^ 2 * L ^ 2 * ballVol (5 * L)) * ‖tx μ K‖ ^ 2 := by
  have h2S : 2 * S ≤ L := (le_max_left _ _).trans hL
  have hSR₀ : S + R₀ ≤ L := (le_max_right _ _).trans hL
  have hL10 : 10 ≤ L := by linarith
  have hRcut1 : 1 ≤ Rcut := by linarith
  have hη2Rcut : η * (2 * Rcut) ≤ 1 / 2 := by
    have : 2 * Rcut ≤ 5 * L := by linarith
    exact (mul_le_mul_of_nonneg_left this hη0.le).trans hη5L
  have hηS02 : 12 * η * Rcut ^ 2 ≤ 0.2 ∨ True := Or.inr trivial
  -- Define compactly supported `errOut` on `L < ‖x‖ ≤ 5 * L`
  set κ0 := ‖tx μ K‖
  let errOut : Mom 3 → ℝ := fun x =>
    if L < ‖x‖ ∧ ‖x‖ ≤ 5 * L then
      (10 ^ 9 / ‖x‖ ^ 8 + 10 ^ 6 * η ^ 2 * L ^ 2) * κ0 ^ 2
    else 0
  have herr_meas : Measurable errOut := by
    have hset : MeasurableSet {x : Mom 3 | L < ‖x‖ ∧ ‖x‖ ≤ 5 * L} :=
      (measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
    exact Measurable.ite hset
      (((measurable_const.div (continuous_norm.pow 8).measurable).add measurable_const).mul measurable_const)
      measurable_const
  obtain ⟨ht8_int, ht8_val⟩ := radial_tail_r8 (r := L) (by linarith)
  have herr_le : ∀ x : Mom 3, errOut x ≤
      (10 ^ 9 * κ0 ^ 2) * (if L < ‖x‖ then (1 : ℝ) / ‖x‖ ^ 8 else 0) +
      (10 ^ 6 * η ^ 2 * L ^ 2 * κ0 ^ 2) * ballInd (5 * L) x := by
    intro x; dsimp only [errOut, ballInd]
    by_cases h : L < ‖x‖ ∧ ‖x‖ ≤ 5 * L
    · rw [ite_eq_left h, ite_eq_left h.1, ite_eq_left h.2]; ring_nf; exact le_rfl
    · rw [ite_eq_right h]
      refine add_nonneg (mul_nonneg (by positivity) ?_) (mul_nonneg (by positivity) ?_)
      · split_ifs <;> positivity
      · split_ifs <;> norm_num
  have herr_nn : ∀ x : Mom 3, 0 ≤ errOut x := fun x => by dsimp [errOut]; split_ifs <;> positivity
  have herr_int : Integrable errOut (momMeasure 3) := by
    refine ((ht8_int.const_mul (10 ^ 9 * κ0 ^ 2)).add
        ((integrable_ballInd (5 * L)).const_mul (10 ^ 6 * η ^ 2 * L ^ 2 * κ0 ^ 2))).mono'
      herr_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (herr_nn x)]; exact herr_le x
  refine ⟨errOut, herr_int, ⟨herr_nn, fun x hx => by dsimp [errOut]; exact ite_eq_right (fun h => not_lt_of_ge h.2 hx)⟩, ?_, ?_⟩
  · -- Pointwise check for `L < ‖tx μ t‖`
    intro t htL
    have htri1 : ‖tx μ t‖ ≤ ‖tx μ (t + K)‖ + ‖tx μ K‖ := by
      have := norm_tx_add_le hμ (t + K) (-K)
      rw [show t + K + -K = t by abel, norm_tx_neg hμ] at this; exact this
    have ht_R₀ : R₀ ≤ ‖tx μ t‖ := by linarith
    have ht'_R₀ : R₀ ≤ ‖tx μ (t + K)‖ := by linarith
    have hq : 300 ≤ ‖scaleVec n₀ s₀ (scaleG μ t)‖ ^ 2 := by
      rw [norm_scaleVec_scaleG_sq hμ t]; exact h300 t ht_R₀
    have hq' : 300 ≤ ‖scaleVec n₀ s₀ (scaleG μ (t + K))‖ ^ 2 := by
      rw [norm_scaleVec_scaleG_sq hμ (t + K)]; exact h300 (t + K) ht'_R₀
    have hr : ‖rMap n₀ s₀ μ Rcut t‖ ≤ 1 := norm_rMap_le_one hn hs hμ hη hη0.le hRcut1 hη2Rcut hηS t
    have hr' : ‖rMap n₀ s₀ μ Rcut (t + K)‖ ≤ 1 := norm_rMap_le_one hn hs hμ hη hη0.le hRcut1 hη2Rcut hηS (t + K)
    have hfar := hB_far_348 (scaleVec n₀ s₀ (scaleG μ t)) (scaleVec n₀ s₀ (scaleG μ (t + K)))
      (rMap n₀ s₀ μ Rcut t) (rMap n₀ s₀ μ Rcut (t + K)) hq hq' hr hr'
    rw [← pairU_phi1_eq hμ Rcut t (t + K), ← pairE_wS_eq hμ t (t + K)] at hfar
    refine ⟨hfar.1, ?_⟩
    have hβeq : pairBeta Cert3D.theta0 (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K) =
        max 0 (1 - ‖scaleVec n₀ s₀ (scaleG μ t)‖ ^ 2) + max 0 (1 - ‖scaleVec n₀ s₀ (scaleG μ (t + K))‖ ^ 2) -
          (pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K) - pairE Cert3D.theta0 (wS n₀ s₀ μ) 1 t (t + K)) ^ 2 /
            (4 * pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K)) := by
      unfold pairBeta HubbardTexture.negE
      rw [norm_scaleVec_scaleG_sq hμ t, norm_scaleVec_scaleG_sq hμ (t + K)]
    rw [hβeq]
    suffices hdiff : 15 * ‖rMap n₀ s₀ μ Rcut t - rMap n₀ s₀ μ Rcut (t + K)‖ ^ 2 ≤ errOut (tx μ t) by
      linarith [hfar.2]
    set x := tx μ t
    set x' := tx μ (t + K)
    by_cases h5L : ‖x‖ ≤ 5 * L
    · -- Check if both `‖x‖ ≥ 2 * Rcut` and `‖x'‖ ≥ 2 * Rcut`
      by_cases hboth : 2 * Rcut ≤ ‖x‖ ∧ 2 * Rcut ≤ ‖x'‖
      · rw [rMap_out (by linarith) hboth.1, rMap_out (by linarith) hboth.2, sub_self, norm_zero]
        have := herr_nn x; linarith
      · have hx'_eq : x' = x + tx μ K := by
          refine tx_add_of_near hμ t K hKS (Or.inl h5L) (by linarith only [h2S, hBox, hS])
        have htri2 : ‖x'‖ ≤ ‖x‖ + κ0 := by rw [hx'_eq]; exact norm_add_le _ _
        have hx5 : ‖x‖ ≤ 5 * L := h5L
        have hx'5 : ‖x'‖ ≤ 5 * L := by
          push Not at hboth
          by_cases h1 : 2 * Rcut ≤ ‖x‖
          · exact (hboth h1).le.trans (by linarith)
          · linarith
        have hx'_half : ‖x‖ / 2 ≤ ‖x'‖ := by linarith
        have hxpos : 0 < ‖x‖ := by linarith
        -- Decompose `rMap t - rMap (t + K) = (ψ - ψ') • v + ψ' • (v - v')`
        set ψ := psiCut Rcut x
        set ψ' := psiCut Rcut x'
        set v := scaleJ n₀ s₀ (rho348 (Tmap n₀ s₀ μ x)) - Real.sqrt Cert3D.theta0 • Smap n₀ s₀ μ t
        set v' := scaleJ n₀ s₀ (rho348 (Tmap n₀ s₀ μ x')) - Real.sqrt Cert3D.theta0 • Smap n₀ s₀ μ (t + K)
        have hdecomp : rMap n₀ s₀ μ Rcut t - rMap n₀ s₀ μ Rcut (t + K) =
            (ψ - ψ') • v + ψ' • (v - v') := by
          unfold rMap; dsimp only [ψ, ψ', v, v']; module
        have hsqrtθ : Real.sqrt Cert3D.theta0 ≤ 1 := Real.sqrt_le_one.mpr (by norm_num [Cert3D.theta0])
        -- Bound term 1: `‖(ψ - ψ') • v‖ ≤ (8 / ‖x‖^4 + 38 * η * L) * κ0`
        have hT1 : ‖(ψ - ψ') • v‖ ≤ (8 / ‖x‖ ^ 4 + 38 * η * L) * κ0 := by
          rw [norm_smul, Real.norm_eq_abs]
          have hlip : |ψ - ψ'| ≤ κ0 / (2 * L) := by
            have := psiCut_lip (show 0 < Rcut by linarith only [hRcut, hL10]) x x'
            rw [hx'_eq, show x - (x + tx μ K) = -tx μ K by abel, norm_neg, hRcut] at this
            dsimp only [ψ, ψ', κ0]; rw [hx'_eq, hRcut]; exact this
          have hv : ‖v‖ ≤ 3 / ‖x‖ ^ 3 + 75 * η * L ^ 2 := by
            refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_scaleJ hn hs]
              have hTge := norm_Tmap_ge_half hn hs hμ hη hη0.le hη5L hx5
              have hT1 : 1 ≤ ‖Tmap n₀ s₀ μ x‖ := by linarith
              have hout := norm_rho348_outside _ hT1
              have h3 : (3 / 4 * ‖x‖) ^ 3 ≤ ‖Tmap n₀ s₀ μ x‖ ^ 3 := pow_le_pow_left₀ (by positivity) hTge 3
              have hdiv : Real.sqrt Cert3D.theta0 / ‖Tmap n₀ s₀ μ x‖ ^ 3 ≤
                  Real.sqrt Cert3D.theta0 / (3 / 4 * ‖x‖) ^ 3 :=
                div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) h3
              have hnum : Real.sqrt Cert3D.theta0 / (3 / 4 * ‖x‖) ^ 3 ≤ 3 / ‖x‖ ^ 3 := by
                have h3' : (3 / 4 * ‖x‖) ^ 3 = (27 / 64 : ℝ) * ‖x‖ ^ 3 := by ring
                rw [h3', show Real.sqrt Cert3D.theta0 / ((27 / 64 : ℝ) * ‖x‖ ^ 3) =
                  (Real.sqrt Cert3D.theta0 / (27 / 64)) / ‖x‖ ^ 3 by ring]
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                nlinarith
              exact hout.trans (hdiv.trans hnum)
            · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
              have hSm := norm_Smap_le hn hs hμ hη hη0.le hη5L t hx5
              have hsq : ‖x‖ ^ 2 ≤ (5 * L) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx5 2
              have hSm' : ‖Smap n₀ s₀ μ t‖ ≤ 75 * η * L ^ 2 := by
                calc ‖Smap n₀ s₀ μ t‖ ≤ 3 * η * ‖x‖ ^ 2 := hSm
                  _ ≤ 3 * η * (5 * L) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
                  _ = 75 * η * L ^ 2 := by ring
              exact (mul_le_mul hsqrtθ hSm' (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          have hprod := mul_le_mul hlip hv (norm_nonneg _) (by positivity)
          have h3over : κ0 / (2 * L) * (3 / ‖x‖ ^ 3) ≤ 8 / ‖x‖ ^ 4 * κ0 := by
            have h1 : 1 / (2 * L) ≤ 5 / (2 * ‖x‖) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
            have h2 : 3 / (2 * L * ‖x‖ ^ 3) ≤ 8 / ‖x‖ ^ 4 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hx3 : 0 < ‖x‖ ^ 3 := by positivity
              have e1 : 3 * ‖x‖ ^ 4 = (3 * ‖x‖) * ‖x‖ ^ 3 := by ring
              have e2 : 8 * (2 * L * ‖x‖ ^ 3) = (16 * L) * ‖x‖ ^ 3 := by ring
              nlinarith only [hx5, hx3, e1, e2, hL10]
            calc κ0 / (2 * L) * (3 / ‖x‖ ^ 3) = 3 / (2 * L * ‖x‖ ^ 3) * κ0 := by ring
              _ ≤ 8 / ‖x‖ ^ 4 * κ0 := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
          have h75 : κ0 / (2 * L) * (75 * η * L ^ 2) ≤ 38 * η * L * κ0 := by
            have hLne : L ≠ 0 := by linarith only [hL10]
            have e : κ0 / (2 * L) * (75 * η * L ^ 2) = 37.5 * η * L * κ0 := by field_simp [hLne]; ring
            rw [e]; nlinarith only [show 0 ≤ η * L * κ0 by positivity]
          linarith only [hprod, h3over, h75,
            show κ0 / (2 * L) * (3 / ‖x‖ ^ 3 + 75 * η * L ^ 2) =
              κ0 / (2 * L) * (3 / ‖x‖ ^ 3) + κ0 / (2 * L) * (75 * η * L ^ 2) by ring,
            show (8 / ‖x‖ ^ 4 + 38 * η * L) * κ0 = 8 / ‖x‖ ^ 4 * κ0 + 38 * η * L * κ0 by ring]
        -- Bound term 2: `‖ψ' • (v - v')‖ ≤ (4100 / ‖x‖^4 + 10 * η * L) * κ0`
        have hT2 : ‖ψ' • (v - v')‖ ≤ (4100 / ‖x‖ ^ 4 + 10 * η * L) * κ0 := by
          rw [norm_smul, Real.norm_of_nonneg (psiCut_mem Rcut x').1]
          have hψ'1 := (psiCut_mem Rcut x').2
          refine (mul_le_mul_of_nonneg_right hψ'1 (norm_nonneg _)).trans ?_
          rw [one_mul]
          have hv_diff : v - v' = scaleJ n₀ s₀ (rho348 (Tmap n₀ s₀ μ x) - rho348 (Tmap n₀ s₀ μ x')) -
              Real.sqrt Cert3D.theta0 • (Smap n₀ s₀ μ t - Smap n₀ s₀ μ (t + K)) := by
            dsimp only [v, v']; rw [map_sub]; module
          rw [hv_diff, add_mul]
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_scaleJ hn hs]
            have hr2 : 2 ≤ 3 / 8 * ‖x‖ := by linarith
            have hTx : 3 / 8 * ‖x‖ ≤ ‖Tmap n₀ s₀ μ x‖ := by
              have := norm_Tmap_ge_half hn hs hμ hη hη0.le hη5L hx5; linarith
            have hTx' : 3 / 8 * ‖x‖ ≤ ‖Tmap n₀ s₀ μ x'‖ := by
              have := norm_Tmap_ge_half hn hs hμ hη hη0.le hη5L hx'5; linarith
            have hrho := norm_rho348_sub_outside (Tmap n₀ s₀ μ x) (Tmap n₀ s₀ μ x') hr2 hTx hTx'
            have hTlip : ‖Tmap n₀ s₀ μ x - Tmap n₀ s₀ μ x'‖ ≤ 2 * κ0 := by
              have hsub := norm_Tmap_sub_sub hn hs hμ hη hη0.le (show 0 ≤ 5 * L by positivity) hη5L hx5 hx'5
              have hη2 : η ^ 2 * (5 * L) ^ 2 ≤ 1 := by
                have : (η * (5 * L)) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hη5L 2
                linarith only [this, show (η * (5 * L)) ^ 2 = η ^ 2 * (5 * L) ^ 2 by ring]
              have h1 := norm_sub_norm_le (Tmap n₀ s₀ μ x - Tmap n₀ s₀ μ x') (x - x')
              have hxx' : ‖x - x'‖ = κ0 := by
                rw [hx'_eq, show x - (x + tx μ K) = -tx μ K by abel, norm_neg]
              rw [hxx'] at hsub h1
              have h2 : η ^ 2 * (5 * L) ^ 2 / 3 * κ0 ≤ κ0 := by nlinarith only [hη2, norm_nonneg (tx μ K)]
              linarith only [hsub, h1, h2]
            have hmul := mul_le_mul_of_nonneg_left hTlip (show 0 ≤ 40 / (3 / 8 * ‖x‖) ^ 4 by positivity)
            have hnum : 40 / (3 / 8 * ‖x‖) ^ 4 * (2 * κ0) ≤ 4100 / ‖x‖ ^ 4 * κ0 := by
              have e : 40 / (3 / 8 * ‖x‖) ^ 4 * (2 * κ0) = (80 / (3 / 8 : ℝ) ^ 4) / ‖x‖ ^ 4 * κ0 := by ring
              rw [e]
              refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (norm_nonneg _)
            exact hrho.trans (hmul.trans hnum)
          · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            have hSm := norm_Smap_sub_le hn hs hμ hη hη0.le (show 0 ≤ 5 * L by positivity) hη5L t (t + K) hx5 hx'5
            have hxx' : ‖x - x'‖ = κ0 := by
              rw [hx'_eq, show x - (x + tx μ K) = -tx μ K by abel, norm_neg]
            rw [hxx'] at hSm
            have hSm' : ‖Smap n₀ s₀ μ t - Smap n₀ s₀ μ (t + K)‖ ≤ 10 * η * L * κ0 := by
              calc _ ≤ 2 * η * (5 * L) * κ0 := hSm
                _ = 10 * η * L * κ0 := by ring
            exact (mul_le_mul hsqrtθ hSm' (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        -- Combine `hT1` and `hT2`
        have htot : ‖rMap n₀ s₀ μ Rcut t - rMap n₀ s₀ μ Rcut (t + K)‖ ≤ (4108 / ‖x‖ ^ 4 + 48 * η * L) * κ0 := by
          rw [hdecomp]
          exact (norm_add_le _ _).trans (by
            linarith only [hT1, hT2, show (8 / ‖x‖ ^ 4 + 38 * η * L) * κ0 + (4100 / ‖x‖ ^ 4 + 10 * η * L) * κ0 =
              (4108 / ‖x‖ ^ 4 + 48 * η * L) * κ0 by ring])
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htot 2
        have hsq2 : ((4108 / ‖x‖ ^ 4 + 48 * η * L) * κ0) ^ 2 ≤
            (2 * (4108 / ‖x‖ ^ 4) ^ 2 + 2 * (48 * η * L) ^ 2) * κ0 ^ 2 := by
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          nlinarith [sq_nonneg (4108 / ‖x‖ ^ 4 - 48 * η * L)]
        have herr_val : errOut x = (10 ^ 9 / ‖x‖ ^ 8 + 10 ^ 6 * η ^ 2 * L ^ 2) * κ0 ^ 2 :=
          ite_eq_left ⟨htL, hx5⟩
        rw [herr_val]
        have h1 : 15 * (2 * (4108 / ‖x‖ ^ 4) ^ 2) ≤ 10 ^ 9 / ‖x‖ ^ 8 := by
          have e : 15 * (2 * (4108 / ‖x‖ ^ 4) ^ 2) = (30 * 4108 ^ 2) / ‖x‖ ^ 8 := by ring
          rw [e]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        have h2 : 15 * (2 * (48 * η * L) ^ 2) ≤ 10 ^ 6 * η ^ 2 * L ^ 2 := by
          nlinarith [sq_nonneg (η * L)]
        have h3 := mul_le_mul_of_nonneg_right (add_le_add h1 h2) (sq_nonneg κ0)
        linarith
    · -- `5 * L < ‖x‖`: both `rMap` vanish!
      push Not at h5L
      have hx_out : 2 * Rcut ≤ ‖x‖ := by linarith
      have hx'_out : 2 * Rcut ≤ ‖x'‖ := by linarith
      rw [rMap_out (by linarith) hx_out, rMap_out (by linarith) hx'_out, sub_self, norm_zero]
      have := herr_nn x; linarith
  · -- Integral bound
    have hmono := integral_mono herr_int
      ((ht8_int.const_mul (10 ^ 9 * κ0 ^ 2)).add ((integrable_ballInd (5 * L)).const_mul (10 ^ 6 * η ^ 2 * L ^ 2 * κ0 ^ 2))) herr_le
    change _ ≤ ∫ x : Mom 3, (10 ^ 9 * κ0 ^ 2 * (if L < ‖x‖ then (1 : ℝ) / ‖x‖ ^ 8 else 0)) +
      (10 ^ 6 * η ^ 2 * L ^ 2 * κ0 ^ 2 * ballInd (5 * L) x) ∂momMeasure 3 at hmono
    rw [integral_add (ht8_int.const_mul _) ((integrable_ballInd (5 * L)).const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    change _ ≤ 10 ^ 9 * κ0 ^ 2 * _ + 10 ^ 6 * η ^ 2 * L ^ 2 * κ0 ^ 2 * ballVol (5 * L) at hmono
    have h1 := mul_le_mul_of_nonneg_left ht8_val (show 0 ≤ 10 ^ 9 * κ0 ^ 2 by positivity)
    linarith [show 10 ^ 9 * κ0 ^ 2 * (1 / L ^ 5) + 10 ^ 6 * η ^ 2 * L ^ 2 * κ0 ^ 2 * ballVol (5 * L) =
      (10 ^ 9 / L ^ 5 + 10 ^ 6 * η ^ 2 * L ^ 2 * ballVol (5 * L)) * κ0 ^ 2 by ring]

set_option maxHeartbeats 800000 in
/-- Pointwise comparison `Cert3D.beta0 k_w y - β_lat(y, y', k_w)` on the good set `8 * L * δ₀ * κ < |‖z'‖^2 - 1|`. -/
private lemma pointwise_good_beta_diff {L κ δ₀ : ℝ} (hL : 10 ≤ L) (hκ0 : 0 < κ) (hκL : κ ≤ L)
    (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / (100 * L ^ 2))
    {y y' z' k_w : Mom 3} (hz' : z' = y + k_w) (hkw : ‖k_w‖ = κ)
    (hyL : ‖y‖ ≤ L) (hy'L : ‖y'‖ ≤ 2 * L) (hz'L : ‖z'‖ ≤ 2 * L)
    (hdist : ‖y' - z'‖ ≤ δ₀ * κ)
    (hsq_diff : |‖y'‖ ^ 2 - ‖z'‖ ^ 2| ≤ 4 * L * δ₀ * κ)
    (hAB_diff : |‖y‖ ^ 2 - ‖z'‖ ^ 2| ≤ 3 * L * κ)
    (hgood : 8 * L * δ₀ * κ < |‖z'‖ ^ 2 - 1|) :
    let A := ‖y‖ ^ 2
    let B := ‖z'‖ ^ 2
    let a := |A - 1|
    let b := |B - 1|
    let U' := pairU Cert3D.wSq 1 Cert3D.Phi0 y y'
    let E' := (A - 1) + (‖y'‖ ^ 2 - 1) - Cert3D.theta0 * κ ^ 2
    let betaLat := max 0 (1 - A) + max 0 (1 - ‖y'‖ ^ 2) - (U' - E') ^ 2 / (4 * U')
    Cert3D.beta0 k_w y - betaLat ≤
      if b ≤ 4 * L * κ then
        10 ^ 6 * L ^ 3 * δ₀ * κ ^ 2 / b +
          10 ^ 4 * L ^ 2 * δ₀ * κ ^ 5 / ((a + b) ^ (3 / 2 : ℝ) * Real.sqrt b)
      else
        2 * 10 ^ 10 * L ^ 10 * δ₀ * κ ^ 4 / b ^ 3 := by
  intro A B a b U' E' betaLat
  set B' := ‖y'‖ ^ 2
  set b' := |B' - 1|
  set U₀ := pairU Cert3D.wSq 1 Cert3D.Phi0 y z'
  set E₀ := (A - 1) + (B - 1) - Cert3D.theta0 * κ ^ 2
  set N₀ := ‖Cert3D.Phi0 y - Cert3D.Phi0 z'‖ ^ 2
  set N' := ‖Cert3D.Phi0 y - Cert3D.Phi0 y'‖ ^ 2
  set m := ‖Cert3D.Phi0 y - Cert3D.Phi0 z'‖
  set m' := ‖Cert3D.Phi0 y - Cert3D.Phi0 y'‖
  set Δ := ‖Cert3D.Phi0 y' - Cert3D.Phi0 z'‖
  have hb_pos : 0 < b := lt_trans (by positivity) hgood
  have hB_ne1 : B ≠ 1 := sub_ne_zero.mp (abs_pos.mp hb_pos)
  have hsqrt_b_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hab_pos : 0 < a + b := add_pos_of_nonneg_of_pos (abs_nonneg _) hb_pos
  -- Same side of unit sphere for `y'` and `z'`, plus `b / 2 ≤ b' ≤ 3/2 * b`
  have hsame : B' < 1 ↔ B < 1 := by
    have hdiff := abs_le.mp hsq_diff
    by_cases hlt : B < 1
    · have hb_eq : b = 1 - B := by rw [show b = |B - 1| from rfl, abs_of_neg (by linarith)]; ring
      constructor
      · intro _; exact hlt
      · intro _; linarith
    · have hb_eq : b = B - 1 := by rw [show b = |B - 1| from rfl, abs_of_nonneg (by linarith)]
      constructor
      · intro h'; linarith
      · intro h'; exact absurd h' hlt
  have hb'_ge : b / 2 ≤ b' := by
    have htri := abs_sub_abs_le_abs_sub (B - 1) (B' - 1)
    rw [show (B - 1) - (B' - 1) = -(B' - B) by ring, abs_neg] at htri
    linarith
  have hb'_le : b' ≤ 3 / 2 * b := by
    have htri := abs_sub_abs_le_abs_sub (B' - 1) (B - 1)
    rw [show (B' - 1) - (B - 1) = B' - B by ring] at htri
    linarith
  have hb_le5L : b ≤ 5 * L ^ 2 := by
    have hB_le : B ≤ 4 * L ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg z') hz'L 2; nlinarith
    have hB_nn : 0 ≤ B := sq_nonneg _
    rw [show b = |B - 1| from rfl, abs_le]; constructor <;> nlinarith
  have hsqrt_b_le : Real.sqrt b ≤ 3 * L := by
    have h1 : b ≤ (3 * L) ^ 2 := by nlinarith
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 3 * L)]
    exact Real.sqrt_le_sqrt h1
  -- Lower bounds on `U₀`, `U'` from `Cert3D.lemma_5_4`
  have hU₀_ge : 0.131 * (a + b) ≤ U₀ := Cert3D.lemma_5_4 y z'
  have hU'_ge : 0.065 * (a + b) ≤ U' := by
    have h1 := Cert3D.lemma_5_4 y y'
    have h2 : 0.131 * (a + b') ≤ U' := h1
    nlinarith [abs_nonneg (A - 1)]
  have hU₀_pos : 0 < U₀ := by linarith
  have hU'_pos : 0 < U' := by linarith
  -- Bound `Δ = ‖Phi0 y' - Phi0 z'‖ ≤ 40 * L^2 * δ₀ * κ / √b`
  have hΔ_le : Δ ≤ 40 * L ^ 2 * δ₀ * κ / Real.sqrt b := by
    have h1 := norm_Phi0_sub_same_side y' z' hsame hB_ne1
    have h2 : 2 * ‖y' - z'‖ + 2 * |B' - B| ≤ 10 * L * δ₀ * κ := by nlinarith [mul_pos hδ0 hκ0]
    have h3 : 10 * L * δ₀ * κ ≤ 30 * L ^ 2 * δ₀ * κ / Real.sqrt b := by
      rw [le_div_iff₀ hsqrt_b_pos]
      have := mul_le_mul_of_nonneg_left hsqrt_b_le (show 0 ≤ 10 * L * δ₀ * κ by positivity)
      linarith [show 10 * L * δ₀ * κ * (3 * L) = 30 * L ^ 2 * δ₀ * κ by ring]
    have h4 : 2 * |B' - B| / Real.sqrt b ≤ 10 * L ^ 2 * δ₀ * κ / Real.sqrt b := by
      refine div_le_div_of_nonneg_right ?_ hsqrt_b_pos.le
      have hL2 : 8 * L ≤ 10 * L ^ 2 := by nlinarith only [hL]
      have h8 : 8 * L * δ₀ * κ ≤ 10 * L ^ 2 * δ₀ * κ := by
        have hpos : 0 ≤ δ₀ * κ := mul_nonneg hδ0.le hκ0.le
        nlinarith only [hL2, hpos]
      linarith only [hsq_diff, h8]
    linarith only [h1, h2, h3, h4,
      show 30 * L ^ 2 * δ₀ * κ / Real.sqrt b + 10 * L ^ 2 * δ₀ * κ / Real.sqrt b =
        40 * L ^ 2 * δ₀ * κ / Real.sqrt b by ring]
  -- Bound `m ≤ √(a + b)` and `m' ≤ 2 * √(a + b)`
  have hm_le : m ≤ Real.sqrt (a + b) := by
    have hN₀_le : m ^ 2 ≤ a + b := by
      have : U₀ = a + b - m ^ 2 := rfl
      linarith only [this, hU₀_pos]
    have h1 := Real.sqrt_le_sqrt hN₀_le
    rwa [Real.sqrt_sq (norm_nonneg (Cert3D.Phi0 y - Cert3D.Phi0 z'))] at h1
  have hm'_le : m' ≤ 2 * Real.sqrt (a + b) := by
    have hN'_le : m' ^ 2 ≤ 4 * (a + b) := by
      have : U' = a + b' - m' ^ 2 := rfl
      linarith only [this, hU'_pos, hb'_le, abs_nonneg (A - 1), hb_pos]
    have h1 : m' ≤ Real.sqrt (4 * (a + b)) := by
      have hsq := Real.sqrt_le_sqrt hN'_le
      rwa [Real.sqrt_sq (norm_nonneg (Cert3D.Phi0 y - Cert3D.Phi0 y'))] at hsq
    have h2 : Real.sqrt (4 * (a + b)) = 2 * Real.sqrt (a + b) := by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    linarith only [h1, h2]
  -- Canonical decomposition `Cert3D.beta0 k_w y = P₀ - bS₀^2 / (4 U₀)` and `betaLat = P' - bS'^2 / (4 U')`
  let P₀ : ℝ := if A < 1 ∧ B < 1 then -Cert3D.theta0 * κ ^ 2 else max 0 (1 - A) + max 0 (1 - B)
  let P' : ℝ := if A < 1 ∧ B < 1 then -Cert3D.theta0 * κ ^ 2 else max 0 (1 - A) + max 0 (1 - B')
  let bS₀ : ℝ := if A < 1 ∧ B < 1 then N₀ + Cert3D.theta0 * κ ^ 2 else U₀ - E₀
  let bS' : ℝ := if A < 1 ∧ B < 1 then N' + Cert3D.theta0 * κ ^ 2 else U' - E'
  have hbeta0_eq : Cert3D.beta0 k_w y = P₀ - bS₀ ^ 2 / (4 * U₀) := by
    have hdef : Cert3D.beta0 k_w y = max 0 (1 - A) + max 0 (1 - B) - (U₀ - E₀) ^ 2 / (4 * U₀) := by
      unfold Cert3D.beta0 pairBeta HubbardTexture.negE pairE
      simp only [Cert3D.wSq, ← hz', show y - z' = -k_w by rw [hz']; abel, norm_neg, hkw]; rfl
    rw [hdef]; dsimp only [P₀, bS₀]
    by_cases h11 : A < 1 ∧ B < 1
    · rw [ite_eq_left h11, ite_eq_left h11]
      have hmA : max (0 : ℝ) (1 - A) = 1 - A := max_eq_right (by linarith only [h11.1])
      have hmB : max (0 : ℝ) (1 - B) = 1 - B := max_eq_right (by linarith only [h11.2])
      have ha_eq : a = 1 - A := by rw [show a = |A - 1| from rfl, abs_of_neg (by linarith only [h11.1])]; ring
      have hb_eq : b = 1 - B := by rw [show b = |B - 1| from rfl, abs_of_neg (by linarith only [h11.2])]; ring
      have hU_eq : U₀ = (1 - A) + (1 - B) - N₀ := by dsimp [U₀, pairU, Cert3D.wSq]; rw [← ha_eq, ← hb_eq]
      have hUE_eq : U₀ - E₀ = 2 * U₀ + (N₀ + Cert3D.theta0 * κ ^ 2) := by
        dsimp [E₀]; linarith only [hU_eq]
      rw [hmA, hmB, hUE_eq]
      have hU_ne : U₀ ≠ 0 := hU₀_pos.ne'
      field_simp [hU_ne]; rw [hU_eq]; ring
    · rw [ite_eq_right h11, ite_eq_right h11]
  have hbetaLat_eq : betaLat = P' - bS' ^ 2 / (4 * U') := by
    dsimp only [betaLat, P', bS']
    by_cases h11 : A < 1 ∧ B < 1
    · rw [ite_eq_left h11, ite_eq_left h11]
      have hB'lt : B' < 1 := hsame.mpr h11.2
      have hmA : max (0 : ℝ) (1 - A) = 1 - A := max_eq_right (by linarith only [h11.1])
      have hmB' : max (0 : ℝ) (1 - B') = 1 - B' := max_eq_right (by linarith only [hB'lt])
      have ha_eq : a = 1 - A := by rw [show a = |A - 1| from rfl, abs_of_neg (by linarith only [h11.1])]; ring
      have hb'_eq : b' = 1 - B' := by rw [show b' = |B' - 1| from rfl, abs_of_neg (by linarith only [hB'lt])]; ring
      have hU'_eq : U' = (1 - A) + (1 - B') - N' := by dsimp [U', pairU, Cert3D.wSq]; rw [← ha_eq, ← hb'_eq]
      have hUE'_eq : U' - E' = 2 * U' + (N' + Cert3D.theta0 * κ ^ 2) := by
        dsimp [E']; linarith only [hU'_eq]
      rw [hmA, hmB', hUE'_eq]
      have hU'_ne : U' ≠ 0 := hU'_pos.ne'
      field_simp [hU'_ne]; rw [hU'_eq]; ring
    · rw [ite_eq_right h11, ite_eq_right h11]
  -- Algebraic identity for difference
  have hdiff_id : Cert3D.beta0 k_w y - betaLat =
      (P₀ - P') + (bS' - bS₀) * (bS' + bS₀) / (4 * U') + bS₀ ^ 2 * (U₀ - U') / (4 * U' * U₀) := by
    rw [hbeta0_eq, hbetaLat_eq]
    have h1 : U₀ ≠ 0 := hU₀_pos.ne'
    have h2 : U' ≠ 0 := hU'_pos.ne'
    field_simp [h1, h2]; ring
  rw [hdiff_id]
  -- Bound `|N' - N₀| ≤ Δ * (m' + m)`
  have hN_diff : |N' - N₀| ≤ Δ * (m' + m) := by
    have h1 : |m' - m| ≤ Δ := by
      have := abs_norm_sub_norm_le (Cert3D.Phi0 y - Cert3D.Phi0 y') (Cert3D.Phi0 y - Cert3D.Phi0 z')
      rwa [show (Cert3D.Phi0 y - Cert3D.Phi0 y') - (Cert3D.Phi0 y - Cert3D.Phi0 z') =
        -(Cert3D.Phi0 y' - Cert3D.Phi0 z') by abel, norm_neg] at this
    have h2 : N' - N₀ = (m' - m) * (m' + m) := by dsimp [N', N', m', m]; ring
    rw [h2, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right h1 (add_nonneg (norm_nonneg _) (norm_nonneg _))
  -- Bound `|b' - b| ≤ |B' - B| ≤ 4 * L * δ₀ * κ`
  have hb_diff : |b' - b| ≤ 4 * L * δ₀ * κ := by
    have htri := abs_abs_sub_abs_le_abs_sub (B' - 1) (B - 1)
    rw [show (B' - 1) - (B - 1) = B' - B by ring] at htri
    exact htri.trans hsq_diff
  -- Split into Branch 1 (`b ≤ 4 * L * κ`) and Branch 2 (`4 * L * κ < b`)
  by_cases hbr : b ≤ 4 * L * κ
  · rw [ite_eq_left hbr]
    have ha_le : a ≤ 7 * L * κ := by
      have htri := abs_sub_abs_le_abs_sub (A - 1) (B - 1)
      rw [show (A - 1) - (B - 1) = A - B by ring] at htri
      linarith
    have hab_le : a + b ≤ 11 * L * κ := by linarith
    have hP_diff : |P₀ - P'| ≤ 4 * L * δ₀ * κ := by
      dsimp only [P₀, P']
      by_cases h11 : A < 1 ∧ B < 1
      · rw [ite_eq_left h11, ite_eq_left h11, sub_self, abs_zero]; positivity
      · rw [ite_eq_right h11, ite_eq_right h11,
          show max 0 (1 - A) + max 0 (1 - B) - (max 0 (1 - A) + max 0 (1 - B')) =
            max 0 (1 - B) - max 0 (1 - B') by ring]
        by_cases hBlt : B < 1
        · have hB'lt : B' < 1 := hsame.mpr hBlt
          rw [max_eq_right (by linarith), max_eq_right (by linarith),
            show (1 - B) - (1 - B') = B' - B by ring]
          exact hsq_diff
        · have hB'ge : ¬B' < 1 := mt hsame.mp hBlt
          rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_self, abs_zero]; positivity
    have hN_br1 : |N' - N₀| ≤ 120 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b := by
      have hsum : m' + m ≤ 3 * Real.sqrt (a + b) := by linarith
      calc |N' - N₀| ≤ Δ * (m' + m) := hN_diff
        _ ≤ (40 * L ^ 2 * δ₀ * κ / Real.sqrt b) * (3 * Real.sqrt (a + b)) :=
            mul_le_mul hΔ_le hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = 120 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b := by ring
    have hratio_ge1 : 1 ≤ Real.sqrt (a + b) / Real.sqrt b := by
      rw [one_le_div hsqrt_b_pos]
      exact Real.sqrt_le_sqrt (by linarith [abs_nonneg (A - 1)])
    have h4L_le : 4 * L * δ₀ * κ ≤ 4 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b := by
      have hL1 : 4 * L ≤ 4 * L ^ 2 := by nlinarith only [hL]
      have h1 : 4 * L * δ₀ * κ ≤ 4 * L ^ 2 * δ₀ * κ := by nlinarith only [hL1, mul_pos hδ0 hκ0]
      have h2 : 4 * L ^ 2 * δ₀ * κ ≤ 4 * L ^ 2 * δ₀ * κ * (Real.sqrt (a + b) / Real.sqrt b) :=
        le_mul_of_one_le_right (by positivity) hratio_ge1
      linarith only [h1, h2, show 4 * L ^ 2 * δ₀ * κ * (Real.sqrt (a + b) / Real.sqrt b) =
        4 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b by ring]
    have hU_diff : |U₀ - U'| ≤ 124 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b := by
      have hEq : U₀ - U' = -(b' - b) + (N' - N₀) := by dsimp [U₀, U', pairU, Cert3D.wSq]; ring
      rw [hEq]
      have htri := abs_add_le (-(b' - b)) (N' - N₀)
      rw [abs_neg] at htri
      linarith [show 4 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b +
        120 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b =
        124 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b by ring]
    have hbS_diff : |bS' - bS₀| ≤ 128 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b := by
      dsimp only [bS', bS₀]
      by_cases h11 : A < 1 ∧ B < 1
      · rw [ite_eq_left h11, ite_eq_left h11, show N' + Cert3D.theta0 * κ ^ 2 - (N₀ + Cert3D.theta0 * κ ^ 2) = N' - N₀ by ring]
        have h8 : 0 ≤ 8 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b := by positivity
        linarith only [hN_br1, h8,
          show 120 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b + 8 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b =
            128 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b by ring]
      · rw [ite_eq_right h11, ite_eq_right h11]
        have hEq : (U' - E') - (U₀ - E₀) = (b' - b) - (B' - B) - (N' - N₀) := by
          dsimp [U', U₀, E', E₀, pairU, Cert3D.wSq]; ring
        rw [hEq]
        have h1 := abs_sub ((b' - b) - (B' - B)) (N' - N₀)
        have h2 := abs_sub (b' - b) (B' - B)
        linarith only [h1, h2, hb_diff, hsq_diff, h4L_le, hN_br1,
          show 4 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b +
            4 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b +
            120 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b =
            128 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b by ring]
    have hbS₀_le : |bS₀| ≤ 3 * (a + b) + κ ^ 2 := by
      have hN0 : 0 ≤ N₀ := sq_nonneg _
      have hN0_le : N₀ ≤ a + b := by have : U₀ = a + b - N₀ := rfl; linarith only [this, hU₀_pos]
      have hθ1 : Cert3D.theta0 ≤ 1 := by norm_num [Cert3D.theta0]
      have hθ0 : 0 ≤ Cert3D.theta0 := by norm_num [Cert3D.theta0]
      dsimp only [bS₀]
      by_cases h11 : A < 1 ∧ B < 1
      · rw [ite_eq_left h11, abs_of_nonneg (by positivity)]
        nlinarith only [hN0_le, hθ1, hab_pos, sq_nonneg κ]
      · rw [ite_eq_right h11]
        have hEq : U₀ - E₀ = (a - (A - 1)) + (b - (B - 1)) - N₀ + Cert3D.theta0 * κ ^ 2 := by
          dsimp [U₀, E₀, pairU, Cert3D.wSq]; ring
        rw [hEq, abs_le]
        have hA1 : 0 ≤ a - (A - 1) ∧ a - (A - 1) ≤ 2 * a := by
          constructor <;> linarith only [le_abs_self (A - 1), neg_le_abs (A - 1)]
        have hB1 : 0 ≤ b - (B - 1) ∧ b - (B - 1) ≤ 2 * b := by
          constructor <;> linarith only [le_abs_self (B - 1), neg_le_abs (B - 1)]
        have hθκ0 : 0 ≤ Cert3D.theta0 * κ ^ 2 := mul_nonneg hθ0 (sq_nonneg κ)
        have hθκ1 : Cert3D.theta0 * κ ^ 2 ≤ κ ^ 2 := by nlinarith only [hθ1, sq_nonneg κ]
        constructor <;> linarith only [hA1.1, hA1.2, hB1.1, hB1.2, hN0, hN0_le, hθκ0, hθκ1, abs_nonneg (A - 1), hb_pos]
    have hbS'_le : |bS'| ≤ 6 * (a + b) + κ ^ 2 := by
      have hN'0 : 0 ≤ N' := sq_nonneg _
      have hN'_le : N' ≤ a + b' := by have : U' = a + b' - N' := rfl; linarith only [this, hU'_pos]
      have hθ1 : Cert3D.theta0 ≤ 1 := by norm_num [Cert3D.theta0]
      have hθ0 : 0 ≤ Cert3D.theta0 := by norm_num [Cert3D.theta0]
      dsimp only [bS']
      by_cases h11 : A < 1 ∧ B < 1
      · rw [ite_eq_left h11, abs_of_nonneg (by positivity)]
        nlinarith only [hN'_le, hb'_le, hθ1, hab_pos, sq_nonneg κ, abs_nonneg (A - 1)]
      · rw [ite_eq_right h11]
        have hEq : U' - E' = (a - (A - 1)) + (b' - (B' - 1)) - N' + Cert3D.theta0 * κ ^ 2 := by
          dsimp [U', E', pairU, Cert3D.wSq]; ring
        rw [hEq, abs_le]
        have hA1 : 0 ≤ a - (A - 1) ∧ a - (A - 1) ≤ 2 * a := by
          constructor <;> linarith only [le_abs_self (A - 1), neg_le_abs (A - 1)]
        have hB1 : 0 ≤ b' - (B' - 1) ∧ b' - (B' - 1) ≤ 2 * b' := by
          constructor <;> linarith only [le_abs_self (B' - 1), neg_le_abs (B' - 1)]
        have hθκ0 : 0 ≤ Cert3D.theta0 * κ ^ 2 := mul_nonneg hθ0 (sq_nonneg κ)
        have hθκ1 : Cert3D.theta0 * κ ^ 2 ≤ κ ^ 2 := by nlinarith only [hθ1, sq_nonneg κ]
        constructor <;> linarith only [hA1.1, hA1.2, hB1.1, hB1.2, hN'0, hN'_le, hb'_le, hθκ0, hθκ1, abs_nonneg (A - 1), hb_pos]
    have hratio_le : Real.sqrt (a + b) / Real.sqrt b ≤ 11 * L * κ / b := by
      have h1 : Real.sqrt (a + b) * Real.sqrt b ≤ a + b := by
        have hsq : (Real.sqrt (a + b) * Real.sqrt b) ^ 2 ≤ (a + b) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hab_pos.le, Real.sq_sqrt hb_pos.le]
          nlinarith [abs_nonneg (A - 1)]
        exact le_of_sq_le_sq hsq hab_pos.le
      rw [div_le_div_iff₀ hsqrt_b_pos hb_pos]
      have h2 : Real.sqrt (a + b) * b = (Real.sqrt (a + b) * Real.sqrt b) * Real.sqrt b := by
        rw [mul_assoc, Real.mul_self_sqrt hb_pos.le]
      rw [h2]
      exact mul_le_mul_of_nonneg_right (h1.trans hab_le) hsqrt_b_pos.le
    -- Bound each of the 3 pieces in Branch 1
    have hP_br1 : P₀ - P' ≤ 16 * L ^ 3 * δ₀ * κ ^ 2 / b := by
      have h1 : P₀ - P' ≤ 4 * L * δ₀ * κ := (le_abs_self _).trans hP_diff
      have h2 : 4 * L * δ₀ * κ ≤ 4 * L * δ₀ * κ * (4 * L * κ / b) :=
        le_mul_of_one_le_right (by positivity) ((one_le_div hb_pos).mpr hbr)
      have hL23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ (by linarith only [hL] : (1 : ℝ) ≤ L) (by norm_num : 2 ≤ 3)
      have h3 : 16 * L ^ 2 * δ₀ * κ ^ 2 / b ≤ 16 * L ^ 3 * δ₀ * κ ^ 2 / b := by
        refine div_le_div_of_nonneg_right ?_ hb_pos.le
        have := mul_le_mul_of_nonneg_right hL23 (show 0 ≤ 16 * (δ₀ * κ ^ 2) by positivity)
        linarith only [this, show 16 * L ^ 2 * δ₀ * κ ^ 2 = L ^ 2 * (16 * (δ₀ * κ ^ 2)) by ring,
          show 16 * L ^ 3 * δ₀ * κ ^ 2 = L ^ 3 * (16 * (δ₀ * κ ^ 2)) by ring]
      linarith only [h1, h2, h3, show 4 * L * δ₀ * κ * (4 * L * κ / b) = 16 * L ^ 2 * δ₀ * κ ^ 2 / b by ring]
    have hT1_br1 : (bS' - bS₀) * (bS' + bS₀) / (4 * U') ≤ 55000 * L ^ 3 * δ₀ * κ ^ 2 / b := by
      have hnum : |(bS' - bS₀) * (bS' + bS₀)| ≤
          (128 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b) * (9 * (a + b) + 2 * κ ^ 2) := by
        rw [abs_mul]
        exact mul_le_mul hbS_diff ((abs_add_le _ _).trans (by linarith only [hbS'_le, hbS₀_le])) (abs_nonneg _) (by positivity)
      have hden : 0.26 * (a + b) ≤ 4 * U' := by linarith only [hU'_ge]
      have hdiv : (bS' - bS₀) * (bS' + bS₀) / (4 * U') ≤
          ((128 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b) * (9 * (a + b) + 2 * κ ^ 2)) / (0.26 * (a + b)) := by
        calc (bS' - bS₀) * (bS' + bS₀) / (4 * U')
            ≤ |(bS' - bS₀) * (bS' + bS₀) / (4 * U')| := le_abs_self _
          _ = |(bS' - bS₀) * (bS' + bS₀)| / (4 * U') := by rw [abs_div, abs_of_pos (by linarith only [hU'_pos] : 0 < 4 * U')]
          _ ≤ ((128 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b) * (9 * (a + b) + 2 * κ ^ 2)) / (4 * U') :=
              div_le_div_of_nonneg_right hnum (by linarith only [hU'_pos])
          _ ≤ ((128 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b) * (9 * (a + b) + 2 * κ ^ 2)) / (0.26 * (a + b)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      have hsimp : ((128 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b) * (9 * (a + b) + 2 * κ ^ 2)) / (0.26 * (a + b)) =
          (128 / 0.26) * L ^ 2 * δ₀ * κ * (9 * (Real.sqrt (a + b) / Real.sqrt b) + 2 * κ ^ 2 / (Real.sqrt (a + b) * Real.sqrt b)) := by
        have h1 : Real.sqrt (a + b) ≠ 0 := (Real.sqrt_pos.mpr hab_pos).ne'
        have h2 : Real.sqrt b ≠ 0 := hsqrt_b_pos.ne'
        have h3 : a + b ≠ 0 := hab_pos.ne'
        field_simp [h1, h2, h3]
        rw [Real.sq_sqrt hab_pos.le]
      rw [hsimp] at hdiv
      have hpiece2 : κ ^ 2 / (Real.sqrt (a + b) * Real.sqrt b) ≤ L * κ / b := by
        have h1 : b ≤ Real.sqrt (a + b) * Real.sqrt b := by
          calc b = Real.sqrt b * Real.sqrt b := (Real.mul_self_sqrt hb_pos.le).symm
            _ ≤ Real.sqrt (a + b) * Real.sqrt b :=
                mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith only [abs_nonneg (A - 1)])) hsqrt_b_pos.le
        calc κ ^ 2 / (Real.sqrt (a + b) * Real.sqrt b)
            ≤ κ ^ 2 / b := div_le_div_of_nonneg_left (sq_nonneg _) hb_pos h1
          _ ≤ L * κ / b := div_le_div_of_nonneg_right (by nlinarith only [hκ0, hκL]) hb_pos.le
      have hbr_sum : 9 * (Real.sqrt (a + b) / Real.sqrt b) + 2 * κ ^ 2 / (Real.sqrt (a + b) * Real.sqrt b) ≤
          101 * L * κ / b := by
        linarith only [hratio_le, hpiece2,
          show 2 * κ ^ 2 / (Real.sqrt (a + b) * Real.sqrt b) = 2 * (κ ^ 2 / (Real.sqrt (a + b) * Real.sqrt b)) by ring,
          show 9 * (11 * L * κ / b) + 2 * (L * κ / b) = 101 * L * κ / b by ring]
      have hstep1 := mul_le_mul_of_nonneg_left hbr_sum (show 0 ≤ (128 / 0.26) * L ^ 2 * δ₀ * κ by positivity)
      have hstep2 : (128 / 0.26) * L ^ 2 * δ₀ * κ * (101 * L * κ / b) ≤ 55000 * L ^ 3 * δ₀ * κ ^ 2 / b := by
        have e : (128 / 0.26) * L ^ 2 * δ₀ * κ * (101 * L * κ / b) =
            (128 / 0.26 * 101) * (L ^ 3 * δ₀ * κ ^ 2 / b) := by ring
        rw [e, show 55000 * L ^ 3 * δ₀ * κ ^ 2 / b = 55000 * (L ^ 3 * δ₀ * κ ^ 2 / b) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      exact hdiv.trans (hstep1.trans hstep2)
    have hT2_br1 : bS₀ ^ 2 * (U₀ - U') / (4 * U' * U₀) ≤
        900000 * L ^ 3 * δ₀ * κ ^ 2 / b +
          10 ^ 4 * L ^ 2 * δ₀ * κ ^ 5 / ((a + b) ^ (3 / 2 : ℝ) * Real.sqrt b) := by
      have hbS₀_sq : bS₀ ^ 2 ≤ 18 * (a + b) ^ 2 + 2 * κ ^ 4 := by
        have h1 : bS₀ ^ 2 ≤ (3 * (a + b) + κ ^ 2) ^ 2 := by
          rw [← sq_abs bS₀]; exact pow_le_pow_left₀ (abs_nonneg _) hbS₀_le 2
        nlinarith only [h1, sq_nonneg (3 * (a + b) - κ ^ 2)]
      have hnum : |bS₀ ^ 2 * (U₀ - U')| ≤
          (18 * (a + b) ^ 2 + 2 * κ ^ 4) * (124 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul hbS₀_sq hU_diff (abs_nonneg _) (by positivity)
      have hden : 0.03 * (a + b) ^ 2 ≤ 4 * U' * U₀ := by
        have hmul := mul_le_mul hU'_ge hU₀_ge (by positivity) (by positivity)
        nlinarith only [hmul, sq_nonneg (a + b)]
      have hdiv : bS₀ ^ 2 * (U₀ - U') / (4 * U' * U₀) ≤
          ((18 * (a + b) ^ 2 + 2 * κ ^ 4) * (124 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b)) / (0.03 * (a + b) ^ 2) := by
        calc bS₀ ^ 2 * (U₀ - U') / (4 * U' * U₀)
            ≤ |bS₀ ^ 2 * (U₀ - U') / (4 * U' * U₀)| := le_abs_self _
          _ = |bS₀ ^ 2 * (U₀ - U')| / (4 * U' * U₀) := by rw [abs_div, abs_of_pos (by positivity : 0 < 4 * U' * U₀)]
          _ ≤ ((18 * (a + b) ^ 2 + 2 * κ ^ 4) * (124 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b)) / (4 * U' * U₀) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ ((18 * (a + b) ^ 2 + 2 * κ ^ 4) * (124 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b)) / (0.03 * (a + b) ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      have hrpow : (a + b) ^ (3 / 2 : ℝ) = (a + b) * Real.sqrt (a + b) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hab_pos, Real.rpow_one, Real.sqrt_eq_rpow]
      have hsimp' : ((18 * (a + b) ^ 2 + 2 * κ ^ 4) * (124 * L ^ 2 * δ₀ * κ * Real.sqrt (a + b) / Real.sqrt b)) / (0.03 * (a + b) ^ 2) =
          (124 / 0.03) * L ^ 2 * δ₀ * κ * (18 * (Real.sqrt (a + b) / Real.sqrt b) +
            2 * κ ^ 4 / ((a + b) ^ (3 / 2 : ℝ) * Real.sqrt b)) := by
        rw [hrpow]
        have h1 : Real.sqrt (a + b) ≠ 0 := (Real.sqrt_pos.mpr hab_pos).ne'
        have h2 : Real.sqrt b ≠ 0 := hsqrt_b_pos.ne'
        have h3 : a + b ≠ 0 := hab_pos.ne'
        field_simp [h1, h2, h3]
        rw [Real.sq_sqrt hab_pos.le]; ring
      rw [hsimp'] at hdiv
      have hp1 : (124 / 0.03) * L ^ 2 * δ₀ * κ * (18 * (Real.sqrt (a + b) / Real.sqrt b)) ≤
          900000 * L ^ 3 * δ₀ * κ ^ 2 / b := by
        have h1 := mul_le_mul_of_nonneg_left hratio_le (show 0 ≤ (124 / 0.03) * L ^ 2 * δ₀ * κ * 18 by positivity)
        have e : (124 / 0.03) * L ^ 2 * δ₀ * κ * 18 * (11 * L * κ / b) =
            (124 / 0.03 * 18 * 11) * (L ^ 3 * δ₀ * κ ^ 2 / b) := by ring
        have h2 : (124 / 0.03 * 18 * 11) * (L ^ 3 * δ₀ * κ ^ 2 / b) ≤ 900000 * (L ^ 3 * δ₀ * κ ^ 2 / b) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        linarith only [h1, e, h2, show (124 / 0.03) * L ^ 2 * δ₀ * κ * (18 * (Real.sqrt (a + b) / Real.sqrt b)) =
          (124 / 0.03) * L ^ 2 * δ₀ * κ * 18 * (Real.sqrt (a + b) / Real.sqrt b) by ring,
          show 900000 * L ^ 3 * δ₀ * κ ^ 2 / b = 900000 * (L ^ 3 * δ₀ * κ ^ 2 / b) by ring]
      have hp2 : (124 / 0.03) * L ^ 2 * δ₀ * κ * (2 * κ ^ 4 / ((a + b) ^ (3 / 2 : ℝ) * Real.sqrt b)) ≤
          10 ^ 4 * L ^ 2 * δ₀ * κ ^ 5 / ((a + b) ^ (3 / 2 : ℝ) * Real.sqrt b) := by
        have e : (124 / 0.03) * L ^ 2 * δ₀ * κ * (2 * κ ^ 4 / ((a + b) ^ (3 / 2 : ℝ) * Real.sqrt b)) =
            (124 / 0.03 * 2) * (L ^ 2 * δ₀ * κ ^ 5 / ((a + b) ^ (3 / 2 : ℝ) * Real.sqrt b)) := by ring
        rw [e, show 10 ^ 4 * L ^ 2 * δ₀ * κ ^ 5 / ((a + b) ^ (3 / 2 : ℝ) * Real.sqrt b) =
          10 ^ 4 * (L ^ 2 * δ₀ * κ ^ 5 / ((a + b) ^ (3 / 2 : ℝ) * Real.sqrt b)) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith only [hdiv, hp1, hp2, show (124 / 0.03) * L ^ 2 * δ₀ * κ *
        (18 * (Real.sqrt (a + b) / Real.sqrt b) + 2 * κ ^ 4 / ((a + b) ^ (3 / 2 : ℝ) * Real.sqrt b)) =
        (124 / 0.03) * L ^ 2 * δ₀ * κ * (18 * (Real.sqrt (a + b) / Real.sqrt b)) +
        (124 / 0.03) * L ^ 2 * δ₀ * κ * (2 * κ ^ 4 / ((a + b) ^ (3 / 2 : ℝ) * Real.sqrt b)) by ring]
    have hsum_c : 16 * L ^ 3 * δ₀ * κ ^ 2 / b + 55000 * L ^ 3 * δ₀ * κ ^ 2 / b + 900000 * L ^ 3 * δ₀ * κ ^ 2 / b ≤
        10 ^ 6 * L ^ 3 * δ₀ * κ ^ 2 / b := by
      have hnn : 0 ≤ L ^ 3 * δ₀ * κ ^ 2 / b := by positivity
      linarith only [hnn, show 16 * L ^ 3 * δ₀ * κ ^ 2 / b + 55000 * L ^ 3 * δ₀ * κ ^ 2 / b + 900000 * L ^ 3 * δ₀ * κ ^ 2 / b =
        955016 * (L ^ 3 * δ₀ * κ ^ 2 / b) by ring,
        show 10 ^ 6 * L ^ 3 * δ₀ * κ ^ 2 / b = 1000000 * (L ^ 3 * δ₀ * κ ^ 2 / b) by ring]
    linarith only [hP_br1, hT1_br1, hT2_br1, hsum_c]
  · -- Branch 2: `4 * L * κ < b`
    rw [ite_eq_right hbr]
    push Not at hbr
    -- Same side of unit sphere for `y` and `z'`!
    have hsame_yz : A < 1 ↔ B < 1 := by
      have hdiff := abs_le.mp hAB_diff
      by_cases hlt : B < 1
      · have hb_eq : b = 1 - B := by rw [show b = |B - 1| from rfl, abs_of_neg (by linarith only [hlt])]; ring
        constructor
        · intro _; exact hlt
        · intro _; linarith only [hdiff.1, hdiff.2, hb_eq, hbr, hL, hκ0]
      · have hb_eq : b = B - 1 := by rw [show b = |B - 1| from rfl, abs_of_nonneg (by linarith only [hlt])]
        constructor
        · intro h'; linarith only [hdiff.1, hdiff.2, hb_eq, hbr, hL, hκ0, h']
        · intro h'; exact absurd h' hlt
    -- `P₀ = P'` (either both `< 1` or both `≥ 1`)
    have hP_eq : P₀ = P' := by
      dsimp only [P₀, P']
      by_cases hBlt : B < 1
      · have hAlt : A < 1 := hsame_yz.mpr hBlt
        rw [ite_eq_left ⟨hAlt, hBlt⟩, ite_eq_left ⟨hAlt, hBlt⟩]
      · have hAge : ¬A < 1 := mt hsame_yz.mp hBlt
        have hB'ge : ¬B' < 1 := mt hsame.mp hBlt
        rw [ite_eq_right (fun h => hBlt h.2), ite_eq_right (fun h => hBlt h.2),
          max_eq_left (by linarith only [hAge]), max_eq_left (by linarith only [hBlt]),
          max_eq_left (by linarith only [hB'ge])]
    -- Apply `norm_Phi0_sub_same_side` to `(y, z')`!
    have hm_br2 : m ≤ 30 * L ^ 2 * κ / Real.sqrt b := by
      have h1 := norm_Phi0_sub_same_side y z' hsame_yz hB_ne1
      have hyz : ‖y - z'‖ = κ := by rw [hz', show y - (y + k_w) = -k_w by abel, norm_neg, hkw]
      rw [hyz] at h1
      have h2 : 2 * κ + 2 * |A - B| ≤ 8 * L * κ := by nlinarith only [hL, hκ0, hAB_diff]
      have h3 : 8 * L * κ ≤ 24 * L ^ 2 * κ / Real.sqrt b := by
        rw [le_div_iff₀ hsqrt_b_pos]
        have := mul_le_mul_of_nonneg_left hsqrt_b_le (show 0 ≤ 8 * L * κ by positivity)
        linarith only [this, show 8 * L * κ * (3 * L) = 24 * L ^ 2 * κ by ring]
      have h4 : 2 * |A - B| / Real.sqrt b ≤ 6 * L ^ 2 * κ / Real.sqrt b := by
        refine div_le_div_of_nonneg_right ?_ hsqrt_b_pos.le
        have hL2 : 6 * L ≤ 6 * L ^ 2 := by nlinarith only [hL]
        nlinarith only [hAB_diff, hL2, hκ0]
      linarith only [h1, h2, h3, h4,
        show 24 * L ^ 2 * κ / Real.sqrt b + 6 * L ^ 2 * κ / Real.sqrt b = 30 * L ^ 2 * κ / Real.sqrt b by ring]
    have hδ_le1 : δ₀ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; nlinarith only [hL])
    have hm'_br2 : m' ≤ 70 * L ^ 2 * κ / Real.sqrt b := by
      have htri : m' ≤ m + Δ := by
        have := norm_sub_le (Cert3D.Phi0 y - Cert3D.Phi0 z') (Cert3D.Phi0 y' - Cert3D.Phi0 z')
        rwa [show (Cert3D.Phi0 y - Cert3D.Phi0 z') - (Cert3D.Phi0 y' - Cert3D.Phi0 z') =
          Cert3D.Phi0 y - Cert3D.Phi0 y' by abel] at this
      have hΔ2 : Δ ≤ 40 * L ^ 2 * κ / Real.sqrt b := by
        refine hΔ_le.trans (div_le_div_of_nonneg_right ?_ hsqrt_b_pos.le)
        nlinarith only [hδ_le1, show 0 ≤ L ^ 2 * κ by positivity]
      linarith only [htri, hm_br2, hΔ2,
        show 30 * L ^ 2 * κ / Real.sqrt b + 40 * L ^ 2 * κ / Real.sqrt b = 70 * L ^ 2 * κ / Real.sqrt b by ring]
    have hN₀_br2 : N₀ ≤ 900 * L ^ 4 * κ ^ 2 / b := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hm_br2 2
      rw [div_pow, Real.sq_sqrt hb_pos.le] at h1
      linarith only [h1, show (30 * L ^ 2 * κ) ^ 2 / b = 900 * L ^ 4 * κ ^ 2 / b by ring]
    have hN'_br2 : N' ≤ 4900 * L ^ 4 * κ ^ 2 / b := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hm'_br2 2
      rw [div_pow, Real.sq_sqrt hb_pos.le] at h1
      linarith only [h1, show (70 * L ^ 2 * κ) ^ 2 / b = 4900 * L ^ 4 * κ ^ 2 / b by ring]
    have hθκ_br2 : Cert3D.theta0 * κ ^ 2 ≤ 5 * L ^ 4 * κ ^ 2 / b := by
      rw [le_div_iff₀ hb_pos]
      have hθ1 : Cert3D.theta0 ≤ 1 := by norm_num [Cert3D.theta0]
      have hL24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith only [hL] : (1 : ℝ) ≤ L) (by norm_num : 2 ≤ 4)
      have hbL : b ≤ 5 * L ^ 4 := by linarith only [hb_le5L, hL24]
      have h1 : Cert3D.theta0 * κ ^ 2 * b ≤ (1 * κ ^ 2) * (5 * L ^ 4) :=
        mul_le_mul (by nlinarith only [hθ1, sq_nonneg κ]) hbL hb_pos.le (mul_nonneg zero_le_one (sq_nonneg κ))
      linarith only [h1, show (1 * κ ^ 2) * (5 * L ^ 4) = 5 * L ^ 4 * κ ^ 2 by ring]
    have hbS₀_br2 : |bS₀| ≤ 905 * L ^ 4 * κ ^ 2 / b := by
      dsimp only [bS₀]
      by_cases hBlt : B < 1
      · have hAlt : A < 1 := hsame_yz.mpr hBlt
        rw [ite_eq_left ⟨hAlt, hBlt⟩, abs_of_nonneg (by unfold Cert3D.theta0; positivity)]
        linarith only [hN₀_br2, hθκ_br2, show 900 * L ^ 4 * κ ^ 2 / b + 5 * L ^ 4 * κ ^ 2 / b = 905 * L ^ 4 * κ ^ 2 / b by ring]
      · have hAge : ¬A < 1 := mt hsame_yz.mp hBlt
        rw [ite_eq_right (fun h => hBlt h.2)]
        have ha_eq : a = A - 1 := abs_of_nonneg (by linarith only [hAge])
        have hb_eq : b = B - 1 := abs_of_nonneg (by linarith only [hBlt])
        have hEq : U₀ - E₀ = Cert3D.theta0 * κ ^ 2 - N₀ := by
          dsimp [U₀, E₀, pairU, Cert3D.wSq]; linarith only [ha_eq, hb_eq]
        rw [hEq]
        have htri := abs_sub (Cert3D.theta0 * κ ^ 2) N₀
        rw [abs_of_nonneg (show 0 ≤ Cert3D.theta0 * κ ^ 2 by unfold Cert3D.theta0; positivity),
          abs_of_nonneg (show 0 ≤ N₀ by positivity)] at htri
        linarith only [htri, hN₀_br2, hθκ_br2, show 5 * L ^ 4 * κ ^ 2 / b + 900 * L ^ 4 * κ ^ 2 / b = 905 * L ^ 4 * κ ^ 2 / b by ring]
    have hbS'_br2 : |bS'| ≤ 4905 * L ^ 4 * κ ^ 2 / b := by
      dsimp only [bS']
      by_cases hBlt : B < 1
      · have hAlt : A < 1 := hsame_yz.mpr hBlt
        rw [ite_eq_left ⟨hAlt, hBlt⟩, abs_of_nonneg (by unfold Cert3D.theta0; positivity)]
        linarith only [hN'_br2, hθκ_br2, show 4900 * L ^ 4 * κ ^ 2 / b + 5 * L ^ 4 * κ ^ 2 / b = 4905 * L ^ 4 * κ ^ 2 / b by ring]
      · have hAge : ¬A < 1 := mt hsame_yz.mp hBlt
        have hB'ge : ¬B' < 1 := mt hsame.mp hBlt
        rw [ite_eq_right (fun h => hBlt h.2)]
        have ha_eq : a = A - 1 := abs_of_nonneg (by linarith only [hAge])
        have hb'_eq : b' = B' - 1 := abs_of_nonneg (by linarith only [hB'ge])
        have hEq : U' - E' = Cert3D.theta0 * κ ^ 2 - N' := by
          dsimp [U', E', pairU, Cert3D.wSq]; linarith only [ha_eq, hb'_eq]
        rw [hEq]
        have htri := abs_sub (Cert3D.theta0 * κ ^ 2) N'
        rw [abs_of_nonneg (show 0 ≤ Cert3D.theta0 * κ ^ 2 by unfold Cert3D.theta0; positivity),
          abs_of_nonneg (show 0 ≤ N' by positivity)] at htri
        linarith only [htri, hN'_br2, hθκ_br2, show 5 * L ^ 4 * κ ^ 2 / b + 4900 * L ^ 4 * κ ^ 2 / b = 4905 * L ^ 4 * κ ^ 2 / b by ring]
    have hN_br2 : |N' - N₀| ≤ 4000 * L ^ 4 * δ₀ * κ ^ 2 / b := by
      have hsum : m' + m ≤ 100 * L ^ 2 * κ / Real.sqrt b := by
        linarith only [hm'_br2, hm_br2, show 70 * L ^ 2 * κ / Real.sqrt b + 30 * L ^ 2 * κ / Real.sqrt b = 100 * L ^ 2 * κ / Real.sqrt b by ring]
      calc |N' - N₀| ≤ Δ * (m' + m) := hN_diff
        _ ≤ (40 * L ^ 2 * δ₀ * κ / Real.sqrt b) * (100 * L ^ 2 * κ / Real.sqrt b) :=
            mul_le_mul hΔ_le hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = 4000 * L ^ 4 * δ₀ * κ ^ 2 / (Real.sqrt b * Real.sqrt b) := by ring
        _ = 4000 * L ^ 4 * δ₀ * κ ^ 2 / b := by rw [Real.mul_self_sqrt hb_pos.le]
    have hbS_diff_br2 : |bS' - bS₀| ≤ 4000 * L ^ 4 * δ₀ * κ ^ 2 / b := by
      dsimp only [bS', bS₀]
      by_cases hBlt : B < 1
      · have hAlt : A < 1 := hsame_yz.mpr hBlt
        rw [ite_eq_left ⟨hAlt, hBlt⟩, ite_eq_left ⟨hAlt, hBlt⟩,
          show N' + Cert3D.theta0 * κ ^ 2 - (N₀ + Cert3D.theta0 * κ ^ 2) = N' - N₀ by ring]
        exact hN_br2
      · have hAge : ¬A < 1 := mt hsame_yz.mp hBlt
        have hB'ge : ¬B' < 1 := mt hsame.mp hBlt
        rw [ite_eq_right (fun h => hBlt h.2), ite_eq_right (fun h => hBlt h.2)]
        have ha_eq : a = A - 1 := abs_of_nonneg (by linarith only [hAge])
        have hb_eq : b = B - 1 := abs_of_nonneg (by linarith only [hBlt])
        have hb'_eq : b' = B' - 1 := abs_of_nonneg (by linarith only [hB'ge])
        have hEq : (U' - E') - (U₀ - E₀) = -(N' - N₀) := by
          dsimp [U', U₀, E', E₀, pairU, Cert3D.wSq]; linarith only [ha_eq, hb_eq, hb'_eq]
        rw [hEq, abs_neg]; exact hN_br2
    have hκ_div_b : κ / b ≤ 1 / (4 * L) := by
      rw [div_le_div_iff₀ hb_pos (by positivity)]; linarith only [hbr]
    have hU_diff_br2 : |U₀ - U'| ≤ 1004 * L ^ 3 * δ₀ * κ := by
      have hEq : U₀ - U' = -(b' - b) + (N' - N₀) := by dsimp [U₀, U', pairU, Cert3D.wSq]; ring
      rw [hEq]
      have htri := abs_add_le (-(b' - b)) (N' - N₀)
      rw [abs_neg] at htri
      have hN2 : 4000 * L ^ 4 * δ₀ * κ ^ 2 / b ≤ 1000 * L ^ 3 * δ₀ * κ := by
        have e : 4000 * L ^ 4 * δ₀ * κ ^ 2 / b = 4000 * L ^ 4 * δ₀ * κ * (κ / b) := by ring
        rw [e]
        calc 4000 * L ^ 4 * δ₀ * κ * (κ / b)
            ≤ 4000 * L ^ 4 * δ₀ * κ * (1 / (4 * L)) := mul_le_mul_of_nonneg_left hκ_div_b (by positivity)
          _ = 1000 * L ^ 3 * δ₀ * κ := by field_simp [show L ≠ 0 by linarith only [hL]]; ring
      have hL13 : L ≤ L ^ 3 := by
        have : L ^ 1 ≤ L ^ 3 := pow_le_pow_right₀ (by linarith only [hL] : (1 : ℝ) ≤ L) (by norm_num : 1 ≤ 3)
        simpa using this
      have h4 : 4 * L * δ₀ * κ ≤ 4 * L ^ 3 * δ₀ * κ := by
        have := mul_le_mul_of_nonneg_right hL13 (show 0 ≤ 4 * (δ₀ * κ) by positivity)
        linarith only [this, show 4 * L * δ₀ * κ = L * (4 * (δ₀ * κ)) by ring,
          show 4 * L ^ 3 * δ₀ * κ = L ^ 3 * (4 * (δ₀ * κ)) by ring]
      linarith only [htri, hb_diff, hN_br2, hN2, h4]
    have hU₀_b : 0.131 * b ≤ U₀ := by linarith only [hU₀_ge, abs_nonneg (A - 1)]
    have hU'_b : 0.065 * b ≤ U' := by linarith only [hU'_ge, abs_nonneg (A - 1)]
    -- Term 1 in Branch 2
    have hT1_br2 : (bS' - bS₀) * (bS' + bS₀) / (4 * U') ≤ 10 ^ 8 * L ^ 10 * δ₀ * κ ^ 4 / b ^ 3 := by
      have hnum : |(bS' - bS₀) * (bS' + bS₀)| ≤
          (4000 * L ^ 4 * δ₀ * κ ^ 2 / b) * (5810 * L ^ 4 * κ ^ 2 / b) := by
        rw [abs_mul]
        refine mul_le_mul hbS_diff_br2 ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
        linarith only [hbS'_br2, hbS₀_br2, show 4905 * L ^ 4 * κ ^ 2 / b + 905 * L ^ 4 * κ ^ 2 / b = 5810 * L ^ 4 * κ ^ 2 / b by ring]
      have hdiv : (bS' - bS₀) * (bS' + bS₀) / (4 * U') ≤
          ((4000 * L ^ 4 * δ₀ * κ ^ 2 / b) * (5810 * L ^ 4 * κ ^ 2 / b)) / (0.26 * b) := by
        have hpos4 : 0 < 4 * U' := mul_pos (by norm_num) hU'_pos
        have hposb : 0 < 0.26 * b := mul_pos (by norm_num) hb_pos
        have hnn_num : 0 ≤ (4000 * L ^ 4 * δ₀ * κ ^ 2 / b) * (5810 * L ^ 4 * κ ^ 2 / b) := by positivity
        calc (bS' - bS₀) * (bS' + bS₀) / (4 * U')
            ≤ |(bS' - bS₀) * (bS' + bS₀) / (4 * U')| := le_abs_self _
          _ = |(bS' - bS₀) * (bS' + bS₀)| / (4 * U') := by rw [abs_div, abs_of_pos hpos4]
          _ ≤ ((4000 * L ^ 4 * δ₀ * κ ^ 2 / b) * (5810 * L ^ 4 * κ ^ 2 / b)) / (4 * U') :=
              div_le_div_of_nonneg_right hnum hpos4.le
          _ ≤ ((4000 * L ^ 4 * δ₀ * κ ^ 2 / b) * (5810 * L ^ 4 * κ ^ 2 / b)) / (0.26 * b) :=
              div_le_div_of_nonneg_left hnn_num hposb (by linarith only [hU'_b])
      have e : ((4000 * L ^ 4 * δ₀ * κ ^ 2 / b) * (5810 * L ^ 4 * κ ^ 2 / b)) / (0.26 * b) =
          (4000 * 5810 / 0.26) * (L ^ 8 * δ₀ * κ ^ 4 / b ^ 3) := by ring
      rw [e] at hdiv
      have hL8 : L ^ 8 ≤ L ^ 10 := pow_le_pow_right₀ (by linarith only [hL] : (1 : ℝ) ≤ L) (by norm_num : 8 ≤ 10)
      have hstep : (4000 * 5810 / 0.26) * (L ^ 8 * δ₀ * κ ^ 4 / b ^ 3) ≤ 10 ^ 8 * (L ^ 10 * δ₀ * κ ^ 4 / b ^ 3) := by
        refine mul_le_mul (by norm_num) ?_ (by positivity) (by norm_num)
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL8 hδ0.le) (pow_nonneg hκ0.le 4)) (by positivity)
      linarith only [hdiv, hstep, show 10 ^ 8 * L ^ 10 * δ₀ * κ ^ 4 / b ^ 3 = 10 ^ 8 * (L ^ 10 * δ₀ * κ ^ 4 / b ^ 3) by ring]
    -- Term 2 in Branch 2
    have hT2_br2 : bS₀ ^ 2 * (U₀ - U') / (4 * U' * U₀) ≤ 10 ^ 10 * L ^ 10 * δ₀ * κ ^ 4 / b ^ 3 := by
      have hbS₀_sq : bS₀ ^ 2 ≤ 820000 * L ^ 8 * κ ^ 4 / b ^ 2 := by
        have h1 : bS₀ ^ 2 ≤ (905 * L ^ 4 * κ ^ 2 / b) ^ 2 := by
          rw [← sq_abs bS₀]; exact pow_le_pow_left₀ (abs_nonneg _) hbS₀_br2 2
        have e : (905 * L ^ 4 * κ ^ 2 / b) ^ 2 = 819025 * (L ^ 8 * κ ^ 4 / b ^ 2) := by ring
        rw [e] at h1
        have h2 : 819025 * (L ^ 8 * κ ^ 4 / b ^ 2) ≤ 820000 * (L ^ 8 * κ ^ 4 / b ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        linarith only [h1, h2, show 820000 * L ^ 8 * κ ^ 4 / b ^ 2 = 820000 * (L ^ 8 * κ ^ 4 / b ^ 2) by ring]
      have hnum : |bS₀ ^ 2 * (U₀ - U')| ≤ (820000 * L ^ 8 * κ ^ 4 / b ^ 2) * (1004 * L ^ 3 * δ₀ * κ) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul hbS₀_sq hU_diff_br2 (abs_nonneg _) (by positivity)
      have hden : 0.03 * b ^ 2 ≤ 4 * U' * U₀ := by
        have hmul := mul_le_mul hU'_b hU₀_b (by positivity) (by positivity)
        nlinarith only [hmul, sq_nonneg b]
      have hdiv : bS₀ ^ 2 * (U₀ - U') / (4 * U' * U₀) ≤
          ((820000 * L ^ 8 * κ ^ 4 / b ^ 2) * (1004 * L ^ 3 * δ₀ * κ)) / (0.03 * b ^ 2) := by
        have hpos4 : 0 < 4 * U' * U₀ := mul_pos (mul_pos (by norm_num) hU'_pos) hU₀_pos
        have hposb2 : 0 < 0.03 * b ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hb_pos)
        have hnn_num : 0 ≤ (820000 * L ^ 8 * κ ^ 4 / b ^ 2) * (1004 * L ^ 3 * δ₀ * κ) := by positivity
        calc bS₀ ^ 2 * (U₀ - U') / (4 * U' * U₀)
            ≤ |bS₀ ^ 2 * (U₀ - U') / (4 * U' * U₀)| := le_abs_self _
          _ = |bS₀ ^ 2 * (U₀ - U')| / (4 * U' * U₀) := by rw [abs_div, abs_of_pos hpos4]
          _ ≤ ((820000 * L ^ 8 * κ ^ 4 / b ^ 2) * (1004 * L ^ 3 * δ₀ * κ)) / (4 * U' * U₀) :=
              div_le_div_of_nonneg_right hnum hpos4.le
          _ ≤ ((820000 * L ^ 8 * κ ^ 4 / b ^ 2) * (1004 * L ^ 3 * δ₀ * κ)) / (0.03 * b ^ 2) :=
              div_le_div_of_nonneg_left hnn_num hposb2 hden
      have e : ((820000 * L ^ 8 * κ ^ 4 / b ^ 2) * (1004 * L ^ 3 * δ₀ * κ)) / (0.03 * b ^ 2) =
          (820000 * 1004 / 0.03) * (L ^ 11 * δ₀ * κ ^ 4 / b ^ 3) * (κ / b) := by ring
      rw [e] at hdiv
      have hstep1 := mul_le_mul_of_nonneg_left hκ_div_b
        (show 0 ≤ (820000 * 1004 / 0.03) * (L ^ 11 * δ₀ * κ ^ 4 / b ^ 3) by positivity)
      have e2 : (820000 * 1004 / 0.03) * (L ^ 11 * δ₀ * κ ^ 4 / b ^ 3) * (1 / (4 * L)) =
          (820000 * 1004 / (0.03 * 4)) * (L ^ 10 * δ₀ * κ ^ 4 / b ^ 3) := by
        field_simp [show L ≠ 0 by linarith only [hL]]
      rw [e2] at hstep1
      have hstep2 : (820000 * 1004 / (0.03 * 4)) * (L ^ 10 * δ₀ * κ ^ 4 / b ^ 3) ≤
          10 ^ 10 * (L ^ 10 * δ₀ * κ ^ 4 / b ^ 3) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      exact hdiv.trans (hstep1.trans (hstep2.trans (le_of_eq (by ring))))
    rw [hP_eq, sub_self, zero_add]
    have hnn : 0 ≤ L ^ 10 * δ₀ * κ ^ 4 / b ^ 3 := by positivity
    linarith only [hT1_br2, hT2_br2, hnn,
      show 10 ^ 8 * L ^ 10 * δ₀ * κ ^ 4 / b ^ 3 + 10 ^ 10 * L ^ 10 * δ₀ * κ ^ 4 / b ^ 3 =
        (10 ^ 8 + 10 ^ 10) * (L ^ 10 * δ₀ * κ ^ 4 / b ^ 3) by ring,
      show 2 * 10 ^ 10 * L ^ 10 * δ₀ * κ ^ 4 / b ^ 3 = (2 * 10 ^ 10) * (L ^ 10 * δ₀ * κ ^ 4 / b ^ 3) by ring]

/-- 2D `dSet κ` integral bound for ALL of `E_thin2 ∪ E_good` simultaneously! -/
private lemma lintegral_dSet_inner_bound {L κ δ₀ : ℝ} (hL : 10 ≤ L) (hκ0 : 0 < κ) (hκL : κ ≤ L)
    (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / (100 * L ^ 2)) :
    let t₀ := 8 * L * δ₀ * κ
    let g2D : ℝ × ℝ → ℝ := fun z =>
      if z.1 ≤ L ^ 2 then
        if |z.2 - 1| ≤ t₀ then
          105 * L * κ + 8 * κ ^ 4 / (|z.1 - 1| + t₀)
        else if |z.2 - 1| ≤ 4 * L * κ then
          10 ^ 6 * L ^ 3 * δ₀ * κ ^ 2 / |z.2 - 1| +
            10 ^ 4 * L ^ 2 * δ₀ * κ ^ 5 / ((|z.1 - 1| + |z.2 - 1|) ^ (3 / 2 : ℝ) * Real.sqrt |z.2 - 1|)
        else
          2 * 10 ^ 10 * L ^ 10 * δ₀ * κ ^ 4 / |z.2 - 1| ^ 3
      else 0
    (∫⁻ z in Cert3D.dSet κ, ENNReal.ofReal (g2D z)) ≤
      ENNReal.ofReal (10 ^ 11 * L ^ 9 * Real.sqrt δ₀ * κ ^ 3) := by
  intro t₀ g2D
  have ht₀_pos : 0 < t₀ := by positivity
  have hδ_le1 : δ₀ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; nlinarith only [hL])
  have hδ_le_sqrt : δ₀ ≤ Real.sqrt δ₀ := by
    have h1 := Real.sqrt_le_sqrt (show δ₀ ^ 2 ≤ δ₀ by nlinarith only [hδ0, hδ_le1])
    rwa [Real.sqrt_sq hδ0.le] at h1
  -- On `dSet κ` with `A ≤ L^2`, we have `|A - B| ≤ 3 * L * κ`!
  have hdSet_diff : ∀ z ∈ Cert3D.dSet κ, z.1 ≤ L ^ 2 → |z.1 - z.2| ≤ 3 * L * κ := by
    rintro ⟨A, B⟩ ⟨hA0, hAB⟩ hAL
    have hsqrtA : Real.sqrt A ≤ L := by
      have h1 := Real.sqrt_le_sqrt hAL; rwa [Real.sqrt_sq (by linarith only [hL])] at h1
    have h1 : |B - A - κ ^ 2| ≤ 2 * κ * L := by
      have hsq : (B - A - κ ^ 2) ^ 2 ≤ (2 * κ * L) ^ 2 := by
        have h2 : 4 * κ ^ 2 * A ≤ 4 * κ ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left hAL (by positivity)
        linarith only [hAB, h2, show (2 * κ * L) ^ 2 = 4 * κ ^ 2 * L ^ 2 by ring]
      exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)
    have h2 := abs_le.mp h1
    have hκ2 : κ ^ 2 ≤ L * κ := by nlinarith only [hκ0, hκL]
    rw [abs_le]; constructor <;> linarith only [h2.1, h2.2, hκ2, sq_nonneg κ]
  -- Helper: for any `B`, `{A | |A - B| ≤ 3 * L * κ} = Icc (B - 3 * L * κ) (B + 3 * L * κ)`
  have hA_slice_eq : ∀ B : ℝ, {A : ℝ | |A - B| ≤ 3 * L * κ} = Set.Icc (B - 3 * L * κ) (B + 3 * L * κ) := fun B => by
    ext A; simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hA_slice_meas : ∀ B : ℝ, MeasurableSet {A : ℝ | |A - B| ≤ 3 * L * κ} := fun B => by
    rw [hA_slice_eq B]; exact measurableSet_Icc
  have hA_slice_vol : ∀ B : ℝ, (volume : Measure ℝ) {A : ℝ | |A - B| ≤ 3 * L * κ} = ENNReal.ofReal (6 * L * κ) := fun B => by
    rw [hA_slice_eq B, Real.volume_Icc]; congr 1; ring
  -- Bound `g2D` pointwise on `dSet κ` by sum of 5 nonnegative measurable functions
  let f1 : ℝ × ℝ → ℝ≥0∞ := fun z =>
    if |z.2 - 1| ≤ t₀ ∧ |z.1 - z.2| ≤ 3 * L * κ then ENNReal.ofReal (105 * L * κ) else 0
  let f2 : ℝ × ℝ → ℝ≥0∞ := fun z =>
    if |z.2 - 1| ≤ t₀ ∧ |z.1 - 1| ≤ 4 * L * κ then ENNReal.ofReal (8 * κ ^ 4 / (|z.1 - 1| + t₀)) else 0
  let f3 : ℝ × ℝ → ℝ≥0∞ := fun z =>
    if t₀ < |z.2 - 1| ∧ |z.2 - 1| ≤ 4 * L * κ ∧ |z.1 - z.2| ≤ 3 * L * κ then
      ENNReal.ofReal (10 ^ 6 * L ^ 3 * δ₀ * κ ^ 2 / |z.2 - 1|) else 0
  let f4 : ℝ × ℝ → ℝ≥0∞ := fun z =>
    if t₀ < |z.2 - 1| ∧ |z.2 - 1| ≤ 4 * L * κ then
      ENNReal.ofReal (10 ^ 4 * L ^ 2 * δ₀ * κ ^ 5 / ((|z.1 - 1| + |z.2 - 1|) ^ (3 / 2 : ℝ) * Real.sqrt |z.2 - 1|)) else 0
  let f5 : ℝ × ℝ → ℝ≥0∞ := fun z =>
    if 4 * L * κ < |z.2 - 1| ∧ |z.1 - z.2| ≤ 3 * L * κ then
      ENNReal.ofReal (2 * 10 ^ 10 * L ^ 10 * δ₀ * κ ^ 4 / |z.2 - 1| ^ 3) else 0
  have hpt : ∀ z ∈ Cert3D.dSet κ, ENNReal.ofReal (g2D z) ≤ f1 z + f2 z + f3 z + f4 z + f5 z := by
    intro z hz
    dsimp only [g2D]
    by_cases hAL : z.1 ≤ L ^ 2
    · rw [ite_eq_left hAL]
      have hAB := hdSet_diff z hz hAL
      by_cases ht : |z.2 - 1| ≤ t₀
      · rw [ite_eq_left ht, ENNReal.ofReal_add (by positivity) (by positivity)]
        have hA4 : |z.1 - 1| ≤ 4 * L * κ := by
          have htri := abs_add_le (z.1 - z.2) (z.2 - 1)
          rw [show (z.1 - z.2) + (z.2 - 1) = z.1 - 1 by ring] at htri
          have : t₀ ≤ L * κ := by
            have h8δ : 8 * δ₀ ≤ 1 := by
              have h1 := hδ1; rw [le_div_iff₀ (by positivity)] at h1
              have hL2 : (8 : ℝ) ≤ 100 * L ^ 2 := by nlinarith only [hL]
              nlinarith only [h1, hL2, hδ0]
            dsimp [t₀]; nlinarith only [h8δ, mul_pos (show (0 : ℝ) < L by linarith only [hL]) hκ0]
          linarith
        have h1 : ENNReal.ofReal (105 * L * κ) = f1 z := (ite_eq_left ⟨ht, hAB⟩).symm
        have h2 : ENNReal.ofReal (8 * κ ^ 4 / (|z.1 - 1| + t₀)) = f2 z := (ite_eq_left ⟨ht, hA4⟩).symm
        rw [h1, h2]
        exact le_trans le_self_add (le_trans le_self_add le_self_add)
      · rw [ite_eq_right ht]
        have htlt : t₀ < |z.2 - 1| := lt_of_not_ge ht
        by_cases h4 : |z.2 - 1| ≤ 4 * L * κ
        · rw [ite_eq_left h4, ENNReal.ofReal_add (by positivity) (by positivity)]
          have h3 : ENNReal.ofReal (10 ^ 6 * L ^ 3 * δ₀ * κ ^ 2 / |z.2 - 1|) = f3 z :=
            (ite_eq_left ⟨htlt, h4, hAB⟩).symm
          have h4' : ENNReal.ofReal (10 ^ 4 * L ^ 2 * δ₀ * κ ^ 5 / ((|z.1 - 1| + |z.2 - 1|) ^ (3 / 2 : ℝ) * Real.sqrt |z.2 - 1|)) = f4 z :=
            (ite_eq_left ⟨htlt, h4⟩).symm
          rw [h3, h4']
          refine le_trans ?_ le_self_add
          exact add_le_add (le_add_of_nonneg_left bot_le) le_rfl
        · rw [ite_eq_right h4]
          have h4lt : 4 * L * κ < |z.2 - 1| := lt_of_not_ge h4
          have h5 : ENNReal.ofReal (2 * 10 ^ 10 * L ^ 10 * δ₀ * κ ^ 4 / |z.2 - 1| ^ 3) = f5 z :=
            (ite_eq_left ⟨h4lt, hAB⟩).symm
          rw [h5]; exact le_add_self
    · rw [ite_eq_right hAL, ENNReal.ofReal_zero]; exact bot_le
  -- Measurability of `f1..f5`
  have hm_B1 : Measurable fun z : ℝ × ℝ => |z.2 - 1| := (continuous_snd.sub continuous_const).abs.measurable
  have hm_A1 : Measurable fun z : ℝ × ℝ => |z.1 - 1| := (continuous_fst.sub continuous_const).abs.measurable
  have hm_AB : Measurable fun z : ℝ × ℝ => |z.1 - z.2| := (continuous_fst.sub continuous_snd).abs.measurable
  have hm1 : Measurable f1 := Measurable.ite
    ((measurableSet_le hm_B1 measurable_const).inter (measurableSet_le hm_AB measurable_const))
    measurable_const measurable_const
  have hm2 : Measurable f2 := Measurable.ite
    ((measurableSet_le hm_B1 measurable_const).inter (measurableSet_le hm_A1 measurable_const))
    (ENNReal.measurable_ofReal.comp (measurable_const.div (hm_A1.add measurable_const))) measurable_const
  have hm3 : Measurable f3 := Measurable.ite
    ((measurableSet_lt measurable_const hm_B1).inter ((measurableSet_le hm_B1 measurable_const).inter
      (measurableSet_le hm_AB measurable_const)))
    (ENNReal.measurable_ofReal.comp (measurable_const.div hm_B1)) measurable_const
  have hm4 : Measurable f4 := Measurable.ite
    ((measurableSet_lt measurable_const hm_B1).inter (measurableSet_le hm_B1 measurable_const))
    (ENNReal.measurable_ofReal.comp (measurable_const.div (((hm_A1.add hm_B1).pow_const (3 / 2 : ℝ)).mul (Real.continuous_sqrt.measurable.comp hm_B1))))
    measurable_const
  have hm5 : Measurable f5 := Measurable.ite
    ((measurableSet_lt measurable_const hm_B1).inter (measurableSet_le hm_AB measurable_const))
    (ENNReal.measurable_ofReal.comp (measurable_const.div (hm_B1.pow_const 3))) measurable_const
  -- Helper: `δ₀ * log(1 + 4 L κ / t₀) ≤ 2 * √δ₀`
  have hlog_bd : δ₀ * Real.log (1 + 4 * L * κ / t₀) ≤ 2 * Real.sqrt δ₀ := by
    have h1 : 1 + 4 * L * κ / t₀ ≤ 1 / δ₀ := by
      have heq : 4 * L * κ / t₀ = 1 / (2 * δ₀) := by dsimp [t₀]; field_simp; ring
      rw [heq]
      have h2 : 1 ≤ 1 / (2 * δ₀) := by
        rw [one_le_div (by positivity)]
        have h1 := hδ1; rw [le_div_iff₀ (by positivity)] at h1
        have hL2 : (2 : ℝ) ≤ 100 * L ^ 2 := by nlinarith only [hL]
        nlinarith only [h1, hL2, hδ0]
      linarith [show 1 / (2 * δ₀) + 1 / (2 * δ₀) = 1 / δ₀ by ring]
    have h2 : Real.log (1 + 4 * L * κ / t₀) ≤ Real.log (1 / δ₀) :=
      Real.log_le_log (by positivity) h1
    have h3 : Real.log (1 / δ₀) ≤ 2 * Real.sqrt (1 / δ₀) := log_le_two_sqrt (by positivity)
    have h4 : δ₀ * (2 * Real.sqrt (1 / δ₀)) = 2 * Real.sqrt δ₀ := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      have hsne : Real.sqrt δ₀ ≠ 0 := (Real.sqrt_pos.mpr hδ0).ne'
      have hsq : Real.sqrt δ₀ * Real.sqrt δ₀ = δ₀ := Real.mul_self_sqrt hδ0.le
      field_simp [hsne]; linarith
    calc δ₀ * Real.log (1 + 4 * L * κ / t₀)
        ≤ δ₀ * (2 * Real.sqrt (1 / δ₀)) := mul_le_mul_of_nonneg_left (h2.trans h3) hδ0.le
      _ = 2 * Real.sqrt δ₀ := h4
  -- Bound each integral `∫⁻ f_i` over `ℝ × ℝ` via Tonelli (`lintegral_prod_symm`)!
  have hI1 : ∫⁻ z : ℝ × ℝ, f1 z ≤ ENNReal.ofReal (10080 * L ^ 3 * δ₀ * κ ^ 3) := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm1.aemeasurable]
    have hinner : ∀ B : ℝ, ∫⁻ A : ℝ, f1 (A, B) ≤
        if |B - 1| ≤ t₀ then ENNReal.ofReal (105 * L * κ) * ENNReal.ofReal (6 * L * κ) else 0 := fun B => by
      by_cases hB : |B - 1| ≤ t₀
      · rw [ite_eq_left hB]
        have heq : (fun A : ℝ => f1 (A, B)) = {A : ℝ | |A - B| ≤ 3 * L * κ}.indicator (fun _ => ENNReal.ofReal (105 * L * κ)) := by
          funext A; dsimp [f1]; by_cases hA : |A - B| ≤ 3 * L * κ
          · rw [ite_eq_left ⟨hB, hA⟩, Set.indicator_of_mem (show A ∈ {A : ℝ | |A - B| ≤ 3 * L * κ} from hA)]
          · rw [ite_eq_right (fun h => hA h.2), Set.indicator_of_notMem (show A ∉ {A : ℝ | |A - B| ≤ 3 * L * κ} from hA)]
        rw [heq, lintegral_indicator (hA_slice_meas B), setLIntegral_const, hA_slice_vol B]
      · rw [ite_eq_right hB]
        have h0 : ∀ A : ℝ, f1 (A, B) = 0 := fun A => ite_eq_right (fun h => hB h.1)
        simp_rw [h0, lintegral_zero]; exact le_rfl
    refine (lintegral_mono hinner).trans ?_
    have hB_eq : (fun B : ℝ => if |B - 1| ≤ t₀ then ENNReal.ofReal (105 * L * κ) * ENNReal.ofReal (6 * L * κ) else 0) =
        (Set.Icc (1 - t₀) (1 + t₀)).indicator (fun _ => ENNReal.ofReal (105 * L * κ) * ENNReal.ofReal (6 * L * κ)) := by
      funext B; by_cases hB : |B - 1| ≤ t₀
      · have hm : B ∈ Set.Icc (1 - t₀) (1 + t₀) := by rw [Set.mem_Icc]; have := abs_le.mp hB; constructor <;> linarith
        rw [ite_eq_left hB, Set.indicator_of_mem hm]
      · have hnm : B ∉ Set.Icc (1 - t₀) (1 + t₀) := fun hm => hB (abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩)
        rw [ite_eq_right hB, Set.indicator_of_notMem hnm]
    rw [hB_eq, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    dsimp [t₀]; ring
  have hI2 : ∫⁻ z : ℝ × ℝ, f2 z ≤ ENNReal.ofReal (512 * L ^ 3 * Real.sqrt δ₀ * κ ^ 3) := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm2.aemeasurable]
    have hinner : ∀ B : ℝ, ∫⁻ A : ℝ, f2 (A, B) ≤
        if |B - 1| ≤ t₀ then ENNReal.ofReal (8 * κ ^ 4) * ENNReal.ofReal (2 * Real.log (1 + 4 * L * κ / t₀)) else 0 := fun B => by
      by_cases hB : |B - 1| ≤ t₀
      · rw [ite_eq_left hB]
        have heq : (fun A : ℝ => f2 (A, B)) = fun A => ENNReal.ofReal (8 * κ ^ 4) *
            (if |A - 1| ≤ 4 * L * κ then ENNReal.ofReal (1 / (|A - 1| + t₀)) else 0) := by
          funext A; dsimp [f2]; by_cases hA : |A - 1| ≤ 4 * L * κ
          · rw [ite_eq_left ⟨hB, hA⟩, ite_eq_left hA, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
          · rw [ite_eq_right (fun h => hA h.2), ite_eq_right hA, mul_zero]
        rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_of_nonneg_left (lintegral_abs_sub_one_add_inv ht₀_pos (by positivity)) bot_le
      · rw [ite_eq_right hB]
        have h0 : ∀ A : ℝ, f2 (A, B) = 0 := fun A => ite_eq_right (fun h => hB h.1)
        simp_rw [h0, lintegral_zero]; exact le_rfl
    refine (lintegral_mono hinner).trans ?_
    have hB_eq : (fun B : ℝ => if |B - 1| ≤ t₀ then ENNReal.ofReal (8 * κ ^ 4) * ENNReal.ofReal (2 * Real.log (1 + 4 * L * κ / t₀)) else 0) =
        (Set.Icc (1 - t₀) (1 + t₀)).indicator (fun _ => ENNReal.ofReal (8 * κ ^ 4) * ENNReal.ofReal (2 * Real.log (1 + 4 * L * κ / t₀))) := by
      funext B; by_cases hB : |B - 1| ≤ t₀
      · have hm : B ∈ Set.Icc (1 - t₀) (1 + t₀) := by rw [Set.mem_Icc]; have := abs_le.mp hB; constructor <;> linarith
        rw [ite_eq_left hB, Set.indicator_of_mem hm]
      · have hnm : B ∉ Set.Icc (1 - t₀) (1 + t₀) := fun hm => hB (abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩)
        rw [ite_eq_right hB, Set.indicator_of_notMem hnm]
    rw [hB_eq, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [show 0 ≤ 4 * L * κ / t₀ by positivity]))))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hκ2 : κ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hκ0.le hκL 2
    have hprod : 8 * κ ^ 4 * (2 * Real.log (1 + 4 * L * κ / t₀)) * (1 + t₀ - (1 - t₀)) =
        256 * L * κ ^ 2 * (δ₀ * Real.log (1 + 4 * L * κ / t₀)) * κ ^ 3 := by dsimp [t₀]; ring
    rw [hprod]
    calc 256 * L * κ ^ 2 * (δ₀ * Real.log (1 + 4 * L * κ / t₀)) * κ ^ 3
        ≤ 256 * L * L ^ 2 * (2 * Real.sqrt δ₀) * κ ^ 3 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hκ2 (by positivity)) hlog_bd
            (mul_nonneg hδ0.le (Real.log_nonneg (by linarith [show 0 ≤ 4 * L * κ / t₀ by positivity]))) (by positivity)
      _ = 512 * L ^ 3 * Real.sqrt δ₀ * κ ^ 3 := by ring
  have hI3 : ∫⁻ z : ℝ × ℝ, f3 z ≤ ENNReal.ofReal (48 * 10 ^ 6 * L ^ 4 * Real.sqrt δ₀ * κ ^ 3) := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm3.aemeasurable]
    have hinner : ∀ B : ℝ, ∫⁻ A : ℝ, f3 (A, B) ≤
        ENNReal.ofReal (10 ^ 6 * L ^ 3 * δ₀ * κ ^ 2 * (6 * L * κ)) *
          (if |B - 1| ≤ 4 * L * κ then ENNReal.ofReal (1 / (|B - 1| + t₀)) else 0) * ENNReal.ofReal 2 := fun B => by
      by_cases hB : t₀ < |B - 1| ∧ |B - 1| ≤ 4 * L * κ
      · have heq : (fun A : ℝ => f3 (A, B)) = {A : ℝ | |A - B| ≤ 3 * L * κ}.indicator
            (fun _ => ENNReal.ofReal (10 ^ 6 * L ^ 3 * δ₀ * κ ^ 2 / |B - 1|)) := by
          funext A; dsimp [f3]; by_cases hA : |A - B| ≤ 3 * L * κ
          · rw [ite_eq_left ⟨hB.1, hB.2, hA⟩, Set.indicator_of_mem (show A ∈ {A : ℝ | |A - B| ≤ 3 * L * κ} from hA)]
          · rw [ite_eq_right (fun h => hA h.2.2), Set.indicator_of_notMem (show A ∉ {A : ℝ | |A - B| ≤ 3 * L * κ} from hA)]
        rw [heq, lintegral_indicator (hA_slice_meas B),
          setLIntegral_const, hA_slice_vol B, ite_eq_left hB.2,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 1 / |B - 1| ≤ 2 / (|B - 1| + t₀) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith [hB.1]
        have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 10 ^ 6 * L ^ 3 * δ₀ * κ ^ 2 * (6 * L * κ) by positivity)
        linarith [show 10 ^ 6 * L ^ 3 * δ₀ * κ ^ 2 / |B - 1| * (6 * L * κ) =
          10 ^ 6 * L ^ 3 * δ₀ * κ ^ 2 * (6 * L * κ) * (1 / |B - 1|) by ring,
          show 10 ^ 6 * L ^ 3 * δ₀ * κ ^ 2 * (6 * L * κ) * (1 / (|B - 1| + t₀)) * 2 =
          10 ^ 6 * L ^ 3 * δ₀ * κ ^ 2 * (6 * L * κ) * (2 / (|B - 1| + t₀)) by ring]
      · have h0 : ∀ A : ℝ, f3 (A, B) = 0 := fun A => ite_eq_right (fun h => hB ⟨h.1, h.2.1⟩)
        simp_rw [h0, lintegral_zero]; exact bot_le
    refine (lintegral_mono hinner).trans ?_
    simp_rw [mul_comm _ (ENNReal.ofReal 2), ← mul_assoc]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    refine (mul_le_mul_of_nonneg_left (lintegral_abs_sub_one_add_inv ht₀_pos (by positivity)) bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : 2 * (10 ^ 6 * L ^ 3 * δ₀ * κ ^ 2 * 6 * L * κ) * (2 * Real.log (1 + 4 * L * κ / t₀)) =
        24 * 10 ^ 6 * L ^ 4 * (δ₀ * Real.log (1 + 4 * L * κ / t₀)) * κ ^ 3 := by ring
    rw [e]
    calc 24 * 10 ^ 6 * L ^ 4 * (δ₀ * Real.log (1 + 4 * L * κ / t₀)) * κ ^ 3
        ≤ 24 * 10 ^ 6 * L ^ 4 * (2 * Real.sqrt δ₀) * κ ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_bd (by positivity)) (by positivity)
      _ = 48 * 10 ^ 6 * L ^ 4 * Real.sqrt δ₀ * κ ^ 3 := by ring
  have hI4 : ∫⁻ z : ℝ × ℝ, f4 z ≤ ENNReal.ofReal (32 * 10 ^ 4 * L ^ 4 * Real.sqrt δ₀ * κ ^ 3) := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm4.aemeasurable]
    have hinner : ∀ B : ℝ, ∫⁻ A : ℝ, f4 (A, B) ≤
        ENNReal.ofReal (8 * 10 ^ 4 * L ^ 2 * δ₀ * κ ^ 5) *
          (if |B - 1| ≤ 4 * L * κ then ENNReal.ofReal (1 / (|B - 1| + t₀)) else 0) := fun B => by
      by_cases hB : t₀ < |B - 1| ∧ |B - 1| ≤ 4 * L * κ
      · have hBpos : 0 < |B - 1| := lt_trans ht₀_pos hB.1
        have heq : (fun A : ℝ => f4 (A, B)) = fun A =>
            ENNReal.ofReal (10 ^ 4 * L ^ 2 * δ₀ * κ ^ 5 / Real.sqrt |B - 1|) *
              ENNReal.ofReal ((|A - 1| + |B - 1|) ^ (-(3 / 2 : ℝ))) := by
          funext A; dsimp [f4]; rw [ite_eq_left hB, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [Real.rpow_neg (by linarith [abs_nonneg (A - 1)])]; ring
        rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ite_eq_left hB.2]
        have hA_bd := lintegral_abs_add_rpow hBpos (show (1 : ℝ) < 3 / 2 by norm_num)
        refine (mul_le_mul_of_nonneg_left hA_bd bot_le).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hrp : |B - 1| ^ (1 - (3 / 2 : ℝ)) = 1 / Real.sqrt |B - 1| := by
          rw [show (1 : ℝ) - 3 / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hBpos.le,
            ← Real.sqrt_eq_rpow, one_div]
        rw [hrp]
        have h1 : 10 ^ 4 * L ^ 2 * δ₀ * κ ^ 5 / Real.sqrt |B - 1| * (2 * (1 / Real.sqrt |B - 1|) / (3 / 2 - 1)) =
            4 * 10 ^ 4 * L ^ 2 * δ₀ * κ ^ 5 * (1 / |B - 1|) := by
          have hsq : Real.sqrt |B - 1| * Real.sqrt |B - 1| = |B - 1| := Real.mul_self_sqrt hBpos.le
          have hsne : Real.sqrt |B - 1| ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
          field_simp [hsne, hBpos.ne']
          nlinarith [hsq]
        rw [h1]
        have h2 : 1 / |B - 1| ≤ 2 / (|B - 1| + t₀) := by
          rw [div_le_div_iff₀ hBpos (by linarith)]; linarith [hB.1]
        have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * 10 ^ 4 * L ^ 2 * δ₀ * κ ^ 5 by positivity)
        linarith [show 4 * 10 ^ 4 * L ^ 2 * δ₀ * κ ^ 5 * (2 / (|B - 1| + t₀)) =
          8 * 10 ^ 4 * L ^ 2 * δ₀ * κ ^ 5 * (1 / (|B - 1| + t₀)) by ring]
      · have h0 : ∀ A : ℝ, f4 (A, B) = 0 := fun A => ite_eq_right (fun h => hB h)
        simp_rw [h0, lintegral_zero]; exact bot_le
    refine (lintegral_mono hinner).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_of_nonneg_left (lintegral_abs_sub_one_add_inv ht₀_pos (by positivity)) bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hκ2 : κ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hκ0.le hκL 2
    have e : 8 * 10 ^ 4 * L ^ 2 * δ₀ * κ ^ 5 * (2 * Real.log (1 + 4 * L * κ / t₀)) =
        16 * 10 ^ 4 * L ^ 2 * κ ^ 2 * (δ₀ * Real.log (1 + 4 * L * κ / t₀)) * κ ^ 3 := by ring
    rw [e]
    calc 16 * 10 ^ 4 * L ^ 2 * κ ^ 2 * (δ₀ * Real.log (1 + 4 * L * κ / t₀)) * κ ^ 3
        ≤ 16 * 10 ^ 4 * L ^ 2 * L ^ 2 * (2 * Real.sqrt δ₀) * κ ^ 3 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hκ2 (by positivity)) hlog_bd
            (mul_nonneg hδ0.le (Real.log_nonneg (by linarith [show 0 ≤ 4 * L * κ / t₀ by positivity]))) (by positivity)
      _ = 32 * 10 ^ 4 * L ^ 4 * Real.sqrt δ₀ * κ ^ 3 := by ring
  have hI5 : ∫⁻ z : ℝ × ℝ, f5 z ≤ ENNReal.ofReal (10 ^ 10 * L ^ 9 * δ₀ * κ ^ 3) := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm5.aemeasurable]
    have hinner : ∀ B : ℝ, ∫⁻ A : ℝ, f5 (A, B) ≤
        ENNReal.ofReal (2 * 10 ^ 10 * L ^ 10 * δ₀ * κ ^ 4 * (6 * L * κ)) *
          (if 4 * L * κ ≤ |B - 1| then ENNReal.ofReal (|B - 1| ^ (-(3 : ℝ))) else 0) := fun B => by
      by_cases hB : 4 * L * κ < |B - 1|
      · have heq : (fun A : ℝ => f5 (A, B)) = {A : ℝ | |A - B| ≤ 3 * L * κ}.indicator
            (fun _ => ENNReal.ofReal (2 * 10 ^ 10 * L ^ 10 * δ₀ * κ ^ 4 / |B - 1| ^ 3)) := by
          funext A; dsimp [f5]; by_cases hA : |A - B| ≤ 3 * L * κ
          · rw [ite_eq_left ⟨hB, hA⟩, Set.indicator_of_mem (show A ∈ {A : ℝ | |A - B| ≤ 3 * L * κ} from hA)]
          · rw [ite_eq_right (fun h => hA h.2), Set.indicator_of_notMem (show A ∉ {A : ℝ | |A - B| ≤ 3 * L * κ} from hA)]
        rw [heq, lintegral_indicator (hA_slice_meas B),
          setLIntegral_const, hA_slice_vol B, ite_eq_left hB.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have hBpos : 0 < |B - 1| := lt_trans (by positivity) hB
        rw [Real.rpow_neg hBpos.le, show |B - 1| ^ (3 : ℝ) = |B - 1| ^ (3 : ℕ) by norm_cast]
        ring
      · have h0 : ∀ A : ℝ, f5 (A, B) = 0 := fun A => ite_eq_right (fun h => hB h.1)
        simp_rw [h0, lintegral_zero]; exact bot_le
    refine (lintegral_mono hinner).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hB_bd := lintegral_abs_sub_one_rpow (show 0 < 4 * L * κ by positivity) (show (1 : ℝ) < 3 by norm_num)
    refine (mul_le_mul_of_nonneg_left hB_bd bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrp : (4 * L * κ) ^ (1 - (3 : ℝ)) = 1 / (16 * L ^ 2 * κ ^ 2) := by
      rw [show (1 : ℝ) - 3 = -(2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
        show (4 * L * κ) ^ (2 : ℝ) = (4 * L * κ) ^ (2 : ℕ) by norm_cast, one_div]
      ring
    rw [hrp]
    have e : 2 * 10 ^ 10 * L ^ 10 * δ₀ * κ ^ 4 * (6 * L * κ) * (2 * (1 / (16 * L ^ 2 * κ ^ 2)) / (3 - 1)) =
        (3 / 4) * 10 ^ 10 * L ^ 9 * δ₀ * κ ^ 3 := by
      have hLne : L ≠ 0 := by linarith
      have hκne : κ ≠ 0 := hκ0.ne'
      field_simp [hLne, hκne]; ring
    rw [e]
    nlinarith [show 0 ≤ 10 ^ 10 * L ^ 9 * δ₀ * κ ^ 3 by positivity]
  -- Sum all 5 bounds!
  calc (∫⁻ z in Cert3D.dSet κ, ENNReal.ofReal (g2D z))
      ≤ ∫⁻ z in Cert3D.dSet κ, (f1 z + f2 z + f3 z + f4 z + f5 z) := setLIntegral_mono' (by
          change MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ (z.2 - z.1 - κ ^ 2) ^ 2 < 4 * κ ^ 2 * z.1}
          exact (measurableSet_lt measurable_const measurable_fst).inter
            (measurableSet_lt (((continuous_snd.sub continuous_fst).sub continuous_const).pow 2).measurable
              (measurable_fst.const_mul (4 * κ ^ 2)))) hpt
    _ ≤ ∫⁻ z : ℝ × ℝ, (f1 z + f2 z + f3 z + f4 z + f5 z) := setLIntegral_le_lintegral _ _
    _ = (∫⁻ z, f1 z) + (∫⁻ z, f2 z) + (∫⁻ z, f3 z) + (∫⁻ z, f4 z) + (∫⁻ z, f5 z) := by
        rw [lintegral_add_left (f := fun z => f1 z + f2 z + f3 z + f4 z) (((hm1.add hm2).add hm3).add hm4),
          lintegral_add_left (f := fun z => f1 z + f2 z + f3 z) ((hm1.add hm2).add hm3),
          lintegral_add_left (f := fun z => f1 z + f2 z) (hm1.add hm2),
          lintegral_add_left hm1]
    _ ≤ ENNReal.ofReal (10080 * L ^ 3 * δ₀ * κ ^ 3) +
        ENNReal.ofReal (512 * L ^ 3 * Real.sqrt δ₀ * κ ^ 3) +
        ENNReal.ofReal (48 * 10 ^ 6 * L ^ 4 * Real.sqrt δ₀ * κ ^ 3) +
        ENNReal.ofReal (32 * 10 ^ 4 * L ^ 4 * Real.sqrt δ₀ * κ ^ 3) +
        ENNReal.ofReal (10 ^ 10 * L ^ 9 * δ₀ * κ ^ 3) :=
        add_le_add (add_le_add (add_le_add (add_le_add hI1 hI2) hI3) hI4) hI5
    _ ≤ ENNReal.ofReal (10 ^ 11 * L ^ 9 * Real.sqrt δ₀ * κ ^ 3) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hL3 : L ^ 3 ≤ L ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have hL4 : L ^ 4 ≤ L ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have hb1 : 10080 * L ^ 3 * δ₀ * κ ^ 3 ≤ 10080 * L ^ 9 * Real.sqrt δ₀ * κ ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hL3 (by norm_num)) hδ_le_sqrt hδ0.le (by positivity)) (by positivity)
        have hb2 : 512 * L ^ 3 * Real.sqrt δ₀ * κ ^ 3 ≤ 512 * L ^ 9 * Real.sqrt δ₀ * κ ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL3 (by norm_num)) (Real.sqrt_nonneg _)) (by positivity)
        have hb3 : 48 * 10 ^ 6 * L ^ 4 * Real.sqrt δ₀ * κ ^ 3 ≤ 48 * 10 ^ 6 * L ^ 9 * Real.sqrt δ₀ * κ ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL4 (by norm_num)) (Real.sqrt_nonneg _)) (by positivity)
        have hb4 : 32 * 10 ^ 4 * L ^ 4 * Real.sqrt δ₀ * κ ^ 3 ≤ 32 * 10 ^ 4 * L ^ 9 * Real.sqrt δ₀ * κ ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL4 (by norm_num)) (Real.sqrt_nonneg _)) (by positivity)
        have hb5 : 10 ^ 10 * L ^ 9 * δ₀ * κ ^ 3 ≤ 10 ^ 10 * L ^ 9 * Real.sqrt δ₀ * κ ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_le_sqrt (by positivity)) (by positivity)
        have hnn : 0 ≤ L ^ 9 * Real.sqrt δ₀ * κ ^ 3 := by positivity
        linarith

private lemma Tmap_zero (n₀ s₀ : ℕ) (μ : ℝ) : Tmap n₀ s₀ μ 0 = 0 := by
  ext a
  change T1 n₀ s₀ μ 0 = 0
  unfold T1 w1
  simp [HubbardTexture.scaleAvg]

set_option maxHeartbeats 600000 in
/-- Inner-region error bound on `‖tx μ t‖ ≤ L` for `0 < ‖tx μ K‖ ≤ S`, `Rcut = 2 * L`. -/
private lemma inner_error_small_moderate_K {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀)
    {μ η S L Rcut : ℝ} (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 < η)
    (hS : 1 ≤ S) (hL : max (2 * S) 10 ≤ L) (hRcut : Rcut = 2 * L)
    (hηL4 : 1200 * η ^ 2 * L ^ 4 ≤ 1)
    (hBox : 3 * L < Real.pi / Real.sqrt μ)
    {K : TorMom 3} (hK0 : tx μ K ≠ 0) (hKS : ‖tx μ K‖ ≤ S) :
    let xK := tx μ K
    let kw := Tmap n₀ s₀ μ xK
    ∃ errIn : Mom 3 → ℝ,
      Integrable errIn (momMeasure 3) ∧
      (∀ x : Mom 3, L < ‖x‖ → errIn x = 0) ∧
      (∀ t : TorMom 3, ‖tx μ t‖ ≤ L → W3 n₀ s₀ μ (tx μ t) ≠ 1 →
        0 < pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K) ∧
        Cert3D.beta0 kw (Tmap n₀ s₀ μ (tx μ t)) - errIn (tx μ t) ≤
          pairBeta Cert3D.theta0 (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K)) ∧
      ∫ x : Mom 3, errIn x ∂momMeasure 3 ≤ 2 * 10 ^ 12 * L ^ 10 * η * ‖xK‖ ^ 2 := by
  intro xK kw
  have h2S : 2 * S ≤ L := (le_max_left _ _).trans hL
  have hL10 : 10 ≤ L := (le_max_right _ _).trans hL
  have hLpos : 0 < L := by linarith
  have hL2_le_L4 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith only [hL10] : (1 : ℝ) ≤ L) (by norm_num : 2 ≤ 4)
  have hη2L : η * (2 * L) ≤ 1 / 2 := by
    have hsq : (η * (2 * L)) ^ 2 ≤ (1 / 2) ^ 2 := by
      have h1 : 4 * η ^ 2 * L ^ 2 ≤ 4 * η ^ 2 * L ^ 4 :=
        mul_le_mul_of_nonneg_left hL2_le_L4 (by positivity)
      have h2 : 4 * η ^ 2 * L ^ 4 ≤ 1 / 4 := by linarith only [hηL4, show 0 ≤ η ^ 2 * L ^ 4 by positivity]
      linarith only [h1, h2, show (η * (2 * L)) ^ 2 = 4 * η ^ 2 * L ^ 2 by ring, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    exact le_of_sq_le_sq hsq (by norm_num)
  have hηL_shell : 1024 * η ^ 2 * L ^ 2 ≤ 1 := by
    have h1 : 1024 * η ^ 2 * L ^ 2 ≤ 1024 * η ^ 2 * L ^ 4 :=
      mul_le_mul_of_nonneg_left hL2_le_L4 (by positivity)
    linarith only [h1, hηL4, show 0 ≤ η ^ 2 * L ^ 4 by positivity]
  have hηL_half : η * L ≤ 1 / 2 := by linarith [mul_pos hη0 hLpos]
  have hxK_pos : 0 < ‖xK‖ := norm_pos_iff.mpr hK0
  have hxK_le2L : ‖xK‖ ≤ 2 * L := by linarith
  -- Properties of `kw = Tmap xK`
  set κ := ‖kw‖
  have hTmap_le : ∀ x : Mom 3, ‖Tmap n₀ s₀ μ x‖ ≤ ‖x‖ := fun x => by
    refine le_of_sq_le_sq ?_ (norm_nonneg x)
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun a _ => ?_
    change T1 n₀ s₀ μ (x a) ^ 2 ≤ x a ^ 2
    rw [T1_sq n₀ s₀ μ (x a)]; exact w1_le_sq hn hs hμ (x a)
  have hκ_le_xK : κ ≤ ‖xK‖ := hTmap_le xK
  have hκ_ge_34 : 3 / 4 * ‖xK‖ ≤ κ := norm_Tmap_ge_half hn hs hμ hη hη0.le hη2L hxK_le2L
  have hκ_pos : 0 < κ := by linarith
  have hκ_leL : κ ≤ L := by linarith
  have hkw_ne0 : kw ≠ 0 := norm_ne_zero_iff.mp hκ_pos.ne'
  set δ₀ := 12 * η ^ 2 * L ^ 2
  have hδ0 : 0 < δ₀ := by positivity
  have hδ1 : δ₀ ≤ 1 / (100 * L ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [show δ₀ * (100 * L ^ 2) = 1200 * η ^ 2 * L ^ 4 by dsimp [δ₀]; ring]
  have hδ_le1 : δ₀ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; nlinarith)
  set t₀ := 8 * L * δ₀ * κ
  have ht₀_pos : 0 < t₀ := by positivity
  -- Define `err1` (for `E_thin1`) and `g2D` (for `E_thin2 ∪ E_good`)
  let err1 : Mom 3 → ℝ := fun x =>
    if |W3 n₀ s₀ μ x - 1| ≤ t₀ ∧ |W3 n₀ s₀ μ (x + xK) - 1| ≤ t₀ then
      50 * t₀ + 4 * κ ^ 4 / (|W3 n₀ s₀ μ x - 1| + |W3 n₀ s₀ μ (x + xK) - 1|)
    else 0
  let g2D : ℝ × ℝ → ℝ := fun z =>
    if z.1 ≤ L ^ 2 then
      if |z.2 - 1| ≤ t₀ then
        105 * L * κ + 8 * κ ^ 4 / (|z.1 - 1| + t₀)
      else if |z.2 - 1| ≤ 4 * L * κ then
        10 ^ 6 * L ^ 3 * δ₀ * κ ^ 2 / |z.2 - 1| +
          10 ^ 4 * L ^ 2 * δ₀ * κ ^ 5 / ((|z.1 - 1| + |z.2 - 1|) ^ (3 / 2 : ℝ) * Real.sqrt |z.2 - 1|)
      else
        2 * 10 ^ 10 * L ^ 10 * δ₀ * κ ^ 4 / |z.2 - 1| ^ 3
    else 0
  let errIn : Mom 3 → ℝ := fun x =>
    if ‖x‖ ≤ L then err1 x + g2D (‖Tmap n₀ s₀ μ x‖ ^ 2, ‖Tmap n₀ s₀ μ x + kw‖ ^ 2) else 0
  -- Measurability and nonnegativity of `err1`, `g2D`, `errIn`
  have herr1_meas : Measurable err1 := by
    have hm1 : Measurable fun x : Mom 3 => |W3 n₀ s₀ μ x - 1| :=
      ((continuous_W3 n₀ s₀ μ).sub continuous_const).abs.measurable
    have hm2 : Measurable fun x : Mom 3 => |W3 n₀ s₀ μ (x + xK) - 1| :=
      (((continuous_W3 n₀ s₀ μ).comp (continuous_id.add continuous_const)).sub continuous_const).abs.measurable
    exact Measurable.ite ((measurableSet_le hm1 measurable_const).inter (measurableSet_le hm2 measurable_const))
      (measurable_const.add (measurable_const.div (hm1.add hm2))) measurable_const
  have hg2D_meas : Measurable g2D := by
    have hmA : Measurable fun z : ℝ × ℝ => |z.1 - 1| := (continuous_fst.sub continuous_const).abs.measurable
    have hmB : Measurable fun z : ℝ × ℝ => |z.2 - 1| := (continuous_snd.sub continuous_const).abs.measurable
    refine Measurable.ite (measurableSet_le measurable_fst measurable_const) ?_ measurable_const
    refine Measurable.ite (measurableSet_le hmB measurable_const)
      (measurable_const.add (measurable_const.div (hmA.add measurable_const))) ?_
    refine Measurable.ite (measurableSet_le hmB measurable_const)
      ((measurable_const.div hmB).add
        (measurable_const.div (((hmA.add hmB).pow_const (3 / 2 : ℝ)).mul (Real.continuous_sqrt.measurable.comp hmB))))
      (measurable_const.div (hmB.pow_const 3))
  have herrIn_meas : Measurable errIn := by
    have hmT : Measurable fun x : Mom 3 => (‖Tmap n₀ s₀ μ x‖ ^ 2, ‖Tmap n₀ s₀ μ x + kw‖ ^ 2) :=
      ((continuous_Tmap n₀ s₀ μ).norm.pow 2).measurable.prodMk
        (((continuous_Tmap n₀ s₀ μ).add continuous_const).norm.pow 2).measurable
    exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
      (herr1_meas.add (hg2D_meas.comp hmT)) measurable_const
  have herr1_nn : ∀ x : Mom 3, 0 ≤ err1 x := fun x => by dsimp [err1]; split_ifs <;> positivity
  have hg2D_nn : ∀ z : ℝ × ℝ, 0 ≤ g2D z := fun z => by dsimp [g2D]; split_ifs <;> positivity
  have herrIn_nn : ∀ x : Mom 3, 0 ≤ errIn x := fun x => by
    dsimp [errIn]; split_ifs; exact add_nonneg (herr1_nn x) (hg2D_nn _); rfl
  -- Bound `∫⁻ x, ENNReal.ofReal (errIn x)`!
  have hI_err1 : (∫⁻ x : Mom 3, if ‖x‖ ≤ L then ENNReal.ofReal (err1 x) else 0) ≤
      ENNReal.ofReal (2 * 10 ^ 7 * L ^ 9 * Real.sqrt δ₀ * κ ^ 2) := by
    let S1 : Set (Mom 3) := {x : Mom 3 | ‖x‖ ≤ L ∧ |W3 n₀ s₀ μ x - 1| ≤ t₀ ∧ |W3 n₀ s₀ μ (x + xK) - 1| ≤ t₀}
    have hS1_meas : MeasurableSet S1 := by
      have hc1 : Continuous fun x : Mom 3 => |W3 n₀ s₀ μ x - 1| := ((continuous_W3 n₀ s₀ μ).sub continuous_const).abs
      have hc2 : Continuous fun x : Mom 3 => |W3 n₀ s₀ μ (x + xK) - 1| :=
        (((continuous_W3 n₀ s₀ μ).comp (continuous_id.add continuous_const)).sub continuous_const).abs
      exact ((isClosed_le continuous_norm continuous_const).inter <|
        (isClosed_le hc1 continuous_const).inter (isClosed_le hc2 continuous_const)).measurableSet
    have ht₀_le : t₀ ≤ L * ‖xK‖ := by
      dsimp [t₀]
      have h8δ : 8 * δ₀ ≤ 1 := by
        have hL2 : (8 : ℝ) ≤ 100 * L ^ 2 := by nlinarith only [hL10]
        have h1 := hδ1
        rw [le_div_iff₀ (by positivity)] at h1; nlinarith only [h1, hL2, hδ0]
      have h1 : 8 * δ₀ * (L * κ) ≤ 1 * (L * κ) := mul_le_mul_of_nonneg_right h8δ (by positivity)
      have h2 : L * κ ≤ L * ‖xK‖ := mul_le_mul_of_nonneg_left hκ_le_xK hLpos.le
      linarith only [h1, h2, show 8 * L * δ₀ * κ = 8 * δ₀ * (L * κ) by ring]
    have hvol := shell_measure_bound_3D hn hs hμ hη hη0 (by linarith) hηL_shell xK hK0 (by linarith) t₀ ht₀_pos ht₀_le
    have hinv := lintegral_inv_shell_bound hn hs hμ hη hη0 (by linarith) hηL_shell xK hK0 (by linarith) t₀ ht₀_pos ht₀_le
    have hpt : ∀ x : Mom 3, (if ‖x‖ ≤ L then ENNReal.ofReal (err1 x) else 0) ≤
        S1.indicator (fun x => ENNReal.ofReal (50 * t₀) +
          ENNReal.ofReal (4 * κ ^ 4) * ENNReal.ofReal (1 / (|W3 n₀ s₀ μ x - 1| + |W3 n₀ s₀ μ (x + xK) - 1|))) x := by
      intro x; by_cases hx : x ∈ S1
      · rw [ite_eq_left hx.1, Set.indicator_of_mem hx]
        dsimp [err1]; rw [ite_eq_left ⟨hx.2.1, hx.2.2⟩,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine le_of_eq ?_; congr 2; ring
      · rw [Set.indicator_of_notMem hx]
        by_cases hL1 : ‖x‖ ≤ L
        · have hnot : ¬(|W3 n₀ s₀ μ x - 1| ≤ t₀ ∧ |W3 n₀ s₀ μ (x + xK) - 1| ≤ t₀) := fun h => hx ⟨hL1, h.1, h.2⟩
          rw [ite_eq_left hL1]; dsimp [err1]; rw [ite_eq_right hnot, ENNReal.ofReal_zero]
        · rw [ite_eq_right hL1]
    calc (∫⁻ x : Mom 3, if ‖x‖ ≤ L then ENNReal.ofReal (err1 x) else 0)
        ≤ ∫⁻ x in S1, (ENNReal.ofReal (50 * t₀) +
            ENNReal.ofReal (4 * κ ^ 4) * ENNReal.ofReal (1 / (|W3 n₀ s₀ μ x - 1| + |W3 n₀ s₀ μ (x + xK) - 1|))) := by
          rw [← lintegral_indicator hS1_meas]; exact lintegral_mono hpt
      _ = ENNReal.ofReal (50 * t₀) * volume S1 +
            ENNReal.ofReal (4 * κ ^ 4) * ∫⁻ x in S1, ENNReal.ofReal (1 / (|W3 n₀ s₀ μ x - 1| + |W3 n₀ s₀ μ (x + xK) - 1|)) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (50 * t₀) * ENNReal.ofReal (64 * Real.pi * t₀ ^ 2 / ‖xK‖) +
            ENNReal.ofReal (4 * κ ^ 4) * ENNReal.ofReal (128 * Real.pi * t₀ / ‖xK‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hvol bot_le) (mul_le_mul_of_nonneg_left hinv bot_le)
      _ ≤ ENNReal.ofReal (2 * 10 ^ 7 * L ^ 9 * Real.sqrt δ₀ * κ ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
          have hκ_div : κ / ‖xK‖ ≤ 1 := (div_le_one hxK_pos).mpr hκ_le_xK
          have hδ_le_sqrt : δ₀ ≤ Real.sqrt δ₀ := by
            have h1 := Real.sqrt_le_sqrt (show δ₀ ^ 2 ≤ δ₀ by nlinarith only [hδ0, hδ_le1])
            rwa [Real.sqrt_sq hδ0.le] at h1
          have h1 : 50 * t₀ * (64 * Real.pi * t₀ ^ 2 / ‖xK‖) ≤ 10 ^ 7 * L ^ 9 * Real.sqrt δ₀ * κ ^ 2 := by
            have e : 50 * t₀ * (64 * Real.pi * t₀ ^ 2 / ‖xK‖) =
                (50 * 64 * 512) * Real.pi * (L ^ 3 * δ₀ ^ 2) * δ₀ * (κ / ‖xK‖) * κ ^ 2 := by
              dsimp [t₀]; ring
            rw [e]
            have hL3 : L ^ 3 ≤ L ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
            have hδ2 : δ₀ ^ 2 ≤ 1 := by nlinarith
            have hb1 : L ^ 3 * δ₀ ^ 2 ≤ L ^ 9 := by nlinarith [pow_nonneg hLpos.le 3]
            have hb2 : (50 * 64 * 512) * Real.pi ≤ 10 ^ 7 := by linarith
            have hb3 : (50 * 64 * 512) * Real.pi * (L ^ 3 * δ₀ ^ 2) ≤ 10 ^ 7 * L ^ 9 :=
              mul_le_mul hb2 hb1 (by positivity) (by positivity)
            have hb4 : (50 * 64 * 512) * Real.pi * (L ^ 3 * δ₀ ^ 2) * δ₀ * (κ / ‖xK‖) ≤
                10 ^ 7 * L ^ 9 * Real.sqrt δ₀ * 1 :=
              mul_le_mul (mul_le_mul hb3 hδ_le_sqrt hδ0.le (by positivity)) hκ_div (by positivity) (by positivity)
            nlinarith [sq_nonneg κ]
          have h2 : 4 * κ ^ 4 * (128 * Real.pi * t₀ / ‖xK‖) ≤ 10 ^ 7 * L ^ 9 * Real.sqrt δ₀ * κ ^ 2 := by
            have e : 4 * κ ^ 4 * (128 * Real.pi * t₀ / ‖xK‖) =
                4096 * Real.pi * (L * κ ^ 2) * δ₀ * (κ / ‖xK‖) * κ ^ 2 := by dsimp [t₀]; ring
            rw [e]
            have hLκ : L * κ ^ 2 ≤ L ^ 9 := by
              have h1 : L * κ ^ 2 ≤ L * L ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ_pos.le hκ_leL 2) hLpos.le
              have h2 : L ^ 3 ≤ L ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
              linarith [show L * L ^ 2 = L ^ 3 by ring]
            have hb2 : 4096 * Real.pi ≤ 10 ^ 7 := by linarith
            have hb3 : 4096 * Real.pi * (L * κ ^ 2) ≤ 10 ^ 7 * L ^ 9 :=
              mul_le_mul hb2 hLκ (by positivity) (by positivity)
            have hb4 : 4096 * Real.pi * (L * κ ^ 2) * δ₀ * (κ / ‖xK‖) ≤ 10 ^ 7 * L ^ 9 * Real.sqrt δ₀ * 1 :=
              mul_le_mul (mul_le_mul hb3 hδ_le_sqrt hδ0.le (by positivity)) hκ_div (by positivity) (by positivity)
            nlinarith [sq_nonneg κ]
          linarith
  have hI_g2D : (∫⁻ x : Mom 3, if ‖x‖ ≤ L then ENNReal.ofReal (g2D (‖Tmap n₀ s₀ μ x‖ ^ 2, ‖Tmap n₀ s₀ μ x + kw‖ ^ 2)) else 0) ≤
      ENNReal.ofReal (4 * 10 ^ 11 * L ^ 9 * Real.sqrt δ₀ * κ ^ 2) := by
    let C_L : Set (Mom 3) := {x : Mom 3 | ∀ a : Fin 3, x a ∈ Set.Icc (-L) L}
    have hCL_meas : MeasurableSet C_L := by
      have : C_L = ⋂ a : Fin 3, (fun x : Mom 3 => x a) ⁻¹' Set.Icc (-L) L := by ext x; simp [C_L]
      rw [this]; exact MeasurableSet.iInter fun a => (PiLp.continuous_apply 2 _ a).measurable measurableSet_Icc
    have hjac_half : ∀ x ∈ C_L, (1 / 2 : ℝ) ≤ ∏ a : Fin 3, T1' n₀ s₀ μ (x a) := fun x hx => by
      have hfac : ∀ a : Fin 3, 7 / 8 ≤ T1' n₀ s₀ μ (x a) := fun a => by
        have h1 := abs_T1'_sub hn hs hμ hη hη0.le hηL_half (abs_le.mpr (hx a))
        have hx2 : x a ^ 2 ≤ L ^ 2 := by rw [← sq_abs (x a)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hx a)) 2
        have hη2 : η ^ 2 * L ^ 2 ≤ 1 / 1024 := by linarith
        have := (abs_le.mp h1).1
        nlinarith [sq_nonneg η]
      rw [Fin.prod_univ_three]
      have h0 := hfac 0; have h1 := hfac 1; have h2 := hfac 2
      have h01 : (7 / 8 : ℝ) ^ 2 ≤ T1' n₀ s₀ μ (x 0) * T1' n₀ s₀ μ (x 1) := by
        nlinarith [mul_le_mul h0 h1 (by norm_num) (by linarith)]
      have := mul_le_mul h01 h2 (by norm_num) (by positivity)
      nlinarith
    have hcov := lintegral_Tmap_cube hn hs hμ hη hη0.le hLpos.le hηL_half
      (fun y => ENNReal.ofReal (g2D (‖y‖ ^ 2, ‖y + kw‖ ^ 2)))
      (ENNReal.measurable_ofReal.comp (hg2D_meas.comp
        ((continuous_norm.pow 2).measurable.prodMk (((continuous_id.add continuous_const).norm.pow 2).measurable))))
    have hpt : ∀ x : Mom 3,
        (if ‖x‖ ≤ L then ENNReal.ofReal (g2D (‖Tmap n₀ s₀ μ x‖ ^ 2, ‖Tmap n₀ s₀ μ x + kw‖ ^ 2)) else 0) ≤
        ENNReal.ofReal 2 * C_L.indicator
          (fun x => ENNReal.ofReal (∏ a : Fin 3, T1' n₀ s₀ μ (x a)) *
            ENNReal.ofReal (g2D (‖Tmap n₀ s₀ μ x‖ ^ 2, ‖Tmap n₀ s₀ μ x + kw‖ ^ 2))) x := by
      intro x; by_cases hx : ‖x‖ ≤ L
      · have hxC : x ∈ C_L := fun a =>
          abs_le.mp ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x a : |x a| ≤ ‖x‖).trans hx)
        rw [ite_eq_left hx, Set.indicator_of_mem hxC, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        refine le_mul_of_one_le_left bot_le ?_
        have : 1 ≤ 2 * ∏ a : Fin 3, T1' n₀ s₀ μ (x a) := by linarith [hjac_half x hxC]
        simpa using ENNReal.ofReal_le_ofReal this
      · rw [ite_eq_right hx]; exact bot_le
    have h2rad := Cert3D.two_radii (fun z => ENNReal.ofReal (g2D z)) (ENNReal.measurable_ofReal.comp hg2D_meas) kw hkw_ne0
    have hdSet := lintegral_dSet_inner_bound hL10 hκ_pos hκ_leL hδ0 hδ1
    calc (∫⁻ x : Mom 3, if ‖x‖ ≤ L then ENNReal.ofReal (g2D (‖Tmap n₀ s₀ μ x‖ ^ 2, ‖Tmap n₀ s₀ μ x + kw‖ ^ 2)) else 0)
        ≤ ENNReal.ofReal 2 * ∫⁻ x in C_L, ENNReal.ofReal (∏ a : Fin 3, T1' n₀ s₀ μ (x a)) *
            ENNReal.ofReal (g2D (‖Tmap n₀ s₀ μ x‖ ^ 2, ‖Tmap n₀ s₀ μ x + kw‖ ^ 2)) := by
          rw [← lintegral_indicator hCL_meas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_mono hpt
      _ = ENNReal.ofReal 2 * ∫⁻ y in Tmap n₀ s₀ μ '' C_L, ENNReal.ofReal (g2D (‖y‖ ^ 2, ‖y + kw‖ ^ 2)) := by rw [hcov]
      _ ≤ ENNReal.ofReal 2 * ∫⁻ y : Mom 3, ENNReal.ofReal (g2D (‖y‖ ^ 2, ‖y + kw‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le
      _ = ENNReal.ofReal 2 * (ENNReal.ofReal (Real.pi / (2 * κ)) * ∫⁻ z in Cert3D.dSet κ, ENNReal.ofReal (g2D z)) := by
          rw [h2rad]
      _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (Real.pi / (2 * κ)) * ENNReal.ofReal (10 ^ 11 * L ^ 9 * Real.sqrt δ₀ * κ ^ 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdSet bot_le) bot_le
      _ ≤ ENNReal.ofReal (4 * 10 ^ 11 * L ^ 9 * Real.sqrt δ₀ * κ ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e : 2 * (Real.pi / (2 * κ) * (10 ^ 11 * L ^ 9 * Real.sqrt δ₀ * κ ^ 3)) =
              Real.pi * (10 ^ 11 * L ^ 9 * Real.sqrt δ₀ * κ ^ 2) := by
            field_simp [hκ_pos.ne']
          rw [e]
          have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
          nlinarith [show 0 ≤ 10 ^ 11 * L ^ 9 * Real.sqrt δ₀ * κ ^ 2 by positivity]
  have hI_tot : (∫⁻ x : Mom 3, ENNReal.ofReal (errIn x)) ≤ ENNReal.ofReal (2 * 10 ^ 12 * L ^ 10 * η * ‖xK‖ ^ 2) := by
    have hsplit : ∀ x : Mom 3, ENNReal.ofReal (errIn x) =
        (if ‖x‖ ≤ L then ENNReal.ofReal (err1 x) else 0) +
        (if ‖x‖ ≤ L then ENNReal.ofReal (g2D (‖Tmap n₀ s₀ μ x‖ ^ 2, ‖Tmap n₀ s₀ μ x + kw‖ ^ 2)) else 0) := fun x => by
      dsimp only [errIn]; by_cases hx : ‖x‖ ≤ L
      · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx, ENNReal.ofReal_add (herr1_nn x) (hg2D_nn _)]
      · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right hx, ENNReal.ofReal_zero, add_zero]
    simp_rw [hsplit]
    have hm_e1 : Measurable fun x : Mom 3 => if ‖x‖ ≤ L then ENNReal.ofReal (err1 x) else 0 :=
      Measurable.ite (measurableSet_le measurable_norm measurable_const) (ENNReal.measurable_ofReal.comp herr1_meas) measurable_const
    rw [lintegral_add_left hm_e1]
    refine (add_le_add hI_err1 hI_g2D).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsqrt_δ : Real.sqrt δ₀ ≤ 4 * η * L := by
      have hsq : δ₀ ≤ (4 * η * L) ^ 2 := by dsimp [δ₀]; nlinarith [sq_nonneg (η * L)]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * η * L)]; exact Real.sqrt_le_sqrt hsq
    have hκ2 : κ ^ 2 ≤ ‖xK‖ ^ 2 := pow_le_pow_left₀ hκ_pos.le hκ_le_xK 2
    have h1 : 2 * 10 ^ 7 * L ^ 9 * Real.sqrt δ₀ * κ ^ 2 + 4 * 10 ^ 11 * L ^ 9 * Real.sqrt δ₀ * κ ^ 2 ≤
        5 * 10 ^ 11 * L ^ 9 * (4 * η * L) * ‖xK‖ ^ 2 := by
      have hsum : 2 * 10 ^ 7 * L ^ 9 * Real.sqrt δ₀ * κ ^ 2 + 4 * 10 ^ 11 * L ^ 9 * Real.sqrt δ₀ * κ ^ 2 ≤
          5 * 10 ^ 11 * L ^ 9 * Real.sqrt δ₀ * κ ^ 2 := by
        nlinarith [show 0 ≤ L ^ 9 * Real.sqrt δ₀ * κ ^ 2 by positivity]
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_δ (by positivity : 0 ≤ 5 * 10 ^ 11 * L ^ 9))
        hκ2 (sq_nonneg κ) (by positivity)
      exact hsum.trans hmul
    linarith [show 5 * 10 ^ 11 * L ^ 9 * (4 * η * L) * ‖xK‖ ^ 2 = 2 * 10 ^ 12 * L ^ 10 * η * ‖xK‖ ^ 2 by ring]
  obtain ⟨herrIn_int, herrIn_bd⟩ := integrable_mom3_of_lintegral herrIn_meas herrIn_nn (by positivity) hI_tot
  refine ⟨errIn, herrIn_int, fun x hx => by dsimp [errIn]; exact ite_eq_right (not_le.mpr hx), ?_, herrIn_bd⟩
  -- Pointwise check for `‖tx μ t‖ ≤ L` and `W3 (tx μ t) ≠ 1`!
  intro t htL hWne1
  set x := tx μ t
  have hx'_eq : tx μ (t + K) = x + xK :=
    tx_add_of_near hμ t K hKS (Or.inl htL) (by linarith only [h2S, hBox, hS])
  have hx'_le2L : ‖x + xK‖ ≤ 2 * L := (norm_add_le x xK).trans (by linarith)
  have hx_Rcut : ‖tx μ t‖ ≤ Rcut := by linarith
  have hx'_Rcut : ‖tx μ (t + K)‖ ≤ Rcut := by rw [hx'_eq]; linarith
  set y := Tmap n₀ s₀ μ x
  set y' := Tmap n₀ s₀ μ (x + xK)
  set z' := y + kw
  have hy_norm : ‖y‖ ≤ L := (hTmap_le x).trans htL
  have hy'_norm : ‖y'‖ ≤ 2 * L := (hTmap_le (x + xK)).trans hx'_le2L
  have hz'_norm : ‖z'‖ ≤ 2 * L := (norm_add_le y kw).trans (by linarith)
  have hW_y : W3 n₀ s₀ μ x = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; unfold W3
    refine Finset.sum_congr rfl fun a _ => ?_
    change w1 n₀ s₀ μ (x a) = T1 n₀ s₀ μ (x a) ^ 2
    exact (T1_sq n₀ s₀ μ (x a)).symm
  have hW_y' : W3 n₀ s₀ μ (x + xK) = ‖y'‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; unfold W3
    refine Finset.sum_congr rfl fun a _ => ?_
    change w1 n₀ s₀ μ ((x + xK) a) = T1 n₀ s₀ μ ((x + xK) a) ^ 2
    exact (T1_sq n₀ s₀ μ ((x + xK) a)).symm
  have hU_eq : pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K) =
      pairU Cert3D.wSq 1 Cert3D.Phi0 y y' := by
    have h1 := pairU_phi1_in hn hs hμ (by linarith : 0 < Rcut) hx_Rcut hx'_Rcut
    rwa [hx'_eq] at h1
  have hU_ge := Cert3D.lemma_5_4 y y'
  have hU_pos : 0 < pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K) := by
    rw [hU_eq]
    have ha_pos : 0 < |‖y‖ ^ 2 - 1| := abs_pos.mpr (sub_ne_zero.mpr (by rwa [← hW_y]))
    have : 0 < 0.131 * (|Cert3D.wSq y - 1| + |Cert3D.wSq y' - 1|) := by
      unfold Cert3D.wSq; linarith [abs_nonneg (‖y'‖ ^ 2 - 1)]
    exact lt_of_lt_of_le this hU_ge
  refine ⟨hU_pos, ?_⟩
  -- Rewrite `pairBeta` in terms of `y, y', κ`
  have hw_t : wS n₀ s₀ μ t = ‖y‖ ^ 2 := (norm_Tmap_sq (n₀ := n₀) (s₀ := s₀) hμ t).symm
  have hw_t' : wS n₀ s₀ μ (t + K) = ‖y'‖ ^ 2 := by
    have := (norm_Tmap_sq (n₀ := n₀) (s₀ := s₀) hμ (t + K)).symm; rwa [hx'_eq] at this
  have hw_diff : wS n₀ s₀ μ (t - (t + K)) = κ ^ 2 := by
    have h1 : wS n₀ s₀ μ (t - (t + K)) = wS n₀ s₀ μ K := by
      rw [show t - (t + K) = -K by abel]
      have hneg := norm_scaleVec_scaleG_sub_sq (n₀ := n₀) (s₀ := s₀) hμ (0 : TorMom 3) K
      have hpos := norm_scaleVec_scaleG_sub_sq (n₀ := n₀) (s₀ := s₀) hμ K (0 : TorMom 3)
      rw [zero_sub] at hneg; rw [sub_zero, norm_sub_rev] at hpos
      rw [← hneg, hpos]
    rw [h1, ← norm_Tmap_sq (n₀ := n₀) (s₀ := s₀) hμ K]
  have hE_eq : pairE Cert3D.theta0 (wS n₀ s₀ μ) 1 t (t + K) =
      (‖y‖ ^ 2 - 1) + (‖y'‖ ^ 2 - 1) - Cert3D.theta0 * κ ^ 2 := by
    unfold pairE; rw [hw_t, hw_t', hw_diff]
  have hβ_eq : pairBeta Cert3D.theta0 (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K) =
      max 0 (1 - ‖y‖ ^ 2) + max 0 (1 - ‖y'‖ ^ 2) -
        (pairU Cert3D.wSq 1 Cert3D.Phi0 y y' - ((‖y‖ ^ 2 - 1) + (‖y'‖ ^ 2 - 1) - Cert3D.theta0 * κ ^ 2)) ^ 2 /
          (4 * pairU Cert3D.wSq 1 Cert3D.Phi0 y y') := by
    unfold pairBeta HubbardTexture.negE; rw [hw_t, hw_t', hU_eq, hE_eq]
  rw [hβ_eq]
  -- Displacement bounds `‖y' - z'‖ ≤ δ₀ * κ`, `|‖y'‖^2 - ‖z'‖^2| ≤ 4 * L * δ₀ * κ`, `|‖y‖^2 - ‖z'‖^2| ≤ 3 * L * κ`
  have hdist : ‖y' - z'‖ ≤ δ₀ * κ := by
    have hT0 : Tmap n₀ s₀ μ 0 = 0 := Tmap_zero n₀ s₀ μ
    have h1 := norm_Tmap_sub_sub hn hs hμ hη hη0.le (show 0 ≤ 2 * L by positivity) hη2L hx'_le2L (htL.trans (by linarith))
    have h2 := norm_Tmap_sub_sub hn hs hμ hη hη0.le (show 0 ≤ 2 * L by positivity) hη2L hxK_le2L (by rw [norm_zero]; positivity)
    rw [show x + xK - x = xK by abel] at h1
    rw [hT0, sub_zero, sub_zero] at h2
    have hsplit : y' - z' = ((y' - y) - xK) - (kw - xK) := by dsimp [z']; abel
    rw [hsplit]
    have htri := (norm_sub_le _ _).trans (add_le_add h1 h2)
    have h8 : 8 / 3 * η ^ 2 * L ^ 2 * ‖xK‖ ≤ δ₀ * κ := by
      have h43 : ‖xK‖ ≤ 4 / 3 * κ := by linarith only [hκ_ge_34]
      have hmul := mul_le_mul_of_nonneg_left h43 (show 0 ≤ 8 / 3 * η ^ 2 * L ^ 2 by positivity)
      have e : 8 / 3 * η ^ 2 * L ^ 2 * (4 / 3 * κ) = (32 / 9) * (η ^ 2 * L ^ 2 * κ) := by ring
      have e2 : δ₀ * κ = 12 * (η ^ 2 * L ^ 2 * κ) := by dsimp [δ₀]; ring
      linarith only [hmul, e, e2, show 0 ≤ η ^ 2 * L ^ 2 * κ by positivity]
    linarith only [htri, h8,
      show η ^ 2 * (2 * L) ^ 2 / 3 * ‖xK‖ + η ^ 2 * (2 * L) ^ 2 / 3 * ‖xK‖ = 8 / 3 * η ^ 2 * L ^ 2 * ‖xK‖ by ring]
  have hsq_diff : |‖y'‖ ^ 2 - ‖z'‖ ^ 2| ≤ 4 * L * δ₀ * κ := by
    have h1 : ‖y'‖ ^ 2 - ‖z'‖ ^ 2 = (‖y'‖ - ‖z'‖) * (‖y'‖ + ‖z'‖) := by ring
    rw [h1, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc |‖y'‖ - ‖z'‖| * (‖y'‖ + ‖z'‖)
        ≤ ‖y' - z'‖ * (2 * L + 2 * L) :=
          mul_le_mul (abs_norm_sub_norm_le y' z') (add_le_add hy'_norm hz'_norm) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖y' - z'‖ * (4 * L) := by ring
      _ ≤ (δ₀ * κ) * (4 * L) := mul_le_mul_of_nonneg_right hdist (by positivity : 0 ≤ 4 * L)
      _ = 4 * L * δ₀ * κ := by ring
  have hAB_diff : |‖y‖ ^ 2 - ‖z'‖ ^ 2| ≤ 3 * L * κ := by
    have h1 : ‖y‖ ^ 2 - ‖z'‖ ^ 2 = (‖y‖ - ‖z'‖) * (‖y‖ + ‖z'‖) := by ring
    rw [h1, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have h2 : |‖y‖ - ‖z'‖| ≤ κ := by
      have := abs_norm_sub_norm_le y z'
      rwa [show y - z' = -kw by dsimp [z']; abel, norm_neg] at this
    calc |‖y‖ - ‖z'‖| * (‖y‖ + ‖z'‖)
        ≤ κ * (L + 2 * L) := mul_le_mul h2 (add_le_add hy_norm hz'_norm) (add_nonneg (norm_nonneg _) (norm_nonneg _)) hκ_pos.le
      _ = 3 * L * κ := by ring
  -- Helper: general upper bound on `-betaLat` via `Cert3D.lemma_5_4`
  have hneg_betaLat : -(max 0 (1 - ‖y‖ ^ 2) + max 0 (1 - ‖y'‖ ^ 2) -
        (pairU Cert3D.wSq 1 Cert3D.Phi0 y y' - ((‖y‖ ^ 2 - 1) + (‖y'‖ ^ 2 - 1) - Cert3D.theta0 * κ ^ 2)) ^ 2 /
          (4 * pairU Cert3D.wSq 1 Cert3D.Phi0 y y')) ≤
      20 * (|‖y‖ ^ 2 - 1| + |‖y'‖ ^ 2 - 1|) + 4 * κ ^ 4 / (|‖y‖ ^ 2 - 1| + |‖y'‖ ^ 2 - 1|) := by
    set U' := pairU Cert3D.wSq 1 Cert3D.Phi0 y y'
    set E' := (‖y‖ ^ 2 - 1) + (‖y'‖ ^ 2 - 1) - Cert3D.theta0 * κ ^ 2
    set Sabs := |‖y‖ ^ 2 - 1| + |‖y'‖ ^ 2 - 1|
    have hSpos : 0 < Sabs := by
      have h1 : 0 < |‖y‖ ^ 2 - 1| := abs_pos.mpr (sub_ne_zero.mpr (by rwa [← hW_y]))
      linarith only [h1, abs_nonneg (‖y'‖ ^ 2 - 1)]
    have hU_le : U' ≤ Sabs := by
      have hdef : U' = Sabs - ‖Cert3D.Phi0 y - Cert3D.Phi0 y'‖ ^ 2 := rfl
      linarith only [hdef, sq_nonneg ‖Cert3D.Phi0 y - Cert3D.Phi0 y'‖]
    have hU_ge' : 0.131 * Sabs ≤ U' := hU_ge
    have hUE_abs : |U' - E'| ≤ 2 * Sabs + κ ^ 2 := by
      have h1 : |E'| ≤ Sabs + κ ^ 2 := by
        dsimp [E']
        have ht1 := abs_sub ((‖y‖ ^ 2 - 1) + (‖y'‖ ^ 2 - 1)) (Cert3D.theta0 * κ ^ 2)
        have ht2 := abs_add_le (‖y‖ ^ 2 - 1) (‖y'‖ ^ 2 - 1)
        have hθ1 : |Cert3D.theta0 * κ ^ 2| ≤ κ ^ 2 := by
          rw [abs_of_nonneg (show 0 ≤ Cert3D.theta0 * κ ^ 2 by unfold Cert3D.theta0; positivity)]
          have : Cert3D.theta0 ≤ 1 := by norm_num [Cert3D.theta0]
          nlinarith only [this, sq_nonneg κ]
        linarith only [ht1, ht2, hθ1]
      have h2 := abs_sub U' E'
      have hUabs : |U'| = U' := abs_of_nonneg (by linarith only [hU_ge', hSpos])
      rw [hUabs] at h2
      linarith only [h1, h2, hU_le]
    have hsq : (U' - E') ^ 2 ≤ 8 * Sabs ^ 2 + 2 * κ ^ 4 := by
      have h1 : (U' - E') ^ 2 ≤ (2 * Sabs + κ ^ 2) ^ 2 := by
        rw [← sq_abs (U' - E')]; exact pow_le_pow_left₀ (abs_nonneg _) hUE_abs 2
      nlinarith only [h1, sq_nonneg (2 * Sabs - κ ^ 2)]
    have hdiv : (U' - E') ^ 2 / (4 * U') ≤ (8 * Sabs ^ 2 + 2 * κ ^ 4) / (0.524 * Sabs) := by
      calc (U' - E') ^ 2 / (4 * U')
          ≤ (8 * Sabs ^ 2 + 2 * κ ^ 4) / (4 * U') := div_le_div_of_nonneg_right hsq (by linarith only [hU_ge', hSpos])
        _ ≤ (8 * Sabs ^ 2 + 2 * κ ^ 4) / (0.524 * Sabs) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hU_ge'])
    have hsplit : (8 * Sabs ^ 2 + 2 * κ ^ 4) / (0.524 * Sabs) = (8 / 0.524) * Sabs + (2 / 0.524) * (κ ^ 4 / Sabs) := by
      field_simp [hSpos.ne']
    rw [hsplit] at hdiv
    have hmax0 : 0 ≤ max (0 : ℝ) (1 - ‖y‖ ^ 2) + max 0 (1 - ‖y'‖ ^ 2) := add_nonneg (le_max_left _ _) (le_max_left _ _)
    have h1 : (8 / 0.524) * Sabs ≤ 20 * Sabs := by linarith only [hSpos]
    have h2 : (2 / 0.524) * (κ ^ 4 / Sabs) ≤ 4 * κ ^ 4 / Sabs := by
      have : (2 / 0.524) * (κ ^ 4 / Sabs) ≤ 4 * (κ ^ 4 / Sabs) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith only [this, show 4 * (κ ^ 4 / Sabs) = 4 * κ ^ 4 / Sabs by ring]
    linarith only [hdiv, hmax0, h1, h2]
  have hbeta0_ub : Cert3D.beta0 kw y ≤ |‖y‖ ^ 2 - 1| + |‖z'‖ ^ 2 - 1| := by
    unfold Cert3D.beta0 pairBeta HubbardTexture.negE
    have hU0_nn : 0 ≤ pairU Cert3D.wSq 1 Cert3D.Phi0 y (y + kw) :=
      le_trans (by positivity) (Cert3D.lemma_5_4 y (y + kw))
    have hq_nn : 0 ≤ (pairU Cert3D.wSq 1 Cert3D.Phi0 y (y + kw) -
        pairE Cert3D.theta0 Cert3D.wSq 1 y (y + kw)) ^ 2 / (4 * pairU Cert3D.wSq 1 Cert3D.Phi0 y (y + kw)) :=
      div_nonneg (sq_nonneg _) (by linarith only [hU0_nn])
    have hm1 : max (0 : ℝ) (1 - Cert3D.wSq y) ≤ |‖y‖ ^ 2 - 1| :=
      max_le (abs_nonneg _) (by unfold Cert3D.wSq; linarith only [neg_le_abs (‖y‖ ^ 2 - 1)])
    have hm2 : max (0 : ℝ) (1 - Cert3D.wSq (y + kw)) ≤ |‖z'‖ ^ 2 - 1| :=
      max_le (abs_nonneg _) (by unfold Cert3D.wSq; dsimp [z']; linarith only [neg_le_abs (‖y + kw‖ ^ 2 - 1)])
    linarith only [hq_nn, hm1, hm2]
  -- Dispatch to `err1` (`E_thin1`) or `g2D` (`E_thin2 ∪ E_good`)!
  have herrIn_eq : errIn x = err1 x + g2D (‖y‖ ^ 2, ‖z'‖ ^ 2) := ite_eq_left htL
  rw [herrIn_eq]
  by_cases hthin1 : |W3 n₀ s₀ μ x - 1| ≤ t₀ ∧ |W3 n₀ s₀ μ (x + xK) - 1| ≤ t₀
  · have he1 : err1 x = 50 * t₀ + 4 * κ ^ 4 / (|‖y‖ ^ 2 - 1| + |‖y'‖ ^ 2 - 1|) := by
      dsimp [err1]; rw [ite_eq_left hthin1, hW_y, hW_y']
    have hz'_le : |‖z'‖ ^ 2 - 1| ≤ 3 / 2 * t₀ := by
      have htri := abs_sub_abs_le_abs_sub (‖z'‖ ^ 2 - 1) (‖y'‖ ^ 2 - 1)
      rw [show (‖z'‖ ^ 2 - 1) - (‖y'‖ ^ 2 - 1) = -(‖y'‖ ^ 2 - ‖z'‖ ^ 2) by ring, abs_neg] at htri
      rw [hW_y'] at hthin1
      dsimp [t₀] at hthin1 ⊢; linarith [hthin1.2]
    rw [hW_y, hW_y'] at hthin1
    have hg_nn := hg2D_nn (‖y‖ ^ 2, ‖z'‖ ^ 2)
    linarith [hbeta0_ub, hneg_betaLat, he1, hthin1.1, hthin1.2, hz'_le, hg_nn]
  · have he1_nn := herr1_nn x
    have hyL2 : ‖y‖ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy_norm 2
    by_cases hthin2 : |‖z'‖ ^ 2 - 1| ≤ t₀
    · have hg_eq : g2D (‖y‖ ^ 2, ‖z'‖ ^ 2) = 105 * L * κ + 8 * κ ^ 4 / (|‖y‖ ^ 2 - 1| + t₀) := by
        dsimp [g2D]; rw [ite_eq_left hyL2, ite_eq_left hthin2]
      -- On `E_thin2`, `|‖y‖^2 - 1| + |‖y'‖^2 - 1| > t₀` and `≥ (|‖y‖^2 - 1| + t₀) / 2`!
      have hgt : t₀ < |‖y‖ ^ 2 - 1| + |‖y'‖ ^ 2 - 1| := by
        rw [hW_y, hW_y'] at hthin1
        push Not at hthin1
        by_cases h1 : |‖y‖ ^ 2 - 1| ≤ t₀
        · linarith [hthin1 h1, abs_nonneg (‖y‖ ^ 2 - 1)]
        · linarith [abs_nonneg (‖y'‖ ^ 2 - 1)]
      have hhalf : (|‖y‖ ^ 2 - 1| + t₀) / 2 ≤ |‖y‖ ^ 2 - 1| + |‖y'‖ ^ 2 - 1| := by
        by_cases h1 : |‖y‖ ^ 2 - 1| ≤ t₀ <;> linarith [abs_nonneg (‖y'‖ ^ 2 - 1)]
      have hinv_le : 4 * κ ^ 4 / (|‖y‖ ^ 2 - 1| + |‖y'‖ ^ 2 - 1|) ≤ 8 * κ ^ 4 / (|‖y‖ ^ 2 - 1| + t₀) := by
        have hden_ne : |‖y‖ ^ 2 - 1| + t₀ ≠ 0 := by linarith only [ht₀_pos, abs_nonneg (‖y‖ ^ 2 - 1)]
        calc 4 * κ ^ 4 / (|‖y‖ ^ 2 - 1| + |‖y'‖ ^ 2 - 1|)
            ≤ 4 * κ ^ 4 / ((|‖y‖ ^ 2 - 1| + t₀) / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
          _ = 8 * κ ^ 4 / (|‖y‖ ^ 2 - 1| + t₀) := by field_simp [hden_ne]; ring
      have ha_le : |‖y‖ ^ 2 - 1| ≤ 4 * L * κ := by
        have htri := abs_add_le (‖y‖ ^ 2 - ‖z'‖ ^ 2) (‖z'‖ ^ 2 - 1)
        rw [show (‖y‖ ^ 2 - ‖z'‖ ^ 2) + (‖z'‖ ^ 2 - 1) = ‖y‖ ^ 2 - 1 by ring] at htri
        have htL : t₀ ≤ L * κ := by
          dsimp [t₀]
          have h8δ : 8 * δ₀ ≤ 1 := by
            have h1 := hδ1; rw [le_div_iff₀ (by positivity)] at h1
            have hL2 : (8 : ℝ) ≤ 100 * L ^ 2 := by nlinarith only [hL10]
            nlinarith only [h1, hL2, hδ0]
          nlinarith only [h8δ, mul_pos hLpos hκ_pos]
        linarith only [htri, hAB_diff, hthin2, htL]
      have hb'_le : |‖y'‖ ^ 2 - 1| ≤ 3 / 2 * t₀ := by
        have htri := abs_sub_abs_le_abs_sub (‖y'‖ ^ 2 - 1) (‖z'‖ ^ 2 - 1)
        rw [show (‖y'‖ ^ 2 - 1) - (‖z'‖ ^ 2 - 1) = ‖y'‖ ^ 2 - ‖z'‖ ^ 2 by ring] at htri
        have hhalf_t : 4 * L * δ₀ * κ = t₀ / 2 := by dsimp [t₀]; ring
        linarith only [htri, hsq_diff, hthin2, hhalf_t]
      have ht_small : t₀ ≤ L * κ / 2 := by
        dsimp [t₀]
        have h16δ : 16 * δ₀ ≤ 1 := by
          have h1 := hδ1; rw [le_div_iff₀ (by positivity)] at h1
          have hL2 : (16 : ℝ) ≤ 100 * L ^ 2 := by nlinarith only [hL10]
          nlinarith only [h1, hL2, hδ0]
        nlinarith only [h16δ, mul_pos hLpos hκ_pos]
      linarith only [hbeta0_ub, hneg_betaLat, hinv_le, ha_le, hb'_le, hthin2, ht_small, hg_eq, he1_nn, mul_pos hLpos hκ_pos]
    · -- `E_good`: `t₀ < |‖z'‖^2 - 1|`!
      push Not at hthin2
      have hgood := pointwise_good_beta_diff hL10 hκ_pos hκ_leL hδ0 hδ1 rfl rfl
        hy_norm hy'_norm hz'_norm hdist hsq_diff hAB_diff hthin2
      have hg_eq : g2D (‖y‖ ^ 2, ‖z'‖ ^ 2) =
          if |‖z'‖ ^ 2 - 1| ≤ 4 * L * κ then
            10 ^ 6 * L ^ 3 * δ₀ * κ ^ 2 / |‖z'‖ ^ 2 - 1| +
              10 ^ 4 * L ^ 2 * δ₀ * κ ^ 5 / ((|‖y‖ ^ 2 - 1| + |‖z'‖ ^ 2 - 1|) ^ (3 / 2 : ℝ) * Real.sqrt |‖z'‖ ^ 2 - 1|)
          else
            2 * 10 ^ 10 * L ^ 10 * δ₀ * κ ^ 4 / |‖z'‖ ^ 2 - 1| ^ 3 := by
        dsimp [g2D]; rw [ite_eq_left hyL2, ite_eq_right (not_le.mpr hthin2)]
      linarith [hgood, hg_eq, he1_nn]

private lemma measurable_T1' (n₀ s₀ : ℕ) (μ : ℝ) : Measurable (T1' n₀ s₀ μ) := by
  unfold T1'
  have hw1' : Measurable (w1' n₀ s₀ μ) := by
    unfold w1' HubbardTexture.scaleAvg
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (Finset.measurable_sum _ fun s _ => ?_))
    fun_prop
  exact Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
    (hw1'.div ((continuous_T1 n₀ s₀ μ).measurable.const_mul 2))

private lemma measurable_beta0 (kw : Mom 3) : Measurable (Cert3D.beta0 kw) := by
  have hxi : Measurable Cert3D.xi := by
    unfold Cert3D.xi
    exact Measurable.ite (measurableSet_le measurable_const measurable_id) (by fun_prop) (by fun_prop)
  have hPhi0 : Measurable Cert3D.Phi0 := by
    unfold Cert3D.Phi0
    exact ((hxi.comp measurable_norm).div measurable_norm).smul measurable_id
  have hw : Measurable (Cert3D.wSq (d := 3)) := (continuous_norm.pow 2).measurable
  have hsh : Measurable (fun p : Mom 3 => p + kw) := measurable_id.add_const kw
  unfold Cert3D.beta0 pairBeta HubbardTexture.negE pairU pairE
  have hU : Measurable fun p : Mom 3 =>
      |Cert3D.wSq p - 1| + |Cert3D.wSq (p + kw) - 1| - ‖Cert3D.Phi0 p - Cert3D.Phi0 (p + kw)‖ ^ 2 :=
    (((hw.sub measurable_const).abs).add (((hw.comp hsh).sub measurable_const).abs)).sub
      (((hPhi0.sub (hPhi0.comp hsh)).norm).pow_const 2)
  have hE : Measurable fun p : Mom 3 =>
      (Cert3D.wSq p - 1) + (Cert3D.wSq (p + kw) - 1) - Cert3D.theta0 * Cert3D.wSq (p - (p + kw)) :=
    ((hw.sub measurable_const).add ((hw.comp hsh).sub measurable_const)).sub
      (measurable_const.mul (hw.comp (measurable_id.sub hsh)))
  exact ((measurable_const.max (measurable_const.sub hw)).add
    (measurable_const.max (measurable_const.sub (hw.comp hsh)))).sub
    (((hU.sub hE).pow_const 2).div (hU.const_mul 4))

set_option maxHeartbeats 600000 in
/-- Small and moderate `K` lower bound (`0 < ‖tx μ K‖ ≤ S`). -/
private lemma pairJ_small_moderate_K_3D {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀)
    {μ η R₀ S L Rcut c_cont : ℝ} (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 < η)
    (hc_cont : 0 < c_cont)
    (hprop55 : ∀ k : Mom 3, k ≠ 0 →
      Integrable (Cert3D.beta0 k) (momMeasure 3) ∧
      2 * c_cont * min (‖k‖ ^ 2) 1 ≤ ∫ p : Mom 3, Cert3D.beta0 k p ∂momMeasure 3)
    (hR₀ : 10 ≤ R₀) (hS : 1 ≤ S) (hL : max (2 * S) (S + R₀) ≤ L) (hRcut : Rcut = 2 * L)
    (hη5L : η * (5 * L) ≤ 1 / 2)
    (hηS : 12 * η * Rcut ^ 2 ≤ 0.2)
    (hηL4 : 1200 * η ^ 2 * L ^ 4 ≤ 1)
    (hL_out : 10 ^ 9 * S ^ 2 / L ^ 5 ≤ c_cont / 8)
    (hη_out : 10 ^ 6 * η ^ 2 * L ^ 2 * ballVol (5 * L) * S ^ 2 ≤ c_cont / 8)
    (hη_in : 2 * 10 ^ 12 * L ^ 10 * η * S ^ 2 ≤ c_cont / 8)
    (hη_jac : 40 * η ^ 2 * L ^ 2 ≤ c_cont / 8)
    (hBox : 6 * L < Real.pi / Real.sqrt μ)
    (h300 : ∀ t : TorMom 3, R₀ ≤ ‖tx μ t‖ → 300 ≤ wS n₀ s₀ μ t)
    {K : TorMom 3} (hK0 : tx μ K ≠ 0) (hKS : ‖tx μ K‖ ≤ S) :
    ((c_cont / 2 * μ ^ (3 / 2 : ℝ) * min (‖tx μ K‖ ^ 2) 1 : ℝ) : EReal) ≤
      pairJ volume Cert3D.theta0 (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) K := by
  have h2S : 2 * S ≤ L := (le_max_left _ _).trans hL
  have hSR₀ : S + R₀ ≤ L := (le_max_right _ _).trans hL
  have hL10 : 10 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  set xK := tx μ K
  set kw := Tmap n₀ s₀ μ xK
  have hxK_pos : 0 < ‖xK‖ := norm_pos_iff.mpr hK0
  have hηL : η * L ≤ 1 / 2 := by linarith [mul_pos hη0 hLpos]
  have hη2L : η * (2 * L) ≤ 1 / 2 := by linarith [mul_pos hη0 hLpos]
  have hL2_le_L4 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith only [hL10] : (1 : ℝ) ≤ L) (by norm_num : 2 ≤ 4)
  have hη2L2_small : η ^ 2 * L ^ 2 ≤ 1 / 1200 := by
    have h1 : η ^ 2 * L ^ 2 ≤ η ^ 2 * L ^ 4 := mul_le_mul_of_nonneg_left hL2_le_L4 (sq_nonneg η)
    linarith only [h1, hηL4]
  have hkw_ge : (7 / 8 : ℝ) * ‖xK‖ ≤ ‖kw‖ := by
    have hT0 : Tmap n₀ s₀ μ 0 = 0 := Tmap_zero n₀ s₀ μ
    have hsub := norm_Tmap_sub_sub hn hs hμ hη hη0.le hLpos.le hηL (by linarith : ‖xK‖ ≤ L) (by rw [norm_zero]; positivity)
    rw [hT0, sub_zero, sub_zero] at hsub
    have h1 := norm_sub_norm_le xK kw
    rw [norm_sub_rev] at h1
    nlinarith only [hsub, h1, hη2L2_small, norm_nonneg xK]
  have hkw_le : ‖kw‖ ≤ ‖xK‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg xK)
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun a _ => ?_
    change T1 n₀ s₀ μ (xK a) ^ 2 ≤ xK a ^ 2
    rw [T1_sq n₀ s₀ μ (xK a)]; exact w1_le_sq hn hs hμ (xK a)
  have hkw_ne0 : kw ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  -- Obtain outer and inner error functions
  obtain ⟨errOut, herrOut_int, herrOut_supp, herrOut_pt, herrOut_bd⟩ :=
    outer_error_small_moderate_K hn hs hμ hη hη0 hR₀ hS hL hRcut hη5L hηS hBox h300 hKS
  obtain ⟨errIn, herrIn_int, herrIn_supp, herrIn_pt, herrIn_bd⟩ :=
    inner_error_small_moderate_K hn hs hμ hη hη0 hS (max_le h2S hL10) hRcut hηL4 (by linarith) hK0 hKS
  -- Main integrand `gMain x := if ‖x‖ ≤ L then Cert3D.beta0 kw (Tmap x) else 0`
  let gMain : Mom 3 → ℝ := fun x => if ‖x‖ ≤ L then Cert3D.beta0 kw (Tmap n₀ s₀ μ x) else 0
  obtain ⟨hbeta0_int, hbeta0_lb⟩ := hprop55 kw hkw_ne0
  let C_L : Set (Mom 3) := {x : Mom 3 | ∀ a : Fin 3, x a ∈ Set.Icc (-L) L}
  have hCL_meas : MeasurableSet C_L := by
    have : C_L = ⋂ a : Fin 3, (fun x : Mom 3 => x a) ⁻¹' Set.Icc (-L) L := by ext x; simp [C_L]
    rw [this]; exact MeasurableSet.iInter fun a => (PiLp.continuous_apply 2 _ a).measurable measurableSet_Icc
  have hjac_bounds : ∀ x ∈ C_L, 1 - 2 * η ^ 2 * L ^ 2 ≤ ∏ a : Fin 3, T1' n₀ s₀ μ (x a) ∧
      ∏ a : Fin 3, T1' n₀ s₀ μ (x a) ≤ 1 + 2 * η ^ 2 * L ^ 2 := fun x hx => by
    have hη2L2 : η ^ 2 * L ^ 2 ≤ 1 / 100 := by linarith only [hη2L2_small]
    have hfac : ∀ a : Fin 3, 1 - η ^ 2 * L ^ 2 / 3 ≤ T1' n₀ s₀ μ (x a) ∧
        T1' n₀ s₀ μ (x a) ≤ 1 + η ^ 2 * L ^ 2 / 3 := fun a => by
      have h1 := abs_T1'_sub hn hs hμ hη hη0.le hηL (abs_le.mpr (hx a))
      have hx2 : x a ^ 2 ≤ L ^ 2 := by rw [← sq_abs (x a)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hx a)) 2
      have hle := abs_le.mp h1
      have hdiff : η ^ 2 * x a ^ 2 ≤ η ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left hx2 (sq_nonneg η)
      constructor <;> linarith only [hle.1, hle.2, hdiff]
    rw [Fin.prod_univ_three]
    have h0 := hfac 0; have h1 := hfac 1; have h2 := hfac 2
    set u := η ^ 2 * L ^ 2
    have hu0 : 0 ≤ u := by positivity
    have hlow : (1 - u / 3) ^ 3 ≤ T1' n₀ s₀ μ (x 0) * T1' n₀ s₀ μ (x 1) * T1' n₀ s₀ μ (x 2) := by
      have h01 : (1 - u / 3) ^ 2 ≤ T1' n₀ s₀ μ (x 0) * T1' n₀ s₀ μ (x 1) := by
        have := mul_le_mul h0.1 h1.1 (by linarith only [hη2L2]) (by linarith only [h0.1, hη2L2])
        linarith only [this, show (1 - u / 3) ^ 2 = (1 - u / 3) * (1 - u / 3) by ring]
      have h012 := mul_le_mul h01 h2.1 (by linarith only [hη2L2]) (by nlinarith only [h01, sq_nonneg (1 - u / 3)])
      linarith only [h012, show (1 - u / 3) ^ 3 = (1 - u / 3) ^ 2 * (1 - u / 3) by ring]
    have hhi : T1' n₀ s₀ μ (x 0) * T1' n₀ s₀ μ (x 1) * T1' n₀ s₀ μ (x 2) ≤ (1 + u / 3) ^ 3 := by
      have h01 : T1' n₀ s₀ μ (x 0) * T1' n₀ s₀ μ (x 1) ≤ (1 + u / 3) ^ 2 := by
        have := mul_le_mul h0.2 h1.2 (by linarith only [h1.1, hη2L2]) (by linarith only [hu0])
        linarith only [this, show (1 + u / 3) ^ 2 = (1 + u / 3) * (1 + u / 3) by ring]
      have h012 := mul_le_mul h01 h2.2 (by linarith only [h2.1, hη2L2]) (by nlinarith only [hu0, sq_nonneg (1 + u / 3)])
      linarith only [h012, show (1 + u / 3) ^ 3 = (1 + u / 3) ^ 2 * (1 + u / 3) by ring]
    have hu2 : u ^ 2 ≤ u / 100 := by nlinarith only [hu0, hη2L2]
    have hu3 : u ^ 3 ≤ u / 100 := by nlinarith only [hu0, hη2L2, hu2]
    have h1 : 1 - 2 * u ≤ T1' n₀ s₀ μ (x 0) * T1' n₀ s₀ μ (x 1) * T1' n₀ s₀ μ (x 2) := by
      linarith only [hlow, hu0, hu2, hu3, sq_nonneg u, show (1 - u / 3) ^ 3 = 1 - u + u ^ 2 / 3 - u ^ 3 / 27 by ring]
    have h2 : T1' n₀ s₀ μ (x 0) * T1' n₀ s₀ μ (x 1) * T1' n₀ s₀ μ (x 2) ≤ 1 + 2 * u := by
      linarith only [hhi, hu0, hu2, hu3, sq_nonneg u, show (1 + u / 3) ^ 3 = 1 + u + u ^ 2 / 3 + u ^ 3 / 27 by ring]
    exact ⟨(le_of_eq (by dsimp [u]; ring)).trans h1, h2.trans (le_of_eq (by dsimp [u]; ring))⟩
  -- Prove `{y : Mom 3 | ‖y‖ ≤ 3 / 4 * L} ⊆ Tmap '' {x | ‖x‖ ≤ L}`, so `Cert3D.beta0 kw y ≤ 0` outside `Tmap '' B_L`!
  let B_L : Set (Mom 3) := {x : Mom 3 | ‖x‖ ≤ L}
  have hBL_sub_CL : B_L ⊆ C_L := fun x hx a =>
    abs_le.mp ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x a : |x a| ≤ ‖x‖).trans hx)
  have hTmap_inj : Set.InjOn (Tmap n₀ s₀ μ) C_L := fun x hx y hy hxy => by
    have hsm := T1_strictMonoOn hn hs hμ hη hη0.le hLpos.le hηL
    ext a
    exact hsm.injOn (hx a) (hy a) (congrArg (fun v : Mom 3 => v a) hxy)
  have hTB_meas : MeasurableSet (Tmap n₀ s₀ μ '' B_L) := by
    have hcomp : IsCompact B_L := by
      have : B_L = Metric.closedBall (0 : Mom 3) L := by ext x; simp [B_L, Metric.mem_closedBall, dist_zero_right]
      rw [this]; exact isCompact_closedBall 0 L
    exact (hcomp.image (continuous_Tmap n₀ s₀ μ)).isClosed.measurableSet
  have hbeta0_out_nonpos : ∀ y : Mom 3, y ∉ Tmap n₀ s₀ μ '' B_L → Cert3D.beta0 kw y ≤ 0 := by
    intro y hy
    have hy_gt : 3 / 4 * L < ‖y‖ := by
      by_contra hle; push Not at hle
      -- By IVT on `T1` on `[-L, L]`, find `x ∈ C_L` with `Tmap x = y`
      have hT1_ge : 3 / 4 * L ≤ T1 n₀ s₀ μ L := by
        have h1 := abs_T1_sub hn hs hμ hη hη0.le hηL (show |L| ≤ L by rw [abs_of_pos hLpos])
        have hη2 : η ^ 2 * L ^ 2 ≤ 1 / 12 := by linarith only [hη2L2_small]
        have h2 := (abs_le.mp h1).1
        have h3 : η ^ 2 / 12 * |L| ^ 3 = (η ^ 2 * L ^ 2) / 12 * L := by rw [abs_of_pos hLpos]; ring
        rw [h3] at h2; nlinarith only [h2, hη2, hLpos]
      have hT1_neg : T1 n₀ s₀ μ (-L) ≤ -(3 / 4 * L) := by
        have h1 := abs_T1_sub hn hs hμ hη hη0.le hηL (show |-L| ≤ L by rw [abs_neg, abs_of_pos hLpos])
        have hη2 : η ^ 2 * L ^ 2 ≤ 1 / 12 := by linarith only [hη2L2_small]
        have h2 := (abs_le.mp h1).2
        have h3 : η ^ 2 / 12 * |-L| ^ 3 = (η ^ 2 * L ^ 2) / 12 * L := by rw [abs_neg, abs_of_pos hLpos]; ring
        rw [h3] at h2; nlinarith only [h2, hη2, hLpos]
      have hcoord : ∀ a : Fin 3, ∃ u ∈ Set.Icc (-L) L, T1 n₀ s₀ μ u = y a := fun a => by
        have hya : |y a| ≤ 3 / 4 * L :=
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y a : |y a| ≤ ‖y‖).trans hle
        have hmem : y a ∈ Set.Icc (T1 n₀ s₀ μ (-L)) (T1 n₀ s₀ μ L) :=
          ⟨by linarith [(abs_le.mp hya).1], by linarith [(abs_le.mp hya).2]⟩
        exact intermediate_value_Icc (by linarith) (continuous_T1 n₀ s₀ μ).continuousOn hmem
      choose ux hux_mem hux_eq using hcoord
      let x : Mom 3 := WithLp.toLp 2 ux
      have hx_eq : Tmap n₀ s₀ μ x = y := by ext a; exact hux_eq a
      have hx_2L : ‖x‖ ≤ 2 * L := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have hsq : ∀ a : Fin 3, x a ^ 2 ≤ L ^ 2 := fun a => by
          change ux a ^ 2 ≤ L ^ 2
          rw [← sq_abs (ux a)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hux_mem a)) 2
        nlinarith [hsq 0, hsq 1, hsq 2]
      have hx_L : ‖x‖ ≤ L := by
        have hge := norm_Tmap_ge_half hn hs hμ hη hη0.le hη2L hx_2L
        rw [hx_eq] at hge; linarith
      exact hy ⟨x, hx_L, hx_eq⟩
    have hy1 : 1 ≤ ‖y‖ := by linarith
    have hykw1 : 1 ≤ ‖y + kw‖ := by
      have htri := norm_sub_norm_le (y + kw) kw
      rw [add_sub_cancel_right] at htri
      have h1 : ‖y‖ - ‖kw‖ ≤ ‖y + kw‖ := by
        have := norm_add_le (y + kw) (-kw)
        rw [add_neg_cancel_right, norm_neg] at this; linarith
      linarith
    exact beta0_nonpos_348 kw y hy1 hykw1
  -- Change-of-variables helper on `B_L` for any nonnegative measurable `F : Mom 3 → ℝ`!
  have hcov_BL : ∀ (F : Mom 3 → ℝ), Measurable F → (∀ y, 0 ≤ F y) →
      (∫⁻ x : Mom 3, if ‖x‖ ≤ L then ENNReal.ofReal ((∏ a : Fin 3, T1' n₀ s₀ μ (x a)) * F (Tmap n₀ s₀ μ x)) else 0) =
        ∫⁻ y in Tmap n₀ s₀ μ '' B_L, ENNReal.ofReal (F y) := fun F hFm hF0 => by
    let F_ind : Mom 3 → ℝ≥0∞ := (Tmap n₀ s₀ μ '' B_L).indicator (fun y => ENNReal.ofReal (F y))
    have hcov := lintegral_Tmap_cube hn hs hμ hη hη0.le hLpos.le hηL F_ind
      ((ENNReal.measurable_ofReal.comp hFm).indicator hTB_meas)
    have hEq_lhs : (∫⁻ x : Mom 3, if ‖x‖ ≤ L then ENNReal.ofReal ((∏ a : Fin 3, T1' n₀ s₀ μ (x a)) * F (Tmap n₀ s₀ μ x)) else 0) =
        ∫⁻ x in C_L, ENNReal.ofReal (∏ a : Fin 3, T1' n₀ s₀ μ (x a)) * F_ind (Tmap n₀ s₀ μ x) := by
      rw [← lintegral_indicator hCL_meas]
      refine lintegral_congr fun x => ?_
      by_cases hxB : ‖x‖ ≤ L
      · have hxC : x ∈ C_L := hBL_sub_CL hxB
        have hTmem : Tmap n₀ s₀ μ x ∈ Tmap n₀ s₀ μ '' B_L := ⟨x, hxB, rfl⟩
        have hJ0 : 0 ≤ ∏ a : Fin 3, T1' n₀ s₀ μ (x a) := by
          linarith only [(hjac_bounds x hxC).1, hη2L2_small]
        rw [ite_eq_left hxB, Set.indicator_of_mem hxC]; dsimp only [F_ind]
        rw [Set.indicator_of_mem hTmem, ENNReal.ofReal_mul hJ0]
      · rw [ite_eq_right hxB]
        by_cases hxC : x ∈ C_L
        · rw [Set.indicator_of_mem hxC]
          have hTnot : Tmap n₀ s₀ μ x ∉ Tmap n₀ s₀ μ '' B_L := by
            rintro ⟨z, hzB, hzeq⟩
            have hzx := hTmap_inj (hBL_sub_CL hzB) hxC hzeq
            subst hzx; exact hxB hzB
          dsimp only [F_ind]; rw [Set.indicator_of_notMem hTnot, mul_zero]
        · rw [Set.indicator_of_notMem hxC]
    rw [hEq_lhs, ← hcov]
    have hsub : Tmap n₀ s₀ μ '' B_L ⊆ Tmap n₀ s₀ μ '' C_L := Set.image_mono hBL_sub_CL
    have hTC_meas : MeasurableSet (Tmap n₀ s₀ μ '' C_L) := by
      have hCL_closed : IsClosed C_L := by
        have : C_L = ⋂ a : Fin 3, (fun x : Mom 3 => x a) ⁻¹' Set.Icc (-L) L := by ext x; simp [C_L]
        rw [this]; exact isClosed_iInter fun a => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ a)
      have hCL_sub : C_L ⊆ Metric.closedBall (0 : Mom 3) (2 * L) := fun x hx => by
        rw [Metric.mem_closedBall, dist_zero_right]
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have hsq : ∀ a : Fin 3, x a ^ 2 ≤ L ^ 2 := fun a => by
          rw [← sq_abs (x a)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hx a)) 2
        nlinarith only [hsq 0, hsq 1, hsq 2, sq_nonneg L]
      have hcomp : IsCompact C_L := (isCompact_closedBall (0 : Mom 3) (2 * L)).of_isClosed_subset hCL_closed hCL_sub
      exact (hcomp.image (continuous_Tmap n₀ s₀ μ)).isClosed.measurableSet
    rw [← lintegral_indicator hTC_meas, ← lintegral_indicator hTB_meas]
    refine lintegral_congr fun y => ?_
    dsimp only [F_ind]
    by_cases hy : y ∈ Tmap n₀ s₀ μ '' B_L
    · rw [Set.indicator_of_mem (hsub hy), Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]; by_cases hyC : y ∈ Tmap n₀ s₀ μ '' C_L
      · rw [Set.indicator_of_mem hyC, Set.indicator_of_notMem hy]
      · rw [Set.indicator_of_notMem hyC]
  -- Measurability and integrability of `gMain` and Jacobian decomposition
  have hbeta0_meas : Measurable (Cert3D.beta0 kw) := measurable_beta0 kw
  have hgMain_meas : Measurable gMain :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const) (hbeta0_meas.comp (continuous_Tmap n₀ s₀ μ).measurable) measurable_const
  have hJac_meas : Measurable fun x : Mom 3 => ∏ a : Fin 3, T1' n₀ s₀ μ (x a) :=
    Finset.measurable_prod _ fun a _ =>
      ((measurable_T1' n₀ s₀ μ).comp (PiLp.continuous_apply 2 _ a).measurable)
  have hbeta0_vol_int : Integrable (Cert3D.beta0 kw) (volume : Measure (Mom 3)) :=
    (integrable_smul_measure (ENNReal.ofReal_pos.mpr (by positivity : 0 < ((2 * Real.pi) ^ 3)⁻¹)).ne' ENNReal.ofReal_ne_top).mp hbeta0_int
  -- Helper: convert `lintegral` on `volume` to `momMeasure 3` integral for nonnegative integrable functions
  have h_to_vol : ∀ (F : Mom 3 → ℝ), Measurable F → (∀ x, 0 ≤ F x) →
      (∫⁻ x : Mom 3, ENNReal.ofReal (F x)) ≠ ⊤ →
      Integrable F (momMeasure 3) ∧
        ∫ x : Mom 3, F x ∂momMeasure 3 = ((2 * Real.pi) ^ 3)⁻¹ * (∫⁻ x : Mom 3, ENNReal.ofReal (F x)).toReal := by
    intro F hFm hF0 hfin
    have hFv : Integrable F (volume : Measure (Mom 3)) := by
      refine ⟨hFm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hF0)]
      exact lt_top_iff_ne_top.mpr hfin
    refine ⟨hFv.smul_measure ENNReal.ofReal_ne_top, ?_⟩
    unfold momMeasure
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hF0) hFm.aestronglyMeasurable]
  have hfin_abs : ∫⁻ y : Mom 3, ENNReal.ofReal |Cert3D.beta0 kw y| ≠ ⊤ := by
    have hlt := hbeta0_vol_int.2
    have heq : (fun y : Mom 3 => ENNReal.ofReal |Cert3D.beta0 kw y|) = fun y => ‖Cert3D.beta0 kw y‖ₑ := by
      ext y; exact (Real.enorm_eq_ofReal_abs _).symm
    rw [heq]; exact ne_of_lt hlt
  -- Integrability & lower bound for `gMain`
  let gJacPos : Mom 3 → ℝ := fun x => if ‖x‖ ≤ L then (∏ a : Fin 3, T1' n₀ s₀ μ (x a)) * max 0 (Cert3D.beta0 kw (Tmap n₀ s₀ μ x)) else 0
  let gJacNeg : Mom 3 → ℝ := fun x => if ‖x‖ ≤ L then (∏ a : Fin 3, T1' n₀ s₀ μ (x a)) * max 0 (-Cert3D.beta0 kw (Tmap n₀ s₀ μ x)) else 0
  let gJacAbs : Mom 3 → ℝ := fun x => if ‖x‖ ≤ L then (∏ a : Fin 3, T1' n₀ s₀ μ (x a)) * |Cert3D.beta0 kw (Tmap n₀ s₀ μ x)| else 0
  have hJnn : ∀ x : Mom 3, ‖x‖ ≤ L → 1 / 2 ≤ ∏ a : Fin 3, T1' n₀ s₀ μ (x a) := fun x hx => by
    have h1 := (hjac_bounds x (hBL_sub_CL hx)).1
    linarith only [h1, hη2L2_small]
  have hcov_pos := hcov_BL (fun y => max 0 (Cert3D.beta0 kw y)) (measurable_const.max hbeta0_meas) (fun _ => le_max_left _ _)
  have hcov_neg := hcov_BL (fun y => max 0 (-Cert3D.beta0 kw y)) (measurable_const.max hbeta0_meas.neg) (fun _ => le_max_left _ _)
  have hcov_abs := hcov_BL (fun y => |Cert3D.beta0 kw y|) hbeta0_meas.abs (fun _ => abs_nonneg _)
  have hpos_full : (∫⁻ y in Tmap n₀ s₀ μ '' B_L, ENNReal.ofReal (max 0 (Cert3D.beta0 kw y))) =
      ∫⁻ y : Mom 3, ENNReal.ofReal (max 0 (Cert3D.beta0 kw y)) := by
    rw [← lintegral_indicator hTB_meas]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ Tmap n₀ s₀ μ '' B_L
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, max_eq_left (hbeta0_out_nonpos y hy), ENNReal.ofReal_zero]
  have hfin_pos : (∫⁻ y : Mom 3, ENNReal.ofReal (max 0 (Cert3D.beta0 kw y))) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_abs (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (max_le (abs_nonneg _) (le_abs_self _)))
  have hfin_neg : (∫⁻ y : Mom 3, ENNReal.ofReal (max 0 (-Cert3D.beta0 kw y))) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_abs (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (max_le (abs_nonneg _) (neg_le_abs _)))
  have hm_gp : Measurable gJacPos :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const)
      (hJac_meas.mul (measurable_const.max (hbeta0_meas.comp (continuous_Tmap n₀ s₀ μ).measurable))) measurable_const
  have hm_gn : Measurable gJacNeg :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const)
      (hJac_meas.mul (measurable_const.max (hbeta0_meas.comp (continuous_Tmap n₀ s₀ μ).measurable).neg)) measurable_const
  have hm_ga : Measurable gJacAbs :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const)
      (hJac_meas.mul (hbeta0_meas.comp (continuous_Tmap n₀ s₀ μ).measurable).abs) measurable_const
  have hgp_nn : ∀ x, 0 ≤ gJacPos x := fun x => by dsimp [gJacPos]; split_ifs with h; exact mul_nonneg (by linarith [hJnn x h]) (le_max_left _ _); rfl
  have hgn_nn : ∀ x, 0 ≤ gJacNeg x := fun x => by dsimp [gJacNeg]; split_ifs with h; exact mul_nonneg (by linarith [hJnn x h]) (le_max_left _ _); rfl
  have hga_nn : ∀ x, 0 ≤ gJacAbs x := fun x => by dsimp [gJacAbs]; split_ifs with h; exact mul_nonneg (by linarith [hJnn x h]) (abs_nonneg _); rfl
  have hgp_eq : (∫⁻ x : Mom 3, ENNReal.ofReal (gJacPos x)) = ∫⁻ y : Mom 3, ENNReal.ofReal (max 0 (Cert3D.beta0 kw y)) := by
    have : (fun x : Mom 3 => ENNReal.ofReal (gJacPos x)) =
        fun x => if ‖x‖ ≤ L then ENNReal.ofReal ((∏ a : Fin 3, T1' n₀ s₀ μ (x a)) * max 0 (Cert3D.beta0 kw (Tmap n₀ s₀ μ x))) else 0 := by
      funext x; dsimp [gJacPos]; split_ifs <;> simp
    rw [this, hcov_pos, hpos_full]
  have hgn_le : (∫⁻ x : Mom 3, ENNReal.ofReal (gJacNeg x)) ≤ ∫⁻ y : Mom 3, ENNReal.ofReal (max 0 (-Cert3D.beta0 kw y)) := by
    have : (fun x : Mom 3 => ENNReal.ofReal (gJacNeg x)) =
        fun x => if ‖x‖ ≤ L then ENNReal.ofReal ((∏ a : Fin 3, T1' n₀ s₀ μ (x a)) * max 0 (-Cert3D.beta0 kw (Tmap n₀ s₀ μ x))) else 0 := by
      funext x; dsimp [gJacNeg]; split_ifs <;> simp
    rw [this, hcov_neg]; exact setLIntegral_le_lintegral _ _
  have hga_le : (∫⁻ x : Mom 3, ENNReal.ofReal (gJacAbs x)) ≤ ∫⁻ y : Mom 3, ENNReal.ofReal |Cert3D.beta0 kw y| := by
    have : (fun x : Mom 3 => ENNReal.ofReal (gJacAbs x)) =
        fun x => if ‖x‖ ≤ L then ENNReal.ofReal ((∏ a : Fin 3, T1' n₀ s₀ μ (x a)) * |Cert3D.beta0 kw (Tmap n₀ s₀ μ x)|) else 0 := by
      funext x; dsimp [gJacAbs]; split_ifs <;> simp
    rw [this, hcov_abs]; exact setLIntegral_le_lintegral _ _
  obtain ⟨hgp_int, hgp_val⟩ := h_to_vol gJacPos hm_gp hgp_nn (by rw [hgp_eq]; exact hfin_pos)
  obtain ⟨hgn_int, hgn_val⟩ := h_to_vol gJacNeg hm_gn hgn_nn (ne_top_of_le_ne_top hfin_neg hgn_le)
  obtain ⟨hga_int, hga_val⟩ := h_to_vol gJacAbs hm_ga hga_nn (ne_top_of_le_ne_top hfin_abs hga_le)
  obtain ⟨hbp_int, hbp_val⟩ := h_to_vol (fun y => max 0 (Cert3D.beta0 kw y)) (measurable_const.max hbeta0_meas) (fun _ => le_max_left _ _) hfin_pos
  obtain ⟨hbn_int, hbn_val⟩ := h_to_vol (fun y => max 0 (-Cert3D.beta0 kw y)) (measurable_const.max hbeta0_meas.neg) (fun _ => le_max_left _ _) hfin_neg
  obtain ⟨hba_int, hba_val⟩ := h_to_vol (fun y => |Cert3D.beta0 kw y|) hbeta0_meas.abs (fun _ => abs_nonneg _) hfin_abs
  -- `gMain` is integrable (`|gMain x| ≤ 2 * gJacAbs x`)!
  have hgMain_int : Integrable gMain (momMeasure 3) := by
    refine (hga_int.const_mul 2).mono' hgMain_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    dsimp [gMain, gJacAbs]; by_cases hx : ‖x‖ ≤ L
    · rw [ite_eq_left hx, ite_eq_left hx]
      have hJ := hJnn x hx
      nlinarith only [hJ, abs_nonneg (Cert3D.beta0 kw (Tmap n₀ s₀ μ x))]
    · rw [ite_eq_right hx, ite_eq_right hx]; simp
  -- Lower bound `∫ gMain ∂momMeasure 3`:
  have hgMain_pt : ∀ x : Mom 3, gJacPos x - gJacNeg x - (4 * η ^ 2 * L ^ 2) * gJacAbs x ≤ gMain x := fun x => by
    dsimp only [gJacPos, gJacNeg, gJacAbs, gMain]
    by_cases hx : ‖x‖ ≤ L
    · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx, ite_eq_left hx]
      set J := ∏ a : Fin 3, T1' n₀ s₀ μ (x a)
      set v := Cert3D.beta0 kw (Tmap n₀ s₀ μ x)
      have hsplit : max 0 v - max 0 (-v) = v := by rcases le_total 0 v with h | h <;> simp [max_eq_right, max_eq_left, h]
      have hJ1 : |1 - J| ≤ 2 * η ^ 2 * L ^ 2 := by
        have hb := hjac_bounds x (hBL_sub_CL hx); rw [abs_le]; constructor <;> linarith only [hb.1, hb.2]
      have hJhalf : 1 / 2 ≤ J := hJnn x hx
      have hdiff : |(1 - J) * v| ≤ (4 * η ^ 2 * L ^ 2) * (J * |v|) := by
        rw [abs_mul]
        have h1 : |1 - J| ≤ 4 * η ^ 2 * L ^ 2 * J := by nlinarith only [hJ1, hJhalf, show 0 ≤ η ^ 2 * L ^ 2 by positivity]
        calc |1 - J| * |v| ≤ (4 * η ^ 2 * L ^ 2 * J) * |v| := mul_le_mul_of_nonneg_right h1 (abs_nonneg v)
          _ = (4 * η ^ 2 * L ^ 2) * (J * |v|) := by ring
      have hv_eq : J * max 0 v - J * max 0 (-v) = J * v := by rw [← mul_sub, hsplit]
      rw [hv_eq]
      have := (abs_le.mp hdiff).1
      linarith only [this, show v - J * v = (1 - J) * v by ring]
    · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right hx, ite_eq_right hx]; norm_num
  have hgMain_lb : (2 * c_cont - 40 * η ^ 2 * L ^ 2) * min (‖kw‖ ^ 2) 1 ≤ ∫ x : Mom 3, gMain x ∂momMeasure 3 := by
    have hsub_pn : Integrable (fun x : Mom 3 => gJacPos x - gJacNeg x) (momMeasure 3) := hgp_int.sub hgn_int
    have hmono := integral_mono (hsub_pn.sub (hga_int.const_mul (4 * η ^ 2 * L ^ 2))) hgMain_int hgMain_pt
    simp only [Pi.sub_apply] at hmono
    rw [integral_sub hsub_pn (hga_int.const_mul _), integral_sub hgp_int hgn_int,
      integral_const_mul, hgp_val, hgn_val, hga_val, hgp_eq] at hmono
    have hbeta_split : ∫ y : Mom 3, Cert3D.beta0 kw y ∂momMeasure 3 =
        ((2 * Real.pi) ^ 3)⁻¹ * (∫⁻ y : Mom 3, ENNReal.ofReal (max 0 (Cert3D.beta0 kw y))).toReal -
        ((2 * Real.pi) ^ 3)⁻¹ * (∫⁻ y : Mom 3, ENNReal.ofReal (max 0 (-Cert3D.beta0 kw y))).toReal := by
      have heq : Cert3D.beta0 kw = fun y => max 0 (Cert3D.beta0 kw y) - max 0 (-Cert3D.beta0 kw y) := by
        funext y; rcases le_total 0 (Cert3D.beta0 kw y) with h | h <;> simp [max_eq_right, max_eq_left, h]
      conv_lhs => rw [heq]
      rw [integral_sub hbp_int hbn_int, hbp_val, hbn_val]
    have hneg_toR : (∫⁻ x : Mom 3, ENNReal.ofReal (gJacNeg x)).toReal ≤
        (∫⁻ y : Mom 3, ENNReal.ofReal (max 0 (-Cert3D.beta0 kw y))).toReal :=
      ENNReal.toReal_mono hfin_neg hgn_le
    have habs_toR : (∫⁻ x : Mom 3, ENNReal.ofReal (gJacAbs x)).toReal ≤
        (∫⁻ y : Mom 3, ENNReal.ofReal |Cert3D.beta0 kw y|).toReal :=
      ENNReal.toReal_mono hfin_abs hga_le
    have hL1_10 : ∫ y : Mom 3, |Cert3D.beta0 kw y| ∂momMeasure 3 ≤ 10 * min (‖kw‖ ^ 2) 1 :=
      beta0_L1_bound kw hkw_ne0
    have hjac_main : ∫ y : Mom 3, Cert3D.beta0 kw y ∂momMeasure 3 ≤
        ((2 * Real.pi) ^ 3)⁻¹ * (∫⁻ y : Mom 3, ENNReal.ofReal (max 0 (Cert3D.beta0 kw y))).toReal -
        ((2 * Real.pi) ^ 3)⁻¹ * (∫⁻ x : Mom 3, ENNReal.ofReal (gJacNeg x)).toReal := by
      rw [hbeta_split]
      have := mul_le_mul_of_nonneg_left hneg_toR (show 0 ≤ ((2 * Real.pi) ^ 3)⁻¹ by positivity)
      linarith
    have hjac_abs : ((2 * Real.pi) ^ 3)⁻¹ * (∫⁻ x : Mom 3, ENNReal.ofReal (gJacAbs x)).toReal ≤
        10 * min (‖kw‖ ^ 2) 1 := by
      have := mul_le_mul_of_nonneg_left habs_toR (show 0 ≤ ((2 * Real.pi) ^ 3)⁻¹ by positivity)
      rw [← hba_val] at this; exact this.trans hL1_10
    have hmul_jac := mul_le_mul_of_nonneg_left hjac_abs (show 0 ≤ 4 * η ^ 2 * L ^ 2 by positivity)
    linarith [hbeta0_lb, hmono, hjac_main, hmul_jac]
  -- Assemble global lower bound `gLow x := gMain x - errIn x - errOut x`!
  let gLow : Mom 3 → ℝ := fun x => gMain x - errIn x - errOut x
  have hgLow_int : Integrable gLow (momMeasure 3) := (hgMain_int.sub herrIn_int).sub herrOut_int
  have hgLow_tor_int : Integrable (fun t : TorMom 3 => 1 / 2 * gLow (tx μ t)) :=
    (integrable_tx hμ hgLow_int).const_mul (1 / 2)
  have hae_le : ∀ᵐ t : TorMom 3,
      ((1 / 2 * gLow (tx μ t) : ℝ) : EReal) ≤
        ((1 / 2 : ℝ) : EReal) * pairBetaE Cert3D.theta0 (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K) := by
    filter_upwards [ae_wS_ne_one hn hs hμ hη hη0.le (by linarith only [hR₀]) (by nlinarith only [hη5L, hSR₀, hS, hη0])
      (fun t ht => h300 t ht.le)] with t ht_ne1
    have hW_ne1 : W3 n₀ s₀ μ (tx μ t) ≠ 1 := by
      rwa [show W3 n₀ s₀ μ (tx μ t) = wS n₀ s₀ μ t by
        rw [← norm_Tmap_sq hμ t, EuclideanSpace.real_norm_sq_eq]; unfold W3
        refine Finset.sum_congr rfl fun a _ => ?_
        change w1 n₀ s₀ μ (tx μ t a) = T1 n₀ s₀ μ (tx μ t a) ^ 2
        exact (T1_sq n₀ s₀ μ _).symm]
    by_cases htL : ‖tx μ t‖ ≤ L
    · obtain ⟨hUpos, hBge⟩ := herrIn_pt t htL hW_ne1
      unfold pairBetaE
      rw [ite_eq_right (fun h => hUpos.ne' h.1), ← EReal.coe_mul, EReal.coe_le_coe_iff]
      have hgm : gMain (tx μ t) = Cert3D.beta0 kw (Tmap n₀ s₀ μ (tx μ t)) := ite_eq_left htL
      -- Note: `errOut (tx μ t) = 0` for `‖tx μ t‖ ≤ L`, wait — we only need `0 ≤ errOut (tx μ t)`?
      -- Even better: `errOut` vanishes on `‖x‖ ≤ L` (Wait: `herrOut_supp` only stated `5 * L < ‖x‖`, not `≤ L` —
      -- actually `errOut` IS `0` on `‖x‖ ≤ L`, or just check: on `‖x‖ ≤ L`, `gMain - errIn - errOut ≤ gMain - errIn` if `0 ≤ errOut`!
      -- Let's make sure `outer_error_small_moderate_K` also exposes `∀ x, 0 ≤ errOut x`!)
      have herrOut_nn : 0 ≤ errOut (tx μ t) := by
        -- Exposed by `outer_error_small_moderate_K`!
        exact herrOut_supp.1 (tx μ t)
      dsimp only [gLow]; linarith
    · push Not at htL
      obtain ⟨hU1, hBge⟩ := herrOut_pt t htL
      unfold pairBetaE
      rw [ite_eq_right (fun h => (show (0 : ℝ) < pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K) by linarith).ne' h.1),
        ← EReal.coe_mul, EReal.coe_le_coe_iff]
      have hgm0 : gMain (tx μ t) = 0 := ite_eq_right (not_le.mpr htL)
      have hei0 : errIn (tx μ t) = 0 := herrIn_supp (tx μ t) htL
      dsimp only [gLow]; linarith
  have heint := eintegral_ge_of_ae_ge_signed volume hgLow_tor_int hae_le
  -- Evaluate `∫ 1/2 * gLow (tx μ t) = 1/2 * μ^(3/2) * ∫ gLow ∂momMeasure 3`!
  have hint_eq : ∫ t : TorMom 3, 1 / 2 * gLow (tx μ t) =
      1 / 2 * (μ ^ (3 / 2 : ℝ) * ∫ x : Mom 3, gLow x ∂momMeasure 3) := by
    rw [integral_const_mul]
    congr 1
    refine integral_tx hμ hgLow_int.aestronglyMeasurable fun x hx => ?_
    have hgt5 : 5 * L < ‖x‖ := by
      by_contra hle; exact hx (mem_boxS_of_norm_lt ((le_of_not_gt hle).trans_lt (by linarith)))
    have hgtL : L < ‖x‖ := by linarith
    dsimp only [gLow, gMain]
    rw [ite_eq_right (not_le.mpr hgtL), herrIn_supp x hgtL, herrOut_supp.2 x hgt5]; ring
  rw [hint_eq] at heint
  refine le_trans ?_ heint
  rw [EReal.coe_le_coe_iff]
  have hμ32 : 0 ≤ μ ^ (3 / 2 : ℝ) := Real.rpow_nonneg hμ.le _
  have hstep : c_cont * min (‖xK‖ ^ 2) 1 ≤ ∫ x : Mom 3, gLow x ∂momMeasure 3 := by
    dsimp only [gLow]
    have hsub_mi : Integrable (fun x : Mom 3 => gMain x - errIn x) (momMeasure 3) := hgMain_int.sub herrIn_int
    rw [integral_sub hsub_mi herrOut_int, integral_sub hgMain_int herrIn_int]
    -- Compare `‖xK‖^2` and `min (‖kw‖^2) 1` with `min (‖xK‖^2) 1`
    have hxK_sq_min : ‖xK‖ ^ 2 ≤ S ^ 2 * min (‖xK‖ ^ 2) 1 := by
      rcases le_total (‖xK‖ ^ 2) 1 with h | h
      · rw [min_eq_left h]
        have hS1 : 1 ≤ S ^ 2 := by nlinarith only [hS]
        nlinarith only [hS1, sq_nonneg ‖xK‖]
      · rw [min_eq_right h, mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) hKS 2
    have hkw_min_ge : 3 / 4 * min (‖xK‖ ^ 2) 1 ≤ min (‖kw‖ ^ 2) 1 := by
      have hsq : 3 / 4 * ‖xK‖ ^ 2 ≤ ‖kw‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hkw_ge 2
        nlinarith only [h1, sq_nonneg ‖xK‖]
      exact le_min (le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) hsq)
        (le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) (by norm_num))
    have hkw_min_le : min (‖kw‖ ^ 2) 1 ≤ min (‖xK‖ ^ 2) 1 :=
      le_min ((min_le_left _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hkw_le 2)) (min_le_right _ _)
    have hmin0 : 0 ≤ min (‖xK‖ ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
    have hmain' : (3 / 2 * c_cont - c_cont / 8) * min (‖xK‖ ^ 2) 1 ≤ ∫ x : Mom 3, gMain x ∂momMeasure 3 := by
      have h1 : 2 * c_cont * (3 / 4 * min (‖xK‖ ^ 2) 1) ≤ 2 * c_cont * min (‖kw‖ ^ 2) 1 :=
        mul_le_mul_of_nonneg_left hkw_min_ge (by positivity)
      have h2 : 40 * η ^ 2 * L ^ 2 * min (‖kw‖ ^ 2) 1 ≤ c_cont / 8 * min (‖xK‖ ^ 2) 1 :=
        mul_le_mul hη_jac hkw_min_le (le_min (sq_nonneg _) zero_le_one) (by positivity)
      linarith only [hgMain_lb, h1, h2,
        show (2 * c_cont - 40 * η ^ 2 * L ^ 2) * min (‖kw‖ ^ 2) 1 =
          2 * c_cont * min (‖kw‖ ^ 2) 1 - 40 * η ^ 2 * L ^ 2 * min (‖kw‖ ^ 2) 1 by ring,
        show (3 / 2 * c_cont - c_cont / 8) * min (‖xK‖ ^ 2) 1 =
          2 * c_cont * (3 / 4 * min (‖xK‖ ^ 2) 1) - c_cont / 8 * min (‖xK‖ ^ 2) 1 by ring]
    have hin' : ∫ x : Mom 3, errIn x ∂momMeasure 3 ≤ c_cont / 8 * min (‖xK‖ ^ 2) 1 := by
      calc ∫ x : Mom 3, errIn x ∂momMeasure 3
          ≤ 2 * 10 ^ 12 * L ^ 10 * η * ‖xK‖ ^ 2 := herrIn_bd
        _ ≤ 2 * 10 ^ 12 * L ^ 10 * η * (S ^ 2 * min (‖xK‖ ^ 2) 1) :=
            mul_le_mul_of_nonneg_left hxK_sq_min (by positivity)
        _ = (2 * 10 ^ 12 * L ^ 10 * η * S ^ 2) * min (‖xK‖ ^ 2) 1 := by ring
        _ ≤ c_cont / 8 * min (‖xK‖ ^ 2) 1 := mul_le_mul_of_nonneg_right hη_in hmin0
    have hout' : ∫ x : Mom 3, errOut x ∂momMeasure 3 ≤ c_cont / 4 * min (‖xK‖ ^ 2) 1 := by
      calc ∫ x : Mom 3, errOut x ∂momMeasure 3
          ≤ (10 ^ 9 / L ^ 5 + 10 ^ 6 * η ^ 2 * L ^ 2 * ballVol (5 * L)) * ‖xK‖ ^ 2 := herrOut_bd
        _ ≤ (10 ^ 9 / L ^ 5 + 10 ^ 6 * η ^ 2 * L ^ 2 * ballVol (5 * L)) * (S ^ 2 * min (‖xK‖ ^ 2) 1) :=
            mul_le_mul_of_nonneg_left hxK_sq_min
              (add_nonneg (by positivity) (mul_nonneg (by positivity) (ballVol_nonneg (5 * L))))
        _ = (10 ^ 9 * S ^ 2 / L ^ 5 + 10 ^ 6 * η ^ 2 * L ^ 2 * ballVol (5 * L) * S ^ 2) * min (‖xK‖ ^ 2) 1 := by ring
        _ ≤ (c_cont / 8 + c_cont / 8) * min (‖xK‖ ^ 2) 1 :=
            mul_le_mul_of_nonneg_right (add_le_add hL_out hη_out) hmin0
        _ = c_cont / 4 * min (‖xK‖ ^ 2) 1 := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hstep hμ32
  linarith [show c_cont / 2 * μ ^ (3 / 2 : ℝ) * min (‖xK‖ ^ 2) 1 = 1 / 2 * (μ ^ (3 / 2 : ℝ) * (c_cont * min (‖xK‖ ^ 2) 1)) by ring]

/-- Everywhere nonnegativity of `pairU` for our single-cutoff map `phi1`. -/
private lemma phi1_pairU_nonneg {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀)
    {μ η R₀ M S Rcut ε : ℝ} (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hη0 : 0 < η)
    (hR₀ : 10 ≤ R₀) (hε : 0 < ε) (hε1 : ε ≤ 1 / 100)
    (hS : max (2 * R₀) (max 1 (R₀ + 4 / ε)) ≤ S) (hRcut : 2 * S ≤ Rcut)
    (hηR : η * (2 * Rcut) ≤ 1 / 2)
    (hηS : 12 * η * Rcut ^ 2 ≤ ε / 2)
    (h300 : ∀ t : TorMom 3, R₀ ≤ ‖tx μ t‖ → 300 ≤ wS n₀ s₀ μ t)
    (hM : ∀ t : TorMom 3, S - R₀ < ‖tx μ t‖ → M ≤ wS n₀ s₀ μ t)
    (hHM : ∀ (q q' r r' : EuclideanSpace ℝ (ScaleIdx n₀ s₀)),
      ‖q‖ ≤ R₀ → M ≤ ‖q'‖ ^ 2 → ‖r‖ ≤ 1 → ‖r'‖ ≤ ε →
      1 ≤ |‖q‖ ^ 2 - 1| + |‖q'‖ ^ 2 - 1| - ‖Real.sqrt Cert3D.theta0 • (q - q') + (r - r')‖ ^ 2)
    (p p' : TorMom 3) :
    0 ≤ pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) p p' := by
  have h2R₀ : 2 * R₀ ≤ S := (le_max_left _ _).trans hS
  have hSR₀ : R₀ + 4 / ε ≤ S := (le_max_right _ _).trans ((le_max_right _ _).trans hS)
  have hRcut1 : 1 ≤ Rcut := by linarith
  have hηS02 : 12 * η * Rcut ^ 2 ≤ 0.2 := by linarith
  by_cases h1 : ‖tx μ p‖ ≤ Rcut ∧ ‖tx μ p'‖ ≤ Rcut
  · rw [pairU_phi1_in hn hs hμ (by linarith) h1.1 h1.2]
    exact le_trans (by positivity) (Cert3D.lemma_5_4 _ _)
  by_cases h2 : R₀ ≤ ‖tx μ p‖ ∧ R₀ ≤ ‖tx μ p'‖
  · have hq : 300 ≤ ‖scaleVec n₀ s₀ (scaleG μ p)‖ ^ 2 := by rw [norm_scaleVec_scaleG_sq hμ p]; exact h300 p h2.1
    have hq' : 300 ≤ ‖scaleVec n₀ s₀ (scaleG μ p')‖ ^ 2 := by rw [norm_scaleVec_scaleG_sq hμ p']; exact h300 p' h2.2
    have hr := norm_rMap_le_one hn hs hμ hη hη0.le hRcut1 hηR hηS02 p
    have hr' := norm_rMap_le_one hn hs hμ hη hη0.le hRcut1 hηR hηS02 p'
    have hfar := (hB_far_348 _ _ _ _ hq hq' hr hr').1
    rw [← pairU_phi1_eq hμ Rcut p p'] at hfar
    linarith
  · -- One is `< R₀` and the other is `> Rcut`!
    have h1side : ∀ (t t' : TorMom 3), ‖tx μ t‖ ≤ R₀ → Rcut < ‖tx μ t'‖ →
        0 ≤ pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t t' := fun t t' ht ht' => by
      have hq : ‖scaleVec n₀ s₀ (scaleG μ t)‖ ≤ R₀ := by
        refine le_of_sq_le_sq ?_ (by linarith)
        rw [norm_scaleVec_scaleG_sq hμ t]
        exact (wS_le hn hs hμ t).trans (pow_le_pow_left₀ (norm_nonneg _) ht 2)
      have hq' : M ≤ ‖scaleVec n₀ s₀ (scaleG μ t')‖ ^ 2 := by
        rw [norm_scaleVec_scaleG_sq hμ t']; exact hM t' (by linarith)
      have hr := norm_rMap_le_one hn hs hμ hη hη0.le hRcut1 hηR hηS02 t
      have hr' := norm_rMap_le_eps hn hs hμ hη hη0.le hRcut1 hηR hε (by linarith) (by linarith) hηS (by linarith : S - R₀ ≤ ‖tx μ t'‖)
      have h1 := hHM _ _ _ _ hq hq' hr hr'
      rw [← pairU_phi1_eq hμ Rcut t t'] at h1
      linarith
    by_cases hp : ‖tx μ p‖ ≤ R₀
    · have hp' : Rcut < ‖tx μ p'‖ := by
        by_contra hle; exact h1 ⟨hp.trans (by linarith), le_of_not_gt hle⟩
      exact h1side p p' hp hp'
    · have hp' : ‖tx μ p'‖ ≤ R₀ := by
        by_contra hgt; exact h2 ⟨le_of_not_ge hp, le_of_not_ge hgt⟩
      have hp_gt : Rcut < ‖tx μ p‖ := by
        by_contra hle; exact h1 ⟨le_of_not_gt hle, hp'.trans (by linarith)⟩
      have hsym : pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) p p' = pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) p' p := by
        unfold pairU; rw [norm_sub_rev]; ring
      rw [hsym]; exact h1side p' p hp' hp_gt

private lemma eintegral_const_mul_pos {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {c : ℝ} (hc : 0 < c) (f : α → EReal) :
    eintegral ν (fun x => (c : EReal) * f x) = (c : EReal) * eintegral ν f := by
  have htoENN : ∀ y : EReal, ((c : EReal) * y).toENNReal = ENNReal.ofReal c * y.toENNReal := fun y => by
    induction y using EReal.rec with
    | bot =>
      rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc), EReal.toENNReal_bot, mul_zero]
    | top =>
      rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc), EReal.toENNReal_top,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
    | coe r =>
      rw [← EReal.coe_mul, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal, ENNReal.ofReal_mul hc.le]
  have hneg_mul : ∀ y : EReal, -((c : EReal) * y) = (c : EReal) * (-y) := fun y => by
    induction y using EReal.rec with
    | bot =>
      rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc), EReal.neg_bot,
        EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)]
    | top =>
      rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc), EReal.neg_top,
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc)]
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_mul]
      congr 1; ring
  have h1 : (∫⁻ x, ((c : EReal) * f x).toENNReal ∂ν) = ENNReal.ofReal c * ∫⁻ x, (f x).toENNReal ∂ν := by
    simp_rw [htoENN]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have h2 : (∫⁻ x, (-((c : EReal) * f x)).toENNReal ∂ν) = ENNReal.ofReal c * ∫⁻ x, (-f x).toENNReal ∂ν := by
    have hneg : ∀ x, (-((c : EReal) * f x)).toENNReal = ENNReal.ofReal c * (-f x).toENNReal := fun x => by
      rw [hneg_mul, htoENN]
    simp_rw [hneg]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  unfold eintegral
  rw [h1, h2]
  have hcoe : (ENNReal.ofReal c : EReal) = (c : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hc.le]
  set A := ∫⁻ x, (f x).toENNReal ∂ν
  set B := ∫⁻ x, (-f x).toENNReal ∂ν
  rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_mul, hcoe]
  by_cases hB : B = ⊤
  · rw [hB, EReal.coe_ennreal_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hc), EReal.sub_top, EReal.sub_top,
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc)]
  · have hb : (B.toNNReal : ℝ≥0∞) = B := ENNReal.coe_toNNReal hB
    rw [← hb]
    by_cases hA : A = ⊤
    · rw [hA, EReal.coe_ennreal_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hc),
        show ((B.toNNReal : ℝ≥0∞) : EReal) = ((B.toNNReal : ℝ) : EReal) from EReal.coe_nnreal_eq_coe_real B.toNNReal,
        ← EReal.coe_mul, EReal.top_sub_coe, EReal.top_sub_coe, EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)]
    · have ha : (A.toNNReal : ℝ≥0∞) = A := ENNReal.coe_toNNReal hA
      rw [← ha,
        show ((A.toNNReal : ℝ≥0∞) : EReal) = ((A.toNNReal : ℝ) : EReal) from EReal.coe_nnreal_eq_coe_real A.toNNReal,
        show ((B.toNNReal : ℝ≥0∞) : EReal) = ((B.toNNReal : ℝ) : EReal) from EReal.coe_nnreal_eq_coe_real B.toNNReal,
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul]
      congr 1; ring

set_option maxHeartbeats 600000 in
private lemma exists_lattice_pairJ_lower_3D :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
          η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
          ∃ (ι : Type) (_ : Fintype ι) (q : TorMom 3 → EuclideanSpace ℝ ι)
            (Φ : TorMom 3 → EuclideanSpace ℝ ι),
            Continuous q ∧ IsMomentumMap q (latW n₀ s₀) ∧
            Measurable Φ ∧ (∃ C, ∀ p, ‖Φ p‖ ≤ C) ∧
            (∀ p p', 0 ≤ pairU (latW n₀ s₀) μ Φ p p') ∧
            (∀ K : TorMom 3, K ≠ 0 →
              ((c₀ * μ ^ (5 / 2 : ℝ) * min (torMomNormSq K / μ) 1 : ℝ) : EReal) ≤
                pairJ volume 0.348 (latW n₀ s₀) μ Φ K) := by
  obtain ⟨h₀, hh₀, h55⟩ := Cert3D.prop_5_5
  let c_cont : ℝ := h₀ / (12 * Real.pi ^ 2)
  have hc_cont : 0 < c_cont := by positivity
  have hprop55 : ∀ k : Mom 3, k ≠ 0 →
      Integrable (Cert3D.beta0 k) (momMeasure 3) ∧
      2 * c_cont * min (‖k‖ ^ 2) 1 ≤ ∫ p : Mom 3, Cert3D.beta0 k p ∂momMeasure 3 := fun k hk => by
    obtain ⟨hint, hH⟩ := h55 k hk
    refine ⟨hint, ?_⟩
    have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk
    unfold Cert3D.Hfun Cert3D.J0 at hH
    rw [le_div_iff₀ (by positivity)] at hH
    have hmin_eq : ‖k‖ ^ 2 * min 1 (‖k‖⁻¹ ^ 2) = min (‖k‖ ^ 2) 1 := by
      rcases le_total (‖k‖ ^ 2) 1 with h | h
      · have hinv : 1 ≤ ‖k‖⁻¹ ^ 2 := by
          rw [inv_pow]; exact one_le_inv₀ (sq_pos_of_pos hkn) |>.mpr h
        rw [min_eq_left hinv, min_eq_left h, mul_one]
      · have hinv : ‖k‖⁻¹ ^ 2 ≤ 1 := by
          rw [inv_pow]; exact inv_le_one_of_one_le₀ h
        rw [min_eq_right hinv, min_eq_right h, inv_pow, mul_inv_cancel₀ (sq_pos_of_pos hkn).ne']
    have hstep : h₀ * (1 / 2 * (1 / (6 * Real.pi ^ 2))) * (‖k‖ ^ 2 * min 1 (‖k‖⁻¹ ^ 2)) =
        c_cont * min (‖k‖ ^ 2) 1 := by rw [hmin_eq]; dsimp [c_cont]; ring
    linarith [show h₀ * min 1 (‖k‖⁻¹ ^ 2) * (1 / 2 * (1 / (6 * Real.pi ^ 2)) * ‖k‖ ^ 2) =
      h₀ * (1 / 2 * (1 / (6 * Real.pi ^ 2))) * (‖k‖ ^ 2 * min 1 (‖k‖⁻¹ ^ 2)) by ring]
  let c₀ : ℝ := min (c_cont / 2) (1 / (800 * Real.pi ^ 2))
  refine ⟨c₀, by positivity, fun n₀ hn₀ => ?_⟩
  obtain ⟨R300, hR300_1, η300, hη300, h300_all⟩ := wS_coercive n₀ hn₀ 300
  let R₀ : ℝ := max R300 (max 20 (200 * 6400 * Real.pi ^ 2))
  have hR₀_R300 : R300 ≤ R₀ := le_max_left _ _
  have hR₀_20 : 20 ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hR₀_10 : 10 ≤ R₀ := by linarith
  have hR₀_tail : 200 / R₀ ^ 3 ≤ 1 / (6400 * Real.pi ^ 2) := by
    have hbig : 200 * 6400 * Real.pi ^ 2 ≤ R₀ := (le_max_right _ _).trans (le_max_right _ _)
    have hR2 : 1 ≤ R₀ ^ 2 := by nlinarith only [hR₀_10]
    have hR3 : R₀ ≤ R₀ ^ 3 := by nlinarith only [hR2, hR₀_10]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hbig, hR3]
  have hL13_nn : 0 ≤ L13 := by unfold L13; positivity
  have hbvR₀_nn : 0 ≤ ballVol R₀ := ballVol_nonneg R₀
  let ε : ℝ := min (1 / 100) (1 / (12 * (ballVol R₀ + L13 + 1) * 3200 * Real.pi ^ 2))
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 100 := min_le_left _ _
  have hεVol : 12 * ε * (ballVol R₀ + L13 + 1) ≤ 1 / (3200 * Real.pi ^ 2) := by
    have h1 : ε ≤ 1 / (12 * (ballVol R₀ + L13 + 1) * 3200 * Real.pi ^ 2) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 12 * (ballVol R₀ + L13 + 1) by positivity)
    have e : 12 * (ballVol R₀ + L13 + 1) * (1 / (12 * (ballVol R₀ + L13 + 1) * 3200 * Real.pi ^ 2)) =
        1 / (3200 * Real.pi ^ 2) := by
      have hne : (12 * (ballVol R₀ + L13 + 1) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    linarith [show 12 * ε * (ballVol R₀ + L13 + 1) = 12 * (ballVol R₀ + L13 + 1) * ε by ring]
  obtain ⟨M, _, hHM_all⟩ := hB_large_348 R₀ ε (by linarith only [hR₀_10]) hε (by linarith only [hε1])
  obtain ⟨RM, hRM_1, ηM, hηM, hM_all⟩ := wS_coercive n₀ hn₀ M
  let S : ℝ := max (2 * R₀) (max 1 (max (R₀ + 4 / ε) (R₀ + RM)))
  have hS_2R₀ : 2 * R₀ ≤ S := le_max_left _ _
  have hS_1 : 1 ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hS_ε : R₀ + 4 / ε ≤ S := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hS_RM : R₀ + RM ≤ S := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hS_large : max (2 * R₀) (max 1 (R₀ + 4 / ε)) ≤ S := max_le hS_2R₀ (max_le hS_1 hS_ε)
  let L : ℝ := max (2 * S) (max (S + R₀) (10 ^ 9 * S ^ 2 * 8 / c_cont + 1))
  have hL_2S : 2 * S ≤ L := le_max_left _ _
  have hL_SR₀ : S + R₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hL_out_big : 10 ^ 9 * S ^ 2 * 8 / c_cont + 1 ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hL_ge : max (2 * S) (S + R₀) ≤ L := max_le hL_2S hL_SR₀
  have hL_10 : 10 ≤ L := by linarith
  have hL_out : 10 ^ 9 * S ^ 2 / L ^ 5 ≤ c_cont / 8 := by
    have hL5 : L ≤ L ^ 5 := by
      have : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ (by linarith)
      nlinarith
    have h1 : 10 ^ 9 * S ^ 2 / L ^ 5 ≤ 10 ^ 9 * S ^ 2 / L :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hL5
    have h2 : 10 ^ 9 * S ^ 2 / L ≤ c_cont / 8 := by
      rw [div_le_iff₀ (by linarith)]
      have h3 : 10 ^ 9 * S ^ 2 * 8 / c_cont ≤ L := by linarith
      rw [div_le_iff₀ hc_cont] at h3
      linarith
    exact h1.trans h2
  let Rcut : ℝ := 2 * L
  have hRcut_2S : 2 * S ≤ Rcut := by dsimp [Rcut]; linarith
  have hbv2R_nn : 0 ≤ ballVol (2 * Rcut) := ballVol_nonneg _
  have hbv5L_nn : 0 ≤ ballVol (5 * L) := ballVol_nonneg _
  -- Choose `η₀ > 0` satisfying all smallness requirements!
  let η1 : ℝ := min 1 (min η300 (min ηM (min (1 / (10 * L)) (ε / (24 * Rcut ^ 2)))))
  let η2 : ℝ := min (1 / (1200 * L ^ 4))
    (min ((1 / (6400 * Real.pi ^ 2)) / ((1 + 1 / ε) * (12 * Rcut ^ 2) ^ 2 * (ballVol (2 * Rcut) + 1)))
      ((1 / (6400 * Real.pi ^ 2)) / (4 * R₀ ^ 2 * L13 + 1)))
  let η3 : ℝ := min ((c_cont / 8) / (10 ^ 6 * L ^ 2 * (ballVol (5 * L) + 1) * S ^ 2))
    (min ((c_cont / 8) / (2 * 10 ^ 12 * L ^ 10 * S ^ 2))
      ((c_cont / 8) / (40 * L ^ 2)))
  let η₀ : ℝ := min η1 (min η2 η3)
  have hη₀ : 0 < η₀ := by
    have h1 : 0 < η1 := by dsimp [η1]; positivity
    have h2 : 0 < η2 := by dsimp [η2]; positivity
    have h3 : 0 < η3 := by dsimp [η3]; positivity
    exact lt_min h1 (lt_min h2 h3)
  refine ⟨η₀, hη₀, fun η hη_pos hη_le => ?_⟩
  have hη_le1 : η ≤ 1 := hη_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη_sq_le : η ^ 2 ≤ η := by nlinarith
  have hη_300 : η ≤ η300 := hη_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη_M : η ≤ ηM := hη_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hη_10L : η ≤ 1 / (10 * L) :=
    hη_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hη_εR : η ≤ ε / (24 * Rcut ^ 2) :=
    hη_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hη_1200 : η ≤ 1 / (1200 * L ^ 4) := hη_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hη_vol_le : η ≤ (1 / (6400 * Real.pi ^ 2)) / ((1 + 1 / ε) * (12 * Rcut ^ 2) ^ 2 * (ballVol (2 * Rcut) + 1)) :=
    hη_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hη_jac1_le : η ≤ (1 / (6400 * Real.pi ^ 2)) / (4 * R₀ ^ 2 * L13 + 1) :=
    hη_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hη_out_le : η ≤ (c_cont / 8) / (10 ^ 6 * L ^ 2 * (ballVol (5 * L) + 1) * S ^ 2) :=
    hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη_in_le : η ≤ (c_cont / 8) / (2 * 10 ^ 12 * L ^ 10 * S ^ 2) :=
    hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hη_jac2_le : η ≤ (c_cont / 8) / (40 * L ^ 2) :=
    hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  -- Verify all derived `η`-inequalities
  have hη5L : η * (5 * L) ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hη_10L; linarith
  have hη2Rcut : η * (2 * Rcut) ≤ 1 / 2 := by
    have : 2 * Rcut ≤ 5 * L := by dsimp [Rcut]; linarith
    nlinarith
  have hηS_ε : 12 * η * Rcut ^ 2 ≤ ε / 2 := by
    rw [le_div_iff₀ (by positivity)] at hη_εR; linarith
  have hηS_02 : 12 * η * Rcut ^ 2 ≤ 0.2 := by linarith
  have hηL4 : 1200 * η ^ 2 * L ^ 4 ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hη_1200
    have hL4_nn : 0 ≤ 1200 * L ^ 4 := by positivity
    have h1 : η ^ 2 * (1200 * L ^ 4) ≤ η * (1200 * L ^ 4) := mul_le_mul_of_nonneg_right hη_sq_le hL4_nn
    linarith only [h1, hη_1200, show 1200 * η ^ 2 * L ^ 4 = η ^ 2 * (1200 * L ^ 4) by ring]
  have hηVol : (1 + 1 / ε) * (12 * η * Rcut ^ 2) ^ 2 * ballVol (2 * Rcut) ≤ 1 / (6400 * Real.pi ^ 2) := by
    rw [le_div_iff₀ (by positivity)] at hη_vol_le
    have h1 : (1 + 1 / ε) * (12 * η * Rcut ^ 2) ^ 2 * ballVol (2 * Rcut) =
        η ^ 2 * ((1 + 1 / ε) * (12 * Rcut ^ 2) ^ 2 * ballVol (2 * Rcut)) := by ring
    rw [h1]
    calc η ^ 2 * ((1 + 1 / ε) * (12 * Rcut ^ 2) ^ 2 * ballVol (2 * Rcut))
        ≤ η * ((1 + 1 / ε) * (12 * Rcut ^ 2) ^ 2 * (ballVol (2 * Rcut) + 1)) :=
          mul_le_mul hη_sq_le (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity) hη_pos.le
      _ ≤ 1 / (6400 * Real.pi ^ 2) := hη_vol_le
  have hηJac1 : 4 * η ^ 2 * R₀ ^ 2 * L13 ≤ 1 / (6400 * Real.pi ^ 2) := by
    rw [le_div_iff₀ (by positivity)] at hη_jac1_le
    calc 4 * η ^ 2 * R₀ ^ 2 * L13 = η ^ 2 * (4 * R₀ ^ 2 * L13) := by ring
      _ ≤ η * (4 * R₀ ^ 2 * L13 + 1) := mul_le_mul hη_sq_le (by linarith) (by positivity) hη_pos.le
      _ ≤ 1 / (6400 * Real.pi ^ 2) := hη_jac1_le
  have hη_out : 10 ^ 6 * η ^ 2 * L ^ 2 * ballVol (5 * L) * S ^ 2 ≤ c_cont / 8 := by
    rw [le_div_iff₀ (by positivity)] at hη_out_le
    calc 10 ^ 6 * η ^ 2 * L ^ 2 * ballVol (5 * L) * S ^ 2 =
          η ^ 2 * (10 ^ 6 * L ^ 2 * ballVol (5 * L) * S ^ 2) := by ring
      _ ≤ η * (10 ^ 6 * L ^ 2 * (ballVol (5 * L) + 1) * S ^ 2) :=
          mul_le_mul hη_sq_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (sq_nonneg S))
            (by positivity) hη_pos.le
      _ ≤ c_cont / 8 := hη_out_le
  have hη_in : 2 * 10 ^ 12 * L ^ 10 * η * S ^ 2 ≤ c_cont / 8 := by
    rw [le_div_iff₀ (by positivity)] at hη_in_le
    linarith [show 2 * 10 ^ 12 * L ^ 10 * η * S ^ 2 = η * (2 * 10 ^ 12 * L ^ 10 * S ^ 2) by ring]
  have hη_jac2 : 40 * η ^ 2 * L ^ 2 ≤ c_cont / 8 := by
    rw [le_div_iff₀ (by positivity)] at hη_jac2_le
    calc 40 * η ^ 2 * L ^ 2 = η ^ 2 * (40 * L ^ 2) := by ring
      _ ≤ η * (40 * L ^ 2) := mul_le_mul_of_nonneg_right hη_sq_le (by positivity)
      _ ≤ c_cont / 8 := hη_jac2_le
  obtain ⟨μ300, hμ300, h300_s⟩ := h300_all η hη_pos hη_300
  obtain ⟨μM, hμM, hM_s⟩ := hM_all η hη_pos hη_M
  let μ₀ : ℝ := min μ300 (min μM ((Real.pi / (10 * L)) ^ 2))
  refine ⟨μ₀, by positivity, fun μ s₀ hμ_pos hμ_le hs₀ hη_lo hη_hi => ?_⟩
  have hμ_300 : μ ≤ μ300 := hμ_le.trans (min_le_left _ _)
  have hμ_M : μ ≤ μM := hμ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμ_box : μ ≤ (Real.pi / (10 * L)) ^ 2 := hμ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hBox6L : 6 * L < Real.pi / Real.sqrt μ := by
    have h1 : Real.sqrt μ ≤ Real.pi / (10 * L) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi / (10 * L))]
      exact Real.sqrt_le_sqrt hμ_box
    have h2 : 10 * L ≤ Real.pi / Real.sqrt μ := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hμ_pos)]
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    linarith
  have hBox2R : 2 * Rcut < Real.pi / Real.sqrt μ := by dsimp [Rcut]; linarith
  have h300 : ∀ t : TorMom 3, R₀ ≤ ‖tx μ t‖ → 300 ≤ wS n₀ s₀ μ t := fun t ht =>
    h300_s μ s₀ hμ_pos hμ_300 hs₀ hη_lo hη_hi t (hR₀_R300.trans ht)
  have hM : ∀ t : TorMom 3, S - R₀ < ‖tx μ t‖ → M ≤ wS n₀ s₀ μ t := fun t ht =>
    hM_s μ s₀ hμ_pos hμ_M hs₀ hη_lo hη_hi t (by linarith)
  -- Construct `(ι, q, Φ)`!
  refine ⟨ScaleIdx n₀ s₀, inferInstance,
    fun p => Real.sqrt μ • scaleVec n₀ s₀ (scaleG μ p),
    fun p => Real.sqrt μ • phi1 n₀ s₀ μ Rcut p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const : Continuous fun _ : TorMom 3 => Real.sqrt μ).smul (continuous_scaleVec_scaleG n₀ s₀ μ)
  · refine ⟨?_, fun p p' => ?_⟩
    · have h0 : ‖scaleVec n₀ s₀ (scaleG μ (0 : TorMom 3))‖ ^ 2 = 0 := by
        rw [norm_scaleVec_scaleG_sq hμ_pos 0]
        have hm0 : ∀ k : Z3, (UnitAddTorus.mFourier k (0 : TorMom 3) : ℂ) = 1 := fun k => by
          change ∏ a : Fin 3, (fourier (k a) (0 : AddCircle (1 : ℝ)) : ℂ) = 1
          simp [fourier_apply]
        simp [wS, latW, HubbardTexture.scaleAvg, hm0]
      have hvec0 : scaleVec n₀ s₀ (scaleG μ (0 : TorMom 3)) = 0 := by
        rw [sq_eq_zero_iff, norm_eq_zero] at h0; exact h0
      dsimp only; rw [hvec0, smul_zero]
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt hμ_pos.le, norm_scaleVec_scaleG_sub_sq hμ_pos p p', wS, mul_div_cancel₀ _ hμ_pos.ne']
  · exact (measurable_phi1 n₀ s₀ μ Rcut).const_smul (Real.sqrt μ)
  · -- Uniform norm bound on `Φ`
    refine ⟨Real.sqrt μ * (2 * Real.pi / Real.sqrt μ + 1), fun p => ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    unfold phi1
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_rMap_le_one hn₀ hs₀ hμ_pos hη_hi hη_pos.le (by dsimp [Rcut]; linarith only [hL_10]) hη2Rcut hηS_02 p))
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hq_bd : ‖scaleVec n₀ s₀ (scaleG μ p)‖ ≤ 2 * Real.pi / Real.sqrt μ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [norm_scaleVec_scaleG_sq hμ_pos p]
      have h1 := wS_le hn₀ hs₀ hμ_pos p
      have h2 : ‖tx μ p‖ ^ 2 ≤ 3 * (Real.pi / Real.sqrt μ) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have hbox : ∀ a : Fin 3, tx μ p a ^ 2 ≤ (Real.pi / Real.sqrt μ) ^ 2 := fun a => by
          have hm := tx_mem_boxS hμ_pos p a
          have habs : |tx μ p a| ≤ Real.pi / Real.sqrt μ := abs_le.mpr ⟨hm.1.le, hm.2⟩
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        linarith only [hbox 0, hbox 1, hbox 2]
      have h3 : 3 * (Real.pi / Real.sqrt μ) ^ 2 ≤ (2 * Real.pi / Real.sqrt μ) ^ 2 := by
        have e : (2 * Real.pi / Real.sqrt μ) ^ 2 = 4 * (Real.pi / Real.sqrt μ) ^ 2 := by ring
        linarith only [e, sq_nonneg (Real.pi / Real.sqrt μ)]
      linarith only [h1, h2, h3]
    have hθ1 : Real.sqrt Cert3D.theta0 ≤ 1 := Real.sqrt_le_one.mpr (by norm_num [Cert3D.theta0])
    exact (mul_le_mul hθ1 hq_bd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · -- Everywhere `0 ≤ pairU (latW n₀ s₀) μ Φ p p'`
    intro p p'
    have hscale : pairU (latW n₀ s₀) μ (fun t => Real.sqrt μ • phi1 n₀ s₀ μ Rcut t) p p' =
        μ * pairU (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) p p' :=
      pairU_scale hμ_pos (phi1 n₀ s₀ μ Rcut) p p'
    rw [hscale]
    exact mul_nonneg hμ_pos.le (phi1_pairU_nonneg hn₀ hs₀ hμ_pos hη_hi hη_pos hR₀_10 hε hε1 hS_large hRcut_2S
      hη2Rcut hηS_ε h300 hM (fun q q' r r' h1 h2 h3 h4 => (hHM_all q q' r r' h1 h2 h3 h4).1) p p')
  · -- Lower bound on `pairJ volume 0.348 (latW n₀ s₀) μ Φ K` for `K ≠ 0`!
    intro K hK
    have hxK_ne0 : tx μ K ≠ 0 := by
      intro h0
      apply hK
      ext a
      have ha : tx μ K a = 0 := congrArg (fun v : Mom 3 => v a) h0
      have hcoe := coe_tx hμ_pos K a
      simp [ha] at hcoe
      exact hcoe.symm
    have hJ_scale : pairJ volume 0.348 (latW n₀ s₀) μ (fun t => Real.sqrt μ • phi1 n₀ s₀ μ Rcut t) K =
        (μ : EReal) * pairJ volume Cert3D.theta0 (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) K := by
      unfold pairJ
      have hEq : (fun t : TorMom 3 => ((1 / 2 : ℝ) : EReal) *
            pairBetaE 0.348 (latW n₀ s₀) μ (fun t => Real.sqrt μ • phi1 n₀ s₀ μ Rcut t) t (t + K)) =
          fun t => (μ : EReal) * (((1 / 2 : ℝ) : EReal) *
            pairBetaE Cert3D.theta0 (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K)) := by
        funext t
        have hs := pairBetaE_scale (n₀ := n₀) (s₀ := s₀) hμ_pos (0.348 : ℝ) (phi1 n₀ s₀ μ Rcut) t (t + K)
        change _ = (μ : EReal) * (((1 / 2 : ℝ) : EReal) * pairBetaE (0.348 : ℝ) (wS n₀ s₀ μ) 1 (phi1 n₀ s₀ μ Rcut) t (t + K))
        rw [hs, mul_left_comm]
      rw [hEq]
      exact eintegral_const_mul_pos volume hμ_pos _
    rw [hJ_scale, torMomNormSq_div_eq_norm_tx_sq hμ_pos K]
    have hμ_pow : μ * μ ^ (3 / 2 : ℝ) = μ ^ (5 / 2 : ℝ) := by
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hμ_pos, Real.rpow_one]
    by_cases hbig : S < ‖tx μ K‖
    · have hmin1 : min (‖tx μ K‖ ^ 2) 1 = 1 := min_eq_right (by nlinarith only [hS_1, hbig])
      have hlarge := pairJ_large_K_3D hn₀ hs₀ hμ_pos hη_hi hη_pos hR₀_10 hε hε1 hS_large hRcut_2S
        hη2Rcut hηS_ε hηVol hηJac1 hR₀_tail hεVol hBox2R h300 hM hHM_all hbig
      have hmul := mul_le_mul_of_nonneg_left hlarge (EReal.coe_nonneg.mpr hμ_pos.le)
      refine le_trans ?_ hmul
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff, hmin1, mul_one]
      have hc0_le : c₀ ≤ 1 / (800 * Real.pi ^ 2) := min_le_right _ _
      calc c₀ * μ ^ (5 / 2 : ℝ) ≤ 1 / (800 * Real.pi ^ 2) * μ ^ (5 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hc0_le (Real.rpow_nonneg hμ_pos.le _)
        _ = μ * (1 / (800 * Real.pi ^ 2) * μ ^ (3 / 2 : ℝ)) := by rw [← hμ_pow]; ring
    · push Not at hbig
      have hsm := pairJ_small_moderate_K_3D hn₀ hs₀ hμ_pos hη_hi hη_pos hc_cont hprop55 hR₀_10 hS_1
        hL_ge rfl hη5L hηS_02 hηL4 hL_out hη_out hη_in hη_jac2 hBox6L h300 hxK_ne0 hbig
      have hmul := mul_le_mul_of_nonneg_left hsm (EReal.coe_nonneg.mpr hμ_pos.le)
      refine le_trans ?_ hmul
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
      have hc0_le : c₀ ≤ c_cont / 2 := min_le_left _ _
      have hmin0 : 0 ≤ min (‖tx μ K‖ ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
      calc c₀ * μ ^ (5 / 2 : ℝ) * min (‖tx μ K‖ ^ 2) 1
          ≤ c_cont / 2 * μ ^ (5 / 2 : ℝ) * min (‖tx μ K‖ ^ 2) 1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc0_le (Real.rpow_nonneg hμ_pos.le _)) hmin0
        _ = μ * (c_cont / 2 * μ ^ (3 / 2 : ℝ) * min (‖tx μ K‖ ^ 2) 1) := by rw [← hμ_pow]; ring

/-- **3D shifted-`θ'` lattice lower bound for projections (`θ' = 0.348`):**
There exists `c₁ > 0` (independent of `n₀`) such that for every `n₀ ≥ 1`, all sufficiently small `η`
and then all sufficiently small `μ`, for all `Ω`, `χ`, and orthogonal projections `0 ≤ Γ ≤ P`:
`c₁ μ^{5/2} ℬ(m) ≤ 𝒬_{0.348}(Γ) - μ Tr(Γ) + |Ω| ∫ e_- dp`. -/
theorem shifted_pair_bound_proj_3D :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
          η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
          ∀ (Ω : Finset (Fin 3 → ℤ)) (χ : (Fin 3 → ℤ) → Fin 2 → ℂ)
            (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
            (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) →
            IsAdmissibleGamma Ω χ Γ → Γ * Γ = Γ →
            c₁ * μ ^ (1 + Dim.d3.toReal / 2) * boundaryB .d3 μ Ω χ ≤
              formQ .d3 (thetaVal .d3 + 0.001) n₀ s₀ Ω χ Γ - μ * Γ.trace.re +
                (Ω.card : ℝ) * ∫ p : TorMom 3, negPartE .d3 n₀ s₀ μ p := by
  obtain ⟨c₀, hc₀, hpair⟩ := exists_lattice_pairJ_lower_3D
  refine ⟨c₀ / 2, by linarith, fun n₀ hn₀ => ?_⟩
  obtain ⟨η₀, hη₀, hη⟩ := hpair n₀ hn₀
  refine ⟨η₀, hη₀, fun η hη_pos hη_le => ?_⟩
  obtain ⟨μ₀, hμ₀, hμs⟩ := hη η hη_pos hη_le
  refine ⟨μ₀, hμ₀, fun μ s₀ hμ_pos hμ_le hs₀ hη1 hη2 Ω χ Γ hχ hΓ hΓidem => ?_⟩
  obtain ⟨ι, _, q, Φ, hq_cont, hqw, hΦ_meas, hΦ_bdd, hU, hJ⟩ :=
    hμs μ s₀ hμ_pos hμ_le hs₀ hη1 hη2
  obtain ⟨n, ψ, hψ_frame, hΓ_tr, hpairQ⟩ :=
    exists_frame_of_admissible_proj_3D n₀ s₀ 0.348 Ω χ hχ Γ hΓ hΓidem
  have h53 := (HubbardTexture.theorem_5_3_lattice q (latW n₀ s₀) hq_cont hqw
    (siteProj3 Ω χ) (siteProj3_isProj Ω χ hχ) (siteProj3_trace_summable Ω χ) ψ hψ_frame
    Φ hΦ_meas hΦ_bdd 0.348 μ (by norm_num) (by norm_num) hμ_pos hU).1
  rw [thetaVal_d3_add, dim_d3_exp μ]
  have hneg : (∫ p : TorMom 3, negPartE .d3 n₀ s₀ μ p) =
      ∫ p : TorMom 3, HubbardTexture.negE (latW n₀ s₀) μ p := rfl
  rw [← hneg, siteProj3_tsum_trace Ω χ hχ, hpairQ, ← hΓ_tr] at h53
  have hB_int : Integrable (fun K : TorMom 3 =>
      (c₀ / 2 * μ ^ (5 / 2 : ℝ)) *
        (min (torMomNormSq K / μ) 1 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2)) volume :=
    (boundaryB_integrable_3D μ Ω χ).const_mul (c₀ / 2 * μ ^ (5 / 2 : ℝ))
  have hB_nn : ∀ K : TorMom 3,
      0 ≤ (c₀ / 2 * μ ^ (5 / 2 : ℝ)) *
        (min (torMomNormSq K / μ) 1 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2) := by
    intro K
    refine mul_nonneg (by positivity) (mul_nonneg ?_ ?_)
    · refine le_min (div_nonneg ?_ hμ_pos.le) zero_le_one
      unfold torMomNormSq
      exact Finset.sum_nonneg fun j _ => sq_nonneg _
    · exact Finset.sum_nonneg fun a _ => sq_nonneg _
  have hae_le : ∀ᵐ K : TorMom 3,
      (((c₀ / 2 * μ ^ (5 / 2 : ℝ)) *
        (min (torMomNormSq K / μ) 1 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2) : ℝ) : EReal) ≤
        (pairZsq (latHatMat (siteProj3 Ω χ)) K : EReal) *
          pairJ volume 0.348 (latW n₀ s₀) μ Φ K := by
    filter_upwards [ae_torMom3_ne_zero] with K hK
    have hz : (1 / 2 : ℝ) * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2 ≤
        pairZsq (latHatMat (siteProj3 Ω χ)) K :=
      pairZsq_proj_ge_half_magHat Ω χ hχ K
    have hJK := hJ K hK
    have hJK_nn : (0 : EReal) ≤ pairJ volume 0.348 (latW n₀ s₀) μ Φ K := by
      refine le_trans ?_ hJK
      rw [EReal.coe_nonneg]
      refine mul_nonneg (by positivity) (le_min (div_nonneg ?_ hμ_pos.le) zero_le_one)
      unfold torMomNormSq
      exact Finset.sum_nonneg fun j _ => sq_nonneg _
    have hmag_nn : 0 ≤ (1 / 2 : ℝ) * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => sq_nonneg _)
    have h1 : (((1 / 2 : ℝ) * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2 : ℝ) : EReal) *
        ((c₀ * μ ^ (5 / 2 : ℝ) * min (torMomNormSq K / μ) 1 : ℝ) : EReal) ≤
        (((1 / 2 : ℝ) * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2 : ℝ) : EReal) *
          pairJ volume 0.348 (latW n₀ s₀) μ Φ K :=
      ereal_mul_le_mul_of_nonneg_left_3D hmag_nn hJK
    have h2 : (((1 / 2 : ℝ) * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2 : ℝ) : EReal) *
        pairJ volume 0.348 (latW n₀ s₀) μ Φ K ≤
        (pairZsq (latHatMat (siteProj3 Ω χ)) K : EReal) *
          pairJ volume 0.348 (latW n₀ s₀) μ Φ K :=
      mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.mpr hz) hJK_nn
    have hmul := le_trans h1 h2
    rw [← EReal.coe_mul] at hmul
    have heq : (c₀ / 2 * μ ^ (5 / 2 : ℝ)) *
        (min (torMomNormSq K / μ) 1 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2) =
        ((1 / 2 : ℝ) * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2) *
          (c₀ * μ ^ (5 / 2 : ℝ) * min (torMomNormSq K / μ) 1) := by ring
    rw [heq]
    exact hmul
  have heint_ge := eintegral_ge_of_ae_ge_3D volume hB_int hB_nn hae_le
  have hint_eq : (∫ K : TorMom 3,
      (c₀ / 2 * μ ^ (5 / 2 : ℝ)) *
        (min (torMomNormSq K / μ) 1 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2)) =
      c₀ / 2 * μ ^ (5 / 2 : ℝ) * boundaryB .d3 μ Ω χ := by
    rw [MeasureTheory.integral_const_mul]
    rfl
  rw [hint_eq] at heint_ge
  exact EReal.coe_le_coe_iff.mp (le_trans heint_ge h53)

end HubbardFerro.Excess
