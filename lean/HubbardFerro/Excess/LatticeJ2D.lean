-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Defs
public import HubbardFerro.Excess.Lemma21Core
public import HubbardFerro.Cert2D.Certificate
public import HubbardPlane.Pair.Theorem
public import HubbardPlane.Limit.Weight
public import HubbardPlane.Limit.Coercive
public import HubbardPlane.Limit.Coord
public import HubbardPlane.Limit.Transfer
public import HubbardPlane.Limit.TorusInt
public import HubbardPlane.Limit.PairTerm
public import HubbardPlane.Limit.RhoInt
public import HubbardPlane.Limit.JBound

/-!
# Section 2 (2D): Retained Lattice `J(K)` Lower Bound at `θ' = 0.535`

Follows `HubbardPlane` (2D pair-function reduction) and Lemma 2.1(ii) for `d = 2`:
uses the kernel-verified continuum lower bound `Cert2D.prop_5_6` (`θ' = 0.535`) together with
`HubbardPlane.theorem_5_3_lattice` (retaining `pairZsq * pairJ`) and `Lemma21Core.pairZsq_signN_eq_two_magHat`
to prove `shifted_pair_bound_proj_2D`.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 800000

namespace HubbardFerro.Excess

open MeasureTheory HubbardCoexistence HubbardPlane
open HubbardTexture (TorMom IsProj IsLatFrame latHatMat latHatVec pairX pairZsq latHat)
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ENNReal

private instance prob_unitAddCircle : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

private instance prob_torMom2 : IsProbabilityMeasure (volume : Measure (TorMom 2)) :=
  inferInstanceAs (IsProbabilityMeasure (volume : Measure (Fin 2 → UnitAddCircle)))

private lemma thetaVal_d2_add : thetaVal .d2 + 0.001 = 0.535 := by
  unfold thetaVal
  norm_num

private lemma dim_d2_exp (μ : ℝ) : μ ^ (1 + Dim.d2.toReal / 2) = μ ^ 2 := by
  have h : (1 + Dim.d2.toReal / 2 : ℝ) = (2 : ℝ) := by
    unfold Dim.toReal
    norm_num
  rw [h, Real.rpow_two]

private lemma scaleAvg_eq_plane (n₀ s₀ : ℕ) (φ : ℕ → ℝ) :
    HubbardFerro.scaleAvg n₀ s₀ φ = HubbardPlane.scaleAvg n₀ s₀ φ := by
  rfl

private lemma multiW_d2_eq_latW (n₀ s₀ : ℕ) (t : TorMom 2) :
    multiW .d2 n₀ s₀ t = latW n₀ s₀ t := by
  rfl

private lemma negPartE_d2_eq_negE (n₀ s₀ : ℕ) (μ : ℝ) (t : TorMom 2) :
    negPartE .d2 n₀ s₀ μ t = HubbardPlane.negE (latW n₀ s₀) μ t := by
  rfl

private def siteProj (Ω : Finset (Fin 2 → ℤ)) (χ : (Fin 2 → ℤ) → Fin 2 → ℂ)
    (x : Fin 2 → ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if x ∈ Ω then rankOneProj (χ x) else 0

private lemma rankOneProj_conjTranspose (v : Fin 2 → ℂ) :
    (rankOneProj v)ᴴ = rankOneProj v := by
  ext i j
  simp [rankOneProj, Matrix.conjTranspose_apply, mul_comm]

private lemma rankOneProj_mul_self (v : Fin 2 → ℂ) (hv : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1) :
    rankOneProj v * rankOneProj v = rankOneProj v := by
  ext i j
  simp only [rankOneProj, Matrix.mul_apply, Matrix.of_apply]
  have hsum : ∑ k : Fin 2, v i * star (v k) * (v k * star (v j)) =
      v i * star (v j) * ∑ k : Fin 2, (star (v k) * v k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum]
  have hnorm : ∑ k : Fin 2, star (v k) * v k = (1 : ℂ) := by
    have h1 : ∀ k : Fin 2, star (v k) * v k = ((‖v k‖ ^ 2 : ℝ) : ℂ) := fun k => by
      rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [h1, ← Complex.ofReal_sum, hv, Complex.ofReal_one]
  rw [hnorm, mul_one]

private lemma rankOneProj_trace_re (v : Fin 2 → ℂ) (hv : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1) :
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

private lemma siteProj_isProj (Ω : Finset (Fin 2 → ℤ)) (χ : (Fin 2 → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) (x : Fin 2 → ℤ) :
    IsProj (siteProj Ω χ x) ∧ (siteProj Ω χ x).trace.re ≤ 1 := by
  unfold siteProj
  by_cases hx : x ∈ Ω
  · simp only [hx, ↓reduceIte]
    refine ⟨⟨rankOneProj_conjTranspose _, rankOneProj_mul_self _ (hχ x hx)⟩, ?_⟩
    rw [rankOneProj_trace_re _ (hχ x hx)]
  · simp only [hx, ↓reduceIte]
    refine ⟨⟨Matrix.conjTranspose_zero, mul_zero 0⟩, ?_⟩
    simp

private lemma siteProj_trace_summable (Ω : Finset (Fin 2 → ℤ)) (χ : (Fin 2 → ℤ) → Fin 2 → ℂ) :
    Summable fun x => (siteProj Ω χ x).trace.re := by
  refine summable_of_ne_finset_zero (s := Ω) fun x hx => ?_
  simp [siteProj, hx]

private lemma siteProj_tsum_trace (Ω : Finset (Fin 2 → ℤ)) (χ : (Fin 2 → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) :
    (∑' x, (siteProj Ω χ x).trace.re) = (Ω.card : ℝ) := by
  rw [tsum_eq_sum (s := Ω) (fun x hx => by simp [siteProj, hx])]
  have hterm : ∀ x ∈ Ω, (siteProj Ω χ x).trace.re = (1 : ℝ) := fun x hx => by
    simp only [siteProj, hx, ↓reduceIte]
    exact rankOneProj_trace_re _ (hχ x hx)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Lower bound on `eintegral` when integrand is a.e. bounded below by a nonnegative integrable real function. -/
private lemma eintegral_ge_of_ae_ge {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {g : α → ℝ} {f : α → EReal}
    (hg_int : Integrable g ν) (hg_nn : ∀ x, 0 ≤ g x)
    (hle : ∀ᵐ x ∂ν, (g x : EReal) ≤ f x) :
    ((∫ x, g x ∂ν : ℝ) : EReal) ≤ HubbardPlane.eintegral ν f := by
  unfold HubbardPlane.eintegral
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

private lemma boundaryB_integrable (μ : ℝ) (Ω : Finset (Fin 2 → ℤ))
    (χ : (Fin 2 → ℤ) → Fin 2 → ℂ) :
    Integrable (fun K : TorMom 2 =>
      min (torMomNormSq K / μ) 1 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2) volume := by
  have hcont : Continuous (fun K : TorMom 2 =>
      min (torMomNormSq K / μ) 1 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2) := by
    refine Continuous.mul ?_ ?_
    · refine Continuous.min ?_ continuous_const
      unfold torMomNormSq
      refine (continuous_finsetSum _ fun j _ => ?_).div_const μ
      exact ((continuous_const.mul ((continuous_apply j).dist continuous_const)).pow 2)
    · refine continuous_finsetSum _ fun a _ => ?_
      unfold magHat
      refine (continuous_finsetSum _ fun x _ => ?_).norm.pow 2
      exact (UnitAddTorus.mFourier (-x)).continuous.mul continuous_const
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma ae_torMom2_ne_zero : ∀ᵐ K : TorMom 2, K ≠ 0 := by
  have hmap := HubbardPlane.map_tx (μ := 1) zero_lt_one
  have h0 : (volume : Measure (TorMom 2)) ({0} : Set (TorMom 2)) = 0 := by
    have hsub : ({0} : Set (TorMom 2)) ⊆ (tx 1) ⁻¹' ({tx 1 0} : Set (Mom 2)) := by
      intro K hK
      rw [Set.mem_singleton_iff] at hK
      subst hK
      simp
    refine measure_mono_null hsub ?_
    rw [← Measure.map_apply (measurable_tx 1) (MeasurableSet.singleton _), hmap]
    rw [Measure.smul_apply, Measure.restrict_apply (MeasurableSet.singleton _)]
    have hvol0 : (volume : Measure (Mom 2)) ({tx 1 0} : Set (Mom 2)) = 0 := by
      have : Nontrivial (Mom 2) := ⟨0, EuclideanSpace.single 0 1, fun h => by
        have h1 := congrFun (congrArg WithLp.ofLp h) 0
        simp at h1⟩
      exact measure_singleton (tx 1 0)
    have hsub2 : ({tx 1 0} ∩ boxS 1 : Set (Mom 2)) ⊆ ({tx 1 0} : Set (Mom 2)) :=
      Set.inter_subset_left
    have hm0 : HubbardPlane.momMeasure 2 ({tx 1 0} ∩ boxS 1 : Set (Mom 2)) = 0 := by
      refine measure_mono_null hsub2 ?_
      unfold HubbardPlane.momMeasure
      rw [Measure.smul_apply, hvol0, smul_zero]
    rw [hm0, smul_zero]
  rw [ae_iff]
  have hset : {K : TorMom 2 | ¬K ≠ 0} = ({0} : Set (TorMom 2)) := by ext K; simp
  rw [hset]
  exact h0

private lemma ereal_mul_le_mul_of_nonneg_left {a b : EReal} {c : ℝ} (hc : 0 ≤ c) (hab : a ≤ b) :
    (c : EReal) * a ≤ (c : EReal) * b :=
  mul_le_mul_of_nonneg_left hab (EReal.coe_nonneg.mpr hc)

private lemma projMat_herm_2D (Ω : Finset (Fin 2 → ℤ)) (χ : (Fin 2 → ℤ) → Fin 2 → ℂ) :
    (projMat Ω χ)ᴴ = projMat Ω χ := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [Matrix.conjTranspose_apply, projMat, Matrix.of_apply]
  by_cases h : y = x
  · subst h; simp [rankOneProj, mul_comm]
  · have h' : x ≠ y := Ne.symm h
    simp [h, h']

private lemma projMat_idem_2D (Ω : Finset (Fin 2 → ℤ)) (χ : (Fin 2 → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) :
    projMat Ω χ * projMat Ω χ = projMat Ω χ := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [Matrix.mul_apply, projMat, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      have h := congrFun (congrFun (rankOneProj_mul_self (χ x.1) (hχ x.1 x.2)) i) j
      simpa [Matrix.mul_apply] using h
    · simp [hxy]
  · intro z _ hzx
    have hxz : x ≠ z := hzx.symm
    simp [hxz]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma finsupp_quad_eq_dotProduct_2D {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (v : ι →₀ ℂ) :
    (v.sum fun i xi => v.sum fun j xj => star xi * A i j * xj) = star (⇑v) ⬝ᵥ A *ᵥ (⇑v) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma star_dot_self_eq_zero_2D {ι : Type*} [Fintype ι] {v : ι → ℂ}
    (h : (star v ⬝ᵥ v).re = 0) : v = 0 := by
  have hsum : ∑ a : ι, ‖v a‖ ^ 2 = 0 := by
    rw [← h, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.star_apply]
    exact (HubbardPlane.star_mul_re (v a)).symm
  ext a
  have ha : ‖v a‖ ^ 2 = 0 := by
    have hle := Finset.single_le_sum (f := fun b : ι => ‖v b‖ ^ 2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ a)
    linarith [sq_nonneg ‖v a‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ha)

private lemma pairSN_int_siteProj {n : ℕ} (Ω : Finset (Fin 2 → ℤ))
    (χ : (Fin 2 → ℤ) → Fin 2 → ℂ) (ψ : Fin n → (Fin 2 → ℤ) → Fin 2 → ℂ)
    (h0 : ∀ j x, x ∉ Ω → ψ j x = 0) (k : Z2) :
    HasInt ((volume : Measure (TorMom 2)).prod (volume : Measure (TorMom 2)))
      (fun z => ‖(UnitAddTorus.mFourier k (z.1 - z.2) : ℂ) - 1‖ ^ 2 *
        pairSN (latHatMat fun x => signN (siteProj Ω χ x)) (fun j => latHatVec (ψ j)) z.1 z.2)
      (∑ j, 2 * (2 * ∑ y ∈ Ω, formN (siteProj Ω χ y) (ψ j y) -
        ∑ y ∈ Ω, formN (siteProj Ω χ y) (ψ j (y + k)) -
        ∑ y ∈ Ω, formN (siteProj Ω χ y) (ψ j (y - k)))) := by
  have hN : ∀ x, x ∉ Ω → signN (siteProj Ω χ x) = 0 := fun x hx => by
    simp [siteProj, hx, signN]
  have h0' : ∀ j x, x ∉ Ω → trev (ψ j x) = 0 := fun j x hx => by
    rw [h0 j x hx]; ext i; fin_cases i <;> simp [trev]
  have A := fun j => second_int Ω (fun x => signN (siteProj Ω χ x)) hN (ψ j) (h0 j) k
  have B := fun j => second_int Ω (fun x => signN (siteProj Ω χ x)) hN (fun x => trev (ψ j x)) (h0' j) k
  refine (HasInt.sum Finset.univ fun j => (A j).sub (B j)).congr (fun z => ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · have e : ∀ φ : Fin n → Z2 → Fin 2 → ℂ,
        pairX (latHatMat fun x => signN (siteProj Ω χ x)) (fun j => latHatVec (φ j)) z.1 z.2 =
        ∑ j, (kerN (fun x => signN (siteProj Ω χ x)) (φ j) z).re := fun φ => Complex.re_sum _ _
    have e' : (fun j => trevHat (latHatVec (ψ j))) = fun j => latHatVec fun x => trev (ψ j x) :=
      funext fun j => trevHat_latHatVec Ω (ψ j) (h0 j)
    rw [pairSN, e', e ψ, e fun j x => trev (ψ j x), ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _
  · have t : ∀ g : Z2 → Z2,
        ∑ y ∈ Ω, (star (trev (ψ j (g y))) ⬝ᵥ signN (siteProj Ω χ y) *ᵥ trev (ψ j (g y))).re =
        -∑ y ∈ Ω, formN (siteProj Ω χ y) (ψ j (g y)) := by
      intro g
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ => formN_trev _ _
    rw [t fun y => y, t fun y => y + k, t fun y => y - k]
    unfold formN
    ring

/-- Frame decomposition and `timeQ = formQ` identity for an admissible projection `Γ`. -/
private lemma exists_frame_of_admissible_proj
    (n₀ s₀ : ℕ) (θ : ℝ)
    (Ω : Finset (Fin 2 → ℤ)) (χ : (Fin 2 → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ)
    (hΓ : IsAdmissibleGamma Ω χ Γ) (hΓidem : Γ * Γ = Γ) :
    ∃ (n : ℕ) (ψ : Fin n → (Fin 2 → ℤ) → Fin 2 → ℂ),
      IsLatFrame (siteProj Ω χ) ψ ∧
      Γ.trace.re = (n : ℝ) ∧
      timeQ volume θ (latW n₀ s₀) (latHatMat fun x => signN (siteProj Ω χ x))
        (fun j => latHatVec (ψ j)) = formQ .d2 θ n₀ s₀ Ω χ Γ := by
  classical
  let hΓh := hΓ.1.isHermitian
  let e : (↥Ω × Fin 2) → (↥Ω × Fin 2) → ℂ := fun k => (hΓh.eigenvectorBasis k).ofLp
  have hon : ∀ k l, star (e k) ⬝ᵥ e l = if k = l then 1 else 0 := by
    intro k l
    have h1 := orthonormal_iff_ite.mp hΓh.eigenvectorBasis.orthonormal k l
    rw [← h1]
    exact ((EuclideanSpace.inner_eq_star_dotProduct _ _).trans (dotProduct_comm _ _)).symm
  have heig01 : ∀ k, hΓh.eigenvalues k = 0 ∨ hΓh.eigenvalues k = 1 := by
    intro k
    have h1 : Γ *ᵥ e k = hΓh.eigenvalues k • e k := hΓh.mulVec_eigenvectorBasis k
    have h2 : Γ *ᵥ (Γ *ᵥ e k) = (hΓh.eigenvalues k * hΓh.eigenvalues k) • e k := by
      rw [h1, Matrix.mulVec_smul, h1, smul_smul]
    rw [Matrix.mulVec_mulVec, hΓidem, h1] at h2
    have h3 := congrArg (fun v => star (e k) ⬝ᵥ v) h2
    simp only [dotProduct_smul, hon k k, Complex.real_smul] at h3
    have h4 : hΓh.eigenvalues k * hΓh.eigenvalues k = hΓh.eigenvalues k := by
      have := congrArg Complex.re h3
      simpa using this.symm
    rcases mul_eq_zero.mp (by linarith : hΓh.eigenvalues k * (hΓh.eigenvalues k - 1) = 0) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hfix : ∀ k, hΓh.eigenvalues k = 1 → projMat Ω χ *ᵥ e k = e k := by
    intro k hk1
    let P := projMat Ω χ
    have hPh : Pᴴ = P := projMat_herm_2D Ω χ
    have hPp : P * P = P := projMat_idem_2D Ω χ hχ
    let w : ↥Ω × Fin 2 → ℂ := (1 - P) *ᵥ e k
    have hPw : P *ᵥ w = 0 := by
      simp only [w, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hPp, sub_self,
        Matrix.zero_mulVec]
    have hle0 : (star w ⬝ᵥ Γ *ᵥ w).re ≤ 0 := by
      have hpos := hΓ.2.2 (Finsupp.equivFunOnFinite.symm w)
      rw [finsupp_quad_eq_dotProduct_2D] at hpos
      have hre : 0 ≤ (star w ⬝ᵥ (P - Γ) *ᵥ w).re := (Complex.le_def.mp hpos).1
      rw [Matrix.sub_mulVec, hPw, zero_sub, dotProduct_neg, Complex.neg_re] at hre
      linarith
    have hsq : star w ⬝ᵥ Γ *ᵥ w = star (Γ *ᵥ w) ⬝ᵥ (Γ *ᵥ w) := by
      symm
      rw [Matrix.star_mulVec, hΓh.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hΓidem]
    have hge0 : 0 ≤ (star w ⬝ᵥ Γ *ᵥ w).re := by
      rw [hsq, dotProduct, Complex.re_sum]
      exact Finset.sum_nonneg fun a _ => by simp only [Pi.star_apply, HubbardPlane.star_mul_re]; positivity
    have hΓw0 : Γ *ᵥ w = 0 := star_dot_self_eq_zero_2D (by rw [← hsq]; linarith)
    have h1Ph : (1 - P)ᴴ = 1 - P := by simp [Matrix.conjTranspose_sub, hPh]
    have h1Pp : (1 - P) * (1 - P) = 1 - P := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPp]; abel
    have hww : star w ⬝ᵥ w = 0 := by
      have hΓe : Γ *ᵥ e k = e k := by
        have := hΓh.mulVec_eigenvectorBasis k
        rw [hk1, one_smul] at this
        exact this
      calc star w ⬝ᵥ w
          = (star (e k) ᵥ* (1 - P)ᴴ) ⬝ᵥ ((1 - P) *ᵥ e k) := by simp only [w, Matrix.star_mulVec]
        _ = star (e k) ⬝ᵥ ((1 - P)ᴴ * (1 - P)) *ᵥ e k := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = star (e k) ⬝ᵥ w := by rw [h1Ph, h1Pp]
        _ = star (Γ *ᵥ e k) ⬝ᵥ w := by rw [hΓe]
        _ = star (e k) ⬝ᵥ (Γ *ᵥ w) := by rw [Matrix.star_mulVec, hΓh.eq, ← Matrix.dotProduct_mulVec]
        _ = 0 := by rw [hΓw0, dotProduct_zero]
    have hw0 : w = 0 := star_dot_self_eq_zero_2D (by rw [hww]; simp)
    have hsub : e k - P *ᵥ e k = 0 := by simpa [w, Matrix.sub_mulVec, Matrix.one_mulVec] using hw0
    exact (sub_eq_zero.mp hsub).symm
  let S : Finset (↥Ω × Fin 2) := Finset.univ.filter fun k => hΓh.eigenvalues k = 1
  let n : ℕ := S.card
  let eqv : Fin n ≃ ↥S := S.equivFin.symm
  let ψ : Fin n → (Fin 2 → ℤ) → Fin 2 → ℂ := fun j x i =>
    if hx : x ∈ Ω then e (eqv j).1 (⟨x, hx⟩, i) else 0
  have hψ0 : ∀ j x, x ∉ Ω → ψ j x = 0 := fun j x hx => by
    funext i; simp [ψ, hx]
  have hΓ_decomp : ∀ a b : ↥Ω × Fin 2, Γ a b = ∑ j : Fin n, e (eqv j).1 a * star (e (eqv j).1 b) := by
    let M : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ :=
      Matrix.of fun a b => ∑ j : Fin n, e (eqv j).1 a * star (e (eqv j).1 b)
    have hMeig : ∀ k, Γ *ᵥ e k = M *ᵥ e k := by
      intro k
      have h1 : Γ *ᵥ e k = (hΓh.eigenvalues k : ℂ) • e k := by
        have := hΓh.mulVec_eigenvectorBasis k
        ext a; simpa [Complex.real_smul] using congrFun this a
      have h2 : M *ᵥ e k = (∑ j : Fin n, (if (eqv j).1 = k then (1 : ℂ) else 0)) • e k := by
        ext a
        simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
        calc ∑ b, (∑ j : Fin n, e (eqv j).1 a * star (e (eqv j).1 b)) * e k b
            = ∑ j : Fin n, e (eqv j).1 a * (star (e (eqv j).1) ⬝ᵥ e k) := by
                simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
                exact Finset.sum_congr rfl fun b _ => by ring
          _ = ∑ j : Fin n, (if (eqv j).1 = k then (1 : ℂ) else 0) * e k a := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hon]
                by_cases hj : (eqv j).1 = k
                · rw [hj]; simp
                · simp [hj]
          _ = (∑ j : Fin n, if (eqv j).1 = k then (1 : ℂ) else 0) * e k a := (Finset.sum_mul _ _ _).symm
      rw [h1, h2]
      congr 1
      rcases heig01 k with hk0 | hk1
      · rw [hk0, Complex.ofReal_zero]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : (eqv j).1 ≠ k := fun h => by
          have hj1 : hΓh.eigenvalues (eqv j).1 = 1 := (Finset.mem_filter.mp (eqv j).2).2
          rw [h, hk0] at hj1; norm_num at hj1
        simp [hne]
      · rw [hk1, Complex.ofReal_one]
        have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk1⟩
        let j0 : Fin n := eqv.symm ⟨k, hkS⟩
        rw [Finset.sum_eq_single j0]
        · have : (eqv j0).1 = k := by simp [j0]
          simp [this]
        · intro j _ hjj0
          have hne : (eqv j).1 ≠ k := fun h => hjj0 (eqv.injective (Subtype.ext (by simp [j0, h])))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ j0) h
    have hMall : ∀ x : ↥Ω × Fin 2 → ℂ, Γ *ᵥ x = M *ᵥ x := by
      intro x
      let x' : EuclideanSpace ℂ (↥Ω × Fin 2) := WithLp.toLp 2 x
      have hx : x = ∑ k, hΓh.eigenvectorBasis.repr x' k • e k := by
        have := congrArg WithLp.ofLp (hΓh.eigenvectorBasis.sum_repr x').symm
        simpa [x', e] using this
      rw [hx, Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hMeig k]
    intro a b
    have h := congrFun (hMall (Pi.single b 1)) a
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, M, Matrix.of_apply] at h
    exact h
  have hΓ_psi : ∀ (x y : ↥Ω) (a b : Fin 2), Γ (x, a) (y, b) = ∑ j : Fin n, ψ j x.1 a * star (ψ j y.1 b) := by
    intro x y a b
    rw [hΓ_decomp (x, a) (y, b)]
    refine Finset.sum_congr rfl fun j _ => by simp [ψ, x.2, y.2]
  have hframe : IsLatFrame (siteProj Ω χ) ψ := by
    refine ⟨?_, ?_, ?_⟩
    · intro j a
      refine summable_of_ne_finset_zero (s := Ω) fun x hx => ?_
      simp [ψ, hx]
    · intro i j
      rw [tsum_eq_sum (s := Ω) (fun x hx => by simp [hψ0 i x hx, hψ0 j x hx])]
      have hsum : (∑ x ∈ Ω, star (ψ i x) ⬝ᵥ ψ j x) = star (e (eqv i).1) ⬝ᵥ e (eqv j).1 := by
        rw [← Finset.sum_coe_sort Ω]
        simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
        simp [ψ, x.2]
      rw [hsum, hon]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (eqv i).1 ≠ (eqv j).1 := fun h => hij (eqv.injective (Subtype.ext h))
        rw [ite_eq_right hne, ite_eq_right hij]
    · intro j x
      by_cases hx : x ∈ Ω
      · have hPeq := hfix (eqv j).1 (Finset.mem_filter.mp (eqv j).2).2
        ext a
        have ha := congrFun hPeq (⟨x, hx⟩, a)
        simp only [Matrix.mulVec, dotProduct, projMat, Matrix.of_apply, Fintype.sum_prod_type] at ha
        rw [Finset.sum_eq_single (⟨x, hx⟩ : ↥Ω)] at ha
        · simp only [siteProj, hx, ↓reduceIte, Matrix.mulVec, dotProduct]
          simpa [ψ, hx] using ha
        · intro y _ hyx
          have hxy : (⟨x, hx⟩ : ↥Ω) ≠ y := Ne.symm hyx
          simp [hxy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [siteProj, hx, hψ0 j x hx]
  have htrace : Γ.trace.re = (n : ℝ) := by
    have htr : Γ.trace = (n : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
      simp_rw [hΓ_psi]
      calc ∑ x : ↥Ω, ∑ a : Fin 2, ∑ j : Fin n, ψ j x.1 a * star (ψ j x.1 a)
          = ∑ j : Fin n, ∑ x : ↥Ω, ∑ a : Fin 2, star (ψ j x.1 a) * ψ j x.1 a := by
              calc _ = ∑ x : ↥Ω, ∑ j : Fin n, ∑ a : Fin 2, ψ j x.1 a * star (ψ j x.1 a) :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ j : Fin n, ∑ x : ↥Ω, ∑ a : Fin 2, ψ j x.1 a * star (ψ j x.1 a) := Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ = ∑ j : Fin n, (1 : ℂ) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have ho := hframe.orthonormal j j
              simp only [↓reduceIte] at ho
              rw [tsum_eq_sum (s := Ω) (fun x hx => by simp [hψ0 j x hx]), ← Finset.sum_coe_sort Ω] at ho
              exact ho
        _ = (n : ℂ) := by simp
    rw [htr]; simp
  have htimeQ : timeQ volume θ (latW n₀ s₀) (latHatMat fun x => signN (siteProj Ω χ x))
      (fun j => latHatVec (ψ j)) = formQ .d2 θ n₀ s₀ Ω χ Γ := by
    -- Term 1: kinetic part matches `momTrace` pointwise
    have hkin : ∫ p : TorMom 2, latW n₀ s₀ p * ∑ j : Fin n, ∑ a : Fin 2, ‖latHatVec (ψ j) p a‖ ^ 2 =
        momTrace (multiW .d2 n₀ s₀) Ω Γ := by
      unfold momTrace
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [multiW_d2_eq_latW]
      congr 1
      have hsum : ((∑ j : Fin n, ∑ a : Fin 2, ‖latHatVec (ψ j) p a‖ ^ 2 : ℝ) : ℂ) =
          ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ a : Fin 2,
            (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ (x, a) (y, a) := by
        have hhat : ∀ j a, latHatVec (ψ j) p a = ∑ x : ↥Ω, (UnitAddTorus.mFourier (-x.1) p : ℂ) * ψ j x.1 a := by
          intro j a
          unfold latHatVec latHat
          rw [tsum_eq_sum (s := Ω) (fun x hx => by simp [hψ0 j x hx]), ← Finset.sum_coe_sort Ω]
        have hnorm : ∀ j a, ((‖latHatVec (ψ j) p a‖ ^ 2 : ℝ) : ℂ) =
            ∑ x : ↥Ω, ∑ y : ↥Ω, (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (ψ j x.1 a * star (ψ j y.1 a)) := by
          intro j a
          rw [Complex.sq_norm, ← Complex.mul_conj, hhat j a, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [map_mul, ← UnitAddTorus.mFourier_neg, neg_neg]
          have hmf : (UnitAddTorus.mFourier (-x.1) p : ℂ) * UnitAddTorus.mFourier y.1 p =
              UnitAddTorus.mFourier (y.1 - x.1) p := by
            rw [← UnitAddTorus.mFourier_add, neg_add_eq_sub]
          calc (UnitAddTorus.mFourier (-x.1) p : ℂ) * ψ j x.1 a *
                  (UnitAddTorus.mFourier y.1 p * star (ψ j y.1 a))
              = ((UnitAddTorus.mFourier (-x.1) p : ℂ) * UnitAddTorus.mFourier y.1 p) *
                  (ψ j x.1 a * star (ψ j y.1 a)) := by ring
            _ = _ := by rw [hmf]
        simp_rw [Complex.ofReal_sum, hnorm, hΓ_psi, Finset.mul_sum]
        calc ∑ j : Fin n, ∑ a : Fin 2, ∑ x : ↥Ω, ∑ y : ↥Ω,
                (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (ψ j x.1 a * star (ψ j y.1 a))
            = ∑ j : Fin n, ∑ x : ↥Ω, ∑ a : Fin 2, ∑ y : ↥Ω,
                (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (ψ j x.1 a * star (ψ j y.1 a)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j : Fin n, ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ a : Fin 2,
                (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (ψ j x.1 a * star (ψ j y.1 a)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ x : ↥Ω, ∑ j : Fin n, ∑ y : ↥Ω, ∑ a : Fin 2,
                (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (ψ j x.1 a * star (ψ j y.1 a)) := Finset.sum_comm
          _ = ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ j : Fin n, ∑ a : Fin 2,
                (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (ψ j x.1 a * star (ψ j y.1 a)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [← Complex.ofReal_re (∑ j : Fin n, ∑ a : Fin 2, ‖latHatVec (ψ j) p a‖ ^ 2), hsum]
      rfl
    -- Term 2: turning energy double integral matches `turnW`
    set c : (Σ _ : ℕ, ℕ) → ℝ := fun q => scaleC n₀ s₀ q.1 * (1 / (q.2 : ℝ) ^ 2) with hcdef
    have hW : ∀ t, latW n₀ s₀ t =
        ∑ a : Fin 2, ∑ q ∈ scaleSet n₀ s₀, c q * ‖(UnitAddTorus.mFourier (stepZ q.2 a) t : ℂ) - 1‖ ^ 2 := by
      intro t
      unfold latW
      refine Finset.sum_congr rfl fun a _ => (scaleAvg_eq _ _ _).trans (Finset.sum_congr rfl fun q _ => ?_)
      rw [hcdef]; ring
    have hB : HasInt ((volume : Measure (TorMom 2)).prod (volume : Measure (TorMom 2)))
        (fun z => latW n₀ s₀ (z.1 - z.2) *
          pairSN (latHatMat fun x => signN (siteProj Ω χ x)) (fun j => latHatVec (ψ j)) z.1 z.2)
        (∑ a : Fin 2, ∑ q ∈ scaleSet n₀ s₀, c q * ∑ j : Fin n,
          2 * (2 * ∑ y ∈ Ω, formN (siteProj Ω χ y) (ψ j y) -
            ∑ y ∈ Ω, formN (siteProj Ω χ y) (ψ j (y + stepZ q.2 a)) -
            ∑ y ∈ Ω, formN (siteProj Ω χ y) (ψ j (y - stepZ q.2 a)))) := by
      refine (HasInt.sum Finset.univ fun a : Fin 2 => HasInt.sum (scaleSet n₀ s₀) fun q =>
        HasInt.mulR (c q) (pairSN_int_siteProj Ω χ ψ hψ0 (stepZ q.2 a))).congr (fun z => ?_) rfl
      rw [hW, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => mul_assoc _ _ _
    have hshift : ∀ (k : Z2),
        (∑ j : Fin n, 2 * (2 * ∑ y ∈ Ω, formN (siteProj Ω χ y) (ψ j y) -
          ∑ y ∈ Ω, formN (siteProj Ω χ y) (ψ j (y + k)) -
          ∑ y ∈ Ω, formN (siteProj Ω χ y) (ψ j (y - k)))) =
        2 * ∑ x : ↥Ω,
          (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            signN (siteProj Ω χ (x.1 + k)) - signN (siteProj Ω χ (x.1 - k))) *
            Matrix.of fun r c => Γ (x, r) (x, c)).trace.re := by
      intro k
      have hterm_j : ∀ j : Fin n,
          2 * ∑ y ∈ Ω, formN (siteProj Ω χ y) (ψ j y) -
            ∑ y ∈ Ω, formN (siteProj Ω χ y) (ψ j (y + k)) -
            ∑ y ∈ Ω, formN (siteProj Ω χ y) (ψ j (y - k)) =
          ∑ x : ↥Ω, (star (ψ j x.1) ⬝ᵥ
            (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
              signN (siteProj Ω χ (x.1 + k)) - signN (siteProj Ω χ (x.1 - k))) *ᵥ ψ j x.1)).re := by
        intro j
        have hdiag : ∑ y ∈ Ω, formN (siteProj Ω χ y) (ψ j y) =
            ∑ x : ↥Ω, (star (ψ j x.1) ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ψ j x.1)).re := by
          rw [← Finset.sum_coe_sort Ω]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hPx : siteProj Ω χ x.1 *ᵥ ψ j x.1 = ψ j x.1 := hframe.carried j x.1
          have htr : (siteProj Ω χ x.1).trace = 1 := by
            simp only [siteProj, x.2, ↓reduceIte]
            have h1 : (rankOneProj (χ x.1)).trace.re = 1 := rankOneProj_trace_re _ (hχ x.1 x.2)
            have h2 : (rankOneProj (χ x.1)).trace.im = 0 := by
              simp only [Matrix.trace, Matrix.diag, rankOneProj, Matrix.of_apply, Complex.im_sum]
              refine Finset.sum_eq_zero fun i _ => ?_
              have hc : χ x.1 i * star (χ x.1 i) = ((‖χ x.1 i‖ ^ 2 : ℝ) : ℂ) := by
                rw [mul_comm, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
              rw [hc, Complex.ofReal_im]
            exact Complex.ext (by simpa using h1) (by simpa using h2)
          have hNx : signN (siteProj Ω χ x.1) *ᵥ ψ j x.1 = ψ j x.1 := by
            rw [signN, htr, one_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hPx, two_smul]
            abel
          unfold formN
          rw [hNx, Matrix.one_mulVec]
        have hplus : ∑ y ∈ Ω, formN (siteProj Ω χ y) (ψ j (y + k)) =
            ∑ x : ↥Ω, (star (ψ j x.1) ⬝ᵥ signN (siteProj Ω χ (x.1 - k)) *ᵥ ψ j x.1).re := by
          have hs1 : HasSum (fun y => formN (siteProj Ω χ y) (ψ j (y + k)))
              (∑ y ∈ Ω, formN (siteProj Ω χ y) (ψ j (y + k))) :=
            hasSum_sum_of_ne_finset_zero fun y hy => by simp [siteProj, hy, formN_zero]
          have hs2 : HasSum (fun x => formN (siteProj Ω χ (x - k)) (ψ j x))
              (∑ x ∈ Ω, formN (siteProj Ω χ (x - k)) (ψ j x)) :=
            hasSum_sum_of_ne_finset_zero fun x hx => by simp [hψ0 j x hx, formN_vec_zero]
          have hs3 := ((Equiv.subRight k).hasSum_iff (f := fun y => formN (siteProj Ω χ y) (ψ j (y + k)))).mpr hs1
          have heq : (fun y => formN (siteProj Ω χ y) (ψ j (y + k))) ∘ Equiv.subRight k =
              fun x => formN (siteProj Ω χ (x - k)) (ψ j x) := by
            funext x; simp [Function.comp_apply]
          rw [heq] at hs3
          rw [hs3.unique hs2, ← Finset.sum_coe_sort Ω]
          rfl
        have hminus : ∑ y ∈ Ω, formN (siteProj Ω χ y) (ψ j (y - k)) =
            ∑ x : ↥Ω, (star (ψ j x.1) ⬝ᵥ signN (siteProj Ω χ (x.1 + k)) *ᵥ ψ j x.1).re := by
          have hs1 : HasSum (fun y => formN (siteProj Ω χ y) (ψ j (y - k)))
              (∑ y ∈ Ω, formN (siteProj Ω χ y) (ψ j (y - k))) :=
            hasSum_sum_of_ne_finset_zero fun y hy => by simp [siteProj, hy, formN_zero]
          have hs2 : HasSum (fun x => formN (siteProj Ω χ (x + k)) (ψ j x))
              (∑ x ∈ Ω, formN (siteProj Ω χ (x + k)) (ψ j x)) :=
            hasSum_sum_of_ne_finset_zero fun x hx => by simp [hψ0 j x hx, formN_vec_zero]
          have hs3 := ((Equiv.addRight k).hasSum_iff (f := fun y => formN (siteProj Ω χ y) (ψ j (y - k)))).mpr hs1
          have heq : (fun y => formN (siteProj Ω χ y) (ψ j (y - k))) ∘ Equiv.addRight k =
              fun x => formN (siteProj Ω χ (x + k)) (ψ j x) := by
            funext x; simp [Function.comp_apply]
          rw [heq] at hs3
          rw [hs3.unique hs2, ← Finset.sum_coe_sort Ω]
          rfl
        rw [hdiag, hplus, hminus, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          zero_mul, sub_zero]
        ring
      simp_rw [hterm_j, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      set M : Matrix (Fin 2) (Fin 2) ℂ :=
        (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          signN (siteProj Ω χ (x.1 + k)) - signN (siteProj Ω χ (x.1 - k))
      rw [← Complex.re_sum]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.of_apply, hΓ_psi]
      calc ∑ j : Fin n, ∑ r : Fin 2, star (ψ j x.1 r) * ∑ c : Fin 2, M r c * ψ j x.1 c
          = ∑ j : Fin n, ∑ r : Fin 2, ∑ c : Fin 2, M r c * (ψ j x.1 c * star (ψ j x.1 r)) :=
              Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ r : Fin 2, ∑ c : Fin 2, ∑ j : Fin n, M r c * (ψ j x.1 c * star (ψ j x.1 r)) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = ∑ r : Fin 2, ∑ c : Fin 2, M r c * ∑ j : Fin n, ψ j x.1 c * star (ψ j x.1 r) :=
              Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
    have hturn : (θ / 8) * ∫ z : TorMom 2 × TorMom 2, latW n₀ s₀ (z.1 - z.2) *
        pairSN (latHatMat fun x => signN (siteProj Ω χ x)) (fun j => latHatVec (ψ j)) z.1 z.2
        ∂((volume : Measure (TorMom 2)).prod volume) =
        θ * turnW .d2 n₀ s₀ Ω χ Γ := by
      rw [hB.val]
      simp_rw [hshift]
      unfold turnW
      simp only [reduceCtorEq, ↓reduceIte]
      have havg : ∀ a : Fin 2,
          scaleAvg n₀ s₀ (fun s => (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ω,
            (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
              signN (siteProj Ω χ (x.1 + Pi.single a (s : ℤ))) -
              signN (siteProj Ω χ (x.1 - Pi.single a (s : ℤ)))) *
              Matrix.of fun r c => Γ (x, r) (x, c)).trace.re) =
          ∑ q ∈ scaleSet n₀ s₀, c q * ∑ x : ↥Ω,
            (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
              signN (siteProj Ω χ (x.1 + stepZ q.2 a)) -
              signN (siteProj Ω χ (x.1 - stepZ q.2 a))) *
              Matrix.of fun r c => Γ (x, r) (x, c)).trace.re := by
        intro a
        rw [scaleAvg_eq_plane, scaleAvg_eq]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hcdef, mul_assoc]; rfl
      have hgoal : (∑ a : Fin 2, ∑ q ∈ scaleSet n₀ s₀, c q * (2 * ∑ x : ↥Ω,
          (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            signN (siteProj Ω χ (x.1 + stepZ q.2 a)) -
            signN (siteProj Ω χ (x.1 - stepZ q.2 a))) *
            Matrix.of fun r c => Γ (x, r) (x, c)).trace.re)) =
          2 * ∑ a : Fin 2, scaleAvg n₀ s₀ (fun s => (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ω,
            (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
              signN (siteProj Ω χ (x.1 + Pi.single a (s : ℤ))) -
              signN (siteProj Ω χ (x.1 - Pi.single a (s : ℤ)))) *
              Matrix.of fun r c => Γ (x, r) (x, c)).trace.re) := by
        simp_rw [havg]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      change (θ / 8) * (∑ a : Fin 2, ∑ q ∈ scaleSet n₀ s₀, c q * (2 * ∑ x : ↥Ω,
          (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            signN (siteProj Ω χ (x.1 + stepZ q.2 a)) -
            signN (siteProj Ω χ (x.1 - stepZ q.2 a))) *
            Matrix.of fun r c => Γ (x, r) (x, c)).trace.re)) = _
      rw [hgoal]
      set Tsum := ∑ a : Fin 2, scaleAvg n₀ s₀ (fun s => (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ω,
            (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
              signN (siteProj Ω χ (x.1 + Pi.single a (s : ℤ))) -
              signN (siteProj Ω χ (x.1 - Pi.single a (s : ℤ)))) *
              Matrix.of fun r c => Γ (x, r) (x, c)).trace.re)
      change (θ / 8) * (2 * Tsum) = θ * ((1 / 4 : ℝ) * Tsum)
      ring
    unfold timeQ formQ
    rw [hkin, hturn]
  exact ⟨n, ψ, hframe, htrace, htimeQ⟩

/-! ### Block 2A: 1D multiscale dispersion `W1`, coordinate map `fT` / `Tmap`, and `S` bounds -/

private def phi1 (σ u : ℝ) : ℝ := (2 - 2 * Real.cos (σ * u)) / σ ^ 2

private def W1 (n₀ s₀ : ℕ) (μ : ℝ) (u : ℝ) : ℝ :=
  HubbardPlane.scaleAvg n₀ s₀ fun s => phi1 ((s : ℝ) * Real.sqrt μ) u

private def W1' (n₀ s₀ : ℕ) (μ : ℝ) (u : ℝ) : ℝ :=
  HubbardPlane.scaleAvg n₀ s₀ fun s =>
    2 * Real.sin ((s : ℝ) * Real.sqrt μ * u) / ((s : ℝ) * Real.sqrt μ)

private def W1'' (n₀ s₀ : ℕ) (μ : ℝ) (u : ℝ) : ℝ :=
  HubbardPlane.scaleAvg n₀ s₀ fun s => 2 * Real.cos ((s : ℝ) * Real.sqrt μ * u)

private def W1''' (n₀ s₀ : ℕ) (μ : ℝ) (u : ℝ) : ℝ :=
  HubbardPlane.scaleAvg n₀ s₀ fun s =>
    -2 * ((s : ℝ) * Real.sqrt μ) * Real.sin ((s : ℝ) * Real.sqrt μ * u)

private lemma sin_sub_le_cube (y : ℝ) (hy : 0 ≤ y) : y - y ^ 3 / 6 ≤ Real.sin y := by
  let g : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hg : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_sin.sub (continuous_id.sub ((continuous_id.pow 3).div_const 6))).continuousOn
    · exact (Real.differentiable_sin.sub (differentiable_id.sub ((differentiable_id.pow 3).div_const 6))).differentiableOn
    · intro t _
      have hd : HasDerivAt g (Real.cos t - (1 - t ^ 2 / 2)) t := by
        have h1 := Real.hasDerivAt_sin t
        have h2 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6) (1 - t ^ 2 / 2) t := by
          have ha := (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)
          have hb : (1 : ℝ) - ↑(3 : ℕ) * t ^ (3 - 1) / 6 = 1 - t ^ 2 / 2 := by norm_num; ring
          rw [hb] at ha
          exact ha
        exact h1.sub h2
      rw [hd.deriv]
      linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have h0 := hg (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  simp only [g, Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at h0
  linarith

private lemma cos_le_one_sub_sq_add_fourth (y : ℝ) :
    Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
  suffices h : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 by
    rcases le_total 0 y with hy | hy
    · exact h y hy
    · have h1 := h (-y) (by linarith)
      rw [Real.cos_neg] at h1
      linarith [show (-y) ^ 2 = y ^ 2 by ring, show (-y) ^ 4 = y ^ 4 by ring]
  intro t ht
  let g : ℝ → ℝ := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x
  have hg : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (((continuous_const.sub ((continuous_id.pow 2).div_const 2)).add
        ((continuous_id.pow 4).div_const 24)).sub Real.continuous_cos).continuousOn
    · exact (((differentiable_const _).sub ((differentiable_id.pow 2).div_const 2)).add
        ((differentiable_id.pow 4).div_const 24)).sub Real.differentiable_cos |>.differentiableOn
    · intro x hx
      have hx0 : 0 ≤ x := by
        rw [interior_Ici] at hx; exact le_of_lt hx
      have hd : HasDerivAt g (Real.sin x - (x - x ^ 3 / 6)) x := by
        have h1 : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2 + z ^ 4 / 24) (-x + x ^ 3 / 6) x := by
          have := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
            ((hasDerivAt_pow 4 x).div_const 24)
          convert this using 1; ring
        have h2 := Real.hasDerivAt_cos x
        convert h1.sub h2 using 1; ring
      rw [hd.deriv]
      linarith [sin_sub_le_cube x hx0]
  have h0 := hg (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [g, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
    zero_div, sub_zero, add_zero, Real.cos_zero, sub_self] at h0
  linarith

private lemma abs_sin_sub_le_cube (y : ℝ) : |Real.sin y - y| ≤ |y| ^ 3 / 6 := by
  rcases le_total 0 y with hy | hy
  · have h1 : Real.sin y ≤ y := Real.sin_le hy
    have h2 : y - y ^ 3 / 6 ≤ Real.sin y := sin_sub_le_cube y hy
    rw [abs_of_nonneg hy, abs_le]
    constructor <;> linarith
  · have h1 : Real.sin (-y) ≤ -y := Real.sin_le (by linarith)
    have h2 : -y - (-y) ^ 3 / 6 ≤ Real.sin (-y) := sin_sub_le_cube (-y) (by linarith)
    rw [Real.sin_neg] at h1 h2
    rw [abs_of_nonpos hy, abs_le]
    have h3 : (-y) ^ 3 = -(y ^ 3) := by ring
    constructor <;> linarith

private lemma wS_eq_W1_sum (n₀ s₀ : ℕ) {μ : ℝ} (hμ : 0 < μ) (t : TorMom 2) :
    wS n₀ s₀ μ t = W1 n₀ s₀ μ (tx μ t 0) + W1 n₀ s₀ μ (tx μ t 1) := by
  have hcoord : ∀ a : Fin 2,
      HubbardPlane.scaleAvg n₀ s₀
        (fun s => ‖(UnitAddTorus.mFourier (stepZ s a) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2) / μ =
      W1 n₀ s₀ μ (tx μ t a) := by
    intro a
    unfold W1 phi1
    rw [scaleAvg_eq, scaleAvg_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [norm_mFourier_step hμ t z.2 a, mul_pow, Real.sq_sqrt hμ.le]
    have hmul : (z.2 : ℝ) * (Real.sqrt μ * tx μ t a) = (z.2 : ℝ) * Real.sqrt μ * tx μ t a := by ring
    rw [hmul]; ring
  rw [wS, latW, Finset.sum_div, Fin.sum_univ_two, hcoord 0, hcoord 1]

private lemma W1_nonneg (n₀ s₀ : ℕ) (μ u : ℝ) : 0 ≤ W1 n₀ s₀ μ u := by
  unfold W1
  rw [scaleAvg_eq]
  refine Finset.sum_nonneg fun z _ => mul_nonneg (scaleC_nonneg _ _ _) ?_
  unfold phi1
  exact div_nonneg (by linarith [Real.cos_le_one ((z.2 : ℝ) * Real.sqrt μ * u)]) (sq_nonneg _)

private lemma W1_zero (n₀ s₀ : ℕ) (μ : ℝ) : W1 n₀ s₀ μ 0 = 0 := by
  unfold W1 phi1
  rw [scaleAvg_eq]
  refine Finset.sum_eq_zero fun z _ => ?_
  simp

private lemma W1_neg (n₀ s₀ : ℕ) (μ u : ℝ) : W1 n₀ s₀ μ (-u) = W1 n₀ s₀ μ u := by
  unfold W1 phi1
  rw [scaleAvg_eq, scaleAvg_eq]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_neg, Real.cos_neg]

private lemma W1_le_sq {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ : ℝ} (hμ : 0 < μ) (u : ℝ) :
    W1 n₀ s₀ μ u ≤ u ^ 2 := by
  unfold W1
  refine le_trans ?_ (scaleAvg_const hn hs (u ^ 2)).le
  rw [scaleAvg_eq, scaleAvg_eq]
  refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (scaleC_nonneg _ _ _)
  obtain ⟨hz1, -⟩ := mem_scaleSet hs hz
  have hσ : 0 < (z.2 : ℝ) * Real.sqrt μ := mul_pos (by exact_mod_cast hz1) (Real.sqrt_pos.2 hμ)
  unfold phi1
  rw [div_le_iff₀ (by positivity)]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := (z.2 : ℝ) * Real.sqrt μ * u)
  nlinarith

private lemma W1_sub_sq_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (u : ℝ) :
    u ^ 2 - W1 n₀ s₀ μ u ≤ (1 / 12) * η ^ 2 * u ^ 4 := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have h1 : u ^ 2 - (1 / 12) * η ^ 2 * u ^ 4 ≤ W1 n₀ s₀ μ u := by
    unfold W1
    refine le_trans (scaleAvg_const hn hs (u ^ 2 - (1 / 12) * η ^ 2 * u ^ 4)).ge ?_
    rw [scaleAvg_eq, scaleAvg_eq]
    refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (scaleC_nonneg _ _ _)
    obtain ⟨hz1, hz2⟩ := mem_scaleSet hs hz
    set σ : ℝ := (z.2 : ℝ) * Real.sqrt μ
    have hσ0 : 0 < σ := mul_pos (by exact_mod_cast hz1) (Real.sqrt_pos.2 hμ)
    have hσle : σ ≤ η := by
      calc σ = Real.sqrt μ * (z.2 : ℝ) := mul_comm _ _
        _ ≤ Real.sqrt μ * (2 ^ n₀ * s₀) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hz2) (Real.sqrt_nonneg _)
        _ ≤ η := hη
    have hσ2 : σ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hσ0.le hσle 2
    unfold phi1
    rw [le_div_iff₀ (by positivity)]
    have hcos := cos_le_one_sub_sq_add_fourth (σ * u)
    have hpow : (σ * u) ^ 4 = σ ^ 2 * (σ ^ 2 * u ^ 4) := by ring
    have hpow2 : (σ * u) ^ 2 = σ ^ 2 * u ^ 2 := by ring
    have hmul : σ ^ 2 * (σ ^ 2 * u ^ 4) ≤ σ ^ 2 * (η ^ 2 * u ^ 4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hσ2 (by positivity)) (sq_nonneg σ)
    linarith
  linarith

private lemma hasDerivAt_W1 {n₀ s₀ : ℕ} (hs : 1 ≤ s₀) {μ : ℝ} (hμ : 0 < μ) (u : ℝ) :
    HasDerivAt (W1 n₀ s₀ μ) (W1' n₀ s₀ μ u) u := by
  have h1 : W1 n₀ s₀ μ = fun x => ∑ z ∈ scaleSet n₀ s₀, scaleC n₀ s₀ z.1 * phi1 ((z.2 : ℝ) * Real.sqrt μ) x :=
    funext fun x => scaleAvg_eq n₀ s₀ _
  have h2 : W1' n₀ s₀ μ u = ∑ z ∈ scaleSet n₀ s₀,
      scaleC n₀ s₀ z.1 * (2 * Real.sin ((z.2 : ℝ) * Real.sqrt μ * u) / ((z.2 : ℝ) * Real.sqrt μ)) :=
    scaleAvg_eq n₀ s₀ _
  rw [h1, h2]
  refine HasDerivAt.fun_sum fun z hz => ?_
  obtain ⟨hz1, -⟩ := mem_scaleSet hs hz
  set σ : ℝ := (z.2 : ℝ) * Real.sqrt μ
  have hσ0 : σ ≠ 0 := (mul_pos (by exact_mod_cast hz1) (Real.sqrt_pos.2 hμ)).ne'
  refine HasDerivAt.const_mul (scaleC n₀ s₀ z.1) ?_
  unfold phi1
  have hd : HasDerivAt (fun x => (2 - 2 * Real.cos (σ * x)) / σ ^ 2)
      ((0 - 2 * (-Real.sin (σ * u) * σ)) / σ ^ 2) u := by
    have hc : HasDerivAt (fun x => Real.cos (σ * x)) (-Real.sin (σ * u) * σ) u := by
      have hlin : HasDerivAt (fun x : ℝ => σ * x) σ u := by
        simpa using (hasDerivAt_id u).const_mul σ
      exact (Real.hasDerivAt_cos (σ * u)).comp u hlin
    exact ((hasDerivAt_const u (2 : ℝ)).sub (hc.const_mul 2)).div_const (σ ^ 2)
  have heq : (0 - 2 * (-Real.sin (σ * u) * σ)) / σ ^ 2 = 2 * Real.sin (σ * u) / σ := by
    field_simp; ring
  rwa [heq] at hd

private lemma hasDerivAt_W1' {n₀ s₀ : ℕ} (hs : 1 ≤ s₀) {μ : ℝ} (hμ : 0 < μ) (u : ℝ) :
    HasDerivAt (W1' n₀ s₀ μ) (W1'' n₀ s₀ μ u) u := by
  have h1 : W1' n₀ s₀ μ = fun x => ∑ z ∈ scaleSet n₀ s₀,
      scaleC n₀ s₀ z.1 * (2 * Real.sin ((z.2 : ℝ) * Real.sqrt μ * x) / ((z.2 : ℝ) * Real.sqrt μ)) :=
    funext fun x => scaleAvg_eq n₀ s₀ _
  have h2 : W1'' n₀ s₀ μ u = ∑ z ∈ scaleSet n₀ s₀,
      scaleC n₀ s₀ z.1 * (2 * Real.cos ((z.2 : ℝ) * Real.sqrt μ * u)) :=
    scaleAvg_eq n₀ s₀ _
  rw [h1, h2]
  refine HasDerivAt.fun_sum fun z hz => ?_
  obtain ⟨hz1, -⟩ := mem_scaleSet hs hz
  set σ : ℝ := (z.2 : ℝ) * Real.sqrt μ
  have hσ0 : σ ≠ 0 := (mul_pos (by exact_mod_cast hz1) (Real.sqrt_pos.2 hμ)).ne'
  refine HasDerivAt.const_mul (scaleC n₀ s₀ z.1) ?_
  have hs' : HasDerivAt (fun x => Real.sin (σ * x)) (Real.cos (σ * u) * σ) u := by
    have hlin : HasDerivAt (fun x : ℝ => σ * x) σ u := by
      simpa using (hasDerivAt_id u).const_mul σ
    exact (Real.hasDerivAt_sin (σ * u)).comp u hlin
  have hd := (hs'.const_mul 2).div_const σ
  have heq : 2 * (Real.cos (σ * u) * σ) / σ = 2 * Real.cos (σ * u) := by
    field_simp
  rwa [heq] at hd

private lemma hasDerivAt_W1'' {n₀ s₀ : ℕ} (_hs : 1 ≤ s₀) {μ : ℝ} (_hμ : 0 < μ) (u : ℝ) :
    HasDerivAt (W1'' n₀ s₀ μ) (W1''' n₀ s₀ μ u) u := by
  have h1 : W1'' n₀ s₀ μ = fun x => ∑ z ∈ scaleSet n₀ s₀,
      scaleC n₀ s₀ z.1 * (2 * Real.cos ((z.2 : ℝ) * Real.sqrt μ * x)) :=
    funext fun x => scaleAvg_eq n₀ s₀ _
  have h2 : W1''' n₀ s₀ μ u = ∑ z ∈ scaleSet n₀ s₀,
      scaleC n₀ s₀ z.1 * (-2 * ((z.2 : ℝ) * Real.sqrt μ) * Real.sin ((z.2 : ℝ) * Real.sqrt μ * u)) :=
    scaleAvg_eq n₀ s₀ _
  rw [h1, h2]
  refine HasDerivAt.fun_sum fun z _ => ?_
  set σ : ℝ := (z.2 : ℝ) * Real.sqrt μ
  refine HasDerivAt.const_mul (scaleC n₀ s₀ z.1) ?_
  have hc : HasDerivAt (fun x => Real.cos (σ * x)) (-Real.sin (σ * u) * σ) u := by
    have hlin : HasDerivAt (fun x : ℝ => σ * x) σ u := by
      simpa using (hasDerivAt_id u).const_mul σ
    exact (Real.hasDerivAt_cos (σ * u)).comp u hlin
  have hd := hc.const_mul 2
  have heq : 2 * (-Real.sin (σ * u) * σ) = -2 * σ * Real.sin (σ * u) := by ring
  rwa [heq] at hd

private lemma abs_W1'_sub_two_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (u : ℝ) :
    |W1' n₀ s₀ μ u - 2 * u| ≤ (1 / 3) * η ^ 2 * |u| ^ 3 := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have heq : W1' n₀ s₀ μ u - 2 * u = ∑ z ∈ scaleSet n₀ s₀,
      scaleC n₀ s₀ z.1 * (2 * Real.sin ((z.2 : ℝ) * Real.sqrt μ * u) / ((z.2 : ℝ) * Real.sqrt μ) - 2 * u) := by
    have h2u : 2 * u = ∑ z ∈ scaleSet n₀ s₀, scaleC n₀ s₀ z.1 * (2 * u) :=
      (scaleAvg_const hn hs (2 * u)).symm.trans (scaleAvg_eq n₀ s₀ fun _ => 2 * u)
    unfold W1'
    rw [scaleAvg_eq]
    conv_lhs => rw [h2u]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (scaleAvg_const hn hs ((1 / 3) * η ^ 2 * |u| ^ 3)).le
  rw [scaleAvg_eq]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [abs_mul, abs_of_nonneg (scaleC_nonneg _ _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (scaleC_nonneg _ _ _)
  obtain ⟨hz1, hz2⟩ := mem_scaleSet hs hz
  set σ : ℝ := (z.2 : ℝ) * Real.sqrt μ
  have hσ0 : 0 < σ := mul_pos (by exact_mod_cast hz1) (Real.sqrt_pos.2 hμ)
  have hσle : σ ≤ η := by
    calc σ = Real.sqrt μ * (z.2 : ℝ) := mul_comm _ _
      _ ≤ Real.sqrt μ * (2 ^ n₀ * s₀) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hz2) (Real.sqrt_nonneg _)
      _ ≤ η := hη
  have hσ2 : σ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hσ0.le hσle 2
  have hrew : 2 * Real.sin (σ * u) / σ - 2 * u = 2 / σ * (Real.sin (σ * u) - σ * u) := by
    field_simp
  rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 2 / σ)]
  have hs3 := abs_sin_sub_le_cube (σ * u)
  rw [abs_mul, abs_of_pos hσ0, mul_pow] at hs3
  calc 2 / σ * |Real.sin (σ * u) - σ * u|
      ≤ 2 / σ * (σ ^ 3 * |u| ^ 3 / 6) := mul_le_mul_of_nonneg_left hs3 (by positivity)
    _ = (1 / 3) * σ ^ 2 * |u| ^ 3 := by field_simp; ring
    _ ≤ (1 / 3) * η ^ 2 * |u| ^ 3 := by
        have : 0 ≤ |u| ^ 3 := by positivity
        nlinarith

private lemma W1''_bounds {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (u : ℝ) :
    2 - η ^ 2 * u ^ 2 ≤ W1'' n₀ s₀ μ u ∧ W1'' n₀ s₀ μ u ≤ 2 := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  constructor
  · unfold W1''
    refine le_trans (scaleAvg_const hn hs (2 - η ^ 2 * u ^ 2)).ge ?_
    rw [scaleAvg_eq, scaleAvg_eq]
    refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (scaleC_nonneg _ _ _)
    obtain ⟨hz1, hz2⟩ := mem_scaleSet hs hz
    set σ : ℝ := (z.2 : ℝ) * Real.sqrt μ
    have hσ0 : 0 < σ := mul_pos (by exact_mod_cast hz1) (Real.sqrt_pos.2 hμ)
    have hσle : σ ≤ η := by
      calc σ = Real.sqrt μ * (z.2 : ℝ) := mul_comm _ _
        _ ≤ Real.sqrt μ * (2 ^ n₀ * s₀) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hz2) (Real.sqrt_nonneg _)
        _ ≤ η := hη
    have hσ2 : σ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hσ0.le hσle 2
    have hcos := Real.one_sub_sq_div_two_le_cos (x := σ * u)
    nlinarith [sq_nonneg u]
  · unfold W1''
    refine le_trans ?_ (scaleAvg_const hn hs 2).le
    rw [scaleAvg_eq, scaleAvg_eq]
    refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (scaleC_nonneg _ _ _)
    linarith [Real.cos_le_one ((z.2 : ℝ) * Real.sqrt μ * u)]

private lemma abs_W1'''_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (u : ℝ) :
    |W1''' n₀ s₀ μ u| ≤ 2 * η ^ 2 * |u| := by
  unfold W1'''
  rw [scaleAvg_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (scaleAvg_const hn hs (2 * η ^ 2 * |u|)).le
  rw [scaleAvg_eq]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [abs_mul, abs_of_nonneg (scaleC_nonneg _ _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (scaleC_nonneg _ _ _)
  obtain ⟨hz1, hz2⟩ := mem_scaleSet hs hz
  set σ : ℝ := (z.2 : ℝ) * Real.sqrt μ
  have hσ0 : 0 < σ := mul_pos (by exact_mod_cast hz1) (Real.sqrt_pos.2 hμ)
  have hσle : σ ≤ η := by
    calc σ = Real.sqrt μ * (z.2 : ℝ) := mul_comm _ _
      _ ≤ Real.sqrt μ * (2 ^ n₀ * s₀) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hz2) (Real.sqrt_nonneg _)
      _ ≤ η := hη
  have hσ2 : σ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hσ0.le hσle 2
  have hsin : |Real.sin (σ * u)| ≤ |σ * u| := Real.abs_sin_le_abs
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hσ0]
  rw [abs_mul, abs_of_pos hσ0] at hsin
  calc 2 * σ * |Real.sin (σ * u)|
      ≤ 2 * σ * (σ * |u|) := mul_le_mul_of_nonneg_left hsin (by positivity)
    _ = 2 * σ ^ 2 * |u| := by ring
    _ ≤ 2 * η ^ 2 * |u| := by nlinarith [abs_nonneg u]

/-- Coordinate map `fT(u) = sign(u) √(W1(u))` and its 2D product `Tmap` / `latT`. -/
private def fT (n₀ s₀ : ℕ) (μ : ℝ) (u : ℝ) : ℝ :=
  (if 0 ≤ u then (1 : ℝ) else -1) * Real.sqrt (W1 n₀ s₀ μ u)

private def fT' (n₀ s₀ : ℕ) (μ : ℝ) (u : ℝ) : ℝ :=
  if u = 0 then 1 else W1' n₀ s₀ μ u / (2 * fT n₀ s₀ μ u)

private def Tmap (n₀ s₀ : ℕ) (μ : ℝ) (x : Mom 2) : Mom 2 :=
  WithLp.toLp 2 fun a => fT n₀ s₀ μ (x a)

private def latT (n₀ s₀ : ℕ) (μ : ℝ) (t : TorMom 2) : Mom 2 :=
  Tmap n₀ s₀ μ (tx μ t)

private lemma fT_sq (n₀ s₀ : ℕ) (μ u : ℝ) : fT n₀ s₀ μ u ^ 2 = W1 n₀ s₀ μ u := by
  unfold fT
  rw [mul_pow, Real.sq_sqrt (W1_nonneg n₀ s₀ μ u)]
  split_ifs <;> ring

private lemma fT_zero (n₀ s₀ : ℕ) (μ : ℝ) : fT n₀ s₀ μ 0 = 0 := by
  simp [fT, W1_zero]

private lemma fT_neg (n₀ s₀ : ℕ) (μ u : ℝ) : fT n₀ s₀ μ (-u) = -fT n₀ s₀ μ u := by
  by_cases hu : u = 0
  · subst hu; simp [fT_zero]
  · unfold fT
    rw [W1_neg]
    rcases lt_or_gt_of_ne hu with h | h
    · rw [ite_eq_left (by linarith : 0 ≤ -u), ite_eq_right (by linarith : ¬ 0 ≤ u)]; ring
    · rw [ite_eq_right (by linarith : ¬ 0 ≤ -u), ite_eq_left (by linarith : 0 ≤ u)]; ring

private lemma norm_latT_sq (n₀ s₀ : ℕ) {μ : ℝ} (hμ : 0 < μ) (t : TorMom 2) :
    ‖latT n₀ s₀ μ t‖ ^ 2 = wS n₀ s₀ μ t := by
  rw [latT, Tmap, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, wS_eq_W1_sum n₀ s₀ hμ t]
  simp only [fT_sq]

private lemma norm_Tmap_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ : ℝ} (hμ : 0 < μ) (x : Mom 2) :
    ‖Tmap n₀ s₀ μ x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  rw [Tmap, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa only [fT_sq] using W1_le_sq hn hs hμ (x a)

private lemma norm_latT_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ : ℝ} (hμ : 0 < μ) (t : TorMom 2) :
    ‖latT n₀ s₀ μ t‖ ≤ ‖tx μ t‖ :=
  norm_Tmap_le hn hs hμ (tx μ t)

private lemma W1_pos_of_ne_zero {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η u : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hu : η * |u| ≤ 1 / 2) (hne : u ≠ 0) :
    (1 - (1 / 12) * η ^ 2 * u ^ 2) * u ^ 2 ≤ W1 n₀ s₀ μ u ∧ 0 < W1 n₀ s₀ μ u := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have h1 := W1_sub_sq_le hn hs hμ hη u
  have h2 : (1 - (1 / 12) * η ^ 2 * u ^ 2) * u ^ 2 ≤ W1 n₀ s₀ μ u := by linarith
  have h3 : η ^ 2 * u ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (mul_nonneg hη0 (abs_nonneg u)) hu 2
    rw [mul_pow, sq_abs] at this
    linarith
  have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hne
  exact ⟨h2, by nlinarith⟩

private lemma fT_ne_zero_of_ne_zero {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η u : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hu : η * |u| ≤ 1 / 2) (hne : u ≠ 0) :
    fT n₀ s₀ μ u ≠ 0 := by
  intro h0
  have hsq : W1 n₀ s₀ μ u = 0 := by rw [← fT_sq, h0]; ring
  linarith [(W1_pos_of_ne_zero hn hs hμ hη hu hne).2]

private lemma abs_fT'_sub_one_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η u : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hu : η * |u| ≤ 1 / 2) :
    |fT' n₀ s₀ μ u - 1| ≤ (1 / 3) * η ^ 2 * u ^ 2 := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  by_cases hu0 : u = 0
  · subst hu0; simp [fT']
  · have hηu2 : η ^ 2 * u ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ η * |u|) hu 2
      rw [mul_pow, sq_abs] at this; linarith
    have hW1 : (1 - (1 / 12) * η ^ 2 * u ^ 2) * u ^ 2 ≤ W1 n₀ s₀ μ u :=
      (W1_pos_of_ne_zero hn hs hμ hη hu hu0).1
    have hW1le : W1 n₀ s₀ μ u ≤ u ^ 2 := W1_le_sq hn hs hμ u
    have hsqrt_lo : (1 - (1 / 12) * η ^ 2 * u ^ 2) * |u| ≤ Real.sqrt (W1 n₀ s₀ μ u) := by
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (W1_nonneg _ _ _ _), mul_pow, sq_abs]
      have ha : 0 ≤ (1 / 12) * η ^ 2 * u ^ 2 := by positivity
      have hb : (1 / 12) * η ^ 2 * u ^ 2 ≤ 1 := by linarith
      nlinarith [sq_nonneg ((1 / 12) * η ^ 2 * u ^ 2), sq_nonneg u]
    have hsqrt_hi : Real.sqrt (W1 n₀ s₀ μ u) ≤ |u| := by
      refine le_of_sq_le_sq ?_ (abs_nonneg u)
      rw [Real.sq_sqrt (W1_nonneg _ _ _ _), sq_abs]; exact hW1le
    have hW' := abs_le.1 (abs_W1'_sub_two_le hn hs hμ hη u)
    have hfT_eq : fT' n₀ s₀ μ u = W1' n₀ s₀ μ u / (2 * fT n₀ s₀ μ u) := ite_eq_right hu0
    rw [hfT_eq]
    rcases lt_or_gt_of_ne hu0 with hneg | hpos
    · have hfu : fT n₀ s₀ μ u = -Real.sqrt (W1 n₀ s₀ μ u) := by
        unfold fT; rw [ite_eq_right (by linarith)]; ring
      have hfu_neg : fT n₀ s₀ μ u < 0 := by
        rw [hfu]; linarith [Real.sqrt_pos.2 (W1_pos_of_ne_zero hn hs hμ hη hu hu0).2]
      rw [abs_of_neg hneg] at hsqrt_lo hsqrt_hi hW'
      have hW'1 : 2 * u - (1 / 3) * η ^ 2 * (-u) ^ 3 ≤ W1' n₀ s₀ μ u := by linarith [hW'.1]
      have hW'2 : W1' n₀ s₀ μ u ≤ 2 * u + (1 / 3) * η ^ 2 * (-u) ^ 3 := by linarith [hW'.2]
      rw [abs_le]
      have hden_neg : 2 * fT n₀ s₀ μ u < 0 := by linarith
      constructor
      · rw [le_sub_iff_add_le, le_div_iff_of_neg hden_neg, hfu]
        have hposu : 0 < -u := by linarith
        have : (1 - (1 / 3) * η ^ 2 * u ^ 2) * (-Real.sqrt (W1 n₀ s₀ μ u)) ≤ -(1 - (1 / 3) * η ^ 2 * u ^ 2) * (1 - (1 / 12) * η ^ 2 * u ^ 2) * (-u) := by
          nlinarith [hsqrt_lo]
        nlinarith [sq_nonneg (η ^ 2 * u ^ 2), hsqrt_hi]
      · rw [sub_le_iff_le_add, div_le_iff_of_neg hden_neg, hfu]
        nlinarith [hsqrt_lo, hsqrt_hi, sq_nonneg (η ^ 2 * u ^ 2)]
    · have hfu : fT n₀ s₀ μ u = Real.sqrt (W1 n₀ s₀ μ u) := by
        unfold fT; rw [ite_eq_left hpos.le]; ring
      have hfu_pos : 0 < fT n₀ s₀ μ u := by
        rw [hfu]; exact Real.sqrt_pos.2 (W1_pos_of_ne_zero hn hs hμ hη hu hu0).2
      rw [abs_of_pos hpos] at hsqrt_lo hsqrt_hi hW'
      rw [abs_le]
      have hden_pos : 0 < 2 * fT n₀ s₀ μ u := by linarith
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hden_pos, hfu]
        nlinarith [hsqrt_lo, hsqrt_hi, sq_nonneg (η ^ 2 * u ^ 2)]
      · rw [sub_le_iff_le_add, div_le_iff₀ hden_pos, hfu]
        nlinarith [hsqrt_lo, hsqrt_hi, sq_nonneg (η ^ 2 * u ^ 2)]

private lemma hasDerivAt_fT {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η u : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hu : η * |u| ≤ 1 / 2) :
    HasDerivAt (fT n₀ s₀ μ) (fT' n₀ s₀ μ u) u := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [fT', ite_eq_left rfl, hasDerivAt_iff_tendsto_slope_zero]
    simp only [fT_zero, sub_zero, zero_add, smul_eq_mul]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hη0 : 0 ≤ η := le_trans (by positivity) hη
    let δ : ℝ := min (1 / (2 * (η + 1))) (Real.sqrt (ε / (η ^ 2 + 1)))
    have hδ : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.2 (by positivity))
    refine ⟨δ, hδ, fun t htmem ht => ?_⟩
    have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp htmem
    rw [Real.dist_eq, sub_zero] at ht
    rw [Real.dist_eq]
    have hηt : η * |t| ≤ 1 / 2 := by
      have ht1 : |t| < 1 / (2 * (η + 1)) := lt_of_lt_of_le ht (min_le_left _ _)
      have : η * |t| ≤ (η + 1) * |t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)
      have : (η + 1) * |t| < 1 / 2 := by
        have h1 := mul_lt_mul_of_pos_left ht1 (by linarith : 0 < η + 1)
        have h2 : (η + 1) * (1 / (2 * (η + 1))) = 1 / 2 := by field_simp
        linarith
      linarith
    have hW1 := (W1_pos_of_ne_zero hn hs hμ hη hηt ht0).1
    have hW1le := W1_le_sq hn hs hμ t
    have hsqrt_lo : (1 - (1 / 12) * η ^ 2 * t ^ 2) * |t| ≤ Real.sqrt (W1 n₀ s₀ μ t) := by
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (W1_nonneg _ _ _ _), mul_pow, sq_abs]
      have hηt2 : η ^ 2 * t ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ (by positivity : 0 ≤ η * |t|) hηt 2
        rw [mul_pow, sq_abs] at this; linarith
      nlinarith [sq_nonneg ((1 / 12) * η ^ 2 * t ^ 2), sq_nonneg t]
    have hsqrt_hi : Real.sqrt (W1 n₀ s₀ μ t) ≤ |t| := by
      refine le_of_sq_le_sq ?_ (abs_nonneg t)
      rw [Real.sq_sqrt (W1_nonneg _ _ _ _), sq_abs]; exact hW1le
    have hratio : t⁻¹ * fT n₀ s₀ μ t = Real.sqrt (W1 n₀ s₀ μ t) / |t| := by
      unfold fT
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · rw [ite_eq_right (by linarith), abs_of_neg hneg]; field_simp
      · rw [ite_eq_left hpos.le, abs_of_pos hpos]; field_simp
    rw [hratio]
    have hle : |Real.sqrt (W1 n₀ s₀ μ t) / |t| - 1| ≤ (1 / 12) * η ^ 2 * t ^ 2 := by
      have htpos : 0 < |t| := abs_pos.2 ht0
      rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ htpos]; linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ htpos]; nlinarith [sq_nonneg (η * t)]
    have ht2 : t ^ 2 < ε / (η ^ 2 + 1) := by
      have ht' : |t| < Real.sqrt (ε / (η ^ 2 + 1)) := lt_of_lt_of_le ht (min_le_right _ _)
      have := pow_lt_pow_left₀ ht' (abs_nonneg t) two_ne_zero
      rwa [sq_abs, Real.sq_sqrt (by positivity)] at this
    have hlt : η ^ 2 * t ^ 2 < ε := by
      have h1 : η ^ 2 * t ^ 2 ≤ (η ^ 2 + 1) * t ^ 2 := by nlinarith [sq_nonneg t]
      have h2 : (η ^ 2 + 1) * t ^ 2 < ε := by
        have := mul_lt_mul_of_pos_left ht2 (by positivity : 0 < η ^ 2 + 1)
        rwa [mul_div_cancel₀ _ (by positivity : η ^ 2 + 1 ≠ 0)] at this
      linarith
    linarith
  · have hWpos : 0 < W1 n₀ s₀ μ u := (W1_pos_of_ne_zero hn hs hμ hη hu hu0).2
    have hdsqrt : HasDerivAt (fun x => Real.sqrt (W1 n₀ s₀ μ x))
        (W1' n₀ s₀ μ u / (2 * Real.sqrt (W1 n₀ s₀ μ u))) u := by
      have hd := (Real.hasDerivAt_sqrt hWpos.ne').comp u (hasDerivAt_W1 hs hμ u)
      have heq : 1 / (2 * Real.sqrt (W1 n₀ s₀ μ u)) * W1' n₀ s₀ μ u =
          W1' n₀ s₀ μ u / (2 * Real.sqrt (W1 n₀ s₀ μ u)) := by ring
      rwa [heq] at hd
    rw [fT', ite_eq_right hu0]
    rcases lt_or_gt_of_ne hu0 with hneg | hpos
    · have hEq : fT n₀ s₀ μ =ᶠ[nhds u] fun x => -Real.sqrt (W1 n₀ s₀ μ x) := by
        filter_upwards [gt_mem_nhds hneg] with x hx
        unfold fT; rw [ite_eq_right (by linarith)]; ring
      have hd := hdsqrt.neg.congr_of_eventuallyEq hEq
      have hfu : fT n₀ s₀ μ u = -Real.sqrt (W1 n₀ s₀ μ u) := by
        unfold fT; rw [ite_eq_right (by linarith)]; ring
      rw [hfu]
      convert hd using 1; ring
    · have hEq : fT n₀ s₀ μ =ᶠ[nhds u] fun x => Real.sqrt (W1 n₀ s₀ μ x) := by
        filter_upwards [lt_mem_nhds hpos] with x hx
        unfold fT; rw [ite_eq_left (le_of_lt hx), one_mul]
      have hd := hdsqrt.congr_of_eventuallyEq hEq
      have hfu : fT n₀ s₀ μ u = Real.sqrt (W1 n₀ s₀ μ u) := by
        unfold fT; rw [ite_eq_left hpos.le, one_mul]
      rw [hfu]
      exact hd

private lemma abs_fT_sub_diff_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η U : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (_hU0 : 0 ≤ U) (hηU : η * U ≤ 1 / 2)
    {u v : ℝ} (hu : |u| ≤ U) (hv : |v| ≤ U) :
    |(fT n₀ s₀ μ v - fT n₀ s₀ μ u) - (v - u)| ≤ (1 / 3) * η ^ 2 * U ^ 2 * |v - u| := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  let g : ℝ → ℝ := fun x => fT n₀ s₀ μ x - x
  have hdiff : ∀ x ∈ Set.Icc (-U) U, HasDerivAt g (fT' n₀ s₀ μ x - 1) x := by
    intro x hx
    have hxabs : |x| ≤ U := abs_le.2 hx
    have hxη : η * |x| ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hxabs hη0).trans hηU
    exact (hasDerivAt_fT hn hs hμ hη hxη).sub (hasDerivAt_id x)
  have hbd : ∀ x ∈ Set.Icc (-U) U, ‖fT' n₀ s₀ μ x - 1‖ ≤ (1 / 3) * η ^ 2 * U ^ 2 := by
    intro x hx
    have hxabs : |x| ≤ U := abs_le.2 hx
    have hxη : η * |x| ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hxabs hη0).trans hηU
    rw [Real.norm_eq_abs]
    refine (abs_fT'_sub_one_le hn hs hμ hη hxη).trans ?_
    have hx2 : x ^ 2 ≤ U ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hxabs 2
    nlinarith [sq_nonneg η]
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := fun x => fT' n₀ s₀ μ x - 1)
    (s := Set.Icc (-U) U) (C := (1 / 3) * η ^ 2 * U ^ 2)
    (fun x hx => (hdiff x hx).hasDerivWithinAt) hbd (convex_Icc (-U) U) (abs_le.1 hu) (abs_le.1 hv)
  simpa [g, Real.norm_eq_abs, sub_sub_sub_comm] using hlip

private lemma abs_fT_sub_self_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η U : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hU0 : 0 ≤ U) (hηU : η * U ≤ 1 / 2)
    {u : ℝ} (hu : |u| ≤ U) :
    |fT n₀ s₀ μ u - u| ≤ (1 / 3) * η ^ 2 * U ^ 2 * |u| := by
  have h := abs_fT_sub_diff_le hn hs hμ hη hU0 hηU (u := 0) (v := u) (by simpa using hU0) hu
  simpa [fT_zero] using h

private lemma norm_Tmap_sub_self_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η U : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hU0 : 0 ≤ U) (hηU : η * U ≤ 1 / 2)
    {x : Mom 2} (hx : ‖x‖ ≤ U) :
    ‖Tmap n₀ s₀ μ x - x‖ ≤ (1 / 3) * η ^ 2 * U ^ 2 * ‖x‖ := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hxa : |x a| ≤ U := (show |x a| ≤ ‖x‖ by simpa using PiLp.norm_apply_le x a).trans hx
  have h1 := abs_fT_sub_self_le hn hs hμ hη hU0 hηU hxa
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, sq_abs] at h2
  exact h2

private lemma norm_Tmap_sub_diff_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η U : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hU0 : 0 ≤ U) (hηU : η * U ≤ 1 / 2)
    {x y : Mom 2} (hx : ‖x‖ ≤ U) (hy : ‖y‖ ≤ U) :
    ‖(Tmap n₀ s₀ μ y - Tmap n₀ s₀ μ x) - (y - x)‖ ≤ (1 / 3) * η ^ 2 * U ^ 2 * ‖y - x‖ := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hxa : |x a| ≤ U := (show |x a| ≤ ‖x‖ by simpa using PiLp.norm_apply_le x a).trans hx
  have hya : |y a| ≤ U := (show |y a| ≤ ‖y‖ by simpa using PiLp.norm_apply_le y a).trans hy
  have h1 := abs_fT_sub_diff_le hn hs hμ hη hU0 hηU hxa hya
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, sq_abs] at h2
  exact h2

private lemma norm_q_sub_j_diff_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η U : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) {t t' : TorMom 2}
    (ht : ‖tx μ t‖ ≤ U) (ht' : ‖tx μ t'‖ ≤ U) :
    ‖(scaleVec n₀ s₀ (scaleG μ t') - scaleJ n₀ s₀ (tx μ t')) -
      (scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (tx μ t))‖ ≤
      5 * η * U * ‖tx μ t' - tx μ t‖ := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have hU0 : 0 ≤ U := (norm_nonneg _).trans ht
  refine le_of_sq_le_sq ?_ (by positivity)
  have heq : (scaleVec n₀ s₀ (scaleG μ t') - scaleJ n₀ s₀ (tx μ t')) -
      (scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (tx μ t)) =
      scaleVec n₀ s₀ fun a z =>
        (scaleG μ t' a z - Complex.I * (tx μ t' a : ℂ)) -
        (scaleG μ t a z - Complex.I * (tx μ t a : ℂ)) := by
    simp only [scaleJ, LinearMap.coe_mk, AddHom.coe_mk, scaleVec_sub]
  rw [heq, norm_scaleVec, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  refine le_trans ?_ (scaleAvg_const hn hs ((5 * η * U) ^ 2 * (tx μ t' a - tx μ t a) ^ 2)).le
  rw [scaleAvg_eq]
  refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (scaleC_nonneg _ _ _)
  obtain ⟨hz1, hz2⟩ := mem_scaleSet hs hz
  set σ : ℝ := (z.2 : ℝ) * Real.sqrt μ
  have hσ0 : 0 < σ := mul_pos (by exact_mod_cast hz1) (Real.sqrt_pos.2 hμ)
  have hσle : σ ≤ η := by
    calc σ = Real.sqrt μ * (z.2 : ℝ) := mul_comm _ _
      _ ≤ Real.sqrt μ * (2 ^ n₀ * s₀) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hz2) (Real.sqrt_nonneg _)
      _ ≤ η := hη
  set u := tx μ t a
  set v := tx μ t' a
  have hu : |u| ≤ U := (show |tx μ t a| ≤ ‖tx μ t‖ by simpa using PiLp.norm_apply_le (tx μ t) a).trans ht
  have hv : |v| ≤ U := (show |tx μ t' a| ≤ ‖tx μ t'‖ by simpa using PiLp.norm_apply_le (tx μ t') a).trans ht'
  have hdiff : (scaleG μ t' a z - Complex.I * (v : ℂ)) - (scaleG μ t a z - Complex.I * (u : ℂ)) =
      Complex.exp (Complex.I * ((σ * u : ℝ) : ℂ)) *
        ((Complex.exp (Complex.I * ((σ * (v - u) : ℝ) : ℂ)) - 1 - Complex.I * ((σ * (v - u) : ℝ) : ℂ)) / (σ : ℂ)) +
      Complex.I * ((v - u : ℝ) : ℂ) * (Complex.exp (Complex.I * ((σ * u : ℝ) : ℂ)) - 1) := by
    rw [scaleG, scaleG, mFourier_step hμ t' z.2 a, mFourier_step hμ t z.2 a]
    have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ0.ne'
    have hexp : Complex.exp (Complex.I * ((σ * v : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((σ * u : ℝ) : ℂ)) * Complex.exp (Complex.I * ((σ * (v - u) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hσeq : (σ : ℂ) = (z.2 : ℂ) * (Real.sqrt μ : ℂ) := by
      simp [σ]
    have h1 : (z.2 : ℝ) * Real.sqrt μ * v = σ * v := rfl
    have h2 : (z.2 : ℝ) * Real.sqrt μ * u = σ * u := rfl
    rw [h1, h2, hexp]
    push_cast
    rw [← hσeq]
    field_simp [hσc]
    ring
  have hnorm : ‖(scaleG μ t' a z - Complex.I * (v : ℂ)) - (scaleG μ t a z - Complex.I * (u : ℂ))‖ ≤
      5 * η * U * |v - u| := by
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖Complex.exp (Complex.I * ((σ * u : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    have h2 : ‖(Complex.exp (Complex.I * ((σ * (v - u) : ℝ) : ℂ)) - 1 -
        Complex.I * ((σ * (v - u) : ℝ) : ℂ)) / (σ : ℂ)‖ ≤ 2 * σ * (v - u) ^ 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hσ0.le, div_le_iff₀ hσ0]
      refine (HubbardPlane.exp_sub_le (σ * (v - u))).trans (le_of_eq (by ring))
    have h3 : ‖Complex.I * ((v - u : ℝ) : ℂ) * (Complex.exp (Complex.I * ((σ * u : ℝ) : ℂ)) - 1)‖ ≤
        σ * |u| * |v - u| := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h4 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := σ * u)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hσ0] at h4
      calc |v - u| * ‖Complex.exp (Complex.I * ((σ * u : ℝ) : ℂ)) - 1‖
          ≤ |v - u| * (σ * |u|) := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
        _ = σ * |u| * |v - u| := by ring
    rw [norm_mul, h1, one_mul]
    have hvu : |v - u| ≤ 2 * U := by
      have := abs_sub v u; linarith
    have h2' : 2 * σ * (v - u) ^ 2 ≤ 4 * η * U * |v - u| := by
      rw [← sq_abs (v - u)]
      have : σ * |v - u| ≤ η * (2 * U) := mul_le_mul hσle hvu (abs_nonneg _) hη0
      nlinarith [abs_nonneg (v - u)]
    have h3' : σ * |u| * |v - u| ≤ η * U * |v - u| := by
      have : σ * |u| ≤ η * U := mul_le_mul hσle hu (abs_nonneg _) hη0
      nlinarith [abs_nonneg (v - u)]
    linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow, sq_abs] at hsq
  exact hsq

private lemma norm_S_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η U : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hU0 : 0 ≤ U) (hηU : η * U ≤ 1 / 2)
    {t : TorMom 2} (ht : ‖tx μ t‖ ≤ U) :
    ‖scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (latT n₀ s₀ μ t)‖ ≤
      (2 * η * U ^ 2 + (1 / 3) * η ^ 2 * U ^ 3) := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have h1 : scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (latT n₀ s₀ μ t) =
      (scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (tx μ t)) +
      scaleJ n₀ s₀ (tx μ t - latT n₀ s₀ μ t) := by
    rw [map_sub]; abel
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine le_of_sq_le_sq ?_ (by positivity)
    have heq : scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (tx μ t) =
        scaleVec n₀ s₀ fun a z => scaleG μ t a z - Complex.I * (tx μ t a : ℂ) := by
      simp only [scaleJ, LinearMap.coe_mk, AddHom.coe_mk, scaleVec_sub]
    rw [heq, norm_scaleVec]
    have ha : ∀ a : Fin 2, ∑ z ∈ scaleSet n₀ s₀, scaleC n₀ s₀ z.1 *
        ‖scaleG μ t a z - Complex.I * (tx μ t a : ℂ)‖ ^ 2 ≤ (2 * η * tx μ t a ^ 2) ^ 2 := by
      intro a
      refine le_trans ?_ (scaleAvg_const hn hs ((2 * η * tx μ t a ^ 2) ^ 2)).le
      rw [scaleAvg_eq]
      refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (scaleC_nonneg _ _ _)
      obtain ⟨hz1, hz2⟩ := mem_scaleSet hs hz
      set σ : ℝ := (z.2 : ℝ) * Real.sqrt μ
      have hσ0 : 0 < σ := mul_pos (by exact_mod_cast hz1) (Real.sqrt_pos.2 hμ)
      have hσle : σ ≤ η := by
        calc σ = Real.sqrt μ * (z.2 : ℝ) := mul_comm _ _
          _ ≤ Real.sqrt μ * (2 ^ n₀ * s₀) := mul_le_mul_of_nonneg_left (by exact_mod_cast hz2) (Real.sqrt_nonneg _)
          _ ≤ η := hη
      have h2 : scaleG μ t a z - Complex.I * (tx μ t a : ℂ) =
          (Complex.exp (Complex.I * ((σ * tx μ t a : ℝ) : ℂ)) - 1 - Complex.I * ((σ * tx μ t a : ℝ) : ℂ)) / (σ : ℂ) := by
        rw [scaleG, mFourier_step hμ t z.2 a]
        have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ0.ne'
        have hσeq : (σ : ℂ) = (z.2 : ℂ) * (Real.sqrt μ : ℂ) := by simp [σ]
        have h1 : (z.2 : ℝ) * Real.sqrt μ * tx μ t a = σ * tx μ t a := rfl
        rw [h1]; push_cast; rw [← hσeq]; field_simp [hσc]
      rw [h2, norm_div, Complex.norm_real, Real.norm_of_nonneg hσ0.le, div_le_iff₀ hσ0]
      refine (HubbardPlane.exp_sub_le _).trans ?_
      have : σ * (σ * tx μ t a ^ 2) ≤ η * (σ * tx μ t a ^ 2) := mul_le_mul_of_nonneg_right hσle (by positivity)
      calc 2 * (σ * tx μ t a) ^ 2 = 2 * (σ * (σ * tx μ t a ^ 2)) := by ring
        _ ≤ 2 * (η * (σ * tx μ t a ^ 2)) := by linarith
        _ = _ := by ring
    refine (Finset.sum_le_sum fun a _ => ha a).trans ?_
    have hnorm2 : ‖tx μ t‖ ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hnorm2
    have hsqle : ((tx μ t 0) ^ 2 + (tx μ t 1) ^ 2) ^ 2 ≤ (U ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnorm2 2
    rw [Fin.sum_univ_two]
    have hη2 : 0 ≤ (2 * η) ^ 2 := sq_nonneg _
    have hcross : 0 ≤ 2 * (tx μ t 0) ^ 2 * (tx μ t 1) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsqle hη2]
  · rw [norm_scaleJ hn hs, norm_sub_rev]
    refine (norm_Tmap_sub_self_le hn hs hμ hη hU0 hηU ht).trans ?_
    have : 0 ≤ (1 / 3) * η ^ 2 * U ^ 2 := by positivity
    nlinarith

/-! ### Block 2B: Global `Φ` construction, global `‖Φ‖²` bound, and global `pairD` coercivity -/

private def psi1 (r : ℝ) : ℝ := max 0 (min 1 (2 - r))

private lemma psi1_nonneg (r : ℝ) : 0 ≤ psi1 r := le_max_left _ _

private lemma psi1_le_one (r : ℝ) : psi1 r ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma psi1_eq_one {r : ℝ} (hr : r ≤ 1) : psi1 r = 1 := by
  unfold psi1
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma psi1_eq_zero {r : ℝ} (hr : 2 ≤ r) : psi1 r = 0 := by
  unfold psi1
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma abs_psi1_sub_le (r r' : ℝ) : |psi1 r - psi1 r'| ≤ |r - r'| := by
  unfold psi1
  rw [abs_le]
  constructor
  · rcases le_total (min 1 (2 - r)) 0 with h1 | h1 <;>
    rcases le_total (min 1 (2 - r')) 0 with h2 | h2
    · rw [max_eq_left h1, max_eq_left h2]; linarith [abs_nonneg (r - r')]
    · rw [max_eq_left h1, max_eq_right h2]
      have : 2 - r ≤ 0 := by
        rcases min_choice 1 (2 - r) with hm | hm <;> linarith
      have : min 1 (2 - r') ≤ 2 - r' := min_le_right _ _
      linarith [le_abs_self (r - r'), neg_le_abs (r - r')]
    · rw [max_eq_right h1, max_eq_left h2]; linarith [abs_nonneg (r - r')]
    · rw [max_eq_right h1, max_eq_right h2]
      rcases le_total 1 (2 - r) with ha | ha <;> rcases le_total 1 (2 - r') with hb | hb
      · rw [min_eq_left ha, min_eq_left hb]; linarith [abs_nonneg (r - r')]
      · rw [min_eq_left ha, min_eq_right hb]; linarith [abs_nonneg (r - r')]
      · rw [min_eq_right ha, min_eq_left hb]; linarith [le_abs_self (r - r'), neg_le_abs (r - r')]
      · rw [min_eq_right ha, min_eq_right hb]; linarith [le_abs_self (r - r'), neg_le_abs (r - r')]
  · rcases le_total (min 1 (2 - r)) 0 with h1 | h1 <;>
    rcases le_total (min 1 (2 - r')) 0 with h2 | h2
    · rw [max_eq_left h1, max_eq_left h2]; linarith [abs_nonneg (r - r')]
    · rw [max_eq_left h1, max_eq_right h2]; linarith [abs_nonneg (r - r')]
    · rw [max_eq_right h1, max_eq_left h2]
      have : 2 - r' ≤ 0 := by
        rcases min_choice 1 (2 - r') with hm | hm <;> linarith
      have : min 1 (2 - r) ≤ 2 - r := min_le_right _ _
      linarith [le_abs_self (r - r'), neg_le_abs (r - r')]
    · rw [max_eq_right h1, max_eq_right h2]
      rcases le_total 1 (2 - r) with ha | ha <;> rcases le_total 1 (2 - r') with hb | hb
      · rw [min_eq_left ha, min_eq_left hb]; linarith [abs_nonneg (r - r')]
      · rw [min_eq_left ha, min_eq_right hb]; linarith [le_abs_self (r - r'), neg_le_abs (r - r')]
      · rw [min_eq_right ha, min_eq_left hb]; linarith [abs_nonneg (r - r')]
      · rw [min_eq_right ha, min_eq_right hb]; linarith [le_abs_self (r - r'), neg_le_abs (r - r')]

private lemma continuous_psi1 : Continuous psi1 :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))

private def latV (n₀ s₀ : ℕ) (μ R R' : ℝ) (t : TorMom 2) : EuclideanSpace ℝ (ScaleIdx n₀ s₀) :=
  let q := scaleVec n₀ s₀ (scaleG μ t)
  let T := latT n₀ s₀ μ t
  q - psi1 (‖tx μ t‖ / R') • scaleJ n₀ s₀ (rho T) - psi1 (‖T‖ / R) • (q - scaleJ n₀ s₀ T)

private def latPhi (n₀ s₀ : ℕ) (μ R R' : ℝ) (t : TorMom 2) : EuclideanSpace ℝ (ScaleIdx n₀ s₀) :=
  Real.sqrt (Cert2D.theta1 / 2) • latV n₀ s₀ μ R R' t

private lemma continuous_W1 (n₀ s₀ : ℕ) (μ : ℝ) : Continuous (W1 n₀ s₀ μ) := by
  have h : W1 n₀ s₀ μ = fun u => ∑ z ∈ scaleSet n₀ s₀,
      scaleC n₀ s₀ z.1 * ((2 - 2 * Real.cos ((z.2 : ℝ) * Real.sqrt μ * u)) / ((z.2 : ℝ) * Real.sqrt μ) ^ 2) :=
    funext fun u => scaleAvg_eq n₀ s₀ _
  rw [h]
  refine continuous_finsetSum _ fun z _ => continuous_const.mul ?_
  refine Continuous.div_const ?_ _
  exact continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))

private lemma measurable_fT (n₀ s₀ : ℕ) (μ : ℝ) : Measurable (fT n₀ s₀ μ) := by
  unfold fT
  refine Measurable.mul ?_ (Real.continuous_sqrt.measurable.comp (continuous_W1 n₀ s₀ μ).measurable)
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

private lemma measurable_Tmap (n₀ s₀ : ℕ) (μ : ℝ) : Measurable (Tmap n₀ s₀ μ) := by
  unfold Tmap
  refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun a => ?_)
  exact (measurable_fT n₀ s₀ μ).comp ((measurable_pi_apply a).comp (WithLp.measurable_ofLp 2 (Fin 2 → ℝ)))

private lemma measurable_latT (n₀ s₀ : ℕ) (μ : ℝ) : Measurable (latT n₀ s₀ μ) :=
  (measurable_Tmap n₀ s₀ μ).comp (measurable_tx μ)

private lemma continuous_scaleVec_G (n₀ s₀ : ℕ) (μ : ℝ) :
    Continuous fun t : TorMom 2 => scaleVec n₀ s₀ (scaleG μ t) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun x => ?_)
  obtain ⟨a, z, b⟩ := x
  have h : Continuous fun t : TorMom 2 => scaleG μ t a z.1 := by
    unfold scaleG
    exact ((UnitAddTorus.mFourier (stepZ z.1.2 a)).continuous.sub continuous_const).div_const _
  refine continuous_const.mul ?_
  fin_cases b
  · exact Complex.continuous_re.comp h
  · exact Complex.continuous_im.comp h

private lemma measurable_latPhi (n₀ s₀ : ℕ) (μ R R' : ℝ) : Measurable (latPhi n₀ s₀ μ R R') := by
  have hq := (continuous_scaleVec_G n₀ s₀ μ).measurable
  have hT := measurable_latT n₀ s₀ μ
  have hj := (scaleJ n₀ s₀).continuous_of_finiteDimensional.measurable
  have hpsi := continuous_psi1.measurable
  have h1 : Measurable fun t => psi1 (‖tx μ t‖ / R') • scaleJ n₀ s₀ (rho (latT n₀ s₀ μ t)) :=
    (hpsi.comp ((measurable_tx μ).norm.div_const R')).smul (hj.comp (measurable_rho.comp hT))
  have h2 : Measurable fun t => psi1 (‖latT n₀ s₀ μ t‖ / R) • (scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (latT n₀ s₀ μ t)) :=
    (hpsi.comp (hT.norm.div_const R)).smul (hq.sub (hj.comp hT))
  exact ((hq.sub h1).sub h2).const_smul (Real.sqrt (Cert2D.theta1 / 2))

private lemma norm_latPhi_bounded {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ : ℝ} (hμ : 0 < μ) (R R' : ℝ) :
    ∃ C, ∀ t : TorMom 2, ‖latPhi n₀ s₀ μ R R' t‖ ≤ C := by
  obtain ⟨Cq, hCq⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_scaleVec_G n₀ s₀ μ).continuousOn
  have hCq0 : 0 ≤ Cq := (norm_nonneg _).trans (hCq 0 (Set.mem_univ _))
  refine ⟨Real.sqrt (Cert2D.theta1 / 2) * (3 * Cq + 1), fun t => ?_⟩
  rw [latPhi, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hqt : ‖scaleVec n₀ s₀ (scaleG μ t)‖ ≤ Cq := hCq t (Set.mem_univ _)
  have hqsq : ‖scaleVec n₀ s₀ (scaleG μ t)‖ ^ 2 = wS n₀ s₀ μ t := by rw [norm_scaleVec, wS_eq n₀ s₀ hμ]
  have hTt : ‖latT n₀ s₀ μ t‖ = ‖scaleVec n₀ s₀ (scaleG μ t)‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_latT_sq n₀ s₀ hμ, hqsq]
  have h1 : ‖psi1 (‖tx μ t‖ / R') • scaleJ n₀ s₀ (rho (latT n₀ s₀ μ t))‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (psi1_nonneg _), norm_scaleJ hn hs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (psi1_le_one _)).trans (norm_rho_le_one _)
  have h2 : ‖psi1 (‖latT n₀ s₀ μ t‖ / R) • (scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (latT n₀ s₀ μ t))‖ ≤ 2 * Cq := by
    rw [norm_smul, Real.norm_of_nonneg (psi1_nonneg _)]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (psi1_le_one _)) ?_
    refine (norm_sub_le _ _).trans ?_
    rw [norm_scaleJ hn hs, hTt]; linarith
  calc ‖latV n₀ s₀ μ R R' t‖
      ≤ ‖scaleVec n₀ s₀ (scaleG μ t) - psi1 (‖tx μ t‖ / R') • scaleJ n₀ s₀ (rho (latT n₀ s₀ μ t))‖ +
        ‖psi1 (‖latT n₀ s₀ μ t‖ / R) • (scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (latT n₀ s₀ μ t))‖ := norm_sub_le _ _
    _ ≤ (‖scaleVec n₀ s₀ (scaleG μ t)‖ + ‖psi1 (‖tx μ t‖ / R') • scaleJ n₀ s₀ (rho (latT n₀ s₀ μ t))‖) + 2 * Cq :=
        add_le_add (norm_sub_le _ _) h2
    _ ≤ 3 * Cq + 1 := by linarith

private lemma norm_latPhi_sq_le_global {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ R R' : ℝ}
    (hμ : 0 < μ) (hR : 20 ≤ R) (hR' : 4 * R ≤ R')
    (hcoer : ∀ t : TorMom 2, R' ≤ ‖tx μ t‖ → 4 * R ^ 2 + 1000 ≤ wS n₀ s₀ μ t)
    (hS : ∀ t : TorMom 2, ‖tx μ t‖ ≤ R' →
      ‖scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (latT n₀ s₀ μ t)‖ ≤ 1 / 100)
    (t : TorMom 2) :
    ‖latPhi n₀ s₀ μ R R' t‖ ^ 2 ≤ 16 / 27 * Cert2D.theta1 * max 0 (wS n₀ s₀ μ t - 1) := by
  have hR0 : 0 < R := by linarith
  have hR'0 : 0 < R' := by linarith
  set T := latT n₀ s₀ μ t
  have hTsq : ‖T‖ ^ 2 = wS n₀ s₀ μ t := norm_latT_sq n₀ s₀ hμ t
  have hqsq : ‖scaleVec n₀ s₀ (scaleG μ t)‖ ^ 2 = wS n₀ s₀ μ t := by rw [norm_scaleVec, wS_eq n₀ s₀ hμ]
  have hqnorm : ‖scaleVec n₀ s₀ (scaleG μ t)‖ = ‖T‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (hqsq.trans hTsq.symm)
  by_cases h1 : ‖T‖ ≤ R
  · have htxlt : ‖tx μ t‖ < R' := by
      by_contra hge
      have := hcoer t (not_lt.1 hge)
      rw [← hTsq] at this
      have : ‖T‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith
    have hψ : psi1 (‖T‖ / R) = 1 := psi1_eq_one ((div_le_one hR0).2 h1)
    have hψ' : psi1 (‖tx μ t‖ / R') = 1 := psi1_eq_one ((div_le_one hR'0).2 htxlt.le)
    have hV : latV n₀ s₀ μ R R' t = scaleJ n₀ s₀ (T - rho T) := by
      unfold latV
      dsimp only
      change scaleVec n₀ s₀ (scaleG μ t) - psi1 (‖tx μ t‖ / R') • scaleJ n₀ s₀ (rho T) -
        psi1 (‖T‖ / R) • (scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ T) = _
      rw [hψ, hψ', one_smul, one_smul, map_sub]
      abel
    have hPhi : ‖latPhi n₀ s₀ μ R R' t‖ ^ 2 = ‖Phi0 Cert2D.theta1 T‖ ^ 2 := by
      rw [latPhi, hV, Phi0_rho, norm_smul, norm_smul, norm_scaleJ hn hs]
    rw [hPhi, ← hTsq]
    exact Cert2D.lemma_5_5.1 T
  · push Not at h1
    have hTge1 : 1 ≤ ‖T‖ := by linarith
    have hwgt : 400 < wS n₀ s₀ μ t := by rw [← hTsq]; nlinarith
    rw [max_eq_right (by linarith)]
    rw [latPhi, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num [Cert2D.theta1])]
    by_cases h2 : ‖T‖ ≤ 2 * R
    · have htxlt : ‖tx μ t‖ < R' := by
        by_contra hge
        have := hcoer t (not_lt.1 hge)
        rw [← hTsq] at this
        have : ‖T‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        nlinarith
      have hψ' : psi1 (‖tx μ t‖ / R') = 1 := psi1_eq_one ((div_le_one hR'0).2 htxlt.le)
      have hV : latV n₀ s₀ μ R R' t =
          scaleJ n₀ s₀ (T - rho T) + (1 - psi1 (‖T‖ / R)) • (scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ T) := by
        unfold latV
        dsimp only
        change scaleVec n₀ s₀ (scaleG μ t) - psi1 (‖tx μ t‖ / R') • scaleJ n₀ s₀ (rho T) -
          psi1 (‖T‖ / R) • (scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ T) = _
        rw [hψ', one_smul, map_sub, sub_smul, one_smul]
        abel
      have hTrho : ‖T - rho T‖ ≤ ‖T‖ := by
        rw [rho_out hTge1]
        have heq : T - (1 / ‖T‖ ^ 4) • T = (1 - 1 / ‖T‖ ^ 4) • T := by module
        rw [heq, norm_smul, Real.norm_of_nonneg (by
          have : 1 ≤ ‖T‖ ^ 4 := one_le_pow₀ hTge1
          rw [sub_nonneg, div_le_one (by positivity)]; exact this)]
        exact mul_le_of_le_one_left (norm_nonneg T) (by
          have : 0 ≤ 1 / ‖T‖ ^ 4 := by positivity
          linarith)
      have hVle : ‖latV n₀ s₀ μ R R' t‖ ≤ ‖T‖ + 1 / 100 := by
        rw [hV]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_scaleJ hn hs]; exact hTrho
        · rw [norm_smul, Real.norm_of_nonneg (by linarith [psi1_le_one (‖T‖ / R)])]
          have h1m : 1 - psi1 (‖T‖ / R) ≤ 1 := by linarith [psi1_nonneg (‖T‖ / R)]
          exact (mul_le_of_le_one_left (norm_nonneg _) h1m).trans (hS t htxlt.le)
      have hVsq : ‖latV n₀ s₀ μ R R' t‖ ^ 2 ≤ 32 / 27 * (wS n₀ s₀ μ t - 1) := by
        have := pow_le_pow_left₀ (norm_nonneg _) hVle 2
        rw [← hTsq]; nlinarith
      have hθ : (0 : ℝ) < Cert2D.theta1 := by norm_num [Cert2D.theta1]
      nlinarith
    · push Not at h2
      have hψ : psi1 (‖T‖ / R) = 0 := psi1_eq_zero ((le_div_iff₀ hR0).2 (by linarith))
      have hV : latV n₀ s₀ μ R R' t =
          scaleVec n₀ s₀ (scaleG μ t) - psi1 (‖tx μ t‖ / R') • scaleJ n₀ s₀ (rho T) := by
        unfold latV
        dsimp only
        change scaleVec n₀ s₀ (scaleG μ t) - psi1 (‖tx μ t‖ / R') • scaleJ n₀ s₀ (rho T) -
          psi1 (‖T‖ / R) • (scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ T) = _
        rw [hψ, zero_smul, sub_zero]
      have hVle : ‖latV n₀ s₀ μ R R' t‖ ≤ ‖T‖ + 1 := by
        rw [hV]
        refine (norm_sub_le _ _).trans (add_le_add hqnorm.le ?_)
        rw [norm_smul, Real.norm_of_nonneg (psi1_nonneg _), norm_scaleJ hn hs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (psi1_le_one _)).trans (norm_rho_le_one T)
      have hVsq : ‖latV n₀ s₀ μ R R' t‖ ^ 2 ≤ 32 / 27 * (wS n₀ s₀ μ t - 1) := by
        have := pow_le_pow_left₀ (norm_nonneg _) hVle 2
        rw [← hTsq]; nlinarith
      have hθ : (0 : ℝ) < Cert2D.theta1 := by norm_num [Cert2D.theta1]
      nlinarith

private lemma pairD_latPhi_lower {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ R R' : ℝ}
    (hμ : 0 < μ) (hR : 20 ≤ R) (hR' : 4 * R ≤ R')
    (hcoer : ∀ t : TorMom 2, R' ≤ ‖tx μ t‖ → 4 * R ^ 2 + 1000 ≤ wS n₀ s₀ μ t)
    (hS : ∀ t : TorMom 2, ‖tx μ t‖ ≤ R' →
      ‖scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (latT n₀ s₀ μ t)‖ ≤ 1 / 100)
    (t t' : TorMom 2) :
    0.020 * (|wS n₀ s₀ μ t - 1| + |wS n₀ s₀ μ t' - 1|) ≤
      pairD (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t t' := by
  have h1 : ∀ u : TorMom 2, ‖latPhi n₀ s₀ μ R R' u‖ ^ 2 ≤ 16 / 27 * Cert2D.theta1 * |wS n₀ s₀ μ u - 1| := by
    intro u
    refine (norm_latPhi_sq_le_global hn hs hμ hR hR' hcoer hS u).trans ?_
    exact mul_le_mul_of_nonneg_left (max_le (abs_nonneg _) (le_abs_self _)) (by norm_num [Cert2D.theta1])
  have h2 := norm_add_sq_real (latPhi n₀ s₀ μ R R' t) (latPhi n₀ s₀ μ R R' t')
  have h3 := sq_nonneg ‖latPhi n₀ s₀ μ R R' t + latPhi n₀ s₀ μ R R' t'‖
  unfold pairD
  have hθ : Cert2D.theta1 = 0.535 := rfl
  rw [hθ] at h1
  nlinarith [h1 t, h1 t', abs_nonneg (wS n₀ s₀ μ t - 1), abs_nonneg (wS n₀ s₀ μ t' - 1)]

private lemma ae_wS_ne_one {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R' : ℝ}
    (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (_hR'0 : 0 < R') (hηR' : η * R' ≤ 1 / 2)
    (hcoer : ∀ t : TorMom 2, R' ≤ ‖tx μ t‖ → 2 ≤ wS n₀ s₀ μ t) :
    ∀ᵐ t : TorMom 2, wS n₀ s₀ μ t ≠ 1 := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have hstrict : StrictMonoOn (W1 n₀ s₀ μ) (Set.Icc 0 R') := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 R') (continuous_W1 n₀ s₀ μ).continuousOn ?_
    intro u hu
    rw [interior_Icc] at hu
    rw [(hasDerivAt_W1 hs hμ u).deriv]
    have h1 := (abs_le.1 (abs_W1'_sub_two_le hn hs hμ hη u)).1
    rw [abs_of_pos hu.1] at h1
    have h2 : η ^ 2 * u ^ 2 ≤ 1 / 4 := by
      have : η * u ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hu.2.le hη0).trans hηR'
      have := pow_le_pow_left₀ (mul_nonneg hη0 hu.1.le) this 2
      rw [mul_pow] at this; linarith
    nlinarith [hu.1]
  let S : Set (Mom 2) := {x | ‖x‖ ≤ R' ∧ W1 n₀ s₀ μ (x 0) + W1 n₀ s₀ μ (x 1) = 1}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {x : Mom 2 | ‖x‖ ≤ R'} := measurableSet_le measurable_norm measurable_const
    have h2 : Measurable fun x : Mom 2 => W1 n₀ s₀ μ (x 0) + W1 n₀ s₀ μ (x 1) :=
      ((continuous_W1 n₀ s₀ μ).measurable.comp ((measurable_pi_apply (0 : Fin 2)).comp (WithLp.measurable_ofLp 2 _))).add
        ((continuous_W1 n₀ s₀ μ).measurable.comp ((measurable_pi_apply (1 : Fin 2)).comp (WithLp.measurable_ofLp 2 _)))
    exact h1.inter (h2 (MeasurableSet.singleton 1))
  have hS_vol : (volume : Measure (Mom 2)) S = 0 := by
    let e : (ℝ × ℝ) ≃ᵐ Mom 2 :=
      ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm).trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
    have hmp : MeasurePreserving e ((volume : Measure ℝ).prod volume) (volume : Measure (Mom 2)) := by
      have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
          ((volume : Measure ℝ).prod volume) (volume : Measure (Fin 2 → ℝ)) :=
        (volume_preserving_finTwoArrow ℝ).symm
      have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
          (volume : Measure (Fin 2 → ℝ)) (volume : Measure (Mom 2)) :=
        PiLp.volume_preserving_toLp (Fin 2)
      exact h2.comp h1
    rw [← hmp.measure_preimage hS_meas.nullMeasurableSet, Measure.prod_apply (e.measurable hS_meas)]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_left (e.measurable hS_meas)) |>.mpr ?_
    refine Filter.Eventually.of_forall fun x0 => ?_
    let A : Set ℝ := Prod.mk x0 ⁻¹' (e ⁻¹' S)
    have hsub : A ⊆ {x1 : ℝ | x1 ∈ Set.Icc (-R') R' ∧ W1 n₀ s₀ μ x1 = 1 - W1 n₀ s₀ μ x0} := by
      intro x1 hx1
      have hmem : e (x0, x1) ∈ S := hx1
      have he0 : (e (x0, x1)) 0 = x0 := by simp [e]
      have he1 : (e (x0, x1)) 1 = x1 := by simp [e]
      have hx1_le : |x1| ≤ R' := by
        have := PiLp.norm_apply_le (e (x0, x1)) 1
        rw [he1, Real.norm_eq_abs] at this
        exact this.trans hmem.1
      refine ⟨abs_le.1 hx1_le, ?_⟩
      have hsum := hmem.2
      rw [he0, he1] at hsum
      linarith
    have hfin : ({x1 : ℝ | x1 ∈ Set.Icc (-R') R' ∧ W1 n₀ s₀ μ x1 = 1 - W1 n₀ s₀ μ x0}).Finite := by
      have hsub2 : {x1 : ℝ | x1 ∈ Set.Icc (-R') R' ∧ W1 n₀ s₀ μ x1 = 1 - W1 n₀ s₀ μ x0} ⊆
          ({x1 : ℝ | x1 ∈ Set.Icc 0 R' ∧ W1 n₀ s₀ μ x1 = 1 - W1 n₀ s₀ μ x0}) ∪
          (Neg.neg '' {x1 : ℝ | x1 ∈ Set.Icc 0 R' ∧ W1 n₀ s₀ μ x1 = 1 - W1 n₀ s₀ μ x0}) := by
        intro x1 hx1
        rcases le_total 0 x1 with h0 | h0
        · exact Or.inl ⟨⟨h0, hx1.1.2⟩, hx1.2⟩
        · refine Or.inr ⟨-x1, ⟨⟨by linarith, by linarith [hx1.1.1]⟩, ?_⟩, neg_neg x1⟩
          rw [W1_neg]; exact hx1.2
      have hsubsing : ({x1 : ℝ | x1 ∈ Set.Icc 0 R' ∧ W1 n₀ s₀ μ x1 = 1 - W1 n₀ s₀ μ x0}).Subsingleton := by
        intro a ha b hb
        exact hstrict.injOn ha.1 hb.1 (ha.2.trans hb.2.symm)
      exact (hsubsing.finite.union (hsubsing.finite.image _)).subset hsub2
    exact measure_mono_null hsub (hfin.measure_zero volume)
  rw [ae_iff]
  have hsub : {t : TorMom 2 | ¬ wS n₀ s₀ μ t ≠ 1} ⊆ tx μ ⁻¹' S := by
    intro t ht
    simp only [Set.mem_ofPred_eq, not_not] at ht
    have hlt : ‖tx μ t‖ < R' := by
      by_contra hge
      have := hcoer t (not_lt.1 hge)
      linarith
    exact ⟨hlt.le, by rwa [← wS_eq_W1_sum n₀ s₀ hμ t]⟩
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply (measurable_tx μ) hS_meas, map_tx hμ, Measure.smul_apply,
    Measure.restrict_apply hS_meas]
  have h0 : HubbardPlane.momMeasure 2 (S ∩ boxS μ) = 0 := by
    refine measure_mono_null Set.inter_subset_left ?_
    unfold HubbardPlane.momMeasure
    rw [Measure.smul_apply, hS_vol, smul_zero]
  rw [h0, smul_zero]

/-! ### Block 2C: Lipschitz `rho`, `hB_far_535`, `hB_large_535`, and Case 2 (`‖tx μ K‖ > R / 2`) -/

private lemma rho_eq_self_of_norm_le_one {v : Mom 2} (hv : ‖v‖ ≤ 1) : rho v = v := by
  by_cases h : 1 ≤ ‖v‖
  · have h1 : ‖v‖ = 1 := le_antisymm hv h
    rw [rho_out h, h1]; simp
  · exact rho_in h

private lemma norm_rho_sub_le_of_one_le {u v : Mom 2} (hu : 1 ≤ ‖u‖) (hv : 1 ≤ ‖v‖) :
    ‖rho u - rho v‖ ≤ 5 * ‖u - v‖ / (min ‖u‖ ‖v‖) ^ 4 := by
  suffices h : ∀ x y : Mom 2, 1 ≤ ‖x‖ → ‖x‖ ≤ ‖y‖ → ‖rho x - rho y‖ ≤ 5 * ‖x - y‖ / ‖x‖ ^ 4 by
    rcases le_total ‖u‖ ‖v‖ with huv | hvu
    · rw [min_eq_left huv]; exact h u v hu huv
    · rw [min_eq_right hvu, norm_sub_rev (rho u), norm_sub_rev u]; exact h v u hv hvu
  intro x y hx hxy
  have hy : 1 ≤ ‖y‖ := hx.trans hxy
  have hx0 : 0 < ‖x‖ := by linarith
  have hy0 : 0 < ‖y‖ := by linarith
  rw [rho_out hx, rho_out hy]
  have heq : (1 / ‖x‖ ^ 4) • x - (1 / ‖y‖ ^ 4) • y =
      (1 / ‖x‖ ^ 4) • (x - y) + (1 / ‖x‖ ^ 4 - 1 / ‖y‖ ^ 4) • y := by module
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hdiff_nn : 0 ≤ 1 / ‖x‖ ^ 4 - 1 / ‖y‖ ^ 4 := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx0.le hxy 4)
  rw [Real.norm_of_nonneg hdiff_nn]
  have h1 : (1 / ‖x‖ ^ 4 - 1 / ‖y‖ ^ 4) * ‖y‖ ≤ 4 * (‖y‖ - ‖x‖) / ‖x‖ ^ 4 := by
    have heq2 : (1 / ‖x‖ ^ 4 - 1 / ‖y‖ ^ 4) * ‖y‖ =
        (‖y‖ - ‖x‖) * ((‖y‖ + ‖x‖) * (‖y‖ ^ 2 + ‖x‖ ^ 2)) / (‖x‖ ^ 4 * ‖y‖ ^ 3) := by
      field_simp; ring
    rw [heq2, div_le_div_iff₀ (by positivity) (by positivity)]
    have hbd : (‖y‖ + ‖x‖) * (‖y‖ ^ 2 + ‖x‖ ^ 2) ≤ 4 * ‖y‖ ^ 3 := by
      have hsq : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ hx0.le hxy 2
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hbd (sub_nonneg.2 hxy)
    have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ ‖x‖ ^ 4)
    linarith
  have htri : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
    have := norm_sub_norm_le y x; rwa [norm_sub_rev] at this
  have h2 : 4 * (‖y‖ - ‖x‖) / ‖x‖ ^ 4 ≤ 4 * ‖x - y‖ / ‖x‖ ^ 4 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h3 : 1 / ‖x‖ ^ 4 * ‖x - y‖ = ‖x - y‖ / ‖x‖ ^ 4 := by ring
  have h4 : ‖x - y‖ / ‖x‖ ^ 4 + 4 * ‖x - y‖ / ‖x‖ ^ 4 = 5 * ‖x - y‖ / ‖x‖ ^ 4 := by ring
  linarith

private lemma norm_rho_sub_le (u v : Mom 2) : ‖rho u - rho v‖ ≤ 5 * ‖u - v‖ := by
  suffices h : ∀ x y : Mom 2, ‖x‖ ≤ ‖y‖ → ‖rho x - rho y‖ ≤ 5 * ‖x - y‖ by
    rcases le_total ‖u‖ ‖v‖ with huv | hvu
    · exact h u v huv
    · rw [norm_sub_rev (rho u), norm_sub_rev u]; exact h v u hvu
  intro x y hxy
  by_cases hx : 1 ≤ ‖x‖
  · have hy : 1 ≤ ‖y‖ := hx.trans hxy
    refine (norm_rho_sub_le_of_one_le hx hy).trans ?_
    rw [min_eq_left hxy]
    exact div_le_self (by positivity) (one_le_pow₀ hx)
  · push Not at hx
    by_cases hy : ‖y‖ ≤ 1
    · rw [rho_eq_self_of_norm_le_one hx.le, rho_eq_self_of_norm_le_one hy]
      linarith [norm_nonneg (x - y)]
    · push Not at hy
      let g : ℝ → ℝ := fun s => ‖(1 - s) • x + s • y‖
      have hg : ContinuousOn g (Set.Icc 0 1) :=
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)).norm.continuousOn
      have hg0 : g 0 ≤ 1 := by simp [g, hx.le]
      have hg1 : 1 ≤ g 1 := by simp [g, hy.le]
      obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg ⟨hg0, hg1⟩
      let w : Mom 2 := (1 - s) • x + s • y
      have hw : ‖w‖ = 1 := hgs
      have h1 : ‖rho x - rho w‖ ≤ 5 * ‖x - w‖ := by
        rw [rho_eq_self_of_norm_le_one hx.le, rho_eq_self_of_norm_le_one hw.le]
        linarith [norm_nonneg (x - w)]
      have h2 : ‖rho w - rho y‖ ≤ 5 * ‖w - y‖ := by
        refine (norm_rho_sub_le_of_one_le hw.ge hy.le).trans ?_
        rw [min_eq_left (by linarith : ‖w‖ ≤ ‖y‖), hw]; norm_num
      have hxw : x - w = s • (x - y) := by simp only [w]; module
      have hwy : w - y = (1 - s) • (x - y) := by simp only [w]; module
      have hsum : ‖x - w‖ + ‖w - y‖ = ‖x - y‖ := by
        rw [hxw, hwy, norm_smul, norm_smul, Real.norm_of_nonneg hs.1,
          Real.norm_of_nonneg (sub_nonneg.2 hs.2)]
        ring
      calc ‖rho x - rho y‖ = ‖(rho x - rho w) + (rho w - rho y)‖ := by abel_nf
        _ ≤ ‖rho x - rho w‖ + ‖rho w - rho y‖ := norm_add_le _ _
        _ ≤ 5 * ‖x - w‖ + 5 * ‖w - y‖ := add_le_add h1 h2
        _ = 5 * ‖x - y‖ := by linarith

/-- General vector-form `pairD`, `pairM`, `pairBeta` at `θ₁ = 0.535` (zero regularization). -/
private def vF {H : Type*} [NormedAddCommGroup H] (q q' : H) : ℝ :=
  (max 0 (1 - ‖q‖ ^ 2) + max 0 (1 - ‖q'‖ ^ 2)) / 2

private def vM {H : Type*} [NormedAddCommGroup H] (q q' u u' : H) : ℝ :=
  Cert2D.theta1 / 4 * (‖q - q'‖ ^ 2 - ‖(q - u) - (q' - u')‖ ^ 2)

private def vD {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (q q' u u' : H) : ℝ :=
  (|‖q‖ ^ 2 - 1| + |‖q'‖ ^ 2 - 1|) / 2 -
    Cert2D.theta1 / 2 * (‖q - u‖ ^ 2 + ‖q' - u'‖ ^ 2 - inner ℝ (q - u) (q' - u'))

private def vBeta {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (q q' u u' : H) : ℝ :=
  vF q q' / 2 - (2 * vF q q' + vM q q' u u') ^ 2 / (8 * vD q q' u u')

private lemma vM_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (q q' u u' : H) :
    vM q q' u u' = Cert2D.theta1 / 4 * (2 * inner ℝ (q - q') (u - u') - ‖u - u'‖ ^ 2) := by
  have h : (q - u) - (q' - u') = (q - q') - (u - u') := by abel
  rw [vM, h, norm_sub_sq_real (q - q') (u - u')]; ring

private lemma abs_vM_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (q q' u u' : H) :
    |vM q q' u u'| ≤ Cert2D.theta1 / 4 * (2 * (‖q - q'‖ * ‖u - u'‖) + ‖u - u'‖ ^ 2) := by
  have h0 : (0 : ℝ) ≤ Cert2D.theta1 / 4 := by norm_num [Cert2D.theta1]
  have h1 := abs_le.1 (abs_real_inner_le_norm (q - q') (u - u'))
  rw [vM_eq, abs_mul, abs_of_nonneg h0]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) h0
  · linarith [h1.1]
  · linarith [h1.2, sq_nonneg ‖u - u'‖]

private lemma vBeta_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (q q' u u' : H) :
    vBeta q q' u u' = vBeta q' q u' u := by
  have h1 : vF q q' = vF q' q := by unfold vF; ring
  have h2 : vM q q' u u' = vM q' q u' u := by
    unfold vM; rw [norm_sub_rev q q', norm_sub_rev (q - u)]
  have h3 : vD q q' u u' = vD q' q u' u := by
    unfold vD; rw [real_inner_comm]; ring
  unfold vBeta; rw [h1, h2, h3]

private lemma hB_far_535 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (q q' u u' : H) (hq : 1000 ≤ ‖q‖ ^ 2) (hq' : 1000 ≤ ‖q'‖ ^ 2)
    (hu : ‖u‖ ≤ 1.1) (hu' : ‖u'‖ ≤ 1.1) :
    1 ≤ vD q q' u u' ∧ -(‖u‖ ^ 2 + ‖u'‖ ^ 2) ≤ vBeta q q' u u' := by
  have hfar : ∀ x r : H, 1000 ≤ ‖x‖ ^ 2 → ‖r‖ ≤ 1.1 → ‖x - r‖ ^ 2 ≤ 1.08 * ‖x‖ ^ 2 := by
    intro x r hx hr
    have h0 := norm_nonneg x
    have h1 : 31 ≤ ‖x‖ := by nlinarith
    have h2 : ‖x - r‖ ≤ ‖x‖ + 1.1 := (norm_sub_le _ _).trans (by linarith)
    have h3 : ‖x - r‖ ^ 2 ≤ (‖x‖ + 1.1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith
  have h1 := hfar q u hq hu
  have h2 := hfar q' u' hq' hu'
  have h3 := norm_add_sq_real (q - u) (q' - u')
  have h4 := sq_nonneg ‖(q - u) + (q' - u')‖
  have kU : 0.06 * (‖q‖ ^ 2 + ‖q'‖ ^ 2) ≤ vD q q' u u' := by
    rw [vD, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), Cert2D.theta1]
    linarith
  refine ⟨by linarith, ?_⟩
  have kF : vF q q' = 0 := by
    rw [vF, max_eq_left (by linarith), max_eq_left (by linarith)]; norm_num
  have hy : ‖q - q'‖ ^ 2 ≤ 2 * (‖q‖ ^ 2 + ‖q'‖ ^ 2) := by
    nlinarith [norm_sub_le q q', norm_nonneg (q - q'), norm_nonneg q, norm_nonneg q', sq_nonneg (‖q‖ - ‖q'‖)]
  have hz : ‖u - u'‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖u'‖ ^ 2) := by
    nlinarith [norm_sub_le u u', norm_nonneg (u - u'), norm_nonneg u, norm_nonneg u', sq_nonneg (‖u‖ - ‖u'‖)]
  have hz2 : ‖u - u'‖ ^ 2 ≤ 5 := by
    have : ‖u‖ ^ 2 ≤ 1.1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    have : ‖u'‖ ^ 2 ≤ 1.1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu' 2
    linarith
  set y := ‖q - q'‖
  set z := ‖u - u'‖
  have kM : vM q q' u u' ^ 2 ≤ 0.22 * (‖q‖ ^ 2 + ‖q'‖ ^ 2) * z ^ 2 := by
    have h1' : vM q q' u u' ^ 2 ≤ (Cert2D.theta1 / 4 * (2 * (y * z) + z ^ 2)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_vM_le q q' u u') 2
    have h2' : (2 * y + z) ^ 2 ≤ 11 * (‖q‖ ^ 2 + ‖q'‖ ^ 2) := by nlinarith [sq_nonneg (y - 2 * z)]
    have h3' : (Cert2D.theta1 / 4 * (2 * (y * z) + z ^ 2)) ^ 2 =
        Cert2D.theta1 ^ 2 / 16 * (z ^ 2 * (2 * y + z) ^ 2) := by ring
    have h4' := mul_le_mul_of_nonneg_left h2' (sq_nonneg z)
    have h5' : Cert2D.theta1 ^ 2 / 16 ≤ 0.02 := by norm_num [Cert2D.theta1]
    have h6' := mul_le_mul_of_nonneg_right h5' (by positivity : 0 ≤ z ^ 2 * (2 * y + z) ^ 2)
    have h7' : 0 ≤ z ^ 2 * (‖q‖ ^ 2 + ‖q'‖ ^ 2) := by positivity
    rw [h3'] at h1'
    linarith
  have hq2 : vM q q' u u' ^ 2 / (8 * vD q q' u u') ≤ z ^ 2 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h1' := mul_le_mul_of_nonneg_right kU (sq_nonneg z)
    have h7' : 0 ≤ z ^ 2 * (‖q‖ ^ 2 + ‖q'‖ ^ 2) := by positivity
    linarith
  rw [vBeta, kF, mul_zero, zero_add, zero_div]
  linarith

private lemma hB_large_535 (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (q q' u u' : H),
        ‖q‖ ≤ A → M ≤ ‖q'‖ ^ 2 → ‖u‖ ≤ 1.1 → ‖u'‖ ≤ ε →
        1 ≤ vD q q' u u' ∧
          max 0 (1 - ‖q‖ ^ 2) / 4 - Cert2D.theta1 ^ 2 / (16 * (1 - Cert2D.theta1)) * ‖u‖ ^ 2 - ε ≤
            vBeta q q' u u' := by
  set c₁ : ℝ := (A + 4) ^ 2
  set c₂ : ℝ := A + 5
  have h1θ : (0 : ℝ) < 1 - Cert2D.theta1 := by norm_num [Cert2D.theta1]
  set B₁ : ℝ := 2 * (c₁ + 1) / (1 - Cert2D.theta1)
  set B₂ : ℝ := (2 * c₂ + c₂ ^ 2 + 24 * c₁) / ε
  refine ⟨(1 + B₁ + B₂) ^ 2, one_le_pow₀ (by linarith [show 0 ≤ B₁ by positivity, show 0 ≤ B₂ by positivity]), fun H _ _ q q' u u' hq hM hu hu' => ?_⟩
  have hn : 1 + B₁ + B₂ ≤ ‖q'‖ := le_of_sq_le_sq hM (norm_nonneg _)
  have hn1 : 1 ≤ ‖q'‖ := by linarith [show 0 ≤ B₁ by positivity, show 0 ≤ B₂ by positivity]
  have hU : (1 - Cert2D.theta1) / 2 * ‖q'‖ ^ 2 - c₁ * ‖q'‖ ≤ vD q q' u u' := by
    have x1 : ‖q - u‖ ≤ A + 1.1 := (norm_sub_le _ _).trans (by linarith)
    have x2 : ‖q' - u'‖ ≤ ‖q'‖ + 1 := (norm_sub_le _ _).trans (by linarith)
    have y1 : ‖q - u‖ ^ 2 ≤ (A + 1.1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) x1 2
    have y2 : ‖q' - u'‖ ^ 2 ≤ (‖q'‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) x2 2
    have y3 : ‖q - u‖ * ‖q' - u'‖ ≤ (A + 1.1) * (‖q'‖ + 1) := mul_le_mul x1 x2 (norm_nonneg _) (by linarith)
    have hi := (abs_le.1 (abs_real_inner_le_norm (q - u) (q' - u'))).1
    have h1 := le_abs_self (‖q'‖ ^ 2 - 1)
    have h2 := abs_nonneg (‖q‖ ^ 2 - 1)
    have h3 : (A + 1.1) ^ 2 ≤ (A + 1.1) ^ 2 * ‖q'‖ := le_mul_of_one_le_right (sq_nonneg _) hn1
    have h4 : A + 1.1 ≤ (A + 1.1) * ‖q'‖ := le_mul_of_one_le_right (by linarith) hn1
    rw [vD, Cert2D.theta1]; dsimp only [c₁]; nlinarith
  have hN : |2 * vF q q' + vM q q' u u'| ≤ Cert2D.theta1 / 2 * ‖q'‖ * (‖u‖ + ε) + c₂ := by
    have hF0 : 0 ≤ 2 * vF q q' ∧ 2 * vF q q' ≤ 1 := by
      have e : max 0 (1 - ‖q'‖ ^ 2) = 0 := max_eq_left (by nlinarith)
      rw [vF, e]
      exact ⟨by linarith [le_max_left 0 (1 - ‖q‖ ^ 2)],
        by linarith [max_le zero_le_one (by linarith [sq_nonneg ‖q‖] : 1 - ‖q‖ ^ 2 ≤ 1)]⟩
    have hz : ‖u - u'‖ ≤ ‖u‖ + ε := (norm_sub_le _ _).trans (by linarith)
    have hz2 : ‖u - u'‖ ≤ 2.1 := by linarith
    have hzsq : ‖u - u'‖ ^ 2 ≤ 2.1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz2 2
    have hy : ‖q - q'‖ ≤ A + ‖q'‖ := (norm_sub_le _ _).trans (by linarith)
    have hyz : ‖q - q'‖ * ‖u - u'‖ ≤ (A + ‖q'‖) * (‖u‖ + ε) := mul_le_mul hy hz (norm_nonneg _) (by linarith)
    have hAz : A * (‖u‖ + ε) ≤ A * 2.1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    obtain ⟨m1, m2⟩ := abs_le.1 (abs_vM_le q q' u u')
    rw [Cert2D.theta1] at m1 m2 ⊢
    rw [abs_le]; dsimp only [c₂]
    constructor <;> linarith [hF0.1, hF0.2]
  have h1 : 2 * (c₁ + 1) ≤ (1 - Cert2D.theta1) * ‖q'‖ := by
    rw [mul_comm (1 - Cert2D.theta1), ← div_le_iff₀ h1θ]
    linarith [show 0 ≤ B₂ by positivity]
  have h2 : 2 * c₂ + c₂ ^ 2 + 24 * c₁ ≤ ε * ‖q'‖ := by
    rw [mul_comm ε, ← div_le_iff₀ hε]
    linarith [show 0 ≤ B₁ by positivity]
  have hU1 : 1 ≤ vD q q' u u' := by nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ ‖q'‖)]
  refine ⟨hU1, ?_⟩
  set κ : ℝ := Cert2D.theta1 ^ 2 / (16 * (1 - Cert2D.theta1))
  have hκ0 : 0 ≤ κ := by dsimp only [κ]; norm_num [Cert2D.theta1]
  have hκ1 : κ ≤ 1 := by dsimp only [κ]; norm_num [Cert2D.theta1]
  have hκ2 : 4 * (1 - Cert2D.theta1) * κ = Cert2D.theta1 ^ 2 / 4 := by dsimp only [κ]; norm_num [Cert2D.theta1]
  have hu2 : ‖u‖ ^ 2 ≤ 1.21 := by
    have := pow_le_pow_left₀ (norm_nonneg u) hu 2; linarith
  set v : ℝ := Cert2D.theta1 / 2 * ‖q'‖ * (‖u‖ + ε)
  have hθ0 : (0 : ℝ) ≤ Cert2D.theta1 := by norm_num [Cert2D.theta1]
  have hv0 : 0 ≤ v := by dsimp only [v]; positivity
  have hv1 : v ≤ ‖q'‖ := by
    have h3 : Cert2D.theta1 / 2 * (‖u‖ + ε) ≤ 1 := by rw [Cert2D.theta1]; linarith
    calc v = ‖q'‖ * (Cert2D.theta1 / 2 * (‖u‖ + ε)) := by dsimp only [v]; ring
      _ ≤ ‖q'‖ * 1 := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = ‖q'‖ := mul_one _
  have hv2 : v ^ 2 ≤ Cert2D.theta1 ^ 2 / 4 * ‖q'‖ ^ 2 * (‖u‖ ^ 2 + 3.2 * ε) := by
    have h3 : (‖u‖ + ε) ^ 2 ≤ ‖u‖ ^ 2 + 3.2 * ε := by
      nlinarith [mul_le_mul_of_nonneg_right hu hε.le, mul_le_mul_of_nonneg_right hε1 hε.le]
    calc v ^ 2 = Cert2D.theta1 ^ 2 / 4 * ‖q'‖ ^ 2 * (‖u‖ + ε) ^ 2 := by dsimp only [v]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hN2 : (2 * vF q q' + vM q q' u u') ^ 2 ≤ v ^ 2 + (2 * c₂ + c₂ ^ 2) * ‖q'‖ := by
    have h3 : (2 * vF q q' + vM q q' u u') ^ 2 ≤ (v + c₂) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hN 2
    nlinarith [mul_le_mul_of_nonneg_right hv1 (by positivity : 0 ≤ c₂),
      mul_le_mul_of_nonneg_left hn1 (sq_nonneg c₂)]
  set K : ℝ := κ * ‖u‖ ^ 2 + ε
  have hK0 : 0 ≤ K := by positivity
  have hK3 : K ≤ 3 := by
    have := mul_le_mul hκ1 hu2 (sq_nonneg ‖u‖) zero_le_one
    dsimp only [K]; linarith
  have hdiv : (2 * vF q q' + vM q q' u u') ^ 2 / (8 * vD q q' u u') ≤ K := by
    rw [div_le_iff₀ (by linarith)]
    have k1 : K * (8 * ((1 - Cert2D.theta1) / 2 * ‖q'‖ ^ 2 - c₁ * ‖q'‖)) ≤ K * (8 * vD q q' u u') :=
      mul_le_mul_of_nonneg_left (by linarith) hK0
    have k2 : K * (8 * ((1 - Cert2D.theta1) / 2 * ‖q'‖ ^ 2 - c₁ * ‖q'‖)) =
        (4 * (1 - Cert2D.theta1) * κ) * ‖q'‖ ^ 2 * ‖u‖ ^ 2 +
        4 * (1 - Cert2D.theta1) * ε * ‖q'‖ ^ 2 - 8 * (c₁ * ‖q'‖) * K := by dsimp only [K]; ring
    have k3 : 8 * (c₁ * ‖q'‖) * K ≤ 8 * (c₁ * ‖q'‖) * 3 := mul_le_mul_of_nonneg_left hK3 (by positivity)
    have k4 : (2 * c₂ + c₂ ^ 2 + 24 * c₁) * ‖q'‖ ≤ ε * ‖q'‖ * ‖q'‖ := mul_le_mul_of_nonneg_right h2 (by linarith)
    have k5 : 0 ≤ ε * ‖q'‖ ^ 2 := by positivity
    have k6 : 4 * (1 - Cert2D.theta1) * ε * ‖q'‖ ^ 2 = 1.86 * (ε * ‖q'‖ ^ 2) := by rw [Cert2D.theta1]; ring
    have k7 : Cert2D.theta1 ^ 2 / 4 * ‖q'‖ ^ 2 * (‖u‖ ^ 2 + 3.2 * ε) =
        Cert2D.theta1 ^ 2 / 4 * ‖q'‖ ^ 2 * ‖u‖ ^ 2 + 0.22898 * (ε * ‖q'‖ ^ 2) := by
      rw [Cert2D.theta1]; ring
    rw [hκ2, k6] at k2
    rw [k7] at hv2
    linarith
  have hF : max 0 (1 - ‖q‖ ^ 2) / 4 ≤ vF q q' / 2 := by
    rw [vF]; linarith [le_max_left 0 (1 - ‖q'‖ ^ 2)]
  rw [vBeta]
  linarith

private def latU (n₀ s₀ : ℕ) (μ R R' : ℝ) (t : TorMom 2) : EuclideanSpace ℝ (ScaleIdx n₀ s₀) :=
  psi1 (‖tx μ t‖ / R') • scaleJ n₀ s₀ (rho (latT n₀ s₀ μ t)) +
    psi1 (‖latT n₀ s₀ μ t‖ / R) • (scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (latT n₀ s₀ μ t))

private lemma pairBeta_latPhi_eq_vBeta {n₀ s₀ : ℕ} {μ R R' : ℝ} (hμ : 0 < μ) (t t' : TorMom 2) :
    pairBeta Cert2D.theta1 (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t t' =
      vBeta (scaleVec n₀ s₀ (scaleG μ t)) (scaleVec n₀ s₀ (scaleG μ t'))
        (latU n₀ s₀ μ R R' t) (latU n₀ s₀ μ R R' t') := by
  have hs : Real.sqrt (Cert2D.theta1 / 2) ^ 2 = Cert2D.theta1 / 2 :=
    Real.sq_sqrt (by norm_num [Cert2D.theta1])
  have h0 : 0 ≤ Real.sqrt (Cert2D.theta1 / 2) := Real.sqrt_nonneg _
  have hq : ∀ x : TorMom 2, ‖scaleVec n₀ s₀ (scaleG μ x)‖ ^ 2 = wS n₀ s₀ μ x := fun x => by
    rw [norm_scaleVec, wS_eq n₀ s₀ hμ]
  have hqdiff : ‖scaleVec n₀ s₀ (scaleG μ t) - scaleVec n₀ s₀ (scaleG μ t')‖ ^ 2 = wS n₀ s₀ μ (t - t') := by
    rw [scaleVec_sub, norm_scaleVec, wS_eq n₀ s₀ hμ]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
    have h : ‖scaleG μ t a z - scaleG μ t' a z‖ = ‖scaleG μ (t - t') a z‖ := by
      rw [scaleG, scaleG, scaleG, ← sub_div, sub_sub_sub_cancel_right, norm_div, norm_div, mFourier_sub_norm]
    rw [h]
  have hV : ∀ x : TorMom 2, latV n₀ s₀ μ R R' x = scaleVec n₀ s₀ (scaleG μ x) - latU n₀ s₀ μ R R' x := by
    intro x; unfold latV latU; dsimp only; abel
  have hF : pairF (wS n₀ s₀ μ) 1 t t' = vF (scaleVec n₀ s₀ (scaleG μ t)) (scaleVec n₀ s₀ (scaleG μ t')) := by
    rw [pairF, vF, negE, negE, hq, hq]
  have hM : 2 * pairB Cert2D.theta1 (wS n₀ s₀ μ) t t' - pairG (latPhi n₀ s₀ μ R R') t t' =
      vM (scaleVec n₀ s₀ (scaleG μ t)) (scaleVec n₀ s₀ (scaleG μ t'))
        (latU n₀ s₀ μ R R' t) (latU n₀ s₀ μ R R' t') := by
    rw [pairB, pairG, vM, latPhi, latPhi, hV, hV, ← smul_sub, norm_smul, Real.norm_of_nonneg h0,
      mul_pow, hs, hqdiff]; ring
  have hD : pairD (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t t' =
      vD (scaleVec n₀ s₀ (scaleG μ t)) (scaleVec n₀ s₀ (scaleG μ t'))
        (latU n₀ s₀ μ R R' t) (latU n₀ s₀ μ R R' t') := by
    rw [pairD, vD, latPhi, latPhi, hV, hV, norm_smul, norm_smul, Real.norm_of_nonneg h0,
      inner_smul_left, inner_smul_right, mul_pow, mul_pow, hs, hq, hq]
    simp only [conj_trivial]
    linear_combination inner ℝ (scaleVec n₀ s₀ (scaleG μ t) - latU n₀ s₀ μ R R' t)
      (scaleVec n₀ s₀ (scaleG μ t') - latU n₀ s₀ μ R R' t') * hs
  rw [pairBeta, vBeta, hF, hD, ← hM, add_sub_assoc]

/-- General `eintegral` lower bound when `f ≤ C` a.e. and `g ≤ f` a.e. for integrable real `g`. -/
private lemma eintegral_ge_of_ae_ge_real {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]
    {g f : α → ℝ} (hf_meas : Measurable f) (hg_int : Integrable g ν)
    (hf_top : ∀ᵐ x ∂ν, f x ≤ 1) (hle : ∀ᵐ x ∂ν, g x ≤ f x) :
    ((∫ x, g x ∂ν : ℝ) : EReal) ≤ HubbardPlane.eintegral ν (fun x => (f x : EReal)) := by
  have hf_int : Integrable f ν := by
    refine ((integrable_const (1 : ℝ)).add hg_int.norm).mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [hf_top, hle] with x h1 h2
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_le]
    have hg : -‖g x‖ ≤ g x := neg_abs_le (g x)
    constructor <;> linarith [norm_nonneg (g x)]
  have heq : HubbardPlane.eintegral ν (fun x => (f x : EReal)) = ((∫ x, f x ∂ν : ℝ) : EReal) := by
    unfold HubbardPlane.eintegral
    have hpos : ∫⁻ x, ((f x : EReal)).toENNReal ∂ν = ∫⁻ x, ENNReal.ofReal (f x) ∂ν :=
      lintegral_congr fun x => by simp
    have hneg : ∫⁻ x, (-(f x : EReal)).toENNReal ∂ν = ∫⁻ x, ENNReal.ofReal (-f x) ∂ν :=
      lintegral_congr fun x => by rw [← EReal.coe_neg]; simp
    rw [hpos, hneg]
    have hp_fin : ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≠ ⊤ := by
      have hlt : ∫⁻ x, ‖f x‖₊ ∂ν < ⊤ := hf_int.2
      refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun x => ?_) hlt)
      have h1 : (‖f x‖₊ : ℝ≥0∞) = ENNReal.ofReal |f x| := by
        rw [← Real.enorm_eq_ofReal_abs]; rfl
      rw [h1]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    have hn_fin : ∫⁻ x, ENNReal.ofReal (-f x) ∂ν ≠ ⊤ := by
      have hlt : ∫⁻ x, ‖f x‖₊ ∂ν < ⊤ := hf_int.2
      refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun x => ?_) hlt)
      have h1 : (‖f x‖₊ : ℝ≥0∞) = ENNReal.ofReal |f x| := by
        rw [← Real.enorm_eq_ofReal_abs]; rfl
      rw [h1]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
    rw [← EReal.coe_ennreal_toReal hp_fin, ← EReal.coe_ennreal_toReal hn_fin, ← EReal.coe_sub]
    congr 1
    exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf_int).symm
  rw [heq, EReal.coe_le_coe_iff]
  exact integral_mono_ae hg_int hf_int hle

private lemma rhoTail_40_le : rhoTail 40 ≤ 1 / 10000 := by
  have h1 : rhoTail 40 = 1 / (2 * Real.pi) * ∫ r in Set.Ioi (0 : ℝ), r * (if r ≤ 40 then 0 else rhoRad r) := by
    unfold rhoTail
    have heq : rhoOut 40 = fun p : Mom 2 => if ‖p‖ ≤ 40 then 0 else rhoRad ‖p‖ := by
      funext p; unfold rhoOut; rw [norm_rho_sq]
    rw [heq, radial_integral (fun r => if r ≤ 40 then 0 else rhoRad r)]
  rw [h1]
  have hsplit : ∫ r in Set.Ioi (0 : ℝ), r * (if r ≤ 40 then 0 else rhoRad r) =
      ∫ r in Set.Ioi (40 : ℝ), r ^ (-5 : ℝ) := by
    have h40 : (0 : ℝ) ≤ 40 := by norm_num
    rw [← Set.Ioc_union_Ioi_eq_Ioi h40]
    have hi1 : IntegrableOn (fun r : ℝ => r * (if r ≤ 40 then 0 else rhoRad r)) (Set.Ioc 0 40) := by
      refine integrableOn_zero.congr_fun (fun r hr => ?_) measurableSet_Ioc
      rw [ite_eq_left hr.2, mul_zero]
    have hi2 : IntegrableOn (fun r : ℝ => r * (if r ≤ 40 then 0 else rhoRad r)) (Set.Ioi 40) := by
      refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) (by norm_num : (0 : ℝ) < 40)).congr_fun
        (fun r hr => ?_) measurableSet_Ioi
      have hr40 : (40 : ℝ) < r := hr
      have hr1 : 1 ≤ r := by linarith
      dsimp only
      rw [ite_eq_right (not_le.2 hr40), rhoRad, ite_eq_left hr1,
        show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast]
      field_simp
    rw [setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi1 hi2]
    have hz : ∫ r in Set.Ioc (0 : ℝ) 40, r * (if r ≤ 40 then 0 else rhoRad r) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun r hr => by rw [ite_eq_left hr.2, mul_zero]]
      simp
    rw [hz, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr40 : (40 : ℝ) < r := hr
    have hr1 : 1 ≤ r := by linarith
    rw [ite_eq_right (not_le.2 hr40), rhoRad, ite_eq_left hr1,
      show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast]
    field_simp
  rw [hsplit, integral_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) (by norm_num : (0 : ℝ) < 40)]
  have hpow : (40 : ℝ) ^ ((-5 : ℝ) + 1) = (40 ^ 4 : ℝ)⁻¹ := by
    rw [show (-5 : ℝ) + 1 = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [hpow]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpos : 0 < 2 * Real.pi := by linarith
  rw [one_div_mul_eq_div, div_le_iff₀ hpos]
  norm_num
  linarith

/-- Case 2 (`R / 2 < ‖tx μ K‖`): `pairJ volume 0.535 (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') K ≥ 0.005 * μ`. -/
private lemma pairJ_large_K_2D {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R R' M_large ε₁ : ℝ}
    (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η)
    (hε₁_pos : 0 < ε₁) (hε₁_le1 : ε₁ ≤ 1) (hε₁_vol : ε₁ * ballVol 40 ≤ 0.001)
    (hM_large : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (q q' u u' : H),
      ‖q‖ ≤ 40 → M_large ≤ ‖q'‖ ^ 2 → ‖u‖ ≤ 1.1 → ‖u'‖ ≤ ε₁ →
      1 ≤ vD q q' u u' ∧
        max 0 (1 - ‖q‖ ^ 2) / 4 - Cert2D.theta1 ^ 2 / (16 * (1 - Cert2D.theta1)) * ‖u‖ ^ 2 - ε₁ ≤
          vBeta q q' u u')
    (hR : 200 ≤ R) (hR_M : 2 * (40 + 2 * Real.sqrt (max M_large 1000) + 3 / ε₁ + 10) ≤ R)
    (hR' : 4 * R ≤ R') (hηR' : η * (2 * R') ≤ 1 / 100) (hbox : 2 * R' < Real.pi / Real.sqrt μ)
    (hcoer : ∀ t : TorMom 2, R' ≤ ‖tx μ t‖ → max (4 * R ^ 2 + 1000) M_large ≤ wS n₀ s₀ μ t)
    (hS_small : ∀ t : TorMom 2, ‖tx μ t‖ ≤ 2 * R' →
      ‖scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (latT n₀ s₀ μ t)‖ ≤
        min (min (1 / 10000000) (ε₁ / 4)) (1 / (100 * (ballVol R' + 1))))
    (hT_close : ∀ t : TorMom 2, ‖tx μ t‖ ≤ 40 → ‖latT n₀ s₀ μ t - tx μ t‖ ≤ 1 / 50000000)
    (K : TorMom 2) (hK : R / 2 < ‖tx μ K‖) :
    ((0.005 * μ : ℝ) : EReal) ≤
      HubbardPlane.pairJ volume Cert2D.theta1 (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') K := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have hR0 : 0 < R := by linarith
  have hR'0 : 0 < R' := by linarith
  have hcoer1 : ∀ t : TorMom 2, R' ≤ ‖tx μ t‖ → 4 * R ^ 2 + 1000 ≤ wS n₀ s₀ μ t :=
    fun t ht => (le_max_left _ _).trans (hcoer t ht)
  have hS100 : ∀ t : TorMom 2, ‖tx μ t‖ ≤ R' →
      ‖scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (latT n₀ s₀ μ t)‖ ≤ 1 / 100 :=
    fun t ht => (hS_small t (by linarith)).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (by norm_num)))
  -- Lower bound on `‖latT t‖` in terms of `‖tx μ t‖` for `‖tx μ t‖ ≤ 2 * R'`
  have hT_ge : ∀ t : TorMom 2, ‖tx μ t‖ ≤ 2 * R' → 0.99 * ‖tx μ t‖ ≤ ‖latT n₀ s₀ μ t‖ := by
    intro t ht
    have hdiff := norm_Tmap_sub_self_le hn hs hμ hη (by positivity : 0 ≤ 2 * R') (by linarith : η * (2 * R') ≤ 1 / 2) ht
    have hη2 : (1 / 3) * η ^ 2 * (2 * R') ^ 2 ≤ 0.01 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ η * (2 * R')) hηR' 2
      rw [mul_pow] at this; nlinarith
    have hsub := norm_sub_norm_le (tx μ t) (latT n₀ s₀ μ t)
    rw [norm_sub_rev] at hsub
    have : ‖latT n₀ s₀ μ t - tx μ t‖ ≤ 0.01 * ‖tx μ t‖ :=
      hdiff.trans (mul_le_mul_of_nonneg_right hη2 (norm_nonneg _))
    linarith
  have hT_ge40 : ∀ t : TorMom 2, 40 < ‖tx μ t‖ → 1000 ≤ ‖scaleVec n₀ s₀ (scaleG μ t)‖ ^ 2 := by
    intro t ht
    rw [norm_scaleVec, ← wS_eq n₀ s₀ hμ]
    by_cases h1 : ‖tx μ t‖ ≤ R'
    · rw [← norm_latT_sq n₀ s₀ hμ]
      have := hT_ge t (by linarith)
      nlinarith
    · exact (by nlinarith : (1000 : ℝ) ≤ 4 * R ^ 2 + 1000).trans (hcoer1 t (not_le.1 h1).le)
  -- Norm bound on `latU`
  have hU_le_11 : ∀ t : TorMom 2, ‖latU n₀ s₀ μ R R' t‖ ≤ 1.1 := by
    intro t
    unfold latU
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖psi1 (‖tx μ t‖ / R') • scaleJ n₀ s₀ (rho (latT n₀ s₀ μ t))‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (psi1_nonneg _), norm_scaleJ hn hs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (psi1_le_one _)).trans (norm_rho_le_one _)
    have h2 : ‖psi1 (‖latT n₀ s₀ μ t‖ / R) • (scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (latT n₀ s₀ μ t))‖ ≤ 1 / 100 := by
      by_cases htx : ‖tx μ t‖ ≤ R'
      · rw [norm_smul, Real.norm_of_nonneg (psi1_nonneg _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (psi1_le_one _)).trans (hS100 t htx)
      · have hco := hcoer1 t (not_le.1 htx).le
        rw [← norm_latT_sq n₀ s₀ hμ] at hco
        have hT2R : 2 * R ≤ ‖latT n₀ s₀ μ t‖ := by nlinarith [norm_nonneg (latT n₀ s₀ μ t)]
        rw [psi1_eq_zero ((le_div_iff₀ hR0).2 hT2R), zero_smul, norm_zero]; norm_num
    linarith
  -- `latU` bound on `‖tx μ t‖ ≤ 40`
  have hU_in40 : ∀ t : TorMom 2, ‖tx μ t‖ ≤ 40 → ‖latU n₀ s₀ μ R R' t‖ ^ 2 ≤ ‖rho (tx μ t)‖ ^ 2 + 1 / 1000000 := by
    intro t ht
    have h1 : ‖latU n₀ s₀ μ R R' t‖ ≤ ‖rho (tx μ t)‖ + 2 / 10000000 := by
      unfold latU
      refine (norm_add_le _ _).trans ?_
      have ha : ‖psi1 (‖tx μ t‖ / R') • scaleJ n₀ s₀ (rho (latT n₀ s₀ μ t))‖ ≤ ‖rho (tx μ t)‖ + 1 / 10000000 := by
        rw [norm_smul, Real.norm_of_nonneg (psi1_nonneg _), norm_scaleJ hn hs]
        refine (mul_le_of_le_one_left (norm_nonneg _) (psi1_le_one _)).trans ?_
        have hlip := norm_rho_sub_le (latT n₀ s₀ μ t) (tx μ t)
        have hsub := norm_sub_norm_le (rho (latT n₀ s₀ μ t)) (rho (tx μ t))
        linarith [hT_close t ht]
      have hb : ‖psi1 (‖latT n₀ s₀ μ t‖ / R) • (scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (latT n₀ s₀ μ t))‖ ≤ 1 / 10000000 := by
        rw [norm_smul, Real.norm_of_nonneg (psi1_nonneg _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (psi1_le_one _)).trans
          ((hS_small t (by linarith)).trans ((min_le_left _ _).trans (min_le_left _ _)))
      linarith
    have hr1 : ‖rho (tx μ t)‖ ≤ 1 := norm_rho_le_one _
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [norm_nonneg (rho (tx μ t))]
  -- `latU` bound on `‖tx μ t‖ > 40`
  let δS : ℝ := 1 / (100 * (ballVol R' + 1))
  have hU_out40 : ∀ t : TorMom 2, 40 < ‖tx μ t‖ →
      ‖latU n₀ s₀ μ R R' t‖ ^ 2 ≤ 8 * rhoOut 40 (tx μ t) + 2 * δS ^ 2 * ballInd R' (tx μ t) := by
    intro t ht
    by_cases h2R' : 2 * R' ≤ ‖tx μ t‖
    · have hψ' : psi1 (‖tx μ t‖ / R') = 0 := psi1_eq_zero ((le_div_iff₀ hR'0).2 h2R')
      have hco := hcoer1 t (by linarith)
      rw [← norm_latT_sq n₀ s₀ hμ] at hco
      have hψ : psi1 (‖latT n₀ s₀ μ t‖ / R) = 0 :=
        psi1_eq_zero ((le_div_iff₀ hR0).2 (by nlinarith [norm_nonneg (latT n₀ s₀ μ t)]))
      have hU0 : latU n₀ s₀ μ R R' t = 0 := by unfold latU; rw [hψ', hψ, zero_smul, zero_smul, add_zero]
      rw [hU0, norm_zero, zero_pow two_ne_zero]
      exact add_nonneg (mul_nonneg (by norm_num) (rhoOut_nonneg _ _))
        (mul_nonneg (by positivity) (ballInd_nonneg _ _))
    · push Not at h2R'
      have hTge : 0.99 * ‖tx μ t‖ ≤ ‖latT n₀ s₀ μ t‖ := hT_ge t h2R'.le
      have hTge1 : 1 ≤ ‖latT n₀ s₀ μ t‖ := by linarith
      have hxge1 : 1 ≤ ‖tx μ t‖ := by linarith
      have hrho : ‖rho (latT n₀ s₀ μ t)‖ ≤ 2 * ‖rho (tx μ t)‖ := by
        rw [norm_rho_out hTge1, norm_rho_out hxge1]
        have hcube : ‖tx μ t‖ ^ 3 ≤ 2 * ‖latT n₀ s₀ μ t‖ ^ 3 := by
          have : (0.99 * ‖tx μ t‖) ^ 3 ≤ ‖latT n₀ s₀ μ t‖ ^ 3 :=
            pow_le_pow_left₀ (by positivity) hTge 3
          nlinarith [pow_nonneg (norm_nonneg (tx μ t)) 3]
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have h1 : ‖psi1 (‖tx μ t‖ / R') • scaleJ n₀ s₀ (rho (latT n₀ s₀ μ t))‖ ≤ 2 * ‖rho (tx μ t)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (psi1_nonneg _), norm_scaleJ hn hs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (psi1_le_one _)).trans hrho
      have h2 : ‖psi1 (‖latT n₀ s₀ μ t‖ / R) • (scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (latT n₀ s₀ μ t))‖ ^ 2 ≤
          δS ^ 2 * ballInd R' (tx μ t) := by
        by_cases hR't : ‖tx μ t‖ ≤ R'
        · rw [ballInd, ite_eq_left hR't, mul_one, norm_smul, Real.norm_of_nonneg (psi1_nonneg _)]
          refine pow_le_pow_left₀ (mul_nonneg (psi1_nonneg _) (norm_nonneg _)) ?_ 2
          exact (mul_le_of_le_one_left (norm_nonneg _) (psi1_le_one _)).trans
            ((hS_small t h2R'.le).trans (min_le_right _ _))
        · have hco := hcoer1 t (not_le.1 hR't).le
          rw [← norm_latT_sq n₀ s₀ hμ] at hco
          have hψ : psi1 (‖latT n₀ s₀ μ t‖ / R) = 0 :=
            psi1_eq_zero ((le_div_iff₀ hR0).2 (by nlinarith [norm_nonneg (latT n₀ s₀ μ t)]))
          rw [hψ, zero_smul, norm_zero, zero_pow two_ne_zero]
          exact mul_nonneg (sq_nonneg _) (ballInd_nonneg _ _)
      have htri : ‖latU n₀ s₀ μ R R' t‖ ^ 2 ≤
          2 * ‖psi1 (‖tx μ t‖ / R') • scaleJ n₀ s₀ (rho (latT n₀ s₀ μ t))‖ ^ 2 +
          2 * ‖psi1 (‖latT n₀ s₀ μ t‖ / R) • (scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (latT n₀ s₀ μ t))‖ ^ 2 := by
        unfold latU
        have := norm_add_le (psi1 (‖tx μ t‖ / R') • scaleJ n₀ s₀ (rho (latT n₀ s₀ μ t)))
          (psi1 (‖latT n₀ s₀ μ t‖ / R) • (scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (latT n₀ s₀ μ t)))
        have := pow_le_pow_left₀ (norm_nonneg _) this 2
        nlinarith [sq_nonneg (‖psi1 (‖tx μ t‖ / R') • scaleJ n₀ s₀ (rho (latT n₀ s₀ μ t))‖ -
          ‖psi1 (‖latT n₀ s₀ μ t‖ / R) • (scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (latT n₀ s₀ μ t))‖)]
      have h1sq : ‖psi1 (‖tx μ t‖ / R') • scaleJ n₀ s₀ (rho (latT n₀ s₀ μ t))‖ ^ 2 ≤ 4 * rhoOut 40 (tx μ t) := by
        rw [rhoOut, ite_eq_right (not_le.2 ht)]
        have := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith
      linarith
  -- Pointwise lower bound when one point has `‖tx μ t‖ ≤ 40` and the other is far (`> R/2 - 40`)
  set κ₁ : ℝ := Cert2D.theta1 ^ 2 / (16 * (1 - Cert2D.theta1))
  have hκ₁_nn : 0 ≤ κ₁ := by dsimp only [κ₁]; norm_num [Cert2D.theta1]
  have hpair_in : ∀ t t' : TorMom 2, ‖tx μ t‖ ≤ 40 → R / 2 - 40 < ‖tx μ t'‖ →
      max 0 (1 - ‖tx μ t‖ ^ 2) / 4 - κ₁ * ‖rho (tx μ t)‖ ^ 2 - (ε₁ + 1 / 1000000) ≤
        vBeta (scaleVec n₀ s₀ (scaleG μ t)) (scaleVec n₀ s₀ (scaleG μ t'))
          (latU n₀ s₀ μ R R' t) (latU n₀ s₀ μ R R' t') := by
    intro t t' ht ht'
    have hqt : ‖scaleVec n₀ s₀ (scaleG μ t)‖ ≤ 40 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [norm_scaleVec, ← wS_eq n₀ s₀ hμ]
      exact (wS_le hn hs hμ t).trans (pow_le_pow_left₀ (norm_nonneg _) ht 2)
    have hqt' : M_large ≤ ‖scaleVec n₀ s₀ (scaleG μ t')‖ ^ 2 := by
      rw [norm_scaleVec, ← wS_eq n₀ s₀ hμ]
      by_cases h1 : ‖tx μ t'‖ ≤ R'
      · rw [← norm_latT_sq n₀ s₀ hμ]
        have h2 := hT_ge t' (by linarith)
        have h3 : Real.sqrt (max M_large 1000) ≤ ‖latT n₀ s₀ μ t'‖ := by
          have : 0 ≤ 3 / ε₁ := by positivity
          linarith
        have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
        rw [Real.sq_sqrt (by positivity : 0 ≤ max M_large 1000)] at h4
        exact (le_max_left M_large 1000).trans h4
      · exact (le_max_right _ _).trans (hcoer t' (not_le.1 h1).le)
    have hUt' : ‖latU n₀ s₀ μ R R' t'‖ ≤ ε₁ := by
      unfold latU
      refine (norm_add_le _ _).trans ?_
      have ha : ‖psi1 (‖tx μ t'‖ / R') • scaleJ n₀ s₀ (rho (latT n₀ s₀ μ t'))‖ ≤ ε₁ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (psi1_nonneg _), norm_scaleJ hn hs]
        refine (mul_le_of_le_one_left (norm_nonneg _) (psi1_le_one _)).trans ?_
        have hTge_eps : 2 / ε₁ ≤ ‖latT n₀ s₀ μ t'‖ := by
          have h3e : 0 < 1 / ε₁ := by positivity
          by_cases h1 : ‖tx μ t'‖ ≤ R'
          · have h2 := hT_ge t' (by linarith)
            have : 0 ≤ Real.sqrt (max M_large 1000) := Real.sqrt_nonneg _
            have h3 : 3 / ε₁ = 3 * (1 / ε₁) := by ring
            have h4 : 2 / ε₁ = 2 * (1 / ε₁) := by ring
            linarith
          · have hco := hcoer1 t' (not_le.1 h1).le
            rw [← norm_latT_sq n₀ s₀ hμ] at hco
            have h2R : 2 * R ≤ ‖latT n₀ s₀ μ t'‖ := by nlinarith [norm_nonneg (latT n₀ s₀ μ t')]
            have : 0 ≤ Real.sqrt (max M_large 1000) := Real.sqrt_nonneg _
            have h3 : 3 / ε₁ = 3 * (1 / ε₁) := by ring
            have h4 : 2 / ε₁ = 2 * (1 / ε₁) := by ring
            linarith
        have h1e := norm_rho_small (ε := ε₁ / 2) (by linarith) (by linarith) (p := latT n₀ s₀ μ t')
          (by rw [div_div_eq_mul_div, one_mul]; exact hTge_eps)
        exact h1e
      have hb : ‖psi1 (‖latT n₀ s₀ μ t'‖ / R) • (scaleVec n₀ s₀ (scaleG μ t') - scaleJ n₀ s₀ (latT n₀ s₀ μ t'))‖ ≤ ε₁ / 2 := by
        by_cases h1 : ‖tx μ t'‖ ≤ R'
        · rw [norm_smul, Real.norm_of_nonneg (psi1_nonneg _)]
          exact (mul_le_of_le_one_left (norm_nonneg _) (psi1_le_one _)).trans
            ((hS_small t' (by linarith)).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))))
        · have hco := hcoer1 t' (not_le.1 h1).le
          rw [← norm_latT_sq n₀ s₀ hμ] at hco
          have hψ : psi1 (‖latT n₀ s₀ μ t'‖ / R) = 0 :=
            psi1_eq_zero ((le_div_iff₀ hR0).2 (by nlinarith [norm_nonneg (latT n₀ s₀ μ t')]))
          rw [hψ, zero_smul, norm_zero]; linarith
      linarith
    have hstep := (hM_large _ (scaleVec n₀ s₀ (scaleG μ t)) (scaleVec n₀ s₀ (scaleG μ t'))
      (latU n₀ s₀ μ R R' t) (latU n₀ s₀ μ R R' t') hqt hqt' (hU_le_11 t) hUt').2
    have hm : max 0 (1 - ‖tx μ t‖ ^ 2) ≤ max 0 (1 - ‖scaleVec n₀ s₀ (scaleG μ t)‖ ^ 2) := by
      refine max_le_max le_rfl ?_
      rw [norm_scaleVec, ← wS_eq n₀ s₀ hμ]
      linarith [wS_le hn hs hμ t]
    have hU2 := hU_in40 t ht
    have hκ_le1 : κ₁ ≤ 1 := by dsimp only [κ₁]; norm_num [Cert2D.theta1]
    have hmul1 : κ₁ * ‖latU n₀ s₀ μ R R' t‖ ^ 2 ≤ κ₁ * (‖rho (tx μ t)‖ ^ 2 + 1 / 1000000) :=
      mul_le_mul_of_nonneg_left hU2 hκ₁_nn
    have hmul2 : κ₁ * (‖rho (tx μ t)‖ ^ 2 + 1 / 1000000) ≤ κ₁ * ‖rho (tx μ t)‖ ^ 2 + 1 / 1000000 := by
      have : κ₁ * (1 / 1000000) ≤ 1 * (1 / 1000000) :=
        mul_le_mul_of_nonneg_right hκ_le1 (by norm_num)
      linarith
    have hmul3 : max 0 (1 - ‖tx μ t‖ ^ 2) / 4 ≤ max 0 (1 - ‖scaleVec n₀ s₀ (scaleG μ t)‖ ^ 2) / 4 :=
      div_le_div_of_nonneg_right hm (by norm_num)
    exact le_trans (by linarith [hmul1, hmul2, hmul3]) hstep
  -- Assemble the single-point integrable lower bound `g_L(t) + g_L(t + K) ≤ pairBeta(t, t + K)`
  let gL : Mom 2 → ℝ := fun x =>
    max 0 (1 - ‖x‖ ^ 2) / 4 - κ₁ * rhoIn 40 x - (ε₁ + 1 / 1000000) * ballInd 40 x -
      8 * rhoOut 40 x - 2 * δS ^ 2 * ballInd R' x
  have hpt : ∀ t : TorMom 2, gL (tx μ t) + gL (tx μ (t + K)) ≤
      pairBeta Cert2D.theta1 (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t (t + K) := by
    intro t
    rw [pairBeta_latPhi_eq_vBeta hμ]
    have htri : ‖tx μ K‖ ≤ ‖tx μ (t + K)‖ + ‖tx μ t‖ := by
      have := norm_tx_add_le hμ (t + K) (-t)
      rw [norm_tx_neg hμ] at this
      rwa [show t + K + -t = K by abel] at this
    have hgL_in : ∀ x : Mom 2, ‖x‖ ≤ 40 →
        gL x ≤ max 0 (1 - ‖x‖ ^ 2) / 4 - κ₁ * ‖rho x‖ ^ 2 - (ε₁ + 1 / 1000000) := by
      intro x hx
      dsimp only [gL]
      rw [rhoIn, ballInd, rhoOut, ite_eq_left hx, ite_eq_left hx, ite_eq_left hx]
      have : 0 ≤ 2 * δS ^ 2 * ballInd R' x := mul_nonneg (by positivity) (ballInd_nonneg _ _)
      linarith
    have hgL_out : ∀ x : Mom 2, 40 < ‖x‖ → gL x = -(8 * rhoOut 40 x + 2 * δS ^ 2 * ballInd R' x) := by
      intro x hx
      have h1 : ¬ ‖x‖ ≤ 40 := not_le.2 hx
      have hmax : max 0 (1 - ‖x‖ ^ 2) = 0 := max_eq_left (by nlinarith)
      dsimp only [gL]
      rw [rhoIn, ballInd, ite_eq_right h1, ite_eq_right h1, hmax]; ring
    by_cases ht : ‖tx μ t‖ ≤ 40
    · have ht' : R / 2 - 40 < ‖tx μ (t + K)‖ := by linarith
      have ht'40 : 40 < ‖tx μ (t + K)‖ := by linarith
      have h1 := hpair_in t (t + K) ht ht'
      have h2 := hgL_in (tx μ t) ht
      have h3 := hgL_out (tx μ (t + K)) ht'40
      have hnn : 0 ≤ 8 * rhoOut 40 (tx μ (t + K)) + 2 * δS ^ 2 * ballInd R' (tx μ (t + K)) :=
        add_nonneg (mul_nonneg (by norm_num) (rhoOut_nonneg _ _))
          (mul_nonneg (by positivity) (ballInd_nonneg _ _))
      linarith
    · push Not at ht
      by_cases ht' : ‖tx μ (t + K)‖ ≤ 40
      · have ht_far : R / 2 - 40 < ‖tx μ t‖ := by linarith
        have h1 := hpair_in (t + K) t ht' ht_far
        rw [vBeta_symm] at h1
        have h2 := hgL_in (tx μ (t + K)) ht'
        have h3 := hgL_out (tx μ t) ht
        have hnn : 0 ≤ 8 * rhoOut 40 (tx μ t) + 2 * δS ^ 2 * ballInd R' (tx μ t) :=
          add_nonneg (mul_nonneg (by norm_num) (rhoOut_nonneg _ _))
            (mul_nonneg (by positivity) (ballInd_nonneg _ _))
        linarith
      · push Not at ht'
        have hfar := (hB_far_535 _ _ _ _ (hT_ge40 t ht) (hT_ge40 (t + K) ht') (hU_le_11 t) (hU_le_11 (t + K))).2
        have hu1 := hU_out40 t ht
        have hu2 := hU_out40 (t + K) ht'
        rw [hgL_out (tx μ t) ht, hgL_out (tx μ (t + K)) ht']
        linarith
  -- Integrability and integral lower bound for `gL (tx μ t) + gL (tx μ (t + K))`
  have i1 := (integrable_tx hμ integrable_negPart).div_const 4
  have i2 := (integrable_tx hμ (integrable_rhoIn 40)).const_mul κ₁
  have i3 := (integrable_tx hμ (integrable_ballInd 40)).const_mul (ε₁ + 1 / 1000000)
  have i4 := (integrable_tx hμ (integrable_rhoOut 40)).const_mul 8
  have i5 := (integrable_tx hμ (integrable_ballInd R')).const_mul (2 * δS ^ 2)
  have igL : Integrable (fun t : TorMom 2 => gL (tx μ t)) := (((i1.sub i2).sub i3).sub i4).sub i5
  have ig_int : Integrable (fun t : TorMom 2 => gL (tx μ t) + gL (tx μ (t + K))) :=
    igL.add (integrable_tx_add igL K)
  have hbeta_meas : Measurable (fun t : TorMom 2 =>
      pairBeta Cert2D.theta1 (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t (t + K)) := by
    have hw : Measurable (wS n₀ s₀ μ) := by
      have : wS n₀ s₀ μ = fun t => ‖scaleVec n₀ s₀ (scaleG μ t)‖ ^ 2 :=
        funext fun t => by rw [norm_scaleVec, wS_eq n₀ s₀ hμ]
      rw [this]; exact ((continuous_scaleVec_G n₀ s₀ μ).norm.pow 2).measurable
    have hΦ := measurable_latPhi n₀ s₀ μ R R'
    have hsh : Measurable fun t : TorMom 2 => t + K := measurable_id.add_const K
    unfold pairBeta pairF negE pairB pairG pairD
    have hneg1 : Measurable fun t : TorMom 2 => max 0 (1 - wS n₀ s₀ μ t) :=
      measurable_const.max (measurable_const.sub hw)
    have hneg2 : Measurable fun t : TorMom 2 => max 0 (1 - wS n₀ s₀ μ (t + K)) := hneg1.comp hsh
    have hF : Measurable fun t : TorMom 2 => (max 0 (1 - wS n₀ s₀ μ t) + max 0 (1 - wS n₀ s₀ μ (t + K))) / 2 :=
      (hneg1.add hneg2).div_const 2
    have hB : Measurable fun t : TorMom 2 => Cert2D.theta1 / 8 * wS n₀ s₀ μ (t - (t + K)) :=
      (hw.comp (measurable_id.sub hsh)).const_mul _
    have hG : Measurable fun t : TorMom 2 => ‖latPhi n₀ s₀ μ R R' t - latPhi n₀ s₀ μ R R' (t + K)‖ ^ 2 / 2 :=
      ((hΦ.sub (hΦ.comp hsh)).norm.pow_const 2).div_const 2
    have hD : Measurable fun t : TorMom 2 =>
        (|wS n₀ s₀ μ t - 1| + |wS n₀ s₀ μ (t + K) - 1|) / 2 -
          ‖latPhi n₀ s₀ μ R R' t‖ ^ 2 - ‖latPhi n₀ s₀ μ R R' (t + K)‖ ^ 2 +
          inner ℝ (latPhi n₀ s₀ μ R R' t) (latPhi n₀ s₀ μ R R' (t + K)) :=
      (((((hw.sub measurable_const).abs.add ((hw.comp hsh).sub measurable_const).abs).div_const 2).sub
        (hΦ.norm.pow_const 2)).sub ((hΦ.comp hsh).norm.pow_const 2)).add
        (Measurable.inner hΦ (hΦ.comp hsh))
    exact (hF.div_const 2).sub (((((hF.const_mul 2).add (hB.const_mul 2)).sub hG).pow_const 2).div (hD.const_mul 8))
  have hbeta_top : ∀ᵐ t : TorMom 2, pairBeta Cert2D.theta1 (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t (t + K) ≤ 1 := by
    refine Filter.Eventually.of_forall fun t => ?_
    have hD0 : 0 ≤ pairD (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t (t + K) :=
      le_trans (by positivity) (pairD_latPhi_lower hn hs hμ (by linarith) hR' hcoer1 hS100 t (t + K))
    have hF1 : pairF (wS n₀ s₀ μ) 1 t (t + K) ≤ 1 := by
      unfold pairF negE
      have hw0 : ∀ x, 0 ≤ wS n₀ s₀ μ x := fun x => by rw [← norm_latT_sq n₀ s₀ hμ]; positivity
      have h1 : max 0 (1 - wS n₀ s₀ μ t) ≤ 1 := max_le zero_le_one (by linarith [hw0 t])
      have h2 : max 0 (1 - wS n₀ s₀ μ (t + K)) ≤ 1 := max_le zero_le_one (by linarith [hw0 (t + K)])
      linarith
    unfold pairBeta
    have : 0 ≤ (2 * pairF (wS n₀ s₀ μ) 1 t (t + K) + 2 * pairB Cert2D.theta1 (wS n₀ s₀ μ) t (t + K) -
        pairG (latPhi n₀ s₀ μ R R') t (t + K)) ^ 2 / (8 * pairD (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t (t + K)) :=
      div_nonneg (sq_nonneg _) (by linarith)
    linarith
  have heint := eintegral_ge_of_ae_ge_real volume hbeta_meas ig_int hbeta_top (Filter.Eventually.of_forall hpt)
  refine le_trans ?_ heint
  rw [EReal.coe_le_coe_iff, integral_add igL (integrable_tx_add igL K),
    integral_tx_add K (fun t => gL (tx μ t))]
  have he : ∫ t : TorMom 2, gL (tx μ t) =
      (∫ t : TorMom 2, max 0 (1 - ‖tx μ t‖ ^ 2)) / 4 -
      κ₁ * (∫ t : TorMom 2, rhoIn 40 (tx μ t)) -
      (ε₁ + 1 / 1000000) * (∫ t : TorMom 2, ballInd 40 (tx μ t)) -
      8 * (∫ t : TorMom 2, rhoOut 40 (tx μ t)) -
      2 * δS ^ 2 * (∫ t : TorMom 2, ballInd R' (tx μ t)) := by
    have i12 : Integrable (fun t : TorMom 2 => max 0 (1 - ‖tx μ t‖ ^ 2) / 4 - κ₁ * rhoIn 40 (tx μ t)) := i1.sub i2
    have i123 : Integrable (fun t : TorMom 2 => max 0 (1 - ‖tx μ t‖ ^ 2) / 4 - κ₁ * rhoIn 40 (tx μ t) -
        (ε₁ + 1 / 1000000) * ballInd 40 (tx μ t)) := i12.sub i3
    have i1234 : Integrable (fun t : TorMom 2 => max 0 (1 - ‖tx μ t‖ ^ 2) / 4 - κ₁ * rhoIn 40 (tx μ t) -
        (ε₁ + 1 / 1000000) * ballInd 40 (tx μ t) - 8 * rhoOut 40 (tx μ t)) := i123.sub i4
    dsimp only [gL]
    rw [integral_sub i1234 i5, integral_sub i123 i4, integral_sub i12 i3, integral_sub i1 i2,
      integral_div, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [he]
  have hneg : ∫ t : TorMom 2, max 0 (1 - ‖tx μ t‖ ^ 2) = μ * L12 := by
    rw [← integral_negPart]
    refine integral_tx (g := fun x : Mom 2 => max 0 (1 - ‖x‖ ^ 2)) hμ integrable_negPart.aestronglyMeasurable fun x hx => ?_
    have hlt : ¬ ‖x‖ < Real.pi / Real.sqrt μ := fun h => hx (mem_boxS_of_norm_lt h)
    have hgt : 1 < ‖x‖ := by linarith
    exact max_eq_left (by nlinarith)
  have hball40 : ∫ t : TorMom 2, ballInd 40 (tx μ t) = μ * ballVol 40 := by
    refine integral_tx hμ (integrable_ballInd 40).aestronglyMeasurable fun x hx => ite_eq_right fun h => hx ?_
    exact mem_boxS_of_norm_lt (by linarith)
  have hballR' : ∫ t : TorMom 2, ballInd R' (tx μ t) = μ * ballVol R' := by
    refine integral_tx hμ (integrable_ballInd R').aestronglyMeasurable fun x hx => ite_eq_right fun h => hx ?_
    exact mem_boxS_of_norm_lt (by linarith)
  have hrhoIn : ∫ t : TorMom 2, rhoIn 40 (tx μ t) ≤ μ * (1 / (4 * Real.pi)) := by
    rw [← integral_rho_sq]
    refine (integral_tx_le hμ (integrable_rhoIn 40) (rhoIn_nonneg 40)).trans ?_
    refine mul_le_mul_of_nonneg_left (integral_mono (integrable_rhoIn 40) integrable_rho_sq fun x => ?_) hμ.le
    change rhoIn 40 x ≤ ‖rho x‖ ^ 2
    unfold rhoIn; split_ifs
    · exact le_rfl
    · positivity
  have hrhoOut : ∫ t : TorMom 2, rhoOut 40 (tx μ t) ≤ μ * (1 / 10000) := by
    refine (integral_tx_le hμ (integrable_rhoOut 40) (rhoOut_nonneg 40)).trans ?_
    exact mul_le_mul_of_nonneg_left rhoTail_40_le hμ.le
  have hδS_bound : 2 * δS ^ 2 * (μ * ballVol R') ≤ μ * 0.0002 := by
    have hv0 : 0 ≤ ballVol R' := ballVol_nonneg R'
    have h1 : δS * ballVol R' ≤ 1 / 100 := by
      dsimp only [δS]
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    have h2 : δS ≤ 1 / 100 := by
      dsimp only [δS]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h3 : 2 * δS ^ 2 * ballVol R' ≤ 0.0002 := by
      have : δS * (δS * ballVol R') ≤ (1 / 100) * (1 / 100) :=
        mul_le_mul h2 h1 (mul_nonneg (by positivity) hv0) (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_left h3 hμ.le
    linarith
  have hball40_le : ballVol 40 ≤ 600 := by
    have h1 : ballVol 40 = 1 / (2 * Real.pi) * ∫ r in Set.Ioi (0 : ℝ), r * (if r ≤ 40 then 1 else 0) := by
      unfold ballVol
      have heq : ballInd 40 = fun p : Mom 2 => if ‖p‖ ≤ 40 then (1 : ℝ) else 0 := rfl
      rw [heq, radial_integral (fun r => if r ≤ 40 then (1 : ℝ) else 0)]
    rw [h1]
    have hsplit : ∫ r in Set.Ioi (0 : ℝ), r * (if r ≤ 40 then (1 : ℝ) else 0) = 800 := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 40)]
      have hi1 : IntegrableOn (fun r : ℝ => r * (if r ≤ 40 then (1 : ℝ) else 0)) (Set.Ioc 0 40) := by
        refine (continuous_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
          (fun r hr => by rw [ite_eq_left hr.2, mul_one]; rfl) measurableSet_Ioc
      have hi2 : IntegrableOn (fun r : ℝ => r * (if r ≤ 40 then (1 : ℝ) else 0)) (Set.Ioi 40) := by
        refine integrableOn_zero.congr_fun (fun r hr => by
          have : (40 : ℝ) < r := hr
          rw [ite_eq_right (not_le.2 this), mul_zero]) measurableSet_Ioi
      rw [setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi1 hi2]
      have hz : ∫ r in Set.Ioi (40 : ℝ), r * (if r ≤ 40 then (1 : ℝ) else 0) = 0 := by
        rw [setIntegral_congr_fun measurableSet_Ioi fun r hr => by
          have : (40 : ℝ) < r := hr; rw [ite_eq_right (not_le.2 this), mul_zero]]
        simp
      rw [hz, add_zero, setIntegral_congr_fun measurableSet_Ioc fun r hr => by rw [ite_eq_left hr.2, mul_one],
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 40)]
      norm_num
    rw [hsplit]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]
    linarith
  have hmain : 0.006 * μ ≤ μ * L12 / 4 - κ₁ * (μ * (1 / (4 * Real.pi))) := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hκval : κ₁ < 0.039 := by dsimp only [κ₁]; norm_num [Cert2D.theta1]
    have h1 : 0.0215 / Real.pi ≤ L12 / 4 - κ₁ / (4 * Real.pi) := by
      unfold L12
      rw [div_div, div_le_iff₀ hpi0]
      have e1 : (1 / (8 * Real.pi * 4) - κ₁ / (4 * Real.pi)) * Real.pi = 1 / 32 - κ₁ / 4 := by
        field_simp; ring
      rw [e1]
      linarith
    have h2 : (0.0053 : ℝ) ≤ 0.0215 / Real.pi := by
      rw [le_div_iff₀ hpi0]; linarith
    have h3 : μ * L12 / 4 - κ₁ * (μ * (1 / (4 * Real.pi))) = μ * (L12 / 4 - κ₁ / (4 * Real.pi)) := by ring
    rw [h3]
    have : 0.0053 * μ ≤ μ * (L12 / 4 - κ₁ / (4 * Real.pi)) := by nlinarith
    -- Wait: 0.0215 / 3.1416 = 0.00684, using π < 3.15 gives 0.0215 / 3.15 = 0.00682!
    have hpi315 : Real.pi < 3.15 := Real.pi_lt_d2
    have h2' : (0.006 : ℝ) ≤ 0.0215 / Real.pi := by
      rw [le_div_iff₀ hpi0]; linarith
    nlinarith
  rw [hneg, hball40, hballR']
  have h1 : κ₁ * (∫ t : TorMom 2, rhoIn 40 (tx μ t)) ≤ κ₁ * (μ * (1 / (4 * Real.pi))) :=
    mul_le_mul_of_nonneg_left hrhoIn hκ₁_nn
  have h2 : (ε₁ + 1 / 1000000) * (μ * ballVol 40) ≤ μ * 0.0016 := by
    have : (ε₁ + 1 / 1000000) * ballVol 40 ≤ 0.0016 := by linarith
    nlinarith
  have h3 : 8 * (∫ t : TorMom 2, rhoOut 40 (tx μ t)) ≤ μ * 0.0008 := by linarith
  linarith

/-! ### Block 2D: Elementary 2D integral bounds (`1/E₀`, `1/E₀²`, and `1/E_lat` via dyadic shells) -/

/-- Orthogonal rotation of `Mom 2` sending `(1, 0)` to `K / ‖K‖`. -/
private def rotLinear (K : Mom 2) (hK : K ≠ 0) : Mom 2 ≃ₗᵢ[ℝ] Mom 2 :=
  let k : ℝ := ‖K‖
  have hk : k ≠ 0 := (norm_pos_iff.mpr hK).ne'
  let c : ℝ := K 0 / k
  let s : ℝ := K 1 / k
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hnorm : K 0 ^ 2 + K 1 ^ 2 = k ^ 2 := by
      have := EuclideanSpace.real_norm_sq_eq K
      rw [Fin.sum_univ_two] at this; exact this.symm
    dsimp only [c, s]; field_simp [hk]; exact hnorm
  { toLinearEquiv :=
    { toFun := fun v => WithLp.toLp 2 ![c * v 0 - s * v 1, s * v 0 + c * v 1]
      invFun := fun v => WithLp.toLp 2 ![c * v 0 + s * v 1, -s * v 0 + c * v 1]
      map_add' := fun u v => by
        refine PiLp.ext fun a => ?_
        fin_cases a <;> simp <;> ring
      map_smul' := fun r v => by
        refine PiLp.ext fun a => ?_
        fin_cases a <;> simp <;> ring
      left_inv := fun v => by
        refine PiLp.ext fun a => ?_
        fin_cases a
        · change c * (c * v 0 - s * v 1) + s * (s * v 0 + c * v 1) = v 0
          linear_combination v 0 * hcs
        · change -s * (c * v 0 - s * v 1) + c * (s * v 0 + c * v 1) = v 1
          linear_combination v 1 * hcs
      right_inv := fun v => by
        refine PiLp.ext fun a => ?_
        fin_cases a
        · change c * (c * v 0 + s * v 1) - s * (-s * v 0 + c * v 1) = v 0
          linear_combination v 0 * hcs
        · change s * (c * v 0 + s * v 1) + c * (-s * v 0 + c * v 1) = v 1
          linear_combination v 1 * hcs }
    norm_map' := fun v => by
      refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      change (c * v 0 - s * v 1) ^ 2 + (s * v 0 + c * v 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2
      linear_combination (v 0 ^ 2 + v 1 ^ 2) * hcs }

private def rotMap (K : Mom 2) (hK : K ≠ 0) : (ℝ × ℝ) ≃ᵐ Mom 2 :=
  (((MeasurableEquiv.finTwoArrow (α := ℝ)).symm).trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).trans
    (rotLinear K hK).toHomeomorph.toMeasurableEquiv

private lemma measurePreserving_rotMap (K : Mom 2) (hK : K ≠ 0) :
    MeasurePreserving (rotMap K hK) ((volume : Measure ℝ).prod volume) (volume : Measure (Mom 2)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
      ((volume : Measure ℝ).prod volume) (volume : Measure (Fin 2 → ℝ)) :=
    (volume_preserving_finTwoArrow ℝ).symm
  have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
      (volume : Measure (Fin 2 → ℝ)) (volume : Measure (Mom 2)) :=
    PiLp.volume_preserving_toLp (Fin 2)
  have h3 : MeasurePreserving (rotLinear K hK) (volume : Measure (Mom 2)) (volume : Measure (Mom 2)) :=
    (rotLinear K hK).measurePreserving
  exact h3.comp (h2.comp h1)

private lemma norm_rotMap_sq (K : Mom 2) (hK : K ≠ 0) (z : ℝ × ℝ) :
    ‖rotMap K hK z‖ ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  have h1 : ‖rotMap K hK z‖ = ‖WithLp.toLp 2 ![z.1, z.2]‖ := by
    change ‖rotLinear K hK (WithLp.toLp 2 ![z.1, z.2])‖ = _
    exact (rotLinear K hK).norm_map _
  rw [h1, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma inner_rotMap_K (K : Mom 2) (hK : K ≠ 0) (z : ℝ × ℝ) :
    inner ℝ (rotMap K hK z) K = ‖K‖ * z.1 := by
  have hk : ‖K‖ ≠ 0 := (norm_pos_iff.mpr hK).ne'
  have hnorm : K 0 ^ 2 + K 1 ^ 2 = ‖K‖ ^ 2 := by
    have := EuclideanSpace.real_norm_sq_eq K
    rw [Fin.sum_univ_two] at this; exact this.symm
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  change K 0 * (K 0 / ‖K‖ * z.1 - K 1 / ‖K‖ * z.2) + K 1 * (K 1 / ‖K‖ * z.1 + K 0 / ‖K‖ * z.2) = ‖K‖ * z.1
  field_simp [hk]
  linear_combination z.1 * hnorm

private lemma norm_rotMap_add_K_sq (K : Mom 2) (hK : K ≠ 0) (z : ℝ × ℝ) :
    ‖rotMap K hK z + K‖ ^ 2 = (z.1 + ‖K‖) ^ 2 + z.2 ^ 2 := by
  rw [norm_add_sq_real, norm_rotMap_sq K hK z, inner_rotMap_K K hK z]
  ring

private lemma abs_sq_sub_ge_sq (y c : ℝ) (hy : 0 ≤ y) :
    (y - Real.sqrt (max 0 c)) ^ 2 ≤ |y ^ 2 - c| := by
  rcases le_total c 0 with hc | hc
  · rw [max_eq_left hc, Real.sqrt_zero, sub_zero, abs_of_nonneg (by nlinarith)]
    linarith
  · rw [max_eq_right hc]
    set y₀ := Real.sqrt c
    have hy₀ : 0 ≤ y₀ := Real.sqrt_nonneg c
    have hy₀2 : y₀ ^ 2 = c := Real.sq_sqrt hc
    rw [← hy₀2, show y ^ 2 - y₀ ^ 2 = (y - y₀) * (y + y₀) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ y + y₀), ← sq_abs (y - y₀)]
    have hle : |y - y₀| ≤ y + y₀ := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (y - y₀)]

private lemma integral_inv_sq_add_le {a b y₀ c : ℝ} (hab : a ≤ b) (hc : 0 < c) :
    ∫ y in Set.Icc a b, 1 / ((y - y₀) ^ 2 + c) ≤ 4 / Real.sqrt c := by
  have hsq : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hcont : Continuous fun y : ℝ => 1 / ((y - y₀) ^ 2 + c) :=
    continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      fun y => (by positivity : (y - y₀) ^ 2 + c ≠ 0)
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  let F : ℝ → ℝ := fun y => (1 / Real.sqrt c) * Real.arctan ((y - y₀) / Real.sqrt c)
  have hderiv : ∀ y ∈ Set.uIcc a b, HasDerivAt F (1 / ((y - y₀) ^ 2 + c)) y := by
    intro y _
    have hlin : HasDerivAt (fun x : ℝ => (x - y₀) / Real.sqrt c) (1 / Real.sqrt c) y := by
      simpa using ((hasDerivAt_id y).sub_const y₀).div_const (Real.sqrt c)
    have harc := (Real.hasDerivAt_arctan ((y - y₀) / Real.sqrt c)).comp y hlin
    have hF := harc.const_mul (1 / Real.sqrt c)
    have heq : 1 / Real.sqrt c * (1 / (1 + ((y - y₀) / Real.sqrt c) ^ 2) * (1 / Real.sqrt c)) =
        1 / ((y - y₀) ^ 2 + c) := by
      have hsq2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
      have hden : (y - y₀) ^ 2 + c ≠ 0 := by positivity
      field_simp [hsq.ne', hden]
      rw [hsq2]; ring
    rwa [heq] at hF
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  have h1 : Real.arctan ((b - y₀) / Real.sqrt c) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
  have h2 : -(Real.pi / 2) ≤ Real.arctan ((a - y₀) / Real.sqrt c) := (Real.neg_pi_div_two_lt_arctan _).le
  have hpi : Real.pi < 4 := Real.pi_lt_four
  dsimp only [F]
  rw [← mul_sub, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (by linarith) hsq.le

private lemma integral_inv_abs_add_le {R c b : ℝ} (hR : 0 ≤ R) (hb : 0 < b) :
    ∫ y in Set.Icc (-R) R, 1 / (|y ^ 2 - c| + b) ≤ 8 / Real.sqrt b := by
  have hcont : Continuous fun y : ℝ => 1 / (|y ^ 2 - c| + b) :=
    continuous_const.div (((continuous_id.pow 2).sub continuous_const).abs.add continuous_const)
      fun y => (by positivity : |y ^ 2 - c| + b ≠ 0)
  have hsplit : ∫ y in Set.Icc (-R) R, 1 / (|y ^ 2 - c| + b) =
      2 * ∫ y in Set.Icc (0 : ℝ) R, 1 / (|y ^ 2 - c| + b) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hR,
      ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-R) 0)
        (hcont.intervalIntegrable 0 R)]
    have hneg : ∫ y in (-R)..(0 : ℝ), 1 / (|y ^ 2 - c| + b) = ∫ y in (0 : ℝ)..R, 1 / (|y ^ 2 - c| + b) := by
      have := intervalIntegral.integral_comp_neg (f := fun y : ℝ => 1 / (|y ^ 2 - c| + b)) (a := -R) (b := 0)
      simp only [neg_zero, neg_neg, neg_sq] at this
      exact this
    linarith
  rw [hsplit]
  set y₀ := Real.sqrt (max 0 c)
  have hle : ∫ y in Set.Icc (0 : ℝ) R, 1 / (|y ^ 2 - c| + b) ≤
      ∫ y in Set.Icc (0 : ℝ) R, 1 / ((y - y₀) ^ 2 + b) := by
    refine setIntegral_mono_on hcont.integrableOn_Icc ?_ measurableSet_Icc fun y hy => ?_
    · exact (continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
        fun y => (by positivity : (y - y₀) ^ 2 + b ≠ 0)).integrableOn_Icc
    · exact one_div_le_one_div_of_le (by positivity) (by linarith [abs_sq_sub_ge_sq y c hy.1])
  have h1 := integral_inv_sq_add_le (y₀ := y₀) hR hb
  have h2 : 2 * (4 / Real.sqrt b) = 8 / Real.sqrt b := by ring
  linarith

private lemma integral_inv_abs_add_sq_le {R c b : ℝ} (hR : 0 ≤ R) (hb : 0 < b) :
    ∫ y in Set.Icc (-R) R, 1 / (|y ^ 2 - c| + b) ^ 2 ≤ 8 / (b * Real.sqrt b) := by
  have hcont1 : Continuous fun y : ℝ => 1 / (|y ^ 2 - c| + b) :=
    continuous_const.div (((continuous_id.pow 2).sub continuous_const).abs.add continuous_const)
      fun y => (by positivity : |y ^ 2 - c| + b ≠ 0)
  have hcont2 : Continuous fun y : ℝ => 1 / (|y ^ 2 - c| + b) ^ 2 :=
    continuous_const.div ((((continuous_id.pow 2).sub continuous_const).abs.add continuous_const).pow 2)
      fun y => (by positivity : (|y ^ 2 - c| + b) ^ 2 ≠ 0)
  have hle : ∫ y in Set.Icc (-R) R, 1 / (|y ^ 2 - c| + b) ^ 2 ≤
      (1 / b) * ∫ y in Set.Icc (-R) R, 1 / (|y ^ 2 - c| + b) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hcont2.integrableOn_Icc (hcont1.integrableOn_Icc.const_mul _)
      measurableSet_Icc fun y _ => ?_
    have hpos : 0 < |y ^ 2 - c| + b := by positivity
    rw [one_div_mul_one_div, one_div_le_one_div (by positivity) (by positivity)]
    nlinarith [abs_nonneg (y ^ 2 - c)]
  have h1 := integral_inv_abs_add_le (c := c) hR hb
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / b)
  calc ∫ y in Set.Icc (-R) R, 1 / (|y ^ 2 - c| + b) ^ 2
      ≤ 1 / b * (8 / Real.sqrt b) := hle.trans h2
    _ = 8 / (b * Real.sqrt b) := by ring

private lemma integral_inv_sqrt_abs_shift_le {a b x₀ : ℝ} (hab : a ≤ b) :
    IntegrableOn (fun x : ℝ => 1 / Real.sqrt |x - x₀|) (Set.Icc a b) volume ∧
      ∫ x in Set.Icc a b, 1 / Real.sqrt |x - x₀| ≤ 4 * Real.sqrt (max (b - x₀) (x₀ - a)) := by
  set L : ℝ := max (b - x₀) (x₀ - a)
  have hL0 : 0 ≤ L := by
    rcases le_total x₀ b with h | h
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
  have hint_pos : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 L) volume :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2)) |>.1
  have hval_pos : ∫ u in Set.Ioc (0 : ℝ) L, u ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt L := by
    rw [← intervalIntegral.integral_of_le hL0, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
    norm_num
    rw [Real.sqrt_eq_rpow]
    ring
  have hsub : Set.Icc a b ⊆ Set.Icc (x₀ - L) (x₀ + L) := fun x hx =>
    ⟨by linarith [le_max_right (b - x₀) (x₀ - a), hx.1], by linarith [le_max_left (b - x₀) (x₀ - a), hx.2]⟩
  have hI_right : IntegrableOn (fun x : ℝ => 1 / Real.sqrt |x - x₀|) (Set.Ioc x₀ (x₀ + L)) volume ∧
      ∫ x in Set.Ioc x₀ (x₀ + L), 1 / Real.sqrt |x - x₀| = 2 * Real.sqrt L := by
    have hcomp : IntegrableOn (fun x : ℝ => (x - x₀) ^ (-(1 / 2 : ℝ))) (Set.Ioc x₀ (x₀ + L)) volume := by
      have hmp := MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) x₀
      have hset : (fun x => x - x₀) ⁻¹' Set.Ioc 0 L = Set.Ioc x₀ (x₀ + L) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ioc]; constructor <;> intro h <;> constructor <;> linarith
      rw [← hset]
      exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.subRight x₀).measurableEmbedding).mpr hint_pos
    have hcongr : Set.EqOn (fun x : ℝ => 1 / Real.sqrt |x - x₀|) (fun x => (x - x₀) ^ (-(1 / 2 : ℝ)))
        (Set.Ioc x₀ (x₀ + L)) := by
      intro x hx
      have hx0 : 0 < x - x₀ := by linarith [hx.1]
      dsimp only
      rw [abs_of_pos hx0, Real.sqrt_eq_rpow, Real.rpow_neg hx0.le, one_div]
    refine ⟨hcomp.congr_fun hcongr.symm measurableSet_Ioc, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le (by linarith : x₀ ≤ x₀ + L),
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) x₀]
    simpa [intervalIntegral.integral_of_le hL0] using hval_pos
  have hI_left : IntegrableOn (fun x : ℝ => 1 / Real.sqrt |x - x₀|) (Set.Ico (x₀ - L) x₀) volume ∧
      ∫ x in Set.Ico (x₀ - L) x₀, 1 / Real.sqrt |x - x₀| = 2 * Real.sqrt L := by
    have hcomp : IntegrableOn (fun x : ℝ => (x₀ - x) ^ (-(1 / 2 : ℝ))) (Set.Ico (x₀ - L) x₀) volume := by
      have hmp : MeasurePreserving (fun x : ℝ => x₀ - x) volume volume := by
        have h1 : MeasurePreserving (fun x : ℝ => x₀ + x) volume volume :=
          MeasureTheory.measurePreserving_add_left volume x₀
        have h2 : MeasurePreserving (fun x : ℝ => -x) volume volume :=
          Measure.measurePreserving_neg volume
        simpa [Function.comp_def, sub_eq_add_neg] using h1.comp h2
      have hset : (fun x => x₀ - x) ⁻¹' Set.Ioc 0 L = Set.Ico (x₀ - L) x₀ := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]; constructor <;> intro h <;> constructor <;> linarith
      rw [← hset]
      let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addLeft x₀)
      have he : (⇑e : ℝ → ℝ) = fun x => x₀ - x := funext fun x => by simp [e, sub_eq_add_neg]
      rw [← he] at hmp ⊢
      exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hint_pos
    have hcongr : Set.EqOn (fun x : ℝ => 1 / Real.sqrt |x - x₀|) (fun x => (x₀ - x) ^ (-(1 / 2 : ℝ)))
        (Set.Ico (x₀ - L) x₀) := by
      intro x hx
      have hx0 : 0 < x₀ - x := by linarith [hx.2]
      dsimp only
      rw [abs_of_neg (by linarith : x - x₀ < 0), show -(x - x₀) = x₀ - x by ring,
        Real.sqrt_eq_rpow, Real.rpow_neg hx0.le, one_div]
    refine ⟨hcomp.congr_fun hcongr.symm measurableSet_Ico, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ico hcongr,
      MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : x₀ - L ≤ x₀),
      intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) x₀]
    simpa [intervalIntegral.integral_of_le hL0] using hval_pos
  have hunion : Set.Ico (x₀ - L) x₀ ∪ Set.Ioc x₀ (x₀ + L) = Set.Icc (x₀ - L) (x₀ + L) \ {x₀} := by
    ext x
    simp only [Set.mem_union, Set.mem_Ico, Set.mem_Ioc, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1, by linarith⟩, ne_of_lt h2⟩
      · exact ⟨⟨by linarith, h2⟩, ne_of_gt h1⟩
    · rintro ⟨⟨h1, h2⟩, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr ⟨hgt, h2⟩
  have hdisj : Disjoint (Set.Ico (x₀ - L) x₀) (Set.Ioc x₀ (x₀ + L)) :=
    Set.disjoint_left.2 fun x hx1 hx2 => not_lt.2 hx2.1.le hx1.2
  have hae : (Set.Icc (x₀ - L) (x₀ + L) \ {x₀} : Set ℝ) =ᵐ[volume] Set.Icc (x₀ - L) (x₀ + L) := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨by simp, ?_⟩
    have hsub2 : Set.Icc (x₀ - L) (x₀ + L) \ (Set.Icc (x₀ - L) (x₀ + L) \ {x₀}) ⊆ {x₀} := by
      intro x hx; by_contra hne; exact hx.2 ⟨hx.1, hne⟩
    exact measure_mono_null hsub2 (measure_singleton x₀)
  have hI_big : IntegrableOn (fun x : ℝ => 1 / Real.sqrt |x - x₀|) (Set.Icc (x₀ - L) (x₀ + L)) volume := by
    refine (hI_left.1.union hI_right.1).congr_set_ae ?_
    rw [hunion]; exact hae.symm
  refine ⟨hI_big.mono_set hsub, ?_⟩
  have hmono : ∫ x in Set.Icc a b, 1 / Real.sqrt |x - x₀| ≤
      ∫ x in Set.Icc (x₀ - L) (x₀ + L), 1 / Real.sqrt |x - x₀| :=
    setIntegral_mono_set hI_big (Filter.Eventually.of_forall fun x => by positivity) hsub.eventuallyLE
  refine hmono.trans (le_of_eq ?_)
  rw [← setIntegral_congr_set hae, ← hunion,
    setIntegral_union hdisj measurableSet_Ioc hI_left.1 hI_right.1, hI_left.2, hI_right.2]
  ring

private lemma lintegral_inv_E0_le {K : Mom 2} (hK : K ≠ 0) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ v in Metric.closedBall (0 : Mom 2) R,
      ENNReal.ofReal (1 / (|‖v‖ ^ 2 - 1| + |‖v + K‖ ^ 2 - 1|)) ≤
      ENNReal.ofReal (64 * Real.sqrt ((R + ‖K‖ / 2) / ‖K‖)) := by
  set k := ‖K‖
  have hk : 0 < k := norm_pos_iff.mpr hK
  have hmp := measurePreserving_rotMap K hK
  have hmeas_ball : MeasurableSet (Metric.closedBall (0 : Mom 2) R) := Metric.isClosed_closedBall.measurableSet
  have hpre : rotMap K hK ⁻¹' Metric.closedBall (0 : Mom 2) R ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
    intro z hz
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hz
    have hsq : z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 := by
      rw [← norm_rotMap_sq K hK z]; exact pow_le_pow_left₀ (norm_nonneg _) hz 2
    exact ⟨abs_le.1 (by nlinarith [sq_abs z.1, sq_nonneg z.2]),
      abs_le.1 (by nlinarith [sq_abs z.2, sq_nonneg z.1])⟩
  have hstep1 : ∫⁻ v in Metric.closedBall (0 : Mom 2) R,
      ENNReal.ofReal (1 / (|‖v‖ ^ 2 - 1| + |‖v + K‖ ^ 2 - 1|)) ≤
      ∫⁻ z in Set.Icc (-R) R ×ˢ Set.Icc (-R) R,
        ENNReal.ofReal (2 / (|z.2 ^ 2 - (1 - z.1 ^ 2)| + 2 * k * |z.1 + k / 2|)) ∂(volume.prod volume) := by
    rw [← hmp.setLIntegral_comp_preimage_emb (rotMap K hK).measurableEmbedding _ (Metric.closedBall 0 R)]
    refine (lintegral_mono_set hpre).trans (setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc) fun z _ => ?_)
    rw [norm_rotMap_sq K hK z, norm_rotMap_add_K_sq K hK z]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases h0 : |z.2 ^ 2 - (1 - z.1 ^ 2)| + 2 * k * |z.1 + k / 2| = 0
    · rw [h0, div_zero]
      have h1 : |z.1 ^ 2 + z.2 ^ 2 - 1| + |(z.1 + k) ^ 2 + z.2 ^ 2 - 1| = 0 := by
        have ha : |z.2 ^ 2 - (1 - z.1 ^ 2)| = 0 := by linarith [abs_nonneg (z.2 ^ 2 - (1 - z.1 ^ 2)), mul_nonneg (by positivity : 0 ≤ 2 * k) (abs_nonneg (z.1 + k / 2))]
        have hb : 2 * k * |z.1 + k / 2| = 0 := by linarith [abs_nonneg (z.2 ^ 2 - (1 - z.1 ^ 2))]
        have hc : z.1 + k / 2 = 0 := abs_eq_zero.1 ((mul_eq_zero.1 hb).resolve_left (by positivity))
        have hd : z.1 ^ 2 + z.2 ^ 2 - 1 = 0 := by
          have := abs_eq_zero.1 ha; linarith
        have he : (z.1 + k) ^ 2 + z.2 ^ 2 - 1 = 0 := by nlinarith
        rw [hd, he]; norm_num
      rw [h1, div_zero]
    · have hpos : 0 < |z.2 ^ 2 - (1 - z.1 ^ 2)| + 2 * k * |z.1 + k / 2| :=
        lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have htri : |z.2 ^ 2 - (1 - z.1 ^ 2)| + 2 * k * |z.1 + k / 2| ≤
          2 * (|z.1 ^ 2 + z.2 ^ 2 - 1| + |(z.1 + k) ^ 2 + z.2 ^ 2 - 1|) := by
        have h1 : z.2 ^ 2 - (1 - z.1 ^ 2) = z.1 ^ 2 + z.2 ^ 2 - 1 := by ring
        have h2 : ((z.1 + k) ^ 2 + z.2 ^ 2 - 1) - (z.1 ^ 2 + z.2 ^ 2 - 1) = 2 * k * (z.1 + k / 2) := by ring
        have h3 : 2 * k * |z.1 + k / 2| ≤ |z.1 ^ 2 + z.2 ^ 2 - 1| + |(z.1 + k) ^ 2 + z.2 ^ 2 - 1| := by
          have := abs_sub ((z.1 + k) ^ 2 + z.2 ^ 2 - 1) (z.1 ^ 2 + z.2 ^ 2 - 1)
          rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 2 * k)] at this
          linarith
        rw [h1]; linarith [abs_nonneg ((z.1 + k) ^ 2 + z.2 ^ 2 - 1)]
      rw [div_le_div_iff₀ (by linarith) hpos]; linarith
  refine hstep1.trans ?_
  rw [← Measure.prod_restrict, lintegral_prod]
  · have hinner : ∀ x : ℝ, x ≠ -k / 2 →
        ∫⁻ y in Set.Icc (-R) R, ENNReal.ofReal (2 / (|y ^ 2 - (1 - x ^ 2)| + 2 * k * |x + k / 2|)) ≤
        ENNReal.ofReal (16 / Real.sqrt (2 * k * |x + k / 2|)) := by
      intro x hx
      have hb : 0 < 2 * k * |x + k / 2| := mul_pos (by positivity) (abs_pos.2 (by intro h; apply hx; linarith))
      have hcont : Continuous fun y : ℝ => 2 / (|y ^ 2 - (1 - x ^ 2)| + 2 * k * |x + k / 2|) :=
        continuous_const.div (((continuous_id.pow 2).sub continuous_const).abs.add continuous_const)
          fun y => (by positivity)
      rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc (Filter.Eventually.of_forall fun y => by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : (fun y : ℝ => 2 / (|y ^ 2 - (1 - x ^ 2)| + 2 * k * |x + k / 2|)) =
          fun y => 2 * (1 / (|y ^ 2 - (1 - x ^ 2)| + 2 * k * |x + k / 2|)) := by funext y; ring
      rw [heq, integral_const_mul]
      have h1 := integral_inv_abs_add_le (c := 1 - x ^ 2) (by linarith : 0 ≤ R) hb
      calc 2 * ∫ y in Set.Icc (-R) R, 1 / (|y ^ 2 - (1 - x ^ 2)| + 2 * k * |x + k / 2|)
          ≤ 2 * (8 / Real.sqrt (2 * k * |x + k / 2|)) := by linarith
        _ = 16 / Real.sqrt (2 * k * |x + k / 2|) := by ring
    have hae : ∀ᵐ x ∂(volume.restrict (Set.Icc (-R) R)),
        ∫⁻ y in Set.Icc (-R) R, ENNReal.ofReal (2 / (|y ^ 2 - (1 - x ^ 2)| + 2 * k * |x + k / 2|)) ≤
        ENNReal.ofReal (16 / Real.sqrt (2 * k) * (1 / Real.sqrt |x - (-k / 2)|)) := by
      have hne : ∀ᵐ x : ℝ, x ≠ -k / 2 := by
        rw [ae_iff]; have : {x : ℝ | ¬ x ≠ -k / 2} = {-k / 2} := by ext x; simp
        rw [this]; exact measure_singleton _
      filter_upwards [ae_restrict_of_ae hne] with x hx
      refine (hinner x hx).trans (le_of_eq (congrArg ENNReal.ofReal ?_))
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * k), show x - (-k / 2) = x + k / 2 by ring]
      ring
    refine (lintegral_mono_ae hae).trans ?_
    obtain ⟨hint, hval⟩ := integral_inv_sqrt_abs_shift_le (a := -R) (b := R) (x₀ := -k / 2) (by linarith)
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) (Filter.Eventually.of_forall fun x => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul]
    have hmax : max (R - (-k / 2)) ((-k / 2) - (-R)) = R + k / 2 := by
      rw [max_eq_left (by linarith)]; ring
    rw [hmax] at hval
    calc 16 / Real.sqrt (2 * k) * ∫ x in Set.Icc (-R) R, 1 / Real.sqrt |x - -k / 2|
        ≤ 16 / Real.sqrt (2 * k) * (4 * Real.sqrt (R + k / 2)) :=
          mul_le_mul_of_nonneg_left hval (by positivity)
      _ = 64 / Real.sqrt 2 * Real.sqrt ((R + k / 2) / k) := by
          rw [Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ)), Real.sqrt_div (by linarith)]; ring
      _ ≤ 64 * Real.sqrt ((R + k / 2) / k) := by
          have h1 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          have h2 : 64 / Real.sqrt 2 ≤ 64 := div_le_self (by norm_num) h1
          exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
  · exact (ENNReal.measurable_ofReal.comp (measurable_const.div
      ((((measurable_snd.pow_const 2).sub (measurable_const.sub (measurable_fst.pow_const 2))).abs).add
        ((measurable_fst.add measurable_const).abs.const_mul (2 * k))))).aemeasurable

private lemma lintegral_inv_E0_small_le {K : Mom 2} (hK : K ≠ 0) {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) :
    ∫⁻ v in {v : Mom 2 | ‖v‖ ≤ R ∧ |‖v‖ ^ 2 - 1| + |‖v + K‖ ^ 2 - 1| < δ},
      ENNReal.ofReal (1 / (|‖v‖ ^ 2 - 1| + |‖v + K‖ ^ 2 - 1|)) ≤
      ENNReal.ofReal (64 * Real.sqrt δ / ‖K‖) := by
  set k := ‖K‖
  have hk : 0 < k := norm_pos_iff.mpr hK
  have hmp := measurePreserving_rotMap K hK
  set S : Set (Mom 2) := {v : Mom 2 | ‖v‖ ≤ R ∧ |‖v‖ ^ 2 - 1| + |‖v + K‖ ^ 2 - 1| < δ}
  have hpre : rotMap K hK ⁻¹' S ⊆ Set.Icc (-k / 2 - δ / (2 * k)) (-k / 2 + δ / (2 * k)) ×ˢ Set.Icc (-R) R := by
    intro z hz
    obtain ⟨hzR, hzδ⟩ := hz
    have hsq : z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 := by
      rw [← norm_rotMap_sq K hK z]; exact pow_le_pow_left₀ (norm_nonneg _) hzR 2
    rw [norm_rotMap_sq K hK z, norm_rotMap_add_K_sq K hK z] at hzδ
    have h2 : ((z.1 + k) ^ 2 + z.2 ^ 2 - 1) - (z.1 ^ 2 + z.2 ^ 2 - 1) = 2 * k * (z.1 + k / 2) := by ring
    have h3 : 2 * k * |z.1 + k / 2| < δ := by
      have := abs_sub ((z.1 + k) ^ 2 + z.2 ^ 2 - 1) (z.1 ^ 2 + z.2 ^ 2 - 1)
      rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 2 * k)] at this
      linarith
    have h4 : |z.1 + k / 2| ≤ δ / (2 * k) := (le_div_iff₀' (by positivity)).2 h3.le
    exact ⟨⟨by linarith [(abs_le.1 h4).1], by linarith [(abs_le.1 h4).2]⟩,
      abs_le.1 (by nlinarith [sq_abs z.2, sq_nonneg z.1])⟩
  have hstep1 : ∫⁻ v in S, ENNReal.ofReal (1 / (|‖v‖ ^ 2 - 1| + |‖v + K‖ ^ 2 - 1|)) ≤
      ∫⁻ z in Set.Icc (-k / 2 - δ / (2 * k)) (-k / 2 + δ / (2 * k)) ×ˢ Set.Icc (-R) R,
        ENNReal.ofReal (2 / (|z.2 ^ 2 - (1 - z.1 ^ 2)| + 2 * k * |z.1 + k / 2|)) ∂(volume.prod volume) := by
    rw [← hmp.setLIntegral_comp_preimage_emb (rotMap K hK).measurableEmbedding _ S]
    refine (lintegral_mono_set hpre).trans (setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc) fun z _ => ?_)
    rw [norm_rotMap_sq K hK z, norm_rotMap_add_K_sq K hK z]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases h0 : |z.2 ^ 2 - (1 - z.1 ^ 2)| + 2 * k * |z.1 + k / 2| = 0
    · rw [h0, div_zero]
      have ha : |z.2 ^ 2 - (1 - z.1 ^ 2)| = 0 := by linarith [abs_nonneg (z.2 ^ 2 - (1 - z.1 ^ 2)), mul_nonneg (by positivity : 0 ≤ 2 * k) (abs_nonneg (z.1 + k / 2))]
      have hb : 2 * k * |z.1 + k / 2| = 0 := by linarith [abs_nonneg (z.2 ^ 2 - (1 - z.1 ^ 2))]
      have hc : z.1 + k / 2 = 0 := abs_eq_zero.1 ((mul_eq_zero.1 hb).resolve_left (by positivity))
      have hd : z.1 ^ 2 + z.2 ^ 2 - 1 = 0 := by have := abs_eq_zero.1 ha; linarith
      have he : (z.1 + k) ^ 2 + z.2 ^ 2 - 1 = 0 := by nlinarith
      rw [hd, he]; norm_num
    · have hpos : 0 < |z.2 ^ 2 - (1 - z.1 ^ 2)| + 2 * k * |z.1 + k / 2| :=
        lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have htri : |z.2 ^ 2 - (1 - z.1 ^ 2)| + 2 * k * |z.1 + k / 2| ≤
          2 * (|z.1 ^ 2 + z.2 ^ 2 - 1| + |(z.1 + k) ^ 2 + z.2 ^ 2 - 1|) := by
        have h1 : z.2 ^ 2 - (1 - z.1 ^ 2) = z.1 ^ 2 + z.2 ^ 2 - 1 := by ring
        have h2 : ((z.1 + k) ^ 2 + z.2 ^ 2 - 1) - (z.1 ^ 2 + z.2 ^ 2 - 1) = 2 * k * (z.1 + k / 2) := by ring
        have h3 : 2 * k * |z.1 + k / 2| ≤ |z.1 ^ 2 + z.2 ^ 2 - 1| + |(z.1 + k) ^ 2 + z.2 ^ 2 - 1| := by
          have := abs_sub ((z.1 + k) ^ 2 + z.2 ^ 2 - 1) (z.1 ^ 2 + z.2 ^ 2 - 1)
          rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 2 * k)] at this
          linarith
        rw [h1]; linarith [abs_nonneg ((z.1 + k) ^ 2 + z.2 ^ 2 - 1)]
      rw [div_le_div_iff₀ (by linarith) hpos]; linarith
  refine hstep1.trans ?_
  rw [← Measure.prod_restrict, lintegral_prod]
  · have hae : ∀ᵐ x ∂(volume.restrict (Set.Icc (-k / 2 - δ / (2 * k)) (-k / 2 + δ / (2 * k)))),
        ∫⁻ y in Set.Icc (-R) R, ENNReal.ofReal (2 / (|y ^ 2 - (1 - x ^ 2)| + 2 * k * |x + k / 2|)) ≤
        ENNReal.ofReal (16 / Real.sqrt (2 * k) * (1 / Real.sqrt |x - (-k / 2)|)) := by
      have hne : ∀ᵐ x : ℝ, x ≠ -k / 2 := by
        rw [ae_iff]; have : {x : ℝ | ¬ x ≠ -k / 2} = {-k / 2} := by ext x; simp
        rw [this]; exact measure_singleton _
      filter_upwards [ae_restrict_of_ae hne] with x hx
      have hb : 0 < 2 * k * |x + k / 2| := mul_pos (by positivity) (abs_pos.2 (by intro h; apply hx; linarith))
      have hcont : Continuous fun y : ℝ => 2 / (|y ^ 2 - (1 - x ^ 2)| + 2 * k * |x + k / 2|) :=
        continuous_const.div (((continuous_id.pow 2).sub continuous_const).abs.add continuous_const)
          fun y => (by positivity)
      rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc (Filter.Eventually.of_forall fun y => by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : (fun y : ℝ => 2 / (|y ^ 2 - (1 - x ^ 2)| + 2 * k * |x + k / 2|)) =
          fun y => 2 * (1 / (|y ^ 2 - (1 - x ^ 2)| + 2 * k * |x + k / 2|)) := by funext y; ring
      rw [heq, integral_const_mul]
      have h1 := integral_inv_abs_add_le (c := 1 - x ^ 2) (by linarith : 0 ≤ R) hb
      have h2 : 16 / Real.sqrt (2 * k * |x + k / 2|) = 16 / Real.sqrt (2 * k) * (1 / Real.sqrt |x - (-k / 2)|) := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * k), show x - (-k / 2) = x + k / 2 by ring]; ring
      rw [← h2]
      calc 2 * ∫ y in Set.Icc (-R) R, 1 / (|y ^ 2 - (1 - x ^ 2)| + 2 * k * |x + k / 2|)
          ≤ 2 * (8 / Real.sqrt (2 * k * |x + k / 2|)) := by linarith
        _ = 16 / Real.sqrt (2 * k * |x + k / 2|) := by ring
    refine (lintegral_mono_ae hae).trans ?_
    obtain ⟨hint, hval⟩ := integral_inv_sqrt_abs_shift_le
      (a := -k / 2 - δ / (2 * k)) (b := -k / 2 + δ / (2 * k)) (x₀ := -k / 2) (by linarith [show 0 < δ / (2 * k) by positivity])
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) (Filter.Eventually.of_forall fun x => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul]
    have hmax : max (-k / 2 + δ / (2 * k) - -k / 2) (-k / 2 - (-k / 2 - δ / (2 * k))) = δ / (2 * k) := by
      have : -k / 2 + δ / (2 * k) - -k / 2 = δ / (2 * k) := by ring
      have : -k / 2 - (-k / 2 - δ / (2 * k)) = δ / (2 * k) := by ring
      simp [*]
    rw [hmax] at hval
    calc 16 / Real.sqrt (2 * k) * ∫ x in Set.Icc (-k / 2 - δ / (2 * k)) (-k / 2 + δ / (2 * k)), 1 / Real.sqrt |x - -k / 2|
        ≤ 16 / Real.sqrt (2 * k) * (4 * Real.sqrt (δ / (2 * k))) := mul_le_mul_of_nonneg_left hval (by positivity)
      _ = 32 * Real.sqrt δ / k := by
          rw [Real.sqrt_div hδ.le]
          have hsq : Real.sqrt (2 * k) ^ 2 = 2 * k := Real.sq_sqrt (by positivity)
          have hne : Real.sqrt (2 * k) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
          field_simp [hne, hk.ne']
          linarith [hsq]
      _ ≤ 64 * Real.sqrt δ / k := by
          have : 0 ≤ Real.sqrt δ / k := by positivity
          calc 32 * Real.sqrt δ / k = 32 * (Real.sqrt δ / k) := by ring
            _ ≤ 64 * (Real.sqrt δ / k) := by linarith
            _ = 64 * Real.sqrt δ / k := by ring
  · exact (ENNReal.measurable_ofReal.comp (measurable_const.div
      ((((measurable_snd.pow_const 2).sub (measurable_const.sub (measurable_fst.pow_const 2))).abs).add
        ((measurable_fst.add measurable_const).abs.const_mul (2 * k))))).aemeasurable

private lemma lintegral_inv_E0_sq_ge_le {K : Mom 2} (hK : K ≠ 0) {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) :
    ∫⁻ v in {v : Mom 2 | ‖v‖ ≤ R ∧ δ ≤ |‖v‖ ^ 2 - 1| + |‖v + K‖ ^ 2 - 1|},
      ENNReal.ofReal (1 / (|‖v‖ ^ 2 - 1| + |‖v + K‖ ^ 2 - 1|) ^ 2) ≤
      ENNReal.ofReal (400 / (‖K‖ * Real.sqrt δ)) := by
  set k := ‖K‖
  have hk : 0 < k := norm_pos_iff.mpr hK
  have hmp := measurePreserving_rotMap K hK
  set S : Set (Mom 2) := {v : Mom 2 | ‖v‖ ≤ R ∧ δ ≤ |‖v‖ ^ 2 - 1| + |‖v + K‖ ^ 2 - 1|}
  have hpre : rotMap K hK ⁻¹' S ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
    intro z hz
    have hsq : z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 := by
      rw [← norm_rotMap_sq K hK z]; exact pow_le_pow_left₀ (norm_nonneg _) hz.1 2
    exact ⟨abs_le.1 (by nlinarith [sq_abs z.1, sq_nonneg z.2]),
      abs_le.1 (by nlinarith [sq_abs z.2, sq_nonneg z.1])⟩
  have hstep1 : ∫⁻ v in S, ENNReal.ofReal (1 / (|‖v‖ ^ 2 - 1| + |‖v + K‖ ^ 2 - 1|) ^ 2) ≤
      ∫⁻ z in Set.Icc (-R) R ×ˢ Set.Icc (-R) R,
        ENNReal.ofReal (16 / (|z.2 ^ 2 - (1 - z.1 ^ 2)| + max (2 * k * |z.1 + k / 2|) δ) ^ 2)
        ∂(volume.prod volume) := by
    rw [← hmp.setLIntegral_comp_preimage_emb (rotMap K hK).measurableEmbedding _ S]
    refine setLIntegral_mono_ae' (by
      have hm1 : MeasurableSet {v : Mom 2 | ‖v‖ ≤ R} := measurableSet_le measurable_norm measurable_const
      have hm2 : MeasurableSet {v : Mom 2 | δ ≤ |‖v‖ ^ 2 - 1| + |‖v + K‖ ^ 2 - 1|} :=
        measurableSet_le measurable_const (((measurable_norm.pow_const 2).sub measurable_const).abs.add
          (((measurable_id.add_const K).norm.pow_const 2).sub measurable_const).abs)
      exact (rotMap K hK).measurable (hm1.inter hm2)) ?_ |>.trans (lintegral_mono_set hpre)
    refine Filter.Eventually.of_forall fun z hz => ?_
    obtain ⟨-, hzδ⟩ := hz
    rw [norm_rotMap_sq K hK z, norm_rotMap_add_K_sq K hK z] at hzδ ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : z.2 ^ 2 - (1 - z.1 ^ 2) = z.1 ^ 2 + z.2 ^ 2 - 1 := by ring
    have h2 : ((z.1 + k) ^ 2 + z.2 ^ 2 - 1) - (z.1 ^ 2 + z.2 ^ 2 - 1) = 2 * k * (z.1 + k / 2) := by ring
    have h3 : 2 * k * |z.1 + k / 2| ≤ |z.1 ^ 2 + z.2 ^ 2 - 1| + |(z.1 + k) ^ 2 + z.2 ^ 2 - 1| := by
      have := abs_sub ((z.1 + k) ^ 2 + z.2 ^ 2 - 1) (z.1 ^ 2 + z.2 ^ 2 - 1)
      rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 2 * k)] at this
      linarith
    have h4 : |z.2 ^ 2 - (1 - z.1 ^ 2)| + max (2 * k * |z.1 + k / 2|) δ ≤
        4 * (|z.1 ^ 2 + z.2 ^ 2 - 1| + |(z.1 + k) ^ 2 + z.2 ^ 2 - 1|) := by
      have hmax : max (2 * k * |z.1 + k / 2|) δ ≤ |z.1 ^ 2 + z.2 ^ 2 - 1| + |(z.1 + k) ^ 2 + z.2 ^ 2 - 1| :=
        max_le h3 hzδ
      rw [h1]; linarith [abs_nonneg ((z.1 + k) ^ 2 + z.2 ^ 2 - 1)]
    have hpos1 : 0 < |z.1 ^ 2 + z.2 ^ 2 - 1| + |(z.1 + k) ^ 2 + z.2 ^ 2 - 1| := lt_of_lt_of_le hδ hzδ
    have hpos2 : 0 < |z.2 ^ 2 - (1 - z.1 ^ 2)| + max (2 * k * |z.1 + k / 2|) δ :=
      lt_of_lt_of_le hδ (by linarith [abs_nonneg (z.2 ^ 2 - (1 - z.1 ^ 2)), le_max_right (2 * k * |z.1 + k / 2|) δ])
    rw [div_le_div_iff₀ (pow_pos hpos1 2) (pow_pos hpos2 2)]
    have := pow_le_pow_left₀ hpos2.le h4 2
    linarith
  refine hstep1.trans ?_
  rw [← Measure.prod_restrict, lintegral_prod]
  · have hinner : ∀ x : ℝ,
        ∫⁻ y in Set.Icc (-R) R,
          ENNReal.ofReal (16 / (|y ^ 2 - (1 - x ^ 2)| + max (2 * k * |x + k / 2|) δ) ^ 2) ≤
        ENNReal.ofReal (128 / (max (2 * k * |x + k / 2|) δ * Real.sqrt (max (2 * k * |x + k / 2|) δ))) := by
      intro x
      set B := max (2 * k * |x + k / 2|) δ
      have hB : 0 < B := lt_of_lt_of_le hδ (le_max_right _ _)
      have hcont : Continuous fun y : ℝ => 16 / (|y ^ 2 - (1 - x ^ 2)| + B) ^ 2 :=
        continuous_const.div ((((continuous_id.pow 2).sub continuous_const).abs.add continuous_const).pow 2)
          fun y => (by positivity)
      rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc (Filter.Eventually.of_forall fun y => by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : (fun y : ℝ => 16 / (|y ^ 2 - (1 - x ^ 2)| + B) ^ 2) =
          fun y => 16 * (1 / (|y ^ 2 - (1 - x ^ 2)| + B) ^ 2) := by funext y; ring
      rw [heq, integral_const_mul]
      have h1 := integral_inv_abs_add_sq_le (c := 1 - x ^ 2) (by linarith : 0 ≤ R) hB
      calc 16 * ∫ y in Set.Icc (-R) R, 1 / (|y ^ 2 - (1 - x ^ 2)| + B) ^ 2
          ≤ 16 * (8 / (B * Real.sqrt B)) := by linarith
        _ = 128 / (B * Real.sqrt B) := by ring
    refine (lintegral_mono hinner).trans ?_
    -- Integrate `128 / (B * √B)` over `x ∈ [-R, R]` by extending to `ℝ` and splitting at `|x + k/2| = δ / (2 k)`!
    let g : ℝ → ℝ := fun x =>
      128 / (max (2 * k * |x + k / 2|) δ * Real.sqrt (max (2 * k * |x + k / 2|) δ))
    have hg_cont : Continuous g := by
      refine continuous_const.div (Continuous.mul ?_ (Real.continuous_sqrt.comp ?_)) fun x => ?_
      · exact (continuous_const.mul ((continuous_id.add continuous_const).abs)).max continuous_const
      · exact (continuous_const.mul ((continuous_id.add continuous_const).abs)).max continuous_const
      · have hB : 0 < max (2 * k * |x + k / 2|) δ := lt_of_lt_of_le hδ (le_max_right _ _)
        positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hg_cont.integrableOn_Icc (Filter.Eventually.of_forall fun x => by
      dsimp only [g]
      have hB : 0 < max (2 * k * |x + k / 2|) δ := lt_of_lt_of_le hδ (le_max_right _ _)
      positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set a := δ / (2 * k)
    have ha : 0 < a := by positivity
    -- Bound by `∫_{ℝ} g` via shift `u = x + k/2`, then symmetry `2 ∫_0^∞`:
    have hg_int_Ioi : IntegrableOn (fun u : ℝ => 128 / (max (2 * k * u) δ * Real.sqrt (max (2 * k * u) δ))) (Set.Ioi 0) volume ∧
        ∫ u in Set.Ioi (0 : ℝ), 128 / (max (2 * k * u) δ * Real.sqrt (max (2 * k * u) δ)) =
        192 / (k * Real.sqrt δ) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi ha.le]
      have h1 : IntegrableOn (fun u : ℝ => 128 / (max (2 * k * u) δ * Real.sqrt (max (2 * k * u) δ))) (Set.Ioc 0 a) volume := by
        refine (integrableOn_const (C := 128 / (δ * Real.sqrt δ)) (hs := measure_Ioc_lt_top.ne)).congr_fun (fun u hu => ?_) measurableSet_Ioc
        have hle : 2 * k * u ≤ δ := by
          have := mul_le_mul_of_nonneg_left hu.2 (by positivity : 0 ≤ 2 * k)
          dsimp only [a] at this; rwa [mul_div_cancel₀ _ (by positivity)] at this
        dsimp only
        rw [max_eq_right hle]
      have h2_eq : Set.EqOn (fun u : ℝ => 128 / (max (2 * k * u) δ * Real.sqrt (max (2 * k * u) δ)))
          (fun u : ℝ => 128 / (2 * k * Real.sqrt (2 * k)) * u ^ (-(3 / 2 : ℝ))) (Set.Ioi a) := by
        intro u hu
        have hu' : a < u := hu
        have hu0 : 0 < u := lt_trans ha hu'
        have hge : δ ≤ 2 * k * u := by
          have := mul_le_mul_of_nonneg_left hu'.le (by positivity : 0 ≤ 2 * k)
          dsimp only [a] at this; rwa [mul_div_cancel₀ _ (by positivity)] at this
        dsimp only
        rw [max_eq_left hge, Real.sqrt_mul (by positivity : 0 ≤ 2 * k),
          show -(3 / 2 : ℝ) = -((1 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg hu0.le,
          Real.rpow_add hu0, Real.rpow_one, ← Real.sqrt_eq_rpow]
        field_simp [hu0.ne', (Real.sqrt_pos.2 hu0).ne', (Real.sqrt_pos.2 (by positivity : 0 < 2 * k)).ne']
      have h2 : IntegrableOn (fun u : ℝ => 128 / (max (2 * k * u) δ * Real.sqrt (max (2 * k * u) δ))) (Set.Ioi a) volume := by
        have hbase : IntegrableOn (fun u : ℝ => 128 / (2 * k * Real.sqrt (2 * k)) * u ^ (-(3 / 2 : ℝ))) (Set.Ioi a) volume :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) ha).const_mul _
        exact hbase.congr_fun h2_eq.symm measurableSet_Ioi
      refine ⟨h1.union h2, ?_⟩
      rw [setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2]
      have hv1 : ∫ u in Set.Ioc (0 : ℝ) a, 128 / (max (2 * k * u) δ * Real.sqrt (max (2 * k * u) δ)) =
          64 / (k * Real.sqrt δ) := by
        rw [setIntegral_congr_fun measurableSet_Ioc fun u hu => by
          have hle : 2 * k * u ≤ δ := by
            have := mul_le_mul_of_nonneg_left hu.2 (by positivity : 0 ≤ 2 * k)
            dsimp only [a] at this; rwa [mul_div_cancel₀ _ (by positivity)] at this
          rw [max_eq_right hle]]
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ha.le, sub_zero]
        dsimp only [a]
        field_simp [hδ.ne', hk.ne', (Real.sqrt_pos.2 hδ).ne']
        ring
      have hv2 : ∫ u in Set.Ioi a, 128 / (max (2 * k * u) δ * Real.sqrt (max (2 * k * u) δ)) =
          128 / (k * Real.sqrt δ) := by
        rw [setIntegral_congr_fun measurableSet_Ioi h2_eq, integral_const_mul,
          integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) ha]
        have ha_pow : a ^ (-(3 / 2 : ℝ) + 1) = 1 / Real.sqrt a := by
          rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, one_div]
        rw [ha_pow]
        have hsqrt_a : Real.sqrt a = Real.sqrt δ / Real.sqrt (2 * k) := Real.sqrt_div hδ.le (2 * k)
        rw [hsqrt_a]
        have hsq2k : Real.sqrt (2 * k) ^ 2 = 2 * k := Real.sq_sqrt (by positivity)
        have hne1 : Real.sqrt (2 * k) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
        have hne2 : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
        field_simp [hk.ne', hne1, hne2]
        ring
      rw [hv1, hv2]; ring
    have hshift : ∫ x in Set.Icc (-R) R, g x ≤
        (∫ u in Set.Ioi (0 : ℝ), 128 / (max (2 * k * u) δ * Real.sqrt (max (2 * k * u) δ))) +
        (∫ u in Set.Ioi (0 : ℝ), 128 / (max (2 * k * u) δ * Real.sqrt (max (2 * k * u) δ))) := by
      let h_even : ℝ → ℝ := fun u => 128 / (max (2 * k * |u|) δ * Real.sqrt (max (2 * k * |u|) δ))
      have h_int_pos : IntegrableOn h_even (Set.Ioi 0) volume :=
        hg_int_Ioi.1.congr_fun (fun u hu => by
          have hu0 : 0 < u := hu; dsimp only [h_even]; rw [abs_of_pos hu0]) measurableSet_Ioi
      have h_int_neg : IntegrableOn h_even (Set.Iio 0) volume := by
        have h1 := h_int_pos.comp_neg
        have hset : -Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext u; simp
        rw [hset] at h1
        exact h1.congr_fun (fun u _ => by dsimp only [h_even]; rw [abs_neg]) measurableSet_Iio
      have hu : Set.Iio (0 : ℝ) ∪ Set.Ioi 0 = Set.univ \ {0} := by
        ext u; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_sdiff, Set.mem_univ,
          Set.mem_singleton_iff, true_and]
        exact ⟨fun h => h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩
      have hae0 : (Set.univ \ {0} : Set ℝ) =ᵐ[volume] Set.univ := by
        rw [MeasureTheory.ae_eq_set]
        refine ⟨by simp, ?_⟩
        have : Set.univ \ (Set.univ \ {(0 : ℝ)}) ⊆ {0} := fun x hx => by by_contra h; exact hx.2 ⟨hx.1, h⟩
        exact measure_mono_null this (measure_singleton 0)
      have h_int_univ : Integrable h_even volume := by
        rw [← integrableOn_univ]
        refine (h_int_neg.union h_int_pos).congr_set_ae ?_
        rw [hu]; exact hae0.symm
      have h_int_g : Integrable g volume := by
        have := h_int_univ.comp_add_right (k / 2)
        simpa [g, h_even] using this
      have hle_univ : ∫ x in Set.Icc (-R) R, g x ≤ ∫ x, g x :=
        setIntegral_le_integral h_int_g (Filter.Eventually.of_forall fun x => by
          dsimp only [g]
          have hB : 0 < max (2 * k * |x + k / 2|) δ := lt_of_lt_of_le hδ (le_max_right _ _)
          positivity)
      refine hle_univ.trans (le_of_eq ?_)
      have htr : ∫ x, g x = ∫ u, h_even u := integral_add_right_eq_self h_even (k / 2)
      rw [htr, ← setIntegral_univ, ← setIntegral_congr_set hae0, ← hu]
      have hunion_int : ∫ u in Set.Iio (0 : ℝ) ∪ Set.Ioi 0, h_even u =
          (∫ u in Set.Iio (0 : ℝ), h_even u) + ∫ u in Set.Ioi (0 : ℝ), h_even u :=
        setIntegral_union (Set.disjoint_left.2 fun u h1 h2 => not_lt.2 (le_of_lt h2) h1) measurableSet_Ioi
          h_int_neg h_int_pos
      rw [hunion_int]
      have heq_pos : ∫ u in Set.Ioi (0 : ℝ), h_even u =
          ∫ u in Set.Ioi (0 : ℝ), 128 / (max (2 * k * u) δ * Real.sqrt (max (2 * k * u) δ)) :=
        setIntegral_congr_fun measurableSet_Ioi fun u hu => by dsimp only [h_even]; rw [abs_of_pos hu]
      have heq_neg : ∫ u in Set.Iio (0 : ℝ), h_even u = ∫ u in Set.Ioi (0 : ℝ), h_even u := by
        rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
          ← MeasureTheory.integral_neg_eq_self (fun u : ℝ => (Set.Iio (0 : ℝ)).indicator h_even u)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        by_cases hu : 0 < u
        · have hneg : -u ∈ Set.Iio (0 : ℝ) := by simp [hu]
          rw [Set.indicator_of_mem hneg, Set.indicator_of_mem (Set.mem_Ioi.2 hu)]
          dsimp only [h_even]; rw [abs_neg]
        · have hneg : -u ∉ Set.Iio (0 : ℝ) := by simp [hu]
          rw [Set.indicator_of_notMem hneg, Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu)]
      rw [heq_neg, heq_pos]
    rw [hg_int_Ioi.2] at hshift
    have hpos : 0 ≤ 1 / (k * Real.sqrt δ) := by positivity
    calc ∫ x in Set.Icc (-R) R, g x
        ≤ 192 / (k * Real.sqrt δ) + 192 / (k * Real.sqrt δ) := hshift
      _ = 384 * (1 / (k * Real.sqrt δ)) := by ring
      _ ≤ 400 * (1 / (k * Real.sqrt δ)) := by linarith
      _ = 400 / (k * Real.sqrt δ) := by ring
  · exact (ENNReal.measurable_ofReal.comp (measurable_const.div
      ((((measurable_snd.pow_const 2).sub (measurable_const.sub (measurable_fst.pow_const 2))).abs).add
        (((measurable_fst.add measurable_const).abs.const_mul (2 * k)).max measurable_const) |>.pow_const 2))).aemeasurable

/-- Midpoint-strongly-convex 1D function has sublevel sets of measure `≤ 4 √s`. -/
private lemma volume_sublevel_of_midpoint_strong_convex {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn F (Set.Icc a b))
    (hmid : ∀ y₁ ∈ Set.Icc a b, ∀ y₂ ∈ Set.Icc a b,
      (1 / 4 : ℝ) * (y₂ - y₁) ^ 2 ≤ F y₁ + F y₂ - 2 * F ((y₁ + y₂) / 2))
    (c s : ℝ) (hs : 0 ≤ s) :
    (volume : Measure ℝ) {y ∈ Set.Icc a b | |F y - c| < s} ≤ ENNReal.ofReal (6 * Real.sqrt s) := by
  let G : ℝ → ℝ := fun y => F y - (1 / 2) * y ^ 2
  have hG_cont : ContinuousOn G (Set.Icc a b) :=
    hcont.sub (continuousOn_const.mul (continuousOn_id.pow 2))
  have hG_mid : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, G ((u + v) / 2) ≤ (G u + G v) / 2 := by
    intro u hu v hv
    have := hmid u hu v hv
    dsimp only [G]; linarith
  have hG_dyad : ∀ (n : ℕ) (k : ℕ), k ≤ 2 ^ n → ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b,
      let t : ℝ := (k : ℝ) / (2 ^ n : ℝ)
      G ((1 - t) * u + t * v) ≤ (1 - t) * G u + t * G v := by
    intro n
    induction n with
    | zero =>
      intro k hk u _ v _
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl <;> simp
    | succ n ih =>
      intro k hk u hu v hv
      by_cases h2 : 2 * (k / 2) = k
      · have hk2 : k / 2 ≤ 2 ^ n := by omega
        have heq : (k : ℝ) / (2 ^ (n + 1) : ℝ) = ((k / 2 : ℕ) : ℝ) / (2 ^ n : ℝ) := by
          have hkcast : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast h2.symm
          rw [hkcast, pow_succ]; ring
        simpa only [heq] using ih (k / 2) hk2 u hu v hv
      · have hk1 : k / 2 ≤ 2 ^ n := by omega
        have hk2 : k / 2 + 1 ≤ 2 ^ n := by omega
        have hkcast : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) + 1 := by
          have : k = 2 * (k / 2) + 1 := by omega
          exact_mod_cast this
        set t₁ : ℝ := ((k / 2 : ℕ) : ℝ) / (2 ^ n : ℝ)
        set t₂ : ℝ := ((k / 2 + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)
        set t : ℝ := (k : ℝ) / (2 ^ (n + 1) : ℝ)
        have ht_eq : t = (t₁ + t₂) / 2 := by
          dsimp only [t, t₁, t₂]; push_cast; rw [hkcast, pow_succ]; ring
        have ht₁0 : 0 ≤ t₁ := by positivity
        have ht₁1 : t₁ ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hk1)
        have ht₂0 : 0 ≤ t₂ := by positivity
        have ht₂1 : t₂ ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hk2)
        have hmem1 : (1 - t₁) * u + t₁ * v ∈ Set.Icc a b :=
          ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2, hv.2]⟩
        have hmem2 : (1 - t₂) * u + t₂ * v ∈ Set.Icc a b :=
          ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2, hv.2]⟩
        have harg : (1 - t) * u + t * v = ((1 - t₁) * u + t₁ * v + ((1 - t₂) * u + t₂ * v)) / 2 := by
          rw [ht_eq]; ring
        dsimp only
        rw [harg]
        have hm := hG_mid _ hmem1 _ hmem2
        have h1 := ih (k / 2) hk1 u hu v hv
        have h2' := ih (k / 2 + 1) hk2 u hu v hv
        dsimp only at h1 h2'
        rw [ht_eq]; linarith
  have hG_conv : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      G ((1 - t) * u + t * v) ≤ (1 - t) * G u + t * G v := by
    intro u hu v hv t ht0 ht1
    let seq : ℕ → ℝ := fun n => (⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 ^ n : ℝ)
    have hseq_le : ∀ n, seq n ≤ t := fun n => by
      dsimp only [seq]
      rw [div_le_iff₀ (by positivity)]
      exact Nat.floor_le (by positivity)
    have hseq_ge : ∀ n, t - 1 / (2 ^ n : ℝ) ≤ seq n := fun n => by
      dsimp only [seq]
      have h1 : t * (2 : ℝ) ^ n - 1 ≤ (⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (t * (2 : ℝ) ^ n)]
      have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 ^ n)
      calc t - 1 / (2 ^ n : ℝ) = (t * (2 : ℝ) ^ n - 1) / (2 ^ n : ℝ) := by field_simp
        _ ≤ _ := h2
    have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds t) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun n : ℕ => t - 1 / (2 ^ n : ℝ)) (h := fun _ => t) ?_ tendsto_const_nhds hseq_ge hseq_le
      have h0 : Filter.Tendsto (fun n : ℕ => 1 / (2 ^ n : ℝ)) Filter.atTop (nhds 0) := by
        simpa only [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)
      simpa using tendsto_const_nhds.sub h0
    have hmem_seq : ∀ n, (1 - seq n) * u + seq n * v ∈ Set.Icc a b := fun n => by
      have h0 : 0 ≤ seq n := by dsimp only [seq]; positivity
      have h1 : seq n ≤ 1 := (hseq_le n).trans ht1
      exact ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2, hv.2]⟩
    have hmem_t : (1 - t) * u + t * v ∈ Set.Icc a b :=
      ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2, hv.2]⟩
    have hle_n : ∀ n, G ((1 - seq n) * u + seq n * v) ≤ (1 - seq n) * G u + seq n * G v := by
      intro n
      have hk : ⌊t * (2 : ℝ) ^ n⌋₊ ≤ 2 ^ n :=
        Nat.floor_le_of_le (by push_cast; nlinarith [show (0 : ℝ) ≤ 2 ^ n by positivity])
      exact hG_dyad n ⌊t * (2 : ℝ) ^ n⌋₊ hk u hu v hv
    have hlhs : Filter.Tendsto (fun n => G ((1 - seq n) * u + seq n * v)) Filter.atTop
        (nhds (G ((1 - t) * u + t * v))) := by
      refine (hG_cont.continuousWithinAt hmem_t).tendsto.comp ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall hmem_seq⟩
      exact ((tendsto_const_nhds.sub hseq_tend).mul tendsto_const_nhds).add (hseq_tend.mul tendsto_const_nhds)
    have hrhs : Filter.Tendsto (fun n => (1 - seq n) * G u + seq n * G v) Filter.atTop
        (nhds ((1 - t) * G u + t * G v)) :=
      ((tendsto_const_nhds.sub hseq_tend).mul tendsto_const_nhds).add (hseq_tend.mul tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hle_n)
  -- Minimizer `ym` of `F` on `[a, b]`
  obtain ⟨ym, hym_mem, hym_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.mpr hab⟩ hcont
  have hF_from_ym : ∀ w ∈ Set.Icc a b, (1 / 4 : ℝ) * (w - ym) ^ 2 ≤ F w - F ym := by
    intro w hw
    have hm := hmid ym hym_mem w hw
    have hmem : (ym + w) / 2 ∈ Set.Icc a b := ⟨by linarith [hym_mem.1, hw.1], by linarith [hym_mem.2, hw.2]⟩
    have hmin : F ym ≤ F ((ym + w) / 2) := hym_min hmem
    linarith
  have hF_right : ∀ u ∈ Set.Icc ym b, ∀ v ∈ Set.Icc ym b, u ≤ v → (1 / 4 : ℝ) * (v - u) ^ 2 ≤ F v - F u := by
    intro u hu v hv huv
    rcases eq_or_lt_of_le hu.1 with huym | hum
    · rw [← huym]; exact hF_from_ym v ⟨hym_mem.1.trans hv.1, hv.2⟩
    · have hvm : 0 < v - ym := by linarith
      set t : ℝ := (u - ym) / (v - ym)
      have ht0 : 0 < t := div_pos (by linarith) hvm
      have ht1 : t ≤ 1 := (div_le_one hvm).2 (by linarith)
      have harg : (1 - t) * ym + t * v = u := by dsimp only [t]; field_simp [hvm.ne']; ring
      have hc := hG_conv ym hym_mem v ⟨hym_mem.1.trans hv.1, hv.2⟩ t ht0.le ht1
      rw [harg] at hc
      have hsq : (1 - t) * ym ^ 2 + t * v ^ 2 - u ^ 2 = (u - ym) * (v - u) := by
        dsimp only [t]; field_simp [hvm.ne']; ring
      have h1 : t * (F v - F u) ≥ (1 - t) * (F u - F ym) + (1 / 2) * (u - ym) * (v - u) := by
        dsimp only [G] at hc; linarith
      have h2 := hF_from_ym u ⟨hym_mem.1.trans hu.1, hu.2⟩
      have h3 : t * (F v - F u) ≥ (1 - t) * ((1 / 4) * (u - ym) ^ 2) + (1 / 4) * (u - ym) * (v - u) := by
        have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 ht1)
        have : 0 ≤ (u - ym) * (v - u) := mul_nonneg (by linarith) (by linarith)
        linarith
      have h4 : (1 - t) * ((1 / 4) * (u - ym) ^ 2) + (1 / 4) * (u - ym) * (v - u) =
          t * ((1 / 4) * (v - u) * ((u - ym) + (v - ym))) := by
        dsimp only [t]; field_simp [hvm.ne']; ring
      rw [h4] at h3
      have h5 : (1 / 4) * (v - u) * ((u - ym) + (v - ym)) ≤ F v - F u :=
        le_of_mul_le_mul_left h3 ht0
      nlinarith
  have hF_left : ∀ u ∈ Set.Icc a ym, ∀ v ∈ Set.Icc a ym, u ≤ v → (1 / 4 : ℝ) * (v - u) ^ 2 ≤ F u - F v := by
    intro u hu v hv huv
    rcases eq_or_lt_of_le hv.2 with hvym | hvm
    · rw [hvym]
      have := hF_from_ym u ⟨hu.1, hu.2.trans hym_mem.2⟩
      linarith [show (u - ym) ^ 2 = (ym - u) ^ 2 by ring]
    · have hum : 0 < ym - u := by linarith
      set t : ℝ := (ym - v) / (ym - u)
      have ht0 : 0 < t := div_pos (by linarith) hum
      have ht1 : t ≤ 1 := (div_le_one hum).2 (by linarith)
      have harg : (1 - t) * ym + t * u = v := by dsimp only [t]; field_simp [hum.ne']; ring
      have hc := hG_conv ym hym_mem u ⟨hu.1, hu.2.trans hym_mem.2⟩ t ht0.le ht1
      rw [harg] at hc
      have hsq : (1 - t) * ym ^ 2 + t * u ^ 2 - v ^ 2 = (ym - v) * (v - u) := by
        dsimp only [t]; field_simp [hum.ne']; ring
      have h1 : t * (F u - F v) ≥ (1 - t) * (F v - F ym) + (1 / 2) * (ym - v) * (v - u) := by
        dsimp only [G] at hc; linarith
      have h2 := hF_from_ym v ⟨hv.1, hv.2.trans hym_mem.2⟩
      have h3 : t * (F u - F v) ≥ (1 - t) * ((1 / 4) * (v - ym) ^ 2) + (1 / 4) * (ym - v) * (v - u) := by
        have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 ht1)
        have : 0 ≤ (ym - v) * (v - u) := mul_nonneg (by linarith) (by linarith)
        linarith
      have h4 : (1 - t) * ((1 / 4) * (v - ym) ^ 2) + (1 / 4) * (ym - v) * (v - u) =
          t * ((1 / 4) * (v - u) * ((ym - v) + (ym - u))) := by
        dsimp only [t]; field_simp [hum.ne']; ring
      rw [h4] at h3
      have h5 : (1 / 4) * (v - u) * ((ym - v) + (ym - u)) ≤ F u - F v :=
        le_of_mul_le_mul_left h3 ht0
      nlinarith
  have hdiam_vol : ∀ (S : Set ℝ), (∀ u ∈ S, ∀ v ∈ S, |v - u| ≤ 3 * Real.sqrt s) →
      (volume : Measure ℝ) S ≤ ENNReal.ofReal (3 * Real.sqrt s) := by
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
    · simp
    · have hbddA : BddAbove S := ⟨u₀ + 3 * Real.sqrt s, fun v hv => by linarith [(abs_le.1 (hS u₀ hu₀ v hv)).2]⟩
      have hbddB : BddBelow S := ⟨u₀ - 3 * Real.sqrt s, fun v hv => by linarith [(abs_le.1 (hS u₀ hu₀ v hv)).1]⟩
      have hsub : S ⊆ Set.Icc (sInf S) (sSup S) := fun v hv => ⟨csInf_le hbddB hv, le_csSup hbddA hv⟩
      have hlen : sSup S - sInf S ≤ 3 * Real.sqrt s := by
        have h1 : ∀ u ∈ S, sSup S - u ≤ 3 * Real.sqrt s := fun u hu => by
          have : sSup S ≤ u + 3 * Real.sqrt s := csSup_le ⟨u₀, hu₀⟩ fun v hv => by linarith [(abs_le.1 (hS u hu v hv)).2]
          linarith
        have : sSup S - 3 * Real.sqrt s ≤ sInf S := le_csInf ⟨u₀, hu₀⟩ fun u hu => by linarith [h1 u hu]
        linarith
      exact (measure_mono hsub).trans (by rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal hlen)
  set S₁ : Set ℝ := {y ∈ Set.Icc a ym | |F y - c| < s}
  set S₂ : Set ℝ := {y ∈ Set.Icc ym b | |F y - c| < s}
  have hsub : {y ∈ Set.Icc a b | |F y - c| < s} ⊆ S₁ ∪ S₂ := by
    intro y hy
    rcases le_total y ym with h | h
    · exact Or.inl ⟨⟨hy.1.1, h⟩, hy.2⟩
    · exact Or.inr ⟨⟨h, hy.1.2⟩, hy.2⟩
  have h1 : (volume : Measure ℝ) S₁ ≤ ENNReal.ofReal (3 * Real.sqrt s) := by
    refine hdiam_vol S₁ fun u hu v hv => ?_
    have hdiff : |F u - F v| ≤ 2 * s := by
      have : F u - F v = (F u - c) - (F v - c) := by ring
      rw [this]; linarith [abs_sub (F u - c) (F v - c), hu.2, hv.2]
    have hsq : (1 / 4 : ℝ) * (v - u) ^ 2 ≤ 2 * s := by
      rcases le_total u v with h | h
      · exact (hF_left u hu.1 v hv.1 h).trans ((le_abs_self _).trans hdiff)
      · rw [show (v - u) ^ 2 = (u - v) ^ 2 by ring]
        exact (hF_left v hv.1 u hu.1 h).trans (by rw [abs_sub_comm] at hdiff; exact (le_abs_self _).trans hdiff)
    have hsq2 : |v - u| ^ 2 ≤ (3 * Real.sqrt s) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hs]; linarith
    exact le_of_sq_le_sq hsq2 (by positivity)
  have h2 : (volume : Measure ℝ) S₂ ≤ ENNReal.ofReal (3 * Real.sqrt s) := by
    refine hdiam_vol S₂ fun u hu v hv => ?_
    have hdiff : |F v - F u| ≤ 2 * s := by
      have : F v - F u = (F v - c) - (F u - c) := by ring
      rw [this]; linarith [abs_sub (F v - c) (F u - c), hu.2, hv.2]
    have hsq : (1 / 4 : ℝ) * (v - u) ^ 2 ≤ 2 * s := by
      rcases le_total u v with h | h
      · exact (hF_right u hu.1 v hv.1 h).trans ((le_abs_self _).trans hdiff)
      · rw [show (v - u) ^ 2 = (u - v) ^ 2 by ring]
        exact (hF_right v hv.1 u hu.1 h).trans (by rw [abs_sub_comm] at hdiff; exact (le_abs_self _).trans hdiff)
    have hsq2 : |v - u| ^ 2 ≤ (3 * Real.sqrt s) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hs]; linarith
    exact le_of_sq_le_sq hsq2 (by positivity)
  calc (volume : Measure ℝ) {y ∈ Set.Icc a b | |F y - c| < s}
      ≤ volume (S₁ ∪ S₂) := measure_mono hsub
    _ ≤ volume S₁ + volume S₂ := measure_union_le S₁ S₂
    _ ≤ ENNReal.ofReal (3 * Real.sqrt s) + ENNReal.ofReal (3 * Real.sqrt s) := add_le_add h1 h2
    _ = ENNReal.ofReal (6 * Real.sqrt s) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private def w2 (n₀ s₀ : ℕ) (μ : ℝ) (p : Mom 2) : ℝ :=
  W1 n₀ s₀ μ (p 0) + W1 n₀ s₀ μ (p 1)

private lemma W1'_sub_two_diff_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R u δu : ℝ}
    (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hR : 1 ≤ R) (hηR : η * (10 * R) ≤ 1 / 100)
    (hu : |u| ≤ 7 * R) (hu' : |u + δu| ≤ 7 * R) :
    |W1' n₀ s₀ μ (u + δu) - W1' n₀ s₀ μ u - 2 * δu| ≤ 0.01 * |δu| := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  let φ : ℝ → ℝ := fun z => W1' n₀ s₀ μ z - 2 * z
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ)
    (f' := fun z => W1'' n₀ s₀ μ z - 2) (s := Set.Icc (-(7 * R)) (7 * R)) (C := 0.01)
    (fun z _ => ((hasDerivAt_W1' (n₀ := n₀) hs hμ z).sub
      (by simpa using (hasDerivAt_id z).const_mul (2 : ℝ))).hasDerivWithinAt)
    (fun z hz => by
      have hz10 : |z| ≤ 10 * R := (abs_le.2 hz).trans (by linarith)
      have h := W1''_bounds hn hs hμ hη z
      have h1 : η ^ 2 * z ^ 2 ≤ 1 / 10000 := by
        have : η * |z| ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hz10 hη0).trans hηR
        have := pow_le_pow_left₀ (mul_nonneg hη0 (abs_nonneg z)) this 2
        rw [mul_pow, sq_abs] at this; linarith
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h.1, h.2])
    (convex_Icc _ _) (abs_le.1 hu) (abs_le.1 hu')
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
  have h1 : φ (u + δu) - φ u = W1' n₀ s₀ μ (u + δu) - W1' n₀ s₀ μ u - 2 * δu := by dsimp only [φ]; ring
  have h2 : u + δu - u = δu := by ring
  rwa [h1, h2] at hlip

private lemma W1_lip_7R {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R u₁ u₂ : ℝ}
    (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hR : 1 ≤ R)
    (hηR2 : η ^ 2 * R ^ 2 ≤ 1 / 100000) (hu₁ : |u₁| ≤ 7 * R) (hu₂ : |u₂| ≤ 7 * R) :
    |W1 n₀ s₀ μ u₂ - W1 n₀ s₀ μ u₁| ≤ 15 * R * |u₂ - u₁| := by
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := W1 n₀ s₀ μ)
    (f' := W1' n₀ s₀ μ) (s := Set.Icc (-(7 * R)) (7 * R)) (C := 15 * R)
    (fun z _ => (hasDerivAt_W1 (n₀ := n₀) hs hμ z).hasDerivWithinAt)
    (fun z hz => by
      rw [Real.norm_eq_abs]
      have hz7 : |z| ≤ 7 * R := abs_le.2 hz
      have h1 := abs_W1'_sub_two_le hn hs hμ hη z
      have hz3 : |z| ^ 3 ≤ (7 * R) ^ 3 := pow_le_pow_left₀ (abs_nonneg z) hz7 3
      have h2 : (1 / 3) * η ^ 2 * |z| ^ 3 ≤ R := by
        have : (1 / 3) * η ^ 2 * (7 * R) ^ 3 ≤ R := by nlinarith
        have : 0 ≤ (1 / 3) * η ^ 2 := by positivity
        nlinarith
      have h3 : |W1' n₀ s₀ μ z| ≤ 2 * |z| + (1 / 3) * η ^ 2 * |z| ^ 3 := by
        have := abs_sub_abs_le_abs_sub (W1' n₀ s₀ μ z) (2 * z)
        have h2z : |2 * z| = 2 * |z| := by rw [abs_mul, abs_of_pos two_pos]
        linarith
      linarith)
    (convex_Icc _ _) (abs_le.1 hu₁) (abs_le.1 hu₂)
  simpa [Real.norm_eq_abs] using hlip

private lemma W1_strong_mid_7R {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R u₁ u₂ : ℝ}
    (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hR : 1 ≤ R)
    (hηR : η * (10 * R) ≤ 1 / 100) (hu₁ : |u₁| ≤ 7 * R) (hu₂ : |u₂| ≤ 7 * R) :
    0.45 * (u₂ - u₁) ^ 2 ≤ W1 n₀ s₀ μ u₁ + W1 n₀ s₀ μ u₂ - 2 * W1 n₀ s₀ μ ((u₁ + u₂) / 2) := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have hderiv : deriv (fun z => W1 n₀ s₀ μ z - 0.9 * z ^ 2) = fun z => W1' n₀ s₀ μ z - 1.8 * z := by
    funext z
    have hd := (hasDerivAt_W1 (n₀ := n₀) hs hμ z).fun_sub ((hasDerivAt_pow 2 z).const_mul (0.9 : ℝ))
    have heq : W1' n₀ s₀ μ z - 0.9 * (↑(2 : ℕ) * z ^ (2 - 1)) = W1' n₀ s₀ μ z - 1.8 * z := by norm_num; ring
    exact hd.deriv.trans heq
  have hW1_conv : ConvexOn ℝ (Set.Icc (-(7 * R)) (7 * R)) (fun u => W1 n₀ s₀ μ u - 0.9 * u ^ 2) := by
    refine convexOn_of_deriv2_nonneg (convex_Icc _ _) ?_ ?_ ?_ ?_
    · exact ((continuous_W1 n₀ s₀ μ).sub (continuous_const.mul (continuous_id.pow 2))).continuousOn
    · intro u _
      exact ((hasDerivAt_W1 (n₀ := n₀) hs hμ u).fun_sub
        ((hasDerivAt_pow 2 u).const_mul (0.9 : ℝ))).differentiableAt.differentiableWithinAt
    · intro u _
      rw [hderiv]
      exact ((hasDerivAt_W1' (n₀ := n₀) hs hμ u).fun_sub
        ((hasDerivAt_id u).const_mul (1.8 : ℝ))).differentiableAt.differentiableWithinAt
    · intro u hu
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      rw [hderiv]
      have hd2 := (hasDerivAt_W1' (n₀ := n₀) hs hμ u).fun_sub ((hasDerivAt_id' u).const_mul (1.8 : ℝ))
      rw [hd2.deriv, mul_one]
      have hu10 : |u| ≤ 10 * R := (abs_le.2 (interior_subset (s := Set.Icc (-(7 * R)) (7 * R)) hu)).trans (by linarith)
      have h := W1''_bounds hn hs hμ hη u
      have h1 : η ^ 2 * u ^ 2 ≤ 1 / 10000 := by
        have : η * |u| ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hu10 hη0).trans hηR
        have := pow_le_pow_left₀ (mul_nonneg hη0 (abs_nonneg u)) this 2
        rw [mul_pow, sq_abs] at this; linarith
      linarith [h.1]
  have hc := hW1_conv.2 (abs_le.1 hu₁) (abs_le.1 hu₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  have : (1 / 2 : ℝ) * u₁ + (1 / 2 : ℝ) * u₂ = (u₁ + u₂) / 2 := by ring
  rw [this] at hc
  linarith

private lemma W1_diff_mid_7R {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R k δu u₁ u₂ : ℝ}
    (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hR : 1 ≤ R)
    (hk : 0 < k) (hkR : k ≤ R / 2) (hδu : |δu| ≤ k) (hu₁ : |u₁| ≤ 7 * R) (hu₂ : |u₂| ≤ 7 * R) :
    |(W1 n₀ s₀ μ (u₁ + δu) - W1 n₀ s₀ μ u₁) + (W1 n₀ s₀ μ (u₂ + δu) - W1 n₀ s₀ μ u₂) -
      2 * (W1 n₀ s₀ μ ((u₁ + u₂) / 2 + δu) - W1 n₀ s₀ μ ((u₁ + u₂) / 2))| ≤
      10 * η ^ 2 * R * k * (u₂ - u₁) ^ 2 := by
  let H : ℝ → ℝ := fun u => W1 n₀ s₀ μ (u + δu) - W1 n₀ s₀ μ u
  have hH' : ∀ u, HasDerivAt H (W1' n₀ s₀ μ (u + δu) - W1' n₀ s₀ μ u) u := fun u => by
    have h1 := (hasDerivAt_W1 (n₀ := n₀) hs hμ (u + δu)).comp u ((hasDerivAt_id u).add_const δu)
    rw [mul_one] at h1
    exact h1.sub (hasDerivAt_W1 (n₀ := n₀) hs hμ u)
  have hH'' : ∀ u, |u| ≤ 7 * R → |W1'' n₀ s₀ μ (u + δu) - W1'' n₀ s₀ μ u| ≤ 20 * η ^ 2 * R * k := by
    intro u hu
    have hu' : |u + δu| ≤ 8 * R := (abs_add_le _ _).trans (by linarith)
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := W1'' n₀ s₀ μ)
      (f' := W1''' n₀ s₀ μ) (s := Set.Icc (-(8 * R)) (8 * R)) (C := 16 * η ^ 2 * R)
      (fun z _ => (hasDerivAt_W1'' (n₀ := n₀) hs hμ z).hasDerivWithinAt)
      (fun z hz => by
        rw [Real.norm_eq_abs]
        exact (abs_W1'''_le hn hs hμ hη z).trans (by nlinarith [abs_le.2 hz, sq_nonneg η]))
      (convex_Icc _ _) (abs_le.1 (show |u| ≤ 8 * R by linarith)) (abs_le.1 hu')
    rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hlip
    have hmul : 16 * η ^ 2 * R * |δu| ≤ 16 * η ^ 2 * R * k :=
      mul_le_mul_of_nonneg_left hδu (by positivity)
    have hnn : 0 ≤ 4 * η ^ 2 * R * k := by positivity
    linarith
  have hH'_lip : ∀ v₁ v₂, |v₁| ≤ 7 * R → |v₂| ≤ 7 * R →
      |(W1' n₀ s₀ μ (v₂ + δu) - W1' n₀ s₀ μ v₂) - (W1' n₀ s₀ μ (v₁ + δu) - W1' n₀ s₀ μ v₁)| ≤
      20 * η ^ 2 * R * k * |v₂ - v₁| := by
    intro v₁ v₂ hv₁ hv₂
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => W1' n₀ s₀ μ (u + δu) - W1' n₀ s₀ μ u)
      (f' := fun u => W1'' n₀ s₀ μ (u + δu) - W1'' n₀ s₀ μ u)
      (s := Set.Icc (-(7 * R)) (7 * R)) (C := 20 * η ^ 2 * R * k)
      (fun z _ => by
        have h1 := (hasDerivAt_W1' (n₀ := n₀) hs hμ (z + δu)).comp z ((hasDerivAt_id z).add_const δu)
        rw [mul_one] at h1
        exact (h1.sub (hasDerivAt_W1' (n₀ := n₀) hs hμ z)).hasDerivWithinAt)
      (fun z hz => by rw [Real.norm_eq_abs]; exact hH'' z (abs_le.2 hz))
      (convex_Icc _ _) (abs_le.1 hv₁) (abs_le.1 hv₂)
    simpa [Real.norm_eq_abs] using hlip
  rcases eq_or_ne u₁ u₂ with rfl | hne
  · simp; ring_nf
  · suffices h_ord : ∀ a b : ℝ, a < b → |a| ≤ 7 * R → |b| ≤ 7 * R →
        |H a + H b - 2 * H ((a + b) / 2)| ≤ 10 * η ^ 2 * R * k * (b - a) ^ 2 by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h_ord u₁ u₂ hlt hu₁ hu₂
      · rw [add_comm (H u₁), add_comm u₁ u₂, show (u₂ - u₁) ^ 2 = (u₁ - u₂) ^ 2 by ring]
        exact h_ord u₂ u₁ hgt hu₂ hu₁
    intro a b hab ha hb
    set m := (a + b) / 2
    have ham : a < m := by dsimp only [m]; linarith
    have hmb : m < b := by dsimp only [m]; linarith
    obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := exists_hasDerivAt_eq_slope H _ ham
      (fun z _ => (hH' z).continuousAt.continuousWithinAt) (fun z _ => hH' z)
    obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ := exists_hasDerivAt_eq_slope H _ hmb
      (fun z _ => (hH' z).continuousAt.continuousWithinAt) (fun z _ => hH' z)
    have hξ₁_le : |ξ₁| ≤ 7 * R := abs_le.2 ⟨by linarith [(abs_le.1 ha).1, hξ₁_mem.1],
      by linarith [(abs_le.1 hb).2, hξ₁_mem.2]⟩
    have hξ₂_le : |ξ₂| ≤ 7 * R := abs_le.2 ⟨by linarith [(abs_le.1 ha).1, hξ₂_mem.1],
      by linarith [(abs_le.1 hb).2, hξ₂_mem.2]⟩
    have h1 : H m - H a = (W1' n₀ s₀ μ (ξ₁ + δu) - W1' n₀ s₀ μ ξ₁) * ((b - a) / 2) := by
      have : m - a = (b - a) / 2 := by dsimp only [m]; ring
      rw [← this, ← mul_div_cancel₀ (H m - H a) (sub_ne_zero.2 ham.ne'), ← hξ₁]; ring
    have h2 : H b - H m = (W1' n₀ s₀ μ (ξ₂ + δu) - W1' n₀ s₀ μ ξ₂) * ((b - a) / 2) := by
      have : b - m = (b - a) / 2 := by dsimp only [m]; ring
      rw [← this, ← mul_div_cancel₀ (H b - H m) (sub_ne_zero.2 hmb.ne'), ← hξ₂]; ring
    have heq : H a + H b - 2 * H m =
        ((W1' n₀ s₀ μ (ξ₂ + δu) - W1' n₀ s₀ μ ξ₂) - (W1' n₀ s₀ μ (ξ₁ + δu) - W1' n₀ s₀ μ ξ₁)) * ((b - a) / 2) := by
      linarith
    rw [heq, abs_mul, abs_of_pos (by linarith : 0 < (b - a) / 2)]
    have hξdiff : |ξ₂ - ξ₁| ≤ b - a := abs_le.2 ⟨by linarith [hξ₁_mem.2, hξ₂_mem.1],
      by linarith [hξ₁_mem.1, hξ₂_mem.2]⟩
    have hl := hH'_lip ξ₁ ξ₂ hξ₁_le hξ₂_le
    have hmul : 20 * η ^ 2 * R * k * |ξ₂ - ξ₁| ≤ 20 * η ^ 2 * R * k * (b - a) :=
      mul_le_mul_of_nonneg_left hξdiff (by positivity)
    have : |(W1' n₀ s₀ μ (ξ₂ + δu) - W1' n₀ s₀ μ ξ₂) - (W1' n₀ s₀ μ (ξ₁ + δu) - W1' n₀ s₀ μ ξ₁)| * ((b - a) / 2) ≤
        (20 * η ^ 2 * R * k * (b - a)) * ((b - a) / 2) :=
      mul_le_mul_of_nonneg_right (hl.trans hmul) (by linarith)
    linarith

set_option maxHeartbeats 1600000 in
/-- Shell volume bound for `{‖p‖ ≤ 2 R ∧ |w2 p - 1| + |w2 (p + K) - 1| < t}` via `x₀(y)` + Fubini. -/
private lemma shell_vol_w2_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R : ℝ}
    (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hR : 1 ≤ R)
    (hηR : η * (10 * R) ≤ 1 / 100) (hηR2 : η ^ 2 * R ^ 2 ≤ 1 / 100000)
    {K : Mom 2} (hK : K ≠ 0) (hKR : ‖K‖ ≤ R / 2) {t : ℝ} (ht : 0 < t) :
    (volume : Measure (Mom 2)) {p : Mom 2 | ‖p‖ ≤ 2 * R ∧ |w2 n₀ s₀ μ p - 1| + |w2 n₀ s₀ μ (p + K) - 1| < t} ≤
      ENNReal.ofReal (12 * (t / ‖K‖) * Real.sqrt (t + 20 * R * (t / ‖K‖))) := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  set k := ‖K‖
  have hk : 0 < k := norm_pos_iff.mpr hK
  set c := K 0 / k
  set s := K 1 / k
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hnorm : K 0 ^ 2 + K 1 ^ 2 = k ^ 2 := by
      have := EuclideanSpace.real_norm_sq_eq K; rw [Fin.sum_univ_two] at this; exact this.symm
    dsimp only [c, s]; field_simp [hk.ne']; exact hnorm
  have hc1 : |c| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg s]
  have hs1 : |s| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg c]
  have hK0 : K 0 = c * k := by dsimp only [c]; field_simp [hk.ne']
  have hK1 : K 1 = s * k := by dsimp only [s]; field_simp [hk.ne']
  have hK0le : |K 0| ≤ k := by rw [hK0, abs_mul, abs_of_pos hk]; nlinarith
  have hK1le : |K 1| ≤ k := by rw [hK1, abs_mul, abs_of_pos hk]; nlinarith
  let p0 : ℝ → ℝ → ℝ := fun x y => c * x - s * y
  let p1 : ℝ → ℝ → ℝ := fun x y => s * x + c * y
  let g : ℝ → ℝ → ℝ := fun x y =>
    (W1 n₀ s₀ μ (p0 x y + K 0) - W1 n₀ s₀ μ (p0 x y)) +
    (W1 n₀ s₀ μ (p1 x y + K 1) - W1 n₀ s₀ μ (p1 x y))
  have hbox6 : ∀ x y : ℝ, |x| ≤ 4 * R → |y| ≤ 2 * R →
      |p0 x y| ≤ 6 * R ∧ |p1 x y| ≤ 6 * R ∧ |p0 x y + K 0| ≤ 7 * R ∧ |p1 x y + K 1| ≤ 7 * R := by
    intro x y hx hy
    have h0 : |p0 x y| ≤ 6 * R := by
      dsimp only [p0]
      calc |c * x - s * y| ≤ |c * x| + |s * y| := abs_sub _ _
        _ = |c| * |x| + |s| * |y| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * (4 * R) + 1 * (2 * R) := add_le_add (mul_le_mul hc1 hx (abs_nonneg _) zero_le_one)
            (mul_le_mul hs1 hy (abs_nonneg _) zero_le_one)
        _ = 6 * R := by ring
    have h1 : |p1 x y| ≤ 6 * R := by
      dsimp only [p1]
      calc |s * x + c * y| ≤ |s * x| + |c * y| := abs_add_le _ _
        _ = |s| * |x| + |c| * |y| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * (4 * R) + 1 * (2 * R) := add_le_add (mul_le_mul hs1 hx (abs_nonneg _) zero_le_one)
            (mul_le_mul hc1 hy (abs_nonneg _) zero_le_one)
        _ = 6 * R := by ring
    exact ⟨h0, h1, (abs_add_le _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith)⟩
  have hgx_deriv : ∀ x y : ℝ, |x| ≤ 4 * R → |y| ≤ 2 * R →
      ∃ d : ℝ, HasDerivAt (fun x' => g x' y) d x ∧ 1.9 * k ≤ d ∧ d ≤ 2.1 * k := by
    intro x y hx hy
    have hp0 : HasDerivAt (fun x' : ℝ => c * x' - s * y) c x := by
      have := ((hasDerivAt_id x).const_mul c).sub_const (s * y)
      simpa using this
    have hp1 : HasDerivAt (fun x' : ℝ => s * x' + c * y) s x := by
      have := ((hasDerivAt_id x).const_mul s).add_const (c * y)
      simpa using this
    have ha := ((hasDerivAt_W1 (n₀ := n₀) hs hμ (p0 x y + K 0)).comp x (hp0.add_const (K 0))).sub
      ((hasDerivAt_W1 (n₀ := n₀) hs hμ (p0 x y)).comp x hp0)
    have hb := ((hasDerivAt_W1 (n₀ := n₀) hs hμ (p1 x y + K 1)).comp x (hp1.add_const (K 1))).sub
      ((hasDerivAt_W1 (n₀ := n₀) hs hμ (p1 x y)).comp x hp1)
    have hder : HasDerivAt (fun x' => g x' y)
        (c * (W1' n₀ s₀ μ (p0 x y + K 0) - W1' n₀ s₀ μ (p0 x y)) +
         s * (W1' n₀ s₀ μ (p1 x y + K 1) - W1' n₀ s₀ μ (p1 x y))) x := by
      have hd := ha.add hb
      have heq : W1' n₀ s₀ μ (p0 x y + K 0) * c - W1' n₀ s₀ μ (p0 x y) * c +
          (W1' n₀ s₀ μ (p1 x y + K 1) * s - W1' n₀ s₀ μ (p1 x y) * s) =
          c * (W1' n₀ s₀ μ (p0 x y + K 0) - W1' n₀ s₀ μ (p0 x y)) +
          s * (W1' n₀ s₀ μ (p1 x y + K 1) - W1' n₀ s₀ μ (p1 x y)) := by ring
      rw [heq] at hd; exact hd
    obtain ⟨h0, h1, h0k, h1k⟩ := hbox6 x y hx hy
    have hmain : c * (2 * K 0) + s * (2 * K 1) = 2 * k := by
      rw [hK0, hK1]; linear_combination 2 * k * hcs
    have ha0 : |c * (W1' n₀ s₀ μ (p0 x y + K 0) - W1' n₀ s₀ μ (p0 x y) - 2 * K 0)| ≤ 0.01 * k := by
      rw [abs_mul]
      calc |c| * |W1' n₀ s₀ μ (p0 x y + K 0) - W1' n₀ s₀ μ (p0 x y) - 2 * K 0|
          ≤ 1 * (0.01 * |K 0|) := mul_le_mul hc1
              (W1'_sub_two_diff_le hn hs hμ hη hR hηR (by linarith) h0k) (abs_nonneg _) zero_le_one
        _ ≤ 0.01 * k := by linarith
    have ha1 : |s * (W1' n₀ s₀ μ (p1 x y + K 1) - W1' n₀ s₀ μ (p1 x y) - 2 * K 1)| ≤ 0.01 * k := by
      rw [abs_mul]
      calc |s| * |W1' n₀ s₀ μ (p1 x y + K 1) - W1' n₀ s₀ μ (p1 x y) - 2 * K 1|
          ≤ 1 * (0.01 * |K 1|) := mul_le_mul hs1
              (W1'_sub_two_diff_le hn hs hμ hη hR hηR (by linarith) h1k) (abs_nonneg _) zero_le_one
        _ ≤ 0.01 * k := by linarith
    refine ⟨_, hder, by linarith [(abs_le.1 ha0).1, (abs_le.1 ha1).1],
      by linarith [(abs_le.1 ha0).2, (abs_le.1 ha1).2]⟩
  have hgy_lip : ∀ x y₁ y₂ : ℝ, |x| ≤ 4 * R → |y₁| ≤ 2 * R → |y₂| ≤ 2 * R →
      |g x y₂ - g x y₁| ≤ 0.02 * k * |y₂ - y₁| := by
    intro x y₁ y₂ hx hy₁ hy₂
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y => g x y)
      (f' := fun y => (-s) * (W1' n₀ s₀ μ (p0 x y + K 0) - W1' n₀ s₀ μ (p0 x y)) +
        c * (W1' n₀ s₀ μ (p1 x y + K 1) - W1' n₀ s₀ μ (p1 x y)))
      (s := Set.Icc (-(2 * R)) (2 * R)) (C := 0.02 * k)
      (fun y _ => by
        have hp0 : HasDerivAt (fun y' : ℝ => c * x - s * y') (-s) y := by
          have := (hasDerivAt_const y (c * x)).fun_sub ((hasDerivAt_id y).const_mul s)
          simpa using this
        have hp1 : HasDerivAt (fun y' : ℝ => s * x + c * y') c y := by
          have := (hasDerivAt_const y (s * x)).fun_add ((hasDerivAt_id y).const_mul c)
          simpa using this
        have ha := ((hasDerivAt_W1 (n₀ := n₀) hs hμ (p0 x y + K 0)).comp y (hp0.add_const (K 0))).sub
          ((hasDerivAt_W1 (n₀ := n₀) hs hμ (p0 x y)).comp y hp0)
        have hb := ((hasDerivAt_W1 (n₀ := n₀) hs hμ (p1 x y + K 1)).comp y (hp1.add_const (K 1))).sub
          ((hasDerivAt_W1 (n₀ := n₀) hs hμ (p1 x y)).comp y hp1)
        have hd := ha.add hb
        have heq : W1' n₀ s₀ μ (p0 x y + K 0) * -s - W1' n₀ s₀ μ (p0 x y) * -s +
            (W1' n₀ s₀ μ (p1 x y + K 1) * c - W1' n₀ s₀ μ (p1 x y) * c) =
            -s * (W1' n₀ s₀ μ (p0 x y + K 0) - W1' n₀ s₀ μ (p0 x y)) +
            c * (W1' n₀ s₀ μ (p1 x y + K 1) - W1' n₀ s₀ μ (p1 x y)) := by ring
        rw [heq] at hd
        exact hd.hasDerivWithinAt)
      (fun y hy => by
        obtain ⟨h0, h1, h0k, h1k⟩ := hbox6 x y hx (abs_le.2 hy)
        have hcan : -s * (2 * K 0) + c * (2 * K 1) = 0 := by rw [hK0, hK1]; ring
        have heq : -s * (W1' n₀ s₀ μ (p0 x y + K 0) - W1' n₀ s₀ μ (p0 x y)) +
            c * (W1' n₀ s₀ μ (p1 x y + K 1) - W1' n₀ s₀ μ (p1 x y)) =
            (-s) * (W1' n₀ s₀ μ (p0 x y + K 0) - W1' n₀ s₀ μ (p0 x y) - 2 * K 0) +
            c * (W1' n₀ s₀ μ (p1 x y + K 1) - W1' n₀ s₀ μ (p1 x y) - 2 * K 1) := by linarith
        rw [Real.norm_eq_abs, heq]
        refine (abs_add_le _ _).trans ?_
        have ha0 : |-s * (W1' n₀ s₀ μ (p0 x y + K 0) - W1' n₀ s₀ μ (p0 x y) - 2 * K 0)| ≤ 0.01 * k := by
          rw [abs_mul, abs_neg]
          calc |s| * |W1' n₀ s₀ μ (p0 x y + K 0) - W1' n₀ s₀ μ (p0 x y) - 2 * K 0|
              ≤ 1 * (0.01 * |K 0|) := mul_le_mul hs1
                  (W1'_sub_two_diff_le hn hs hμ hη hR hηR (by linarith) h0k) (abs_nonneg _) zero_le_one
            _ ≤ 0.01 * k := by linarith
        have ha1 : |c * (W1' n₀ s₀ μ (p1 x y + K 1) - W1' n₀ s₀ μ (p1 x y) - 2 * K 1)| ≤ 0.01 * k := by
          rw [abs_mul]
          calc |c| * |W1' n₀ s₀ μ (p1 x y + K 1) - W1' n₀ s₀ μ (p1 x y) - 2 * K 1|
              ≤ 1 * (0.01 * |K 1|) := mul_le_mul hc1
                  (W1'_sub_two_diff_le hn hs hμ hη hR hηR (by linarith) h1k) (abs_nonneg _) zero_le_one
            _ ≤ 0.01 * k := by linarith
        linarith)
      (convex_Icc _ _) (abs_le.1 hy₁) (abs_le.1 hy₂)
    simpa [Real.norm_eq_abs] using hlip
  have hgx_mono : ∀ y x₁ x₂ : ℝ, |y| ≤ 2 * R → |x₁| ≤ 4 * R → |x₂| ≤ 4 * R → x₁ ≤ x₂ →
      1.9 * k * (x₂ - x₁) ≤ g x₂ y - g x₁ y := by
    intro y x₁ x₂ hy hx₁ hx₂ hle
    let φ : ℝ → ℝ := fun x => g x y - 1.9 * k * x
    have hmon : MonotoneOn φ (Set.Icc (-(4 * R)) (4 * R)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ (continuousOn_const.mul continuousOn_id)
        have hc : Continuous fun x => g x y := by
          dsimp only [g, p0, p1]
          exact (((continuous_W1 n₀ s₀ μ).comp (((continuous_const.mul continuous_id).sub continuous_const).add continuous_const)).sub
            ((continuous_W1 n₀ s₀ μ).comp ((continuous_const.mul continuous_id).sub continuous_const))).add
            (((continuous_W1 n₀ s₀ μ).comp (((continuous_const.mul continuous_id).add continuous_const).add continuous_const)).sub
              ((continuous_W1 n₀ s₀ μ).comp ((continuous_const.mul continuous_id).add continuous_const)))
        exact hc.continuousOn
      · intro x hx
        have hx' : |x| ≤ 4 * R := abs_le.2 (interior_subset (s := Set.Icc (-(4 * R)) (4 * R)) hx)
        obtain ⟨d, hd, -, -⟩ := hgx_deriv x y hx' hy
        exact (hd.fun_sub ((hasDerivAt_id x).const_mul (1.9 * k))).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : |x| ≤ 4 * R := abs_le.2 (interior_subset (s := Set.Icc (-(4 * R)) (4 * R)) hx)
        obtain ⟨d, hd, hdl, -⟩ := hgx_deriv x y hx' hy
        have hdd := hd.fun_sub ((hasDerivAt_id' x).const_mul (1.9 * k))
        change 0 ≤ deriv (fun x' => g x' y - 1.9 * k * x') x
        rw [hdd.deriv, mul_one]; linarith
    have := hmon (abs_le.1 hx₁) (abs_le.1 hx₂) hle
    dsimp only [φ] at this; linarith
  have hg_at_zero : ∀ y : ℝ, |y| ≤ 2 * R → |g (-k / 2) y| ≤ 0.2 * R * k := by
    intro y hy
    have h4 : |-k / 2| ≤ 4 * R := by rw [neg_div, abs_neg, abs_div, abs_of_pos hk, abs_of_pos two_pos]; linarith
    obtain ⟨h0, h1, h0k, h1k⟩ := hbox6 (-k / 2) y h4 hy
    have hdiff_W1 : ∀ u δu : ℝ, |u| ≤ 7 * R → |u + δu| ≤ 7 * R →
        |(W1 n₀ s₀ μ (u + δu) - W1 n₀ s₀ μ u) - ((u + δu) ^ 2 - u ^ 2)| ≤ 0.01 * R * |δu| := by
      intro u δu hu hu'
      let φ : ℝ → ℝ := fun z => W1 n₀ s₀ μ z - z ^ 2
      have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ)
        (f' := fun z => W1' n₀ s₀ μ z - 2 * z) (s := Set.Icc (-(7 * R)) (7 * R)) (C := 0.01 * R)
        (fun z _ => ((hasDerivAt_W1 (n₀ := n₀) hs hμ z).sub (by simpa using hasDerivAt_pow 2 z)).hasDerivWithinAt)
        (fun z hz => by
          rw [Real.norm_eq_abs]
          refine (abs_W1'_sub_two_le hn hs hμ hη z).trans ?_
          have hz7 : |z| ≤ 7 * R := abs_le.2 hz
          have hz3 : |z| ^ 3 ≤ (7 * R) ^ 3 := pow_le_pow_left₀ (abs_nonneg z) hz7 3
          have : (1 / 3) * η ^ 2 * (7 * R) ^ 3 ≤ 0.01 * R := by nlinarith
          have : 0 ≤ (1 / 3) * η ^ 2 := by positivity
          nlinarith)
        (convex_Icc _ _) (abs_le.1 hu) (abs_le.1 hu')
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
      have h1' : φ (u + δu) - φ u = (W1 n₀ s₀ μ (u + δu) - W1 n₀ s₀ μ u) - ((u + δu) ^ 2 - u ^ 2) := by
        dsimp only [φ]; ring
      have h2' : u + δu - u = δu := by ring
      rwa [h1', h2'] at hlip
    have hsq0 : ((p0 (-k / 2) y + K 0) ^ 2 - (p0 (-k / 2) y) ^ 2) +
        ((p1 (-k / 2) y + K 1) ^ 2 - (p1 (-k / 2) y) ^ 2) = 0 := by
      dsimp only [p0, p1]; rw [hK0, hK1]
      linear_combination (-k ^ 2 + k ^ 2) * hcs
    have he0 := hdiff_W1 (p0 (-k / 2) y) (K 0) (by linarith) h0k
    have he1 := hdiff_W1 (p1 (-k / 2) y) (K 1) (by linarith) h1k
    have heq : g (-k / 2) y =
        ((W1 n₀ s₀ μ (p0 (-k / 2) y + K 0) - W1 n₀ s₀ μ (p0 (-k / 2) y)) -
          ((p0 (-k / 2) y + K 0) ^ 2 - (p0 (-k / 2) y) ^ 2)) +
        ((W1 n₀ s₀ μ (p1 (-k / 2) y + K 1) - W1 n₀ s₀ μ (p1 (-k / 2) y)) -
          ((p1 (-k / 2) y + K 1) ^ 2 - (p1 (-k / 2) y) ^ 2)) := by
      dsimp only [g]; linarith
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    nlinarith
  have hex_x0 : ∀ y : ℝ, |y| ≤ 2 * R → ∃ x ∈ Set.Icc (-(4 * R)) (4 * R), g x y = 0 := by
    intro y hy
    have hc : Continuous fun x => g x y := by
      dsimp only [g, p0, p1]
      exact (((continuous_W1 n₀ s₀ μ).comp (((continuous_const.mul continuous_id).sub continuous_const).add continuous_const)).sub
        ((continuous_W1 n₀ s₀ μ).comp ((continuous_const.mul continuous_id).sub continuous_const))).add
        (((continuous_W1 n₀ s₀ μ).comp (((continuous_const.mul continuous_id).add continuous_const).add continuous_const)).sub
          ((continuous_W1 n₀ s₀ μ).comp ((continuous_const.mul continuous_id).add continuous_const)))
    have h4 : |-k / 2| ≤ 4 * R := by rw [neg_div, abs_neg, abs_div, abs_of_pos hk, abs_of_pos two_pos]; linarith
    have hlo : g (-(4 * R)) y ≤ 0 := by
      have hm := hgx_mono y (-(4 * R)) (-k / 2) hy (by rw [abs_neg, abs_of_pos (by linarith)]) h4 (by linarith)
      have := (abs_le.1 (hg_at_zero y hy)).2
      nlinarith
    have hhi : 0 ≤ g (4 * R) y := by
      have hm := hgx_mono y (-k / 2) (4 * R) hy h4 (by rw [abs_of_pos (by linarith)]) (by linarith)
      have := (abs_le.1 (hg_at_zero y hy)).1
      nlinarith
    exact intermediate_value_Icc (by linarith : -(4 * R) ≤ 4 * R) hc.continuousOn ⟨hlo, hhi⟩
  choose x0 hx0_mem hx0_eq using fun y (hy : |y| ≤ 2 * R) => hex_x0 y hy
  let x0f : ℝ → ℝ := fun y => if hy : |y| ≤ 2 * R then x0 y hy else 0
  have hx0f_mem : ∀ y, |y| ≤ 2 * R → |x0f y| ≤ 4 * R := fun y hy => by
    simp only [x0f, hy, ↓reduceDIte]; exact abs_le.2 (hx0_mem y hy)
  have hx0f_eq : ∀ y, |y| ≤ 2 * R → g (x0f y) y = 0 := fun y hy => by
    simp only [x0f, hy, ↓reduceDIte]; exact hx0_eq y hy
  have hx0f_lip : ∀ y₁ y₂, |y₁| ≤ 2 * R → |y₂| ≤ 2 * R → |x0f y₂ - x0f y₁| ≤ 0.02 * |y₂ - y₁| := by
    intro y₁ y₂ hy₁ hy₂
    have hdiff : |g (x0f y₂) y₁ - g (x0f y₁) y₁| ≤ 0.02 * k * |y₂ - y₁| := by
      rw [hx0f_eq y₁ hy₁, sub_zero]
      have : g (x0f y₂) y₁ = -(g (x0f y₂) y₂ - g (x0f y₂) y₁) := by rw [hx0f_eq y₂ hy₂]; ring
      rw [this, abs_neg]
      exact hgy_lip (x0f y₂) y₁ y₂ (hx0f_mem y₂ hy₂) hy₁ hy₂
    have hmon : 1.9 * k * |x0f y₂ - x0f y₁| ≤ |g (x0f y₂) y₁ - g (x0f y₁) y₁| := by
      rcases le_total (x0f y₁) (x0f y₂) with h | h
      · rw [abs_of_nonneg (sub_nonneg.2 h)]
        exact (hgx_mono y₁ (x0f y₁) (x0f y₂) hy₁ (hx0f_mem y₁ hy₁) (hx0f_mem y₂ hy₂) h).trans (le_abs_self _)
      · rw [abs_of_nonpos (sub_nonpos.2 h), show -(x0f y₂ - x0f y₁) = x0f y₁ - x0f y₂ by ring, abs_sub_comm]
        exact (hgx_mono y₁ (x0f y₂) (x0f y₁) hy₁ (hx0f_mem y₂ hy₂) (hx0f_mem y₁ hy₁) h).trans (le_abs_self _)
    have hle : k * |x0f y₂ - x0f y₁| ≤ k * (0.02 * |y₂ - y₁|) := by
      have hnn : 0 ≤ k * |x0f y₂ - x0f y₁| := mul_nonneg hk.le (abs_nonneg _)
      have heq1 : 1.9 * k * |x0f y₂ - x0f y₁| = 1.9 * (k * |x0f y₂ - x0f y₁|) := by ring
      have heq2 : 0.02 * k * |y₂ - y₁| = k * (0.02 * |y₂ - y₁|) := by ring
      linarith only [hdiff, hmon, hnn, heq1, heq2]
    exact le_of_mul_le_mul_left hle hk
  let F : ℝ → ℝ := fun y => W1 n₀ s₀ μ (p0 (x0f y) y) + W1 n₀ s₀ μ (p1 (x0f y) y)
  have hF_cont : ContinuousOn F (Set.Icc (-(2 * R)) (2 * R)) := by
    have hx0_cont : ContinuousOn x0f (Set.Icc (-(2 * R)) (2 * R)) := by
      rw [Metric.continuousOn_iff]
      intro y hy ε hε
      refine ⟨ε / 0.02, by positivity, fun y' hy' hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have h1 := hx0f_lip y y' (abs_le.2 hy) (abs_le.2 hy')
      have h2 : 0.02 * |y' - y| < 0.02 * (ε / 0.02) := mul_lt_mul_of_pos_left hdist (by norm_num)
      have h3 : 0.02 * (ε / 0.02) = ε := by ring
      linarith only [h1, h2, h3]
    dsimp only [F, p0, p1]
    exact ((continuous_W1 n₀ s₀ μ).comp_continuousOn ((continuousOn_const.mul hx0_cont).sub (continuousOn_const.mul continuousOn_id))).add
      ((continuous_W1 n₀ s₀ μ).comp_continuousOn ((continuousOn_const.mul hx0_cont).add (continuousOn_const.mul continuousOn_id)))
  have hF_mid : ∀ y₁ ∈ Set.Icc (-(2 * R)) (2 * R), ∀ y₂ ∈ Set.Icc (-(2 * R)) (2 * R),
      (1 / 4 : ℝ) * (y₂ - y₁) ^ 2 ≤ F y₁ + F y₂ - 2 * F ((y₁ + y₂) / 2) := by
    intro y₁ hy₁ y₂ hy₂
    have hy₁' : |y₁| ≤ 2 * R := abs_le.2 hy₁
    have hy₂' : |y₂| ≤ 2 * R := abs_le.2 hy₂
    set ym := (y₁ + y₂) / 2
    have hym' : |ym| ≤ 2 * R := abs_le.2 ⟨by dsimp only [ym]; linarith only [hy₁.1, hy₂.1],
      by dsimp only [ym]; linarith only [hy₁.2, hy₂.2]⟩
    set x₁ := x0f y₁
    set x₂ := x0f y₂
    set xm := x0f ym
    set xb := (x₁ + x₂) / 2
    have hx₁ : |x₁| ≤ 4 * R := hx0f_mem y₁ hy₁'
    have hx₂ : |x₂| ≤ 4 * R := hx0f_mem y₂ hy₂'
    have hxm : |xm| ≤ 4 * R := hx0f_mem ym hym'
    have hxb : |xb| ≤ 4 * R := abs_le.2 ⟨by dsimp only [xb]; linarith only [(abs_le.1 hx₁).1, (abs_le.1 hx₂).1],
      by dsimp only [xb]; linarith only [(abs_le.1 hx₁).2, (abs_le.1 hx₂).2]⟩
    obtain ⟨h01, h11, -, -⟩ := hbox6 x₁ y₁ hx₁ hy₁'
    obtain ⟨h02, h12, -, -⟩ := hbox6 x₂ y₂ hx₂ hy₂'
    have hm0 := W1_diff_mid_7R hn hs hμ hη hR hk hKR hK0le (by linarith) (by linarith) (u₁ := p0 x₁ y₁) (u₂ := p0 x₂ y₂)
    have hm1 := W1_diff_mid_7R hn hs hμ hη hR hk hKR hK1le (by linarith) (by linarith) (u₁ := p1 x₁ y₁) (u₂ := p1 x₂ y₂)
    have hp0m : (p0 x₁ y₁ + p0 x₂ y₂) / 2 = p0 xb ym := by dsimp only [p0, xb, ym]; ring
    have hp1m : (p1 x₁ y₁ + p1 x₂ y₂) / 2 = p1 xb ym := by dsimp only [p1, xb, ym]; ring
    rw [hp0m] at hm0; rw [hp1m] at hm1
    have hp_sq : (p0 x₂ y₂ - p0 x₁ y₁) ^ 2 + (p1 x₂ y₂ - p1 x₁ y₁) ^ 2 = (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2 := by
      dsimp only [p0, p1]; linear_combination ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) * hcs
    have hgx_mid : |2 * g xb ym| ≤ 20 * η ^ 2 * R * k * (y₂ - y₁) ^ 2 := by
      have hg0 : g x₁ y₁ = 0 := hx0f_eq y₁ hy₁'
      have hg1 : g x₂ y₂ = 0 := hx0f_eq y₂ hy₂'
      have heq : -(2 * g xb ym) = g x₁ y₁ + g x₂ y₂ - 2 * g xb ym := by linarith
      rw [← abs_neg, heq]
      have hsp : g x₁ y₁ + g x₂ y₂ - 2 * g xb ym =
          ((W1 n₀ s₀ μ (p0 x₁ y₁ + K 0) - W1 n₀ s₀ μ (p0 x₁ y₁)) +
            (W1 n₀ s₀ μ (p0 x₂ y₂ + K 0) - W1 n₀ s₀ μ (p0 x₂ y₂)) -
            2 * (W1 n₀ s₀ μ (p0 xb ym + K 0) - W1 n₀ s₀ μ (p0 xb ym))) +
          ((W1 n₀ s₀ μ (p1 x₁ y₁ + K 1) - W1 n₀ s₀ μ (p1 x₁ y₁)) +
            (W1 n₀ s₀ μ (p1 x₂ y₂ + K 1) - W1 n₀ s₀ μ (p1 x₂ y₂)) -
            2 * (W1 n₀ s₀ μ (p1 xb ym + K 1) - W1 n₀ s₀ μ (p1 xb ym))) := by dsimp only [g]; ring
      rw [hsp]
      refine (abs_add_le _ _).trans ?_
      have hx2y : (x₂ - x₁) ^ 2 ≤ (y₂ - y₁) ^ 2 := by
        have := hx0f_lip y₁ y₂ hy₁' hy₂'
        have := pow_le_pow_left₀ (abs_nonneg _) this 2
        rw [sq_abs, mul_pow, sq_abs] at this; nlinarith
      have hmul := mul_le_mul_of_nonneg_left (show (p0 x₂ y₂ - p0 x₁ y₁) ^ 2 + (p1 x₂ y₂ - p1 x₁ y₁) ^ 2 ≤
          2 * (y₂ - y₁) ^ 2 by linarith) (show 0 ≤ 10 * η ^ 2 * R * k by positivity)
      linarith
    have hxb_xm : |xb - xm| ≤ 6 * η ^ 2 * R * (y₂ - y₁) ^ 2 := by
      have hmon : 1.9 * k * |xb - xm| ≤ |g xb ym - g xm ym| := by
        rcases le_total xm xb with h | h
        · rw [abs_of_nonneg (sub_nonneg.2 h)]
          exact (hgx_mono ym xm xb hym' hxm hxb h).trans (le_abs_self _)
        · rw [abs_of_nonpos (sub_nonpos.2 h), show -(xb - xm) = xm - xb by ring, abs_sub_comm]
          exact (hgx_mono ym xb xm hym' hxb hxm h).trans (le_abs_self _)
      rw [hx0f_eq ym hym', sub_zero] at hmon
      have hgxb : |g xb ym| ≤ 10 * η ^ 2 * R * k * (y₂ - y₁) ^ 2 := by
        rw [abs_mul, abs_of_pos two_pos] at hgx_mid; linarith only [hgx_mid]
      have hle : 1.9 * k * |xb - xm| ≤ 1.9 * k * (6 * η ^ 2 * R * (y₂ - y₁) ^ 2) := by
        have hnn : 0 ≤ η ^ 2 * R * k * (y₂ - y₁) ^ 2 := by positivity
        have heq : 1.9 * k * (6 * η ^ 2 * R * (y₂ - y₁) ^ 2) = 11.4 * (η ^ 2 * R * k * (y₂ - y₁) ^ 2) := by ring
        have heq2 : 10 * η ^ 2 * R * k * (y₂ - y₁) ^ 2 = 10 * (η ^ 2 * R * k * (y₂ - y₁) ^ 2) := by ring
        linarith only [hmon, hgxb, hnn, heq, heq2]
      exact le_of_mul_le_mul_left hle (by positivity)
    have hmain_mid : 0.45 * (y₂ - y₁) ^ 2 ≤
        (W1 n₀ s₀ μ (p0 x₁ y₁) + W1 n₀ s₀ μ (p1 x₁ y₁)) +
        (W1 n₀ s₀ μ (p0 x₂ y₂) + W1 n₀ s₀ μ (p1 x₂ y₂)) -
        2 * (W1 n₀ s₀ μ (p0 xb ym) + W1 n₀ s₀ μ (p1 xb ym)) := by
      have hm_0 := W1_strong_mid_7R hn hs hμ hη hR hηR (by linarith only [h01, hR]) (by linarith only [h02, hR]) (u₁ := p0 x₁ y₁) (u₂ := p0 x₂ y₂)
      have hm_1 := W1_strong_mid_7R hn hs hμ hη hR hηR (by linarith only [h11, hR]) (by linarith only [h12, hR]) (u₁ := p1 x₁ y₁) (u₂ := p1 x₂ y₂)
      rw [hp0m] at hm_0; rw [hp1m] at hm_1
      have hsqx : 0 ≤ (x₂ - x₁) ^ 2 := sq_nonneg _
      linarith only [hm_0, hm_1, hp_sq, hsqx]
    obtain ⟨h0b, h1b, -, -⟩ := hbox6 xb ym hxb hym'
    obtain ⟨h0m, h1m, -, -⟩ := hbox6 xm ym hxm hym'
    have hdiff_F : |(W1 n₀ s₀ μ (p0 xb ym) + W1 n₀ s₀ μ (p1 xb ym)) - F ym| ≤ 30 * R * |xb - xm| := by
      dsimp only [F]
      have heq : (W1 n₀ s₀ μ (p0 xb ym) + W1 n₀ s₀ μ (p1 xb ym)) - (W1 n₀ s₀ μ (p0 xm ym) + W1 n₀ s₀ μ (p1 xm ym)) =
          (W1 n₀ s₀ μ (p0 xb ym) - W1 n₀ s₀ μ (p0 xm ym)) + (W1 n₀ s₀ μ (p1 xb ym) - W1 n₀ s₀ μ (p1 xm ym)) := by ring
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      have ha := W1_lip_7R hn hs hμ hη hR hηR2 (by linarith only [h0m, hR]) (by linarith only [h0b, hR]) (u₁ := p0 xm ym) (u₂ := p0 xb ym)
      have hb := W1_lip_7R hn hs hμ hη hR hηR2 (by linarith only [h1m, hR]) (by linarith only [h1b, hR]) (u₁ := p1 xm ym) (u₂ := p1 xb ym)
      have hpa : |p0 xb ym - p0 xm ym| ≤ |xb - xm| := by
        dsimp only [p0]; rw [show (c * xb - s * ym) - (c * xm - s * ym) = c * (xb - xm) by ring, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hc1
      have hpb : |p1 xb ym - p1 xm ym| ≤ |xb - xm| := by
        dsimp only [p1]; rw [show (s * xb + c * ym) - (s * xm + c * ym) = s * (xb - xm) by ring, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hs1
      have hma : 15 * R * |p0 xb ym - p0 xm ym| ≤ 15 * R * |xb - xm| :=
        mul_le_mul_of_nonneg_left hpa (by positivity)
      have hmb : 15 * R * |p1 xb ym - p1 xm ym| ≤ 15 * R * |xb - xm| :=
        mul_le_mul_of_nonneg_left hpb (by positivity)
      linarith only [ha, hb, hma, hmb]
    have hcorr : 2 * 30 * R * |xb - xm| ≤ 0.1 * (y₂ - y₁) ^ 2 := by
      have h1 : 60 * R * |xb - xm| ≤ 60 * R * (6 * η ^ 2 * R * (y₂ - y₁) ^ 2) :=
        mul_le_mul_of_nonneg_left hxb_xm (by positivity)
      have h2 : 60 * R * (6 * η ^ 2 * R * (y₂ - y₁) ^ 2) = 360 * (η ^ 2 * R ^ 2) * (y₂ - y₁) ^ 2 := by ring
      have h3 : 360 * (η ^ 2 * R ^ 2) ≤ 0.1 := by linarith only [hηR2]
      have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (y₂ - y₁))
      linarith only [h1, h2, h4]
    have hdiff_le := (abs_le.1 hdiff_F).1
    change (1 / 4 : ℝ) * (y₂ - y₁) ^ 2 ≤ F y₁ + F y₂ - 2 * F ym
    dsimp only [F, x₁, x₂, xm] at hmain_mid hdiff_le hcorr ⊢
    have hcorr' : 2 * (30 * R * |xb - x0f ym|) ≤ 0.1 * (y₂ - y₁) ^ 2 := by
      linarith only [hcorr, show 2 * (30 * R * |xb - x0f ym|) = 2 * 30 * R * |xb - x0f ym| by ring]
    linarith only [hmain_mid, hdiff_le, hcorr', sq_nonneg (y₂ - y₁)]
  set S : Set (Mom 2) := {p : Mom 2 | ‖p‖ ≤ 2 * R ∧ |w2 n₀ s₀ μ p - 1| + |w2 n₀ s₀ μ (p + K) - 1| < t}
  have hw2_cont : Continuous (w2 n₀ s₀ μ) :=
    ((continuous_W1 n₀ s₀ μ).comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).add
      ((continuous_W1 n₀ s₀ μ).comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {p : Mom 2 | ‖p‖ ≤ 2 * R} := measurableSet_le measurable_norm measurable_const
    have h2 : MeasurableSet {p : Mom 2 | |w2 n₀ s₀ μ p - 1| + |w2 n₀ s₀ μ (p + K) - 1| < t} :=
      measurableSet_lt (((hw2_cont.sub continuous_const).abs).add
        (((hw2_cont.comp (continuous_id.add continuous_const)).sub continuous_const).abs)).measurable
        measurable_const
    exact h1.inter h2
  have hmp := measurePreserving_rotMap K hK
  rw [← hmp.measure_preimage hS_meas.nullMeasurableSet]
  set E : Set (ℝ × ℝ) := rotMap K hK ⁻¹' S
  have hE_meas : MeasurableSet E := (rotMap K hK).measurable hS_meas
  have hswap : ((volume : Measure ℝ).prod volume) E =
      ∫⁻ y : ℝ, volume {x : ℝ | (x, y) ∈ E} := by
    have hmp_sw := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    rw [← hmp_sw.measure_preimage hE_meas.nullMeasurableSet,
      Measure.prod_apply (measurable_swap hE_meas)]
    rfl
  rw [hswap]
  set Y_set : Set ℝ := {y ∈ Set.Icc (-(2 * R)) (2 * R) | |F y - 1| < t + 20 * R * (t / k)}
  have hY_vol : volume Y_set ≤ ENNReal.ofReal (6 * Real.sqrt (t + 20 * R * (t / k))) :=
    volume_sublevel_of_midpoint_strong_convex (by linarith) hF_cont hF_mid 1 _ (by positivity)
  have hslice : ∀ y : ℝ, volume {x : ℝ | (x, y) ∈ E} ≤
      Y_set.indicator (fun _ => ENNReal.ofReal (2 * (t / k))) y := by
    intro y
    by_cases hy : y ∈ Y_set
    · rw [Set.indicator_of_mem hy]
      have hy2 : |y| ≤ 2 * R := abs_le.2 hy.1
      have hsub : {x : ℝ | (x, y) ∈ E} ⊆ Set.Icc (x0f y - t / k) (x0f y + t / k) := by
        intro x hx
        obtain ⟨hxR, hxlt⟩ := hx
        have hxsq : x ^ 2 + y ^ 2 ≤ (2 * R) ^ 2 := by
          rw [← norm_rotMap_sq K hK (x, y)]; exact pow_le_pow_left₀ (norm_nonneg _) hxR 2
        have hx4 : |x| ≤ 4 * R := by
          have hsq4 : x ^ 2 ≤ (4 * R) ^ 2 := by
            have h1 : (2 * R) ^ 2 ≤ (4 * R) ^ 2 := by nlinarith only [hR]
            linarith only [hxsq, sq_nonneg y, h1]
          exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)
        have hg_lt : |g x y| < t := by
          have heq : g x y = (w2 n₀ s₀ μ (rotMap K hK (x, y) + K) - 1) - (w2 n₀ s₀ μ (rotMap K hK (x, y)) - 1) := by
            dsimp only [g, w2, p0, p1]
            have hr0 : (rotMap K hK (x, y)) 0 = c * x - s * y := by
              change (rotLinear K hK (WithLp.toLp 2 ![x, y])) 0 = _; rfl
            have hr1 : (rotMap K hK (x, y)) 1 = s * x + c * y := by
              change (rotLinear K hK (WithLp.toLp 2 ![x, y])) 1 = _; rfl
            simp only [PiLp.add_apply, hr0, hr1]; ring
          rw [heq]
          exact (abs_sub _ _).trans_lt (by linarith only [hxlt])
        have hmon : 1.9 * k * |x - x0f y| ≤ |g x y| := by
          rw [← sub_zero (g x y), ← hx0f_eq y hy2]
          rcases le_total (x0f y) x with h | h
          · rw [abs_of_nonneg (sub_nonneg.2 h)]
            exact (hgx_mono y (x0f y) x hy2 (hx0f_mem y hy2) hx4 h).trans (le_abs_self _)
          · rw [abs_of_nonpos (sub_nonpos.2 h), show -(x - x0f y) = x0f y - x by ring, abs_sub_comm]
            exact (hgx_mono y x (x0f y) hy2 hx4 (hx0f_mem y hy2) h).trans (le_abs_self _)
        have hdist : |x - x0f y| ≤ t / k := by
          rw [le_div_iff₀ hk]
          have hnn : 0 ≤ k * |x - x0f y| := mul_nonneg hk.le (abs_nonneg _)
          have heq1 : 1.9 * k * |x - x0f y| = 1.9 * (k * |x - x0f y|) := by ring
          have heq2 : |x - x0f y| * k = k * |x - x0f y| := mul_comm _ _
          linarith only [hmon, hg_lt, hnn, heq1, heq2]
        exact ⟨by linarith only [(abs_le.1 hdist).1], by linarith only [(abs_le.1 hdist).2]⟩
      refine (measure_mono hsub).trans ?_
      rw [Real.volume_Icc, show x0f y + t / k - (x0f y - t / k) = 2 * (t / k) by ring]
    · rw [Set.indicator_of_notMem hy]
      have hempty : {x : ℝ | (x, y) ∈ E} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hx
        apply hy
        obtain ⟨hxR, hxlt⟩ := hx
        have hxsq : x ^ 2 + y ^ 2 ≤ (2 * R) ^ 2 := by
          rw [← norm_rotMap_sq K hK (x, y)]; exact pow_le_pow_left₀ (norm_nonneg _) hxR 2
        have hy2 : |y| ≤ 2 * R := by
          have hsq2 : y ^ 2 ≤ (2 * R) ^ 2 := by linarith only [hxsq, sq_nonneg x]
          exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)
        have hx4 : |x| ≤ 4 * R := by
          have hsq4 : x ^ 2 ≤ (4 * R) ^ 2 := by
            have h1 : (2 * R) ^ 2 ≤ (4 * R) ^ 2 := by nlinarith only [hR]
            linarith only [hxsq, sq_nonneg y, h1]
          exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)
        refine ⟨abs_le.1 hy2, ?_⟩
        have hg_lt : |g x y| < t := by
          have heq : g x y = (w2 n₀ s₀ μ (rotMap K hK (x, y) + K) - 1) - (w2 n₀ s₀ μ (rotMap K hK (x, y)) - 1) := by
            dsimp only [g, w2, p0, p1]
            have hr0 : (rotMap K hK (x, y)) 0 = c * x - s * y := by
              change (rotLinear K hK (WithLp.toLp 2 ![x, y])) 0 = _; rfl
            have hr1 : (rotMap K hK (x, y)) 1 = s * x + c * y := by
              change (rotLinear K hK (WithLp.toLp 2 ![x, y])) 1 = _; rfl
            simp only [PiLp.add_apply, hr0, hr1]; ring
          rw [heq]
          exact (abs_sub _ _).trans_lt (by linarith only [hxlt])
        have hdist : |x - x0f y| ≤ t / (1.9 * k) := by
          have hmon : 1.9 * k * |x - x0f y| ≤ |g x y| := by
            rw [← sub_zero (g x y), ← hx0f_eq y hy2]
            rcases le_total (x0f y) x with h | h
            · rw [abs_of_nonneg (sub_nonneg.2 h)]
              exact (hgx_mono y (x0f y) x hy2 (hx0f_mem y hy2) hx4 h).trans (le_abs_self _)
            · rw [abs_of_nonpos (sub_nonpos.2 h), show -(x - x0f y) = x0f y - x by ring, abs_sub_comm]
              exact (hgx_mono y x (x0f y) hy2 hx4 (hx0f_mem y hy2) h).trans (le_abs_self _)
          rw [le_div_iff₀ (by positivity)]
          have hc : |x - x0f y| * (1.9 * k) = 1.9 * k * |x - x0f y| := mul_comm _ _
          linarith only [hmon, hg_lt, hc]
        obtain ⟨h0x, h1x, -, -⟩ := hbox6 x y hx4 hy2
        obtain ⟨h00, h10, -, -⟩ := hbox6 (x0f y) y (hx0f_mem y hy2) hy2
        have hw_diff : |F y - w2 n₀ s₀ μ (rotMap K hK (x, y))| ≤ 30 * R * |x - x0f y| := by
          have hr0 : (rotMap K hK (x, y)) 0 = p0 x y := by
            change (rotLinear K hK (WithLp.toLp 2 ![x, y])) 0 = _; rfl
          have hr1 : (rotMap K hK (x, y)) 1 = p1 x y := by
            change (rotLinear K hK (WithLp.toLp 2 ![x, y])) 1 = _; rfl
          dsimp only [F, w2]
          rw [hr0, hr1]
          have heq : (W1 n₀ s₀ μ (p0 (x0f y) y) + W1 n₀ s₀ μ (p1 (x0f y) y)) - (W1 n₀ s₀ μ (p0 x y) + W1 n₀ s₀ μ (p1 x y)) =
              (W1 n₀ s₀ μ (p0 (x0f y) y) - W1 n₀ s₀ μ (p0 x y)) + (W1 n₀ s₀ μ (p1 (x0f y) y) - W1 n₀ s₀ μ (p1 x y)) := by ring
          rw [heq]
          refine (abs_add_le _ _).trans ?_
          have ha := W1_lip_7R hn hs hμ hη hR hηR2 (by linarith only [h0x, hR]) (by linarith only [h00, hR]) (u₁ := p0 x y) (u₂ := p0 (x0f y) y)
          have hb := W1_lip_7R hn hs hμ hη hR hηR2 (by linarith only [h1x, hR]) (by linarith only [h10, hR]) (u₁ := p1 x y) (u₂ := p1 (x0f y) y)
          have hpa : |p0 (x0f y) y - p0 x y| ≤ |x - x0f y| := by
            dsimp only [p0]; rw [show (c * x0f y - s * y) - (c * x - s * y) = -c * (x - x0f y) by ring, abs_mul, abs_neg]
            exact mul_le_of_le_one_left (abs_nonneg _) hc1
          have hpb : |p1 (x0f y) y - p1 x y| ≤ |x - x0f y| := by
            dsimp only [p1]; rw [show (s * x0f y + c * y) - (s * x + c * y) = -s * (x - x0f y) by ring, abs_mul, abs_neg]
            exact mul_le_of_le_one_left (abs_nonneg _) hs1
          have hma : 15 * R * |p0 (x0f y) y - p0 x y| ≤ 15 * R * |x - x0f y| :=
            mul_le_mul_of_nonneg_left hpa (by positivity)
          have hmb : 15 * R * |p1 (x0f y) y - p1 x y| ≤ 15 * R * |x - x0f y| :=
            mul_le_mul_of_nonneg_left hpb (by positivity)
          linarith only [ha, hb, hma, hmb]
        have h30 : 30 * R * |x - x0f y| ≤ 20 * R * (t / k) := by
          have h1 : 30 * R * |x - x0f y| ≤ 30 * R * (t / (1.9 * k)) :=
            mul_le_mul_of_nonneg_left hdist (by positivity)
          have h2 : 30 * R * (t / (1.9 * k)) = (30 / 1.9) * (R * (t / k)) := by ring
          have h3 : 20 * R * (t / k) = 20 * (R * (t / k)) := by ring
          have hnn : 0 ≤ R * (t / k) := by positivity
          linarith only [h1, h2, h3, hnn]
        have hw1 : |w2 n₀ s₀ μ (rotMap K hK (x, y)) - 1| < t := by
          linarith only [hxlt, abs_nonneg (w2 n₀ s₀ μ (rotMap K hK (x, y) + K) - 1)]
        have : F y - 1 = (F y - w2 n₀ s₀ μ (rotMap K hK (x, y))) + (w2 n₀ s₀ μ (rotMap K hK (x, y)) - 1) := by ring
        rw [this]
        exact (abs_add_le _ _).trans_lt (by linarith only [hw_diff, h30, hw1])
      rw [hempty, measure_empty]
  have hY_meas : MeasurableSet Y_set := by
    have hopen : IsOpen {z : Set.Icc (-(2 * R)) (2 * R) | |F z.1 - 1| < t + 20 * R * (t / k)} := by
      have hc : Continuous fun z : Set.Icc (-(2 * R)) (2 * R) => |F z.1 - 1| :=
        (hF_cont.comp_continuous continuous_subtype_val fun z => z.2).sub continuous_const |>.abs
      exact isOpen_lt hc continuous_const
    obtain ⟨U, hUopen, hUeq⟩ := isOpen_induced_iff.1 hopen
    have hEq : Y_set = Set.Icc (-(2 * R)) (2 * R) ∩ U := by
      ext y
      simp only [Y_set, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨hy, hlt⟩
        have : (⟨y, hy⟩ : Set.Icc (-(2 * R)) (2 * R)) ∈ Subtype.val ⁻¹' U := by
          rw [hUeq]; exact hlt
        exact ⟨hy, this⟩
      · rintro ⟨hy, hyU⟩
        have : (⟨y, hy⟩ : Set.Icc (-(2 * R)) (2 * R)) ∈ {z : Set.Icc (-(2 * R)) (2 * R) | |F z.1 - 1| < t + 20 * R * (t / k)} := by
          rw [← hUeq]; exact hyU
        exact ⟨hy, this⟩
    rw [hEq]
    exact measurableSet_Icc.inter hUopen.measurableSet
  calc ∫⁻ y : ℝ, volume {x : ℝ | (x, y) ∈ E}
      ≤ ∫⁻ y : ℝ, Y_set.indicator (fun _ => ENNReal.ofReal (2 * (t / k))) y := lintegral_mono hslice
    _ = ENNReal.ofReal (2 * (t / k)) * volume Y_set := lintegral_indicator_const hY_meas _
    _ ≤ ENNReal.ofReal (2 * (t / k)) * ENNReal.ofReal (6 * Real.sqrt (t + 20 * R * (t / k))) :=
        mul_le_mul_right hY_vol _
    _ = ENNReal.ofReal (12 * (t / k) * Real.sqrt (t + 20 * R * (t / k))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- Dyadic-shell lintegral bound for `1 / (|w2 p - 1| + |w2 (p + K) - 1|)` on `{‖p‖ ≤ 2 R ∧ E_lat < 2 δ}`. -/
private lemma lintegral_inv_Elat_small_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R δ : ℝ}
    (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hR : 1 ≤ R)
    (hηR : η * (10 * R) ≤ 1 / 100) (hηR2 : η ^ 2 * R ^ 2 ≤ 1 / 100000)
    {K : Mom 2} (hK : K ≠ 0) (hKR : ‖K‖ ≤ R / 2) (hδ : 0 < δ) :
    ∫⁻ p in {p : Mom 2 | ‖p‖ ≤ 2 * R ∧ |w2 n₀ s₀ μ p - 1| + |w2 n₀ s₀ μ (p + K) - 1| < 2 * δ},
      ENNReal.ofReal (1 / (|w2 n₀ s₀ μ p - 1| + |w2 n₀ s₀ μ (p + K) - 1|)) ≤
      ENNReal.ofReal (120 * (Real.sqrt δ / ‖K‖) * Real.sqrt (1 + 20 * R / ‖K‖)) := by
  set k := ‖K‖
  have hk : 0 < k := norm_pos_iff.mpr hK
  let E : Mom 2 → ℝ := fun p => |w2 n₀ s₀ μ p - 1| + |w2 n₀ s₀ μ (p + K) - 1|
  let S : Set (Mom 2) := {p | ‖p‖ ≤ 2 * R ∧ E p < 2 * δ}
  let A : ℕ → Set (Mom 2) := fun m => {p | ‖p‖ ≤ 2 * R ∧ (2 * δ) / 2 ^ (m + 1) ≤ E p ∧ E p < (2 * δ) / 2 ^ m}
  let Z : Set (Mom 2) := {p | ‖p‖ ≤ 2 * R ∧ E p = 0}
  have hZ0 : (volume : Measure (Mom 2)) Z = 0 := by
    refine le_antisymm ?_ bot_le
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    by_cases hεtop : ε = ⊤
    · rw [hεtop]; exact le_top
    · set e : ℝ := ε.toReal
      have he : 0 < e := ENNReal.toReal_pos hε.ne' hεtop
      let C : ℝ := 12 / k * Real.sqrt (1 + 20 * R / k)
      have hC0 : 0 < C := by positivity
      set t : ℝ := min 1 (e / (2 * C))
      have ht : 0 < t := lt_min zero_lt_one (by positivity)
      have hsub : Z ⊆ {p : Mom 2 | ‖p‖ ≤ 2 * R ∧ E p < t} := fun p hp => ⟨hp.1, by rw [hp.2]; exact ht⟩
      refine (measure_mono hsub).trans ((shell_vol_w2_le hn hs hμ hη hR hηR hηR2 hK hKR ht).trans ?_)
      have hbd : 12 * (t / k) * Real.sqrt (t + 20 * R * (t / k)) ≤ e := by
        have ht1 : t ≤ 1 := min_le_left _ _
        have hsqrt : Real.sqrt (t + 20 * R * (t / k)) ≤ Real.sqrt (1 + 20 * R / k) := by
          refine Real.sqrt_le_sqrt ?_
          have : 20 * R * (t / k) ≤ 20 * R / k := by
            have : t / k ≤ 1 / k := div_le_div_of_nonneg_right ht1 hk.le
            have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 20 * R)
            linarith [show 20 * R * (1 / k) = 20 * R / k by ring]
          linarith
        have h1 : 12 * (t / k) * Real.sqrt (t + 20 * R * (t / k)) ≤ t * C := by
          dsimp only [C]
          have := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 12 * (t / k))
          linarith [show 12 * (t / k) * Real.sqrt (1 + 20 * R / k) = t * (12 / k * Real.sqrt (1 + 20 * R / k)) by ring]
        have ht2 : t ≤ e / (2 * C) := min_le_right _ _
        have : t * C ≤ e / 2 := by
          have := mul_le_mul_of_nonneg_right ht2 hC0.le
          have hcan : e / (2 * C) * C = e / 2 := by field_simp [hC0.ne']
          linarith
        linarith
      exact (ENNReal.ofReal_le_ofReal hbd).trans (by rw [ENNReal.ofReal_toReal hεtop])
  have hcover : S ⊆ Z ∪ ⋃ m : ℕ, A m := by
    intro p hp
    have hE0 : 0 ≤ E p := by dsimp only [E]; positivity
    rcases hE0.eq_or_lt with h0 | hpos
    · exact Or.inl ⟨hp.1, h0.symm⟩
    · refine Or.inr (Set.mem_iUnion.2 ?_)
      have htend : Filter.Tendsto (fun m : ℕ => (2 * δ) / 2 ^ m) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun m : ℕ => (2 : ℝ)⁻¹ ^ m) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa [div_eq_mul_inv, inv_pow] using h1.const_mul (2 * δ)
      have hex : ∃ m : ℕ, (2 * δ) / 2 ^ m ≤ E p := by
        obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hpos)).exists
        exact ⟨m, hm.le⟩
      classical
      let m0 := Nat.find hex
      have hm0_le : (2 * δ) / 2 ^ m0 ≤ E p := Nat.find_spec hex
      have hm0_pos : 0 < m0 := by
        by_contra h0
        have : m0 = 0 := by omega
        rw [this, pow_zero, div_one] at hm0_le
        linarith [hp.2]
      refine ⟨m0 - 1, hp.1, ?_, ?_⟩
      · rwa [Nat.sub_add_cancel hm0_pos]
      · exact not_le.1 (Nat.find_min hex (by omega))
  have hterm : ∀ m : ℕ,
      ∫⁻ p in A m, ENNReal.ofReal (1 / E p) ≤
      ENNReal.ofReal ((2 ^ (1 / 2 : ℝ))⁻¹ ^ m * (24 * Real.sqrt 2 * (Real.sqrt δ / k) * Real.sqrt (1 + 20 * R / k))) := by
    intro m
    set tm : ℝ := (2 * δ) / 2 ^ m
    have htm : 0 < tm := by positivity
    have hbound : ∀ p ∈ A m, ENNReal.ofReal (1 / E p) ≤ ENNReal.ofReal (2 / tm) := by
      intro p hp
      refine ENNReal.ofReal_le_ofReal ?_
      have hlo : tm / 2 ≤ E p := by
        dsimp only [tm]; rw [div_div, ← pow_succ]; exact hp.2.1
      rw [div_le_div_iff₀ (by linarith) htm]; linarith
    have hsub : A m ⊆ {p : Mom 2 | ‖p‖ ≤ 2 * R ∧ E p < tm} := fun p hp => ⟨hp.1, hp.2.2⟩
    calc ∫⁻ p in A m, ENNReal.ofReal (1 / E p)
        ≤ ∫⁻ _p in A m, ENNReal.ofReal (2 / tm) := setLIntegral_mono' (by
          have hw2_cont : Continuous (w2 n₀ s₀ μ) :=
            ((continuous_W1 n₀ s₀ μ).comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).add
              ((continuous_W1 n₀ s₀ μ).comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))
          have hE_meas : Measurable E :=
            (((hw2_cont.sub continuous_const).abs).add
              (((hw2_cont.comp (continuous_id.add continuous_const)).sub continuous_const).abs)).measurable
          exact (measurableSet_le measurable_norm measurable_const).inter
            ((measurableSet_le measurable_const hE_meas).inter (measurableSet_lt hE_meas measurable_const)))
          (fun p hp => hbound p hp)
      _ = ENNReal.ofReal (2 / tm) * volume (A m) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (2 / tm) * ENNReal.ofReal (12 * (tm / k) * Real.sqrt (tm + 20 * R * (tm / k))) :=
          mul_le_mul_right ((measure_mono hsub).trans (shell_vol_w2_le hn hs hμ hη hR hηR hηR2 hK hKR htm)) _
      _ = ENNReal.ofReal ((2 / tm) * (12 * (tm / k) * Real.sqrt (tm + 20 * R * (tm / k)))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((2 ^ (1 / 2 : ℝ))⁻¹ ^ m * (24 * Real.sqrt 2 * (Real.sqrt δ / k) * Real.sqrt (1 + 20 * R / k))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 2 / tm * (12 * (tm / k) * Real.sqrt (tm + 20 * R * (tm / k))) =
              24 / k * Real.sqrt (tm * (1 + 20 * R / k)) := by
            have heq : tm + 20 * R * (tm / k) = tm * (1 + 20 * R / k) := by ring
            rw [heq]; field_simp [htm.ne', hk.ne']; ring
          rw [h1, Real.sqrt_mul htm.le]
          have hsqtm : Real.sqrt tm = (2 ^ (1 / 2 : ℝ))⁻¹ ^ m * (Real.sqrt 2 * Real.sqrt δ) := by
            dsimp only [tm]
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
              Real.sqrt_eq_rpow (2 ^ m : ℝ), ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
              mul_comm (m : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast, div_eq_mul_inv, inv_pow]
            ring
          rw [hsqtm]; ring_nf; exact le_rfl
  calc ∫⁻ p in S, ENNReal.ofReal (1 / E p)
      ≤ ∫⁻ p in Z ∪ ⋃ m : ℕ, A m, ENNReal.ofReal (1 / E p) := lintegral_mono_set hcover
    _ ≤ (∫⁻ p in Z, ENNReal.ofReal (1 / E p)) + ∫⁻ p in ⋃ m : ℕ, A m, ENNReal.ofReal (1 / E p) :=
        lintegral_union_le _ _ _
    _ = ∫⁻ p in ⋃ m : ℕ, A m, ENNReal.ofReal (1 / E p) := by
        rw [setLIntegral_measure_zero Z _ hZ0, zero_add]
    _ ≤ ∑' m : ℕ, ∫⁻ p in A m, ENNReal.ofReal (1 / E p) := lintegral_iUnion_le _ _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal ((2 ^ (1 / 2 : ℝ))⁻¹ ^ m *
          (24 * Real.sqrt 2 * (Real.sqrt δ / k) * Real.sqrt (1 + 20 * R / k))) := ENNReal.tsum_le_tsum hterm
    _ ≤ ENNReal.ofReal (120 * (Real.sqrt δ / k) * Real.sqrt (1 + 20 * R / k)) := by
        set r : ℝ := (2 ^ (1 / 2 : ℝ))⁻¹
        have hr0 : 0 ≤ r := by positivity
        have hr1 : r < 1 := by
          dsimp only [r]
          rw [inv_lt_one_iff₀]
          right
          exact Real.one_lt_rpow (by norm_num) (by norm_num)
        have hgeom : HasSum (fun m : ℕ => r ^ m) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
        set C : ℝ := 24 * Real.sqrt 2 * (Real.sqrt δ / k) * Real.sqrt (1 + 20 * R / k)
        have hC0 : 0 ≤ C := by positivity
        have hsum : HasSum (fun m : ℕ => r ^ m * C) ((1 - r)⁻¹ * C) := hgeom.mul_right C
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (pow_nonneg hr0 m) hC0) hsum.summable,
          hsum.tsum_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        have hinv : (1 - r)⁻¹ * (24 * Real.sqrt 2) ≤ 120 := by
          have hr_le : r ≤ 0.71 := by
            dsimp only [r]
            rw [← Real.sqrt_eq_rpow, inv_le_comm₀ (Real.sqrt_pos.2 (by norm_num)) (by norm_num)]
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          have hsq2 : Real.sqrt 2 ≤ 1.42 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have h1mr : 0.29 ≤ 1 - r := by linarith
          have hinv_le : (1 - r)⁻¹ ≤ 1 / 0.29 := by
            rw [one_div]; exact inv_anti₀ (by norm_num) h1mr
          nlinarith [Real.sqrt_nonneg 2]
        have hfac : 0 ≤ (Real.sqrt δ / k) * Real.sqrt (1 + 20 * R / k) := by positivity
        calc (1 - r)⁻¹ * C = ((1 - r)⁻¹ * (24 * Real.sqrt 2)) * ((Real.sqrt δ / k) * Real.sqrt (1 + 20 * R / k)) := by
              dsimp only [C]; ring
          _ ≤ 120 * ((Real.sqrt δ / k) * Real.sqrt (1 + 20 * R / k)) := mul_le_mul_of_nonneg_right hinv hfac
          _ = _ := by ring

/-! ### Block 2E: Case 1 (`0 < ‖tx μ K‖ ≤ R / 2`) — 3-term decomposition, core, `Tmap` CoV, and outer region -/

private def hPhi (w : ℝ) : ℝ := w / 2 - Cert2D.gF Cert2D.theta1 (1 + w)

private lemma hPhi_zero : hPhi 0 = 0 := by
  unfold hPhi Cert2D.gF Cert2D.hh
  norm_num

private lemma hPhi_bounds {w : ℝ} (hw : 0 ≤ w) : 0.18 * w ≤ hPhi w ∧ hPhi w ≤ 0.5 * w := by
  have hg1 := Cert2D.gF_le (θ := Cert2D.theta1) (by norm_num [Cert2D.theta1]) (1 + w)
  have hg0 := Cert2D.gF_nonneg (θ := Cert2D.theta1) (by norm_num [Cert2D.theta1]) (by linarith : 0 ≤ 1 + w)
  have hmax : max 0 (1 + w - 1) = w := by rw [add_sub_cancel_left]; exact max_eq_right hw
  rw [hmax] at hg1
  unfold hPhi
  have hθ : Cert2D.theta1 = 0.535 := rfl
  rw [hθ] at hg1 hg0 ⊢
  constructor <;> linarith

private lemma hPhi_lip {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    |hPhi w₁ - hPhi w₂| ≤ 1.5 * |w₁ - w₂| := by
  suffices h : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |hPhi b - hPhi a| ≤ 1.5 * (b - a) by
    rcases le_total w₁ w₂ with hle | hle
    · rw [abs_sub_comm (hPhi w₁), abs_sub_comm w₁ w₂, abs_of_nonneg (sub_nonneg.2 hle)]
      exact h w₁ w₂ hw₁ hle
    · rw [abs_of_nonneg (sub_nonneg.2 hle)]; exact h w₂ w₁ hw₂ hle
  intro a b ha hab
  set X := 1 + a
  set Y := 1 + b
  have hX1 : 1 ≤ X := by dsimp only [X]; linarith
  have hY1 : 1 ≤ Y := by dsimp only [Y]; linarith
  have hXY : X ≤ Y := by dsimp only [X, Y]; linarith
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have hg_eq : ∀ Z : ℝ, 1 ≤ Z → Cert2D.gF Cert2D.theta1 Z = Cert2D.theta1 / 2 * (Z - 2 / Z + 1 / Z ^ 3) := by
    intro Z hZ
    unfold Cert2D.gF Cert2D.hh
    rw [ite_eq_left hZ]
    have hZ0 : Z ≠ 0 := by linarith
    field_simp [hZ0]; ring
  have hg_diff : Cert2D.gF Cert2D.theta1 Y - Cert2D.gF Cert2D.theta1 X =
      Cert2D.theta1 / 2 * (Y - X) * (1 + 2 / (X * Y) - (Y ^ 2 + X * Y + X ^ 2) / (X ^ 3 * Y ^ 3)) := by
    rw [hg_eq Y hY1, hg_eq X hX1]
    field_simp [hX0.ne', hY0.ne']; ring
  have hfac_lo : -2 ≤ 1 + 2 / (X * Y) - (Y ^ 2 + X * Y + X ^ 2) / (X ^ 3 * Y ^ 3) := by
    have h1 : 0 ≤ 2 / (X * Y) := by positivity
    have h2 : (Y ^ 2 + X * Y + X ^ 2) / (X ^ 3 * Y ^ 3) ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]
      have hX2 : X ^ 2 ≤ X ^ 3 := by nlinarith
      have hY2 : Y ^ 2 ≤ Y ^ 3 := by nlinarith
      have h1X : 1 ≤ X ^ 2 := by nlinarith
      have h1Y : 1 ≤ Y ^ 2 := by nlinarith
      nlinarith [mul_le_mul hX2 hY2 (by positivity) (by positivity),
        mul_le_mul h1X hY2 (by positivity) (by positivity),
        mul_le_mul hX2 h1Y (by positivity) (by positivity)]
    linarith
  have hfac_hi : 1 + 2 / (X * Y) - (Y ^ 2 + X * Y + X ^ 2) / (X ^ 3 * Y ^ 3) ≤ 3 := by
    have h1 : 2 / (X * Y) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have h2 : 0 ≤ (Y ^ 2 + X * Y + X ^ 2) / (X ^ 3 * Y ^ 3) := by positivity
    linarith
  have hg_abs : |Cert2D.gF Cert2D.theta1 Y - Cert2D.gF Cert2D.theta1 X| ≤ (b - a) := by
    rw [hg_diff, abs_mul, abs_mul, abs_of_pos (by norm_num [Cert2D.theta1] : (0 : ℝ) < Cert2D.theta1 / 2),
      abs_of_nonneg (sub_nonneg.2 hXY)]
    have hfac_abs : |1 + 2 / (X * Y) - (Y ^ 2 + X * Y + X ^ 2) / (X ^ 3 * Y ^ 3)| ≤ 3 :=
      abs_le.2 ⟨by linarith, hfac_hi⟩
    have hYX : Y - X = b - a := by dsimp only [X, Y]; ring
    rw [hYX]
    have hθ : Cert2D.theta1 / 2 * 3 ≤ 1 := by norm_num [Cert2D.theta1]
    have hθ0 : (0 : ℝ) ≤ Cert2D.theta1 / 2 := by norm_num [Cert2D.theta1]
    have h1 := mul_le_mul_of_nonneg_left hfac_abs (mul_nonneg hθ0 (sub_nonneg.2 hab))
    nlinarith [sub_nonneg.2 hab]
  have hh_eq : hPhi b - hPhi a = (b - a) / 2 - (Cert2D.gF Cert2D.theta1 Y - Cert2D.gF Cert2D.theta1 X) := by
    unfold hPhi; dsimp only [X, Y]; ring
  rw [hh_eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ (b - a) / 2)]
  linarith

private def T1fun (A B : ℝ) : ℝ :=
  if A < 1 then (1 - A) * hPhi (max 0 (B - 1)) / (2 * ((1 - A) + 2 * hPhi (max 0 (B - 1))))
  else if B < 1 then (1 - B) * hPhi (max 0 (A - 1)) / (2 * ((1 - B) + 2 * hPhi (max 0 (A - 1))))
  else 0

private def rF (A B : ℝ) : ℝ :=
  if A < 1 ∧ B < 1 then 1 / 2
  else if A < 1 then (1 - A) / (2 * ((1 - A) + 2 * hPhi (max 0 (B - 1))))
  else if B < 1 then (1 - B) / (2 * ((1 - B) + 2 * hPhi (max 0 (A - 1))))
  else 0

private lemma T1fun_nonneg_le (A B : ℝ) :
    0 ≤ T1fun A B ∧ T1fun A B ≤ (max 0 (1 - A) + max 0 (1 - B)) / 4 := by
  unfold T1fun
  by_cases hA : A < 1
  · rw [ite_eq_left hA]
    have hu : 0 < 1 - A := by linarith
    have hh0 : 0 ≤ hPhi (max 0 (B - 1)) := by linarith [(hPhi_bounds (le_max_left 0 (B - 1))).1, le_max_left 0 (B - 1)]
    have hden : 0 < 2 * ((1 - A) + 2 * hPhi (max 0 (B - 1))) := by linarith
    refine ⟨div_nonneg (mul_nonneg hu.le hh0) hden.le, ?_⟩
    rw [div_le_iff₀ hden]
    have h1 : (1 - A) ≤ max 0 (1 - A) + max 0 (1 - B) := by
      linarith [le_max_right 0 (1 - A), le_max_left 0 (1 - B)]
    have h2 : (1 - A) * hPhi (max 0 (B - 1)) ≤ (1 - A) / 4 * (2 * ((1 - A) + 2 * hPhi (max 0 (B - 1)))) := by
      nlinarith [sq_nonneg (1 - A)]
    have h3 : (1 - A) / 4 * (2 * ((1 - A) + 2 * hPhi (max 0 (B - 1)))) ≤
        (max 0 (1 - A) + max 0 (1 - B)) / 4 * (2 * ((1 - A) + 2 * hPhi (max 0 (B - 1)))) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (by norm_num)) hden.le
    linarith
  · rw [ite_eq_right hA]
    by_cases hB : B < 1
    · rw [ite_eq_left hB]
      have hu : 0 < 1 - B := by linarith
      have hh0 : 0 ≤ hPhi (max 0 (A - 1)) := by linarith [(hPhi_bounds (le_max_left 0 (A - 1))).1, le_max_left 0 (A - 1)]
      have hden : 0 < 2 * ((1 - B) + 2 * hPhi (max 0 (A - 1))) := by linarith
      refine ⟨div_nonneg (mul_nonneg hu.le hh0) hden.le, ?_⟩
      rw [div_le_iff₀ hden]
      have h1 : (1 - B) ≤ max 0 (1 - A) + max 0 (1 - B) := by
        linarith [le_max_left 0 (1 - A), le_max_right 0 (1 - B)]
      have h2 : (1 - B) * hPhi (max 0 (A - 1)) ≤ (1 - B) / 4 * (2 * ((1 - B) + 2 * hPhi (max 0 (A - 1)))) := by
        nlinarith [sq_nonneg (1 - B)]
      have h3 : (1 - B) / 4 * (2 * ((1 - B) + 2 * hPhi (max 0 (A - 1)))) ≤
          (max 0 (1 - A) + max 0 (1 - B)) / 4 * (2 * ((1 - B) + 2 * hPhi (max 0 (A - 1)))) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (by norm_num)) hden.le
      linarith
    · rw [ite_eq_right hB]
      exact ⟨le_rfl, by linarith [le_max_left 0 (1 - A), le_max_left 0 (1 - B)]⟩

private lemma T1fun_zero_same_side {A B : ℝ} (h : (A < 1 ∧ B < 1) ∨ (1 ≤ A ∧ 1 ≤ B)) :
    T1fun A B = 0 := by
  unfold T1fun
  rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · rw [ite_eq_left hA, max_eq_left (by linarith), hPhi_zero, mul_zero, zero_div]
  · rw [ite_eq_right (not_lt.2 hA), ite_eq_right (not_lt.2 hB)]

private lemma T1fun_lip_right (A B₁ B₂ : ℝ) : |T1fun A B₁ - T1fun A B₂| ≤ 1.5 * |B₁ - B₂| := by
  unfold T1fun
  by_cases hA : A < 1
  · rw [ite_eq_left hA, ite_eq_left hA]
    set u := 1 - A
    have hu : 0 < u := by dsimp only [u]; linarith
    set y₁ := hPhi (max 0 (B₁ - 1))
    set y₂ := hPhi (max 0 (B₂ - 1))
    have hy₁ : 0 ≤ y₁ := by linarith [(hPhi_bounds (le_max_left 0 (B₁ - 1))).1, le_max_left 0 (B₁ - 1)]
    have hy₂ : 0 ≤ y₂ := by linarith [(hPhi_bounds (le_max_left 0 (B₂ - 1))).1, le_max_left 0 (B₂ - 1)]
    have hd1 : 0 < u + 2 * y₁ := by linarith
    have hd2 : 0 < u + 2 * y₂ := by linarith
    have heq : u * y₁ / (2 * (u + 2 * y₁)) - u * y₂ / (2 * (u + 2 * y₂)) =
        u ^ 2 * (y₁ - y₂) / (2 * (u + 2 * y₁) * (u + 2 * y₂)) := by
      field_simp [hd1.ne', hd2.ne']; ring
    rw [heq, abs_div, abs_mul, abs_of_pos (pow_pos hu 2), abs_of_pos (by positivity : 0 < 2 * (u + 2 * y₁) * (u + 2 * y₂))]
    have hfrac : u ^ 2 * |y₁ - y₂| / (2 * (u + 2 * y₁) * (u + 2 * y₂)) ≤ |y₁ - y₂| := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : u ^ 2 ≤ 2 * (u + 2 * y₁) * (u + 2 * y₂) := by nlinarith
      calc u ^ 2 * |y₁ - y₂| ≤ (2 * (u + 2 * y₁) * (u + 2 * y₂)) * |y₁ - y₂| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = |y₁ - y₂| * (2 * (u + 2 * y₁) * (u + 2 * y₂)) := mul_comm _ _
    have hylip : |y₁ - y₂| ≤ 1.5 * |B₁ - B₂| := by
      refine (hPhi_lip (le_max_left 0 (B₁ - 1)) (le_max_left 0 (B₂ - 1))).trans ?_
      have hmax : |max 0 (B₁ - 1) - max 0 (B₂ - 1)| ≤ |B₁ - B₂| := by
        rw [max_comm 0 (B₁ - 1), max_comm 0 (B₂ - 1)]
        simpa [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (B₁ - 1) (B₂ - 1) (0 : ℝ)
      linarith
    exact hfrac.trans hylip
  · rw [ite_eq_right hA, ite_eq_right hA]
    set y := hPhi (max 0 (A - 1))
    have hy : 0 ≤ y := by linarith [(hPhi_bounds (le_max_left 0 (A - 1))).1, le_max_left 0 (A - 1)]
    have hrew : ∀ B : ℝ, (if B < 1 then (1 - B) * y / (2 * ((1 - B) + 2 * y)) else 0) =
        max 0 (1 - B) * y / (2 * (max 0 (1 - B) + 2 * y)) := by
      intro B
      by_cases hB : B < 1
      · rw [ite_eq_left hB, max_eq_right (by linarith)]
      · rw [ite_eq_right hB, max_eq_left (by linarith), zero_mul, zero_div]
    rw [hrew B₁, hrew B₂]
    rcases hy.eq_or_lt with hy0 | hypos
    · rw [← hy0]; simp; positivity
    · set u₁ := max 0 (1 - B₁)
      set u₂ := max 0 (1 - B₂)
      have hu₁ : 0 ≤ u₁ := le_max_left _ _
      have hu₂ : 0 ≤ u₂ := le_max_left _ _
      have hd1 : 0 < u₁ + 2 * y := by linarith
      have hd2 : 0 < u₂ + 2 * y := by linarith
      have heq : u₁ * y / (2 * (u₁ + 2 * y)) - u₂ * y / (2 * (u₂ + 2 * y)) =
          y ^ 2 * (u₁ - u₂) / ((u₁ + 2 * y) * (u₂ + 2 * y)) := by
        field_simp [hd1.ne', hd2.ne']; ring
      rw [heq, abs_div, abs_mul, abs_of_pos (pow_pos hypos 2), abs_of_pos (mul_pos hd1 hd2)]
      have hfrac : y ^ 2 * |u₁ - u₂| / ((u₁ + 2 * y) * (u₂ + 2 * y)) ≤ |u₁ - u₂| := by
        rw [div_le_iff₀ (mul_pos hd1 hd2)]
        have h1 : y ^ 2 ≤ (u₁ + 2 * y) * (u₂ + 2 * y) := by nlinarith
        calc y ^ 2 * |u₁ - u₂| ≤ ((u₁ + 2 * y) * (u₂ + 2 * y)) * |u₁ - u₂| :=
              mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ = |u₁ - u₂| * ((u₁ + 2 * y) * (u₂ + 2 * y)) := mul_comm _ _
      have hulip : |u₁ - u₂| ≤ |B₁ - B₂| := by
        dsimp only [u₁, u₂]
        rw [max_comm 0 (1 - B₁), max_comm 0 (1 - B₂)]
        have h1 := abs_max_sub_max_le_abs (1 - B₁) (1 - B₂) (0 : ℝ)
        rw [show (1 - B₁) - (1 - B₂) = -(B₁ - B₂) by ring, abs_neg] at h1
        exact h1
      linarith [abs_nonneg (B₁ - B₂)]

private lemma rF_nonneg_le (A B : ℝ) : 0 ≤ rF A B ∧ rF A B ≤ 1 / 2 := by
  unfold rF
  split_ifs with h1 h2 h3
  · norm_num
  · have hu : 0 < 1 - A := by linarith
    have hh : 0 ≤ hPhi (max 0 (B - 1)) := by linarith [(hPhi_bounds (le_max_left 0 (B - 1))).1, le_max_left 0 (B - 1)]
    have hden : 0 < 2 * ((1 - A) + 2 * hPhi (max 0 (B - 1))) := by linarith
    exact ⟨div_nonneg hu.le hden.le, (div_le_iff₀ hden).2 (by linarith)⟩
  · have hu : 0 < 1 - B := by linarith
    have hh : 0 ≤ hPhi (max 0 (A - 1)) := by linarith [(hPhi_bounds (le_max_left 0 (A - 1))).1, le_max_left 0 (A - 1)]
    have hden : 0 < 2 * ((1 - B) + 2 * hPhi (max 0 (A - 1))) := by linarith
    exact ⟨div_nonneg hu.le hden.le, (div_le_iff₀ hden).2 (by linarith)⟩
  · norm_num

private lemma rF_sub_le_same_side {A B B₀ : ℝ}
    (hsame : (B < 1 ∧ B₀ < 1) ∨ (1 ≤ B ∧ 1 ≤ B₀)) (hpos : 0 < |A - 1| + |B₀ - 1|) :
    |rF A B - rF A B₀| ≤ 5 * |B - B₀| / (|A - 1| + |B₀ - 1|) := by
  unfold rF
  rcases hsame with ⟨hB, hB₀⟩ | ⟨hB, hB₀⟩
  · by_cases hA : A < 1
    · simp only [hA, hB, hB₀, and_self, ↓reduceIte, sub_self, abs_zero]
      exact div_nonneg (by positivity) hpos.le
    · simp only [hA, hB, hB₀, false_and, ↓reduceIte]
      set u := 1 - B
      set u₀ := 1 - B₀
      have hu : 0 < u := by dsimp only [u]; linarith
      have hu₀ : 0 < u₀ := by dsimp only [u₀]; linarith
      set y := hPhi (max 0 (A - 1))
      have hA1 : 0 ≤ A - 1 := by linarith
      have hy_lo : 0.18 * (A - 1) ≤ y := by
        have := (hPhi_bounds hA1).1; dsimp only [y]; rwa [max_eq_right hA1]
      have hy0 : 0 ≤ y := by linarith
      have hd1 : 0 < u + 2 * y := by linarith
      have hd0 : 0 < u₀ + 2 * y := by linarith
      have heq : u / (2 * (u + 2 * y)) - u₀ / (2 * (u₀ + 2 * y)) =
          y * (u - u₀) / ((u + 2 * y) * (u₀ + 2 * y)) := by
        field_simp [hd1.ne', hd0.ne']; ring
      rw [heq, abs_div, abs_mul, abs_of_nonneg hy0, abs_of_pos (mul_pos hd1 hd0),
        show u - u₀ = -(B - B₀) by dsimp only [u, u₀]; ring, abs_neg]
      have h2 : 0.36 * (|A - 1| + |B₀ - 1|) ≤ u₀ + 2 * y := by
        rw [abs_of_nonneg hA1, abs_of_neg (by linarith : B₀ - 1 < 0)]
        dsimp only [u₀]; linarith
      rw [div_le_div_iff₀ (mul_pos hd1 hd0) hpos]
      have hmul : y * (|A - 1| + |B₀ - 1|) ≤ 5 * ((u + 2 * y) * (u₀ + 2 * y)) := by
        nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ u + 2 * y)]
      have := mul_le_mul_of_nonneg_right hmul (abs_nonneg (B - B₀))
      linarith
  · by_cases hA : A < 1
    · simp only [hA, not_lt.2 hB, not_lt.2 hB₀, and_false, ↓reduceIte]
      set u := 1 - A
      have hu : 0 < u := by dsimp only [u]; linarith
      set y := hPhi (max 0 (B - 1))
      set y₀ := hPhi (max 0 (B₀ - 1))
      have hB1 : 0 ≤ B - 1 := by linarith
      have hB₀1 : 0 ≤ B₀ - 1 := by linarith
      have hy0 : 0 ≤ y := by linarith [(hPhi_bounds (le_max_left 0 (B - 1))).1, le_max_left 0 (B - 1)]
      have hy₀_lo : 0.18 * (B₀ - 1) ≤ y₀ := by
        have := (hPhi_bounds hB₀1).1; dsimp only [y₀]; rwa [max_eq_right hB₀1]
      have hy₀0 : 0 ≤ y₀ := by linarith
      have hd1 : 0 < u + 2 * y := by linarith
      have hd0 : 0 < u + 2 * y₀ := by linarith
      have heq : u / (2 * (u + 2 * y)) - u / (2 * (u + 2 * y₀)) =
          u * (y₀ - y) / ((u + 2 * y) * (u + 2 * y₀)) := by
        field_simp [hd1.ne', hd0.ne']; ring
      rw [heq, abs_div, abs_mul, abs_of_pos hu, abs_of_pos (mul_pos hd1 hd0)]
      have hylip : |y₀ - y| ≤ 1.5 * |B - B₀| := by
        dsimp only [y, y₀]
        rw [max_eq_right hB1, max_eq_right hB₀1, abs_sub_comm]
        have := hPhi_lip hB1 hB₀1
        simpa [sub_sub_sub_cancel_right] using this
      have h2 : 0.36 * (|A - 1| + |B₀ - 1|) ≤ u + 2 * y₀ := by
        rw [abs_of_neg (by linarith : A - 1 < 0), abs_of_nonneg hB₀1]
        dsimp only [u]; linarith
      rw [div_le_div_iff₀ (mul_pos hd1 hd0) hpos]
      have h3 : u * |y₀ - y| * (|A - 1| + |B₀ - 1|) ≤ u * (1.5 * |B - B₀|) * (|A - 1| + |B₀ - 1|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hylip hu.le) hpos.le
      have h4 : 1.5 * u * (|A - 1| + |B₀ - 1|) ≤ 5 * ((u + 2 * y) * (u + 2 * y₀)) := by
        nlinarith [mul_le_mul_of_nonneg_left h2 hd1.le]
      have h5 := mul_le_mul_of_nonneg_right h4 (abs_nonneg (B - B₀))
      linarith
    · simp only [hA, not_lt.2 hB, not_lt.2 hB₀, false_and, ↓reduceIte, sub_self, abs_zero]
      exact div_nonneg (by positivity) hpos.le

private lemma pairBeta_three_terms (v v' : Mom 2) (bVal : ℝ)
    (hDpos : 0 < pairD wSq 1 (Phi0 Cert2D.theta1) v v') :
    let F := pairF wSq 1 v v'
    let D := pairD wSq 1 (Phi0 Cert2D.theta1) v v'
    let G := pairG (Phi0 Cert2D.theta1) v v'
    let M := 2 * bVal - G
    F / 2 - (2 * F + M) ^ 2 / (8 * D) =
      T1fun (‖v‖ ^ 2) (‖v'‖ ^ 2) - rF (‖v‖ ^ 2) (‖v'‖ ^ 2) * M - M ^ 2 / (8 * D) := by
  intro F D G M
  have hθ0 : (0 : ℝ) ≤ Cert2D.theta1 := by norm_num [Cert2D.theta1]
  have hPhi_zero_in : ∀ w : Mom 2, ‖w‖ ^ 2 < 1 → Phi0 Cert2D.theta1 w = 0 := by
    intro w hw
    rw [Phi0, ite_eq_right (by intro h; nlinarith [norm_nonneg w])]
  have hsplit : F / 2 - (2 * F + M) ^ 2 / (8 * D) =
      F * (D - F) / (2 * D) - F / (2 * D) * M - M ^ 2 / (8 * D) := by
    have hDne : D ≠ 0 := hDpos.ne'
    field_simp [hDne]; ring
  rw [hsplit]
  by_cases hA : ‖v‖ ^ 2 < 1 <;> by_cases hB : ‖v'‖ ^ 2 < 1
  · have hFv : negE wSq 1 v = 1 - ‖v‖ ^ 2 := max_eq_right (by unfold wSq; linarith)
    have hFv' : negE wSq 1 v' = 1 - ‖v'‖ ^ 2 := max_eq_right (by unfold wSq; linarith)
    have hDv : D = F := by
      dsimp only [D, F]; unfold pairD pairF
      rw [hFv, hFv', hPhi_zero_in v hA, hPhi_zero_in v' hB, norm_zero, inner_zero_left]
      unfold wSq
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      ring
    have hFpos : 0 < F := by linarith [hDpos, hDv]
    rw [T1fun_zero_same_side (Or.inl ⟨hA, hB⟩), rF, ite_eq_left ⟨hA, hB⟩, hDv, sub_self,
      mul_zero, zero_div]
    have : F / (2 * F) = 1 / 2 := by field_simp [hFpos.ne']
    rw [this]
  · push Not at hB
    have hFv : negE wSq 1 v = 1 - ‖v‖ ^ 2 := max_eq_right (by unfold wSq; linarith)
    have hFv' : negE wSq 1 v' = 0 := max_eq_left (by unfold wSq; linarith)
    have hFeq : F = (1 - ‖v‖ ^ 2) / 2 := by dsimp only [F]; unfold pairF; rw [hFv, hFv']; ring
    have hDeq : D = (1 - ‖v‖ ^ 2) / 2 + hPhi (‖v'‖ ^ 2 - 1) := by
      dsimp only [D]; unfold pairD hPhi
      rw [hPhi_zero_in v hA, norm_zero, inner_zero_left, Cert2D.Phi0_normSq hθ0 v']
      unfold wSq
      rw [abs_of_neg (by linarith), abs_of_nonneg (by linarith)]
      have : 1 + (‖v'‖ ^ 2 - 1) = ‖v'‖ ^ 2 := by ring
      rw [this]; ring
    have hmaxB : max 0 (‖v'‖ ^ 2 - 1) = ‖v'‖ ^ 2 - 1 := max_eq_right (by linarith)
    unfold T1fun rF
    simp only [hA, not_lt.2 hB, and_false, ↓reduceIte, hmaxB, hFeq, hDeq]
    have hden : (1 - ‖v‖ ^ 2) + 2 * hPhi (‖v'‖ ^ 2 - 1) ≠ 0 := by linarith [hDpos, hDeq]
    have hden2 : (1 - ‖v‖ ^ 2) / 2 + hPhi (‖v'‖ ^ 2 - 1) ≠ 0 := by linarith [hDpos, hDeq]
    congr 1; congr 1
    · field_simp [hden, hden2]; ring
    · congr 1; field_simp [hden, hden2]
  · push Not at hA
    have hFv : negE wSq 1 v = 0 := max_eq_left (by unfold wSq; linarith)
    have hFv' : negE wSq 1 v' = 1 - ‖v'‖ ^ 2 := max_eq_right (by unfold wSq; linarith)
    have hFeq : F = (1 - ‖v'‖ ^ 2) / 2 := by dsimp only [F]; unfold pairF; rw [hFv, hFv']; ring
    have hDeq : D = (1 - ‖v'‖ ^ 2) / 2 + hPhi (‖v‖ ^ 2 - 1) := by
      dsimp only [D]; unfold pairD hPhi
      rw [hPhi_zero_in v' hB, norm_zero, inner_zero_right, Cert2D.Phi0_normSq hθ0 v]
      unfold wSq
      rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith)]
      have : 1 + (‖v‖ ^ 2 - 1) = ‖v‖ ^ 2 := by ring
      rw [this]; ring
    have hmaxA : max 0 (‖v‖ ^ 2 - 1) = ‖v‖ ^ 2 - 1 := max_eq_right (by linarith)
    unfold T1fun rF
    simp only [not_lt.2 hA, hB, false_and, ↓reduceIte, hmaxA, hFeq, hDeq]
    have hden : (1 - ‖v'‖ ^ 2) + 2 * hPhi (‖v‖ ^ 2 - 1) ≠ 0 := by linarith [hDpos, hDeq]
    have hden2 : (1 - ‖v'‖ ^ 2) / 2 + hPhi (‖v‖ ^ 2 - 1) ≠ 0 := by linarith [hDpos, hDeq]
    congr 1; congr 1
    · field_simp [hden, hden2]; ring
    · congr 1; field_simp [hden, hden2]
  · push Not at hA hB
    have hFv : negE wSq 1 v = 0 := max_eq_left (by unfold wSq; linarith)
    have hFv' : negE wSq 1 v' = 0 := max_eq_left (by unfold wSq; linarith)
    have hFeq : F = 0 := by dsimp only [F]; unfold pairF; rw [hFv, hFv']; ring
    rw [T1fun_zero_same_side (Or.inr ⟨hA, hB⟩), rF]
    simp only [not_lt.2 hA, not_lt.2 hB, and_self, ↓reduceIte, hFeq]
    ring

private lemma volume_annulus_le {r₀ δ : ℝ} (hr₀ : 0 ≤ r₀) (hδ : 0 ≤ δ) :
    (volume : Measure (Mom 2)) {v : Mom 2 | |‖v‖ ^ 2 - r₀| ≤ δ} ≤ ENNReal.ofReal (8 * δ) := by
  have h1 : (momMeasure 2) {v : Mom 2 | |‖v‖ ^ 2 - r₀| ≤ δ} =
      ENNReal.ofReal (∫ v : Mom 2, (if |‖v‖ ^ 2 - r₀| ≤ δ then (1 : ℝ) else 0) ∂momMeasure 2) := by
    have hmeas : MeasurableSet {v : Mom 2 | |‖v‖ ^ 2 - r₀| ≤ δ} :=
      measurableSet_le ((measurable_norm.pow_const 2).sub measurable_const).abs measurable_const
    have hsub : {v : Mom 2 | |‖v‖ ^ 2 - r₀| ≤ δ} ⊆ Metric.closedBall 0 (Real.sqrt (r₀ + δ)) := by
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖v‖ ^ 2 ≤ r₀ + δ := by linarith [(abs_le.1 (show |‖v‖ ^ 2 - r₀| ≤ δ from hv)).2]
      exact Real.le_sqrt_of_sq_le hsq
    have hfin : (momMeasure 2) {v : Mom 2 | |‖v‖ ^ 2 - r₀| ≤ δ} < ⊤ :=
      lt_of_le_of_lt (measure_mono hsub) (isCompact_closedBall (0 : Mom 2) _).measure_lt_top
    have heq : (fun v : Mom 2 => if |‖v‖ ^ 2 - r₀| ≤ δ then (1 : ℝ) else 0) =
        ({v : Mom 2 | |‖v‖ ^ 2 - r₀| ≤ δ}).indicator (fun _ => (1 : ℝ)) := by
      ext v; by_cases h : |‖v‖ ^ 2 - r₀| ≤ δ <;> simp [h]
    rw [heq, integral_indicator_const _ hmeas, smul_eq_mul, mul_one, Measure.real,
      ENNReal.ofReal_toReal hfin.ne]
  have hvol : (volume : Measure (Mom 2)) {v : Mom 2 | |‖v‖ ^ 2 - r₀| ≤ δ} =
      ENNReal.ofReal ((2 * Real.pi) ^ 2) * (momMeasure 2) {v : Mom 2 | |‖v‖ ^ 2 - r₀| ≤ δ} := by
    unfold momMeasure
    rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  rw [hvol, h1, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [radial_integral (fun r => if |r ^ 2 - r₀| ≤ δ then (1 : ℝ) else 0)]
  set a := Real.sqrt (max 0 (r₀ - δ))
  set b := Real.sqrt (r₀ + δ)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hab : a ≤ b := Real.sqrt_le_sqrt (max_le (by linarith) (by linarith))
  have hsub_r : ∀ r : ℝ, 0 < r → (if |r ^ 2 - r₀| ≤ δ then (1 : ℝ) else 0) ≤
      (if r ∈ Set.Icc a b then (1 : ℝ) else 0) := by
    intro r hr
    by_cases h : |r ^ 2 - r₀| ≤ δ
    · rw [ite_eq_left h]
      have hmem : r ∈ Set.Icc a b := by
        constructor
        · refine Real.sqrt_le_iff.2 ⟨hr.le, ?_⟩
          exact max_le (sq_nonneg r) (by linarith [(abs_le.1 h).1])
        · exact Real.le_sqrt_of_sq_le (by linarith [(abs_le.1 h).2])
      rw [ite_eq_left hmem]
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  have hint_rhs : IntegrableOn (fun r : ℝ => r * (if r ∈ Set.Icc a b then (1 : ℝ) else 0)) (Set.Ioi 0) volume := by
    have heq : (fun r : ℝ => r * (if r ∈ Set.Icc a b then (1 : ℝ) else 0)) =
        (Set.Icc a b).indicator (fun r => r) := by
      ext r; by_cases h : r ∈ Set.Icc a b <;> simp [h]
    rw [heq]
    exact ((integrable_indicator_iff measurableSet_Icc).2 continuous_id.integrableOn_Icc).integrableOn
  have hint_lhs : IntegrableOn (fun r : ℝ => r * (if |r ^ 2 - r₀| ≤ δ then (1 : ℝ) else 0)) (Set.Ioi 0) volume := by
    refine hint_rhs.mono' ?_ ?_
    · exact (measurable_id.mul (Measurable.ite
        (measurableSet_le ((measurable_id.pow_const 2).sub measurable_const).abs measurable_const)
        measurable_const measurable_const)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      rw [Real.norm_of_nonneg (mul_nonneg hr0.le (by split_ifs <;> norm_num))]
      exact mul_le_mul_of_nonneg_left (hsub_r r hr0) hr0.le
  have hle_int : ∫ r in Set.Ioi (0 : ℝ), r * (if |r ^ 2 - r₀| ≤ δ then (1 : ℝ) else 0) ≤
      ∫ r in Set.Icc a b, r := by
    calc ∫ r in Set.Ioi (0 : ℝ), r * (if |r ^ 2 - r₀| ≤ δ then (1 : ℝ) else 0)
        ≤ ∫ r in Set.Ioi (0 : ℝ), r * (if r ∈ Set.Icc a b then (1 : ℝ) else 0) :=
          setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun r hr =>
            mul_le_mul_of_nonneg_left (hsub_r r hr) (le_of_lt hr)
      _ = ∫ r in Set.Ioi (0 : ℝ) ∩ Set.Icc a b, r := by
          have heq : (fun r : ℝ => r * (if r ∈ Set.Icc a b then (1 : ℝ) else 0)) =
              (Set.Icc a b).indicator (fun r => r) := by ext r; by_cases h : r ∈ Set.Icc a b <;> simp [h]
          rw [heq, setIntegral_indicator measurableSet_Icc]
      _ ≤ ∫ r in Set.Icc a b, r :=
          setIntegral_mono_set continuous_id.integrableOn_Icc
            (ae_restrict_of_forall_mem measurableSet_Icc fun r hr => ha0.trans hr.1)
            Set.inter_subset_right.eventuallyLE
  have hval_ab : ∫ r in Set.Icc a b, r = (b ^ 2 - a ^ 2) / 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      integral_id]
  have hba : (b ^ 2 - a ^ 2) / 2 ≤ δ := by
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (le_max_left 0 (r₀ - δ))]
    linarith [le_max_right 0 (r₀ - δ)]
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have heq : (2 * Real.pi) ^ 2 * (1 / (2 * Real.pi) *
      ∫ r in Set.Ioi (0 : ℝ), r * (if |r ^ 2 - r₀| ≤ δ then (1 : ℝ) else 0)) =
      2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r * (if |r ^ 2 - r₀| ≤ δ then (1 : ℝ) else 0) := by
    field_simp [hpi0.ne']
  rw [heq]
  have h1' : ∫ r in Set.Ioi (0 : ℝ), r * (if |r ^ 2 - r₀| ≤ δ then (1 : ℝ) else 0) ≤ δ := by linarith
  have h2' := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ 2 * Real.pi)
  nlinarith

private lemma lintegral_abs_beta0_closedBall_le {K : Mom 2} (hK : K ≠ 0) {R : ℝ} (hR : 10 ≤ R)
    (hKR : ‖K‖ ≤ R / 2) :
    ∫⁻ v in Metric.closedBall (0 : Mom 2) R, ENNReal.ofReal |beta0 Cert2D.theta1 K v| ≤
      ENNReal.ofReal (600000 * R ^ 5 * min (‖K‖ ^ 2) 1) := by
  set k := ‖K‖
  have hk : 0 < k := norm_pos_iff.mpr hK
  have hθ0 : (0 : ℝ) ≤ Cert2D.theta1 := by norm_num [Cert2D.theta1]
  have hM0_le : ∀ v : Mom 2,
      |2 * pairB Cert2D.theta1 wSq v (v + K) - pairG (Phi0 Cert2D.theta1) v (v + K)| ≤ 25 * k ^ 2 := by
    intro v
    have hdiff : ‖Phi0 Cert2D.theta1 v - Phi0 Cert2D.theta1 (v + K)‖ ≤ 4 * k := by
      rw [Phi0_rho, Phi0_rho, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : ‖(v - rho v) - (v + K - rho (v + K))‖ ≤ 6 * k := by
        have heq : (v - rho v) - (v + K - rho (v + K)) = -K + (rho (v + K) - rho v) := by abel
        rw [heq]
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg]
        have hlip := norm_rho_sub_le (v + K) v
        rw [add_sub_cancel_left] at hlip
        linarith
      have hsq : Real.sqrt (Cert2D.theta1 / 2) ≤ 2 / 3 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num [Cert2D.theta1]
      nlinarith [norm_nonneg ((v - rho v) - (v + K - rho (v + K)))]
    have hG : pairG (Phi0 Cert2D.theta1) v (v + K) ≤ 8 * k ^ 2 := by
      unfold pairG
      have := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
      linarith
    have hB : 2 * pairB Cert2D.theta1 wSq v (v + K) = Cert2D.theta1 / 4 * k ^ 2 := by
      unfold pairB wSq; rw [show v - (v + K) = -K by abel, norm_neg]; ring
    rw [hB, abs_le]
    have hG0 : 0 ≤ pairG (Phi0 Cert2D.theta1) v (v + K) := by unfold pairG; positivity
    have hθ : Cert2D.theta1 = 0.535 := rfl
    rw [hθ] at hG hG0 ⊢; constructor <;> nlinarith
  -- Pointwise bound on `|beta0|` (for `‖v‖ ≠ 1`)
  have hpt : ∀ v : Mom 2, ‖v‖ ≠ 1 →
      |beta0 Cert2D.theta1 K v| ≤
        T1fun (‖v‖ ^ 2) (‖v + K‖ ^ 2) +
        (if ‖v‖ ^ 2 < 1 ∨ ‖v + K‖ ^ 2 < 1 then 13 * k ^ 2 else 0) +
        4000 * k ^ 4 * (1 / (|‖v‖ ^ 2 - 1| + |‖v + K‖ ^ 2 - 1|)) := by
    intro v hv1
    have hEpos : 0 < |‖v‖ ^ 2 - 1| + |‖v + K‖ ^ 2 - 1| := by
      have hne : ‖v‖ ^ 2 - 1 ≠ 0 := fun h => hv1 ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith))
      linarith [abs_pos.2 hne, abs_nonneg (‖v + K‖ ^ 2 - 1)]
    have hD_lo : 0.020 * (|‖v‖ ^ 2 - 1| + |‖v + K‖ ^ 2 - 1|) ≤ pairD wSq 1 (Phi0 Cert2D.theta1) v (v + K) :=
      Cert2D.lemma_5_5.2 v (v + K)
    have hDpos : 0 < pairD wSq 1 (Phi0 Cert2D.theta1) v (v + K) := lt_of_lt_of_le (by linarith) hD_lo
    have h3 := pairBeta_three_terms v (v + K) (pairB Cert2D.theta1 wSq v (v + K)) hDpos
    have hbeta : beta0 Cert2D.theta1 K v =
        T1fun (‖v‖ ^ 2) (‖v + K‖ ^ 2) -
        rF (‖v‖ ^ 2) (‖v + K‖ ^ 2) * (2 * pairB Cert2D.theta1 wSq v (v + K) - pairG (Phi0 Cert2D.theta1) v (v + K)) -
        (2 * pairB Cert2D.theta1 wSq v (v + K) - pairG (Phi0 Cert2D.theta1) v (v + K)) ^ 2 /
          (8 * pairD wSq 1 (Phi0 Cert2D.theta1) v (v + K)) := by
      unfold beta0 pairBeta; rw [← h3]; ring_nf
    rw [hbeta]
    set M := 2 * pairB Cert2D.theta1 wSq v (v + K) - pairG (Phi0 Cert2D.theta1) v (v + K)
    have h1 : |T1fun (‖v‖ ^ 2) (‖v + K‖ ^ 2)| = T1fun (‖v‖ ^ 2) (‖v + K‖ ^ 2) :=
      abs_of_nonneg (T1fun_nonneg_le _ _).1
    have h2 : |rF (‖v‖ ^ 2) (‖v + K‖ ^ 2) * M| ≤ if ‖v‖ ^ 2 < 1 ∨ ‖v + K‖ ^ 2 < 1 then 13 * k ^ 2 else 0 := by
      by_cases h : ‖v‖ ^ 2 < 1 ∨ ‖v + K‖ ^ 2 < 1
      · rw [ite_eq_left h, abs_mul, abs_of_nonneg (rF_nonneg_le _ _).1]
        have hM_bd : |M| ≤ 25 * k ^ 2 := hM0_le v
        have := mul_le_mul (rF_nonneg_le (‖v‖ ^ 2) (‖v + K‖ ^ 2)).2 hM_bd (abs_nonneg M) (by norm_num)
        linarith [sq_nonneg k]
      · rw [ite_eq_right h]
        push Not at h
        have hr0 : rF (‖v‖ ^ 2) (‖v + K‖ ^ 2) = 0 := by
          unfold rF
          rw [ite_eq_right (fun h' => not_lt.2 h.1 h'.1), ite_eq_right (not_lt.2 h.1), ite_eq_right (not_lt.2 h.2)]
        rw [hr0, zero_mul, abs_zero]
    have h3' : |M ^ 2 / (8 * pairD wSq 1 (Phi0 Cert2D.theta1) v (v + K))| ≤
        4000 * k ^ 4 * (1 / (|‖v‖ ^ 2 - 1| + |‖v + K‖ ^ 2 - 1|)) := by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg M) (by linarith))]
      have hM2 : M ^ 2 ≤ 625 * k ^ 4 := by
        have := pow_le_pow_left₀ (abs_nonneg M) (hM0_le v) 2
        rw [sq_abs] at this; linarith
      rw [mul_one_div, div_le_div_iff₀ (by linarith) hEpos]
      nlinarith [sq_nonneg k]
    have htri : |T1fun (‖v‖ ^ 2) (‖v + K‖ ^ 2) - rF (‖v‖ ^ 2) (‖v + K‖ ^ 2) * M -
        M ^ 2 / (8 * pairD wSq 1 (Phi0 Cert2D.theta1) v (v + K))| ≤
        |T1fun (‖v‖ ^ 2) (‖v + K‖ ^ 2)| + |rF (‖v‖ ^ 2) (‖v + K‖ ^ 2) * M| +
        |M ^ 2 / (8 * pairD wSq 1 (Phi0 Cert2D.theta1) v (v + K))| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    linarith
  -- Bound each of the 3 lintegrals over `closedBall 0 R`
  have hae : ∀ᵐ v ∂(volume.restrict (Metric.closedBall (0 : Mom 2) R)),
      ENNReal.ofReal |beta0 Cert2D.theta1 K v| ≤
      ENNReal.ofReal (T1fun (‖v‖ ^ 2) (‖v + K‖ ^ 2)) +
      ENNReal.ofReal (if ‖v‖ ^ 2 < 1 ∨ ‖v + K‖ ^ 2 < 1 then 13 * k ^ 2 else 0) +
      ENNReal.ofReal (4000 * k ^ 4 * (1 / (|‖v‖ ^ 2 - 1| + |‖v + K‖ ^ 2 - 1|))) := by
    have hne : ∀ᵐ v : Mom 2, ‖v‖ ≠ 1 := by
      rw [ae_iff]
      have : {v : Mom 2 | ¬ ‖v‖ ≠ 1} = Metric.sphere (0 : Mom 2) 1 := by ext v; simp
      rw [this]; exact Measure.addHaar_sphere volume 0 1
    filter_upwards [ae_restrict_of_ae hne] with v hv
    refine (ENNReal.ofReal_le_ofReal (hpt v hv)).trans ?_
    rw [ENNReal.ofReal_add (add_nonneg (T1fun_nonneg_le _ _).1 (by split_ifs <;> positivity)) (by positivity),
      ENNReal.ofReal_add (T1fun_nonneg_le _ _).1 (by split_ifs <;> positivity)]
  have hI1 : ∫⁻ v in Metric.closedBall (0 : Mom 2) R, ENNReal.ofReal (T1fun (‖v‖ ^ 2) (‖v + K‖ ^ 2)) ≤
      ENNReal.ofReal (500 * R ^ 2 * min (k ^ 2) 1) := by
    rcases le_total k 1 with hk1 | hk1
    · rw [min_eq_left (by nlinarith : k ^ 2 ≤ 1)]
      have hpt1 : ∀ v : Mom 2, T1fun (‖v‖ ^ 2) (‖v + K‖ ^ 2) ≤
          if |‖v‖ ^ 2 - 1| ≤ 8 * k then 4 * k else 0 := by
        intro v
        by_cases hsame : (‖v‖ ^ 2 < 1 ∧ ‖v + K‖ ^ 2 < 1) ∨ (1 ≤ ‖v‖ ^ 2 ∧ 1 ≤ ‖v + K‖ ^ 2)
        · rw [T1fun_zero_same_side hsame]; split_ifs <;> positivity
        · have hmix : (‖v‖ ^ 2 < 1 ∧ 1 ≤ ‖v + K‖ ^ 2) ∨ (1 ≤ ‖v‖ ^ 2 ∧ ‖v + K‖ ^ 2 < 1) := by
            by_cases hA : ‖v‖ ^ 2 < 1 <;> by_cases hB : ‖v + K‖ ^ 2 < 1
            · exact absurd (Or.inl ⟨hA, hB⟩) hsame
            · exact Or.inl ⟨hA, not_lt.1 hB⟩
            · exact Or.inr ⟨not_lt.1 hA, hB⟩
            · exact absurd (Or.inr ⟨not_lt.1 hA, not_lt.1 hB⟩) hsame
          have hv2 : ‖v‖ ≤ 2 := by
            rcases hmix with ⟨hA, _⟩ | ⟨_, hB⟩
            · nlinarith [norm_nonneg v]
            · have : ‖v + K‖ ≤ 1 := by nlinarith [norm_nonneg (v + K)]
              have := norm_sub_le (v + K) K; rw [add_sub_cancel_right] at this; linarith
          have hdiff : |‖v + K‖ ^ 2 - ‖v‖ ^ 2| ≤ 5 * k := by
            rw [norm_add_sq_real]
            have hin := abs_real_inner_le_norm v K
            have : |2 * inner ℝ v K + k ^ 2| ≤ 2 * (‖v‖ * k) + k ^ 2 :=
              (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_pos two_pos]; linarith)
                (by rw [abs_of_nonneg (sq_nonneg k)]))
            rw [show ‖v‖ ^ 2 + 2 * inner ℝ v K + k ^ 2 - ‖v‖ ^ 2 = 2 * inner ℝ v K + k ^ 2 by ring]
            nlinarith
          have hv1 : |‖v‖ ^ 2 - 1| ≤ 8 * k := by
            rcases hmix with ⟨hA, hB⟩ | ⟨hA, hB⟩
            · rw [abs_of_neg (by linarith)]; linarith [(abs_le.1 hdiff).2]
            · rw [abs_of_nonneg (by linarith)]; linarith [(abs_le.1 hdiff).1]
          rw [ite_eq_left hv1]
          refine (T1fun_nonneg_le _ _).2.trans ?_
          rcases hmix with ⟨hA, hB⟩ | ⟨hA, hB⟩
          · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; linarith [(abs_le.1 hv1).1]
          · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; linarith [(abs_le.1 hdiff).1]
      have hmeas : MeasurableSet {v : Mom 2 | |‖v‖ ^ 2 - 1| ≤ 8 * k} :=
        measurableSet_le ((measurable_norm.pow_const 2).sub measurable_const).abs measurable_const
      calc ∫⁻ v in Metric.closedBall (0 : Mom 2) R, ENNReal.ofReal (T1fun (‖v‖ ^ 2) (‖v + K‖ ^ 2))
          ≤ ∫⁻ v : Mom 2, ({v : Mom 2 | |‖v‖ ^ 2 - 1| ≤ 8 * k}).indicator (fun _ => ENNReal.ofReal (4 * k)) v := by
            refine (lintegral_mono_set (Set.subset_univ _)).trans ?_
            rw [Measure.restrict_univ]
            refine lintegral_mono fun v => (ENNReal.ofReal_le_ofReal (hpt1 v)).trans ?_
            by_cases h : |‖v‖ ^ 2 - 1| ≤ 8 * k <;> simp [h]
        _ = ENNReal.ofReal (4 * k) * volume {v : Mom 2 | |‖v‖ ^ 2 - 1| ≤ 8 * k} := lintegral_indicator_const hmeas _
        _ ≤ ENNReal.ofReal (4 * k) * ENNReal.ofReal (8 * (8 * k)) :=
            mul_le_mul_right (volume_annulus_le zero_le_one (by positivity)) _
        _ = ENNReal.ofReal (256 * k ^ 2) := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal (500 * R ^ 2 * k ^ 2) := ENNReal.ofReal_le_ofReal (by
            have hR1 : 1 ≤ R ^ 2 := by nlinarith
            nlinarith [sq_nonneg k])
    · rw [min_eq_right (by nlinarith : 1 ≤ k ^ 2), mul_one]
      have hpt1 : ∀ v : Mom 2, T1fun (‖v‖ ^ 2) (‖v + K‖ ^ 2) ≤ 1 / 2 := fun v =>
        (T1fun_nonneg_le _ _).2.trans (by
          have h1 : max 0 (1 - ‖v‖ ^ 2) ≤ 1 := max_le zero_le_one (by linarith [sq_nonneg ‖v‖])
          have h2 : max 0 (1 - ‖v + K‖ ^ 2) ≤ 1 := max_le zero_le_one (by linarith [sq_nonneg ‖v + K‖])
          linarith)
      calc ∫⁻ v in Metric.closedBall (0 : Mom 2) R, ENNReal.ofReal (T1fun (‖v‖ ^ 2) (‖v + K‖ ^ 2))
          ≤ ∫⁻ _v in Metric.closedBall (0 : Mom 2) R, ENNReal.ofReal (1 / 2) :=
            setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun v _ => ENNReal.ofReal_le_ofReal (hpt1 v)
        _ = ENNReal.ofReal (1 / 2) * volume (Metric.closedBall (0 : Mom 2) R) := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (8 * R ^ 2) := by
            have hsub : Metric.closedBall (0 : Mom 2) R ⊆ {v : Mom 2 | |‖v‖ ^ 2 - 0| ≤ R ^ 2} := by
              intro v hv; rw [Metric.mem_closedBall, dist_zero_right] at hv
              simp only [Set.mem_ofPred_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖v‖)]
              exact pow_le_pow_left₀ (norm_nonneg _) hv 2
            exact mul_le_mul_right ((measure_mono hsub).trans (volume_annulus_le le_rfl (sq_nonneg R))) _
        _ = ENNReal.ofReal (4 * R ^ 2) := by rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
        _ ≤ ENNReal.ofReal (500 * R ^ 2) := ENNReal.ofReal_le_ofReal (by nlinarith)
  have hI2 : ∫⁻ v in Metric.closedBall (0 : Mom 2) R,
      ENNReal.ofReal (if ‖v‖ ^ 2 < 1 ∨ ‖v + K‖ ^ 2 < 1 then 13 * k ^ 2 else 0) ≤
      ENNReal.ofReal (300 * R ^ 2 * min (k ^ 2) 1) := by
    have hvol1 : (volume : Measure (Mom 2)) (Metric.closedBall (0 : Mom 2) 1) ≤ ENNReal.ofReal 8 := by
      have hsub : Metric.closedBall (0 : Mom 2) 1 ⊆ {v : Mom 2 | |‖v‖ ^ 2 - 0| ≤ 1} := by
        intro v hv; rw [Metric.mem_closedBall, dist_zero_right] at hv
        simp only [Set.mem_ofPred_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖v‖)]
        nlinarith [norm_nonneg v]
      exact (measure_mono hsub).trans (by simpa using volume_annulus_le (r₀ := 0) (δ := 1) le_rfl zero_le_one)
    set U : Set (Mom 2) := Metric.closedBall 0 1 ∪ Metric.closedBall (-K) 1
    have hU_meas : MeasurableSet U := Metric.isClosed_closedBall.measurableSet.union Metric.isClosed_closedBall.measurableSet
    have hU_vol : volume U ≤ ENNReal.ofReal 16 := by
      have htr : volume (Metric.closedBall (-K) 1) = volume (Metric.closedBall (0 : Mom 2) 1) := by
        have hpre : (fun v : Mom 2 => -K + v) ⁻¹' Metric.closedBall (-K) 1 = Metric.closedBall 0 1 := by
          ext v; simp [Metric.mem_closedBall, dist_eq_norm]
        rw [← hpre, measure_preimage_add]
      calc volume U ≤ volume (Metric.closedBall (0 : Mom 2) 1) + volume (Metric.closedBall (-K) 1) := measure_union_le _ _
        _ ≤ ENNReal.ofReal 8 + ENNReal.ofReal 8 := by rw [htr]; exact add_le_add hvol1 hvol1
        _ = ENNReal.ofReal 16 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    calc ∫⁻ v in Metric.closedBall (0 : Mom 2) R, ENNReal.ofReal (if ‖v‖ ^ 2 < 1 ∨ ‖v + K‖ ^ 2 < 1 then 13 * k ^ 2 else 0)
        ≤ ∫⁻ v : Mom 2, U.indicator (fun _ => ENNReal.ofReal (13 * k ^ 2)) v := by
          refine (lintegral_mono_set (Set.subset_univ _)).trans ?_
          rw [Measure.restrict_univ]
          refine lintegral_mono fun v => ?_
          by_cases h : ‖v‖ ^ 2 < 1 ∨ ‖v + K‖ ^ 2 < 1
          · have hvU : v ∈ U := by
              rcases h with h1 | h2
              · exact Or.inl (by rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg v])
              · exact Or.inr (by rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]; nlinarith [norm_nonneg (v + K)])
            rw [ite_eq_left h, Set.indicator_of_mem hvU]
          · rw [ite_eq_right h, ENNReal.ofReal_zero]; exact bot_le
      _ = ENNReal.ofReal (13 * k ^ 2) * volume U := lintegral_indicator_const hU_meas _
      _ ≤ ENNReal.ofReal (13 * k ^ 2) * ENNReal.ofReal 16 := mul_le_mul_right hU_vol _
      _ = ENNReal.ofReal (208 * k ^ 2) := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (300 * R ^ 2 * min (k ^ 2) 1) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rcases le_total k 1 with hk1 | hk1
          · rw [min_eq_left (by nlinarith : k ^ 2 ≤ 1)]
            have hR1 : 1 ≤ R ^ 2 := by nlinarith
            nlinarith [sq_nonneg k]
          · rw [min_eq_right (by nlinarith : 1 ≤ k ^ 2), mul_one]
            have : k ^ 2 ≤ (R / 2) ^ 2 := pow_le_pow_left₀ hk.le hKR 2
            nlinarith
  have hI3 : ∫⁻ v in Metric.closedBall (0 : Mom 2) R,
      ENNReal.ofReal (4000 * k ^ 4 * (1 / (|‖v‖ ^ 2 - 1| + |‖v + K‖ ^ 2 - 1|))) ≤
      ENNReal.ofReal (500000 * R ^ 5 * min (k ^ 2) 1) := by
    have heq : (fun v : Mom 2 => ENNReal.ofReal (4000 * k ^ 4 * (1 / (|‖v‖ ^ 2 - 1| + |‖v + K‖ ^ 2 - 1|)))) =
        fun v => ENNReal.ofReal (4000 * k ^ 4) * ENNReal.ofReal (1 / (|‖v‖ ^ 2 - 1| + |‖v + K‖ ^ 2 - 1|)) :=
      funext fun v => ENNReal.ofReal_mul (by positivity)
    rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (lintegral_inv_E0_le hK (by linarith)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsqrt : Real.sqrt ((R + k / 2) / k) ≤ 2 * Real.sqrt R / Real.sqrt k := by
      rw [Real.sqrt_div (by linarith)]
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg k)
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith⟩
    have h1 : 4000 * k ^ 4 * (64 * Real.sqrt ((R + k / 2) / k)) ≤ 512000 * Real.sqrt R * (k ^ 3 * Real.sqrt k) := by
      have := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 4000 * k ^ 4 * 64)
      have heq1 : 4000 * k ^ 4 * 64 * (2 * Real.sqrt R / Real.sqrt k) =
          512000 * Real.sqrt R * (k ^ 3 * Real.sqrt k) := by
        have hsq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
        have hne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
        field_simp [hne]; nlinarith [hsq]
      linarith
    have hsqR : Real.sqrt R ≤ R := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    rcases le_total k 1 with hk1 | hk1
    · rw [min_eq_left (by nlinarith : k ^ 2 ≤ 1)]
      have hsqk : Real.sqrt k ≤ 1 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
      have hk3 : k ^ 3 * Real.sqrt k ≤ k ^ 2 := by
        have h1' : k ^ 3 ≤ k ^ 2 := by nlinarith [sq_nonneg k]
        have h2' : k ^ 3 * Real.sqrt k ≤ k ^ 3 * 1 := mul_le_mul_of_nonneg_left hsqk (pow_nonneg hk.le 3)
        linarith
      have h2 : 512000 * Real.sqrt R * (k ^ 3 * Real.sqrt k) ≤ 512000 * R * k ^ 2 := by
        have := mul_le_mul hsqR hk3 (by positivity) (by linarith)
        linarith
      have hR5 : 512000 * R ≤ 500000 * R ^ 5 := by
        have hR2 : 100 ≤ R ^ 2 := by nlinarith
        have hR4 : 10000 ≤ R ^ 4 := by nlinarith
        nlinarith
      nlinarith [sq_nonneg k]
    · rw [min_eq_right (by nlinarith : 1 ≤ k ^ 2), mul_one]
      have hsqk : Real.sqrt k ≤ k := by rw [Real.sqrt_le_left hk.le]; nlinarith
      have hk4 : k ^ 3 * Real.sqrt k ≤ (R / 2) ^ 4 := by
        have h1' : k ^ 3 * Real.sqrt k ≤ k ^ 4 := by nlinarith [pow_nonneg hk.le 3]
        exact h1'.trans (pow_le_pow_left₀ hk.le hKR 4)
      have h2 : 512000 * Real.sqrt R * (k ^ 3 * Real.sqrt k) ≤ 512000 * R * (R / 2) ^ 4 := by
        have := mul_le_mul hsqR hk4 (by positivity) (by linarith)
        linarith
      have h3 : 512000 * R * (R / 2) ^ 4 = 32000 * R ^ 5 := by ring
      have hR5 : 0 ≤ R ^ 5 := by positivity
      linarith
  have hT1_meas : Measurable fun v : Mom 2 => T1fun (‖v‖ ^ 2) (‖v + K‖ ^ 2) := by
    have hhPhi_meas : Measurable hPhi := by
      unfold hPhi Cert2D.gF
      exact (measurable_id.div_const 2).sub
        (measurable_const.mul ((measurable_const.add measurable_id).mul
          ((Cert2D.measurable_hh.comp (measurable_const.add measurable_id)).pow_const 2)))
    have hA : Measurable fun v : Mom 2 => ‖v‖ ^ 2 := measurable_norm.pow_const 2
    have hB : Measurable fun v : Mom 2 => ‖v + K‖ ^ 2 := (measurable_id.add_const K).norm.pow_const 2
    unfold T1fun
    refine Measurable.ite (measurableSet_lt hA measurable_const) ?_
      (Measurable.ite (measurableSet_lt hB measurable_const) ?_ measurable_const)
    · have hy : Measurable fun v : Mom 2 => hPhi (max 0 (‖v + K‖ ^ 2 - 1)) :=
        hhPhi_meas.comp (measurable_const.max (hB.sub measurable_const))
      exact ((measurable_const.sub hA).mul hy).div (((measurable_const.sub hA).add (hy.const_mul 2)).const_mul 2)
    · have hy : Measurable fun v : Mom 2 => hPhi (max 0 (‖v‖ ^ 2 - 1)) :=
        hhPhi_meas.comp (measurable_const.max (hA.sub measurable_const))
      exact ((measurable_const.sub hB).mul hy).div (((measurable_const.sub hB).add (hy.const_mul 2)).const_mul 2)
  calc ∫⁻ v in Metric.closedBall (0 : Mom 2) R, ENNReal.ofReal |beta0 Cert2D.theta1 K v|
      ≤ ∫⁻ v in Metric.closedBall (0 : Mom 2) R,
          (ENNReal.ofReal (T1fun (‖v‖ ^ 2) (‖v + K‖ ^ 2)) +
           ENNReal.ofReal (if ‖v‖ ^ 2 < 1 ∨ ‖v + K‖ ^ 2 < 1 then 13 * k ^ 2 else 0) +
           ENNReal.ofReal (4000 * k ^ 4 * (1 / (|‖v‖ ^ 2 - 1| + |‖v + K‖ ^ 2 - 1|)))) := lintegral_mono_ae hae
    _ = (∫⁻ v in Metric.closedBall (0 : Mom 2) R, ENNReal.ofReal (T1fun (‖v‖ ^ 2) (‖v + K‖ ^ 2))) +
        (∫⁻ v in Metric.closedBall (0 : Mom 2) R, ENNReal.ofReal (if ‖v‖ ^ 2 < 1 ∨ ‖v + K‖ ^ 2 < 1 then 13 * k ^ 2 else 0)) +
        (∫⁻ v in Metric.closedBall (0 : Mom 2) R, ENNReal.ofReal (4000 * k ^ 4 * (1 / (|‖v‖ ^ 2 - 1| + |‖v + K‖ ^ 2 - 1|)))) := by
          rw [lintegral_add_left', lintegral_add_left']
          · exact (ENNReal.measurable_ofReal.comp hT1_meas).aemeasurable
          · exact ((ENNReal.measurable_ofReal.comp hT1_meas).add (ENNReal.measurable_ofReal.comp (Measurable.ite
              ((measurableSet_lt (measurable_norm.pow_const 2) measurable_const).union
                (measurableSet_lt ((measurable_id.add_const K).norm.pow_const 2) measurable_const))
              measurable_const measurable_const))).aemeasurable
    _ ≤ ENNReal.ofReal (500 * R ^ 2 * min (k ^ 2) 1) + ENNReal.ofReal (300 * R ^ 2 * min (k ^ 2) 1) +
        ENNReal.ofReal (500000 * R ^ 5 * min (k ^ 2) 1) := add_le_add (add_le_add hI1 hI2) hI3
    _ ≤ ENNReal.ofReal (600000 * R ^ 5 * min (k ^ 2) 1) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hm0 : 0 ≤ min (k ^ 2) 1 := le_min (sq_nonneg k) zero_le_one
        have hR25 : R ^ 2 ≤ R ^ 5 := by
          have h1 : 1 ≤ R ^ 2 := by nlinarith
          have h2 : 1 ≤ R ^ 3 := by nlinarith
          nlinarith
        nlinarith

/-- Product-of-1D change of variables for `Tmap` on `[-U, U]²`. -/
private lemma fT_strictMonoOn {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η U : ℝ} (hμ : 0 < μ)
    (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (_hU0 : 0 ≤ U) (hηU : η * U ≤ 1 / 2) :
    StrictMonoOn (fT n₀ s₀ μ) (Set.Icc (-U) U) := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have hdiff : ∀ x ∈ Set.Icc (-U) U, HasDerivAt (fT n₀ s₀ μ) (fT' n₀ s₀ μ x) x := fun x hx =>
    hasDerivAt_fT hn hs hμ hη ((mul_le_mul_of_nonneg_left (abs_le.2 hx) hη0).trans hηU)
  refine strictMonoOn_of_deriv_pos (convex_Icc (-U) U)
    (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have hxmem : x ∈ Set.Icc (-U) U := interior_subset hx
  rw [(hdiff x hxmem).deriv]
  have hxη : η * |x| ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (abs_le.2 hxmem) hη0).trans hηU
  have h1 := (abs_le.1 (abs_fT'_sub_one_le hn hs hμ hη hxη)).1
  have h2 : η ^ 2 * x ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (mul_nonneg hη0 (abs_nonneg x)) hxη 2
    rw [mul_pow, sq_abs] at this; linarith
  linarith

private lemma lintegral_comp_Tmap_box {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η U : ℝ}
    (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hU0 : 0 ≤ U) (hηU : η * U ≤ 1 / 2)
    (g : Mom 2 → ℝ≥0∞) (hg : Measurable g) :
    let e : (ℝ × ℝ) ≃ᵐ Mom 2 :=
      ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm).trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
    let B : Set (Mom 2) := e '' (Set.Icc (-U) U ×ˢ Set.Icc (-U) U)
    ∫⁻ v in Tmap n₀ s₀ μ '' B, g v =
      ∫⁻ x in B, ENNReal.ofReal (fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1)) * g (Tmap n₀ s₀ μ x) := by
  intro e B
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have hmp : MeasurePreserving e ((volume : Measure ℝ).prod volume) (volume : Measure (Mom 2)) :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hinj : Set.InjOn (fT n₀ s₀ μ) (Set.Icc (-U) U) :=
    (fT_strictMonoOn hn hs hμ hη hU0 hηU).injOn
  have hder : ∀ x ∈ Set.Icc (-U) U, HasDerivWithinAt (fT n₀ s₀ μ) (fT' n₀ s₀ μ x) (Set.Icc (-U) U) x :=
    fun x hx => (hasDerivAt_fT hn hs hμ hη ((mul_le_mul_of_nonneg_left (abs_le.2 hx) hη0).trans hηU)).hasDerivWithinAt
  have hf'_pos : ∀ x ∈ Set.Icc (-U) U, 0 ≤ fT' n₀ s₀ μ x := by
    intro x hx
    have hxη : η * |x| ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (abs_le.2 hx) hη0).trans hηU
    have h1 := (abs_le.1 (abs_fT'_sub_one_le hn hs hμ hη hxη)).1
    have h2 : η ^ 2 * x ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (mul_nonneg hη0 (abs_nonneg x)) hxη 2
      rw [mul_pow, sq_abs] at this; linarith
    linarith
  have hT_pre : e ⁻¹' (Tmap n₀ s₀ μ '' B) = (fT n₀ s₀ μ '' Set.Icc (-U) U) ×ˢ (fT n₀ s₀ μ '' Set.Icc (-U) U) := by
    ext ⟨v₀, v₁⟩
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_prod, B]
    constructor
    · rintro ⟨x, ⟨⟨x₀, x₁⟩, ⟨hx₀, hx₁⟩, rfl⟩, hTx⟩
      have h0 : fT n₀ s₀ μ x₀ = v₀ := by
        have := congrArg (fun p : Mom 2 => p 0) hTx
        simpa [Tmap, e] using this
      have h1 : fT n₀ s₀ μ x₁ = v₁ := by
        have := congrArg (fun p : Mom 2 => p 1) hTx
        simpa [Tmap, e] using this
      exact ⟨⟨x₀, hx₀, h0⟩, ⟨x₁, hx₁, h1⟩⟩
    · rintro ⟨⟨x₀, hx₀, rfl⟩, ⟨x₁, hx₁, rfl⟩⟩
      refine ⟨e (x₀, x₁), ⟨(x₀, x₁), ⟨hx₀, hx₁⟩, rfl⟩, ?_⟩
      refine PiLp.ext fun a => ?_
      fin_cases a <;> simp [Tmap, e]
  have hB_pre : e ⁻¹' B = Set.Icc (-U) U ×ˢ Set.Icc (-U) U := by
    ext z; simp [B]
  rw [← hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding g (Tmap n₀ s₀ μ '' B), hT_pre,
    ← hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding _ B, hB_pre]
  rw [← Measure.prod_restrict, ← Measure.prod_restrict]
  rw [lintegral_prod (f := fun z : ℝ × ℝ => g (e z)) (hg.comp e.measurable).aemeasurable]
  rw [lintegral_prod]
  · simp_rw [MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hder hinj]
    refine setLIntegral_congr_fun measurableSet_Icc fun x₀ hx₀ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Icc fun x₁ hx₁ => ?_
    have heqT : Tmap n₀ s₀ μ (e (x₀, x₁)) = e (fT n₀ s₀ μ x₀, fT n₀ s₀ μ x₁) := by
      refine PiLp.ext fun a => ?_; fin_cases a <;> simp [Tmap, e]
    have he0 : (e (x₀, x₁)) 0 = x₀ := by simp [e]
    have he1 : (e (x₀, x₁)) 1 = x₁ := by simp [e]
    rw [heqT, he0, he1, abs_of_nonneg (hf'_pos x₀ hx₀), abs_of_nonneg (hf'_pos x₁ hx₁),
      ← mul_assoc, ← ENNReal.ofReal_mul (hf'_pos x₀ hx₀)]
  · have hf'_meas : Measurable (fT' n₀ s₀ μ) := by
      unfold fT'
      refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
      have hW1'_cont : Continuous (W1' n₀ s₀ μ) := by
        have : W1' n₀ s₀ μ = fun u => ∑ z ∈ scaleSet n₀ s₀,
            scaleC n₀ s₀ z.1 * (2 * Real.sin ((z.2 : ℝ) * Real.sqrt μ * u) / ((z.2 : ℝ) * Real.sqrt μ)) :=
          funext fun u => scaleAvg_eq n₀ s₀ _
        rw [this]
        refine continuous_finsetSum _ fun z _ => continuous_const.mul ?_
        exact (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).div_const _
      exact hW1'_cont.measurable.div ((measurable_fT n₀ s₀ μ).const_mul 2)
    have h0 : Measurable fun z : ℝ × ℝ => (e z) 0 := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable.comp e.measurable
    have h1 : Measurable fun z : ℝ × ℝ => (e z) 1 := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable.comp e.measurable
    exact ((ENNReal.measurable_ofReal.comp ((hf'_meas.comp h0).mul (hf'_meas.comp h1))).mul
      (hg.comp ((measurable_Tmap n₀ s₀ μ).comp e.measurable))).aemeasurable

private lemma lintegral_comp_Tmap_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R : ℝ}
    (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hR : 1 ≤ R) (hηR : η * (2 * R) ≤ 1 / 2)
    (g : Mom 2 → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x in Metric.closedBall (0 : Mom 2) (2 * R), g (Tmap n₀ s₀ μ x) ≤
      2 * ∫⁻ v in Metric.closedBall (0 : Mom 2) (3 * R), g v := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  let e : (ℝ × ℝ) ≃ᵐ Mom 2 :=
    ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm).trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  let B : Set (Mom 2) := e '' (Set.Icc (-(2 * R)) (2 * R) ×ˢ Set.Icc (-(2 * R)) (2 * R))
  have hsub1 : Metric.closedBall (0 : Mom 2) (2 * R) ⊆ B := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    refine ⟨(x 0, x 1), ⟨abs_le.1 ?_, abs_le.1 ?_⟩, ?_⟩
    · exact (show |x 0| ≤ ‖x‖ by simpa using PiLp.norm_apply_le x 0).trans hx
    · exact (show |x 1| ≤ ‖x‖ by simpa using PiLp.norm_apply_le x 1).trans hx
    · refine PiLp.ext fun a => ?_; fin_cases a <;> simp [e]
  have hsub2 : Tmap n₀ s₀ μ '' B ⊆ Metric.closedBall (0 : Mom 2) (3 * R) := by
    rintro v ⟨x, ⟨⟨x₀, x₁⟩, ⟨hx₀, hx₁⟩, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_Tmap_le hn hs hμ _).trans ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have he0 : (e (x₀, x₁)) 0 = x₀ := by simp [e]
    have he1 : (e (x₀, x₁)) 1 = x₁ := by simp [e]
    rw [he0, he1]
    have h0 : x₀ ^ 2 ≤ (2 * R) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 hx₀) 2
    have h1 : x₁ ^ 2 ≤ (2 * R) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 hx₁) 2
    nlinarith
  have hjac : ∀ x ∈ B, (1 : ℝ≥0∞) ≤ 2 * ENNReal.ofReal (fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1)) := by
    rintro x ⟨⟨x₀, x₁⟩, ⟨hx₀, hx₁⟩, rfl⟩
    have he0 : (e (x₀, x₁)) 0 = x₀ := by simp [e]
    have he1 : (e (x₀, x₁)) 1 = x₁ := by simp [e]
    rw [he0, he1]
    have hge : ∀ u, |u| ≤ 2 * R → 0.9 ≤ fT' n₀ s₀ μ u := by
      intro u hu
      have huη : η * |u| ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hu hη0).trans hηR
      have h1 := (abs_le.1 (abs_fT'_sub_one_le hn hs hμ hη huη)).1
      have h2 : η ^ 2 * u ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ (mul_nonneg hη0 (abs_nonneg u)) huη 2
        rw [mul_pow, sq_abs] at this; linarith
      linarith
    have h0 := hge x₀ (abs_le.2 hx₀)
    have h1 := hge x₁ (abs_le.2 hx₁)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hcov := lintegral_comp_Tmap_box hn hs hμ hη (by positivity : 0 ≤ 2 * R) hηR g hg
  calc ∫⁻ x in Metric.closedBall (0 : Mom 2) (2 * R), g (Tmap n₀ s₀ μ x)
      ≤ ∫⁻ x in B, g (Tmap n₀ s₀ μ x) := lintegral_mono_set hsub1
    _ ≤ ∫⁻ x in B, 2 * (ENNReal.ofReal (fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1)) * g (Tmap n₀ s₀ μ x)) := by
        refine setLIntegral_mono' (by
          have hBeq : B = e.symm ⁻¹' (Set.Icc (-(2 * R)) (2 * R) ×ˢ Set.Icc (-(2 * R)) (2 * R)) := by
            ext x; constructor
            · rintro ⟨z, hz, rfl⟩; simpa using hz
            · intro hx; exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
          rw [hBeq]; exact e.symm.measurable (measurableSet_Icc.prod measurableSet_Icc)) fun x hx => ?_
        rw [← mul_assoc]
        calc g (Tmap n₀ s₀ μ x) = 1 * g (Tmap n₀ s₀ μ x) := (one_mul _).symm
          _ ≤ (2 * ENNReal.ofReal (fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1))) * g (Tmap n₀ s₀ μ x) :=
              mul_le_mul_left (hjac x hx) _
    _ = 2 * ∫⁻ x in B, ENNReal.ofReal (fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1)) * g (Tmap n₀ s₀ μ x) :=
        lintegral_const_mul' _ _ (by norm_num)
    _ = 2 * ∫⁻ v in Tmap n₀ s₀ μ '' B, g v := by rw [← hcov]
    _ ≤ 2 * ∫⁻ v in Metric.closedBall (0 : Mom 2) (3 * R), g v :=
        mul_le_mul_right (lintegral_mono_set hsub2) _

private lemma integral_comp_Tmap_box {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η U : ℝ}
    (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hU0 : 0 ≤ U) (hηU : η * U ≤ 1 / 2)
    (g : Mom 2 → ℝ) (hg_meas : Measurable g)
    (hg_int : IntegrableOn g (Tmap n₀ s₀ μ '' (((MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) '' (Set.Icc (-U) U ×ˢ Set.Icc (-U) U))) volume) :
    let e : (ℝ × ℝ) ≃ᵐ Mom 2 :=
      ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm).trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
    let B : Set (Mom 2) := e '' (Set.Icc (-U) U ×ˢ Set.Icc (-U) U)
    IntegrableOn (fun x => (fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1)) * g (Tmap n₀ s₀ μ x)) B volume ∧
    ∫ v in Tmap n₀ s₀ μ '' B, g v =
      ∫ x in B, (fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1)) * g (Tmap n₀ s₀ μ x) := by
  intro e B
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have hf'_pos : ∀ x ∈ Set.Icc (-U) U, 0 ≤ fT' n₀ s₀ μ x := by
    intro x hx
    have hxη : η * |x| ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (abs_le.2 hx) hη0).trans hηU
    have h1 := (abs_le.1 (abs_fT'_sub_one_le hn hs hμ hη hxη)).1
    have h2 : η ^ 2 * x ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (mul_nonneg hη0 (abs_nonneg x)) hxη 2
      rw [mul_pow, sq_abs] at this; linarith
    linarith
  have hcov_pos := lintegral_comp_Tmap_box hn hs hμ hη hU0 hηU (fun v => ENNReal.ofReal (g v))
    (ENNReal.measurable_ofReal.comp hg_meas)
  have hcov_neg := lintegral_comp_Tmap_box hn hs hμ hη hU0 hηU (fun v => ENNReal.ofReal (-g v))
    (ENNReal.measurable_ofReal.comp hg_meas.neg)
  have hcov_abs := lintegral_comp_Tmap_box hn hs hμ hη hU0 hηU (fun v => ENNReal.ofReal |g v|)
    (ENNReal.measurable_ofReal.comp hg_meas.abs)
  have hB_meas : MeasurableSet B := by
    have hBeq : B = e.symm ⁻¹' (Set.Icc (-U) U ×ˢ Set.Icc (-U) U) := by
      ext x; constructor
      · rintro ⟨z, hz, rfl⟩; simpa using hz
      · intro hx; exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    rw [hBeq]; exact e.symm.measurable (measurableSet_Icc.prod measurableSet_Icc)
  have hf'_meas : Measurable (fT' n₀ s₀ μ) := by
    unfold fT'
    refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
    have hW1'_cont : Continuous (W1' n₀ s₀ μ) := by
      have : W1' n₀ s₀ μ = fun u => ∑ z ∈ scaleSet n₀ s₀,
          scaleC n₀ s₀ z.1 * (2 * Real.sin ((z.2 : ℝ) * Real.sqrt μ * u) / ((z.2 : ℝ) * Real.sqrt μ)) :=
        funext fun u => scaleAvg_eq n₀ s₀ _
      rw [this]
      refine continuous_finsetSum _ fun z _ => continuous_const.mul ?_
      exact (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).div_const _
    exact hW1'_cont.measurable.div ((measurable_fT n₀ s₀ μ).const_mul 2)
  have hfn_meas : Measurable fun x : Mom 2 => (fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1)) * g (Tmap n₀ s₀ μ x) :=
    ((hf'_meas.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable).mul
      (hf'_meas.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable)).mul
      (hg_meas.comp (measurable_Tmap n₀ s₀ μ))
  have hjac_nn : ∀ x ∈ B, 0 ≤ fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1) := by
    rintro x ⟨⟨x₀, x₁⟩, ⟨hx₀, hx₁⟩, rfl⟩
    have he0 : (e (x₀, x₁)) 0 = x₀ := by simp [e]
    have he1 : (e (x₀, x₁)) 1 = x₁ := by simp [e]
    rw [he0, he1]; exact mul_nonneg (hf'_pos x₀ hx₀) (hf'_pos x₁ hx₁)
  have hfin_int : IntegrableOn (fun x => (fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1)) * g (Tmap n₀ s₀ μ x)) B volume := by
    refine ⟨hfn_meas.aestronglyMeasurable, ?_⟩
    have hlt : ∫⁻ v in Tmap n₀ s₀ μ '' B, ENNReal.ofReal |g v| < ⊤ := by
      have := hg_int.2
      have heq : (fun v => ENNReal.ofReal |g v|) = fun v => ‖g v‖ₑ := by
        ext v; exact (Real.enorm_eq_ofReal_abs (g v)).symm
      rwa [heq]
    have heq2 : ∫⁻ x in B, ‖(fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1)) * g (Tmap n₀ s₀ μ x)‖ₑ =
        ∫⁻ x in B, ENNReal.ofReal (fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1)) * ENNReal.ofReal |g (Tmap n₀ s₀ μ x)| := by
      refine setLIntegral_congr_fun hB_meas fun x hx => ?_
      rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hjac_nn x hx),
        ENNReal.ofReal_mul (hjac_nn x hx)]
    rw [HasFiniteIntegral, heq2, ← hcov_abs]
    exact hlt
  refine ⟨hfin_int, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg_int,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfin_int]
  have hpos_eq : ∫⁻ x in B, ENNReal.ofReal ((fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1)) * g (Tmap n₀ s₀ μ x)) =
      ∫⁻ x in B, ENNReal.ofReal (fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1)) * ENNReal.ofReal (g (Tmap n₀ s₀ μ x)) :=
    setLIntegral_congr_fun hB_meas fun x hx => ENNReal.ofReal_mul (hjac_nn x hx)
  have hneg_eq : ∫⁻ x in B, ENNReal.ofReal (-((fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1)) * g (Tmap n₀ s₀ μ x))) =
      ∫⁻ x in B, ENNReal.ofReal (fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1)) * ENNReal.ofReal (-g (Tmap n₀ s₀ μ x)) :=
    setLIntegral_congr_fun hB_meas fun x hx => by
      rw [show -((fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1)) * g (Tmap n₀ s₀ μ x)) =
        (fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1)) * (-g (Tmap n₀ s₀ μ x)) by ring,
        ENNReal.ofReal_mul (hjac_nn x hx)]
  rw [hpos_eq, hneg_eq, ← hcov_pos, ← hcov_neg]

/-! ### Block 2E.2, 2E.4, 2E.5: Core pointwise bound, outer bound, and Case 1 (`0 < ‖tx μ K‖ ≤ R / 2`) -/

private def g10 (R : ℝ) (x : Mom 2) : ℝ :=
  if 0.45 * R ≤ ‖x‖ then 1 / ‖x‖ ^ 10 else 0

private lemma integrable_g10 {R : ℝ} (hR : 1 ≤ R) :
    Integrable (g10 R) (momMeasure 2) ∧ ∫ x, g10 R x ∂momMeasure 2 ≤ 20 / R ^ 8 := by
  have heq : g10 R = fun x : Mom 2 => (fun r => if 0.45 * R ≤ r then 1 / r ^ 10 else 0) ‖x‖ := rfl
  set a : ℝ := 0.45 * R
  have ha : 0 < a := by positivity
  have hi_ioi : IntegrableOn (fun r : ℝ => r * (if a ≤ r then 1 / r ^ 10 else 0)) (Set.Ioi 0) volume ∧
      ∫ r in Set.Ioi (0 : ℝ), r * (if a ≤ r then 1 / r ^ 10 else 0) = 1 / (8 * a ^ 8) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi ha.le]
    have h1 : IntegrableOn (fun r : ℝ => r * (if a ≤ r then 1 / r ^ 10 else 0)) (Set.Ioc 0 a) volume :=
      ((integrableOn_zero (s := Set.Ioo (0 : ℝ) a) (μ := volume)).congr_fun
        (fun r hr => by rw [ite_eq_right (not_le.2 hr.2), mul_zero]) measurableSet_Ioo).congr_set_ae
        MeasureTheory.Ioo_ae_eq_Ioc.symm
    have h2_eq : Set.EqOn (fun r : ℝ => r * (if a ≤ r then 1 / r ^ 10 else 0))
        (fun r : ℝ => r ^ (-9 : ℝ)) (Set.Ioi a) := by
      intro r hr
      have hgt : a < r := hr
      have hr0 : 0 < r := lt_trans ha hgt
      dsimp only
      rw [ite_eq_left hgt.le, show (-9 : ℝ) = -((9 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0.le,
        Real.rpow_natCast]
      field_simp [hr0.ne']
    have h2 : IntegrableOn (fun r : ℝ => r * (if a ≤ r then 1 / r ^ 10 else 0)) (Set.Ioi a) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-9 : ℝ) < -1) ha).congr_fun h2_eq.symm measurableSet_Ioi
    refine ⟨h1.union h2, ?_⟩
    rw [setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2]
    have hv1 : ∫ r in Set.Ioc (0 : ℝ) a, r * (if a ≤ r then 1 / r ^ 10 else 0) = 0 := by
      rw [← setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        setIntegral_congr_fun measurableSet_Ioo fun r hr => by rw [ite_eq_right (not_le.2 hr.2), mul_zero]]
      simp
    rw [hv1, zero_add, setIntegral_congr_fun measurableSet_Ioi h2_eq,
      integral_Ioi_rpow_of_lt (by norm_num : (-9 : ℝ) < -1) ha]
    have hpow : a ^ ((-9 : ℝ) + 1) = (a ^ 8)⁻¹ := by
      rw [show (-9 : ℝ) + 1 = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_natCast]
    rw [hpow]; ring
  rw [heq]
  refine ⟨radial_integrable _ hi_ioi.1, ?_⟩
  rw [radial_integral _, hi_ioi.2]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hR8 : 0 < R ^ 8 := by positivity
  have ha8 : a ^ 8 = 0.45 ^ 8 * R ^ 8 := by dsimp only [a]; ring
  rw [ha8]
  have hnum : 1 / (2 * Real.pi) * (1 / (8 * (0.45 ^ 8 * R ^ 8))) =
      (1 / (16 * Real.pi * 0.45 ^ 8)) * (1 / R ^ 8) := by ring
  rw [hnum, show (20 : ℝ) / R ^ 8 = 20 * (1 / R ^ 8) by ring]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have h045 : (0.0016 : ℝ) ≤ 0.45 ^ 8 := by norm_num
  nlinarith

private lemma core_pointwise_lower {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R R' : ℝ}
    (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hR : 20 ≤ R) (hR' : 4 * R ≤ R')
    (hηR' : η * (3 * R') ≤ 1 / 100) (hηR3 : η ^ 2 * R ^ 3 ≤ 1 / 1000)
    (hbox : 2 * R' < Real.pi / Real.sqrt μ)
    (hcoer : ∀ t : TorMom 2, R' ≤ ‖tx μ t‖ → 4 * R ^ 2 + 1000 ≤ wS n₀ s₀ μ t)
    {K t : TorMom 2} (hK : tx μ K ≠ 0) (hKR : ‖tx μ K‖ ≤ R / 2)
    (htR : ‖latT n₀ s₀ μ t‖ ≤ R) (htKR : ‖latT n₀ s₀ μ (t + K)‖ ≤ R)
    (hE0_pos : 0 < |‖latT n₀ s₀ μ t‖ ^ 2 - 1| + |‖latT n₀ s₀ μ t + tx μ K‖ ^ 2 - 1|)
    (hElat_pos : 0 < |w2 n₀ s₀ μ (tx μ t) - 1| + |w2 n₀ s₀ μ (tx μ t + tx μ K) - 1|) :
    let Kx := tx μ K
    let k := ‖Kx‖
    let v := latT n₀ s₀ μ t
    let δ := 5000 * η ^ 2 * R ^ 3 * k
    let E0 := |‖v‖ ^ 2 - 1| + |‖v + Kx‖ ^ 2 - 1|
    let Elat := |w2 n₀ s₀ μ (tx μ t) - 1| + |w2 n₀ s₀ μ (tx μ t + Kx) - 1|
    beta0 Cert2D.theta1 Kx v -
      (15 * η ^ 2 * R ^ 3 * k * (if |‖v‖ ^ 2 - 1| ≤ (if k ≤ 1 then 8 * k else R ^ 2) then 1 else 0) +
       15 * η ^ 2 * R ^ 2 * k ^ 2 * (if ‖v‖ ≤ R then 1 else 0) +
       25 * k ^ 2 * (if |‖v + Kx‖ ^ 2 - 1| ≤ 10 * η ^ 2 * R ^ 3 * k then 1 else 0) +
       12000 * η ^ 2 * R ^ 3 * k ^ 3 * (if ‖v‖ ≤ R then 1 / E0 else 0) +
       20000000 * η ^ 2 * R ^ 3 * k ^ 5 * (if ‖v‖ ≤ R ∧ δ ≤ E0 then 1 / E0 ^ 2 else 0) +
       4000 * k ^ 4 * (if ‖v‖ ≤ R ∧ E0 < δ then 1 / E0 else 0) +
       4000 * k ^ 4 * (if ‖tx μ t‖ ≤ 2 * R ∧ Elat < 2 * δ then 1 / Elat else 0)) ≤
      pairBeta Cert2D.theta1 (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t (t + K) := by
  intro Kx k v δ E0 Elat
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have hk : 0 < k := norm_pos_iff.mpr hK
  have hR0 : 0 < R := by linarith
  have hR'0 : 0 < R' := by linarith
  have htx_lt_R' : ∀ u : TorMom 2, ‖latT n₀ s₀ μ u‖ ≤ R → ‖tx μ u‖ < R' := by
    intro u hu
    by_contra hge
    have hc := hcoer u (not_lt.1 hge)
    rw [← norm_latT_sq n₀ s₀ hμ] at hc
    have : ‖latT n₀ s₀ μ u‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    nlinarith
  have ht_R' : ‖tx μ t‖ < R' := htx_lt_R' t htR
  have htK_R' : ‖tx μ (t + K)‖ < R' := htx_lt_R' (t + K) htKR
  have htx_le_2R : ∀ u : TorMom 2, ‖latT n₀ s₀ μ u‖ ≤ R → ‖tx μ u‖ ≤ 2 * R := by
    intro u hu
    have hlt := htx_lt_R' u hu
    have hdiff := norm_Tmap_sub_self_le hn hs hμ hη (by positivity : 0 ≤ 3 * R') (by linarith : η * (3 * R') ≤ 1 / 2)
      (by linarith : ‖tx μ u‖ ≤ 3 * R')
    have hη2 : (1 / 3) * η ^ 2 * (3 * R') ^ 2 ≤ 0.01 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ η * (3 * R')) hηR' 2
      rw [mul_pow] at this; nlinarith
    have hsub := norm_sub_norm_le (tx μ u) (latT n₀ s₀ μ u)
    rw [norm_sub_rev] at hsub
    have h1 : ‖latT n₀ s₀ μ u - tx μ u‖ ≤ 0.01 * ‖tx μ u‖ :=
      hdiff.trans (mul_le_mul_of_nonneg_right hη2 (norm_nonneg _))
    linarith
  have ht2R : ‖tx μ t‖ ≤ 2 * R := htx_le_2R t htR
  have htK2R : ‖tx μ (t + K)‖ ≤ 2 * R := htx_le_2R (t + K) htKR
  have hadd : tx μ (t + K) = tx μ t + Kx :=
    tx_add_of_lt hμ t K ((norm_add_le _ _).trans_lt (by linarith))
  set v' := latT n₀ s₀ μ (t + K)
  -- Identify `latPhi t` and `latPhi (t + K)` with `scaleJ (Phi0 θ₁ v)` and `scaleJ (Phi0 θ₁ v')`
  have hPhi_eq : ∀ u : TorMom 2, ‖latT n₀ s₀ μ u‖ ≤ R →
      latPhi n₀ s₀ μ R R' u = scaleJ n₀ s₀ (Phi0 Cert2D.theta1 (latT n₀ s₀ μ u)) := by
    intro u hu
    have hlt := htx_lt_R' u hu
    have hψ : psi1 (‖latT n₀ s₀ μ u‖ / R) = 1 := psi1_eq_one ((div_le_one hR0).2 hu)
    have hψ' : psi1 (‖tx μ u‖ / R') = 1 := psi1_eq_one ((div_le_one hR'0).2 hlt.le)
    rw [latPhi, Phi0_rho, map_smul]
    congr 1
    unfold latV; dsimp only
    rw [hψ, hψ', one_smul, one_smul, map_sub]; abel
  have hPhi_t := hPhi_eq t htR
  have hPhi_tK := hPhi_eq (t + K) htKR
  have hj_inner : ∀ a b : Mom 2, inner ℝ (scaleJ n₀ s₀ a) (scaleJ n₀ s₀ b) = inner ℝ a b := by
    let j : Mom 2 →ₗᵢ[ℝ] EuclideanSpace ℝ (ScaleIdx n₀ s₀) := ⟨scaleJ n₀ s₀, norm_scaleJ hn hs⟩
    exact fun a b => j.inner_map_map a b
  have hF_eq : pairF (wS n₀ s₀ μ) 1 t (t + K) = pairF wSq 1 v v' := by
    unfold pairF negE wSq; rw [← norm_latT_sq n₀ s₀ hμ t, ← norm_latT_sq n₀ s₀ hμ (t + K)]
  have hG_eq : pairG (latPhi n₀ s₀ μ R R') t (t + K) = pairG (Phi0 Cert2D.theta1) v v' := by
    unfold pairG; rw [hPhi_t, hPhi_tK, ← map_sub, norm_scaleJ hn hs]
  have hD_eq : pairD (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t (t + K) = pairD wSq 1 (Phi0 Cert2D.theta1) v v' := by
    unfold pairD wSq
    rw [← norm_latT_sq n₀ s₀ hμ t, ← norm_latT_sq n₀ s₀ hμ (t + K),
      hPhi_t, hPhi_tK, norm_scaleJ hn hs, norm_scaleJ hn hs, hj_inner]
  have hElat_eq : Elat = |‖v‖ ^ 2 - 1| + |‖v'‖ ^ 2 - 1| := by
    dsimp only [Elat, v, v', w2]
    rw [← wS_eq_W1_sum n₀ s₀ hμ t, ← norm_latT_sq n₀ s₀ hμ t, ← hadd,
      ← wS_eq_W1_sum n₀ s₀ hμ (t + K), ← norm_latT_sq n₀ s₀ hμ (t + K)]
  -- Vector closeness `‖v' - (v + Kx)‖ ≤ 2 * η ^ 2 * R ^ 2 * k`
  have hη2R : η * (2 * R) ≤ 1 / 2 := by nlinarith only [hη0, hR', hηR']
  have hv'_close : ‖v' - (v + Kx)‖ ≤ 2 * η ^ 2 * R ^ 2 * k := by
    have h1 := norm_Tmap_sub_diff_le hn hs hμ hη (by positivity : 0 ≤ 2 * R) hη2R ht2R htK2R
    have h2 : tx μ (t + K) - tx μ t = Kx := by rw [hadd]; abel
    have h3 : (latT n₀ s₀ μ (t + K) - latT n₀ s₀ μ t) - (tx μ (t + K) - tx μ t) = v' - (v + Kx) := by
      dsimp only [v', v]; rw [h2]; abel
    change ‖latT n₀ s₀ μ (t + K) - latT n₀ s₀ μ t - (tx μ (t + K) - tx μ t)‖ ≤ _ at h1
    rw [h3, h2] at h1
    have h4 : (1 / 3) * η ^ 2 * (2 * R) ^ 2 * k ≤ 2 * η ^ 2 * R ^ 2 * k := by
      have hnn : 0 ≤ η ^ 2 * R ^ 2 * k := by positivity
      linarith only [hnn]
    exact h1.trans h4
  have hvK_norm : ‖v + Kx‖ ≤ 2 * R := (norm_add_le v Kx).trans (by linarith only [htR, hKR, hR])
  have hv'_sq_close : |‖v'‖ ^ 2 - ‖v + Kx‖ ^ 2| ≤ 10 * η ^ 2 * R ^ 3 * k := by
    have hsum : ‖v'‖ + ‖v + Kx‖ ≤ 3 * R := by linarith only [htKR, hvK_norm]
    have hdiff : |‖v'‖ - ‖v + Kx‖| ≤ 2 * η ^ 2 * R ^ 2 * k :=
      (abs_norm_sub_norm_le v' (v + Kx)).trans hv'_close
    have hmul : |‖v'‖ - ‖v + Kx‖| * (‖v'‖ + ‖v + Kx‖) ≤ (2 * η ^ 2 * R ^ 2 * k) * (3 * R) :=
      mul_le_mul hdiff hsum (by positivity) (by positivity)
    rw [show ‖v'‖ ^ 2 - ‖v + Kx‖ ^ 2 = (‖v'‖ - ‖v + Kx‖) * (‖v'‖ + ‖v + Kx‖) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v'‖ + ‖v + Kx‖)]
    have hnn : 0 ≤ η ^ 2 * R ^ 3 * k := by positivity
    have h6 : (2 * η ^ 2 * R ^ 2 * k) * (3 * R) = 6 * (η ^ 2 * R ^ 3 * k) := by ring
    linarith only [hmul, hnn, h6]
  -- Compare `M` and `M0`
  set B_lat := pairB Cert2D.theta1 (wS n₀ s₀ μ) t (t + K)
  set B_0 := pairB Cert2D.theta1 wSq v (v + Kx)
  set M := 2 * B_lat - pairG (Phi0 Cert2D.theta1) v v'
  set M0 := 2 * B_0 - pairG (Phi0 Cert2D.theta1) v (v + Kx)
  have hPhi_lip : ∀ a b : Mom 2, ‖Phi0 Cert2D.theta1 a - Phi0 Cert2D.theta1 b‖ ≤ 3.2 * ‖a - b‖ := by
    intro a b
    rw [Phi0_rho, Phi0_rho, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : ‖(a - rho a) - (b - rho b)‖ ≤ 6 * ‖a - b‖ := by
      have heq : (a - rho a) - (b - rho b) = (a - b) - (rho a - rho b) := by abel
      rw [heq]; linarith only [norm_sub_le (a - b) (rho a - rho b), norm_rho_sub_le a b]
    have hsq : Real.sqrt (Cert2D.theta1 / 2) ≤ 0.52 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num [Cert2D.theta1]
    have hmul := mul_le_mul hsq h1 (norm_nonneg _) (by norm_num)
    have hnn := norm_nonneg (a - b)
    linarith only [hmul, hnn]
  have hv'_v : ‖v' - v‖ ≤ 1.1 * k := by
    have heq : v' - v = Kx + (v' - (v + Kx)) := by abel
    rw [heq]
    have h1 : 2 * η ^ 2 * R ^ 2 * k ≤ 0.1 * k := by
      have hR1 : η ^ 2 * R ^ 2 ≤ η ^ 2 * R ^ 3 := by
        have : R ^ 2 ≤ R ^ 3 := by nlinarith only [hR]
        exact mul_le_mul_of_nonneg_left this (sq_nonneg η)
      have h2 : 2 * η ^ 2 * R ^ 2 ≤ 0.1 := by linarith only [hR1, hηR3]
      exact mul_le_mul_of_nonneg_right h2 hk.le
    exact (norm_add_le _ _).trans (by linarith only [hv'_close, h1])
  have hM_abs : |M| ≤ 25 * k ^ 2 := by
    have hG : pairG (Phi0 Cert2D.theta1) v v' ≤ 10 * k ^ 2 := by
      unfold pairG
      have h1 : ‖Phi0 Cert2D.theta1 v - Phi0 Cert2D.theta1 v'‖ ≤ 4.4 * k := by
        rw [norm_sub_rev]; linarith only [hPhi_lip v' v, hv'_v, hk]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hnn := sq_nonneg k
      linarith only [hsq, hnn]
    have hB_le : 2 * B_lat ≤ 0.535 / 4 * k ^ 2 := by
      dsimp only [B_lat]; unfold pairB Cert2D.theta1
      have hsub : t - (t + K) = -K := by abel
      rw [hsub]
      have hwle := wS_le hn hs hμ (-K)
      rw [norm_tx_neg hμ K] at hwle
      linarith only [hwle]
    have hB_nn : 0 ≤ 2 * B_lat := by
      dsimp only [B_lat]; unfold pairB
      have hθ : (0 : ℝ) ≤ Cert2D.theta1 := by norm_num [Cert2D.theta1]
      have hw0 : 0 ≤ wS n₀ s₀ μ (t - (t + K)) := by rw [← norm_latT_sq n₀ s₀ hμ]; positivity
      positivity
    have hG0 : 0 ≤ pairG (Phi0 Cert2D.theta1) v v' := by unfold pairG; positivity
    have hnn := sq_nonneg k
    dsimp only [M]; rw [abs_le]; constructor <;> linarith only [hG, hB_le, hB_nn, hG0, hnn]
  have hM0_abs : |M0| ≤ 25 * k ^ 2 := by
    have hG : pairG (Phi0 Cert2D.theta1) v (v + Kx) ≤ 8 * k ^ 2 := by
      unfold pairG
      have h1 : ‖Phi0 Cert2D.theta1 v - Phi0 Cert2D.theta1 (v + Kx)‖ ≤ 4 * k := by
        have hlip := hPhi_lip v (v + Kx)
        rw [show v - (v + Kx) = -Kx by abel, norm_neg] at hlip
        linarith only [hlip, hk]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hnn := sq_nonneg k
      linarith only [hsq, hnn]
    have hB0 : 2 * B_0 = 0.535 / 4 * k ^ 2 := by
      dsimp only [B_0]; unfold pairB wSq Cert2D.theta1; rw [show v - (v + Kx) = -Kx by abel, norm_neg]; ring
    have hG0 : 0 ≤ pairG (Phi0 Cert2D.theta1) v (v + Kx) := by unfold pairG; positivity
    have hnn := sq_nonneg k
    dsimp only [M0]; rw [hB0, abs_le]; constructor <;> linarith only [hG, hG0, hnn]
  have hM_diff : |M - M0| ≤ 30 * η ^ 2 * R ^ 2 * k ^ 2 := by
    have hB_diff : |2 * B_lat - 2 * B_0| ≤ η ^ 2 * R ^ 2 * k ^ 2 := by
      dsimp only [B_lat, B_0]; unfold pairB wSq
      have hsub : t - (t + K) = -K := by abel
      have hsub2 : v - (v + Kx) = -Kx := by abel
      rw [hsub, hsub2, norm_neg]
      have hsymm : wS n₀ s₀ μ (-K) = wS n₀ s₀ μ K := by
        rw [wS_eq n₀ s₀ hμ, wS_eq n₀ s₀ hμ]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
        congr 1; unfold scaleG; rw [norm_div, norm_div]
        congr 1; congr 1
        have h1 := mFourier_sub_norm (stepZ z.2 a) 0 K
        have h2 := mFourier_sub_norm (stepZ z.2 a) K 0
        rw [zero_sub] at h1; rw [sub_zero] at h2
        rw [← h1, norm_sub_rev, h2]
      rw [hsymm]
      have hw_diff : 0 ≤ k ^ 2 - wS n₀ s₀ μ K ∧ k ^ 2 - wS n₀ s₀ μ K ≤ (1 / 12) * η ^ 2 * k ^ 4 := by
        refine ⟨by linarith only [wS_le hn hs hμ K], ?_⟩
        rw [wS_eq_W1_sum n₀ s₀ hμ K]
        have hk2 : k ^ 2 = Kx 0 ^ 2 + Kx 1 ^ 2 := by
          have := EuclideanSpace.real_norm_sq_eq Kx; rw [Fin.sum_univ_two] at this; exact this
        have h0 := W1_sub_sq_le hn hs hμ hη (Kx 0)
        have h1 := W1_sub_sq_le hn hs hμ hη (Kx 1)
        have h4 : Kx 0 ^ 4 + Kx 1 ^ 4 ≤ (Kx 0 ^ 2 + Kx 1 ^ 2) ^ 2 := by
          have hnn := mul_nonneg (sq_nonneg (Kx 0)) (sq_nonneg (Kx 1))
          linarith only [hnn, show (Kx 0 ^ 2 + Kx 1 ^ 2) ^ 2 = Kx 0 ^ 4 + 2 * (Kx 0 ^ 2 * Kx 1 ^ 2) + Kx 1 ^ 4 by ring]
        rw [← hk2] at h4
        have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (1 / 12) * η ^ 2)
        have hsum : 1 / 12 * η ^ 2 * Kx 0 ^ 4 + 1 / 12 * η ^ 2 * Kx 1 ^ 4 =
            1 / 12 * η ^ 2 * (Kx 0 ^ 4 + Kx 1 ^ 4) := by ring
        linarith only [hk2, h0, h1, h5, hsum]
      have heq : 2 * (Cert2D.theta1 / 8 * wS n₀ s₀ μ K) - 2 * (Cert2D.theta1 / 8 * k ^ 2) =
          -(Cert2D.theta1 / 4 * (k ^ 2 - wS n₀ s₀ μ K)) := by ring
      rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num [Cert2D.theta1]) hw_diff.1)]
      have hk4 : k ^ 4 ≤ R ^ 2 * k ^ 2 := by
        have hkR2 : k ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hk.le (by linarith only [hKR, hR]) 2
        have h1 := mul_le_mul_of_nonneg_right hkR2 (sq_nonneg k)
        linarith only [h1, show k ^ 2 * k ^ 2 = k ^ 4 by ring]
      have h1 : Cert2D.theta1 / 4 * (k ^ 2 - wS n₀ s₀ μ K) ≤ 0.535 / 4 * ((1 / 12) * η ^ 2 * k ^ 4) :=
        mul_le_mul_of_nonneg_left hw_diff.2 (by norm_num [Cert2D.theta1])
      have h2 : η ^ 2 * k ^ 4 ≤ η ^ 2 * R ^ 2 * k ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_left hk4 (sq_nonneg η)
        linarith only [h3, show η ^ 2 * (R ^ 2 * k ^ 2) = η ^ 2 * R ^ 2 * k ^ 2 by ring]
      have hnn : 0 ≤ η ^ 2 * k ^ 4 := by positivity
      linarith only [h1, h2, hnn]
    have hG_diff : |pairG (Phi0 Cert2D.theta1) v v' - pairG (Phi0 Cert2D.theta1) v (v + Kx)| ≤
        29 * η ^ 2 * R ^ 2 * k ^ 2 := by
      unfold pairG
      set a := Phi0 Cert2D.theta1 v - Phi0 Cert2D.theta1 v'
      set b := Phi0 Cert2D.theta1 v - Phi0 Cert2D.theta1 (v + Kx)
      have ha : ‖a‖ ≤ 3.6 * k := by
        dsimp only [a]; rw [norm_sub_rev]; linarith only [hPhi_lip v' v, hv'_v, hk]
      have hb : ‖b‖ ≤ 3.2 * k := by
        dsimp only [b]; have hlip := hPhi_lip v (v + Kx)
        rwa [show v - (v + Kx) = -Kx by abel, norm_neg] at hlip
      have hab : ‖a - b‖ ≤ 6.4 * η ^ 2 * R ^ 2 * k := by
        have heq : a - b = Phi0 Cert2D.theta1 (v + Kx) - Phi0 Cert2D.theta1 v' := by dsimp only [a, b]; abel
        rw [heq, norm_sub_rev]; linarith only [hPhi_lip v' (v + Kx), hv'_close]
      have hdiff : |‖a‖ - ‖b‖| ≤ 6.4 * η ^ 2 * R ^ 2 * k := (abs_norm_sub_norm_le a b).trans hab
      have hsq : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ (6.4 * η ^ 2 * R ^ 2 * k) * (6.8 * k) := by
        rw [show ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) by ring, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ ‖a‖ + ‖b‖)]
        exact mul_le_mul hdiff (by linarith only [ha, hb]) (by positivity) (by positivity)
      rw [← sub_div, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      have hnn : 0 ≤ η ^ 2 * R ^ 2 * k ^ 2 := by positivity
      linarith only [hsq, hnn, show (6.4 * η ^ 2 * R ^ 2 * k) * (6.8 * k) / 2 = 21.76 * (η ^ 2 * R ^ 2 * k ^ 2) by ring]
    have hMeq : M - M0 = (2 * B_lat - 2 * B_0) -
        (pairG (Phi0 Cert2D.theta1) v v' - pairG (Phi0 Cert2D.theta1) v (v + Kx)) := by
      dsimp only [M, M0]; ring
    rw [hMeq]
    linarith only [hB_diff, hG_diff, abs_sub (2 * B_lat - 2 * B_0) (pairG (Phi0 Cert2D.theta1) v v' - pairG (Phi0 Cert2D.theta1) v (v + Kx))]
  -- Compare `D` and `D0`
  set D := pairD wSq 1 (Phi0 Cert2D.theta1) v v'
  set D0 := pairD wSq 1 (Phi0 Cert2D.theta1) v (v + Kx)
  have hD_lo : 0.020 * Elat ≤ D := by rw [hElat_eq]; exact Cert2D.lemma_5_5.2 v v'
  have hD0_lo : 0.020 * E0 ≤ D0 := Cert2D.lemma_5_5.2 v (v + Kx)
  have hDpos : 0 < D := lt_of_lt_of_le (by linarith only [hElat_pos]) hD_lo
  have hD0pos : 0 < D0 := lt_of_lt_of_le (by linarith only [hE0_pos]) hD0_lo
  have hD_diff : |D - D0| ≤ 50 * η ^ 2 * R ^ 3 * k := by
    have hPhi_norm_le : ∀ w : Mom 2, ‖w‖ ≤ 2 * R → ‖Phi0 Cert2D.theta1 w‖ ≤ 1.2 * R := by
      intro w hw
      have h1 := Cert2D.lemma_5_5.1 w
      have h2 : ‖Phi0 Cert2D.theta1 w‖ ^ 2 ≤ (1.2 * R) ^ 2 := by
        have hsqw : ‖w‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw 2
        have hmax : max 0 (‖w‖ ^ 2 - 1) ≤ (2 * R) ^ 2 :=
          max_le (by positivity) (by linarith only [hsqw])
        have hθ : Cert2D.theta1 = 0.535 := rfl
        rw [hθ] at h1 ⊢
        have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
        linarith only [h1, hmax, hR2]
      exact le_of_sq_le_sq h2 (by positivity)
    have hPv : ‖Phi0 Cert2D.theta1 v‖ ≤ 1.2 * R := hPhi_norm_le v (by linarith only [htR, hR])
    have hPv' : ‖Phi0 Cert2D.theta1 v'‖ ≤ 1.2 * R := hPhi_norm_le v' (by linarith only [htKR, hR])
    have hPvK : ‖Phi0 Cert2D.theta1 (v + Kx)‖ ≤ 1.2 * R := hPhi_norm_le (v + Kx) hvK_norm
    have hPdiff : ‖Phi0 Cert2D.theta1 v' - Phi0 Cert2D.theta1 (v + Kx)‖ ≤ 8 * η ^ 2 * R ^ 2 * k :=
      (hPhi_lip v' (v + Kx)).trans (by linarith only [hv'_close, show 0 ≤ η ^ 2 * R ^ 2 * k by positivity])
    have h1 : |(|‖v'‖ ^ 2 - 1| - |‖v + Kx‖ ^ 2 - 1|)| / 2 ≤ 5 * η ^ 2 * R ^ 3 * k := by
      have htmp := abs_abs_sub_abs_le_abs_sub (‖v'‖ ^ 2 - 1) (‖v + Kx‖ ^ 2 - 1)
      rw [sub_sub_sub_cancel_right] at htmp
      linarith only [htmp, hv'_sq_close]
    have h2 : |‖Phi0 Cert2D.theta1 v'‖ ^ 2 - ‖Phi0 Cert2D.theta1 (v + Kx)‖ ^ 2| ≤ 20 * η ^ 2 * R ^ 3 * k := by
      rw [show ‖Phi0 Cert2D.theta1 v'‖ ^ 2 - ‖Phi0 Cert2D.theta1 (v + Kx)‖ ^ 2 =
        (‖Phi0 Cert2D.theta1 v'‖ - ‖Phi0 Cert2D.theta1 (v + Kx)‖) *
        (‖Phi0 Cert2D.theta1 v'‖ + ‖Phi0 Cert2D.theta1 (v + Kx)‖) by ring, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ‖Phi0 Cert2D.theta1 v'‖ + ‖Phi0 Cert2D.theta1 (v + Kx)‖)]
      have hsum : ‖Phi0 Cert2D.theta1 v'‖ + ‖Phi0 Cert2D.theta1 (v + Kx)‖ ≤ 2.4 * R := by linarith only [hPv', hPvK]
      have hd := (abs_norm_sub_norm_le (Phi0 Cert2D.theta1 v') (Phi0 Cert2D.theta1 (v + Kx))).trans hPdiff
      have hmul := mul_le_mul hd hsum (by positivity) (by positivity)
      have hnn : 0 ≤ η ^ 2 * R ^ 3 * k := by positivity
      linarith only [hmul, hnn, show (8 * η ^ 2 * R ^ 2 * k) * (2.4 * R) = 19.2 * (η ^ 2 * R ^ 3 * k) by ring]
    have h3 : |inner ℝ (Phi0 Cert2D.theta1 v) (Phi0 Cert2D.theta1 v') -
        inner ℝ (Phi0 Cert2D.theta1 v) (Phi0 Cert2D.theta1 (v + Kx))| ≤ 10 * η ^ 2 * R ^ 3 * k := by
      rw [← inner_sub_right]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have hmul := mul_le_mul hPv hPdiff (norm_nonneg _) (by positivity)
      have hnn : 0 ≤ η ^ 2 * R ^ 3 * k := by positivity
      linarith only [hmul, hnn, show 1.2 * R * (8 * η ^ 2 * R ^ 2 * k) = 9.6 * (η ^ 2 * R ^ 3 * k) by ring]
    have hDeq : D - D0 = (|‖v'‖ ^ 2 - 1| - |‖v + Kx‖ ^ 2 - 1|) / 2 -
        (‖Phi0 Cert2D.theta1 v'‖ ^ 2 - ‖Phi0 Cert2D.theta1 (v + Kx)‖ ^ 2) +
        (inner ℝ (Phi0 Cert2D.theta1 v) (Phi0 Cert2D.theta1 v') -
          inner ℝ (Phi0 Cert2D.theta1 v) (Phi0 Cert2D.theta1 (v + Kx))) := by
      dsimp only [D, D0]; unfold pairD wSq; ring
    rw [hDeq]
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith only [h1, h2, h3, show (0 : ℝ) ≤ η ^ 2 * R ^ 3 * k by positivity]
  -- Apply 3-term decomposition to both `pairBeta` and `beta0`!
  have hlat_3 : pairBeta Cert2D.theta1 (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t (t + K) =
      T1fun (‖v‖ ^ 2) (‖v'‖ ^ 2) - rF (‖v‖ ^ 2) (‖v'‖ ^ 2) * M - M ^ 2 / (8 * D) := by
    have h := pairBeta_three_terms v v' B_lat hDpos
    dsimp only at h
    unfold pairBeta; rw [hF_eq, hG_eq, hD_eq]
    dsimp only [M, D] at h ⊢
    rw [← h]; dsimp only [B_lat]; ring
  have h0_3 : beta0 Cert2D.theta1 Kx v =
      T1fun (‖v‖ ^ 2) (‖v + Kx‖ ^ 2) - rF (‖v‖ ^ 2) (‖v + Kx‖ ^ 2) * M0 - M0 ^ 2 / (8 * D0) := by
    have h := pairBeta_three_terms v (v + Kx) B_0 hD0pos
    dsimp only at h
    unfold beta0 pairBeta
    dsimp only [M0, D0] at h ⊢
    rw [← h]; dsimp only [B_0]; ring
  -- Bound Term 1 diff: `|T1fun (‖v‖^2) (‖v'‖^2) - T1fun (‖v‖^2) (‖v + Kx‖^2)|`
  have hT1_err : |T1fun (‖v‖ ^ 2) (‖v'‖ ^ 2) - T1fun (‖v‖ ^ 2) (‖v + Kx‖ ^ 2)| ≤
      15 * η ^ 2 * R ^ 3 * k * (if |‖v‖ ^ 2 - 1| ≤ (if k ≤ 1 then 8 * k else R ^ 2) then 1 else 0) := by
    by_cases hcond : |‖v‖ ^ 2 - 1| ≤ (if k ≤ 1 then 8 * k else R ^ 2)
    · rw [ite_eq_left hcond, mul_one]
      exact (T1fun_lip_right (‖v‖ ^ 2) (‖v'‖ ^ 2) (‖v + Kx‖ ^ 2)).trans (by linarith only [hv'_sq_close])
    · rw [ite_eq_right hcond, mul_zero]
      have hvR2 : |‖v‖ ^ 2 - 1| ≤ R ^ 2 := by
        have h1 : ‖v‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg v) htR 2
        have hR2 : 1 ≤ R ^ 2 := by nlinarith only [hR]
        rw [abs_le]; constructor <;> linarith only [h1, hR2, sq_nonneg ‖v‖]
      have hk1 : k ≤ 1 := by
        by_contra h1; rw [ite_eq_right h1] at hcond; exact hcond hvR2
      rw [ite_eq_left hk1] at hcond
      push Not at hcond
      have hsq_close_k : |‖v'‖ ^ 2 - ‖v + Kx‖ ^ 2| ≤ 0.1 * k := by
        have h1 : 10 * η ^ 2 * R ^ 3 ≤ 0.1 := by linarith only [hηR3]
        have h2 := mul_le_mul_of_nonneg_right h1 hk.le
        linarith only [hv'_sq_close, h2]
      have hsame : ((‖v‖ ^ 2 < 1 ∧ ‖v'‖ ^ 2 < 1) ∨ (1 ≤ ‖v‖ ^ 2 ∧ 1 ≤ ‖v'‖ ^ 2)) ∧
          ((‖v‖ ^ 2 < 1 ∧ ‖v + Kx‖ ^ 2 < 1) ∨ (1 ≤ ‖v‖ ^ 2 ∧ 1 ≤ ‖v + Kx‖ ^ 2)) := by
        by_cases hv3 : ‖v‖ ≤ 3
        · have hdiff : |‖v + Kx‖ ^ 2 - ‖v‖ ^ 2| ≤ 7 * k := by
            rw [norm_add_sq_real]
            have hin := abs_real_inner_le_norm v Kx
            have h1 : |2 * inner ℝ v Kx + k ^ 2| ≤ 2 * (‖v‖ * k) + k ^ 2 :=
              (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]; linarith only [hin])
                (by rw [abs_of_nonneg (sq_nonneg k)]))
            rw [show ‖v‖ ^ 2 + 2 * inner ℝ v Kx + k ^ 2 - ‖v‖ ^ 2 = 2 * inner ℝ v Kx + k ^ 2 by ring]
            have h2 : ‖v‖ * k ≤ 3 * k := mul_le_mul_of_nonneg_right hv3 hk.le
            have h3 : k ^ 2 ≤ k := by nlinarith only [hk, hk1]
            linarith only [h1, h2, h3]
          rcases lt_or_ge (‖v‖ ^ 2) 1 with hlt | hge
          · rw [abs_of_neg (by linarith only [hlt])] at hcond
            have h1 : ‖v + Kx‖ ^ 2 < 1 := by linarith only [hcond, (abs_le.1 hdiff).2, hk]
            have h2 : ‖v'‖ ^ 2 < 1 := by linarith only [hcond, (abs_le.1 hdiff).2, (abs_le.1 hsq_close_k).2, hk]
            exact ⟨Or.inl ⟨hlt, h2⟩, Or.inl ⟨hlt, h1⟩⟩
          · rw [abs_of_nonneg (by linarith only [hge])] at hcond
            have h1 : 1 ≤ ‖v + Kx‖ ^ 2 := by linarith only [hcond, (abs_le.1 hdiff).1, hk]
            have h2 : 1 ≤ ‖v'‖ ^ 2 := by linarith only [hcond, (abs_le.1 hdiff).1, (abs_le.1 hsq_close_k).1, hk]
            exact ⟨Or.inr ⟨hge, h2⟩, Or.inr ⟨hge, h1⟩⟩
        · push Not at hv3
          have h1 : 1 ≤ ‖v‖ ^ 2 := by nlinarith only [hv3]
          have h2 : 2 ≤ ‖v + Kx‖ := by
            have htr := norm_sub_norm_le v (-Kx)
            rw [sub_neg_eq_add, norm_neg] at htr; linarith only [htr, hv3, hk1]
          have h3 : 4 ≤ ‖v + Kx‖ ^ 2 := by nlinarith only [h2]
          have h4 : 1 ≤ ‖v'‖ ^ 2 := by linarith only [h3, (abs_le.1 hsq_close_k).1, hk1]
          exact ⟨Or.inr ⟨h1, h4⟩, Or.inr ⟨h1, by linarith only [h3]⟩⟩
      rw [T1fun_zero_same_side hsame.1, T1fun_zero_same_side hsame.2, sub_self, abs_zero]
  -- Bound Term 2 diff: `|rF (‖v‖^2) (‖v'‖^2) * M - rF (‖v‖^2) (‖v + Kx‖^2) * M0|`
  have hT2_err : |rF (‖v‖ ^ 2) (‖v'‖ ^ 2) * M - rF (‖v‖ ^ 2) (‖v + Kx‖ ^ 2) * M0| ≤
      15 * η ^ 2 * R ^ 2 * k ^ 2 * (if ‖v‖ ≤ R then 1 else 0) +
      25 * k ^ 2 * (if |‖v + Kx‖ ^ 2 - 1| ≤ 10 * η ^ 2 * R ^ 3 * k then 1 else 0) +
      1250 * η ^ 2 * R ^ 3 * k ^ 3 * (if ‖v‖ ≤ R then 1 / E0 else 0) := by
    rw [ite_eq_left htR, ite_eq_left htR, mul_one, add_assoc]
    have hsplit : rF (‖v‖ ^ 2) (‖v'‖ ^ 2) * M - rF (‖v‖ ^ 2) (‖v + Kx‖ ^ 2) * M0 =
        rF (‖v‖ ^ 2) (‖v'‖ ^ 2) * (M - M0) + (rF (‖v‖ ^ 2) (‖v'‖ ^ 2) - rF (‖v‖ ^ 2) (‖v + Kx‖ ^ 2)) * M0 := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (rF_nonneg_le _ _).1]
      have h1 := mul_le_mul (rF_nonneg_le (‖v‖ ^ 2) (‖v'‖ ^ 2)).2 hM_diff (abs_nonneg _) (by norm_num)
      linarith only [h1]
    · by_cases hband : |‖v + Kx‖ ^ 2 - 1| ≤ 10 * η ^ 2 * R ^ 3 * k
      · rw [ite_eq_left hband, mul_one, abs_mul]
        have hr1 : |rF (‖v‖ ^ 2) (‖v'‖ ^ 2) - rF (‖v‖ ^ 2) (‖v + Kx‖ ^ 2)| ≤ 1 := by
          have ha := rF_nonneg_le (‖v‖ ^ 2) (‖v'‖ ^ 2)
          have hb := rF_nonneg_le (‖v‖ ^ 2) (‖v + Kx‖ ^ 2)
          rw [abs_le]; constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]
        have h1 := mul_le_mul hr1 hM0_abs (abs_nonneg M0) zero_le_one
        have hnn : 0 ≤ 1250 * η ^ 2 * R ^ 3 * k ^ 3 * (1 / E0) := by positivity
        linarith only [h1, hnn]
      · rw [ite_eq_right hband, mul_zero, zero_add, abs_mul]
        push Not at hband
        have hsame : (‖v'‖ ^ 2 < 1 ∧ ‖v + Kx‖ ^ 2 < 1) ∨ (1 ≤ ‖v'‖ ^ 2 ∧ 1 ≤ ‖v + Kx‖ ^ 2) := by
          rcases lt_or_ge (‖v + Kx‖ ^ 2) 1 with hlt | hge
          · rw [abs_of_neg (by linarith only [hlt])] at hband
            exact Or.inl ⟨by linarith only [hband, (abs_le.1 hv'_sq_close).2], hlt⟩
          · rw [abs_of_nonneg (by linarith only [hge])] at hband
            exact Or.inr ⟨by linarith only [hband, (abs_le.1 hv'_sq_close).1], hge⟩
        have hr := rF_sub_le_same_side (A := ‖v‖ ^ 2) hsame hE0_pos
        have hr2 : |rF (‖v‖ ^ 2) (‖v'‖ ^ 2) - rF (‖v‖ ^ 2) (‖v + Kx‖ ^ 2)| ≤
            50 * η ^ 2 * R ^ 3 * k / E0 :=
          hr.trans (div_le_div_of_nonneg_right (by linarith only [hv'_sq_close]) hE0_pos.le)
        have h1 := mul_le_mul hr2 hM0_abs (abs_nonneg M0) (by positivity)
        have h2 : 50 * η ^ 2 * R ^ 3 * k / E0 * (25 * k ^ 2) = 1250 * η ^ 2 * R ^ 3 * k ^ 3 * (1 / E0) := by ring
        linarith only [h1, h2]
  -- Bound Term 3 diff: `|M^2 / (8 D) - M0^2 / (8 D0)|`
  have hT3_err : |M ^ 2 / (8 * D) - M0 ^ 2 / (8 * D0)| ≤
      10750 * η ^ 2 * R ^ 3 * k ^ 3 * (if ‖v‖ ≤ R then 1 / E0 else 0) +
      20000000 * η ^ 2 * R ^ 3 * k ^ 5 * (if ‖v‖ ≤ R ∧ δ ≤ E0 then 1 / E0 ^ 2 else 0) +
      4000 * k ^ 4 * (if ‖v‖ ≤ R ∧ E0 < δ then 1 / E0 else 0) +
      4000 * k ^ 4 * (if ‖tx μ t‖ ≤ 2 * R ∧ Elat < 2 * δ then 1 / Elat else 0) := by
    rw [ite_eq_left htR]
    by_cases hδE : δ ≤ E0
    · rw [ite_eq_left ⟨htR, hδE⟩, ite_eq_right (fun h => not_lt.2 hδE h.2), mul_zero, add_zero]
      have hD_ge : 0.010 * E0 ≤ D := by
        have h1 : 2 * |D - D0| ≤ D0 := by
          have hδeq : 100 * η ^ 2 * R ^ 3 * k = 0.020 * δ := by dsimp only [δ]; ring
          linarith only [hD_diff, hD0_lo, hδE, hδeq]
        have h2 : -|D - D0| ≤ D - D0 := neg_abs_le (D - D0)
        linarith only [hD0_lo, h2, h1]
      have hsplit : M ^ 2 / (8 * D) - M0 ^ 2 / (8 * D0) =
          (M - M0) * (M + M0) / (8 * D) + M0 ^ 2 * (D0 - D) / (8 * D * D0) := by
        field_simp [hDpos.ne', hD0pos.ne']; ring
      rw [hsplit]
      have hp1 : |(M - M0) * (M + M0) / (8 * D)| ≤ 10750 * η ^ 2 * R ^ 3 * k ^ 3 * (1 / E0) := by
        rw [abs_div, abs_mul, abs_of_pos (by linarith only [hDpos] : 0 < 8 * D)]
        have hsum : |M + M0| ≤ 50 * k ^ 2 := (abs_add_le M M0).trans (by linarith only [hM_abs, hM0_abs])
        have hnum : |M - M0| * |M + M0| ≤ (30 * η ^ 2 * R ^ 2 * k ^ 2) * (50 * k ^ 2) :=
          mul_le_mul hM_diff hsum (abs_nonneg _) (by positivity)
        have hnum2 : (30 * η ^ 2 * R ^ 2 * k ^ 2) * (50 * k ^ 2) ≤ 750 * η ^ 2 * R ^ 3 * k ^ 3 := by
          have hm := mul_le_mul_of_nonneg_left hKR (by positivity : 0 ≤ 1500 * η ^ 2 * R ^ 2 * k ^ 3)
          linarith only [hm, show (30 * η ^ 2 * R ^ 2 * k ^ 2) * (50 * k ^ 2) = 1500 * η ^ 2 * R ^ 2 * k ^ 3 * k by ring,
            show 1500 * η ^ 2 * R ^ 2 * k ^ 3 * (R / 2) = 750 * η ^ 2 * R ^ 3 * k ^ 3 by ring]
        have hle1 : |M - M0| * |M + M0| / (8 * D) ≤ 750 * η ^ 2 * R ^ 3 * k ^ 3 / (0.08 * E0) :=
          div_le_div₀ (by positivity) (hnum.trans hnum2) (by positivity) (by linarith only [hD_ge])
        have hle2 : 750 * η ^ 2 * R ^ 3 * k ^ 3 / (0.08 * E0) ≤ 10750 * η ^ 2 * R ^ 3 * k ^ 3 * (1 / E0) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) hE0_pos]
          have hnn : 0 ≤ η ^ 2 * R ^ 3 * k ^ 3 * E0 := by positivity
          linarith only [hnn, show 10750 * η ^ 2 * R ^ 3 * k ^ 3 * (0.08 * E0) = 860 * (η ^ 2 * R ^ 3 * k ^ 3 * E0) by ring,
            show 750 * η ^ 2 * R ^ 3 * k ^ 3 * E0 = 750 * (η ^ 2 * R ^ 3 * k ^ 3 * E0) by ring]
        exact hle1.trans hle2
      have hp2 : |M0 ^ 2 * (D0 - D) / (8 * D * D0)| ≤ 20000000 * η ^ 2 * R ^ 3 * k ^ 5 * (1 / E0 ^ 2) := by
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg M0), abs_sub_comm, abs_of_pos (by positivity : 0 < 8 * D * D0)]
        have hM02 : M0 ^ 2 ≤ 625 * k ^ 4 := by
          have hsq := pow_le_pow_left₀ (abs_nonneg M0) hM0_abs 2; rw [sq_abs] at hsq
          linarith only [hsq, show (25 * k ^ 2) ^ 2 = 625 * k ^ 4 by ring]
        have hnum : M0 ^ 2 * |D - D0| ≤ (625 * k ^ 4) * (50 * η ^ 2 * R ^ 3 * k) :=
          mul_le_mul hM02 hD_diff (abs_nonneg _) (by positivity)
        have hden : 0.0016 * E0 ^ 2 ≤ 8 * D * D0 := by
          have hm := mul_le_mul hD_ge hD0_lo (by positivity) (by linarith only [hD_ge, hE0_pos])
          linarith only [hm, show 8 * (0.010 * E0 * (0.020 * E0)) = 0.0016 * E0 ^ 2 by ring,
            show 8 * (D * D0) = 8 * D * D0 by ring]
        have hle1 : M0 ^ 2 * |D - D0| / (8 * D * D0) ≤ (625 * k ^ 4) * (50 * η ^ 2 * R ^ 3 * k) / (0.0016 * E0 ^ 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
        have hle2 : (625 * k ^ 4) * (50 * η ^ 2 * R ^ 3 * k) / (0.0016 * E0 ^ 2) ≤
            20000000 * η ^ 2 * R ^ 3 * k ^ 5 * (1 / E0 ^ 2) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (pow_pos hE0_pos 2)]
          have hnn : 0 ≤ η ^ 2 * R ^ 3 * k ^ 5 * E0 ^ 2 := by positivity
          linarith only [hnn, show 625 * k ^ 4 * (50 * η ^ 2 * R ^ 3 * k) * E0 ^ 2 = 31250 * (η ^ 2 * R ^ 3 * k ^ 5 * E0 ^ 2) by ring,
            show 20000000 * η ^ 2 * R ^ 3 * k ^ 5 * (0.0016 * E0 ^ 2) = 32000 * (η ^ 2 * R ^ 3 * k ^ 5 * E0 ^ 2) by ring]
        exact hle1.trans hle2
      have hnn : 0 ≤ 4000 * k ^ 4 * (if ‖tx μ t‖ ≤ 2 * R ∧ Elat < 2 * δ then 1 / Elat else 0) :=
        mul_nonneg (by positivity) (by split_ifs <;> positivity)
      exact (abs_add_le _ _).trans (by linarith only [hp1, hp2, hnn])
    · push Not at hδE
      have hElat_lt : Elat < 2 * δ := by
        rw [hElat_eq]
        have h1 : |‖v'‖ ^ 2 - 1| ≤ |‖v + Kx‖ ^ 2 - 1| + 10 * η ^ 2 * R ^ 3 * k := by
          have htmp := abs_abs_sub_abs_le_abs_sub (‖v'‖ ^ 2 - 1) (‖v + Kx‖ ^ 2 - 1)
          rw [sub_sub_sub_cancel_right] at htmp
          have hle := (abs_le.1 (htmp.trans hv'_sq_close)).2
          linarith only [hle]
        have h2 : 10 * η ^ 2 * R ^ 3 * k ≤ δ := by
          have hnn : 0 ≤ η ^ 2 * R ^ 3 * k := by positivity
          dsimp only [δ]; linarith only [hnn]
        linarith only [h1, h2, hδE]
      rw [ite_eq_right (fun h => not_le.2 hδE h.2), ite_eq_left ⟨htR, hδE⟩, ite_eq_left ⟨ht2R, hElat_lt⟩,
        mul_zero, add_zero]
      have hp1 : |M ^ 2 / (8 * D)| ≤ 4000 * k ^ 4 * (1 / Elat) := by
        rw [abs_of_nonneg (div_nonneg (sq_nonneg M) (by linarith only [hDpos]))]
        have hM2 : M ^ 2 ≤ 625 * k ^ 4 := by
          have hsq := pow_le_pow_left₀ (abs_nonneg M) hM_abs 2; rw [sq_abs] at hsq
          linarith only [hsq, show (25 * k ^ 2) ^ 2 = 625 * k ^ 4 by ring]
        rw [mul_one_div, div_le_div_iff₀ (by linarith only [hDpos]) hElat_pos]
        have h1 := mul_le_mul_of_nonneg_right hM2 hElat_pos.le
        have h2 := mul_le_mul_of_nonneg_left hD_lo (by positivity : 0 ≤ 4000 * k ^ 4)
        have hnn : 0 ≤ k ^ 4 * Elat := by positivity
        linarith only [h1, h2, hnn, show 4000 * k ^ 4 * (8 * (0.020 * Elat)) = 640 * (k ^ 4 * Elat) by ring,
          show 4000 * k ^ 4 * (8 * D) = 8 * (4000 * k ^ 4 * D) by ring,
          show 4000 * k ^ 4 * (0.020 * Elat) = 80 * (k ^ 4 * Elat) by ring,
          show 625 * k ^ 4 * Elat = 625 * (k ^ 4 * Elat) by ring]
      have hp2 : |M0 ^ 2 / (8 * D0)| ≤ 4000 * k ^ 4 * (1 / E0) := by
        rw [abs_of_nonneg (div_nonneg (sq_nonneg M0) (by linarith only [hD0pos]))]
        have hM02 : M0 ^ 2 ≤ 625 * k ^ 4 := by
          have hsq := pow_le_pow_left₀ (abs_nonneg M0) hM0_abs 2; rw [sq_abs] at hsq
          linarith only [hsq, show (25 * k ^ 2) ^ 2 = 625 * k ^ 4 by ring]
        rw [mul_one_div, div_le_div_iff₀ (by linarith only [hD0pos]) hE0_pos]
        have h1 := mul_le_mul_of_nonneg_right hM02 hE0_pos.le
        have h2 := mul_le_mul_of_nonneg_left hD0_lo (by positivity : 0 ≤ 4000 * k ^ 4)
        have hnn : 0 ≤ k ^ 4 * E0 := by positivity
        linarith only [h1, h2, hnn, show 4000 * k ^ 4 * (8 * (0.020 * E0)) = 640 * (k ^ 4 * E0) by ring,
          show 4000 * k ^ 4 * (8 * D0) = 8 * (4000 * k ^ 4 * D0) by ring,
          show 4000 * k ^ 4 * (0.020 * E0) = 80 * (k ^ 4 * E0) by ring,
          show 625 * k ^ 4 * E0 = 625 * (k ^ 4 * E0) by ring]
      have hnn : 0 ≤ 10750 * η ^ 2 * R ^ 3 * k ^ 3 * (1 / E0) := by positivity
      exact (abs_sub _ _).trans (by linarith only [hp1, hp2, hnn])
  -- Combine all 3 error bounds!
  have hcomb : beta0 Cert2D.theta1 Kx v - pairBeta Cert2D.theta1 (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t (t + K) ≤
      |T1fun (‖v‖ ^ 2) (‖v'‖ ^ 2) - T1fun (‖v‖ ^ 2) (‖v + Kx‖ ^ 2)| +
      |rF (‖v‖ ^ 2) (‖v'‖ ^ 2) * M - rF (‖v‖ ^ 2) (‖v + Kx‖ ^ 2) * M0| +
      |M ^ 2 / (8 * D) - M0 ^ 2 / (8 * D0)| := by
    rw [h0_3, hlat_3]
    have h1 := neg_abs_le (T1fun (‖v‖ ^ 2) (‖v'‖ ^ 2) - T1fun (‖v‖ ^ 2) (‖v + Kx‖ ^ 2))
    have h2 := le_abs_self (rF (‖v‖ ^ 2) (‖v'‖ ^ 2) * M - rF (‖v‖ ^ 2) (‖v + Kx‖ ^ 2) * M0)
    have h3 := le_abs_self (M ^ 2 / (8 * D) - M0 ^ 2 / (8 * D0))
    linarith only [h1, h2, h3]
  have h12000 : 1250 * η ^ 2 * R ^ 3 * k ^ 3 * (if ‖v‖ ≤ R then 1 / E0 else 0) +
      10750 * η ^ 2 * R ^ 3 * k ^ 3 * (if ‖v‖ ≤ R then 1 / E0 else 0) =
      12000 * η ^ 2 * R ^ 3 * k ^ 3 * (if ‖v‖ ≤ R then 1 / E0 else 0) := by ring
  linarith only [hcomb, hT1_err, hT2_err, hT3_err, h12000]

/-- Outer-region pointwise bound for Case 1 (`0 < ‖tx μ K‖ ≤ R / 2`, `R < ‖latT t‖ ∨ R < ‖latT (t + K)‖`). -/
private lemma outer_pointwise_lower {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R R' : ℝ}
    (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hR : 200 ≤ R) (hR' : 4 * R ≤ R')
    (hηR' : η * (3 * R') ≤ 1 / 100) (hbox : 4 * R' < Real.pi / Real.sqrt μ)
    (hcoer_half : ∀ t : TorMom 2, R' / 2 ≤ ‖tx μ t‖ → 4 * R ^ 2 + 1000 ≤ wS n₀ s₀ μ t)
    (hS100 : ∀ t : TorMom 2, ‖tx μ t‖ ≤ R' →
      ‖scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (latT n₀ s₀ μ t)‖ ≤ 1 / 100)
    {K t : TorMom 2} (hKR : ‖tx μ K‖ ≤ R / 2)
    (hout : R < ‖latT n₀ s₀ μ t‖ ∨ R < ‖latT n₀ s₀ μ (t + K)‖) :
    let k := ‖tx μ K‖;
    -(20000000 * k ^ 4 * (g10 R (tx μ t) + g10 R (tx μ (t + K))) +
      500000 * η ^ 2 * k ^ 4 * ballInd (3 * R) (tx μ t)) ≤
      pairBeta Cert2D.theta1 (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t (t + K) := by
  intro k
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have hR0 : 0 < R := by linarith
  have hR'0 : 0 < R' := by linarith
  have hk0 : 0 ≤ k := norm_nonneg _
  have hη3R : η * (3 * R) ≤ 1 / 100 := by nlinarith only [hη0, hR', hηR']
  have hcoer1 : ∀ u : TorMom 2, R' ≤ ‖tx μ u‖ → 4 * R ^ 2 + 1000 ≤ wS n₀ s₀ μ u :=
    fun u hu => hcoer_half u (by linarith)
  have hT_ge : ∀ u : TorMom 2, ‖tx μ u‖ ≤ 3 * R' → 0.99 * ‖tx μ u‖ ≤ ‖latT n₀ s₀ μ u‖ := by
    intro u hu
    have hdiff := norm_Tmap_sub_self_le hn hs hμ hη (by positivity : 0 ≤ 3 * R') (by linarith : η * (3 * R') ≤ 1 / 2) hu
    have hη2 : (1 / 3) * η ^ 2 * (3 * R') ^ 2 ≤ 0.01 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ η * (3 * R')) hηR' 2
      rw [mul_pow] at this; nlinarith
    have hsub := norm_sub_norm_le (tx μ u) (latT n₀ s₀ μ u)
    rw [norm_sub_rev] at hsub
    have : ‖latT n₀ s₀ μ u - tx μ u‖ ≤ 0.01 * ‖tx μ u‖ :=
      hdiff.trans (mul_le_mul_of_nonneg_right hη2 (norm_nonneg _))
    linarith
  have hboth_ge : 0.45 * R ≤ ‖latT n₀ s₀ μ t‖ ∧ 0.45 * R ≤ ‖latT n₀ s₀ μ (t + K)‖ := by
    have hstep : ∀ u v : TorMom 2, ‖tx μ (v - u)‖ ≤ R / 2 → R < ‖latT n₀ s₀ μ u‖ → 0.45 * R ≤ ‖latT n₀ s₀ μ v‖ := by
      intro u v huv hu
      have hux : R < ‖tx μ u‖ := lt_of_lt_of_le hu (norm_latT_le hn hs hμ u)
      have htri : ‖tx μ u‖ ≤ ‖tx μ v‖ + ‖tx μ (v - u)‖ := by
        have := norm_tx_add_le hμ v (-(v - u))
        rw [norm_tx_neg hμ, show v + -(v - u) = u by abel] at this; exact this
      have hvx : R / 2 < ‖tx μ v‖ := by linarith
      by_cases hvR' : ‖tx μ v‖ ≤ R'
      · linarith [hT_ge v (by linarith)]
      · have hco := hcoer1 v (not_le.1 hvR').le
        rw [← norm_latT_sq n₀ s₀ hμ] at hco
        nlinarith [norm_nonneg (latT n₀ s₀ μ v)]
    rcases hout with h1 | h2
    · exact ⟨by linarith, hstep t (t + K) (by rw [add_sub_cancel_left]; exact hKR) h1⟩
    · refine ⟨hstep (t + K) t ?_ h2, by linarith⟩
      rw [show t - (t + K) = -K by abel, norm_tx_neg hμ]; exact hKR
  have hboth_x : 0.45 * R ≤ ‖tx μ t‖ ∧ 0.45 * R ≤ ‖tx μ (t + K)‖ :=
    ⟨hboth_ge.1.trans (norm_latT_le hn hs hμ t), hboth_ge.2.trans (norm_latT_le hn hs hμ (t + K))⟩
  have hw_ge : 0.2 * R ^ 2 ≤ wS n₀ s₀ μ t ∧ 0.2 * R ^ 2 ≤ wS n₀ s₀ μ (t + K) := by
    rw [← norm_latT_sq n₀ s₀ hμ t, ← norm_latT_sq n₀ s₀ hμ (t + K)]
    exact ⟨by nlinarith [hboth_ge.1], by nlinarith [hboth_ge.2]⟩
  -- `F = 0` and `D ≥ 0.019 * (wS t + wS (t + K))`
  have hF0 : pairF (wS n₀ s₀ μ) 1 t (t + K) = 0 := by
    unfold pairF negE
    rw [max_eq_left (by nlinarith [hw_ge.1]), max_eq_left (by nlinarith [hw_ge.2])]; ring
  have hD_ge : 0.019 * (wS n₀ s₀ μ t + wS n₀ s₀ μ (t + K)) ≤ pairD (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t (t + K) := by
    have h1 := pairD_latPhi_lower hn hs hμ (by linarith) hR' hcoer1 hS100 t (t + K)
    rw [abs_of_nonneg (by nlinarith [hw_ge.1]), abs_of_nonneg (by nlinarith [hw_ge.2])] at h1
    nlinarith [hw_ge.1, hw_ge.2]
  have hDpos : 0 < pairD (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t (t + K) := by nlinarith [hw_ge.1, hw_ge.2]
  rw [pairBeta_latPhi_eq_vBeta hμ]
  have hF_v : vF (scaleVec n₀ s₀ (scaleG μ t)) (scaleVec n₀ s₀ (scaleG μ (t + K))) = 0 := by
    unfold vF
    rw [norm_scaleVec, ← wS_eq n₀ s₀ hμ, norm_scaleVec, ← wS_eq n₀ s₀ hμ,
      max_eq_left (by nlinarith [hw_ge.1]), max_eq_left (by nlinarith [hw_ge.2])]; ring
  have hD_v : 0.019 * (wS n₀ s₀ μ t + wS n₀ s₀ μ (t + K)) ≤
      vD (scaleVec n₀ s₀ (scaleG μ t)) (scaleVec n₀ s₀ (scaleG μ (t + K)))
        (latU n₀ s₀ μ R R' t) (latU n₀ s₀ μ R R' (t + K)) := by
    have heq : vD (scaleVec n₀ s₀ (scaleG μ t)) (scaleVec n₀ s₀ (scaleG μ (t + K)))
        (latU n₀ s₀ μ R R' t) (latU n₀ s₀ μ R R' (t + K)) =
        pairD (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t (t + K) := by
      have hs' : Real.sqrt (Cert2D.theta1 / 2) ^ 2 = Cert2D.theta1 / 2 := Real.sq_sqrt (by norm_num [Cert2D.theta1])
      have hV : ∀ x, latV n₀ s₀ μ R R' x = scaleVec n₀ s₀ (scaleG μ x) - latU n₀ s₀ μ R R' x := fun x => by
        unfold latV latU; dsimp only; abel
      rw [pairD, vD, latPhi, latPhi, hV, hV, norm_smul, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inner_smul_left, inner_smul_right, mul_pow, mul_pow, hs',
        norm_scaleVec, ← wS_eq n₀ s₀ hμ, norm_scaleVec, ← wS_eq n₀ s₀ hμ]
      simp only [conj_trivial]
      linear_combination -(inner ℝ (scaleVec n₀ s₀ (scaleG μ t) - latU n₀ s₀ μ R R' t)
        (scaleVec n₀ s₀ (scaleG μ (t + K)) - latU n₀ s₀ μ R R' (t + K)) * hs')
    rwa [heq]
  rw [vBeta, hF_v, mul_zero, zero_add, zero_div, zero_sub, neg_le_neg_iff]
  -- Split `latU = u1 + u2`
  let u1 : TorMom 2 → EuclideanSpace ℝ (ScaleIdx n₀ s₀) := fun x =>
    psi1 (‖tx μ x‖ / R') • scaleJ n₀ s₀ (rho (latT n₀ s₀ μ x))
  let u2 : TorMom 2 → EuclideanSpace ℝ (ScaleIdx n₀ s₀) := fun x =>
    psi1 (‖latT n₀ s₀ μ x‖ / R) • (scaleVec n₀ s₀ (scaleG μ x) - scaleJ n₀ s₀ (latT n₀ s₀ μ x))
  have hU_eq : latU n₀ s₀ μ R R' t - latU n₀ s₀ μ R R' (t + K) =
      (u1 t - u1 (t + K)) + (u2 t - u2 (t + K)) := by unfold latU; dsimp only [u1, u2]; abel
  set r := min ‖tx μ t‖ ‖tx μ (t + K)‖
  have hr_ge : 0.45 * R ≤ r := le_min hboth_x.1 hboth_x.2
  have hr_pos : 0 < r := by linarith
  -- Bound `‖u1 t - u1 (t + K)‖ ≤ 1020 * k / r ^ 4` (and `≤ 1`)
  have hu1_bd : ‖u1 t - u1 (t + K)‖ ≤ 1020 * k / r ^ 4 ∧
      (‖tx μ t‖ ≤ 3 * R' ∨ ‖u1 t - u1 (t + K)‖ = 0) := by
    by_cases hfar : 2 * R' ≤ ‖tx μ t‖ ∧ 2 * R' ≤ ‖tx μ (t + K)‖
    · have h1 : u1 t = 0 := by dsimp only [u1]; rw [psi1_eq_zero ((le_div_iff₀ hR'0).2 hfar.1), zero_smul]
      have h2 : u1 (t + K) = 0 := by dsimp only [u1]; rw [psi1_eq_zero ((le_div_iff₀ hR'0).2 hfar.2), zero_smul]
      rw [h1, h2, sub_self, norm_zero]
      exact ⟨by positivity, Or.inr rfl⟩
    · have hboth3R' : ‖tx μ t‖ ≤ 3 * R' ∧ ‖tx μ (t + K)‖ ≤ 3 * R' := by
        have htri1 : ‖tx μ (t + K)‖ ≤ ‖tx μ t‖ + k := norm_tx_add_le hμ t K
        have htri2 : ‖tx μ t‖ ≤ ‖tx μ (t + K)‖ + k := by
          have := norm_tx_add_le hμ (t + K) (-K)
          rw [norm_tx_neg hμ, add_neg_cancel_right] at this; exact this
        rcases not_and_or.1 hfar with h1 | h2
        · have h1' := not_le.1 h1; exact ⟨by linarith, by linarith⟩
        · have h2' := not_le.1 h2; exact ⟨by linarith, by linarith⟩
      refine ⟨?_, Or.inl hboth3R'.1⟩
      have hadd : tx μ (t + K) = tx μ t + tx μ K :=
        tx_add_of_lt hμ t K ((norm_add_le _ _).trans_lt (by linarith))
      have hTdiff : ‖latT n₀ s₀ μ (t + K) - latT n₀ s₀ μ t‖ ≤ 1.1 * k := by
        have h1 := norm_Tmap_sub_diff_le hn hs hμ hη (by positivity : 0 ≤ 3 * R') (by linarith only [hηR'] : η * (3 * R') ≤ 1 / 2)
          hboth3R'.1 hboth3R'.2
        change ‖latT n₀ s₀ μ (t + K) - latT n₀ s₀ μ t - (tx μ (t + K) - tx μ t)‖ ≤ _ at h1
        have hsub : tx μ (t + K) - tx μ t = tx μ K := by rw [hadd]; abel
        rw [hsub] at h1
        have h2 : (1 / 3) * η ^ 2 * (3 * R') ^ 2 ≤ 0.1 := by
          have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ η * (3 * R')) hηR' 2
          rw [mul_pow] at hsq; linarith only [hsq]
        have h3 := norm_sub_norm_le (latT n₀ s₀ μ (t + K) - latT n₀ s₀ μ t) (tx μ K)
        have h4 : ‖(latT n₀ s₀ μ (t + K) - latT n₀ s₀ μ t) - tx μ K‖ ≤ 0.1 * k :=
          h1.trans (mul_le_mul_of_nonneg_right h2 hk0)
        linarith only [h3, h4]
      have hsp : u1 t - u1 (t + K) =
          (psi1 (‖tx μ t‖ / R') - psi1 (‖tx μ (t + K)‖ / R')) • scaleJ n₀ s₀ (rho (latT n₀ s₀ μ t)) +
          psi1 (‖tx μ (t + K)‖ / R') • scaleJ n₀ s₀ (rho (latT n₀ s₀ μ t) - rho (latT n₀ s₀ μ (t + K))) := by
        dsimp only [u1]; rw [map_sub, sub_smul, smul_sub]; abel
      rw [hsp]
      refine (norm_add_le _ _).trans ?_
      have hp1 : ‖(psi1 (‖tx μ t‖ / R') - psi1 (‖tx μ (t + K)‖ / R')) • scaleJ n₀ s₀ (rho (latT n₀ s₀ μ t))‖ ≤
          1000 * k / r ^ 4 := by
        by_cases h1 : ‖tx μ t‖ ≤ R' ∧ ‖tx μ (t + K)‖ ≤ R'
        · rw [psi1_eq_one ((div_le_one hR'0).2 h1.1), psi1_eq_one ((div_le_one hR'0).2 h1.2),
            sub_self, zero_smul, norm_zero]; positivity
        · have ht_half : R' / 2 ≤ ‖tx μ t‖ := by
            have htri2 : ‖tx μ t‖ ≤ ‖tx μ (t + K)‖ + k := by
              have := norm_tx_add_le hμ (t + K) (-K); rw [norm_tx_neg hμ, add_neg_cancel_right] at this; exact this
            have htri1 : ‖tx μ (t + K)‖ ≤ ‖tx μ t‖ + k := norm_tx_add_le hμ t K
            rcases not_and_or.1 h1 with ha | hb
            · linarith only [not_le.1 ha, hR'0]
            · linarith only [not_le.1 hb, htri1, hKR, hR', hR'0]
          have hT_half : 0.45 * R' ≤ ‖latT n₀ s₀ μ t‖ := by linarith only [hT_ge t hboth3R'.1, ht_half, hR'0]
          have hrho_t : ‖rho (latT n₀ s₀ μ t)‖ ≤ 12 / R' ^ 3 := by
            have hTpos : 0 < ‖latT n₀ s₀ μ t‖ := by linarith only [hT_half, hR'0]
            rw [norm_rho_out (by linarith only [hT_half, hR', hR] : 1 ≤ ‖latT n₀ s₀ μ t‖)]
            rw [div_le_div_iff₀ (pow_pos hTpos 3) (pow_pos hR'0 3)]
            have h3 : (0.45 * R') ^ 3 ≤ ‖latT n₀ s₀ μ t‖ ^ 3 := pow_le_pow_left₀ (by positivity) hT_half 3
            have hR3 : 0 ≤ R' ^ 3 := pow_nonneg hR'0.le 3
            linarith only [h3, hR3, show (0.45 * R') ^ 3 = 0.091125 * R' ^ 3 by ring]
          have hpsi_lip : |psi1 (‖tx μ t‖ / R') - psi1 (‖tx μ (t + K)‖ / R')| ≤ k / R' := by
            refine (abs_psi1_sub_le _ _).trans ?_
            rw [← sub_div, abs_div, abs_of_pos hR'0]
            refine div_le_div_of_nonneg_right ?_ hR'0.le
            have htr := abs_norm_sub_norm_le (tx μ t) (tx μ (t + K))
            have hsub : tx μ t - tx μ (t + K) = -tx μ K := by rw [hadd]; abel
            rw [hsub, norm_neg] at htr
            exact htr
          rw [norm_smul, Real.norm_eq_abs, norm_scaleJ hn hs]
          have hmul : |psi1 (‖tx μ t‖ / R') - psi1 (‖tx μ (t + K)‖ / R')| * ‖rho (latT n₀ s₀ μ t)‖ ≤
              (k / R') * (12 / R' ^ 3) := mul_le_mul hpsi_lip hrho_t (norm_nonneg _) (by positivity)
          refine hmul.trans ?_
          have hr3 : r ≤ 3 * R' := (min_le_left _ _).trans hboth3R'.1
          have hr4 : r ^ 4 ≤ 81 * R' ^ 4 := by
            have := pow_le_pow_left₀ hr_pos.le hr3 4; linarith only [this, show (3 * R') ^ 4 = 81 * R' ^ 4 by ring]
          rw [div_mul_div_comm, show R' * R' ^ 3 = R' ^ 4 by ring,
            div_le_div_iff₀ (pow_pos hR'0 4) (pow_pos hr_pos 4)]
          have h12 := mul_le_mul_of_nonneg_left hr4 (by positivity : 0 ≤ 12 * k)
          have hnn : 0 ≤ k * R' ^ 4 := by positivity
          linarith only [h12, hnn, show k * 12 * r ^ 4 = 12 * k * r ^ 4 by ring,
            show 12 * k * (81 * R' ^ 4) = 972 * (k * R' ^ 4) by ring,
            show 1000 * k * R' ^ 4 = 1000 * (k * R' ^ 4) by ring]
      have hp2 : ‖psi1 (‖tx μ (t + K)‖ / R') • scaleJ n₀ s₀ (rho (latT n₀ s₀ μ t) - rho (latT n₀ s₀ μ (t + K)))‖ ≤
          20 * k / r ^ 4 := by
        rw [norm_smul, Real.norm_of_nonneg (psi1_nonneg _), norm_scaleJ hn hs]
        refine (mul_le_of_le_one_left (norm_nonneg _) (psi1_le_one _)).trans ?_
        have hlip := norm_rho_sub_le_of_one_le (u := latT n₀ s₀ μ t) (v := latT n₀ s₀ μ (t + K))
          (by linarith only [hboth_ge.1, hR]) (by linarith only [hboth_ge.2, hR])
        rw [norm_sub_rev (latT n₀ s₀ μ t)] at hlip
        have hminT : 0.99 * r ≤ min ‖latT n₀ s₀ μ t‖ ‖latT n₀ s₀ μ (t + K)‖ :=
          le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans (hT_ge t hboth3R'.1))
            ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans (hT_ge (t + K) hboth3R'.2))
        have hnum : 5 * ‖latT n₀ s₀ μ (t + K) - latT n₀ s₀ μ t‖ ≤ 5.5 * k := by linarith only [hTdiff]
        have hden : 0.9 * r ^ 4 ≤ (min ‖latT n₀ s₀ μ t‖ ‖latT n₀ s₀ μ (t + K)‖) ^ 4 := by
          have h4 := pow_le_pow_left₀ (by positivity) hminT 4
          have hr4 : 0 ≤ r ^ 4 := pow_nonneg hr_pos.le 4
          linarith only [h4, hr4, show (0.99 * r) ^ 4 = 0.96059601 * r ^ 4 by ring]
        refine hlip.trans ((div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_)
        rw [div_le_div_iff₀ (by positivity) (pow_pos hr_pos 4)]
        have hnn : 0 ≤ k * r ^ 4 := by positivity
        linarith only [hnn, show 20 * k * (0.9 * r ^ 4) = 18 * (k * r ^ 4) by ring,
          show 5.5 * k * r ^ 4 = 5.5 * (k * r ^ 4) by ring]
      have : 1000 * k / r ^ 4 + 20 * k / r ^ 4 = 1020 * k / r ^ 4 := by ring
      linarith only [hp1, hp2, this]
  -- Bound `‖u2 t - u2 (t + K)‖ ≤ 100 * η * R * k * ballInd (3 * R) (tx μ t)`
  have hu2_bd : ‖u2 t - u2 (t + K)‖ ≤ 100 * η * R * k * ballInd (3 * R) (tx μ t) := by
    by_cases hfar2 : 2 * R ≤ ‖latT n₀ s₀ μ t‖ ∧ 2 * R ≤ ‖latT n₀ s₀ μ (t + K)‖
    · have h1 : u2 t = 0 := by dsimp only [u2]; rw [psi1_eq_zero ((le_div_iff₀ hR0).2 hfar2.1), zero_smul]
      have h2 : u2 (t + K) = 0 := by dsimp only [u2]; rw [psi1_eq_zero ((le_div_iff₀ hR0).2 hfar2.2), zero_smul]
      rw [h1, h2, sub_self, norm_zero]
      exact mul_nonneg (by positivity) (ballInd_nonneg _ _)
    · have hboth3R : ‖tx μ t‖ ≤ 3 * R ∧ ‖tx μ (t + K)‖ ≤ 3 * R := by
        have hlt_3R : ∀ u : TorMom 2, ‖latT n₀ s₀ μ u‖ < 2 * R → ‖tx μ u‖ ≤ 2.1 * R := by
          intro u hu
          have hR'u : ‖tx μ u‖ < R' := by
            by_contra hge
            have hco := hcoer1 u (not_lt.1 hge)
            rw [← norm_latT_sq n₀ s₀ hμ] at hco
            have hsq : ‖latT n₀ s₀ μ u‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu.le 2
            linarith only [hco, hsq]
          linarith only [hT_ge u (by linarith only [hR'u, hR'0]), hu, hR0]
        have htri1 : ‖tx μ (t + K)‖ ≤ ‖tx μ t‖ + k := norm_tx_add_le hμ t K
        have htri2 : ‖tx μ t‖ ≤ ‖tx μ (t + K)‖ + k := by
          have := norm_tx_add_le hμ (t + K) (-K); rw [norm_tx_neg hμ, add_neg_cancel_right] at this; exact this
        rcases not_and_or.1 hfar2 with h1 | h2
        · have h1' := hlt_3R t (not_le.1 h1); exact ⟨by linarith only [h1', hR0], by linarith only [h1', htri1, hKR, hR0]⟩
        · have h2' := hlt_3R (t + K) (not_le.1 h2); exact ⟨by linarith only [h2', htri2, hKR, hR0], by linarith only [h2', hR0]⟩
      rw [ballInd, ite_eq_left hboth3R.1, mul_one]
      have hadd : tx μ (t + K) = tx μ t + tx μ K :=
        tx_add_of_lt hμ t K ((norm_add_le _ _).trans_lt (by linarith only [hboth3R.1, hKR, hR', hbox, hR0]))
      set S_t := scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (latT n₀ s₀ μ t)
      set S_tK := scaleVec n₀ s₀ (scaleG μ (t + K)) - scaleJ n₀ s₀ (latT n₀ s₀ μ (t + K))
      have hTdiff : ‖latT n₀ s₀ μ (t + K) - latT n₀ s₀ μ t‖ ≤ 1.1 * k := by
        have h1 := norm_Tmap_sub_diff_le hn hs hμ hη (by positivity : 0 ≤ 3 * R) (by linarith only [hη3R] : η * (3 * R) ≤ 1 / 2)
          hboth3R.1 hboth3R.2
        change ‖latT n₀ s₀ μ (t + K) - latT n₀ s₀ μ t - (tx μ (t + K) - tx μ t)‖ ≤ _ at h1
        have hsub : tx μ (t + K) - tx μ t = tx μ K := by rw [hadd]; abel
        rw [hsub] at h1
        have h2 : (1 / 3) * η ^ 2 * (3 * R) ^ 2 ≤ 0.1 := by
          have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ η * (3 * R)) hη3R 2
          rw [mul_pow] at hsq; linarith only [hsq]
        have h3 := norm_sub_norm_le (latT n₀ s₀ μ (t + K) - latT n₀ s₀ μ t) (tx μ K)
        have h4 : ‖(latT n₀ s₀ μ (t + K) - latT n₀ s₀ μ t) - tx μ K‖ ≤ 0.1 * k :=
          h1.trans (mul_le_mul_of_nonneg_right h2 hk0)
        linarith only [h3, h4]
      have hSt_bd : ‖S_t‖ ≤ 20 * η * R ^ 2 := by
        have h1 := norm_S_le hn hs hμ hη (by positivity : 0 ≤ 3 * R) (by linarith only [hη3R] : η * (3 * R) ≤ 1 / 2) hboth3R.1
        have h3 : (1 / 3) * η ^ 2 * (3 * R) ^ 3 ≤ 2 * η * R ^ 2 := by
          have hnn : 0 ≤ η * R ^ 2 := by positivity
          have hm := mul_le_mul_of_nonneg_right hη3R (by positivity : 0 ≤ 3 * η * R ^ 2)
          linarith only [hm, hnn, show (1 / 3) * η ^ 2 * (3 * R) ^ 3 = (η * (3 * R)) * (3 * η * R ^ 2) by ring]
        linarith only [h1, h3, show 2 * η * (3 * R) ^ 2 = 18 * η * R ^ 2 by ring]
      have hSdiff_bd : ‖S_t - S_tK‖ ≤ 20 * η * R * k := by
        have hsp : S_tK - S_t =
            ((scaleVec n₀ s₀ (scaleG μ (t + K)) - scaleJ n₀ s₀ (tx μ (t + K))) -
              (scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (tx μ t))) -
            scaleJ n₀ s₀ ((latT n₀ s₀ μ (t + K) - latT n₀ s₀ μ t) - (tx μ (t + K) - tx μ t)) := by
          dsimp only [S_t, S_tK]; rw [map_sub, map_sub, map_sub]; abel
        rw [norm_sub_rev, hsp]
        refine (norm_sub_le _ _).trans ?_
        have hsub : tx μ (t + K) - tx μ t = tx μ K := by rw [hadd]; abel
        have h1 := norm_q_sub_j_diff_le hn hs hμ hη hboth3R.1 hboth3R.2
        rw [hsub] at h1
        have h2 := norm_Tmap_sub_diff_le hn hs hμ hη (by positivity : 0 ≤ 3 * R) (by linarith only [hη3R] : η * (3 * R) ≤ 1 / 2)
          hboth3R.1 hboth3R.2
        change ‖latT n₀ s₀ μ (t + K) - latT n₀ s₀ μ t - (tx μ (t + K) - tx μ t)‖ ≤ _ at h2
        rw [norm_scaleJ hn hs, hsub]
        rw [hsub] at h2
        have h3 : (1 / 3) * η ^ 2 * (3 * R) ^ 2 * k ≤ 5 * η * R * k := by
          have hnn : 0 ≤ η * R * k := by positivity
          have hm := mul_le_mul_of_nonneg_right hη3R hnn
          linarith only [hm, hnn, show (1 / 3) * η ^ 2 * (3 * R) ^ 2 * k = (η * (3 * R)) * (η * R * k) by ring]
        linarith only [h1, h2, h3, show 5 * η * (3 * R) * k = 15 * η * R * k by ring]
      have hsp : u2 t - u2 (t + K) =
          (psi1 (‖latT n₀ s₀ μ t‖ / R) - psi1 (‖latT n₀ s₀ μ (t + K)‖ / R)) • S_t +
          psi1 (‖latT n₀ s₀ μ (t + K)‖ / R) • (S_t - S_tK) := by
        change psi1 (‖latT n₀ s₀ μ t‖ / R) • S_t - psi1 (‖latT n₀ s₀ μ (t + K)‖ / R) • S_tK = _
        rw [sub_smul, smul_sub (psi1 (‖latT n₀ s₀ μ (t + K)‖ / R)) S_t S_tK]; abel
      rw [hsp]
      refine (norm_add_le _ _).trans ?_
      have hpsi : |psi1 (‖latT n₀ s₀ μ t‖ / R) - psi1 (‖latT n₀ s₀ μ (t + K)‖ / R)| ≤ 1.1 * k / R := by
        refine (abs_psi1_sub_le _ _).trans ?_
        rw [← sub_div, abs_div, abs_of_pos hR0]
        refine div_le_div_of_nonneg_right ?_ hR0.le
        have := abs_norm_sub_norm_le (latT n₀ s₀ μ t) (latT n₀ s₀ μ (t + K))
        rw [norm_sub_rev] at this; exact this.trans hTdiff
      have hp1 : ‖(psi1 (‖latT n₀ s₀ μ t‖ / R) - psi1 (‖latT n₀ s₀ μ (t + K)‖ / R)) • S_t‖ ≤ 22 * η * R * k := by
        rw [norm_smul, Real.norm_eq_abs]
        have hmul := mul_le_mul hpsi hSt_bd (norm_nonneg _) (by positivity)
        have heq : 1.1 * k / R * (20 * η * R ^ 2) = 22 * η * R * k := by field_simp [hR0.ne']; ring
        linarith only [hmul, heq]
      have hp2 : ‖psi1 (‖latT n₀ s₀ μ (t + K)‖ / R) • (S_t - S_tK)‖ ≤ 20 * η * R * k := by
        rw [norm_smul, Real.norm_of_nonneg (psi1_nonneg _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (psi1_le_one _)).trans hSdiff_bd
      have hnn : 0 ≤ η * R * k := by positivity
      linarith only [hp1, hp2, hnn]
  -- Combine `hu1_bd` and `hu2_bd` into `vM ^ 2 / (8 * vD)`!
  have hqdiff : ‖scaleVec n₀ s₀ (scaleG μ t) - scaleVec n₀ s₀ (scaleG μ (t + K))‖ ≤ k := by
    refine le_of_sq_le_sq ?_ hk0
    have h1 : ‖scaleVec n₀ s₀ (scaleG μ t) - scaleVec n₀ s₀ (scaleG μ (t + K))‖ ^ 2 = wS n₀ s₀ μ (-K) := by
      rw [scaleVec_sub, norm_scaleVec, wS_eq n₀ s₀ hμ]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
      have h : ‖scaleG μ t a z - scaleG μ (t + K) a z‖ = ‖scaleG μ (-K) a z‖ := by
        rw [scaleG, scaleG, scaleG, ← sub_div, sub_sub_sub_cancel_right, norm_div, norm_div,
          mFourier_sub_norm, show t - (t + K) = -K by abel]
      rw [h]
    rw [h1]
    have := wS_le hn hs hμ (-K)
    rwa [norm_tx_neg hμ] at this
  have hM_le : |vM (scaleVec n₀ s₀ (scaleG μ t)) (scaleVec n₀ s₀ (scaleG μ (t + K)))
      (latU n₀ s₀ μ R R' t) (latU n₀ s₀ μ R R' (t + K))| ≤
      0.6 * (1020 * k ^ 2 / r ^ 4 + 100 * η * R * k ^ 2 * ballInd (3 * R) (tx μ t)) := by
    refine (abs_vM_le _ _ _ _).trans ?_
    have hdu : ‖latU n₀ s₀ μ R R' t - latU n₀ s₀ μ R R' (t + K)‖ ≤
        1020 * k / r ^ 4 + 100 * η * R * k * ballInd (3 * R) (tx μ t) := by
      rw [hU_eq]; exact (norm_add_le _ _).trans (add_le_add hu1_bd.1 hu2_bd)
    have hdu_le_k : ‖latU n₀ s₀ μ R R' t - latU n₀ s₀ μ R R' (t + K)‖ ≤ 2 * k := by
      have h1 : 1020 / r ^ 4 ≤ 1 := by
        rw [div_le_one (pow_pos hr_pos 4)]
        have hr90 : 90 ≤ r := by linarith only [hr_ge, hR]
        have hr2 : 8100 ≤ r ^ 2 := by nlinarith only [hr90]
        nlinarith only [hr2]
      have h1' : 1020 * k / r ^ 4 ≤ k := by
        rw [mul_div_right_comm]; exact mul_le_of_le_one_left hk0 h1
      have h2 : 100 * η * R * k * ballInd (3 * R) (tx μ t) ≤ k := by
        have hbi : ballInd (3 * R) (tx μ t) ≤ 1 := by unfold ballInd; split_ifs <;> norm_num
        have hηR1 : 100 * η * R ≤ 1 := by linarith only [hη3R]
        calc 100 * η * R * k * ballInd (3 * R) (tx μ t)
            ≤ 100 * η * R * k * 1 := mul_le_mul_of_nonneg_left hbi (by positivity)
          _ ≤ 1 * k := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hηR1 hk0
          _ = k := one_mul k
      linarith only [hdu, h1', h2]
    have hsq : ‖latU n₀ s₀ μ R R' t - latU n₀ s₀ μ R R' (t + K)‖ ^ 2 ≤
        2 * k * (1020 * k / r ^ 4 + 100 * η * R * k * ballInd (3 * R) (tx μ t)) := by
      rw [sq]
      exact mul_le_mul hdu_le_k hdu (norm_nonneg _) (by positivity)
    have hprod : ‖scaleVec n₀ s₀ (scaleG μ t) - scaleVec n₀ s₀ (scaleG μ (t + K))‖ *
        ‖latU n₀ s₀ μ R R' t - latU n₀ s₀ μ R R' (t + K)‖ ≤
        k * (1020 * k / r ^ 4 + 100 * η * R * k * ballInd (3 * R) (tx μ t)) :=
      mul_le_mul hqdiff hdu (norm_nonneg _) hk0
    have hsum_nn : 0 ≤ k * (1020 * k / r ^ 4 + 100 * η * R * k * ballInd (3 * R) (tx μ t)) :=
      mul_nonneg hk0 (add_nonneg (by positivity) (mul_nonneg (by positivity) (ballInd_nonneg _ _)))
    have hrew : k * (1020 * k / r ^ 4 + 100 * η * R * k * ballInd (3 * R) (tx μ t)) =
        1020 * k ^ 2 / r ^ 4 + 100 * η * R * k ^ 2 * ballInd (3 * R) (tx μ t) := by ring
    rw [← hrew]
    have hθv : Cert2D.theta1 = 0.535 := rfl
    rw [hθv]
    linarith only [hprod, hsq, hsum_nn]
  have hM2 : vM (scaleVec n₀ s₀ (scaleG μ t)) (scaleVec n₀ s₀ (scaleG μ (t + K)))
      (latU n₀ s₀ μ R R' t) (latU n₀ s₀ μ R R' (t + K)) ^ 2 ≤
      800000 * k ^ 4 / r ^ 8 + 8000 * η ^ 2 * R ^ 2 * k ^ 4 * ballInd (3 * R) (tx μ t) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hM_le 2
    rw [sq_abs] at h1
    set A := 1020 * k ^ 2 / r ^ 4
    set B := 100 * η * R * k ^ 2 * ballInd (3 * R) (tx μ t)
    have hAB : (0.6 * (A + B)) ^ 2 ≤ 0.72 * A ^ 2 + 0.72 * B ^ 2 := by
      have hsq := sq_nonneg (A - B)
      linarith only [hsq, show (0.6 * (A + B)) ^ 2 + 0.36 * (A - B) ^ 2 = 0.72 * A ^ 2 + 0.72 * B ^ 2 by ring]
    have hA2 : 0.72 * A ^ 2 ≤ 800000 * k ^ 4 / r ^ 8 := by
      dsimp only [A]; rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hnn : 0 ≤ k ^ 4 / r ^ 8 := by positivity
      linarith only [hnn, show 0.72 * (1020 ^ 2 * k ^ 4 / r ^ 8) = 749088 * (k ^ 4 / r ^ 8) by ring,
        show 800000 * k ^ 4 / r ^ 8 = 800000 * (k ^ 4 / r ^ 8) by ring]
    have hB2 : 0.72 * B ^ 2 ≤ 8000 * η ^ 2 * R ^ 2 * k ^ 4 * ballInd (3 * R) (tx μ t) := by
      have hbi2 : ballInd (3 * R) (tx μ t) ^ 2 = ballInd (3 * R) (tx μ t) := by
        unfold ballInd; split_ifs <;> norm_num
      dsimp only [B]
      have heq : 0.72 * (100 * η * R * k ^ 2 * ballInd (3 * R) (tx μ t)) ^ 2 =
          7200 * (η ^ 2 * R ^ 2 * k ^ 4 * ballInd (3 * R) (tx μ t)) := by
        rw [mul_pow, hbi2]; ring
      rw [heq]
      have hnn : 0 ≤ η ^ 2 * R ^ 2 * k ^ 4 * ballInd (3 * R) (tx μ t) :=
        mul_nonneg (by positivity) (ballInd_nonneg _ _)
      linarith only [hnn]
    exact h1.trans (hAB.trans (add_le_add hA2 hB2))
  -- Divide by `8 * vD`:
  have hg10_nn : ∀ x : Mom 2, 0 ≤ g10 R x := fun x => by unfold g10; split_ifs <;> positivity
  by_cases hboth3R' : ‖tx μ t‖ ≤ 3 * R' ∧ ‖tx μ (t + K)‖ ≤ 3 * R'
  · have hw_r : 0.9 * r ^ 2 ≤ wS n₀ s₀ μ t + wS n₀ s₀ μ (t + K) := by
      rw [← norm_latT_sq n₀ s₀ hμ t, ← norm_latT_sq n₀ s₀ hμ (t + K)]
      have h1' : 0.99 * r ≤ ‖latT n₀ s₀ μ t‖ :=
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans (hT_ge t hboth3R'.1)
      have h2' : 0.99 * r ≤ ‖latT n₀ s₀ μ (t + K)‖ :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans (hT_ge (t + K) hboth3R'.2)
      have hs1 := pow_le_pow_left₀ (by positivity) h1' 2
      have hs2 := pow_le_pow_left₀ (by positivity) h2' 2
      have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
      linarith only [hs1, hs2, hr2, show (0.99 * r) ^ 2 = 0.9801 * r ^ 2 by ring]
    set vDval := vD (scaleVec n₀ s₀ (scaleG μ t)) (scaleVec n₀ s₀ (scaleG μ (t + K)))
        (latU n₀ s₀ μ R R' t) (latU n₀ s₀ μ R R' (t + K))
    have h8vD_r : 0.13 * r ^ 2 ≤ 8 * vDval := by linarith only [hD_v, hw_r, sq_nonneg r]
    have h8vD_R : 0.06 * R ^ 2 ≤ 8 * vDval := by linarith only [hD_v, hw_ge.1, hw_ge.2, sq_nonneg R]
    have h8vD_pos : 0 < 8 * vDval := by linarith only [h8vD_R, pow_pos hR0 2]
    have hdiv_le : vM (scaleVec n₀ s₀ (scaleG μ t)) (scaleVec n₀ s₀ (scaleG μ (t + K)))
        (latU n₀ s₀ μ R R' t) (latU n₀ s₀ μ R R' (t + K)) ^ 2 / (8 * vDval) ≤
        (800000 * k ^ 4 / r ^ 8) / (8 * vDval) +
        (8000 * η ^ 2 * R ^ 2 * k ^ 4 * ballInd (3 * R) (tx μ t)) / (8 * vDval) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hM2 h8vD_pos.le
    have hp1 : (800000 * k ^ 4 / r ^ 8) / (8 * vDval) ≤ 20000000 * k ^ 4 * (1 / r ^ 10) := by
      refine (div_le_div₀ (by positivity) le_rfl (by positivity) h8vD_r).trans ?_
      rw [div_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow : r ^ 8 * (0.13 * r ^ 2) = 0.13 * r ^ 10 := by ring
      rw [hpow]
      have hnn : 0 ≤ k ^ 4 * r ^ 10 := by positivity
      linarith only [hnn, show 20000000 * k ^ 4 * (0.13 * r ^ 10) = 2600000 * (k ^ 4 * r ^ 10) by ring,
        show 800000 * k ^ 4 * r ^ 10 = 800000 * (k ^ 4 * r ^ 10) by ring]
    have hp2 : (8000 * η ^ 2 * R ^ 2 * k ^ 4 * ballInd (3 * R) (tx μ t)) / (8 * vDval) ≤
        500000 * η ^ 2 * k ^ 4 * ballInd (3 * R) (tx μ t) := by
      have hbi_nn : 0 ≤ ballInd (3 * R) (tx μ t) := ballInd_nonneg _ _
      refine (div_le_div₀ (by positivity) le_rfl (by positivity) h8vD_R).trans ?_
      rw [div_le_iff₀ (by positivity)]
      have hnn : 0 ≤ η ^ 2 * R ^ 2 * k ^ 4 * ballInd (3 * R) (tx μ t) := by positivity
      linarith only [hnn, show 500000 * η ^ 2 * k ^ 4 * ballInd (3 * R) (tx μ t) * (0.06 * R ^ 2) =
        30000 * (η ^ 2 * R ^ 2 * k ^ 4 * ballInd (3 * R) (tx μ t)) by ring,
        show 8000 * η ^ 2 * R ^ 2 * k ^ 4 * ballInd (3 * R) (tx μ t) =
        8000 * (η ^ 2 * R ^ 2 * k ^ 4 * ballInd (3 * R) (tx μ t)) by ring]
    have hr10 : 1 / r ^ 10 ≤ g10 R (tx μ t) + g10 R (tx μ (t + K)) := by
      rcases min_choice ‖tx μ t‖ ‖tx μ (t + K)‖ with hm | hm
      · have hg : g10 R (tx μ t) = 1 / r ^ 10 := by
          unfold g10; rw [ite_eq_left hboth_x.1, ← hm]
        linarith [hg, hg10_nn (tx μ (t + K))]
      · have hg : g10 R (tx μ (t + K)) = 1 / r ^ 10 := by
          unfold g10; rw [ite_eq_left hboth_x.2, ← hm]
        linarith [hg, hg10_nn (tx μ t)]
    have hp1' : 20000000 * k ^ 4 * (1 / r ^ 10) ≤
        20000000 * k ^ 4 * (g10 R (tx μ t) + g10 R (tx μ (t + K))) :=
      mul_le_mul_of_nonneg_left hr10 (by positivity)
    linarith only [hdiv_le, hp1, hp1', hp2]
  · -- When `¬ (‖tx μ t‖ ≤ 3 * R' ∧ ‖tx μ (t + K)‖ ≤ 3 * R')`, BOTH `‖tx μ t‖ ≥ 2 * R'` and `‖tx μ (t + K)‖ ≥ 2 * R'`,
    -- so `latU t = 0` and `latU (t + K) = 0`, hence `vM = 0`!
    have hboth2R' : 2 * R' ≤ ‖tx μ t‖ ∧ 2 * R' ≤ ‖tx μ (t + K)‖ := by
      have htri1 : ‖tx μ (t + K)‖ ≤ ‖tx μ t‖ + k := norm_tx_add_le hμ t K
      have htri2 : ‖tx μ t‖ ≤ ‖tx μ (t + K)‖ + k := by
        have := norm_tx_add_le hμ (t + K) (-K)
        rw [norm_tx_neg hμ, add_neg_cancel_right] at this; exact this
      rcases not_and_or.1 hboth3R' with h1 | h2
      · have h1' := not_le.1 h1; exact ⟨by linarith, by linarith⟩
      · have h2' := not_le.1 h2; exact ⟨by linarith, by linarith⟩
    have hU0 : ∀ x : TorMom 2, 2 * R' ≤ ‖tx μ x‖ → latU n₀ s₀ μ R R' x = 0 := by
      intro x hx
      have hT2R : 2 * R ≤ ‖latT n₀ s₀ μ x‖ := by
        have hco := hcoer1 x (by linarith)
        rw [← norm_latT_sq n₀ s₀ hμ] at hco
        nlinarith [norm_nonneg (latT n₀ s₀ μ x)]
      unfold latU
      rw [psi1_eq_zero ((le_div_iff₀ hR'0).2 hx), psi1_eq_zero ((le_div_iff₀ hR0).2 hT2R),
        zero_smul, zero_smul, add_zero]
    have hvM0 : vM (scaleVec n₀ s₀ (scaleG μ t)) (scaleVec n₀ s₀ (scaleG μ (t + K)))
        (latU n₀ s₀ μ R R' t) (latU n₀ s₀ μ R R' (t + K)) = 0 := by
      unfold vM
      rw [hU0 t hboth2R'.1, hU0 (t + K) hboth2R'.2, sub_zero, sub_zero, sub_self]
      ring
    rw [hvM0, zero_pow two_ne_zero, zero_div]
    exact add_nonneg (mul_nonneg (by positivity) (add_nonneg (hg10_nn _) (hg10_nn _)))
      (mul_nonneg (by positivity) (ballInd_nonneg _ _))

/-- `beta0 Cert2D.theta1 K x ≤ 0` when both `‖x‖ ≥ 1` and `‖x + K‖ ≥ 1`. -/
private lemma beta0_nonpos_535 (K x : Mom 2) (h1 : 1 ≤ ‖x‖) (h2 : 1 ≤ ‖x + K‖) :
    beta0 Cert2D.theta1 K x ≤ 0 := by
  have hn1 : negE wSq 1 x = 0 := max_eq_left (by unfold wSq; nlinarith)
  have hn2 : negE wSq 1 (x + K) = 0 := max_eq_left (by unfold wSq; nlinarith)
  have hD : 0 ≤ pairD wSq 1 (Phi0 Cert2D.theta1) x (x + K) :=
    le_trans (by positivity) (Cert2D.lemma_5_5.2 x (x + K))
  have hF : pairF wSq 1 x (x + K) = 0 := by rw [pairF, hn1, hn2]; norm_num
  rw [beta0, pairBeta, hF]
  have := div_nonneg (sq_nonneg (2 * 0 + 2 * pairB Cert2D.theta1 wSq x (x + K) - pairG (Phi0 Cert2D.theta1) x (x + K)))
    (by linarith : (0 : ℝ) ≤ 8 * pairD wSq 1 (Phi0 Cert2D.theta1) x (x + K))
  linarith

/-- Lower bound on `J0 Cert2D.theta1 K` from `Cert2D.prop_5_6`: `≥ 0.00015 * min (‖K‖^2) 1`. -/
private lemma J0_lower_535 {K : Mom 2} (hK : K ≠ 0) :
    Integrable (beta0 Cert2D.theta1 K) (momMeasure 2) ∧
      0.00015 * min (‖K‖ ^ 2) 1 ≤ ∫ p, beta0 Cert2D.theta1 K p ∂momMeasure 2 := by
  obtain ⟨hint, hH⟩ := Cert2D.prop_5_6 K hK
  refine ⟨hint, ?_⟩
  have hk : 0 < ‖K‖ := norm_pos_iff.mpr hK
  have hden : 0 < 1 / (4 * Real.pi) * ‖K‖ ^ 2 := by have := Real.pi_pos; positivity
  rw [Hfun, J0, le_div_iff₀ hden] at hH
  have hmin : min (‖K‖ ^ 2) 1 ≤ min 1 (4 / ‖K‖ ^ 2) * ‖K‖ ^ 2 := by
    rw [min_mul_of_nonneg _ _ (sq_nonneg ‖K‖), one_mul, div_mul_cancel₀ _ (pow_pos hk 2).ne']
    exact le_min (min_le_left _ _) ((min_le_right _ _).trans (by norm_num))
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have h1 : 0.020 / (4 * Real.pi) * min (‖K‖ ^ 2) 1 ≤ 8 * ∫ p, beta0 Cert2D.theta1 K p ∂momMeasure 2 := by
    calc 0.020 / (4 * Real.pi) * min (‖K‖ ^ 2) 1
        ≤ 0.020 / (4 * Real.pi) * (min 1 (4 / ‖K‖ ^ 2) * ‖K‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmin (by positivity)
      _ = 0.020 * min 1 (4 / ‖K‖ ^ 2) * (1 / (4 * Real.pi) * ‖K‖ ^ 2) := by ring
      _ ≤ 8 * ∫ p, beta0 Cert2D.theta1 K p ∂momMeasure 2 := hH
  have h2 : 8 * 0.00015 ≤ 0.020 / (4 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hmnn : 0 ≤ min (‖K‖ ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
  have h3 := mul_le_mul_of_nonneg_right h2 hmnn
  linarith

/-- Continuity of `Tmap` on `{x | ‖x‖ ≤ U}` whenever `η * U ≤ 1 / 2`. -/
private lemma continuousOn_Tmap_ball {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η U : ℝ}
    (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hηU : η * U ≤ 1 / 2) :
    ContinuousOn (Tmap n₀ s₀ μ) (Metric.closedBall 0 U) := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have hfT_cont : ∀ u : ℝ, |u| ≤ U → ContinuousAt (fT n₀ s₀ μ) u := fun u hu =>
    (hasDerivAt_fT hn hs hμ hη ((mul_le_mul_of_nonneg_left hu hη0).trans hηU)).continuousAt
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp_continuousOn ?_
  rw [continuousOn_pi]
  intro a x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hxa : |x a| ≤ U := (show |x a| ≤ ‖x‖ by simpa using PiLp.norm_apply_le x a).trans hx
  exact (hfT_cont (x a) hxa).comp_continuousWithinAt (f := fun y : Mom 2 => y a)
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) a).continuousWithinAt)

/-- Helper A for Case 1: main continuum integral over `Ω_x = {x | ‖x‖ ≤ 2R ∧ ‖Tmap x‖ ≤ R ∧ ‖Tmap (x + Kx)‖ ≤ R}`. -/
private lemma integral_core_main_ge {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R : ℝ}
    (hμ : 0 < μ) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hR : 200 ≤ R) (hηR : η * (3 * R) ≤ 1 / 100)
    {Kx : Mom 2} (hKx : Kx ≠ 0) (hKR : ‖Kx‖ ≤ R / 2) :
    let Ω_x : Set (Mom 2) :=
      {x | ‖x‖ ≤ 2 * R ∧ ‖Tmap n₀ s₀ μ x‖ ≤ R ∧ ‖Tmap n₀ s₀ μ (x + Kx)‖ ≤ R}
    let fMain : Mom 2 → ℝ := Ω_x.indicator (fun x => beta0 Cert2D.theta1 Kx (Tmap n₀ s₀ μ x))
    Integrable fMain (momMeasure 2) ∧
      0.00015 * min (‖Kx‖ ^ 2) 1 - 6000000 * η ^ 2 * R ^ 7 * min (‖Kx‖ ^ 2) 1 ≤
        ∫ x, fMain x ∂momMeasure 2 := by
  intro Ω_x fMain
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have hR0 : 0 < R := by linarith
  have hk : 0 < ‖Kx‖ := norm_pos_iff.mpr hKx
  let e : (ℝ × ℝ) ≃ᵐ Mom 2 :=
    ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm).trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  let B : Set (Mom 2) := e '' (Set.Icc (-(2 * R)) (2 * R) ×ˢ Set.Icc (-(2 * R)) (2 * R))
  have hB_meas : MeasurableSet B := by
    have hBeq : B = e.symm ⁻¹' (Set.Icc (-(2 * R)) (2 * R) ×ˢ Set.Icc (-(2 * R)) (2 * R)) := by
      ext x; constructor
      · rintro ⟨z, hz, rfl⟩; simpa using hz
      · intro hx; exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    rw [hBeq]; exact e.symm.measurable (measurableSet_Icc.prod measurableSet_Icc)
  have hΩ_sub_ball : Ω_x ⊆ Metric.closedBall 0 (2 * R) := fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hx.1
  have hball_sub_B : Metric.closedBall (0 : Mom 2) (2 * R) ⊆ B := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    refine ⟨(x 0, x 1), ⟨abs_le.1 ?_, abs_le.1 ?_⟩, ?_⟩
    · exact (show |x 0| ≤ ‖x‖ by simpa using PiLp.norm_apply_le x 0).trans hx
    · exact (show |x 1| ≤ ‖x‖ by simpa using PiLp.norm_apply_le x 1).trans hx
    · refine PiLp.ext fun a => ?_; fin_cases a <;> simp [e]
  have hΩ_sub_B : Ω_x ⊆ B := hΩ_sub_ball.trans hball_sub_B
  -- `Ω_x` is closed (and compact), so `S_v = Tmap '' Ω_x` is compact (and measurable).
  have hT_cont : ContinuousOn (Tmap n₀ s₀ μ) (Metric.closedBall 0 (3 * R)) :=
    continuousOn_Tmap_ball hn hs hμ hη (by linarith)
  have hΩ_compact : IsCompact Ω_x := by
    refine (isCompact_closedBall (0 : Mom 2) (2 * R)).of_isClosed_subset ?_ hΩ_sub_ball
    have h1 : IsClosed (Metric.closedBall (0 : Mom 2) (2 * R)) := Metric.isClosed_closedBall
    have h2 : ContinuousOn (fun x => ‖Tmap n₀ s₀ μ x‖) (Metric.closedBall 0 (2 * R)) :=
      (hT_cont.mono (Metric.closedBall_subset_closedBall (by linarith))).norm
    have h3 : ContinuousOn (fun x => ‖Tmap n₀ s₀ μ (x + Kx)‖) (Metric.closedBall 0 (2 * R)) := by
      refine (hT_cont.comp (continuous_id.add continuous_const).continuousOn ?_).norm
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      exact (norm_add_le x Kx).trans (by linarith)
    have hΩ_eq : Ω_x = (Metric.closedBall 0 (2 * R) ∩ {x | ‖Tmap n₀ s₀ μ x‖ ≤ R}) ∩
        (Metric.closedBall 0 (2 * R) ∩ {x | ‖Tmap n₀ s₀ μ (x + Kx)‖ ≤ R}) := by
      ext x; simp only [Ω_x, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq]
      tauto
    rw [hΩ_eq]
    exact (h2.preimage_isClosed_of_isClosed h1 isClosed_Iic).inter
      (h3.preimage_isClosed_of_isClosed h1 isClosed_Iic)
  have hΩ_meas : MeasurableSet Ω_x := hΩ_compact.isClosed.measurableSet
  set S_v : Set (Mom 2) := Tmap n₀ s₀ μ '' Ω_x
  have hSv_compact : IsCompact S_v :=
    hΩ_compact.image_of_continuousOn (hT_cont.mono (hΩ_sub_ball.trans (Metric.closedBall_subset_closedBall (by linarith))))
  have hSv_meas : MeasurableSet S_v := hSv_compact.isClosed.measurableSet
  have hSv_sub_TB : S_v ⊆ Tmap n₀ s₀ μ '' B := Set.image_mono hΩ_sub_B
  have hSv_sub_ballR : S_v ⊆ Metric.closedBall 0 R := by
    rintro v ⟨x, hx, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2.1
  -- `Tmap` is injective on `B`
  have hT_inj : Set.InjOn (Tmap n₀ s₀ μ) B := by
    have hf_mono := fT_strictMonoOn hn hs hμ hη (by positivity : 0 ≤ 2 * R) (by linarith : η * (2 * R) ≤ 1 / 2)
    rintro x ⟨⟨x₀, x₁⟩, ⟨hx₀, hx₁⟩, rfl⟩ y ⟨⟨y₀, y₁⟩, ⟨hy₀, hy₁⟩, rfl⟩ hxy
    dsimp only at hx₀ hx₁ hy₀ hy₁
    have h0 : fT n₀ s₀ μ x₀ = fT n₀ s₀ μ y₀ := by
      have := congrArg (fun p : Mom 2 => p 0) hxy; simpa [Tmap, e] using this
    have h1 : fT n₀ s₀ μ x₁ = fT n₀ s₀ μ y₁ := by
      have := congrArg (fun p : Mom 2 => p 1) hxy; simpa [Tmap, e] using this
    rw [hf_mono.injOn hx₀ hy₀ h0, hf_mono.injOn hx₁ hy₁ h1]
  -- Every `v` with `‖v‖ < 1 ∨ ‖v + Kx‖ < 1` lies in `S_v`!
  have hSv_covers : ∀ v : Mom 2, ‖v‖ < 1 ∨ ‖v + Kx‖ < 1 → v ∈ S_v := by
    intro v hv
    have hv_bd : ‖v‖ ≤ 0.6 * R := by
      rcases hv with h1 | h2
      · linarith
      · have htri : ‖v‖ ≤ ‖v + Kx‖ + ‖Kx‖ := by
          have := norm_sub_le (v + Kx) Kx; rw [add_sub_cancel_right] at this; exact this
        linarith
    have hf_cont_Icc : ContinuousOn (fT n₀ s₀ μ) (Set.Icc (-(2 * R)) (2 * R)) := fun u hu =>
      (hasDerivAt_fT hn hs hμ hη ((mul_le_mul_of_nonneg_left (abs_le.2 hu) hη0).trans (by linarith))).continuousAt.continuousWithinAt
    have hf_ge_end : 1.8 * R ≤ fT n₀ s₀ μ (2 * R) := by
      have h1 := abs_fT_sub_diff_le hn hs hμ hη (by positivity : 0 ≤ 2 * R) (by linarith : η * (2 * R) ≤ 1 / 2)
        (u := 0) (v := 2 * R) (by rw [abs_zero]; positivity) (by rw [abs_of_nonneg (by positivity)])
      rw [fT_zero, sub_zero, sub_zero, abs_of_nonneg (by positivity : 0 ≤ 2 * R)] at h1
      have h2 : (1 / 3) * η ^ 2 * (2 * R) ^ 2 ≤ 0.1 := by
        have := pow_le_pow_left₀ (by positivity : 0 ≤ η * (3 * R)) hηR 2
        rw [mul_pow] at this; nlinarith
      have h3 : |fT n₀ s₀ μ (2 * R) - 2 * R| ≤ 0.2 * R :=
        h1.trans (by nlinarith [show 0 ≤ 2 * R by positivity])
      linarith [(abs_le.1 h3).1]
    have hfind : ∀ a : Fin 2, ∃ u ∈ Set.Icc (-(2 * R)) (2 * R), fT n₀ s₀ μ u = v a := by
      intro a
      have hva : |v a| ≤ 0.6 * R := (show |v a| ≤ ‖v‖ by simpa using PiLp.norm_apply_le v a).trans hv_bd
      have hmem : v a ∈ Set.Icc (fT n₀ s₀ μ (-(2 * R))) (fT n₀ s₀ μ (2 * R)) := by
        rw [fT_neg]; exact ⟨by linarith [(abs_le.1 hva).1], by linarith [(abs_le.1 hva).2]⟩
      exact intermediate_value_Icc (by linarith) hf_cont_Icc hmem
    choose u hu_mem hu_eq using hfind
    let x : Mom 2 := WithLp.toLp 2 u
    have hx_T : Tmap n₀ s₀ μ x = v := by
      refine PiLp.ext fun a => ?_; exact hu_eq a
    have hx_le_3R : ‖x‖ ≤ 3 * R := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h0 : x 0 ^ 2 ≤ (2 * R) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 (hu_mem 0)) 2
      have h1 : x 1 ^ 2 ≤ (2 * R) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 (hu_mem 1)) 2
      nlinarith
    have hx_close : ‖v - x‖ ≤ 0.01 * ‖x‖ := by
      rw [← hx_T]
      have h1 : ‖Tmap n₀ s₀ μ x - x‖ ≤ (1 / 3) * η ^ 2 * (3 * R) ^ 2 * ‖x‖ := by
        have hsum : ‖Tmap n₀ s₀ μ x - x‖ ^ 2 ≤ ((1 / 3) * η ^ 2 * (3 * R) ^ 2 * ‖x‖) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
          refine Finset.sum_le_sum fun a _ => ?_
          have hxa : |x a| ≤ 3 * R := (show |x a| ≤ ‖x‖ by simpa using PiLp.norm_apply_le x a).trans hx_le_3R
          have ha := abs_fT_sub_diff_le hn hs hμ hη (by positivity : 0 ≤ 3 * R) (by linarith : η * (3 * R) ≤ 1 / 2)
            (u := 0) (v := x a) (by rw [abs_zero]; positivity) hxa
          rw [fT_zero, sub_zero, sub_zero] at ha
          have heq : (Tmap n₀ s₀ μ x - x) a = fT n₀ s₀ μ (x a) - x a := rfl
          rw [heq, ← sq_abs (fT n₀ s₀ μ (x a) - x a), ← mul_pow]
          have : |fT n₀ s₀ μ (x a) - x a| ≤ (1 / 3) * η ^ 2 * (3 * R) ^ 2 * |x a| := by
            simpa [mul_assoc] using ha
          have hsq := pow_le_pow_left₀ (abs_nonneg _) this 2
          simpa [mul_pow, sq_abs] using hsq
        exact le_of_sq_le_sq hsum (by positivity)
      have h2 : (1 / 3) * η ^ 2 * (3 * R) ^ 2 ≤ 0.01 := by
        have := pow_le_pow_left₀ (by positivity : 0 ≤ η * (3 * R)) hηR 2
        rw [mul_pow] at this; nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hx_norm : ‖x‖ ≤ 0.65 * R := by
      have := norm_sub_norm_le x v; rw [norm_sub_rev] at this; linarith
    have hxK_T : ‖Tmap n₀ s₀ μ (x + Kx)‖ ≤ R := by
      rcases hv with h1 | h2
      · have hx2 : ‖x‖ ≤ 2 := by
          have := norm_sub_norm_le x v; rw [norm_sub_rev] at this; linarith
        exact (norm_Tmap_le hn hs hμ (x + Kx)).trans ((norm_add_le x Kx).trans (by linarith))
      · have hdiff : ‖Tmap n₀ s₀ μ (x + Kx) - Tmap n₀ s₀ μ x - Kx‖ ≤ 0.1 * ‖Kx‖ := by
          have hxK3 : ‖x + Kx‖ ≤ 3 * R := (norm_add_le x Kx).trans (by linarith)
          have hsum : ‖(Tmap n₀ s₀ μ (x + Kx) - Tmap n₀ s₀ μ x) - Kx‖ ^ 2 ≤
              ((1 / 3) * η ^ 2 * (3 * R) ^ 2 * ‖Kx‖) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
            refine Finset.sum_le_sum fun a _ => ?_
            have h1' : |(x + Kx) a| ≤ 3 * R := (show |(x + Kx) a| ≤ ‖x + Kx‖ by simpa using PiLp.norm_apply_le (x + Kx) a).trans hxK3
            have h2' : |x a| ≤ 3 * R := (show |x a| ≤ ‖x‖ by simpa using PiLp.norm_apply_le x a).trans hx_le_3R
            have ha := abs_fT_sub_diff_le hn hs hμ hη (by positivity : 0 ≤ 3 * R) (by linarith : η * (3 * R) ≤ 1 / 2)
              (u := x a) (v := (x + Kx) a) h2' h1'
            have hsub : (x + Kx) a - x a = Kx a := by rw [PiLp.add_apply]; ring
            rw [hsub] at ha
            have heq : ((Tmap n₀ s₀ μ (x + Kx) - Tmap n₀ s₀ μ x) - Kx) a =
                (fT n₀ s₀ μ ((x + Kx) a) - fT n₀ s₀ μ (x a)) - Kx a := rfl
            rw [heq, ← sq_abs, ← mul_pow]
            have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
            simpa [mul_pow, sq_abs] using hsq
          have h1' := le_of_sq_le_sq hsum (by positivity)
          have h2' : (1 / 3) * η ^ 2 * (3 * R) ^ 2 ≤ 0.1 := by
            have := pow_le_pow_left₀ (by positivity : 0 ≤ η * (3 * R)) hηR 2
            rw [mul_pow] at this; nlinarith
          exact h1'.trans (mul_le_mul_of_nonneg_right h2' (norm_nonneg _))
        have htri : ‖Tmap n₀ s₀ μ (x + Kx)‖ ≤ ‖Tmap n₀ s₀ μ (x + Kx) - Tmap n₀ s₀ μ x - Kx‖ + ‖v + Kx‖ := by
          have : Tmap n₀ s₀ μ (x + Kx) = (Tmap n₀ s₀ μ (x + Kx) - Tmap n₀ s₀ μ x - Kx) + (v + Kx) := by
            rw [hx_T]; abel
          conv_lhs => rw [this]
          exact norm_add_le _ _
        linarith
    exact ⟨x, ⟨by linarith, by rw [hx_T]; linarith, hxK_T⟩, hx_T⟩
  -- Measurability & integrability of `beta0`
  obtain ⟨hbeta_int_mom, hJ0_lo⟩ := J0_lower_535 hKx
  have hbeta_meas : Measurable (beta0 Cert2D.theta1 Kx) := by
    have heq : beta0 Cert2D.theta1 Kx = fun p => Cert2D.q4 Cert2D.theta1 (‖p‖ ^ 2) (‖p + Kx‖ ^ 2) (‖Kx‖ ^ 2) / 4 := by
      funext p; have := Cert2D.beta0_eq (by norm_num [Cert2D.theta1] : (0 : ℝ) ≤ Cert2D.theta1) Kx p; linarith
    rw [heq]; exact (Cert2D.measurable_beta4 Cert2D.theta1 Kx).div_const 4
  have hbeta_int_vol : Integrable (beta0 Cert2D.theta1 Kx) volume := by
    have hvol : (volume : Measure (Mom 2)) = ENNReal.ofReal ((2 * Real.pi) ^ 2) • momMeasure 2 := by
      unfold momMeasure
      rw [smul_smul, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
        ENNReal.ofReal_one, one_smul]
    rw [hvol]
    exact hbeta_int_mom.smul_measure ENNReal.ofReal_ne_top
  -- Change of variables on `B` applied to `g := S_v.indicator (beta0 Cert2D.theta1 Kx)`
  let g : Mom 2 → ℝ := S_v.indicator (beta0 Cert2D.theta1 Kx)
  have hg_meas : Measurable g := hbeta_meas.indicator hSv_meas
  have hg_int : IntegrableOn g (Tmap n₀ s₀ μ '' B) volume := (hbeta_int_vol.indicator hSv_meas).integrableOn
  obtain ⟨hcov_int, hcov_eq⟩ := integral_comp_Tmap_box hn hs hμ hη (by positivity : 0 ≤ 2 * R)
    (by linarith : η * (2 * R) ≤ 1 / 2) g hg_meas hg_int
  change IntegrableOn (fun x => (fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1)) * g (Tmap n₀ s₀ μ x)) B volume at hcov_int
  change ∫ v in Tmap n₀ s₀ μ '' B, g v =
      ∫ x in B, (fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1)) * g (Tmap n₀ s₀ μ x) at hcov_eq
  have hfg_eq : ∀ x ∈ B, g (Tmap n₀ s₀ μ x) = fMain x := by
    intro x hx
    dsimp only [g, fMain]
    by_cases hmem : x ∈ Ω_x
    · have hmSv : Tmap n₀ s₀ μ x ∈ S_v := ⟨x, hmem, rfl⟩
      rw [Set.indicator_of_mem hmSv, Set.indicator_of_mem hmem]
    · have hnot : Tmap n₀ s₀ μ x ∉ S_v := by
        rintro ⟨y, hy, hyx⟩
        exact hmem (hT_inj (hΩ_sub_B hy) hx hyx ▸ hy)
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hmem]
  have hfMain_meas : Measurable fMain := (hbeta_meas.comp (measurable_Tmap n₀ s₀ μ)).indicator hΩ_meas
  -- Bound `∫⁻ x in closedBall 0 (2R), |fMain x|` via `lintegral_comp_Tmap_le` + `lintegral_abs_beta0_closedBall_le`
  have hlin_abs : ∫⁻ x, ENNReal.ofReal |fMain x| ∂volume ≤
      ENNReal.ofReal (1200000 * R ^ 5 * min (‖Kx‖ ^ 2) 1) := by
    have hsupp : ∫⁻ x, ENNReal.ofReal |fMain x| ∂volume =
        ∫⁻ x in Metric.closedBall 0 (2 * R), ENNReal.ofReal |fMain x| ∂volume := by
      rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ Metric.closedBall (0 : Mom 2) (2 * R)
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        have : x ∉ Ω_x := fun h => hx (hΩ_sub_ball h)
        simp [fMain, Set.indicator_of_notMem this]
    rw [hsupp]
    let gAbs : Mom 2 → ℝ≥0∞ := fun v => (Metric.closedBall (0 : Mom 2) R).indicator
      (fun v => ENNReal.ofReal |beta0 Cert2D.theta1 Kx v|) v
    have hgAbs_meas : Measurable gAbs :=
      (ENNReal.measurable_ofReal.comp hbeta_meas.abs).indicator Metric.isClosed_closedBall.measurableSet
    have hpt : ∀ x, ENNReal.ofReal |fMain x| ≤ gAbs (Tmap n₀ s₀ μ x) := by
      intro x
      dsimp only [fMain, gAbs]
      by_cases hx : x ∈ Ω_x
      · rw [Set.indicator_of_mem hx,
          Set.indicator_of_mem (Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact hx.2.1))]
      · rw [Set.indicator_of_notMem hx, abs_zero, ENNReal.ofReal_zero]; exact bot_le
    calc ∫⁻ x in Metric.closedBall 0 (2 * R), ENNReal.ofReal |fMain x|
        ≤ ∫⁻ x in Metric.closedBall 0 (2 * R), gAbs (Tmap n₀ s₀ μ x) :=
          setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun x _ => hpt x
      _ ≤ 2 * ∫⁻ v in Metric.closedBall 0 (3 * R), gAbs v :=
          lintegral_comp_Tmap_le hn hs hμ hη (by linarith) (by linarith) gAbs hgAbs_meas
      _ = 2 * ∫⁻ v in Metric.closedBall 0 R, ENNReal.ofReal |beta0 Cert2D.theta1 Kx v| := by
          congr 1
          rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet,
            Measure.restrict_restrict Metric.isClosed_closedBall.measurableSet,
            Set.inter_eq_left.2 (Metric.closedBall_subset_closedBall (by linarith))]
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (600000 * R ^ 5 * min (‖Kx‖ ^ 2) 1) := by
          rw [ENNReal.ofReal_ofNat]
          exact mul_le_mul_right (lintegral_abs_beta0_closedBall_le hKx (by linarith) hKR) _
      _ = ENNReal.ofReal (1200000 * R ^ 5 * min (‖Kx‖ ^ 2) 1) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  have hfMain_int_vol : Integrable fMain volume := by
    refine ⟨hfMain_meas.aestronglyMeasurable, ?_⟩
    have heq : (fun x => ‖fMain x‖ₑ) = fun x => ENNReal.ofReal |fMain x| := by
      ext x; exact Real.enorm_eq_ofReal_abs (fMain x)
    rw [HasFiniteIntegral, heq]
    exact lt_of_le_of_lt hlin_abs ENNReal.ofReal_lt_top
  have hfMain_int_mom : Integrable fMain (momMeasure 2) :=
    hfMain_int_vol.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hfMain_int_mom, ?_⟩
  -- Jacobian bound on `B`: `|fT' (x 0) * fT' (x 1) - 1| ≤ 5 * η ^ 2 * R ^ 2`
  have hjac_diff : ∀ x ∈ B, |fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1) - 1| ≤ 5 * η ^ 2 * R ^ 2 := by
    rintro x ⟨⟨x₀, x₁⟩, ⟨hx₀, hx₁⟩, rfl⟩
    have he0 : (e (x₀, x₁)) 0 = x₀ := by simp [e]
    have he1 : (e (x₀, x₁)) 1 = x₁ := by simp [e]
    rw [he0, he1]
    have h1d : ∀ u, |u| ≤ 2 * R → |fT' n₀ s₀ μ u - 1| ≤ 2 * η ^ 2 * R ^ 2 := by
      intro u hu
      have h1 := abs_fT'_sub_one_le hn hs hμ hη ((mul_le_mul_of_nonneg_left hu hη0).trans (by linarith))
      have h2 : u ^ 2 ≤ 4 * R ^ 2 := by rw [← sq_abs]; nlinarith [pow_le_pow_left₀ (abs_nonneg u) hu 2]
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1 / 3) * η ^ 2)
      have hnn : 0 ≤ η ^ 2 * R ^ 2 := by positivity
      linarith only [h1, h3, hnn, show 1 / 3 * η ^ 2 * (4 * R ^ 2) = 4 / 3 * (η ^ 2 * R ^ 2) by ring]
    have ha := h1d x₀ (abs_le.2 hx₀)
    have hb := h1d x₁ (abs_le.2 hx₁)
    have h2η : 2 * η ^ 2 * R ^ 2 ≤ 1 / 2 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ η * (3 * R)) hηR 2
      rw [mul_pow] at this; nlinarith
    have ha_bd : |fT' n₀ s₀ μ x₀| ≤ 3 / 2 :=
      abs_le.2 ⟨by linarith [(abs_le.1 ha).1], by linarith [(abs_le.1 ha).2]⟩
    have hsp : fT' n₀ s₀ μ x₀ * fT' n₀ s₀ μ x₁ - 1 =
        fT' n₀ s₀ μ x₀ * (fT' n₀ s₀ μ x₁ - 1) + (fT' n₀ s₀ μ x₀ - 1) := by ring
    rw [hsp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hmul := mul_le_mul ha_bd hb (abs_nonneg _) (by norm_num)
    linarith
  -- Compare `∫ x, fMain x ∂volume` with `∫ v in S_v, beta0 v ∂volume`
  have hvol_eq1 : ∫ v in Tmap n₀ s₀ μ '' B, g v = ∫ v in S_v, beta0 Cert2D.theta1 Kx v := by
    dsimp only [g]
    rw [setIntegral_indicator hSv_meas, Set.inter_eq_right.2 hSv_sub_TB]
  have hvol_ge_J0 : (2 * Real.pi) ^ 2 * (0.00015 * min (‖Kx‖ ^ 2) 1) ≤ ∫ v in S_v, beta0 Cert2D.theta1 Kx v := by
    have hfull : ∫ v, beta0 Cert2D.theta1 Kx v ∂volume = (2 * Real.pi) ^ 2 * ∫ v, beta0 Cert2D.theta1 Kx v ∂momMeasure 2 := by
      unfold momMeasure
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      field_simp [Real.pi_ne_zero]
    have hle_Sv : ∫ v, beta0 Cert2D.theta1 Kx v ∂volume ≤ ∫ v in S_v, beta0 Cert2D.theta1 Kx v ∂volume := by
      rw [← integral_indicator hSv_meas]
      refine integral_mono hbeta_int_vol (hbeta_int_vol.indicator hSv_meas) fun v => ?_
      by_cases hv : v ∈ S_v
      · rw [Set.indicator_of_mem hv]
      · rw [Set.indicator_of_notMem hv]
        have hnot : ¬ (‖v‖ < 1 ∨ ‖v + Kx‖ < 1) := fun h => hv (hSv_covers v h)
        push Not at hnot
        exact beta0_nonpos_535 Kx v hnot.1 hnot.2
    calc (2 * Real.pi) ^ 2 * (0.00015 * min (‖Kx‖ ^ 2) 1)
        ≤ (2 * Real.pi) ^ 2 * ∫ v, beta0 Cert2D.theta1 Kx v ∂momMeasure 2 :=
          mul_le_mul_of_nonneg_left hJ0_lo (by positivity)
      _ = ∫ v, beta0 Cert2D.theta1 Kx v ∂volume := hfull.symm
      _ ≤ ∫ v in S_v, beta0 Cert2D.theta1 Kx v ∂volume := hle_Sv
  have hvol_eq2 : ∫ x in B, fMain x = ∫ x, fMain x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      Set.indicator_of_notMem (fun h => hx (hΩ_sub_B h)) _
  have hdiff_int : |(∫ x in B, (fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1)) * g (Tmap n₀ s₀ μ x)) - (∫ x in B, fMain x)| ≤
      6000000 * η ^ 2 * R ^ 7 * min (‖Kx‖ ^ 2) 1 := by
    rw [← integral_sub hcov_int hfMain_int_vol.integrableOn, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ x ∈ B, ‖(fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1)) * g (Tmap n₀ s₀ μ x) - fMain x‖ ≤
        (5 * η ^ 2 * R ^ 2) * |fMain x| := by
      intro x hx
      rw [hfg_eq x hx, show (fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1)) * fMain x - fMain x =
        (fT' n₀ s₀ μ (x 0) * fT' n₀ s₀ μ (x 1) - 1) * fMain x by ring, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hjac_diff x hx) (abs_nonneg _)
    have h1 := setIntegral_mono_on (hcov_int.sub hfMain_int_vol.integrableOn).norm
      (hfMain_int_vol.abs.const_mul (5 * η ^ 2 * R ^ 2)).integrableOn hB_meas hpt
    refine h1.trans ?_
    rw [integral_const_mul]
    have h2 : ∫ x in B, |fMain x| ≤ ∫ x, |fMain x| :=
      setIntegral_le_integral hfMain_int_vol.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    have h3 : ∫ x, |fMain x| ≤ 1200000 * R ^ 5 * min (‖Kx‖ ^ 2) 1 := by
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
        ofReal_integral_eq_lintegral_ofReal hfMain_int_vol.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
      exact hlin_abs
    calc 5 * η ^ 2 * R ^ 2 * ∫ x in B, |fMain x|
        ≤ 5 * η ^ 2 * R ^ 2 * (1200000 * R ^ 5 * min (‖Kx‖ ^ 2) 1) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
      _ = 6000000 * η ^ 2 * R ^ 7 * min (‖Kx‖ ^ 2) 1 := by ring
  -- Divide by `(2 * Real.pi) ^ 2` (which is `≥ 1`)
  have hmom_eq : ∫ x, fMain x ∂momMeasure 2 = ((2 * Real.pi) ^ 2)⁻¹ * ∫ x, fMain x ∂volume := by
    unfold momMeasure
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [hmom_eq]
  have hpi1 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  have hvol_lb : (2 * Real.pi) ^ 2 * (0.00015 * min (‖Kx‖ ^ 2) 1) - 6000000 * η ^ 2 * R ^ 7 * min (‖Kx‖ ^ 2) 1 ≤
      ∫ x, fMain x ∂volume := by
    rw [← hvol_eq2]
    have h1 := (abs_le.1 hdiff_int).2
    linarith [hcov_eq, hvol_eq1, hvol_ge_J0, h1]
  have hmul := mul_le_mul_of_nonneg_left hvol_lb (by positivity : 0 ≤ ((2 * Real.pi) ^ 2)⁻¹)
  rw [mul_sub, inv_mul_cancel_left₀ (by positivity)] at hmul
  have herr_le : ((2 * Real.pi) ^ 2)⁻¹ * (6000000 * η ^ 2 * R ^ 7 * min (‖Kx‖ ^ 2) 1) ≤
      6000000 * η ^ 2 * R ^ 7 * min (‖Kx‖ ^ 2) 1 := by
    refine mul_le_of_le_one_left (by positivity) ?_
    exact inv_le_one_of_one_le₀ hpi1
  linarith

/-- The 7-term core error function on `Mom 2` (restricted to `closedBall 0 (2 * R)`). -/
private def errCoreFun (n₀ s₀ : ℕ) (μ η R : ℝ) (Kx : Mom 2) (x : Mom 2) : ℝ :=
  if ‖x‖ ≤ 2 * R then
    let k := ‖Kx‖
    let v := Tmap n₀ s₀ μ x
    let δ := 5000 * η ^ 2 * R ^ 3 * k
    let E0 := |‖v‖ ^ 2 - 1| + |‖v + Kx‖ ^ 2 - 1|
    let Elat := |w2 n₀ s₀ μ x - 1| + |w2 n₀ s₀ μ (x + Kx) - 1|
    15 * η ^ 2 * R ^ 3 * k * (if |‖v‖ ^ 2 - 1| ≤ (if k ≤ 1 then 8 * k else R ^ 2) then 1 else 0) +
    15 * η ^ 2 * R ^ 2 * k ^ 2 * (if ‖v‖ ≤ R then 1 else 0) +
    25 * k ^ 2 * (if |‖v + Kx‖ ^ 2 - 1| ≤ 10 * η ^ 2 * R ^ 3 * k then 1 else 0) +
    12000 * η ^ 2 * R ^ 3 * k ^ 3 * (if ‖v‖ ≤ R then 1 / E0 else 0) +
    20000000 * η ^ 2 * R ^ 3 * k ^ 5 * (if ‖v‖ ≤ R ∧ δ ≤ E0 then 1 / E0 ^ 2 else 0) +
    4000 * k ^ 4 * (if ‖v‖ ≤ R ∧ E0 < δ then 1 / E0 else 0) +
    4000 * k ^ 4 * (if ‖x‖ ≤ 2 * R ∧ Elat < 2 * δ then 1 / Elat else 0)
  else 0

private lemma errCoreFun_nonneg (n₀ s₀ : ℕ) (μ η R : ℝ) (_hη : 0 ≤ η) (hR : 0 ≤ R) (Kx x : Mom 2) :
    0 ≤ errCoreFun n₀ s₀ μ η R Kx x := by
  unfold errCoreFun
  split_ifs
  · dsimp only
    have h1 : 0 ≤ 15 * η ^ 2 * R ^ 3 * ‖Kx‖ *
        (if |‖Tmap n₀ s₀ μ x‖ ^ 2 - 1| ≤ (if ‖Kx‖ ≤ 1 then 8 * ‖Kx‖ else R ^ 2) then 1 else 0) :=
      mul_nonneg (by positivity) (by split_ifs <;> positivity)
    have h2 : 0 ≤ 15 * η ^ 2 * R ^ 2 * ‖Kx‖ ^ 2 * (if ‖Tmap n₀ s₀ μ x‖ ≤ R then 1 else 0) :=
      mul_nonneg (by positivity) (by split_ifs <;> positivity)
    have h3 : 0 ≤ 25 * ‖Kx‖ ^ 2 * (if |‖Tmap n₀ s₀ μ x + Kx‖ ^ 2 - 1| ≤ 10 * η ^ 2 * R ^ 3 * ‖Kx‖ then 1 else 0) :=
      mul_nonneg (by positivity) (by split_ifs <;> positivity)
    have h4 : 0 ≤ 12000 * η ^ 2 * R ^ 3 * ‖Kx‖ ^ 3 *
        (if ‖Tmap n₀ s₀ μ x‖ ≤ R then 1 / (|‖Tmap n₀ s₀ μ x‖ ^ 2 - 1| + |‖Tmap n₀ s₀ μ x + Kx‖ ^ 2 - 1|) else 0) :=
      mul_nonneg (by positivity) (by split_ifs <;> positivity)
    have h5 : 0 ≤ 20000000 * η ^ 2 * R ^ 3 * ‖Kx‖ ^ 5 *
        (if ‖Tmap n₀ s₀ μ x‖ ≤ R ∧ 5000 * η ^ 2 * R ^ 3 * ‖Kx‖ ≤ |‖Tmap n₀ s₀ μ x‖ ^ 2 - 1| + |‖Tmap n₀ s₀ μ x + Kx‖ ^ 2 - 1|
          then 1 / (|‖Tmap n₀ s₀ μ x‖ ^ 2 - 1| + |‖Tmap n₀ s₀ μ x + Kx‖ ^ 2 - 1|) ^ 2 else 0) :=
      mul_nonneg (by positivity) (by split_ifs <;> positivity)
    have h6 : 0 ≤ 4000 * ‖Kx‖ ^ 4 *
        (if ‖Tmap n₀ s₀ μ x‖ ≤ R ∧ |‖Tmap n₀ s₀ μ x‖ ^ 2 - 1| + |‖Tmap n₀ s₀ μ x + Kx‖ ^ 2 - 1| < 5000 * η ^ 2 * R ^ 3 * ‖Kx‖
          then 1 / (|‖Tmap n₀ s₀ μ x‖ ^ 2 - 1| + |‖Tmap n₀ s₀ μ x + Kx‖ ^ 2 - 1|) else 0) :=
      mul_nonneg (by positivity) (by split_ifs <;> positivity)
    have h7 : 0 ≤ 4000 * ‖Kx‖ ^ 4 *
        (if ‖x‖ ≤ 2 * R ∧ |w2 n₀ s₀ μ x - 1| + |w2 n₀ s₀ μ (x + Kx) - 1| < 2 * (5000 * η ^ 2 * R ^ 3 * ‖Kx‖)
          then 1 / (|w2 n₀ s₀ μ x - 1| + |w2 n₀ s₀ μ (x + Kx) - 1|) else 0) :=
      mul_nonneg (by positivity) (by split_ifs <;> positivity)
    linarith only [h1, h2, h3, h4, h5, h6, h7]
  · exact le_rfl

/-- Helper B for Case 1: integrability and integral bound `≤ 10^9 * η * R^6 * min (k^2) 1` for `errCoreFun`. -/
private lemma integral_core_err_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R : ℝ}
    (hμ : 0 < μ) (hηpos : 0 < η) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η) (hR : 200 ≤ R)
    (hηR : η * (10 * R) ≤ 1 / 100) (hηR2 : η ^ 2 * R ^ 2 ≤ 1 / 100000)
    {Kx : Mom 2} (hKx : Kx ≠ 0) (hKR : ‖Kx‖ ≤ R / 2) :
    Integrable (errCoreFun n₀ s₀ μ η R Kx) (momMeasure 2) ∧
      ∫ x, errCoreFun n₀ s₀ μ η R Kx x ∂momMeasure 2 ≤ 10 ^ 9 * η * R ^ 6 * min (‖Kx‖ ^ 2) 1 := by
  set k := ‖Kx‖
  have hk : 0 < k := norm_pos_iff.mpr hKx
  have hR0 : 0 < R := by linarith
  have hη1 : η ≤ 1 := by nlinarith
  have hηsq : η ^ 2 ≤ η := by nlinarith
  set δ := 5000 * η ^ 2 * R ^ 3 * k
  have hδ : 0 < δ := by positivity
  -- Elementary `k^p ≤ R^p * min (k^2) 1` helpers
  have hk2_min : k ^ 2 ≤ R ^ 2 * min (k ^ 2) 1 := by
    rcases le_or_gt k 1 with h | h
    · rw [min_eq_left (by nlinarith)]
      have h1 : (1 : ℝ) ≤ R ^ 2 := by nlinarith
      nlinarith [sq_nonneg k]
    · rw [min_eq_right (by nlinarith)]; nlinarith
  have hk3_min : k ^ 3 ≤ R ^ 3 * min (k ^ 2) 1 := by
    rcases le_or_gt k 1 with h | h
    · rw [min_eq_left (by nlinarith)]
      have h1 : k ^ 3 ≤ k ^ 2 := by nlinarith [sq_nonneg k]
      have h2 : 1 ≤ R ^ 3 := by nlinarith
      nlinarith [sq_nonneg k]
    · rw [min_eq_right (by nlinarith)]
      have : k ^ 3 ≤ (R / 2) ^ 3 := pow_le_pow_left₀ hk.le hKR 3
      nlinarith [pow_nonneg hR0.le 3]
  -- Define the 7 nonnegative pieces on `closedBall 0 (2 * R)`
  let E0f : Mom 2 → ℝ := fun v => |‖v‖ ^ 2 - 1| + |‖v + Kx‖ ^ 2 - 1|
  let Elatf : Mom 2 → ℝ := fun x => |w2 n₀ s₀ μ x - 1| + |w2 n₀ s₀ μ (x + Kx) - 1|
  have hE0_meas : Measurable E0f :=
    ((measurable_norm.pow_const 2).sub measurable_const).abs.add
      (((measurable_id.add_const Kx).norm.pow_const 2).sub measurable_const).abs
  have hw2_meas : Measurable (w2 n₀ s₀ μ) := by
    unfold w2
    exact ((continuous_W1 n₀ s₀ μ).measurable.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable).add
      ((continuous_W1 n₀ s₀ μ).measurable.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable)
  have hElat_meas : Measurable Elatf :=
    (hw2_meas.sub measurable_const).abs.add ((hw2_meas.comp (measurable_id.add_const Kx)).sub measurable_const).abs
  let B2 := Metric.closedBall (0 : Mom 2) (2 * R)
  have hB2_meas : MeasurableSet B2 := Metric.isClosed_closedBall.measurableSet
  let f1 : Mom 2 → ℝ := fun v => 15 * η ^ 2 * R ^ 3 * k * (if |‖v‖ ^ 2 - 1| ≤ (if k ≤ 1 then 8 * k else R ^ 2) then 1 else 0)
  let f2 : Mom 2 → ℝ := fun v => 15 * η ^ 2 * R ^ 2 * k ^ 2 * (if ‖v‖ ≤ R then 1 else 0)
  let f3 : Mom 2 → ℝ := fun v => 25 * k ^ 2 * (if |‖v + Kx‖ ^ 2 - 1| ≤ 10 * η ^ 2 * R ^ 3 * k then 1 else 0)
  let f4 : Mom 2 → ℝ := fun v => 12000 * η ^ 2 * R ^ 3 * k ^ 3 * (if ‖v‖ ≤ R then 1 / E0f v else 0)
  let f5 : Mom 2 → ℝ := fun v => 20000000 * η ^ 2 * R ^ 3 * k ^ 5 * (if ‖v‖ ≤ R ∧ δ ≤ E0f v then 1 / E0f v ^ 2 else 0)
  let f6 : Mom 2 → ℝ := fun v => 4000 * k ^ 4 * (if ‖v‖ ≤ R ∧ E0f v < δ then 1 / E0f v else 0)
  let f7 : Mom 2 → ℝ := fun x => 4000 * k ^ 4 * (if ‖x‖ ≤ 2 * R ∧ Elatf x < 2 * δ then 1 / Elatf x else 0)
  have hmeas_v : ∀ i : Fin 6, Measurable (match i with
      | 0 => f1 | 1 => f2 | 2 => f3 | 3 => f4 | 4 => f5 | 5 => f6) := by
    intro i; fin_cases i
    · exact measurable_const.mul (Measurable.ite (measurableSet_le ((measurable_norm.pow_const 2).sub measurable_const).abs measurable_const) measurable_const measurable_const)
    · exact measurable_const.mul (Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const measurable_const)
    · exact measurable_const.mul (Measurable.ite (measurableSet_le (((measurable_id.add_const Kx).norm.pow_const 2).sub measurable_const).abs measurable_const) measurable_const measurable_const)
    · exact measurable_const.mul (Measurable.ite (measurableSet_le measurable_norm measurable_const) (measurable_const.div hE0_meas) measurable_const)
    · exact measurable_const.mul (Measurable.ite ((measurableSet_le measurable_norm measurable_const).inter (measurableSet_le measurable_const hE0_meas)) (measurable_const.div (hE0_meas.pow_const 2)) measurable_const)
    · exact measurable_const.mul (Measurable.ite ((measurableSet_le measurable_norm measurable_const).inter (measurableSet_lt hE0_meas measurable_const)) (measurable_const.div hE0_meas) measurable_const)
  have hf7_meas : Measurable f7 :=
    measurable_const.mul (Measurable.ite ((measurableSet_le measurable_norm measurable_const).inter (measurableSet_lt hElat_meas measurable_const))
      (measurable_const.div hElat_meas) measurable_const)
  have hT_meas : Measurable (Tmap n₀ s₀ μ) := measurable_Tmap n₀ s₀ μ
  have herr_meas : Measurable (errCoreFun n₀ s₀ μ η R Kx) := by
    have heq : errCoreFun n₀ s₀ μ η R Kx = fun x => if ‖x‖ ≤ 2 * R then
        f1 (Tmap n₀ s₀ μ x) + f2 (Tmap n₀ s₀ μ x) + f3 (Tmap n₀ s₀ μ x) +
        f4 (Tmap n₀ s₀ μ x) + f5 (Tmap n₀ s₀ μ x) + f6 (Tmap n₀ s₀ μ x) + f7 x else 0 := rfl
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
      (((((((hmeas_v 0).comp hT_meas).add ((hmeas_v 1).comp hT_meas)).add ((hmeas_v 2).comp hT_meas)).add
        ((hmeas_v 3).comp hT_meas)).add ((hmeas_v 4).comp hT_meas)).add ((hmeas_v 5).comp hT_meas) |>.add hf7_meas)
      measurable_const
  -- Bound each of the 7 `lintegral`s over `B2` wrt `volume`:
  have hL1 : ∫⁻ x in B2, ENNReal.ofReal (f1 (Tmap n₀ s₀ μ x)) ≤ ENNReal.ofReal (2000 * η * R ^ 6 * min (k ^ 2) 1) := by
    refine (lintegral_comp_Tmap_le hn hs hμ hη (by linarith) (by linarith) (fun v => ENNReal.ofReal (f1 v))
      (ENNReal.measurable_ofReal.comp (hmeas_v 0))).trans ?_
    set w := if k ≤ 1 then 8 * k else R ^ 2
    have hw0 : 0 ≤ w := by dsimp only [w]; split_ifs <;> positivity
    have hset : ∫⁻ v in Metric.closedBall 0 (3 * R), ENNReal.ofReal (f1 v) ≤
        ENNReal.ofReal (15 * η ^ 2 * R ^ 3 * k) * (volume : Measure (Mom 2)) {v | |‖v‖ ^ 2 - 1| ≤ w} := by
      have hm : MeasurableSet {v : Mom 2 | |‖v‖ ^ 2 - 1| ≤ w} :=
        measurableSet_le ((measurable_norm.pow_const 2).sub measurable_const).abs measurable_const
      calc ∫⁻ v in Metric.closedBall 0 (3 * R), ENNReal.ofReal (f1 v)
          ≤ ∫⁻ v, ENNReal.ofReal (f1 v) := setLIntegral_le_lintegral _ _
        _ = ∫⁻ v, ({v : Mom 2 | |‖v‖ ^ 2 - 1| ≤ w}).indicator (fun _ => ENNReal.ofReal (15 * η ^ 2 * R ^ 3 * k)) v := by
            refine lintegral_congr fun v => ?_
            dsimp only [f1]
            by_cases h : |‖v‖ ^ 2 - 1| ≤ w
            · rw [ite_eq_left h, mul_one, Set.indicator_of_mem (show v ∈ {v : Mom 2 | |‖v‖ ^ 2 - 1| ≤ w} from h)]
            · rw [ite_eq_right h, mul_zero, ENNReal.ofReal_zero,
                Set.indicator_of_notMem (show v ∉ {v : Mom 2 | |‖v‖ ^ 2 - 1| ≤ w} from h)]
        _ = ENNReal.ofReal (15 * η ^ 2 * R ^ 3 * k) * volume {v : Mom 2 | |‖v‖ ^ 2 - 1| ≤ w} :=
            lintegral_indicator_const hm _
    calc 2 * ∫⁻ v in Metric.closedBall 0 (3 * R), ENNReal.ofReal (f1 v)
        ≤ 2 * (ENNReal.ofReal (15 * η ^ 2 * R ^ 3 * k) * ENNReal.ofReal (8 * w)) :=
          mul_le_mul_right (hset.trans (mul_le_mul_right (volume_annulus_le zero_le_one hw0) _)) _
      _ = ENNReal.ofReal (240 * η ^ 2 * R ^ 3 * k * w) := by
          conv_lhs => rw [← ENNReal.ofReal_ofNat 2]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ ≤ ENNReal.ofReal (2000 * η * R ^ 6 * min (k ^ 2) 1) := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [w]
          split_ifs with hk1
          · rw [min_eq_left (by nlinarith)]
            have h1 : 240 * η ^ 2 * R ^ 3 * k * (8 * k) = 1920 * η ^ 2 * R ^ 3 * k ^ 2 := by ring
            rw [h1]
            have hR3 : R ^ 3 ≤ R ^ 6 := pow_le_pow_right₀ (by linarith) (by decide : 3 ≤ 6)
            have : η ^ 2 * R ^ 3 ≤ η * R ^ 6 := mul_le_mul hηsq hR3 (by positivity) hηpos.le
            nlinarith [sq_nonneg k]
          · rw [min_eq_right (by nlinarith)]
            have : 240 * η ^ 2 * R ^ 3 * k * R ^ 2 ≤ 120 * η ^ 2 * R ^ 6 := by
              have h1 := mul_le_mul_of_nonneg_left hKR (by positivity : 0 ≤ 240 * η ^ 2 * R ^ 5)
              linarith [show 240 * η ^ 2 * R ^ 5 * k = 240 * η ^ 2 * R ^ 3 * k * R ^ 2 by ring,
                show 240 * η ^ 2 * R ^ 5 * (R / 2) = 120 * η ^ 2 * R ^ 6 by ring]
            nlinarith [pow_nonneg hR0.le 6]
  have hL2 : ∫⁻ x in B2, ENNReal.ofReal (f2 (Tmap n₀ s₀ μ x)) ≤ ENNReal.ofReal (240 * η * R ^ 6 * min (k ^ 2) 1) := by
    refine (lintegral_comp_Tmap_le hn hs hμ hη (by linarith) (by linarith) (fun v => ENNReal.ofReal (f2 v))
      (ENNReal.measurable_ofReal.comp (hmeas_v 1))).trans ?_
    have hvolR : (volume : Measure (Mom 2)) (Metric.closedBall 0 R) ≤ ENNReal.ofReal (8 * R ^ 2) := by
      have hsub : Metric.closedBall (0 : Mom 2) R ⊆ {v : Mom 2 | |‖v‖ ^ 2 - 0| ≤ R ^ 2} := by
        intro v hv; rw [Metric.mem_closedBall, dist_zero_right] at hv
        rw [Set.mem_ofPred_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hv 2
      exact (measure_mono hsub).trans (volume_annulus_le le_rfl (sq_nonneg R))
    have hset : ∫⁻ v in Metric.closedBall 0 (3 * R), ENNReal.ofReal (f2 v) ≤
        ENNReal.ofReal (15 * η ^ 2 * R ^ 2 * k ^ 2) * volume (Metric.closedBall (0 : Mom 2) R) := by
      calc ∫⁻ v in Metric.closedBall 0 (3 * R), ENNReal.ofReal (f2 v)
          ≤ ∫⁻ v, ENNReal.ofReal (f2 v) := setLIntegral_le_lintegral _ _
        _ = ∫⁻ v, (Metric.closedBall (0 : Mom 2) R).indicator (fun _ => ENNReal.ofReal (15 * η ^ 2 * R ^ 2 * k ^ 2)) v := by
            refine lintegral_congr fun v => ?_
            dsimp only [f2]; by_cases h : ‖v‖ ≤ R <;> simp [Metric.mem_closedBall, dist_zero_right, h]
        _ = ENNReal.ofReal (15 * η ^ 2 * R ^ 2 * k ^ 2) * volume (Metric.closedBall (0 : Mom 2) R) :=
            lintegral_indicator_const Metric.isClosed_closedBall.measurableSet _
    calc 2 * ∫⁻ v in Metric.closedBall 0 (3 * R), ENNReal.ofReal (f2 v)
        ≤ 2 * (ENNReal.ofReal (15 * η ^ 2 * R ^ 2 * k ^ 2) * ENNReal.ofReal (8 * R ^ 2)) :=
          mul_le_mul_right (hset.trans (mul_le_mul_right hvolR _)) _
      _ = ENNReal.ofReal (240 * η ^ 2 * R ^ 4 * k ^ 2) := by
          conv_lhs => rw [← ENNReal.ofReal_ofNat 2]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ ≤ ENNReal.ofReal (240 * η * R ^ 6 * min (k ^ 2) 1) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := mul_le_mul_of_nonneg_left hk2_min (by positivity : 0 ≤ 240 * η ^ 2 * R ^ 4)
          have h2 : 240 * η ^ 2 * R ^ 4 * (R ^ 2 * min (k ^ 2) 1) = 240 * η ^ 2 * R ^ 6 * min (k ^ 2) 1 := by ring
          have h3 : 0 ≤ R ^ 6 * min (k ^ 2) 1 := mul_nonneg (by positivity) (le_min (sq_nonneg _) zero_le_one)
          nlinarith
  have hL3 : ∫⁻ x in B2, ENNReal.ofReal (f3 (Tmap n₀ s₀ μ x)) ≤ ENNReal.ofReal (4000 * η * R ^ 6 * min (k ^ 2) 1) := by
    refine (lintegral_comp_Tmap_le hn hs hμ hη (by linarith) (by linarith) (fun v => ENNReal.ofReal (f3 v))
      (ENNReal.measurable_ofReal.comp (hmeas_v 2))).trans ?_
    set w := 10 * η ^ 2 * R ^ 3 * k
    have hw0 : 0 ≤ w := by positivity
    have hvol_sh : (volume : Measure (Mom 2)) {v | |‖v + Kx‖ ^ 2 - 1| ≤ w} ≤ ENNReal.ofReal (8 * w) := by
      have heq : {v : Mom 2 | |‖v + Kx‖ ^ 2 - 1| ≤ w} = (fun v => v + Kx) ⁻¹' {v : Mom 2 | |‖v‖ ^ 2 - 1| ≤ w} := rfl
      rw [heq, measure_preimage_add_right]
      exact volume_annulus_le zero_le_one hw0
    have hm : MeasurableSet {v : Mom 2 | |‖v + Kx‖ ^ 2 - 1| ≤ w} :=
      measurableSet_le (((measurable_id.add_const Kx).norm.pow_const 2).sub measurable_const).abs measurable_const
    have hset : ∫⁻ v in Metric.closedBall 0 (3 * R), ENNReal.ofReal (f3 v) ≤
        ENNReal.ofReal (25 * k ^ 2) * volume {v : Mom 2 | |‖v + Kx‖ ^ 2 - 1| ≤ w} := by
      calc ∫⁻ v in Metric.closedBall 0 (3 * R), ENNReal.ofReal (f3 v)
          ≤ ∫⁻ v, ENNReal.ofReal (f3 v) := setLIntegral_le_lintegral _ _
        _ = ∫⁻ v, ({v : Mom 2 | |‖v + Kx‖ ^ 2 - 1| ≤ w}).indicator (fun _ => ENNReal.ofReal (25 * k ^ 2)) v := by
            refine lintegral_congr fun v => ?_
            dsimp only [f3]
            by_cases h : |‖v + Kx‖ ^ 2 - 1| ≤ w
            · rw [ite_eq_left h, mul_one, Set.indicator_of_mem (show v ∈ {v : Mom 2 | |‖v + Kx‖ ^ 2 - 1| ≤ w} from h)]
            · rw [ite_eq_right h, mul_zero, ENNReal.ofReal_zero,
                Set.indicator_of_notMem (show v ∉ {v : Mom 2 | |‖v + Kx‖ ^ 2 - 1| ≤ w} from h)]
        _ = ENNReal.ofReal (25 * k ^ 2) * volume {v : Mom 2 | |‖v + Kx‖ ^ 2 - 1| ≤ w} :=
            lintegral_indicator_const hm _
    calc 2 * ∫⁻ v in Metric.closedBall 0 (3 * R), ENNReal.ofReal (f3 v)
        ≤ 2 * (ENNReal.ofReal (25 * k ^ 2) * ENNReal.ofReal (8 * w)) :=
          mul_le_mul_right (hset.trans (mul_le_mul_right hvol_sh _)) _
      _ = ENNReal.ofReal (4000 * η ^ 2 * R ^ 3 * k ^ 3) := by
          conv_lhs => rw [← ENNReal.ofReal_ofNat 2]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]; congr 1; dsimp only [w]; ring
      _ ≤ ENNReal.ofReal (4000 * η * R ^ 6 * min (k ^ 2) 1) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := mul_le_mul_of_nonneg_left hk3_min (by positivity : 0 ≤ 4000 * η ^ 2 * R ^ 3)
          have h2 : 4000 * η ^ 2 * R ^ 3 * (R ^ 3 * min (k ^ 2) 1) = 4000 * η ^ 2 * R ^ 6 * min (k ^ 2) 1 := by ring
          have h3 : 0 ≤ R ^ 6 * min (k ^ 2) 1 := mul_nonneg (by positivity) (le_min (sq_nonneg _) zero_le_one)
          nlinarith
  have hL4 : ∫⁻ x in B2, ENNReal.ofReal (f4 (Tmap n₀ s₀ μ x)) ≤ ENNReal.ofReal (2000000 * η * R ^ 6 * min (k ^ 2) 1) := by
    refine (lintegral_comp_Tmap_le hn hs hμ hη (by linarith) (by linarith) (fun v => ENNReal.ofReal (f4 v))
      (ENNReal.measurable_ofReal.comp (hmeas_v 3))).trans ?_
    have hset : ∫⁻ v in Metric.closedBall 0 (3 * R), ENNReal.ofReal (f4 v) =
        ENNReal.ofReal (12000 * η ^ 2 * R ^ 3 * k ^ 3) *
        ∫⁻ v in Metric.closedBall 0 R, ENNReal.ofReal (1 / E0f v) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have heq : (fun v => ENNReal.ofReal (f4 v)) =
          (Metric.closedBall (0 : Mom 2) R).indicator (fun v => ENNReal.ofReal (12000 * η ^ 2 * R ^ 3 * k ^ 3) * ENNReal.ofReal (1 / E0f v)) := by
        ext v; dsimp only [f4]; by_cases h : ‖v‖ ≤ R
        · rw [ite_eq_left h, Set.indicator_of_mem (Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact h)),
            ENNReal.ofReal_mul (by positivity)]
        · rw [ite_eq_right h, mul_zero, ENNReal.ofReal_zero,
            Set.indicator_of_notMem (fun hm => h (by rw [Metric.mem_closedBall, dist_zero_right] at hm; exact hm))]
      rw [heq, lintegral_indicator Metric.isClosed_closedBall.measurableSet,
        Measure.restrict_restrict Metric.isClosed_closedBall.measurableSet,
        Set.inter_eq_left.2 (Metric.closedBall_subset_closedBall (by linarith))]
    rw [hset]
    calc 2 * (ENNReal.ofReal (12000 * η ^ 2 * R ^ 3 * k ^ 3) * ∫⁻ v in Metric.closedBall 0 R, ENNReal.ofReal (1 / E0f v))
        ≤ 2 * (ENNReal.ofReal (12000 * η ^ 2 * R ^ 3 * k ^ 3) * ENNReal.ofReal (64 * Real.sqrt ((R + k / 2) / k))) :=
          mul_le_mul_right (mul_le_mul_right (lintegral_inv_E0_le hKx (by linarith)) _) _
      _ = ENNReal.ofReal (1536000 * η ^ 2 * R ^ 3 * k ^ 3 * Real.sqrt ((R + k / 2) / k)) := by
          conv_lhs => rw [← ENNReal.ofReal_ofNat 2]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ ≤ ENNReal.ofReal (2000000 * η * R ^ 6 * min (k ^ 2) 1) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsq : k * Real.sqrt ((R + k / 2) / k) ≤ R := by
            have h1 : k * Real.sqrt ((R + k / 2) / k) = Real.sqrt (k * (R + k / 2)) := by
              conv_lhs => arg 1; rw [← Real.sqrt_sq hk.le]
              rw [← Real.sqrt_mul (sq_nonneg k)]
              congr 1; field_simp [hk.ne']
            rw [h1]; refine Real.sqrt_le_iff.2 ⟨hR0.le, ?_⟩; nlinarith
          have h2 : k ^ 3 * Real.sqrt ((R + k / 2) / k) ≤ R ^ 3 * min (k ^ 2) 1 := by
            calc k ^ 3 * Real.sqrt ((R + k / 2) / k)
                = k ^ 2 * (k * Real.sqrt ((R + k / 2) / k)) := by ring
              _ ≤ k ^ 2 * R := mul_le_mul_of_nonneg_left hsq (sq_nonneg k)
              _ ≤ (R ^ 2 * min (k ^ 2) 1) * R := mul_le_mul_of_nonneg_right hk2_min hR0.le
              _ = R ^ 3 * min (k ^ 2) 1 := by ring
          have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1536000 * η ^ 2 * R ^ 3)
          have h4 : 0 ≤ R ^ 6 * min (k ^ 2) 1 := mul_nonneg (by positivity) (le_min (sq_nonneg _) zero_le_one)
          nlinarith
  have hL5 : ∫⁻ x in B2, ENNReal.ofReal (f5 (Tmap n₀ s₀ μ x)) ≤ ENNReal.ofReal (320000000 * η * R ^ 5 * min (k ^ 2) 1) := by
    refine (lintegral_comp_Tmap_le hn hs hμ hη (by linarith) (by linarith) (fun v => ENNReal.ofReal (f5 v))
      (ENNReal.measurable_ofReal.comp (hmeas_v 4))).trans ?_
    let S5 : Set (Mom 2) := {v | ‖v‖ ≤ R ∧ δ ≤ E0f v}
    have hS5_meas : MeasurableSet S5 := (measurableSet_le measurable_norm measurable_const).inter (measurableSet_le measurable_const hE0_meas)
    have hS5_sub : S5 ⊆ Metric.closedBall 0 (3 * R) := fun v hv => by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [hv.1]
    have hset : ∫⁻ v in Metric.closedBall 0 (3 * R), ENNReal.ofReal (f5 v) =
        ENNReal.ofReal (20000000 * η ^ 2 * R ^ 3 * k ^ 5) * ∫⁻ v in S5, ENNReal.ofReal (1 / E0f v ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have heq : (fun v => ENNReal.ofReal (f5 v)) =
          S5.indicator (fun v => ENNReal.ofReal (20000000 * η ^ 2 * R ^ 3 * k ^ 5) * ENNReal.ofReal (1 / E0f v ^ 2)) := by
        ext v; dsimp only [f5]; by_cases h : ‖v‖ ≤ R ∧ δ ≤ E0f v
        · rw [ite_eq_left h, Set.indicator_of_mem (show v ∈ S5 from h), ENNReal.ofReal_mul (by positivity)]
        · rw [ite_eq_right h, mul_zero, ENNReal.ofReal_zero, Set.indicator_of_notMem (show v ∉ S5 from h)]
      rw [heq, lintegral_indicator hS5_meas, Measure.restrict_restrict hS5_meas, Set.inter_eq_left.2 hS5_sub]
    rw [hset]
    calc 2 * (ENNReal.ofReal (20000000 * η ^ 2 * R ^ 3 * k ^ 5) * ∫⁻ v in S5, ENNReal.ofReal (1 / E0f v ^ 2))
        ≤ 2 * (ENNReal.ofReal (20000000 * η ^ 2 * R ^ 3 * k ^ 5) * ENNReal.ofReal (400 / (k * Real.sqrt δ))) :=
          mul_le_mul_right (mul_le_mul_right (lintegral_inv_E0_sq_ge_le hKx (by linarith) hδ) _) _
      _ = ENNReal.ofReal (16000000000 * η ^ 2 * R ^ 3 * k ^ 5 / (k * Real.sqrt δ)) := by
          conv_lhs => rw [← ENNReal.ofReal_ofNat 2]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ ≤ ENNReal.ofReal (320000000 * η * R ^ 5 * min (k ^ 2) 1) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsqδ : 50 * η * R * Real.sqrt (R * k) ≤ Real.sqrt δ := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ 50 * η * R), ← Real.sqrt_mul (by positivity)]
            refine Real.sqrt_le_sqrt ?_
            dsimp only [δ]; nlinarith [show 0 ≤ η ^ 2 * R ^ 3 * k by positivity]
          have hden : 50 * η * R * k * Real.sqrt (R * k) ≤ k * Real.sqrt δ := by
            have := mul_le_mul_of_nonneg_left hsqδ hk.le; linarith
          have h1 : 16000000000 * η ^ 2 * R ^ 3 * k ^ 5 / (k * Real.sqrt δ) ≤
              16000000000 * η ^ 2 * R ^ 3 * k ^ 5 / (50 * η * R * k * Real.sqrt (R * k)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          refine h1.trans ?_
          have hsimp : 16000000000 * η ^ 2 * R ^ 3 * k ^ 5 / (50 * η * R * k * Real.sqrt (R * k)) =
              320000000 * η * R ^ 2 * k ^ 3 * (k / Real.sqrt (R * k)) := by
            have hne : Real.sqrt (R * k) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
            field_simp [hηpos.ne', hR0.ne', hk.ne', hne]; ring
          rw [hsimp]
          have hk_rat : k / Real.sqrt (R * k) ≤ 1 := by
            rw [div_le_one (Real.sqrt_pos.2 (by positivity))]
            refine Real.le_sqrt_of_sq_le ?_; nlinarith
          calc 320000000 * η * R ^ 2 * k ^ 3 * (k / Real.sqrt (R * k))
              ≤ 320000000 * η * R ^ 2 * k ^ 3 * 1 := mul_le_mul_of_nonneg_left hk_rat (by positivity)
            _ = 320000000 * η * R ^ 2 * k ^ 3 := mul_one _
            _ ≤ 320000000 * η * R ^ 2 * (R ^ 3 * min (k ^ 2) 1) := mul_le_mul_of_nonneg_left hk3_min (by positivity)
            _ = 320000000 * η * R ^ 5 * min (k ^ 2) 1 := by ring
  have hL6 : ∫⁻ x in B2, ENNReal.ofReal (f6 (Tmap n₀ s₀ μ x)) ≤ ENNReal.ofReal (42000000 * η * R ^ 5 * min (k ^ 2) 1) := by
    refine (lintegral_comp_Tmap_le hn hs hμ hη (by linarith) (by linarith) (fun v => ENNReal.ofReal (f6 v))
      (ENNReal.measurable_ofReal.comp (hmeas_v 5))).trans ?_
    let S6 : Set (Mom 2) := {v | ‖v‖ ≤ R ∧ E0f v < δ}
    have hS6_meas : MeasurableSet S6 := (measurableSet_le measurable_norm measurable_const).inter (measurableSet_lt hE0_meas measurable_const)
    have hS6_sub : S6 ⊆ Metric.closedBall 0 (3 * R) := fun v hv => by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [hv.1]
    have hset : ∫⁻ v in Metric.closedBall 0 (3 * R), ENNReal.ofReal (f6 v) =
        ENNReal.ofReal (4000 * k ^ 4) * ∫⁻ v in S6, ENNReal.ofReal (1 / E0f v) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have heq : (fun v => ENNReal.ofReal (f6 v)) =
          S6.indicator (fun v => ENNReal.ofReal (4000 * k ^ 4) * ENNReal.ofReal (1 / E0f v)) := by
        ext v; dsimp only [f6]; by_cases h : ‖v‖ ≤ R ∧ E0f v < δ
        · rw [ite_eq_left h, Set.indicator_of_mem (show v ∈ S6 from h), ENNReal.ofReal_mul (by positivity)]
        · rw [ite_eq_right h, mul_zero, ENNReal.ofReal_zero, Set.indicator_of_notMem (show v ∉ S6 from h)]
      rw [heq, lintegral_indicator hS6_meas, Measure.restrict_restrict hS6_meas, Set.inter_eq_left.2 hS6_sub]
    rw [hset]
    calc 2 * (ENNReal.ofReal (4000 * k ^ 4) * ∫⁻ v in S6, ENNReal.ofReal (1 / E0f v))
        ≤ 2 * (ENNReal.ofReal (4000 * k ^ 4) * ENNReal.ofReal (64 * Real.sqrt δ / k)) :=
          mul_le_mul_right (mul_le_mul_right (lintegral_inv_E0_small_le hKx (by linarith) hδ) _) _
      _ = ENNReal.ofReal (512000 * k ^ 3 * Real.sqrt δ) := by
          conv_lhs => rw [← ENNReal.ofReal_ofNat 2]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]; congr 1; field_simp [hk.ne']; ring
      _ ≤ ENNReal.ofReal (42000000 * η * R ^ 5 * min (k ^ 2) 1) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsqδ : Real.sqrt δ ≤ 80 * η * R ^ 2 := by
            refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
            dsimp only [δ]
            have h1 : 5000 * η ^ 2 * R ^ 3 * k ≤ 2500 * η ^ 2 * R ^ 4 := by
              have := mul_le_mul_of_nonneg_left hKR (by positivity : 0 ≤ 5000 * η ^ 2 * R ^ 3); linarith
            nlinarith [show 0 ≤ η ^ 2 * R ^ 4 by positivity]
          calc 512000 * k ^ 3 * Real.sqrt δ
              ≤ 512000 * k ^ 3 * (80 * η * R ^ 2) := mul_le_mul_of_nonneg_left hsqδ (by positivity)
            _ = 40960000 * η * R ^ 2 * k ^ 3 := by ring
            _ ≤ 40960000 * η * R ^ 2 * (R ^ 3 * min (k ^ 2) 1) := mul_le_mul_of_nonneg_left hk3_min (by positivity)
            _ ≤ 42000000 * η * R ^ 5 * min (k ^ 2) 1 := by
                have : 0 ≤ η * R ^ 5 * min (k ^ 2) 1 := mul_nonneg (by positivity) (le_min (sq_nonneg _) zero_le_one)
                linarith [show 40960000 * η * R ^ 2 * (R ^ 3 * min (k ^ 2) 1) = 40960000 * (η * R ^ 5 * min (k ^ 2) 1) by ring]
  have hL7 : ∫⁻ x in B2, ENNReal.ofReal (f7 x) ≤ ENNReal.ofReal (200000000 * η * R ^ 5 * min (k ^ 2) 1) := by
    let S7 : Set (Mom 2) := {x | ‖x‖ ≤ 2 * R ∧ Elatf x < 2 * δ}
    have hS7_meas : MeasurableSet S7 := (measurableSet_le measurable_norm measurable_const).inter (measurableSet_lt hElat_meas measurable_const)
    have hS7_sub : S7 ⊆ B2 := fun x hx => by rw [Metric.mem_closedBall, dist_zero_right]; exact hx.1
    have hset : ∫⁻ x in B2, ENNReal.ofReal (f7 x) =
        ENNReal.ofReal (4000 * k ^ 4) * ∫⁻ x in S7, ENNReal.ofReal (1 / Elatf x) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have heq : (fun x => ENNReal.ofReal (f7 x)) =
          S7.indicator (fun x => ENNReal.ofReal (4000 * k ^ 4) * ENNReal.ofReal (1 / Elatf x)) := by
        ext x; dsimp only [f7]; by_cases h : ‖x‖ ≤ 2 * R ∧ Elatf x < 2 * δ
        · rw [ite_eq_left h, Set.indicator_of_mem (show x ∈ S7 from h), ENNReal.ofReal_mul (by positivity)]
        · rw [ite_eq_right h, mul_zero, ENNReal.ofReal_zero, Set.indicator_of_notMem (show x ∉ S7 from h)]
      rw [heq, lintegral_indicator hS7_meas, Measure.restrict_restrict hS7_meas, Set.inter_eq_left.2 hS7_sub]
    rw [hset]
    calc ENNReal.ofReal (4000 * k ^ 4) * ∫⁻ x in S7, ENNReal.ofReal (1 / Elatf x)
        ≤ ENNReal.ofReal (4000 * k ^ 4) * ENNReal.ofReal (120 * (Real.sqrt δ / k) * Real.sqrt (1 + 20 * R / k)) :=
          mul_le_mul_right (lintegral_inv_Elat_small_le hn hs hμ hη (by linarith) hηR hηR2 hKx hKR hδ) _
      _ = ENNReal.ofReal (480000 * k ^ 3 * (Real.sqrt δ * Real.sqrt (1 + 20 * R / k))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hk.ne']; ring
      _ ≤ ENNReal.ofReal (200000000 * η * R ^ 5 * min (k ^ 2) 1) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsq : Real.sqrt δ * Real.sqrt (1 + 20 * R / k) ≤ 400 * η * R ^ 2 := by
            rw [← Real.sqrt_mul hδ.le]
            refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
            have h1 : δ * (1 + 20 * R / k) = 5000 * η ^ 2 * R ^ 3 * (k + 20 * R) := by
              dsimp only [δ]; field_simp [hk.ne']
            rw [h1]
            have h2 : k + 20 * R ≤ 21 * R := by linarith
            have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 5000 * η ^ 2 * R ^ 3)
            nlinarith [show 0 ≤ η ^ 2 * R ^ 4 by positivity]
          calc 480000 * k ^ 3 * (Real.sqrt δ * Real.sqrt (1 + 20 * R / k))
              ≤ 480000 * k ^ 3 * (400 * η * R ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = 192000000 * η * R ^ 2 * k ^ 3 := by ring
            _ ≤ 192000000 * η * R ^ 2 * (R ^ 3 * min (k ^ 2) 1) := mul_le_mul_of_nonneg_left hk3_min (by positivity)
            _ ≤ 200000000 * η * R ^ 5 * min (k ^ 2) 1 := by
                have : 0 ≤ η * R ^ 5 * min (k ^ 2) 1 := mul_nonneg (by positivity) (le_min (sq_nonneg _) zero_le_one)
                linarith [show 192000000 * η * R ^ 2 * (R ^ 3 * min (k ^ 2) 1) = 192000000 * (η * R ^ 5 * min (k ^ 2) 1) by ring]
  -- Sum all 7 `lintegral` bounds!
  have hLtot : ∫⁻ x, ENNReal.ofReal (errCoreFun n₀ s₀ μ η R Kx x) ∂volume ≤
      ENNReal.ofReal (10 ^ 9 * η * R ^ 6 * min (k ^ 2) 1) := by
    have hsupp : ∫⁻ x, ENNReal.ofReal (errCoreFun n₀ s₀ μ η R Kx x) ∂volume =
        ∫⁻ x in B2, ENNReal.ofReal (errCoreFun n₀ s₀ μ η R Kx x) := by
      rw [← lintegral_indicator hB2_meas]
      refine lintegral_congr fun x => ?_
      by_cases hx : ‖x‖ ≤ 2 * R
      · rw [Set.indicator_of_mem (Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact hx))]
      · rw [Set.indicator_of_notMem (fun h => hx (by rw [Metric.mem_closedBall, dist_zero_right] at h; exact h))]
        simp [errCoreFun, hx]
    rw [hsupp]
    have hpt : ∀ x ∈ B2, ENNReal.ofReal (errCoreFun n₀ s₀ μ η R Kx x) ≤
        ENNReal.ofReal (f1 (Tmap n₀ s₀ μ x)) + ENNReal.ofReal (f2 (Tmap n₀ s₀ μ x)) +
        ENNReal.ofReal (f3 (Tmap n₀ s₀ μ x)) + ENNReal.ofReal (f4 (Tmap n₀ s₀ μ x)) +
        ENNReal.ofReal (f5 (Tmap n₀ s₀ μ x)) + ENNReal.ofReal (f6 (Tmap n₀ s₀ μ x)) +
        ENNReal.ofReal (f7 x) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have heq : errCoreFun n₀ s₀ μ η R Kx x = f1 (Tmap n₀ s₀ μ x) + f2 (Tmap n₀ s₀ μ x) +
          f3 (Tmap n₀ s₀ μ x) + f4 (Tmap n₀ s₀ μ x) + f5 (Tmap n₀ s₀ μ x) + f6 (Tmap n₀ s₀ μ x) + f7 x := by
        unfold errCoreFun; rw [ite_eq_left hx]
      rw [heq]
      exact (ENNReal.ofReal_add_le).trans (add_le_add
        ((ENNReal.ofReal_add_le).trans (add_le_add
          ((ENNReal.ofReal_add_le).trans (add_le_add
            ((ENNReal.ofReal_add_le).trans (add_le_add
              ((ENNReal.ofReal_add_le).trans (add_le_add ENNReal.ofReal_add_le le_rfl))
              le_rfl))
            le_rfl))
          le_rfl))
        le_rfl)
    refine (setLIntegral_mono' hB2_meas hpt).trans ?_
    have hm1 : Measurable fun x => ENNReal.ofReal (f1 (Tmap n₀ s₀ μ x)) := ENNReal.measurable_ofReal.comp ((hmeas_v 0).comp hT_meas)
    have hm2 : Measurable fun x => ENNReal.ofReal (f2 (Tmap n₀ s₀ μ x)) := ENNReal.measurable_ofReal.comp ((hmeas_v 1).comp hT_meas)
    have hm3 : Measurable fun x => ENNReal.ofReal (f3 (Tmap n₀ s₀ μ x)) := ENNReal.measurable_ofReal.comp ((hmeas_v 2).comp hT_meas)
    have hm4 : Measurable fun x => ENNReal.ofReal (f4 (Tmap n₀ s₀ μ x)) := ENNReal.measurable_ofReal.comp ((hmeas_v 3).comp hT_meas)
    have hm5 : Measurable fun x => ENNReal.ofReal (f5 (Tmap n₀ s₀ μ x)) := ENNReal.measurable_ofReal.comp ((hmeas_v 4).comp hT_meas)
    have hm6 : Measurable fun x => ENNReal.ofReal (f6 (Tmap n₀ s₀ μ x)) := ENNReal.measurable_ofReal.comp ((hmeas_v 5).comp hT_meas)
    have hm7 : Measurable fun x => ENNReal.ofReal (f7 x) := ENNReal.measurable_ofReal.comp hf7_meas
    have hsplit_sum : ∫⁻ x in B2,
        (ENNReal.ofReal (f1 (Tmap n₀ s₀ μ x)) + ENNReal.ofReal (f2 (Tmap n₀ s₀ μ x)) +
         ENNReal.ofReal (f3 (Tmap n₀ s₀ μ x)) + ENNReal.ofReal (f4 (Tmap n₀ s₀ μ x)) +
         ENNReal.ofReal (f5 (Tmap n₀ s₀ μ x)) + ENNReal.ofReal (f6 (Tmap n₀ s₀ μ x)) +
         ENNReal.ofReal (f7 x)) =
        (∫⁻ x in B2, ENNReal.ofReal (f1 (Tmap n₀ s₀ μ x))) + (∫⁻ x in B2, ENNReal.ofReal (f2 (Tmap n₀ s₀ μ x))) +
        (∫⁻ x in B2, ENNReal.ofReal (f3 (Tmap n₀ s₀ μ x))) + (∫⁻ x in B2, ENNReal.ofReal (f4 (Tmap n₀ s₀ μ x))) +
        (∫⁻ x in B2, ENNReal.ofReal (f5 (Tmap n₀ s₀ μ x))) + (∫⁻ x in B2, ENNReal.ofReal (f6 (Tmap n₀ s₀ μ x))) +
        (∫⁻ x in B2, ENNReal.ofReal (f7 x)) := by
      rw [lintegral_add_right _ hm7, lintegral_add_right _ hm6, lintegral_add_right _ hm5,
        lintegral_add_right _ hm4, lintegral_add_right _ hm3, lintegral_add_right _ hm2]
    rw [hsplit_sum]
    refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hL1 hL2) hL3) hL4) hL5) hL6) hL7).trans ?_
    have hm0 : 0 ≤ min (k ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hR56 : R ^ 5 ≤ R ^ 6 := by nlinarith [pow_nonneg hR0.le 5]
    have h1 : 0 ≤ η * R ^ 5 * min (k ^ 2) 1 := by positivity
    have h2 : η * R ^ 5 * min (k ^ 2) 1 ≤ η * R ^ 6 * min (k ^ 2) 1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR56 hηpos.le) hm0
    linarith [show 2000 * η * R ^ 6 * min (k ^ 2) 1 + 240 * η * R ^ 6 * min (k ^ 2) 1 +
      4000 * η * R ^ 6 * min (k ^ 2) 1 + 2000000 * η * R ^ 6 * min (k ^ 2) 1 =
      2006240 * (η * R ^ 6 * min (k ^ 2) 1) by ring,
      show 320000000 * η * R ^ 5 * min (k ^ 2) 1 + 42000000 * η * R ^ 5 * min (k ^ 2) 1 +
      200000000 * η * R ^ 5 * min (k ^ 2) 1 = 562000000 * (η * R ^ 5 * min (k ^ 2) 1) by ring,
      show (10 : ℝ) ^ 9 * η * R ^ 6 * min (k ^ 2) 1 = 1000000000 * (η * R ^ 6 * min (k ^ 2) 1) by ring]
  have hint_vol : Integrable (errCoreFun n₀ s₀ μ η R Kx) volume := by
    refine ⟨herr_meas.aestronglyMeasurable, ?_⟩
    have heq : (fun x => ‖errCoreFun n₀ s₀ μ η R Kx x‖ₑ) = fun x => ENNReal.ofReal (errCoreFun n₀ s₀ μ η R Kx x) := by
      ext x; rw [Real.enorm_eq_ofReal (errCoreFun_nonneg n₀ s₀ μ η R hηpos.le hR0.le Kx x)]
    rw [HasFiniteIntegral, heq]
    exact lt_of_le_of_lt hLtot ENNReal.ofReal_lt_top
  refine ⟨hint_vol.smul_measure ENNReal.ofReal_ne_top, ?_⟩
  have hmom_eq : ∫ x, errCoreFun n₀ s₀ μ η R Kx x ∂momMeasure 2 =
      ((2 * Real.pi) ^ 2)⁻¹ * ∫ x, errCoreFun n₀ s₀ μ η R Kx x ∂volume := by
    unfold momMeasure
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [hmom_eq]
  have hvol_le : ∫ x, errCoreFun n₀ s₀ μ η R Kx x ∂volume ≤ 10 ^ 9 * η * R ^ 6 * min (k ^ 2) 1 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal hint_vol
        (Filter.Eventually.of_forall fun x => errCoreFun_nonneg n₀ s₀ μ η R hηpos.le hR0.le Kx x)]
    exact hLtot
  have hpi1 : ((2 * Real.pi) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
  calc ((2 * Real.pi) ^ 2)⁻¹ * ∫ x, errCoreFun n₀ s₀ μ η R Kx x ∂volume
      ≤ 1 * (10 ^ 9 * η * R ^ 6 * min (k ^ 2) 1) :=
        mul_le_mul hpi1 hvol_le (integral_nonneg fun x => errCoreFun_nonneg n₀ s₀ μ η R hηpos.le hR0.le Kx x) zero_le_one
    _ = 10 ^ 9 * η * R ^ 6 * min (k ^ 2) 1 := one_mul _

/-- Case 1 (`0 < ‖tx μ K‖ ≤ R / 2`): `pairJ volume 0.535 (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') K ≥ 0.0001 * μ * min (‖tx μ K‖^2) 1`. -/
private lemma pairJ_small_K_2D {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ η R R' : ℝ}
    (hμ : 0 < μ) (hηpos : 0 < η) (hη : Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η)
    (hR : 10000 ≤ R) (hR' : 4 * R ≤ R')
    (hηR' : η * (3 * R') ≤ 1 / 100) (hηR7 : η * R ^ 7 ≤ 1 / 10 ^ 15)
    (hbox : 4 * R' < Real.pi / Real.sqrt μ)
    (hcoer_half : ∀ t : TorMom 2, R' / 2 ≤ ‖tx μ t‖ → 4 * R ^ 2 + 1000 ≤ wS n₀ s₀ μ t)
    (hS100 : ∀ t : TorMom 2, ‖tx μ t‖ ≤ R' →
      ‖scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (latT n₀ s₀ μ t)‖ ≤ 1 / 100)
    (K : TorMom 2) (hK : tx μ K ≠ 0) (hKR : ‖tx μ K‖ ≤ R / 2) :
    ((0.0001 * μ * min (‖tx μ K‖ ^ 2) 1 : ℝ) : EReal) ≤
      HubbardPlane.pairJ volume Cert2D.theta1 (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') K := by
  set Kx := tx μ K
  set k := ‖Kx‖
  have hk : 0 < k := norm_pos_iff.mpr hK
  have hR0 : 0 < R := by linarith
  have hR'0 : 0 < R' := by linarith
  have hη1 : η ≤ 1 := by
    have : (1 : ℝ) ≤ R ^ 7 := one_le_pow₀ (by linarith)
    nlinarith
  have hηR3 : η ^ 2 * R ^ 3 ≤ 1 / 1000 := by
    have h1 : η ^ 2 * R ^ 3 ≤ η * R ^ 7 :=
      mul_le_mul (by nlinarith) (pow_le_pow_right₀ (by linarith) (by decide : 3 ≤ 7)) (by positivity) hηpos.le
    linarith
  have hη10R : η * (10 * R) ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_left hR' hηpos.le]
  have hηR2 : η ^ 2 * R ^ 2 ≤ 1 / 100000 := by
    have h1 : η ^ 2 * R ^ 2 ≤ η * R ^ 7 :=
      mul_le_mul (by nlinarith) (pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 7)) (by positivity) hηpos.le
    linarith
  have hcoer : ∀ t : TorMom 2, R' ≤ ‖tx μ t‖ → 4 * R ^ 2 + 1000 ≤ wS n₀ s₀ μ t :=
    fun t ht => hcoer_half t (by linarith)
  let Ω_x : Set (Mom 2) :=
    {x | ‖x‖ ≤ 2 * R ∧ ‖Tmap n₀ s₀ μ x‖ ≤ R ∧ ‖Tmap n₀ s₀ μ (x + Kx)‖ ≤ R}
  let fMain : Mom 2 → ℝ := Ω_x.indicator (fun x => beta0 Cert2D.theta1 Kx (Tmap n₀ s₀ μ x))
  let fErr : Mom 2 → ℝ := errCoreFun n₀ s₀ μ η R Kx
  obtain ⟨hfMain_int, hfMain_ge⟩ := integral_core_main_ge hn hs hμ hη (by linarith) (by linarith) hK hKR
  obtain ⟨hfErr_int, hfErr_le⟩ := integral_core_err_le hn hs hμ hηpos hη (by linarith) hη10R hηR2 hK hKR
  obtain ⟨hg10_int, hg10_le⟩ := integrable_g10 (R := R) (by linarith)
  -- Define global real lower bound `gLow` on `TorMom 2`
  let gLow : TorMom 2 → ℝ := fun t =>
    fMain (tx μ t) - fErr (tx μ t) -
    (20000000 * k ^ 4 * (g10 R (tx μ t) + g10 R (tx μ (t + K))) +
     500000 * η ^ 2 * k ^ 4 * ballInd (3 * R) (tx μ t))
  have hiMain : Integrable (fun t : TorMom 2 => fMain (tx μ t)) := integrable_tx hμ hfMain_int
  have hiErr : Integrable (fun t : TorMom 2 => fErr (tx μ t)) := integrable_tx hμ hfErr_int
  have hiG1 : Integrable (fun t : TorMom 2 => g10 R (tx μ t)) := integrable_tx hμ hg10_int
  have hiG2 : Integrable (fun t : TorMom 2 => g10 R (tx μ (t + K))) := integrable_tx_add hiG1 K
  have hiBall : Integrable (fun t : TorMom 2 => ballInd (3 * R) (tx μ t)) := integrable_tx hμ (integrable_ballInd (3 * R))
  have hiOut : Integrable (fun t : TorMom 2 =>
      20000000 * k ^ 4 * (g10 R (tx μ t) + g10 R (tx μ (t + K))) +
      500000 * η ^ 2 * k ^ 4 * ballInd (3 * R) (tx μ t)) :=
    ((hiG1.add hiG2).const_mul _).add (hiBall.const_mul _)
  have hgLow_int : Integrable gLow := (hiMain.sub hiErr).sub hiOut
  -- Verify `pairBeta` is measurable and `≤ 1` everywhere
  have hβ_meas : Measurable fun t : TorMom 2 =>
      pairBeta Cert2D.theta1 (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t (t + K) := by
    have hΦm := measurable_latPhi n₀ s₀ μ R R'
    have hwm : Measurable (wS n₀ s₀ μ) := by
      have : wS n₀ s₀ μ = fun t => ‖scaleVec n₀ s₀ (scaleG μ t)‖ ^ 2 := funext fun t => by
        rw [norm_scaleVec, ← wS_eq n₀ s₀ hμ]
      rw [this]; exact ((continuous_scaleVec_G n₀ s₀ μ).norm.pow 2).measurable
    have hm_shift : Measurable fun t : TorMom 2 => t + K := measurable_id.add_const K
    have hF_m : Measurable fun t : TorMom 2 => pairF (wS n₀ s₀ μ) 1 t (t + K) :=
      ((measurable_const.max (measurable_const.sub hwm)).add
        (measurable_const.max (measurable_const.sub (hwm.comp hm_shift)))).div_const 2
    have hB_m : Measurable fun t : TorMom 2 => pairB Cert2D.theta1 (wS n₀ s₀ μ) t (t + K) :=
      (hwm.comp (measurable_id.sub hm_shift)).const_mul _
    have hG_m : Measurable fun t : TorMom 2 => pairG (latPhi n₀ s₀ μ R R') t (t + K) :=
      ((hΦm.sub (hΦm.comp hm_shift)).norm.pow_const 2).div_const 2
    have hD_m : Measurable fun t : TorMom 2 => pairD (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t (t + K) :=
      (((((hwm.sub measurable_const).abs.add (((hwm.comp hm_shift).sub measurable_const).abs)).div_const 2).sub
        (hΦm.norm.pow_const 2)).sub ((hΦm.comp hm_shift).norm.pow_const 2)).add
        (hΦm.inner (hΦm.comp hm_shift))
    exact (hF_m.div_const 2).sub ((((hF_m.const_mul 2).add (hB_m.const_mul 2)).sub hG_m).pow_const 2 |>.div (hD_m.const_mul 8))
  have hβ_top : ∀ᵐ t : TorMom 2, pairBeta Cert2D.theta1 (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t (t + K) ≤ 1 := by
    refine Filter.Eventually.of_forall fun t => ?_
    have hDnn : 0 ≤ pairD (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t (t + K) :=
      le_trans (by positivity) (pairD_latPhi_lower hn hs hμ (by linarith) hR' hcoer hS100 t (t + K))
    have hneg1 : ∀ u, negE (wS n₀ s₀ μ) 1 u ≤ 1 := fun u => by
      unfold negE; refine max_le zero_le_one ?_
      have : 0 ≤ wS n₀ s₀ μ u := by rw [← norm_latT_sq n₀ s₀ hμ]; positivity
      linarith
    have hF1 : pairF (wS n₀ s₀ μ) 1 t (t + K) ≤ 1 := by unfold pairF; linarith [hneg1 t, hneg1 (t + K)]
    unfold pairBeta
    have hdiv : 0 ≤ (2 * pairF (wS n₀ s₀ μ) 1 t (t + K) + 2 * pairB Cert2D.theta1 (wS n₀ s₀ μ) t (t + K) -
        pairG (latPhi n₀ s₀ μ R R') t (t + K)) ^ 2 / (8 * pairD (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t (t + K)) :=
      div_nonneg (sq_nonneg _) (by linarith)
    linarith
  -- Pointwise a.e. lower bound `gLow t ≤ pairBeta ... t (t + K)`
  have hae_le : ∀ᵐ t : TorMom 2, gLow t ≤ pairBeta Cert2D.theta1 (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') t (t + K) := by
    filter_upwards [ae_wS_ne_one hn hs hμ hη hR'0 (by linarith : η * R' ≤ 1 / 2)
      (fun t ht => (by nlinarith : 2 ≤ 4 * R ^ 2 + 1000).trans (hcoer t ht))] with t hne1
    have hout_nn : 0 ≤ 20000000 * k ^ 4 * (g10 R (tx μ t) + g10 R (tx μ (t + K))) +
        500000 * η ^ 2 * k ^ 4 * ballInd (3 * R) (tx μ t) := by
      have hg10_nn : ∀ x, 0 ≤ g10 R x := fun x => by unfold g10; split_ifs <;> positivity
      exact add_nonneg (mul_nonneg (by positivity) (add_nonneg (hg10_nn _) (hg10_nn _)))
        (mul_nonneg (by positivity) (ballInd_nonneg _ _))
    by_cases hcore : ‖latT n₀ s₀ μ t‖ ≤ R ∧ ‖latT n₀ s₀ μ (t + K)‖ ≤ R
    · have ht2R : ‖tx μ t‖ ≤ 2 * R := by
        have htR' : ‖tx μ t‖ < R' := by
          by_contra hge
          have hc := hcoer t (not_lt.1 hge)
          rw [← norm_latT_sq n₀ s₀ hμ] at hc
          have : ‖latT n₀ s₀ μ t‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcore.1 2
          nlinarith
        have hdiff := norm_Tmap_sub_self_le hn hs hμ hη (by positivity : 0 ≤ 3 * R') (by linarith : η * (3 * R') ≤ 1 / 2)
          (by linarith : ‖tx μ t‖ ≤ 3 * R')
        have hη2 : (1 / 3) * η ^ 2 * (3 * R') ^ 2 ≤ 0.01 := by
          have := pow_le_pow_left₀ (by positivity : 0 ≤ η * (3 * R')) hηR' 2
          rw [mul_pow] at this; nlinarith
        have hsub := norm_sub_norm_le (tx μ t) (latT n₀ s₀ μ t)
        rw [norm_sub_rev] at hsub
        have : ‖latT n₀ s₀ μ t - tx μ t‖ ≤ 0.01 * ‖tx μ t‖ :=
          hdiff.trans (mul_le_mul_of_nonneg_right hη2 (norm_nonneg _))
        linarith [hcore.1]
      have hadd : tx μ (t + K) = tx μ t + Kx :=
        tx_add_of_lt hμ t K ((norm_add_le _ _).trans_lt (by linarith))
      have hmem : tx μ t ∈ Ω_x := ⟨ht2R, hcore.1, by rw [← hadd]; exact hcore.2⟩
      have hE0_pos : 0 < |‖latT n₀ s₀ μ t‖ ^ 2 - 1| + |‖latT n₀ s₀ μ t + Kx‖ ^ 2 - 1| := by
        rw [norm_latT_sq n₀ s₀ hμ]
        linarith [abs_pos.2 (sub_ne_zero.2 hne1), abs_nonneg (‖latT n₀ s₀ μ t + Kx‖ ^ 2 - 1)]
      have hElat_pos : 0 < |w2 n₀ s₀ μ (tx μ t) - 1| + |w2 n₀ s₀ μ (tx μ t + Kx) - 1| := by
        have hw : w2 n₀ s₀ μ (tx μ t) = wS n₀ s₀ μ t := by
          unfold w2; exact (wS_eq_W1_sum n₀ s₀ hμ t).symm
        rw [hw]
        linarith [abs_pos.2 (sub_ne_zero.2 hne1), abs_nonneg (w2 n₀ s₀ μ (tx μ t + Kx) - 1)]
      have hpt := core_pointwise_lower hn hs hμ hη (by linarith) hR' hηR' hηR3 (by linarith) hcoer
        hK hKR hcore.1 hcore.2 hE0_pos hElat_pos
      have hfM_eq : fMain (tx μ t) = beta0 Cert2D.theta1 Kx (latT n₀ s₀ μ t) := Set.indicator_of_mem hmem _
      have hfE_eq : fErr (tx μ t) =
          15 * η ^ 2 * R ^ 3 * k * (if |‖latT n₀ s₀ μ t‖ ^ 2 - 1| ≤ (if k ≤ 1 then 8 * k else R ^ 2) then 1 else 0) +
          15 * η ^ 2 * R ^ 2 * k ^ 2 * (if ‖latT n₀ s₀ μ t‖ ≤ R then 1 else 0) +
          25 * k ^ 2 * (if |‖latT n₀ s₀ μ t + Kx‖ ^ 2 - 1| ≤ 10 * η ^ 2 * R ^ 3 * k then 1 else 0) +
          12000 * η ^ 2 * R ^ 3 * k ^ 3 * (if ‖latT n₀ s₀ μ t‖ ≤ R then 1 / (|‖latT n₀ s₀ μ t‖ ^ 2 - 1| + |‖latT n₀ s₀ μ t + Kx‖ ^ 2 - 1|) else 0) +
          20000000 * η ^ 2 * R ^ 3 * k ^ 5 * (if ‖latT n₀ s₀ μ t‖ ≤ R ∧ 5000 * η ^ 2 * R ^ 3 * k ≤ |‖latT n₀ s₀ μ t‖ ^ 2 - 1| + |‖latT n₀ s₀ μ t + Kx‖ ^ 2 - 1|
            then 1 / (|‖latT n₀ s₀ μ t‖ ^ 2 - 1| + |‖latT n₀ s₀ μ t + Kx‖ ^ 2 - 1|) ^ 2 else 0) +
          4000 * k ^ 4 * (if ‖latT n₀ s₀ μ t‖ ≤ R ∧ |‖latT n₀ s₀ μ t‖ ^ 2 - 1| + |‖latT n₀ s₀ μ t + Kx‖ ^ 2 - 1| < 5000 * η ^ 2 * R ^ 3 * k
            then 1 / (|‖latT n₀ s₀ μ t‖ ^ 2 - 1| + |‖latT n₀ s₀ μ t + Kx‖ ^ 2 - 1|) else 0) +
          4000 * k ^ 4 * (if ‖tx μ t‖ ≤ 2 * R ∧ |w2 n₀ s₀ μ (tx μ t) - 1| + |w2 n₀ s₀ μ (tx μ t + Kx) - 1| < 2 * (5000 * η ^ 2 * R ^ 3 * k)
            then 1 / (|w2 n₀ s₀ μ (tx μ t) - 1| + |w2 n₀ s₀ μ (tx μ t + Kx) - 1|) else 0) := by
        dsimp only [fErr]; unfold errCoreFun; rw [ite_eq_left ht2R]; rfl
      dsimp only [gLow]
      rw [hfM_eq, hfE_eq]
      linarith only [hpt, hout_nn]
    · have hout : R < ‖latT n₀ s₀ μ t‖ ∨ R < ‖latT n₀ s₀ μ (t + K)‖ := by
        rcases not_and_or.1 hcore with h1 | h2
        · exact Or.inl (not_le.1 h1)
        · exact Or.inr (not_le.1 h2)
      have hnot_mem : tx μ t ∉ Ω_x := by
        intro hm
        have hadd : tx μ (t + K) = tx μ t + Kx :=
          tx_add_of_lt hμ t K ((norm_add_le _ _).trans_lt (by linarith [hm.1]))
        exact hcore ⟨hm.2.1, by change ‖Tmap n₀ s₀ μ (tx μ (t + K))‖ ≤ R; rw [hadd]; exact hm.2.2⟩
      have hfM0 : fMain (tx μ t) = 0 := Set.indicator_of_notMem hnot_mem _
      have hfE_nn : 0 ≤ fErr (tx μ t) := errCoreFun_nonneg n₀ s₀ μ η R hηpos.le hR0.le Kx (tx μ t)
      have hpt := outer_pointwise_lower hn hs hμ hη (by linarith) hR' hηR' hbox hcoer_half hS100 hKR hout
      dsimp only [gLow]
      rw [hfM0]
      linarith only [hpt, hfE_nn]
  -- Apply `eintegral_ge_of_ae_ge_real` and evaluate `∫ t, gLow t`!
  refine le_trans ?_ (eintegral_ge_of_ae_ge_real volume hβ_meas hgLow_int hβ_top hae_le)
  rw [EReal.coe_le_coe_iff]
  have hint_split : ∫ t : TorMom 2, gLow t =
      (∫ t : TorMom 2, fMain (tx μ t)) - (∫ t : TorMom 2, fErr (tx μ t)) -
      (20000000 * k ^ 4 * (2 * ∫ t : TorMom 2, g10 R (tx μ t)) +
       500000 * η ^ 2 * k ^ 4 * ∫ t : TorMom 2, ballInd (3 * R) (tx μ t)) := by
    dsimp only [gLow]
    have hiME : Integrable (fun t : TorMom 2 => fMain (tx μ t) - fErr (tx μ t)) := hiMain.sub hiErr
    have hiG12 : Integrable (fun t : TorMom 2 => 20000000 * k ^ 4 * (g10 R (tx μ t) + g10 R (tx μ (t + K)))) :=
      (hiG1.add hiG2).const_mul _
    rw [integral_sub hiME hiOut, integral_sub hiMain hiErr,
      integral_add hiG12 (hiBall.const_mul _),
      integral_const_mul, integral_const_mul, integral_add hiG1 hiG2,
      integral_tx_add K fun t => g10 R (tx μ t)]
    ring
  rw [hint_split]
  -- Bound each of the 4 integrals
  have hI_main : ∫ t : TorMom 2, fMain (tx μ t) = μ * ∫ x, fMain x ∂momMeasure 2 :=
    integral_tx hμ hfMain_int.aestronglyMeasurable fun x hx => Set.indicator_of_notMem
      (fun h => hx (mem_boxS_of_norm_lt (h.1.trans_lt (by linarith)))) _
  have hI_err : ∫ t : TorMom 2, fErr (tx μ t) ≤ μ * (10 ^ 9 * η * R ^ 6 * min (k ^ 2) 1) :=
    (integral_tx_le hμ hfErr_int (errCoreFun_nonneg n₀ s₀ μ η R hηpos.le hR0.le Kx)).trans
      (mul_le_mul_of_nonneg_left hfErr_le hμ.le)
  have hI_g10 : ∫ t : TorMom 2, g10 R (tx μ t) ≤ μ * (20 / R ^ 8) :=
    (integral_tx_le hμ hg10_int fun x => by unfold g10; split_ifs <;> positivity).trans
      (mul_le_mul_of_nonneg_left hg10_le hμ.le)
  have hballVol3R : ballVol (3 * R) ≤ 72 * R ^ 2 := by
    unfold ballVol
    rw [ballInd_eq, integral_indicator_const _ Metric.isClosed_closedBall.measurableSet, smul_eq_mul, mul_one]
    have hvol : (momMeasure 2) (Metric.closedBall (0 : Mom 2) (3 * R)) ≤ ENNReal.ofReal (72 * R ^ 2) := by
      have hsub : Metric.closedBall (0 : Mom 2) (3 * R) ⊆ {v : Mom 2 | |‖v‖ ^ 2 - 0| ≤ (3 * R) ^ 2} := by
        intro v hv; rw [Metric.mem_closedBall, dist_zero_right] at hv
        rw [Set.mem_ofPred_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hv 2
      have hv := (measure_mono hsub).trans (volume_annulus_le le_rfl (sq_nonneg (3 * R)))
      unfold momMeasure; rw [Measure.smul_apply, smul_eq_mul]
      have h1 : ENNReal.ofReal ((2 * Real.pi) ^ 2)⁻¹ ≤ 1 := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three]))
      calc ENNReal.ofReal ((2 * Real.pi) ^ 2)⁻¹ * volume (Metric.closedBall 0 (3 * R))
          ≤ 1 * ENNReal.ofReal (8 * (3 * R) ^ 2) := mul_le_mul' h1 hv
        _ = ENNReal.ofReal (72 * R ^ 2) := by rw [one_mul]; congr 1; ring
    have hfin : (momMeasure 2) (Metric.closedBall (0 : Mom 2) (3 * R)) ≠ ⊤ :=
      (lt_of_le_of_lt hvol ENNReal.ofReal_lt_top).ne
    rw [Measure.real, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_toReal hfin]
    exact hvol
  have hI_ball : ∫ t : TorMom 2, ballInd (3 * R) (tx μ t) ≤ μ * (72 * R ^ 2) :=
    (integral_tx_le hμ (integrable_ballInd (3 * R)) (ballInd_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hballVol3R hμ.le)
  -- `k^4 ≤ R^4 * min (k^2) 1`
  have hk4_min : k ^ 4 ≤ R ^ 4 * min (k ^ 2) 1 := by
    rcases le_or_gt k 1 with h | h
    · rw [min_eq_left (by nlinarith)]
      have hk2_1 : k ^ 2 ≤ 1 := by nlinarith
      have h1 : k ^ 4 ≤ k ^ 2 := by nlinarith [sq_nonneg k]
      have h2 : (1 : ℝ) ≤ R ^ 4 := one_le_pow₀ (by linarith)
      nlinarith [sq_nonneg k]
    · rw [min_eq_right (by nlinarith)]
      have := pow_le_pow_left₀ hk.le hKR 4
      nlinarith [pow_nonneg hR0.le 4]
  have hm0 : 0 ≤ min (k ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
  have hT_main : μ * (0.00015 * min (k ^ 2) 1 - 0.00001 * min (k ^ 2) 1) ≤ ∫ t : TorMom 2, fMain (tx μ t) := by
    rw [hI_main]
    refine mul_le_mul_of_nonneg_left ?_ hμ.le
    have h1 : 6000000 * η ^ 2 * R ^ 7 ≤ 0.00001 := by
      have : η ^ 2 * R ^ 7 ≤ η * R ^ 7 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hm0
    linarith [hfMain_ge]
  have hT_err : ∫ t : TorMom 2, fErr (tx μ t) ≤ μ * (0.00001 * min (k ^ 2) 1) := by
    refine hI_err.trans (mul_le_mul_of_nonneg_left ?_ hμ.le)
    have h1 : 10 ^ 9 * η * R ^ 6 ≤ 0.00001 := by
      have : R ^ 6 ≤ R ^ 7 := by nlinarith [pow_nonneg hR0.le 6]
      have : η * R ^ 6 ≤ η * R ^ 7 := mul_le_mul_of_nonneg_left this hηpos.le
      linarith
    exact mul_le_mul_of_nonneg_right h1 hm0
  have hT_g10 : 20000000 * k ^ 4 * (2 * ∫ t : TorMom 2, g10 R (tx μ t)) ≤ μ * (0.00001 * min (k ^ 2) 1) := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI_g10 zero_le_two) (by positivity : 0 ≤ 20000000 * k ^ 4)
    refine h1.trans ?_
    have heq : 20000000 * k ^ 4 * (2 * (μ * (20 / R ^ 8))) = μ * (800000000 / R ^ 8 * k ^ 4) := by ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ hμ.le
    calc 800000000 / R ^ 8 * k ^ 4
        ≤ 800000000 / R ^ 8 * (R ^ 4 * min (k ^ 2) 1) := mul_le_mul_of_nonneg_left hk4_min (by positivity)
      _ = (800000000 / R ^ 4) * min (k ^ 2) 1 := by field_simp [hR0.ne']
      _ ≤ 0.00001 * min (k ^ 2) 1 := by
          refine mul_le_mul_of_nonneg_right ?_ hm0
          rw [div_le_iff₀ (by positivity)]
          have : (10000 : ℝ) ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ (by norm_num) hR 4
          linarith
  have hT_ball : 500000 * η ^ 2 * k ^ 4 * ∫ t : TorMom 2, ballInd (3 * R) (tx μ t) ≤ μ * (0.00001 * min (k ^ 2) 1) := by
    have h1 := mul_le_mul_of_nonneg_left hI_ball (by positivity : 0 ≤ 500000 * η ^ 2 * k ^ 4)
    refine h1.trans ?_
    have heq : 500000 * η ^ 2 * k ^ 4 * (μ * (72 * R ^ 2)) = μ * (36000000 * η ^ 2 * R ^ 2 * k ^ 4) := by ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ hμ.le
    calc 36000000 * η ^ 2 * R ^ 2 * k ^ 4
        ≤ 36000000 * η ^ 2 * R ^ 2 * (R ^ 4 * min (k ^ 2) 1) := mul_le_mul_of_nonneg_left hk4_min (by positivity)
      _ = 36000000 * η ^ 2 * R ^ 6 * min (k ^ 2) 1 := by ring
      _ ≤ 0.00001 * min (k ^ 2) 1 := by
          refine mul_le_mul_of_nonneg_right ?_ hm0
          have : R ^ 6 ≤ R ^ 7 := by nlinarith [pow_nonneg hR0.le 6]
          have : η ^ 2 * R ^ 6 ≤ η * R ^ 7 := mul_le_mul (by nlinarith) this (by positivity) hηpos.le
          linarith
  have hfin : 0.0001 * μ * min (k ^ 2) 1 ≤ μ * (0.00015 * min (k ^ 2) 1 - 0.00001 * min (k ^ 2) 1) -
      μ * (0.00001 * min (k ^ 2) 1) - (μ * (0.00001 * min (k ^ 2) 1) + μ * (0.00001 * min (k ^ 2) 1)) := by
    have : 0 ≤ μ * min (k ^ 2) 1 := mul_nonneg hμ.le hm0
    linarith [show μ * (0.00015 * min (k ^ 2) 1 - 0.00001 * min (k ^ 2) 1) -
      μ * (0.00001 * min (k ^ 2) 1) - (μ * (0.00001 * min (k ^ 2) 1) + μ * (0.00001 * min (k ^ 2) 1)) =
      0.00011 * (μ * min (k ^ 2) 1) by ring,
      show 0.0001 * μ * min (k ^ 2) 1 = 0.0001 * (μ * min (k ^ 2) 1) by ring]
  linarith only [hT_main, hT_err, hT_g10, hT_ball, hfin]

/-- Exact relation `‖tx μ K‖ ^ 2 = torMomNormSq K / μ`. -/
private lemma norm_tx_sq_eq_torMomNormSq_div {μ : ℝ} (hμ : 0 < μ) (K : TorMom 2) :
    ‖tx μ K‖ ^ 2 = torMomNormSq K / μ := by
  rw [EuclideanSpace.real_norm_sq_eq, torMomNormSq, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hrep : ∃ r : ℝ, r ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) ∧ (r : UnitAddCircle) = K a ∧
      tx μ K a = 2 * Real.pi / Real.sqrt μ * r := by
    have h := Set.mem_Ioc.mp (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (K a)).2
    refine ⟨(AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (K a)).1, Set.mem_Ioc.mpr ⟨h.1, by linarith⟩,
      AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (-1 / 2 : ℝ)), rfl⟩
  obtain ⟨r, hr, hc, hx⟩ := hrep
  have hn : dist (K a) (0 : UnitAddCircle) = |r| := by
    rw [dist_zero_right, ← hc]
    refine (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr ?_
    rw [abs_one]; exact abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  rw [hx, hn, mul_pow, div_pow, Real.sq_sqrt hμ.le, mul_pow, mul_pow, sq_abs]; ring

/-- Re-indexing linear isometry `EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ι))`. -/
private def reindexIso (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ι)) := by
  let e := Fintype.equivFin ι
  refine
    { toLinearEquiv :=
        { toFun := fun v => WithLp.toLp 2 (fun i => v (e.symm i))
          map_add' := fun u v => by refine PiLp.ext fun i => ?_; rfl
          map_smul' := fun c u => by refine PiLp.ext fun i => ?_; rfl
          invFun := fun w => WithLp.toLp 2 (fun j => w (e j))
          left_inv := fun v => by refine PiLp.ext fun j => ?_; simp
          right_inv := fun w => by refine PiLp.ext fun i => ?_; simp }
      norm_map' := fun v => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        exact Fintype.sum_equiv e.symm _ _ fun _ => rfl }

/-- Scaling `eintegral` by a positive constant when the integrand is bounded above. -/
private lemma eintegral_mul_pos_ge {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]
    {μ L : ℝ} (hμ : 0 < μ) {f : α → ℝ} (hf_top : ∀ᵐ x ∂ν, f x ≤ 1)
    (hle : ((L : ℝ) : EReal) ≤ HubbardPlane.eintegral ν (fun x => (f x : EReal))) :
    ((μ * L : ℝ) : EReal) ≤ HubbardPlane.eintegral ν (fun x => ((μ * f x : ℝ) : EReal)) := by
  unfold HubbardPlane.eintegral at hle ⊢
  set a := ∫⁻ x, ((f x : EReal)).toENNReal ∂ν
  set b := ∫⁻ x, (-(f x : EReal)).toENNReal ∂ν
  have ha_fin : a ≠ ⊤ := by
    have h1 : a ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂ν := by
      refine lintegral_mono_ae (hf_top.mono fun x hx => ?_)
      have hto : ((f x : EReal)).toENNReal = ENNReal.ofReal (f x) := by simp
      rw [hto]
      exact (ENNReal.ofReal_le_ofReal hx).trans (by simp)
    rw [lintegral_const, one_mul] at h1
    exact (lt_of_le_of_lt h1 (measure_lt_top ν Set.univ)).ne
  have hb_fin : b ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top] at hle
    have hbot : (a : EReal) - (⊤ : EReal) = ⊥ := by
      rw [← EReal.coe_ennreal_toReal ha_fin]; simp
    rw [hbot] at hle
    exact (EReal.bot_lt_coe L).not_ge hle
  have hto : ∀ r : ℝ, ((r : EReal)).toENNReal = ENNReal.ofReal r := fun r => by simp
  have hpos : ∫⁻ x, ((μ * f x : ℝ) : EReal).toENNReal ∂ν = ENNReal.ofReal μ * a := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [hto (μ * f x), hto (f x), ENNReal.ofReal_mul hμ.le]
  have hneg : ∫⁻ x, (-((μ * f x : ℝ) : EReal)).toENNReal ∂ν = ENNReal.ofReal μ * b := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← EReal.coe_neg, ← EReal.coe_neg, hto (-(μ * f x)), hto (-f x),
      show -(μ * f x) = μ * (-f x) by ring, ENNReal.ofReal_mul hμ.le]
  rw [hpos, hneg]
  have h1 : L ≤ a.toReal - b.toReal := by
    rw [← EReal.coe_ennreal_toReal ha_fin, ← EReal.coe_ennreal_toReal hb_fin, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hle
    exact hle
  have hma_fin : ENNReal.ofReal μ * a ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha_fin
  have hmb_fin : ENNReal.ofReal μ * b ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb_fin
  rw [← EReal.coe_ennreal_toReal hma_fin, ← EReal.coe_ennreal_toReal hmb_fin, ← EReal.coe_sub,
    EReal.coe_le_coe_iff, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hμ.le, ← mul_sub]
  exact mul_le_mul_of_nonneg_left h1 hμ.le

/-- Main 2D lattice `pairJ` lower bound at `θ' = 0.535`. -/
private lemma exists_lattice_pairJ_lower_2D :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
          η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
          ∃ (m : ℕ) (q : TorMom 2 → EuclideanSpace ℝ (Fin m))
            (Φ : TorMom 2 → EuclideanSpace ℝ (Fin m)),
            Continuous q ∧ HubbardPlane.IsMomentumMap q (latW n₀ s₀) ∧
            Measurable Φ ∧ (∃ C, ∀ p, ‖Φ p‖ ≤ C) ∧
            (∀ K : TorMom 2, K ≠ 0 → ∀ᵐ p : TorMom 2, 0 < pairD (latW n₀ s₀) μ Φ p (p + K)) ∧
            (∀ K : TorMom 2, K ≠ 0 →
              ((c₀ * μ ^ 2 * min (torMomNormSq K / μ) 1 : ℝ) : EReal) ≤
                HubbardPlane.pairJ volume 0.535 (latW n₀ s₀) μ Φ K) := by
  -- Universal constants independent of `n₀`!
  set ε₁ : ℝ := min 1 (0.001 / (ballVol 40 + 1))
  have hε₁_pos : 0 < ε₁ := lt_min one_pos (div_pos (by norm_num) (by linarith [ballVol_nonneg 40]))
  have hε₁_le1 : ε₁ ≤ 1 := min_le_left _ _
  have hε₁_vol : ε₁ * ballVol 40 ≤ 0.001 := by
    calc ε₁ * ballVol 40
        ≤ (0.001 / (ballVol 40 + 1)) * ballVol 40 := mul_le_mul_of_nonneg_right (min_le_right _ _) (ballVol_nonneg 40)
      _ ≤ 0.001 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [ballVol_nonneg 40])]
          linarith [ballVol_nonneg 40]
  obtain ⟨M_large, hM_large1, hM_large⟩ := hB_large_535 40 ε₁ (by norm_num) hε₁_pos hε₁_le1
  set R : ℝ := max 10000 (2 * (40 + 2 * Real.sqrt (max M_large 1000) + 3 / ε₁ + 10))
  have hR10000 : 10000 ≤ R := le_max_left _ _
  have hR_M : 2 * (40 + 2 * Real.sqrt (max M_large 1000) + 3 / ε₁ + 10) ≤ R := le_max_right _ _
  have hR0 : 0 < R := by linarith
  -- Return universal `c₀ = 0.0001`!
  refine ⟨0.0001, by norm_num, fun n₀ hn₀ => ?_⟩
  obtain ⟨Rc, hRc, ηc, hηc, Hc⟩ := wS_coercive n₀ hn₀ (max (4 * R ^ 2 + 1000) M_large)
  set R' : ℝ := max (4 * R) (2 * Rc)
  have hR'4R : 4 * R ≤ R' := le_max_left _ _
  have hR'2Rc : 2 * Rc ≤ R' := le_max_right _ _
  have hR'0 : 0 < R' := by linarith
  set S_tol : ℝ := min (min (1 / 10000000) (ε₁ / 4)) (1 / (100 * (ballVol R' + 1)))
  have hS_tol : 0 < S_tol := lt_min (lt_min (by norm_num) (by positivity))
    (div_pos one_pos (by linarith [ballVol_nonneg R']))
  set η₀ : ℝ := min (min (min ηc (1 / (300 * R'))) (1 / (10 ^ 15 * R ^ 7)))
    (min (S_tol / (10 * (2 * R') ^ 2)) (1 / (50000000 * 40 ^ 3)))
  have hη₀ : 0 < η₀ := by positivity
  refine ⟨η₀, hη₀, fun η hη_pos hη_le => ?_⟩
  have hη_c : η ≤ ηc := hη_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hη_R' : η * (3 * R') ≤ 1 / 100 := by
    have h1 : η ≤ 1 / (300 * R') := hη_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hη_R7 : η * R ^ 7 ≤ 1 / 10 ^ 15 := by
    have h1 : η ≤ 1 / (10 ^ 15 * R ^ 7) := hη_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hη_S : 10 * η * (2 * R') ^ 2 ≤ S_tol := by
    have h1 : η ≤ S_tol / (10 * (2 * R') ^ 2) := hη_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hη_T : η * 40 ^ 3 ≤ 1 / 50000000 := by
    have h1 : η ≤ 1 / (50000000 * 40 ^ 3) := hη_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  obtain ⟨μc, hμc, Hμc⟩ := Hc η hη_pos hη_c
  set μ₀ : ℝ := min μc ((1 / (4 * R')) ^ 2)
  have hμ₀ : 0 < μ₀ := by positivity
  refine ⟨μ₀, hμ₀, fun μ s₀ hμ_pos hμ_le hs₀ hη1 hη2 => ?_⟩
  have hcoer_Rc := Hμc μ s₀ hμ_pos (hμ_le.trans (min_le_left _ _)) hs₀ hη1 hη2
  have hcoer_half : ∀ t : TorMom 2, R' / 2 ≤ ‖tx μ t‖ → max (4 * R ^ 2 + 1000) M_large ≤ wS n₀ s₀ μ t :=
    fun t ht => hcoer_Rc t (by linarith)
  have hcoer_R' : ∀ t : TorMom 2, R' ≤ ‖tx μ t‖ → max (4 * R ^ 2 + 1000) M_large ≤ wS n₀ s₀ μ t :=
    fun t ht => hcoer_half t (by linarith)
  have hbox : 4 * R' < Real.pi / Real.sqrt μ := by
    have hsq : Real.sqrt μ ≤ 1 / (4 * R') := by
      rw [Real.sqrt_le_left (by positivity)]
      exact hμ_le.trans (min_le_right _ _)
    rw [lt_div_iff₀ (Real.sqrt_pos.2 hμ_pos)]
    have h1 : 4 * R' * Real.sqrt μ ≤ 4 * R' * (1 / (4 * R')) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    rw [mul_one_div_cancel (by positivity)] at h1
    linarith [Real.pi_gt_three]
  have hS_small : ∀ t : TorMom 2, ‖tx μ t‖ ≤ 2 * R' →
      ‖scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (latT n₀ s₀ μ t)‖ ≤ S_tol := by
    intro t ht
    have h1 := norm_S_le hn₀ hs₀ hμ_pos hη2 (by positivity : 0 ≤ 2 * R') (by linarith : η * (2 * R') ≤ 1 / 2) ht
    have h2 : η * (2 * R') ≤ 1 / 100 := by linarith
    have h3 : 2 * η * (2 * R') ^ 2 + (1 / 3) * η ^ 2 * (2 * R') ^ 3 ≤ 10 * η * (2 * R') ^ 2 := by
      nlinarith [show 0 ≤ η * (2 * R') ^ 2 by positivity]
    exact h1.trans (h3.trans hη_S)
  have hS100 : ∀ t : TorMom 2, ‖tx μ t‖ ≤ R' →
      ‖scaleVec n₀ s₀ (scaleG μ t) - scaleJ n₀ s₀ (latT n₀ s₀ μ t)‖ ≤ 1 / 100 :=
    fun t ht => (hS_small t (by linarith)).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (by norm_num)))
  have hT_close : ∀ t : TorMom 2, ‖tx μ t‖ ≤ 40 → ‖latT n₀ s₀ μ t - tx μ t‖ ≤ 1 / 50000000 := by
    intro t ht
    have h1 := norm_Tmap_sub_self_le hn₀ hs₀ hμ_pos hη2 (by norm_num : (0 : ℝ) ≤ 40) (by linarith : η * 40 ≤ 1 / 2) ht
    have h2 : (1 / 3) * η ^ 2 * 40 ^ 2 * ‖tx μ t‖ ≤ η * 40 ^ 3 := by
      have hη1 : η ≤ 1 := by linarith
      have h3 := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (1 / 3) * η ^ 2 * 40 ^ 2)
      nlinarith
    exact h1.trans (h2.trans hη_T)
  -- Re-index `EuclideanSpace ℝ (ScaleIdx n₀ s₀)` to `EuclideanSpace ℝ (Fin m)` and scale by `√μ`!
  let m := Fintype.card (ScaleIdx n₀ s₀)
  let U := reindexIso (ScaleIdx n₀ s₀)
  let q : TorMom 2 → EuclideanSpace ℝ (Fin m) := fun p => Real.sqrt μ • U (scaleVec n₀ s₀ (scaleG μ p))
  let Φ : TorMom 2 → EuclideanSpace ℝ (Fin m) := fun p => Real.sqrt μ • U (latPhi n₀ s₀ μ R R' p)
  refine ⟨m, q, Φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (U.continuous.comp (continuous_scaleVec_G n₀ s₀ μ)).const_smul (Real.sqrt μ)
  · refine ⟨?_, fun p p' => ?_⟩
    · dsimp only [q]
      have hg0 : scaleG μ 0 = 0 := by
        funext a z; simp [scaleG, UnitAddTorus.mFourier]
      have hv0 : scaleVec n₀ s₀ 0 = 0 := by
        refine PiLp.ext fun i => ?_
        simp [scaleVec]
        right
        rcases i.2.2 with ⟨k, hk⟩
        interval_cases k <;> rfl
      rw [hg0, hv0, map_zero, smul_zero]
    · dsimp only [q]
      rw [← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        U.norm_map, mul_pow, Real.sq_sqrt hμ_pos.le, scaleVec_sub, norm_scaleVec]
      have hsub : ∑ a : Fin 2, ∑ z ∈ scaleSet n₀ s₀, scaleC n₀ s₀ z.1 * ‖scaleG μ p a z - scaleG μ p' a z‖ ^ 2 =
          wS n₀ s₀ μ (p - p') := by
        rw [wS_eq n₀ s₀ hμ_pos]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
        have h : ‖scaleG μ p a z - scaleG μ p' a z‖ = ‖scaleG μ (p - p') a z‖ := by
          rw [scaleG, scaleG, scaleG, ← sub_div, sub_sub_sub_cancel_right, norm_div, norm_div, mFourier_sub_norm]
        rw [h]
      rw [hsub, wS, mul_div_cancel₀ _ hμ_pos.ne']
  · exact (U.continuous.measurable.comp (measurable_latPhi n₀ s₀ μ R R')).const_smul (Real.sqrt μ)
  · obtain ⟨C, hC⟩ := norm_latPhi_bounded hn₀ hs₀ hμ_pos R R'
    refine ⟨Real.sqrt μ * C, fun p => ?_⟩
    dsimp only [Φ]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), U.norm_map]
    exact mul_le_mul_of_nonneg_left (hC p) (Real.sqrt_nonneg _)
  · -- `∀ K ≠ 0, ∀ᵐ p, 0 < pairD (latW n₀ s₀) μ Φ p (p + K)`
    intro K _
    have hD_scale : ∀ p p', pairD (latW n₀ s₀) μ Φ p p' = μ * pairD (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') p p' := by
      intro p p'
      have hw : ∀ u, latW n₀ s₀ u = μ * wS n₀ s₀ μ u := fun u => by rw [wS, mul_div_cancel₀ _ hμ_pos.ne']
      unfold pairD; dsimp only [Φ]
      rw [hw p, hw p', show μ * wS n₀ s₀ μ p - μ = μ * (wS n₀ s₀ μ p - 1) by ring,
        show μ * wS n₀ s₀ μ p' - μ = μ * (wS n₀ s₀ μ p' - 1) by ring,
        abs_mul, abs_mul, abs_of_pos hμ_pos,
        norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), U.norm_map, U.norm_map,
        mul_pow, mul_pow, Real.sq_sqrt hμ_pos.le,
        inner_smul_left, inner_smul_right, U.inner_map_map]
      simp only [conj_trivial]
      have hsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ_pos.le
      linear_combination (inner ℝ (latPhi n₀ s₀ μ R R' p) (latPhi n₀ s₀ μ R R' p')) * hsq
    filter_upwards [ae_wS_ne_one hn₀ hs₀ hμ_pos hη2 hR'0 (by linarith : η * R' ≤ 1 / 2)
      (fun t ht => (by nlinarith : 2 ≤ 4 * R ^ 2 + 1000).trans ((le_max_left _ _).trans (hcoer_R' t ht)))] with p hne
    rw [hD_scale]
    have hlo := pairD_latPhi_lower hn₀ hs₀ hμ_pos (by linarith) hR'4R
      (fun t ht => (le_max_left _ _).trans (hcoer_R' t ht)) hS100 p (p + K)
    have hpos : 0 < pairD (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') p (p + K) := by
      linarith [abs_pos.2 (sub_ne_zero.2 hne), abs_nonneg (wS n₀ s₀ μ (p + K) - 1)]
    exact mul_pos hμ_pos hpos
  · -- `∀ K ≠ 0, ((0.0001 * μ^2 * min (torMomNormSq K / μ) 1 : ℝ) : EReal) ≤ pairJ volume 0.535 (latW n₀ s₀) μ Φ K`
    intro K hK
    have hβ_scale : ∀ p p', pairBeta 0.535 (latW n₀ s₀) μ Φ p p' =
        μ * pairBeta Cert2D.theta1 (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') p p' := by
      intro p p'
      have hw : ∀ u, latW n₀ s₀ u = μ * wS n₀ s₀ μ u := fun u => by rw [wS, mul_div_cancel₀ _ hμ_pos.ne']
      have hneg : ∀ u, negE (latW n₀ s₀) μ u = μ * negE (wS n₀ s₀ μ) 1 u := fun u => by
        unfold negE; rw [hw u, show μ - μ * wS n₀ s₀ μ u = μ * (1 - wS n₀ s₀ μ u) by ring,
          mul_max_of_nonneg _ _ hμ_pos.le, mul_zero]
      have hF : pairF (latW n₀ s₀) μ p p' = μ * pairF (wS n₀ s₀ μ) 1 p p' := by
        unfold pairF; rw [hneg p, hneg p']; ring
      have hB : pairB 0.535 (latW n₀ s₀) p p' = μ * pairB Cert2D.theta1 (wS n₀ s₀ μ) p p' := by
        unfold pairB Cert2D.theta1; rw [hw (p - p')]; ring
      have hG : pairG Φ p p' = μ * pairG (latPhi n₀ s₀ μ R R') p p' := by
        unfold pairG; dsimp only [Φ]
        rw [← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), U.norm_map,
          mul_pow, Real.sq_sqrt hμ_pos.le]; ring
      have hD : pairD (latW n₀ s₀) μ Φ p p' = μ * pairD (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') p p' := by
        unfold pairD; dsimp only [Φ]
        rw [hw p, hw p', show μ * wS n₀ s₀ μ p - μ = μ * (wS n₀ s₀ μ p - 1) by ring,
          show μ * wS n₀ s₀ μ p' - μ = μ * (wS n₀ s₀ μ p' - 1) by ring,
          abs_mul, abs_mul, abs_of_pos hμ_pos,
          norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), U.norm_map, U.norm_map,
          mul_pow, mul_pow, Real.sq_sqrt hμ_pos.le,
          inner_smul_left, inner_smul_right, U.inner_map_map]
        simp only [conj_trivial]
        have hsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ_pos.le
        linear_combination (inner ℝ (latPhi n₀ s₀ μ R R' p) (latPhi n₀ s₀ μ R R' p')) * hsq
      unfold pairBeta
      rw [hF, hB, hG, hD]
      have hnum : (2 * (μ * pairF (wS n₀ s₀ μ) 1 p p') + 2 * (μ * pairB Cert2D.theta1 (wS n₀ s₀ μ) p p') -
          μ * pairG (latPhi n₀ s₀ μ R R') p p') ^ 2 =
          μ ^ 2 * (2 * pairF (wS n₀ s₀ μ) 1 p p' + 2 * pairB Cert2D.theta1 (wS n₀ s₀ μ) p p' -
          pairG (latPhi n₀ s₀ μ R R') p p') ^ 2 := by ring
      rw [hnum, show 8 * (μ * pairD (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') p p') =
        μ * (8 * pairD (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') p p') by ring, sq, mul_assoc,
        mul_div_mul_left _ _ hμ_pos.ne']
      ring
    have hJ_scale : HubbardPlane.pairJ volume 0.535 (latW n₀ s₀) μ Φ K =
        HubbardPlane.eintegral volume (fun p => ((μ * pairBeta Cert2D.theta1 (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') p (p + K) : ℝ) : EReal)) := by
      unfold HubbardPlane.pairJ
      congr 1; funext p; rw [hβ_scale p (p + K)]
    have hβ_top : ∀ᵐ p : TorMom 2, pairBeta Cert2D.theta1 (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') p (p + K) ≤ 1 := by
      refine Filter.Eventually.of_forall fun p => ?_
      have hDnn : 0 ≤ pairD (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') p (p + K) :=
        le_trans (by positivity) (pairD_latPhi_lower hn₀ hs₀ hμ_pos (by linarith) hR'4R
          (fun t ht => (le_max_left _ _).trans (hcoer_R' t ht)) hS100 p (p + K))
      have hneg1 : ∀ u, negE (wS n₀ s₀ μ) 1 u ≤ 1 := fun u => by
        unfold negE; refine max_le zero_le_one ?_
        have : 0 ≤ wS n₀ s₀ μ u := by rw [← norm_latT_sq n₀ s₀ hμ_pos]; positivity
        linarith
      have hF1 : pairF (wS n₀ s₀ μ) 1 p (p + K) ≤ 1 := by unfold pairF; linarith [hneg1 p, hneg1 (p + K)]
      unfold pairBeta
      have hdiv : 0 ≤ (2 * pairF (wS n₀ s₀ μ) 1 p (p + K) + 2 * pairB Cert2D.theta1 (wS n₀ s₀ μ) p (p + K) -
          pairG (latPhi n₀ s₀ μ R R') p (p + K)) ^ 2 / (8 * pairD (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') p (p + K)) :=
        div_nonneg (sq_nonneg _) (by linarith)
      linarith
    have htxK_ne : tx μ K ≠ 0 := by
      intro h0
      have hsq := norm_tx_sq_eq_torMomNormSq_div hμ_pos K
      rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
      have htor0 : torMomNormSq K = 0 := by
        have := (div_eq_zero_iff.1 hsq.symm).resolve_right hμ_pos.ne'; exact this
      apply hK
      funext a
      have hsum := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) => sq_nonneg (2 * Real.pi * dist (K j) (0 : UnitAddCircle)))
      have ha := hsum.1 htor0 a (Finset.mem_univ a)
      have ha' := eq_zero_of_pow_eq_zero ha
      have hd0 : dist (K a) (0 : UnitAddCircle) = 0 := (mul_eq_zero.1 ha').resolve_left (by positivity)
      exact dist_eq_zero.1 hd0
    have hrescaled_J : ((0.0001 * μ * min (‖tx μ K‖ ^ 2) 1 : ℝ) : EReal) ≤
        HubbardPlane.pairJ volume Cert2D.theta1 (wS n₀ s₀ μ) 1 (latPhi n₀ s₀ μ R R') K := by
      rcases le_or_gt ‖tx μ K‖ (R / 2) with hsmall | hlarge
      · exact pairJ_small_K_2D hn₀ hs₀ hμ_pos hη_pos hη2 hR10000 hR'4R hη_R' hη_R7 hbox
          (fun t ht => (le_max_left _ _).trans (hcoer_half t ht)) hS100 K htxK_ne hsmall
      · have hbig := pairJ_large_K_2D hn₀ hs₀ hμ_pos hη2 hε₁_pos hε₁_le1 hε₁_vol hM_large
          (by linarith) hR_M hR'4R (by linarith) (by linarith) hcoer_R' hS_small hT_close K hlarge
        refine le_trans ?_ hbig
        rw [EReal.coe_le_coe_iff]
        have hmin1 : min (‖tx μ K‖ ^ 2) 1 ≤ 1 := min_le_right _ _
        nlinarith [mul_le_mul_of_nonneg_left hmin1 (by positivity : 0 ≤ 0.0001 * μ)]
    rw [hJ_scale, ← norm_tx_sq_eq_torMomNormSq_div hμ_pos K]
    have hmul := eintegral_mul_pos_ge volume hμ_pos hβ_top hrescaled_J
    have heq : μ * (0.0001 * μ * min (‖tx μ K‖ ^ 2) 1) = 0.0001 * μ ^ 2 * min (‖tx μ K‖ ^ 2) 1 := by ring
    rwa [heq] at hmul

/-- **2D shifted-`θ'` lattice lower bound for projections (`θ' = 0.535`):**
There exists `c₁ > 0` (independent of `n₀`) such that for every `n₀ ≥ 1`, all sufficiently small `η`
and then all sufficiently small `μ`, for all `Ω`, `χ`, and orthogonal projections `0 ≤ Γ ≤ P`:
`c₁ μ^2 ℬ(m) ≤ 𝒬_{0.535}(Γ) - μ Tr(Γ) + |Ω| ∫ e_- dp`. -/
theorem shifted_pair_bound_proj_2D :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
          η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
          ∀ (Ω : Finset (Fin 2 → ℤ)) (χ : (Fin 2 → ℤ) → Fin 2 → ℂ)
            (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
            (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) →
            IsAdmissibleGamma Ω χ Γ → Γ * Γ = Γ →
            c₁ * μ ^ (1 + Dim.d2.toReal / 2) * boundaryB .d2 μ Ω χ ≤
              formQ .d2 (thetaVal .d2 + 0.001) n₀ s₀ Ω χ Γ - μ * Γ.trace.re +
                (Ω.card : ℝ) * ∫ p : TorMom 2, negPartE .d2 n₀ s₀ μ p := by
  obtain ⟨c₀, hc₀, hpair⟩ := exists_lattice_pairJ_lower_2D
  refine ⟨2 * c₀, by linarith, fun n₀ hn₀ => ?_⟩
  obtain ⟨η₀, hη₀, hη⟩ := hpair n₀ hn₀
  refine ⟨η₀, hη₀, fun η hη_pos hη_le => ?_⟩
  obtain ⟨μ₀, hμ₀, hμs⟩ := hη η hη_pos hη_le
  refine ⟨μ₀, hμ₀, fun μ s₀ hμ_pos hμ_le hs₀ hη1 hη2 Ω χ Γ hχ hΓ hΓidem => ?_⟩
  obtain ⟨m, q, Φ, hq_cont, hqw, hΦ_meas, hΦ_bdd, hD, hJ⟩ :=
    hμs μ s₀ hμ_pos hμ_le hs₀ hη1 hη2
  obtain ⟨n, ψ, hψ_frame, hΓ_tr, htimeQ⟩ :=
    exists_frame_of_admissible_proj n₀ s₀ 0.535 Ω χ hχ Γ hΓ hΓidem
  have h53 := (HubbardPlane.theorem_5_3_lattice (by decide : 0 < 2) q (latW n₀ s₀) hq_cont hqw
    (siteProj Ω χ) (siteProj_isProj Ω χ hχ) (siteProj_trace_summable Ω χ) ψ hψ_frame
    Φ hΦ_meas hΦ_bdd 0.535 μ (by norm_num) (by norm_num) hμ_pos hD).1
  rw [thetaVal_d2_add, dim_d2_exp μ]
  have hneg : (∫ p : TorMom 2, negPartE .d2 n₀ s₀ μ p) =
      ∫ p : TorMom 2, HubbardPlane.negE (latW n₀ s₀) μ p := rfl
  rw [← hneg, siteProj_tsum_trace Ω χ hχ, htimeQ, ← hΓ_tr] at h53
  have hB_int : Integrable (fun K : TorMom 2 =>
      (2 * c₀ * μ ^ 2) * (min (torMomNormSq K / μ) 1 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2)) volume :=
    (boundaryB_integrable μ Ω χ).const_mul (2 * c₀ * μ ^ 2)
  have hB_nn : ∀ K : TorMom 2,
      0 ≤ (2 * c₀ * μ ^ 2) * (min (torMomNormSq K / μ) 1 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2) := by
    intro K
    refine mul_nonneg (by positivity) (mul_nonneg ?_ ?_)
    · refine le_min (div_nonneg ?_ hμ_pos.le) zero_le_one
      unfold torMomNormSq
      exact Finset.sum_nonneg fun j _ => sq_nonneg _
    · exact Finset.sum_nonneg fun a _ => sq_nonneg _
  have hae_le : ∀ᵐ K : TorMom 2,
      (((2 * c₀ * μ ^ 2) * (min (torMomNormSq K / μ) 1 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2) : ℝ) : EReal) ≤
        (pairZsq (latHatMat fun x => signN (siteProj Ω χ x)) K : EReal) *
          HubbardPlane.pairJ volume 0.535 (latW n₀ s₀) μ Φ K := by
    filter_upwards [ae_torMom2_ne_zero] with K hK
    have hz : pairZsq (latHatMat fun x => signN (siteProj Ω χ x)) K =
        2 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2 :=
      pairZsq_signN_eq_two_magHat Ω χ hχ K
    rw [hz]
    have hJK := hJ K hK
    have hmag_nn : 0 ≤ (2 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2 : ℝ) :=
      mul_nonneg zero_le_two (Finset.sum_nonneg fun a _ => sq_nonneg _)
    have hmul : ((2 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2 : ℝ) : EReal) *
        ((c₀ * μ ^ 2 * min (torMomNormSq K / μ) 1 : ℝ) : EReal) ≤
        ((2 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2 : ℝ) : EReal) *
          HubbardPlane.pairJ volume 0.535 (latW n₀ s₀) μ Φ K :=
      ereal_mul_le_mul_of_nonneg_left hmag_nn hJK
    rw [← EReal.coe_mul] at hmul
    have heq : (2 * c₀ * μ ^ 2) * (min (torMomNormSq K / μ) 1 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2) =
        (2 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2) * (c₀ * μ ^ 2 * min (torMomNormSq K / μ) 1) := by ring
    rw [heq]
    exact hmul
  have heint_ge := eintegral_ge_of_ae_ge volume hB_int hB_nn hae_le
  have hint_eq : (∫ K : TorMom 2,
      (2 * c₀ * μ ^ 2) * (min (torMomNormSq K / μ) 1 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2)) =
      (2 * c₀) * μ ^ 2 * boundaryB .d2 μ Ω χ := by
    rw [MeasureTheory.integral_const_mul]
    have hb : boundaryB .d2 μ Ω χ =
        ∫ K : TorMom 2, min (torMomNormSq K / μ) 1 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2 := rfl
    rw [hb]
  rw [hint_eq] at heint_ge
  exact EReal.coe_le_coe_iff.mp (le_trans heint_ge h53)

end HubbardFerro.Excess
