-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Spin.Weights

/-! # Integrals over the direction -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Spin

open scoped BigOperators ComplexConjugate Matrix
open MeasureTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

instance : IsProbabilityMeasure dirMeasure := by
  constructor
  have hpos : 0 < volume (Metric.ball (0 : Dir) 1) := Metric.measure_ball_pos volume (0 : Dir) (by norm_num)
  have hfin : volume (Metric.ball (0 : Dir) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [dirMeasure, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hpos.ne' hfin

private lemma dir_normSq (z : Dir) : conj (z 0) * z 0 + conj (z 1) * z 1 = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.conj_mul', Complex.conj_mul']
  push_cast
  rfl

theorem dirVec_unit (z : Dir) : ip (dirVec z) (dirVec z) = 1 := by
  rw [ip, dotProduct, Fin.sum_univ_two]
  change conj (dirVec z 0) * dirVec z 0 + conj (dirVec z 1) * dirVec z 1 = 1
  by_cases hz : z = 0
  · simp [dirVec, hz]
  · have hn : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    have h := dir_normSq z
    simp only [dirVec, ite_eq_right hz, map_mul, Complex.conj_ofReal]
    push_cast at h ⊢
    field_simp
    linear_combination h

theorem measurable_dirVec : Measurable dirVec := by
  classical
  have hcoord (i : Fin 2) : Measurable (fun z : Dir => z i) := by
    fun_prop
  have hnorm : Measurable (fun z : Dir => ((‖z‖⁻¹ : ℝ) : ℂ)) := by
    fun_prop
  have hscale : Measurable
      (fun z : Dir => fun i : Fin 2 => ((‖z‖⁻¹ : ℝ) : ℂ) * z i) := by
    apply Measurable.of_eval
    intro i
    exact hnorm.mul (hcoord i)
  unfold dirVec
  exact Measurable.ite (measurableSet_singleton (0 : Dir)) measurable_const hscale

private lemma dirVec_coord_le (z : Dir) (i : Fin 2) : ‖dirVec z i‖ ≤ 1 := by
  have h := dirVec_unit z
  rw [ip, dotProduct, Fin.sum_univ_two] at h
  change conj (dirVec z 0) * dirVec z 0 + conj (dirVec z 1) * dirVec z 1 = 1 at h
  rw [Complex.conj_mul', Complex.conj_mul'] at h
  have h' : ‖dirVec z 0‖ ^ 2 + ‖dirVec z 1‖ ^ 2 = 1 := by exact_mod_cast h
  refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
  fin_cases i
  · change ‖dirVec z 0‖ ^ 2 ≤ 1
    nlinarith [sq_nonneg ‖dirVec z 1‖]
  · change ‖dirVec z 1‖ ^ 2 ≤ 1
    nlinarith [sq_nonneg ‖dirVec z 0‖]

private lemma dir_integrable (G : (Fin 2 → ℂ) → ℂ) (hG : Continuous G) :
    Integrable (fun z => G (dirVec z)) dirMeasure := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin 2 → ℂ) 1).exists_bound_of_continuousOn hG.continuousOn
  refine ⟨(hG.measurable.comp measurable_dirVec).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := C) (Filter.Eventually.of_forall fun z => hC _ ?_)⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact dirVec_coord_le z

/-! ### Rotations of the direction -/

private def actD (g : Matrix (Fin 2) (Fin 2) ℂ) (z : Dir) : Dir := WithLp.toLp 2 (g *ᵥ WithLp.ofLp z)

private lemma actD_norm (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : star g * g = 1) (z : Dir) : ‖actD g z‖ = ‖z‖ := by
  have hd : ∀ w : Dir, star (WithLp.ofLp w) ⬝ᵥ WithLp.ofLp w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    intro w
    rw [← dir_normSq, dotProduct, Fin.sum_univ_two]
    rfl
  have h1 : ((‖actD g z‖ ^ 2 : ℝ) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hd, ← hd]
    change star (g *ᵥ WithLp.ofLp z) ⬝ᵥ (g *ᵥ WithLp.ofLp z) = _
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.star_eq_conjTranspose, hg,
      Matrix.vecMul_one]
  have h2 : ‖actD g z‖ ^ 2 = ‖z‖ ^ 2 := Complex.ofReal_injective h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

private def isoD (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : star g * g = 1) : Dir ≃ₗᵢ[ℝ] Dir :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := actD g
      map_add' := fun z w => by
        apply (WithLp.equiv 2 _).injective
        change g *ᵥ (WithLp.ofLp z + WithLp.ofLp w) = g *ᵥ WithLp.ofLp z + g *ᵥ WithLp.ofLp w
        exact Matrix.mulVec_add _ _ _
      map_smul' := fun r z => by
        apply (WithLp.equiv 2 _).injective
        change g *ᵥ (r • WithLp.ofLp z) = r • (g *ᵥ WithLp.ofLp z)
        exact Matrix.mulVec_smul _ _ _
      norm_map' := actD_norm g hg } rfl

private lemma actD_integral (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : star g * g = 1) (f : Dir → ℂ) :
    ∫ z, f (actD g z) ∂dirMeasure = ∫ z, f z ∂dirMeasure := by
  rw [dirMeasure, integral_smul_measure, integral_smul_measure]
  congr 1
  have h1 := (isoD g hg).measurePreserving.setIntegral_preimage_emb
    (isoD g hg).toHomeomorph.measurableEmbedding f (Metric.ball (0 : Dir) 1)
  rw [LinearIsometryEquiv.preimage_ball, map_zero] at h1
  exact h1

private lemma dirVec_act (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : star g * g = 1) (z : Dir) (hz : z ≠ 0) :
    dirVec (actD g z) = g *ᵥ dirVec z := by
  have hn := actD_norm g hg z
  have hz' : actD g z ≠ 0 := by
    rw [← norm_ne_zero_iff, hn]
    exact norm_ne_zero_iff.2 hz
  rw [dirVec, dirVec, ite_eq_right hz', ite_eq_right hz, hn]
  change ((‖z‖⁻¹ : ℝ) : ℂ) • (g *ᵥ WithLp.ofLp z) = g *ᵥ (((‖z‖⁻¹ : ℝ) : ℂ) • WithLp.ofLp z)
  exact (Matrix.mulVec_smul _ _ _).symm

private lemma dirVec_integral (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : star g * g = 1) (G : (Fin 2 → ℂ) → ℂ) :
    ∫ z, G (g *ᵥ dirVec z) ∂dirMeasure = ∫ z, G (dirVec z) ∂dirMeasure := by
  rw [← actD_integral g hg fun z => G (dirVec z)]
  have h0 : ∀ᵐ z ∂dirMeasure, z ≠ 0 := by
    have hac : dirMeasure ≪ (volume : Measure Dir) :=
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
    exact hac.ae_le (Measure.ae_ne volume (0 : Dir))
  refine integral_congr_ae (h0.mono fun z hz => ?_)
  change G (g *ᵥ dirVec z) = G (dirVec (actD g z))
  rw [dirVec_act g hg z hz]

/-! ### Averages of operators -/

private def av (G : (Fin 2 → ℂ) → Op V) : Op V := Matrix.of fun σ τ => ∫ z, G (dirVec z) σ τ ∂dirMeasure

private lemma op_lin (L : Op V →ₗ[ℂ] ℂ) (M : Op V) : L M = ∑ σ, ∑ τ, L (Matrix.single σ τ 1) * M σ τ := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h : Matrix.single σ τ (M σ τ) = M σ τ • Matrix.single σ τ (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h, map_smul, smul_eq_mul, mul_comm]

private lemma av_lin (G : (Fin 2 → ℂ) → Op V) (hG : Continuous G) (L : Op V →ₗ[ℂ] ℂ) :
    ∫ z, L (G (dirVec z)) ∂dirMeasure = L (av G) := by
  have hi : ∀ σ τ, Integrable (fun z => L (Matrix.single σ τ 1) * G (dirVec z) σ τ) dirMeasure := fun σ τ =>
    (dir_integrable (fun χ => G χ σ τ) (hG.matrix_elem σ τ)).const_mul _
  rw [op_lin L (av G)]
  have h1 : ∀ z, L (G (dirVec z)) = ∑ σ, ∑ τ, L (Matrix.single σ τ 1) * G (dirVec z) σ τ := fun z => op_lin L _
  simp only [h1]
  rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => hi σ τ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ fun τ _ => hi σ τ]
  exact Finset.sum_congr rfl fun τ _ => integral_const_mul _ _

/-! ### Rotations of the spins -/

private def tens (m : V → Matrix (Fin 2) (Fin 2) ℂ) : Op V := Matrix.of fun σ τ => ∏ y, m y (σ y) (τ y)

private lemma tens_mul (m m' : V → Matrix (Fin 2) (Fin 2) ℂ) : tens m * tens m' = tens fun y => m y * m' y := by
  ext σ τ
  simp only [tens, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun κ _ => Finset.prod_mul_distrib.symm

private lemma tens_star (m : V → Matrix (Fin 2) (Fin 2) ℂ) : star (tens m) = tens fun y => star (m y) := by
  ext σ τ
  simp only [tens, Matrix.star_apply, Matrix.of_apply, star_prod]

private lemma tens_one : tens (fun _ : V => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext σ τ
  simp only [tens, Matrix.of_apply]
  by_cases h : σ = τ
  · subst h
    rw [Matrix.one_apply_eq]
    exact Finset.prod_eq_one fun y _ => Matrix.one_apply_eq _
  · rw [Matrix.one_apply_ne h]
    obtain ⟨y, hy⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ y) (Matrix.one_apply_ne hy)

/-- The rotation `g` of all spins in `A`. -/
private def rho (A : Finset V) (g : Matrix (Fin 2) (Fin 2) ℂ) : Op V := tens fun y => if y ∈ A then g else 1

private lemma rho_star_mul (A : Finset V) (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : star g * g = 1) :
    star (rho A g) * rho A g = 1 := by
  rw [rho, tens_star, tens_mul, ← tens_one]
  congr 1; funext y
  split_ifs
  · exact hg
  · rw [star_one, one_mul]

private lemma rho_swap (A : Finset V) (g : Matrix (Fin 2) (Fin 2) ℂ) (p q : V) (hp : p ∈ A) (hq : q ∈ A) (σ τ : Cfg V) :
    rho A g (swapCfg p q σ) τ = rho A g σ (swapCfg p q τ) := by
  simp only [rho, tens, Matrix.of_apply, swapCfg, Function.comp]
  refine Fintype.prod_equiv (Equiv.swap p q) _ _ fun y => ?_
  have hm : (Equiv.swap p q y ∈ A) ↔ y ∈ A := by
    by_cases h1 : y = p
    · subst h1; simp [hp, hq]
    by_cases h2 : y = q
    · subst h2; simp [hp, hq]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [Equiv.swap_apply_self]
  simp only [hm]

private lemma swapCfg_swapCfg (p q : V) (σ : Cfg V) : swapCfg p q (swapCfg p q σ) = σ := by
  funext y
  simp [swapCfg]

private lemma pairOp_rho (A : Finset V) (g : Matrix (Fin 2) (Fin 2) ℂ) (p q : V) (hp : p ∈ A) (hq : q ∈ A) :
    Commute (pairOp p q) (rho A g) := by
  have h2 : ∀ σ κ : Cfg V, (σ = swapCfg p q κ) ↔ (κ = swapCfg p q σ) := by
    intro σ κ
    constructor
    · rintro rfl; exact (swapCfg_swapCfg p q κ).symm
    · rintro rfl; exact (swapCfg_swapCfg p q σ).symm
  change pairOp p q * rho A g = rho A g * pairOp p q
  ext σ τ
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hl : ∑ κ, pairOp p q σ κ * rho A g κ τ = (rho A g σ τ - rho A g (swapCfg p q σ) τ) / 2 := by
    simp only [pairOp, Matrix.of_apply, h2 σ, div_mul_eq_mul_div, sub_mul, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp
  have hr : ∑ κ, rho A g σ κ * pairOp p q κ τ = (rho A g σ τ - rho A g σ (swapCfg p q τ)) / 2 := by
    simp only [pairOp, Matrix.of_apply, mul_div_assoc', mul_sub, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp
  rw [hl, hr, rho_swap A g p q hp hq]

private lemma totSq_rho (A : Finset V) (g : Matrix (Fin 2) (Fin 2) ℂ) : Commute (totSq A) (rho A g) := by
  have h := sum_pairOp A
  have h1 : totSq A = (((A.card : ℂ) * (A.card - 1)) / 4 + 3 * A.card / 4) • (1 : Op V) -
      ∑ p ∈ A, ∑ q ∈ A.erase p, pairOp p q := by
    rw [h]; abel
  rw [h1]
  refine Commute.sub_left ((Commute.one_left _).smul_left _) ?_
  exact Commute.sum_left _ _ _ fun p hp => Commute.sum_left _ _ _ fun q hq =>
    pairOp_rho A g p q hp (Finset.mem_of_mem_erase hq)

private def ketbra (φ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec φ (star φ)

private lemma ketbra_rot (g : Matrix (Fin 2) (Fin 2) ℂ) (φ : Fin 2 → ℂ) : ketbra (g *ᵥ φ) = g * ketbra φ * star g := by
  rw [ketbra, ketbra, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec, Matrix.star_eq_conjTranspose]

private lemma weightProj_tens (A : Finset V) (χ : Fin 2 → ℂ) (ν : ℕ) : weightProj A χ ν =
    ∑ B ∈ A.powersetCard ν, tens fun y => if y ∈ A then ketbra (flipVec χ B y) else 1 := by
  ext σ τ
  rw [Matrix.sum_apply]
  simp only [weightProj, tens, Matrix.of_apply]
  by_cases h : ∀ y, y ∉ A → σ y = τ y
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← Finset.prod_subset (Finset.subset_univ A), prodVec, prodVec, map_prod, ← Finset.prod_mul_distrib]
    · refine Finset.prod_congr rfl fun y hy => ?_
      rw [ite_eq_left hy]
      rfl
    · intro y _ hy
      rw [ite_eq_right hy, h y hy, Matrix.one_apply_eq]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨y, hy, hn⟩ := h
    refine (Finset.sum_eq_zero fun B _ => Finset.prod_eq_zero (Finset.mem_univ y) ?_).symm
    rw [ite_eq_right hy, Matrix.one_apply_ne hn]

private lemma topProj_rot (A : Finset V) (ν : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) (hp : ∀ χ, perp (g *ᵥ χ) = g *ᵥ perp χ)
    (χ : Fin 2 → ℂ) : topProj A (g *ᵥ χ) ν = rho A g * topProj A χ ν * star (rho A g) := by
  have hw : weightProj A (g *ᵥ χ) ν = rho A g * weightProj A χ ν * star (rho A g) := by
    rw [weightProj_tens, weightProj_tens, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [rho, tens_star, tens_mul, tens_mul]
    congr 1; funext y
    split_ifs
    · rw [← ketbra_rot]
      congr 1
      rw [flipVec, flipVec]
      split_ifs
      · exact hp χ
      · rfl
    · rw [star_one, mul_one, mul_one]
  have hc := (spinProj_commute A (A.card - 2 * ν) _ (totSq_rho A g)).eq
  rw [topProj, topProj, hw, ← mul_assoc, ← mul_assoc, hc, mul_assoc (rho A g)]

/-! ### The infinitesimal form -/

/-- `exp(i t σ_a)`. -/
private def rotG (a : Fin 3) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos t : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Complex.I * ((Real.sin t : ℝ) : ℂ)) • sigma a

private lemma rotG_0 (t : ℝ) : rotG 0 t = !![((Real.cos t : ℝ) : ℂ), Complex.I * ((Real.sin t : ℝ) : ℂ);
    Complex.I * ((Real.sin t : ℝ) : ℂ), ((Real.cos t : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotG, sigma, -Complex.ofReal_cos, -Complex.ofReal_sin]

private lemma rotG_1 (t : ℝ) : rotG 1 t = !![((Real.cos t : ℝ) : ℂ), ((Real.sin t : ℝ) : ℂ);
    -((Real.sin t : ℝ) : ℂ), ((Real.cos t : ℝ) : ℂ)] := by
  have hi : ∀ z : ℂ, Complex.I * z * Complex.I = -z := fun z => by
    linear_combination z * Complex.I_mul_I
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotG, sigma, hi, -Complex.ofReal_cos, -Complex.ofReal_sin]

private lemma rotG_2 (t : ℝ) : rotG 2 t = !![((Real.cos t : ℝ) : ℂ) + Complex.I * ((Real.sin t : ℝ) : ℂ), 0;
    0, ((Real.cos t : ℝ) : ℂ) - Complex.I * ((Real.sin t : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotG, sigma, sub_eq_add_neg, -Complex.ofReal_cos, -Complex.ofReal_sin]

private lemma cs_one (t : ℝ) : ((Real.cos t : ℝ) : ℂ) * ((Real.cos t : ℝ) : ℂ) +
    ((Real.sin t : ℝ) : ℂ) * ((Real.sin t : ℝ) : ℂ) = 1 := by
  have h := Real.cos_sq_add_sin_sq t
  rw [pow_two, pow_two] at h
  exact_mod_cast h

private lemma rotG_unit (a : Fin 3) (t : ℝ) : star (rotG a t) * rotG a t = 1 := by
  have h := cs_one t
  have hc : ∀ x : ℝ, conj (x : ℂ) = x := Complex.conj_ofReal
  have key : ∀ m : Matrix (Fin 2) (Fin 2) ℂ, conj (m 0 0) * m 0 0 + conj (m 1 0) * m 1 0 = 1 →
      conj (m 0 0) * m 0 1 + conj (m 1 0) * m 1 1 = 0 → conj (m 0 1) * m 0 0 + conj (m 1 1) * m 1 0 = 0 →
      conj (m 0 1) * m 0 1 + conj (m 1 1) * m 1 1 = 1 → star m * m = 1 := by
    intro m h00 h01 h10 h11
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  have hI := Complex.I_mul_I
  fin_cases a
  · change star (rotG 0 t) * rotG 0 t = 1
    rw [rotG_0]
    generalize ((Real.cos t : ℝ) : ℂ) = c, hc (Real.cos t) = hcc, ((Real.sin t : ℝ) : ℂ) = s, hc (Real.sin t) = hss at *
    apply key <;> simp [hcc, hss]
    · linear_combination h - s * s * hI
    · ring
    · ring
    · linear_combination h - s * s * hI
  · change star (rotG 1 t) * rotG 1 t = 1
    rw [rotG_1]
    generalize ((Real.cos t : ℝ) : ℂ) = c, hc (Real.cos t) = hcc, ((Real.sin t : ℝ) : ℂ) = s, hc (Real.sin t) = hss at *
    apply key <;> simp [hcc, hss]
    · linear_combination h
    · ring
    · ring
    · linear_combination h
  · change star (rotG 2 t) * rotG 2 t = 1
    rw [rotG_2]
    generalize ((Real.cos t : ℝ) : ℂ) = c, hc (Real.cos t) = hcc, ((Real.sin t : ℝ) : ℂ) = s, hc (Real.sin t) = hss at *
    apply key <;> simp [hcc, hss]
    · linear_combination h - s * s * hI
    · linear_combination h - s * s * hI

private lemma mulVec_two (m : Matrix (Fin 2) (Fin 2) ℂ) (χ : Fin 2 → ℂ) : m *ᵥ χ =
    ![m 0 0 * χ 0 + m 0 1 * χ 1, m 1 0 * χ 0 + m 1 1 * χ 1] := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> rfl

private lemma rotG_perp (a : Fin 3) (t : ℝ) (χ : Fin 2 → ℂ) : perp (rotG a t *ᵥ χ) = rotG a t *ᵥ perp χ := by
  have hc : ∀ x : ℝ, conj (x : ℂ) = x := Complex.conj_ofReal
  have key : ∀ m : Matrix (Fin 2) (Fin 2) ℂ, conj (m 0 0) = m 1 1 → conj (m 1 1) = m 0 0 →
      conj (m 0 1) = - m 1 0 → conj (m 1 0) = - m 0 1 → perp (m *ᵥ χ) = m *ᵥ perp χ := by
    intro m h00 h11 h01 h10
    rw [mulVec_two, mulVec_two, perp, perp]
    ext i
    fin_cases i
    · change -conj (m 1 0 * χ 0 + m 1 1 * χ 1) = m 0 0 * -conj (χ 1) + m 0 1 * conj (χ 0)
      rw [map_add, map_mul, map_mul, h11, h10]; ring
    · change conj (m 0 0 * χ 0 + m 0 1 * χ 1) = m 1 0 * -conj (χ 1) + m 1 1 * conj (χ 0)
      rw [map_add, map_mul, map_mul, h00, h01]; ring
  fin_cases a
  · change perp (rotG 0 t *ᵥ χ) = rotG 0 t *ᵥ perp χ
    apply key <;> rw [rotG_0] <;> simp [hc, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · change perp (rotG 1 t *ᵥ χ) = rotG 1 t *ᵥ perp χ
    apply key <;> rw [rotG_1] <;> simp [hc, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · change perp (rotG 2 t *ᵥ χ) = rotG 2 t *ᵥ perp χ
    apply key <;> rw [rotG_2] <;> simp [hc, sub_eq_add_neg, -Complex.ofReal_cos, -Complex.ofReal_sin]

private lemma cos_deriv : HasDerivAt (fun t : ℝ => ((Real.cos t : ℝ) : ℂ)) 0 0 := by
  have h := (Real.hasDerivAt_cos 0).ofReal_comp
  simpa using h

private lemma sin_deriv : HasDerivAt (fun t : ℝ => ((Real.sin t : ℝ) : ℂ)) 1 0 := by
  have h := (Real.hasDerivAt_sin 0).ofReal_comp
  simpa using h

private lemma rotG_zero (a : Fin 3) : rotG a 0 = 1 := by
  simp [rotG]

private lemma rotG_deriv (a : Fin 3) (i j : Fin 2) : HasDerivAt (fun t : ℝ => rotG a t i j) (Complex.I * sigma a i j) 0 := by
  have h1 := (cos_deriv.mul_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)).add
    ((sin_deriv.const_mul Complex.I).mul_const (sigma a i j))
  have h2 : (0 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j + Complex.I * 1 * sigma a i j) = Complex.I * sigma a i j := by ring
  rw [h2] at h1
  exact h1

private lemma rho_one (A : Finset V) : rho A 1 = 1 := by
  rw [rho, ← tens_one]
  congr 1; funext y
  exact ite_self _

private lemma siteOp_entry (x : V) (m : Matrix (Fin 2) (Fin 2) ℂ) (σ τ : Cfg V) :
    siteOp x m σ τ = (∏ y ∈ Finset.univ.erase x, (1 : Matrix (Fin 2) (Fin 2) ℂ) (σ y) (τ y)) * m (σ x) (τ x) := by
  simp only [siteOp, Matrix.of_apply]
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · rw [ite_eq_left h, Finset.prod_eq_one, one_mul]
    intro y hy
    rw [h y (Finset.ne_of_mem_erase hy), Matrix.one_apply_eq]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨y, hy, hn⟩ := h
    have h0 : (∏ y ∈ Finset.univ.erase x, (1 : Matrix (Fin 2) (Fin 2) ℂ) (σ y) (τ y)) = 0 :=
      Finset.prod_eq_zero (i := y) (Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩) (Matrix.one_apply_ne hn)
    rw [h0, zero_mul]

private lemma rho_deriv (A : Finset V) (a : Fin 3) (σ τ : Cfg V) :
    HasDerivAt (fun t : ℝ => rho A (rotG a t) σ τ) (2 * Complex.I * spinA A a σ τ) 0 := by
  have h1 : ∀ y ∈ (Finset.univ : Finset V), HasDerivAt
      (fun t : ℝ => (if y ∈ A then rotG a t else (1 : Matrix (Fin 2) (Fin 2) ℂ)) (σ y) (τ y))
      (if y ∈ A then Complex.I * sigma a (σ y) (τ y) else 0) 0 := by
    intro y _
    by_cases hy : y ∈ A
    · simp only [ite_eq_left hy]
      exact rotG_deriv a _ _
    · simp only [ite_eq_right hy]
      exact hasDerivAt_const _ _
  have h2 := HasDerivAt.fun_finsetProd h1
  have h3 : (∑ i, (∏ j ∈ Finset.univ.erase i,
      (if j ∈ A then rotG a 0 else (1 : Matrix (Fin 2) (Fin 2) ℂ)) (σ j) (τ j)) •
        (if i ∈ A then Complex.I * sigma a (σ i) (τ i) else 0)) = 2 * Complex.I * spinA A a σ τ := by
    simp only [rotG_zero, ite_self, smul_eq_mul, mul_ite, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, spinA, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [siteOp_entry, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h3] at h2
  exact h2

/-- Averages of a finite family of functions, that the rotations about the axis `a` transform into each other. -/
private lemma av_comm (A : Finset V) (ν : ℕ) (hF : Continuous fun χ : Fin 2 → ℂ => topProj A χ ν)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → (Fin 2 → ℂ) → ℂ) (hf : ∀ i, Continuous (f i))
    (a : Fin 3) (R : ℝ → ι → ι → ℂ) (r : ι → ι → ℂ) (hR : ∀ i j, HasDerivAt (fun t => R t i j) (r i j) 0)
    (hR0 : ∀ i j, R 0 i j = if i = j then 1 else 0)
    (hfR : ∀ t i χ, f i (rotG a t *ᵥ χ) = ∑ j, R t i j * f j χ) (i : ι) :
    spinA A a * av (fun χ => f i χ • topProj A χ ν) - av (fun χ => f i χ • topProj A χ ν) * spinA A a =
      ∑ j, (Complex.I / 2 * r i j) • av (fun χ => f j χ • topProj A χ ν) := by
  set Z : ι → Op V := fun j => av (fun χ => f j χ • topProj A χ ν) with hZ
  have hc : ∀ j, Continuous fun χ => f j χ • topProj A χ ν := fun j => (hf j).smul hF
  have h1 : ∀ t : ℝ, Z i = ∑ j, R t i j • (rho A (rotG a t) * Z j * star (rho A (rotG a t))) := by
    intro t
    ext σ τ
    have hu := rotG_unit a t
    have hL : ∀ j, ∃ L : Op V →ₗ[ℂ] ℂ, ∀ M, L M = R t i j * (rho A (rotG a t) * M * star (rho A (rotG a t))) σ τ := by
      intro j
      refine ⟨{ toFun := fun M => R t i j * (rho A (rotG a t) * M * star (rho A (rotG a t))) σ τ
                map_add' := fun M N => ?_
                map_smul' := fun c M => ?_ }, fun M => rfl⟩
      · rw [mul_add, add_mul, Matrix.add_apply, mul_add]
      · rw [mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, smul_eq_mul]; ring
    choose L hL using hL
    rw [Matrix.sum_apply]
    have h2 : ∀ j, (R t i j • (rho A (rotG a t) * Z j * star (rho A (rotG a t)))) σ τ =
        ∫ z, L j (f j (dirVec z) • topProj A (dirVec z) ν) ∂dirMeasure := by
      intro j
      rw [av_lin _ (hc j) (L j), hL, Matrix.smul_apply, smul_eq_mul]
    have hint : ∀ j ∈ (Finset.univ : Finset ι),
        Integrable (fun z => L j (f j (dirVec z) • topProj A (dirVec z) ν)) dirMeasure := by
      intro j _
      refine dir_integrable (fun χ => L j (f j χ • topProj A χ ν)) ?_
      have he : (fun χ => L j (f j χ • topProj A χ ν)) = fun χ => ∑ σ', ∑ τ',
          L j (Matrix.single σ' τ' 1) * (f j χ • topProj A χ ν) σ' τ' := by
        funext χ
        exact op_lin (L j) _
      rw [he]
      exact continuous_finsetSum _ fun σ' _ => continuous_finsetSum _ fun τ' _ =>
        continuous_const.mul ((hc j).matrix_elem σ' τ')
    simp only [h2]
    rw [← integral_finsetSum _ hint]
    change ∫ z, (f i (dirVec z) • topProj A (dirVec z) ν) σ τ ∂dirMeasure = _
    rw [← dirVec_integral (rotG a t) hu fun χ => (f i χ • topProj A χ ν) σ τ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hL]
    rw [hfR, topProj_rot A ν _ (rotG_perp a t), Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul]
    ring
  have h2 : ∀ t : ℝ, Z i * rho A (rotG a t) = ∑ j, R t i j • (rho A (rotG a t) * Z j) := by
    intro t
    conv_lhs => rw [h1 t]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, mul_assoc, rho_star_mul A _ (rotG_unit a t), mul_one]
  have h3 : Z i * ((2 * Complex.I) • spinA A a) = ∑ j, (r i j • Z j) + ((2 * Complex.I) • spinA A a) * Z i := by
    ext σ τ
    have hl : HasDerivAt (fun t : ℝ => (Z i * rho A (rotG a t)) σ τ)
        ((Z i * ((2 * Complex.I) • spinA A a)) σ τ) 0 := by
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      exact HasDerivAt.fun_sum fun κ _ => (rho_deriv A a κ τ).const_mul _
    have hr : HasDerivAt (fun t : ℝ => (∑ j, R t i j • (rho A (rotG a t) * Z j)) σ τ)
        (∑ j, (r i j * (∑ κ, rho A (rotG a 0) σ κ * Z j κ τ) +
          R 0 i j * ∑ κ, 2 * Complex.I * spinA A a σ κ * Z j κ τ)) 0 := by
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      exact HasDerivAt.fun_sum fun j _ => (hR i j).mul
        (HasDerivAt.fun_sum fun κ _ => (rho_deriv A a σ κ).mul_const _)
    have he : (fun t : ℝ => (Z i * rho A (rotG a t)) σ τ) =
        fun t : ℝ => (∑ j, R t i j • (rho A (rotG a t) * Z j)) σ τ := by
      funext t
      rw [h2 t]
    rw [he] at hl
    rw [hl.unique hr, Finset.sum_add_distrib, Matrix.add_apply, Matrix.sum_apply]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Matrix.mul_apply, rotG_zero, rho_one, one_mul, Matrix.smul_apply, smul_eq_mul]
    · simp only [hR0, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), Matrix.mul_apply]
      simp only [Matrix.smul_apply, smul_eq_mul]
  have h4 : ∑ j, (Complex.I / 2 * r i j) • Z j = (Complex.I / 2) • ∑ j, (r i j • Z j) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
  have h5 : ∑ j, (r i j • Z j) = Z i * ((2 * Complex.I) • spinA A a) - ((2 * Complex.I) • spinA A a) * Z i := by
    rw [h3]; abel
  have h6 : Complex.I / 2 * (2 * Complex.I) = -1 := by linear_combination Complex.I_mul_I
  rw [h4, h5, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, smul_smul, h6]
  module

/-! ### The frame of a direction -/

section
local notation "pc" => Finset.prod_congr rfl
local notation "sc" => Finset.sum_congr rfl
local notation "mu" => Finset.mem_univ
local macro "lin" e:term : tactic => `(tactic| linear_combination $e:term)
local notation "I" => Complex.I
local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ
local notation "U(" χ ")" => conj (χ 0) * χ 0 + conj (χ 1) * χ 1 = 1
local notation "lc(" p ", " X ")" => ∑ a, p a • X a
local notation "hf" => (1 / 2 : ℂ)

private lemma iI : I * I = -1 := Complex.I_mul_I
private lemma cj (z : ℂ) : conj (conj z) = z := Complex.conj_conj z
section
variable (A : Finset V) (χ : Fin 2 → ℂ)
local notation "D" => χ 0
local notation "E" => χ 1
local notation "G" => conj (χ 0)
local notation "H" => conj (χ 1)
private def nv : Fin 3 → ℂ := ![G * E + H * D, I * (H * D - G * E), G * D - H * E]
local notation "Sz" => ∑ a, nv χ a • spinA A a
local notation "W" => weightProj A χ
private def wv : Fin 3 → ℂ := ![D * D - E * E, I * (D * D + E * E), -(2 * D * E)]
private def wc : Fin 3 → ℂ := ![G * G - H * H, -(I * (G * G + H * H)), -(2 * G * H)]
private lemma n0 : nv χ 0 = G * E + H * D := rfl
private lemma n1 : nv χ 1 = I * (H * D - G * E) := rfl
private lemma n2 : nv χ 2 = G * D - H * E := rfl
private lemma w0 : wv χ 0 = D * D - E * E := rfl
private lemma w1 : wv χ 1 = I * (D * D + E * E) := rfl
private lemma w2 : wv χ 2 = -(2 * D * E) := rfl
private lemma c0 : wc χ 0 = G * G - H * H := rfl
private lemma c1 : wc χ 1 = -(I * (G * G + H * H)) := rfl
private lemma c2 : wc χ 2 = -(2 * G * H) := rfl
private lemma unit_eq (hχ : ip χ χ = 1) : G * D + H * E = 1 := by
  rw [← hχ, ip, dotProduct, Fin.sum_univ_two]; rfl
private lemma nvec_cast (a : Fin 3) : (nvec χ a : ℂ) = nv χ a := by
  have key : ∀ z w : ℂ, z = w → conj w = w → ((z.re : ℝ) : ℂ) = w := by
    rintro z w rfl h
    exact Complex.conj_eq_iff_re.1 h
  apply key
  · rw [dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_two]
    change G * _ + H * _ = _
    fin_cases a
    · change G * (0 * D + 1 * E) + H * (1 * D + 0 * E) = G * E + H * D; ring
    · change G * (0 * D + -I * E) + H * (I * D + 0 * E) = I * (H * D - G * E); ring
    · change G * (1 * D + 0 * E) + H * (0 * D + -1 * E) = G * D - H * E; ring
  · fin_cases a
    · change conj (G * E + H * D) = G * E + H * D
      simp only [map_add, map_mul, cj]; ring
    · change conj (I * (H * D - G * E)) = I * (H * D - G * E)
      simp only [map_sub, map_mul, cj, Complex.conj_I]; ring
    · change conj (G * D - H * E) = G * D - H * E
      simp only [map_sub, map_mul, cj]; ring
private lemma wc_eq (a : Fin 3) : star (wv χ a) = wc χ a := by
  fin_cases a
  · change conj (D * D - E * E) = G * G - H * H
    simp only [map_sub, map_mul]
  · change conj (I * (D * D + E * E)) = -(I * (G * G + H * H))
    simp only [map_add, map_mul, Complex.conj_I]; ring
  · change conj (-(2 * D * E)) = -(2 * G * H)
    simp only [map_neg, map_mul, map_ofNat]
private lemma comb_eq (p : Fin 3 → ℂ) : ∑ a, p a • (hf • sigma a) =
    !![p 2 / 2, (p 0 - I * p 1) / 2; (p 0 + I * p 1) / 2, -(p 2 / 2)] := by
  rw [Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j
  · change p 0 * (1 / 2 * 0) + p 1 * (1 / 2 * 0) + p 2 * (1 / 2 * 1) = p 2 / 2; ring
  · change p 0 * (1 / 2 * 1) + p 1 * (1 / 2 * -I) + p 2 * (1 / 2 * 0) = (p 0 - I * p 1) / 2; ring
  · change p 0 * (1 / 2 * 1) + p 1 * (1 / 2 * I) + p 2 * (1 / 2 * 0) = (p 0 + I * p 1) / 2; ring
  · change p 0 * (1 / 2 * 0) + p 1 * (1 / 2 * 0) + p 2 * (1 / 2 * -1) = -(p 2 / 2); ring
private lemma comb_wv : ∑ a, wv χ a • (hf • sigma a) = Matrix.vecMulVec χ (star (perp χ)) := by
  rw [comb_eq]
  have p0 : star (perp χ) 0 = -E := by
    change conj (-H) = _
    rw [map_neg, cj]
  have p1 : star (perp χ) 1 = D := cj _
  ext i j
  rw [Matrix.vecMulVec_apply]
  fin_cases i <;> fin_cases j
  · change -(2 * D * E) / 2 = D * star (perp χ) 0
    rw [p0]; ring
  · change (D * D - E * E - I * (I * (D * D + E * E))) / 2 = D * star (perp χ) 1
    rw [p1]
    lin (-(D * D + E * E) / 2) * iI
  · change (D * D - E * E + I * (I * (D * D + E * E))) / 2 = E * star (perp χ) 0
    rw [p0]
    lin ((D * D + E * E) / 2) * iI
  · change -(-(2 * D * E) / 2) = E * star (perp χ) 1
    rw [p1]; ring
private lemma siteOp_lin (x : V) (p : Fin 3 → ℂ) (m : Fin 3 → M2) : siteOp x (∑ a, p a • m a) = ∑ a, p a • siteOp x (m a) := by
  ext σ τ
  rw [Matrix.sum_apply]
  simp only [siteOp, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  split_ifs
  · rfl
  · simp only [mul_zero, Finset.sum_const_zero]
private lemma spin_lin (p : Fin 3 → ℂ) : ∑ a, p a • spinA A a = ∑ x ∈ A, siteOp x (∑ a, p a • (hf • sigma a)) := by
  simp only [siteOp_lin, spinA, Finset.smul_sum]
  exact Finset.sum_comm
private lemma raise_eq : raise A χ = lc(wv χ, spinA A) := by
  rw [spin_lin, comb_wv, raise]
private lemma lower_eq : star (raise A χ) = lc(wc χ, spinA A) := by
  rw [raise_eq, star_sum]
  refine sc fun a _ => ?_
  rw [star_smul, wc_eq, (spinA_isSelfAdjoint A a).star_eq]
private lemma nv_eq (K : Fin 3 → Op V) :
    ∑ a, (nvec χ a : ℂ) • K a = lc(nv χ, K) := sc fun a _ => by rw [nvec_cast]
end

private lemma spinA_vector (A : Finset V) : IsVectorOp A (spinA A) := by
  intro a
  refine ⟨Commute.refl _, spinA_comm A a, ?_⟩
  have h := spinA_comm A (a + 2)
  have e1 : a + 2 + 1 = a := (by decide : ∀ b : Fin 3, b + 2 + 1 = b) a
  have e2 : a + 2 + 2 = a + 1 := (by decide : ∀ b : Fin 3, b + 2 + 2 = b + 1) a
  rw [e1, e2] at h
  rw [neg_smul, ← h, neg_sub]
section
variable (A : Finset V) (χ : Fin 2 → ℂ)
local notation "D" => χ 0
local notation "E" => χ 1
local notation "G" => conj (χ 0)
local notation "H" => conj (χ 1)
local notation "sa" => Iff.mp sub_eq_iff_eq_add
private lemma vec_comm (K : Fin 3 → Op V) (hK : IsVectorOp A K) (p q : Fin 3 → ℂ) :
    (∑ a, p a • spinA A a) * (∑ a, q a • K a) - (∑ a, q a • K a) * (∑ a, p a • spinA A a) =
      (I * (p 1 * q 2 - p 2 * q 1)) • K 0 + (I * (p 2 * q 0 - p 0 * q 2)) • K 1 +
        (I * (p 0 * q 1 - p 1 * q 0)) • K 2 := by
  have h00 : spinA A 0 * K 0 = K 0 * spinA A 0 := (hK 0).1
  have h11 : spinA A 1 * K 1 = K 1 * spinA A 1 := (hK 1).1
  have h22 : spinA A 2 * K 2 = K 2 * spinA A 2 := (hK 2).1
  have h01 : spinA A 0 * K 1 = I • K 2 + K 1 * spinA A 0 := sa (hK 0).2.1
  have h02 : spinA A 0 * K 2 = -I • K 1 + K 2 * spinA A 0 := sa (hK 0).2.2
  have h12 : spinA A 1 * K 2 = I • K 0 + K 2 * spinA A 1 := sa (hK 1).2.1
  have h10 : spinA A 1 * K 0 = -I • K 2 + K 0 * spinA A 1 := sa (hK 1).2.2
  have h20 : spinA A 2 * K 0 = I • K 1 + K 0 * spinA A 2 := sa (hK 2).2.1
  have h21 : spinA A 2 * K 1 = -I • K 0 + K 1 * spinA A 2 := sa (hK 2).2.2
  simp only [Fin.sum_univ_three, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h00, h11, h22, h01, h02, h12, h10,
    h20, h21]; module
private lemma raise_comm (h : U(χ))
    (K : Fin 3 → Op V) (hK : IsVectorOp A K) :
    raise A χ * lc(wc χ, K) = lc(wc χ, K) * raise A χ + (2 : ℂ) • lc(nv χ, K) := by
  have e0 : I * (wv χ 1 * wc χ 2 - wv χ 2 * wc χ 1) = 2 * nv χ 0 := by
    rw [w1, c2, w2, c1, n0]
    lin ((D * D + E * E) * -(2 * G * H) - (2 * D * E) *
      (G * G + H * H)) * iI + (2 * (G * E + H * D)) * h
  have e1 : I * (wv χ 2 * wc χ 0 - wv χ 0 * wc χ 2) = 2 * nv χ 1 := by
    rw [w2, c0, w0, c2, n1]
    lin (2 * (I * (H * D - G * E))) * h
  have e2 : I * (wv χ 0 * wc χ 1 - wv χ 1 * wc χ 0) = 2 * nv χ 2 := by
    rw [w0, c1, w1, c0, n2]
    lin (-((D * D - E * E) * (G * G + H * H)) - (D * D + E * E) * (G * G - H * H)) * iI +
      (2 * (G * D - H * E)) * h
  have hc := vec_comm A K hK (wv χ) (wc χ)
  rw [e0, e1, e2, ← raise_eq] at hc
  rw [sa hc, Fin.sum_univ_three (fun a => nv χ a • K a)]; module
local notation "N(" i ", " j ")" => nv χ i * nv χ j + 1 / 2 * (wv χ i * wc χ j + wc χ i * wv χ j)
private lemma complete (h : U(χ)) (X K : Fin 3 → Op V) :
    ∑ a, X a * K a = lc(nv χ, X) * lc(nv χ, K) + hf • (lc(wv χ, X) * lc(wc χ, K) + lc(wc χ, X) * lc(wv χ, K)) := by
  have e00 : N(0, 0) = 1 := by
    rw [n0, w0, c0]
    lin (G * D + H * E + 1) * h
  have e11 : N(1, 1) = 1 := by
    rw [n1, w1, c1]
    lin (G * D + H * E + 1) * h +
      ((H * D - G * E) * (H * D - G * E) - (D * D + E * E) * (G * G + H * H)) * iI
  have e22 : N(2, 2) = 1 := by
    rw [n2, w2, c2]
    lin (G * D + H * E + 1) * h
  have e01 : N(0, 1) = 0 := by
    rw [n0, n1, w0, w1, c0, c1]; ring
  have e02 : N(0, 2) = 0 := by
    rw [n0, n2, w0, w2, c0, c2]; ring
  have e12 : N(1, 2) = 0 := by
    rw [n1, n2, w1, w2, c1, c2]; ring
  have hr : lc(nv χ, X) * lc(nv χ, K) + hf • (lc(wv χ, X) * lc(wc χ, K) + lc(wc χ, X) * lc(wv χ, K)) =
      (N(0, 0)) • (X 0 * K 0) +
      (N(1, 1)) • (X 1 * K 1) +
      (N(2, 2)) • (X 2 * K 2) +
      (N(0, 1)) • (X 0 * K 1 + X 1 * K 0) +
      (N(0, 2)) • (X 0 * K 2 + X 2 * K 0) +
      (N(1, 2)) • (X 1 * K 2 + X 2 * K 1) := by
    simp only [Fin.sum_univ_three, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; module
  rw [hr, e00, e11, e22, e01, e02, e12, Fin.sum_univ_three]; module
end

private lemma raise_mul_lower (A : Finset V) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) :
    raise A χ * star (raise A χ) = totSq A - (∑ a, (nvec χ a : ℂ) • spinA A a) * (∑ a, (nvec χ a : ℂ) • spinA A a) +
      ∑ a, (nvec χ a : ℂ) • spinA A a := by
  have h1 := raise_comm A χ (unit_eq χ hχ) _ (spinA_vector A)
  rw [← lower_eq, ← nv_eq] at h1
  rw [h1, lower_mul_raise A χ hχ]
  module

private lemma raise_lin (A : Finset V) (χ : Fin 2 → ℂ) : ∃ w : Fin 3 → ℂ, raise A χ = ∑ a, w a • spinA A a :=
  ⟨wv χ, raise_eq A χ⟩

/-! ### Vector and tensor operators -/

/-- `i ε_{abd}`. -/
private def eps (a b d : Fin 3) : ℂ := if b = a + 1 ∧ d = a + 2 then I else if b = a + 2 ∧ d = a + 1 then -I else 0

private lemma eps_anti (a b d : Fin 3) : eps a b d = -eps a d b := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> simp [eps]

private lemma eps_conj (a b d : Fin 3) : conj (eps a b d) = -eps a b d := by
  rw [eps]
  split_ifs <;> simp

private lemma vec_iff (A : Finset V) (K : Fin 3 → Op V) :
    IsVectorOp A K ↔ ∀ a b, spinA A a * K b - K b * spinA A a = ∑ d, eps a b d • K d := by
  have e0 : ∀ a : Fin 3, ∑ d, eps a a d • K d = 0 := by
    intro a; fin_cases a <;> simp [eps]
  have e1 : ∀ a : Fin 3, ∑ d, eps a (a + 1) d • K d = I • K (a + 2) := by
    intro a; fin_cases a <;> simp [eps]
  have e2 : ∀ a : Fin 3, ∑ d, eps a (a + 2) d • K d = -I • K (a + 1) := by
    intro a; fin_cases a <;> simp [eps]
  constructor
  · intro h a b
    have hb : b = a ∨ b = a + 1 ∨ b = a + 2 := (by decide : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2) a b
    rcases hb with rfl | rfl | rfl
    · rw [e0, (h b).1.eq, sub_self]
    · rw [e1, (h a).2.1]
    · rw [e2, (h a).2.2]
  · intro h a
    refine ⟨?_, ?_, ?_⟩
    · have h0 := h a a
      rw [e0] at h0
      exact sub_eq_zero.1 h0
    · rw [h, e1]
    · rw [h, e2]

/-- `T` transforms as a tensor with two indices under the rotations of the spins in `A`. -/
private def IsTensorOp (A : Finset V) (T : Fin 3 → Fin 3 → Op V) : Prop :=
  ∀ a b c, spinA A a * T b c - T b c * spinA A a = ∑ d, (eps a b d • T d c + eps a c d • T b d)

private lemma anti_sum (e : Fin 3 → Fin 3 → ℂ) (he : ∀ b d, e b d = -e d b) (T : Fin 3 → Fin 3 → Op V) :
    ∑ b, ∑ d, e b d • T d b + ∑ b, ∑ d, e b d • T b d = 0 := by
  have h1 : ∑ b, ∑ d, e b d • T b d = ∑ b, ∑ d, e d b • T d b := Finset.sum_comm
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [he d b]; module

private lemma vec_star (A : Finset V) (K : Fin 3 → Op V) (hK : ∀ a b, spinA A a * K b - K b * spinA A a = ∑ d, eps a b d • K d)
    (a b : Fin 3) : spinA A a * star (K b) - star (K b) * spinA A a = ∑ d, eps a b d • star (K d) := by
  have h := congrArg star (hK a b)
  rw [star_sub, star_mul, star_mul, (spinA_isSelfAdjoint A a).star_eq, star_sum] at h
  rw [← neg_sub, h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [star_smul, show star (eps a b d) = -eps a b d from eps_conj a b d, neg_smul, neg_neg]

private lemma tens_op_star (A : Finset V) (T : Fin 3 → Fin 3 → Op V) (hT : IsTensorOp A T) :
    IsTensorOp A fun b c => star (T b c) := by
  intro a b c
  have h := congrArg star (hT a b c)
  rw [star_sub, star_mul, star_mul, (spinA_isSelfAdjoint A a).star_eq, star_sum] at h
  rw [← neg_sub, h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [star_add, star_smul, star_smul, show star (eps a b d) = -eps a b d from eps_conj a b d,
    show star (eps a c d) = -eps a c d from eps_conj a c d]
  module

/-- The product of two vector operators is a tensor operator. -/
private lemma vec_mul (A : Finset V) (K L : Fin 3 → Op V)
    (hK : ∀ a b, spinA A a * K b - K b * spinA A a = ∑ d, eps a b d • K d)
    (hL : ∀ a b, spinA A a * L b - L b * spinA A a = ∑ d, eps a b d • L d) :
    IsTensorOp A fun b c => K b * L c := by
  intro a b c
  have h1 : spinA A a * (K b * L c) - K b * L c * spinA A a =
      (spinA A a * K b - K b * spinA A a) * L c + K b * (spinA A a * L c - L c * spinA A a) := by noncomm_ring
  rw [h1, hK, hL, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [smul_mul_assoc, mul_smul_comm]

/-- The scalar product of two vector operators commutes with the total spin. -/
private lemma vec_scalar (A : Finset V) (K L : Fin 3 → Op V)
    (hK : ∀ a b, spinA A a * K b - K b * spinA A a = ∑ d, eps a b d • K d)
    (hL : ∀ a b, spinA A a * L b - L b * spinA A a = ∑ d, eps a b d • L d) (a : Fin 3) :
    Commute (spinA A a) (∑ b, K b * L b) := by
  refine sub_eq_zero.1 ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have h := vec_mul A K L hK hL a
  rw [Finset.sum_congr rfl fun b _ => h b b, ← anti_sum (eps a) (eps_anti a) fun b c => K b * L c,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_add_distrib]

/-- `∑_b S_b T_{ab}` is a vector operator. -/
private lemma tens_contract (A : Finset V) (T : Fin 3 → Fin 3 → Op V) (hT : IsTensorOp A T) (a b : Fin 3) :
    spinA A a * (∑ c, spinA A c * T b c) - (∑ c, spinA A c * T b c) * spinA A a =
      ∑ d, eps a b d • ∑ c, spinA A c * T d c := by
  have hS := (vec_iff A _).1 (spinA_vector A)
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have h1 : ∀ c, spinA A a * (spinA A c * T b c) - spinA A c * T b c * spinA A a =
      (∑ d, eps a b d • (spinA A c * T d c)) + ((∑ d, eps a c d • (spinA A d * T b c)) +
        ∑ d, eps a c d • (spinA A c * T b d)) := by
    intro c
    have h2 : spinA A a * (spinA A c * T b c) - spinA A c * T b c * spinA A a =
        (spinA A a * spinA A c - spinA A c * spinA A a) * T b c +
          spinA A c * (spinA A a * T b c - T b c * spinA A a) := by noncomm_ring
    rw [h2, hS, hT, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_mul_assoc, mul_add, mul_smul_comm, mul_smul_comm]
    abel
  rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_add_distrib, Finset.sum_add_distrib,
    anti_sum (eps a) (eps_anti a) fun c d => spinA A c * T b d, add_zero, Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => (Finset.smul_sum).symm

/-- The contraction of a tensor with two vectors. -/
private def con (T : Fin 3 → Fin 3 → Op V) (q r : Fin 3 → ℂ) : Op V := ∑ b, ∑ c, (q b * r c) • T b c

/-- `i p × q`. -/
private def crs (p q : Fin 3 → ℂ) (d : Fin 3) : ℂ := ∑ a, ∑ b, p a * q b * eps a b d

private lemma crs_eq (p q : Fin 3 → ℂ) :
    crs p q = ![I * (p 1 * q 2 - p 2 * q 1), I * (p 2 * q 0 - p 0 * q 2), I * (p 0 * q 1 - p 1 * q 0)] := by
  ext d
  fin_cases d <;> simp [crs, eps, Fin.sum_univ_three] <;> ring

private lemma sum_four {M : Type*} [AddCommMonoid M] (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := by
  have h1 : ∀ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ b, f a b c d := by
    intro a
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_comm

private lemma con_comm (A : Finset V) (T : Fin 3 → Fin 3 → Op V) (hT : IsTensorOp A T) (p q r : Fin 3 → ℂ) :
    (∑ a, p a • spinA A a) * con T q r - con T q r * (∑ a, p a • spinA A a) =
      con T (crs p q) r + con T q (crs p r) := by
  have h1 : (∑ a, p a • spinA A a) * con T q r - con T q r * (∑ a, p a • spinA A a) =
      ∑ a, ∑ b, ∑ c, (p a * (q b * r c)) • (spinA A a * T b c - T b c * spinA A a) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [con, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (q b * r c), smul_sub]
  have h2 : con T (crs p q) r = ∑ a, ∑ b, ∑ c, ∑ d, (p a * (q b * r c)) • (eps a b d • T d c) := by
    rw [sum_four, con]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
    rw [crs, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul]
    congr 1; ring
  have h3 : con T q (crs p r) = ∑ a, ∑ b, ∑ c, ∑ d, (p a * (q b * r c)) • (eps a c d • T b d) := by
    rw [con, Finset.sum_comm (s := Finset.univ (α := Fin 3)) (t := Finset.univ (α := Fin 3))
      (f := fun a b => ∑ c, ∑ d, (p a * (q b * r c)) • (eps a c d • T b d))]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h4 : ∑ a, ∑ c, ∑ d, (p a * (q b * r c)) • (eps a c d • T b d) =
        ∑ d, ∑ a, ∑ c, (p a * (q b * r c)) • (eps a c d • T b d) := by
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
      exact Finset.sum_comm
    rw [h4]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [crs, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_smul]
    congr 1; ring
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hT, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => smul_add _ _ _

section
variable (χ : Fin 2 → ℂ)
local notation "D" => χ 0
local notation "E" => χ 1
local notation "G" => conj (χ 0)
local notation "H" => conj (χ 1)

private lemma crs_wn (h : U(χ)) : crs (wv χ) (nv χ) = -wv χ := by
  rw [crs_eq]
  ext d
  fin_cases d
  · change I * (wv χ 1 * nv χ 2 - wv χ 2 * nv χ 1) = -wv χ 0
    rw [n1, w2, n2, w1, w0]
    lin (-((H * D - G * E) * -(2 * D * E)) + (G * D - H * E) * (D * D + E * E)) * iI - (D * D - E * E) * h
  · change I * (wv χ 2 * nv χ 0 - wv χ 0 * nv χ 2) = -wv χ 1
    rw [n2, w0, n0, w2, w1]
    lin -(I * (D * D + E * E)) * h
  · change I * (wv χ 0 * nv χ 1 - wv χ 1 * nv χ 0) = -wv χ 2
    rw [n0, w1, n1, w0, w2]
    lin -((G * E + H * D) * (D * D + E * E) - (H * D - G * E) * (D * D - E * E)) * iI + (2 * D * E) * h

private lemma crs_ww (h : U(χ)) : crs (wv χ) (wc χ) = fun a => 2 * nv χ a := by
  rw [crs_eq]
  ext d
  fin_cases d
  · change I * (wv χ 1 * wc χ 2 - wv χ 2 * wc χ 1) = 2 * nv χ 0
    rw [w1, c2, w2, c1, n0]
    lin ((D * D + E * E) * -(2 * G * H) - (2 * D * E) *
      (G * G + H * H)) * iI + (2 * (G * E + H * D)) * h
  · change I * (wv χ 2 * wc χ 0 - wv χ 0 * wc χ 2) = 2 * nv χ 1
    rw [w2, c0, w0, c2, n1]
    lin (2 * (I * (H * D - G * E))) * h
  · change I * (wv χ 0 * wc χ 1 - wv χ 1 * wc χ 0) = 2 * nv χ 2
    rw [w0, c1, w1, c0, n2]
    lin (-((D * D - E * E) * (G * G + H * H)) - (D * D + E * E) * (G * G - H * H)) * iI +
      (2 * (G * D - H * E)) * h

/-- The trace of a symmetric tensor in the frame of `χ`. -/
private lemma con_trace (h : U(χ)) (T : Fin 3 → Fin 3 → Op V) (hs : ∀ a b, T a b = T b a) :
    ∑ a, T a a = con T (nv χ) (nv χ) + con T (wv χ) (wc χ) := by
  have e00 : nv χ 0 * nv χ 0 + wv χ 0 * wc χ 0 = 1 := by
    rw [n0, w0, c0]
    lin (G * D + H * E + 1) * h
  have e11 : nv χ 1 * nv χ 1 + wv χ 1 * wc χ 1 = 1 := by
    rw [n1, w1, c1]
    lin (G * D + H * E + 1) * h +
      ((H * D - G * E) * (H * D - G * E) - (D * D + E * E) * (G * G + H * H)) * iI
  have e22 : nv χ 2 * nv χ 2 + wv χ 2 * wc χ 2 = 1 := by
    rw [n2, w2, c2]
    lin (G * D + H * E + 1) * h
  have e01 : 2 * (nv χ 0 * nv χ 1) + (wv χ 0 * wc χ 1 + wv χ 1 * wc χ 0) = 0 := by
    rw [n0, n1, w0, w1, c0, c1]; ring
  have e02 : 2 * (nv χ 0 * nv χ 2) + (wv χ 0 * wc χ 2 + wv χ 2 * wc χ 0) = 0 := by
    rw [n0, n2, w0, w2, c0, c2]; ring
  have e12 : 2 * (nv χ 1 * nv χ 2) + (wv χ 1 * wc χ 2 + wv χ 2 * wc χ 1) = 0 := by
    rw [n1, n2, w1, w2, c1, c2]; ring
  have hr : con T (nv χ) (nv χ) + con T (wv χ) (wc χ) =
      (nv χ 0 * nv χ 0 + wv χ 0 * wc χ 0) • T 0 0 + (nv χ 1 * nv χ 1 + wv χ 1 * wc χ 1) • T 1 1 +
      (nv χ 2 * nv χ 2 + wv χ 2 * wc χ 2) • T 2 2 +
      (2 * (nv χ 0 * nv χ 1) + (wv χ 0 * wc χ 1 + wv χ 1 * wc χ 0)) • T 0 1 +
      (2 * (nv χ 0 * nv χ 2) + (wv χ 0 * wc χ 2 + wv χ 2 * wc χ 0)) • T 0 2 +
      (2 * (nv χ 1 * nv χ 2) + (wv χ 1 * wc χ 2 + wv χ 2 * wc χ 1)) • T 1 2 := by
    simp only [con, Fin.sum_univ_three, hs 1 0, hs 2 0, hs 2 1]; module
  rw [hr, e00, e11, e22, e01, e02, e12, Fin.sum_univ_three]; module

end

/-- The projection theorem for symmetric tensors without trace. -/
private lemma topProj_tensor (A : Finset V) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) (ν : ℕ) (hν : 2 * ν ≤ A.card)
    (T : Fin 3 → Fin 3 → Op V) (hT : IsTensorOp A T) (hs : ∀ a b, T a b = T b a) (h0 : ∑ a, T a a = 0) :
    topProj A χ ν * (∑ a, spinA A a * ∑ b, spinA A b * T a b) * topProj A χ ν =
      ((((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1) * (((A.card - 2 * ν : ℕ) : ℂ) / 2 + 3 / 2)) •
        (topProj A χ ν * (∑ a, ∑ b, ((nvec χ a : ℂ) * (nvec χ b : ℂ)) • T a b) * topProj A χ ν) := by
  have h := unit_eq χ hχ
  obtain ⟨hF, _, hR, hS⟩ := topProj_facts A χ hχ ν hν
  have hF' := hF.star_eq
  have hL : topProj A χ ν * star (raise A χ) = 0 := by
    have h1 := congrArg star hR
    rwa [star_mul, hF', star_zero] at h1
  have hS' : topProj A χ ν * (∑ a, (nvec χ a : ℂ) • spinA A a) =
      (((A.card - 2 * ν : ℕ) : ℂ) / 2) • topProj A χ ν := by
    have h1 := congrArg star hS
    have h2 : star (∑ a, (nvec χ a : ℂ) • spinA A a) = ∑ a, (nvec χ a : ℂ) • spinA A a := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [star_smul, (spinA_isSelfAdjoint A a).star_eq]
      congr 1
      exact Complex.conj_ofReal _
    rw [star_mul, h2, hF', star_smul, hF'] at h1
    rw [h1]
    congr 1
    rw [star_div₀, star_natCast, star_ofNat]
  rw [topProj_vector A χ hχ ν hν _ ((vec_iff A _).2 (tens_contract A T hT)), mul_smul]
  congr 1
  have h1 : ∑ a, (nvec χ a : ℂ) • ∑ b, spinA A b * T a b = ∑ b, spinA A b * ∑ a, (nvec χ a : ℂ) • T a b := by
    simp only [Finset.smul_sum, Finset.mul_sum, mul_smul_comm]
    exact Finset.sum_comm
  have hcon : ∀ r : Fin 3 → ℂ, ∑ b, r b • ∑ a, (nvec χ a : ℂ) • T a b = con T (nv χ) r := by
    intro r
    simp only [con, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul, nvec_cast, mul_comm]
  have h2 := complete χ h (spinA A) fun b => ∑ a, (nvec χ a : ℂ) • T a b
  rw [hcon, hcon, hcon, ← raise_eq, ← lower_eq, ← nv_eq] at h2
  have h3 := con_comm A T hT (wv χ) (nv χ) (wc χ)
  rw [crs_wn χ h, crs_ww χ h, ← raise_eq] at h3
  have h4 : con T (-wv χ) (wc χ) = con T (nv χ) (nv χ) := by
    have h5 := con_trace χ h T hs
    rw [h0] at h5
    have h6 : con T (-wv χ) (wc χ) = -con T (wv χ) (wc χ) := by
      simp only [con, Pi.neg_apply, neg_mul, neg_smul, Finset.sum_neg_distrib]
    rw [h6]
    exact (eq_neg_of_add_eq_zero_left h5.symm).symm
  have h7 : con T (nv χ) (fun a => 2 * nv χ a) = (2 : ℂ) • con T (nv χ) (nv χ) := by
    simp only [con, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1; ring
  rw [h4, h7] at h3
  have h8 : ∑ a, ∑ b, ((nvec χ a : ℂ) * (nvec χ b : ℂ)) • T a b = con T (nv χ) (nv χ) := by
    simp only [con, nvec_cast]
  rw [h1, h2, h8, sub_eq_iff_eq_add.1 h3]
  generalize topProj A χ ν = F at *
  generalize raise A χ = R at *
  generalize (∑ a, (nvec χ a : ℂ) • spinA A a) = S at *
  generalize con T (nv χ) (nv χ) = N at *
  generalize con T (nv χ) (wc χ) = Km at *
  generalize con T (nv χ) (wv χ) = Kp at *
  have g1 : F * (S * N) = (((A.card - 2 * ν : ℕ) : ℂ) / 2) • (F * N) := by
    rw [← mul_assoc, hS', smul_mul_assoc]
  have g2 : F * (star R * Kp) = 0 := by rw [← mul_assoc, hL, zero_mul]
  have g3 : F * (Km * R) * F = 0 := by rw [mul_assoc, mul_assoc, hR, mul_zero, mul_zero]
  simp only [mul_add, mul_smul_comm, add_mul, smul_mul_assoc, g1, g2, g3, zero_mul]; module

end

/-! ### Traces -/

private lemma sum_middle (n ν : ℕ) (hν : 2 * ν ≤ n) (t : ℕ → ℂ) (t0 : ∀ i, i < ν → t i = 0) (t1 : ∀ i, n - ν < i → t i = 0)
    (t2 : ∀ i, ν ≤ i → i ≤ n - ν → t i = t ν) :
    ∑ i ∈ Finset.range (n + 1), t i = (((n - 2 * ν : ℕ) : ℂ) + 1) * t ν := by
  have hsub : Finset.Icc ν (n - ν) ⊆ Finset.range (n + 1) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_congr rfl (g := fun _ => t ν), Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    · have h1 : n - ν + 1 - ν = n - 2 * ν + 1 := by omega
      rw [h1]
      push_cast
      ring
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact t2 i hi.1 hi.2
  · intro i hi hn
    rw [Finset.mem_Icc, not_and_or] at hn
    rcases hn with hn | hn
    · exact t0 i (by omega)
    · exact t1 i (by omega)

/-- What commutes with the total spin has the same trace in all directions. -/
private lemma trace_top (A : Finset V) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) (ν : ℕ) (hν : 2 * ν ≤ A.card) (M : Op V)
    (hM : ∀ a, Commute (spinA A a) M) :
    (spinProj A (A.card - 2 * ν) * M).trace =
      (((A.card - 2 * ν : ℕ) : ℂ) + 1) * (topProj A χ ν * M).trace := by
  set P := spinProj A (A.card - 2 * ν) with hP
  set R := raise A χ with hR
  set S := ∑ a, (nvec χ a : ℂ) • spinA A a with hS
  set W := weightProj A χ with hW
  obtain ⟨w, hw⟩ := raise_lin A χ
  have hPS : ∀ a, Commute P (spinA A a) := fun a => spinProj_commute A _ _ (totSq_commute A a)
  have hRM : Commute R M := by
    rw [hR, hw]
    exact Commute.sum_left _ _ _ fun a _ => (hM a).smul_left _
  have hRP : Commute P R := by
    rw [hR, hw]
    exact Commute.sum_right _ _ _ fun a _ => (hPS a).smul_right _
  have hPstar : star P = P := ((spinProj_facts A).1 _).1.star_eq
  have hRP' : Commute P (star R) := by
    have h := hRP.star_star
    rwa [hPstar] at h
  have hSP : Commute P S := Commute.sum_right _ _ _ fun a _ => (hPS a).smul_right _
  have hWs : ∀ i, star (W i) = W i := fun i => (weightProj_facts A χ hχ i).1.star_eq
  have hSW : ∀ i : ℕ, S * W i = ((A.card : ℂ) / 2 - i) • W i := fun i => (weightProj_facts A χ hχ i).2.2.1
  have hRW : ∀ i, R * W (i + 1) = W i * R := fun i => (raise_mul_weightProj A χ hχ i).1
  have hTP : totSq A * P = ((((A.card : ℂ) / 2 - ν) * ((A.card : ℂ) / 2 - ν + 1))) • P := by
    rw [hP, ((spinProj_facts A).1 (A.card - 2 * ν)).2.2]
    congr 1
    push_cast [Nat.cast_sub hν]
    ring
  have hPT : Commute (totSq A) P := by
    have h : Commute P (totSq A) := spinProj_commute A _ _ (Commute.refl _)
    exact h.symm
  -- the two products on the weight spaces
  have hlow : ∀ i : ℕ, star R * R * (P * W (i + 1)) =
      (((i : ℂ) + 1 - ν) * ((A.card : ℂ) - ν - i)) • (P * W (i + 1)) := by
    intro i
    have h1 : S * (P * W (i + 1)) = ((A.card : ℂ) / 2 - (i + 1 : ℕ)) • (P * W (i + 1)) := by
      rw [← mul_assoc, ← hSP.eq, mul_assoc, hSW, mul_smul_comm]
    rw [hR, lower_mul_raise A χ hχ, sub_mul, sub_mul, ← mul_assoc (totSq A), hTP, mul_assoc S S, h1, mul_smul_comm, h1,
      smul_mul_assoc, smul_smul, ← sub_smul, ← sub_smul]
    congr 1
    push_cast
    ring
  have hup : ∀ i : ℕ, R * star R * (P * W i) =
      (((i : ℂ) + 1 - ν) * ((A.card : ℂ) - ν - i)) • (P * W i) := by
    intro i
    have h1 : S * (P * W i) = ((A.card : ℂ) / 2 - (i : ℕ)) • (P * W i) := by
      rw [← mul_assoc, ← hSP.eq, mul_assoc, hSW, mul_smul_comm]
    rw [hR, raise_mul_lower A χ hχ, add_mul, sub_mul, ← mul_assoc (totSq A), hTP, mul_assoc S S, h1, mul_smul_comm, h1,
      smul_mul_assoc, smul_smul, ← sub_smul, ← add_smul]
    congr 1
    ring
  set t : ℕ → ℂ := fun i => (P * W i * M).trace with ht
  -- one step
  have hstep : ∀ i : ℕ, (((i : ℂ) + 1 - ν) * ((A.card : ℂ) - ν - i)) * t (i + 1) =
      (((i : ℂ) + 1 - ν) * ((A.card : ℂ) - ν - i)) * t i := by
    intro i
    have h1 : (((i : ℂ) + 1 - ν) * ((A.card : ℂ) - ν - i)) * t (i + 1) =
        (star R * R * (P * W (i + 1)) * M).trace := by
      rw [hlow, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    have h2 : (((i : ℂ) + 1 - ν) * ((A.card : ℂ) - ν - i)) * t i =
        (R * star R * (P * W i) * M).trace := by
      rw [hup, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    rw [h1, h2]
    have h3 : star R * R * (P * W (i + 1)) * M = star R * (P * W i * M * R) := by
      calc star R * R * (P * W (i + 1)) * M = star R * ((R * P) * W (i + 1)) * M := by noncomm_ring
        _ = star R * (P * (R * W (i + 1))) * M := by rw [← hRP.eq]; noncomm_ring
        _ = star R * (P * W i * (R * M)) := by rw [hRW]; noncomm_ring
        _ = star R * (P * W i * M * R) := by rw [hRM.eq]; noncomm_ring
    have h4 : (R * star R * (P * W i) * M).trace = (P * W i * M * R * star R).trace := by
      rw [show R * star R * (P * W i) * M = (R * star R) * (P * W i * M) by noncomm_ring, Matrix.trace_mul_comm]
      congr 1
      noncomm_ring
    rw [h3, h4, Matrix.trace_mul_comm]
  -- the ends
  have hzero : ν ≠ 0 → t 0 = 0 := by
    intro hν0
    have h1 : star R * R * (P * W 0) = 0 := by
      have h0 : R * W 0 = 0 := (raise_mul_weightProj A χ hχ 0).2
      calc star R * R * (P * W 0) = star R * ((R * P) * W 0) := by noncomm_ring
        _ = star R * (P * (R * W 0)) := by rw [← hRP.eq]; noncomm_ring
        _ = 0 := by rw [h0, mul_zero, mul_zero]
    have h2 : star R * R * (P * W 0) = (-(ν : ℂ) * ((A.card : ℂ) - ν + 1)) • (P * W 0) := by
      have h3 : S * (P * W 0) = ((A.card : ℂ) / 2 - (0 : ℕ)) • (P * W 0) := by
        rw [← mul_assoc, ← hSP.eq, mul_assoc, hSW, mul_smul_comm]
      rw [hR, lower_mul_raise A χ hχ, sub_mul, sub_mul, ← mul_assoc (totSq A), hTP, mul_assoc S S, h3, mul_smul_comm, h3,
        smul_mul_assoc, smul_smul, ← sub_smul, ← sub_smul]
      congr 1
      push_cast
      ring
    rw [h1] at h2
    have hne : (-(ν : ℂ) * ((A.card : ℂ) - ν + 1)) ≠ 0 := by
      have h5 : ((A.card : ℂ) - ν + 1) = ((A.card - ν + 1 : ℕ) : ℂ) := by
        push_cast [Nat.cast_sub (show ν ≤ A.card by omega)]
        ring
      rw [h5]
      exact mul_ne_zero (neg_ne_zero.2 (Nat.cast_ne_zero.2 hν0)) (Nat.cast_ne_zero.2 (by omega))
    have h4 : P * W 0 = 0 := (smul_eq_zero.1 h2.symm).resolve_left hne
    simp only [ht, h4, zero_mul, Matrix.trace_zero]
  have hbig : ∀ i, A.card < i → t i = 0 := by
    intro i hi
    have h1 : W i = 0 := by
      ext σ τ
      simp only [hW, weightProj, Matrix.of_apply, Finset.powersetCard_eq_empty.2 hi, Finset.sum_empty, ite_self,
        Matrix.zero_apply]
    simp only [ht, h1, mul_zero, zero_mul, Matrix.trace_zero]
  have hcne : ∀ i : ℕ, i + 1 ≠ ν → i ≠ A.card - ν → (((i : ℂ) + 1 - ν) * ((A.card : ℂ) - ν - i)) ≠ 0 := by
    intro i h1 h2
    refine mul_ne_zero (sub_ne_zero.2 ?_) (sub_ne_zero.2 ?_)
    · exact_mod_cast h1
    · rw [← Nat.cast_sub (show ν ≤ A.card by omega)]
      intro h
      exact h2 (Nat.cast_injective h).symm
  have hsame : ∀ i : ℕ, i + 1 ≠ ν → i ≠ A.card - ν → t (i + 1) = t i := fun i h1 h2 =>
    mul_left_cancel₀ (hcne i h1 h2) (hstep i)
  have hbelow : ∀ i, i < ν → t i = 0 := by
    intro i
    induction i with
    | zero => exact fun h => hzero (by omega)
    | succ i ih => exact fun h => (hsame i (by omega) (by omega)).trans (ih (by omega))
  have habove : ∀ d i, A.card + 1 = i + d → A.card - ν < i → t i = 0 := by
    intro d
    induction d with
    | zero => exact fun i h _ => hbig i (by omega)
    | succ d ih => exact fun i h h' => (hsame i (by omega) (by omega)).symm.trans (ih (i + 1) (by omega) (by omega))
  have habove' : ∀ i, A.card - ν < i → t i = 0 := by
    intro i hi
    by_cases h : i ≤ A.card
    · exact habove (A.card + 1 - i) i (by omega) hi
    · exact hbig i (by omega)
  have hmid : ∀ i, ν ≤ i → i ≤ A.card - ν → t i = t ν := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ i hi ih => exact fun h => (hsame i (by omega) (by omega)).trans (ih (by omega))
  have hsum : (P * M).trace = ∑ i ∈ Finset.range (A.card + 1), t i := by
    have h1 : P * M = ∑ i ∈ Finset.range (A.card + 1), P * W i * M := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, (weightProj_orthogonal A χ hχ).2, mul_one]
    rw [h1, Matrix.trace_sum]
  rw [hsum, sum_middle A.card ν hν t hbelow habove' hmid]
  rfl

/-- The matrix elements of `topProj` depend continuously on the direction. -/
theorem continuous_topProj (A : Finset V) (ν : ℕ) (σ τ : Cfg V) : Continuous fun χ : Fin 2 → ℂ => topProj A χ ν σ τ := by
  classical
  have hperp (i : Fin 2) :
      Continuous (fun χ : Fin 2 → ℂ => perp χ i) := by
    fin_cases i <;> simp [perp] <;> fun_prop
  have hprod (B : Finset V) (ρ : Cfg V) :
      Continuous (fun χ : Fin 2 → ℂ => prodVec A χ B ρ) := by
    unfold prodVec
    apply continuous_finsetProd
    intro y hy
    by_cases hyB : y ∈ B
    · simpa only [flipVec, ite_eq_left hyB] using hperp (ρ y)
    · simpa only [flipVec, ite_eq_right hyB] using
        (continuous_apply (ρ y) :
          Continuous (fun χ : Fin 2 → ℂ => χ (ρ y)))
  simp only [topProj, Matrix.mul_apply]
  apply continuous_finsetSum
  intro ρ hρ
  apply continuous_const.mul
  by_cases hout : ∀ y, y ∉ A → ρ y = τ y
  · simp only [weightProj, Matrix.of_apply, ite_eq_left hout]
    apply continuous_finsetSum
    intro B hB
    exact (hprod B ρ).mul (hprod B τ).star
  · simp only [weightProj, Matrix.of_apply, ite_eq_right hout]
    exact continuous_const

private lemma continuous_nvec (a : Fin 3) : Continuous fun χ : Fin 2 → ℂ => (nvec χ a : ℂ) := by
  have h0 : Continuous fun χ : Fin 2 → ℂ => conj (χ 0) := Complex.continuous_conj.comp (continuous_apply 0)
  have h1 : Continuous fun χ : Fin 2 → ℂ => conj (χ 1) := Complex.continuous_conj.comp (continuous_apply 1)
  have g0 : Continuous fun χ : Fin 2 → ℂ => χ 0 := continuous_apply 0
  have g1 : Continuous fun χ : Fin 2 → ℂ => χ 1 := continuous_apply 1
  simp only [nvec_cast]
  fin_cases a
  · exact (h0.mul g1).add (h1.mul g0)
  · exact continuous_const.mul ((h1.mul g0).sub (h0.mul g1))
  · exact (h0.mul g0).sub (h1.mul g1)

/-- The rotation about the axis `a` by the angle `2t`. -/
private def rotR (a : Fin 3) (t : ℝ) (b d : Fin 3) : ℂ :=
  if b = a then (if d = a then 1 else 0)
  else if b = a + 1 then
    (if d = a + 1 then ((Real.cos t : ℝ) : ℂ) * ((Real.cos t : ℝ) : ℂ) - ((Real.sin t : ℝ) : ℂ) * ((Real.sin t : ℝ) : ℂ)
      else if d = a + 2 then 2 * (((Real.sin t : ℝ) : ℂ) * ((Real.cos t : ℝ) : ℂ)) else 0)
  else
    (if d = a + 1 then -(2 * (((Real.sin t : ℝ) : ℂ) * ((Real.cos t : ℝ) : ℂ)))
      else if d = a + 2 then
        ((Real.cos t : ℝ) : ℂ) * ((Real.cos t : ℝ) : ℂ) - ((Real.sin t : ℝ) : ℂ) * ((Real.sin t : ℝ) : ℂ) else 0)

/-- The derivative of `rotR` at zero. -/
private def rotr (a b d : Fin 3) : ℂ := if b = a + 1 ∧ d = a + 2 then 2 else if b = a + 2 ∧ d = a + 1 then -2 else 0

private lemma rotr_eps (a b d : Fin 3) : Complex.I / 2 * rotr a b d = eps a b d := by
  rw [rotr, eps]
  split_ifs <;> ring

private lemma fin3_cases (a b : Fin 3) : b = a ∨ b = a + 1 ∨ b = a + 2 :=
  (by decide : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2) a b

private lemma fin3_ne (a : Fin 3) : a + 1 ≠ a ∧ a + 2 ≠ a ∧ a ≠ a + 1 ∧ a ≠ a + 2 ∧ a + 1 ≠ a + 2 ∧ a + 2 ≠ a + 1 :=
  (by decide : ∀ a : Fin 3, a + 1 ≠ a ∧ a + 2 ≠ a ∧ a ≠ a + 1 ∧ a ≠ a + 2 ∧ a + 1 ≠ a + 2 ∧ a + 2 ≠ a + 1) a

private lemma rotR_deriv (a b d : Fin 3) : HasDerivAt (fun t => rotR a t b d) (rotr a b d) 0 := by
  have hc : HasDerivAt (fun t : ℝ => ((Real.cos t : ℝ) : ℂ) * ((Real.cos t : ℝ) : ℂ) -
      ((Real.sin t : ℝ) : ℂ) * ((Real.sin t : ℝ) : ℂ)) 0 0 := by
    exact ((cos_deriv.mul cos_deriv).sub (sin_deriv.mul sin_deriv)).congr_deriv (by simp)
  have hs : HasDerivAt (fun t : ℝ => 2 * (((Real.sin t : ℝ) : ℂ) * ((Real.cos t : ℝ) : ℂ))) 2 0 := by
    exact ((sin_deriv.mul cos_deriv).const_mul (2 : ℂ)).congr_deriv (by simp)
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := fin3_ne a
  rcases fin3_cases a b with hb | hb | hb <;> rcases fin3_cases a d with hd | hd | hd <;> rw [hb, hd]
  all_goals simp only [rotR, rotr, n1, n2, n3, n4, n5, n6, and_self, and_true, and_false, ite_true,
    ite_false]
  all_goals first
    | exact hasDerivAt_const _ _
    | exact hc
    | exact hs
    | exact hs.neg

private lemma rotR_zero (a b d : Fin 3) : rotR a 0 b d = if b = d then 1 else 0 := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := fin3_ne a
  rcases fin3_cases a b with hb | hb | hb <;> rcases fin3_cases a d with hd | hd | hd <;> rw [hb, hd] <;>
    simp [rotR, n1, n2, n3, n4, n5, n6]

private lemma nvec_rot (a : Fin 3) (t : ℝ) (χ : Fin 2 → ℂ) (b : Fin 3) :
    (nvec (rotG a t *ᵥ χ) b : ℂ) = ∑ d, rotR a t b d * (nvec χ d : ℂ) := by
  have h := cs_one t
  have hcc : conj ((Real.cos t : ℝ) : ℂ) = ((Real.cos t : ℝ) : ℂ) := Complex.conj_ofReal _
  have hss : conj ((Real.sin t : ℝ) : ℂ) = ((Real.sin t : ℝ) : ℂ) := Complex.conj_ofReal _
  have hI := Complex.I_mul_I
  have hJ : conj Complex.I = -Complex.I := Complex.conj_I
  simp only [nvec_cast, Fin.sum_univ_three]
  set c : ℂ := ((Real.cos t : ℝ) : ℂ) with hc
  set s : ℂ := ((Real.sin t : ℝ) : ℂ) with hs
  have hv0 : rotG 0 t *ᵥ χ = ![c * χ 0 + Complex.I * s * χ 1, Complex.I * s * χ 0 + c * χ 1] := by
    rw [mulVec_two, rotG_0]; rfl
  have hv1 : rotG 1 t *ᵥ χ = ![c * χ 0 + s * χ 1, -s * χ 0 + c * χ 1] := by
    rw [mulVec_two, rotG_1]; rfl
  have hv2 : rotG 2 t *ᵥ χ = ![(c + Complex.I * s) * χ 0 + 0 * χ 1, 0 * χ 0 + (c - Complex.I * s) * χ 1] := by
    rw [mulVec_two, rotG_2]; rfl
  have r00 : ∀ a, rotR a t a a = 1 := fun a => by simp [rotR]
  have key : ∀ (φ : Fin 2 → ℂ) (x y : ℂ), φ = ![x, y] → nv φ 0 = conj x * y + conj y * x ∧
      nv φ 1 = Complex.I * (conj y * x - conj x * y) ∧ nv φ 2 = conj x * x - conj y * y := by
    rintro φ x y rfl
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨p0, p1, p2⟩ := key _ _ _ hv0
  obtain ⟨q0, q1, q2⟩ := key _ _ _ hv1
  obtain ⟨u0, u1, u2⟩ := key _ _ _ hv2
  simp only [map_add, map_sub, map_neg, map_mul, map_zero, hcc, hss, hJ] at p0 p1 p2 q0 q1 q2 u0 u1 u2
  fin_cases a <;> fin_cases b
  · change nv (rotG 0 t *ᵥ χ) 0 = 1 * nv χ 0 + 0 * nv χ 1 + 0 * nv χ 2
    rw [p0, n0]
    linear_combination (-s ^ 2 * (χ 0 * conj (χ 1) + χ 1 * conj (χ 0))) * hI +
      (conj (χ 0) * χ 1 + conj (χ 1) * χ 0) * h
  · change nv (rotG 0 t *ᵥ χ) 1 = 0 * nv χ 0 + (c * c - s * s) * nv χ 1 + 2 * (s * c) * nv χ 2
    rw [p1, n1, n2]
    linear_combination (s * (-2 * χ 0 * conj (χ 0) * c + χ 0 * conj (χ 1) * Complex.I * s -
      χ 1 * conj (χ 0) * Complex.I * s + 2 * χ 1 * conj (χ 1) * c)) * hI
  · change nv (rotG 0 t *ᵥ χ) 2 = 0 * nv χ 0 + -(2 * (s * c)) * nv χ 1 + (c * c - s * s) * nv χ 2
    rw [p2, n1, n2]
    linear_combination (s ^ 2 * (χ 0 * conj (χ 0) - χ 1 * conj (χ 1))) * hI
  · change nv (rotG 1 t *ᵥ χ) 0 = (c * c - s * s) * nv χ 0 + 0 * nv χ 1 + -(2 * (s * c)) * nv χ 2
    rw [q0, n0, n2]; ring
  · change nv (rotG 1 t *ᵥ χ) 1 = 0 * nv χ 0 + 1 * nv χ 1 + 0 * nv χ 2
    rw [q1, n1]
    linear_combination (Complex.I * (conj (χ 1) * χ 0 - conj (χ 0) * χ 1)) * h
  · change nv (rotG 1 t *ᵥ χ) 2 = 2 * (s * c) * nv χ 0 + 0 * nv χ 1 + (c * c - s * s) * nv χ 2
    rw [q2, n0, n2]; ring
  · change nv (rotG 2 t *ᵥ χ) 0 = (c * c - s * s) * nv χ 0 + 2 * (s * c) * nv χ 1 + 0 * nv χ 2
    rw [u0, n0, n1]
    linear_combination (s ^ 2 * (χ 0 * conj (χ 1) + χ 1 * conj (χ 0))) * hI
  · change nv (rotG 2 t *ᵥ χ) 1 = -(2 * (s * c)) * nv χ 0 + (c * c - s * s) * nv χ 1 + 0 * nv χ 2
    rw [u1, n0, n1]
    linear_combination (s * (χ 0 * conj (χ 1) * Complex.I * s + 2 * χ 0 * conj (χ 1) * c -
      χ 1 * conj (χ 0) * Complex.I * s + 2 * χ 1 * conj (χ 0) * c)) * hI
  · change nv (rotG 2 t *ᵥ χ) 2 = 0 * nv χ 0 + 0 * nv χ 1 + 1 * nv χ 2
    rw [u2, n2]
    linear_combination (-s ^ 2 * (χ 0 * conj (χ 0) - χ 1 * conj (χ 1))) * hI +
      (conj (χ 0) * χ 0 - conj (χ 1) * χ 1) * h

private lemma continuous_top (A : Finset V) (ν : ℕ) : Continuous fun χ : Fin 2 → ℂ => topProj A χ ν :=
  continuous_matrix fun σ τ => continuous_topProj A ν σ τ

/-- The averages are determined by their traces with the operators of the same kind. -/
private lemma av_unique (A : Finset V) (ν : ℕ) {ι : Type*} [Fintype ι] (f : ι → (Fin 2 → ℂ) → ℂ) (hf : ∀ i, Continuous (f i))
    (c : ℂ) (Q : ι → Op V)
    (H : ∀ χ, ip χ χ = 1 →
      c * (topProj A χ ν * ∑ i, f i χ • star (c • av (fun χ => f i χ • topProj A χ ν) - Q i)).trace =
        ∑ i, (Q i * star (c • av (fun χ => f i χ • topProj A χ ν) - Q i)).trace) (i : ι) :
    c • av (fun χ => f i χ • topProj A χ ν) = Q i := by
  set Dd : ι → Op V := fun i => c • av (fun χ => f i χ • topProj A χ ν) - Q i with hD
  have hL : ∀ j, ∃ L : Op V →ₗ[ℂ] ℂ, ∀ M, L M = c * (M * star (Dd j)).trace := by
    intro j
    refine ⟨{ toFun := fun M => c * (M * star (Dd j)).trace
              map_add' := fun M N => ?_
              map_smul' := fun x M => ?_ }, fun M => rfl⟩
    · rw [add_mul, Matrix.trace_add, mul_add]
    · rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]; ring
  choose L hL using hL
  have hc : ∀ j, Continuous fun χ => f j χ • topProj A χ ν := fun j => (hf j).smul (continuous_top A ν)
  have hint : ∀ j ∈ (Finset.univ : Finset ι),
      Integrable (fun z => L j (f j (dirVec z) • topProj A (dirVec z) ν)) dirMeasure := by
    intro j _
    refine dir_integrable (fun χ => L j (f j χ • topProj A χ ν)) ?_
    have he : (fun χ => L j (f j χ • topProj A χ ν)) = fun χ => ∑ σ', ∑ τ',
        L j (Matrix.single σ' τ' 1) * (f j χ • topProj A χ ν) σ' τ' := by
      funext χ
      exact op_lin (L j) _
    rw [he]
    exact continuous_finsetSum _ fun σ' _ => continuous_finsetSum _ fun τ' _ =>
      continuous_const.mul ((hc j).matrix_elem σ' τ')
  have h1 : ∑ j, c * (av (fun χ => f j χ • topProj A χ ν) * star (Dd j)).trace = ∑ j, (Q j * star (Dd j)).trace := by
    have h2 : ∀ j, c * (av (fun χ => f j χ • topProj A χ ν) * star (Dd j)).trace =
        ∫ z, L j (f j (dirVec z) • topProj A (dirVec z) ν) ∂dirMeasure := by
      intro j
      rw [av_lin _ (hc j) (L j), hL]
    rw [Finset.sum_congr rfl fun j _ => h2 j, ← integral_finsetSum _ hint]
    have h3 : ∀ z, ∑ j, L j (f j (dirVec z) • topProj A (dirVec z) ν) = ∑ j, (Q j * star (Dd j)).trace := by
      intro z
      rw [← H _ (dirVec_unit z), Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hL, smul_mul_assoc, mul_smul_comm]
    simp only [h3]
    rw [integral_const, probReal_univ, one_smul]
  have h4 : ∑ j, (Dd j * star (Dd j)).trace = 0 := by
    have h5 : ∀ j, (Dd j * star (Dd j)).trace =
        c * (av (fun χ => f j χ • topProj A χ ν) * star (Dd j)).trace - (Q j * star (Dd j)).trace := by
      intro j
      conv_lhs => rw [show Dd j * star (Dd j) =
        (c • av (fun χ => f j χ • topProj A χ ν) - Q j) * star (Dd j) from rfl]
      rw [sub_mul, smul_mul_assoc, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    rw [Finset.sum_congr rfl fun j _ => h5 j, Finset.sum_sub_distrib, h1, sub_self]
  have h6 : ∀ j, (Dd j * star (Dd j)).trace = ((∑ σ, ∑ τ, Complex.normSq (Dd j σ τ) : ℝ) : ℂ) := by
    intro j
    rw [Matrix.trace]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    exact Complex.mul_conj _
  have h7 : ∑ j, ∑ σ, ∑ τ, Complex.normSq (Dd j σ τ) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero, ← h4]
    exact Finset.sum_congr rfl fun j _ => (h6 j).symm
  have hn : ∀ j σ τ, 0 ≤ Complex.normSq (Dd j σ τ) := fun j σ τ => Complex.normSq_nonneg _
  have h8 : Dd i = 0 := by
    ext σ τ
    have g1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun τ _ => hn j σ τ).1 h7 i (Finset.mem_univ i)
    have g2 := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ => Finset.sum_nonneg fun τ _ => hn i σ τ).1 g1 σ
      (Finset.mem_univ σ)
    have g3 := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ => hn i σ τ).1 g2 τ (Finset.mem_univ τ)
    exact Complex.normSq_eq_zero.1 g3
  exact sub_eq_zero.1 h8

private lemma top_trace (A : Finset V) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) (ν : ℕ) (hν : 2 * ν ≤ A.card) (M : Op V) :
    (topProj A χ ν * M).trace = (topProj A χ ν * M * topProj A χ ν).trace := by
  rw [Matrix.trace_mul_comm (topProj A χ ν * M), ← mul_assoc, (topProj_facts A χ hχ ν hν).2.1]

/-- The average of `topProj`. -/
private lemma moment_zero (A : Finset V) (ν : ℕ) (hν : 2 * ν ≤ A.card) :
    (((A.card - 2 * ν : ℕ) : ℂ) + 1) • av (fun χ => (1 : ℂ) • topProj A χ ν) = spinProj A (A.card - 2 * ν) := by
  refine av_unique A ν (ι := Unit) (fun _ _ => 1) (fun _ => continuous_const) _ (fun _ => spinProj A (A.card - 2 * ν))
    ?_ ()
  intro χ hχ
  rw [Fintype.sum_unique, Fintype.sum_unique, one_smul]
  refine (trace_top A χ hχ ν hν _ fun a => ?_).symm
  have h1 := av_comm A ν (continuous_top A ν) (ι := Unit) (fun _ _ => 1) (fun _ => continuous_const) a
    (fun _ _ _ => 1) (fun _ _ => 0) (fun _ _ => hasDerivAt_const _ _) (fun _ _ => by simp) (fun _ _ _ => by simp) ()
  rw [Fintype.sum_unique, mul_zero, zero_smul, sub_eq_zero] at h1
  have h2 : Commute (spinA A a) ((((A.card - 2 * ν : ℕ) : ℂ) + 1) • av (fun χ => (1 : ℂ) • topProj A χ ν) -
      spinProj A (A.card - 2 * ν)) :=
    Commute.sub_right (Commute.smul_right h1 _) (spinProj_commute A _ _ (totSq_commute A a)).symm
  have h3 := h2.star_star
  rwa [(spinA_isSelfAdjoint A a).star_eq] at h3

private lemma av_vector (A : Finset V) (ν : ℕ) (a b : Fin 3) :
    spinA A a * av (fun χ => (nvec χ b : ℂ) • topProj A χ ν) - av (fun χ => (nvec χ b : ℂ) • topProj A χ ν) * spinA A a =
      ∑ d, eps a b d • av (fun χ => (nvec χ d : ℂ) • topProj A χ ν) := by
  rw [av_comm A ν (continuous_top A ν) (fun b χ => (nvec χ b : ℂ)) continuous_nvec a (rotR a) (rotr a) (rotR_deriv a)
    (rotR_zero a) (fun t i χ => nvec_rot a t χ i) b]
  exact Finset.sum_congr rfl fun d _ => by rw [rotr_eps]

private lemma av_tensor (A : Finset V) (ν : ℕ) :
    IsTensorOp A fun b c => av (fun χ => ((nvec χ b : ℂ) * (nvec χ c : ℂ)) • topProj A χ ν) := by
  intro a b c
  have h := av_comm A ν (continuous_top A ν) (ι := Fin 3 × Fin 3) (fun p χ => (nvec χ p.1 : ℂ) * (nvec χ p.2 : ℂ))
    (fun p => (continuous_nvec p.1).mul (continuous_nvec p.2)) a
    (fun t p q => rotR a t p.1 q.1 * rotR a t p.2 q.2)
    (fun p q => rotr a p.1 q.1 * (if p.2 = q.2 then 1 else 0) + (if p.1 = q.1 then 1 else 0) * rotr a p.2 q.2)
    (fun p q => by
      have h1 := (rotR_deriv a p.1 q.1).mul (rotR_deriv a p.2 q.2)
      rw [rotR_zero, rotR_zero] at h1
      exact h1)
    (fun p q => by
      obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      simp only [rotR_zero, Prod.mk.injEq]
      by_cases g1 : p1 = q1 <;> by_cases g2 : p2 = q2 <;> simp [g1, g2])
    (fun t p χ => by
      rw [nvec_rot, nvec_rot, Finset.sum_mul_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by ring) (b, c)
  refine h.trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_add_distrib]
  have e1 : ∀ d e : Fin 3, (Complex.I / 2 * (rotr a b d * (if c = e then 1 else 0) + (if b = d then 1 else 0) *
      rotr a c e)) • av (fun χ => ((nvec χ d : ℂ) * (nvec χ e : ℂ)) • topProj A χ ν) =
      (if c = e then eps a b d • av (fun χ => ((nvec χ d : ℂ) * (nvec χ e : ℂ)) • topProj A χ ν) else 0) +
      (if b = d then eps a c e • av (fun χ => ((nvec χ d : ℂ) * (nvec χ e : ℂ)) • topProj A χ ν) else 0) := by
    intro d e
    rw [← rotr_eps, ← rotr_eps]
    split_ifs <;> module
  rw [Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => e1 d e]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma comm_help (x : ℂ) (S Z T P : Op V) (h : P * S = S * P) :
    S * (x • Z - T * P) - (x • Z - T * P) * S = x • (S * Z - Z * S) - (S * T - T * S) * P := by
  have h2 : T * P * S = T * S * P := by rw [mul_assoc, h, ← mul_assoc]
  rw [mul_sub, sub_mul, h2, mul_smul_comm, smul_mul_assoc, sub_mul, smul_sub, ← mul_assoc]; abel

/-- The average of `n_a topProj`. -/
private lemma moment_one (A : Finset V) (ν : ℕ) (hν : 2 * ν ≤ A.card) (a : Fin 3) :
    ((((A.card - 2 * ν : ℕ) : ℂ) + 1) * (((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1)) •
      av (fun χ => (nvec χ a : ℂ) • topProj A χ ν) = spinA A a * spinProj A (A.card - 2 * ν) := by
  refine av_unique A ν (fun a χ => (nvec χ a : ℂ)) continuous_nvec _
    (fun a => spinA A a * spinProj A (A.card - 2 * ν)) ?_ a
  intro χ hχ
  have hPS : ∀ a, spinProj A (A.card - 2 * ν) * spinA A a = spinA A a * spinProj A (A.card - 2 * ν) :=
    fun a => (spinProj_commute A _ _ (totSq_commute A a)).eq
  have hS := (vec_iff A _).1 (spinA_vector A)
  set K : Fin 3 → Op V := fun b => star (((((A.card - 2 * ν : ℕ) : ℂ) + 1) * (((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1)) •
      av (fun χ => (nvec χ b : ℂ) • topProj A χ ν) - spinA A b * spinProj A (A.card - 2 * ν)) with hKd
  have hK : ∀ a b, spinA A a * K b - K b * spinA A a = ∑ d, eps a b d • K d := by
    refine vec_star A (fun b => ((((A.card - 2 * ν : ℕ) : ℂ) + 1) * (((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1)) •
      av (fun χ => (nvec χ b : ℂ) • topProj A χ ν) - spinA A b * spinProj A (A.card - 2 * ν)) ?_
    intro a b
    rw [comm_help _ _ _ _ _ (hPS a), av_vector, hS, Finset.smul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_mul_assoc]; module
  change ((((A.card - 2 * ν : ℕ) : ℂ) + 1) * (((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1)) *
    (topProj A χ ν * ∑ i, (nvec χ i : ℂ) • K i).trace = ∑ i, (spinA A i * spinProj A (A.card - 2 * ν) * K i).trace
  have h1 : ∑ i, (spinA A i * spinProj A (A.card - 2 * ν) * K i).trace =
      (spinProj A (A.card - 2 * ν) * ∑ i, spinA A i * K i).trace := by
    rw [Finset.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← hPS, mul_assoc]
  rw [h1, trace_top A χ hχ ν hν _ (vec_scalar A _ _ hS hK), top_trace A χ hχ ν hν, top_trace A χ hχ ν hν (∑ i, spinA A i * K i),
    topProj_vector A χ hχ ν hν K ((vec_iff A K).2 hK), Matrix.trace_smul, smul_eq_mul]
  ring

private lemma nvec_unit (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) : ∑ a, (nvec χ a : ℂ) * (nvec χ a : ℂ) = 1 := by
  have h := unit_eq χ hχ
  simp only [nvec_cast, Fin.sum_univ_three, n0, n1, n2]
  linear_combination ((conj (χ 1) * χ 0 - conj (χ 0) * χ 1) * (conj (χ 1) * χ 0 - conj (χ 0) * χ 1)) *
    Complex.I_mul_I + (conj (χ 0) * χ 0 + conj (χ 1) * χ 1 + 1) * h

private lemma av_trace_two (A : Finset V) (ν : ℕ) :
    ∑ a, av (fun χ => ((nvec χ a : ℂ) * (nvec χ a : ℂ)) • topProj A χ ν) = av (fun χ => (1 : ℂ) • topProj A χ ν) := by
  ext σ τ
  rw [Matrix.sum_apply]
  change ∑ a, ∫ z, (((nvec (dirVec z) a : ℂ) * (nvec (dirVec z) a : ℂ)) • topProj A (dirVec z) ν) σ τ ∂dirMeasure =
    ∫ z, ((1 : ℂ) • topProj A (dirVec z) ν) σ τ ∂dirMeasure
  rw [← integral_finsetSum _ fun a _ => dir_integrable
    (fun χ => (((nvec χ a : ℂ) * (nvec χ a : ℂ)) • topProj A χ ν) σ τ)
    ((((continuous_nvec a).mul (continuous_nvec a)).smul (continuous_top A ν)).matrix_elem σ τ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.sum_mul, nvec_unit _ (dirVec_unit z)]

/-- The average of `n_a n_b topProj`. -/
private lemma moment_two (A : Finset V) (ν : ℕ) (hν : 2 * ν ≤ A.card) (a b : Fin 3) :
    ((((A.card - 2 * ν : ℕ) : ℂ) + 1) * (((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1) * (((A.card - 2 * ν : ℕ) : ℂ) + 3)) •
      av (fun χ => ((nvec χ a : ℂ) * (nvec χ b : ℂ)) • topProj A χ ν) =
      (spinA A a * spinA A b + spinA A b * spinA A a +
        (if a = b then (((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1) else 0) • (1 : Op V)) * spinProj A (A.card - 2 * ν) := by
  set P := spinProj A (A.card - 2 * ν) with hP
  have hPS : ∀ a, P * spinA A a = spinA A a * P := fun a => (spinProj_commute A _ _ (totSq_commute A a)).eq
  have hS := (vec_iff A _).1 (spinA_vector A)
  have h0 := moment_zero A ν hν
  have hPT : totSq A * P = ((((A.card - 2 * ν : ℕ) : ℂ) / 2 * (((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1))) • P := by
    rw [hP, ((spinProj_facts A).1 (A.card - 2 * ν)).2.2]
    congr 1
    push_cast
    ring
  rw [← hP] at h0
  generalize hk : ((A.card - 2 * ν : ℕ) : ℂ) = k at *
  set c : ℂ := (k + 1) * (k / 2 + 1) * (k + 3) with hc
  set X : Fin 3 → Fin 3 → Op V := fun a b => spinA A a * spinA A b + spinA A b * spinA A a +
    (if a = b then (k / 2 + 1) else 0) • (1 : Op V) with hX
  set Z : Fin 3 → Fin 3 → Op V := fun a b => av (fun χ => ((nvec χ a : ℂ) * (nvec χ b : ℂ)) • topProj A χ ν) with hZ
  have hXt : IsTensorOp A X := by
    intro a b c
    have g1 := vec_mul A _ _ hS hS a b c
    have g2 := vec_mul A _ _ hS hS a c b
    have g3 : spinA A a * X b c - X b c * spinA A a = (spinA A a * (spinA A b * spinA A c) - spinA A b * spinA A c * spinA A a) +
        (spinA A a * (spinA A c * spinA A b) - spinA A c * spinA A b * spinA A a) := by
      simp only [hX, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; abel
    have g4 : ∑ d, (eps a b d • ((if d = c then (k / 2 + 1) else 0) • (1 : Op V)) +
        eps a c d • ((if b = d then (k / 2 + 1) else 0) • (1 : Op V))) = 0 := by
      simp only [ite_smul, zero_smul, smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [eps_anti a c b]; module
    rw [g3, g1, g2, ← add_zero (_ + _), ← g4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [hX, smul_add]; abel
  set T : Fin 3 → Fin 3 → Op V := fun a b => star (c • Z a b - X a b * P) with hT
  have hTt : IsTensorOp A T := by
    refine tens_op_star A (fun a b => c • Z a b - X a b * P) ?_
    intro a b d
    change spinA A a * (c • Z b d - X b d * P) - (c • Z b d - X b d * P) * spinA A a =
      ∑ e, (eps a b e • (c • Z e d - X e d * P) + eps a d e • (c • Z b e - X b e * P))
    rw [comm_help _ _ _ _ _ (hPS a), hXt, show spinA A a * Z b d - Z b d * spinA A a = _ from av_tensor A ν a b d,
      Finset.smul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [add_mul, smul_mul_assoc]; module
  have hTs : ∀ a b, T a b = T b a := by
    intro a b
    have g1 : Z a b = Z b a := by
      simp only [hZ]
      congr 1; funext χ
      rw [mul_comm (nvec χ a : ℂ)]
    have g2 : X a b = X b a := by
      simp only [hX, eq_comm (a := a) (b := b)]
      rw [add_comm (spinA A a * spinA A b)]
    simp only [hT, g1, g2]
  have hT0 : ∑ a, T a a = 0 := by
    have g1 : ∑ a, (c • Z a a - X a a * P) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_mul, show ∑ a, Z a a = _ from av_trace_two A ν]
      have g2 : ∑ a, X a a = (2 : ℂ) • totSq A + (3 * (k / 2 + 1)) • (1 : Op V) := by
        simp only [hX, totSq, Fin.sum_univ_three, ite_true]; module
      have g3 : c = ((k / 2 + 1) * (k + 3)) * (k + 1) := by rw [hc]; ring
      rw [g2, add_mul, smul_mul_assoc, hPT, smul_mul_assoc, one_mul, g3, mul_smul, h0]
      module
    have g4 := congrArg star g1
    rwa [star_sum, star_zero] at g4
  refine av_unique A ν (ι := Fin 3 × Fin 3) (fun p χ => (nvec χ p.1 : ℂ) * (nvec χ p.2 : ℂ))
    (fun p => (continuous_nvec p.1).mul (continuous_nvec p.2)) c (fun p => X p.1 p.2 * P) ?_ (a, b)
  intro χ hχ
  change c * (topProj A χ ν * ∑ p : Fin 3 × Fin 3, ((nvec χ p.1 : ℂ) * (nvec χ p.2 : ℂ)) • T p.1 p.2).trace =
    ∑ p : Fin 3 × Fin 3, (X p.1 p.2 * P * T p.1 p.2).trace
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hXP : ∀ a b, X a b * P = P * X a b := by
    intro a b
    have g1 : ∀ a b, spinA A a * spinA A b * P = P * (spinA A a * spinA A b) := by
      intro a b
      rw [mul_assoc, ← hPS, ← mul_assoc, ← hPS, mul_assoc]
    simp only [hX, add_mul, mul_add, g1, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have h1 : ∑ a, ∑ b, (X a b * P * T a b).trace = 2 * (P * ∑ a, spinA A a * ∑ b, spinA A b * T a b).trace := by
    have g1 : ∑ a, ∑ b, X a b * T a b = (2 : ℂ) • ∑ a, spinA A a * ∑ b, spinA A b * T a b := by
      have g2 : ∑ a, ∑ b, spinA A b * spinA A a * T a b = ∑ a, ∑ b, spinA A a * spinA A b * T a b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hTs]
      have g3 : ∑ a, ∑ b, ((if a = b then (k / 2 + 1) else 0) • (1 : Op V)) * T a b = 0 := by
        simp only [ite_smul, zero_smul, ite_mul, zero_mul, smul_mul_assoc, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
        rw [← Finset.smul_sum, hT0, smul_zero]
      simp only [hX, add_mul, Finset.sum_add_distrib]
      rw [g2, g3, add_zero, ← two_smul ℂ]
      simp only [Finset.mul_sum, mul_assoc]
    rw [← smul_eq_mul, ← Matrix.trace_smul, ← mul_smul_comm, ← g1, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [hXP, mul_assoc]
  have h2 := trace_top A χ hχ ν hν (∑ a, spinA A a * ∑ b, spinA A b * T a b)
    (vec_scalar A _ _ hS (tens_contract A T hTt))
  have h3 := topProj_tensor A χ hχ ν hν T hTt hTs hT0
  rw [hk] at h2 h3
  rw [h1, h2, top_trace A χ hχ ν hν, top_trace A χ hχ ν hν (∑ a, spinA A a * ∑ b, spinA A b * T a b), h3,
    Matrix.trace_smul, smul_eq_mul, hc]
  ring

/-! ### The averages -/

/-- Resolution of the projection onto total spin `j`: `(2j+1) ∫ P_j W_ν(χ) dχ = P_j`. -/
theorem integral_topProj (A : Finset V) (ν : ℕ) (hν : 2 * ν ≤ A.card) (σ τ : Cfg V) :
    (((A.card - 2 * ν : ℕ) : ℂ) + 1) * ∫ z, topProj A (dirVec z) ν σ τ ∂dirMeasure =
      spinProj A (A.card - 2 * ν) σ τ := by
  have h := congrFun (congrFun (moment_zero A ν hν) σ) τ
  simp only [one_smul] at h
  exact h

/-- `(2j+1)(j+1) ∫ n_a P_j W_ν(χ) dχ = S_a P_j`. -/
theorem integral_topProj_one (A : Finset V) (ν : ℕ) (hν : 2 * ν ≤ A.card) (a : Fin 3) (σ τ : Cfg V) :
    (((A.card - 2 * ν : ℕ) : ℂ) + 1) * (((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1) *
      ∫ z, (nvec (dirVec z) a : ℂ) * topProj A (dirVec z) ν σ τ ∂dirMeasure =
      (spinA A a * spinProj A (A.card - 2 * ν)) σ τ := by
  exact congrFun (congrFun (moment_one A ν hν a) σ) τ

/-- `(2j+1)(j+1)(2j+3) ∫ n_a n_b P_j W_ν(χ) dχ = (S_a S_b + S_b S_a + (j+1) δ_{ab}) P_j`. -/
theorem integral_topProj_two (A : Finset V) (ν : ℕ) (hν : 2 * ν ≤ A.card) (a b : Fin 3) (σ τ : Cfg V) :
    (((A.card - 2 * ν : ℕ) : ℂ) + 1) * (((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1) * (((A.card - 2 * ν : ℕ) : ℂ) + 3) *
      ∫ z, (nvec (dirVec z) a : ℂ) * (nvec (dirVec z) b : ℂ) * topProj A (dirVec z) ν σ τ ∂dirMeasure =
      ((spinA A a * spinA A b + spinA A b * spinA A a +
        (if a = b then (((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1) else 0) • (1 : Op V)) *
          spinProj A (A.card - 2 * ν)) σ τ := by
  exact congrFun (congrFun (moment_two A ν hν a b) σ) τ

/-! ### The label vectors -/

private lemma partNorm_smul
    (A : Finset V) (c : ℂ) (ρ Ψ : Cfg V → ℂ) :
    partNorm A (c • ρ) Ψ = ‖c‖ ^ 2 * partNorm A ρ Ψ := by
  classical
  simp only [partNorm, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ hτ
  by_cases hτ0 : ∀ y ∈ A, τ y = 0
  · simp only [ite_eq_left hτ0]
    have hsum :
        (∑ σ : Cfg V,
          if ∀ y, y ∉ A → σ y = τ y then conj (c * ρ σ) * Ψ σ else 0) =
        conj c * ∑ σ : Cfg V,
          if ∀ y, y ∉ A → σ y = τ y then conj (ρ σ) * Ψ σ else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ hσ
      by_cases hστ : ∀ y, y ∉ A → σ y = τ y
      · simp only [ite_eq_left hστ, map_mul, mul_assoc]
      · simp only [ite_eq_right hστ, mul_zero]
    rw [hsum, norm_mul, mul_pow, Complex.norm_conj]
  · simp only [ite_eq_right hτ0, mul_zero]

private def sameOutside (A : Finset V) (σ τ : Cfg V) : Prop :=
  ∀ y, y ∉ A → σ y = τ y

private instance sameOutside_decidable (A : Finset V) (σ τ : Cfg V) :
    Decidable (sameOutside A σ τ) :=
  inferInstanceAs (Decidable (∀ y, y ∉ A → σ y = τ y))

private def zeroOn (A : Finset V) (σ : Cfg V) : Cfg V :=
  fun y => if y ∈ A then 0 else σ y

private def partKernel (A : Finset V) (ρ : Cfg V → ℂ) : Op V :=
  Matrix.of fun σ τ =>
    if sameOutside A σ τ then ρ σ * conj (ρ τ) else 0

private lemma realPart_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih, Complex.add_re]

private lemma complex_norm_sq_re (w : ℂ) :
    ‖w‖ ^ 2 = (conj w * w).re := by
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

private lemma sum_zeroOn_pairs (A : Finset V)
    (f : Cfg V → Cfg V → ℂ) :
    (∑ ξ : Cfg V,
      if ∀ y ∈ A, ξ y = 0 then
        ∑ σ : Cfg V, ∑ τ : Cfg V,
          if sameOutside A σ ξ ∧ sameOutside A τ ξ then f σ τ else 0
      else 0) =
    ∑ σ : Cfg V, ∑ τ : Cfg V,
      if sameOutside A σ τ then f σ τ else 0 := by
  classical
  have hmove (ξ : Cfg V) :
      (if ∀ y ∈ A, ξ y = 0 then
        ∑ σ : Cfg V, ∑ τ : Cfg V,
          if sameOutside A σ ξ ∧ sameOutside A τ ξ then f σ τ else 0
      else 0) =
      ∑ σ : Cfg V, ∑ τ : Cfg V,
        if (∀ y ∈ A, ξ y = 0) ∧
            sameOutside A σ ξ ∧ sameOutside A τ ξ then f σ τ else 0 := by
    by_cases hξ : ∀ y ∈ A, ξ y = 0
    · rw [ite_eq_left hξ]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
      by_cases hc : sameOutside A σ ξ ∧ sameOutside A τ ξ
      · rw [ite_eq_left hc, ite_eq_left ⟨hξ, hc⟩]
      · rw [ite_eq_right hc, ite_eq_right fun hc' => hc hc'.2]
    · rw [ite_eq_right hξ]
      exact (Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ =>
        ite_eq_right fun hc' => hξ hc'.1).symm
  simp_rw [hmove]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ hτ
  by_cases hστ : sameOutside A σ τ
  · rw [ite_eq_left hστ]
    rw [Finset.sum_eq_single (zeroOn A σ)]
    · have hzero : ∀ y ∈ A, zeroOn A σ y = 0 := by
        intro y hy
        simp [zeroOn, hy]
      have hs : sameOutside A σ (zeroOn A σ) := by
        intro y hy
        simp [zeroOn, hy]
      have ht : sameOutside A τ (zeroOn A σ) := by
        intro y hy
        simpa only [zeroOn, ite_eq_right hy] using (hστ y hy).symm
      exact ite_eq_left ⟨hzero, hs, ht⟩
    · intro ξ hξ hne
      have hc : ¬ ((∀ y ∈ A, ξ y = 0) ∧
          sameOutside A σ ξ ∧ sameOutside A τ ξ) := by
        rintro ⟨hzero, hs, ht⟩
        apply hne
        funext y
        by_cases hy : y ∈ A
        · simpa only [zeroOn, ite_eq_left hy] using hzero y hy
        · simpa only [zeroOn, ite_eq_right hy] using (hs y hy).symm
      exact ite_eq_right hc
    · simp
  · rw [ite_eq_right hστ]
    apply Finset.sum_eq_zero
    intro ξ hξ
    have hc : ¬ ((∀ y ∈ A, ξ y = 0) ∧
        sameOutside A σ ξ ∧ sameOutside A τ ξ) := by
      rintro ⟨hzero, hs, ht⟩
      apply hστ
      intro y hy
      exact (hs y hy).trans (ht y hy).symm
    exact ite_eq_right hc

private lemma partNorm_eq_quad_partKernel
    (A : Finset V) (ρ Ψ : Cfg V → ℂ) :
    partNorm A ρ Ψ = quad (partKernel A ρ) Ψ := by
  classical
  let S : Cfg V → ℂ := fun ξ =>
      ∑ σ : Cfg V,
        if sameOutside A σ ξ then conj (ρ σ) * Ψ σ else 0
  let f : Cfg V → Cfg V → ℂ := fun σ τ =>
    conj (Ψ σ) * (ρ σ * conj (ρ τ)) * Ψ τ
  have hexpand (ξ : Cfg V) :
      conj (S ξ) * S ξ =
        ∑ σ : Cfg V, ∑ τ : Cfg V,
          if sameOutside A σ ξ ∧ sameOutside A τ ξ then f σ τ else 0 := by
    dsimp only [S]
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ hτ
    dsimp only [f]
    by_cases hs : sameOutside A σ ξ <;>
      by_cases ht : sameOutside A τ ξ <;>
      simp [hs, ht, map_mul]
    ring
  calc
    partNorm A ρ Ψ =
        (∑ ξ : Cfg V,
          if ∀ y ∈ A, ξ y = 0 then conj (S ξ) * S ξ else 0).re := by
      rw [realPart_sum]
      change
        (∑ ξ : Cfg V, if ∀ y ∈ A, ξ y = 0 then ‖S ξ‖ ^ 2 else 0) =
        ∑ ξ : Cfg V,
          (if ∀ y ∈ A, ξ y = 0 then conj (S ξ) * S ξ else 0).re
      apply Finset.sum_congr rfl
      intro ξ hξ
      by_cases hzero : ∀ y ∈ A, ξ y = 0
      · simpa only [ite_eq_left hzero] using complex_norm_sq_re (S ξ)
      · simp [hzero]
    _ =
        (∑ ξ : Cfg V,
          if ∀ y ∈ A, ξ y = 0 then
            ∑ σ : Cfg V, ∑ τ : Cfg V,
              if sameOutside A σ ξ ∧ sameOutside A τ ξ then f σ τ else 0
          else 0).re := by
      apply congrArg Complex.re
      apply Finset.sum_congr rfl
      intro ξ hξ
      by_cases hzero : ∀ y ∈ A, ξ y = 0
      · simp only [ite_eq_left hzero, hexpand]
      · simp only [ite_eq_right hzero]
    _ =
        (∑ σ : Cfg V, ∑ τ : Cfg V,
          if sameOutside A σ τ then f σ τ else 0).re :=
      congrArg Complex.re (sum_zeroOn_pairs A f)
    _ = quad (partKernel A ρ) Ψ := by
      change
        (∑ σ : Cfg V, ∑ τ : Cfg V,
          if sameOutside A σ τ then f σ τ else 0).re =
        (∑ σ : Cfg V, conj (Ψ σ) *
          ∑ τ : Cfg V,
            (if sameOutside A σ τ then ρ σ * conj (ρ τ) else 0) * Ψ τ).re
      apply congrArg Complex.re
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ hσ
      apply Finset.sum_congr rfl
      intro τ hτ
      dsimp only [f]
      by_cases h : sameOutside A σ τ
      · simp only [ite_eq_left h]
        ring
      · simp only [ite_eq_right h, mul_zero, zero_mul]

private lemma partKernel_mulVec
    (A : Finset V) (P : Op V)
    (hP : ∀ σ τ, ¬ sameOutside A σ τ → P σ τ = 0)
    (ρ : Cfg V → ℂ) :
    partKernel A (P *ᵥ ρ) =
      P * partKernel A ρ * P.conjTranspose := by
  classical
  ext σ τ
  change
    (if sameOutside A σ τ then
      (∑ α : Cfg V, P σ α * ρ α) *
        conj (∑ β : Cfg V, P τ β * ρ β)
    else 0) = _
  calc
    (if sameOutside A σ τ then
      (∑ α : Cfg V, P σ α * ρ α) *
        conj (∑ β : Cfg V, P τ β * ρ β)
    else 0) =
        ∑ α : Cfg V, ∑ β : Cfg V,
          if sameOutside A σ τ then
            (P σ α * ρ α) * (conj (P τ β) * conj (ρ β))
          else 0 := by
      by_cases h : sameOutside A σ τ
      · simp only [ite_eq_left h, map_sum, map_mul]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro α hα
        rw [Finset.mul_sum]
      · simp only [ite_eq_right h, Finset.sum_const_zero]
    _ =
        ∑ α : Cfg V, ∑ β : Cfg V,
          P σ α *
            (if sameOutside A α β then ρ α * conj (ρ β) else 0) *
            conj (P τ β) := by
      apply Finset.sum_congr rfl
      intro α hα
      apply Finset.sum_congr rfl
      intro β hβ
      by_cases hs : sameOutside A σ α
      · by_cases ht : sameOutside A τ β
        · have heq : sameOutside A σ τ ↔ sameOutside A α β := by
            constructor
            · intro h y hy
              exact (hs y hy).symm.trans ((h y hy).trans (ht y hy))
            · intro h y hy
              exact (hs y hy).trans ((h y hy).trans (ht y hy).symm)
          by_cases h : sameOutside A σ τ
          · simp only [ite_eq_left h, ite_eq_left (heq.mp h)]
            ring
          · simp only [ite_eq_right h, ite_eq_right (mt heq.mpr h),
              mul_zero, zero_mul]
        · simp [hP τ β ht]
      · simp [hP σ α hs]
    _ = (P * partKernel A ρ * P.conjTranspose) σ τ := by
      simp only [Matrix.mul_apply, partKernel, Matrix.of_apply,
        Matrix.conjTranspose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [starRingEnd_apply]

private lemma siteOp_diagonal (x : V) (d : Fin 2 → ℂ) :
    siteOp x (Matrix.diagonal d) =
      Matrix.diagonal (fun σ : Cfg V => d (σ x)) := by
  classical
  ext σ τ
  by_cases hστ : σ = τ
  · subst τ
    simp [siteOp, Matrix.diagonal_apply]
  · by_cases hout : ∀ y, y ≠ x → σ y = τ y
    · have hx : σ x ≠ τ x := by
        intro hx
        apply hστ
        funext y
        by_cases hy : y = x
        · subst y
          exact hx
        · exact hout y hy
      simp [siteOp, Matrix.diagonal_apply, hστ, hx]
    · simp [siteOp, Matrix.diagonal_apply, hστ, hout]

private lemma spinProj_commute_siteOp_outside
    (A : Finset V) (k : ℕ) (x : V) (hx : x ∉ A)
    (m : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (spinProj A k) (siteOp x m) := by
  classical
  apply spinProj_commute A k (siteOp x m)
  change totSq A * siteOp x m = siteOp x m * totSq A
  unfold totSq
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have h : Commute (spinA A a) (siteOp x m) := by
    change
      (∑ y ∈ A, siteOp y ((1 / 2 : ℂ) • sigma a)) * siteOp x m =
        siteOp x m * (∑ y ∈ A, siteOp y ((1 / 2 : ℂ) • sigma a))
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    exact (siteOp_commute (by
      intro hyx
      subst y
      exact hx hy) _ _).eq
  rw [mul_assoc, h.eq, ← mul_assoc, h.eq, mul_assoc]

private lemma spinProj_block (A : Finset V) (k : ℕ) :
    ∀ σ τ, ¬ sameOutside A σ τ → spinProj A k σ τ = 0 := by
  classical
  intro σ τ h
  change ¬ (∀ y, y ∉ A → σ y = τ y) at h
  push Not at h
  rcases h with ⟨x, hx, hne⟩
  have hc := spinProj_commute_siteOp_outside A k x hx
    (Matrix.diagonal (fun i : Fin 2 => if i = σ x then (1 : ℂ) else 0))
  rw [siteOp_diagonal] at hc
  have he := congrArg (fun M : Op V => M σ τ) hc.eq
  simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, Ne.symm hne] using he.symm

private lemma sum_partKernel_prodVec
    (A : Finset V) (χ : Fin 2 → ℂ) (ν : ℕ) :
    (∑ B ∈ A.powersetCard ν, partKernel A (prodVec A χ B)) =
      weightProj A χ ν := by
  classical
  ext σ τ
  by_cases h : ∀ y, y ∉ A → σ y = τ y
  · have h' : sameOutside A σ τ := h
    simp only [Matrix.sum_apply, partKernel, weightProj, Matrix.of_apply]
    rw [ite_eq_left h]
    exact Finset.sum_congr rfl fun B _ => ite_eq_left h'
  · have h' : ¬ sameOutside A σ τ := h
    simp only [Matrix.sum_apply, partKernel, weightProj, Matrix.of_apply]
    rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun B _ => ite_eq_right h'

private lemma quad_add (M N : Op V) (Ψ : Cfg V → ℂ) :
    quad (M + N) Ψ = quad M Ψ + quad N Ψ := by
  classical
  simp [quad, Matrix.mulVec, dotProduct, add_mul, mul_add,
    Finset.sum_add_distrib, Complex.add_re]

private lemma quad_finset_sum {ι : Type*}
    (s : Finset ι) (f : ι → Op V) (Ψ : Cfg V → ℂ) :
    quad (∑ i ∈ s, f i) Ψ = ∑ i ∈ s, quad (f i) Ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quad, Matrix.mulVec, dotProduct]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, quad_add, ih]

private lemma sum_partNorm_spinProj_prodVec
    (A : Finset V) (z : Dir) (ν : ℕ) (hν : 2 * ν ≤ A.card)
    (Ψ : Cfg V → ℂ) :
    ∑ B ∈ A.powersetCard ν,
      partNorm A
        (spinProj A (A.card - 2 * ν) *ᵥ prodVec A (dirVec z) B) Ψ =
      quad (topProj A (dirVec z) ν) Ψ := by
  classical
  let P : Op V := spinProj A (A.card - 2 * ν)
  have hPstar : P.conjTranspose = P := by
    exact ((spinProj_facts A).1 (A.card - 2 * ν)).1
  have hPid : P * P = P := by
    exact ((spinProj_facts A).1 (A.card - 2 * ν)).2.1
  have hblock : ∀ σ τ, ¬ sameOutside A σ τ → P σ τ = 0 :=
    spinProj_block A (A.card - 2 * ν)
  have hcomm : Commute P (weightProj A (dirVec z) ν) := by
    exact spinProj_commute A (A.card - 2 * ν) _
      (weightProj_facts A (dirVec z) (dirVec_unit z) ν).2.2.2
  have hPW :
      P * weightProj A (dirVec z) ν * P = topProj A (dirVec z) ν := by
    change P * weightProj A (dirVec z) ν * P =
      P * weightProj A (dirVec z) ν
    rw [mul_assoc, ← hcomm.eq, ← mul_assoc, hPid]
  calc
    ∑ B ∈ A.powersetCard ν,
        partNorm A
          (spinProj A (A.card - 2 * ν) *ᵥ prodVec A (dirVec z) B) Ψ =
        ∑ B ∈ A.powersetCard ν,
          quad (P * partKernel A (prodVec A (dirVec z) B) * P) Ψ := by
      apply Finset.sum_congr rfl
      intro B hB
      change partNorm A (P *ᵥ prodVec A (dirVec z) B) Ψ = _
      rw [partNorm_eq_quad_partKernel, partKernel_mulVec A P hblock, hPstar]
    _ = quad
        (P * (∑ B ∈ A.powersetCard ν,
          partKernel A (prodVec A (dirVec z) B)) * P) Ψ := by
      rw [Finset.mul_sum, Finset.sum_mul, quad_finset_sum]
    _ = quad (P * weightProj A (dirVec z) ν * P) Ψ := by
      rw [sum_partKernel_prodVec]
    _ = quad (topProj A (dirVec z) ν) Ψ := by
      rw [hPW]

/-- The sum of `|⟨b_{χ,B}, Ψ⟩|²` over the sets `B` with `ν` elements. -/
theorem sum_partNorm_cellVec (A : Finset V) (z : Dir) (ν : ℕ) (hν : 2 * ν ≤ A.card) (Ψ : Cfg V → ℂ) :
    ∑ B ∈ A.powersetCard ν, partNorm A (cellVec A (z, B)) Ψ =
      ((A.card - 2 * ν : ℕ) + 1) * quad (topProj A (dirVec z) ν) Ψ := by
  classical
  let c : ℂ := ((Real.sqrt ((A.card - 2 * ν : ℕ) + 1) : ℝ) : ℂ)
  have hc : ‖c‖ ^ 2 = ((A.card - 2 * ν : ℕ) + 1) := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sq_sqrt (by positivity)
  have hcell (B : Finset V) (hB : B ∈ A.powersetCard ν) :
      cellVec A (z, B) =
        c • (spinProj A (A.card - 2 * ν) *ᵥ prodVec A (dirVec z) B) := by
    rcases Finset.mem_powersetCard.mp hB with ⟨hBA, hcard⟩
    simp [cellVec, hBA, hcard, hν, c]
  calc
    ∑ B ∈ A.powersetCard ν, partNorm A (cellVec A (z, B)) Ψ =
        ∑ B ∈ A.powersetCard ν,
          ((A.card - 2 * ν : ℕ) + 1) *
            partNorm A
              (spinProj A (A.card - 2 * ν) *ᵥ prodVec A (dirVec z) B) Ψ := by
      apply Finset.sum_congr rfl
      intro B hB
      rw [hcell B hB, partNorm_smul, hc]
    _ = ((A.card - 2 * ν : ℕ) + 1) *
        quad (topProj A (dirVec z) ν) Ψ := by
      rw [← Finset.mul_sum, sum_partNorm_spinProj_prodVec A z ν hν Ψ]

end HubbardDoping.Spin
