-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Spin.Moments

/-! # The estimates for one set of spins -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Spin

open scoped BigOperators ComplexConjugate Matrix
open MeasureTheory Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma oneCell_conj_mul_re (w : ℂ) :
    (conj w * w).re = ‖w‖ ^ 2 := by
  first
  | simpa [Complex.mul_re, pow_two] using (Complex.sq_norm w).symm
  | simpa [Complex.mul_re, Complex.normSq_apply, pow_two] using
      (Complex.sq_norm w).symm
  | simpa [Complex.mul_re, Complex.normSq_apply, pow_two] using
      (Complex.normSq_eq_norm_sq w)
  | rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg w)]
    change w.re * w.re - (-w.im) * w.im =
      w.re * w.re + w.im * w.im
    ring

private lemma oneCell_dirVec_mem (z : Dir) :
    dirVec z ∈ Metric.closedBall (0 : Fin 2 → ℂ) 1 := by
  have hsum : ‖dirVec z 0‖ ^ 2 + ‖dirVec z 1‖ ^ 2 = 1 := by
    have h := congrArg Complex.re (dirVec_unit z)
    simp only [ip, dotProduct, Fin.sum_univ_two] at h
    change
      (conj (dirVec z 0) * dirVec z 0 +
        conj (dirVec z 1) * dirVec z 1).re = 1 at h
    simpa only [Complex.add_re, oneCell_conj_mul_re] using h
  change dist (dirVec z) 0 ≤ 1
  rw [dist_zero_right,
    pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  intro i
  fin_cases i
  · change ‖dirVec z 0‖ ≤ 1
    nlinarith [sq_nonneg ‖dirVec z 1‖,
      sq_nonneg (‖dirVec z 0‖ - 1)]
  · change ‖dirVec z 1‖ ≤ 1
    nlinarith [sq_nonneg ‖dirVec z 0‖,
      sq_nonneg (‖dirVec z 1‖ - 1)]

private lemma oneCell_partNorm_continuous (A : Finset V)
    (Ψ : Cfg V → ℂ) :
    Continuous (fun ρ : Cfg V → ℂ => partNorm A ρ Ψ) := by
  classical
  unfold partNorm
  refine continuous_finset_sum _ fun τ _ => ?_
  by_cases hτ : ∀ y ∈ A, τ y = 0
  · simp only [if_pos hτ]
    apply Continuous.pow
    apply Continuous.norm
    refine continuous_finset_sum _ fun σ _ => ?_
    by_cases hσ : ∀ y, y ∉ A → σ y = τ y
    · simp only [if_pos hσ]
      exact (continuous_apply σ).star.mul continuous_const
    · simp only [if_neg hσ]
      exact continuous_const
  · simp only [if_neg hτ]
    exact continuous_const

private lemma oneCell_flipVec_continuous (B : Finset V)
    (y : V) (i : Fin 2) :
    Continuous (fun χ : Fin 2 → ℂ => flipVec χ B y i) := by
  classical
  unfold flipVec
  by_cases hy : y ∈ B
  · simp only [if_pos hy]
    fin_cases i
    · change Continuous (fun χ : Fin 2 → ℂ => -conj (χ 1))
      exact (continuous_apply 1).star.neg
    · change Continuous (fun χ : Fin 2 → ℂ => conj (χ 0))
      exact (continuous_apply 0).star
  · simp only [if_neg hy]
    exact continuous_apply i

private lemma oneCell_prodVec_continuous (A B : Finset V)
    (τ : Cfg V) :
    Continuous (fun χ : Fin 2 → ℂ => prodVec A χ B τ) := by
  unfold prodVec
  exact continuous_finset_prod A fun y _ =>
    oneCell_flipVec_continuous B y (τ y)

private def oneCellForm (A B : Finset V) (Ψ : Cfg V → ℂ)
    (χ : Fin 2 → ℂ) : ℝ :=
  partNorm A
    (if B ⊆ A ∧ 2 * B.card ≤ A.card then
      ((Real.sqrt ((A.card - 2 * B.card : ℕ) + 1) : ℝ) : ℂ) •
        (spinProj A (A.card - 2 * B.card) *ᵥ prodVec A χ B)
    else 0) Ψ

private lemma oneCellForm_continuous (A B : Finset V)
    (Ψ : Cfg V → ℂ) :
    Continuous (oneCellForm A B Ψ) := by
  classical
  unfold oneCellForm
  by_cases hB : B ⊆ A ∧ 2 * B.card ≤ A.card
  · simp only [if_pos hB]
    apply (oneCell_partNorm_continuous A Ψ).comp
    apply continuous_pi
    intro σ
    change Continuous (fun χ : Fin 2 → ℂ =>
      ((Real.sqrt ((A.card - 2 * B.card : ℕ) + 1) : ℝ) : ℂ) *
        ∑ τ : Cfg V,
          spinProj A (A.card - 2 * B.card) σ τ * prodVec A χ B τ)
    exact continuous_const.mul
      (continuous_finset_sum _ fun τ _ =>
        continuous_const.mul (oneCell_prodVec_continuous A B τ))
  · simp only [if_neg hB]
    exact continuous_const

private lemma oneCellForm_bounded (A B : Finset V)
    (Ψ : Cfg V → ℂ) :
    ∃ M : ℝ, ∀ z : Dir, ‖oneCellForm A B Ψ (dirVec z)‖ ≤ M := by
  have hcompact :
      IsCompact (Metric.closedBall (0 : Fin 2 → ℂ) 1) :=
    isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image
    (oneCellForm_continuous A B Ψ).norm.continuousOn
  refine ⟨M, fun z => ?_⟩
  exact hM ⟨dirVec z, oneCell_dirVec_mem z, rfl⟩

/-- `Ψ ↦ |⟨b_{χ,B}, Ψ⟩|²` depends measurably on the label and is integrable. -/
theorem integrable_partNorm_cellVec (A : Finset V) (Ψ : Cfg V → ℂ) :
    Measurable (fun p : Label V => partNorm A (cellVec A p) Ψ) ∧
      Integrable (fun p : Label V => partNorm A (cellVec A p) Ψ) (labelMeasure V) := by
  classical
  have hsum : Measurable
      (fun p : Label V => ∑ B : Finset V,
        if p.2 = B then oneCellForm A B Ψ (dirVec p.1) else 0) := by
    refine Finset.measurable_sum _ fun B _ => ?_
    have hset : MeasurableSet {p : Label V | p.2 = B} :=
      measurable_snd
        (show MeasurableSet ({B} : Set (Finset V)) from by trivial)
    exact Measurable.ite hset
      ((oneCellForm_continuous A B Ψ).measurable.comp
        (measurable_dirVec.comp measurable_fst))
      measurable_const
  have hmeas :
      Measurable (fun p : Label V => partNorm A (cellVec A p) Ψ) := by
    simpa [oneCellForm, cellVec] using hsum
  refine ⟨hmeas, ?_⟩
  letI : IsFiniteMeasure (labelMeasure V) := by
    unfold labelMeasure
    infer_instance
  choose C hC using
    (fun B : Finset V => oneCellForm_bounded A B Ψ)
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (∑ B : Finset V, |C B|) ?_
  refine ae_of_all _ fun p => ?_
  change ‖oneCellForm A p.2 Ψ (dirVec p.1)‖ ≤ _
  calc
    ‖oneCellForm A p.2 Ψ (dirVec p.1)‖ ≤ C p.2 := hC p.2 p.1
    _ ≤ |C p.2| := le_abs_self _
    _ ≤ ∑ B : Finset V, |C B| :=
      Finset.single_le_sum (fun B _ => abs_nonneg (C B))
        (Finset.mem_univ _)

private lemma oneCell_integrable_slice (A B : Finset V)
    (Ψ : Cfg V → ℂ) :
    Integrable (fun z : Dir => partNorm A (cellVec A (z, B)) Ψ)
      dirMeasure := by
  change Integrable (fun z : Dir => oneCellForm A B Ψ (dirVec z))
    dirMeasure
  obtain ⟨M, hM⟩ := oneCellForm_bounded A B Ψ
  refine Integrable.of_bound
    ((oneCellForm_continuous A B Ψ).measurable.comp
      measurable_dirVec).aestronglyMeasurable M ?_
  exact ae_of_all _ hM

private lemma oneCell_integrable_continuous_complex
    (f : (Fin 2 → ℂ) → ℂ) (hf : Continuous f) :
    Integrable (fun z : Dir => f (dirVec z)) dirMeasure := by
  have hcompact :
      IsCompact (Metric.closedBall (0 : Fin 2 → ℂ) 1) :=
    isCompact_closedBall _ _
  obtain ⟨M, hM⟩ :=
    hcompact.bddAbove_image hf.norm.continuousOn
  refine Integrable.of_bound
    (hf.measurable.comp measurable_dirVec).aestronglyMeasurable M ?_
  exact ae_of_all _ fun z =>
    hM ⟨dirVec z, oneCell_dirVec_mem z, rfl⟩

private lemma oneCell_quad_add (M N : Op V) (Ψ : Cfg V → ℂ) :
    quad (M + N) Ψ = quad M Ψ + quad N Ψ := by
  classical
  simp [quad, Matrix.mulVec, dotProduct, add_mul, mul_add,
    Finset.sum_add_distrib]

private lemma oneCell_quad_sub (M N : Op V) (Ψ : Cfg V → ℂ) :
    quad (M - N) Ψ = quad M Ψ - quad N Ψ := by
  classical
  simp [quad, Matrix.mulVec, dotProduct, sub_mul, mul_sub,
    Finset.sum_sub_distrib]

private lemma oneCell_quad_sum {ι : Type*} (s : Finset ι)
    (M : ι → Op V) (Ψ : Cfg V → ℂ) :
    quad (∑ i ∈ s, M i) Ψ = ∑ i ∈ s, quad (M i) Ψ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [quad, Matrix.mulVec, dotProduct]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, oneCell_quad_add, ih]

private lemma oneCell_quad_one (Ψ : Cfg V → ℂ) :
    quad (1 : Op V) Ψ = sqn Ψ := by
  classical
  unfold quad sqn
  rw [Matrix.one_mulVec]
  change (∑ τ : Cfg V, conj (Ψ τ) * Ψ τ).re =
    ∑ τ : Cfg V, ‖Ψ τ‖ ^ 2
  have h : ∀ s : Finset (Cfg V),
      (∑ τ ∈ s, conj (Ψ τ) * Ψ τ).re =
        ∑ τ ∈ s, ‖Ψ τ‖ ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
    | @insert τ s hτ ih =>
        rw [Finset.sum_insert hτ, Finset.sum_insert hτ,
          Complex.add_re, oneCell_conj_mul_re, ih]
  exact h Finset.univ

private lemma oneCell_quad_real_smul (c : ℝ) (M : Op V)
    (Ψ : Cfg V → ℂ) :
    quad ((c : ℂ) • M) Ψ = c * quad M Ψ := by
  classical
  have hmul :
      star Ψ ⬝ᵥ ((c : ℂ) • M) *ᵥ Ψ =
        (c : ℂ) * (star Ψ ⬝ᵥ M *ᵥ Ψ) := by
    change
      (∑ σ : Cfg V, conj (Ψ σ) *
        ∑ τ : Cfg V, ((c : ℂ) * M σ τ) * Ψ τ) =
      (c : ℂ) * (∑ σ : Cfg V, conj (Ψ σ) *
        ∑ τ : Cfg V, M σ τ * Ψ τ)
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    ring
  unfold quad
  rw [hmul]
  simp [Complex.mul_re]

private lemma oneCell_integral_quad (M : Dir → Op V)
    (hM : ∀ σ τ, Integrable (fun z => M z σ τ) dirMeasure)
    (Ψ : Cfg V → ℂ) :
    (∫ z, quad (M z) Ψ ∂dirMeasure) =
      quad (Matrix.of fun σ τ => ∫ z, M z σ τ ∂dirMeasure) Ψ := by
  classical
  have hinner (σ : Cfg V) :
      Integrable (fun z => ∑ τ : Cfg V, M z σ τ * Ψ τ)
        dirMeasure :=
    integrable_finset_sum _ fun τ _ => (hM σ τ).mul_const (Ψ τ)
  have houter (σ : Cfg V) :
      Integrable (fun z => conj (Ψ σ) *
        ∑ τ : Cfg V, M z σ τ * Ψ τ) dirMeasure :=
    (hinner σ).const_mul _
  have hall :
      Integrable (fun z => star Ψ ⬝ᵥ (M z) *ᵥ Ψ) dirMeasure := by
    exact integrable_finset_sum _ fun σ _ => houter σ
  have hre :
      (∫ z, (star Ψ ⬝ᵥ (M z) *ᵥ Ψ).re ∂dirMeasure) =
        (∫ z, star Ψ ⬝ᵥ (M z) *ᵥ Ψ ∂dirMeasure).re := by
    first
    | exact integral_re hall
    | exact (integral_re hall).symm
  unfold quad
  rw [hre]
  apply congrArg Complex.re
  change
    (∫ z, ∑ σ : Cfg V, conj (Ψ σ) *
      ∑ τ : Cfg V, M z σ τ * Ψ τ ∂dirMeasure) =
    ∑ σ : Cfg V, conj (Ψ σ) *
      ∑ τ : Cfg V, (∫ z, M z σ τ ∂dirMeasure) * Ψ τ
  rw [integral_finset_sum _ (fun σ _ => houter σ)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_const_mul]
  apply congrArg (fun w : ℂ => conj (Ψ σ) * w)
  rw [integral_finset_sum _ (fun τ _ => (hM σ τ).mul_const (Ψ τ))]
  simp only [integral_mul_const]

private lemma oneCell_sector_integral (A : Finset V)
    (ν : ℕ) (hν : 2 * ν ≤ A.card) (Ψ : Cfg V → ℂ) :
    (∑ B ∈ A.powersetCard ν,
      ∫ z, partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure) =
      quad (spinProj A (A.card - 2 * ν)) Ψ := by
  classical
  have hM (σ τ : Cfg V) :
      Integrable (fun z => topProj A (dirVec z) ν σ τ) dirMeasure :=
    oneCell_integrable_continuous_complex _
      (continuous_topProj A ν σ τ)
  let M : Op V :=
    Matrix.of fun σ τ => ∫ z, topProj A (dirVec z) ν σ τ ∂dirMeasure
  have hmatrix :
      ((((A.card - 2 * ν : ℕ) : ℂ) + 1) • M) =
        spinProj A (A.card - 2 * ν) := by
    ext σ τ
    change
      ((((A.card - 2 * ν : ℕ) : ℂ) + 1) *
        ∫ z, topProj A (dirVec z) ν σ τ ∂dirMeasure) =
        spinProj A (A.card - 2 * ν) σ τ
    exact integral_topProj A ν hν σ τ
  calc
    (∑ B ∈ A.powersetCard ν,
        ∫ z, partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure) =
        ∫ z, ∑ B ∈ A.powersetCard ν,
          partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure := by
      symm
      exact integral_finset_sum _ fun B _ =>
        oneCell_integrable_slice A B Ψ
    _ = ∫ z, (((A.card - 2 * ν : ℕ) : ℝ) + 1) *
        quad (topProj A (dirVec z) ν) Ψ ∂dirMeasure := by
      apply integral_congr_ae
      refine ae_of_all _ fun z => ?_
      simpa only [Nat.cast_add, Nat.cast_one] using
        sum_partNorm_cellVec A z ν hν Ψ
    _ = (((A.card - 2 * ν : ℕ) : ℝ) + 1) * quad M Ψ := by
      rw [integral_const_mul,
        oneCell_integral_quad (fun z => topProj A (dirVec z) ν) hM Ψ]
    _ = quad (((((A.card - 2 * ν : ℕ) : ℂ) + 1)) • M) Ψ := by
      simpa using
        (oneCell_quad_real_smul
          (((A.card - 2 * ν : ℕ) : ℝ) + 1) M Ψ).symm
    _ = quad (spinProj A (A.card - 2 * ν)) Ψ := by
      rw [hmatrix]

private lemma oneCell_resolution_sectors (A : Finset V)
    (Ψ : Cfg V → ℂ) :
    ∫ p, partNorm A (cellVec A p) Ψ ∂labelMeasure V =
      ∑ ν ∈ Finset.range (A.card / 2 + 1),
        quad (spinProj A (A.card - 2 * ν)) Ψ := by
  classical
  let f : Finset V → ℝ :=
    fun B => ∫ z, partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure
  have hf0 (B : Finset V)
      (hB : ¬ (B ⊆ A ∧ 2 * B.card ≤ A.card)) : f B = 0 := by
    simp [f, cellVec, hB, partNorm]
  have hfilter (s : Finset (Finset V)) :
      (∑ B ∈ s, f B) =
        ∑ B : Finset V, if B ∈ s then f B else 0 := by
    calc
      (∑ B ∈ s, f B) =
          ∑ B ∈ s, if B ∈ s then f B else 0 := by
        apply Finset.sum_congr rfl
        intro B hB
        exact (if_pos hB).symm
      _ = ∑ B : Finset V, if B ∈ s then f B else 0 := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro B _ hB
        exact if_neg hB
  have hsplit :
      (∑ B : Finset V, f B) =
        ∑ ν ∈ Finset.range (A.card / 2 + 1),
          ∑ B ∈ A.powersetCard ν, f B := by
    symm
    calc
      (∑ ν ∈ Finset.range (A.card / 2 + 1),
          ∑ B ∈ A.powersetCard ν, f B) =
          ∑ ν ∈ Finset.range (A.card / 2 + 1),
            ∑ B : Finset V, if B ∈ A.powersetCard ν then f B else 0 := by
        apply Finset.sum_congr rfl
        intro ν _
        exact hfilter _
      _ = ∑ B : Finset V, ∑ ν ∈ Finset.range (A.card / 2 + 1),
          if B ∈ A.powersetCard ν then f B else 0 :=
        Finset.sum_comm
      _ = ∑ B : Finset V, f B := by
        apply Finset.sum_congr rfl
        intro B _
        by_cases hB : B ⊆ A ∧ 2 * B.card ≤ A.card
        · have hcard : B.card ∈ Finset.range (A.card / 2 + 1) := by
            simp only [Finset.mem_range]
            have hc := hB.2
            omega
          simp [Finset.mem_powersetCard, hB.1, hcard]
        · simp [hf0 B hB]
  calc
    (∫ p, partNorm A (cellVec A p) Ψ ∂labelMeasure V) =
        ∑ B : Finset V, f B := by
      change
        (∫ p : Dir × Finset V, partNorm A (cellVec A p) Ψ
          ∂(dirMeasure.prod Measure.count)) = _
      rw [integral_prod_symm _ (integrable_partNorm_cellVec A Ψ).2,
        integral_count]
    _ = ∑ ν ∈ Finset.range (A.card / 2 + 1),
        ∑ B ∈ A.powersetCard ν, f B := hsplit
    _ = ∑ ν ∈ Finset.range (A.card / 2 + 1),
        quad (spinProj A (A.card - 2 * ν)) Ψ := by
      apply Finset.sum_congr rfl
      intro ν hν
      have hν' : 2 * ν ≤ A.card := by
        have hv := Finset.mem_range.mp hν
        omega
      exact oneCell_sector_integral A ν hν' Ψ

/-- **Lemma 3.1.** The vectors `b_{χ,B}` give a resolution of the identity. -/
theorem lemma_3_1_resolution (A : Finset V) (Ψ : Cfg V → ℂ) :
    ∫ p, partNorm A (cellVec A p) Ψ ∂labelMeasure V = sqn Ψ := by
  calc
    ∫ p, partNorm A (cellVec A p) Ψ ∂labelMeasure V =
        ∑ ν ∈ Finset.range (A.card / 2 + 1),
          quad (spinProj A (A.card - 2 * ν)) Ψ :=
      oneCell_resolution_sectors A Ψ
    _ = quad
        (∑ ν ∈ Finset.range (A.card / 2 + 1),
          spinProj A (A.card - 2 * ν)) Ψ :=
      (oneCell_quad_sum (Finset.range (A.card / 2 + 1))
        (fun ν => spinProj A (A.card - 2 * ν)) Ψ).symm
    _ = sqn Ψ := by
      rw [(spinProj_facts A).2.2.2]
      exact oneCell_quad_one Ψ

private lemma oneCell_dot_adjoint (M : Op V)
    (u v : Cfg V → ℂ) :
    star u ⬝ᵥ (star M) *ᵥ v = star (M *ᵥ u) ⬝ᵥ v := by
  classical
  change
    (∑ σ : Cfg V, conj (u σ) *
      ∑ τ : Cfg V, conj (M τ σ) * v τ) =
    ∑ τ : Cfg V, conj (∑ σ : Cfg V, M τ σ * u σ) * v τ
  simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.sum_congr rfl
  intro σ _
  ring

private lemma oneCell_quad_projection_nonneg (P : Op V)
    (hP : IsSelfAdjoint P) (hPP : P * P = P)
    (Ψ : Cfg V → ℂ) :
    0 ≤ quad P Ψ := by
  have hstar : star P = P := hP
  have hassoc :
      (star P * P) *ᵥ Ψ = (star P) *ᵥ (P *ᵥ Ψ) := by
    simp only [Matrix.mulVec_mulVec]
  have hq : quad P Ψ = sqn (P *ᵥ Ψ) := by
    calc
      quad P Ψ = quad (star P * P) Ψ := by
        rw [hstar, hPP]
      _ = sqn (P *ᵥ Ψ) := by
        unfold quad
        rw [hassoc, oneCell_dot_adjoint]
        simpa only [quad, Matrix.one_mulVec] using
          oneCell_quad_one (P *ᵥ Ψ)
  rw [hq]
  exact Finset.sum_nonneg fun τ _ => sq_nonneg ‖(P *ᵥ Ψ) τ‖

private lemma oneCell_sum_by_card (A : Finset V)
    (f : Finset V → ℝ)
    (hf0 : ∀ B, ¬ (B ⊆ A ∧ 2 * B.card ≤ A.card) → f B = 0) :
    (∑ B : Finset V, f B) =
      ∑ ν ∈ Finset.range (A.card / 2 + 1),
        ∑ B ∈ A.powersetCard ν, f B := by
  classical
  have hfilter (s : Finset (Finset V)) :
      (∑ B ∈ s, f B) =
        ∑ B : Finset V, if B ∈ s then f B else 0 := by
    calc
      (∑ B ∈ s, f B) =
          ∑ B ∈ s, if B ∈ s then f B else 0 := by
        apply Finset.sum_congr rfl
        intro B hB
        exact (if_pos hB).symm
      _ = ∑ B : Finset V, if B ∈ s then f B else 0 := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro B _ hB
        exact if_neg hB
  symm
  calc
    (∑ ν ∈ Finset.range (A.card / 2 + 1),
        ∑ B ∈ A.powersetCard ν, f B) =
        ∑ ν ∈ Finset.range (A.card / 2 + 1),
          ∑ B : Finset V, if B ∈ A.powersetCard ν then f B else 0 := by
      apply Finset.sum_congr rfl
      intro ν _
      exact hfilter _
    _ = ∑ B : Finset V, ∑ ν ∈ Finset.range (A.card / 2 + 1),
        if B ∈ A.powersetCard ν then f B else 0 :=
      Finset.sum_comm
    _ = ∑ B : Finset V, f B := by
      apply Finset.sum_congr rfl
      intro B _
      by_cases hB : B ⊆ A ∧ 2 * B.card ≤ A.card
      · have hcard : B.card ∈ Finset.range (A.card / 2 + 1) := by
          simp only [Finset.mem_range]
          have hc := hB.2
          omega
        simp [Finset.mem_powersetCard, hB.1, hcard]
      · simp [hf0 B hB]

private lemma oneCell_integral_set_filter (A : Finset V)
    (Ψ : Cfg V → ℂ) (F : Finset V → Prop) [DecidablePred F] :
    (∫ p, (if F p.2 then partNorm A (cellVec A p) Ψ else 0)
      ∂labelMeasure V) =
      ∑ ν ∈ Finset.range (A.card / 2 + 1),
        ∑ B ∈ A.powersetCard ν,
          if F B then
            ∫ z, partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure
          else 0 := by
  classical
  have hset : MeasurableSet {p : Label V | F p.2} :=
    measurable_snd
      (show MeasurableSet {B : Finset V | F B} from by trivial)
  have hi :
      Integrable
        (fun p : Label V =>
          if F p.2 then partNorm A (cellVec A p) Ψ else 0)
        (labelMeasure V) := by
    refine ((integrable_partNorm_cellVec A Ψ).2.indicator hset).congr ?_
    refine ae_of_all _ fun p => ?_
    by_cases hp : F p.2 <;> simp [Set.indicator, hp]
  let f : Finset V → ℝ := fun B =>
    if F B then
      ∫ z, partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure
    else 0
  have hf0 (B : Finset V)
      (hB : ¬ (B ⊆ A ∧ 2 * B.card ≤ A.card)) : f B = 0 := by
    simp [f, cellVec, hB, partNorm]
  calc
    (∫ p, (if F p.2 then partNorm A (cellVec A p) Ψ else 0)
        ∂labelMeasure V) =
        ∑ B : Finset V, f B := by
      change
        (∫ p : Dir × Finset V,
          (if F p.2 then partNorm A (cellVec A p) Ψ else 0)
          ∂(dirMeasure.prod Measure.count)) = _
      rw [integral_prod_symm _ hi, integral_count]
      apply Finset.sum_congr rfl
      intro B _
      by_cases hF : F B <;> simp [f, hF]
    _ = ∑ ν ∈ Finset.range (A.card / 2 + 1),
        ∑ B ∈ A.powersetCard ν,
          if F B then
            ∫ z, partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure
          else 0 :=
      oneCell_sum_by_card A f hf0

private lemma oneCell_integral_card_filter (A : Finset V)
    (Ψ : Cfg V → ℂ) (F : ℕ → Prop) [DecidablePred F] :
    (∫ p, (if F p.2.card then partNorm A (cellVec A p) Ψ else 0)
      ∂labelMeasure V) =
      ∑ ν ∈ Finset.range (A.card / 2 + 1),
        if F ν then quad (spinProj A (A.card - 2 * ν)) Ψ else 0 := by
  classical
  rw [oneCell_integral_set_filter A Ψ (fun B => F B.card)]
  apply Finset.sum_congr rfl
  intro ν hν
  have hν' : 2 * ν ≤ A.card := by
    have hv := Finset.mem_range.mp hν
    omega
  calc
    (∑ B ∈ A.powersetCard ν,
        if F B.card then
          ∫ z, partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure
        else 0) =
        ∑ B ∈ A.powersetCard ν,
          if F ν then
            ∫ z, partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure
          else 0 := by
      apply Finset.sum_congr rfl
      intro B hB
      have hcard := (Finset.mem_powersetCard.mp hB).2
      simp only [hcard]
    _ = if F ν then quad (spinProj A (A.card - 2 * ν)) Ψ else 0 := by
      by_cases hF : F ν
      · simp only [if_pos hF]
        exact oneCell_sector_integral A ν hν' Ψ
      · simp only [if_neg hF, Finset.sum_const_zero]

private lemma oneCell_singlet_eigenvalue (A : Finset V)
    (ν : ℕ) (hν : 2 * ν ≤ A.card) :
    (∑ p ∈ A, ∑ q ∈ A.erase p, pairOp p q) *
        spinProj A (A.card - 2 * ν) =
      (((ν : ℝ) * ((A.card : ℝ) + 1 - ν) : ℝ) : ℂ) •
        spinProj A (A.card - 2 * ν) := by
  have hcast :
      ((A.card - 2 * ν : ℕ) : ℝ) =
        (A.card : ℝ) - 2 * (ν : ℝ) := by
    rw [Nat.cast_sub hν]
    norm_num
  rw [sum_pairOp, sub_mul, smul_mul_assoc, one_mul,
    ((spinProj_facts A).1 (A.card - 2 * ν)).2.2, ← sub_smul]
  congr 1
  rw [hcast]
  push_cast
  ring

private lemma oneCell_energy_sectors (A : Finset V)
    (Ψ : Cfg V → ℂ) :
    (∑ p ∈ A, ∑ q ∈ A.erase p, pairE p q Ψ) =
      ∑ ν ∈ Finset.range (A.card / 2 + 1),
        (ν : ℝ) * ((A.card : ℝ) + 1 - ν) *
          quad (spinProj A (A.card - 2 * ν)) Ψ := by
  have hpairs :
      quad (∑ p ∈ A, ∑ q ∈ A.erase p, pairOp p q) Ψ =
        ∑ p ∈ A, ∑ q ∈ A.erase p, pairE p q Ψ := by
    rw [oneCell_quad_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [oneCell_quad_sum]
    apply Finset.sum_congr rfl
    intro q hq
    exact (pairOp_proj (Ne.symm (Finset.mem_erase.mp hq).1)).2.2 Ψ
  calc
    (∑ p ∈ A, ∑ q ∈ A.erase p, pairE p q Ψ) =
        quad (∑ p ∈ A, ∑ q ∈ A.erase p, pairOp p q) Ψ :=
      hpairs.symm
    _ = quad
        ((∑ p ∈ A, ∑ q ∈ A.erase p, pairOp p q) *
          ∑ ν ∈ Finset.range (A.card / 2 + 1),
            spinProj A (A.card - 2 * ν)) Ψ := by
      rw [(spinProj_facts A).2.2.2, mul_one]
    _ = ∑ ν ∈ Finset.range (A.card / 2 + 1),
        quad
          ((∑ p ∈ A, ∑ q ∈ A.erase p, pairOp p q) *
            spinProj A (A.card - 2 * ν)) Ψ := by
      rw [Finset.mul_sum, oneCell_quad_sum]
    _ = ∑ ν ∈ Finset.range (A.card / 2 + 1),
        (ν : ℝ) * ((A.card : ℝ) + 1 - ν) *
          quad (spinProj A (A.card - 2 * ν)) Ψ := by
      apply Finset.sum_congr rfl
      intro ν hν
      have hν' : 2 * ν ≤ A.card := by
        have hv := Finset.mem_range.mp hν
        omega
      rw [oneCell_singlet_eigenvalue A ν hν', oneCell_quad_real_smul]

private lemma oneCell_many_flips_scaled (A : Finset V)
    (hA : 0 < A.card) (Ψ : Cfg V → ℂ) :
    (A.card : ℝ) ^ 2 *
        (∫ p, (if A.card < 16 * p.2.card then
          partNorm A (cellVec A p) Ψ else 0) ∂labelMeasure V) ≤
      32 * ∑ p ∈ A, ∑ q ∈ A.erase p, pairE p q Ψ := by
  have hbound (ν : ℕ) (hν : ν ∈ Finset.range (A.card / 2 + 1)) :
      (A.card : ℝ) ^ 2 *
          (if A.card < 16 * ν then
            quad (spinProj A (A.card - 2 * ν)) Ψ else 0) ≤
        32 * ((ν : ℝ) * ((A.card : ℝ) + 1 - ν) *
          quad (spinProj A (A.card - 2 * ν)) Ψ) := by
    have hνn : 2 * ν ≤ A.card := by
      have hv := Finset.mem_range.mp hν
      omega
    have hνR : 2 * (ν : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast hνn
    have hn0 : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
    have hv0 : 0 ≤ (ν : ℝ) := Nat.cast_nonneg _
    have hq : 0 ≤ quad (spinProj A (A.card - 2 * ν)) Ψ :=
      oneCell_quad_projection_nonneg
        (spinProj A (A.card - 2 * ν))
        ((spinProj_facts A).1 (A.card - 2 * ν)).1
        ((spinProj_facts A).1 (A.card - 2 * ν)).2.1 Ψ
    have hc : 0 ≤ (ν : ℝ) * ((A.card : ℝ) + 1 - ν) :=
      mul_nonneg hv0 (by linarith)
    by_cases hh : A.card < 16 * ν
    · simp only [if_pos hh]
      have hhR : (A.card : ℝ) < 16 * (ν : ℝ) := by
        exact_mod_cast hh
      have hm1 :
          (A.card : ℝ) ^ 2 ≤ 16 * (ν : ℝ) * (A.card : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right (le_of_lt hhR) hn0
        nlinarith
      have hm2 := mul_nonneg hv0 (sub_nonneg.mpr hνR)
      have hcoeff :
          (A.card : ℝ) ^ 2 ≤
            32 * ((ν : ℝ) * ((A.card : ℝ) + 1 - ν)) := by
        nlinarith
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right hcoeff hq
    · simp only [if_neg hh, mul_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg hc hq)
  rw [oneCell_integral_card_filter A Ψ (fun ν => A.card < 16 * ν)]
  calc
    (A.card : ℝ) ^ 2 *
        (∑ ν ∈ Finset.range (A.card / 2 + 1),
          if A.card < 16 * ν then
            quad (spinProj A (A.card - 2 * ν)) Ψ else 0) =
        ∑ ν ∈ Finset.range (A.card / 2 + 1),
          (A.card : ℝ) ^ 2 *
            (if A.card < 16 * ν then
              quad (spinProj A (A.card - 2 * ν)) Ψ else 0) := by
      rw [Finset.mul_sum]
    _ ≤ ∑ ν ∈ Finset.range (A.card / 2 + 1),
        32 * ((ν : ℝ) * ((A.card : ℝ) + 1 - ν) *
          quad (spinProj A (A.card - 2 * ν)) Ψ) :=
      Finset.sum_le_sum hbound
    _ = 32 *
        ∑ ν ∈ Finset.range (A.card / 2 + 1),
          (ν : ℝ) * ((A.card : ℝ) + 1 - ν) *
            quad (spinProj A (A.card - 2 * ν)) Ψ := by
      rw [Finset.mul_sum]
    _ = 32 * ∑ p ∈ A, ∑ q ∈ A.erase p, pairE p q Ψ := by
      rw [oneCell_energy_sectors A Ψ]

/-- Many flipped spins cost many singlets. -/
theorem many_flips (A : Finset V) (Ψ : Cfg V → ℂ) :
    ∫ p, (if A.card < 16 * p.2.card then partNorm A (cellVec A p) Ψ else 0) ∂labelMeasure V ≤
      32 / (A.card : ℝ) ^ 2 * ∑ p ∈ A, ∑ q ∈ A.erase p, pairE p q Ψ := by
  classical
  by_cases hA : A.card = 0
  · have hA' : A = ∅ := Finset.card_eq_zero.mp hA
    subst A
    have hz :
        (fun p : Label V =>
          if (∅ : Finset V).card < 16 * p.2.card then
            partNorm ∅ (cellVec ∅ p) Ψ else 0) =
          (fun _ : Label V => (0 : ℝ)) := by
      funext p
      by_cases hB : p.2 = ∅
      · simp [hB]
      · simp [cellVec, hB, partNorm]
    rw [hz]
    simp
  · have hn : 0 < (A.card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hA
    have hn2 : 0 < (A.card : ℝ) ^ 2 := pow_pos hn _
    rw [div_mul_eq_mul_div, le_div_iff₀ hn2]
    simpa only [mul_comm] using
      oneCell_many_flips_scaled A (Nat.pos_of_ne_zero hA) Ψ

private lemma oneCell_partNorm_nonneg (A : Finset V)
    (ρ Ψ : Cfg V → ℂ) :
    0 ≤ partNorm A ρ Ψ := by
  classical
  unfold partNorm
  refine Finset.sum_nonneg fun τ _ => ?_
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

private lemma oneCell_partNorm_smul (A : Finset V)
    (c : ℂ) (ρ Ψ : Cfg V → ℂ) :
    partNorm A (c • ρ) Ψ = ‖c‖ ^ 2 * partNorm A ρ Ψ := by
  classical
  have hinner (τ : Cfg V) :
      (∑ σ : Cfg V,
        if ∀ y, y ∉ A → σ y = τ y then
          conj ((c • ρ) σ) * Ψ σ else 0) =
      conj c * ∑ σ : Cfg V,
        if ∀ y, y ∉ A → σ y = τ y then
          conj (ρ σ) * Ψ σ else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases hσ : ∀ y, y ∉ A → σ y = τ y
    · simp only [if_pos hσ, Pi.smul_apply, smul_eq_mul, map_mul]
      ring
    · simp only [if_neg hσ, mul_zero]
  unfold partNorm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  by_cases hτ : ∀ y ∈ A, τ y = 0
  · simp only [if_pos hτ, hinner τ, norm_mul, Complex.norm_conj, mul_pow]
  · simp only [if_neg hτ, mul_zero]

private lemma oneCell_siteOp_smul (y : V) (c : ℂ)
    (m : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp y (c • m) = c • siteOp y m := by
  classical
  ext σ τ
  by_cases h : ∀ x, x ≠ y → σ x = τ x <;>
    simp [siteOp, h, smul_eq_mul]

private lemma oneCell_siteOp_one (y : V) :
    siteOp y (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 : Op V) := by
  classical
  apply Matrix.ext
  intro σ τ
  by_cases hστ : σ = τ
  · subst τ
    simp [siteOp, Matrix.one_apply]
  · by_cases h : ∀ x, x ≠ y → σ x = τ x
    · have hy : σ y ≠ τ y := by
        intro hval
        apply hστ
        funext x
        by_cases hx : x = y
        · simpa only [hx] using hval
        · exact h x hx
      simp [siteOp, Matrix.one_apply, h, hστ, hy]
    · simp [siteOp, Matrix.one_apply, h, hστ]

private lemma oneCell_local_casimir (y : V) :
    (∑ a : Fin 3,
      siteOp y ((1 / 2 : ℂ) • sigma a) *
        siteOp y ((1 / 2 : ℂ) • sigma a)) =
      (3 / 4 : ℂ) • (1 : Op V) := by
  have hsquare (a : Fin 3) :
      ((1 / 2 : ℂ) • sigma a) * ((1 / 2 : ℂ) • sigma a) =
        (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    fin_cases a <;>
      apply Matrix.ext <;>
      intro i j <;>
      fin_cases i <;>
      fin_cases j <;>
      apply Complex.ext <;>
      norm_num [sigma, Matrix.mul_apply, Fin.sum_univ_two,
        smul_eq_mul, Complex.mul_re, Complex.mul_im]
  simp_rw [siteOp_mul, hsquare, oneCell_siteOp_smul, oneCell_siteOp_one]
  rw [Fin.sum_univ_three, ← add_smul, ← add_smul]
  norm_num

private lemma oneCell_spin_site_casimir (A : Finset V) (y : V)
    (hy : y ∈ A) :
    (∑ a : Fin 3, spinA A a * siteOp y ((1 / 2 : ℂ) • sigma a)) =
      (((((A.card : ℝ) + 2) / 4 : ℝ) : ℂ) • (1 : Op V)) -
        ∑ q ∈ A.erase y, pairOp y q := by
  classical
  have hspin (a : Fin 3) :
      spinA A a =
        siteOp y ((1 / 2 : ℂ) • sigma a) + spinA (A.erase y) a := by
    calc
      spinA A a = spinA (insert y (A.erase y)) a := by
        rw [Finset.insert_erase hy]
      _ = siteOp y ((1 / 2 : ℂ) • sigma a) + spinA (A.erase y) a := by
        simp only [spinA, Finset.sum_insert (Finset.notMem_erase y A)]
  have hcross :
      (∑ a : Fin 3,
        spinA (A.erase y) a * siteOp y ((1 / 2 : ℂ) • sigma a)) =
      ∑ a : Fin 3, spinA {y} a * spinA (A.erase y) a := by
    apply Finset.sum_congr rfl
    intro a _
    have hd : Disjoint (A.erase y) ({y} : Finset V) := by simp
    simpa only [spinA, Finset.sum_singleton] using
      (spinA_commute_of_disjoint hd a a).eq
  have hpairs := sum_pairOp_site (A.erase y) y (Finset.notMem_erase y A)
  have hn : 1 ≤ A.card := by
    have := Finset.card_pos.mpr ⟨y, hy⟩
    omega
  have hcard :
      ((A.erase y).card : ℂ) = (A.card : ℂ) - 1 := by
    rw [Finset.card_erase_of_mem hy, Nat.cast_sub hn, Nat.cast_one]
  have hcoeff :
      (((((A.card : ℝ) + 2) / 4 : ℝ) : ℂ)) =
        (3 / 4 : ℂ) + ((A.card : ℂ) - 1) / 4 := by
    push_cast
    ring
  calc
    (∑ a : Fin 3, spinA A a * siteOp y ((1 / 2 : ℂ) • sigma a)) =
        (∑ a : Fin 3,
          siteOp y ((1 / 2 : ℂ) • sigma a) *
            siteOp y ((1 / 2 : ℂ) • sigma a)) +
        ∑ a : Fin 3,
          spinA (A.erase y) a * siteOp y ((1 / 2 : ℂ) • sigma a) := by
      simp_rw [hspin, add_mul]
      rw [Finset.sum_add_distrib]
    _ = (3 / 4 : ℂ) • (1 : Op V) +
        ∑ a : Fin 3, spinA {y} a * spinA (A.erase y) a := by
      rw [oneCell_local_casimir, hcross]
    _ = (((((A.card : ℝ) + 2) / 4 : ℝ) : ℂ) • (1 : Op V)) -
        ∑ q ∈ A.erase y, pairOp y q := by
      rw [hpairs, hcard, hcoeff, add_smul]
      abel

/-- The projection onto the product vector `χ_B` on the sites `A`. -/
private def oneCellQ (A : Finset V) (ρ : Cfg V → ℂ) : Op V :=
  Matrix.of fun σ τ => if ∀ y, y ∉ A → σ y = τ y then ρ σ * conj (ρ τ) else 0

private lemma oneCell_sum_rep (A : Finset V) (F : Cfg V → ℂ) :
    ∑ σ, F σ = ∑ τ : Cfg V, if ∀ y ∈ A, τ y = 0 then
      ∑ σ : Cfg V, (if ∀ y, y ∉ A → σ y = τ y then F σ else 0) else 0 := by
  have h1 : ∀ σ τ : Cfg V,
      (if ∀ y ∈ A, τ y = 0 then
        (if ∀ y, y ∉ A → σ y = τ y then F σ else 0) else 0) =
      if τ = (fun y => if y ∈ A then 0 else σ y) then F σ else 0 := by
    intro σ τ
    rw [← ite_and]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · funext y
      by_cases hy : y ∈ A
      · simp [hy, h.1 y hy]
      · simp [hy, h.2 y hy]
    · subst h
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩ <;> simp [hy]
  have h2 : ∀ τ : Cfg V,
      (if ∀ y ∈ A, τ y = 0 then
        ∑ σ : Cfg V, (if ∀ y, y ∉ A → σ y = τ y then F σ else 0) else 0) =
      ∑ σ : Cfg V, if τ = (fun y => if y ∈ A then 0 else σ y) then F σ else 0 := by
    intro τ
    simp only [← h1]
    by_cases hτ : ∀ y ∈ A, τ y = 0
    · simp only [ite_eq_left hτ]
    · simp only [ite_eq_right hτ, Finset.sum_const_zero]
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]

private lemma oneCell_partNorm_eq_quad (A : Finset V) (ρ Φ : Cfg V → ℂ) :
    partNorm A ρ Φ = quad (oneCellQ A ρ) Φ := by
  let aa : Cfg V → ℂ := fun τ =>
    ∑ σ : Cfg V, if ∀ y, y ∉ A → σ y = τ y then conj (ρ σ) * Φ σ else 0
  have haa : ∀ σ τ : Cfg V, (∀ y, y ∉ A → σ y = τ y) → aa σ = aa τ := by
    intro σ τ h
    refine Finset.sum_congr rfl fun κ _ => if_congr ?_ rfl rfl
    exact ⟨fun h' y hy => (h' y hy).trans (h y hy),
      fun h' y hy => (h' y hy).trans (h y hy).symm⟩
  have h1 : star Φ ⬝ᵥ oneCellQ A ρ *ᵥ Φ = ∑ σ, conj (conj (ρ σ) * Φ σ) * aa σ := by
    change ∑ σ, conj (Φ σ) * ∑ τ, oneCellQ A ρ σ τ * Φ τ = _
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [aa, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [oneCellQ, Matrix.of_apply]
    by_cases h : ∀ y, y ∉ A → σ y = τ y
    · rw [ite_eq_left h, ite_eq_left (fun y hy => (h y hy).symm), map_mul, Complex.conj_conj]
      ring
    · rw [ite_eq_right h, ite_eq_right (fun h' => h fun y hy => (h' y hy).symm)]
      ring
  have h2 : star Φ ⬝ᵥ oneCellQ A ρ *ᵥ Φ =
      ∑ τ : Cfg V, if ∀ y ∈ A, τ y = 0 then conj (aa τ) * aa τ else 0 := by
    rw [h1, oneCell_sum_rep A]
    refine Finset.sum_congr rfl fun τ _ => if_congr Iff.rfl ?_ rfl
    have h3 : conj (aa τ) = ∑ σ : Cfg V,
        if ∀ y, y ∉ A → σ y = τ y then conj (conj (ρ σ) * Φ σ) else 0 := by
      simp only [aa, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs
      · rfl
      · exact map_zero _
    rw [h3, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : ∀ y, y ∉ A → σ y = τ y
    · rw [ite_eq_left h, ite_eq_left h, haa σ τ h]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  unfold quad partNorm
  rw [h2, Complex.re_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases h : ∀ y ∈ A, τ y = 0
  · rw [ite_eq_left h, ite_eq_left h]
    exact (oneCell_conj_mul_re (aa τ)).symm
  · rw [ite_eq_right h, ite_eq_right h, Complex.zero_re]

private lemma oneCell_partNorm_adjoint (A : Finset V) (P : Op V)
    (hP : IsSelfAdjoint P)
    (hloc : ∀ σ κ : Cfg V, (¬ ∀ y, y ∉ A → σ y = κ y) → P σ κ = 0)
    (ρ Ψ : Cfg V → ℂ) :
    partNorm A (P *ᵥ ρ) Ψ = partNorm A ρ (P *ᵥ Ψ) := by
  have hinner (τ : Cfg V) :
      (∑ σ : Cfg V, if ∀ y, y ∉ A → σ y = τ y then conj ((P *ᵥ ρ) σ) * Ψ σ else 0) =
      ∑ κ : Cfg V, if ∀ y, y ∉ A → κ y = τ y then conj (ρ κ) * (P *ᵥ Ψ) κ else 0 := by
    have h1 : ∀ σ : Cfg V,
        (if ∀ y, y ∉ A → σ y = τ y then conj ((P *ᵥ ρ) σ) * Ψ σ else 0) =
        ∑ κ : Cfg V, if ∀ y, y ∉ A → σ y = τ y then conj (P σ κ * ρ κ) * Ψ σ else 0 := by
      intro σ
      by_cases h : ∀ y, y ∉ A → σ y = τ y
      · simp only [ite_eq_left h]
        rw [← Finset.sum_mul, ← map_sum]
        rfl
      · simp only [ite_eq_right h, Finset.sum_const_zero]
    have h2 : ∀ κ : Cfg V,
        (if ∀ y, y ∉ A → κ y = τ y then conj (ρ κ) * (P *ᵥ Ψ) κ else 0) =
        ∑ σ : Cfg V, if ∀ y, y ∉ A → κ y = τ y then conj (ρ κ) * (P κ σ * Ψ σ) else 0 := by
      intro κ
      by_cases h : ∀ y, y ∉ A → κ y = τ y
      · simp only [ite_eq_left h]
        rw [← Finset.mul_sum]
        rfl
      · simp only [ite_eq_right h, Finset.sum_const_zero]
    simp only [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun σ _ => ?_
    have hs : conj (P σ κ) = P κ σ := congrFun (congrFun hP.star_eq κ) σ
    by_cases h : ∀ y, y ∉ A → σ y = κ y
    · refine if_congr ⟨fun h' y hy => (h y hy).symm.trans (h' y hy),
        fun h' y hy => (h y hy).trans (h' y hy)⟩ ?_ rfl
      rw [map_mul, hs]
      ring
    · have h0 : P κ σ = 0 := by rw [← hs, hloc σ κ h, map_zero]
      rw [hloc σ κ h, h0]
      simp
  unfold partNorm
  simp only [hinner]

private lemma oneCell_spinProj_local (A : Finset V) (k : ℕ) (σ κ : Cfg V)
    (h : ¬ ∀ y, y ∉ A → σ y = κ y) : spinProj A k σ κ = 0 := by
  push Not at h
  obtain ⟨x, hx, hne⟩ := h
  let dd : Cfg V → ℂ := fun τ => if τ x = σ x then 1 else 0
  let mm : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i => if i = σ x then 1 else 0
  have hE : siteOp x mm = Matrix.diagonal dd := by
    ext τ τ'
    by_cases hτ : τ = τ'
    · subst hτ
      simp [siteOp, mm, dd]
    · rw [Matrix.diagonal_apply_ne _ hτ]
      simp only [siteOp, Matrix.of_apply]
      split_ifs with h'
      · refine Matrix.diagonal_apply_ne _ fun hv => hτ ?_
        funext y
        by_cases hy : y = x
        · rw [hy, hv]
        · exact h' y hy
      · rfl
  have hS (a : Fin 3) : Commute (spinA A a) (siteOp x mm) :=
    Commute.sum_left _ _ _ fun y hy =>
      siteOp_commute (ne_of_mem_of_not_mem hy hx) _ _
  have hT : Commute (totSq A) (siteOp x mm) :=
    Commute.sum_left _ _ _ fun a _ => (hS a).mul_left (hS a)
  have hc := congrFun (congrFun (spinProj_commute A k _ hT).eq σ) κ
  rw [hE, Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
  have h1 : dd σ = 1 := by simp [dd]
  have h2 : dd κ = 0 := by simp [dd, Ne.symm hne]
  rw [h1, h2, mul_zero, one_mul] at hc
  exact hc.symm

private lemma oneCell_quad_mulVec (P M : Op V) (hP : IsSelfAdjoint P) (Ψ : Cfg V → ℂ) :
    quad M (P *ᵥ Ψ) = quad (P * M * P) Ψ := by
  unfold quad
  rw [← oneCell_dot_adjoint, hP.star_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private lemma oneCell_siteOp_mul_apply (x : V) (m : Matrix (Fin 2) (Fin 2) ℂ) (M : Op V)
    (σ τ : Cfg V) :
    (siteOp x m * M) σ τ = ∑ i, m (σ x) i * M (Function.update σ x i) τ := by
  rw [Matrix.mul_apply]
  symm
  refine Finset.sum_of_injOn (fun i => Function.update σ x i) ?_ ?_ ?_ ?_
  · intro i _ i' _ h
    simpa using congrFun h x
  · exact fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  · intro κ _ hκ
    have h : ¬ ∀ y, y ≠ x → σ y = κ y := by
      intro h
      refine hκ ⟨κ x, Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
      funext y
      by_cases hy : y = x
      · subst hy
        simp
      · simp [hy, h y hy]
    simp only [siteOp, Matrix.of_apply, ite_eq_right h, zero_mul]
  · intro i _
    have h : ∀ y, y ≠ x → σ y = Function.update σ x i y := by
      intro y hy
      simp [hy]
    simp only [siteOp, Matrix.of_apply, ite_eq_left h, Function.update_self]

/-- The projection onto the flipped spin. -/
private def oneCellFlip (χ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec (perp χ) (star (perp χ))

private lemma oneCell_unit (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) :
    conj (χ 0) * χ 0 + conj (χ 1) * χ 1 = 1 := by
  have h := hχ
  simp only [ip, dotProduct, Fin.sum_univ_two] at h
  exact h

private lemma oneCell_flip_mul_Q (A B : Finset V) (y : V) (hy : y ∈ A)
    (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) :
    siteOp y (oneCellFlip χ) * oneCellQ A (prodVec A χ B) =
      if y ∈ B then oneCellQ A (prodVec A χ B) else 0 := by
  have hu := oneCell_unit χ hχ
  have hrho (κ : Cfg V) : prodVec A χ B κ =
      flipVec χ B y (κ y) * ∏ z ∈ A.erase y, flipVec χ B z (κ z) :=
    (Finset.mul_prod_erase A (fun z => flipVec χ B z (κ z)) hy).symm
  have hupd (σ : Cfg V) (i : Fin 2) : prodVec A χ B (Function.update σ y i) =
      flipVec χ B y i * ∏ z ∈ A.erase y, flipVec χ B z (σ z) := by
    rw [hrho, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun z hz => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]
  have p0 : perp χ 0 = -conj (χ 1) := rfl
  have p1 : perp χ 1 = conj (χ 0) := rfl
  ext σ τ
  rw [oneCell_siteOp_mul_apply]
  have hcond (i : Fin 2) :
      (∀ z, z ∉ A → Function.update σ y i z = τ z) ↔ ∀ z, z ∉ A → σ z = τ z := by
    refine forall₂_congr fun z hz => ?_
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hy hz).symm]
  have hent (i : Fin 2) : oneCellQ A (prodVec A χ B) (Function.update σ y i) τ =
      if ∀ z, z ∉ A → σ z = τ z then
        flipVec χ B y i * (∏ z ∈ A.erase y, flipVec χ B z (σ z)) *
          conj (prodVec A χ B τ) else 0 := by
    simp only [oneCellQ, Matrix.of_apply, hupd]
    exact if_congr (hcond i) rfl rfl
  have hm (i j : Fin 2) : oneCellFlip χ i j = perp χ i * conj (perp χ j) := rfl
  simp only [hent, hm]
  by_cases hB : y ∈ B
  · have hf : flipVec χ B y = perp χ := ite_eq_left hB
    rw [ite_eq_left hB]
    simp only [oneCellQ, Matrix.of_apply]
    by_cases h : ∀ z, z ∉ A → σ z = τ z
    · simp only [ite_eq_left h]
      rw [hrho σ, hf, Fin.sum_univ_two, p0, p1, map_neg, Complex.conj_conj, Complex.conj_conj]
      linear_combination (perp χ (σ y) * (∏ z ∈ A.erase y, flipVec χ B z (σ z)) *
          conj (prodVec A χ B τ)) * hu
    · simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero]
  · have hf : flipVec χ B y = χ := ite_eq_right hB
    rw [ite_eq_right hB, Matrix.zero_apply]
    by_cases h : ∀ z, z ∉ A → σ z = τ z
    · simp only [ite_eq_left h]
      rw [hf, Fin.sum_univ_two, p0, p1, map_neg, Complex.conj_conj, Complex.conj_conj]
      ring
    · simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero]

private lemma oneCell_weightProj_eq (A : Finset V) (χ : Fin 2 → ℂ) (ν : ℕ) :
    weightProj A χ ν = ∑ B ∈ A.powersetCard ν, oneCellQ A (prodVec A χ B) := by
  ext σ τ
  rw [Matrix.sum_apply]
  simp only [weightProj, oneCellQ, Matrix.of_apply]
  by_cases h : ∀ y, y ∉ A → σ y = τ y
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h, Finset.sum_const_zero]

private lemma oneCell_Q_star (A : Finset V) (ρ : Cfg V → ℂ) :
    star (oneCellQ A ρ) = oneCellQ A ρ := by
  ext σ τ
  rw [Matrix.star_apply]
  simp only [oneCellQ, Matrix.of_apply]
  by_cases h : ∀ y, y ∉ A → σ y = τ y
  · rw [ite_eq_left h, ite_eq_left (fun y hy => (h y hy).symm)]
    change conj (ρ τ * conj (ρ σ)) = _
    rw [map_mul, Complex.conj_conj, mul_comm]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h fun y hy => (h' y hy).symm), star_zero]

private lemma oneCell_flip_star (χ : Fin 2 → ℂ) : star (oneCellFlip χ) = oneCellFlip χ := by
  ext i j
  change conj (perp χ j * conj (perp χ i)) = perp χ i * conj (perp χ j)
  rw [map_mul, Complex.conj_conj, mul_comm]

private lemma oneCell_flip_mul_weight (A : Finset V) (y : V) (hy : y ∈ A)
    (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) (ν : ℕ) :
    siteOp y (oneCellFlip χ) * weightProj A χ ν =
      ∑ B ∈ A.powersetCard ν, if y ∈ B then oneCellQ A (prodVec A χ B) else 0 := by
  rw [oneCell_weightProj_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ => oneCell_flip_mul_Q A B y hy χ hχ

private lemma oneCell_flip_weight_sandwich (A : Finset V) (y : V) (hy : y ∈ A)
    (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) (ν : ℕ) :
    siteOp y (oneCellFlip χ) * weightProj A χ ν =
      weightProj A χ ν * siteOp y (oneCellFlip χ) * weightProj A χ ν := by
  have hW := (weightProj_facts A χ hχ ν).1.star_eq
  have h1 := congrArg star (oneCell_flip_mul_weight A y hy χ hχ ν)
  have h2 : star (∑ B ∈ A.powersetCard ν,
      if y ∈ B then oneCellQ A (prodVec A χ B) else 0) =
      ∑ B ∈ A.powersetCard ν, if y ∈ B then oneCellQ A (prodVec A χ B) else 0 := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    split_ifs
    · exact oneCell_Q_star A _
    · exact star_zero _
  rw [h2, ← oneCell_flip_mul_weight A y hy χ hχ ν, star_mul, hW, siteOp_star,
    oneCell_flip_star] at h1
  rw [h1, mul_assoc, (weightProj_facts A χ hχ ν).2.1]

private lemma oneCell_flip_matrix (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) :
    oneCellFlip χ = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      ∑ a, (nvec χ a : ℂ) • ((1 / 2 : ℂ) • sigma a) := by
  have hu := congrArg Complex.re (oneCell_unit χ hχ)
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.one_re] at hu
  have n0 : nvec χ 0 = 2 * ((χ 0).re * (χ 1).re + (χ 0).im * (χ 1).im) := by
    simp [nvec, sigma, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  have n1 : nvec χ 1 = 2 * ((χ 0).re * (χ 1).im - (χ 0).im * (χ 1).re) := by
    simp [nvec, sigma, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  have n2 : nvec χ 2 = (χ 0).re * (χ 0).re + (χ 0).im * (χ 0).im -
      (χ 1).re * (χ 1).re - (χ 1).im * (χ 1).im := by
    simp [nvec, sigma, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  have hm (i j : Fin 2) : oneCellFlip χ i j = perp χ i * conj (perp χ j) := rfl
  ext i j
  rw [hm, Matrix.sub_apply, Matrix.sum_apply, Fin.sum_univ_three, n0, n1, n2]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [perp, sigma, Matrix.one_apply] <;> first | ring1 | linear_combination (1 / 2 : ℝ) * hu

private lemma oneCell_siteOp_flip (y : V) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) :
    siteOp y (oneCellFlip χ) = (1 / 2 : ℂ) • (1 : Op V) -
      ∑ a, (nvec χ a : ℂ) • siteOp y ((1 / 2 : ℂ) • sigma a) := by
  rw [oneCell_flip_matrix χ hχ, ← oneCell_siteOp_one y]
  ext σ τ
  rw [Matrix.sub_apply, Matrix.sum_apply]
  simp only [siteOp, Matrix.of_apply, Matrix.smul_apply]
  by_cases h : ∀ x, x ≠ y → σ x = τ x
  · simp only [ite_eq_left h]
    rw [Matrix.sub_apply, Matrix.sum_apply]
    rfl
  · simp only [ite_eq_right h, smul_zero, Finset.sum_const_zero, sub_zero]

private lemma oneCell_spinA_vector (A : Finset V) : IsVectorOp A (spinA A) := by
  intro a
  refine ⟨Commute.refl _, spinA_comm A a, ?_⟩
  have h := spinA_comm A (a + 2)
  have e1 : a + 2 + 1 = a := (by decide : ∀ b : Fin 3, b + 2 + 1 = b) a
  have e2 : a + 2 + 2 = a + 1 := (by decide : ∀ b : Fin 3, b + 2 + 2 = b + 1) a
  rw [e1, e2] at h
  rw [neg_smul, ← h, neg_sub]

private lemma oneCell_site_vector (A : Finset V) (y : V) (hy : y ∈ A) :
    IsVectorOp A fun a => siteOp y ((1 / 2 : ℂ) • sigma a) := by
  have hK (a : Fin 3) : siteOp y ((1 / 2 : ℂ) • sigma a) = spinA {y} a := by
    rw [spinA, Finset.sum_singleton]
  have hspin (a : Fin 3) : spinA A a = spinA {y} a + spinA (A.erase y) a := by
    rw [← hK]
    exact (Finset.add_sum_erase A (fun x => siteOp x ((1 / 2 : ℂ) • sigma a)) hy).symm
  have hd : Disjoint (A.erase y) ({y} : Finset V) := by simp
  intro a
  simp only [hK]
  obtain ⟨h1, h2, h3⟩ := oneCell_spinA_vector ({y} : Finset V) a
  have hc (b : Fin 3) := (spinA_commute_of_disjoint hd a b).eq
  refine ⟨?_, ?_, ?_⟩
  · rw [hspin a]
    exact h1.add_left (hc a)
  · rw [← h2, hspin a, add_mul, mul_add, hc (a + 1)]
    abel
  · rw [← h3, hspin a, add_mul, mul_add, hc (a + 2)]
    abel

private lemma oneCell_vector_dot_commute (A : Finset V) (K : Fin 3 → Op V)
    (hK : IsVectorOp A K) (b : Fin 3) :
    Commute (spinA A b) (∑ a, spinA A a * K a) := by
  have hsum (F : Fin 3 → Op V) : ∑ a, F a = F b + F (b + 1) + F (b + 2) := by
    rw [Fin.sum_univ_three]
    fin_cases b
    · rfl
    · change F 0 + F 1 + F 2 = F 1 + F 2 + F 0
      abel
    · change F 0 + F 1 + F 2 = F 2 + F 0 + F 1
      abel
  obtain ⟨_, s1, s2⟩ := oneCell_spinA_vector A b
  obtain ⟨k0, k1, k2⟩ := hK b
  have k0' : spinA A b * K b - K b * spinA A b = 0 := sub_eq_zero.2 k0.eq
  rw [hsum]
  refine sub_eq_zero.1 ?_
  have hleib (X Y : Op V) : spinA A b * (X * Y) - X * Y * spinA A b =
      (spinA A b * X - X * spinA A b) * Y + X * (spinA A b * Y - Y * spinA A b) := by
    noncomm_ring
  calc
    spinA A b * (spinA A b * K b + spinA A (b + 1) * K (b + 1) + spinA A (b + 2) * K (b + 2)) -
        (spinA A b * K b + spinA A (b + 1) * K (b + 1) + spinA A (b + 2) * K (b + 2)) * spinA A b =
        (spinA A b * (spinA A b * K b) - spinA A b * K b * spinA A b) +
        (spinA A b * (spinA A (b + 1) * K (b + 1)) - spinA A (b + 1) * K (b + 1) * spinA A b) +
        (spinA A b * (spinA A (b + 2) * K (b + 2)) - spinA A (b + 2) * K (b + 2) * spinA A b) := by
      noncomm_ring
    _ = 0 := by
      rw [hleib, hleib, hleib, k0', k1, k2, s1, s2, sub_self]
      simp only [zero_mul, mul_zero, smul_mul_assoc, mul_smul_comm]
      module

private lemma oneCell_weight_sandwich (A : Finset V) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1)
    (ν : ℕ) (hν : ν ≤ A.card) (C : Op V) (hC : ∀ b, Commute (spinA A b) C) :
    weightProj A χ ν * C * weightProj A χ ν = C * weightProj A χ ν := by
  let S : Op V := ∑ a, (nvec χ a : ℂ) • spinA A a
  have hSC : S * C = C * S :=
    (Commute.sum_left _ _ _ fun a _ => (hC a).smul_left (nvec χ a : ℂ)).eq
  have hSW (μ : ℕ) : S * weightProj A χ μ = ((A.card : ℂ) / 2 - μ) • weightProj A χ μ :=
    (weightProj_facts A χ hχ μ).2.2.1
  have hSs : star S = S := by
    simp only [S, star_sum, star_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(spinA_isSelfAdjoint A a).star_eq]
    congr 1
    exact Complex.conj_ofReal _
  have hWS (μ : ℕ) : weightProj A χ μ * S = ((A.card : ℂ) / 2 - μ) • weightProj A χ μ := by
    have h := congrArg star (hSW μ)
    rw [star_mul, hSs, star_smul, (weightProj_facts A χ hχ μ).1.star_eq] at h
    rw [h]
    congr 1
    simp
  have hoff (μ : ℕ) (hμ : μ ≠ ν) : weightProj A χ μ * C * weightProj A χ ν = 0 := by
    have h1 : weightProj A χ μ * (S * C) * weightProj A χ ν =
        ((A.card : ℂ) / 2 - μ) • (weightProj A χ μ * C * weightProj A χ ν) := by
      rw [← mul_assoc, hWS, smul_mul_assoc, smul_mul_assoc]
    have h2 : weightProj A χ μ * (S * C) * weightProj A χ ν =
        ((A.card : ℂ) / 2 - ν) • (weightProj A χ μ * C * weightProj A χ ν) := by
      rw [hSC, mul_assoc, mul_assoc, hSW, mul_smul_comm, mul_smul_comm, mul_assoc]
    have h3 : ((ν : ℂ) - μ) • (weightProj A χ μ * C * weightProj A χ ν) = 0 := by
      have h4 := h1.symm.trans h2
      rw [← sub_eq_zero, ← sub_smul] at h4
      rw [← h4]
      congr 1
      ring
    refine (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 fun he => hμ ?_)
    exact (Nat.cast_injective he).symm
  symm
  calc
    C * weightProj A χ ν =
        (∑ μ ∈ Finset.range (A.card + 1), weightProj A χ μ) * (C * weightProj A χ ν) := by
      rw [(weightProj_orthogonal A χ hχ).2, one_mul]
    _ = ∑ μ ∈ Finset.range (A.card + 1), weightProj A χ μ * C * weightProj A χ ν := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun μ _ => (mul_assoc _ _ _).symm
    _ = weightProj A χ ν * C * weightProj A χ ν :=
      Finset.sum_eq_single ν (fun μ _ hμ => hoff μ hμ)
        fun hn => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hν)) hn

private lemma oneCell_flip_highest_weight (A : Finset V) (y : V)
    (hy : y ∈ A) (ν : ℕ) (hν : 2 * ν ≤ A.card)
    (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) (Ψ : Cfg V → ℂ) :
    (((A.card - 2 * ν : ℕ) : ℝ) / 2 + 1) *
        (∑ B ∈ A.powersetCard ν,
          if y ∈ B then
            partNorm A
              (spinProj A (A.card - 2 * ν) *ᵥ prodVec A χ B) Ψ
          else 0) =
      ((((A.card - 2 * ν : ℕ) : ℝ) / 2 + 1) / 2) *
          quad (topProj A χ ν) Ψ -
        quad ((∑ a : Fin 3,
          spinA A a * siteOp y ((1 / 2 : ℂ) • sigma a)) *
            topProj A χ ν) Ψ := by
  let P : Op V := spinProj A (A.card - 2 * ν)
  let W : Op V := weightProj A χ ν
  let T : Op V := topProj A χ ν
  let C : Op V := ∑ a : Fin 3, spinA A a * siteOp y ((1 / 2 : ℂ) • sigma a)
  let N : Op V := ∑ a, (nvec χ a : ℂ) • siteOp y ((1 / 2 : ℂ) • sigma a)
  let F : Op V := siteOp y (oneCellFlip χ)
  let j : ℝ := ((A.card - 2 * ν : ℕ) : ℝ) / 2 + 1
  have hP : IsSelfAdjoint P := ((spinProj_facts A).1 _).1
  have hPP : P * P = P := ((spinProj_facts A).1 _).2.1
  have hPW : P * W = W * P :=
    (spinProj_commute A _ _ (weightProj_facts A χ hχ ν).2.2.2).eq
  have hT : T = P * W := rfl
  have hFW : F * W = W * F * W := oneCell_flip_weight_sandwich A y hy χ hχ ν
  have hCS (b : Fin 3) : Commute (spinA A b) C :=
    oneCell_vector_dot_commute A _ (oneCell_site_vector A y hy) b
  have hCP : P * C = C * P :=
    (spinProj_commute A _ _ (Commute.sum_left _ _ _ fun a _ => (hCS a).mul_left (hCS a))).eq
  have hWCW : W * C * W = C * W :=
    oneCell_weight_sandwich A χ hχ ν (by omega) C hCS
  have hTCT : T * C * T = C * T := by
    calc
      T * C * T = P * (W * C * W) * P := by
        conv_lhs => rw [hT]
        rw [show P * W * C * (P * W) = P * W * C * (W * P) by rw [hPW]]
        simp only [mul_assoc]
      _ = C * T := by
        rw [hWCW, ← mul_assoc, hCP, mul_assoc, mul_assoc, ← hPW, ← mul_assoc P P W, hPP, hT]
  have hvec : T * C * T = (j : ℂ) • (T * N * T) := by
    have h := topProj_vector A χ hχ ν hν _ (oneCell_site_vector A y hy)
    have hj : (j : ℂ) = ((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1 := by
      simp [j]
    rw [hj]
    exact h
  have hTT : T * T = T := (topProj_facts A χ hχ ν hν).2.1
  have hF : F = ((1 / 2 : ℝ) : ℂ) • (1 : Op V) - N := by
    have h := oneCell_siteOp_flip y χ hχ
    have hh : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
    rw [hh]
    exact h
  have hsum : (∑ B ∈ A.powersetCard ν,
      if y ∈ B then partNorm A (P *ᵥ prodVec A χ B) Ψ else 0) = quad (T * F * T) Ψ := by
    calc
      (∑ B ∈ A.powersetCard ν, if y ∈ B then partNorm A (P *ᵥ prodVec A χ B) Ψ else 0) =
          ∑ B ∈ A.powersetCard ν,
            quad (if y ∈ B then oneCellQ A (prodVec A χ B) else 0) (P *ᵥ Ψ) := by
        refine Finset.sum_congr rfl fun B _ => ?_
        split_ifs
        · rw [oneCell_partNorm_adjoint A P hP
            (fun σ κ h => oneCell_spinProj_local A _ σ κ h), oneCell_partNorm_eq_quad]
        · simp [quad]
      _ = quad (F * W) (P *ᵥ Ψ) := by
        rw [← oneCell_quad_sum, ← oneCell_flip_mul_weight A y hy χ hχ ν]
      _ = quad (T * F * T) Ψ := by
        rw [oneCell_quad_mulVec P _ hP, hFW]
        congr 1
        conv_rhs => rw [hT]
        rw [show P * W * F * (P * W) = P * W * F * (W * P) by rw [hPW]]
        simp only [mul_assoc]
  have hTFT : T * F * T = ((1 / 2 : ℝ) : ℂ) • T - T * N * T := by
    rw [hF, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hTT]
  change j * (∑ B ∈ A.powersetCard ν,
      if y ∈ B then partNorm A (P *ᵥ prodVec A χ B) Ψ else 0) =
    j / 2 * quad T Ψ - quad (C * T) Ψ
  rw [hsum, hTFT, oneCell_quad_sub, oneCell_quad_real_smul, ← hTCT, hvec,
    oneCell_quad_real_smul]
  ring

private lemma oneCell_flip_sector_density (A : Finset V) (y : V)
    (hy : y ∈ A) (ν : ℕ) (hν : 2 * ν ≤ A.card)
    (z : Dir) (Ψ : Cfg V → ℂ) :
    (((A.card - 2 * ν : ℕ) : ℝ) / 2 + 1) *
        (∑ B ∈ A.powersetCard ν,
          if y ∈ B then partNorm A (cellVec A (z, B)) Ψ else 0) =
      (((A.card - 2 * ν : ℕ) : ℝ) + 1) *
        quad (((∑ q ∈ A.erase y, pairOp y q) -
          (((ν : ℝ) / 2 : ℝ) : ℂ) • (1 : Op V)) *
            topProj A (dirVec z) ν) Ψ := by
  classical
  let c : ℝ := ((A.card - 2 * ν : ℕ) : ℝ) + 1
  let j : ℝ := ((A.card - 2 * ν : ℕ) : ℝ) / 2 + 1
  let T : Op V := topProj A (dirVec z) ν
  let Y : Op V := ∑ q ∈ A.erase y, pairOp y q
  let C : Op V :=
    ∑ a : Fin 3, spinA A a * siteOp y ((1 / 2 : ℂ) • sigma a)
  let S : ℝ :=
    ∑ B ∈ A.powersetCard ν,
      if y ∈ B then
        partNorm A
          (spinProj A (A.card - 2 * ν) *ᵥ prodVec A (dirVec z) B) Ψ
      else 0
  have hsqrt : ‖((Real.sqrt c : ℝ) : ℂ)‖ ^ 2 = c := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sq_sqrt (by dsimp only [c]; positivity)
  have hcell (B : Finset V) (hB : B ∈ A.powersetCard ν) :
      partNorm A (cellVec A (z, B)) Ψ =
        c * partNorm A
          (spinProj A (A.card - 2 * ν) *ᵥ prodVec A (dirVec z) B) Ψ := by
    have hinfo := Finset.mem_powersetCard.mp hB
    have hp : B ⊆ A ∧ 2 * B.card ≤ A.card :=
      ⟨hinfo.1, by simpa only [hinfo.2] using hν⟩
    unfold cellVec
    rw [if_pos hp]
    simp only [hinfo.2]
    rw [oneCell_partNorm_smul]
    change ‖((Real.sqrt c : ℝ) : ℂ)‖ ^ 2 *
        partNorm A
          (spinProj A (A.card - 2 * ν) *ᵥ prodVec A (dirVec z) B) Ψ =
      c * partNorm A
        (spinProj A (A.card - 2 * ν) *ᵥ prodVec A (dirVec z) B) Ψ
    rw [hsqrt]
  have hscale :
      (∑ B ∈ A.powersetCard ν,
        if y ∈ B then partNorm A (cellVec A (z, B)) Ψ else 0) = c * S := by
    dsimp only [S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B hB
    by_cases hyB : y ∈ B
    · simp only [if_pos hyB]
      exact hcell B hB
    · simp only [if_neg hyB, mul_zero]
  have hcore :
      j * S = j / 2 * quad T Ψ - quad (C * T) Ψ :=
    oneCell_flip_highest_weight A y hy ν hν (dirVec z) (dirVec_unit z) Ψ
  have hC :
      C = (((((A.card : ℝ) + 2) / 4 : ℝ) : ℂ) • (1 : Op V)) - Y :=
    oneCell_spin_site_casimir A y hy
  have hcast :
      ((A.card - 2 * ν : ℕ) : ℝ) =
        (A.card : ℝ) - 2 * (ν : ℝ) := by
    rw [Nat.cast_sub hν]
    norm_num
  have hcoeff :
      j / 2 - ((A.card : ℝ) + 2) / 4 = -(ν : ℝ) / 2 := by
    dsimp only [j]
    rw [hcast]
    ring
  have hquad :
      j / 2 * quad T Ψ - quad (C * T) Ψ =
        quad ((Y - (((ν : ℝ) / 2 : ℝ) : ℂ) • (1 : Op V)) * T) Ψ := by
    rw [hC, sub_mul, smul_mul_assoc, one_mul,
      oneCell_quad_sub, oneCell_quad_real_smul,
      sub_mul, smul_mul_assoc, one_mul,
      oneCell_quad_sub, oneCell_quad_real_smul]
    let q : ℝ := quad T Ψ
    let e : ℝ := quad (Y * T) Ψ
    change j / 2 * q - (((A.card : ℝ) + 2) / 4 * q - e) =
      e - (ν : ℝ) / 2 * q
    calc
      j / 2 * q - (((A.card : ℝ) + 2) / 4 * q - e) =
          e + (j / 2 - ((A.card : ℝ) + 2) / 4) * q := by ring
      _ = e - (ν : ℝ) / 2 * q := by
        rw [hcoeff]
        ring
  change j *
      (∑ B ∈ A.powersetCard ν,
        if y ∈ B then partNorm A (cellVec A (z, B)) Ψ else 0) =
    c * quad ((Y - (((ν : ℝ) / 2 : ℝ) : ℂ) • (1 : Op V)) * T) Ψ
  rw [hscale]
  calc
    j * (c * S) = c * (j * S) := by ring
    _ = c * (j / 2 * quad T Ψ - quad (C * T) Ψ) := by rw [hcore]
    _ = c * quad
        ((Y - (((ν : ℝ) / 2 : ℝ) : ℂ) • (1 : Op V)) * T) Ψ := by
      rw [hquad]

private lemma oneCell_flip_sector_moment (A : Finset V) (y : V)
    (hy : y ∈ A) (ν : ℕ) (hν : 2 * ν ≤ A.card)
    (Ψ : Cfg V → ℂ) :
    (((A.card - 2 * ν : ℕ) : ℝ) / 2 + 1) *
        (∑ B ∈ A.powersetCard ν,
          if y ∈ B then
            ∫ z, partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure
          else 0) =
      quad ((∑ q ∈ A.erase y, pairOp y q) *
        spinProj A (A.card - 2 * ν)) Ψ -
      (ν : ℝ) / 2 * quad (spinProj A (A.card - 2 * ν)) Ψ := by
  classical
  let c : ℝ := ((A.card - 2 * ν : ℕ) : ℝ) + 1
  let R : Op V :=
    (∑ q ∈ A.erase y, pairOp y q) -
      (((ν : ℝ) / 2 : ℝ) : ℂ) • (1 : Op V)
  have hc :
      (c : ℂ) = ((A.card - 2 * ν : ℕ) : ℂ) + 1 := by
    simp [c]
  have hTop (σ τ : Cfg V) :
      Integrable (fun z => topProj A (dirVec z) ν σ τ) dirMeasure :=
    oneCell_integrable_continuous_complex _
      (continuous_topProj A ν σ τ)
  have hM (σ τ : Cfg V) :
      Integrable (fun z => (R * topProj A (dirVec z) ν) σ τ)
        dirMeasure := by
    change Integrable
      (fun z => ∑ κ : Cfg V,
        R σ κ * topProj A (dirVec z) ν κ τ) dirMeasure
    exact integrable_finset_sum _ fun κ _ =>
      (hTop κ τ).const_mul (R σ κ)
  let T : Op V :=
    Matrix.of fun σ τ =>
      ∫ z, (R * topProj A (dirVec z) ν) σ τ ∂dirMeasure
  have hmatrix :
      (c : ℂ) • T = R * spinProj A (A.card - 2 * ν) := by
    ext σ τ
    change (c : ℂ) *
        (∫ z, ∑ κ : Cfg V,
          R σ κ * topProj A (dirVec z) ν κ τ ∂dirMeasure) =
      ∑ κ : Cfg V, R σ κ * spinProj A (A.card - 2 * ν) κ τ
    rw [integral_finset_sum _
      (fun κ _ => (hTop κ τ).const_mul (R σ κ))]
    simp only [integral_const_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro κ _
    calc
      (c : ℂ) *
          (R σ κ * ∫ z, topProj A (dirVec z) ν κ τ ∂dirMeasure) =
          R σ κ * ((((A.card - 2 * ν : ℕ) : ℂ) + 1) *
            ∫ z, topProj A (dirVec z) ν κ τ ∂dirMeasure) := by
        rw [hc]
        ring
      _ = R σ κ * spinProj A (A.card - 2 * ν) κ τ := by
        rw [integral_topProj A ν hν κ τ]
  have hi (B : Finset V) :
      Integrable
        (fun z : Dir =>
          if y ∈ B then partNorm A (cellVec A (z, B)) Ψ else 0)
        dirMeasure := by
    by_cases hB : y ∈ B
    · simpa only [if_pos hB] using oneCell_integrable_slice A B Ψ
    · simp only [if_neg hB]
      exact integrable_zero _ _ _
  calc
    (((A.card - 2 * ν : ℕ) : ℝ) / 2 + 1) *
        (∑ B ∈ A.powersetCard ν,
          if y ∈ B then
            ∫ z, partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure
          else 0) =
        ∫ z, (((A.card - 2 * ν : ℕ) : ℝ) / 2 + 1) *
          (∑ B ∈ A.powersetCard ν,
            if y ∈ B then partNorm A (cellVec A (z, B)) Ψ else 0)
          ∂dirMeasure := by
      rw [integral_const_mul, integral_finset_sum _ (fun B _ => hi B)]
      congr 1
      apply Finset.sum_congr rfl
      intro B _
      by_cases hB : y ∈ B <;> simp [hB]
    _ = ∫ z, c * quad (R * topProj A (dirVec z) ν) Ψ ∂dirMeasure := by
      apply integral_congr_ae
      exact ae_of_all _ fun z =>
        oneCell_flip_sector_density A y hy ν hν z Ψ
    _ = c * quad T Ψ := by
      rw [integral_const_mul,
        oneCell_integral_quad (fun z => R * topProj A (dirVec z) ν) hM Ψ]
    _ = quad ((c : ℂ) • T) Ψ :=
      (oneCell_quad_real_smul c T Ψ).symm
    _ = quad (R * spinProj A (A.card - 2 * ν)) Ψ := by
      rw [hmatrix]
    _ = quad ((∑ q ∈ A.erase y, pairOp y q) *
          spinProj A (A.card - 2 * ν)) Ψ -
        (ν : ℝ) / 2 * quad (spinProj A (A.card - 2 * ν)) Ψ := by
      dsimp only [R]
      rw [sub_mul, smul_mul_assoc, one_mul, oneCell_quad_sub,
        oneCell_quad_real_smul]

private lemma oneCell_flip_scaled (A : Finset V) (y : V)
    (hy : y ∈ A) (Ψ : Cfg V → ℂ) :
    (A.card : ℝ) *
        (∫ p, (if y ∈ p.2 ∧ 4 * p.2.card ≤ A.card then
          partNorm A (cellVec A p) Ψ else 0) ∂labelMeasure V) ≤
      4 * ∑ q ∈ A.erase y, pairE y q Ψ := by
  classical
  let L : ℕ → ℝ := fun ν =>
    ∑ B ∈ A.powersetCard ν,
      if y ∈ B then
        ∫ z, partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure
      else 0
  let E : ℕ → ℝ := fun ν =>
    quad ((∑ q ∈ A.erase y, pairOp y q) *
      spinProj A (A.card - 2 * ν)) Ψ
  have hL (ν : ℕ) : 0 ≤ L ν := by
    dsimp only [L]
    refine Finset.sum_nonneg fun B _ => ?_
    split_ifs
    · exact integral_nonneg fun z =>
        oneCell_partNorm_nonneg A (cellVec A (z, B)) Ψ
    · exact le_rfl
  have hP (ν : ℕ) :
      0 ≤ quad (spinProj A (A.card - 2 * ν)) Ψ :=
    oneCell_quad_projection_nonneg
      (spinProj A (A.card - 2 * ν))
      ((spinProj_facts A).1 (A.card - 2 * ν)).1
      ((spinProj_facts A).1 (A.card - 2 * ν)).2.1 Ψ
  have hνterm (ν : ℕ) :
      0 ≤ (ν : ℝ) / 2 *
        quad (spinProj A (A.card - 2 * ν)) Ψ :=
    mul_nonneg (by positivity) (hP ν)
  have hmoment (ν : ℕ) (hν : 2 * ν ≤ A.card) :
      (((A.card - 2 * ν : ℕ) : ℝ) / 2 + 1) * L ν =
        E ν - (ν : ℝ) / 2 *
          quad (spinProj A (A.card - 2 * ν)) Ψ :=
    oneCell_flip_sector_moment A y hy ν hν Ψ
  have hE (ν : ℕ) (hν : 2 * ν ≤ A.card) : 0 ≤ E ν := by
    have hmnon :
        0 ≤ E ν - (ν : ℝ) / 2 *
          quad (spinProj A (A.card - 2 * ν)) Ψ := by
      rw [← hmoment ν hν]
      exact mul_nonneg (by positivity) (hL ν)
    exact le_trans (hνterm ν) (sub_nonneg.mp hmnon)
  have hsplit :
      (∫ p, (if y ∈ p.2 ∧ 4 * p.2.card ≤ A.card then
        partNorm A (cellVec A p) Ψ else 0) ∂labelMeasure V) =
        ∑ ν ∈ Finset.range (A.card / 2 + 1),
          if 4 * ν ≤ A.card then L ν else 0 := by
    rw [oneCell_integral_set_filter A Ψ
      (fun B => y ∈ B ∧ 4 * B.card ≤ A.card)]
    apply Finset.sum_congr rfl
    intro ν _
    by_cases hs : 4 * ν ≤ A.card
    · rw [if_pos hs]
      dsimp only [L]
      apply Finset.sum_congr rfl
      intro B hB
      have hc : B.card = ν := (Finset.mem_powersetCard.mp hB).2
      simp only [hc, hs, and_true]
    · rw [if_neg hs]
      apply Finset.sum_eq_zero
      intro B hB
      have hc : B.card = ν := (Finset.mem_powersetCard.mp hB).2
      simp [hc, hs]
  have hbound (ν : ℕ) (hν : ν ∈ Finset.range (A.card / 2 + 1)) :
      (A.card : ℝ) * (if 4 * ν ≤ A.card then L ν else 0) ≤
        4 * E ν := by
    have hνn : 2 * ν ≤ A.card := by
      have hv := Finset.mem_range.mp hν
      omega
    by_cases hs : 4 * ν ≤ A.card
    · rw [if_pos hs]
      have hcast :
          ((A.card - 2 * ν : ℕ) : ℝ) =
            (A.card : ℝ) - 2 * (ν : ℝ) := by
        rw [Nat.cast_sub hνn]
        norm_num
      have hsR : 4 * (ν : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast hs
      have hj :
          (A.card : ℝ) ≤
            4 * (((A.card - 2 * ν : ℕ) : ℝ) / 2 + 1) := by
        rw [hcast]
        linarith only [hsR]
      calc
        (A.card : ℝ) * L ν ≤
            (4 * (((A.card - 2 * ν : ℕ) : ℝ) / 2 + 1)) * L ν :=
          mul_le_mul_of_nonneg_right hj (hL ν)
        _ = 4 * (E ν - (ν : ℝ) / 2 *
            quad (spinProj A (A.card - 2 * ν)) Ψ) := by
          rw [mul_assoc, hmoment ν hνn]
        _ ≤ 4 * E ν :=
          mul_le_mul_of_nonneg_left
            (sub_le_self _ (hνterm ν)) (by norm_num)
    · simp only [if_neg hs, mul_zero]
      exact mul_nonneg (by norm_num) (hE ν hνn)
  have hEsum :
      (∑ ν ∈ Finset.range (A.card / 2 + 1), E ν) =
        ∑ q ∈ A.erase y, pairE y q Ψ := by
    calc
      (∑ ν ∈ Finset.range (A.card / 2 + 1), E ν) =
          quad
            (∑ ν ∈ Finset.range (A.card / 2 + 1),
              (∑ q ∈ A.erase y, pairOp y q) *
                spinProj A (A.card - 2 * ν)) Ψ :=
        (oneCell_quad_sum (Finset.range (A.card / 2 + 1))
          (fun ν => (∑ q ∈ A.erase y, pairOp y q) *
            spinProj A (A.card - 2 * ν)) Ψ).symm
      _ = quad
          ((∑ q ∈ A.erase y, pairOp y q) *
            ∑ ν ∈ Finset.range (A.card / 2 + 1),
              spinProj A (A.card - 2 * ν)) Ψ := by
        rw [Finset.mul_sum]
      _ = quad (∑ q ∈ A.erase y, pairOp y q) Ψ := by
        rw [(spinProj_facts A).2.2.2, mul_one]
      _ = ∑ q ∈ A.erase y, pairE y q Ψ := by
        rw [oneCell_quad_sum]
        apply Finset.sum_congr rfl
        intro q hq
        exact (pairOp_proj (Ne.symm (Finset.mem_erase.mp hq).1)).2.2 Ψ
  rw [hsplit]
  calc
    (A.card : ℝ) *
        (∑ ν ∈ Finset.range (A.card / 2 + 1),
          if 4 * ν ≤ A.card then L ν else 0) =
        ∑ ν ∈ Finset.range (A.card / 2 + 1),
          (A.card : ℝ) * (if 4 * ν ≤ A.card then L ν else 0) := by
      rw [Finset.mul_sum]
    _ ≤ ∑ ν ∈ Finset.range (A.card / 2 + 1), 4 * E ν :=
      Finset.sum_le_sum hbound
    _ = 4 * ∑ ν ∈ Finset.range (A.card / 2 + 1), E ν := by
      rw [Finset.mul_sum]
    _ = 4 * ∑ q ∈ A.erase y, pairE y q Ψ := by
      rw [hEsum]

/-- **Lemma 3.2 (a)**: a flipped spin at `y` costs singlets of `y` with the other spins, if at most a quarter of the spins
are flipped. -/
theorem lemma_3_2_flip (A : Finset V) (y : V) (hy : y ∈ A) (Ψ : Cfg V → ℂ) :
    ∫ p, (if y ∈ p.2 ∧ 4 * p.2.card ≤ A.card then partNorm A (cellVec A p) Ψ else 0) ∂labelMeasure V ≤
      4 / (A.card : ℝ) * ∑ q ∈ A.erase y, pairE y q Ψ := by
  have hn : 0 < (A.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨y, hy⟩)
  rw [div_mul_eq_mul_div, le_div_iff₀ hn]
  simpa only [mul_comm] using oneCell_flip_scaled A y hy Ψ

end HubbardDoping.Spin
