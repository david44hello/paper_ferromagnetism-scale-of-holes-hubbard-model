-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Body.Labels
import all HubbardDoping.Body.Labels
import all HubbardDoping.Spin.Wall

/-! # Tools for the integrals over the labels of one or two cells

`partNorm T ρ Ψ` is the squared norm of the component of `Ψ` on the vector `ρ` of the sites `T`. For products of two vectors
one of the two labels can be integrated out if its vectors resolve the identity. -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin HubbardDoping.Body
open MeasureTheory
open scoped ComplexConjugate

section Parts

variable {V : Type} [Fintype V] [DecidableEq V]

theorem partNorm_nn (T : Finset V) (ρ Ψ : Cfg V → ℂ) : 0 ≤ partNorm T ρ Ψ := partNorm_nonneg' T ρ Ψ

theorem sqn_nn (Ψ : Cfg V → ℂ) : 0 ≤ sqn Ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem spinPairE_nn (p q : V) (Ψ : Cfg V → ℂ) : 0 ≤ HubbardDoping.Spin.pairE p q Ψ :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)

theorem partNorm_smul_fun (T : Finset V) (a : ℂ) (ρ Ψ : Cfg V → ℂ) :
    partNorm T (fun σ => a * ρ σ) Ψ = ‖a‖ ^ 2 * partNorm T ρ Ψ := wall_partNorm_smul T a ρ Ψ

theorem partNorm_add_fun (T : Finset V) (ρ η Ψ : Cfg V → ℂ) :
    partNorm T (fun σ => ρ σ + η σ) Ψ ≤ 2 * (partNorm T ρ Ψ + partNorm T η Ψ) := wall_partNorm_add_le T ρ η Ψ

theorem partNorm_four_fun (T : Finset V) (ρ₁ ρ₂ ρ₃ ρ₄ Ψ : Cfg V → ℂ) :
    partNorm T (fun σ => ρ₁ σ + ρ₂ σ + ρ₃ σ + ρ₄ σ) Ψ ≤
      4 * (partNorm T ρ₁ Ψ + partNorm T ρ₂ Ψ + partNorm T ρ₃ Ψ + partNorm T ρ₄ Ψ) :=
  wall_partNorm_four_le T ρ₁ ρ₂ ρ₃ ρ₄ Ψ

theorem measurable_partNorm_fun {Ω : Type*} [MeasurableSpace Ω] (T : Finset V)
    (f : Ω → Cfg V → ℂ) (hf : ∀ σ, Measurable fun ω => f ω σ) (Ψ : Cfg V → ℂ) :
    Measurable fun ω => partNorm T (f ω) Ψ := measurable_partNorm T f hf Ψ

theorem measurable_cellVec_label (A : Finset V) (σ : Cfg V) : Measurable fun p : Label V => cellVec A p σ :=
  measurable_cellVec_entry A σ

theorem cellVec_bounded (A : Finset V) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : Label V) (σ : Cfg V), ‖cellVec A p σ‖ ≤ M :=
  cellVec_uniform_bound A

theorem cellVec_congr (A : Finset V) (p : Label V) (σ τ : Cfg V) (h : ∀ y ∈ A, σ y = τ y) :
    cellVec A p σ = cellVec A p τ := cellVec_agrees A p σ τ h

omit [Fintype V] [DecidableEq V] in
theorem measurable_dirVec_label (j : Fin 2) : Measurable fun p : Label V => dirVec p.1 j :=
  ((measurable_pi_apply j).comp measurable_dirVec).comp measurable_fst

omit [Fintype V] [DecidableEq V] in
theorem measurable_perp_label (j : Fin 2) : Measurable fun p : Label V => perp (dirVec p.1) j := by
  fin_cases j
  · change Measurable (fun p : Label V => -conj (dirVec p.1 1))
    exact (Complex.continuous_conj.measurable.comp (measurable_dirVec_label 1)).neg
  · change Measurable (fun p : Label V => conj (dirVec p.1 0))
    exact Complex.continuous_conj.measurable.comp (measurable_dirVec_label 0)

omit [Fintype V] [DecidableEq V] in
theorem measurable_flips_label (P : Finset V → Prop) : MeasurableSet {p : Label V | P p.2} :=
  (show MeasurableSet {B : Finset V | P B} from by trivial).preimage measurable_snd

omit [Fintype V] in
/-- The label with one more flipped site. -/
theorem measurable_insert_label (s : V) : Measurable fun p : Label V => ((p.1, insert s p.2) : Label V) :=
  measurable_fst.prodMk ((show Measurable fun B : Finset V => insert s B from fun _ _ => trivial).comp measurable_snd)

theorem labelMeasure_finite : IsFiniteMeasure (labelMeasure V) := by
  unfold labelMeasure
  infer_instance

/-- A unit vector. -/
theorem dirVec_normSq (z : Dir) : Complex.normSq (dirVec z 0) + Complex.normSq (dirVec z 1) = 1 := by
  have h := dirVec_unit z
  change (∑ k : Fin 2, conj (dirVec z k) * dirVec z k) = (1 : ℂ) at h
  rw [Fin.sum_univ_two] at h
  simpa only [Complex.add_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.one_re, Complex.normSq_apply, neg_mul,
    sub_neg_eq_add] using congrArg Complex.re h

/-! ### Integrals of nonnegative functions -/

/-- A nonnegative measurable function whose integral in `[0, ∞]` is at most `B` is integrable, with the same bound. -/
theorem integral_of_lintegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (hf : Measurable f)
    (h0 : ∀ ω, 0 ≤ f ω) (B : ℝ) (hB : 0 ≤ B) (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal B) :
    Integrable f μ ∧ ∫ ω, f ω ∂μ ≤ B := by
  have hae : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall h0
  refine ⟨⟨hf.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hae]
    exact h.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hae hf.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hB h

/-- The other direction, for a function below an integrable one. -/
theorem lintegral_of_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℝ) (hg : Integrable g μ)
    (g0 : ∀ ω, 0 ≤ g ω) (hfg : ∀ ω, f ω ≤ g ω) (B : ℝ) (h : ∫ ω, g ω ∂μ ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal B := by
  calc
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ :=
      lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hfg ω)
    _ = ENNReal.ofReal (∫ ω, g ω ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall g0)).symm
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal h

/-- A function below a finite sum of functions with bounded integrals. -/
theorem lintegral_combine {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) (f : Ω → ℝ) (X : ι → Ω → ℝ)
    (c E : ι → ℝ) (hX : ∀ i, Measurable (X i)) (X0 : ∀ i ω, 0 ≤ X i ω) (c0 : ∀ i, 0 ≤ c i) (E0 : ∀ i, 0 ≤ E i)
    (hf : ∀ ω, f ω ≤ ∑ i, c i * X i ω) (hE : ∀ i, ∫⁻ ω, ENNReal.ofReal (X i ω) ∂μ ≤ ENNReal.ofReal (E i)) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal (∑ i, c i * E i) := by
  calc
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ∫⁻ ω, ∑ i, ENNReal.ofReal (c i) * ENNReal.ofReal (X i ω) ∂μ := by
      refine lintegral_mono fun ω => (ENNReal.ofReal_le_ofReal (hf ω)).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (c0 i) (X0 i ω)]
      exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (c0 i)
    _ = ∑ i, ENNReal.ofReal (c i) * ∫⁻ ω, ENNReal.ofReal (X i ω) ∂μ := by
      have hm (i : ι) : Measurable fun ω => ENNReal.ofReal (c i) * ENNReal.ofReal (X i ω) :=
        (ENNReal.measurable_ofReal.comp (hX i)).const_mul _
      rw [lintegral_finsetSum _ fun i _ => hm i]
      exact Finset.sum_congr rfl fun i _ => lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (hX i))
    _ ≤ ∑ i, ENNReal.ofReal (c i) * ENNReal.ofReal (E i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_right (hE i) _
    _ = ENNReal.ofReal (∑ i, c i * E i) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (c0 i) (E0 i)]
      exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_mul (c0 i)).symm

/-- The labels with the flipped set `B ∪ {s}`, `s ∉ B`, are different labels. -/
theorem lintegral_insert_label (s : V) (P : Finset V → Prop) [DecidablePred P] (hP : ∀ B, P B → s ∉ B)
    (f : Label V → ENNReal) (hf : Measurable f) :
    ∫⁻ p : Label V, (if P p.2 then f (p.1, insert s p.2) else 0) ∂labelMeasure V ≤ ∫⁻ p, f p ∂labelMeasure V := by
  have : MeasurableSingletonClass (Finset V) := ⟨fun _ => trivial⟩
  have hm : Measurable fun p : Label V => if P p.2 then f (p.1, insert s p.2) else 0 :=
    Measurable.ite (measurable_flips_label P) (hf.comp (measurable_insert_label s)) measurable_const
  unfold labelMeasure
  rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hf.aemeasurable]
  refine lintegral_mono fun z => ?_
  dsimp only
  rw [lintegral_count, lintegral_count, tsum_fintype, tsum_fintype, ← Finset.sum_filter]
  have hinj : Set.InjOn (fun B : Finset V => insert s B) (Finset.univ.filter P : Finset (Finset V)) := by
    intro B hB B' hB' h
    have h1 := hP B (Finset.mem_filter.mp hB).2
    have h2 := hP B' (Finset.mem_filter.mp hB').2
    have h3 := congrArg (fun C : Finset V => C.erase s) h
    simpa only [Finset.erase_insert h1, Finset.erase_insert h2] using h3
  rw [← Finset.sum_image (f := fun B => f (z, B)) hinj]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-! ### Two cells -/

/-- The label of the second cell is integrated out. -/
theorem lintegral_two (A₁ A₂ : Finset V) (hd : Disjoint A₁ A₂) (F G : Label V → Cfg V → ℂ)
    (φ ψ : Label V → Prop) [DecidablePred φ] [DecidablePred ψ]
    (hF : ∀ σ, Measurable fun p => F p σ) (hG : ∀ σ, Measurable fun p => G p σ)
    (hφ : MeasurableSet {p | φ p}) (hψ : MeasurableSet {p | ψ p})
    (dG : ∀ p σ τ, (∀ y ∈ A₂, σ y = τ y) → G p σ = G p τ)
    (hres : ∀ Φ : Cfg V → ℂ, ∫⁻ p, ENNReal.ofReal (if ψ p then partNorm A₂ (G p) Φ else 0) ∂labelMeasure V ≤
      ENNReal.ofReal (sqn Φ)) (Ψ : Cfg V → ℂ) :
    ∫⁻ q : Label V × Label V, ENNReal.ofReal (if φ q.1 ∧ ψ q.2 then
        partNorm (A₁ ∪ A₂) (fun σ => F q.1 σ * G q.2 σ) Ψ else 0) ∂(labelMeasure V).prod (labelMeasure V) ≤
      ∫⁻ p, ENNReal.ofReal (if φ p then partNorm A₁ (F p) Ψ else 0) ∂labelMeasure V := by
  have : IsFiniteMeasure (labelMeasure V) := labelMeasure_finite
  have hm : Measurable fun q : Label V × Label V => ENNReal.ofReal (if φ q.1 ∧ ψ q.2 then
      partNorm (A₁ ∪ A₂) (fun σ => F q.1 σ * G q.2 σ) Ψ else 0) :=
    ENNReal.measurable_ofReal.comp (Measurable.ite ((hφ.preimage measurable_fst).inter (hψ.preimage measurable_snd))
      (measurable_partNorm_fun _ (fun q : Label V × Label V => fun σ => F q.1 σ * G q.2 σ)
        (fun σ => ((hF σ).comp measurable_fst).mul ((hG σ).comp measurable_snd)) Ψ) measurable_const)
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_mono fun p => ?_
  by_cases hp : φ p
  · simp only [hp, true_and, ite_true]
    refine le_trans (le_of_eq (lintegral_congr fun q => ?_)) ((hres (partialVec A₁ (F p) Ψ)).trans (le_of_eq ?_))
    · by_cases hq : ψ q
      · rw [ite_eq_left hq, ite_eq_left hq, partNorm_union A₂ A₁ hd.symm (F p) (G q) Ψ (dG q)]
      · rw [ite_eq_right hq, ite_eq_right hq]
    · rw [sqn_partialVec]
  · simp [hp]

/-- The label of the first cell is integrated out. -/
theorem lintegral_two' (A₁ A₂ : Finset V) (hd : Disjoint A₁ A₂) (F G : Label V → Cfg V → ℂ)
    (φ ψ : Label V → Prop) [DecidablePred φ] [DecidablePred ψ]
    (hF : ∀ σ, Measurable fun p => F p σ) (hG : ∀ σ, Measurable fun p => G p σ)
    (hφ : MeasurableSet {p | φ p}) (hψ : MeasurableSet {p | ψ p})
    (dF : ∀ p σ τ, (∀ y ∈ A₁, σ y = τ y) → F p σ = F p τ)
    (hres : ∀ Φ : Cfg V → ℂ, ∫⁻ p, ENNReal.ofReal (if φ p then partNorm A₁ (F p) Φ else 0) ∂labelMeasure V ≤
      ENNReal.ofReal (sqn Φ)) (Ψ : Cfg V → ℂ) :
    ∫⁻ q : Label V × Label V, ENNReal.ofReal (if φ q.1 ∧ ψ q.2 then
        partNorm (A₁ ∪ A₂) (fun σ => F q.1 σ * G q.2 σ) Ψ else 0) ∂(labelMeasure V).prod (labelMeasure V) ≤
      ∫⁻ p, ENNReal.ofReal (if ψ p then partNorm A₂ (G p) Ψ else 0) ∂labelMeasure V := by
  have : IsFiniteMeasure (labelMeasure V) := labelMeasure_finite
  refine le_trans (le_of_eq ?_) (lintegral_two A₂ A₁ hd.symm G F ψ φ hG hF hψ hφ dF hres Ψ)
  rw [← lintegral_prod_swap]
  refine lintegral_congr fun q => ?_
  have h1 : (fun σ => F q.swap.1 σ * G q.swap.2 σ) = fun σ => G q.1 σ * F q.2 σ := by
    funext σ
    exact mul_comm _ _
  rw [h1, Finset.union_comm A₁ A₂]
  congr 1
  by_cases h : ψ q.1 ∧ φ q.2
  · rw [ite_eq_left h, ite_eq_left (show φ q.swap.1 ∧ ψ q.swap.2 from ⟨h.2, h.1⟩)]
  · rw [ite_eq_right h, ite_eq_right (show ¬(φ q.swap.1 ∧ ψ q.swap.2) from fun h' => h ⟨h'.2, h'.1⟩)]

/-- The vectors of a cell `A` are integrated out, with a vector `ρ` on other sites. -/
theorem lintegral_cell_fixed (A T : Finset V) (hAT : Disjoint A T) (ρ Ψ : Cfg V → ℂ) :
    ∫⁻ p : Label V, ENNReal.ofReal (partNorm (T ∪ A) (fun σ => ρ σ * cellVec A p σ) Ψ) ∂labelMeasure V =
      ENNReal.ofReal (partNorm T ρ Ψ) := lintegral_cell A T hAT ρ Ψ

/-- A product with a vector on other sites is a vector on the other sites for a new state. -/
theorem partNorm_factor (T : Finset V) (ρ Ψ : Cfg V → ℂ) : ∃ Φ : Cfg V → ℂ, sqn Φ = partNorm T ρ Ψ ∧
    ∀ (A : Finset V) (b : Cfg V → ℂ), Disjoint A T → (∀ σ τ : Cfg V, (∀ y ∈ A, σ y = τ y) → b σ = b τ) →
      partNorm (T ∪ A) (fun σ => ρ σ * b σ) Ψ = partNorm A b Φ :=
  ⟨partialVec T ρ Ψ, sqn_partialVec T ρ Ψ, fun A b hd hb => partNorm_union A T hd ρ b Ψ hb⟩

/-! ### One site -/

/-- The configurations that agree with `τ` outside of `s`. -/
theorem sum_site_fiber {M : Type*} [AddCommMonoid M] (s : V) (τ : Cfg V) (F : Cfg V → M) :
    ∑ σ : Cfg V, (if ∀ y, y ∉ ({s} : Finset V) → σ y = τ y then F σ else 0) =
      F (Function.update τ s 0) + F (Function.update τ s 1) := by
  have h01 (σ : Cfg V) : σ s = 0 ∨ σ s = 1 := by
    have h := (σ s).isLt
    rcases Nat.lt_or_ge (σ s).val 1 with h' | h'
    · left; ext; simp; omega
    · right; ext; simp; omega
  have hup (j : Fin 2) : ∀ y, y ∉ ({s} : Finset V) → Function.update τ s j y = τ y := by
    intro y hy
    exact Function.update_of_ne (by simpa using hy) _ _
  have h (σ : Cfg V) : (if ∀ y, y ∉ ({s} : Finset V) → σ y = τ y then F σ else 0) =
      (if σ = Function.update τ s 0 then F σ else 0) + (if σ = Function.update τ s 1 then F σ else 0) := by
    by_cases hC : ∀ y, y ∉ ({s} : Finset V) → σ y = τ y
    · have hσ (j : Fin 2) (hj : σ s = j) : σ = Function.update τ s j := by
        funext y
        by_cases hy : y = s
        · subst hy
          rw [Function.update_self, hj]
        · rw [Function.update_of_ne hy]
          exact hC y (by simpa using hy)
      have hne (i j : Fin 2) (hj : σ s = j) (hij : j ≠ i) : σ ≠ Function.update τ s i := by
        intro e
        have h1 := congrFun e s
        rw [Function.update_self, hj] at h1
        exact hij h1
      rw [ite_eq_left hC]
      rcases h01 σ with h0 | h1
      · rw [ite_eq_left (hσ 0 h0), ite_eq_right (hne 1 0 h0 (by decide)), add_zero]
      · rw [ite_eq_right (hne 0 1 h1 (by decide)), ite_eq_left (hσ 1 h1), zero_add]
    · have hne (j : Fin 2) : σ ≠ Function.update τ s j := by
        rintro rfl
        exact hC (hup j)
      rw [ite_eq_right hC, ite_eq_right (hne 0), ite_eq_right (hne 1), add_zero]
  rw [Finset.sum_congr rfl fun σ _ => h σ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]

/-- A sum over all configurations, ordered by the spin at `s`. -/
theorem sum_site_split {M : Type*} [AddCommMonoid M] (s : V) (F : Cfg V → M) :
    ∑ σ : Cfg V, F σ =
      ∑ τ : Cfg V, if τ s = 0 then F (Function.update τ s 0) + F (Function.update τ s 1) else 0 := by
  have h1 (τ : Cfg V) : (if τ s = 0 then F (Function.update τ s 0) + F (Function.update τ s 1) else 0) =
      ∑ σ : Cfg V, if τ s = 0 ∧ ∀ y, y ∉ ({s} : Finset V) → σ y = τ y then F σ else 0 := by
    by_cases h : τ s = 0
    · rw [ite_eq_left h, ← sum_site_fiber]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases hC : ∀ y, y ∉ ({s} : Finset V) → σ y = τ y
      · rw [ite_eq_left hC, ite_eq_left ⟨h, hC⟩]
      · rw [ite_eq_right hC, ite_eq_right fun h' => hC h'.2]
    · rw [ite_eq_right h]
      exact (Finset.sum_eq_zero fun σ _ => ite_eq_right fun h' => h h'.1).symm
  rw [Finset.sum_congr rfl fun τ _ => h1 τ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (Function.update σ s 0)]
  · refine (ite_eq_left ⟨Function.update_self _ _ _, fun y hy => ?_⟩).symm
    exact (Function.update_of_ne (by simpa using hy) _ _).symm
  · intro τ _ hne
    refine ite_eq_right fun h => hne ?_
    funext y
    by_cases hy : y = s
    · subst hy
      rw [Function.update_self, h.1]
    · rw [Function.update_of_ne hy]
      exact (h.2 y (by simpa using hy)).symm
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- The component on a vector `b` of the spin at `s`. -/
theorem partNorm_site (s : V) (b : Fin 2 → ℂ) (Ψ : Cfg V → ℂ) :
    partNorm {s} (fun σ => b (σ s)) Ψ = ∑ τ : Cfg V, if τ s = 0 then
      ‖conj (b 0) * Ψ (Function.update τ s 0) + conj (b 1) * Ψ (Function.update τ s 1)‖ ^ 2 else 0 := by
  unfold partNorm
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [sum_site_fiber s τ fun σ => conj (b (σ s)) * Ψ σ]
  simp only [Finset.mem_singleton, forall_eq, Function.update_self]

/-- `|χ⟩⟨χ| + |χ^⊥⟩⟨χ^⊥| = 1` at the site `s`. -/
theorem partNorm_site_resolution (s : V) (z : Dir) (Ψ : Cfg V → ℂ) :
    partNorm {s} (fun σ => dirVec z (σ s)) Ψ + partNorm {s} (fun σ => perp (dirVec z) (σ s)) Ψ = sqn Ψ := by
  rw [partNorm_site s (dirVec z), partNorm_site s (perp (dirVec z)), ← Finset.sum_add_distrib]
  unfold sqn
  rw [sum_site_split s fun σ => ‖Ψ σ‖ ^ 2]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases h : τ s = 0
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    have hz := dirVec_normSq z
    change ‖_‖ ^ 2 + ‖conj (-conj (dirVec z 1)) * _ + conj (conj (dirVec z 0)) * _‖ ^ 2 = _
    generalize dirVec z 0 = a at *
    generalize dirVec z 1 = b at *
    generalize Ψ (Function.update τ s 0) = u
    generalize Ψ (Function.update τ s 1) = w
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im] at hz ⊢
    linear_combination (u.re * u.re + u.im * u.im + (w.re * w.re + w.im * w.im)) * hz
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_zero]

end Parts

end HubbardTexture
