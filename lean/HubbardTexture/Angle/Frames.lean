-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Angle.OneCell
import all HubbardDoping.Spin.Wall

/-! # Sums over the labels of a cell with one more spin

The vectors `χ_B ⊗ φ_s`, for the sets `B` of `ν` flipped sites of `A`, are summed first. The sum is a quadratic form of an
operator that is continuous in the direction `χ`. Then the direction is integrated out. -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin
open MeasureTheory Classical
open scoped ComplexConjugate Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Vectors -/

/-- The product vector `χ_B` on `A` with the spin `φ` at `s`. -/
private def withSpin (A : Finset V) (s : V) (χ φ : Fin 2 → ℂ) (B : Finset V) (σ : Cfg V) : ℂ := prodVec A χ B σ * φ (σ s)

private lemma cellVec_eq (A : Finset V) (z : Dir) (B : Finset V) (hB : B ⊆ A) (k : ℕ) (hk : k + 2 * B.card = A.card) :
    cellVec A (z, B) = ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) • (spinProj A k *ᵥ prodVec A (dirVec z) B) := by
  have h : A.card - 2 * B.card = k := by omega
  unfold cellVec
  dsimp only
  rw [ite_eq_left ⟨hB, by omega⟩, h]

private lemma prodVec_insert_aligned (A : Finset V) (s : V) (hs : s ∉ A) (χ : Fin 2 → ℂ) (B : Finset V) (hB : B ⊆ A) :
    prodVec (insert s A) χ B = withSpin A s χ χ B := by
  funext σ
  have h : s ∉ B := fun h => hs (hB h)
  simp [withSpin, prodVec, hs, flipVec, h, mul_comm]

private lemma prodVec_insert_flipped (A : Finset V) (s : V) (hs : s ∉ A) (χ : Fin 2 → ℂ) (B : Finset V) :
    prodVec (insert s A) χ (insert s B) = withSpin A s χ (perp χ) B := by
  funext σ
  rw [withSpin, prodVec, Finset.prod_insert hs, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun y hy => ?_
    have h : y ≠ s := fun h => hs (h ▸ hy)
    simp [flipVec, h]
  · simp [flipVec]

private lemma spinProj_withSpin {A : Finset V} {s : V} (hs : s ∉ A) (k : ℕ) (χ φ : Fin 2 → ℂ) (B : Finset V) :
    spinProj A k *ᵥ withSpin A s χ φ B = fun σ => (spinProj A k *ᵥ prodVec A χ B) σ * φ (σ s) :=
  base_site hs k (prodVec A χ B) φ

private lemma alignVec_eq {A : Finset V} {s : V} (hs : s ∉ A) (z : Dir) (B : Finset V) (hB : B ⊆ A) (k : ℕ)
    (hk : k + 2 * B.card = A.card) :
    alignVec A s (z, B) = ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) • (spinProj A k *ᵥ withSpin A s (dirVec z) (dirVec z) B) := by
  funext σ
  rw [spinProj_withSpin hs, alignVec, cellVec_eq A z B hB k hk]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma flippedVec_eq {A : Finset V} {s : V} (hs : s ∉ A) (z : Dir) (B : Finset V) (hB : B ⊆ A) (k : ℕ)
    (hk : k + 2 * B.card = A.card) :
    flippedVec A s (z, B) =
      ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) • (spinProj A k *ᵥ withSpin A s (dirVec z) (perp (dirVec z)) B) := by
  funext σ
  rw [spinProj_withSpin hs, flippedVec, cellVec_eq A z B hB k hk]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-! ### The sum over the flipped sites -/

private lemma weightProj_empty (χ : Fin 2 → ℂ) : weightProj (∅ : Finset V) χ 0 = 1 := by
  ext σ τ
  simp only [weightProj, Matrix.of_apply, Finset.powersetCard_zero, Finset.sum_singleton, prodVec, Finset.prod_empty,
    Matrix.one_apply, Finset.notMem_empty, not_false_eq_true, forall_const, map_one, mul_one]
  by_cases h : σ = τ
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right fun h' => h (funext h')]

/-- The sum over the sets of `ν` flipped sites, for the vectors `M (χ_B ⊗ φ_s)`. -/
private lemma frame_one {A : Finset V} {s : V} (hs : s ∉ A) {M : Op V} (hM : Supp (insert s A) M) (χ φ : Fin 2 → ℂ)
    (ν : ℕ) (Ψ : Cfg V → ℂ) :
    ∑ B ∈ A.powersetCard ν, partNorm (insert s A) (M *ᵥ withSpin A s χ φ B) Ψ =
      quad (M * (weightProj A χ ν * siteOp s (Matrix.vecMulVec φ (star φ))) * star M) Ψ := by
  have h := frame_sum (A := A) (A' := ∅) (Finset.disjoint_empty_right A) hs (Finset.notMem_empty s) (M := M)
    (by rwa [Finset.union_empty]) χ χ φ ν 0 Ψ
  have hp : ∀ σ : Cfg V, prodVec ∅ χ ∅ σ = 1 := fun σ => Finset.prod_empty
  simp only [Finset.union_empty, Finset.powersetCard_zero, Finset.sum_singleton, hp, mul_one, weightProj_empty] at h
  exact h

/-- `‖x + y‖² ≤ 2 ‖x‖² + 2 ‖y‖²` for the quadratic form of a projection. -/
private lemma quad_comb {T : Op V} (hT : IsPr T) (M N : Op V) (a c : ℝ) (Ψ : Cfg V → ℂ) :
    quad (((a : ℂ) • M + (c : ℂ) • N) * T * star ((a : ℂ) • M + (c : ℂ) • N)) Ψ ≤
      2 * a ^ 2 * quad (M * T * star M) Ψ + 2 * c ^ 2 * quad (N * T * star N) Ψ := by
  have e : ∀ K : Op V, quad (K * T * star K) Ψ = quad T (star K *ᵥ Ψ) := fun K => by
    have := quad_conj (star K) T Ψ
    rwa [star_star] at this
  have e2 : ∀ (b : ℝ) (K : Op V), quad (((b : ℂ) • K) * T * star ((b : ℂ) • K)) Ψ = b ^ 2 * quad (K * T * star K) Ψ := by
    intro b K
    have hb : star (b : ℂ) = b := Complex.conj_ofReal b
    rw [star_smul, hb, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← quad_smul]
    congr 2
    push_cast
    ring
  rw [e, star_add, Matrix.add_mulVec]
  refine (hT.quad_add_le _ _).trans (le_of_eq ?_)
  rw [← e, ← e, e2, e2]
  ring

/-! ### The integral over the direction -/

private lemma int_dir {M : (Fin 2 → ℂ) → Op V} (hM : Continuous M) (Ψ : Cfg V → ℂ) :
    ∫ z, quad (M (dirVec z)) Ψ ∂dirMeasure = quad (mint M) Ψ := by
  have hi : ∀ σ τ, Integrable (fun z : Dir => conj (Ψ σ) * M (dirVec z) σ τ * Ψ τ) dirMeasure := fun σ τ =>
    ((integrable_dir (cont_entry hM σ τ)).const_mul _).mul_const _
  have hre : ∀ f : Dir → ℂ, Integrable f dirMeasure → ∫ z, (f z).re ∂dirMeasure = (∫ z, f z ∂dirMeasure).re := fun f hf =>
    integral_re hf
  simp only [quad_expand]
  rw [hre _ (integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => hi σ τ)]
  congr 1
  rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => hi σ τ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ fun τ _ => hi σ τ]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [integral_mul_const, integral_const_mul]
  rfl

private lemma sum_few_sqn (A : Finset V) (Ψ : Cfg V → ℂ) :
    ∑ ν ∈ few A, quad (spinProj A (A.card - 2 * ν)) Ψ ≤ sqn Ψ := by
  have h := sum_few A 1 (Commute.one_right _) (fun Φ => by rw [quad_one]; exact sqn_nonneg Φ) Ψ
  simp only [quad_one] at h
  refine le_trans (le_of_eq ?_) h
  exact Finset.sum_congr rfl fun ν _ => (spinProj_pr A _).quad_eq Ψ

/-- A bound for the sums over the flipped sites, for every direction, gives a bound for the integral over the labels. -/
private lemma label_bound (A T : Finset V) (R : Label V → Cfg V → ℂ) (hR : ∀ σ, Measurable fun p => R p σ) (Ψ : Cfg V → ℂ)
    (G : ℕ → (Fin 2 → ℂ) → ℝ) (hG : ∀ ν, Continuous (G ν))
    (h : ∀ ν ∈ few A, ∀ z, ∑ B ∈ A.powersetCard ν, partNorm T (R (z, B)) Ψ ≤ G ν (dirVec z)) :
    Integrable (fun p : Label V => if p.2 ⊆ A ∧ 4 * p.2.card ≤ A.card then partNorm T (R p) Ψ else 0) (labelMeasure V) ∧
    ∫ p : Label V, (if p.2 ⊆ A ∧ 4 * p.2.card ≤ A.card then partNorm T (R p) Ψ else 0) ∂labelMeasure V ≤
      ∑ ν ∈ few A, ∫ z, G ν (dirVec z) ∂dirMeasure := by
  have : MeasurableSingletonClass (Finset V) := ⟨fun _ => trivial⟩
  have : IsFiniteMeasure (labelMeasure V) := labelMeasure_finite
  set f : Label V → ℝ := fun p => if p.2 ⊆ A ∧ 4 * p.2.card ≤ A.card then partNorm T (R p) Ψ else 0 with hf
  have hm : Measurable f :=
    Measurable.ite (measurable_flips_label fun B => B ⊆ A ∧ 4 * B.card ≤ A.card) (measurable_partNorm_fun T R hR Ψ)
      measurable_const
  have h0 : ∀ p, 0 ≤ f p := fun p => by
    simp only [hf]
    split_ifs
    · exact partNorm_nn _ _ _
    · exact le_rfl
  have hC := fun ν => (isCompact_closedBall (0 : Fin 2 → ℂ) 1).exists_bound_of_continuousOn (hG ν).continuousOn
  choose C hC using hC
  have hfew : ∀ B : Finset V, 4 * B.card ≤ A.card → B.card ∈ few A := fun B hB =>
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hB⟩
  have hle : ∀ p, f p ≤ ∑ ν ∈ few A, |C ν| := by
    rintro ⟨z, B⟩
    by_cases hB : B ⊆ A ∧ 4 * B.card ≤ A.card
    · have e : f (z, B) = partNorm T (R (z, B)) Ψ := ite_eq_left hB
      rw [e]
      have h1 := Finset.single_le_sum (f := fun B => partNorm T (R (z, B)) Ψ) (fun B _ => partNorm_nn _ _ _)
        (Finset.mem_powersetCard.2 ⟨hB.1, rfl⟩ : B ∈ A.powersetCard B.card)
      have h2 := h _ (hfew B hB.2) z
      have h3 := (le_abs_self _).trans ((hC B.card _ (dirVec_mem z)).trans (le_abs_self _))
      have h4 := Finset.single_le_sum (f := fun ν => |C ν|) (fun ν _ => abs_nonneg _) (hfew B hB.2)
      exact h1.trans (h2.trans (h3.trans h4))
    · have e : f (z, B) = 0 := ite_eq_right hB
      rw [e]
      exact Finset.sum_nonneg fun ν _ => abs_nonneg _
  have hint : Integrable f (labelMeasure V) := Integrable.of_bound (C := ∑ ν ∈ few A, |C ν|) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by rw [Real.norm_of_nonneg (h0 p)]; exact hle p)
  refine ⟨hint, ?_⟩
  have hint' : Integrable f (dirMeasure.prod Measure.count) := hint
  have hGi : ∀ ν, Integrable (fun z : Dir => G ν (dirVec z)) dirMeasure := fun ν => integrable_dir (hG ν)
  have e : ∫ p, f p ∂labelMeasure V = ∫ z, ∑ B, f (z, B) ∂dirMeasure := by
    refine (integral_prod f hint').trans (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_))
    exact integral_count _
  have hl := hint'.integral_prod_left
  simp only [integral_count] at hl
  rw [e, ← integral_finsetSum _ fun ν _ => hGi ν]
  refine integral_mono hl (integrable_finsetSum _ fun ν _ => hGi ν) fun z => ?_
  dsimp only
  rw [sum_labels A (fun B => f (z, B)) fun B hB => ite_eq_right hB]
  refine Finset.sum_le_sum fun ν hν => (le_of_eq ?_).trans (h ν hν z)
  refine Finset.sum_congr rfl fun B hB => ite_eq_left ?_
  obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 hB
  exact ⟨h1, by rw [h2]; exact (Finset.mem_filter.1 hν).2⟩

end HubbardTexture
