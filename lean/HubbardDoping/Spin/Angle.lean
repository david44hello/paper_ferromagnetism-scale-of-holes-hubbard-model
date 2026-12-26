-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Spin.OneCell

/-! # Two sets of spins with different directions -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Spin

open scoped BigOperators ComplexConjugate Matrix
open MeasureTheory Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sum of the singlet expectations over the ordered pairs of `T`. -/
def pairSum (T : Finset V) (Ψ : Cfg V → ℂ) : ℝ := ∑ p ∈ T, ∑ q ∈ T.erase p, pairE p q Ψ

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

private lemma partKernel_smul (A : Finset V) (c : ℂ) (ρ : Cfg V → ℂ) :
    partKernel A (c • ρ) = (((‖c‖ ^ 2 : ℝ)) : ℂ) • partKernel A ρ := by
  have hc : c * conj c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  ext σ τ
  simp only [partKernel, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  split_ifs
  · rw [← hc]; ring
  · rw [mul_zero]

/-- The matrix form of `sum_partNorm_cellVec`. -/
private lemma sum_partKernel_cellVec (A : Finset V) (z : Dir) (ν : ℕ) (hν : 2 * ν ≤ A.card) :
    ∑ B ∈ A.powersetCard ν, partKernel A (cellVec A (z, B)) =
      (((A.card - 2 * ν : ℕ) : ℂ) + 1) • topProj A (dirVec z) ν := by
  have hPstar : (spinProj A (A.card - 2 * ν)).conjTranspose = spinProj A (A.card - 2 * ν) :=
    ((spinProj_facts A).1 (A.card - 2 * ν)).1
  have hPid := ((spinProj_facts A).1 (A.card - 2 * ν)).2.1
  have hcomm := spinProj_commute A (A.card - 2 * ν) _ (weightProj_facts A (dirVec z) (dirVec_unit z) ν).2.2.2
  have hcell : ∀ B ∈ A.powersetCard ν, partKernel A (cellVec A (z, B)) =
      (((A.card - 2 * ν : ℕ) : ℂ) + 1) • (spinProj A (A.card - 2 * ν) * partKernel A (prodVec A (dirVec z) B) *
        spinProj A (A.card - 2 * ν)) := by
    intro B hB
    obtain ⟨hBA, hcard⟩ := Finset.mem_powersetCard.mp hB
    have h1 : cellVec A (z, B) = ((Real.sqrt ((A.card - 2 * ν : ℕ) + 1) : ℝ) : ℂ) •
        (spinProj A (A.card - 2 * ν) *ᵥ prodVec A (dirVec z) B) := by
      simp [cellVec, hBA, hcard, hν]
    have h2 : ‖((Real.sqrt ((A.card - 2 * ν : ℕ) + 1) : ℝ) : ℂ)‖ ^ 2 = ((A.card - 2 * ν : ℕ) : ℝ) + 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sq_sqrt (by positivity)
    rw [h1, partKernel_smul, h2, partKernel_mulVec A _ (spinProj_block A _), hPstar]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hcell, ← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, sum_partKernel_prodVec,
    topProj, mul_assoc, ← hcomm.eq, ← mul_assoc, hPid]

private lemma dependsOn_of_update (A : Finset V) (f : Cfg V → ℂ)
    (h : ∀ x, x ∉ A → ∀ σ i, f (Function.update σ x i) = f σ) : DependsOn f (A : Set V) := by
  intro σ σ' hs
  have key : ∀ S : Finset V, (∀ x ∈ S, x ∉ A) → f (S.piecewise σ' σ) = f σ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; rw [Finset.piecewise_empty]
    | @insert x S hx ih =>
      intro hS
      rw [Finset.piecewise_insert, h x (hS x (Finset.mem_insert_self x S))]
      exact ih fun y hy => hS y (Finset.mem_insert_of_mem hy)
  rw [← key Aᶜ fun x hx => Finset.mem_compl.1 hx]
  congr 1
  funext y
  by_cases hy : y ∈ A
  · rw [Finset.piecewise_eq_of_notMem _ _ _ (fun hc => Finset.mem_compl.1 hc hy)]
    exact hs y hy
  · rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_compl.2 hy)]

/-- The operator that sets the spin at `x` to `i`. -/
private lemma siteOp_set (x : V) (i : Fin 2) (φ : Cfg V → ℂ) (σ : Cfg V) :
    (siteOp x (Matrix.of fun _ b => if b = i then (1 : ℂ) else 0) *ᵥ φ) σ = φ (Function.update σ x i) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Function.update σ x i)]
  · have h : ∀ y, y ≠ x → σ y = Function.update σ x i y := fun y hy => (Function.update_of_ne hy i σ).symm
    simp only [siteOp, Matrix.of_apply]
    rw [ite_eq_left h, Function.update_self, ite_eq_left rfl, one_mul]
  · intro τ _ hτ
    simp only [siteOp, Matrix.of_apply]
    by_cases h : ∀ y, y ≠ x → σ y = τ y
    · rw [ite_eq_left h]
      by_cases hi : τ x = i
      · exfalso
        apply hτ
        funext y
        by_cases hy : y = x
        · subst hy; rw [Function.update_self, hi]
        · rw [Function.update_of_ne hy, h y hy]
      · rw [ite_eq_right hi, zero_mul]
    · rw [ite_eq_right h, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma spinProj_mulVec_dependsOn (A : Finset V) (k : ℕ) (ρ : Cfg V → ℂ) (hρ : DependsOn ρ (A : Set V)) :
    DependsOn (spinProj A k *ᵥ ρ) (A : Set V) := by
  apply dependsOn_of_update
  intro x hx σ i
  have hc := (spinProj_commute_siteOp_outside A k x hx (Matrix.of fun _ b => if b = i then (1 : ℂ) else 0)).eq
  have h1 : siteOp x (Matrix.of fun _ b => if b = i then (1 : ℂ) else 0) *ᵥ ρ = ρ := by
    funext τ
    rw [siteOp_set]
    apply hρ
    intro y hy
    have hne : y ≠ x := by
      rintro rfl
      exact hx hy
    rw [Function.update_of_ne hne]
  rw [← siteOp_set x i (spinProj A k *ᵥ ρ) σ, Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, h1]

private lemma cellVec_dependsOn (A : Finset V) (p : Label V) : DependsOn (cellVec A p) (A : Set V) := by
  have h : DependsOn (prodVec A (dirVec p.1) p.2) (A : Set V) := by
    intro σ τ hs
    exact Finset.prod_congr rfl fun y hy => by rw [hs y hy]
  unfold cellVec
  split_ifs
  · intro σ τ hs
    rw [Pi.smul_apply, Pi.smul_apply, spinProj_mulVec_dependsOn A _ _ h hs]
  · intro σ τ _
    rfl

/-- The kernel of a product of vectors on disjoint sets of sites is the product of the kernels. -/
private lemma partKernel_mul {A A' : Finset V} (hd : Disjoint A A') (ρ ρ' : Cfg V → ℂ)
    (h : DependsOn ρ (A : Set V)) (h' : DependsOn ρ' (A' : Set V)) :
    partKernel (A ∪ A') (fun σ => ρ σ * ρ' σ) = partKernel A ρ * partKernel A' ρ' := by
  ext σ τ
  rw [Matrix.mul_apply]
  have hdis : ∀ y, y ∈ A → y ∉ A' := fun y hy hy' => Finset.disjoint_left.1 hd hy hy'
  rw [Finset.sum_eq_single (A.piecewise τ σ)]
  · have h1 : sameOutside A σ (A.piecewise τ σ) := fun y hy => (Finset.piecewise_eq_of_notMem _ _ _ hy).symm
    have h2 : ρ (A.piecewise τ σ) = ρ τ := h fun y hy => Finset.piecewise_eq_of_mem _ _ _ hy
    have h3 : ρ' (A.piecewise τ σ) = ρ' σ := h' fun y hy =>
      Finset.piecewise_eq_of_notMem _ _ _ fun hy' => hdis y hy' hy
    have h4 : sameOutside A' (A.piecewise τ σ) τ ↔ sameOutside (A ∪ A') σ τ := by
      constructor
      · intro hh y hy
        rw [Finset.mem_union, not_or] at hy
        rw [← hh y hy.2, Finset.piecewise_eq_of_notMem _ _ _ hy.1]
      · intro hh y hy
        by_cases hyA : y ∈ A
        · exact Finset.piecewise_eq_of_mem _ _ _ hyA
        · rw [Finset.piecewise_eq_of_notMem _ _ _ hyA]
          exact hh y fun hu => (Finset.mem_union.1 hu).elim hyA hy
    simp only [partKernel, Matrix.of_apply]
    rw [ite_eq_left h1, h2, h3]
    by_cases hs : sameOutside (A ∪ A') σ τ
    · rw [ite_eq_left hs, ite_eq_left (h4.2 hs), map_mul]; ring
    · rw [ite_eq_right hs, ite_eq_right fun hh => hs (h4.1 hh), mul_zero]
  · intro κ _ hκ
    simp only [partKernel, Matrix.of_apply]
    by_cases h1 : sameOutside A σ κ
    · by_cases h2 : sameOutside A' κ τ
      · exfalso
        apply hκ
        funext y
        by_cases hy : y ∈ A
        · rw [Finset.piecewise_eq_of_mem _ _ _ hy, h2 y (hdis y hy)]
        · rw [Finset.piecewise_eq_of_notMem _ _ _ hy, h1 y hy]
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  · intro hn; exact absurd (Finset.mem_univ _) hn

private lemma partKernel_commute {A A' : Finset V} (hd : Disjoint A A') (ρ ρ' : Cfg V → ℂ)
    (h : DependsOn ρ (A : Set V)) (h' : DependsOn ρ' (A' : Set V)) :
    Commute (partKernel A ρ) (partKernel A' ρ') := by
  rw [commute_iff_eq, ← partKernel_mul hd ρ ρ' h h', ← partKernel_mul hd.symm ρ' ρ h' h, Finset.union_comm]
  congr 1
  funext σ
  exact mul_comm _ _

/-- Highest weight projections of disjoint sets of sites commute. -/
theorem topProj_commute_of_disjoint {A A' : Finset V} (hd : Disjoint A A') (z z' : Dir) (ν ν' : ℕ)
    (hν : 2 * ν ≤ A.card) (hν' : 2 * ν' ≤ A'.card) :
    Commute (topProj A (dirVec z) ν) (topProj A' (dirVec z') ν') := by
  have hc : ∀ n : ℕ, (n : ℂ) + 1 ≠ 0 := fun n => Nat.cast_add_one_ne_zero n
  have e : ∀ (C : Finset V) (w : Dir) (l : ℕ), 2 * l ≤ C.card → topProj C (dirVec w) l =
      (((C.card - 2 * l : ℕ) : ℂ) + 1)⁻¹ • ∑ B ∈ C.powersetCard l, partKernel C (cellVec C (w, B)) := by
    intro C w l hl
    rw [sum_partKernel_cellVec C w l hl, smul_smul, inv_mul_cancel₀ (hc _), one_smul]
  rw [e A z ν hν, e A' z' ν' hν']
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  refine Commute.sum_left _ _ _ fun B _ => Commute.sum_right _ _ _ fun B' _ => ?_
  exact partKernel_commute hd _ _ (cellVec_dependsOn A _) (cellVec_dependsOn A' _)

private lemma quad_real_smul (c : ℝ) (M : Op V) (Ψ : Cfg V → ℂ) : quad ((c : ℂ) • M) Ψ = c * quad M Ψ := by
  unfold quad
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- The sum of `|⟨b_{χ,B} b_{χ',B'}, Ψ⟩|²` over the sets `B`, `B'` with `ν` and `ν'` elements. -/
theorem sum_partNorm_cellVec_mul {A A' : Finset V} (hd : Disjoint A A') (z z' : Dir) (ν ν' : ℕ)
    (hν : 2 * ν ≤ A.card) (hν' : 2 * ν' ≤ A'.card) (Ψ : Cfg V → ℂ) :
    ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν',
      partNorm (A ∪ A') (fun σ => cellVec A (z, B) σ * cellVec A' (z', B') σ) Ψ =
      (((A.card - 2 * ν : ℕ) : ℝ) + 1) * (((A'.card - 2 * ν' : ℕ) : ℝ) + 1) *
        quad (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') Ψ := by
  have h1 : ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν',
      partKernel (A ∪ A') (fun σ => cellVec A (z, B) σ * cellVec A' (z', B') σ) =
      ((((((A.card - 2 * ν : ℕ) : ℝ) + 1) * (((A'.card - 2 * ν' : ℕ) : ℝ) + 1) : ℝ)) : ℂ) •
        (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') := by
    have h2 : ∀ B B', partKernel (A ∪ A') (fun σ => cellVec A (z, B) σ * cellVec A' (z', B') σ) =
        partKernel A (cellVec A (z, B)) * partKernel A' (cellVec A' (z', B')) := fun B B' =>
      partKernel_mul hd _ _ (cellVec_dependsOn A _) (cellVec_dependsOn A' _)
    simp only [h2]
    rw [← Finset.sum_mul_sum, sum_partKernel_cellVec A z ν hν, sum_partKernel_cellVec A' z' ν' hν', smul_mul_smul_comm]
    push_cast
    rfl
  rw [← quad_real_smul, ← h1, quad_finset_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [quad_finset_sum]
  exact Finset.sum_congr rfl fun B' _ => partNorm_eq_quad_partKernel _ _ _

/-! ### The product of two total spins -/

/-- `∑ {S_a, S_b} {S'_a, S'_b} = 4 X² + 2 X` with `X = ∑ S_a S'_a`. -/
private lemma double_dot (S S' : Fin 3 → Op V) (hc : ∀ a b, S' a * S b = S b * S' a)
    (h : ∀ a, S a * S (a + 1) - S (a + 1) * S a = Complex.I • S (a + 2))
    (h' : ∀ a, S' a * S' (a + 1) - S' (a + 1) * S' a = Complex.I • S' (a + 2)) :
    ∑ a, ∑ b, (S a * S b + S b * S a) * (S' a * S' b + S' b * S' a) =
      (4 : ℂ) • ((∑ a, S a * S' a) * ∑ a, S a * S' a) + (2 : ℂ) • ∑ a, S a * S' a := by
  have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have mv : ∀ a b, S a * S' a * (S b * S' b) = S a * S b * (S' a * S' b) := by
    intro a b
    rw [mul_assoc, ← mul_assoc (S' a), hc a b, mul_assoc, mul_assoc]
  have sq : (∑ a, S a * S' a) * (∑ a, S a * S' a) = ∑ a, ∑ b, S a * S b * (S' a * S' b) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mv a b
  have sq' : ∑ a, ∑ b, S b * S a * (S' b * S' a) = ∑ a, ∑ b, S a * S b * (S' a * S' b) := Finset.sum_comm
  have cr : ∑ a, ∑ b, S b * S a * (S' a * S' b) = ∑ a, ∑ b, S a * S b * (S' b * S' a) := Finset.sum_comm
  have cross : ∑ a, ∑ b, S a * S b * (S' b * S' a) =
      (∑ a, ∑ b, S a * S b * (S' a * S' b)) + ∑ a, S a * S' a := by
    have e0 : S 0 * S 1 = S 1 * S 0 + Complex.I • S 2 := sub_eq_iff_eq_add'.1 (h 0)
    have e1 : S 1 * S 2 = S 2 * S 1 + Complex.I • S 0 := sub_eq_iff_eq_add'.1 (h 1)
    have e2 : S 2 * S 0 = S 0 * S 2 + Complex.I • S 1 := sub_eq_iff_eq_add'.1 (h 2)
    have f0 : S' 0 * S' 1 = S' 1 * S' 0 + Complex.I • S' 2 := sub_eq_iff_eq_add'.1 (h' 0)
    have f1 : S' 1 * S' 2 = S' 2 * S' 1 + Complex.I • S' 0 := sub_eq_iff_eq_add'.1 (h' 1)
    have f2 : S' 2 * S' 0 = S' 0 * S' 2 + Complex.I • S' 1 := sub_eq_iff_eq_add'.1 (h' 2)
    simp only [Fin.sum_univ_three]
    rw [e0, e1, e2, f0, f1, f2]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, hII]
    module
  have ex : ∀ a b, (S a * S b + S b * S a) * (S' a * S' b + S' b * S' a) =
      S a * S b * (S' a * S' b) + S a * S b * (S' b * S' a) + S b * S a * (S' a * S' b) +
        S b * S a * (S' b * S' a) := by
    intro a b; simp only [add_mul, mul_add]; abel
  simp only [ex, Finset.sum_add_distrib]
  rw [sq', cr, cross, sq]
  module

/-- `∑ ({S_a, S_b} + c δ) ({S'_a, S'_b} + c' δ)`. -/
private lemma double_dot_delta (S S' : Fin 3 → Op V) (c c' : ℂ) (hc : ∀ a b, S' a * S b = S b * S' a)
    (h : ∀ a, S a * S (a + 1) - S (a + 1) * S a = Complex.I • S (a + 2))
    (h' : ∀ a, S' a * S' (a + 1) - S' (a + 1) * S' a = Complex.I • S' (a + 2)) :
    ∑ a, ∑ b, (S a * S b + S b * S a + (if a = b then c else 0) • (1 : Op V)) *
        (S' a * S' b + S' b * S' a + (if a = b then c' else 0) • (1 : Op V)) =
      (4 : ℂ) • ((∑ a, S a * S' a) * ∑ a, S a * S' a) + (2 : ℂ) • ∑ a, S a * S' a +
        (2 * c') • ∑ a, S a * S a + (2 * c) • ∑ a, S' a * S' a + (3 * c * c') • (1 : Op V) := by
  have ex : ∀ a b, (S a * S b + S b * S a + (if a = b then c else 0) • (1 : Op V)) *
        (S' a * S' b + S' b * S' a + (if a = b then c' else 0) • (1 : Op V)) =
      (S a * S b + S b * S a) * (S' a * S' b + S' b * S' a) +
        (if a = b then (2 * c') • (S a * S a) + (2 * c) • (S' a * S' a) + (c * c') • (1 : Op V) else 0) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp only [ite_true, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
      module
    · simp only [ite_eq_right hab, zero_smul, add_zero]
  simp only [ex, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [double_dot S S' hc h h', ← Finset.smul_sum, ← Finset.smul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module

/-- `S_A · S_{A'}`. -/
private def dotAA (A A' : Finset V) : Op V := ∑ a, spinA A a * spinA A' a

private lemma totSq_union {A A' : Finset V} (hd : Disjoint A A') :
    totSq (A ∪ A') = totSq A + totSq A' + (2 : ℂ) • dotAA A A' := by
  have h : ∀ a, spinA (A ∪ A') a = spinA A a + spinA A' a := fun a => Finset.sum_union hd
  have hc : ∀ a, spinA A' a * spinA A a = spinA A a * spinA A' a := fun a =>
    (spinA_commute_of_disjoint hd a a).eq.symm
  unfold totSq dotAA
  rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h, add_mul, mul_add, mul_add, hc]
  module

/-- The projection onto total spin `(|T| - 2 μ)/2`. -/
private def sector (T : Finset V) (μ : ℕ) : Op V := spinProj T (T.card - 2 * μ)

/-- The eigenvalue of `S²` for the total spin `(n - 2 μ)/2`. -/
private def casimir (n μ : ℕ) : ℝ := ((n - 2 * μ : ℕ) : ℝ) / 2 * (((n - 2 * μ : ℕ) : ℝ) / 2 + 1)

private lemma sector_eigen (T : Finset V) (μ : ℕ) : totSq T * sector T μ = (casimir T.card μ : ℂ) • sector T μ :=
  ((spinProj_facts T).1 _).2.2

private lemma sector_star (T : Finset V) (μ : ℕ) : star (sector T μ) = sector T μ := ((spinProj_facts T).1 _).1
private lemma sector_sq (T : Finset V) (μ : ℕ) : sector T μ * sector T μ = sector T μ := ((spinProj_facts T).1 _).2.1
private lemma sector_sum (T : Finset V) : ∑ μ ∈ Finset.range (T.card / 2 + 1), sector T μ = 1 :=
  (spinProj_facts T).2.2.2

private lemma sector_ne (T : Finset V) {μ μ' : ℕ} (hμ : μ ∈ Finset.range (T.card / 2 + 1))
    (hμ' : μ' ∈ Finset.range (T.card / 2 + 1)) (h : μ ≠ μ') : sector T μ * sector T μ' = 0 := by
  apply (spinProj_facts T).2.1
  rw [Finset.mem_range] at hμ hμ'
  omega

private lemma sector_spin_commute {A A' : Finset V} (hd : Disjoint A A') (ν : ℕ) (a : Fin 3) :
    Commute (sector A ν) (spinA A' a) := by
  refine spinProj_commute A _ _ ?_
  exact Commute.sum_left _ _ _ fun b _ => (spinA_commute_of_disjoint hd b a).mul_left (spinA_commute_of_disjoint hd b a)

private lemma sector_totSq_commute {A A' : Finset V} (hd : Disjoint A A') (ν : ℕ) :
    Commute (sector A ν) (totSq A') :=
  Commute.sum_right _ _ _ fun a _ => (sector_spin_commute hd ν a).mul_right (sector_spin_commute hd ν a)

private lemma sector_commute {A A' : Finset V} (hd : Disjoint A A') (ν ν' : ℕ) :
    Commute (sector A ν) (sector A' ν') :=
  (spinProj_commute A' _ _ (sector_totSq_commute hd ν).symm).symm

private lemma sector_sub_commute {A T : Finset V} (h : A ⊆ T) (ν μ : ℕ) : Commute (sector A ν) (sector T μ) := by
  have h1 : Commute (totSq A) (totSq T) := Commute.sum_right _ _ _ fun a _ =>
    (totSq_commute_of_subset h a).mul_right (totSq_commute_of_subset h a)
  exact (spinProj_commute T _ _ (spinProj_commute A _ _ h1).symm).symm

/-- The projection onto given total spins of `A`, `A'` and `A ∪ A'`. -/
private def tri (A A' : Finset V) (ν ν' μ : ℕ) : Op V := sector A ν * sector A' ν' * sector (A ∪ A') μ

/-- The eigenvalue of `S_A · S_{A'}`. -/
private def dotVal (n n' N ν ν' μ : ℕ) : ℝ := (casimir N μ - casimir n ν - casimir n' ν') / 2

section
variable {A A' : Finset V} (hd : Disjoint A A') (ν ν' μ : ℕ)

private lemma tri_A : totSq A * tri A A' ν ν' μ = (casimir A.card ν : ℂ) • tri A A' ν ν' μ := by
  rw [tri, ← mul_assoc, ← mul_assoc, sector_eigen, smul_mul_assoc, smul_mul_assoc]

private lemma tri_comm : sector A ν * sector A' ν' * sector (A ∪ A') μ =
    sector (A ∪ A') μ * (sector A ν * sector A' ν') :=
  ((sector_sub_commute Finset.subset_union_left ν μ).mul_left
    (sector_sub_commute Finset.subset_union_right ν' μ)).eq

private lemma tri_T : totSq (A ∪ A') * tri A A' ν ν' μ = (casimir (A ∪ A').card μ : ℂ) • tri A A' ν ν' μ := by
  rw [tri, tri_comm, ← mul_assoc, sector_eigen, smul_mul_assoc]

include hd

private lemma tri_A' : totSq A' * tri A A' ν ν' μ = (casimir A'.card ν' : ℂ) • tri A A' ν ν' μ := by
  rw [tri, ← mul_assoc, ← mul_assoc, ← (sector_totSq_commute hd ν).eq, mul_assoc (sector A ν), sector_eigen,
    mul_smul_comm, smul_mul_assoc]

private lemma tri_dot : dotAA A A' * tri A A' ν ν' μ =
    (dotVal A.card A'.card (A ∪ A').card ν ν' μ : ℂ) • tri A A' ν ν' μ := by
  have h : dotAA A A' = (1 / 2 : ℂ) • (totSq (A ∪ A') - totSq A - totSq A') := by
    rw [totSq_union hd]; module
  rw [h, smul_mul_assoc, sub_mul, sub_mul, tri_A, tri_A' hd, tri_T, ← sub_smul, ← sub_smul, smul_smul, dotVal]
  congr 1
  push_cast
  ring

private lemma tri_one : (∑ a, spinA A a * sector A ν * (spinA A' a * sector A' ν')) * sector (A ∪ A') μ =
    (dotVal A.card A'.card (A ∪ A').card ν ν' μ : ℂ) • tri A A' ν ν' μ := by
  rw [← tri_dot hd, dotAA, tri, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc (spinA A a), ← mul_assoc (sector A ν), (sector_spin_commute hd ν a).eq]
  simp only [mul_assoc]

private lemma tri_two (c c' : ℂ) : (∑ a, ∑ b,
    (spinA A a * spinA A b + spinA A b * spinA A a + (if a = b then c else 0) • (1 : Op V)) * sector A ν *
      ((spinA A' a * spinA A' b + spinA A' b * spinA A' a + (if a = b then c' else 0) • (1 : Op V)) * sector A' ν')) *
        sector (A ∪ A') μ =
    (4 * (dotVal A.card A'.card (A ∪ A').card ν ν' μ : ℂ) ^ 2 + 2 * (dotVal A.card A'.card (A ∪ A').card ν ν' μ : ℂ) +
      2 * c' * (casimir A.card ν : ℂ) + 2 * c * (casimir A'.card ν' : ℂ) + 3 * c * c') • tri A A' ν ν' μ := by
  have hQ : ∀ a b, Commute (sector A ν)
      (spinA A' a * spinA A' b + spinA A' b * spinA A' a + (if a = b then c' else 0) • (1 : Op V)) := by
    intro a b
    have ha := sector_spin_commute hd ν a
    have hb := sector_spin_commute hd ν b
    exact ((ha.mul_right hb).add_right (hb.mul_right ha)).add_right ((Commute.one_right _).smul_right _)
  have h1 : (∑ a, ∑ b,
    (spinA A a * spinA A b + spinA A b * spinA A a + (if a = b then c else 0) • (1 : Op V)) * sector A ν *
      ((spinA A' a * spinA A' b + spinA A' b * spinA A' a + (if a = b then c' else 0) • (1 : Op V)) * sector A' ν')) *
        sector (A ∪ A') μ = (∑ a, ∑ b,
    (spinA A a * spinA A b + spinA A b * spinA A a + (if a = b then c else 0) • (1 : Op V)) *
      (spinA A' a * spinA A' b + spinA A' b * spinA A' a + (if a = b then c' else 0) • (1 : Op V))) *
        tri A A' ν ν' μ := by
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h2 := (hQ a b).eq
    generalize spinA A' a * spinA A' b + spinA A' b * spinA A' a + (if a = b then c' else 0) • (1 : Op V) = Q' at *
    generalize spinA A a * spinA A b + spinA A b * spinA A a + (if a = b then c else 0) • (1 : Op V) = Q at *
    rw [tri, mul_assoc Q, ← mul_assoc (sector A ν), h2]
    simp only [mul_assoc]
  rw [h1, double_dot_delta (spinA A) (spinA A') c c' (fun a b => (spinA_commute_of_disjoint hd b a).eq.symm)
    (spinA_comm A) (spinA_comm A')]
  change ((4 : ℂ) • (dotAA A A' * dotAA A A') + (2 : ℂ) • dotAA A A' + (2 * c') • totSq A + (2 * c) • totSq A' +
    (3 * c * c') • (1 : Op V)) * tri A A' ν ν' μ = _
  simp only [add_mul, smul_mul_assoc, mul_assoc (dotAA A A'), tri_dot hd, tri_A, tri_A' hd, mul_smul_comm, one_mul]
  module

end

/-! ### Integrals over two directions -/

private lemma complex_norm_sq (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = conj w * w := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

private lemma dirVec_mem_ball (z : Dir) : dirVec z ∈ Metric.closedBall (0 : Fin 2 → ℂ) 1 := by
  have hsum : ‖dirVec z 0‖ ^ 2 + ‖dirVec z 1‖ ^ 2 = 1 := by
    have h := dirVec_unit z
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply] at h
    change conj (dirVec z 0) * dirVec z 0 + conj (dirVec z 1) * dirVec z 1 = 1 at h
    rw [← complex_norm_sq, ← complex_norm_sq] at h
    exact_mod_cast h
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  intro i
  fin_cases i
  · change ‖dirVec z 0‖ ≤ 1
    nlinarith [sq_nonneg ‖dirVec z 1‖, norm_nonneg (dirVec z 0)]
  · change ‖dirVec z 1‖ ≤ 1
    nlinarith [sq_nonneg ‖dirVec z 0‖, norm_nonneg (dirVec z 1)]

/-- The product measure for two directions. -/
private def twoDir : Measure (Dir × Dir) := dirMeasure.prod dirMeasure

private instance : IsProbabilityMeasure twoDir := by
  unfold twoDir; infer_instance

/-- The two unit vectors of a pair of labels. -/
private def twoVec (w : Dir × Dir) : (Fin 2 → ℂ) × (Fin 2 → ℂ) := (dirVec w.1, dirVec w.2)

private lemma measurable_twoVec : Measurable twoVec :=
  (measurable_dirVec.comp measurable_fst).prodMk (measurable_dirVec.comp measurable_snd)

private lemma integrable_twoVec {E : Type*} [NormedAddCommGroup E] (g : (Fin 2 → ℂ) × (Fin 2 → ℂ) → E)
    (hg : Continuous g) : Integrable (fun w => g (twoVec w)) twoDir := by
  have hcompact : IsCompact (Metric.closedBall (0 : Fin 2 → ℂ) 1 ×ˢ Metric.closedBall (0 : Fin 2 → ℂ) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image hg.norm.continuousOn
  refine Integrable.of_bound (hg.comp_aestronglyMeasurable measurable_twoVec.aestronglyMeasurable) M ?_
  exact ae_of_all _ fun w => hM ⟨twoVec w, ⟨dirVec_mem_ball _, dirVec_mem_ball _⟩, rfl⟩

private lemma continuous_nvec (a : Fin 3) : Continuous fun χ : Fin 2 → ℂ => nvec χ a := by
  unfold nvec
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply]
  fun_prop

private lemma continuous_angle : Continuous fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) => angle p.1 p.2 := by
  unfold angle ip
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply]
  fun_prop

/-- Real and imaginary parts of the components of the unit vectors. -/
private lemma nvec_formula (χ : Fin 2 → ℂ) :
    nvec χ 0 = 2 * ((χ 0).re * (χ 1).re + (χ 0).im * (χ 1).im) ∧
    nvec χ 1 = 2 * ((χ 0).re * (χ 1).im - (χ 0).im * (χ 1).re) ∧
    nvec χ 2 = (χ 0).re ^ 2 + (χ 0).im ^ 2 - (χ 1).re ^ 2 - (χ 1).im ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [nvec, sigma, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

private lemma unit_formula (χ : Fin 2 → ℂ) (h : ip χ χ = 1) :
    (χ 0).re ^ 2 + (χ 0).im ^ 2 + (χ 1).re ^ 2 + (χ 1).im ^ 2 = 1 := by
  have h1 := congrArg Complex.re h
  simp [ip, dotProduct, Fin.sum_univ_two] at h1
  linarith

private lemma ip_formula (χ χ' : Fin 2 → ℂ) : ‖ip χ χ'‖ ^ 2 =
    ((χ 0).re * (χ' 0).re + (χ 0).im * (χ' 0).im + (χ 1).re * (χ' 1).re + (χ 1).im * (χ' 1).im) ^ 2 +
      ((χ 0).re * (χ' 0).im - (χ 0).im * (χ' 0).re + (χ 1).re * (χ' 1).im - (χ 1).im * (χ' 1).re) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [ip, dotProduct, Fin.sum_univ_two]
  ring

/-- `t = (1 - n · n') / 2`. -/
theorem angle_eq_nvec (χ χ' : Fin 2 → ℂ) (h : ip χ χ = 1) (h' : ip χ' χ' = 1) :
    angle χ χ' = (1 - ∑ a, nvec χ a * nvec χ' a) / 2 := by
  obtain ⟨a0, a1, a2⟩ := nvec_formula χ
  obtain ⟨b0, b1, b2⟩ := nvec_formula χ'
  have u := unit_formula χ h
  have u' := unit_formula χ' h'
  rw [angle, ip_formula, Fin.sum_univ_three, a0, a1, a2, b0, b1, b2]
  generalize (χ 0).re = x0 at *
  generalize (χ 0).im = y0 at *
  generalize (χ 1).re = x1 at *
  generalize (χ 1).im = y1 at *
  generalize (χ' 0).re = x0' at *
  generalize (χ' 0).im = y0' at *
  generalize (χ' 1).re = x1' at *
  generalize (χ' 1).im = y1' at *
  have e : (x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2) * (x0' ^ 2 + y0' ^ 2 + x1' ^ 2 + y1' ^ 2) = 1 := by rw [u, u', one_mul]
  linear_combination (-1 / 2 : ℝ) * e

/-- `0 ≤ t` for unit vectors. -/
theorem angle_dir_nonneg (χ χ' : Fin 2 → ℂ) (h : ip χ χ = 1) (h' : ip χ' χ' = 1) : 0 ≤ angle χ χ' := by
  have u := unit_formula χ h
  have u' := unit_formula χ' h'
  rw [angle, ip_formula]
  generalize (χ 0).re = x0 at *
  generalize (χ 0).im = y0 at *
  generalize (χ 1).re = x1 at *
  generalize (χ 1).im = y1 at *
  generalize (χ' 0).re = x0' at *
  generalize (χ' 0).im = y0' at *
  generalize (χ' 1).re = x1' at *
  generalize (χ' 1).im = y1' at *
  have e : (x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2) * (x0' ^ 2 + y0' ^ 2 + x1' ^ 2 + y1' ^ 2) = 1 := by rw [u, u', one_mul]
  have k : 1 - ((x0 * x0' + y0 * y0' + x1 * x1' + y1 * y1') ^ 2 + (x0 * y0' - y0 * x0' + x1 * y1' - y1 * x1') ^ 2) =
      (x0 * x1' - y0 * y1' - x1 * x0' + y1 * y0') ^ 2 + (x0 * y1' + y0 * x1' - x1 * y0' - y1 * x0') ^ 2 := by
    linear_combination -e
  rw [k]
  positivity

/-- The matrix of the integrals of `c(χ) P_j W_ν(χ)`. -/
private def av (A : Finset V) (ν : ℕ) (c : (Fin 2 → ℂ) → ℂ) : Op V :=
  Matrix.of fun σ τ => ∫ z, c (dirVec z) * topProj A (dirVec z) ν σ τ ∂dirMeasure

/-- `F F'` for two unit vectors. -/
private def topTwo (A A' : Finset V) (ν ν' : ℕ) (p : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : Op V :=
  topProj A p.1 ν * topProj A' p.2 ν'

private lemma continuous_topTwo (A A' : Finset V) (ν ν' : ℕ) (σ τ : Cfg V) :
    Continuous fun p => topTwo A A' ν ν' p σ τ := by
  simp only [topTwo, Matrix.mul_apply]
  exact continuous_finsetSum _ fun κ _ =>
    ((continuous_topProj A ν σ κ).comp continuous_fst).mul ((continuous_topProj A' ν' κ τ).comp continuous_snd)

/-- The matrix of the integrals of `g(χ, χ') F F'`. -/
private def avTwo (A A' : Finset V) (ν ν' : ℕ) (g : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) : Op V :=
  Matrix.of fun σ τ => ∫ w, g (twoVec w) * topTwo A A' ν ν' (twoVec w) σ τ ∂twoDir

private lemma avTwo_add (A A' : Finset V) (ν ν' : ℕ) (g g' : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (hg : Continuous g)
    (hg' : Continuous g') : avTwo A A' ν ν' (fun p => g p + g' p) = avTwo A A' ν ν' g + avTwo A A' ν ν' g' := by
  ext σ τ
  simp only [avTwo, Matrix.of_apply, Matrix.add_apply, add_mul]
  exact integral_add (integrable_twoVec _ (hg.mul (continuous_topTwo A A' ν ν' σ τ)))
    (integrable_twoVec _ (hg'.mul (continuous_topTwo A A' ν ν' σ τ)))

private lemma avTwo_smul (A A' : Finset V) (ν ν' : ℕ) (r : ℂ) (g : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) :
    avTwo A A' ν ν' (fun p => r * g p) = r • avTwo A A' ν ν' g := by
  ext σ τ
  simp only [avTwo, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul _ _

private lemma avTwo_sum (A A' : Finset V) (ν ν' : ℕ) {ι : Type*} (s : Finset ι)
    (g : ι → (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (hg : ∀ i, Continuous (g i)) :
    avTwo A A' ν ν' (fun p => ∑ i ∈ s, g i p) = ∑ i ∈ s, avTwo A A' ν ν' (g i) := by
  ext σ τ
  simp only [avTwo, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => integrable_twoVec _ ((hg i).mul (continuous_topTwo A A' ν ν' σ τ))

/-- Fubini for the matrix elements. -/
private lemma avTwo_mul (A A' : Finset V) (ν ν' : ℕ) (c c' : (Fin 2 → ℂ) → ℂ) (hc : Continuous c) (hc' : Continuous c') :
    avTwo A A' ν ν' (fun p => c p.1 * c' p.2) = av A ν c * av A' ν' c' := by
  ext σ τ
  simp only [avTwo, av, Matrix.of_apply, Matrix.mul_apply, topTwo, Finset.mul_sum]
  have h1 : ∀ κ, Continuous fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) =>
      c p.1 * c' p.2 * (topProj A p.1 ν σ κ * topProj A' p.2 ν' κ τ) := fun κ =>
    ((hc.comp continuous_fst).mul (hc'.comp continuous_snd)).mul
      (((continuous_topProj A ν σ κ).comp continuous_fst).mul ((continuous_topProj A' ν' κ τ).comp continuous_snd))
  rw [integral_finsetSum _ fun κ _ => integrable_twoVec _ (h1 κ)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← integral_prod_mul (fun z => c (dirVec z) * topProj A (dirVec z) ν σ κ)
    (fun z => c' (dirVec z) * topProj A' (dirVec z) ν' κ τ)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [twoVec]
  ring

/-- The integral of a quadratic form. -/
private lemma integral_quad_twoVec (A A' : Finset V) (ν ν' : ℕ) (g : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℝ) (hg : Continuous g)
    (Ψ : Cfg V → ℂ) : ∫ w, g (twoVec w) * quad (topTwo A A' ν ν' (twoVec w)) Ψ ∂twoDir =
      quad (avTwo A A' ν ν' fun p => (g p : ℂ)) Ψ := by
  have hgc : Continuous fun p => (g p : ℂ) := Complex.continuous_ofReal.comp hg
  have hi : ∀ σ τ, Integrable (fun w => (g (twoVec w) : ℂ) * topTwo A A' ν ν' (twoVec w) σ τ) twoDir := fun σ τ =>
    integrable_twoVec _ (hgc.mul (continuous_topTwo A A' ν ν' σ τ))
  have h1 : ∀ w, g (twoVec w) * quad (topTwo A A' ν ν' (twoVec w)) Ψ =
      (∑ σ, conj (Ψ σ) * ∑ τ, (g (twoVec w) : ℂ) * topTwo A A' ν ν' (twoVec w) σ τ * Ψ τ).re := by
    intro w
    unfold quad
    rw [← Complex.re_ofReal_mul]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    change _ * (conj (Ψ σ) * _) = _
    ring
  have hin : ∀ σ, Integrable (fun w => ∑ τ, (g (twoVec w) : ℂ) * topTwo A A' ν ν' (twoVec w) σ τ * Ψ τ) twoDir :=
    fun σ => integrable_finsetSum _ fun τ _ => (hi σ τ).mul_const _
  have hall : Integrable (fun w => ∑ σ, conj (Ψ σ) * ∑ τ, (g (twoVec w) : ℂ) * topTwo A A' ν ν' (twoVec w) σ τ * Ψ τ)
      twoDir := integrable_finsetSum _ fun σ _ => (hin σ).const_mul _
  simp only [h1]
  have hre : ∫ w, (∑ σ, conj (Ψ σ) * ∑ τ, (g (twoVec w) : ℂ) * topTwo A A' ν ν' (twoVec w) σ τ * Ψ τ).re ∂twoDir =
      (∫ w, ∑ σ, conj (Ψ σ) * ∑ τ, (g (twoVec w) : ℂ) * topTwo A A' ν ν' (twoVec w) σ τ * Ψ τ ∂twoDir).re :=
    integral_re hall
  rw [hre, integral_finsetSum _ fun σ _ => (hin σ).const_mul _]
  unfold quad
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun τ _ => (hi σ τ).mul_const _]
  simp only [integral_mul_const]
  rfl

private lemma av_one (A : Finset V) (ν : ℕ) (hν : 2 * ν ≤ A.card) :
    av A ν (fun _ => 1) = (((A.card - 2 * ν : ℕ) : ℂ) + 1)⁻¹ • sector A ν := by
  rw [eq_inv_smul_iff₀ (Nat.cast_add_one_ne_zero _)]
  ext σ τ
  simp only [Matrix.smul_apply, smul_eq_mul, av, Matrix.of_apply, one_mul]
  exact integral_topProj A ν hν σ τ

private lemma half_ne (k : ℕ) : (k : ℂ) / 2 + 1 ≠ 0 := by
  have h : (k : ℂ) / 2 + 1 = (((k : ℝ) / 2 + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [h]
  exact Complex.ofReal_ne_zero.2 (by positivity)

private lemma three_ne (k : ℕ) : (k : ℂ) + 3 ≠ 0 := by
  have h : (k : ℂ) + 3 = (((k : ℝ) + 3 : ℝ) : ℂ) := by push_cast; rfl
  rw [h]
  exact Complex.ofReal_ne_zero.2 (by positivity)

private lemma av_n (A : Finset V) (ν : ℕ) (hν : 2 * ν ≤ A.card) (a : Fin 3) :
    av A ν (fun χ => (nvec χ a : ℂ)) =
      ((((A.card - 2 * ν : ℕ) : ℂ) + 1) * (((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1))⁻¹ • (spinA A a * sector A ν) := by
  rw [eq_inv_smul_iff₀ (mul_ne_zero (Nat.cast_add_one_ne_zero _) (half_ne _))]
  ext σ τ
  exact integral_topProj_one A ν hν a σ τ

private lemma av_nn (A : Finset V) (ν : ℕ) (hν : 2 * ν ≤ A.card) (a b : Fin 3) :
    av A ν (fun χ => (nvec χ a : ℂ) * (nvec χ b : ℂ)) =
      ((((A.card - 2 * ν : ℕ) : ℂ) + 1) * (((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1) * (((A.card - 2 * ν : ℕ) : ℂ) + 3))⁻¹ •
        ((spinA A a * spinA A b + spinA A b * spinA A a +
          (if a = b then (((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1) else 0) • (1 : Op V)) * sector A ν) := by
  rw [eq_inv_smul_iff₀ (mul_ne_zero (mul_ne_zero (Nat.cast_add_one_ne_zero _) (half_ne _)) (three_ne _))]
  ext σ τ
  exact integral_topProj_two A ν hν a b σ τ

private lemma avTwo_congr (A A' : Finset V) (ν ν' : ℕ) (g g' : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ)
    (h : ∀ w, g (twoVec w) = g' (twoVec w)) : avTwo A A' ν ν' g = avTwo A A' ν ν' g' := by
  ext σ τ
  simp only [avTwo, Matrix.of_apply, h]

private lemma continuous_nvecC (a : Fin 3) : Continuous fun χ : Fin 2 → ℂ => (nvec χ a : ℂ) :=
  Complex.continuous_ofReal.comp (continuous_nvec a)

private lemma cont_nn (a : Fin 3) :
    Continuous fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) => (nvec p.1 a : ℂ) * (nvec p.2 a : ℂ) :=
  ((continuous_nvecC a).comp continuous_fst).mul ((continuous_nvecC a).comp continuous_snd)

private lemma cont_nnnn (a b : Fin 3) : Continuous fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) =>
    ((nvec p.1 a : ℂ) * (nvec p.1 b : ℂ)) * ((nvec p.2 a : ℂ) * (nvec p.2 b : ℂ)) :=
  (((continuous_nvecC a).comp continuous_fst).mul ((continuous_nvecC b).comp continuous_fst)).mul
    (((continuous_nvecC a).comp continuous_snd).mul ((continuous_nvecC b).comp continuous_snd))

private lemma avTwo_angle (A A' : Finset V) (ν ν' : ℕ) : avTwo A A' ν ν' (fun p => ((angle p.1 p.2 : ℝ) : ℂ)) =
    (1 / 2 : ℂ) • (av A ν (fun _ => 1) * av A' ν' (fun _ => 1)) +
      (-1 / 2 : ℂ) • ∑ a, av A ν (fun χ => (nvec χ a : ℂ)) * av A' ν' (fun χ => (nvec χ a : ℂ)) := by
  have h : avTwo A A' ν ν' (fun p => ((angle p.1 p.2 : ℝ) : ℂ)) = avTwo A A' ν ν'
      (fun p => (1 / 2 : ℂ) * (1 * 1) + (-1 / 2 : ℂ) * ∑ a, (nvec p.1 a : ℂ) * (nvec p.2 a : ℂ)) := by
    refine avTwo_congr A A' ν ν' _ _ fun w => ?_
    simp only [twoVec]
    rw [angle_eq_nvec _ _ (dirVec_unit _) (dirVec_unit _)]
    push_cast
    ring
  have e1 : avTwo A A' ν ν' (fun _ => (1 : ℂ) * 1) = av A ν (fun _ => 1) * av A' ν' (fun _ => 1) :=
    avTwo_mul A A' ν ν' (fun _ => 1) (fun _ => 1) continuous_const continuous_const
  have e2 : ∀ a, avTwo A A' ν ν' (fun p => (nvec p.1 a : ℂ) * (nvec p.2 a : ℂ)) =
      av A ν (fun χ => (nvec χ a : ℂ)) * av A' ν' (fun χ => (nvec χ a : ℂ)) := fun a =>
    avTwo_mul A A' ν ν' (fun χ => (nvec χ a : ℂ)) (fun χ => (nvec χ a : ℂ)) (continuous_nvecC a) (continuous_nvecC a)
  rw [h, avTwo_add A A' ν ν' (fun _ => (1 / 2 : ℂ) * (1 * 1))
    (fun p => (-1 / 2 : ℂ) * ∑ a, (nvec p.1 a : ℂ) * (nvec p.2 a : ℂ)) continuous_const
    (continuous_const.mul (continuous_finsetSum _ fun a _ => cont_nn a)),
    avTwo_smul A A' ν ν' (1 / 2) (fun _ => (1 : ℂ) * 1),
    avTwo_smul A A' ν ν' (-1 / 2) (fun p => ∑ a, (nvec p.1 a : ℂ) * (nvec p.2 a : ℂ)),
    avTwo_sum A A' ν ν' Finset.univ (fun a p => (nvec p.1 a : ℂ) * (nvec p.2 a : ℂ)) cont_nn, e1]
  simp only [e2]

private lemma avTwo_angle_sq (A A' : Finset V) (ν ν' : ℕ) :
    avTwo A A' ν ν' (fun p => ((angle p.1 p.2 ^ 2 : ℝ) : ℂ)) =
    (1 / 4 : ℂ) • (av A ν (fun _ => 1) * av A' ν' (fun _ => 1)) +
      (-1 / 2 : ℂ) • (∑ a, av A ν (fun χ => (nvec χ a : ℂ)) * av A' ν' (fun χ => (nvec χ a : ℂ))) +
      (1 / 4 : ℂ) • ∑ a, ∑ b, av A ν (fun χ => (nvec χ a : ℂ) * (nvec χ b : ℂ)) *
        av A' ν' (fun χ => (nvec χ a : ℂ) * (nvec χ b : ℂ)) := by
  have h : avTwo A A' ν ν' (fun p => ((angle p.1 p.2 ^ 2 : ℝ) : ℂ)) = avTwo A A' ν ν'
      (fun p => ((1 / 4 : ℂ) * (1 * 1) + (-1 / 2 : ℂ) * ∑ a, (nvec p.1 a : ℂ) * (nvec p.2 a : ℂ)) +
        (1 / 4 : ℂ) * ∑ a, ∑ b, ((nvec p.1 a : ℂ) * (nvec p.1 b : ℂ)) * ((nvec p.2 a : ℂ) * (nvec p.2 b : ℂ))) := by
    refine avTwo_congr A A' ν ν' _ _ fun w => ?_
    simp only [twoVec]
    rw [angle_eq_nvec _ _ (dirVec_unit _) (dirVec_unit _)]
    push_cast
    simp only [Fin.sum_univ_three]
    ring
  have e1 : avTwo A A' ν ν' (fun _ => (1 : ℂ) * 1) = av A ν (fun _ => 1) * av A' ν' (fun _ => 1) :=
    avTwo_mul A A' ν ν' (fun _ => 1) (fun _ => 1) continuous_const continuous_const
  have e2 : ∀ a, avTwo A A' ν ν' (fun p => (nvec p.1 a : ℂ) * (nvec p.2 a : ℂ)) =
      av A ν (fun χ => (nvec χ a : ℂ)) * av A' ν' (fun χ => (nvec χ a : ℂ)) := fun a =>
    avTwo_mul A A' ν ν' (fun χ => (nvec χ a : ℂ)) (fun χ => (nvec χ a : ℂ)) (continuous_nvecC a) (continuous_nvecC a)
  have e3 : ∀ a b, avTwo A A' ν ν'
      (fun p => ((nvec p.1 a : ℂ) * (nvec p.1 b : ℂ)) * ((nvec p.2 a : ℂ) * (nvec p.2 b : ℂ))) =
      av A ν (fun χ => (nvec χ a : ℂ) * (nvec χ b : ℂ)) * av A' ν' (fun χ => (nvec χ a : ℂ) * (nvec χ b : ℂ)) := fun a b =>
    avTwo_mul A A' ν ν' (fun χ => (nvec χ a : ℂ) * (nvec χ b : ℂ)) (fun χ => (nvec χ a : ℂ) * (nvec χ b : ℂ))
      ((continuous_nvecC a).mul (continuous_nvecC b)) ((continuous_nvecC a).mul (continuous_nvecC b))
  have c1 : Continuous fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) => (-1 / 2 : ℂ) * ∑ a, (nvec p.1 a : ℂ) * (nvec p.2 a : ℂ) :=
    continuous_const.mul (continuous_finsetSum _ fun a _ => cont_nn a)
  have c2 : ∀ a, Continuous fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) =>
      ∑ b, ((nvec p.1 a : ℂ) * (nvec p.1 b : ℂ)) * ((nvec p.2 a : ℂ) * (nvec p.2 b : ℂ)) := fun a =>
    continuous_finsetSum _ fun b _ => cont_nnnn a b
  rw [h, avTwo_add A A' ν ν'
      (fun p => (1 / 4 : ℂ) * (1 * 1) + (-1 / 2 : ℂ) * ∑ a, (nvec p.1 a : ℂ) * (nvec p.2 a : ℂ))
      (fun p => (1 / 4 : ℂ) * ∑ a, ∑ b, ((nvec p.1 a : ℂ) * (nvec p.1 b : ℂ)) * ((nvec p.2 a : ℂ) * (nvec p.2 b : ℂ)))
      (continuous_const.add c1) (continuous_const.mul (continuous_finsetSum _ fun a _ => c2 a)),
    avTwo_add A A' ν ν' (fun _ => (1 / 4 : ℂ) * (1 * 1))
      (fun p => (-1 / 2 : ℂ) * ∑ a, (nvec p.1 a : ℂ) * (nvec p.2 a : ℂ)) continuous_const c1,
    avTwo_smul A A' ν ν' (1 / 4) (fun _ => (1 : ℂ) * 1),
    avTwo_smul A A' ν ν' (-1 / 2) (fun p => ∑ a, (nvec p.1 a : ℂ) * (nvec p.2 a : ℂ)),
    avTwo_smul A A' ν ν' (1 / 4)
      (fun p => ∑ a, ∑ b, ((nvec p.1 a : ℂ) * (nvec p.1 b : ℂ)) * ((nvec p.2 a : ℂ) * (nvec p.2 b : ℂ))),
    avTwo_sum A A' ν ν' Finset.univ (fun a p => (nvec p.1 a : ℂ) * (nvec p.2 a : ℂ)) cont_nn,
    avTwo_sum A A' ν ν' Finset.univ
      (fun a p => ∑ b, ((nvec p.1 a : ℂ) * (nvec p.1 b : ℂ)) * ((nvec p.2 a : ℂ) * (nvec p.2 b : ℂ))) c2, e1]
  simp only [e2]
  congr 2
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [avTwo_sum A A' ν ν' Finset.univ
    (fun b p => ((nvec p.1 a : ℂ) * (nvec p.1 b : ℂ)) * ((nvec p.2 a : ℂ) * (nvec p.2 b : ℂ))) (cont_nnnn a)]
  simp only [e3]

/-- `(2j+1)(2j'+1)`. -/
private def deg (n n' ν ν' : ℕ) : ℝ := (((n - 2 * ν : ℕ) : ℝ) + 1) * (((n' - 2 * ν' : ℕ) : ℝ) + 1)

/-- The value of the first moment of `t` on given total spins. -/
private def momOne (n n' N ν ν' μ : ℕ) : ℝ :=
  (1 - dotVal n n' N ν ν' μ / ((((n - 2 * ν : ℕ) : ℝ) / 2 + 1) * (((n' - 2 * ν' : ℕ) : ℝ) / 2 + 1))) / 2

/-- The value of the second moment of `t` on given total spins. -/
private def momTwo (n n' N ν ν' μ : ℕ) : ℝ :=
  (1 - 2 * dotVal n n' N ν ν' μ / ((((n - 2 * ν : ℕ) : ℝ) / 2 + 1) * (((n' - 2 * ν' : ℕ) : ℝ) / 2 + 1)) +
    (4 * dotVal n n' N ν ν' μ ^ 2 + 2 * dotVal n n' N ν ν' μ + 2 * (((n' - 2 * ν' : ℕ) : ℝ) / 2 + 1) * casimir n ν +
      2 * (((n - 2 * ν : ℕ) : ℝ) / 2 + 1) * casimir n' ν' +
      3 * (((n - 2 * ν : ℕ) : ℝ) / 2 + 1) * (((n' - 2 * ν' : ℕ) : ℝ) / 2 + 1)) /
    ((((n - 2 * ν : ℕ) : ℝ) / 2 + 1) * (((n - 2 * ν : ℕ) : ℝ) + 3) *
      ((((n' - 2 * ν' : ℕ) : ℝ) / 2 + 1) * (((n' - 2 * ν' : ℕ) : ℝ) + 3)))) / 4

private lemma momOne_sector {A A' : Finset V} (hd : Disjoint A A') (ν ν' μ : ℕ) (hν : 2 * ν ≤ A.card)
    (hν' : 2 * ν' ≤ A'.card) :
    ((deg A.card A'.card ν ν' : ℂ) • avTwo A A' ν ν' (fun p => ((angle p.1 p.2 : ℝ) : ℂ))) * sector (A ∪ A') μ =
      (momOne A.card A'.card (A ∪ A').card ν ν' μ : ℂ) • (sector A ν * sector A' ν' * sector (A ∪ A') μ) := by
  have k1 : (((A.card - 2 * ν : ℕ) : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  have k1' : (((A'.card - 2 * ν' : ℕ) : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  have k2 := half_ne (A.card - 2 * ν)
  have k2' := half_ne (A'.card - 2 * ν')
  have h1 := tri_one hd ν ν' μ
  rw [avTwo_angle, av_one A ν hν, av_one A' ν' hν']
  simp only [av_n A ν hν, av_n A' ν' hν', smul_mul_smul_comm]
  rw [← Finset.smul_sum, smul_add, add_mul]
  simp only [smul_mul_assoc, smul_smul]
  rw [h1, tri, smul_smul, ← add_smul]
  congr 1
  unfold deg momOne
  push_cast
  field_simp
  ring

private lemma momTwo_sector {A A' : Finset V} (hd : Disjoint A A') (ν ν' μ : ℕ) (hν : 2 * ν ≤ A.card)
    (hν' : 2 * ν' ≤ A'.card) :
    ((deg A.card A'.card ν ν' : ℂ) • avTwo A A' ν ν' (fun p => ((angle p.1 p.2 ^ 2 : ℝ) : ℂ))) * sector (A ∪ A') μ =
      (momTwo A.card A'.card (A ∪ A').card ν ν' μ : ℂ) • (sector A ν * sector A' ν' * sector (A ∪ A') μ) := by
  have k1 : (((A.card - 2 * ν : ℕ) : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  have k1' : (((A'.card - 2 * ν' : ℕ) : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  have k2 := half_ne (A.card - 2 * ν)
  have k2' := half_ne (A'.card - 2 * ν')
  have k3 := three_ne (A.card - 2 * ν)
  have k3' := three_ne (A'.card - 2 * ν')
  have h1 := tri_one hd ν ν' μ
  have h2 := tri_two hd ν ν' μ (((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1) (((A'.card - 2 * ν' : ℕ) : ℂ) / 2 + 1)
  rw [avTwo_angle_sq, av_one A ν hν, av_one A' ν' hν']
  simp only [av_n A ν hν, av_n A' ν' hν', av_nn A ν hν, av_nn A' ν' hν', smul_mul_smul_comm]
  simp only [← Finset.smul_sum]
  rw [smul_add, smul_add, add_mul, add_mul]
  simp only [smul_mul_assoc, smul_smul]
  rw [h1, h2, tri, smul_smul, smul_smul, ← add_smul, ← add_smul]
  congr 1
  unfold deg momTwo
  push_cast
  field_simp
  ring

/-! ### Quadratic forms -/

private lemma quad_mulVec (G E : Op V) (Ψ : Cfg V → ℂ) : quad G (E *ᵥ Ψ) = quad (star E * G * E) Ψ := by
  unfold quad
  congr 1
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rfl

private lemma quad_one (Ψ : Cfg V → ℂ) : quad (1 : Op V) Ψ = sqn Ψ := by
  unfold quad sqn
  rw [Matrix.one_mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  exact (complex_norm_sq_re _).symm

private lemma quad_proj (M : Op V) (h : IsSelfAdjoint M) (h2 : M * M = M) (Ψ : Cfg V → ℂ) :
    quad M Ψ = sqn (M *ᵥ Ψ) := by
  rw [← quad_one, quad_mulVec, mul_one, h.star_eq, h2]

private lemma sqn_nonneg (Ψ : Cfg V → ℂ) : 0 ≤ sqn Ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma quad_proj_nonneg (M : Op V) (h : IsSelfAdjoint M) (h2 : M * M = M) (Ψ : Cfg V → ℂ) : 0 ≤ quad M Ψ := by
  rw [quad_proj M h h2]; exact sqn_nonneg _

/-- The parallelogram law. -/
private lemma quad_proj_add (M : Op V) (h : IsSelfAdjoint M) (h2 : M * M = M) (Φ Φ' : Cfg V → ℂ) :
    quad M (Φ + Φ') ≤ 2 * quad M Φ + 2 * quad M Φ' := by
  rw [quad_proj M h h2, quad_proj M h h2, quad_proj M h h2, Matrix.mulVec_add]
  unfold sqn
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [Pi.add_apply]
  have h3 := norm_add_le ((M *ᵥ Φ) τ) ((M *ᵥ Φ') τ)
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  nlinarith [sq_nonneg (‖(M *ᵥ Φ) τ‖ - ‖(M *ᵥ Φ') τ‖)]

private lemma proj_mul (M N : Op V) (hM : IsSelfAdjoint M) (hM2 : M * M = M) (hN : IsSelfAdjoint N) (hN2 : N * N = N)
    (hc : Commute M N) : IsSelfAdjoint (M * N) ∧ (M * N) * (M * N) = M * N := by
  refine ⟨(hM.commute_iff hN).1 hc, ?_⟩
  rw [mul_assoc, ← mul_assoc N, ← hc.eq, mul_assoc M N N, hN2, ← mul_assoc, hM2]

/-- An operator that acts as a multiple of `M` on every sector of the total spin of `T`. -/
private lemma quad_sectors (T : Finset V) (G M : Op V) (s : Finset ℕ) (hs : s ⊆ Finset.range (T.card / 2 + 1)) (g : ℕ → ℝ)
    (hG : ∀ μ, G * sector T μ = (g μ : ℂ) • (M * sector T μ)) (hM : ∀ μ, Commute M (sector T μ)) (Ψ : Cfg V → ℂ) :
    quad G ((∑ μ ∈ s, sector T μ) *ᵥ Ψ) = ∑ μ ∈ s, g μ * quad (M * sector T μ) Ψ := by
  have hE : star (∑ μ ∈ s, sector T μ) = ∑ μ ∈ s, sector T μ := by
    rw [star_sum]; exact Finset.sum_congr rfl fun μ _ => sector_star T μ
  have hE2 : ∀ μ ∈ s, (∑ μ' ∈ s, sector T μ') * sector T μ = sector T μ := by
    intro μ hμ
    rw [Finset.sum_mul, Finset.sum_eq_single μ, sector_sq]
    · intro μ' hμ' hne
      exact sector_ne T (hs hμ') (hs hμ) hne
    · intro hn; exact absurd hμ hn
  have hcE : Commute M (∑ μ ∈ s, sector T μ) := Commute.sum_right _ _ _ fun μ _ => hM μ
  have h : star (∑ μ ∈ s, sector T μ) * G * (∑ μ ∈ s, sector T μ) = ∑ μ ∈ s, (g μ : ℂ) • (M * sector T μ) := by
    rw [hE, mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [hG, mul_smul_comm, ← mul_assoc, ← hcE.eq, mul_assoc, hE2 μ hμ]
  rw [quad_mulVec, h, quad_finset_sum]
  exact Finset.sum_congr rfl fun μ _ => quad_real_smul _ _ _

/-- The sum of the singlet projections of the pairs in `T` on a sector. -/
private lemma pairs_sector (T : Finset V) (μ : ℕ) : (∑ p ∈ T, ∑ q ∈ T.erase p, pairOp p q) * sector T μ =
    ((casimir T.card 0 - casimir T.card μ : ℝ) : ℂ) • sector T μ := by
  rw [sum_pairOp, sub_mul, smul_mul_assoc, one_mul, sector_eigen, ← sub_smul]
  congr 1
  unfold casimir
  push_cast
  simp only [Nat.sub_zero]
  ring

private lemma quad_pairs (T : Finset V) (Ψ : Cfg V → ℂ) :
    quad (∑ p ∈ T, ∑ q ∈ T.erase p, pairOp p q) Ψ = pairSum T Ψ := by
  rw [quad_finset_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [quad_finset_sum]
  exact Finset.sum_congr rfl fun q hq => (pairOp_proj (Finset.ne_of_mem_erase hq).symm).2.2 Ψ

/-- The sum over all sectors. -/
private lemma sum_sectors (A A' : Finset V) (Ψ : Cfg V → ℂ) :
    ∑ ν ∈ Finset.range (A.card / 2 + 1), ∑ ν' ∈ Finset.range (A'.card / 2 + 1),
      ∑ μ ∈ Finset.range ((A ∪ A').card / 2 + 1), (1 + (casimir (A ∪ A').card 0 - casimir (A ∪ A').card μ)) *
        quad (sector A ν * sector A' ν' * sector (A ∪ A') μ) Ψ = sqn Ψ + pairSum (A ∪ A') Ψ := by
  have h1 : ∑ μ ∈ Finset.range ((A ∪ A').card / 2 + 1),
      ((1 + (casimir (A ∪ A').card 0 - casimir (A ∪ A').card μ) : ℝ) : ℂ) • sector (A ∪ A') μ =
      1 + ∑ p ∈ A ∪ A', ∑ q ∈ (A ∪ A').erase p, pairOp p q := by
    conv_rhs => rw [← mul_one (∑ p ∈ A ∪ A', ∑ q ∈ (A ∪ A').erase p, pairOp p q), ← sector_sum (A ∪ A')]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [pairs_sector, Complex.ofReal_add, add_smul, Complex.ofReal_one, one_smul]
  have h2 : ∑ ν ∈ Finset.range (A.card / 2 + 1), ∑ ν' ∈ Finset.range (A'.card / 2 + 1),
      ∑ μ ∈ Finset.range ((A ∪ A').card / 2 + 1),
        ((1 + (casimir (A ∪ A').card 0 - casimir (A ∪ A').card μ) : ℝ) : ℂ) •
          (sector A ν * sector A' ν' * sector (A ∪ A') μ) =
      1 + ∑ p ∈ A ∪ A', ∑ q ∈ (A ∪ A').erase p, pairOp p q := by
    simp only [← mul_smul_comm, ← Finset.mul_sum, h1, ← Finset.sum_mul]
    rw [sector_sum, sector_sum, one_mul, one_mul]
  rw [← quad_one, ← quad_pairs, ← quad_add, ← h2, quad_finset_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [quad_finset_sum]
  refine Finset.sum_congr rfl fun ν' _ => ?_
  rw [quad_finset_sum]
  exact Finset.sum_congr rfl fun μ _ => (quad_real_smul _ _ _).symm

/-! ### Numerical estimates -/

private lemma cast_sub_two {n ν : ℕ} (h : 2 * ν ≤ n) : ((n - 2 * ν : ℕ) : ℝ) = n - 2 * ν := by
  rw [Nat.cast_sub h]; push_cast; ring

private lemma momTwo_top (n n' ν ν' : ℕ) (hν : 2 * ν ≤ n) (hν' : 2 * ν' ≤ n') (a b : ℝ)
    (ha : (n : ℝ) - 2 * ν = 2 * a) (hb : (n' : ℝ) - 2 * ν' = 2 * b) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    momTwo n n' (n + n') ν ν' (ν + ν') =
      (a + b + 1) * (2 * (a + b) + 3) / ((a + 1) * (b + 1) * ((2 * a + 3) * (2 * b + 3))) := by
  have h1 : ((n - 2 * ν : ℕ) : ℝ) = 2 * a := by rw [cast_sub_two hν, ha]
  have h2 : ((n' - 2 * ν' : ℕ) : ℝ) = 2 * b := by rw [cast_sub_two hν', hb]
  have h3 : ((n + n' - 2 * (ν + ν') : ℕ) : ℝ) = 2 * (a + b) := by
    rw [cast_sub_two (by omega)]; push_cast; linarith
  unfold momTwo dotVal casimir
  rw [h1, h2, h3]
  have e1 : (2 * a) / 2 + 1 ≠ 0 := by positivity
  have e2 : (2 * b) / 2 + 1 ≠ 0 := by positivity
  have e3 : 2 * a + 3 ≠ 0 := by positivity
  have e4 : 2 * b + 3 ≠ 0 := by positivity
  have e5 : a + 1 ≠ 0 := by positivity
  have e6 : b + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma momTwo_le (K n n' ν ν' m : ℕ) (hm : 4 ≤ m) (hn : m ≤ n) (hn' : m ≤ n') (hK : n ≤ K * m) (hK' : n' ≤ K * m)
    (hν : 4 * ν ≤ n) (hν' : 4 * ν' ≤ n') :
    momTwo n n' (n + n') ν ν' (ν + ν') ≤ 64 * ((K + 1) * (2 * K + 3)) / (m : ℝ) ^ 2 := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (m : ℝ) ≤ n := by exact_mod_cast hn
  have hnR' : (m : ℝ) ≤ n' := by exact_mod_cast hn'
  have hKR : (n : ℝ) ≤ K * m := by exact_mod_cast hK
  have hKR' : (n' : ℝ) ≤ K * m := by exact_mod_cast hK'
  have hνR : 4 * (ν : ℝ) ≤ n := by exact_mod_cast hν
  have hνR' : 4 * (ν' : ℝ) ≤ n' := by exact_mod_cast hν'
  have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  have hν0' : (0 : ℝ) ≤ ν' := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  obtain ⟨a, ha⟩ : ∃ a : ℝ, (n : ℝ) - 2 * ν = 2 * a := ⟨((n : ℝ) - 2 * ν) / 2, by ring⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, (n' : ℝ) - 2 * ν' = 2 * b := ⟨((n' : ℝ) - 2 * ν') / 2, by ring⟩
  have ha1 : (m : ℝ) / 4 ≤ a := by linarith
  have hb1 : (m : ℝ) / 4 ≤ b := by linarith
  have hab : a + b ≤ K * m := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  rw [momTwo_top n n' ν ν' (by omega) (by omega) a b ha hb ha0 hb0, div_le_div_iff₀ (by positivity) (by positivity)]
  have n1 : a + b + 1 ≤ (K + 1) * m := by nlinarith
  have n2 : 2 * (a + b) + 3 ≤ (2 * K + 3) * m := by nlinarith
  have n3 : (a + b + 1) * (2 * (a + b) + 3) ≤ ((K + 1) * m) * ((2 * K + 3) * m) :=
    mul_le_mul n1 n2 (by positivity) (by positivity)
  have d1 : (m : ℝ) / 4 * (m / 4) ≤ (a + 1) * (b + 1) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have d2 : (m : ℝ) / 2 * (m / 2) ≤ (2 * a + 3) * (2 * b + 3) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have d3 : (m : ℝ) / 4 * (m / 4) * (m / 2 * (m / 2)) ≤ (a + 1) * (b + 1) * ((2 * a + 3) * (2 * b + 3)) :=
    mul_le_mul d1 d2 (by positivity) (by positivity)
  calc (a + b + 1) * (2 * (a + b) + 3) * (m : ℝ) ^ 2 ≤ ((K + 1) * m) * ((2 * K + 3) * m) * (m : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right n3 (by positivity)
    _ = 64 * ((K + 1) * (2 * K + 3)) * ((m : ℝ) / 4 * (m / 4) * (m / 2 * (m / 2))) := by ring
    _ ≤ 64 * ((K + 1) * (2 * K + 3)) * ((a + 1) * (b + 1) * ((2 * a + 3) * (2 * b + 3))) :=
        mul_le_mul_of_nonneg_left d3 (by positivity)

private lemma casimir_gap_nonneg {N μ : ℕ} (hμ : 2 * μ ≤ N) : 0 ≤ casimir N 0 - casimir N μ := by
  unfold casimir
  rw [cast_sub_two hμ, mul_zero, Nat.sub_zero]
  have h1 : 2 * (μ : ℝ) ≤ N := by exact_mod_cast hμ
  have h2 : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
  nlinarith

private lemma gap_up (a b J : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : a + b + 1 ≤ J) :
    a + b + 1 + ((a + b) * (a + b + 1) - J * (J + 1)) / 2 ≤ 0 := by
  have h : (a + b + 1) * (a + b + 1 + 1) ≤ J * (J + 1) :=
    mul_le_mul hJ (by linarith) (by positivity) (by linarith)
  linarith

private lemma gap_down (a b J Q R : ℝ) (hs : 1 ≤ a + b) (hJ0 : 0 ≤ J) (hJ : J ≤ a + b - 1)
    (hR : (a + b) * (a + b + 1) ≤ R) (hQ : R - J * (J + 1) = Q) :
    a + b + 1 + ((a + b) * (a + b + 1) - J * (J + 1)) / 2 ≤ 3 / 2 * Q := by
  have h : J * (J + 1) ≤ (a + b - 1) * (a + b) := mul_le_mul hJ (by linarith) (by linarith) (by linarith)
  linarith

private lemma momOne_eq (n n' ν ν' μ : ℕ) (a b J : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (h1 : ((n - 2 * ν : ℕ) : ℝ) = 2 * a) (h2 : ((n' - 2 * ν' : ℕ) : ℝ) = 2 * b)
    (h3 : ((n + n' - 2 * μ : ℕ) : ℝ) = 2 * J) : momOne n n' (n + n') ν ν' μ =
      (a + b + 1 + ((a + b) * (a + b + 1) - J * (J + 1)) / 2) / (2 * ((a + 1) * (b + 1))) := by
  unfold momOne dotVal casimir
  rw [h1, h2, h3]
  have e1 : (2 * a) / 2 + 1 ≠ 0 := by positivity
  have e2 : (2 * b) / 2 + 1 ≠ 0 := by positivity
  have e5 : a + 1 ≠ 0 := by positivity
  have e6 : b + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma momOne_le (n n' ν ν' μ m : ℕ) (hm : 4 ≤ m) (hn : m ≤ n) (hn' : m ≤ n')
    (hν : 4 * ν ≤ n) (hν' : 4 * ν' ≤ n') (hμ : 2 * μ ≤ n + n') (hne : μ ≠ ν + ν') :
    momOne n n' (n + n') ν ν' μ ≤ 12 * (casimir (n + n') 0 - casimir (n + n') μ) / (m : ℝ) ^ 2 := by
  have hq := casimir_gap_nonneg hμ
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (m : ℝ) ≤ n := by exact_mod_cast hn
  have hnR' : (m : ℝ) ≤ n' := by exact_mod_cast hn'
  have hνR : 4 * (ν : ℝ) ≤ n := by exact_mod_cast hν
  have hνR' : 4 * (ν' : ℝ) ≤ n' := by exact_mod_cast hν'
  have hμR : 2 * (μ : ℝ) ≤ n + n' := by exact_mod_cast hμ
  have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  have hν0' : (0 : ℝ) ≤ ν' := Nat.cast_nonneg _
  obtain ⟨a, ha⟩ : ∃ a : ℝ, (n : ℝ) - 2 * ν = 2 * a := ⟨((n : ℝ) - 2 * ν) / 2, by ring⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, (n' : ℝ) - 2 * ν' = 2 * b := ⟨((n' : ℝ) - 2 * ν') / 2, by ring⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, (n : ℝ) + n' - 2 * μ = 2 * J := ⟨((n : ℝ) + n' - 2 * μ) / 2, by ring⟩
  have ha1 : (m : ℝ) / 4 ≤ a := by linarith
  have hb1 : (m : ℝ) / 4 ≤ b := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hJ0 : 0 ≤ J := by linarith
  have h1 : ((n - 2 * ν : ℕ) : ℝ) = 2 * a := by rw [cast_sub_two (by omega), ha]
  have h2 : ((n' - 2 * ν' : ℕ) : ℝ) = 2 * b := by rw [cast_sub_two (by omega), hb]
  have h3 : ((n + n' - 2 * μ : ℕ) : ℝ) = 2 * J := by rw [cast_sub_two hμ]; push_cast; linarith
  have h0 : ((n + n' - 2 * 0 : ℕ) : ℝ) = n + n' := by rw [mul_zero, Nat.sub_zero]; push_cast; rfl
  have hD : (m : ℝ) / 4 * (m / 4) ≤ (a + 1) * (b + 1) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hD0 : 0 < (a + 1) * (b + 1) := by positivity
  have hS : a + b ≤ ((n : ℝ) + n') / 2 := by linarith
  have hval := momOne_eq n n' ν ν' μ a b J ha0 hb0 h1 h2 h3
  have hgap : casimir (n + n') 0 - casimir (n + n') μ = ((n : ℝ) + n') / 2 * (((n : ℝ) + n') / 2 + 1) - J * (J + 1) := by
    unfold casimir
    rw [h0, h3]
    ring
  rw [hgap] at hq ⊢
  rw [hval]
  have hS2 : (a + b) * (a + b + 1) ≤ ((n : ℝ) + n') / 2 * (((n : ℝ) + n') / 2 + 1) :=
    mul_le_mul hS (by linarith) (by positivity) (by positivity)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hl : (μ : ℝ) + 1 ≤ ν + ν' := by exact_mod_cast hlt
    have hJ1 : a + b + 1 ≤ J := by linarith
    have hneg := gap_up a b J ha0 hb0 hJ1
    exact (div_nonpos_of_nonpos_of_nonneg hneg (by positivity)).trans (by positivity)
  · have hl : (ν : ℝ) + ν' + 1 ≤ μ := by exact_mod_cast hgt
    have hJ1 : J ≤ a + b - 1 := by linarith
    generalize hQ : ((n : ℝ) + n') / 2 * (((n : ℝ) + n') / 2 + 1) - J * (J + 1) = Q at *
    have hnum : a + b + 1 + ((a + b) * (a + b + 1) - J * (J + 1)) / 2 ≤ 3 / 2 * Q :=
      gap_down a b J Q _ (by linarith) hJ0 hJ1 hS2 hQ
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (a + b + 1 + ((a + b) * (a + b + 1) - J * (J + 1)) / 2) * (m : ℝ) ^ 2 ≤ 3 / 2 * Q * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = 12 * Q * (2 * ((m : ℝ) / 4 * (m / 4))) := by ring
      _ ≤ 12 * Q * (2 * ((a + 1) * (b + 1))) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ### Integrals over pairs of labels -/

private instance (V : Type*) [Fintype V] [DecidableEq V] : IsFiniteMeasure (labelMeasure V) := by
  unfold labelMeasure; infer_instance

private lemma measurable_label_pair (f : Label V × Label V → ℝ)
    (hf : ∀ B B', Measurable fun w : Dir × Dir => f ((w.1, B), (w.2, B'))) : Measurable f := by
  have h : f = fun p => ∑ B : Finset V, ∑ B' : Finset V,
      if p.1.2 = B ∧ p.2.2 = B' then f ((p.1.1, B), (p.2.1, B')) else 0 := by
    funext p
    rw [Finset.sum_eq_single p.1.2, Finset.sum_eq_single p.2.2, ite_eq_left ⟨rfl, rfl⟩]
    · intro B' _ hB'
      exact ite_eq_right fun h => hB' h.2.symm
    · intro hn; exact absurd (Finset.mem_univ _) hn
    · intro B _ hB
      exact Finset.sum_eq_zero fun B' _ => ite_eq_right fun h => hB h.1.symm
    · intro hn; exact absurd (Finset.mem_univ _) hn
  rw [h]
  refine Finset.measurable_sum _ fun B _ => Finset.measurable_sum _ fun B' _ => ?_
  have h1 : MeasurableSet {p : Label V × Label V | p.1.2 = B} :=
    (measurable_snd.comp measurable_fst) (show MeasurableSet ({B} : Set (Finset V)) from trivial)
  have h2 : MeasurableSet {p : Label V × Label V | p.2.2 = B'} :=
    (measurable_snd.comp measurable_snd) (show MeasurableSet ({B'} : Set (Finset V)) from trivial)
  refine Measurable.ite (h1.inter h2) ?_ measurable_const
  exact (hf B B').comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))

/-- The integral over a pair of labels is the sum over the sets of flipped sites and the integral over two directions. -/
private lemma integral_label_pair (f : Label V × Label V → ℝ)
    (hf : ∀ B B', Measurable fun w : Dir × Dir => f ((w.1, B), (w.2, B')))
    (hb : ∀ B B', ∃ C, ∀ w : Dir × Dir, ‖f ((w.1, B), (w.2, B'))‖ ≤ C) :
    ∫ p, f p ∂(labelMeasure V).prod (labelMeasure V) =
      ∑ B : Finset V, ∑ B' : Finset V, ∫ w : Dir × Dir, f ((w.1, B), (w.2, B')) ∂twoDir := by
  have hm := measurable_label_pair f hf
  choose C hC using hb
  have hbd : ∀ p, ‖f p‖ ≤ ∑ B : Finset V, ∑ B' : Finset V, |C B B'| := by
    intro p
    refine (hC p.1.2 p.2.2 (p.1.1, p.2.1)).trans ((le_abs_self _).trans ?_)
    refine le_trans ?_ (Finset.single_le_sum (f := fun B => ∑ B', |C B B'|)
      (fun B _ => Finset.sum_nonneg fun B' _ => abs_nonneg _) (Finset.mem_univ p.1.2))
    exact Finset.single_le_sum (f := fun B' => |C p.1.2 B'|) (fun B' _ => abs_nonneg _) (Finset.mem_univ p.2.2)
  have hi : Integrable f ((labelMeasure V).prod (labelMeasure V)) :=
    Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hbd)
  have hsec : ∀ p, Integrable (fun p' => f (p, p')) (labelMeasure V) := fun p =>
    Integrable.of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable _ (ae_of_all _ fun p' => hbd (p, p'))
  have htwo : ∀ B B', Integrable (fun w : Dir × Dir => f ((w.1, B), (w.2, B'))) (dirMeasure.prod dirMeasure) :=
    fun B B' => Integrable.of_bound (hf B B').aestronglyMeasurable _ (ae_of_all _ (hC B B'))
  have hinner : ∀ p, ∫ p', f (p, p') ∂labelMeasure V = ∑ B' : Finset V, ∫ z', f (p, (z', B')) ∂dirMeasure := by
    intro p
    have h1 := integral_prod_symm (μ := dirMeasure) (ν := (Measure.count : Measure (Finset V)))
      (fun p' => f (p, p')) (hsec p)
    rw [integral_count] at h1
    exact h1
  rw [integral_prod f hi]
  have h2 := integral_prod_symm (μ := dirMeasure) (ν := (Measure.count : Measure (Finset V)))
    (fun p => ∫ p', f (p, p') ∂labelMeasure V) hi.integral_prod_left
  rw [integral_count] at h2
  refine h2.trans (Finset.sum_congr rfl fun B _ => ?_)
  simp only [hinner]
  rw [integral_finsetSum _ fun B' _ => (htwo B B').integral_prod_left]
  exact Finset.sum_congr rfl fun B' _ => (integral_prod _ (htwo B B')).symm

private lemma sum_by_card (A : Finset V) (f : Finset V → ℝ)
    (hf0 : ∀ B, ¬ (B ⊆ A ∧ 2 * B.card ≤ A.card) → f B = 0) :
    ∑ B : Finset V, f B = ∑ ν ∈ Finset.range (A.card / 2 + 1), ∑ B ∈ A.powersetCard ν, f B := by
  have h1 : ∑ B : Finset V, f B = ∑ B ∈ A.powerset, f B := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun B _ hB => hf0 B fun h => hB ?_).symm
    exact Finset.mem_powerset.2 h.1
  rw [h1, Finset.sum_powerset]
  refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun ν _ hν => ?_).symm
  refine Finset.sum_eq_zero fun B hB => hf0 B fun h => hν ?_
  rw [Finset.mem_range, ← (Finset.mem_powersetCard.1 hB).2]
  omega

/-- The label vector as a function of the unit vector. -/
private def cellDir (A B : Finset V) (χ : Fin 2 → ℂ) : Cfg V → ℂ :=
  if B ⊆ A ∧ 2 * B.card ≤ A.card then
    ((Real.sqrt ((A.card - 2 * B.card : ℕ) + 1) : ℝ) : ℂ) • (spinProj A (A.card - 2 * B.card) *ᵥ prodVec A χ B)
  else 0

private lemma cellVec_eq_cellDir (A B : Finset V) (z : Dir) : cellVec A (z, B) = cellDir A B (dirVec z) := rfl

private lemma continuous_cellDir (A B : Finset V) (σ : Cfg V) : Continuous fun χ => cellDir A B χ σ := by
  have h1 : ∀ (y : V) (i : Fin 2), Continuous fun χ : Fin 2 → ℂ => flipVec χ B y i := by
    intro y i
    unfold flipVec
    by_cases hy : y ∈ B
    · simp only [ite_eq_left hy]
      fin_cases i
      · change Continuous fun χ : Fin 2 → ℂ => -conj (χ 1)
        exact (continuous_apply 1).star.neg
      · change Continuous fun χ : Fin 2 → ℂ => conj (χ 0)
        exact (continuous_apply 0).star
    · simp only [ite_eq_right hy]
      exact continuous_apply i
  have h2 : ∀ τ : Cfg V, Continuous fun χ : Fin 2 → ℂ => prodVec A χ B τ := fun τ =>
    continuous_finsetProd A fun y _ => h1 y (τ y)
  unfold cellDir
  by_cases hB : B ⊆ A ∧ 2 * B.card ≤ A.card
  · simp only [ite_eq_left hB]
    change Continuous fun χ : Fin 2 → ℂ => ((Real.sqrt ((A.card - 2 * B.card : ℕ) + 1) : ℝ) : ℂ) *
      ∑ τ : Cfg V, spinProj A (A.card - 2 * B.card) σ τ * prodVec A χ B τ
    exact continuous_const.mul (continuous_finsetSum _ fun τ _ => continuous_const.mul (h2 τ))
  · simp only [ite_eq_right hB]
    exact continuous_const

private lemma continuous_partNorm (T : Finset V) (Ψ : Cfg V → ℂ) : Continuous fun ρ : Cfg V → ℂ => partNorm T ρ Ψ := by
  unfold partNorm
  refine continuous_finsetSum _ fun τ _ => ?_
  by_cases hτ : ∀ y ∈ T, τ y = 0
  · simp only [ite_eq_left hτ]
    refine Continuous.pow (Continuous.norm (continuous_finsetSum _ fun σ _ => ?_)) 2
    by_cases hσ : ∀ y, y ∉ T → σ y = τ y
    · simp only [ite_eq_left hσ]
      exact (continuous_apply σ).star.mul continuous_const
    · simp only [ite_eq_right hσ]
      exact continuous_const
  · simp only [ite_eq_right hτ]
    exact continuous_const

/-- The integrand as a function of the two unit vectors. -/
private def pairForm (A A' B B' : Finset V) (Ψ : Cfg V → ℂ) (p : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : ℝ :=
  partNorm (A ∪ A') (fun σ => cellDir A B p.1 σ * cellDir A' B' p.2 σ) Ψ

private lemma continuous_pairForm (A A' B B' : Finset V) (Ψ : Cfg V → ℂ) : Continuous (pairForm A A' B B' Ψ) := by
  refine (continuous_partNorm (A ∪ A') Ψ).comp (continuous_pi fun σ => ?_)
  exact ((continuous_cellDir A B σ).comp continuous_fst).mul ((continuous_cellDir A' B' σ).comp continuous_snd)

private lemma bounded_twoVec (g : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℝ) (hg : Continuous g) :
    ∃ C, ∀ w, ‖g (twoVec w)‖ ≤ C := by
  have hcompact : IsCompact (Metric.closedBall (0 : Fin 2 → ℂ) 1 ×ˢ Metric.closedBall (0 : Fin 2 → ℂ) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image hg.norm.continuousOn
  exact ⟨M, fun w => hM ⟨twoVec w, ⟨dirVec_mem_ball _, dirVec_mem_ball _⟩, rfl⟩⟩

private lemma measurableSet_angle (r : ℝ) : MeasurableSet {w : Dir × Dir | r < angle (dirVec w.1) (dirVec w.2)} := by
  have h := continuous_angle.measurable.comp measurable_twoVec
  simp only [Function.comp_def, twoVec] at h
  exact measurableSet_lt measurable_const h

/-- The left side of `large_angle` as a sum over the sectors. -/
private lemma integral_sectors {A A' : Finset V} (hd : Disjoint A A') (r : ℝ) (Ψ : Cfg V → ℂ) :
    ∫ p : Label V × Label V, (if 4 * p.1.2.card ≤ A.card ∧ 4 * p.2.2.card ≤ A'.card ∧
        r < angle (dirVec p.1.1) (dirVec p.2.1) then
      partNorm (A ∪ A') (fun σ => cellVec A p.1 σ * cellVec A' p.2 σ) Ψ else 0) ∂(labelMeasure V).prod (labelMeasure V) =
    ∑ ν ∈ Finset.range (A.card / 2 + 1), ∑ ν' ∈ Finset.range (A'.card / 2 + 1),
      if 4 * ν ≤ A.card ∧ 4 * ν' ≤ A'.card then
        ∫ w : Dir × Dir, (if r < angle (dirVec w.1) (dirVec w.2) then
          deg A.card A'.card ν ν' * quad (topTwo A A' ν ν' (twoVec w)) Ψ else 0) ∂twoDir else 0 := by
  have hmeas : ∀ B B', Measurable fun w : Dir × Dir => pairForm A A' B B' Ψ (twoVec w) := fun B B' =>
    (continuous_pairForm A A' B B' Ψ).measurable.comp measurable_twoVec
  have hset : ∀ B B' : Finset V, MeasurableSet {w : Dir × Dir | 4 * B.card ≤ A.card ∧ 4 * B'.card ≤ A'.card ∧
      r < angle (dirVec w.1) (dirVec w.2)} := fun B B' =>
    (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (measurableSet_angle r))
  have hm : ∀ B B' : Finset V, Measurable fun w : Dir × Dir => (if 4 * B.card ≤ A.card ∧ 4 * B'.card ≤ A'.card ∧
      r < angle (dirVec w.1) (dirVec w.2) then pairForm A A' B B' Ψ (twoVec w) else 0) := fun B B' =>
    Measurable.ite (hset B B') (hmeas B B') measurable_const
  have hb : ∀ B B' : Finset V, ∃ C, ∀ w : Dir × Dir, ‖(if 4 * B.card ≤ A.card ∧ 4 * B'.card ≤ A'.card ∧
      r < angle (dirVec w.1) (dirVec w.2) then pairForm A A' B B' Ψ (twoVec w) else 0)‖ ≤ C := by
    intro B B'
    obtain ⟨C, hC⟩ := bounded_twoVec _ (continuous_pairForm A A' B B' Ψ)
    refine ⟨C, fun w => ?_⟩
    split_ifs
    · exact hC w
    · rw [norm_zero]; exact (norm_nonneg _).trans (hC w)
  refine (integral_label_pair _ hm hb).trans ?_
  change ∑ B : Finset V, ∑ B' : Finset V, ∫ w : Dir × Dir, (if 4 * B.card ≤ A.card ∧ 4 * B'.card ≤ A'.card ∧
      r < angle (dirVec w.1) (dirVec w.2) then pairForm A A' B B' Ψ (twoVec w) else 0) ∂twoDir = _
  have hz : partNorm (A ∪ A') (fun _ => 0) Ψ = 0 := by simp [partNorm]
  have hz1 : ∀ B, ¬ (B ⊆ A ∧ 2 * B.card ≤ A.card) → ∀ B' p, pairForm A A' B B' Ψ p = 0 := by
    intro B hB B' p
    rw [← hz, pairForm]
    congr 1
    funext σ
    rw [cellDir, ite_eq_right hB, Pi.zero_apply, zero_mul]
  have hz2 : ∀ B', ¬ (B' ⊆ A' ∧ 2 * B'.card ≤ A'.card) → ∀ B p, pairForm A A' B B' Ψ p = 0 := by
    intro B' hB' B p
    rw [← hz, pairForm]
    congr 1
    funext σ
    rw [cellDir, cellDir, ite_eq_right hB', Pi.zero_apply, mul_zero]
  rw [sum_by_card A _ fun B hB => Finset.sum_eq_zero fun B' _ => by simp only [hz1 B hB, ite_self, integral_zero]]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have h1 : ∀ B, ∑ B' : Finset V, ∫ w : Dir × Dir, (if 4 * B.card ≤ A.card ∧ 4 * B'.card ≤ A'.card ∧
      r < angle (dirVec w.1) (dirVec w.2) then pairForm A A' B B' Ψ (twoVec w) else 0) ∂twoDir =
      ∑ ν' ∈ Finset.range (A'.card / 2 + 1), ∑ B' ∈ A'.powersetCard ν', ∫ w : Dir × Dir,
        (if 4 * B.card ≤ A.card ∧ 4 * B'.card ≤ A'.card ∧
          r < angle (dirVec w.1) (dirVec w.2) then pairForm A A' B B' Ψ (twoVec w) else 0) ∂twoDir := fun B =>
    sum_by_card A' _ fun B' hB' => by simp only [hz2 B' hB', ite_self, integral_zero]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν' hν' => ?_
  have hνn : 2 * ν ≤ A.card := by rw [Finset.mem_range] at hν; omega
  have hνn' : 2 * ν' ≤ A'.card := by rw [Finset.mem_range] at hν'; omega
  have hi : ∀ B B' : Finset V, Integrable (fun w : Dir × Dir => (if 4 * B.card ≤ A.card ∧ 4 * B'.card ≤ A'.card ∧
      r < angle (dirVec w.1) (dirVec w.2) then pairForm A A' B B' Ψ (twoVec w) else 0)) twoDir := by
    intro B B'
    obtain ⟨C, hC⟩ := hb B B'
    exact Integrable.of_bound (hm B B').aestronglyMeasurable C (ae_of_all _ hC)
  have h2 : ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', ∫ w : Dir × Dir,
        (if 4 * B.card ≤ A.card ∧ 4 * B'.card ≤ A'.card ∧
          r < angle (dirVec w.1) (dirVec w.2) then pairForm A A' B B' Ψ (twoVec w) else 0) ∂twoDir =
      ∫ w : Dir × Dir, ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν',
        (if 4 * B.card ≤ A.card ∧ 4 * B'.card ≤ A'.card ∧
          r < angle (dirVec w.1) (dirVec w.2) then pairForm A A' B B' Ψ (twoVec w) else 0) ∂twoDir := by
    rw [integral_finsetSum _ fun B _ => integrable_finsetSum _ fun B' _ => hi B B']
    exact Finset.sum_congr rfl fun B _ => (integral_finsetSum _ fun B' _ => hi B B').symm
  rw [h2]
  have h3 : ∀ w : Dir × Dir, ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν',
        (if 4 * B.card ≤ A.card ∧ 4 * B'.card ≤ A'.card ∧
          r < angle (dirVec w.1) (dirVec w.2) then pairForm A A' B B' Ψ (twoVec w) else 0) =
      if 4 * ν ≤ A.card ∧ 4 * ν' ≤ A'.card then (if r < angle (dirVec w.1) (dirVec w.2) then
          deg A.card A'.card ν ν' * quad (topTwo A A' ν ν' (twoVec w)) Ψ else 0) else 0 := by
    intro w
    have h4 : ∀ B ∈ A.powersetCard ν, ∀ B' ∈ A'.powersetCard ν',
        (if 4 * B.card ≤ A.card ∧ 4 * B'.card ≤ A'.card ∧
          r < angle (dirVec w.1) (dirVec w.2) then pairForm A A' B B' Ψ (twoVec w) else 0) =
        if 4 * ν ≤ A.card ∧ 4 * ν' ≤ A'.card then (if r < angle (dirVec w.1) (dirVec w.2) then
          pairForm A A' B B' Ψ (twoVec w) else 0) else 0 := by
      intro B hB B' hB'
      rw [(Finset.mem_powersetCard.1 hB).2, (Finset.mem_powersetCard.1 hB').2]
      by_cases ha : 4 * ν ≤ A.card ∧ 4 * ν' ≤ A'.card
      · by_cases hr : r < angle (dirVec w.1) (dirVec w.2)
        · rw [ite_eq_left ha, ite_eq_left hr, ite_eq_left ⟨ha.1, ha.2, hr⟩]
        · rw [ite_eq_left ha, ite_eq_right hr, ite_eq_right fun h => hr h.2.2]
      · rw [ite_eq_right ha, ite_eq_right fun h => ha ⟨h.1, h.2.1⟩]
    rw [Finset.sum_congr rfl fun B hB => Finset.sum_congr rfl fun B' hB' => h4 B hB B' hB']
    by_cases ha : 4 * ν ≤ A.card ∧ 4 * ν' ≤ A'.card
    · by_cases hr : r < angle (dirVec w.1) (dirVec w.2)
      · simp only [ite_eq_left ha, ite_eq_left hr]
        exact sum_partNorm_cellVec_mul hd w.1 w.2 ν ν' hνn hνn' Ψ
      · simp only [ite_eq_left ha, ite_eq_right hr, Finset.sum_const_zero]
    · simp only [ite_eq_right ha, Finset.sum_const_zero]
  simp only [h3]
  by_cases ha : 4 * ν ≤ A.card ∧ 4 * ν' ≤ A'.card
  · simp only [ite_eq_left ha]
  · simp only [ite_eq_right ha, integral_zero]

/-! ### The estimate for given total spins of `A` and `A'` -/

private lemma continuous_quad_topTwo (A A' : Finset V) (ν ν' : ℕ) (Ψ : Cfg V → ℂ) :
    Continuous fun p => quad (topTwo A A' ν ν' p) Ψ := by
  unfold quad
  simp only [dotProduct, Matrix.mulVec]
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun σ _ => continuous_const.mul
    (continuous_finsetSum _ fun τ _ => (continuous_topTwo A A' ν ν' σ τ).mul continuous_const))

private lemma split_bound {κ t q q0 q1 : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) (hq0 : 0 ≤ q0) (hq1 : 0 ≤ q1)
    (hq : q ≤ 2 * q0 + 2 * q1) : (if κ ^ 2 < t then q else 0) ≤ 2 / κ ^ 4 * (t ^ 2 * q0) + 2 / κ ^ 2 * (t * q1) := by
  have h2 : (0 : ℝ) < κ ^ 2 := by positivity
  have h4 : (0 : ℝ) < κ ^ 4 := by positivity
  split_ifs with h
  · have e1 : 1 ≤ t / κ ^ 2 := (one_le_div h2).2 h.le
    have e2 : 1 ≤ t ^ 2 / κ ^ 4 := by
      rw [one_le_div h4]
      calc κ ^ 4 = (κ ^ 2) ^ 2 := by ring
        _ ≤ t ^ 2 := pow_le_pow_left₀ h2.le h.le 2
    calc q ≤ 2 * (1 * q0) + 2 * (1 * q1) := by linarith
      _ ≤ 2 * (t ^ 2 / κ ^ 4 * q0) + 2 * (t / κ ^ 2 * q1) := by
        have f1 := mul_le_mul_of_nonneg_right e2 hq0
        have f2 := mul_le_mul_of_nonneg_right e1 hq1
        linarith
      _ = _ := by ring
  · positivity

private lemma topTwo_proj {A A' : Finset V} (hd : Disjoint A A') (ν ν' : ℕ) (hν : 2 * ν ≤ A.card)
    (hν' : 2 * ν' ≤ A'.card) (w : Dir × Dir) : IsSelfAdjoint (topTwo A A' ν ν' (twoVec w)) ∧
      topTwo A A' ν ν' (twoVec w) * topTwo A A' ν ν' (twoVec w) = topTwo A A' ν ν' (twoVec w) := by
  have f := topProj_facts A (dirVec w.1) (dirVec_unit _) ν hν
  have f' := topProj_facts A' (dirVec w.2) (dirVec_unit _) ν' hν'
  exact proj_mul _ _ f.1 f.2.1 f'.1 f'.2.1 (topProj_commute_of_disjoint hd w.1 w.2 ν ν' hν hν')

private lemma tri_quad_nonneg {A A' : Finset V} (hd : Disjoint A A') (ν ν' μ : ℕ) (Ψ : Cfg V → ℂ) :
    0 ≤ quad (sector A ν * sector A' ν' * sector (A ∪ A') μ) Ψ := by
  have h1 := proj_mul _ _ (sector_star A ν) (sector_sq A ν) (sector_star A' ν') (sector_sq A' ν') (sector_commute hd ν ν')
  have hc : Commute (sector A ν * sector A' ν') (sector (A ∪ A') μ) := tri_comm ν ν' μ
  have h2 := proj_mul _ _ h1.1 h1.2 (sector_star (A ∪ A') μ) (sector_sq (A ∪ A') μ) hc
  exact quad_proj_nonneg _ h2.1 h2.2 Ψ

private lemma deg_nonneg (n n' ν ν' : ℕ) : 0 ≤ deg n n' ν ν' := by unfold deg; positivity

/-- The estimate by the first two moments of `t`. -/
private lemma sector_moments {A A' : Finset V} (hd : Disjoint A A') (ν ν' : ℕ) (hν : 2 * ν ≤ A.card)
    (hν' : 2 * ν' ≤ A'.card) {κ : ℝ} (hκ : 0 < κ) (Ψ : Cfg V → ℂ) :
    ∫ w : Dir × Dir, (if κ ^ 2 < angle (dirVec w.1) (dirVec w.2) then
        deg A.card A'.card ν ν' * quad (topTwo A A' ν ν' (twoVec w)) Ψ else 0) ∂twoDir ≤
      2 / κ ^ 4 * (momTwo A.card A'.card (A ∪ A').card ν ν' (ν + ν') *
        quad (sector A ν * sector A' ν' * sector (A ∪ A') (ν + ν')) Ψ) +
      2 / κ ^ 2 * ∑ μ ∈ (Finset.range ((A ∪ A').card / 2 + 1)).erase (ν + ν'),
        momOne A.card A'.card (A ∪ A').card ν ν' μ * quad (sector A ν * sector A' ν' * sector (A ∪ A') μ) Ψ := by
  have hcard : (A ∪ A').card = A.card + A'.card := Finset.card_union_of_disjoint hd
  have hmem : ν + ν' ∈ Finset.range ((A ∪ A').card / 2 + 1) := by rw [Finset.mem_range]; omega
  have hD := deg_nonneg A.card A'.card ν ν'
  have hcM : ∀ μ, Commute (sector A ν * sector A' ν') (sector (A ∪ A') μ) := fun μ => tri_comm ν ν' μ
  have q0 := quad_sectors (A ∪ A') _ (sector A ν * sector A' ν') {ν + ν'} (Finset.singleton_subset_iff.2 hmem)
    (momTwo A.card A'.card (A ∪ A').card ν ν') (fun μ => momTwo_sector hd ν ν' μ hν hν') hcM Ψ
  have q1 := quad_sectors (A ∪ A') _ (sector A ν * sector A' ν') _ (Finset.erase_subset (ν + ν') _)
    (momOne A.card A'.card (A ∪ A').card ν ν') (fun μ => momOne_sector hd ν ν' μ hν hν') hcM Ψ
  simp only [Finset.sum_singleton] at q0
  have hsum : sector (A ∪ A') (ν + ν') *ᵥ Ψ +
      (∑ μ ∈ (Finset.range ((A ∪ A').card / 2 + 1)).erase (ν + ν'), sector (A ∪ A') μ) *ᵥ Ψ = Ψ := by
    rw [← Matrix.add_mulVec, Finset.add_sum_erase _ (sector (A ∪ A')) hmem, sector_sum, Matrix.one_mulVec]
  generalize sector (A ∪ A') (ν + ν') *ᵥ Ψ = Φ0 at *
  generalize (∑ μ ∈ (Finset.range ((A ∪ A').card / 2 + 1)).erase (ν + ν'), sector (A ∪ A') μ) *ᵥ Ψ = Φ1 at *
  rw [quad_real_smul, ← integral_quad_twoVec A A' ν ν' (fun p => angle p.1 p.2 ^ 2) (continuous_angle.pow 2)] at q0
  rw [quad_real_smul, ← integral_quad_twoVec A A' ν ν' (fun p => angle p.1 p.2) continuous_angle] at q1
  rw [← q0, ← q1, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  have i0 : Integrable (fun w => 2 / κ ^ 4 * (deg A.card A'.card ν ν' * (angle (twoVec w).1 (twoVec w).2 ^ 2 *
      quad (topTwo A A' ν ν' (twoVec w)) Φ0))) twoDir :=
    ((integrable_twoVec _ ((continuous_angle.pow 2).mul (continuous_quad_topTwo A A' ν ν' Φ0))).const_mul _).const_mul _
  have i1 : Integrable (fun w => 2 / κ ^ 2 * (deg A.card A'.card ν ν' * (angle (twoVec w).1 (twoVec w).2 *
      quad (topTwo A A' ν ν' (twoVec w)) Φ1))) twoDir :=
    ((integrable_twoVec _ (continuous_angle.mul (continuous_quad_topTwo A A' ν ν' Φ1))).const_mul _).const_mul _
  rw [← integral_add i0 i1]
  have hp : ∀ w Φ, 0 ≤ quad (topTwo A A' ν ν' (twoVec w)) Φ := fun w Φ =>
    quad_proj_nonneg _ (topTwo_proj hd ν ν' hν hν' w).1 (topTwo_proj hd ν ν' hν hν' w).2 Φ
  refine integral_mono_of_nonneg (ae_of_all _ fun w => ?_) (i0.add i1) (ae_of_all _ fun w => ?_)
  · change 0 ≤ (if _ then _ else _ : ℝ)
    split_ifs
    · exact mul_nonneg hD (hp w Ψ)
    · exact le_rfl
  · have ht : 0 ≤ angle (dirVec w.1) (dirVec w.2) := angle_dir_nonneg _ _ (dirVec_unit _) (dirVec_unit _)
    have h1 := quad_proj_add _ (topTwo_proj hd ν ν' hν hν' w).1 (topTwo_proj hd ν ν' hν hν' w).2 Φ0 Φ1
    rw [hsum] at h1
    have h2 := split_bound hκ ht (mul_nonneg hD (hp w Φ0)) (mul_nonneg hD (hp w Φ1))
      (q := deg A.card A'.card ν ν' * quad (topTwo A A' ν ν' (twoVec w)) Ψ) (by nlinarith [mul_le_mul_of_nonneg_left h1 hD])
    refine h2.trans (le_of_eq ?_)
    simp only [twoVec]
    ring

/-- The estimate of the sector with total spins `(|A| - 2 ν)/2` and `(|A'| - 2 ν')/2`. -/
private lemma sector_bound {A A' : Finset V} (hd : Disjoint A A') (K m ν ν' : ℕ) (hm : 4 ≤ m) (hn : m ≤ A.card)
    (hn' : m ≤ A'.card) (hK : A.card ≤ K * m) (hK' : A'.card ≤ K * m) (hν : 4 * ν ≤ A.card) (hν' : 4 * ν' ≤ A'.card)
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (Ψ : Cfg V → ℂ) :
    ∫ w : Dir × Dir, (if κ ^ 2 < angle (dirVec w.1) (dirVec w.2) then
        deg A.card A'.card ν ν' * quad (topTwo A A' ν ν' (twoVec w)) Ψ else 0) ∂twoDir ≤
      (128 * ((K + 1) * (2 * K + 3)) + 24) / κ ^ 4 / (m : ℝ) ^ 2 * ∑ μ ∈ Finset.range ((A ∪ A').card / 2 + 1),
        (1 + (casimir (A ∪ A').card 0 - casimir (A ∪ A').card μ)) *
          quad (sector A ν * sector A' ν' * sector (A ∪ A') μ) Ψ := by
  have hcard : (A ∪ A').card = A.card + A'.card := Finset.card_union_of_disjoint hd
  have hmem : ν + ν' ∈ Finset.range ((A ∪ A').card / 2 + 1) := by rw [Finset.mem_range]; omega
  refine (sector_moments hd ν ν' (by omega) (by omega) hκ Ψ).trans ?_
  have hW := fun μ => tri_quad_nonneg hd ν ν' μ Ψ
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    positivity
  have hκ2 : (0 : ℝ) < κ ^ 2 := by positivity
  have hκ4 : (0 : ℝ) < κ ^ 4 := by positivity
  have hκ42 : κ ^ 4 ≤ κ ^ 2 := pow_le_pow_of_le_one hκ.le hκ1 (by norm_num)
  have hinv : 2 / κ ^ 2 ≤ 2 / κ ^ 4 := div_le_div_of_nonneg_left (by norm_num) hκ4 hκ42
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hgap : ∀ μ ∈ Finset.range ((A ∪ A').card / 2 + 1), 0 ≤ casimir (A ∪ A').card 0 - casimir (A ∪ A').card μ := by
    intro μ hμ
    rw [Finset.mem_range] at hμ
    exact casimir_gap_nonneg (by omega)
  have b2 : momTwo A.card A'.card (A ∪ A').card ν ν' (ν + ν') ≤ 64 * ((K + 1) * (2 * K + 3)) / (m : ℝ) ^ 2 := by
    rw [hcard]
    exact momTwo_le K A.card A'.card ν ν' m hm hn hn' hK hK' hν hν'
  have b1 : ∀ μ ∈ (Finset.range ((A ∪ A').card / 2 + 1)).erase (ν + ν'),
      momOne A.card A'.card (A ∪ A').card ν ν' μ ≤
        12 * (casimir (A ∪ A').card 0 - casimir (A ∪ A').card μ) / (m : ℝ) ^ 2 := by
    intro μ hμ
    rw [Finset.mem_erase, Finset.mem_range] at hμ
    rw [hcard]
    exact momOne_le A.card A'.card ν ν' μ m hm hn hn' hν hν' (by omega) hμ.1
  set C : ℝ := 128 * ((K + 1) * (2 * K + 3)) + 24 with hC
  have hC0 : 0 ≤ C := by positivity
  have hKK : 0 ≤ ((K : ℝ) + 1) * (2 * K + 3) := by positivity
  rw [← Finset.add_sum_erase _ _ hmem, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun μ hμ => ?_)
  · have h1 : momTwo A.card A'.card (A ∪ A').card ν ν' (ν + ν') ≤
        C / 2 / (m : ℝ) ^ 2 * (1 + (casimir (A ∪ A').card 0 - casimir (A ∪ A').card (ν + ν'))) := by
      refine b2.trans ?_
      have h2 : 64 * (((K : ℝ) + 1) * (2 * K + 3)) / (m : ℝ) ^ 2 ≤ C / 2 / (m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by rw [hC]; linarith) hm2.le
      refine h2.trans (le_mul_of_one_le_right (by positivity) ?_)
      linarith [hgap _ hmem]
    calc _ ≤ 2 / κ ^ 4 * (C / 2 / (m : ℝ) ^ 2 * (1 + (casimir (A ∪ A').card 0 - casimir (A ∪ A').card (ν + ν'))) *
          quad (sector A ν * sector A' ν' * sector (A ∪ A') (ν + ν')) Ψ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (hW _)) (by positivity)
      _ = _ := by ring
  · have hg := hgap μ (Finset.mem_of_mem_erase hμ)
    have h1 : momOne A.card A'.card (A ∪ A').card ν ν' μ ≤
        C / 2 / (m : ℝ) ^ 2 * (1 + (casimir (A ∪ A').card 0 - casimir (A ∪ A').card μ)) := by
      refine (b1 μ hμ).trans ?_
      have h2 : (12 : ℝ) / (m : ℝ) ^ 2 ≤ C / 2 / (m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by rw [hC]; linarith) hm2.le
      calc 12 * (casimir (A ∪ A').card 0 - casimir (A ∪ A').card μ) / (m : ℝ) ^ 2 =
            12 / (m : ℝ) ^ 2 * (casimir (A ∪ A').card 0 - casimir (A ∪ A').card μ) := by ring
        _ ≤ C / 2 / (m : ℝ) ^ 2 * (1 + (casimir (A ∪ A').card 0 - casimir (A ∪ A').card μ)) :=
          mul_le_mul h2 (by linarith) hg (by positivity)
    have hX : 0 ≤ C / 2 / (m : ℝ) ^ 2 * (1 + (casimir (A ∪ A').card 0 - casimir (A ∪ A').card μ)) *
        quad (sector A ν * sector A' ν' * sector (A ∪ A') μ) Ψ :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (hW μ)
    calc _ ≤ 2 / κ ^ 2 * (C / 2 / (m : ℝ) ^ 2 * (1 + (casimir (A ∪ A').card 0 - casimir (A ∪ A').card μ)) *
          quad (sector A ν * sector A' ν' * sector (A ∪ A') μ) Ψ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (hW _)) (by positivity)
      _ ≤ 2 / κ ^ 4 * (C / 2 / (m : ℝ) ^ 2 * (1 + (casimir (A ∪ A').card 0 - casimir (A ∪ A').card μ)) *
          quad (sector A ν * sector A' ν' * sector (A ∪ A') μ) Ψ) := mul_le_mul_of_nonneg_right hinv hX
      _ = _ := by ring

/-- Two sets of spins with directions that differ by more than a small angle (Lemmas 3.3 and 3.4). -/
theorem large_angle (K : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (A A' : Finset V) (m : ℕ)
    (κ : ℝ) (Ψ : Cfg V → ℂ), Disjoint A A' → 4 ≤ m → m ≤ A.card → m ≤ A'.card → A.card ≤ K * m → A'.card ≤ K * m →
    0 < κ → κ ≤ 1 →
    ∫ p : Label V × Label V, (if 4 * p.1.2.card ≤ A.card ∧ 4 * p.2.2.card ≤ A'.card ∧
        κ ^ 2 < angle (dirVec p.1.1) (dirVec p.2.1) then
      partNorm (A ∪ A') (fun σ => cellVec A p.1 σ * cellVec A' p.2 σ) Ψ else 0) ∂(labelMeasure V).prod (labelMeasure V) ≤
      C / κ ^ 4 * (pairSum (A ∪ A') Ψ / (m : ℝ) ^ 2 + sqn Ψ / (m : ℝ) ^ 2) := by
  refine ⟨128 * ((K + 1) * (2 * K + 3)) + 24, by positivity, ?_⟩
  intro V _ _ A A' m κ Ψ hd hm hn hn' hK hK' hκ hκ1
  have hC0 : (0 : ℝ) ≤ (128 * (((K : ℝ) + 1) * (2 * K + 3)) + 24) / κ ^ 4 / (m : ℝ) ^ 2 := by positivity
  rw [integral_sectors hd (κ ^ 2) Ψ]
  calc _ ≤ ∑ ν ∈ Finset.range (A.card / 2 + 1), ∑ ν' ∈ Finset.range (A'.card / 2 + 1),
        (128 * (((K : ℝ) + 1) * (2 * K + 3)) + 24) / κ ^ 4 / (m : ℝ) ^ 2 *
          ∑ μ ∈ Finset.range ((A ∪ A').card / 2 + 1), (1 + (casimir (A ∪ A').card 0 - casimir (A ∪ A').card μ)) *
            quad (sector A ν * sector A' ν' * sector (A ∪ A') μ) Ψ := by
        refine Finset.sum_le_sum fun ν _ => Finset.sum_le_sum fun ν' _ => ?_
        by_cases h : 4 * ν ≤ A.card ∧ 4 * ν' ≤ A'.card
        · rw [ite_eq_left h]
          exact sector_bound hd K m ν ν' hm hn hn' hK hK' h.1 h.2 hκ hκ1 Ψ
        · rw [ite_eq_right h]
          refine mul_nonneg hC0 (Finset.sum_nonneg fun μ hμ => mul_nonneg ?_ (tri_quad_nonneg hd ν ν' μ Ψ))
          rw [Finset.mem_range] at hμ
          have hg : 0 ≤ casimir (A ∪ A').card 0 - casimir (A ∪ A').card μ := casimir_gap_nonneg (by omega)
          linarith
    _ = (128 * (((K : ℝ) + 1) * (2 * K + 3)) + 24) / κ ^ 4 / (m : ℝ) ^ 2 * (sqn Ψ + pairSum (A ∪ A') Ψ) := by
        simp only [← Finset.mul_sum]
        rw [sum_sectors]
    _ = _ := by ring

end HubbardDoping.Spin
