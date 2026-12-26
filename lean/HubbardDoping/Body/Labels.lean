-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Spin.Wall

/-! # Labels of all cells

The sites `V` are divided into cells by a map `cell : V → ι`. A label `ω` gives a direction and a set of flipped sites
for every cell. For a set `X` of holes the amplitude is the inner product with a product of the vectors `b_{χ,B}` of
all cells. -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Body

open scoped BigOperators ComplexConjugate Matrix
open MeasureTheory Classical HubbardDoping.Spin

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- The sites of the cell `i` that do not carry a hole of `X`. -/
def cellSites (cell : V → ι) (X : Finset V) (i : ι) : Finset V := Finset.univ.filter fun y => cell y = i ∧ y ∉ X

/-- The measure for the labels of all cells. -/
def allMeasure (V ι : Type) [Fintype V] [DecidableEq V] [Fintype ι] : Measure (ι → Label V) :=
  Measure.pi fun _ => labelMeasure V

/-- The amplitude `⟨⨂_D b_{χ_D,B_D}, Ψ⟩` of a vector `Ψ` with dummy spins at `X`. -/
def ampl (cell : V → ι) (X : Finset V) (ω : ι → Label V) (Ψ : Cfg V → ℂ) : ℂ :=
  ∑ σ : Cfg V, conj (∏ i, cellVec (cellSites cell X i) (ω i) σ) * Ψ σ

/-- `Ψ` has dummy spins `0` at the sites of `X`. -/
def Dummy (X : Finset V) (Ψ : Cfg V → ℂ) : Prop := ∀ σ : Cfg V, (∃ x ∈ X, σ x ≠ 0) → Ψ σ = 0

private lemma cellSites_disjoint (cell : V → ι) (X : Finset V)
    {i j : ι} (hij : i ≠ j) :
    Disjoint (cellSites cell X i) (cellSites cell X j) := by
  apply Finset.disjoint_left.mpr
  intro y hy hy'
  have hi : cell y = i := (Finset.mem_filter.mp hy).2.1
  have hj : cell y = j := (Finset.mem_filter.mp hy').2.1
  exact hij (hi.symm.trans hj)

private lemma cellSites_cover (cell : V → ι) (X : Finset V) :
    Finset.univ.biUnion (cellSites cell X) = Xᶜ := by
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cellSites,
    Finset.mem_filter, Finset.mem_compl]
  constructor
  · rintro ⟨i, hi, hx⟩
    exact hx
  · intro hx
    exact ⟨cell y, rfl, hx⟩

private lemma prodVec_agrees (A : Finset V) (χ : Fin 2 → ℂ) (B : Finset V)
    (σ τ : Cfg V) (h : ∀ y ∈ A, σ y = τ y) :
    prodVec A χ B σ = prodVec A χ B τ := by
  unfold prodVec
  apply Finset.prod_congr rfl
  intro y hy
  rw [h y hy]

private lemma prodVec_update_of_not_mem (A : Finset V) (χ : Fin 2 → ℂ)
    (B : Finset V) (x : V) (hx : x ∉ A) (σ : Cfg V) (b : Fin 2) :
    prodVec A χ B (Function.update σ x b) = prodVec A χ B σ := by
  apply prodVec_agrees
  intro y hy
  have hyx : y ≠ x := fun h => hx (h ▸ hy)
  simp only [Function.update_of_ne hyx]

private lemma spinA_siteOp_commute (A : Finset V) (a : Fin 3)
    (x : V) (hx : x ∉ A) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (spinA A a) (siteOp x m) := by
  change spinA A a * siteOp x m = siteOp x m * spinA A a
  simp only [spinA, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  have hyx : y ≠ x := fun h => hx (h ▸ hy)
  exact (siteOp_commute hyx _ _).eq

private lemma totSq_siteOp_commute (A : Finset V)
    (x : V) (hx : x ∉ A) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (totSq A) (siteOp x m) := by
  change totSq A * siteOp x m = siteOp x m * totSq A
  simp only [totSq, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have h := spinA_siteOp_commute A a x hx m
  calc
    (spinA A a * spinA A a) * siteOp x m =
        spinA A a * (spinA A a * siteOp x m) := mul_assoc _ _ _
    _ = spinA A a * (siteOp x m * spinA A a) := by rw [h.eq]
    _ = (spinA A a * siteOp x m) * spinA A a := (mul_assoc _ _ _).symm
    _ = (siteOp x m * spinA A a) * spinA A a := by rw [h.eq]
    _ = siteOp x m * (spinA A a * spinA A a) := mul_assoc _ _ _

private lemma spinProj_siteOp_commute (A : Finset V) (k : ℕ)
    (x : V) (hx : x ∉ A) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (spinProj A k) (siteOp x m) := by
  exact spinProj_commute A k (siteOp x m) (totSq_siteOp_commute A x hx m)

private lemma siteOp_reset_mulVec (x : V) (b : Fin 2)
    (f : Cfg V → ℂ) (σ : Cfg V) :
    (siteOp x (fun _ j => if j = b then (1 : ℂ) else 0) *ᵥ f) σ =
      f (Function.update σ x b) := by
  have hm (τ : Cfg V) :
      siteOp x (fun _ j => if j = b then (1 : ℂ) else 0) σ τ =
        if τ = Function.update σ x b then 1 else 0 := by
    change
      (if ∀ y, y ≠ x → σ y = τ y then
        (if τ x = b then (1 : ℂ) else 0) else 0) = _
    by_cases hτ : τ = Function.update σ x b
    · subst τ
      have he : ∀ y, y ≠ x → σ y = Function.update σ x b y := by
        intro y hy
        simp only [Function.update_of_ne hy]
      rw [if_pos he]
      simp
    · by_cases ho : ∀ y, y ≠ x → σ y = τ y
      · have hb : τ x ≠ b := by
          intro hb
          apply hτ
          funext y
          by_cases hy : y = x
          · subst y
            simpa using hb
          · simpa only [Function.update_of_ne hy] using (ho y hy).symm
        simp [ho, hb, hτ]
      · simp [ho, hτ]
  change
    (∑ τ : Cfg V,
      siteOp x (fun _ j => if j = b then (1 : ℂ) else 0) σ τ * f τ) = _
  simp_rw [hm]
  simp [ite_mul]

private lemma cellVec_update_of_not_mem (A : Finset V) (p : Label V)
    (x : V) (hx : x ∉ A) (σ : Cfg V) (b : Fin 2) :
    cellVec A p (Function.update σ x b) = cellVec A p σ := by
  by_cases hp : p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card
  · have he : cellVec A p =
        ((Real.sqrt ((A.card - 2 * p.2.card : ℕ) + 1) : ℝ) : ℂ) •
          (spinProj A (A.card - 2 * p.2.card) *ᵥ
            prodVec A (dirVec p.1) p.2) := by
      exact if_pos hp
    simp only [he, Pi.smul_apply, smul_eq_mul]
    congr 1
    let P : Op V := spinProj A (A.card - 2 * p.2.card)
    let f : Cfg V → ℂ := prodVec A (dirVec p.1) p.2
    let R : Op V := siteOp x (fun _ j => if j = b then (1 : ℂ) else 0)
    have hc : Commute P R :=
      spinProj_siteOp_commute A (A.card - 2 * p.2.card) x hx _
    have hf : R *ᵥ f = f := by
      funext τ
      change
        (siteOp x (fun _ j => if j = b then (1 : ℂ) else 0) *ᵥ
          prodVec A (dirVec p.1) p.2) τ =
            prodVec A (dirVec p.1) p.2 τ
      rw [siteOp_reset_mulVec]
      exact prodVec_update_of_not_mem A (dirVec p.1) p.2 x hx τ b
    change (P *ᵥ f) (Function.update σ x b) = (P *ᵥ f) σ
    calc
      (P *ᵥ f) (Function.update σ x b) =
          (R *ᵥ (P *ᵥ f)) σ :=
        (siteOp_reset_mulVec x b (P *ᵥ f) σ).symm
      _ = ((R * P) *ᵥ f) σ := by rw [Matrix.mulVec_mulVec]
      _ = ((P * R) *ᵥ f) σ := by rw [← hc.eq]
      _ = (P *ᵥ (R *ᵥ f)) σ := by rw [Matrix.mulVec_mulVec]
      _ = (P *ᵥ f) σ := by rw [hf]
  · simp [cellVec, hp]

private lemma agrees_of_update_invariant (A : Finset V) (f : Cfg V → ℂ)
    (hf : ∀ x, x ∉ A → ∀ (σ : Cfg V) (b : Fin 2),
      f (Function.update σ x b) = f σ)
    (σ τ : Cfg V) (hστ : ∀ y ∈ A, σ y = τ y) :
    f σ = f τ := by
  have haux (S : Finset V) :
      f (fun y => if y ∈ S then τ y else σ y) = f σ := by
    induction S using Finset.induction_on with
    | empty =>
        simp
    | @insert x S hx ih =>
        have heq :
            (fun y => if y ∈ insert x S then τ y else σ y) =
              Function.update (fun y => if y ∈ S then τ y else σ y) x (τ x) := by
          funext y
          by_cases hy : y = x
          · subst y
            simp
          · simp [hy, Function.update_of_ne hy]
        rw [heq]
        by_cases hxA : x ∈ A
        · have hu :
              Function.update (fun y => if y ∈ S then τ y else σ y) x (τ x) =
                (fun y => if y ∈ S then τ y else σ y) := by
            funext y
            by_cases hy : y = x
            · subst y
              simpa [hx] using (hστ x hxA).symm
            · simp only [Function.update_of_ne hy]
          rw [hu]
          exact ih
        · rw [hf x hxA]
          exact ih
  have h := haux Finset.univ
  simpa using h.symm

private lemma cellVec_agrees (A : Finset V) (p : Label V)
    (σ τ : Cfg V) (h : ∀ y ∈ A, σ y = τ y) :
    cellVec A p σ = cellVec A p τ := by
  exact agrees_of_update_invariant A (cellVec A p)
    (fun x hx σ b => cellVec_update_of_not_mem A p x hx σ b) σ τ h

private def clearCfg (T : Finset V) (σ : Cfg V) : Cfg V :=
  fun y => if y ∈ T then 0 else σ y

private def partialVec (T : Finset V) (ρ Ψ : Cfg V → ℂ) (τ : Cfg V) : ℂ :=
  if ∀ y ∈ T, τ y = 0 then
    ∑ σ : Cfg V, if ∀ y, y ∉ T → σ y = τ y then
      conj (ρ σ) * Ψ σ else 0
  else 0

private lemma sqn_partialVec (T : Finset V) (ρ Ψ : Cfg V → ℂ) :
    sqn (partialVec T ρ Ψ) = partNorm T ρ Ψ := by
  unfold sqn partialVec partNorm
  apply Finset.sum_congr rfl
  intro τ hτ
  split_ifs <;> simp_all

private lemma sum_cfg_glue (A T : Finset V) (hAT : Disjoint A T)
    (σ τ : Cfg V) (f : Cfg V → ℂ) :
    (∑ η : Cfg V,
      if (∀ y, y ∉ A → η y = τ y) ∧
          (∀ y ∈ T, η y = 0) ∧
          (∀ y, y ∉ T → σ y = η y) then f η else 0) =
      if (∀ y ∈ T, τ y = 0) ∧
          (∀ y, y ∉ (T ∪ A) → σ y = τ y) then
        f (clearCfg T σ) else 0 := by
  have hcond (η : Cfg V) :
      ((∀ y, y ∉ A → η y = τ y) ∧
        (∀ y ∈ T, η y = 0) ∧
        (∀ y, y ∉ T → σ y = η y)) ↔
      η = clearCfg T σ ∧
        ((∀ y ∈ T, τ y = 0) ∧
          (∀ y, y ∉ (T ∪ A) → σ y = τ y)) := by
    constructor
    · rintro ⟨hA, hT, hστ⟩
      refine ⟨?_, ?_, ?_⟩
      · funext y
        by_cases hy : y ∈ T
        · simpa only [clearCfg, if_pos hy] using hT y hy
        · simpa only [clearCfg, if_neg hy] using (hστ y hy).symm
      · intro y hyT
        have hyA : y ∉ A := fun hyA =>
          Finset.disjoint_left.mp hAT hyA hyT
        exact (hA y hyA).symm.trans (hT y hyT)
      · intro y hy
        have hyT : y ∉ T := fun hyT =>
          hy (Finset.mem_union_left A hyT)
        have hyA : y ∉ A := fun hyA =>
          hy (Finset.mem_union_right T hyA)
        exact (hστ y hyT).trans (hA y hyA)
    · rintro ⟨rfl, hτ, hστ⟩
      refine ⟨?_, ?_, ?_⟩
      · intro y hyA
        by_cases hyT : y ∈ T
        · simpa only [clearCfg, if_pos hyT] using (hτ y hyT).symm
        · have hy : y ∉ (T ∪ A) := by
            simp only [Finset.mem_union, not_or]
            exact ⟨hyT, hyA⟩
          simpa only [clearCfg, if_neg hyT] using hστ y hy
      · intro y hyT
        simp only [clearCfg, if_pos hyT]
      · intro y hyT
        simp only [clearCfg, if_neg hyT]
  simp_rw [hcond]
  by_cases h :
      (∀ y ∈ T, τ y = 0) ∧
        (∀ y, y ∉ (T ∪ A) → σ y = τ y)
  · rw [if_pos h, Finset.sum_eq_single (clearCfg T σ)]
    · rw [if_pos ⟨rfl, h⟩]
    · intro η _ hne
      rw [if_neg (fun hh => hne hh.1)]
    · intro hh
      exact (hh (Finset.mem_univ _)).elim
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun η _ => if_neg (fun hh => h hh.2)

private lemma partialVec_union (A T : Finset V) (hAT : Disjoint A T)
    (ρ b Ψ : Cfg V → ℂ)
    (hb : ∀ σ τ : Cfg V, (∀ y ∈ A, σ y = τ y) → b σ = b τ) :
    partialVec A b (partialVec T ρ Ψ) =
      partialVec (T ∪ A) (fun σ => ρ σ * b σ) Ψ := by
  funext τ
  by_cases hzA : ∀ y ∈ A, τ y = 0
  · have hz :
        (∀ y ∈ T ∪ A, τ y = 0) ↔ ∀ y ∈ T, τ y = 0 := by
      constructor
      · intro h y hy
        exact h y (Finset.mem_union_left A hy)
      · intro h y hy
        rcases Finset.mem_union.mp hy with hy | hy
        · exact h y hy
        · exact hzA y hy
    have hinner :
        (∑ η : Cfg V,
          if ∀ y, y ∉ A → η y = τ y then
            conj (b η) * partialVec T ρ Ψ η else 0) =
        if ∀ y ∈ T, τ y = 0 then
          ∑ σ : Cfg V,
            if ∀ y, y ∉ (T ∪ A) → σ y = τ y then
              conj (ρ σ * b σ) * Ψ σ else 0
        else 0 := by
      calc
        (∑ η : Cfg V,
          if ∀ y, y ∉ A → η y = τ y then
            conj (b η) * partialVec T ρ Ψ η else 0) =
            ∑ η : Cfg V, ∑ σ : Cfg V,
              if (∀ y, y ∉ A → η y = τ y) ∧
                  (∀ y ∈ T, η y = 0) ∧
                  (∀ y, y ∉ T → σ y = η y) then
                conj (b η) * (conj (ρ σ) * Ψ σ) else 0 := by
          apply Finset.sum_congr rfl
          intro η hη
          by_cases hA : ∀ y, y ∉ A → η y = τ y
          · rw [if_pos hA]
            by_cases hT : ∀ y ∈ T, η y = 0
            · unfold partialVec
              rw [if_pos hT, Finset.mul_sum]
              refine Finset.sum_congr rfl fun σ _ => ?_
              by_cases hs : ∀ y, y ∉ T → σ y = η y
              · rw [if_pos hs, if_pos ⟨hA, hT, hs⟩]
              · rw [if_neg hs, if_neg (fun hh => hs hh.2.2), mul_zero]
            · unfold partialVec
              rw [if_neg hT, mul_zero]
              exact (Finset.sum_eq_zero fun σ _ => if_neg (fun hh => hT hh.2.1)).symm
          · rw [if_neg hA]
            exact (Finset.sum_eq_zero fun σ _ => if_neg (fun hh => hA hh.1)).symm
        _ = ∑ σ : Cfg V, ∑ η : Cfg V,
              if (∀ y, y ∉ A → η y = τ y) ∧
                  (∀ y ∈ T, η y = 0) ∧
                  (∀ y, y ∉ T → σ y = η y) then
                conj (b η) * (conj (ρ σ) * Ψ σ) else 0 :=
          Finset.sum_comm
        _ = ∑ σ : Cfg V,
              if (∀ y ∈ T, τ y = 0) ∧
                  (∀ y, y ∉ (T ∪ A) → σ y = τ y) then
                conj (b (clearCfg T σ)) * (conj (ρ σ) * Ψ σ) else 0 := by
          apply Finset.sum_congr rfl
          intro σ hσ
          exact sum_cfg_glue A T hAT σ τ
            (fun η => conj (b η) * (conj (ρ σ) * Ψ σ))
        _ = if ∀ y ∈ T, τ y = 0 then
              ∑ σ : Cfg V,
                if ∀ y, y ∉ (T ∪ A) → σ y = τ y then
                  conj (ρ σ * b σ) * Ψ σ else 0
            else 0 := by
          by_cases hT : ∀ y ∈ T, τ y = 0
          · rw [if_pos hT]
            apply Finset.sum_congr rfl
            intro σ hσ
            have hbσ : b (clearCfg T σ) = b σ := by
              apply hb
              intro y hyA
              have hyT : y ∉ T := fun hyT =>
                Finset.disjoint_left.mp hAT hyA hyT
              simp only [clearCfg, if_neg hyT]
            rw [hbσ]
            by_cases hs : ∀ y, y ∉ (T ∪ A) → σ y = τ y
            · rw [if_pos ⟨hT, hs⟩, if_pos hs, map_mul]
              ring
            · rw [if_neg (fun hh => hs hh.2), if_neg hs]
          · rw [if_neg hT]
            exact Finset.sum_eq_zero fun σ _ => if_neg (fun hh => hT hh.1)
    simpa only [partialVec, if_pos hzA, hz] using hinner
  · have hz : ¬ ∀ y ∈ T ∪ A, τ y = 0 := by
      intro h
      apply hzA
      intro y hy
      exact h y (Finset.mem_union_right T hy)
    simp only [partialVec, if_neg hzA, if_neg hz]

private lemma partNorm_union (A T : Finset V) (hAT : Disjoint A T)
    (ρ b Ψ : Cfg V → ℂ)
    (hb : ∀ σ τ : Cfg V, (∀ y ∈ A, σ y = τ y) → b σ = b τ) :
    partNorm (T ∪ A) (fun σ => ρ σ * b σ) Ψ =
      partNorm A b (partialVec T ρ Ψ) := by
  calc
    partNorm (T ∪ A) (fun σ => ρ σ * b σ) Ψ =
        sqn (partialVec (T ∪ A) (fun σ => ρ σ * b σ) Ψ) :=
      (sqn_partialVec (T ∪ A) (fun σ => ρ σ * b σ) Ψ).symm
    _ = sqn (partialVec A b (partialVec T ρ Ψ)) := by
      rw [partialVec_union A T hAT ρ b Ψ hb]
    _ = partNorm A b (partialVec T ρ Ψ) :=
      sqn_partialVec A b (partialVec T ρ Ψ)

private lemma integrate_cell (A T : Finset V) (hAT : Disjoint A T)
    (ρ Ψ : Cfg V → ℂ) :
    Measurable (fun p : Label V =>
      partNorm (T ∪ A) (fun σ => ρ σ * cellVec A p σ) Ψ) ∧
    Integrable (fun p : Label V =>
      partNorm (T ∪ A) (fun σ => ρ σ * cellVec A p σ) Ψ)
      (labelMeasure V) ∧
    (∫ p : Label V,
      partNorm (T ∪ A) (fun σ => ρ σ * cellVec A p σ) Ψ
        ∂labelMeasure V) = partNorm T ρ Ψ := by
  have hfun :
      (fun p : Label V =>
        partNorm (T ∪ A) (fun σ => ρ σ * cellVec A p σ) Ψ) =
      (fun p : Label V =>
        partNorm A (cellVec A p) (partialVec T ρ Ψ)) := by
    funext p
    exact partNorm_union A T hAT ρ (cellVec A p) Ψ
      (fun σ τ h => cellVec_agrees A p σ τ h)
  rw [hfun]
  refine ⟨(integrable_partNorm_cellVec A (partialVec T ρ Ψ)).1,
    (integrable_partNorm_cellVec A (partialVec T ρ Ψ)).2, ?_⟩
  rw [lemma_3_1_resolution, sqn_partialVec]

private lemma partNorm_compl_dummy (X : Finset V) (ρ Ψ : Cfg V → ℂ)
    (hΨ : Dummy X Ψ) :
    partNorm Xᶜ ρ Ψ =
      ‖∑ σ : Cfg V, conj (ρ σ) * Ψ σ‖ ^ 2 := by
  let τ₀ : Cfg V := fun _ => 0
  have hinner (τ : Cfg V) (hτ : ∃ x ∈ X, τ x ≠ 0) :
      (∑ σ : Cfg V,
        if ∀ y, y ∉ Xᶜ → σ y = τ y then
          conj (ρ σ) * Ψ σ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro σ hσ
    by_cases hs : ∀ y, y ∉ Xᶜ → σ y = τ y
    · obtain ⟨x, hx, hne⟩ := hτ
      have he : σ x = τ x := hs x (by simpa using hx)
      have hbad : ∃ x ∈ X, σ x ≠ 0 :=
        ⟨x, hx, fun h => hne (he.symm.trans h)⟩
      simp only [if_pos hs, hΨ σ hbad, mul_zero]
    · simp only [if_neg hs]
  have hinner₀ :
      (∑ σ : Cfg V,
        if ∀ y, y ∉ Xᶜ → σ y = 0 then
          conj (ρ σ) * Ψ σ else 0) =
        ∑ σ : Cfg V, conj (ρ σ) * Ψ σ := by
    apply Finset.sum_congr rfl
    intro σ hσ
    by_cases hs : ∀ y, y ∉ Xᶜ → σ y = 0
    · simp only [if_pos hs]
    · have hbad : ∃ x ∈ X, σ x ≠ 0 := by
        by_contra hn
        apply hs
        intro y hy
        by_contra hne
        exact hn ⟨y, by simpa using hy, hne⟩
      simp only [if_neg hs, hΨ σ hbad, mul_zero]
  unfold partNorm
  calc
    (∑ τ : Cfg V, if ∀ y ∈ Xᶜ, τ y = 0 then
      ‖∑ σ : Cfg V,
        if ∀ y, y ∉ Xᶜ → σ y = τ y then
          conj (ρ σ) * Ψ σ else 0‖ ^ 2 else 0) =
        if ∀ y ∈ Xᶜ, τ₀ y = 0 then
          ‖∑ σ : Cfg V,
            if ∀ y, y ∉ Xᶜ → σ y = τ₀ y then
              conj (ρ σ) * Ψ σ else 0‖ ^ 2 else 0 := by
      apply Finset.sum_eq_single τ₀
      · intro τ hτ hne
        by_cases hz : ∀ y ∈ Xᶜ, τ y = 0
        · rw [if_pos hz]
          have hbad : ∃ x ∈ X, τ x ≠ 0 := by
            by_contra hn
            apply hne
            funext y
            change τ y = 0
            by_cases hy : y ∈ X
            · by_contra hny
              exact hn ⟨y, hy, hny⟩
            · exact hz y (Finset.mem_compl.mpr hy)
          rw [hinner τ hbad]
          simp
        · simp only [if_neg hz]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    _ = ‖∑ σ : Cfg V, conj (ρ σ) * Ψ σ‖ ^ 2 := by
      have hz : ∀ y ∈ Xᶜ, τ₀ y = 0 := fun _ _ => rfl
      rw [if_pos hz]
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hinner₀

private lemma ampl_eq_partNorm (cell : V → ι) (X : Finset V)
    (ω : ι → Label V) (Ψ : Cfg V → ℂ) (hΨ : Dummy X Ψ) :
    ‖ampl cell X ω Ψ‖ ^ 2 =
      partNorm Xᶜ (fun σ => ∏ i, cellVec (cellSites cell X i) (ω i) σ) Ψ := by
  exact (partNorm_compl_dummy X
    (fun σ => ∏ i, cellVec (cellSites cell X i) (ω i) σ) Ψ hΨ).symm

private lemma measurable_finset_map {α : Type*} [MeasurableSpace α]
    (f : Finset V → α) : Measurable f := by
  intro s hs
  trivial

private lemma measurable_flipVec_entry (y : V) (j : Fin 2) :
    Measurable (fun p : Label V => flipVec (dirVec p.1) p.2 y j) := by
  have hd (k : Fin 2) :
      Measurable (fun p : Label V => dirVec p.1 k) :=
    ((measurable_pi_apply k).comp measurable_dirVec).comp measurable_fst
  have hp (k : Fin 2) :
      Measurable (fun p : Label V => perp (dirVec p.1) k) := by
    fin_cases k
    · change Measurable (fun p : Label V => -conj (dirVec p.1 1))
      exact (Complex.continuous_conj.measurable.comp (hd 1)).neg
    · change Measurable (fun p : Label V => conj (dirVec p.1 0))
      exact Complex.continuous_conj.measurable.comp (hd 0)
  have hmem : MeasurableSet {p : Label V | y ∈ p.2} :=
    (show MeasurableSet {B : Finset V | y ∈ B} from by trivial).preimage
      measurable_snd
  have hf := hp j
  have hg := hd j
  have hm : Measurable (fun p : Label V =>
      if y ∈ p.2 then perp (dirVec p.1) j else dirVec p.1 j) := by
    apply Measurable.ite <;> assumption
  simpa only [flipVec, ite_apply] using hm

private lemma measurable_cellVec_entry (A : Finset V) (σ : Cfg V) :
    Measurable (fun p : Label V => cellVec A p σ) := by
  have hgood :
      MeasurableSet {p : Label V | p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card} :=
    (show MeasurableSet {B : Finset V | B ⊆ A ∧ 2 * B.card ≤ A.card}
      from by trivial).preimage measurable_snd
  have hc : Measurable (fun p : Label V =>
      ((Real.sqrt ((A.card - 2 * p.2.card : ℕ) + 1) : ℝ) : ℂ)) :=
    (measurable_finset_map (fun B : Finset V =>
      ((Real.sqrt ((A.card - 2 * B.card : ℕ) + 1) : ℝ) : ℂ))).comp
        measurable_snd
  have hm (τ : Cfg V) : Measurable (fun p : Label V =>
      spinProj A (A.card - 2 * p.2.card) σ τ) :=
    (measurable_finset_map (fun B : Finset V =>
      spinProj A (A.card - 2 * B.card) σ τ)).comp measurable_snd
  have hprod (τ : Cfg V) : Measurable (fun p : Label V =>
      prodVec A (dirVec p.1) p.2 τ) := by
    unfold prodVec
    exact Finset.measurable_prod _ fun y hy =>
      measurable_flipVec_entry y (τ y)
  have hv : Measurable (fun p : Label V =>
      (spinProj A (A.card - 2 * p.2.card) *ᵥ
        prodVec A (dirVec p.1) p.2) σ) := by
    change Measurable (fun p : Label V =>
      ∑ τ : Cfg V, spinProj A (A.card - 2 * p.2.card) σ τ *
        prodVec A (dirVec p.1) p.2 τ)
    exact Finset.measurable_sum _ fun τ hτ => (hm τ).mul (hprod τ)
  have hmul := hc.mul hv
  have hmeas : Measurable (fun p : Label V =>
      if p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card then
        ((Real.sqrt ((A.card - 2 * p.2.card : ℕ) + 1) : ℝ) : ℂ) *
          (spinProj A (A.card - 2 * p.2.card) *ᵥ
            prodVec A (dirVec p.1) p.2) σ
      else 0) := by
    apply Measurable.ite
    all_goals first | assumption | exact measurable_const
  simpa only [cellVec, ite_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    using hmeas

private lemma norm_dirVec_entry_le_one (z : Dir) (j : Fin 2) :
    ‖dirVec z j‖ ≤ 1 := by
  have hs :
      Complex.normSq (dirVec z 0) + Complex.normSq (dirVec z 1) = 1 := by
    have h := dirVec_unit z
    change (∑ k : Fin 2, conj (dirVec z k) * dirVec z k) = (1 : ℂ) at h
    rw [Fin.sum_univ_two] at h
    simpa only [Complex.add_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.one_re, Complex.normSq_apply, neg_mul,
      sub_neg_eq_add] using congrArg Complex.re h
  have hsum : (∑ k : Fin 2, ‖dirVec z k‖ ^ 2) = 1 := by
    simpa only [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq] using hs
  have hj : ‖dirVec z j‖ ^ 2 ≤ 1 := by
    calc
      ‖dirVec z j‖ ^ 2 ≤ ∑ k : Fin 2, ‖dirVec z k‖ ^ 2 :=
        Finset.single_le_sum (fun k hk => sq_nonneg ‖dirVec z k‖)
          (Finset.mem_univ j)
      _ = 1 := hsum
  nlinarith [norm_nonneg (dirVec z j)]

private lemma norm_perp_dirVec_entry_le_one (z : Dir) (j : Fin 2) :
    ‖perp (dirVec z) j‖ ≤ 1 := by
  fin_cases j
  · simpa [perp] using norm_dirVec_entry_le_one z 1
  · simpa [perp] using norm_dirVec_entry_le_one z 0

private lemma norm_flipVec_entry_le_one (z : Dir) (B : Finset V)
    (y : V) (j : Fin 2) :
    ‖flipVec (dirVec z) B y j‖ ≤ 1 := by
  unfold flipVec
  split_ifs
  · exact norm_perp_dirVec_entry_le_one z j
  · exact norm_dirVec_entry_le_one z j

private lemma real_prod_le_prod {α : Type*} (s : Finset α) (f g : α → ℝ) :
    (∀ a ∈ s, 0 ≤ f a) → (∀ a ∈ s, f a ≤ g a) →
      (∏ a ∈ s, f a) ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro hf hfg
      simp
  | @insert a s ha ih =>
      intro hf hfg
      have hfs : ∀ b ∈ s, 0 ≤ f b :=
        fun b hb => hf b (Finset.mem_insert_of_mem hb)
      have hfgs : ∀ b ∈ s, f b ≤ g b :=
        fun b hb => hfg b (Finset.mem_insert_of_mem hb)
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      simp only [Finset.prod_insert ha]
      exact mul_le_mul hfga (ih hfs hfgs)
        (Finset.prod_nonneg hfs) (hfa.trans hfga)

private lemma norm_prodVec_le_one (A : Finset V) (z : Dir)
    (B : Finset V) (σ : Cfg V) :
    ‖prodVec A (dirVec z) B σ‖ ≤ 1 := by
  calc
    ‖prodVec A (dirVec z) B σ‖ =
        ∏ y ∈ A, ‖flipVec (dirVec z) B y (σ y)‖ := by
      simp only [prodVec, norm_prod]
    _ ≤ ∏ _y ∈ A, (1 : ℝ) :=
      real_prod_le_prod A _ _ (fun y hy => norm_nonneg _)
        (fun y hy => norm_flipVec_entry_le_one z B y (σ y))
    _ = 1 := by simp

private lemma norm_mulVec_le_sum (M : Op V) (f : Cfg V → ℂ)
    (hf : ∀ τ, ‖f τ‖ ≤ 1) (σ : Cfg V) :
    ‖(M *ᵥ f) σ‖ ≤ ∑ τ : Cfg V, ‖M σ τ‖ := by
  change ‖∑ τ : Cfg V, M σ τ * f τ‖ ≤ _
  calc
    ‖∑ τ : Cfg V, M σ τ * f τ‖ ≤
        ∑ τ : Cfg V, ‖M σ τ * f τ‖ := norm_sum_le _ _
    _ ≤ ∑ τ : Cfg V, ‖M σ τ‖ := by
      apply Finset.sum_le_sum
      intro τ hτ
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hf τ)

private lemma cellVec_uniform_bound (A : Finset V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : Label V) (σ : Cfg V), ‖cellVec A p σ‖ ≤ M := by
  let C : Finset V → Cfg V → ℝ := fun B σ =>
    ‖((Real.sqrt ((A.card - 2 * B.card : ℕ) + 1) : ℝ) : ℂ)‖ *
      ∑ τ : Cfg V, ‖spinProj A (A.card - 2 * B.card) σ τ‖
  have hC (B : Finset V) (σ : Cfg V) : 0 ≤ C B σ :=
    mul_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun τ hτ => norm_nonneg _)
  let M : ℝ := ∑ B : Finset V, ∑ σ : Cfg V, C B σ
  have hM : 0 ≤ M :=
    Finset.sum_nonneg fun B hB =>
      Finset.sum_nonneg fun σ hσ => hC B σ
  have hCM (B : Finset V) (σ : Cfg V) : C B σ ≤ M := by
    calc
      C B σ ≤ ∑ τ : Cfg V, C B τ :=
        Finset.single_le_sum (fun τ hτ => hC B τ) (Finset.mem_univ σ)
      _ ≤ M :=
        Finset.single_le_sum
          (fun B' hB' => Finset.sum_nonneg fun τ hτ => hC B' τ)
          (Finset.mem_univ B)
  refine ⟨M, hM, ?_⟩
  intro p σ
  by_cases hp : p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card
  · have hv :
        ‖(spinProj A (A.card - 2 * p.2.card) *ᵥ
          prodVec A (dirVec p.1) p.2) σ‖ ≤
          ∑ τ : Cfg V, ‖spinProj A (A.card - 2 * p.2.card) σ τ‖ :=
      norm_mulVec_le_sum _ _
        (fun τ => norm_prodVec_le_one A p.1 p.2 τ) σ
    calc
      ‖cellVec A p σ‖ =
          ‖((Real.sqrt ((A.card - 2 * p.2.card : ℕ) + 1) : ℝ) : ℂ)‖ *
            ‖(spinProj A (A.card - 2 * p.2.card) *ᵥ
              prodVec A (dirVec p.1) p.2) σ‖ := by
        simp [cellVec, hp, norm_mul]
      _ ≤ C p.2 σ := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ ≤ M := hCM p.2 σ
  · simpa [cellVec, hp] using hM

private lemma integrable_sq_sum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → Cfg V → ℂ)
    (hf : ∀ σ, Measurable (fun ω => f ω σ))
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ ω σ, ‖f ω σ‖ ≤ M)
    (Ψ : Cfg V → ℂ) :
    Integrable (fun ω => ‖∑ σ : Cfg V, conj (f ω σ) * Ψ σ‖ ^ 2) μ := by
  obtain ⟨M, hM, hb⟩ := hb
  let B : ℝ := ∑ σ : Cfg V, M * ‖Ψ σ‖
  have hB : 0 ≤ B :=
    Finset.sum_nonneg fun σ hσ => mul_nonneg hM (norm_nonneg _)
  have hsum (ω : Ω) :
      ‖∑ σ : Cfg V, conj (f ω σ) * Ψ σ‖ ≤ B := by
    calc
      ‖∑ σ : Cfg V, conj (f ω σ) * Ψ σ‖ ≤
          ∑ σ : Cfg V, ‖conj (f ω σ) * Ψ σ‖ := norm_sum_le _ _
      _ = ∑ σ : Cfg V, ‖f ω σ‖ * ‖Ψ σ‖ := by
        simp only [norm_mul, Complex.norm_conj]
      _ ≤ B :=
        Finset.sum_le_sum fun σ hσ =>
          mul_le_mul_of_nonneg_right (hb ω σ) (norm_nonneg _)
  have hg : Measurable (fun ω => ∑ σ : Cfg V, conj (f ω σ) * Ψ σ) :=
    Finset.measurable_sum _ fun σ hσ =>
      (Complex.continuous_conj.measurable.comp (hf σ)).mul measurable_const
  have hmeas : Measurable (fun ω =>
      ‖∑ σ : Cfg V, conj (f ω σ) * Ψ σ‖ ^ 2) :=
    hg.norm.pow_const 2
  refine (integrable_const (B ^ 2)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [hsum ω, norm_nonneg (∑ σ : Cfg V, conj (f ω σ) * Ψ σ)]

private lemma integrable_label_product
    (cell : V → ι) (X : Finset V) (S : Finset ι) (Ψ : Cfg V → ℂ)
    (ρ : (ι → Label V) → Cfg V → ℂ)
    (hρ : ∀ σ, Measurable (fun ω => ρ ω σ))
    (hρb : ∃ C : ℝ, ∀ ω σ, ‖ρ ω σ‖ ≤ C) :
    Integrable (fun ω =>
      ‖∑ σ : Cfg V,
        conj (ρ ω σ * ∏ k ∈ S, cellVec (cellSites cell X k) (ω k) σ) *
          Ψ σ‖ ^ 2) (allMeasure V ι) := by
  letI : IsFiniteMeasure (labelMeasure V) := by
    unfold labelMeasure
    infer_instance
  letI : IsFiniteMeasure (allMeasure V ι) := by
    unfold allMeasure
    infer_instance
  have hh (k : ι) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : Label V) (σ : Cfg V),
        ‖cellVec (cellSites cell X k) p σ‖ ≤ M :=
    cellVec_uniform_bound (cellSites cell X k)
  choose M hM0 hM using hh
  obtain ⟨C, hC⟩ := hρb
  refine integrable_sq_sum (allMeasure V ι)
    (fun ω σ => ρ ω σ *
      ∏ k ∈ S, cellVec (cellSites cell X k) (ω k) σ) ?_ ?_ Ψ
  · intro σ
    exact (hρ σ).mul (Finset.measurable_prod _ fun k hk =>
      (measurable_cellVec_entry (cellSites cell X k) σ).comp
        (measurable_pi_apply k))
  · refine ⟨max C 0 * ∏ k ∈ S, M k, ?_, ?_⟩
    · exact mul_nonneg (le_max_right _ _)
        (Finset.prod_nonneg fun k hk => hM0 k)
    · intro ω σ
      rw [norm_mul, norm_prod]
      exact mul_le_mul
        ((hC ω σ).trans (le_max_left _ _))
        (real_prod_le_prod S _ _ (fun k hk => norm_nonneg _)
          (fun k hk => hM k (ω k) σ))
        (Finset.prod_nonneg fun k hk => norm_nonneg _)
        (le_max_right _ _)

private lemma sum_cfg_of_isEmpty [IsEmpty V] {α : Type*} [AddCommMonoid α]
    (f : Cfg V → α) :
    (∑ σ : Cfg V, f σ) = f (fun _ => 0) := by
  classical
  apply Finset.sum_eq_single (fun _ => 0)
  · intro σ hσ hne
    exact (hne (funext fun v => isEmptyElim v)).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

private lemma label_sigmaFinite : SigmaFinite (labelMeasure V) := by
  unfold labelMeasure
  infer_instance

private lemma measurable_partNorm {Ω : Type*} [MeasurableSpace Ω] (T : Finset V)
    (f : Ω → Cfg V → ℂ) (hf : ∀ σ, Measurable fun ω => f ω σ) (Ψ : Cfg V → ℂ) :
    Measurable fun ω => partNorm T (f ω) Ψ := by
  unfold partNorm
  refine Finset.measurable_sum _ fun τ _ => ?_
  by_cases hτ : ∀ y ∈ T, τ y = 0
  · simp only [if_pos hτ]
    refine Measurable.pow_const (Measurable.norm ?_) 2
    refine Finset.measurable_sum _ fun σ _ => ?_
    by_cases hσ : ∀ y, y ∉ T → σ y = τ y
    · simp only [if_pos hσ]
      exact (Complex.continuous_conj.measurable.comp (hf σ)).mul measurable_const
    · simp only [if_neg hσ]
      exact measurable_const
  · simp only [if_neg hτ]
    exact measurable_const

private lemma partNorm_nonneg' (T : Finset V) (ρ Ψ : Cfg V → ℂ) : 0 ≤ partNorm T ρ Ψ := by
  unfold partNorm
  refine Finset.sum_nonneg fun τ _ => ?_
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

private lemma lintegral_cell (A T : Finset V) (hAT : Disjoint A T) (ρ Ψ : Cfg V → ℂ) :
    ∫⁻ p : Label V, ENNReal.ofReal
      (partNorm (T ∪ A) (fun σ => ρ σ * cellVec A p σ) Ψ) ∂labelMeasure V =
      ENNReal.ofReal (partNorm T ρ Ψ) := by
  obtain ⟨_, hi, he⟩ := integrate_cell A T hAT ρ Ψ
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun p => partNorm_nonneg' _ _ _)]

/-- The labels of the cells of `S` are integrated out one after the other. -/
private lemma lmarginal_cells (cell : V → ι) (X T : Finset V) (S : Finset ι)
    (hT : ∀ k ∈ S, Disjoint (cellSites cell X k) T) (ρ Ψ : Cfg V → ℂ) :
    lmarginal (fun _ : ι => labelMeasure V) S (fun ω => ENNReal.ofReal
      (partNorm (T ∪ S.biUnion (cellSites cell X))
        (fun σ => ρ σ * ∏ k ∈ S, cellVec (cellSites cell X k) (ω k) σ) Ψ)) =
      fun _ => ENNReal.ofReal (partNorm T ρ Ψ) := by
  haveI : SigmaFinite (labelMeasure V) := label_sigmaFinite
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k₀ S hk ih =>
    have hmeas : Measurable (fun ω : ι → Label V => ENNReal.ofReal
        (partNorm (T ∪ (insert k₀ S).biUnion (cellSites cell X))
          (fun σ => ρ σ * ∏ k ∈ insert k₀ S, cellVec (cellSites cell X k) (ω k) σ) Ψ)) := by
      refine ENNReal.measurable_ofReal.comp
        (measurable_partNorm _ (fun (ω : ι → Label V) σ => ρ σ * ∏ k ∈ insert k₀ S,
          cellVec (cellSites cell X k) (ω k) σ) (fun σ => ?_) Ψ)
      exact measurable_const.mul (Finset.measurable_prod _ fun k _ =>
        (measurable_cellVec_entry (cellSites cell X k) σ).comp (measurable_pi_apply k))
    rw [lmarginal_insert' _ hmeas hk]
    refine Eq.trans ?_ (ih fun k h => hT k (Finset.mem_insert_of_mem h))
    refine congrArg (lmarginal (fun _ : ι => labelMeasure V) S) ?_
    funext ω
    have hd : Disjoint (cellSites cell X k₀) (T ∪ S.biUnion (cellSites cell X)) := by
      rw [Finset.disjoint_union_right, Finset.disjoint_biUnion_right]
      refine ⟨hT k₀ (Finset.mem_insert_self _ _), fun k h => cellSites_disjoint cell X ?_⟩
      rintro rfl
      exact hk h
    rw [← lintegral_cell (cellSites cell X k₀) _ hd]
    refine lintegral_congr fun p => ?_
    have hU : T ∪ (insert k₀ S).biUnion (cellSites cell X) =
        (T ∪ S.biUnion (cellSites cell X)) ∪ cellSites cell X k₀ := by
      rw [Finset.biUnion_insert, Finset.union_comm (cellSites cell X k₀), Finset.union_assoc]
    have hv : (fun σ => ρ σ * ∏ k ∈ insert k₀ S,
          cellVec (cellSites cell X k) (Function.update ω k₀ p k) σ) =
        fun σ => (ρ σ * ∏ k ∈ S, cellVec (cellSites cell X k) (ω k) σ) *
          cellVec (cellSites cell X k₀) p σ := by
      funext σ
      have hp : ∏ k ∈ S, cellVec (cellSites cell X k) (Function.update ω k₀ p k) σ =
          ∏ k ∈ S, cellVec (cellSites cell X k) (ω k) σ := by
        refine Finset.prod_congr rfl fun k h => ?_
        have hne : k ≠ k₀ := by
          rintro rfl
          exact hk h
        rw [Function.update_of_ne hne]
      rw [Finset.prod_insert hk, Function.update_self, hp]
      ring
    rw [hU, hv]

/-- The same for the squared amplitude, with a vector and a condition that do not depend on the labels in `S`. -/
private lemma lmarginal_ampl (cell : V → ι) (X T : Finset V) (S : Finset ι)
    (hT : ∀ k ∈ S, Disjoint (cellSites cell X k) T)
    (hcov : T ∪ S.biUnion (cellSites cell X) = Xᶜ)
    (Ψ : Cfg V → ℂ) (hΨ : Dummy X Ψ)
    (R : (ι → Label V) → Cfg V → ℂ) (cc : (ι → Label V) → Prop) [DecidablePred cc]
    (hR : ∀ ω ω', (∀ k, k ∉ S → ω k = ω' k) → R ω = R ω')
    (hc : ∀ ω ω', (∀ k, k ∉ S → ω k = ω' k) → (cc ω ↔ cc ω')) :
    lmarginal (fun _ : ι => labelMeasure V) S (fun ω => ENNReal.ofReal
      (if cc ω then ‖∑ σ : Cfg V, conj (R ω σ * ∏ k ∈ S,
        cellVec (cellSites cell X k) (ω k) σ) * Ψ σ‖ ^ 2 else 0)) =
      fun ω => ENNReal.ofReal (if cc ω then partNorm T (R ω) Ψ else 0) := by
  funext ω
  have hup (y : ∀ _ : S, Label V) :
      ∀ k, k ∉ S → Function.updateFinset ω S y k = ω k := fun k hk => by
    simp only [Function.updateFinset, dif_neg hk]
  by_cases hω : cc ω
  · have h := congrFun (lmarginal_cells cell X T S hT (R ω) Ψ) ω
    rw [if_pos hω, ← h]
    unfold lmarginal
    refine lintegral_congr fun y => ?_
    beta_reduce
    rw [if_pos ((hc _ _ (hup y)).mpr hω), hR _ _ (hup y), hcov,
      partNorm_compl_dummy X _ Ψ hΨ]
  · rw [if_neg hω, ENNReal.ofReal_zero]
    unfold lmarginal
    refine Eq.trans (lintegral_congr fun y => ?_) lintegral_zero
    beta_reduce
    rw [if_neg (fun h => hω ((hc _ _ (hup y)).mp h)), ENNReal.ofReal_zero]

private lemma measurable_ampl_ite (cell : V → ι) (X : Finset V) (S : Finset ι)
    (Ψ : Cfg V → ℂ) (R : (ι → Label V) → Cfg V → ℂ) (cc : (ι → Label V) → Prop)
    [DecidablePred cc]
    (hR : ∀ σ, Measurable fun ω => R ω σ) (hc : MeasurableSet {ω | cc ω}) :
    Measurable (fun ω : ι → Label V =>
      if cc ω then ‖∑ σ : Cfg V, conj (R ω σ * ∏ k ∈ S,
        cellVec (cellSites cell X k) (ω k) σ) * Ψ σ‖ ^ 2 else 0) := by
  refine Measurable.ite hc ?_ measurable_const
  refine Measurable.pow_const (Measurable.norm ?_) 2
  refine Finset.measurable_sum _ fun σ _ => ?_
  refine (Complex.continuous_conj.measurable.comp ((hR σ).mul ?_)).mul measurable_const
  exact Finset.measurable_prod _ fun k _ =>
    (measurable_cellVec_entry (cellSites cell X k) σ).comp (measurable_pi_apply k)

private lemma lintegral_split (E S : Finset ι) (hES : E ∪ S = Finset.univ) (hd : Disjoint E S)
    (G : (ι → Label V) → ENNReal) (hG : Measurable G) (ω₀ : ι → Label V) :
    ∫⁻ ω, G ω ∂allMeasure V ι =
      lmarginal (fun _ : ι => labelMeasure V) E
        (lmarginal (fun _ : ι => labelMeasure V) S G) ω₀ := by
  haveI : SigmaFinite (labelMeasure V) := label_sigmaFinite
  unfold allMeasure
  rw [lintegral_eq_lmarginal_univ ω₀, ← hES, lmarginal_union _ _ hG hd]

private lemma integral_one_cell_eq
    (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ) (hΨ : Dummy X Ψ) (i : ι)
    (φ : Label V → Prop) [DecidablePred φ] (hφ : MeasurableSet {p | φ p}) :
    ∫ ω, (if φ (ω i) then ‖ampl cell X ω Ψ‖ ^ 2 else 0) ∂allMeasure V ι =
      ∫ p, (if φ p then partNorm (cellSites cell X i)
        (cellVec (cellSites cell X i) p) Ψ else 0) ∂labelMeasure V := by
  haveI : SigmaFinite (labelMeasure V) := label_sigmaFinite
  have hamp (ω : ι → Label V) : ampl cell X ω Ψ =
      ∑ σ : Cfg V, conj (cellVec (cellSites cell X i) (ω i) σ * ∏ k ∈ Finset.univ.erase i,
        cellVec (cellSites cell X k) (ω k) σ) * Ψ σ := by
    unfold ampl
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_prod_erase Finset.univ
      (fun k => cellVec (cellSites cell X k) (ω k) σ) (Finset.mem_univ i)]
  simp only [hamp]
  have hcov : cellSites cell X i ∪ (Finset.univ.erase i).biUnion (cellSites cell X) = Xᶜ := by
    calc
      cellSites cell X i ∪ (Finset.univ.erase i).biUnion (cellSites cell X) =
          (insert i (Finset.univ.erase i)).biUnion (cellSites cell X) :=
        Finset.biUnion_insert.symm
      _ = Xᶜ := by rw [Finset.insert_erase (Finset.mem_univ i), cellSites_cover]
  have hmeas := measurable_ampl_ite cell X (Finset.univ.erase i) Ψ
    (fun ω => cellVec (cellSites cell X i) (ω i)) (fun ω => φ (ω i))
    (fun σ => (measurable_cellVec_entry (cellSites cell X i) σ).comp (measurable_pi_apply i))
    (hφ.preimage (measurable_pi_apply i))
  have hmeas' : Measurable (fun p : Label V => if φ p then partNorm (cellSites cell X i)
      (cellVec (cellSites cell X i) p) Ψ else 0) :=
    Measurable.ite hφ (measurable_partNorm _ (fun p : Label V => cellVec (cellSites cell X i) p)
      (measurable_cellVec_entry (cellSites cell X i)) Ψ) measurable_const
  have hmarg := lmarginal_ampl cell X (cellSites cell X i) (Finset.univ.erase i)
    (fun k hk => cellSites_disjoint cell X (Finset.ne_of_mem_erase hk)) hcov Ψ hΨ
    (fun ω => cellVec (cellSites cell X i) (ω i)) (fun ω => φ (ω i))
    (fun ω ω' h => by
      have he : ω i = ω' i := h i (Finset.notMem_erase i _)
      simp only [he])
    (fun ω ω' h => by
      have he : ω i = ω' i := h i (Finset.notMem_erase i _)
      simp only [he])
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => by
        dsimp only [Pi.zero_apply]
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl) hmeas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun p => by
        dsimp only [Pi.zero_apply]
        split_ifs
        · exact partNorm_nonneg' _ _ _
        · exact le_rfl) hmeas'.aestronglyMeasurable]
  congr 1
  have hun : {i} ∪ Finset.univ.erase i = (Finset.univ : Finset ι) := by
    rw [← Finset.insert_eq, Finset.insert_erase (Finset.mem_univ i)]
  refine (lintegral_split {i} (Finset.univ.erase i) hun
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i _)) _
    (ENNReal.measurable_ofReal.comp hmeas) (fun _ => ((0 : Dir), (∅ : Finset V)))).trans ?_
  refine (congrFun (congrArg (lmarginal (fun _ : ι => labelMeasure V) {i}) hmarg) _).trans ?_
  rw [lmarginal_singleton]
  refine lintegral_congr fun p => ?_
  simp only [Function.update_self]

private lemma integral_one_cell_aux
    (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ) (hΨ : Dummy X Ψ) (i : ι)
    (φ : Label V → Prop) [DecidablePred φ] (hφ : MeasurableSet {p | φ p}) :
    Integrable (fun ω => if φ (ω i) then ‖ampl cell X ω Ψ‖ ^ 2 else 0) (allMeasure V ι) ∧
    ∫ ω, (if φ (ω i) then ‖ampl cell X ω Ψ‖ ^ 2 else 0) ∂allMeasure V ι =
      ∫ p, (if φ p then partNorm (cellSites cell X i) (cellVec (cellSites cell X i) p) Ψ else 0) ∂labelMeasure V := by
  constructor
  · have hbase := integrable_label_product cell X Finset.univ Ψ
      (fun _ _ => (1 : ℂ)) (fun _ => measurable_const)
      ⟨1, fun _ _ => by simp⟩
    have ha : Integrable (fun ω => ‖ampl cell X ω Ψ‖ ^ 2)
        (allMeasure V ι) := by
      simpa only [one_mul, ampl] using hbase
    have hs : MeasurableSet {ω : ι → Label V | φ (ω i)} :=
      hφ.preimage (measurable_pi_apply i)
    refine (ha.indicator hs).congr ?_
    filter_upwards [] with ω
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
  · exact integral_one_cell_eq cell X Ψ hΨ i φ hφ

/-- Integration over the labels of all cells but one. -/
theorem integral_one_cell (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ) (hΨ : Dummy X Ψ) (i : ι)
    (φ : Label V → Prop) [DecidablePred φ] (hφ : MeasurableSet {p | φ p}) :
    Integrable (fun ω => if φ (ω i) then ‖ampl cell X ω Ψ‖ ^ 2 else 0) (allMeasure V ι) ∧
    ∫ ω, (if φ (ω i) then ‖ampl cell X ω Ψ‖ ^ 2 else 0) ∂allMeasure V ι =
      ∫ p, (if φ p then partNorm (cellSites cell X i) (cellVec (cellSites cell X i) p) Ψ else 0) ∂labelMeasure V := by
  exact integral_one_cell_aux cell X Ψ hΨ i φ hφ

/-- The squares of the amplitudes for all labels add up to the squared norm (equation (4.1)). -/
theorem integral_ampl (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ) (hΨ : Dummy X Ψ) :
    Integrable (fun ω => ‖ampl cell X ω Ψ‖ ^ 2) (allMeasure V ι) ∧
    ∫ ω, ‖ampl cell X ω Ψ‖ ^ 2 ∂allMeasure V ι = sqn Ψ := by
  classical
  by_cases hι : Nonempty ι
  · obtain ⟨i⟩ := hι
    have h := integral_one_cell cell X Ψ hΨ i (fun _ => True) (by simp)
    simpa only [ite_true, lemma_3_1_resolution] using h
  · haveI : IsEmpty ι := ⟨fun i => hι ⟨i⟩⟩
    haveI : IsEmpty V := ⟨fun v => isEmptyElim (cell v)⟩
    haveI : ∀ j : ι, IsProbabilityMeasure (labelMeasure V) :=
      fun j => isEmptyElim j
    haveI : IsProbabilityMeasure (allMeasure V ι) := by
      unfold allMeasure
      infer_instance
    have hamp (ω : ι → Label V) :
        ampl cell X ω Ψ = Ψ (fun _ => 0) := by
      unfold ampl
      have hp (σ : Cfg V) :
          (∏ j : ι, cellVec (cellSites cell X j) (ω j) σ) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        exact isEmptyElim j
      simp only [hp, map_one, one_mul]
      exact sum_cfg_of_isEmpty Ψ
    have hsqn : sqn Ψ = ‖Ψ (fun _ => 0)‖ ^ 2 := by
      exact sum_cfg_of_isEmpty (fun σ => ‖Ψ σ‖ ^ 2)
    constructor
    · simpa only [hamp] using
        (integrable_const (‖Ψ (fun _ => 0)‖ ^ 2) :
          Integrable (fun _ : ι → Label V => ‖Ψ (fun _ => 0)‖ ^ 2)
            (allMeasure V ι))
    · simp [hamp, hsqn]

private lemma integral_two_cells_eq
    (cell : V → ι) (X T : Finset V) (Ψ : Cfg V → ℂ) (hΨ : Dummy X Ψ) (i i' : ι) (hi : i ≠ i')
    (hT : T = cellSites cell X i ∪ cellSites cell X i')
    (ρ : Label V → Label V → Cfg V → ℂ) (hρ : ∀ σ, Measurable fun p : Label V × Label V => ρ p.1 p.2 σ)
    (hρb : ∃ M : ℝ, ∀ p p' σ, ‖ρ p p' σ‖ ≤ M) (hρT : ∀ p p' σ τ, (∀ y ∈ T, σ y = τ y) → ρ p p' σ = ρ p p' τ)
    (φ : Label V → Label V → Prop) (hφ : MeasurableSet {p : Label V × Label V | φ p.1 p.2}) :
    ∫ ω, (if φ (ω i) (ω i') then
      ‖∑ σ : Cfg V, conj (ρ (ω i) (ω i') σ * ∏ k ∈ (Finset.univ.erase i).erase i',
        cellVec (cellSites cell X k) (ω k) σ) * Ψ σ‖ ^ 2 else 0) ∂allMeasure V ι =
      ∫ p : Label V × Label V, (if φ p.1 p.2 then partNorm T (ρ p.1 p.2) Ψ else 0)
        ∂(labelMeasure V).prod (labelMeasure V) := by
  haveI : SigmaFinite (labelMeasure V) := label_sigmaFinite
  let S : Finset ι := (Finset.univ.erase i).erase i'
  have hiS : i ∉ S := fun h => Finset.notMem_erase i _ (Finset.mem_of_mem_erase h)
  have hiS' : i' ∉ S := Finset.notMem_erase i' _
  have hins : insert i (insert i' S) = Finset.univ := by
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ _⟩),
      Finset.insert_erase (Finset.mem_univ i)]
  have hcov : T ∪ S.biUnion (cellSites cell X) = Xᶜ := by
    calc
      T ∪ S.biUnion (cellSites cell X) = (insert i (insert i' S)).biUnion (cellSites cell X) := by
        rw [Finset.biUnion_insert, Finset.biUnion_insert, hT, Finset.union_assoc]
      _ = Xᶜ := by rw [hins, cellSites_cover]
  have hdisj : ∀ k ∈ S, Disjoint (cellSites cell X k) T := by
    intro k hk
    rw [hT, Finset.disjoint_union_right]
    refine ⟨cellSites_disjoint cell X ?_, cellSites_disjoint cell X ?_⟩
    · rintro rfl
      exact hiS hk
    · rintro rfl
      exact hiS' hk
  have hpair : Measurable (fun ω : ι → Label V => (ω i, ω i')) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply i')
  have hmeas := measurable_ampl_ite cell X S Ψ
    (fun ω => ρ (ω i) (ω i')) (fun ω => φ (ω i) (ω i'))
    (fun σ => (hρ σ).comp hpair) (hφ.preimage hpair)
  have hmeas' : Measurable (fun p : Label V × Label V =>
      if φ p.1 p.2 then partNorm T (ρ p.1 p.2) Ψ else 0) :=
    Measurable.ite hφ (measurable_partNorm T (fun p : Label V × Label V => ρ p.1 p.2) hρ Ψ)
      measurable_const
  have hmarg := lmarginal_ampl cell X T S hdisj hcov Ψ hΨ
    (fun ω => ρ (ω i) (ω i')) (fun ω => φ (ω i) (ω i'))
    (fun ω ω' h => by
      have he : ω i = ω' i := h i hiS
      have he' : ω i' = ω' i' := h i' hiS'
      simp only [he, he'])
    (fun ω ω' h => by
      have he : ω i = ω' i := h i hiS
      have he' : ω i' = ω' i' := h i' hiS'
      simp only [he, he'])
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => by
        dsimp only [Pi.zero_apply]
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl) hmeas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun p => by
        dsimp only [Pi.zero_apply]
        split_ifs
        · exact partNorm_nonneg' _ _ _
        · exact le_rfl) hmeas'.aestronglyMeasurable]
  congr 1
  have hun : insert i {i'} ∪ S = (Finset.univ : Finset ι) := by
    rw [← hins, Finset.insert_union, ← Finset.insert_eq]
  have hd : Disjoint (insert i {i'}) S := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨hiS, hiS'⟩
  refine (lintegral_split (insert i {i'}) S hun hd _
    (ENNReal.measurable_ofReal.comp hmeas) (fun _ => ((0 : Dir), (∅ : Finset V)))).trans ?_
  refine (congrFun (congrArg (lmarginal (fun _ : ι => labelMeasure V) (insert i {i'})) hmarg)
    _).trans ?_
  have hH : Measurable (fun ω : ι → Label V => ENNReal.ofReal
      (if φ (ω i) (ω i') then partNorm T (ρ (ω i) (ω i')) Ψ else 0)) :=
    ENNReal.measurable_ofReal.comp (hmeas'.comp hpair)
  rw [lmarginal_insert _ hH (by simpa using hi),
    lintegral_prod (fun p : Label V × Label V => ENNReal.ofReal
      (if φ p.1 p.2 then partNorm T (ρ p.1 p.2) Ψ else 0))
      (ENNReal.measurable_ofReal.comp hmeas').aemeasurable]
  refine lintegral_congr fun p => ?_
  rw [lmarginal_singleton]
  refine lintegral_congr fun p' => ?_
  simp only [Function.update_self, Function.update_of_ne hi]

private lemma integral_two_cells_aux
    (cell : V → ι) (X T : Finset V) (Ψ : Cfg V → ℂ) (hΨ : Dummy X Ψ) (i i' : ι) (hi : i ≠ i')
    (hT : T = cellSites cell X i ∪ cellSites cell X i')
    (ρ : Label V → Label V → Cfg V → ℂ) (hρ : ∀ σ, Measurable fun p : Label V × Label V => ρ p.1 p.2 σ)
    (hρb : ∃ M : ℝ, ∀ p p' σ, ‖ρ p p' σ‖ ≤ M) (hρT : ∀ p p' σ τ, (∀ y ∈ T, σ y = τ y) → ρ p p' σ = ρ p p' τ)
    (φ : Label V → Label V → Prop) (hφ : MeasurableSet {p : Label V × Label V | φ p.1 p.2}) :
    Integrable (fun ω => if φ (ω i) (ω i') then
      ‖∑ σ : Cfg V, conj (ρ (ω i) (ω i') σ * ∏ k ∈ (Finset.univ.erase i).erase i',
        cellVec (cellSites cell X k) (ω k) σ) * Ψ σ‖ ^ 2 else 0) (allMeasure V ι) ∧
    ∫ ω, (if φ (ω i) (ω i') then
      ‖∑ σ : Cfg V, conj (ρ (ω i) (ω i') σ * ∏ k ∈ (Finset.univ.erase i).erase i',
        cellVec (cellSites cell X k) (ω k) σ) * Ψ σ‖ ^ 2 else 0) ∂allMeasure V ι =
      ∫ p : Label V × Label V, (if φ p.1 p.2 then partNorm T (ρ p.1 p.2) Ψ else 0)
        ∂(labelMeasure V).prod (labelMeasure V) := by
  constructor
  · have hp : Measurable (fun ω : ι → Label V => (ω i, ω i')) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply i')
    have hr (σ : Cfg V) :
        Measurable (fun ω : ι → Label V => ρ (ω i) (ω i') σ) :=
      (hρ σ).comp hp
    have hb : ∃ M : ℝ, ∀ (ω : ι → Label V) σ,
        ‖ρ (ω i) (ω i') σ‖ ≤ M := by
      obtain ⟨M, hM⟩ := hρb
      exact ⟨M, fun ω σ => hM (ω i) (ω i') σ⟩
    have hbase := integrable_label_product cell X
      ((Finset.univ.erase i).erase i') Ψ
      (fun ω σ => ρ (ω i) (ω i') σ) hr hb
    have hs : MeasurableSet {ω : ι → Label V | φ (ω i) (ω i')} :=
      hφ.preimage hp
    refine (hbase.indicator hs).congr ?_
    filter_upwards [] with ω
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
  · exact integral_two_cells_eq cell X T Ψ hΨ i i' hi hT ρ hρ hρb hρT φ hφ

/-- Integration over the labels of all cells but two, for a vector `ρ` on the sites `T` of the two cells `i ≠ i'` that
depends on their labels. -/
theorem integral_two_cells (cell : V → ι) (X T : Finset V) (Ψ : Cfg V → ℂ) (hΨ : Dummy X Ψ) (i i' : ι) (hi : i ≠ i')
    (hT : T = cellSites cell X i ∪ cellSites cell X i')
    (ρ : Label V → Label V → Cfg V → ℂ) (hρ : ∀ σ, Measurable fun p : Label V × Label V => ρ p.1 p.2 σ)
    (hρb : ∃ M : ℝ, ∀ p p' σ, ‖ρ p p' σ‖ ≤ M) (hρT : ∀ p p' σ τ, (∀ y ∈ T, σ y = τ y) → ρ p p' σ = ρ p p' τ)
    (φ : Label V → Label V → Prop) (hφ : MeasurableSet {p : Label V × Label V | φ p.1 p.2}) :
    Integrable (fun ω => if φ (ω i) (ω i') then
      ‖∑ σ : Cfg V, conj (ρ (ω i) (ω i') σ * ∏ k ∈ (Finset.univ.erase i).erase i',
        cellVec (cellSites cell X k) (ω k) σ) * Ψ σ‖ ^ 2 else 0) (allMeasure V ι) ∧
    ∫ ω, (if φ (ω i) (ω i') then
      ‖∑ σ : Cfg V, conj (ρ (ω i) (ω i') σ * ∏ k ∈ (Finset.univ.erase i).erase i',
        cellVec (cellSites cell X k) (ω k) σ) * Ψ σ‖ ^ 2 else 0) ∂allMeasure V ι =
      ∫ p : Label V × Label V, (if φ p.1 p.2 then partNorm T (ρ p.1 p.2) Ψ else 0)
        ∂(labelMeasure V).prod (labelMeasure V) := by
  exact integral_two_cells_aux cell X T Ψ hΨ i i' hi hT ρ hρ hρb hρT φ hφ

end HubbardDoping.Body
