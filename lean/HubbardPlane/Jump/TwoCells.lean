-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Noise.Cells
public import HubbardPlane.Jump.Defs

/-! # The singlet of two spins in neighbouring cells (Lemma D.2): the two cells

The identity (D.4) with the uncertainties `N_D`, `N_{D'}` of the directions on the side of the flipped amplitudes. Then all errors are of
the size `l⁻⁴`, apart from singlets. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory

theorem det2_norm (z z' : Dir) : ‖det2 (dirVec z) (dirVec z')‖ ^ 2 = angle (dirVec z) (dirVec z') ∧
    ‖det2 (perp (dirVec z)) (dirVec z')‖ ≤ 1 ∧ ‖det2 (dirVec z) (perp (dirVec z'))‖ ≤ 1 :=
  HubbardTexture.det2_norm z z'

section TwoCells

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### The vectors -/

/-- The vector of the cell with the additional flipped site `s`, plus the lowered vector: the first two terms of (D.8). -/
def flipLow (A : Finset V) (s : V) (p : Label V) (σ : Cfg V) : ℂ :=
  cellVec (insert s A) (p.1, insert s p.2) σ + lowVec (insert s A) p σ

/-- The vector in the rest `r` of Lemma D.2. `A` and `A'` are the spins of the two cells, without the spins at `s` and `s'`. -/
def singVec (A A' : Finset V) (s s' : V) (p p' : Label V) (σ : Cfg V) : ℂ :=
  star (det2 (dirVec p.1) (dirVec p'.1)) * (cellVec (insert s A) p σ * cellVec (insert s' A') p' σ) +
  star (det2 (perp (dirVec p.1)) (dirVec p'.1)) * (flipLow A s p σ * cellVec (insert s' A') p' σ) +
  star (det2 (dirVec p.1) (perp (dirVec p'.1))) * (cellVec (insert s A) p σ * flipLow A' s' p' σ)

/-- The error of (D.8). -/
def errG (A : Finset V) (s : V) (p : Label V) (σ : Cfg V) : ℂ := flipLow A s p σ - flippedVec A s p σ

/-- The vector of the cell with the additional flipped site `s`. -/
def cellFl (A : Finset V) (s : V) (p : Label V) (σ : Cfg V) : ℂ := cellVec (insert s A) (p.1, insert s p.2) σ

/-! ### Bounds for one cell -/

private lemma few_transfer (A S : Finset V) (R : Label V → Cfg V → ℂ) (Ψ : Cfg V → ℂ) (B : ℝ)
    (h1 : Integrable (fun p : Label V => if p.2 ⊆ A ∧ 4 * p.2.card ≤ A.card then partNorm S (R p) Ψ else 0) (labelMeasure V))
    (h2 : ∫ p : Label V, (if p.2 ⊆ A ∧ 4 * p.2.card ≤ A.card then partNorm S (R p) Ψ else 0) ∂labelMeasure V ≤ B) :
    ∫⁻ p, ENNReal.ofReal (if FewIn A p then partNorm S (R p) Ψ else 0) ∂labelMeasure V ≤ ENNReal.ofReal B := by
  refine lintegral_of_integral _ _ _ h1 (fun p => ?_) (fun p => ?_) _ h2
  · split_ifs
    · exact partNorm_nn _ _ _
    · exact le_rfl
  · by_cases hp : FewIn A p
    · rw [ite_eq_left hp, ite_eq_left ⟨hp.1, by have := hp.2; omega⟩]
    · rw [ite_eq_right hp]
      split_ifs
      · exact partNorm_nn _ _ _
      · exact le_rfl

theorem bound_errG (A : Finset V) (s : V) (hs : s ∉ A) (hA : 16 ≤ A.card) (Ψ : Cfg V → ℂ) :
    ∫⁻ p, ENNReal.ofReal (if FewIn A p then partNorm (insert s A) (errG A s p) Ψ else 0) ∂labelMeasure V ≤
      ENNReal.ofReal (400 / (A.card : ℝ) ^ 2 * sqn Ψ) := by
  obtain ⟨h1, h2⟩ := low_flipped_error A s hs (by omega) Ψ
  exact few_transfer A _ _ Ψ _ h1 h2

/-- A flipped spin at `s` that belongs to the cell costs singlets. -/
theorem bound_cellFl (A : Finset V) (s : V) (hs : s ∉ A) (hA : 16 ≤ A.card) (Ψ : Cfg V → ℂ) :
    ∫⁻ p, ENNReal.ofReal (if FewIn A p then partNorm (insert s A) (cellFl A s p) Ψ else 0) ∂labelMeasure V ≤
      ENNReal.ofReal (4 / (A.card : ℝ) * ∑ q ∈ A, HubbardDoping.Spin.pairE s q Ψ) := by
  classical
  have hcard : (insert s A).card = A.card + 1 := Finset.card_insert_of_notMem hs
  have hn0 : (0 : ℝ) < A.card := by exact_mod_cast (by omega : 0 < A.card)
  have l1 : 0 ≤ ∑ q ∈ A, HubbardDoping.Spin.pairE s q Ψ := Finset.sum_nonneg fun q _ => spinPairE_nn s q Ψ
  let F : Label V → ℝ := fun p => if s ∈ p.2 ∧ 4 * p.2.card ≤ (insert s A).card then
    partNorm (insert s A) (cellVec (insert s A) p) Ψ else 0
  have F0 : ∀ p, 0 ≤ F p := fun p => by
    simp only [F]
    split_ifs
    · exact partNorm_nn _ _ _
    · exact le_rfl
  have hFm : Measurable F := Measurable.ite
    (measurable_flips_label fun B => s ∈ B ∧ 4 * B.card ≤ (insert s A).card)
    (integrable_partNorm_cellVec (insert s A) Ψ).1 measurable_const
  have hFi : Integrable F (labelMeasure V) := by
    refine (integrable_partNorm_cellVec (insert s A) Ψ).2.mono' hFm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (F0 p)]
    simp only [F]
    split_ifs
    · exact le_rfl
    · exact partNorm_nn _ _ _
  have hFb : ∫ p, F p ∂labelMeasure V ≤ 4 / (A.card : ℝ) * ∑ q ∈ A, HubbardDoping.Spin.pairE s q Ψ := by
    refine (lemma_3_2_flip (insert s A) s (Finset.mem_insert_self s A) Ψ).trans ?_
    rw [Finset.erase_insert hs]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hn0 ?_) l1
    rw [hcard]
    push_cast
    linarith
  have h := lintegral_insert_label s (fun B : Finset V => B ⊆ A) (fun B hB h => hs (hB h)) (fun p => ENNReal.ofReal (F p))
    (ENNReal.measurable_ofReal.comp hFm)
  refine le_trans (lintegral_mono fun p => ?_) (h.trans (lintegral_of_integral (labelMeasure V) F F hFi F0 (fun _ => le_rfl) _ hFb))
  dsimp only
  by_cases hp : FewIn A p
  · have hsB : s ∉ p.2 := fun h => hs (hp.1 h)
    have h5 : s ∈ insert s p.2 ∧ 4 * (insert s p.2).card ≤ (insert s A).card := by
      refine ⟨Finset.mem_insert_self _ _, ?_⟩
      rw [hcard, Finset.card_insert_of_notMem hsB]
      have := hp.2
      omega
    rw [ite_eq_left hp, ite_eq_left hp.1]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    exact (ite_eq_left h5).symm
  · rw [ite_eq_right hp, ENNReal.ofReal_zero]
    exact zero_le

theorem measurable_flipLow (A : Finset V) (s : V) (σ : Cfg V) : Measurable fun p : Label V => flipLow A s p σ :=
  (measurable_cellFlip _ s σ).add (measurable_lowVec _ σ)

theorem measurable_errG (A : Finset V) (s : V) (σ : Cfg V) : Measurable fun p : Label V => errG A s p σ :=
  (measurable_flipLow A s σ).sub (measurable_flippedVec A s σ)

theorem flipLow_congr (A : Finset V) (s : V) (p : Label V) (σ τ : Cfg V) (h : ∀ y ∈ insert s A, σ y = τ y) :
    flipLow A s p σ = flipLow A s p τ := by
  unfold flipLow
  rw [cellVec_congr _ _ σ τ h, lowVec_congr _ _ σ τ h]

theorem res_flipLow (A : Finset V) (s : V) (hs : s ∉ A) (hA : 16 ≤ A.card) (Φ : Cfg V → ℂ) :
    ∫⁻ p, ENNReal.ofReal (if FewIn A p then partNorm (insert s A) (flipLow A s p) Φ else 0) ∂labelMeasure V ≤
      ENNReal.ofReal (6 * sqn Φ) := by
  have hN := sqn_nn Φ
  have hm : ∀ (R : Label V → Cfg V → ℂ), (∀ σ, Measurable fun p => R p σ) → Measurable fun p : Label V =>
      if FewIn A p then partNorm (insert s A) (R p) Φ else 0 := fun R hR =>
    Measurable.ite (measurable_fewIn A) (measurable_partNorm_fun _ R hR Φ) measurable_const
  have h0 : ∀ (R : Label V → Cfg V → ℂ) p, 0 ≤ if FewIn A p then partNorm (insert s A) (R p) Φ else 0 := fun R p => by
    split_ifs
    · exact partNorm_nn _ _ _
    · exact le_rfl
  refine (lintegral_combine (labelMeasure V) _ ![fun p => if FewIn A p then partNorm (insert s A) (errG A s p) Φ else 0,
    fun p => if FewIn A p then partNorm (insert s A) (flippedVec A s p) Φ else 0] ![2, 2]
    ![400 / (A.card : ℝ) ^ 2 * sqn Φ, sqn Φ] ?_ ?_ ?_ ?_ ?_ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro i
    fin_cases i
    · exact hm _ (measurable_errG A s)
    · exact hm _ (measurable_flippedVec A s)
  · intro i p
    fin_cases i
    · exact h0 _ p
    · exact h0 _ p
  · intro i
    fin_cases i <;> exact (by norm_num : (0 : ℝ) ≤ 2)
  · intro i
    fin_cases i
    · exact mul_nonneg (by positivity) hN
    · exact hN
  · intro p
    rw [Fin.sum_univ_two]
    change _ ≤ 2 * (if FewIn A p then partNorm (insert s A) (errG A s p) Φ else 0) +
      2 * (if FewIn A p then partNorm (insert s A) (flippedVec A s p) Φ else 0)
    by_cases hp : FewIn A p
    · rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hp, ← mul_add]
      have e : flipLow A s p = fun σ => errG A s p σ + flippedVec A s p σ := by
        funext σ
        unfold errG
        ring
      rw [e]
      exact partNorm_add_fun _ _ _ Φ
    · rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right hp]
      norm_num
  · intro i
    fin_cases i
    · exact bound_errG A s hs hA Φ
    · exact res_flipped A s hs Φ
  · rw [Fin.sum_univ_two]
    change 2 * (400 / (A.card : ℝ) ^ 2 * sqn Φ) + 2 * sqn Φ ≤ 6 * sqn Φ
    have hn : (16 : ℝ) ≤ A.card := by exact_mod_cast hA
    have h1 : 400 / (A.card : ℝ) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith

/-! ### The expansion -/

/-- `singVec` is the singlet part up to nine errors. The product of two flipped spins is split once more. -/
theorem singVec_expand (A A' : Finset V) (s s' : V) (p p' : Label V) :
    singVec A A' s s' p p' = fun σ => ∑ i : Fin 10, ((![1, -star (det2 (perp (dirVec p.1)) (perp (dirVec p'.1))),
        star (det2 (perp (dirVec p.1)) (perp (dirVec p'.1))), -star (det2 (perp (dirVec p.1)) (perp (dirVec p'.1))),
        star (det2 (dirVec p.1) (dirVec p'.1)), star (det2 (dirVec p.1) (dirVec p'.1)),
        star (det2 (perp (dirVec p.1)) (dirVec p'.1)), star (det2 (perp (dirVec p.1)) (dirVec p'.1)),
        star (det2 (dirVec p.1) (perp (dirVec p'.1))), star (det2 (dirVec p.1) (perp (dirVec p'.1)))] : Fin 10 → ℂ) i *
      (![singPart A A' s s' p p', fun σ => cellFl A s p σ * flippedVec A' s' p' σ, fun σ => errF A s p σ * cellFl A' s' p' σ,
        fun σ => errF A s p σ * errF A' s' p' σ, fun σ => errA A s p σ * cellVec (insert s' A') p' σ,
        fun σ => alignVec A s p σ * errA A' s' p' σ, fun σ => errG A s p σ * cellVec (insert s' A') p' σ,
        fun σ => flippedVec A s p σ * errA A' s' p' σ, fun σ => errA A s p σ * flipLow A' s' p' σ,
        fun σ => alignVec A s p σ * errG A' s' p' σ] : Fin 10 → Cfg V → ℂ) i σ) := by
  funext σ
  have h := singEps_expand p.1 p'.1 (σ s) (σ s')
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  change star (HubbardTexture.det2 _ _) * _ + star (HubbardTexture.det2 _ _) * _ + star (HubbardTexture.det2 _ _) * _ =
    1 * _ + (-star (HubbardTexture.det2 _ _) * _ + (star (HubbardTexture.det2 _ _) * _ + (-star (HubbardTexture.det2 _ _) * _ +
      (star (HubbardTexture.det2 _ _) * _ + (star (HubbardTexture.det2 _ _) * _ + (star (HubbardTexture.det2 _ _) * _ +
        (star (HubbardTexture.det2 _ _) * _ + (star (HubbardTexture.det2 _ _) * _ + (star (HubbardTexture.det2 _ _) * _ + 0)))))))))
  unfold singPart errG errF errA alignVec flippedVec cellFl
  linear_combination (cellVec A p σ * cellVec A' p' σ) * h

/-- The weight of a sum of several vectors. -/
theorem partNorm_sum_le {n : ℕ} (T : Finset V) (c : Fin n → ℂ) (X : Fin n → Cfg V → ℂ) (Ψ : Cfg V → ℂ) :
    partNorm T (fun σ => ∑ i, c i * X i σ) Ψ ≤ n * ∑ i, ‖c i‖ ^ 2 * partNorm T (X i) Ψ := by
  simp only [← partNorm_smul_fun]
  unfold partNorm
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  by_cases h : ∀ y ∈ T, τ y = 0
  · simp only [ite_eq_left h]
    have e : (∑ σ : Cfg V, if ∀ y, y ∉ T → σ y = τ y then (starRingEnd ℂ) (∑ i, c i * X i σ) * Ψ σ else 0) =
        ∑ i, ∑ σ : Cfg V, if ∀ y, y ∉ T → σ y = τ y then (starRingEnd ℂ) (c i * X i σ) * Ψ σ else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs
      · rw [map_sum, Finset.sum_mul]
      · simp
    rw [e]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => ‖∑ σ : Cfg V, if ∀ y, y ∉ T → σ y = τ y then (starRingEnd ℂ) (c i * X i σ) * Ψ σ else 0‖)
    simpa using h2
  · simp only [ite_eq_right h, Finset.sum_const_zero, mul_zero, le_refl]

/-- The label of the second cell is integrated out, with a constant. -/
theorem lintegral_two_const' (A₁ A₂ : Finset V) (hd : Disjoint A₁ A₂) (F G : Label V → Cfg V → ℂ)
    (φ ψ : Label V → Prop) [DecidablePred φ] [DecidablePred ψ]
    (hF : ∀ σ, Measurable fun p => F p σ) (hG : ∀ σ, Measurable fun p => G p σ)
    (hφ : MeasurableSet {p | φ p}) (hψ : MeasurableSet {p | ψ p})
    (dG : ∀ p σ τ, (∀ y ∈ A₂, σ y = τ y) → G p σ = G p τ) (c E : ℝ) (hc : 0 < c)
    (hres : ∀ Φ : Cfg V → ℂ, ∫⁻ p, ENNReal.ofReal (if ψ p then partNorm A₂ (G p) Φ else 0) ∂labelMeasure V ≤
      ENNReal.ofReal (c * sqn Φ)) (Ψ : Cfg V → ℂ)
    (hE : ∫⁻ p, ENNReal.ofReal (if φ p then partNorm A₁ (F p) Ψ else 0) ∂labelMeasure V ≤ ENNReal.ofReal E) :
    ∫⁻ q : Label V × Label V, ENNReal.ofReal (if φ q.1 ∧ ψ q.2 then
        partNorm (A₁ ∪ A₂) (fun σ => F q.1 σ * G q.2 σ) Ψ else 0) ∂(labelMeasure V).prod (labelMeasure V) ≤
      ENNReal.ofReal (c * E) := by
  have : IsFiniteMeasure (labelMeasure V) := labelMeasure_finite
  refine le_trans (le_of_eq ?_) (lintegral_two_const A₂ A₁ hd.symm G F ψ φ hG hF hψ hφ dG c E hc hres Ψ hE)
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

theorem measurable_singVec (A A' : Finset V) (s s' : V) (σ : Cfg V) :
    Measurable fun q : Label V × Label V => singVec A A' s s' q.1 q.2 σ := by
  have hd1 (j : Fin 2) : Measurable fun q : Label V × Label V => dirVec q.1.1 j :=
    (measurable_dirVec_label j).comp measurable_fst
  have hd2 (j : Fin 2) : Measurable fun q : Label V × Label V => dirVec q.2.1 j :=
    (measurable_dirVec_label j).comp measurable_snd
  have hp1 (j : Fin 2) : Measurable fun q : Label V × Label V => perp (dirVec q.1.1) j :=
    (measurable_perp_label j).comp measurable_fst
  have hp2 (j : Fin 2) : Measurable fun q : Label V × Label V => perp (dirVec q.2.1) j :=
    (measurable_perp_label j).comp measurable_snd
  have hst {g : Label V × Label V → ℂ} (hg : Measurable g) : Measurable fun q => star (g q) :=
    Complex.continuous_conj.measurable.comp hg
  have c1 (S : Finset V) : Measurable fun q : Label V × Label V => cellVec S q.1 σ :=
    (measurable_cellVec_label S σ).comp measurable_fst
  have c2 (S : Finset V) : Measurable fun q : Label V × Label V => cellVec S q.2 σ :=
    (measurable_cellVec_label S σ).comp measurable_snd
  have f1 : Measurable fun q : Label V × Label V => flipLow A s q.1 σ := (measurable_flipLow A s σ).comp measurable_fst
  have f2 : Measurable fun q : Label V × Label V => flipLow A' s' q.2 σ := (measurable_flipLow A' s' σ).comp measurable_snd
  unfold singVec det2
  refine Measurable.add (Measurable.add ?_ ?_) ?_
  · exact (hst (((hd1 0).mul (hd2 1)).sub ((hd1 1).mul (hd2 0)))).mul ((c1 _).mul (c2 _))
  · exact (hst (((hp1 0).mul (hd2 1)).sub ((hp1 1).mul (hd2 0)))).mul (f1.mul (c2 _))
  · exact (hst (((hd1 0).mul (hp2 1)).sub ((hd1 1).mul (hp2 0)))).mul ((c1 _).mul f2)

private lemma det2_le_one (z z' : Dir) : ‖det2 (dirVec z) (dirVec z')‖ ≤ 1 := by
  have h := HubbardTexture.lagrange_dir z z'
  have h' : ‖det2 (dirVec z) (dirVec z')‖ ^ 2 + ‖ip (dirVec z) (dirVec z')‖ ^ 2 = 1 := h
  nlinarith [norm_nonneg (det2 (dirVec z) (dirVec z')), sq_nonneg ‖ip (dirVec z) (dirVec z')‖]

theorem singVec_bounded (A A' : Finset V) (s s' : V) :
    ∃ M : ℝ, ∀ (p p' : Label V) (σ : Cfg V), ‖singVec A A' s s' p p' σ‖ ≤ M := by
  obtain ⟨M1, h1, hM1⟩ := cellVec_bounded (insert s A)
  obtain ⟨M2, h2, hM2⟩ := cellVec_bounded (insert s' A')
  obtain ⟨N1, k1, hN1⟩ := lowVec_bounded (insert s A)
  obtain ⟨N2, k2, hN2⟩ := lowVec_bounded (insert s' A')
  have f1 : ∀ p σ, ‖flipLow A s p σ‖ ≤ M1 + N1 := fun p σ => (norm_add_le _ _).trans (add_le_add (hM1 _ σ) (hN1 _ σ))
  have f2 : ∀ p σ, ‖flipLow A' s' p σ‖ ≤ M2 + N2 := fun p σ => (norm_add_le _ _).trans (add_le_add (hM2 _ σ) (hN2 _ σ))
  refine ⟨1 * (M1 * M2) + 1 * ((M1 + N1) * M2) + 1 * (M1 * (M2 + N2)), fun p p' σ => ?_⟩
  obtain ⟨-, d2, d3⟩ := det2_norm p.1 p'.1
  have hb (c x y : ℂ) (X Y : ℝ) (hc : ‖c‖ ≤ 1) (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y) (hX : 0 ≤ X) : ‖star c * (x * y)‖ ≤ 1 * (X * Y) := by
    rw [norm_mul, norm_mul, norm_star]
    exact mul_le_mul hc (mul_le_mul hx hy (norm_nonneg _) hX) (by positivity) zero_le_one
  unfold singVec
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    (hb _ _ _ _ _ (det2_le_one _ _) (hM1 p σ) (hM2 p' σ) h1) (hb _ _ _ _ _ d2 (f1 p σ) (hM2 p' σ) (by positivity))))
    (hb _ _ _ _ _ d3 (hM1 p σ) (f2 p' σ) h1))

theorem singVec_congr (A A' : Finset V) (s s' : V) (p p' : Label V) (σ τ : Cfg V)
    (h : ∀ y ∈ insert s A ∪ insert s' A', σ y = τ y) : singVec A A' s s' p p' σ = singVec A A' s s' p p' τ := by
  have h1 : ∀ y ∈ insert s A, σ y = τ y := fun y hy => h y (Finset.mem_union_left _ hy)
  have h2 : ∀ y ∈ insert s' A', σ y = τ y := fun y hy => h y (Finset.mem_union_right _ hy)
  unfold singVec
  rw [cellVec_congr _ p σ τ h1, cellVec_congr _ p' σ τ h2, flipLow_congr A s p σ τ h1, flipLow_congr A' s' p' σ τ h2]

/-- The ten bounds together. -/
private lemma singlet_arith (pE P P' N u a a' k : ℝ) (hP : 0 ≤ P) (hP' : 0 ≤ P') (hN : 0 ≤ N) (hpE : 0 ≤ pE)
    (ha0 : 0 ≤ a) (ha0' : 0 ≤ a') (ha : a ≤ u) (ha' : a' ≤ u) (hk : 0 ≤ k) :
    10 * (4 * pE + k * (4 * a * P) + 100 * a * (4 * a' * P') + 100 * a * (100 * a' * N) + 100 * a ^ 2 * (P + N) +
      100 * a' ^ 2 * (P' + N) + 400 * a ^ 2 * N + 100 * a' ^ 2 * (P' + N) + 6 * (100 * a ^ 2 * (P + N)) + 400 * a' ^ 2 * N) ≤
      200000 * (pE + (k + u) * ((P + P') * u) + N * u ^ 2) := by
  have hu : 0 ≤ u := ha0.trans ha
  have h1 : a ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have h1' : a' ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ ha0' ha' 2
  have h2 : a * a' ≤ u ^ 2 := by rw [pow_two]; exact mul_le_mul ha ha' ha0' hu
  have e1 : k * (a * P) ≤ k * (u * P) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha hP) hk
  have e2 : a * a' * P' ≤ u ^ 2 * P' := mul_le_mul_of_nonneg_right h2 hP'
  have e3 : a * a' * N ≤ u ^ 2 * N := mul_le_mul_of_nonneg_right h2 hN
  have e4 : a ^ 2 * P ≤ u ^ 2 * P := mul_le_mul_of_nonneg_right h1 hP
  have e5 : a ^ 2 * N ≤ u ^ 2 * N := mul_le_mul_of_nonneg_right h1 hN
  have e6 : a' ^ 2 * P' ≤ u ^ 2 * P' := mul_le_mul_of_nonneg_right h1' hP'
  have e7 : a' ^ 2 * N ≤ u ^ 2 * N := mul_le_mul_of_nonneg_right h1' hN
  have n1 : 0 ≤ k * (u * P) := by positivity
  have n2 : 0 ≤ k * (u * P') := by positivity
  have n3 : 0 ≤ u ^ 2 * P := by positivity
  have n4 : 0 ≤ u ^ 2 * P' := by positivity
  have n5 : 0 ≤ u ^ 2 * N := by positivity
  have e : 200000 * (pE + (k + u) * ((P + P') * u) + N * u ^ 2) = 200000 * pE + 200000 * (k * (u * P)) + 200000 * (k * (u * P')) +
      200000 * (u ^ 2 * P) + 200000 * (u ^ 2 * P') + 200000 * (u ^ 2 * N) := by ring
  have e' : 10 * (4 * pE + k * (4 * a * P) + 100 * a * (4 * a' * P') + 100 * a * (100 * a' * N) + 100 * a ^ 2 * (P + N) +
      100 * a' ^ 2 * (P' + N) + 400 * a ^ 2 * N + 100 * a' ^ 2 * (P' + N) + 6 * (100 * a ^ 2 * (P + N)) + 400 * a' ^ 2 * N) =
      40 * pE + 40 * (k * (a * P)) + 4000 * (a * a' * P') + 100000 * (a * a' * N) + 7000 * (a ^ 2 * P) + 11000 * (a ^ 2 * N) +
        2000 * (a' ^ 2 * P') + 6000 * (a' ^ 2 * N) := by ring
  rw [e, e']
  linarith

open Classical in
/-- The estimate (D.5) for two cells. -/
theorem singlet_two_cells : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (A A' : Finset V) (s s' : V) (m : ℕ)
    (κ : ℝ) (Ψ : Cfg V → ℂ), Disjoint (insert s A) (insert s' A') → s ∉ A → s' ∉ A' → 16 ≤ m → m ≤ A.card → m ≤ A'.card →
    0 < κ → κ ≤ 1 →
    Integrable (fun p : Label V × Label V => if p.1.2 ⊆ A ∧ p.2.2 ⊆ A' ∧ 8 * p.1.2.card ≤ A.card ∧ 8 * p.2.2.card ≤ A'.card ∧
        angle (dirVec p.1.1) (dirVec p.2.1) ≤ κ ^ 2 then
      partNorm (insert s A ∪ insert s' A') (singVec A A' s s' p.1 p.2) Ψ else 0) ((labelMeasure V).prod (labelMeasure V)) ∧
    ∫ p : Label V × Label V, (if p.1.2 ⊆ A ∧ p.2.2 ⊆ A' ∧ 8 * p.1.2.card ≤ A.card ∧ 8 * p.2.2.card ≤ A'.card ∧
        angle (dirVec p.1.1) (dirVec p.2.1) ≤ κ ^ 2 then
      partNorm (insert s A ∪ insert s' A') (singVec A A' s s' p.1 p.2) Ψ else 0) ∂(labelMeasure V).prod (labelMeasure V) ≤
      C * (HubbardDoping.Spin.pairE s s' Ψ + (κ ^ 2 + 1 / m) * ((∑ q ∈ A, HubbardDoping.Spin.pairE s q Ψ + ∑ q ∈ A', HubbardDoping.Spin.pairE s' q Ψ) / m) + sqn Ψ / (m : ℝ) ^ 2) := by
  classical
  refine ⟨200000, by norm_num, ?_⟩
  intro V _ _ A A' s s' m κ Ψ hd hs hs' hm hmA hmA' hκ hκ1
  have hA : 16 ≤ A.card := hm.trans hmA
  have hA' : 16 ≤ A'.card := hm.trans hmA'
  have hκ2 : κ ^ 2 ≤ 1 := pow_le_one₀ hκ.le hκ1
  let T : Finset V := insert s A ∪ insert s' A'
  let P : ℝ := ∑ q ∈ A, HubbardDoping.Spin.pairE s q Ψ
  let P' : ℝ := ∑ q ∈ A', HubbardDoping.Spin.pairE s' q Ψ
  have hP : 0 ≤ P := Finset.sum_nonneg fun q _ => spinPairE_nn _ _ _
  have hP' : 0 ≤ P' := Finset.sum_nonneg fun q _ => spinPairE_nn _ _ _
  have hN : 0 ≤ sqn Ψ := sqn_nn Ψ
  have hpE : 0 ≤ HubbardDoping.Spin.pairE s s' Ψ := spinPairE_nn _ _ _
  have ca : (0 : ℝ) < A.card := by exact_mod_cast (by omega : 0 < A.card)
  have ca' : (0 : ℝ) < A'.card := by exact_mod_cast (by omega : 0 < A'.card)
  -- the ten parts
  let X : Fin 10 → Label V × Label V → Cfg V → ℂ := ![fun q => singPart A A' s s' q.1 q.2,
    fun q σ => cellFl A s q.1 σ * flippedVec A' s' q.2 σ,
    fun q σ => errF A s q.1 σ * cellFl A' s' q.2 σ,
    fun q σ => errF A s q.1 σ * errF A' s' q.2 σ,
    fun q σ => errA A s q.1 σ * cellVec (insert s' A') q.2 σ,
    fun q σ => alignVec A s q.1 σ * errA A' s' q.2 σ,
    fun q σ => errG A s q.1 σ * cellVec (insert s' A') q.2 σ,
    fun q σ => flippedVec A s q.1 σ * errA A' s' q.2 σ,
    fun q σ => errA A s q.1 σ * flipLow A' s' q.2 σ,
    fun q σ => alignVec A s q.1 σ * errG A' s' q.2 σ]
  let cc : Fin 10 → ℝ := ![10, 10 * κ ^ 2, 10, 10, 10, 10, 10, 10, 10, 10]
  let E : Fin 10 → ℝ := ![4 * HubbardDoping.Spin.pairE s s' Ψ, 1 * (4 / (A.card : ℝ) * P),
    100 / (A.card : ℝ) * (4 / (A'.card : ℝ) * P'), 100 / (A.card : ℝ) * (100 / (A'.card : ℝ) * sqn Ψ),
    100 / (A.card : ℝ) ^ 2 * (P + sqn Ψ), 100 / (A'.card : ℝ) ^ 2 * (P' + sqn Ψ), 400 / (A.card : ℝ) ^ 2 * sqn Ψ,
    100 / (A'.card : ℝ) ^ 2 * (P' + sqn Ψ), 6 * (100 / (A.card : ℝ) ^ 2 * (P + sqn Ψ)), 400 / (A'.card : ℝ) ^ 2 * sqn Ψ]
  have m1 {F : Label V → Cfg V → ℂ} (hF : ∀ σ, Measurable fun p => F p σ) (σ : Cfg V) :
      Measurable fun q : Label V × Label V => F q.1 σ := (hF σ).comp measurable_fst
  have m2 {F : Label V → Cfg V → ℂ} (hF : ∀ σ, Measurable fun p => F p σ) (σ : Cfg V) :
      Measurable fun q : Label V × Label V => F q.2 σ := (hF σ).comp measurable_snd
  have hXm : ∀ i σ, Measurable fun q => X i q σ := by
    intro i σ
    fin_cases i
    · exact ((m1 (measurable_cellVec_label A) σ).const_mul _).mul (m2 (measurable_cellVec_label A') σ)
    · exact (m1 (F := cellFl A s) (measurable_cellFlip _ s) σ).mul (m2 (measurable_flippedVec A' s') σ)
    · exact (m1 (measurable_errF A s) σ).mul (m2 (F := cellFl A' s') (measurable_cellFlip _ s') σ)
    · exact (m1 (measurable_errF A s) σ).mul (m2 (measurable_errF A' s') σ)
    · exact (m1 (measurable_errA A s) σ).mul (m2 (measurable_cellVec_label _) σ)
    · exact (m1 (measurable_alignVec A s) σ).mul (m2 (measurable_errA A' s') σ)
    · exact (m1 (measurable_errG A s) σ).mul (m2 (measurable_cellVec_label _) σ)
    · exact (m1 (measurable_flippedVec A s) σ).mul (m2 (measurable_errA A' s') σ)
    · exact (m1 (measurable_errA A s) σ).mul (m2 (measurable_flipLow A' s') σ)
    · exact (m1 (measurable_alignVec A s) σ).mul (m2 (measurable_errG A' s') σ)
  have hφ : MeasurableSet {q : Label V × Label V | FewIn A q.1 ∧ FewIn A' q.2} :=
    ((measurable_fewIn A).preimage measurable_fst).inter ((measurable_fewIn A').preimage measurable_snd)
  let Y : Fin 10 → Label V × Label V → ℝ := fun i q => if FewIn A q.1 ∧ FewIn A' q.2 then partNorm T (X i q) Ψ else 0
  have hYm : ∀ i, Measurable (Y i) := fun i =>
    Measurable.ite hφ (measurable_partNorm_fun T (X i) (hXm i) Ψ) measurable_const
  have hY0 : ∀ i q, 0 ≤ Y i q := by
    intro i q
    dsimp only [Y]
    split_ifs
    · exact partNorm_nn _ _ _
    · exact le_rfl
  have hc0 : ∀ i, 0 ≤ cc i := by
    intro i
    fin_cases i <;> first | exact (by norm_num : (0 : ℝ) ≤ 10) | exact (by positivity : (0 : ℝ) ≤ 10 * κ ^ 2)
  have hE0 : ∀ i, 0 ≤ E i := by
    intro i
    fin_cases i
    · exact mul_nonneg (by norm_num) hpE
    · exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) hP)
    · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hP')
    · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hN)
    · exact mul_nonneg (by positivity) (add_nonneg hP hN)
    · exact mul_nonneg (by positivity) (add_nonneg hP' hN)
    · exact mul_nonneg (by positivity) hN
    · exact mul_nonneg (by positivity) (add_nonneg hP' hN)
    · exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (add_nonneg hP hN))
    · exact mul_nonneg (by positivity) hN
  -- the first cell is measured, the label of the second one is integrated out, and conversely
  have b1 (F G : Label V → Cfg V → ℂ) (hF : ∀ σ, Measurable fun p => F p σ) (hG : ∀ σ, Measurable fun p => G p σ)
      (dG : ∀ p σ τ, (∀ y ∈ insert s' A', σ y = τ y) → G p σ = G p τ)
      (hres : ∀ Φ : Cfg V → ℂ, ∫⁻ p, ENNReal.ofReal (if FewIn A' p then partNorm (insert s' A') (G p) Φ else 0)
        ∂labelMeasure V ≤ ENNReal.ofReal (sqn Φ)) :=
    lintegral_two (insert s A) (insert s' A') hd F G (FewIn A) (FewIn A') hF hG (measurable_fewIn A)
      (measurable_fewIn A') dG hres Ψ
  have b2 (F G : Label V → Cfg V → ℂ) (hF : ∀ σ, Measurable fun p => F p σ) (hG : ∀ σ, Measurable fun p => G p σ)
      (dF : ∀ p σ τ, (∀ y ∈ insert s A, σ y = τ y) → F p σ = F p τ)
      (hres : ∀ Φ : Cfg V → ℂ, ∫⁻ p, ENNReal.ofReal (if FewIn A p then partNorm (insert s A) (F p) Φ else 0)
        ∂labelMeasure V ≤ ENNReal.ofReal (sqn Φ)) :=
    lintegral_two' (insert s A) (insert s' A') hd F G (FewIn A) (FewIn A') hF hG (measurable_fewIn A)
      (measurable_fewIn A') dF hres Ψ
  have dErr : ∀ p σ τ, (∀ y ∈ insert s A, σ y = τ y) → errF A s p σ = errF A s p τ := fun p σ τ h => by
    unfold errF
    rw [cellVec_congr _ _ σ τ h, flippedVec_congr A s p σ τ h]
  have hYE : ∀ i, ∫⁻ q, ENNReal.ofReal (Y i q) ∂(labelMeasure V).prod (labelMeasure V) ≤ ENNReal.ofReal (E i) := by
    intro i
    fin_cases i
    · exact bound_singPart A A' s s' hd hs hs' Ψ
    · change _ ≤ ENNReal.ofReal (1 * (4 / (A.card : ℝ) * P))
      rw [one_mul]
      exact (b1 (cellFl A s) (flippedVec A' s') (measurable_cellFlip _ s) (measurable_flippedVec A' s')
        (flippedVec_congr A' s') (res_flipped A' s' hs')).trans (bound_cellFl A s hs hA Ψ)
    · exact lintegral_two_const _ _ hd (errF A s) (cellFl A' s') (FewIn A) (FewIn A') (measurable_errF A s) (measurable_cellFlip _ s')
        (measurable_fewIn A) (measurable_fewIn A') dErr _ _ (by positivity) (bound_errF A s hs hA) Ψ (bound_cellFl A' s' hs' hA' Ψ)
    · exact lintegral_two_const _ _ hd (errF A s) (errF A' s') (FewIn A) (FewIn A') (measurable_errF A s) (measurable_errF A' s')
        (measurable_fewIn A) (measurable_fewIn A') dErr _ _ (by positivity) (bound_errF A s hs hA) Ψ (bound_errF A' s' hs' hA' Ψ)
    · exact (b1 (errA A s) (cellVec (insert s' A')) (measurable_errA A s) (measurable_cellVec_label _)
        (cellVec_congr _) (res_cell A' _)).trans (bound_errA A s hs hA Ψ)
    · exact (b2 (alignVec A s) (errA A' s') (measurable_alignVec A s) (measurable_errA A' s')
        (alignVec_congr A s) (res_align A s hs)).trans (bound_errA A' s' hs' hA' Ψ)
    · exact (b1 (errG A s) (cellVec (insert s' A')) (measurable_errG A s) (measurable_cellVec_label _)
        (cellVec_congr _) (res_cell A' _)).trans (bound_errG A s hs hA Ψ)
    · exact (b2 (flippedVec A s) (errA A' s') (measurable_flippedVec A s) (measurable_errA A' s')
        (flippedVec_congr A s) (res_flipped A s hs)).trans (bound_errA A' s' hs' hA' Ψ)
    · exact lintegral_two_const' _ _ hd (errA A s) (flipLow A' s') (FewIn A) (FewIn A') (measurable_errA A s) (measurable_flipLow A' s')
        (measurable_fewIn A) (measurable_fewIn A') (flipLow_congr A' s') _ _ (by norm_num) (res_flipLow A' s' hs' hA') Ψ
        (bound_errA A s hs hA Ψ)
    · exact (b2 (alignVec A s) (errG A' s') (measurable_alignVec A s) (measurable_errG A' s')
        (alignVec_congr A s) (res_align A s hs)).trans (bound_errG A' s' hs' hA' Ψ)
  -- the integrand
  let f : Label V × Label V → ℝ := fun p =>
    if p.1.2 ⊆ A ∧ p.2.2 ⊆ A' ∧ 8 * p.1.2.card ≤ A.card ∧ 8 * p.2.2.card ≤ A'.card ∧
        angle (dirVec p.1.1) (dirVec p.2.1) ≤ κ ^ 2 then
      partNorm T (singVec A A' s s' p.1 p.2) Ψ else 0
  have hfle : ∀ q, f q ≤ ∑ i, cc i * Y i q := by
    intro q
    by_cases hq : q.1.2 ⊆ A ∧ q.2.2 ⊆ A' ∧ 8 * q.1.2.card ≤ A.card ∧ 8 * q.2.2.card ≤ A'.card ∧
        angle (dirVec q.1.1) (dirVec q.2.1) ≤ κ ^ 2
    · have hq' : FewIn A q.1 ∧ FewIn A' q.2 := ⟨⟨hq.1, hq.2.2.1⟩, ⟨hq.2.1, hq.2.2.2.1⟩⟩
      have hY (i : Fin 10) : Y i q = partNorm T (X i q) Ψ := ite_eq_left hq'
      have hf : f q = partNorm T (singVec A A' s s' q.1 q.2) Ψ := ite_eq_left hq
      obtain ⟨-, d2, d3⟩ := det2_norm q.1.1 q.2.1
      have d1 := det2_le_one q.1.1 q.2.1
      have d4 : ‖det2 (perp (dirVec q.1.1)) (perp (dirVec q.2.1))‖ ^ 2 ≤ κ ^ 2 :=
        (le_of_eq (HubbardTexture.det2_perp_norm q.1.1 q.2.1)).trans hq.2.2.2.2
      have sq1 : ∀ c : ℂ, ‖c‖ ≤ 1 → ‖star c‖ ^ 2 ≤ 1 := fun c hc => by rw [norm_star]; exact pow_le_one₀ (norm_nonneg _) hc
      have d5 : ‖star (det2 (perp (dirVec q.1.1)) (perp (dirVec q.2.1)))‖ ^ 2 ≤ κ ^ 2 := by rw [norm_star]; exact d4
      have d6 : ‖-star (det2 (perp (dirVec q.1.1)) (perp (dirVec q.2.1)))‖ ^ 2 ≤ κ ^ 2 := by rw [norm_neg]; exact d5
      rw [hf, singVec_expand]
      refine (partNorm_sum_le T _ _ Ψ).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hY i, ← mul_assoc]
      have hp : ∀ j, 0 ≤ partNorm T (X j q) Ψ := fun j => partNorm_nn _ _ _
      have fin : ∀ (c : ℂ) (B : ℝ) (j : Fin 10), ‖c‖ ^ 2 ≤ B → ((10 : ℕ) : ℝ) * ‖c‖ ^ 2 * partNorm T (X j q) Ψ ≤
          10 * B * partNorm T (X j q) Ψ := fun c B j hc => by
        refine mul_le_mul_of_nonneg_right ?_ (hp j)
        push_cast
        linarith
      fin_cases i
      · exact (fin 1 1 0 (by simp)).trans (le_of_eq (by simp only [mul_one]; rfl))
      · exact fin _ (κ ^ 2) 1 d6
      · exact (fin _ 1 2 (d5.trans hκ2)).trans (le_of_eq (by simp only [mul_one]; rfl))
      · exact (fin _ 1 3 (d6.trans hκ2)).trans (le_of_eq (by simp only [mul_one]; rfl))
      · exact (fin _ 1 4 (sq1 _ d1)).trans (le_of_eq (by simp only [mul_one]; rfl))
      · exact (fin _ 1 5 (sq1 _ d1)).trans (le_of_eq (by simp only [mul_one]; rfl))
      · exact (fin _ 1 6 (sq1 _ d2)).trans (le_of_eq (by simp only [mul_one]; rfl))
      · exact (fin _ 1 7 (sq1 _ d2)).trans (le_of_eq (by simp only [mul_one]; rfl))
      · exact (fin _ 1 8 (sq1 _ d3)).trans (le_of_eq (by simp only [mul_one]; rfl))
      · exact (fin _ 1 9 (sq1 _ d3)).trans (le_of_eq (by simp only [mul_one]; rfl))
    · rw [show f q = 0 from ite_eq_right hq]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i) (hY0 i q)
  have hcond : MeasurableSet {p : Label V × Label V | p.1.2 ⊆ A ∧ p.2.2 ⊆ A' ∧ 8 * p.1.2.card ≤ A.card ∧
      8 * p.2.2.card ≤ A'.card ∧ angle (dirVec p.1.1) (dirVec p.2.1) ≤ κ ^ 2} :=
    ((measurable_flips_label fun B => B ⊆ A).preimage measurable_fst).inter
      (((measurable_flips_label fun B => B ⊆ A').preimage measurable_snd).inter
        (((measurable_flips_label fun B => 8 * B.card ≤ A.card).preimage measurable_fst).inter
          (((measurable_flips_label fun B => 8 * B.card ≤ A'.card).preimage measurable_snd).inter
            (measurableSet_le (measurable_angle_two (V := V)) measurable_const))))
  have hfm : Measurable f :=
    Measurable.ite hcond (measurable_partNorm_fun T (fun q : Label V × Label V => singVec A A' s s' q.1 q.2)
      (measurable_singVec A A' s s') Ψ) measurable_const
  have hf0 : ∀ q, 0 ≤ f q := by
    intro q
    dsimp only [f]
    split_ifs
    · exact partNorm_nn _ _ _
    · exact le_rfl
  have hint := lintegral_combine ((labelMeasure V).prod (labelMeasure V)) f Y cc E hYm hY0 hc0 hE0 hfle hYE
  obtain ⟨r1, r2⟩ := integral_of_lintegral _ f hfm hf0 _
    (Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i) (hE0 i)) hint
  refine ⟨r1, r2.trans ?_⟩
  have hsumE : ∑ i, cc i * E i = 10 * (4 * HubbardDoping.Spin.pairE s s' Ψ + κ ^ 2 * (4 * (1 / (A.card : ℝ)) * P) +
      100 * (1 / (A.card : ℝ)) * (4 * (1 / (A'.card : ℝ)) * P') + 100 * (1 / (A.card : ℝ)) * (100 * (1 / (A'.card : ℝ)) * sqn Ψ) +
      100 * (1 / (A.card : ℝ)) ^ 2 * (P + sqn Ψ) + 100 * (1 / (A'.card : ℝ)) ^ 2 * (P' + sqn Ψ) + 400 * (1 / (A.card : ℝ)) ^ 2 * sqn Ψ +
      100 * (1 / (A'.card : ℝ)) ^ 2 * (P' + sqn Ψ) + 6 * (100 * (1 / (A.card : ℝ)) ^ 2 * (P + sqn Ψ)) +
      400 * (1 / (A'.card : ℝ)) ^ 2 * sqn Ψ) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cc, E, Matrix.cons_val_zero, Matrix.cons_val_succ]
    ring
  rw [hsumE]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hma : (m : ℝ) ≤ A.card := by exact_mod_cast hmA
  have hma' : (m : ℝ) ≤ A'.card := by exact_mod_cast hmA'
  have h := singlet_arith (HubbardDoping.Spin.pairE s s' Ψ) P P' (sqn Ψ) (1 / (m : ℝ)) (1 / (A.card : ℝ))
    (1 / (A'.card : ℝ)) (κ ^ 2) hP hP' hN hpE (by positivity)
    (by positivity) (one_div_le_one_div_of_le hm0 hma) (one_div_le_one_div_of_le hm0 hma') (by positivity)
  refine h.trans (le_of_eq ?_)
  change _ = 200000 * (HubbardDoping.Spin.pairE s s' Ψ + (κ ^ 2 + 1 / (m : ℝ)) * ((P + P') / (m : ℝ)) + sqn Ψ / (m : ℝ) ^ 2)
  ring

end TwoCells

end HubbardPlane
