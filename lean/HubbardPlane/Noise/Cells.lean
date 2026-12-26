-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Noise.WallLow
public import HubbardDoping.Body.Bonds
import all HubbardDoping.Spin.Wall
import all HubbardDoping.Body.Bonds
import all HubbardDoping.Body.Labels

/-! # The uncertainties of the cells: the labels of the other cells are integrated out

`ampF` is an amplitude with a general vector in one cell. The uncertainty `N_D` is the case of the lowered vector. A hop renames a site.
This gives the change of the uncertainty along bonds inside of a cell and across a wall. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory
open scoped ComplexConjugate Matrix

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-! ### One special cell -/

/-- The amplitude with the vector `F` in the cell `i`. -/
def ampF (cell : V → ι) (X : Finset V) (F : Label V → Cfg V → ℂ) (i : ι) (ω : ι → Label V) (Ψ : Cfg V → ℂ) : ℂ :=
  ∑ σ : Cfg V, conj (F (ω i) σ * ∏ k ∈ Finset.univ.erase i, cellVec (cellSites cell X k) (ω k) σ) * Ψ σ

theorem measurable_ampF (cell : V → ι) (X : Finset V) (F : Label V → Cfg V → ℂ) (hF : ∀ σ, Measurable fun p => F p σ) (i : ι)
    (Ψ : Cfg V → ℂ) : Measurable fun ω => ampF cell X F i ω Ψ := by
  unfold ampF
  refine Finset.measurable_sum _ fun σ _ => Measurable.mul ?_ measurable_const
  refine Complex.continuous_conj.measurable.comp (((hF σ).comp (measurable_pi_apply i)).mul ?_)
  exact Finset.measurable_prod _ fun k _ => (measurable_cellVec_label _ σ).comp (measurable_pi_apply k)

/-- The labels of the other cells are integrated out. -/
theorem one_cell_bound (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ) (hΨ : Dummy X Ψ) (i i' : ι) (hi : i ≠ i')
    (F : Label V → Cfg V → ℂ) (hF : ∀ σ, Measurable fun p => F p σ) (hFb : ∃ M : ℝ, 0 ≤ M ∧ ∀ p σ, ‖F p σ‖ ≤ M)
    (dF : ∀ p σ τ, (∀ y ∈ cellSites cell X i, σ y = τ y) → F p σ = F p τ)
    (φ : Label V → Prop) [DecidablePred φ] (hφ : MeasurableSet {p | φ p}) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∫⁻ p, ENNReal.ofReal (if φ p then partNorm (cellSites cell X i) (F p) Ψ else 0) ∂labelMeasure V ≤ ENNReal.ofReal B) :
    Integrable (fun ω => if φ (ω i) then ‖ampF cell X F i ω Ψ‖ ^ 2 else 0) (allMeasure V ι) ∧
    ∫ ω, (if φ (ω i) then ‖ampF cell X F i ω Ψ‖ ^ 2 else 0) ∂allMeasure V ι ≤ B := by
  classical
  obtain ⟨M1, hM1, h1⟩ := hFb
  obtain ⟨M2, hM2, h2⟩ := cellVec_bounded (cellSites cell X i')
  have hd := cellSites_disjoint cell X hi
  have h := integral_two_cells cell X _ Ψ hΨ i i' hi rfl (fun p p' σ => F p σ * cellVec (cellSites cell X i') p' σ)
    (fun σ => ((hF σ).comp measurable_fst).mul ((measurable_cellVec_label _ σ).comp measurable_snd))
    ⟨M1 * M2, fun p p' σ => by rw [norm_mul]; exact mul_le_mul (h1 p σ) (h2 p' σ) (norm_nonneg _) hM1⟩
    (fun p p' σ τ hστ => by
      rw [dF p σ τ fun y hy => hστ y (Finset.mem_union_left _ hy), cellVec_congr _ p' σ τ fun y hy =>
        hστ y (Finset.mem_union_right _ hy)])
    (fun p _ => φ p) (hφ.preimage measurable_fst)
  have e : ∀ ω : ι → Label V, ampF cell X F i ω Ψ = ∑ σ : Cfg V, conj (F (ω i) σ * cellVec (cellSites cell X i') (ω i') σ *
      ∏ k ∈ (Finset.univ.erase i).erase i', cellVec (cellSites cell X k) (ω k) σ) * Ψ σ := by
    intro ω
    unfold ampF
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => cellVec (cellSites cell X k) (ω k) σ)
      (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ i'⟩), mul_assoc]
  simp only [e]
  refine ⟨?_, ?_⟩
  · refine h.1.congr (Filter.Eventually.of_forall fun ω => ?_)
    by_cases hω : φ (ω i)
    · exact (ite_eq_left hω).trans (ite_eq_left hω).symm
    · exact (ite_eq_right hω).trans (ite_eq_right hω).symm
  · have h3 := lintegral_two (cellSites cell X i) (cellSites cell X i') hd F (cellVec (cellSites cell X i')) φ (fun _ => True)
      hF (measurable_cellVec_label _) hφ (by simp) (cellVec_congr _) (fun Φ => by
        simp only [ite_true]
        exact lintegral_of_integral _ _ _ (integrable_partNorm_cellVec _ Φ).2 (fun p => partNorm_nn _ _ _) (fun p => le_rfl) _
          (lemma_3_1_resolution _ Φ).le) Ψ
    have h4 := h3.trans hB
    have hm : Measurable fun q : Label V × Label V => if φ q.1 then partNorm (cellSites cell X i ∪ cellSites cell X i')
        (fun σ => F q.1 σ * cellVec (cellSites cell X i') q.2 σ) Ψ else 0 :=
      Measurable.ite (hφ.preimage measurable_fst) (measurable_partNorm_fun _ (fun (q : Label V × Label V) σ =>
        F q.1 σ * cellVec (cellSites cell X i') q.2 σ) (fun σ => ((hF σ).comp measurable_fst).mul
          ((measurable_cellVec_label _ σ).comp measurable_snd)) Ψ) measurable_const
    have h5 := (integral_of_lintegral _ _ hm (fun q => by
      split_ifs
      · exact partNorm_nn _ _ _
      · exact le_rfl) B hB0 (by simpa only [and_true] using h4)).2
    refine le_trans (le_of_eq ?_) h5
    refine Eq.trans ?_ (h.2.trans ?_)
    · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      by_cases hω : φ (ω i)
      · exact (ite_eq_left hω).trans (ite_eq_left hω).symm
      · exact (ite_eq_right hω).trans (ite_eq_right hω).symm
    · refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      by_cases hω : φ q.1
      · exact (ite_eq_left hω).trans (ite_eq_left hω).symm
      · exact (ite_eq_right hω).trans (ite_eq_right hω).symm

lemma lowVec_zero {A : Finset V} {p : Label V} (h : ¬p.2 ⊆ A) (σ : Cfg V) : lowVec A p σ = 0 := by
  have h0 : cellVec A p = 0 := funext fun τ => cellVec_zero_of_not_subset A p h τ
  simp [lowVec, h0]

/-- The lowered vector in one cell with at most `n / 8` flipped sites. -/
theorem low_cell_bound (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ) (hΨ : Dummy X Ψ) (i i' : ι) (hi : i ≠ i') (n : ℕ)
    (hn : n ≤ 2 * (cellSites cell X i).card) (h4 : 4 ≤ (cellSites cell X i).card) :
    Integrable (fun ω => if 8 * (ω i).2.card ≤ n then ‖ampF cell X (lowVec (cellSites cell X i)) i ω Ψ‖ ^ 2 else 0)
      (allMeasure V ι) ∧
    ∫ ω, (if 8 * (ω i).2.card ≤ n then ‖ampF cell X (lowVec (cellSites cell X i)) i ω Ψ‖ ^ 2 else 0) ∂allMeasure V ι ≤
      2 / ((cellSites cell X i).card : ℝ) * sqn Ψ := by
  have h0 := sqn_nn Ψ
  refine one_cell_bound cell X Ψ hΨ i i' hi (lowVec (cellSites cell X i)) (measurable_lowVec _) (lowVec_bounded _)
    (lowVec_congr _) (fun p => 8 * p.2.card ≤ n) (measurable_flips_label fun B => 8 * B.card ≤ n) _ (by positivity) ?_
  obtain ⟨h1, h2⟩ := low_size (cellSites cell X i) h4 Ψ
  refine lintegral_of_integral _ _ _ h1 (fun p => ?_) (fun p => ?_) _ h2
  · split_ifs
    · exact partNorm_nn _ _ _
    · exact le_rfl
  · by_cases hs : p.2 ⊆ cellSites cell X i
    · by_cases hp : 8 * p.2.card ≤ n
      · rw [ite_eq_left hp, ite_eq_left ⟨hs, by omega⟩]
      · rw [ite_eq_right hp]
        split_ifs
        · exact partNorm_nn _ _ _
        · exact le_rfl
    · have h5 : partNorm (cellSites cell X i) (lowVec (cellSites cell X i) p) Ψ = 0 := by
        have h6 : lowVec (cellSites cell X i) p = fun σ => (0 : ℂ) * lowVec (cellSites cell X i) p σ := by
          funext σ
          rw [lowVec_zero hs, mul_zero]
        rw [h6, partNorm_smul_fun]
        simp
      rw [h5]
      split_ifs <;> exact le_rfl

/-! ### Renaming a site -/

private lemma lowerOp_swap (A : Finset V) (x y : V) (χ : Fin 2 → ℂ) (σ τ : Cfg V) :
    lowerOp (A.image (Equiv.swap x y)) χ σ τ = lowerOp A χ (swapCfg x y σ) (swapCfg x y τ) := by
  unfold lowerOp
  rw [Matrix.sum_apply, Matrix.sum_apply, Finset.sum_image fun a _ b _ h => (Equiv.swap x y).injective h]
  exact Finset.sum_congr rfl fun z _ => siteOp_swap_aux x y z _ σ τ

theorem lowVec_swap (A : Finset V) (x y : V) (p : Label V) (hx : x ∉ p.2) (hy : y ∉ p.2) (σ : Cfg V) :
    lowVec (A.image (Equiv.swap x y)) p σ = lowVec A p (swapCfg x y σ) := by
  have hcard : (A.image (Equiv.swap x y)).card = A.card :=
    Finset.card_image_of_injective A (Equiv.swap x y).injective
  unfold lowVec
  rw [hcard, Pi.smul_apply, Pi.smul_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  rw [← (cfgSwapEquiv x y).sum_comp fun τ => lowerOp A (dirVec p.1) (swapCfg x y σ) τ * cellVec A p τ]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [lowerOp_swap, cellVec_swap_image_aux A x y p hx hy τ]
  rfl

private lemma lowVec_swap_same_cell (cell : V → ι) (Y : Finset V) (x y : V) (hcell : cell x = cell y) (hx : x ∉ Y) (hy : y ∉ Y)
    (ω : ι → Label V) (hBx : x ∉ (ω (cell x)).2) (hBy : y ∉ (ω (cell x)).2) (i : ι) (σ : Cfg V) :
    lowVec (cellSites cell (insert y Y) i) (ω i) σ = lowVec (cellSites cell (insert x Y) i) (ω i) (swapCfg x y σ) := by
  by_cases hB : x ∉ (ω i).2 ∧ y ∉ (ω i).2
  · rw [cellSites_swap_image_aux cell Y x y hcell hx hy i]
    exact lowVec_swap (cellSites cell (insert x Y) i) x y (ω i) hB.1 hB.2 σ
  · have hi : cell x ≠ i := by
      intro hi
      apply hB
      simpa only [hi] using (And.intro hBx hBy)
    have hsub (X : Finset V) : ¬(ω i).2 ⊆ cellSites cell X i := by
      intro hs
      apply hB
      constructor
      · intro hxB
        exact hi (Finset.mem_filter.mp (hs hxB)).2.1
      · intro hyB
        exact hi (hcell.trans (Finset.mem_filter.mp (hs hyB)).2.1)
    rw [lowVec_zero (hsub _), lowVec_zero (hsub _)]

/-- The uncertainty after a hop inside of a cell. -/
theorem ampF_swap_same_cell (cell : V → ι) (Y : Finset V) (x y : V) (hcell : cell x = cell y) (hx : x ∉ Y) (hy : y ∉ Y)
    (ω : ι → Label V) (hBx : x ∉ (ω (cell x)).2) (hBy : y ∉ (ω (cell x)).2) (i : ι) (Ψ : Cfg V → ℂ) :
    ampF cell (insert y Y) (lowVec (cellSites cell (insert y Y) i)) i ω (fun σ => Ψ (swapCfg x y σ)) =
      ampF cell (insert x Y) (lowVec (cellSites cell (insert x Y) i)) i ω Ψ := by
  unfold ampF
  simp_rw [cellVec_swap_same_cell cell Y x y hcell hx hy ω hBx hBy, lowVec_swap_same_cell cell Y x y hcell hx hy ω hBx hBy]
  exact (cfgSwapEquiv x y).sum_comp (fun σ => conj (lowVec (cellSites cell (insert x Y) i) (ω i) σ *
    ∏ k ∈ Finset.univ.erase i, cellVec (cellSites cell (insert x Y) k) (ω k) σ) * Ψ σ)

lemma ampF_sub (cell : V → ι) (X : Finset V) (F : Label V → Cfg V → ℂ) (i : ι) (ω : ι → Label V) (Ψ Φ : Cfg V → ℂ) :
    ampF cell X F i ω (fun σ => Ψ σ - Φ σ) = ampF cell X F i ω Ψ - ampF cell X F i ω Φ := by
  unfold ampF
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun σ _ => mul_sub _ _ _

/-! ### A hop across a wall -/

/-- The same as `lowWallVec`, with the lowered vector in the second cell. -/
def lowWallVec' (A A' : Finset V) (s : V) (p p' : Label V) (σ : Cfg V) : ℂ :=
  cellVec (insert s A) p σ * lowVec A' p' σ -
    conj (wallPhase (dirVec p.1) (dirVec p'.1)) * (cellVec A p σ * lowVec (insert s A') p' σ)

private lemma wallPhase_swap (χ χ' : Fin 2 → ℂ) : wallPhase χ χ' * wallPhase χ' χ = 1 := by
  have h : ip χ' χ = conj (ip χ χ') := by
    simp only [ip, dotProduct, map_sum, map_mul, Pi.star_apply, RCLike.star_def, Complex.conj_conj]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  unfold wallPhase
  by_cases h0 : ip χ χ' = 0
  · simp [h, h0]
  · have h1 : ip χ' χ ≠ 0 := by
      rw [h]
      exact (map_ne_zero _).2 h0
    have hn : (‖ip χ χ'‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
    rw [ite_eq_right h0, ite_eq_right h1, h, RCLike.norm_conj, div_mul_div_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp

lemma partNorm_lowWall_swap (T A A' : Finset V) (s : V) (p p' : Label V) (Ψ : Cfg V → ℂ) :
    partNorm T (lowWallVec' A A' s p p') Ψ = partNorm T (lowWallVec A' A s p' p) Ψ := by
  have h1 := wallPhase_swap (dirVec p.1) (dirVec p'.1)
  have h2 : conj (wallPhase (dirVec p.1) (dirVec p'.1)) * conj (wallPhase (dirVec p'.1) (dirVec p.1)) = 1 := by
    rw [← map_mul, h1, map_one]
  have e : lowWallVec' A A' s p p' = fun σ => -conj (wallPhase (dirVec p.1) (dirVec p'.1)) * lowWallVec A' A s p' p σ := by
    funext σ
    unfold lowWallVec' lowWallVec
    linear_combination -(lowVec A' p' σ * cellVec (insert s A) p σ) * h2
  rw [e, partNorm_smul_fun, norm_neg, RCLike.norm_conj, wallPhase_norm]
  ring

theorem low_wall_error' (A A' : Finset V) (s : V) (m : ℕ) (Ψ : Cfg V → ℂ) (hd : Disjoint A A') (hs : s ∉ A) (hs' : s ∉ A')
    (hm : 16 ≤ m) (hn : m ≤ A.card) (hn' : m ≤ A'.card) :
    ∫⁻ q : Label V × Label V, ENNReal.ofReal (if FewIn A q.1 ∧ FewIn A' q.2 then
      partNorm (insert s (A ∪ A')) (lowWallVec' A A' s q.1 q.2) Ψ else 0) ∂(labelMeasure V).prod (labelMeasure V) ≤
      ENNReal.ofReal (5000 * ((∑ q ∈ A, HubbardDoping.Spin.pairE s q Ψ + sqn Ψ) / (m : ℝ) ^ 2 +
        pairSum (A ∪ A') Ψ / (m : ℝ) ^ 3)) := by
  have : IsFiniteMeasure (labelMeasure V) := labelMeasure_finite
  have h := low_wall_error A' A s m Ψ hd.symm hs' hs hm hn' hn
  rw [Finset.union_comm A' A] at h
  refine le_trans (le_of_eq ?_) h
  rw [← lintegral_prod_swap]
  refine lintegral_congr fun q => ?_
  congr 1
  rw [partNorm_lowWall_swap]
  by_cases hq : FewIn A q.2 ∧ FewIn A' q.1
  · exact (ite_eq_left (show FewIn A q.swap.1 ∧ FewIn A' q.swap.2 from hq)).trans (ite_eq_left ⟨hq.2, hq.1⟩).symm
  · exact (ite_eq_right (show ¬(FewIn A q.swap.1 ∧ FewIn A' q.swap.2) from hq)).trans
      (ite_eq_right fun h' => hq ⟨h'.2, h'.1⟩).symm

theorem measurable_lowWallVec (A A' : Finset V) (s : V) (σ : Cfg V) :
    (Measurable fun p : Label V × Label V => lowWallVec A A' s p.1 p.2 σ) ∧
      Measurable fun p : Label V × Label V => lowWallVec' A A' s p.1 p.2 σ := by
  have h1 (S : Finset V) : Measurable fun p : Label V × Label V => cellVec S p.1 σ :=
    (measurable_cellVec_label S σ).comp measurable_fst
  have h2 (S : Finset V) : Measurable fun p : Label V × Label V => cellVec S p.2 σ :=
    (measurable_cellVec_label S σ).comp measurable_snd
  have h3 (S : Finset V) : Measurable fun p : Label V × Label V => lowVec S p.1 σ :=
    (measurable_lowVec S σ).comp measurable_fst
  have h4 (S : Finset V) : Measurable fun p : Label V × Label V => lowVec S p.2 σ :=
    (measurable_lowVec S σ).comp measurable_snd
  have h5 := Complex.continuous_conj.measurable.comp (measurable_wallPhase (V := V))
  unfold lowWallVec lowWallVec'
  exact ⟨((h3 _).mul (h2 _)).sub (h5.mul ((h3 _).mul (h2 _))), ((h1 _).mul (h4 _)).sub (h5.mul ((h1 _).mul (h4 _)))⟩

private lemma bound_help {a b c d e : ℂ} {M1 M2 M3 M4 : ℝ} (ha : ‖a‖ ≤ M1) (hb : ‖b‖ ≤ M2) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ M3)
    (he : ‖e‖ ≤ M4) (h1 : 0 ≤ M1) (h3 : 0 ≤ M3) : ‖a * b - c * (d * e)‖ ≤ M1 * M2 + 1 * (M3 * M4) := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul ha hb (norm_nonneg _) h1
  · rw [norm_mul, norm_mul]
    exact mul_le_mul hc (mul_le_mul hd he (norm_nonneg _) h3) (by positivity) zero_le_one

theorem bounded_lowWallVec (A A' : Finset V) (s : V) :
    (∃ M : ℝ, ∀ (p p' : Label V) (σ : Cfg V), ‖lowWallVec A A' s p p' σ‖ ≤ M) ∧
      ∃ M : ℝ, ∀ (p p' : Label V) (σ : Cfg V), ‖lowWallVec' A A' s p p' σ‖ ≤ M := by
  have hw : ∀ χ χ' : Fin 2 → ℂ, ‖conj (wallPhase χ χ')‖ ≤ 1 := fun χ χ' => by
    rw [RCLike.norm_conj]; exact norm_wallPhase_le χ χ'
  constructor
  · obtain ⟨M1, h1, hM1⟩ := lowVec_bounded (insert s A)
    obtain ⟨M2, h2, hM2⟩ := cellVec_bounded A'
    obtain ⟨M3, h3, hM3⟩ := lowVec_bounded A
    obtain ⟨M4, h4, hM4⟩ := cellVec_bounded (insert s A')
    exact ⟨_, fun p p' σ => bound_help (hM1 p σ) (hM2 p' σ) (hw _ _) (hM3 p σ) (hM4 p' σ) h1 h3⟩
  · obtain ⟨M1, h1, hM1⟩ := cellVec_bounded (insert s A)
    obtain ⟨M2, h2, hM2⟩ := lowVec_bounded A'
    obtain ⟨M3, h3, hM3⟩ := cellVec_bounded A
    obtain ⟨M4, h4, hM4⟩ := lowVec_bounded (insert s A')
    exact ⟨_, fun p p' σ => bound_help (hM1 p σ) (hM2 p' σ) (hw _ _) (hM3 p σ) (hM4 p' σ) h1 h3⟩

theorem lowWallVec_congr (A A' : Finset V) (s : V) (p p' : Label V) (σ τ : Cfg V)
    (h : ∀ y ∈ insert s (A ∪ A'), σ y = τ y) :
    lowWallVec A A' s p p' σ = lowWallVec A A' s p p' τ ∧ lowWallVec' A A' s p p' σ = lowWallVec' A A' s p p' τ := by
  have hA : ∀ y ∈ A, σ y = τ y := fun y hy => h y (by simp [hy])
  have hA' : ∀ y ∈ A', σ y = τ y := fun y hy => h y (by simp [hy])
  have hs : σ s = τ s := h s (by simp)
  have hsA : ∀ y ∈ insert s A, σ y = τ y := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hs
    · exact hA y hy
  have hsA' : ∀ y ∈ insert s A', σ y = τ y := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hs
    · exact hA' y hy
  unfold lowWallVec lowWallVec'
  rw [lowVec_congr _ p σ τ hsA, cellVec_congr _ p' σ τ hA', lowVec_congr _ p σ τ hA, cellVec_congr _ p' σ τ hsA',
    cellVec_congr _ p σ τ hsA, lowVec_congr _ p' σ τ hA', cellVec_congr _ p σ τ hA, lowVec_congr _ p' σ τ hsA']
  exact ⟨rfl, rfl⟩

end HubbardPlane
