-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Angle.Align
public import HubbardTexture.Angle.Flip
public import HubbardTexture.Angle.Defs

/-! # The singlet of two spins in neighbouring cells (Lemma 6.1): the two cells -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin HubbardDoping.Body
open MeasureTheory

section TwoCells

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The vector in the rest `r` of Lemma 6.1. `A` and `A'` are the spins of the two cells, without the spins at `s` and `s'`. -/
def singVec (A A' : Finset V) (s s' : V) (p p' : Label V) (σ : Cfg V) : ℂ :=
  star (det2 (dirVec p.1) (dirVec p'.1)) * (cellVec (insert s A) p σ * cellVec (insert s' A') p' σ) +
  star (det2 (perp (dirVec p.1)) (dirVec p'.1)) *
    (cellVec (insert s A) (p.1, insert s p.2) σ * cellVec (insert s' A') p' σ) +
  star (det2 (dirVec p.1) (perp (dirVec p'.1))) *
    (cellVec (insert s A) p σ * cellVec (insert s' A') (p'.1, insert s' p'.2) σ)

/-- The identity of Lagrange for two unit vectors. -/
theorem lagrange_unit (a b c d : ℂ) (h1 : Complex.normSq a + Complex.normSq b = 1)
    (h2 : Complex.normSq c + Complex.normSq d = 1) :
    ‖a * d - b * c‖ ^ 2 + ‖star a * c + star b * d‖ ^ 2 = 1 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at h1 h2 ⊢
  linear_combination (c.re * c.re + c.im * c.im + (d.re * d.re + d.im * d.im)) * h1 + h2

theorem lagrange_dir (z z' : Dir) :
    ‖det2 (dirVec z) (dirVec z')‖ ^ 2 + ‖ip (dirVec z) (dirVec z')‖ ^ 2 = 1 := by
  have h := lagrange_unit (dirVec z 0) (dirVec z 1) (dirVec z' 0) (dirVec z' 1) (dirVec_normSq z) (dirVec_normSq z')
  have hip : ip (dirVec z) (dirVec z') = star (dirVec z 0) * dirVec z' 0 + star (dirVec z 1) * dirVec z' 1 := by
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply]
  rw [hip]
  exact h

/-- The absolute values of the coefficients. -/
theorem det2_norm (z z' : Dir) : ‖det2 (dirVec z) (dirVec z')‖ ^ 2 = angle (dirVec z) (dirVec z') ∧
    ‖det2 (perp (dirVec z)) (dirVec z')‖ ≤ 1 ∧ ‖det2 (dirVec z) (perp (dirVec z'))‖ ≤ 1 := by
  have h := lagrange_dir z z'
  have hip : ip (dirVec z) (dirVec z') = star (dirVec z 0) * dirVec z' 0 + star (dirVec z 1) * dirVec z' 1 := by
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply]
  have hle : ‖ip (dirVec z) (dirVec z')‖ ≤ 1 := by
    nlinarith [norm_nonneg (ip (dirVec z) (dirVec z')), sq_nonneg ‖det2 (dirVec z) (dirVec z')‖]
  refine ⟨?_, ?_, ?_⟩
  · unfold angle
    linarith
  · have he : det2 (perp (dirVec z)) (dirVec z') = -ip (dirVec z) (dirVec z') := by
      rw [hip]
      change -star (dirVec z 1) * dirVec z' 1 - star (dirVec z 0) * dirVec z' 0 = _
      ring
    rw [he, norm_neg]
    exact hle
  · have he : det2 (dirVec z) (perp (dirVec z')) = star (ip (dirVec z) (dirVec z')) := by
      rw [hip]
      change dirVec z 0 * star (dirVec z' 0) - dirVec z 1 * -star (dirVec z' 1) = _
      rw [star_add, star_mul', star_mul', star_star, star_star]
      ring
    rw [he, norm_star]
    exact hle

/-- The fourth coefficient has the same absolute value as the first one. -/
theorem det2_perp_norm (z z' : Dir) :
    ‖det2 (perp (dirVec z)) (perp (dirVec z'))‖ ^ 2 = angle (dirVec z) (dirVec z') := by
  have he : det2 (perp (dirVec z)) (perp (dirVec z')) = star (det2 (dirVec z) (dirVec z')) := by
    change -star (dirVec z 1) * star (dirVec z' 0) - star (dirVec z 0) * -star (dirVec z' 1) = star (_ - _)
    rw [star_sub, star_mul', star_mul']
    ring
  rw [he, norm_star]
  exact (det2_norm z z').1

/-- `√2` times the singlet of the spins at `s` and `s'`. -/
def singEps (i j : Fin 2) : ℂ := if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- The expansion of the singlet in the products of the vectors `χ`, `χ^⊥` and `χ'`, `χ'^⊥`. -/
theorem singEps_expand (z z' : Dir) (i j : Fin 2) :
    star (det2 (dirVec z) (dirVec z')) * (dirVec z i * dirVec z' j) +
      star (det2 (perp (dirVec z)) (dirVec z')) * (perp (dirVec z) i * dirVec z' j) +
      star (det2 (dirVec z) (perp (dirVec z'))) * (dirVec z i * perp (dirVec z') j) +
      star (det2 (perp (dirVec z)) (perp (dirVec z'))) * (perp (dirVec z) i * perp (dirVec z') j) = singEps i j := by
  have hu (y : Dir) : star (dirVec y 0) * dirVec y 0 + star (dirVec y 1) * dirVec y 1 = 1 := by
    have h := dirVec_unit y
    simpa only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply] using h
  have h1 := hu z
  have h2 := hu z'
  have p0 (y : Dir) : perp (dirVec y) 0 = -star (dirVec y 1) := rfl
  have p1 (y : Dir) : perp (dirVec y) 1 = star (dirVec y 0) := rfl
  have c00 : singEps 0 0 = 0 := by simp [singEps]
  have c01 : singEps 0 1 = 1 := by simp [singEps]
  have c10 : singEps 1 0 = -1 := by simp [singEps]
  have c11 : singEps 1 1 = 0 := by simp [singEps]
  have key : ∀ i j : Fin 2, (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) := by decide
  unfold det2
  rcases key i j with ⟨rfl | rfl, rfl | rfl⟩
  · rw [c00]
    simp only [p0, p1, star_sub, star_mul', star_neg, star_star]
    ring
  · rw [c01]
    simp only [p0, p1, star_sub, star_mul', star_neg, star_star]
    linear_combination (star (dirVec z' 0) * dirVec z' 0 + star (dirVec z' 1) * dirVec z' 1) * h1 + h2
  · rw [c10]
    simp only [p0, p1, star_sub, star_mul', star_neg, star_star]
    linear_combination -(star (dirVec z' 0) * dirVec z' 0 + star (dirVec z' 1) * dirVec z' 1) * h1 - h2
  · rw [c11]
    simp only [p0, p1, star_sub, star_mul', star_neg, star_star]
    ring

/-- The weight of the singlet of two sites. -/
theorem partNorm_singEps (s s' : V) (hs : s ≠ s') (Ψ : Cfg V → ℂ) :
    partNorm ({s'} ∪ {s}) (fun σ => singEps (σ s) (σ s')) Ψ ≤ 4 * HubbardDoping.Spin.pairE s s' Ψ := by
  have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  let g : Cfg V → ℝ := fun σ => ‖Ψ σ - Ψ (swapCfg s s' σ)‖ ^ 2
  have hg (σ : Cfg V) : 0 ≤ g σ := sq_nonneg _
  have hE : 4 * HubbardDoping.Spin.pairE s s' Ψ = ∑ σ : Cfg V, g σ := by
    unfold HubbardDoping.Spin.pairE
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have hin (τ : Cfg V) (h0 : τ s = 0) (h0' : τ s' = 0) :
      ∑ σ : Cfg V, (if ∀ y, y ∉ ({s'} ∪ {s} : Finset V) → σ y = τ y then star (singEps (σ s) (σ s')) * Ψ σ else 0) =
        Ψ (Function.update τ s' 1) - Ψ (Function.update τ s 1) := by
    have h (σ : Cfg V) :
        (if ∀ y, y ∉ ({s'} ∪ {s} : Finset V) → σ y = τ y then star (singEps (σ s) (σ s')) * Ψ σ else 0) =
          (if σ = Function.update τ s' 1 then Ψ σ else 0) - (if σ = Function.update τ s 1 then Ψ σ else 0) := by
      by_cases hC : ∀ y, y ∉ ({s'} ∪ {s} : Finset V) → σ y = τ y
      · have hoff (y : V) (hy : y ≠ s) (hy' : y ≠ s') : σ y = τ y := hC y (by simp [hy, hy'])
        have e1 : σ = Function.update τ s' 1 ↔ σ s = 0 ∧ σ s' = 1 := by
          constructor
          · rintro rfl
            exact ⟨by rw [Function.update_of_ne hs, h0], Function.update_self _ _ _⟩
          · rintro ⟨k1, k2⟩
            funext y
            by_cases hy : y = s'
            · subst hy
              rw [Function.update_self, k2]
            · rw [Function.update_of_ne hy]
              by_cases hy' : y = s
              · subst hy'
                rw [k1, h0]
              · exact hoff y hy' hy
        have e2 : σ = Function.update τ s 1 ↔ σ s = 1 ∧ σ s' = 0 := by
          constructor
          · rintro rfl
            exact ⟨Function.update_self _ _ _, by rw [Function.update_of_ne hs.symm, h0']⟩
          · rintro ⟨k1, k2⟩
            funext y
            by_cases hy : y = s
            · subst hy
              rw [Function.update_self, k1]
            · rw [Function.update_of_ne hy]
              by_cases hy' : y = s'
              · subst hy'
                rw [k2, h0']
              · exact hoff y hy hy'
        rw [ite_eq_left hC]
        simp only [e1, e2]
        rcases h01 (σ s) with k1 | k1 <;> rcases h01 (σ s') with k2 | k2 <;> simp [singEps, k1, k2]
      · have n1 : σ ≠ Function.update τ s' 1 := by
          rintro rfl
          exact hC fun y hy => Function.update_of_ne (fun e => hy (by simp [e])) _ _
        have n2 : σ ≠ Function.update τ s 1 := by
          rintro rfl
          exact hC fun y hy => Function.update_of_ne (fun e => hy (by simp [e])) _ _
        rw [ite_eq_right hC, ite_eq_right n1, ite_eq_right n2, sub_zero]
    rw [Finset.sum_congr rfl fun σ _ => h σ, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
  have hswap (τ : Cfg V) (h0 : τ s = 0) (h0' : τ s' = 0) :
      swapCfg s s' (Function.update τ s' 1) = Function.update τ s 1 := by
    funext y
    unfold swapCfg
    by_cases hy : y = s
    · subst hy
      rw [Function.comp_apply, Equiv.swap_apply_left, Function.update_self, Function.update_self]
    · by_cases hy' : y = s'
      · subst hy'
        rw [Function.comp_apply, Equiv.swap_apply_right, Function.update_of_ne hs, Function.update_of_ne hy, h0, h0']
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hy hy', Function.update_of_ne hy',
          Function.update_of_ne hy]
  have hterm : partNorm ({s'} ∪ {s}) (fun σ => singEps (σ s) (σ s')) Ψ =
      ∑ τ : Cfg V, if τ s = 0 ∧ τ s' = 0 then g (Function.update τ s' 1) else 0 := by
    unfold partNorm
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases h : τ s = 0 ∧ τ s' = 0
    · have h' : ∀ y ∈ ({s'} ∪ {s} : Finset V), τ y = 0 := by
        intro y hy
        rcases Finset.mem_union.mp hy with hy | hy
        · rw [Finset.mem_singleton.mp hy, h.2]
        · rw [Finset.mem_singleton.mp hy, h.1]
      rw [ite_eq_left h, ite_eq_left h']
      have h3 := hin τ h.1 h.2
      simp only [Complex.star_def] at h3
      rw [h3]
      change _ = ‖_ - Ψ (swapCfg s s' (Function.update τ s' 1))‖ ^ 2
      rw [hswap τ h.1 h.2]
    · have h' : ¬∀ y ∈ ({s'} ∪ {s} : Finset V), τ y = 0 := fun k => h ⟨k s (by simp), k s' (by simp)⟩
      rw [ite_eq_right h, ite_eq_right h']
  rw [hterm, hE, ← Finset.sum_filter]
  have hinj : Set.InjOn (fun τ : Cfg V => Function.update τ s' 1)
      (Finset.univ.filter fun τ : Cfg V => τ s = 0 ∧ τ s' = 0 : Finset (Cfg V)) := by
    intro τ hτ τ' hτ' h
    have k1 := (Finset.mem_filter.mp hτ).2.2
    have k2 := (Finset.mem_filter.mp hτ').2.2
    funext y
    by_cases hy : y = s'
    · subst hy
      rw [k1, k2]
    · have h3 := congrFun h y
      simpa only [Function.update_of_ne hy] using h3
  rw [← Finset.sum_image (f := g) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun σ _ _ => hg σ

/-! ### The vectors of one cell with a spin at `s` -/

/-- The label has few flipped sites, all in `A`. -/
def FewIn (A : Finset V) (p : Label V) : Prop := p.2 ⊆ A ∧ 8 * p.2.card ≤ A.card

noncomputable instance (A : Finset V) : DecidablePred (FewIn A) := fun _ => Classical.propDecidable _

theorem measurable_fewIn (A : Finset V) : MeasurableSet {p : Label V | FewIn A p} :=
  measurable_flips_label fun B => B ⊆ A ∧ 8 * B.card ≤ A.card

/-- The vectors of the cell resolve the identity. -/
theorem res_cell (A S : Finset V) (Φ : Cfg V → ℂ) :
    ∫⁻ p, ENNReal.ofReal (if FewIn A p then partNorm S (cellVec S p) Φ else 0) ∂labelMeasure V ≤
      ENNReal.ofReal (sqn Φ) := by
  refine lintegral_of_integral _ _ _ (integrable_partNorm_cellVec S Φ).2 (fun p => partNorm_nn _ _ _) (fun p => ?_) _
    (lemma_3_1_resolution S Φ).le
  split_ifs
  · exact le_rfl
  · exact partNorm_nn _ _ _

/-- The same with a flipped spin at `s`. -/
theorem res_flip (A : Finset V) (s : V) (hs : s ∉ A) (Φ : Cfg V → ℂ) :
    ∫⁻ p, ENNReal.ofReal (if FewIn A p then
      partNorm (insert s A) (cellVec (insert s A) (p.1, insert s p.2)) Φ else 0) ∂labelMeasure V ≤
      ENNReal.ofReal (sqn Φ) := by
  classical
  have h := lintegral_insert_label s (fun B : Finset V => B ⊆ A) (fun B hB h => hs (hB h))
    (fun p : Label V => ENNReal.ofReal (partNorm (insert s A) (cellVec (insert s A) p) Φ))
    (ENNReal.measurable_ofReal.comp (integrable_partNorm_cellVec (insert s A) Φ).1)
  refine le_trans (lintegral_mono fun p => ?_) (h.trans
    (lintegral_of_integral _ _ _ (integrable_partNorm_cellVec (insert s A) Φ).2 (fun p => partNorm_nn _ _ _)
      (fun p => le_rfl) _ (lemma_3_1_resolution (insert s A) Φ).le))
  dsimp only
  by_cases hp : FewIn A p
  · rw [ite_eq_left hp, ite_eq_left hp.1]
  · rw [ite_eq_right hp, ENNReal.ofReal_zero]
    exact zero_le

/-- The products with a spin in the direction of the cell. -/
theorem res_align (A : Finset V) (s : V) (hs : s ∉ A) (Φ : Cfg V → ℂ) :
    ∫⁻ p, ENNReal.ofReal (if FewIn A p then partNorm (insert s A) (alignVec A s p) Φ else 0) ∂labelMeasure V ≤
      ENNReal.ofReal (sqn Φ) := by
  obtain ⟨h1, h2, h3⟩ := product_resolution A s hs Φ
  have h4 : 0 ≤ ∫ p : Label V, partNorm (insert s A) (flippedVec A s p) Φ ∂labelMeasure V :=
    integral_nonneg fun p => partNorm_nn _ _ _
  refine lintegral_of_integral _ _ _ h1 (fun p => partNorm_nn _ _ _) (fun p => ?_) _ (by linarith)
  split_ifs
  · exact le_rfl
  · exact partNorm_nn _ _ _

theorem res_flipped (A : Finset V) (s : V) (hs : s ∉ A) (Φ : Cfg V → ℂ) :
    ∫⁻ p, ENNReal.ofReal (if FewIn A p then partNorm (insert s A) (flippedVec A s p) Φ else 0) ∂labelMeasure V ≤
      ENNReal.ofReal (sqn Φ) := by
  obtain ⟨h1, h2, h3⟩ := product_resolution A s hs Φ
  have h4 : 0 ≤ ∫ p : Label V, partNorm (insert s A) (alignVec A s p) Φ ∂labelMeasure V :=
    integral_nonneg fun p => partNorm_nn _ _ _
  refine lintegral_of_integral _ _ _ h2 (fun p => partNorm_nn _ _ _) (fun p => ?_) _ (by linarith)
  split_ifs
  · exact le_rfl
  · exact partNorm_nn _ _ _

/-- The difference of the vector of the cell with the spin at `s` and of the product, for a spin that is not flipped. -/
def errA (A : Finset V) (s : V) (p : Label V) (σ : Cfg V) : ℂ := cellVec (insert s A) p σ - alignVec A s p σ

/-- The same for a flipped spin at `s`. -/
def errF (A : Finset V) (s : V) (p : Label V) (σ : Cfg V) : ℂ :=
  cellVec (insert s A) (p.1, insert s p.2) σ - flippedVec A s p σ

theorem bound_errA (A : Finset V) (s : V) (hs : s ∉ A) (hA : 16 ≤ A.card) (Ψ : Cfg V → ℂ) :
    ∫⁻ p, ENNReal.ofReal (if FewIn A p then partNorm (insert s A) (errA A s p) Ψ else 0) ∂labelMeasure V ≤
      ENNReal.ofReal (100 / (A.card : ℝ) ^ 2 * (∑ q ∈ A, HubbardDoping.Spin.pairE s q Ψ + sqn Ψ)) := by
  obtain ⟨h1, h2⟩ := align_error A s hs (by omega) Ψ
  refine lintegral_of_integral _ _ _ h1 (fun p => ?_) (fun p => ?_) _ h2
  · split_ifs
    · exact partNorm_nn _ _ _
    · exact le_rfl
  · by_cases hp : FewIn A p
    · rw [ite_eq_left hp, ite_eq_left ⟨hp.1, by have := hp.2; omega⟩]
      exact le_rfl
    · rw [ite_eq_right hp]
      split_ifs
      · exact partNorm_nn _ _ _
      · exact le_rfl

theorem bound_errF (A : Finset V) (s : V) (hs : s ∉ A) (hA : 16 ≤ A.card) (Ψ : Cfg V → ℂ) :
    ∫⁻ p, ENNReal.ofReal (if FewIn A p then partNorm (insert s A) (errF A s p) Ψ else 0) ∂labelMeasure V ≤
      ENNReal.ofReal (100 / (A.card : ℝ) * sqn Ψ) := by
  obtain ⟨h1, h2⟩ := flipped_error A s hs (by omega) Ψ
  refine lintegral_of_integral _ _ _ h1 (fun p => ?_) (fun p => ?_) _ h2
  · split_ifs
    · exact partNorm_nn _ _ _
    · exact le_rfl
  · by_cases hp : FewIn A p
    · rw [ite_eq_left hp, ite_eq_left ⟨hp.1, by have := hp.2; omega⟩]
      exact le_rfl
    · rw [ite_eq_right hp]
      split_ifs
      · exact partNorm_nn _ _ _
      · exact le_rfl

theorem bound_flipped (A : Finset V) (s : V) (hs : s ∉ A) (hA : 16 ≤ A.card) (Ψ : Cfg V → ℂ) :
    ∫⁻ p, ENNReal.ofReal (if FewIn A p then partNorm (insert s A) (flippedVec A s p) Ψ else 0) ∂labelMeasure V ≤
      ENNReal.ofReal (200 / (A.card : ℝ) * (∑ q ∈ A, HubbardDoping.Spin.pairE s q Ψ + sqn Ψ)) := by
  obtain ⟨h1, h2⟩ := flipped_weight A s hs hA Ψ
  refine lintegral_of_integral _ _ _ h1 (fun p => ?_) (fun p => ?_) _ h2
  · split_ifs
    · exact partNorm_nn _ _ _
    · exact le_rfl
  · by_cases hp : FewIn A p
    · rw [ite_eq_left hp, ite_eq_left ⟨hp.1, hp.2⟩]
    · rw [ite_eq_right hp]
      split_ifs
      · exact partNorm_nn _ _ _
      · exact le_rfl

theorem measurable_cellFlip (S : Finset V) (s : V) (σ : Cfg V) :
    Measurable fun p : Label V => cellVec S (p.1, insert s p.2) σ :=
  (measurable_cellVec_label S σ).comp (measurable_insert_label s)

theorem measurable_errA (A : Finset V) (s : V) (σ : Cfg V) : Measurable fun p : Label V => errA A s p σ :=
  (measurable_cellVec_label _ σ).sub (measurable_alignVec A s σ)

theorem measurable_errF (A : Finset V) (s : V) (σ : Cfg V) : Measurable fun p : Label V => errF A s p σ :=
  (measurable_cellFlip _ s σ).sub (measurable_flippedVec A s σ)

/-- The part of the wave function on the singlet of `s` and `s'`. -/
def singPart (A A' : Finset V) (s s' : V) (p p' : Label V) (σ : Cfg V) : ℂ :=
  singEps (σ s) (σ s') * cellVec A p σ * cellVec A' p' σ

/-- `singVec` is the singlet part, without the part with both spins flipped, up to errors. -/
theorem singVec_expand (A A' : Finset V) (s s' : V) (p p' : Label V) :
    singVec A A' s s' p p' = fun σ =>
      (1 * singPart A A' s s' p p' σ +
        -star (det2 (perp (dirVec p.1)) (perp (dirVec p'.1))) * (flippedVec A s p σ * flippedVec A' s' p' σ) +
        star (det2 (dirVec p.1) (dirVec p'.1)) * (errA A s p σ * cellVec (insert s' A') p' σ) +
        star (det2 (dirVec p.1) (dirVec p'.1)) * (alignVec A s p σ * errA A' s' p' σ)) +
      (star (det2 (perp (dirVec p.1)) (dirVec p'.1)) * (errF A s p σ * cellVec (insert s' A') p' σ) +
        star (det2 (perp (dirVec p.1)) (dirVec p'.1)) * (flippedVec A s p σ * errA A' s' p' σ) +
        star (det2 (dirVec p.1) (perp (dirVec p'.1))) * (errA A s p σ * cellVec (insert s' A') (p'.1, insert s' p'.2) σ) +
        star (det2 (dirVec p.1) (perp (dirVec p'.1))) * (alignVec A s p σ * errF A' s' p' σ)) := by
  funext σ
  have h := singEps_expand p.1 p'.1 (σ s) (σ s')
  unfold singVec singPart errA errF alignVec flippedVec
  linear_combination (cellVec A p σ * cellVec A' p' σ) * h

/-- The weight of `singVec` for one pair of labels with a small angle. -/
theorem partNorm_singVec_le (T A A' : Finset V) (s s' : V) (p p' : Label V) (κ : ℝ) (hκ : κ ^ 2 ≤ 1)
    (ha : angle (dirVec p.1) (dirVec p'.1) ≤ κ ^ 2) (Ψ : Cfg V → ℂ) :
    partNorm T (singVec A A' s s' p p') Ψ ≤
      8 * partNorm T (singPart A A' s s' p p') Ψ +
      8 * κ ^ 2 * partNorm T (fun σ => flippedVec A s p σ * flippedVec A' s' p' σ) Ψ +
      8 * partNorm T (fun σ => errA A s p σ * cellVec (insert s' A') p' σ) Ψ +
      8 * partNorm T (fun σ => alignVec A s p σ * errA A' s' p' σ) Ψ +
      8 * partNorm T (fun σ => errF A s p σ * cellVec (insert s' A') p' σ) Ψ +
      8 * partNorm T (fun σ => flippedVec A s p σ * errA A' s' p' σ) Ψ +
      8 * partNorm T (fun σ => errA A s p σ * cellVec (insert s' A') (p'.1, insert s' p'.2) σ) Ψ +
      8 * partNorm T (fun σ => alignVec A s p σ * errF A' s' p' σ) Ψ := by
  obtain ⟨d1, d2, d3⟩ := det2_norm p.1 p'.1
  have d4 := det2_perp_norm p.1 p'.1
  have hc (a : ℂ) (B : ℝ) (hB : ‖a‖ ^ 2 ≤ B) (ρ : Cfg V → ℂ) :
      partNorm T (fun σ => a * ρ σ) Ψ ≤ B * partNorm T ρ Ψ := by
    rw [partNorm_smul_fun]
    exact mul_le_mul_of_nonneg_right hB (partNorm_nn _ _ _)
  have s1 : ‖star (det2 (dirVec p.1) (dirVec p'.1))‖ ^ 2 ≤ 1 := by
    rw [norm_star, d1]
    exact ha.trans hκ
  have s2 : ‖star (det2 (perp (dirVec p.1)) (dirVec p'.1))‖ ^ 2 ≤ 1 := by
    rw [norm_star]
    exact pow_le_one₀ (norm_nonneg _) d2
  have s3 : ‖star (det2 (dirVec p.1) (perp (dirVec p'.1)))‖ ^ 2 ≤ 1 := by
    rw [norm_star]
    exact pow_le_one₀ (norm_nonneg _) d3
  have s4 : ‖-star (det2 (perp (dirVec p.1)) (perp (dirVec p'.1)))‖ ^ 2 ≤ κ ^ 2 := by
    rw [norm_neg, norm_star, d4]
    exact ha
  have s0 : ‖(1 : ℂ)‖ ^ 2 ≤ 1 := by simp
  rw [singVec_expand]
  refine (partNorm_add_fun T _ _ Ψ).trans ?_
  have f1 := partNorm_four_fun T (fun σ => 1 * singPart A A' s s' p p' σ)
    (fun σ => -star (det2 (perp (dirVec p.1)) (perp (dirVec p'.1))) * (flippedVec A s p σ * flippedVec A' s' p' σ))
    (fun σ => star (det2 (dirVec p.1) (dirVec p'.1)) * (errA A s p σ * cellVec (insert s' A') p' σ))
    (fun σ => star (det2 (dirVec p.1) (dirVec p'.1)) * (alignVec A s p σ * errA A' s' p' σ)) Ψ
  have f2 := partNorm_four_fun T
    (fun σ => star (det2 (perp (dirVec p.1)) (dirVec p'.1)) * (errF A s p σ * cellVec (insert s' A') p' σ))
    (fun σ => star (det2 (perp (dirVec p.1)) (dirVec p'.1)) * (flippedVec A s p σ * errA A' s' p' σ))
    (fun σ => star (det2 (dirVec p.1) (perp (dirVec p'.1))) *
      (errA A s p σ * cellVec (insert s' A') (p'.1, insert s' p'.2) σ))
    (fun σ => star (det2 (dirVec p.1) (perp (dirVec p'.1))) * (alignVec A s p σ * errF A' s' p' σ)) Ψ
  have g0 := hc 1 1 s0 (singPart A A' s s' p p')
  have g1 := hc _ _ s4 fun σ => flippedVec A s p σ * flippedVec A' s' p' σ
  have g2 := hc _ _ s1 fun σ => errA A s p σ * cellVec (insert s' A') p' σ
  have g3 := hc _ _ s1 fun σ => alignVec A s p σ * errA A' s' p' σ
  have g4 := hc _ _ s2 fun σ => errF A s p σ * cellVec (insert s' A') p' σ
  have g5 := hc _ _ s2 fun σ => flippedVec A s p σ * errA A' s' p' σ
  have g6 := hc _ _ s3 fun σ => errA A s p σ * cellVec (insert s' A') (p'.1, insert s' p'.2) σ
  have g7 := hc _ _ s3 fun σ => alignVec A s p σ * errF A' s' p' σ
  linarith

/-- The singlet part, integrated over both labels. -/
theorem bound_singPart (A A' : Finset V) (s s' : V) (hd : Disjoint (insert s A) (insert s' A')) (hs : s ∉ A)
    (hs' : s' ∉ A') (Ψ : Cfg V → ℂ) :
    ∫⁻ q : Label V × Label V, ENNReal.ofReal (if FewIn A q.1 ∧ FewIn A' q.2 then
      partNorm (insert s A ∪ insert s' A') (singPart A A' s s' q.1 q.2) Ψ else 0)
        ∂(labelMeasure V).prod (labelMeasure V) ≤ ENNReal.ofReal (4 * HubbardDoping.Spin.pairE s s' Ψ) := by
  have hsA' : s ∉ insert s' A' := Finset.disjoint_left.mp hd (Finset.mem_insert_self s A)
  have hsA : s' ∉ insert s A := Finset.disjoint_right.mp hd (Finset.mem_insert_self s' A')
  have hne : s ≠ s' := fun h => hsA' (by simp [h])
  have hAA' : Disjoint A A' := (hd.mono_left (Finset.subset_insert s A)).mono_right (Finset.subset_insert s' A')
  have hd1 : Disjoint (({s'} ∪ {s}) ∪ A) A' := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_singleton_left,
      Finset.disjoint_singleton_left]
    exact ⟨⟨hs', fun h => hsA' (Finset.mem_insert_of_mem h)⟩, hAA'⟩
  have hd2 : Disjoint A ({s'} ∪ {s}) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_singleton_right, Finset.disjoint_singleton_right]
    exact ⟨fun h => hsA (Finset.mem_insert_of_mem h), hs⟩
  have hT : insert s A ∪ insert s' A' = (({s'} ∪ {s}) ∪ A) ∪ A' := by
    ext y
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h1 := lintegral_two (({s'} ∪ {s}) ∪ A) A' hd1 (fun p σ => singEps (σ s) (σ s') * cellVec A p σ) (cellVec A')
    (FewIn A) (FewIn A') (fun σ => (measurable_cellVec_label A σ).const_mul _) (measurable_cellVec_label A')
    (measurable_fewIn A) (measurable_fewIn A') (cellVec_congr A') (res_cell A' A') Ψ
  rw [hT]
  refine h1.trans (le_trans (lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_) (le_trans (le_of_eq
    (lintegral_cell_fixed A ({s'} ∪ {s}) hd2 (fun σ => singEps (σ s) (σ s')) Ψ))
      (ENNReal.ofReal_le_ofReal (partNorm_singEps s s' hne Ψ))))
  split_ifs
  · exact le_rfl
  · exact partNorm_nn _ _ _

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
  have f1 (S : Finset V) : Measurable fun q : Label V × Label V => cellVec S (q.1.1, insert s q.1.2) σ :=
    (measurable_cellFlip S s σ).comp measurable_fst
  have f2 (S : Finset V) : Measurable fun q : Label V × Label V => cellVec S (q.2.1, insert s' q.2.2) σ :=
    (measurable_cellFlip S s' σ).comp measurable_snd
  unfold singVec det2
  refine Measurable.add (Measurable.add ?_ ?_) ?_
  · exact (hst (((hd1 0).mul (hd2 1)).sub ((hd1 1).mul (hd2 0)))).mul ((c1 _).mul (c2 _))
  · exact (hst (((hp1 0).mul (hd2 1)).sub ((hp1 1).mul (hd2 0)))).mul ((f1 _).mul (c2 _))
  · exact (hst (((hd1 0).mul (hp2 1)).sub ((hd1 1).mul (hp2 0)))).mul ((c1 _).mul (f2 _))

omit [Fintype V] [DecidableEq V] in
theorem measurable_angle_two : Measurable fun q : Label V × Label V => angle (dirVec q.1.1) (dirVec q.2.1) := by
  change Measurable fun q : Label V × Label V =>
    (1 : ℝ) - ‖∑ k : Fin 2, star (dirVec q.1.1 k) * dirVec q.2.1 k‖ ^ 2
  refine measurable_const.sub (Measurable.pow_const (Measurable.norm ?_) 2)
  refine Finset.measurable_sum _ fun k _ => Measurable.mul ?_ ?_
  · exact Complex.continuous_conj.measurable.comp ((measurable_dirVec_label k).comp measurable_fst)
  · exact (measurable_dirVec_label k).comp measurable_snd

theorem singVec_bounded (A A' : Finset V) (s s' : V) :
    ∃ M : ℝ, ∀ (p p' : Label V) (σ : Cfg V), ‖singVec A A' s s' p p' σ‖ ≤ M := by
  obtain ⟨M1, h1, hM1⟩ := cellVec_bounded (insert s A)
  obtain ⟨M2, h2, hM2⟩ := cellVec_bounded (insert s' A')
  refine ⟨1 * (M1 * M2) + 1 * (M1 * M2) + 1 * (M1 * M2), fun p p' σ => ?_⟩
  obtain ⟨d1, d2, d3⟩ := det2_norm p.1 p'.1
  have hle : ‖ip (dirVec p.1) (dirVec p'.1)‖ ^ 2 + ‖det2 (dirVec p.1) (dirVec p'.1)‖ ^ 2 = 1 := by
    rw [add_comm]
    exact lagrange_dir p.1 p'.1
  have d0 : ‖det2 (dirVec p.1) (dirVec p'.1)‖ ≤ 1 := by
    nlinarith [norm_nonneg (det2 (dirVec p.1) (dirVec p'.1)), sq_nonneg ‖ip (dirVec p.1) (dirVec p'.1)‖]
  have hb (c : ℂ) (hc : ‖c‖ ≤ 1) (q q' : Label V) :
      ‖star c * (cellVec (insert s A) q σ * cellVec (insert s' A') q' σ)‖ ≤ 1 * (M1 * M2) := by
    rw [norm_mul, norm_mul, norm_star]
    exact mul_le_mul hc (mul_le_mul (hM1 q σ) (hM2 q' σ) (norm_nonneg _) h1) (by positivity) zero_le_one
  unfold singVec
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hb _ d0 _ _) (hb _ d2 _ _)))
    (hb _ d3 _ _))

theorem singVec_congr (A A' : Finset V) (s s' : V) (p p' : Label V) (σ τ : Cfg V)
    (h : ∀ y ∈ insert s A ∪ insert s' A', σ y = τ y) : singVec A A' s s' p p' σ = singVec A A' s s' p p' τ := by
  have h1 (q : Label V) : cellVec (insert s A) q σ = cellVec (insert s A) q τ :=
    cellVec_congr _ q σ τ fun y hy => h y (Finset.mem_union_left _ hy)
  have h2 (q : Label V) : cellVec (insert s' A') q σ = cellVec (insert s' A') q τ :=
    cellVec_congr _ q σ τ fun y hy => h y (Finset.mem_union_right _ hy)
  unfold singVec
  rw [h1, h1, h2, h2]

/-- The eight bounds together. -/
theorem singlet_arith (pE P P' N u a a' k : ℝ) (hP : 0 ≤ P) (hP' : 0 ≤ P') (hN : 0 ≤ N) (hpE : 0 ≤ pE) (hu : 0 ≤ u)
    (hu1 : u ≤ 1) (ha0 : 0 ≤ a) (ha0' : 0 ≤ a') (ha : a ≤ u) (ha' : a' ≤ u) (hk : 0 ≤ k) (hk1 : k ≤ 1) :
    8 * (4 * pE) + 8 * k * (200 * a * (P + N)) + 8 * (100 * a ^ 2 * (P + N)) + 8 * (100 * a' ^ 2 * (P' + N)) +
      8 * (100 * a * N) + 8 * (100 * a' ^ 2 * (P' + N)) + 8 * (100 * a ^ 2 * (P + N)) + 8 * (100 * a' * N) ≤
      6400 * (pE + (k + u) * ((P + P') * u) + N * u) := by
  have h1 : a ^ 2 ≤ u * u := by nlinarith
  have h1' : a' ^ 2 ≤ u * u := by nlinarith
  have hPN : 0 ≤ P + N := add_nonneg hP hN
  have hPN' : 0 ≤ P' + N := add_nonneg hP' hN
  have e1 : k * (a * (P + N)) ≤ k * (u * (P + N)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha hPN) hk
  have e2 : a ^ 2 * (P + N) ≤ u * u * (P + N) := mul_le_mul_of_nonneg_right h1 hPN
  have e3 : a' ^ 2 * (P' + N) ≤ u * u * (P' + N) := mul_le_mul_of_nonneg_right h1' hPN'
  have e4 : a * N ≤ u * N := mul_le_mul_of_nonneg_right ha hN
  have e5 : a' * N ≤ u * N := mul_le_mul_of_nonneg_right ha' hN
  have huN : 0 ≤ u * N := mul_nonneg hu hN
  have e6 : u * (u * N) ≤ u * N := mul_le_of_le_one_left huN hu1
  have e7 : k * (u * N) ≤ u * N := mul_le_of_le_one_left huN hk1
  have e8 : 0 ≤ k * (u * P) := mul_nonneg hk (mul_nonneg hu hP)
  have e9 : 0 ≤ k * (u * P') := mul_nonneg hk (mul_nonneg hu hP')
  have e10 : 0 ≤ u * (u * P) := mul_nonneg hu (mul_nonneg hu hP)
  have e11 : 0 ≤ u * (u * P') := mul_nonneg hu (mul_nonneg hu hP')
  nlinarith

open Classical in
/-- The estimate (6.2) of the rest, for two cells. -/
theorem singlet_two_cells : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (A A' : Finset V) (s s' : V) (m : ℕ)
    (κ : ℝ) (Ψ : Cfg V → ℂ), Disjoint (insert s A) (insert s' A') → s ∉ A → s' ∉ A' → 16 ≤ m → m ≤ A.card → m ≤ A'.card →
    0 < κ → κ ≤ 1 →
    Integrable (fun p : Label V × Label V => if p.1.2 ⊆ A ∧ p.2.2 ⊆ A' ∧ 8 * p.1.2.card ≤ A.card ∧ 8 * p.2.2.card ≤ A'.card ∧
        angle (dirVec p.1.1) (dirVec p.2.1) ≤ κ ^ 2 then
      partNorm (insert s A ∪ insert s' A') (singVec A A' s s' p.1 p.2) Ψ else 0) ((labelMeasure V).prod (labelMeasure V)) ∧
    ∫ p : Label V × Label V, (if p.1.2 ⊆ A ∧ p.2.2 ⊆ A' ∧ 8 * p.1.2.card ≤ A.card ∧ 8 * p.2.2.card ≤ A'.card ∧
        angle (dirVec p.1.1) (dirVec p.2.1) ≤ κ ^ 2 then
      partNorm (insert s A ∪ insert s' A') (singVec A A' s s' p.1 p.2) Ψ else 0) ∂(labelMeasure V).prod (labelMeasure V) ≤
      C * (HubbardDoping.Spin.pairE s s' Ψ + (κ ^ 2 + 1 / m) * ((∑ q ∈ A, HubbardDoping.Spin.pairE s q Ψ + ∑ q ∈ A', HubbardDoping.Spin.pairE s' q Ψ) / m) + sqn Ψ / m) := by
  classical
  refine ⟨6400, by norm_num, ?_⟩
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
  -- the eight parts
  let X : Fin 8 → Label V × Label V → Cfg V → ℂ := ![fun q => singPart A A' s s' q.1 q.2,
    fun q σ => flippedVec A s q.1 σ * flippedVec A' s' q.2 σ,
    fun q σ => errA A s q.1 σ * cellVec (insert s' A') q.2 σ,
    fun q σ => alignVec A s q.1 σ * errA A' s' q.2 σ,
    fun q σ => errF A s q.1 σ * cellVec (insert s' A') q.2 σ,
    fun q σ => flippedVec A s q.1 σ * errA A' s' q.2 σ,
    fun q σ => errA A s q.1 σ * cellVec (insert s' A') (q.2.1, insert s' q.2.2) σ,
    fun q σ => alignVec A s q.1 σ * errF A' s' q.2 σ]
  let cc : Fin 8 → ℝ := ![8, 8 * κ ^ 2, 8, 8, 8, 8, 8, 8]
  let E : Fin 8 → ℝ := ![4 * HubbardDoping.Spin.pairE s s' Ψ, 200 / (A.card : ℝ) * (P + sqn Ψ),
    100 / (A.card : ℝ) ^ 2 * (P + sqn Ψ), 100 / (A'.card : ℝ) ^ 2 * (P' + sqn Ψ), 100 / (A.card : ℝ) * sqn Ψ,
    100 / (A'.card : ℝ) ^ 2 * (P' + sqn Ψ), 100 / (A.card : ℝ) ^ 2 * (P + sqn Ψ), 100 / (A'.card : ℝ) * sqn Ψ]
  have m1 {F : Label V → Cfg V → ℂ} (hF : ∀ σ, Measurable fun p => F p σ) (σ : Cfg V) :
      Measurable fun q : Label V × Label V => F q.1 σ := (hF σ).comp measurable_fst
  have m2 {F : Label V → Cfg V → ℂ} (hF : ∀ σ, Measurable fun p => F p σ) (σ : Cfg V) :
      Measurable fun q : Label V × Label V => F q.2 σ := (hF σ).comp measurable_snd
  have hXm : ∀ i σ, Measurable fun q => X i q σ := by
    intro i σ
    fin_cases i
    · exact ((m1 (measurable_cellVec_label A) σ).const_mul _).mul (m2 (measurable_cellVec_label A') σ)
    · exact (m1 (measurable_flippedVec A s) σ).mul (m2 (measurable_flippedVec A' s') σ)
    · exact (m1 (measurable_errA A s) σ).mul (m2 (measurable_cellVec_label _) σ)
    · exact (m1 (measurable_alignVec A s) σ).mul (m2 (measurable_errA A' s') σ)
    · exact (m1 (measurable_errF A s) σ).mul (m2 (measurable_cellVec_label _) σ)
    · exact (m1 (measurable_flippedVec A s) σ).mul (m2 (measurable_errA A' s') σ)
    · exact (m1 (measurable_errA A s) σ).mul (m2 (measurable_cellFlip _ s') σ)
    · exact (m1 (measurable_alignVec A s) σ).mul (m2 (measurable_errF A' s') σ)
  have hφ : MeasurableSet {q : Label V × Label V | FewIn A q.1 ∧ FewIn A' q.2} :=
    ((measurable_fewIn A).preimage measurable_fst).inter ((measurable_fewIn A').preimage measurable_snd)
  let Y : Fin 8 → Label V × Label V → ℝ := fun i q => if FewIn A q.1 ∧ FewIn A' q.2 then partNorm T (X i q) Ψ else 0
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
    fin_cases i <;> first | exact (by norm_num : (0 : ℝ) ≤ 8) | exact (by positivity : (0 : ℝ) ≤ 8 * κ ^ 2)
  have hE0 : ∀ i, 0 ≤ E i := by
    intro i
    fin_cases i
    · exact mul_nonneg (by norm_num) hpE
    · exact mul_nonneg (by positivity) (add_nonneg hP hN)
    · exact mul_nonneg (by positivity) (add_nonneg hP hN)
    · exact mul_nonneg (by positivity) (add_nonneg hP' hN)
    · exact mul_nonneg (by positivity) hN
    · exact mul_nonneg (by positivity) (add_nonneg hP' hN)
    · exact mul_nonneg (by positivity) (add_nonneg hP hN)
    · exact mul_nonneg (by positivity) hN
  -- the first cell is measured, the label of the second one is integrated out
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
  have hYE : ∀ i, ∫⁻ q, ENNReal.ofReal (Y i q) ∂(labelMeasure V).prod (labelMeasure V) ≤ ENNReal.ofReal (E i) := by
    intro i
    fin_cases i
    · exact bound_singPart A A' s s' hd hs hs' Ψ
    · exact (b1 (flippedVec A s) (flippedVec A' s') (measurable_flippedVec A s) (measurable_flippedVec A' s')
        (flippedVec_congr A' s') (res_flipped A' s' hs')).trans (bound_flipped A s hs hA Ψ)
    · exact (b1 (errA A s) (cellVec (insert s' A')) (measurable_errA A s) (measurable_cellVec_label _)
        (cellVec_congr _) (res_cell A' _)).trans (bound_errA A s hs hA Ψ)
    · exact (b2 (alignVec A s) (errA A' s') (measurable_alignVec A s) (measurable_errA A' s')
        (alignVec_congr A s) (res_align A s hs)).trans (bound_errA A' s' hs' hA' Ψ)
    · exact (b1 (errF A s) (cellVec (insert s' A')) (measurable_errF A s) (measurable_cellVec_label _)
        (cellVec_congr _) (res_cell A' _)).trans (bound_errF A s hs hA Ψ)
    · exact (b2 (flippedVec A s) (errA A' s') (measurable_flippedVec A s) (measurable_errA A' s')
        (flippedVec_congr A s) (res_flipped A s hs)).trans (bound_errA A' s' hs' hA' Ψ)
    · exact (b1 (errA A s) (fun p => cellVec (insert s' A') (p.1, insert s' p.2)) (measurable_errA A s)
        (measurable_cellFlip _ s') (fun p => cellVec_congr _ _) (res_flip A' s' hs')).trans (bound_errA A s hs hA Ψ)
    · exact (b2 (alignVec A s) (errF A' s') (measurable_alignVec A s) (measurable_errF A' s')
        (alignVec_congr A s) (res_align A s hs)).trans (bound_errF A' s' hs' hA' Ψ)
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
      have hY (i : Fin 8) : Y i q = partNorm T (X i q) Ψ := ite_eq_left hq'
      rw [show f q = partNorm T (singVec A A' s s' q.1 q.2) Ψ from ite_eq_left hq, Fin.sum_univ_eight]
      simp only [hY]
      exact partNorm_singVec_le T A A' s s' q.1 q.2 κ hκ2 hq.2.2.2.2 Ψ
    · rw [show f q = 0 from ite_eq_right hq]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i) (hY0 i q)
  have hsing := measurable_singVec A A' s s'
  have hang := measurable_angle_two (V := V)
  have hcond : MeasurableSet {p : Label V × Label V | p.1.2 ⊆ A ∧ p.2.2 ⊆ A' ∧ 8 * p.1.2.card ≤ A.card ∧
      8 * p.2.2.card ≤ A'.card ∧ angle (dirVec p.1.1) (dirVec p.2.1) ≤ κ ^ 2} :=
    ((measurable_flips_label fun B => B ⊆ A).preimage measurable_fst).inter
      (((measurable_flips_label fun B => B ⊆ A').preimage measurable_snd).inter
        (((measurable_flips_label fun B => 8 * B.card ≤ A.card).preimage measurable_fst).inter
          (((measurable_flips_label fun B => 8 * B.card ≤ A'.card).preimage measurable_snd).inter
            (measurableSet_le hang measurable_const))))
  have hfm : Measurable f :=
    Measurable.ite hcond (measurable_partNorm_fun T (fun q : Label V × Label V => singVec A A' s s' q.1 q.2) hsing Ψ)
      measurable_const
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
  rw [Fin.sum_univ_eight]
  change 8 * (4 * HubbardDoping.Spin.pairE s s' Ψ) + 8 * κ ^ 2 * (200 / (A.card : ℝ) * (P + sqn Ψ)) +
    8 * (100 / (A.card : ℝ) ^ 2 * (P + sqn Ψ)) + 8 * (100 / (A'.card : ℝ) ^ 2 * (P' + sqn Ψ)) +
    8 * (100 / (A.card : ℝ) * sqn Ψ) + 8 * (100 / (A'.card : ℝ) ^ 2 * (P' + sqn Ψ)) +
    8 * (100 / (A.card : ℝ) ^ 2 * (P + sqn Ψ)) + 8 * (100 / (A'.card : ℝ) * sqn Ψ) ≤
    6400 * (HubbardDoping.Spin.pairE s s' Ψ + (κ ^ 2 + 1 / (m : ℝ)) * ((P + P') / (m : ℝ)) + sqn Ψ / (m : ℝ))
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hma : (m : ℝ) ≤ A.card := by exact_mod_cast hmA
  have hma' : (m : ℝ) ≤ A'.card := by exact_mod_cast hmA'
  have h := singlet_arith (HubbardDoping.Spin.pairE s s' Ψ) P P' (sqn Ψ) (1 / (m : ℝ)) (1 / (A.card : ℝ))
    (1 / (A'.card : ℝ)) (κ ^ 2) hP hP' hN hpE (by positivity) (by rw [div_le_one hm0]; exact hm1) (by positivity)
    (by positivity) (one_div_le_one_div_of_le hm0 hma) (one_div_le_one_div_of_le hm0 hma') (by positivity) hκ2
  refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
  · ring
  · ring

end TwoCells

end HubbardTexture
