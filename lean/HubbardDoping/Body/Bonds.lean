-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Body.Cells

/-! # Estimates for one bond and for one site (Propositions 4.1 and 4.2) -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Body

open scoped BigOperators ComplexConjugate Matrix
open MeasureTheory Classical HubbardDoping.Spin

section Auxiliary

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

private def cfgSwapEquiv (x y : V) : Cfg V ≃ Cfg V where
  toFun := swapCfg x y
  invFun := fun σ => σ ∘ (Equiv.swap x y).symm
  left_inv σ := by
    funext z
    exact congrArg σ ((Equiv.swap x y).apply_symm_apply z)
  right_inv σ := by
    funext z
    exact congrArg σ ((Equiv.swap x y).symm_apply_apply z)

private lemma sqn_swap (Ψ : Cfg V → ℂ) (x y : V) :
    sqn (fun σ => Ψ (swapCfg x y σ)) = sqn Ψ := by
  exact (cfgSwapEquiv x y).sum_comp (fun σ => ‖Ψ σ‖ ^ 2)

private lemma sqn_nonneg_aux (Ψ : Cfg V → ℂ) : 0 ≤ sqn Ψ := by
  unfold sqn
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma pairE_nonneg_aux (x y : V) (Ψ : Cfg V → ℂ) :
    0 ≤ pairE x y Ψ := by
  unfold pairE
  exact Finset.sum_nonneg fun _ _ =>
    div_nonneg (sq_nonneg _) (by norm_num)

private lemma ampl_sub_aux (cell : V → ι) (X : Finset V) (ω : ι → Label V)
    (Ψ Φ : Cfg V → ℂ) :
    ampl cell X ω (fun σ => Ψ σ - Φ σ) =
      ampl cell X ω Ψ - ampl cell X ω Φ := by
  simp only [ampl, mul_sub, Finset.sum_sub_distrib]

private lemma dummy_swap_insert (Y : Finset V) (x y : V) (hx : x ∉ Y)
    (Ψ : Cfg V → ℂ) (hΨ : Dummy (insert x Y) Ψ) :
    Dummy (insert y Y) (fun σ => Ψ (swapCfg x y σ)) := by
  intro σ hσ
  rcases hσ with ⟨z, hz, hσz⟩
  rcases Finset.mem_insert.mp hz with hzy | hzY
  · subst z
    apply hΨ (swapCfg x y σ)
    refine ⟨x, Finset.mem_insert_self _ _, ?_⟩
    simpa only [swapCfg, Function.comp_apply, Equiv.swap_apply_left] using hσz
  · by_cases hzy : z = y
    · subst z
      apply hΨ (swapCfg x y σ)
      refine ⟨x, Finset.mem_insert_self _ _, ?_⟩
      simpa only [swapCfg, Function.comp_apply, Equiv.swap_apply_left] using hσz
    · have hzx : z ≠ x := by
        intro h
        subst z
        exact hx hzY
      apply hΨ (swapCfg x y σ)
      refine ⟨z, Finset.mem_insert_of_mem hzY, ?_⟩
      simpa only [swapCfg, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hzx hzy] using hσz

private lemma swap_mem_iff_aux (B : Finset V) (x y z : V)
    (hx : x ∉ B) (hy : y ∉ B) :
    Equiv.swap x y z ∈ B ↔ z ∈ B := by
  by_cases hzx : z = x
  · subst z
    simp [hx, hy]
  · by_cases hzy : z = y
    · subst z
      simp [hx, hy]
    · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]

private lemma prodVec_swap_image_aux (A : Finset V) (χ : Fin 2 → ℂ)
    (B : Finset V) (x y : V) (hx : x ∉ B) (hy : y ∉ B) (σ : Cfg V) :
    prodVec (A.image (Equiv.swap x y)) χ B σ =
      prodVec A χ B (swapCfg x y σ) := by
  unfold prodVec
  rw [Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro z hz
    change flipVec χ B (Equiv.swap x y z) (σ (Equiv.swap x y z)) =
      flipVec χ B z (σ (Equiv.swap x y z))
    simp only [flipVec, swap_mem_iff_aux B x y z hx hy]
  · intro z hz w hw h
    exact (Equiv.swap x y).injective h

private lemma swap_twice_aux (x y z : V) :
    Equiv.swap x y (Equiv.swap x y z) = z := by
  by_cases hzx : z = x
  · subst z
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
  · by_cases hzy : z = y
    · subst z
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
    · simp only [Equiv.swap_apply_of_ne_of_ne hzx hzy]

private lemma siteOp_swap_aux (x y z : V) (m : Matrix (Fin 2) (Fin 2) ℂ)
    (σ τ : Cfg V) :
    siteOp (Equiv.swap x y z) m σ τ =
      siteOp z m (swapCfg x y σ) (swapCfg x y τ) := by
  have hcond :
      (∀ w, w ≠ Equiv.swap x y z → σ w = τ w) ↔
        (∀ w, w ≠ z → swapCfg x y σ w = swapCfg x y τ w) := by
    constructor
    · intro h w hw
      exact h (Equiv.swap x y w)
        (fun heq => hw ((Equiv.swap x y).injective heq))
    · intro h w hw
      have hne : Equiv.swap x y w ≠ z := by
        intro heq
        apply hw
        have hh := congrArg (Equiv.swap x y) heq
        simpa only [swap_twice_aux] using hh
      have hh := h (Equiv.swap x y w) hne
      simpa only [swapCfg, Function.comp_apply, swap_twice_aux] using hh
  change
    (if ∀ w, w ≠ Equiv.swap x y z → σ w = τ w then
      m (σ (Equiv.swap x y z)) (τ (Equiv.swap x y z)) else 0) =
    (if ∀ w, w ≠ z → swapCfg x y σ w = swapCfg x y τ w then
      m (swapCfg x y σ z) (swapCfg x y τ z) else 0)
  by_cases h : ∀ w, w ≠ z → swapCfg x y σ w = swapCfg x y τ w
  · rw [ite_eq_left (hcond.mpr h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun h' => h (hcond.mp h')), ite_eq_right h]

private lemma spinA_swap_image_aux (A : Finset V) (x y : V) (a : Fin 3)
    (σ τ : Cfg V) :
    spinA (A.image (Equiv.swap x y)) a σ τ =
      spinA A a (swapCfg x y σ) (swapCfg x y τ) := by
  simp only [spinA, Matrix.sum_apply]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro z hz
    exact siteOp_swap_aux x y z _ σ τ
  · intro z hz w hw h
    exact (Equiv.swap x y).injective h

private lemma totSq_swap_image_aux (A : Finset V) (x y : V)
    (σ τ : Cfg V) :
    totSq (A.image (Equiv.swap x y)) σ τ =
      totSq A (swapCfg x y σ) (swapCfg x y τ) := by
  simp only [totSq, Matrix.sum_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a ha
  simp_rw [spinA_swap_image_aux]
  exact (cfgSwapEquiv x y).sum_comp
    (fun ρ => spinA A a (swapCfg x y σ) ρ *
      spinA A a ρ (swapCfg x y τ))

/-- The exchange of two sites on the operators. -/
private def swapHom (x y : V) : Op V →⋆ₐ[ℝ] Op V where
  toFun M := fun σ τ => M (swapCfg x y σ) (swapCfg x y τ)
  map_one' := by
    funext σ τ
    simp only [Matrix.one_apply]
    by_cases h : σ = τ
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right fun h' : swapCfg x y σ = swapCfg x y τ => h ((cfgSwapEquiv x y).injective h')]
  map_mul' M N := by
    funext σ τ
    simp only [Matrix.mul_apply]
    exact ((cfgSwapEquiv x y).sum_comp fun ρ => M (swapCfg x y σ) ρ * N ρ (swapCfg x y τ)).symm
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    funext σ τ
    simp only [Matrix.algebraMap_matrix_apply]
    by_cases h : σ = τ
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right fun h' : swapCfg x y σ = swapCfg x y τ => h ((cfgSwapEquiv x y).injective h')]
  map_star' _ := rfl

private lemma specProj_swap_aux (M : Op V) (hM : IsSelfAdjoint M)
    (x y : V) (lam : ℝ) :
    specProj (fun σ τ => M (swapCfg x y σ) (swapCfg x y τ)) lam =
      fun σ τ => specProj M lam (swapCfg x y σ) (swapCfg x y τ) := by
  have hM' : IsSelfAdjoint (swapHom x y M) := hM.map (swapHom x y)
  have hc : Continuous (swapHom (V := V) x y) :=
    continuous_matrix fun σ τ => continuous_id.matrix_elem (swapCfg x y σ) (swapCfg x y τ)
  exact (StarAlgHom.map_cfc (swapHom x y) (fun t : ℝ => if t = lam then (1 : ℝ) else 0) M
    (Matrix.finite_real_spectrum.continuousOn _) hc hM hM').symm

private lemma spinProj_swap_image_aux (A : Finset V) (x y : V) (k : ℕ)
    (σ τ : Cfg V) :
    spinProj (A.image (Equiv.swap x y)) k σ τ =
      spinProj A k (swapCfg x y σ) (swapCfg x y τ) := by
  have hM :
      totSq (A.image (Equiv.swap x y)) =
        fun σ τ => totSq A (swapCfg x y σ) (swapCfg x y τ) := by
    funext σ τ
    exact totSq_swap_image_aux A x y σ τ
  unfold spinProj
  rw [hM]
  exact congrFun
    (congrFun
      (specProj_swap_aux (totSq A) (totSq_isSelfAdjoint A) x y
        ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1))) σ) τ

private lemma cellVec_swap_image_aux (A : Finset V) (x y : V)
    (p : Label V) (hx : x ∉ p.2) (hy : y ∉ p.2) (σ : Cfg V) :
    cellVec (A.image (Equiv.swap x y)) p σ =
      cellVec A p (swapCfg x y σ) := by
  have hfix (z : V) (hz : z ∈ p.2) : Equiv.swap x y z = z := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      subst z
      exact hx hz
    · intro h
      subst z
      exact hy hz
  have hsub : p.2 ⊆ A.image (Equiv.swap x y) ↔ p.2 ⊆ A := by
    constructor
    · intro h z hz
      rcases Finset.mem_image.mp (h hz) with ⟨w, hw, hwz⟩
      have hwz' : w = z :=
        (Equiv.swap x y).injective (hwz.trans (hfix z hz).symm)
      simpa only [hwz'] using hw
    · intro h z hz
      exact Finset.mem_image.mpr ⟨z, h hz, hfix z hz⟩
  have hcard : (A.image (Equiv.swap x y)).card = A.card :=
    Finset.card_image_of_injective A (Equiv.swap x y).injective
  simp only [cellVec, hsub, hcard]
  by_cases h : p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card
  · simp only [ite_eq_left h, Pi.smul_apply, smul_eq_mul]
    congr 1
    change
      (∑ τ : Cfg V,
        spinProj (A.image (Equiv.swap x y)) (A.card - 2 * p.2.card) σ τ *
          prodVec (A.image (Equiv.swap x y)) (dirVec p.1) p.2 τ) =
      ∑ τ : Cfg V,
        spinProj A (A.card - 2 * p.2.card) (swapCfg x y σ) τ *
          prodVec A (dirVec p.1) p.2 τ
    calc
      _ = ∑ τ : Cfg V,
          spinProj A (A.card - 2 * p.2.card)
              (swapCfg x y σ) (swapCfg x y τ) *
            prodVec A (dirVec p.1) p.2 (swapCfg x y τ) := by
        apply Finset.sum_congr rfl
        intro τ hτ
        rw [spinProj_swap_image_aux,
          prodVec_swap_image_aux A (dirVec p.1) p.2 x y hx hy τ]
      _ = _ := (cfgSwapEquiv x y).sum_comp
        (fun τ => spinProj A (A.card - 2 * p.2.card) (swapCfg x y σ) τ *
          prodVec A (dirVec p.1) p.2 τ)
  · simp only [ite_eq_right h, Pi.zero_apply]

private lemma cellSites_swap_image_aux
    (cell : V → ι) (Y : Finset V) (x y : V)
    (hcell : cell x = cell y) (hx : x ∉ Y) (hy : y ∉ Y) (i : ι) :
    cellSites cell (insert y Y) i =
      (cellSites cell (insert x Y) i).image (Equiv.swap x y) := by
  have hinv (z : V) : Equiv.swap x y (Equiv.swap x y z) = z := by
    by_cases hzx : z = x
    · subst z
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
    · by_cases hzy : z = y
      · subst z
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      · simp only [Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have hmem (z : V) :
      Equiv.swap x y z ∈ cellSites cell (insert x Y) i ↔
        z ∈ cellSites cell (insert y Y) i := by
    by_cases hzx : z = x
    · subst z
      simp [cellSites, hcell, hx, hy, eq_comm]
    · by_cases hzy : z = y
      · subst z
        simp [cellSites]
      · simp [cellSites, Equiv.swap_apply_of_ne_of_ne hzx hzy, hzx, hzy]
  ext z
  constructor
  · intro hz
    exact Finset.mem_image.mpr
      ⟨Equiv.swap x y z, (hmem z).mpr hz, hinv z⟩
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    exact (hmem (Equiv.swap x y w)).mp (by simpa only [hinv] using hw)

private lemma cellVec_swap_same_cell
    (cell : V → ι) (Y : Finset V) (x y : V)
    (hcell : cell x = cell y) (hx : x ∉ Y) (hy : y ∉ Y)
    (ω : ι → Label V)
    (hBx : x ∉ (ω (cell x)).2) (hBy : y ∉ (ω (cell x)).2)
    (i : ι) (σ : Cfg V) :
    cellVec (cellSites cell (insert y Y) i) (ω i) σ =
      cellVec (cellSites cell (insert x Y) i) (ω i) (swapCfg x y σ) := by
  by_cases hB : x ∉ (ω i).2 ∧ y ∉ (ω i).2
  · rw [cellSites_swap_image_aux cell Y x y hcell hx hy i]
    exact cellVec_swap_image_aux
      (cellSites cell (insert x Y) i) x y (ω i) hB.1 hB.2 σ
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
    simp [cellVec, hsub]

private lemma ampl_swap_same_cell
    (cell : V → ι) (Y : Finset V) (x y : V)
    (hcell : cell x = cell y) (hx : x ∉ Y) (hy : y ∉ Y)
    (ω : ι → Label V)
    (hBx : x ∉ (ω (cell x)).2) (hBy : y ∉ (ω (cell x)).2)
    (Ψ : Cfg V → ℂ) :
    ampl cell (insert y Y) ω (fun σ => Ψ (swapCfg x y σ)) =
      ampl cell (insert x Y) ω Ψ := by
  unfold ampl
  simp_rw [cellVec_swap_same_cell cell Y x y hcell hx hy ω hBx hBy]
  exact (cfgSwapEquiv x y).sum_comp
    (fun σ => conj (∏ i, cellVec (cellSites cell (insert x Y) i) (ω i) σ) * Ψ σ)

/-! ### `cellVec` depends on the spins in `A` only, is measurable in the label and bounded

These lemmas (up to `cellVec_uniform_bound`) are private in the proof of `Body/Labels.lean`, so they are repeated here. -/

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
      rw [ite_eq_left he]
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
      exact ite_eq_left hp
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

private lemma measurable_const_condition {α : Type*} [MeasurableSpace α] (P : Prop) :
    MeasurableSet {z : α | P} := by
  by_cases h : P <;> simp [h]

private lemma measurable_label_set (i : ι) (P : Finset V → Prop) :
    MeasurableSet {ω : ι → Label V | P (ω i).2} := by
  have hP : MeasurableSet {B : Finset V | P B} := by
    trivial
  exact hP.preimage (measurable_snd.comp (measurable_pi_apply i))

private lemma measurable_angle_labels (i j : ι) :
    Measurable (fun ω : ι → Label V =>
      angle (dirVec (ω i).1) (dirVec (ω j).1)) := by
  have hi : Measurable (fun ω : ι → Label V => dirVec (ω i).1) :=
    measurable_dirVec.comp (measurable_fst.comp (measurable_pi_apply i))
  have hj : Measurable (fun ω : ι → Label V => dirVec (ω j).1) :=
    measurable_dirVec.comp (measurable_fst.comp (measurable_pi_apply j))
  change Measurable (fun ω : ι → Label V =>
    (1 : ℝ) - ‖∑ k : Fin 2, star (dirVec (ω i).1 k) * dirVec (ω j).1 k‖ ^ 2)
  fun_prop

private lemma restricted_ampl_integral
    (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ) (hΨ : Dummy X Ψ)
    (P : (ι → Label V) → Prop) [DecidablePred P] (hP : MeasurableSet {ω | P ω}) :
    Integrable (fun ω => if P ω then ‖ampl cell X ω Ψ‖ ^ 2 else 0)
      (allMeasure V ι) ∧
    ∫ ω, (if P ω then ‖ampl cell X ω Ψ‖ ^ 2 else 0) ∂allMeasure V ι ≤ sqn Ψ := by
  have ha := integral_ampl cell X Ψ hΨ
  have heq :
      (fun ω => if P ω then ‖ampl cell X ω Ψ‖ ^ 2 else 0) =
        {ω | P ω}.indicator (fun ω => ‖ampl cell X ω Ψ‖ ^ 2) := by
    funext ω
    by_cases h : P ω <;> simp [Set.indicator, h]
  have hi :
      Integrable (fun ω => if P ω then ‖ampl cell X ω Ψ‖ ^ 2 else 0)
        (allMeasure V ι) := by
    rw [heq]
    exact ha.1.indicator hP
  refine ⟨hi, ?_⟩
  calc
    ∫ ω, (if P ω then ‖ampl cell X ω Ψ‖ ^ 2 else 0) ∂allMeasure V ι
        ≤ ∫ ω, ‖ampl cell X ω Ψ‖ ^ 2 ∂allMeasure V ι := by
          apply integral_mono hi ha.1
          intro ω
          change (if P ω then ‖ampl cell X ω Ψ‖ ^ 2 else 0) ≤
            ‖ampl cell X ω Ψ‖ ^ 2
          by_cases h : P ω
          · simp only [ite_eq_left h]
            exact le_rfl
          · rw [ite_eq_right h]
            exact sq_nonneg _
    _ = sqn Ψ := ha.2

/-! ### Two cells -/

private lemma meas_and {α : Type*} [MeasurableSpace α] {P Q : α → Prop}
    (hP : MeasurableSet {z | P z}) (hQ : MeasurableSet {z | Q z}) :
    MeasurableSet {z | P z ∧ Q z} := hP.inter hQ

private lemma ite_sq_nonneg (P : Prop) [Decidable P] (a : ℝ) (ha : 0 ≤ a) : 0 ≤ if P then a else 0 := by
  split_ifs
  · exact ha
  · exact le_rfl

private lemma cellVec_zero_of_not_subset (A : Finset V) (p : Label V) (h : ¬p.2 ⊆ A) (σ : Cfg V) :
    cellVec A p σ = 0 := by
  simp [cellVec, h]

private lemma cellVec_swap_off (S : Finset V) (p : Label V) (x y : V) (hx : x ∉ S) (hy : y ∉ S) (σ : Cfg V) :
    cellVec S p (swapCfg x y σ) = cellVec S p σ := by
  apply cellVec_agrees
  intro z hz
  have hzx : z ≠ x := fun h => hx (h ▸ hz)
  have hzy : z ≠ y := fun h => hy (h ▸ hz)
  simp only [swapCfg, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy]

private lemma ampl_zero_of_not_subset (cell : V → ι) (X : Finset V) (ω : ι → Label V) (Ψ : Cfg V → ℂ) (i : ι)
    (h : ¬(ω i).2 ⊆ cellSites cell X i) : ampl cell X ω Ψ = 0 := by
  unfold ampl
  apply Finset.sum_eq_zero
  intro σ _
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (cellVec_zero_of_not_subset _ _ h σ), map_zero, zero_mul]

private lemma ampl_split_two (cell : V → ι) (X : Finset V) (ω : ι → Label V) (Ψ : Cfg V → ℂ) (i i' : ι)
    (h : i ≠ i') :
    ampl cell X ω Ψ = ∑ σ : Cfg V, conj ((cellVec (cellSites cell X i) (ω i) σ *
      cellVec (cellSites cell X i') (ω i') σ) *
        ∏ k ∈ (Finset.univ.erase i).erase i', cellVec (cellSites cell X k) (ω k) σ) * Ψ σ := by
  unfold ampl
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_prod_erase Finset.univ (fun k => cellVec (cellSites cell X k) (ω k) σ) (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => cellVec (cellSites cell X k) (ω k) σ)
      (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ i'⟩), mul_assoc]

private lemma cellSites_insert_own (cell : V → ι) (Y : Finset V) (x y : V) (hc : cell x ≠ cell y) (hx : x ∉ Y) :
    cellSites cell (insert y Y) (cell x) = insert x (cellSites cell (insert x Y) (cell x)) := by
  ext z
  simp only [cellSites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hz : z = x
    · exact Or.inl hz
    · exact Or.inr ⟨h1, hz, h3⟩
  · rintro (rfl | ⟨h1, h2, h3⟩)
    · exact ⟨rfl, fun h => hc (h ▸ rfl), hx⟩
    · exact ⟨h1, fun h => hc (by rw [← h1, h]), h3⟩

private lemma cellSites_insert_other (cell : V → ι) (Y : Finset V) (x y : V) (k : ι) (hx : cell x ≠ k)
    (hy : cell y ≠ k) : cellSites cell (insert y Y) k = cellSites cell (insert x Y) k := by
  ext z
  simp only [cellSites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun h => hx (by rw [← h1, h]), h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun h => hy (by rw [← h1, h]), h3⟩

private lemma not_mem_cellSites_self (cell : V → ι) (Y : Finset V) (x : V) (k : ι) :
    x ∉ cellSites cell (insert x Y) k := by
  simp [cellSites]

private lemma not_mem_cellSites_ne (cell : V → ι) (X : Finset V) (x : V) (k : ι) (h : cell x ≠ k) :
    x ∉ cellSites cell X k := by
  simp [cellSites, h]

/-- The amplitude after a hop from `x` to `y`, written with the configurations before the hop. -/
private lemma ampl_hop (cell : V → ι) (Y : Finset V) (x y : V) (hc : cell x ≠ cell y) (hx : x ∉ Y)
    (ω : ι → Label V) (hBx : x ∉ (ω (cell x)).2) (hBy : y ∉ (ω (cell x)).2) (Ψ : Cfg V → ℂ) :
    ampl cell (insert y Y) ω (fun σ => Ψ (swapCfg x y σ)) =
      ∑ σ : Cfg V, conj ((cellVec (insert y (cellSites cell (insert x Y) (cell x))) (ω (cell x)) σ *
        cellVec (cellSites cell (insert y Y) (cell y)) (ω (cell y)) σ) *
          ∏ k ∈ (Finset.univ.erase (cell x)).erase (cell y), cellVec (cellSites cell (insert x Y) k) (ω k) σ) *
            Ψ σ := by
  rw [ampl_split_two cell (insert y Y) ω _ (cell x) (cell y) hc]
  refine Eq.trans ?_ ((cfgSwapEquiv x y).sum_comp (fun σ =>
    conj ((cellVec (insert y (cellSites cell (insert x Y) (cell x))) (ω (cell x)) σ *
        cellVec (cellSites cell (insert y Y) (cell y)) (ω (cell y)) σ) *
          ∏ k ∈ (Finset.univ.erase (cell x)).erase (cell y), cellVec (cellSites cell (insert x Y) k) (ω k) σ) *
            Ψ σ))
  apply Finset.sum_congr rfl
  intro σ _
  change _ = conj ((cellVec (insert y (cellSites cell (insert x Y) (cell x))) (ω (cell x)) (swapCfg x y σ) *
        cellVec (cellSites cell (insert y Y) (cell y)) (ω (cell y)) (swapCfg x y σ)) *
          ∏ k ∈ (Finset.univ.erase (cell x)).erase (cell y),
            cellVec (cellSites cell (insert x Y) k) (ω k) (swapCfg x y σ)) * Ψ (swapCfg x y σ)
  have hxA : x ∉ cellSites cell (insert x Y) (cell x) := not_mem_cellSites_self cell Y x _
  have hyA : y ∉ cellSites cell (insert x Y) (cell x) := not_mem_cellSites_ne cell _ y _ hc.symm
  have himg : (insert y (cellSites cell (insert x Y) (cell x))).image (Equiv.swap x y) =
      cellSites cell (insert y Y) (cell x) := by
    rw [cellSites_insert_own cell Y x y hc hx, Finset.image_insert, Equiv.swap_apply_right]
    congr 1
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      rwa [swap_mem_iff_aux _ x y w hxA hyA]
    · intro hz
      exact Finset.mem_image.mpr ⟨Equiv.swap x y z, (swap_mem_iff_aux _ x y z hxA hyA).mpr hz, swap_twice_aux x y z⟩
  have h1 : cellVec (insert y (cellSites cell (insert x Y) (cell x))) (ω (cell x)) (swapCfg x y σ) =
      cellVec (cellSites cell (insert y Y) (cell x)) (ω (cell x)) σ := by
    rw [← himg]
    exact (cellVec_swap_image_aux _ x y (ω (cell x)) hBx hBy σ).symm
  have h2 : cellVec (cellSites cell (insert y Y) (cell y)) (ω (cell y)) (swapCfg x y σ) =
      cellVec (cellSites cell (insert y Y) (cell y)) (ω (cell y)) σ :=
    cellVec_swap_off _ _ x y (not_mem_cellSites_ne cell _ x _ hc) (not_mem_cellSites_self cell Y y _) σ
  have h3 : ∏ k ∈ (Finset.univ.erase (cell x)).erase (cell y),
        cellVec (cellSites cell (insert x Y) k) (ω k) (swapCfg x y σ) =
      ∏ k ∈ (Finset.univ.erase (cell x)).erase (cell y), cellVec (cellSites cell (insert y Y) k) (ω k) σ := by
    apply Finset.prod_congr rfl
    intro k hk
    have hky : cell y ≠ k := fun h => (Finset.mem_erase.mp hk).1 h.symm
    have hkx : cell x ≠ k := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 h.symm
    rw [cellSites_insert_other cell Y x y k hkx hky]
    exact cellVec_swap_off _ _ x y (not_mem_cellSites_ne cell _ x _ hkx) (not_mem_cellSites_ne cell _ y _ hky) σ
  rw [h1, h2, h3]

private lemma ampl_hop_error (cell : V → ι) (Y : Finset V) (x y : V) (hc : cell x ≠ cell y) (hx : x ∉ Y)
    (hy : y ∉ Y) (ω : ι → Label V) (hBx : x ∉ (ω (cell x)).2) (hBy : y ∉ (ω (cell x)).2) (Ψ : Cfg V → ℂ) :
    ampl cell (insert y Y) ω (fun σ => Ψ (swapCfg x y σ)) -
        wallPhase (dirVec (ω (cell x)).1) (dirVec (ω (cell y)).1) * ampl cell (insert x Y) ω Ψ =
      ∑ σ : Cfg V, conj (wallVec (cellSites cell (insert x Y) (cell x)) (cellSites cell (insert y Y) (cell y)) y
        (ω (cell x)) (ω (cell y)) σ *
          ∏ k ∈ (Finset.univ.erase (cell x)).erase (cell y), cellVec (cellSites cell (insert x Y) k) (ω k) σ) *
            Ψ σ := by
  rw [ampl_hop cell Y x y hc hx ω hBx hBy Ψ, ampl_split_two cell (insert x Y) ω Ψ (cell x) (cell y) hc,
    cellSites_insert_own cell Y y x hc.symm hy, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [wallVec, map_mul, map_sub, Complex.conj_conj]
  ring

/-- The condition in `wall_error`. -/
private def wallCond (A A' : Finset V) (κ : ℝ) (p p' : Label V) : Prop :=
  p.2 ⊆ A ∧ p'.2 ⊆ A' ∧ 4 * p.2.card ≤ A.card ∧ 4 * p'.2.card ≤ A'.card ∧
    angle (dirVec p.1) (dirVec p'.1) ≤ κ ^ 2

private lemma norm_add_sq_le_two (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  have h0 := norm_nonneg (a + b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]

private lemma wall_pointwise (cell : V → ι) (Y : Finset V) (x y : V) (hc : cell x ≠ cell y) (hx : x ∉ Y)
    (hy : y ∉ Y) (κ : ℝ) (ω : ι → Label V) (hBx : x ∉ (ω (cell x)).2) (hBy : y ∉ (ω (cell y)).2)
    (hb : 4 * (ω (cell x)).2.card ≤ (cellSites cell (insert x Y) (cell x)).card)
    (hb' : 4 * (ω (cell y)).2.card ≤ (cellSites cell (insert y Y) (cell y)).card)
    (ha : angle (dirVec (ω (cell x)).1) (dirVec (ω (cell y)).1) ≤ κ ^ 2) (Ψ Φ : Cfg V → ℂ) :
    ‖ampl cell (insert y Y) ω Φ -
        wallPhase (dirVec (ω (cell x)).1) (dirVec (ω (cell y)).1) * ampl cell (insert x Y) ω Ψ‖ ^ 2 ≤
      2 * ‖ampl cell (insert y Y) ω (fun σ => Φ σ - Ψ (swapCfg x y σ))‖ ^ 2 +
        2 * (if wallCond (cellSites cell (insert x Y) (cell x)) (cellSites cell (insert y Y) (cell y)) κ
            (ω (cell x)) (ω (cell y)) then
          ‖∑ σ : Cfg V, conj (wallVec (cellSites cell (insert x Y) (cell x)) (cellSites cell (insert y Y) (cell y)) y
            (ω (cell x)) (ω (cell y)) σ *
              ∏ k ∈ (Finset.univ.erase (cell x)).erase (cell y), cellVec (cellSites cell (insert x Y) k) (ω k) σ) *
                Ψ σ‖ ^ 2 else 0) := by
  by_cases h1 : (ω (cell x)).2 ⊆ cellSites cell (insert x Y) (cell x)
  · by_cases h2 : (ω (cell y)).2 ⊆ cellSites cell (insert y Y) (cell y)
    · have hyB : y ∉ (ω (cell x)).2 := fun h => not_mem_cellSites_ne cell _ y _ hc.symm (h1 h)
      rw [ite_eq_left ⟨h1, h2, hb, hb', ha⟩, ← ampl_hop_error cell Y x y hc hx hy ω hBx hyB Ψ]
      have hs := ampl_sub_aux cell (insert y Y) ω Φ (fun σ => Ψ (swapCfg x y σ))
      have he : ampl cell (insert y Y) ω Φ -
          wallPhase (dirVec (ω (cell x)).1) (dirVec (ω (cell y)).1) * ampl cell (insert x Y) ω Ψ =
          ampl cell (insert y Y) ω (fun σ => Φ σ - Ψ (swapCfg x y σ)) +
            (ampl cell (insert y Y) ω (fun σ => Ψ (swapCfg x y σ)) -
              wallPhase (dirVec (ω (cell x)).1) (dirVec (ω (cell y)).1) * ampl cell (insert x Y) ω Ψ) := by
        rw [hs]
        ring
      rw [he]
      exact norm_add_sq_le_two _ _
    · have h0 : ampl cell (insert y Y) ω Φ = 0 := ampl_zero_of_not_subset cell _ ω Φ (cell y) h2
      have h0' : ampl cell (insert x Y) ω Ψ = 0 := by
        apply ampl_zero_of_not_subset cell _ ω Ψ (cell y)
        rw [cellSites_insert_own cell Y y x hc.symm hy]
        intro h
        exact h2 fun z hz => (Finset.mem_insert.mp (h hz)).resolve_left fun e => hBy (e ▸ hz)
      rw [h0, h0', mul_zero, sub_zero, norm_zero, zero_pow two_ne_zero]
      exact add_nonneg (by positivity) (mul_nonneg zero_le_two (ite_sq_nonneg _ _ (sq_nonneg _)))
  · have h0' : ampl cell (insert x Y) ω Ψ = 0 := ampl_zero_of_not_subset cell _ ω Ψ (cell x) h1
    have h0 : ampl cell (insert y Y) ω Φ = 0 := by
      apply ampl_zero_of_not_subset cell _ ω Φ (cell x)
      rw [cellSites_insert_own cell Y x y hc hx]
      intro h
      exact h1 fun z hz => (Finset.mem_insert.mp (h hz)).resolve_left fun e => hBx (e ▸ hz)
    rw [h0, h0', mul_zero, sub_zero, norm_zero, zero_pow two_ne_zero]
    exact add_nonneg (by positivity) (mul_nonneg zero_le_two (ite_sq_nonneg _ _ (sq_nonneg _)))

/-! ### Measurability -/

private lemma measurable_ampl (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ) :
    Measurable fun ω : ι → Label V => ampl cell X ω Ψ := by
  unfold ampl
  refine Finset.measurable_sum _ fun σ _ => Measurable.mul ?_ measurable_const
  refine Complex.continuous_conj.measurable.comp ?_
  exact Finset.measurable_prod _ fun i _ => (measurable_cellVec_entry _ σ).comp (measurable_pi_apply i)

private lemma measurable_wallPhase :
    Measurable fun p : Label V × Label V => wallPhase (dirVec p.1.1) (dirVec p.2.1) := by
  have hd (k : Fin 2) : Measurable fun z : Dir => dirVec z k := (measurable_pi_apply k).comp measurable_dirVec
  have hip : Measurable fun p : Label V × Label V => ip (dirVec p.1.1) (dirVec p.2.1) := by
    change Measurable fun p : Label V × Label V => ∑ k : Fin 2, conj (dirVec p.1.1 k) * dirVec p.2.1 k
    refine Finset.measurable_sum _ fun k _ => Measurable.mul ?_ ?_
    · exact Complex.continuous_conj.measurable.comp ((hd k).comp (measurable_fst.comp measurable_fst))
    · exact (hd k).comp (measurable_fst.comp measurable_snd)
  unfold wallPhase
  exact Measurable.ite (hip (measurableSet_singleton 0)) measurable_const
    (hip.div (Complex.measurable_ofReal.comp hip.norm))

private lemma norm_wallPhase_le (χ χ' : Fin 2 → ℂ) : ‖wallPhase χ χ'‖ ≤ 1 := by
  unfold wallPhase
  split_ifs with h
  · simp
  · have hn : ‖ip χ χ'‖ ≠ 0 := norm_ne_zero_iff.mpr h
    rw [norm_div, Complex.norm_real, norm_norm, div_self hn]

private lemma measurable_wallVec (A A' : Finset V) (s : V) (σ : Cfg V) :
    Measurable fun p : Label V × Label V => wallVec A A' s p.1 p.2 σ := by
  have h1 (S : Finset V) : Measurable fun p : Label V × Label V => cellVec S p.1 σ :=
    (measurable_cellVec_entry S σ).comp measurable_fst
  have h2 (S : Finset V) : Measurable fun p : Label V × Label V => cellVec S p.2 σ :=
    (measurable_cellVec_entry S σ).comp measurable_snd
  unfold wallVec
  exact ((h1 _).mul (h2 _)).sub
    ((Complex.continuous_conj.measurable.comp measurable_wallPhase).mul ((h1 _).mul (h2 _)))

private lemma bounded_wallVec (A A' : Finset V) (s : V) :
    ∃ M : ℝ, ∀ (p p' : Label V) (σ : Cfg V), ‖wallVec A A' s p p' σ‖ ≤ M := by
  obtain ⟨M1, h1, hM1⟩ := cellVec_uniform_bound (insert s A)
  obtain ⟨M2, h2, hM2⟩ := cellVec_uniform_bound A'
  obtain ⟨M3, h3, hM3⟩ := cellVec_uniform_bound A
  obtain ⟨M4, h4, hM4⟩ := cellVec_uniform_bound (insert s A')
  refine ⟨M1 * M2 + 1 * (M3 * M4), fun p p' σ => ?_⟩
  unfold wallVec
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (hM1 p σ) (hM2 p' σ) (norm_nonneg _) h1
  · rw [norm_mul, norm_mul, RCLike.norm_conj]
    exact mul_le_mul (norm_wallPhase_le _ _)
      (mul_le_mul (hM3 p σ) (hM4 p' σ) (norm_nonneg _) h3) (by positivity) zero_le_one

private lemma wallVec_agrees (A A' : Finset V) (s : V) (p p' : Label V) (σ τ : Cfg V)
    (h : ∀ y ∈ insert s (A ∪ A'), σ y = τ y) : wallVec A A' s p p' σ = wallVec A A' s p p' τ := by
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
  unfold wallVec
  rw [cellVec_agrees _ p σ τ hsA, cellVec_agrees _ p' σ τ hA', cellVec_agrees _ p σ τ hA,
    cellVec_agrees _ p' σ τ hsA']

private lemma measurable_fst_set (P : Finset V → Prop) : MeasurableSet {p : Label V × Label V | P p.1.2} :=
  (show MeasurableSet {B : Finset V | P B} from by trivial).preimage (measurable_snd.comp measurable_fst)

private lemma measurable_snd_set (P : Finset V → Prop) : MeasurableSet {p : Label V × Label V | P p.2.2} :=
  (show MeasurableSet {B : Finset V | P B} from by trivial).preimage (measurable_snd.comp measurable_snd)

private lemma measurable_angle_pair :
    Measurable fun p : Label V × Label V => angle (dirVec p.1.1) (dirVec p.2.1) := by
  have hd (k : Fin 2) : Measurable fun z : Dir => dirVec z k := (measurable_pi_apply k).comp measurable_dirVec
  change Measurable fun p : Label V × Label V =>
    (1 : ℝ) - ‖∑ k : Fin 2, conj (dirVec p.1.1 k) * dirVec p.2.1 k‖ ^ 2
  refine measurable_const.sub (Measurable.pow_const (Measurable.norm ?_) 2)
  refine Finset.measurable_sum _ fun k _ => Measurable.mul ?_ ?_
  · exact Complex.continuous_conj.measurable.comp ((hd k).comp (measurable_fst.comp measurable_fst))
  · exact (hd k).comp (measurable_fst.comp measurable_snd)

private lemma measurable_wallCond (A A' : Finset V) (κ : ℝ) :
    MeasurableSet {p : Label V × Label V | wallCond A A' κ p.1 p.2} := by
  unfold wallCond
  exact meas_and (measurable_fst_set fun B => B ⊆ A) (meas_and (measurable_snd_set fun B => B ⊆ A')
    (meas_and (measurable_fst_set fun B => 4 * B.card ≤ A.card)
      (meas_and (measurable_snd_set fun B => 4 * B.card ≤ A'.card)
        (measurableSet_le measurable_angle_pair measurable_const))))

/-! ### Integrals over the labels -/

private lemma measurable_pair_apply (f : Label V × Label V → ℂ) (hf : Measurable f) (i j : ι) :
    Measurable fun ω : ι → Label V => f (ω i, ω j) :=
  hf.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

private lemma measurable_ite_sq {Ω : Type*} [MeasurableSpace Ω] (W : Ω → Prop) [DecidablePred W]
    (hW : MeasurableSet {ω | W ω}) (a b c : Ω → ℂ) (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable fun ω => if W ω then ‖a ω - b ω * c ω‖ ^ 2 else 0 :=
  Measurable.ite hW ((ha.sub (hb.mul hc)).norm.pow_const 2) measurable_const

private lemma dominated_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f h r : Ω → ℝ)
    (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hh : Integrable h μ) (hr : Integrable r μ)
    (hle : ∀ ω, f ω ≤ 2 * h ω + 2 * r ω) (a b : ℝ) (ha : ∫ ω, h ω ∂μ = a) (hb : ∫ ω, r ω ∂μ ≤ b) :
    Integrable f μ ∧ ∫ ω, f ω ∂μ ≤ 2 * a + 2 * b := by
  have hdom : Integrable (fun ω => 2 * h ω + 2 * r ω) μ := (hh.const_mul 2).add (hr.const_mul 2)
  have hint : Integrable f μ := hdom.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (hf0 ω)]
    exact hle ω)
  refine ⟨hint, (integral_mono hint hdom hle).trans ?_⟩
  rw [integral_add (hh.const_mul 2) (hr.const_mul 2), integral_const_mul, integral_const_mul, ha]
  linarith

private lemma wall_integral (cell : V → ι) (Y : Finset V) (x y : V) (hc : cell x ≠ cell y) (hx : x ∉ Y)
    (hy : y ∉ Y) (κ : ℝ) (Ψ Φ : Cfg V → ℂ) (hΨ : Dummy (insert x Y) Ψ) (hΦ : Dummy (insert y Y) Φ)
    (W : (ι → Label V) → Prop) [DecidablePred W] (hW : MeasurableSet {ω | W ω})
    (hWi : ∀ ω, W ω → x ∉ (ω (cell x)).2 ∧ y ∉ (ω (cell y)).2 ∧
      4 * (ω (cell x)).2.card ≤ (cellSites cell (insert x Y) (cell x)).card ∧
      4 * (ω (cell y)).2.card ≤ (cellSites cell (insert y Y) (cell y)).card ∧
      angle (dirVec (ω (cell x)).1) (dirVec (ω (cell y)).1) ≤ κ ^ 2) (E : ℝ)
    (hE : ∫ p : Label V × Label V,
      (if wallCond (cellSites cell (insert x Y) (cell x)) (cellSites cell (insert y Y) (cell y)) κ p.1 p.2 then
        partNorm (insert y (cellSites cell (insert x Y) (cell x) ∪ cellSites cell (insert y Y) (cell y)))
          (wallVec (cellSites cell (insert x Y) (cell x)) (cellSites cell (insert y Y) (cell y)) y p.1 p.2) Ψ
        else 0) ∂(labelMeasure V).prod (labelMeasure V) ≤ E) :
    Integrable (fun ω => if W ω then ‖ampl cell (insert y Y) ω Φ -
        wallPhase (dirVec (ω (cell x)).1) (dirVec (ω (cell y)).1) * ampl cell (insert x Y) ω Ψ‖ ^ 2 else 0)
      (allMeasure V ι) ∧
    ∫ ω, (if W ω then ‖ampl cell (insert y Y) ω Φ -
        wallPhase (dirVec (ω (cell x)).1) (dirVec (ω (cell y)).1) * ampl cell (insert x Y) ω Ψ‖ ^ 2 else 0)
      ∂allMeasure V ι ≤ 2 * sqn (fun σ => Φ σ - Ψ (swapCfg x y σ)) + 2 * E := by
  have hdiff : Dummy (insert y Y) (fun σ => Φ σ - Ψ (swapCfg x y σ)) := by
    intro σ hσ
    have h1 := hΦ σ hσ
    have h2 := dummy_swap_insert Y x y hx Ψ hΨ σ hσ
    simp only at h2
    simp only [h1, h2, sub_self]
  have hH := integral_ampl cell (insert y Y) _ hdiff
  have hT : insert y (cellSites cell (insert x Y) (cell x) ∪ cellSites cell (insert y Y) (cell y)) =
      cellSites cell (insert x Y) (cell x) ∪ cellSites cell (insert x Y) (cell y) := by
    rw [cellSites_insert_own cell Y y x hc.symm hy, Finset.union_insert]
  have hR := integral_two_cells cell (insert x Y) _ Ψ hΨ (cell x) (cell y) hc hT
    (wallVec (cellSites cell (insert x Y) (cell x)) (cellSites cell (insert y Y) (cell y)) y)
    (measurable_wallVec _ _ y) (bounded_wallVec _ _ y) (fun p p' σ τ h => wallVec_agrees _ _ y p p' σ τ h)
    (wallCond (cellSites cell (insert x Y) (cell x)) (cellSites cell (insert y Y) (cell y)) κ)
    (measurable_wallCond _ _ κ)
  have hphase : Measurable fun ω : ι → Label V =>
      wallPhase (dirVec (ω (cell x)).1) (dirVec (ω (cell y)).1) :=
    measurable_pair_apply (fun p => wallPhase (dirVec p.1.1) (dirVec p.2.1)) measurable_wallPhase (cell x) (cell y)
  have hmeas : Measurable fun ω : ι → Label V => if W ω then ‖ampl cell (insert y Y) ω Φ -
      wallPhase (dirVec (ω (cell x)).1) (dirVec (ω (cell y)).1) * ampl cell (insert x Y) ω Ψ‖ ^ 2 else 0 :=
    measurable_ite_sq W hW _ _ _ (measurable_ampl cell _ Φ) hphase (measurable_ampl cell _ Ψ)
  have hR1 := hR.1
  have hR2 := hR.2.le
  have hR3 := hR2.trans hE
  clear hR hR2 hE
  refine dominated_integral _ _ _ _ hmeas (fun ω => ite_sq_nonneg _ _ (sq_nonneg _)) hH.1 hR1 ?_ _ _ hH.2 hR3
  intro ω
  by_cases h : W ω
  · rw [ite_eq_left h]
    exact wall_pointwise cell Y x y hc hx hy κ ω (hWi ω h).1 (hWi ω h).2.1 (hWi ω h).2.2.1 (hWi ω h).2.2.2.1
      (hWi ω h).2.2.2.2 Ψ Φ
  · rw [ite_eq_right h]
    exact add_nonneg (by positivity) (mul_nonneg zero_le_two (ite_sq_nonneg _ _ (sq_nonneg _)))

private lemma flips_integral (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ) (hΨ : Dummy X Ψ) (i : ι) :
    Integrable (fun ω : ι → Label V => if (cellSites cell X i).card < 16 * (ω i).2.card then
      ‖ampl cell X ω Ψ‖ ^ 2 else 0) (allMeasure V ι) ∧
    ∫ ω : ι → Label V, (if (cellSites cell X i).card < 16 * (ω i).2.card then
      ‖ampl cell X ω Ψ‖ ^ 2 else 0) ∂allMeasure V ι ≤
      32 / ((cellSites cell X i).card : ℝ) ^ 2 *
        ∑ p ∈ cellSites cell X i, ∑ q ∈ (cellSites cell X i).erase p, pairE p q Ψ := by
  have h := integral_one_cell cell X Ψ hΨ i (fun p => (cellSites cell X i).card < 16 * p.2.card)
    ((show MeasurableSet {B : Finset V | (cellSites cell X i).card < 16 * B.card} from by trivial).preimage
      measurable_snd)
  exact ⟨h.1, h.2.le.trans (many_flips _ Ψ)⟩

private lemma flip_integral (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ) (hΨ : Dummy X Ψ) (i : ι) (y : V)
    (hy : y ∈ cellSites cell X i) :
    Integrable (fun ω : ι → Label V => if y ∈ (ω i).2 ∧ 4 * (ω i).2.card ≤ (cellSites cell X i).card then
      ‖ampl cell X ω Ψ‖ ^ 2 else 0) (allMeasure V ι) ∧
    ∫ ω : ι → Label V, (if y ∈ (ω i).2 ∧ 4 * (ω i).2.card ≤ (cellSites cell X i).card then
      ‖ampl cell X ω Ψ‖ ^ 2 else 0) ∂allMeasure V ι ≤
      4 / ((cellSites cell X i).card : ℝ) * ∑ q ∈ (cellSites cell X i).erase y, pairE y q Ψ := by
  have h := integral_one_cell cell X Ψ hΨ i (fun p => y ∈ p.2 ∧ 4 * p.2.card ≤ (cellSites cell X i).card)
    ((show MeasurableSet {B : Finset V | y ∈ B ∧ 4 * B.card ≤ (cellSites cell X i).card} from by trivial).preimage
      measurable_snd)
  exact ⟨h.1, h.2.le.trans (lemma_3_2_flip _ y hy Ψ)⟩

/-- The condition in `large_angle`. -/
private def angleCond (A A' : Finset V) (κ : ℝ) (p p' : Label V) : Prop :=
  4 * p.2.card ≤ A.card ∧ 4 * p'.2.card ≤ A'.card ∧ κ ^ 2 < angle (dirVec p.1) (dirVec p'.1)

private lemma angle_integral (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ) (hΨ : Dummy X Ψ) (i i' : ι)
    (hi : i ≠ i') (κ E : ℝ)
    (hE : ∫ p : Label V × Label V, (if angleCond (cellSites cell X i) (cellSites cell X i') κ p.1 p.2 then
      partNorm (cellSites cell X i ∪ cellSites cell X i')
        (fun σ => cellVec (cellSites cell X i) p.1 σ * cellVec (cellSites cell X i') p.2 σ) Ψ else 0)
          ∂(labelMeasure V).prod (labelMeasure V) ≤ E) :
    Integrable (fun ω : ι → Label V => if angleCond (cellSites cell X i) (cellSites cell X i') κ (ω i) (ω i') then
      ‖ampl cell X ω Ψ‖ ^ 2 else 0) (allMeasure V ι) ∧
    ∫ ω : ι → Label V, (if angleCond (cellSites cell X i) (cellSites cell X i') κ (ω i) (ω i') then
      ‖ampl cell X ω Ψ‖ ^ 2 else 0) ∂allMeasure V ι ≤ E := by
  obtain ⟨M1, h1, hM1⟩ := cellVec_uniform_bound (cellSites cell X i)
  obtain ⟨M2, h2, hM2⟩ := cellVec_uniform_bound (cellSites cell X i')
  have h := integral_two_cells cell X _ Ψ hΨ i i' hi rfl
    (fun p p' σ => cellVec (cellSites cell X i) p σ * cellVec (cellSites cell X i') p' σ)
    (fun σ => ((measurable_cellVec_entry _ σ).comp measurable_fst).mul
      ((measurable_cellVec_entry _ σ).comp measurable_snd))
    ⟨M1 * M2, fun p p' σ => by
      rw [norm_mul]
      exact mul_le_mul (hM1 p σ) (hM2 p' σ) (norm_nonneg _) h1⟩
    (fun p p' σ τ hστ => by
      rw [cellVec_agrees _ p σ τ fun y hy => hστ y (Finset.mem_union_left _ hy),
        cellVec_agrees _ p' σ τ fun y hy => hστ y (Finset.mem_union_right _ hy)])
    (angleCond (cellSites cell X i) (cellSites cell X i') κ)
    (by
      unfold angleCond
      exact meas_and (measurable_fst_set fun B => 4 * B.card ≤ (cellSites cell X i).card)
        (meas_and (measurable_snd_set fun B => 4 * B.card ≤ (cellSites cell X i').card)
          (measurableSet_lt measurable_const measurable_angle_pair)))
  simp only [← ampl_split_two cell X _ Ψ i i' hi] at h
  exact ⟨h.1, h.2.le.trans hE⟩

end Auxiliary

variable {d L : ℕ} [NeZero L]

private lemma sitePairs_nonneg_aux
    (l : ℕ) (Y : Finset (Tor d L)) (x y : Tor d L)
    (Ψ : Cfg (Tor d L) → ℂ) :
    0 ≤ sitePairs l Y x y Ψ := by
  unfold sitePairs
  apply Finset.sum_nonneg
  intro q hq
  split_ifs
  · exact pairE_nonneg_aux y q Ψ
  · exact le_rfl

private lemma nearPairs_nonneg_aux
    (l : ℕ) (Y : Finset (Tor d L)) (x : Tor d L)
    (Ψ : Cfg (Tor d L) → ℂ) :
    0 ≤ nearPairs l Y x Ψ := by
  unfold nearPairs
  apply Finset.sum_nonneg
  intro p hp
  split_ifs
  · exact sitePairs_nonneg_aux l Y x p Ψ
  · exact le_rfl

private lemma measurable_freeBond
    (l : ℕ) (v : Tor d L) (a : Fin d) (x : Tor d L) :
    MeasurableSet {ω : Tor d L → Label (Tor d L) | freeBond l v ω a x} := by
  exact
    (measurable_const_condition (α := Tor d L → Label (Tor d L))
      (cellIdx l v x = cellIdx l v (x + Pi.single a 1))).inter
      ((measurable_label_set (cellIdx l v x) (fun B => x ∉ B)).inter
        (measurable_label_set (cellIdx l v x) (fun B => x + Pi.single a 1 ∉ B)))

private lemma measurable_weakBond
    (l : ℕ) (v : Tor d L) (κ : ℝ) (Y : Finset (Tor d L))
    (a : Fin d) (x : Tor d L) :
    MeasurableSet {ω : Tor d L → Label (Tor d L) | weakBond l v κ ω Y a x} := by
  have ha : MeasurableSet {ω : Tor d L → Label (Tor d L) | angle (dirVec (ω (cellIdx l v x)).1)
      (dirVec (ω (cellIdx l v (x + Pi.single a 1))).1) ≤ κ ^ 2} :=
    measurableSet_le (measurable_angle_labels (cellIdx l v x) (cellIdx l v (x + Pi.single a 1))) measurable_const
  have hc (i : Tor d L) (n : ℕ) : MeasurableSet {ω : Tor d L → Label (Tor d L) | 8 * (ω i).2.card ≤ n} :=
    measurable_label_set i fun B => 8 * B.card ≤ n
  unfold weakBond
  exact meas_and (measurable_const_condition _) (meas_and (measurable_label_set _ fun B => x ∉ B)
    (meas_and (measurable_label_set _ fun B => x + Pi.single a 1 ∉ B) (meas_and (measurable_const_condition _)
      (meas_and (hc _ _) (meas_and (hc _ _) ha)))))

private lemma measurable_marked_event
    (l : ℕ) (v : Tor d L) (κ : ℝ) (Y : Finset (Tor d L)) (x : Tor d L) :
    MeasurableSet {ω : Tor d L → Label (Tor d L) |
      ∃ a, droppedBond l v κ ω Y a x ∨
        droppedBond l v κ ω Y a (x - Pi.single a 1)} := by
  have hd (a : Fin d) (z : Tor d L) :
      MeasurableSet {ω : Tor d L → Label (Tor d L) | droppedBond l v κ ω Y a z} :=
    (measurable_freeBond l v a z).compl.inter
      (measurable_weakBond l v κ Y a z).compl
  have hset :
      {ω : Tor d L → Label (Tor d L) |
        ∃ a, droppedBond l v κ ω Y a x ∨
          droppedBond l v κ ω Y a (x - Pi.single a 1)} =
      ⋃ a : Fin d,
        ({ω : Tor d L → Label (Tor d L) | droppedBond l v κ ω Y a x} ∪
          {ω : Tor d L → Label (Tor d L) |
            droppedBond l v κ ω Y a (x - Pi.single a 1)}) := by
    ext ω
    simp
  rw [hset]
  exact MeasurableSet.iUnion fun a => (hd a x).union (hd a (x - Pi.single a 1))

theorem free_bond (l : ℕ) (hl : 1 ≤ l) (hL : 4 ≤ L) (v : Tor d L) (Y : Finset (Tor d L))
    (g : Tor d L → Cfg (Tor d L) → ℂ) (hg : IsHoleFamily Y g) (a : Fin d) (x : Tor d L) :
    Integrable (fun ω => if freeBond l v ω a x then
      ‖amplAt l v Y g ω (x + Pi.single a 1) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0) (allMeasure _ _) ∧
    ∫ ω, (if freeBond l v ω a x then
      ‖amplAt l v Y g ω (x + Pi.single a 1) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
      if cellIdx l v x = cellIdx l v (x + Pi.single a 1) then sqn (hopVec g a x) else 0 := by
  by_cases hc : cellIdx l v x = cellIdx l v (x + Pi.single a 1)
  · simp only [bondPhase, ite_eq_left hc, one_mul]
    have hm := measurable_freeBond l v a x
    by_cases hx : x ∈ Y
    · have hz : g x = 0 := hg.1 x hx
      have hampx (ω : Tor d L → Label (Tor d L)) :
          amplAt l v Y g ω x = 0 := by
        simp [amplAt, ampl, hz]
      have hhop : hopVec g a x = g (x + Pi.single a 1) := by
        funext σ
        simp [hopVec, hz]
      simp only [hampx, sub_zero, hhop]
      exact restricted_ampl_integral (cellIdx l v)
        (insert (x + Pi.single a 1) Y) (g (x + Pi.single a 1))
        (hg.2 (x + Pi.single a 1)) (fun ω => freeBond l v ω a x) hm
    · by_cases hy : x + Pi.single a 1 ∈ Y
      · have hz : g (x + Pi.single a 1) = 0 := hg.1 _ hy
        have hampy (ω : Tor d L → Label (Tor d L)) :
            amplAt l v Y g ω (x + Pi.single a 1) = 0 := by
          simp [amplAt, ampl, hz]
        have hsq : sqn (hopVec g a x) = sqn (g x) := by
          simpa only [sqn, hopVec, hz, Pi.zero_apply, zero_sub, norm_neg] using
            (sqn_swap (g x) x (x + Pi.single a 1))
        simp only [hampy, zero_sub, norm_neg, hsq]
        exact restricted_ampl_integral (cellIdx l v) (insert x Y)
          (g x) (hg.2 x) (fun ω => freeBond l v ω a x) hm
      · have hswap :
            Dummy (insert (x + Pi.single a 1) Y)
              (fun σ => g x (swapCfg x (x + Pi.single a 1) σ)) :=
          dummy_swap_insert Y x (x + Pi.single a 1) hx (g x) (hg.2 x)
        have hdummy : Dummy (insert (x + Pi.single a 1) Y) (hopVec g a x) := by
          intro σ hσ
          have hs : g x (swapCfg x (x + Pi.single a 1) σ) = 0 := hswap σ hσ
          unfold hopVec
          rw [hg.2 (x + Pi.single a 1) σ hσ, hs, sub_self]
        have hamp (ω : Tor d L → Label (Tor d L)) (hω : freeBond l v ω a x) :
            ampl (cellIdx l v) (insert (x + Pi.single a 1) Y) ω (hopVec g a x) =
              amplAt l v Y g ω (x + Pi.single a 1) - amplAt l v Y g ω x := by
          change ampl (cellIdx l v) (insert (x + Pi.single a 1) Y) ω
            (fun σ => g (x + Pi.single a 1) σ -
              g x (swapCfg x (x + Pi.single a 1) σ)) = _
          rw [ampl_sub_aux]
          rw [ampl_swap_same_cell (cellIdx l v) Y x (x + Pi.single a 1)
            hc hx hy ω hω.2.1 hω.2.2 (g x)]
          rfl
        have heq :
            (fun ω => if freeBond l v ω a x then
              ‖amplAt l v Y g ω (x + Pi.single a 1) - amplAt l v Y g ω x‖ ^ 2
              else 0) =
            (fun ω => if freeBond l v ω a x then
              ‖ampl (cellIdx l v) (insert (x + Pi.single a 1) Y) ω
                (hopVec g a x)‖ ^ 2 else 0) := by
          funext ω
          by_cases hω : freeBond l v ω a x
          · simp only [ite_eq_left hω]
            rw [hamp ω hω]
          · simp only [ite_eq_right hω]
        rw [heq]
        exact restricted_ampl_integral (cellIdx l v)
          (insert (x + Pi.single a 1) Y) (hopVec g a x) hdummy
          (fun ω => freeBond l v ω a x) hm
  · simp [freeBond, hc]

/-! ### Sites near `x` -/

private lemma near_mono {r s : ℕ} (h : r ≤ s) {x y : Tor d L} (hn : Near r x y) : Near s x y := by
  obtain ⟨u, hu, rfl⟩ := hn
  exact ⟨u, fun j => (hu j).trans (by exact_mod_cast h), rfl⟩

private lemma near_step {r : ℕ} (a : Fin d) {x y q : Tor d L}
    (hy : y = x + Pi.single a 1 ∨ y = x - Pi.single a 1) (hn : Near r y q) : Near (r + 1) x q := by
  obtain ⟨u, hu, rfl⟩ := hn
  have hs (j : Fin d) : |(Pi.single a 1 : Fin d → ℤ) j| ≤ 1 := by
    by_cases h : j = a
    · subst h
      simp
    · simp [h]
  have hcast (j : Fin d) : (((Pi.single a 1 : Fin d → ℤ) j : ℤ) : ZMod L) = (Pi.single a 1 : Tor d L) j := by
    by_cases h : j = a
    · subst h
      simp
    · simp [h]
  rcases hy with rfl | rfl
  · refine ⟨fun j => u j + (Pi.single a 1 : Fin d → ℤ) j, fun j => ?_, ?_⟩
    · push_cast
      exact (abs_add_le _ _).trans (add_le_add (hu j) (hs j))
    · funext j
      simp only [Pi.add_apply, Int.cast_add, hcast]
      ring
  · refine ⟨fun j => u j - (Pi.single a 1 : Fin d → ℤ) j, fun j => ?_, ?_⟩
    · push_cast
      exact (abs_sub _ _).trans (add_le_add (hu j) (hs j))
    · funext j
      simp only [Pi.add_apply, Pi.sub_apply, Int.cast_sub, hcast]
      ring

private lemma near_own_cell (l : ℕ) (hl : 5 ≤ l) (hL : 16 * l ≤ L) (v x q : Tor d L)
    (h : cellIdx l v q = cellIdx l v x) : Near (4 * l) x q :=
  near_mono (by omega) (near_of_same_cell l (by omega) (by omega) v x q h.symm)

private lemma near_next_cell (l : ℕ) (hl : 5 ≤ l) (hL : 16 * l ≤ L) (v x y q : Tor d L) (a : Fin d)
    (hy : y = x + Pi.single a 1 ∨ y = x - Pi.single a 1) (h : cellIdx l v q = cellIdx l v y) :
    Near (4 * l) x q :=
  near_mono (by omega) (near_step a hy (near_of_same_cell l (by omega) (by omega) v y q h.symm))

private lemma single_ne_zero (hL : 2 ≤ L) (a : Fin d) : (Pi.single a 1 : Tor d L) ≠ 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  intro h
  have h1 := congrFun h a
  simp at h1

private lemma neighbor_ne (hL : 2 ≤ L) (a : Fin d) (x y : Tor d L)
    (hy : y = x + Pi.single a 1 ∨ y = x - Pi.single a 1) : y ≠ x := by
  rintro rfl
  rcases hy with h | h
  · exact single_ne_zero hL a (left_eq_add.mp h)
  · exact single_ne_zero hL a (sub_eq_self.mp h.symm)

private lemma cell_card_bounds (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v z x : Tor d L) (X : Finset (Tor d L))
    (h : ∀ w ∈ X, cellIdx l v w = cellIdx l v z → w = x) :
    (fullCell l v (cellIdx l v z)).card ≤ (cellSites (cellIdx l v) X (cellIdx l v z)).card + 1 ∧
      (cellSites (cellIdx l v) X (cellIdx l v z)).card ≤ (fullCell l v (cellIdx l v z)).card ∧
      l ^ d - 1 ≤ (cellSites (cellIdx l v) X (cellIdx l v z)).card ∧
      (cellSites (cellIdx l v) X (cellIdx l v z)).card ≤ (2 * l) ^ d := by
  have h1 : fullCell l v (cellIdx l v z) ⊆ insert x (cellSites (cellIdx l v) X (cellIdx l v z)) := by
    intro w hw
    have hw' : cellIdx l v w = cellIdx l v z := (Finset.mem_filter.mp hw).2
    by_cases hwX : w ∈ X
    · exact Finset.mem_insert.mpr (Or.inl (h w hwX hw'))
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw', hwX⟩)
  have h2 : cellSites (cellIdx l v) X (cellIdx l v z) ⊆ fullCell l v (cellIdx l v z) := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩
  have h3 := (Finset.card_le_card h1).trans (Finset.card_insert_le _ _)
  have h4 := Finset.card_le_card h2
  obtain ⟨h5, h6⟩ := card_fullCell l hl hL v z
  exact ⟨h3, h4, by omega, h4.trans h6⟩

private lemma scale_nat (d l : ℕ) (hd : 1 ≤ d) (hl : 5 ≤ l) :
    4 ≤ l ^ d - 1 ∧ (2 * l) ^ d ≤ 2 ^ (d + 1) * (l ^ d - 1) ∧ l ^ d ≤ 2 * (l ^ d - 1) := by
  have h1 : l ≤ l ^ d := Nat.le_self_pow (by omega) l
  have h2 : l ^ d ≤ 2 * (l ^ d - 1) := by omega
  refine ⟨by omega, ?_, h2⟩
  calc
    (2 * l) ^ d = 2 ^ d * l ^ d := mul_pow _ _ _
    _ ≤ 2 ^ d * (2 * (l ^ d - 1)) := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (d + 1) * (l ^ d - 1) := by ring

private lemma sum_le_sitePairs (l : ℕ) (Y S : Finset (Tor d L)) (x y : Tor d L) (Ψ : Cfg (Tor d L) → ℂ)
    (hy : y ∉ insert x Y) (hS : ∀ q ∈ S, y ≠ q ∧ q ∉ insert x Y ∧ Near (4 * l) x q) :
    ∑ q ∈ S, pairE y q Ψ ≤ sitePairs l Y x y Ψ := by
  unfold sitePairs
  calc
    ∑ q ∈ S, pairE y q Ψ = ∑ q ∈ S, if y ≠ q ∧ y ∉ insert x Y ∧ q ∉ insert x Y ∧ Near (4 * l) x q then
        pairE y q Ψ else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [ite_eq_left ⟨(hS q hq).1, hy, (hS q hq).2⟩]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      intro q _ _
      exact ite_sq_nonneg _ _ (pairE_nonneg_aux y q Ψ)

private lemma sum_le_nearPairs (l : ℕ) (Y S : Finset (Tor d L)) (x : Tor d L) (Ψ : Cfg (Tor d L) → ℂ)
    (hS : ∀ q ∈ S, q ∉ insert x Y ∧ Near (4 * l) x q) :
    ∑ p ∈ S, ∑ q ∈ S.erase p, pairE p q Ψ ≤ nearPairs l Y x Ψ := by
  unfold nearPairs
  calc
    ∑ p ∈ S, ∑ q ∈ S.erase p, pairE p q Ψ ≤
        ∑ p ∈ S, if Near (4 * l) x p then sitePairs l Y x p Ψ else 0 := by
      apply Finset.sum_le_sum
      intro p hp
      rw [ite_eq_left (hS p hp).2]
      apply sum_le_sitePairs l Y _ x p Ψ (hS p hp).1
      intro q hq
      exact ⟨(Finset.ne_of_mem_erase hq).symm, hS q (Finset.mem_of_mem_erase hq)⟩
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      intro p _ _
      exact ite_sq_nonneg _ _ (sitePairs_nonneg_aux l Y x p Ψ)

private lemma scale_one {lam m s : ℝ} (hlam : 0 < lam) (hm : 0 < m) (h : lam ≤ 2 * m) (hs : 0 ≤ s) :
    s / m ≤ 2 * (s / lam) := by
  have h1 : 1 / m ≤ 2 / lam := by
    rw [div_le_div_iff₀ hm hlam]
    linarith
  calc
    s / m = s * (1 / m) := by ring
    _ ≤ s * (2 / lam) := mul_le_mul_of_nonneg_left h1 hs
    _ = 2 * (s / lam) := by ring

private lemma scale_two {lam m s : ℝ} (hlam : 0 < lam) (hm : 0 < m) (h : lam ≤ 2 * m) (hs : 0 ≤ s) :
    s / m ^ 2 ≤ 4 * (s / lam ^ 2) := by
  have h1 : 1 / m ≤ 2 / lam := by
    rw [div_le_div_iff₀ hm hlam]
    linarith
  have h2 : (1 / m) ^ 2 ≤ (2 / lam) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  calc
    s / m ^ 2 = s * (1 / m) ^ 2 := by ring
    _ ≤ s * (2 / lam) ^ 2 := mul_le_mul_of_nonneg_left h2 hs
    _ = 4 * (s / lam ^ 2) := by ring

private lemma wall_scale {C k lam m s s' n n' q : ℝ} (hC : 0 ≤ C) (hk : 0 ≤ k) (hlam : 0 < lam) (hm : 0 < m)
    (h : lam ≤ 2 * m) (hs : s ≤ s') (hs' : 0 ≤ s) (hn : n ≤ n') (hn' : 0 ≤ n) (hq : 0 ≤ q) :
    C * ((k + 1 / m) * (s / m + n / m ^ 2) + q / m ^ 2) ≤
      8 * C * ((k + 1 / lam) * (s' / lam + n' / lam ^ 2) + q / lam ^ 2) := by
  have h1 := scale_one hlam hm h zero_le_one
  have h2 : s / m ≤ 2 * (s' / lam) := (scale_one hlam hm h hs').trans (by gcongr)
  have h3 : n / m ^ 2 ≤ 4 * (n' / lam ^ 2) := (scale_two hlam hm h hn').trans (by gcongr)
  have h4 := scale_two hlam hm h hq
  have hs0 : 0 ≤ s' / lam := div_nonneg (hs'.trans hs) hlam.le
  have hn0 : 0 ≤ n' / lam ^ 2 := div_nonneg (hn'.trans hn) (by positivity)
  have hq0 : 0 ≤ q / lam ^ 2 := div_nonneg hq (by positivity)
  have h5 : (k + 1 / m) * (s / m + n / m ^ 2) ≤ (2 * (k + 1 / lam)) * (4 * (s' / lam + n' / lam ^ 2)) := by
    apply mul_le_mul
    · linarith
    · linarith
    · positivity
    · positivity
  calc
    C * ((k + 1 / m) * (s / m + n / m ^ 2) + q / m ^ 2) ≤
        C * ((2 * (k + 1 / lam)) * (4 * (s' / lam + n' / lam ^ 2)) + 8 * (q / lam ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      linarith
    _ = _ := by ring

private lemma weak_bond_off_diagonal (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] (l : ℕ) (v : Tor d L) (κ : ℝ)
        (Y : Finset (Tor d L)) (g : Tor d L → Cfg (Tor d L) → ℂ)
        (a : Fin d) (x : Tor d L),
        5 ≤ l → 16 * l ≤ L → 0 < κ → κ ≤ 1 → IsHoleFamily Y g →
        x ∉ Y → x + Pi.single a 1 ∉ Y →
        cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1) →
        Integrable (fun ω => if weakBond l v κ ω Y a x then
          ‖amplAt l v Y g ω (x + Pi.single a 1) -
            bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0)
          (allMeasure _ _) ∧
        ∫ ω, (if weakBond l v κ ω Y a x then
          ‖amplAt l v Y g ω (x + Pi.single a 1) -
            bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
          2 * sqn (hopVec g a x) + C * ((κ ^ 2 + 1 / (l : ℝ) ^ d) *
            (sitePairs l Y x (x + Pi.single a 1) (g x) / (l : ℝ) ^ d +
              nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d)) +
            sqn (g x) / (l : ℝ) ^ (2 * d)) := by
  obtain ⟨C0, hC0, hwall⟩ := wall_error (2 ^ (d + 1))
  refine ⟨16 * C0, by positivity, ?_⟩
  intro L _ l v κ Y g a x hl hL hκ hκ' hg hx hy hc
  have hs := sitePairs_nonneg_aux l Y x (x + Pi.single a 1) (g x)
  have hn := nearPairs_nonneg_aux l Y x (g x)
  have hq := sqn_nonneg_aux (g x)
  by_cases hY : ∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v x ∧ cellIdx l v z ≠ cellIdx l v (x + Pi.single a 1)
  swap
  · have hnot (ω : Tor d L → Label (Tor d L)) : ¬weakBond l v κ ω Y a x := fun hw => hY hw.2.2.2.1
    have hhop := sqn_nonneg_aux (hopVec g a x)
    simp only [hnot, ite_false, integral_zero]
    exact ⟨integrable_zero _ _ _, by positivity⟩
  have hphase (ω : Tor d L → Label (Tor d L)) : bondPhase l v ω a x =
      wallPhase (dirVec (ω (cellIdx l v x)).1) (dirVec (ω (cellIdx l v (x + Pi.single a 1))).1) := by
    simp only [bondPhase, ite_eq_right hc]
  simp only [hphase, amplAt]
  change Integrable _ _ ∧ _ ≤ 2 * sqn (fun σ => g (x + Pi.single a 1) σ -
    g x (swapCfg x (x + Pi.single a 1) σ)) + _
  have hne : x + Pi.single a 1 ≠ x := neighbor_ne (by omega) a x _ (Or.inl rfl)
  have hW := measurable_weakBond l v κ Y a x
  have hmemb (ω : Tor d L → Label (Tor d L)) (hω : weakBond l v κ ω Y a x) :
      x ∉ (ω (cellIdx l v x)).2 ∧ x + Pi.single a 1 ∉ (ω (cellIdx l v (x + Pi.single a 1))).2 ∧
        8 * (ω (cellIdx l v x)).2.card ≤ (fullCell l v (cellIdx l v x)).card ∧
        8 * (ω (cellIdx l v (x + Pi.single a 1))).2.card ≤
          (fullCell l v (cellIdx l v (x + Pi.single a 1))).card ∧
        angle (dirVec (ω (cellIdx l v x)).1) (dirVec (ω (cellIdx l v (x + Pi.single a 1))).1) ≤ κ ^ 2 :=
    ⟨hω.2.1, hω.2.2.1, hω.2.2.2.2.1, hω.2.2.2.2.2.1, hω.2.2.2.2.2.2⟩
  generalize hye : x + Pi.single a 1 = y at *
  have hnb : y = x + Pi.single a 1 ∨ y = x - Pi.single a 1 := Or.inl hye.symm
  obtain ⟨hm4, hK, h2m⟩ := scale_nat d l hd hl
  have hA := cell_card_bounds l (by omega) (by omega) v x x (insert x Y) (by
    intro w hw hwc
    rcases Finset.mem_insert.mp hw with h | h
    · exact h
    · exact absurd hwc (hY w h).1)
  have hA' := cell_card_bounds l (by omega) (by omega) v y y (insert y Y) (by
    intro w hw hwc
    rcases Finset.mem_insert.mp hw with h | h
    · exact h
    · exact absurd hwc (hY w h).2)
  have hyA : y ∉ cellSites (cellIdx l v) (insert x Y) (cellIdx l v x) := not_mem_cellSites_ne _ _ y _ hc.symm
  have hyA' : y ∉ cellSites (cellIdx l v) (insert y Y) (cellIdx l v y) := not_mem_cellSites_self _ Y y _
  have hdisj : Disjoint (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x))
      (cellSites (cellIdx l v) (insert y Y) (cellIdx l v y)) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact hc ((Finset.mem_filter.mp hz).2.1.symm.trans (Finset.mem_filter.mp hz').2.1)
  have hyX : y ∉ insert x Y := by simp [hne, hy]
  have hyn : Near (4 * l) x y := near_next_cell l hl hL v x y y a hnb rfl
  have hunion : ∀ q ∈ cellSites (cellIdx l v) (insert x Y) (cellIdx l v x) ∪
      cellSites (cellIdx l v) (insert y Y) (cellIdx l v y), y ≠ q ∧ q ∉ insert x Y ∧ Near (4 * l) x q := by
    intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp h
      exact ⟨fun e => hyA (e ▸ h), h2, near_own_cell l hl hL v x q h1⟩
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp h
      refine ⟨fun e => hyA' (e ▸ h), ?_, near_next_cell l hl hL v x y q a hnb h1⟩
      intro h3
      rcases Finset.mem_insert.mp h3 with h4 | h4
      · exact hc (by rw [← h1, h4])
      · exact h2 (Finset.mem_insert_of_mem h4)
  have hS1 := sum_le_sitePairs l Y _ x y (g x) hyX hunion
  have hS2 := sum_le_nearPairs l Y (insert y (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x) ∪
      cellSites (cellIdx l v) (insert y Y) (cellIdx l v y))) x (g x) (by
    intro q hq
    rcases Finset.mem_insert.mp hq with h | h
    · rw [h]
      exact ⟨hyX, hyn⟩
    · exact (hunion q h).2)
  have hE := hwall (Tor d L) (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x))
    (cellSites (cellIdx l v) (insert y Y) (cellIdx l v y)) y (l ^ d - 1) κ (g x) hdisj hyA hyA' hm4
    hA.2.2.1 hA'.2.2.1 (hA.2.2.2.trans hK) (hA'.2.2.2.trans hK) hκ hκ'
  have hlam : (0 : ℝ) < (l : ℝ) ^ d := by
    have : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    positivity
  have hmpos : (0 : ℝ) < ((l ^ d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < l ^ d - 1 by omega)
  have h2m' : (l : ℝ) ^ d ≤ 2 * ((l ^ d - 1 : ℕ) : ℝ) := by exact_mod_cast h2m
  have hE' := hE.trans (wall_scale hC0.le (sq_nonneg κ) hlam hmpos h2m' hS1
    (Finset.sum_nonneg fun q _ => pairE_nonneg_aux y q (g x)) hS2
    (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => pairE_nonneg_aux p q (g x)) hq)
  have hpow : ((l : ℝ) ^ d) ^ 2 = (l : ℝ) ^ (2 * d) := by
    rw [← pow_mul, mul_comm]
  rw [hpow] at hE'
  have hmain := wall_integral (cellIdx l v) Y x y hc hx hy κ (g x) (g y) (hg.2 x) (hg.2 y)
    (fun ω => weakBond l v κ ω Y a x) hW (by
      intro ω hω
      obtain ⟨h1, h2, h3, h4, h5⟩ := hmemb ω hω
      have h6 := hA.1
      have h7 := hA'.1
      have h8 := hA.2.2.1
      have h9 := hA'.2.2.1
      exact ⟨h1, h2, by omega, by omega, h5⟩) _ (by
      refine le_of_eq_of_le ?_ hE'
      apply integral_congr_ae
      filter_upwards with p
      by_cases hp : wallCond (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x))
          (cellSites (cellIdx l v) (insert y Y) (cellIdx l v y)) κ p.1 p.2
      · exact (ite_eq_left hp).trans (Eq.symm (ite_eq_left hp))
      · exact (ite_eq_right hp).trans (Eq.symm (ite_eq_right hp)))
  refine ⟨hmain.1, hmain.2.trans (le_of_eq ?_)⟩
  ring

theorem weak_bond (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (l : ℕ) (v : Tor d L) (κ : ℝ) (Y : Finset (Tor d L))
    (g : Tor d L → Cfg (Tor d L) → ℂ) (a : Fin d) (x : Tor d L), 5 ≤ l → 16 * l ≤ L → 0 < κ → κ ≤ 1 → IsHoleFamily Y g →
    Integrable (fun ω => if weakBond l v κ ω Y a x then
      ‖amplAt l v Y g ω (x + Pi.single a 1) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0) (allMeasure _ _) ∧
    ∫ ω, (if weakBond l v κ ω Y a x then
      ‖amplAt l v Y g ω (x + Pi.single a 1) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
      if cellIdx l v x = cellIdx l v (x + Pi.single a 1) then 0 else
        2 * sqn (hopVec g a x) + C * ((κ ^ 2 + 1 / (l : ℝ) ^ d) *
          (sitePairs l Y x (x + Pi.single a 1) (g x) / (l : ℝ) ^ d + nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d)) +
          sqn (g x) / (l : ℝ) ^ (2 * d)) := by
  obtain ⟨C, hC, hest⟩ := weak_bond_off_diagonal d hd
  refine ⟨C, hC, ?_⟩
  intro L inst l v κ Y g a x hl hL hκ hκ' hg
  by_cases hc : cellIdx l v x = cellIdx l v (x + Pi.single a 1)
  · simp [weakBond, hc]
  · by_cases hh : x ∈ Y ∨ x + Pi.single a 1 ∈ Y
    · have hnot (ω : Tor d L → Label (Tor d L)) :
          ¬weakBond l v κ ω Y a x := by
        intro hw
        rcases hh with hx | hy
        · exact (hw.2.2.2.1 x hx).1 rfl
        · exact (hw.2.2.2.1 (x + Pi.single a 1) hy).2 rfl
      have hs := sitePairs_nonneg_aux l Y x (x + Pi.single a 1) (g x)
      have hn := nearPairs_nonneg_aux l Y x (g x)
      have hq := sqn_nonneg_aux (g x)
      have hhop := sqn_nonneg_aux (hopVec g a x)
      have hrhs :
          0 ≤ 2 * sqn (hopVec g a x) + C * ((κ ^ 2 + 1 / (l : ℝ) ^ d) *
            (sitePairs l Y x (x + Pi.single a 1) (g x) / (l : ℝ) ^ d +
              nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d)) +
            sqn (g x) / (l : ℝ) ^ (2 * d)) := by
        positivity
      constructor
      · refine (integrable_zero (Tor d L → Label (Tor d L)) ℝ
          (allMeasure _ _)).congr ?_
        filter_upwards [] with ω
        simp only [Pi.zero_apply, hnot, ite_false]
      · simpa only [hnot, ite_false, integral_zero, ite_eq_right hc] using hrhs
    · have hx : x ∉ Y := fun hx => hh (Or.inl hx)
      have hy : x + Pi.single a 1 ∉ Y := fun hy => hh (Or.inr hy)
      simpa only [ite_eq_right hc] using
        hest L l v κ Y g a x hl hL hκ hκ' hg hx hy hc

/-! ### The neighbours of a site at a dropped bond -/

/-- The labels for which the bond between `x` and its neighbour `y` can be dropped, if `x` is not flipped. -/
private def BadPair (l : ℕ) (v : Tor d L) (κ : ℝ) (ω : Tor d L → Label (Tor d L)) (x y : Tor d L) : Prop :=
  (fullCell l v (cellIdx l v x)).card < 8 * (ω (cellIdx l v x)).2.card ∨
  (fullCell l v (cellIdx l v y)).card < 8 * (ω (cellIdx l v y)).2.card ∨
  (y ∈ (ω (cellIdx l v y)).2 ∧ 8 * (ω (cellIdx l v y)).2.card ≤ (fullCell l v (cellIdx l v y)).card) ∨
  (cellIdx l v x ≠ cellIdx l v y ∧ 8 * (ω (cellIdx l v x)).2.card ≤ (fullCell l v (cellIdx l v x)).card ∧
    8 * (ω (cellIdx l v y)).2.card ≤ (fullCell l v (cellIdx l v y)).card ∧
    κ ^ 2 < angle (dirVec (ω (cellIdx l v x)).1) (dirVec (ω (cellIdx l v y)).1))

private lemma angle_symm (χ χ' : Fin 2 → ℂ) : angle χ χ' = angle χ' χ := by
  have h : ip χ χ' = conj (ip χ' χ) := by
    simp only [ip, dotProduct, Pi.star_apply, map_sum, map_mul, RCLike.star_def, Complex.conj_conj]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  unfold angle
  rw [h, RCLike.norm_conj]

private lemma badPair_of_dropped_left (l : ℕ) (v : Tor d L) (κ : ℝ) (ω : Tor d L → Label (Tor d L))
    (Y : Finset (Tor d L)) (a : Fin d) (x : Tor d L) (hx : x ∉ (ω (cellIdx l v x)).2)
    (hY : ∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v x ∧ cellIdx l v z ≠ cellIdx l v (x + Pi.single a 1))
    (h : droppedBond l v κ ω Y a x) : BadPair l v κ ω x (x + Pi.single a 1) := by
  unfold droppedBond freeBond weakBond at h
  unfold BadPair
  generalize x + Pi.single a 1 = y at *
  by_contra hbad
  push Not at hbad
  obtain ⟨h1, h2, h3, h4⟩ := hbad
  have hy : y ∉ (ω (cellIdx l v y)).2 := fun hy => absurd (h3 hy) (not_lt.mpr h2)
  by_cases hc : cellIdx l v x = cellIdx l v y
  · exact h.1 ⟨hc, hx, by rw [hc]; exact hy⟩
  · exact h.2 ⟨hc, hx, hy, hY, h1, h2, h4 hc h1 h2⟩

private lemma badPair_of_dropped_right (l : ℕ) (v : Tor d L) (κ : ℝ) (ω : Tor d L → Label (Tor d L))
    (Y : Finset (Tor d L)) (a : Fin d) (x : Tor d L) (hx : x ∉ (ω (cellIdx l v x)).2)
    (hY : ∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v x ∧ cellIdx l v z ≠ cellIdx l v (x - Pi.single a 1))
    (h : droppedBond l v κ ω Y a (x - Pi.single a 1)) : BadPair l v κ ω x (x - Pi.single a 1) := by
  unfold droppedBond freeBond weakBond at h
  rw [sub_add_cancel] at h
  unfold BadPair
  generalize x - Pi.single a 1 = y at *
  by_contra hbad
  push Not at hbad
  obtain ⟨h1, h2, h3, h4⟩ := hbad
  have hy : y ∉ (ω (cellIdx l v y)).2 := fun hy => absurd (h3 hy) (not_lt.mpr h2)
  by_cases hc : cellIdx l v y = cellIdx l v x
  · exact h.1 ⟨hc, hy, by rw [hc]; exact hx⟩
  · exact h.2 ⟨hc, hy, hx, fun z hz => (hY z hz).symm, h2, h1,
      by rw [angle_symm]; exact h4 (Ne.symm hc) h1 h2⟩

private lemma neighbor_bound (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] (l : ℕ) (v : Tor d L) (κ : ℝ) (Y : Finset (Tor d L)) (Ψ : Cfg (Tor d L) → ℂ)
        (a : Fin d) (x y : Tor d L), 5 ≤ l → 16 * l ≤ L → 0 < κ → κ ≤ 1 → Dummy (insert x Y) Ψ →
        (y = x + Pi.single a 1 ∨ y = x - Pi.single a 1) → (¬∃ z ∈ Y, Near (4 * l) x z) →
        ∃ F : (Tor d L → Label (Tor d L)) → ℝ, Integrable F (allMeasure _ _) ∧ (∀ ω, 0 ≤ F ω) ∧
          (∀ ω, BadPair l v κ ω x y → ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖ ^ 2 ≤ F ω) ∧
          ∫ ω, F ω ∂allMeasure _ _ ≤ C / κ ^ 4 * (sitePairs l Y x y Ψ / (l : ℝ) ^ d +
            nearPairs l Y x Ψ / (l : ℝ) ^ (2 * d) + sqn Ψ / (l : ℝ) ^ (2 * d)) := by
  obtain ⟨C0, hC0, hang⟩ := large_angle (2 ^ (d + 1))
  refine ⟨264 + 4 * C0, by positivity, ?_⟩
  intro L _ l v κ Y Ψ a x y hl hL hκ hκ' hΨ hnb hY
  have hs := sitePairs_nonneg_aux l Y x y Ψ
  have hn := nearPairs_nonneg_aux l Y x Ψ
  have hq := sqn_nonneg_aux Ψ
  have hne : y ≠ x := neighbor_ne (by omega) a x y hnb
  have hYx (z : Tor d L) (hz : z ∈ Y) : cellIdx l v z ≠ cellIdx l v x :=
    fun h => hY ⟨z, hz, near_own_cell l hl hL v x z h⟩
  have hYy (z : Tor d L) (hz : z ∈ Y) : cellIdx l v z ≠ cellIdx l v y :=
    fun h => hY ⟨z, hz, near_next_cell l hl hL v x y z a hnb h⟩
  have hyY : y ∉ Y := fun h => hYy y h rfl
  have hyX : y ∉ insert x Y := by simp [hne, hyY]
  obtain ⟨hm4, hK, h2m⟩ := scale_nat d l hd hl
  have hA := cell_card_bounds l (by omega) (by omega) v x x (insert x Y) (by
    intro w hw hwc
    rcases Finset.mem_insert.mp hw with h | h
    · exact h
    · exact absurd hwc (hYx w h))
  have hA' := cell_card_bounds l (by omega) (by omega) v y x (insert x Y) (by
    intro w hw hwc
    rcases Finset.mem_insert.mp hw with h | h
    · exact h
    · exact absurd hwc (hYy w h))
  have hSx : ∀ q ∈ cellSites (cellIdx l v) (insert x Y) (cellIdx l v x), q ∉ insert x Y ∧ Near (4 * l) x q := by
    intro q hq
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hq
    exact ⟨h2, near_own_cell l hl hL v x q h1⟩
  have hSy : ∀ q ∈ cellSites (cellIdx l v) (insert x Y) (cellIdx l v y), q ∉ insert x Y ∧ Near (4 * l) x q := by
    intro q hq
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hq
    exact ⟨h2, near_next_cell l hl hL v x y q a hnb h1⟩
  have hyA' : y ∈ cellSites (cellIdx l v) (insert x Y) (cellIdx l v y) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hyX⟩
  have hlam : (0 : ℝ) < (l : ℝ) ^ d := by
    have : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    positivity
  have hpow : (l : ℝ) ^ (2 * d) = ((l : ℝ) ^ d) ^ 2 := by
    rw [← pow_mul, mul_comm]
  have h2m' : (l : ℝ) ^ d ≤ 2 * ((l ^ d - 1 : ℕ) : ℝ) := by exact_mod_cast h2m
  have hmpos : (0 : ℝ) < ((l ^ d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < l ^ d - 1 by omega)
  have hAr : ((l ^ d - 1 : ℕ) : ℝ) ≤ ((cellSites (cellIdx l v) (insert x Y) (cellIdx l v x)).card : ℝ) := by
    exact_mod_cast hA.2.2.1
  have hAr' : ((l ^ d - 1 : ℕ) : ℝ) ≤ ((cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card : ℝ) := by
    exact_mod_cast hA'.2.2.1
  have hf1 := flips_integral (cellIdx l v) (insert x Y) Ψ hΨ (cellIdx l v x)
  have hf2 := flips_integral (cellIdx l v) (insert x Y) Ψ hΨ (cellIdx l v y)
  have hf3 := flip_integral (cellIdx l v) (insert x Y) Ψ hΨ (cellIdx l v y) y hyA'
  have hb (S : Finset (Tor d L)) (hS : ∀ q ∈ S, q ∉ insert x Y ∧ Near (4 * l) x q)
      (hc : ((l ^ d - 1 : ℕ) : ℝ) ≤ (S.card : ℝ)) :
      32 / (S.card : ℝ) ^ 2 * ∑ p ∈ S, ∑ q ∈ S.erase p, pairE p q Ψ ≤
        128 * (nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2) := by
    have h1 := sum_le_nearPairs l Y S x Ψ hS
    have h2 := scale_two hlam (hmpos.trans_le hc) (h2m'.trans (by linarith)) hn
    calc
      _ ≤ 32 / (S.card : ℝ) ^ 2 * nearPairs l Y x Ψ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 32 * (nearPairs l Y x Ψ / (S.card : ℝ) ^ 2) := by ring
      _ ≤ _ := by linarith
  have hb1 := hf1.2.trans (hb _ hSx hAr)
  have hb2 := hf2.2.trans (hb _ hSy hAr')
  have hb3 : 4 / ((cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card : ℝ) *
      ∑ q ∈ (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).erase y, pairE y q Ψ ≤
        8 * (sitePairs l Y x y Ψ / (l : ℝ) ^ d) := by
    have h1 := sum_le_sitePairs l Y ((cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).erase y) x y Ψ hyX
      (fun q hq => ⟨(Finset.ne_of_mem_erase hq).symm, hSy q (Finset.mem_of_mem_erase hq)⟩)
    have h2 := scale_one hlam (hmpos.trans_le hAr') (h2m'.trans (by linarith)) hs
    calc
      _ ≤ 4 / ((cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card : ℝ) * sitePairs l Y x y Ψ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * (sitePairs l Y x y Ψ / ((cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card : ℝ)) := by ring
      _ ≤ _ := by linarith
  have hb3' := hf3.2.trans hb3
  have hκ4 : 0 < κ ^ 4 := by positivity
  have hκ1 : 1 ≤ 1 / κ ^ 4 := by
    rw [le_div_iff₀ hκ4, one_mul]
    exact pow_le_one₀ hκ.le hκ'
  have hsl : 0 ≤ sitePairs l Y x y Ψ / (l : ℝ) ^ d := by positivity
  have hnl : 0 ≤ nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2 := by positivity
  have hql : 0 ≤ sqn Ψ / ((l : ℝ) ^ d) ^ 2 := by positivity
  -- the contribution of different directions
  obtain ⟨G, hG, hG0, hGb, hGi⟩ : ∃ G : (Tor d L → Label (Tor d L)) → ℝ, Integrable G (allMeasure _ _) ∧
      (∀ ω, 0 ≤ G ω) ∧ (∀ ω, cellIdx l v x ≠ cellIdx l v y →
        8 * (ω (cellIdx l v x)).2.card ≤ (fullCell l v (cellIdx l v x)).card →
        8 * (ω (cellIdx l v y)).2.card ≤ (fullCell l v (cellIdx l v y)).card →
        κ ^ 2 < angle (dirVec (ω (cellIdx l v x)).1) (dirVec (ω (cellIdx l v y)).1) →
        ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖ ^ 2 ≤ G ω) ∧
      ∫ ω, G ω ∂allMeasure _ _ ≤ 4 * C0 * (1 / κ ^ 4) *
        (nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2 + sqn Ψ / ((l : ℝ) ^ d) ^ 2) := by
    by_cases hc : cellIdx l v x = cellIdx l v y
    · refine ⟨fun _ => 0, integrable_zero _ _ _, fun _ => le_rfl, fun _ h => absurd hc h, ?_⟩
      rw [integral_zero]
      positivity
    have hdisj : Disjoint (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x))
        (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)) := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      exact hc ((Finset.mem_filter.mp hz).2.1.symm.trans (Finset.mem_filter.mp hz').2.1)
    have hE := hang (Tor d L) (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x))
      (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)) (l ^ d - 1) κ Ψ hdisj hm4
      hA.2.2.1 hA'.2.2.1 (hA.2.2.2.trans hK) (hA'.2.2.2.trans hK) hκ hκ'
    have hS := sum_le_nearPairs l Y (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x) ∪
        cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)) x Ψ (by
      intro q hq
      rcases Finset.mem_union.mp hq with h | h
      · exact hSx q h
      · exact hSy q h)
    have hE' : C0 / κ ^ 4 * (pairSum (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x) ∪
        cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)) Ψ / ((l ^ d - 1 : ℕ) : ℝ) ^ 2 +
          sqn Ψ / ((l ^ d - 1 : ℕ) : ℝ) ^ 2) ≤ 4 * C0 * (1 / κ ^ 4) *
        (nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2 + sqn Ψ / ((l : ℝ) ^ d) ^ 2) := by
      have h1 : pairSum (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x) ∪
          cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)) Ψ / ((l ^ d - 1 : ℕ) : ℝ) ^ 2 ≤
            nearPairs l Y x Ψ / ((l ^ d - 1 : ℕ) : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hS (by positivity)
      have h2 := scale_two hlam hmpos h2m' hn
      have h3 := scale_two hlam hmpos h2m' hq
      calc
        _ ≤ C0 / κ ^ 4 * (4 * (nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2) + 4 * (sqn Ψ / ((l : ℝ) ^ d) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
        _ = _ := by ring
    have h := angle_integral (cellIdx l v) (insert x Y) Ψ hΨ (cellIdx l v x) (cellIdx l v y) hc κ _ (by
      refine le_of_eq_of_le ?_ (hE.trans hE')
      apply integral_congr_ae
      filter_upwards with p
      by_cases hp : angleCond (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x))
          (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)) κ p.1 p.2
      · exact (ite_eq_left hp).trans (Eq.symm (ite_eq_left hp))
      · exact (ite_eq_right hp).trans (Eq.symm (ite_eq_right hp)))
    refine ⟨_, h.1, fun ω => ite_sq_nonneg _ _ (sq_nonneg _), fun ω _ h1 h2 h3 => ?_, h.2⟩
    have h4 := hA.1
    have h5 := hA'.1
    have h6 := hA.2.2.1
    have h7 := hA'.2.2.1
    rw [ite_eq_left (show angleCond _ _ κ _ _ from ⟨by omega, by omega, h3⟩)]
  refine ⟨fun ω => ((if (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x)).card <
        16 * (ω (cellIdx l v x)).2.card then ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖ ^ 2 else 0) +
      (if (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card <
        16 * (ω (cellIdx l v y)).2.card then ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖ ^ 2 else 0)) +
      ((if y ∈ (ω (cellIdx l v y)).2 ∧ 4 * (ω (cellIdx l v y)).2.card ≤
        (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card then
          ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖ ^ 2 else 0) + G ω),
    (hf1.1.add hf2.1).add (hf3.1.add hG), ?_, ?_, ?_⟩
  · intro ω
    exact add_nonneg (add_nonneg (ite_sq_nonneg _ _ (sq_nonneg _)) (ite_sq_nonneg _ _ (sq_nonneg _)))
      (add_nonneg (ite_sq_nonneg _ _ (sq_nonneg _)) (hG0 ω))
  · intro ω hω
    have h1 := ite_sq_nonneg ((cellSites (cellIdx l v) (insert x Y) (cellIdx l v x)).card <
        16 * (ω (cellIdx l v x)).2.card) _ (sq_nonneg ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖)
    have h2 := ite_sq_nonneg ((cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card <
        16 * (ω (cellIdx l v y)).2.card) _ (sq_nonneg ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖)
    have h3 := ite_sq_nonneg (y ∈ (ω (cellIdx l v y)).2 ∧ 4 * (ω (cellIdx l v y)).2.card ≤
        (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card) _
          (sq_nonneg ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖)
    have h4 := hG0 ω
    have c1 := hA.2.1
    have c2 := hA'.2.1
    have c3 := hA'.1
    have c4 := hA'.2.2.1
    beta_reduce
    rcases hω with h | h | ⟨h, h'⟩ | ⟨h, h', h'', h'''⟩
    · rw [ite_eq_left (show (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x)).card <
        16 * (ω (cellIdx l v x)).2.card by omega)]
      linarith
    · rw [ite_eq_left (show (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card <
        16 * (ω (cellIdx l v y)).2.card by omega)]
      linarith
    · rw [ite_eq_left (show y ∈ (ω (cellIdx l v y)).2 ∧ 4 * (ω (cellIdx l v y)).2.card ≤
        (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card from ⟨h, by omega⟩)]
      linarith
    · have := hGb ω h h' h'' h'''
      linarith
  · have hi : ∫ ω : Tor d L → Label (Tor d L), (((if (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x)).card <
        16 * (ω (cellIdx l v x)).2.card then ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖ ^ 2 else 0) +
      (if (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card <
        16 * (ω (cellIdx l v y)).2.card then ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖ ^ 2 else 0)) +
      ((if y ∈ (ω (cellIdx l v y)).2 ∧ 4 * (ω (cellIdx l v y)).2.card ≤
        (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card then
          ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖ ^ 2 else 0) + G ω)) ∂allMeasure _ _ = _ :=
      (integral_add (hf1.1.add hf2.1) (hf3.1.add hG)).trans
        (congrArg₂ (· + ·) (integral_add hf1.1 hf2.1) (integral_add hf3.1 hG))
    refine (le_of_eq hi).trans ((add_le_add (add_le_add hb1 hb2) (add_le_add hb3' hGi)).trans ?_)
    rw [hpow]
    have e1 : 256 * (nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2) ≤
        1 / κ ^ 4 * (256 * (nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2)) := le_mul_of_one_le_left (by positivity) hκ1
    have e2 : 8 * (sitePairs l Y x y Ψ / (l : ℝ) ^ d) ≤
        1 / κ ^ 4 * (8 * (sitePairs l Y x y Ψ / (l : ℝ) ^ d)) := le_mul_of_one_le_left (by positivity) hκ1
    have e3 : (264 + 4 * C0) / κ ^ 4 * (sitePairs l Y x y Ψ / (l : ℝ) ^ d +
        nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2 + sqn Ψ / ((l : ℝ) ^ d) ^ 2) =
        1 / κ ^ 4 * (256 * (nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2)) +
        1 / κ ^ 4 * (8 * (sitePairs l Y x y Ψ / (l : ℝ) ^ d)) +
        4 * C0 * (1 / κ ^ 4) * (nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2 + sqn Ψ / ((l : ℝ) ^ d) ^ 2) +
        1 / κ ^ 4 * ((256 + 4 * C0) * (sitePairs l Y x y Ψ / (l : ℝ) ^ d) +
          8 * (nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2) + 264 * (sqn Ψ / ((l : ℝ) ^ d) ^ 2)) := by ring
    have e4 : 0 ≤ 1 / κ ^ 4 * ((256 + 4 * C0) * (sitePairs l Y x y Ψ / (l : ℝ) ^ d) +
          8 * (nearPairs l Y x Ψ / ((l : ℝ) ^ d) ^ 2) + 264 * (sqn Ψ / ((l : ℝ) ^ d) ^ 2)) := by positivity
    rw [e3]
    linarith

private lemma marked_site_far (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] (l : ℕ) (v : Tor d L) (κ : ℝ)
        (Y : Finset (Tor d L)) (g : Tor d L → Cfg (Tor d L) → ℂ)
        (x : Tor d L),
        5 ≤ l → 16 * l ≤ L → 0 < κ → κ ≤ 1 → IsHoleFamily Y g →
        (¬∃ z ∈ Y, Near (4 * l) x z) →
        ∫ ω, (if ∃ a, droppedBond l v κ ω Y a x ∨
            droppedBond l v κ ω Y a (x - Pi.single a 1) then
          ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
          C / κ ^ 4 *
            ((∑ a, (sitePairs l Y x (x + Pi.single a 1) (g x) +
              sitePairs l Y x (x - Pi.single a 1) (g x))) / (l : ℝ) ^ d +
              nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d) +
              sqn (g x) / (l : ℝ) ^ (2 * d)) := by
  obtain ⟨C, hC, hest⟩ := neighbor_bound d hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨2 * d * C, by positivity, ?_⟩
  intro L _ l v κ Y g x hl hL hκ hκ' hg hY
  choose F hFi hF0 hFb hFe using fun a : Fin d =>
    hest L l v κ Y (g x) a x (x + Pi.single a 1) hl hL hκ hκ' (hg.2 x) (Or.inl rfl) hY
  choose F' hFi' hF0' hFb' hFe' using fun a : Fin d =>
    hest L l v κ Y (g x) a x (x - Pi.single a 1) hl hL hκ hκ' (hg.2 x) (Or.inr rfl) hY
  have hs (y : Tor d L) := sitePairs_nonneg_aux l Y x y (g x)
  have hn := nearPairs_nonneg_aux l Y x (g x)
  have hq := sqn_nonneg_aux (g x)
  have hsumi : Integrable (fun ω => ∑ a, (F a ω + F' a ω)) (allMeasure (Tor d L) (Tor d L)) :=
    integrable_finsetSum _ fun a _ => (hFi a).add (hFi' a)
  have hle (ω : Tor d L → Label (Tor d L)) :
      (if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1) then
          ‖amplAt l v Y g ω x‖ ^ 2 else 0) ≤ ∑ a, (F a ω + F' a ω) := by
    have hnn : ∀ a ∈ (Finset.univ : Finset (Fin d)), 0 ≤ F a ω + F' a ω :=
      fun a _ => add_nonneg (hF0 a ω) (hF0' a ω)
    split_ifs with h
    · by_cases hxB : x ∈ (ω (cellIdx l v x)).2
      · have h0 : amplAt l v Y g ω x = 0 := by
          apply ampl_zero_of_not_subset _ _ ω _ (cellIdx l v x)
          intro hsub
          exact not_mem_cellSites_self _ Y x _ (hsub hxB)
        rw [h0, norm_zero]
        simpa using Finset.sum_nonneg hnn
      · obtain ⟨a, ha⟩ := h
        have hYa (y : Tor d L) (hy : y = x + Pi.single a 1 ∨ y = x - Pi.single a 1) (z : Tor d L) (hz : z ∈ Y) :
            cellIdx l v z ≠ cellIdx l v x ∧ cellIdx l v z ≠ cellIdx l v y :=
          ⟨fun h => hY ⟨z, hz, near_own_cell l hl hL v x z h⟩,
            fun h => hY ⟨z, hz, near_next_cell l hl hL v x y z a hy h⟩⟩
        refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_univ a))
        rcases ha with ha | ha
        · exact (hFb a ω (badPair_of_dropped_left l v κ ω Y a x hxB (hYa _ (Or.inl rfl)) ha)).trans
            (le_add_of_nonneg_right (hF0' a ω))
        · exact (hFb' a ω (badPair_of_dropped_right l v κ ω Y a x hxB (hYa _ (Or.inr rfl)) ha)).trans
            (le_add_of_nonneg_left (hF0 a ω))
    · exact Finset.sum_nonneg hnn
  have hint : ∫ ω, (∑ a, (F a ω + F' a ω)) ∂allMeasure (Tor d L) (Tor d L) =
      ∑ a, (∫ ω, F a ω ∂allMeasure (Tor d L) (Tor d L) + ∫ ω, F' a ω ∂allMeasure (Tor d L) (Tor d L)) := by
    refine (integral_finsetSum Finset.univ fun a _ => (hFi a).add (hFi' a)).trans ?_
    exact Finset.sum_congr rfl fun a _ => integral_add (hFi a) (hFi' a)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ite_sq_nonneg _ _ (sq_nonneg _)) hsumi
    (Filter.Eventually.of_forall hle)).trans ?_
  rw [hint]
  have hN : 0 ≤ nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d) + sqn (g x) / (l : ℝ) ^ (2 * d) := by positivity
  have hS : 0 ≤ (∑ a, (sitePairs l Y x (x + Pi.single a 1) (g x) +
      sitePairs l Y x (x - Pi.single a 1) (g x))) / (l : ℝ) ^ d :=
    div_nonneg (Finset.sum_nonneg fun a _ => add_nonneg (hs _) (hs _)) (by positivity)
  calc
    _ ≤ ∑ a : Fin d, (C / κ ^ 4 * ((sitePairs l Y x (x + Pi.single a 1) (g x) +
          sitePairs l Y x (x - Pi.single a 1) (g x)) / (l : ℝ) ^ d) +
        C / κ ^ 4 * (2 * (nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d) + sqn (g x) / (l : ℝ) ^ (2 * d)))) := by
      apply Finset.sum_le_sum
      intro a _
      refine (add_le_add (hFe a) (hFe' a)).trans (le_of_eq ?_)
      ring
    _ = C / κ ^ 4 * ((∑ a, (sitePairs l Y x (x + Pi.single a 1) (g x) +
          sitePairs l Y x (x - Pi.single a 1) (g x))) / (l : ℝ) ^ d +
        2 * d * (nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d) + sqn (g x) / (l : ℝ) ^ (2 * d))) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ C / κ ^ 4 * (2 * d * ((∑ a, (sitePairs l Y x (x + Pi.single a 1) (g x) +
          sitePairs l Y x (x - Pi.single a 1) (g x))) / (l : ℝ) ^ d) +
        2 * d * (nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d) + sqn (g x) / (l : ℝ) ^ (2 * d))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (le_mul_of_one_le_left hS (by linarith)) le_rfl
    _ = _ := by ring

/-- The probability that `x` is an end of a dropped bond (Proposition 4.1). -/
theorem marked_site (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (l : ℕ) (v : Tor d L) (κ : ℝ) (Y : Finset (Tor d L))
    (g : Tor d L → Cfg (Tor d L) → ℂ) (x : Tor d L), 5 ≤ l → 16 * l ≤ L → 0 < κ → κ ≤ 1 → IsHoleFamily Y g →
    Integrable (fun ω => if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1) then
      ‖amplAt l v Y g ω x‖ ^ 2 else 0) (allMeasure _ _) ∧
    ∫ ω, (if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1) then
      ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
      (if ∃ z ∈ Y, Near (4 * l) x z then sqn (g x) else 0) +
        C / κ ^ 4 * ((∑ a, (sitePairs l Y x (x + Pi.single a 1) (g x) + sitePairs l Y x (x - Pi.single a 1) (g x))) /
          (l : ℝ) ^ d + nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d) + sqn (g x) / (l : ℝ) ^ (2 * d)) := by
  obtain ⟨C, hC, hest⟩ := marked_site_far d hd
  refine ⟨C, hC, ?_⟩
  intro L inst l v κ Y g x hl hL hκ hκ' hg
  have hb :
      Integrable (fun ω => if ∃ a, droppedBond l v κ ω Y a x ∨
          droppedBond l v κ ω Y a (x - Pi.single a 1) then
        ‖amplAt l v Y g ω x‖ ^ 2 else 0) (allMeasure _ _) ∧
      ∫ ω, (if ∃ a, droppedBond l v κ ω Y a x ∨
          droppedBond l v κ ω Y a (x - Pi.single a 1) then
        ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _ ≤ sqn (g x) := by
    simpa only [amplAt] using
      (restricted_ampl_integral (cellIdx l v) (insert x Y)
        (g x) (hg.2 x)
        (fun ω => ∃ a, droppedBond l v κ ω Y a x ∨
          droppedBond l v κ ω Y a (x - Pi.single a 1))
        (measurable_marked_event l v κ Y x))
  refine ⟨hb.1, ?_⟩
  by_cases hnear : ∃ z ∈ Y, Near (4 * l) x z
  · have hsum :
        0 ≤ ∑ a : Fin d,
          (sitePairs l Y x (x + Pi.single a 1) (g x) +
            sitePairs l Y x (x - Pi.single a 1) (g x)) := by
      apply Finset.sum_nonneg
      intro a ha
      exact add_nonneg
        (sitePairs_nonneg_aux l Y x (x + Pi.single a 1) (g x))
        (sitePairs_nonneg_aux l Y x (x - Pi.single a 1) (g x))
    have hn := nearPairs_nonneg_aux l Y x (g x)
    have hq := sqn_nonneg_aux (g x)
    have hrest :
        0 ≤ C / κ ^ 4 *
          ((∑ a, (sitePairs l Y x (x + Pi.single a 1) (g x) +
            sitePairs l Y x (x - Pi.single a 1) (g x))) / (l : ℝ) ^ d +
            nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d) +
            sqn (g x) / (l : ℝ) ^ (2 * d)) := by
      positivity
    rw [ite_eq_left hnear]
    exact hb.2.trans (le_add_of_nonneg_right hrest)
  · simpa only [ite_eq_right hnear, zero_add] using
      hest L l v κ Y g x hl hL hκ hκ' hg hnear

end HubbardDoping.Body
