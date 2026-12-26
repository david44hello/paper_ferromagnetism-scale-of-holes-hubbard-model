-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Defs
public import HubbardDoping.Spin.OneCell
public import HubbardDoping.Spin.Moments

/-!
# Section 4.3: The Spins (Theorem 1.2(ii) for `H_{tJ}` and `U = ∞`, plus Hook D-6)

Establishes:
- Hook D-6: Pointwise-in-`X` cell spin identity `(L3)` / equation (3.1):
  `⟨S_D · S_{D'}⟩ = ∫ ‖f_ω(X)‖^2 (j_D + 1) (j_{D'} + 1) n_D · n_{D'} dω`
- Reflection isometry relating `blochVec (conj χ)` and `blochVec χ` (`(n_x, -n_y, n_z)`)
- Cell-sum approximation `S'_W = ∑_{D ⊂ W} S_D` vs `S_W`, diagonal error `C ℓ^d R^d l^d`
- Upper bound `S_W^2 ≤ (|W|/2) (|W|/2 + 1)` and commutation `[1_A, S_W^2] = 0`
-/

@[expose] public section

noncomputable section

namespace HubbardFerro.Spins

open MeasureTheory HubbardCoexistence HubbardDoping.Spin
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

/-- **Complex-conjugation reflection isometry (Section 4.3 / Hook 3):**
For any unit vector `χ : Fin 2 → ℂ`, the Bloch vector of `conj χ` is `(n_0, -n_1, n_2)`,
which preserves Euclidean distance `|n(conj χ) - n(conj χ')| = |n(χ) - n(χ')|`. -/
theorem blochVec_conj_reflection (χ : Fin 2 → ℂ) :
    blochVec (fun i => conj (χ i)) 0 = blochVec χ 0 ∧
    blochVec (fun i => conj (χ i)) 1 = -blochVec χ 1 ∧
    blochVec (fun i => conj (χ i)) 2 = blochVec χ 2 := by
  have hp0 : pauli 0 = !![0, 1; 1, 0] := rfl
  have hp1 : pauli 1 = !![0, -Complex.I; Complex.I, 0] := rfl
  have hp2 : pauli 2 = !![1, 0; 0, -1] := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp [blochVec, hp0, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Complex.star_def, Complex.mul_re, Complex.mul_im]
  · simp [blochVec, hp1, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Complex.star_def, Complex.mul_re, Complex.mul_im]
    ring
  · simp [blochVec, hp2, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Complex.star_def, Complex.mul_re, Complex.mul_im]

theorem blochVec_conj_dist_eq (χ χ' : Fin 2 → ℂ) :
    ∑ a : Fin 3, (blochVec (fun i => conj (χ i)) a - blochVec (fun i => conj (χ' i)) a) ^ 2 =
      ∑ a : Fin 3, (blochVec χ a - blochVec χ' a) ^ 2 := by
  have h1 := blochVec_conj_reflection χ
  have h2 := blochVec_conj_reflection χ'
  rw [Fin.sum_univ_three, Fin.sum_univ_three, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
  ring

/-! ## Helper lemmas for cell spin integrals -/

private lemma finite_spectrum_real {N : Type*} [Fintype N] [DecidableEq N]
    (M : Matrix N N ℂ) : (spectrum ℝ M).Finite := by
  obtain ⟨p, hp_monic, hp_eval⟩ := IsIntegral.of_finite ℝ M
  have hp_aeval : Polynomial.aeval M p = 0 := by
    rw [Polynomial.aeval_def]
    exact hp_eval
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  refine (p.roots.toFinset.finite_toSet).subset fun r hr => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne,
    Polynomial.IsRoot.def]
  by_contra hpr
  have hdvd : Polynomial.X - Polynomial.C r ∣ p - Polynomial.C (p.eval r) :=
    Polynomial.dvd_iff_isRoot.mpr (by simp)
  rcases hdvd with ⟨q, hq⟩
  have h1 : (M - algebraMap ℝ (Matrix N N ℂ) r) * Polynomial.aeval M q =
      -algebraMap ℝ (Matrix N N ℂ) (p.eval r) := by
    have := congrArg (Polynomial.aeval M) hq
    simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hp_aeval,
      zero_sub] at this
    exact this.symm
  have h2 : Polynomial.aeval M q * (M - algebraMap ℝ (Matrix N N ℂ) r) =
      -algebraMap ℝ (Matrix N N ℂ) (p.eval r) := by
    have hq' : p - Polynomial.C (p.eval r) = q * (Polynomial.X - Polynomial.C r) := by
      rw [hq, mul_comm]
    have := congrArg (Polynomial.aeval M) hq'
    simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hp_aeval,
      zero_sub] at this
    exact this.symm
  let u : Matrix N N ℂ :=
    algebraMap ℝ (Matrix N N ℂ) (p.eval r)⁻¹ * Polynomial.aeval M q
  have hu1 : (algebraMap ℝ (Matrix N N ℂ) r - M) * u = 1 := by
    have hsub : algebraMap ℝ (Matrix N N ℂ) r - M = -(M - algebraMap ℝ (Matrix N N ℂ) r) := by
      abel
    rw [hsub, neg_mul]
    have hcomm := Algebra.commutes (p.eval r)⁻¹ (M - algebraMap ℝ (Matrix N N ℂ) r)
    calc -((M - algebraMap ℝ (Matrix N N ℂ) r) *
            (algebraMap ℝ (Matrix N N ℂ) (p.eval r)⁻¹ * Polynomial.aeval M q))
        = -(algebraMap ℝ (Matrix N N ℂ) (p.eval r)⁻¹ *
            ((M - algebraMap ℝ (Matrix N N ℂ) r) * Polynomial.aeval M q)) := by
          rw [← mul_assoc, ← hcomm, mul_assoc]
      _ = algebraMap ℝ (Matrix N N ℂ) ((p.eval r)⁻¹ * p.eval r) := by
          rw [h1, mul_neg, neg_neg, map_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hpr, map_one]
  have hu2 : u * (algebraMap ℝ (Matrix N N ℂ) r - M) = 1 := by
    have hsub : algebraMap ℝ (Matrix N N ℂ) r - M = -(M - algebraMap ℝ (Matrix N N ℂ) r) := by
      abel
    rw [hsub, mul_neg]
    calc -(algebraMap ℝ (Matrix N N ℂ) (p.eval r)⁻¹ * Polynomial.aeval M q *
            (M - algebraMap ℝ (Matrix N N ℂ) r))
        = -(algebraMap ℝ (Matrix N N ℂ) (p.eval r)⁻¹ *
            (Polynomial.aeval M q * (M - algebraMap ℝ (Matrix N N ℂ) r))) := by
          rw [mul_assoc]
      _ = algebraMap ℝ (Matrix N N ℂ) ((p.eval r)⁻¹ * p.eval r) := by
          rw [h2, mul_neg, neg_neg, map_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hpr, map_one]
  exact hr ⟨⟨algebraMap ℝ (Matrix N N ℂ) r - M, u, hu1, hu2⟩, rfl⟩

private lemma continuous_list_prod_linear (lam : ℝ) (l : List ℝ) :
    Continuous fun x : ℝ => (l.map fun ν => (lam - ν)⁻¹ * (x - ν)).prod := by
  induction l with
  | nil => exact continuous_const
  | cons μ s ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (continuous_const.mul (continuous_id.sub continuous_const)).mul ih

private lemma cfc_list_prod_linear {N : Type*} [Fintype N] [DecidableEq N]
    (M : Matrix N N ℂ) (hM : IsSelfAdjoint M) (lam : ℝ) (l : List ℝ) :
    cfc (fun x : ℝ => (l.map fun μ => (lam - μ)⁻¹ * (x - μ)).prod) M =
      (l.map fun μ =>
        algebraMap ℝ (Matrix N N ℂ) (lam - μ)⁻¹ * (M - algebraMap ℝ (Matrix N N ℂ) μ)).prod := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    rw [cfc_const (1 : ℝ) M (ha := hM), map_one]
  | cons μ s ih =>
    have h1 : (fun x : ℝ => ((μ :: s).map fun ν => (lam - ν)⁻¹ * (x - ν)).prod) =
        fun x : ℝ => ((lam - μ)⁻¹ * (x - μ)) * (s.map fun ν => (lam - ν)⁻¹ * (x - ν)).prod := by
      ext x
      simp only [List.map_cons, List.prod_cons]
    rw [h1, List.map_cons, List.prod_cons]
    have hc1 : ContinuousOn (fun x : ℝ => (lam - μ)⁻¹ * (x - μ)) (spectrum ℝ M) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    have hc2 : ContinuousOn (fun x : ℝ => (s.map fun ν => (lam - ν)⁻¹ * (x - ν)).prod)
        (spectrum ℝ M) := (continuous_list_prod_linear lam s).continuousOn
    rw [cfc_mul (hf := hc1) (hg := hc2), ih]
    congr 1
    have hc_a : ContinuousOn (fun _ : ℝ => (lam - μ)⁻¹) (spectrum ℝ M) :=
      continuous_const.continuousOn
    have hc_b : ContinuousOn (fun x : ℝ => x - μ) (spectrum ℝ M) :=
      (continuous_id.sub continuous_const).continuousOn
    have hc_id : ContinuousOn (fun x : ℝ => x) (spectrum ℝ M) :=
      continuous_id.continuousOn
    have hc_mu : ContinuousOn (fun _ : ℝ => μ) (spectrum ℝ M) :=
      continuous_const.continuousOn
    rw [cfc_mul (hf := hc_a) (hg := hc_b), cfc_const (lam - μ)⁻¹ M (ha := hM),
      cfc_sub (hf := hc_id) (hg := hc_mu), cfc_id' ℝ M (ha := hM),
      cfc_const μ M (ha := hM)]

private lemma specProj_eq_list_prod {N : Type*} [Fintype N] [DecidableEq N]
    (M : Matrix N N ℂ) (hM : IsSelfAdjoint M) (lam : ℝ) :
    let l := ((finite_spectrum_real M).toFinset.erase lam).toList
    specProj M lam =
      (l.map fun μ =>
        algebraMap ℝ (Matrix N N ℂ) (lam - μ)⁻¹ * (M - algebraMap ℝ (Matrix N N ℂ) μ)).prod := by
  intro l
  rw [specProj, ← cfc_list_prod_linear M hM lam l]
  refine cfc_congr fun x hx => ?_
  have hxs : x ∈ (finite_spectrum_real M).toFinset := (finite_spectrum_real M).mem_toFinset.mpr hx
  by_cases hxl : x = lam
  · subst hxl
    rw [if_pos rfl]
    symm
    have hprod1 : ∀ l' : List ℝ, (∀ μ ∈ l', μ ≠ x) →
        (l'.map fun μ => (x - μ)⁻¹ * (x - μ)).prod = 1 := by
      intro l'
      induction l' with
      | nil => intro _; rfl
      | cons μ s ih =>
        intro h
        rw [List.map_cons, List.prod_cons,
          inv_mul_cancel₀ (sub_ne_zero.mpr (h μ (by simp)).symm), one_mul]
        exact ih fun ν hν => h ν (by simp [hν])
    exact hprod1 l fun μ hμ => Finset.ne_of_mem_erase (Finset.mem_toList.mp hμ)
  · rw [if_neg hxl]
    symm
    have hxl_mem : x ∈ l := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hxl, hxs⟩)
    have hprod0 : ∀ l' : List ℝ, x ∈ l' →
        (l'.map fun μ => (lam - μ)⁻¹ * (x - μ)).prod = 0 := by
      intro l'
      induction l' with
      | nil => intro h; cases h
      | cons μ s ih =>
        intro h
        rw [List.map_cons, List.prod_cons]
        rcases List.mem_cons.mp h with rfl | hs
        · simp
        · rw [ih hs, mul_zero]
    exact hprod0 l hxl_mem

private lemma commute_list_prod_left {R : Type*} [Ring R]
    (l : List R) (b : R) (h : ∀ a ∈ l, Commute a b) :
    Commute l.prod b := by
  induction l with
  | nil => simpa using Commute.one_left b
  | cons a s ih =>
    rw [List.prod_cons]
    exact (h a (by simp)).mul_left (ih fun x hx => h x (by simp [hx]))

private lemma commute_finset_sum_left {R ι : Type*} [Ring R]
    (s : Finset ι) (f : ι → R) (b : R) (h : ∀ i ∈ s, Commute (f i) b) :
    Commute (∑ i ∈ s, f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Commute.zero_left b
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add_left
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma specProj_commute {N : Type*} [Fintype N] [DecidableEq N]
    (M B : Matrix N N ℂ) (hM : IsSelfAdjoint M) (hMB : Commute M B) (lam : ℝ) :
    Commute (specProj M lam) B := by
  rw [specProj_eq_list_prod M hM lam]
  refine commute_list_prod_left _ B fun a ha => ?_
  rcases List.mem_map.mp ha with ⟨μ, _, rfl⟩
  have hc1 : Commute (algebraMap ℝ (Matrix N N ℂ) (lam - μ)⁻¹) B :=
    Algebra.commutes (lam - μ)⁻¹ B
  have hc2 : Commute (algebraMap ℝ (Matrix N N ℂ) μ) B :=
    Algebra.commutes μ B
  exact hc1.mul_left (hMB.sub_left hc2)

private lemma sigma_star (a : Fin 3) : star (sigma a) = sigma a := by
  have hs0 : sigma 0 = !![0, 1; 1, 0] := rfl
  have hs1 : sigma 1 = !![0, -Complex.I; Complex.I, 0] := rfl
  have hs2 : sigma 2 = !![1, 0; 0, -1] := rfl
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [hs0, hs1, hs2, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]

private lemma siteOp_star {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    star (siteOp x m) = siteOp x (star m) := by
  ext σ τ
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, siteOp, Matrix.of_apply]
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · have h' : ∀ y, y ≠ x → τ y = σ y := fun y hy => (h y hy).symm
    rw [if_pos h', if_pos h]
  · have h' : ¬ ∀ y, y ≠ x → τ y = σ y := fun hc => h fun y hy => (hc y hy).symm
    rw [if_neg h', if_neg h, star_zero]

private lemma spinA_star {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (a : Fin 3) :
    star (spinA A a) = spinA A a := by
  unfold spinA
  rw [star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [siteOp_star, star_smul, sigma_star]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf]

private lemma totSq_selfAdjoint {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) : IsSelfAdjoint (totSq A) := by
  show star (totSq A) = totSq A
  unfold totSq
  rw [star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [star_mul, spinA_star]

private def res {V : Type*} [DecidableEq V] (A : Finset V) (σ : Cfg V) : Cfg V :=
  fun y => if y ∈ A then σ y else 0

private def diagSignOp {V : Type*} [Fintype V] [DecidableEq V] (y : V) : Op V :=
  Matrix.diagonal fun σ : Cfg V => if σ y = 0 then (1 : ℂ) else -1

private def flipSiteCfg {V : Type*} [DecidableEq V] (y : V) (σ : Cfg V) : Cfg V :=
  Function.update σ y (1 - σ y)

private lemma flipSiteCfg_invol {V : Type*} [DecidableEq V] (y : V) (σ : Cfg V) :
    flipSiteCfg y (flipSiteCfg y σ) = σ := by
  ext z
  unfold flipSiteCfg
  by_cases hz : z = y
  · subst hz
    simp only [Function.update_self]
    generalize σ z = a
    fin_cases a <;> rfl
  · simp [hz]

private def flipSiteOp {V : Type*} [Fintype V] [DecidableEq V] (y : V) : Op V :=
  Matrix.of fun σ τ : Cfg V => if τ = flipSiteCfg y σ then (1 : ℂ) else 0

private lemma siteOp_commute_diagSignOp {V : Type*} [Fintype V] [DecidableEq V]
    {x y : V} (hxy : x ≠ y) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (siteOp x m) (diagSignOp y) := by
  show siteOp x m * diagSignOp y = diagSignOp y * siteOp x m
  ext σ τ
  simp only [diagSignOp, Matrix.mul_diagonal, Matrix.diagonal_mul, siteOp, Matrix.of_apply]
  by_cases h : ∀ z, z ≠ x → σ z = τ z
  · have hy : σ y = τ y := h y hxy.symm
    rw [if_pos h, hy, mul_comm]
  · simp [h]

private lemma siteOp_commute_flipSiteOp {V : Type*} [Fintype V] [DecidableEq V]
    {x y : V} (hxy : x ≠ y) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (siteOp x m) (flipSiteOp y) := by
  show siteOp x m * flipSiteOp y = flipSiteOp y * siteOp x m
  ext σ τ
  have h1 : (siteOp x m * flipSiteOp y) σ τ = siteOp x m σ (flipSiteCfg y τ) := by
    simp only [Matrix.mul_apply, flipSiteOp, Matrix.of_apply]
    rw [Finset.sum_eq_single (flipSiteCfg y τ)]
    · simp [flipSiteCfg_invol]
    · intro κ _ hne
      rw [if_neg, mul_zero]
      intro hτ
      apply hne
      rw [hτ, flipSiteCfg_invol]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (flipSiteOp y * siteOp x m) σ τ = siteOp x m (flipSiteCfg y σ) τ := by
    simp only [Matrix.mul_apply, flipSiteOp, Matrix.of_apply]
    rw [Finset.sum_eq_single (flipSiteCfg y σ)]
    · simp
    · intro κ _ hne
      rw [if_neg hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]
  simp only [siteOp, Matrix.of_apply]
  have hx1 : flipSiteCfg y τ x = τ x := by simp [flipSiteCfg, hxy]
  have hx2 : flipSiteCfg y σ x = σ x := by simp [flipSiteCfg, hxy]
  have hiff : (∀ z, z ≠ x → σ z = flipSiteCfg y τ z) ↔
      (∀ z, z ≠ x → flipSiteCfg y σ z = τ z) := by
    constructor <;> intro h z hz
    · by_cases hzy : z = y
      · subst hzy
        have h' := h z hz
        simp only [flipSiteCfg, Function.update_self] at h' ⊢
        generalize σ z = a at h' ⊢
        generalize τ z = b at h' ⊢
        fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h' (by decide)
      · simpa [flipSiteCfg, hzy] using h z hz
    · by_cases hzy : z = y
      · subst hzy
        have h' := h z hz
        simp only [flipSiteCfg, Function.update_self] at h' ⊢
        generalize σ z = a at h' ⊢
        generalize τ z = b at h' ⊢
        fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h' (by decide)
      · simpa [flipSiteCfg, hzy] using h z hz
  by_cases hc : ∀ z, z ≠ x → σ z = flipSiteCfg y τ z
  · rw [if_pos hc, if_pos (hiff.mp hc), hx1, hx2]
  · rw [if_neg hc, if_neg (mt hiff.mpr hc)]

private lemma spinProj_commute_diagSignOp {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (k : ℕ) {y : V} (hy : y ∉ A) :
    Commute (spinProj A k) (diagSignOp y) := by
  unfold spinProj
  refine specProj_commute (totSq A) (diagSignOp y) (totSq_selfAdjoint A) ?_ _
  unfold totSq
  refine commute_finset_sum_left _ _ _ fun a _ => ?_
  have hsp : Commute (spinA A a) (diagSignOp y) :=
    commute_finset_sum_left _ _ _ fun x hx =>
      siteOp_commute_diagSignOp (fun (hxy : x = y) => hy (hxy ▸ hx)) _
  exact hsp.mul_left hsp

private lemma spinProj_commute_flipSiteOp {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (k : ℕ) {y : V} (hy : y ∉ A) :
    Commute (spinProj A k) (flipSiteOp y) := by
  unfold spinProj
  refine specProj_commute (totSq A) (flipSiteOp y) (totSq_selfAdjoint A) ?_ _
  unfold totSq
  refine commute_finset_sum_left _ _ _ fun a _ => ?_
  have hsp : Commute (spinA A a) (flipSiteOp y) :=
    commute_finset_sum_left _ _ _ fun x hx =>
      siteOp_commute_flipSiteOp (fun (hxy : x = y) => hy (hxy ▸ hx)) _
  exact hsp.mul_left hsp

private lemma spinProj_block {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (k : ℕ) (σ τ : Cfg V)
    (h : ¬ ∀ y, y ∉ A → σ y = τ y) : spinProj A k σ τ = 0 := by
  push_neg at h
  rcases h with ⟨y, hy, hne⟩
  have hcomm := spinProj_commute_diagSignOp A k hy
  have hent := congrFun (congrFun hcomm.eq σ) τ
  simp only [diagSignOp, Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
  generalize hσ : σ y = a at hent hne
  generalize hτ : τ y = b at hent hne
  fin_cases a <;> fin_cases b
  · exact absurd rfl hne
  · rw [if_neg (by decide), if_pos (by decide)] at hent
    linear_combination -hent / 2
  · rw [if_pos (by decide), if_neg (by decide)] at hent
    linear_combination hent / 2
  · exact absurd rfl hne

private lemma spinProj_flip_one {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (k : ℕ) {y : V} (hy : y ∉ A) (σ τ : Cfg V) :
    spinProj A k (flipSiteCfg y σ) (flipSiteCfg y τ) = spinProj A k σ τ := by
  have hcomm := spinProj_commute_flipSiteOp A k hy
  have hent := congrFun (congrFun hcomm.eq σ) (flipSiteCfg y τ)
  have h1 : (spinProj A k * flipSiteOp y) σ (flipSiteCfg y τ) = spinProj A k σ τ := by
    simp only [Matrix.mul_apply, flipSiteOp, Matrix.of_apply]
    rw [Finset.sum_eq_single τ]
    · simp
    · intro κ _ hne
      rw [if_neg, mul_zero]
      intro heq
      apply hne
      have := congrArg (flipSiteCfg y) heq
      simpa [flipSiteCfg_invol] using this.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (flipSiteOp y * spinProj A k) σ (flipSiteCfg y τ) =
      spinProj A k (flipSiteCfg y σ) (flipSiteCfg y τ) := by
    simp only [Matrix.mul_apply, flipSiteOp, Matrix.of_apply]
    rw [Finset.sum_eq_single (flipSiteCfg y σ)]
    · simp
    · intro κ _ hne
      rw [if_neg hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2] at hent
  exact hent.symm

private lemma spinProj_flip_finset {V : Type*} [Fintype V] [DecidableEq V]
    (A s : Finset V) (hs : Disjoint s A) (k : ℕ) (σ τ : Cfg V) :
    spinProj A k (fun y => if y ∈ s then 1 - σ y else σ y)
      (fun y => if y ∈ s then 1 - τ y else τ y) = spinProj A k σ τ := by
  induction s using Finset.induction_on generalizing σ τ with
  | empty => simp
  | @insert y s hy ih =>
    have hyA : y ∉ A := Finset.disjoint_left.mp hs (Finset.mem_insert_self y s)
    have hsA : Disjoint s A := Finset.disjoint_of_subset_left (Finset.subset_insert y s) hs
    have hσ : (fun z => if z ∈ insert y s then 1 - σ z else σ z) =
        flipSiteCfg y (fun z => if z ∈ s then 1 - σ z else σ z) := by
      ext z
      unfold flipSiteCfg
      by_cases hzy : z = y
      · subst hzy; simp [hy]
      · simp [hzy]
    have hτ : (fun z => if z ∈ insert y s then 1 - τ z else τ z) =
        flipSiteCfg y (fun z => if z ∈ s then 1 - τ z else τ z) := by
      ext z
      unfold flipSiteCfg
      by_cases hzy : z = y
      · subst hzy; simp [hy]
      · simp [hzy]
    rw [hσ, hτ, spinProj_flip_one A k hyA, ih hsA]

private lemma spinProj_mulVec_res {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (k : ℕ) (ρ : Cfg V → ℂ) (hρ : ∀ σ, ρ σ = ρ (res A σ)) (σ : Cfg V) :
    (spinProj A k *ᵥ ρ) σ = (spinProj A k *ᵥ ρ) (res A σ) := by
  let s : Finset V := Finset.univ.filter fun y => y ∉ A ∧ σ y = 1
  have hsA : Disjoint s A := by
    rw [Finset.disjoint_left]
    intro y hy
    exact (Finset.mem_filter.mp hy).2.1
  let φ : Cfg V → Cfg V := fun κ y => if y ∈ s then 1 - κ y else κ y
  have hφ_invol : ∀ κ, φ (φ κ) = κ := by
    intro κ
    ext y
    dsimp [φ]
    split_ifs
    · generalize κ y = a
      fin_cases a <;> rfl
    · rfl
  have hφσ : φ σ = res A σ := by
    ext y
    dsimp [φ, res, s]
    by_cases hyA : y ∈ A
    · simp [hyA]
    · simp only [hyA, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, not_false_eq_true]
      generalize σ y = a
      fin_cases a <;> decide
  have hφ_res : ∀ κ, res A (φ κ) = res A κ := by
    intro κ
    ext y
    dsimp [φ, res]
    by_cases hyA : y ∈ A
    · have hys : y ∉ s := Finset.disjoint_right.mp hsA hyA
      simp [hyA, hys]
    · simp [hyA]
  let e : Cfg V ≃ Cfg V := ⟨φ, φ, hφ_invol, hφ_invol⟩
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp e (fun κ => spinProj A k σ κ * ρ κ)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have h1 : spinProj A k σ (φ κ) = spinProj A k (res A σ) κ := by
    rw [← spinProj_flip_finset A s hsA k σ (φ κ)]
    change spinProj A k (φ σ) (φ (φ κ)) = spinProj A k (res A σ) κ
    rw [hφσ, hφ_invol]
  have h2 : ρ (φ κ) = ρ κ := by
    rw [hρ (φ κ), hφ_res, ← hρ κ]
  exact congrArg₂ (· * ·) h1 h2

private lemma prodVec_res {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (χ : Fin 2 → ℂ) (B : Finset V) (σ : Cfg V) :
    prodVec A χ B σ = prodVec A χ B (res A σ) := by
  unfold prodVec res
  refine Finset.prod_congr rfl fun y hy => ?_
  simp [hy]

private lemma cellVec_res {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (p : Label V) (σ : Cfg V) :
    cellVec A p σ = cellVec A p (res A σ) := by
  unfold cellVec
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    exact spinProj_mulVec_res A (A.card - 2 * p.2.card) (prodVec A (dirVec p.1) p.2)
      (prodVec_res A (dirVec p.1) p.2) σ
  · rfl

private lemma isFiniteMeasure_count_finset {V : Type*} [Fintype V] [DecidableEq V] :
    IsFiniteMeasure (Measure.count : Measure (Finset V)) := by
  constructor
  have hsing : ∀ B : Finset V, (Measure.count : Measure (Finset V)) {B} = 1 := fun B => by
    rw [Measure.count_apply (by trivial), Set.encard_singleton]
    simp
  have huniv : (Set.univ : Set (Finset V)) =
      ⋃ B ∈ (Finset.univ : Finset (Finset V)), ({B} : Set (Finset V)) := by
    ext B; simp
  rw [huniv]
  refine (measure_biUnion_finset_le _ _).trans_lt ?_
  simp [hsing]

private lemma isFiniteMeasure_labelMeasure {V : Type*} [Fintype V] [DecidableEq V] :
    IsFiniteMeasure (labelMeasure V) := by
  haveI := isFiniteMeasure_count_finset (V := V)
  unfold labelMeasure
  infer_instance

private lemma isFiniteMeasure_pi_label {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] :
    IsFiniteMeasure (Measure.pi fun _ : ι => labelMeasure V) := by
  haveI := isFiniteMeasure_labelMeasure (V := V)
  constructor
  have huniv : (Set.univ : Set (ι → Label V)) = Set.univ.pi fun _ : ι => Set.univ := by
    ext; simp
  rw [huniv, Measure.pi_pi, Finset.prod_const, Finset.card_univ]
  exact ENNReal.pow_lt_top (measure_lt_top _ _)

private lemma integral_labelMeasure_eq_sum {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : Label V → E) (hh : Integrable h (labelMeasure V)) :
    ∫ p, h p ∂(labelMeasure V) = ∑ B : Finset V, ∫ z : Dir, h (z, B) ∂dirMeasure := by
  haveI := isFiniteMeasure_count_finset (V := V)
  have hh' : Integrable h (dirMeasure.prod Measure.count) := hh
  rw [labelMeasure, integral_prod_symm _ hh']
  rw [integral_fintype hh'.integral_prod_right]
  refine Finset.sum_congr rfl fun B _ => ?_
  have h1 : (Measure.count : Measure (Finset V)) {B} = 1 := by
    rw [Measure.count_apply (by trivial), Set.encard_singleton]
    simp
  simp [Measure.real, h1]

private lemma dirVec_mem_closedBall (z : Dir) :
    dirVec z ∈ Metric.closedBall (0 : Fin 2 → ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  have h1 : (ip (dirVec z) (dirVec z)).re = 1 := by rw [dirVec_unit z]; simp
  simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
    Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
    sub_neg_eq_add] at h1
  have hsq : ∀ i : Fin 2, ‖dirVec z i‖ ^ 2 =
      (dirVec z i).re * (dirVec z i).re + (dirVec z i).im * (dirVec z i).im := by
    intro i
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hsum : ‖dirVec z 0‖ ^ 2 + ‖dirVec z 1‖ ^ 2 = 1 := by
    linarith [hsq 0, hsq 1]
  intro i
  fin_cases i
  · change ‖dirVec z 0‖ ≤ 1
    nlinarith [hsum, norm_nonneg (dirVec z 0), sq_nonneg ‖dirVec z 1‖]
  · change ‖dirVec z 1‖ ≤ 1
    nlinarith [hsum, norm_nonneg (dirVec z 1), sq_nonneg ‖dirVec z 0‖]

private lemma bounded_comp_dirVec {E : Type*} [NormedAddCommGroup E]
    (F : (Fin 2 → ℂ) → E) (hF : Continuous F) :
    ∃ C : ℝ, ∀ z : Dir, ‖F (dirVec z)‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : Fin 2 → ℂ) 1).exists_bound_of_continuousOn hF.continuousOn
  exact ⟨C, fun z => hC (dirVec z) (dirVec_mem_closedBall z)⟩

private lemma integrable_comp_dirVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (F : (Fin 2 → ℂ) → E) (hF : Continuous F) :
    Integrable (fun z : Dir => F (dirVec z)) dirMeasure := by
  obtain ⟨C, hC⟩ := bounded_comp_dirVec F hF
  exact Integrable.of_bound (hF.measurable.comp measurable_dirVec).aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)

private lemma continuous_nvec_real (a : Fin 3) : Continuous fun χ : Fin 2 → ℂ => nvec χ a := by
  unfold nvec
  refine Complex.continuous_re.comp ?_
  have heq : (fun χ : Fin 2 → ℂ => star χ ⬝ᵥ sigma a *ᵥ χ) =
      fun χ => ∑ i : Fin 2, star (χ i) * ∑ j : Fin 2, sigma a i j * χ j := by
    ext χ; rfl
  rw [heq]
  refine continuous_finset_sum _ fun i _ => ?_
  refine (continuous_star.comp (continuous_apply i)).mul ?_
  exact continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j)

private lemma continuous_prodVec {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Finset V) (σ : Cfg V) :
    Continuous fun χ : Fin 2 → ℂ => prodVec A χ B σ := by
  unfold prodVec
  refine continuous_finset_prod A fun y _ => ?_
  unfold flipVec
  split_ifs
  · unfold perp
    generalize σ y = a
    fin_cases a
    · change Continuous fun χ : Fin 2 → ℂ => -conj (χ 1)
      exact continuous_neg.comp (Complex.continuous_conj.comp (continuous_apply 1))
    · change Continuous fun χ : Fin 2 → ℂ => conj (χ 0)
      exact Complex.continuous_conj.comp (continuous_apply 0)
  · exact continuous_apply (σ y)

private lemma continuous_cellVec_slice {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Finset V) (σ : Cfg V) :
    ∃ F : (Fin 2 → ℂ) → ℂ, Continuous F ∧ ∀ z : Dir, cellVec A (z, B) σ = F (dirVec z) := by
  by_cases h : B ⊆ A ∧ 2 * B.card ≤ A.card
  · refine ⟨fun χ => ((Real.sqrt ((A.card - 2 * B.card : ℕ) + 1) : ℝ) : ℂ) *
        ∑ κ : Cfg V, spinProj A (A.card - 2 * B.card) σ κ * prodVec A χ B κ, ?_, ?_⟩
    · refine continuous_const.mul (continuous_finset_sum _ fun κ _ => ?_)
      exact continuous_const.mul (continuous_prodVec A B κ)
    · intro z
      simp [cellVec, h, Matrix.mulVec, dotProduct]
  · exact ⟨fun _ => 0, continuous_const, fun z => by simp [cellVec, h]⟩

private lemma label_meas_bound {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (h : Label V → E)
    (hF : ∀ B : Finset V, ∃ F : (Fin 2 → ℂ) → E, Continuous F ∧ ∀ z : Dir, h (z, B) = F (dirVec z)) :
    Measurable h ∧ ∃ C : ℝ, ∀ p : Label V, ‖h p‖ ≤ C := by
  have hmeas_slice : ∀ B : Finset V, Measurable fun z : Dir => h (z, B) := by
    intro B
    obtain ⟨F, hFc, hFeq⟩ := hF B
    have : (fun z : Dir => h (z, B)) = fun z => F (dirVec z) := funext hFeq
    rw [this]
    exact hFc.measurable.comp measurable_dirVec
  have hmeas : Measurable h := by
    intro s hs
    have hpre : h ⁻¹' s = ⋃ B : Finset V, ((fun z : Dir => h (z, B)) ⁻¹' s) ×ˢ {B} := by
      ext ⟨z, B⟩
      simp
    rw [hpre]
    exact MeasurableSet.iUnion fun B =>
      (hmeas_slice B hs).prod (by trivial)
  have hbd_slice : ∀ B : Finset V, ∃ C : ℝ, ∀ z : Dir, ‖h (z, B)‖ ≤ C := by
    intro B
    obtain ⟨F, hFc, hFeq⟩ := hF B
    obtain ⟨C, hC⟩ := bounded_comp_dirVec F hFc
    exact ⟨C, fun z => by rw [hFeq z]; exact hC z⟩
  choose C hC using hbd_slice
  refine ⟨hmeas, ∑ B : Finset V, max 0 (C B), fun ⟨z, B⟩ => ?_⟩
  exact (hC B z).trans ((le_max_right 0 (C B)).trans
    (Finset.single_le_sum (fun B' _ => le_max_left 0 (C B')) (Finset.mem_univ B)))

private lemma integrable_of_label_slices {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (h : Label V → E)
    (hF : ∀ B : Finset V, ∃ F : (Fin 2 → ℂ) → E, Continuous F ∧ ∀ z : Dir, h (z, B) = F (dirVec z)) :
    Integrable h (labelMeasure V) := by
  haveI := isFiniteMeasure_labelMeasure (V := V)
  obtain ⟨hm, C, hC⟩ := label_meas_bound h hF
  exact Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

private lemma spinProj_selfAdjoint {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (ν : ℕ) (hν : 2 * ν ≤ A.card) :
    IsSelfAdjoint (spinProj A (A.card - 2 * ν)) := by
  show star (spinProj A (A.card - 2 * ν)) = spinProj A (A.card - 2 * ν)
  ext σ τ
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def]
  rw [← integral_topProj A ν hν τ σ, ← integral_topProj A ν hν σ τ]
  rw [map_mul]
  have hc : conj ((((A.card - 2 * ν : ℕ) : ℂ) + 1)) = (((A.card - 2 * ν : ℕ) : ℂ) + 1) := by
    simp
  rw [hc]
  congr 1
  have hint : Integrable (fun z : Dir => topProj A (dirVec z) ν τ σ) dirMeasure :=
    integrable_comp_dirVec _ (continuous_topProj A ν τ σ)
  have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
  refine hconj.symm.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change conj (topProj A (dirVec z) ν τ σ) = topProj A (dirVec z) ν σ τ
  have hsa : star (topProj A (dirVec z) ν) = topProj A (dirVec z) ν :=
    (topProj_facts A (dirVec z) (dirVec_unit z) ν hν).1
  have hent := congrFun (congrFun hsa σ) τ
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def] using hent

private lemma sum_finset_by_card {V E : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid E]
    (A : Finset V) (g : Finset V → E)
    (hg : ∀ B, ¬ (B ⊆ A ∧ 2 * B.card ≤ A.card) → g B = 0) :
    (∑ B : Finset V, g B) =
      ∑ ν ∈ Finset.range (A.card / 2 + 1), ∑ B ∈ A.powersetCard ν, g B := by
  rw [← Finset.sum_biUnion]
  · symm
    refine Finset.sum_subset (Finset.subset_univ _) fun B _ hB => hg B ?_
    rintro ⟨hBA, hcard⟩
    apply hB
    rw [Finset.mem_biUnion]
    exact ⟨B.card, Finset.mem_range.mpr (by omega), Finset.mem_powersetCard.mpr ⟨hBA, rfl⟩⟩
  · intro ν₁ _ ν₂ _ hne
    change Disjoint (A.powersetCard ν₁) (A.powersetCard ν₂)
    rw [Finset.disjoint_left]
    intro B h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

private lemma sum_spinProj_quad {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (Ψ : Cfg V → ℂ) :
    ∑ ν ∈ Finset.range (A.card / 2 + 1), quad (spinProj A (A.card - 2 * ν)) Ψ = sqn Ψ := by
  rw [← lemma_3_1_resolution A Ψ]
  rw [integral_labelMeasure_eq_sum _ (integrable_partNorm_cellVec A Ψ).2]
  rw [sum_finset_by_card A]
  · refine Finset.sum_congr rfl fun ν hν_mem => ?_
    have hν : 2 * ν ≤ A.card := by
      have := Finset.mem_range.mp hν_mem
      omega
    have hintB : ∀ B ∈ A.powersetCard ν,
        Integrable (fun z : Dir => partNorm A (cellVec A (z, B)) Ψ) dirMeasure := by
      intro B _
      have hcont : ∃ F : (Fin 2 → ℂ) → ℝ, Continuous F ∧
          ∀ z : Dir, partNorm A (cellVec A (z, B)) Ψ = F (dirVec z) := by
        have hslice : ∀ σ : Cfg V, ∃ F : (Fin 2 → ℂ) → ℂ, Continuous F ∧
            ∀ z : Dir, cellVec A (z, B) σ = F (dirVec z) :=
          continuous_cellVec_slice A B
        choose F hFc hFeq using hslice
        refine ⟨fun χ => partNorm A (fun σ => F σ χ) Ψ, ?_, fun z => ?_⟩
        · unfold partNorm
          refine continuous_finset_sum _ fun τ _ => ?_
          split_ifs
          · refine (continuous_norm.comp (continuous_finset_sum _ fun σ _ => ?_)).pow 2
            split_ifs
            · exact (Complex.continuous_conj.comp (hFc σ)).mul continuous_const
            · exact continuous_const
          · exact continuous_const
        · unfold partNorm
          refine Finset.sum_congr rfl fun τ _ => ?_
          split_ifs
          · congr 1
            congr 1
            refine Finset.sum_congr rfl fun σ _ => ?_
            split_ifs
            · rw [hFeq σ z]
            · rfl
          · rfl
      obtain ⟨F, hFc, hFeq⟩ := hcont
      have heq : (fun z : Dir => partNorm A (cellVec A (z, B)) Ψ) = fun z => F (dirVec z) :=
        funext hFeq
      rw [heq]
      exact integrable_comp_dirVec F hFc
    rw [← integral_finset_sum _ hintB]
    simp_rw [sum_partNorm_cellVec A _ ν hν Ψ]
    have hq_eq : ∀ z : Dir,
        (((A.card - 2 * ν : ℕ) : ℝ) + 1) * quad (topProj A (dirVec z) ν) Ψ =
          (∑ σ : Cfg V, ∑ τ : Cfg V,
            (conj (Ψ σ) * Ψ τ) *
              ((((A.card - 2 * ν : ℕ) : ℂ) + 1) * topProj A (dirVec z) ν σ τ)).re := by
      intro z
      simp only [quad, dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def,
        Finset.mul_sum]
      have hre : ((((A.card - 2 * ν : ℕ) : ℝ) + 1) : ℝ) *
          (∑ σ : Cfg V, ∑ τ : Cfg V, conj (Ψ σ) * (topProj A (dirVec z) ν σ τ * Ψ τ)).re =
          ((((((A.card - 2 * ν : ℕ) : ℝ) + 1 : ℝ) : ℂ)) *
            ∑ σ : Cfg V, ∑ τ : Cfg V, conj (Ψ σ) * (topProj A (dirVec z) ν σ τ * Ψ τ)).re := by
        simp [Complex.mul_re]
      rw [hre, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      push_cast
      ring
    simp_rw [hq_eq]
    have hint_term : ∀ σ τ : Cfg V,
        Integrable (fun z : Dir => (conj (Ψ σ) * Ψ τ) *
          ((((A.card - 2 * ν : ℕ) : ℂ) + 1) * topProj A (dirVec z) ν σ τ)) dirMeasure := by
      intro σ τ
      exact integrable_comp_dirVec _
        (continuous_const.mul (continuous_const.mul (continuous_topProj A ν σ τ)))
    have hint_sum : Integrable (fun z : Dir => ∑ σ : Cfg V, ∑ τ : Cfg V,
        (conj (Ψ σ) * Ψ τ) *
          ((((A.card - 2 * ν : ℕ) : ℂ) + 1) * topProj A (dirVec z) ν σ τ)) dirMeasure :=
      integrable_finset_sum _ fun σ _ => integrable_finset_sum _ fun τ _ => hint_term σ τ
    have hre_int : (∫ z : Dir, (∑ σ : Cfg V, ∑ τ : Cfg V,
        (conj (Ψ σ) * Ψ τ) *
          ((((A.card - 2 * ν : ℕ) : ℂ) + 1) * topProj A (dirVec z) ν σ τ)).re ∂dirMeasure) =
        (∫ z : Dir, ∑ σ : Cfg V, ∑ τ : Cfg V,
          (conj (Ψ σ) * Ψ τ) *
            ((((A.card - 2 * ν : ℕ) : ℂ) + 1) * topProj A (dirVec z) ν σ τ) ∂dirMeasure).re :=
      Complex.reCLM.integral_comp_comm hint_sum
    have hint_eq : (∫ z : Dir, ∑ σ : Cfg V, ∑ τ : Cfg V,
        (conj (Ψ σ) * Ψ τ) *
          ((((A.card - 2 * ν : ℕ) : ℂ) + 1) * topProj A (dirVec z) ν σ τ) ∂dirMeasure) =
        ∑ σ : Cfg V, ∑ τ : Cfg V, (conj (Ψ σ) * Ψ τ) * spinProj A (A.card - 2 * ν) σ τ := by
      rw [integral_finset_sum _ (fun σ _ => integrable_finset_sum _ fun τ _ => hint_term σ τ)]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [integral_finset_sum _ (fun τ _ => hint_term σ τ)]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [integral_const_mul, integral_const_mul, integral_topProj A ν hν σ τ]
    refine Eq.trans ?_ hre_int.symm
    rw [hint_eq]
    simp only [quad, dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    ring
  · intro B hB
    have h0 : ∀ z : Dir, partNorm A (cellVec A (z, B)) Ψ = 0 := by
      intro z
      simp [cellVec, hB, partNorm]
    simp [h0]

private lemma sum_spinProj_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) :
    ∑ ν ∈ Finset.range (A.card / 2 + 1), spinProj A (A.card - 2 * ν) = 1 := by
  let M : Op V := (∑ ν ∈ Finset.range (A.card / 2 + 1), spinProj A (A.card - 2 * ν)) - 1
  have hM_sa : star M = M := by
    dsimp [M]
    rw [star_sub, star_one, star_sum]
    congr 1
    refine Finset.sum_congr rfl fun ν hν => ?_
    exact spinProj_selfAdjoint A ν (by have := Finset.mem_range.mp hν; omega)
  have hM_quad : ∀ Ψ : Cfg V → ℂ, quad M Ψ = 0 := by
    intro Ψ
    have h1 : quad M Ψ =
        (∑ ν ∈ Finset.range (A.card / 2 + 1), quad (spinProj A (A.card - 2 * ν)) Ψ) - sqn Ψ := by
      simp only [M, quad, sqn, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec,
        dotProduct_sub, dotProduct_sum, Complex.sub_re, Complex.re_sum]
      congr 1
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      ring
    rw [h1, sum_spinProj_quad A Ψ, sub_self]
  have hM_zero : M = 0 := by
    ext σ τ
    have hsym : M τ σ = conj (M σ τ) := by
      have := congrFun (congrFun hM_sa τ) σ
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def]
        using this.symm
    have hdiag : ∀ κ : Cfg V, M κ κ = 0 := by
      intro κ
      have hq := hM_quad (Pi.single κ (1 : ℂ))
      have hre : (M κ κ).re = 0 := by
        simpa [quad, dotProduct, Matrix.mulVec, Pi.single_apply] using hq
      have hself : M κ κ = conj (M κ κ) := by
        have := congrFun (congrFun hM_sa κ) κ
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def]
          using this.symm
      have him : (M κ κ).im = 0 := by
        have := congrArg Complex.im hself
        simp only [Complex.conj_im] at this
        linarith
      exact Complex.ext hre him
    by_cases hστ : σ = τ
    · subst hστ; exact hdiag σ
    · have hq1 := hM_quad (Pi.single σ (1 : ℂ) + Pi.single τ (1 : ℂ))
      have hq2 := hM_quad (Pi.single σ (1 : ℂ) + Pi.single τ Complex.I)
      have hre : (M σ τ).re = 0 := by
        have hexp : quad M (Pi.single σ (1 : ℂ) + Pi.single τ (1 : ℂ)) =
            (M σ σ + M σ τ + M τ σ + M τ τ).re := by
          simp [quad, dotProduct, Matrix.mulVec, Pi.single_apply, Finset.sum_add_distrib,
            Finset.mul_sum, Finset.sum_mul, add_mul, mul_add, hστ, Ne.symm hστ]
          ring
        rw [hexp, hdiag σ, hdiag τ, hsym] at hq1
        simp only [zero_add, add_zero, Complex.add_re, Complex.conj_re] at hq1
        linarith
      have him : (M σ τ).im = 0 := by
        have hexp : quad M (Pi.single σ (1 : ℂ) + Pi.single τ Complex.I) =
            (M σ σ + Complex.I * M σ τ - Complex.I * M τ σ + M τ τ).re := by
          have hmv : M *ᵥ (Pi.single σ (1 : ℂ) + Pi.single τ Complex.I) =
              fun κ => M κ σ + M κ τ * Complex.I := by
            ext κ
            simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_add, Finset.sum_add_distrib]
          simp only [quad, hmv, dotProduct, Pi.star_apply, Pi.add_apply, Complex.star_def,
            map_add, Pi.single_apply, apply_ite (starRingEnd ℂ), map_one, map_zero,
            Complex.conj_I, add_mul, ite_mul, zero_mul, one_mul, Finset.sum_add_distrib,
            Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          congr 1
          linear_combination -Complex.I_sq * M τ τ
        rw [hexp, hdiag σ, hdiag τ, hsym] at hq2
        simp only [zero_add, add_zero, Complex.sub_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.conj_re, Complex.conj_im] at hq2
        linarith
      exact Complex.ext hre him
  exact sub_eq_zero.mp hM_zero

private lemma sum_cellVec_outer {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (z : Dir) (ν : ℕ) (hν : 2 * ν ≤ A.card) (σ τ : Cfg V) :
    ∑ B ∈ A.powersetCard ν, cellVec A (z, B) σ * conj (cellVec A (z, B) τ) =
      (((A.card - 2 * ν : ℕ) : ℂ) + 1) * topProj A (dirVec z) ν (res A σ) (res A τ) := by
  let χ := dirVec z
  have hχ : ip χ χ = 1 := dirVec_unit z
  let P := spinProj A (A.card - 2 * ν)
  have hP_sa : star P = P := spinProj_selfAdjoint A ν hν
  let c : ℂ := ((Real.sqrt ((A.card - 2 * ν : ℕ) + 1) : ℝ) : ℂ)
  have hcc : c * conj c = (((A.card - 2 * ν : ℕ) : ℂ) + 1) := by
    have hnonneg : (0 : ℝ) ≤ ((A.card - 2 * ν : ℕ) : ℝ) + 1 := by positivity
    dsimp [c]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hnonneg]
    push_cast
    rfl
  have hstep1 : ∀ B ∈ A.powersetCard ν,
      cellVec A (z, B) σ * conj (cellVec A (z, B) τ) =
        (((A.card - 2 * ν : ℕ) : ℂ) + 1) *
          ((P *ᵥ prodVec A χ B) (res A σ) * conj ((P *ᵥ prodVec A χ B) (res A τ))) := by
    intro B hB
    rw [cellVec_res A (z, B) σ, cellVec_res A (z, B) τ]
    have hBA : B ⊆ A := (Finset.mem_powersetCard.mp hB).1
    have hBc : B.card = ν := (Finset.mem_powersetCard.mp hB).2
    have hcond : B ⊆ A ∧ 2 * B.card ≤ A.card := ⟨hBA, by omega⟩
    dsimp only [cellVec]
    rw [if_pos hcond]
    simp only [hBc, Pi.smul_apply, smul_eq_mul, map_mul]
    calc c * (P *ᵥ prodVec A χ B) (res A σ) * (conj c * conj ((P *ᵥ prodVec A χ B) (res A τ)))
        = (c * conj c) * ((P *ᵥ prodVec A χ B) (res A σ) *
            conj ((P *ᵥ prodVec A χ B) (res A τ))) := by ring
      _ = _ := by rw [hcc]
  rw [Finset.sum_congr rfl hstep1, ← Finset.mul_sum]
  congr 1
  have hexp :
      ∑ B ∈ A.powersetCard ν,
        (P *ᵥ prodVec A χ B) (res A σ) * conj ((P *ᵥ prodVec A χ B) (res A τ)) =
      (P * weightProj A χ ν * P) (res A σ) (res A τ) := by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := A.powersetCard ν)]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
    have hPβ : conj (P (res A τ) β) = P β (res A τ) := by
      have := congrFun (congrFun hP_sa β) (res A τ)
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def] using this
    have hfac : ∑ B ∈ A.powersetCard ν,
        P (res A σ) α * prodVec A χ B α * (conj (P (res A τ) β) * conj (prodVec A χ B β)) =
        P (res A σ) α * (∑ B ∈ A.powersetCard ν, prodVec A χ B α * conj (prodVec A χ B β)) *
          P β (res A τ) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [hPβ]
      ring
    rw [hfac]
    by_cases hαβ : ∀ y, y ∉ A → α y = β y
    · simp only [weightProj, Matrix.of_apply]
      rw [if_pos hαβ]
    · simp only [weightProj, Matrix.of_apply, hαβ, ↓reduceIte, mul_zero, zero_mul]
      push_neg at hαβ
      rcases hαβ with ⟨y, hyA, hne⟩
      by_cases hα0 : α y = 0
      · have hβ0 : β y ≠ 0 := fun h => hne (hα0.trans h.symm)
        have hP0 : P β (res A τ) = 0 :=
          spinProj_block A (A.card - 2 * ν) β (res A τ) fun hc => hβ0 (by simpa [res, hyA] using hc y hyA)
        simp [hP0]
      · have hP0 : P (res A σ) α = 0 :=
          spinProj_block A (A.card - 2 * ν) (res A σ) α fun hc => hα0 (by simpa [res, hyA] using (hc y hyA).symm)
        simp [hP0]
  rw [hexp]
  have hPWP : P * weightProj A χ ν * P = topProj A χ ν := by
    have hW := weightProj_facts A χ hχ ν
    have hT := topProj_facts A χ hχ ν hν
    have hstarT : weightProj A χ ν * P = topProj A χ ν := by
      calc weightProj A χ ν * P
          = star (weightProj A χ ν) * star P := by rw [hW.1, hP_sa]
        _ = star (P * weightProj A χ ν) := (star_mul P (weightProj A χ ν)).symm
        _ = star (topProj A χ ν) := rfl
        _ = topProj A χ ν := hT.1
    calc P * weightProj A χ ν * P
        = P * (weightProj A χ ν * weightProj A χ ν) * P := by rw [hW.2.1]
      _ = (P * weightProj A χ ν) * (weightProj A χ ν * P) := by simp [Matrix.mul_assoc]
      _ = topProj A χ ν * topProj A χ ν := by rw [hstarT]; rfl
      _ = topProj A χ ν := hT.2.1
  rw [hPWP]

private lemma integral_cellVec_outer {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (σ τ : Cfg V) :
    ∫ p : Label V, cellVec A p σ * conj (cellVec A p τ) ∂(labelMeasure V) =
      if ∀ y ∈ A, σ y = τ y then (1 : ℂ) else 0 := by
  have hint : Integrable (fun p : Label V => cellVec A p σ * conj (cellVec A p τ))
      (labelMeasure V) := by
    refine integrable_of_label_slices _ fun B => ?_
    obtain ⟨F1, hF1c, hF1e⟩ := continuous_cellVec_slice A B σ
    obtain ⟨F2, hF2c, hF2e⟩ := continuous_cellVec_slice A B τ
    exact ⟨fun χ => F1 χ * conj (F2 χ), hF1c.mul (Complex.continuous_conj.comp hF2c),
      fun z => by rw [hF1e z, hF2e z]⟩
  rw [integral_labelMeasure_eq_sum _ hint]
  rw [sum_finset_by_card A]
  · have hstep : ∀ ν ∈ Finset.range (A.card / 2 + 1),
        (∑ B ∈ A.powersetCard ν,
          ∫ z : Dir, cellVec A (z, B) σ * conj (cellVec A (z, B) τ) ∂dirMeasure) =
        spinProj A (A.card - 2 * ν) (res A σ) (res A τ) := by
      intro ν hν_mem
      have hν : 2 * ν ≤ A.card := by have := Finset.mem_range.mp hν_mem; omega
      have hintB : ∀ B ∈ A.powersetCard ν,
          Integrable (fun z : Dir => cellVec A (z, B) σ * conj (cellVec A (z, B) τ)) dirMeasure := by
        intro B _
        obtain ⟨F1, hF1c, hF1e⟩ := continuous_cellVec_slice A B σ
        obtain ⟨F2, hF2c, hF2e⟩ := continuous_cellVec_slice A B τ
        have : (fun z : Dir => cellVec A (z, B) σ * conj (cellVec A (z, B) τ)) =
            fun z => F1 (dirVec z) * conj (F2 (dirVec z)) := funext fun z => by rw [hF1e z, hF2e z]
        rw [this]
        exact integrable_comp_dirVec _ (hF1c.mul (Complex.continuous_conj.comp hF2c))
      rw [← integral_finset_sum _ hintB]
      simp_rw [sum_cellVec_outer A _ ν hν σ τ]
      rw [integral_const_mul, integral_topProj A ν hν (res A σ) (res A τ)]
    rw [Finset.sum_congr rfl hstep]
    have hsum : (∑ ν ∈ Finset.range (A.card / 2 + 1),
        spinProj A (A.card - 2 * ν) (res A σ) (res A τ)) =
        (∑ ν ∈ Finset.range (A.card / 2 + 1), spinProj A (A.card - 2 * ν)) (res A σ) (res A τ) := by
      simp [Matrix.sum_apply]
    rw [hsum, sum_spinProj_eq_one A]
    simp only [Matrix.one_apply]
    have hiff : res A σ = res A τ ↔ ∀ y ∈ A, σ y = τ y := by
      constructor
      · intro h y hy
        have := congrFun h y
        simpa [res, hy] using this
      · intro h
        ext y
        by_cases hy : y ∈ A
        · simp [res, hy, h y hy]
        · simp [res, hy]
    by_cases hc : ∀ y ∈ A, σ y = τ y
    · rw [if_pos (hiff.mpr hc), if_pos hc]
    · rw [if_neg (mt hiff.mp hc), if_neg hc]
  · intro B hB
    have h0 : ∀ z : Dir, cellVec A (z, B) σ * conj (cellVec A (z, B) τ) = 0 := by
      intro z; simp [cellVec, hB]
    simp [h0]

private lemma integral_cellVec_spin {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (a : Fin 3) (σ τ : Cfg V) :
    ∫ p : Label V,
      cellVec A p σ * conj (cellVec A p τ) *
        ((((A.card - 2 * p.2.card : ℕ) : ℝ) / 2 + 1 : ℝ) : ℂ) *
        (nvec (dirVec p.1) a : ℂ)
      ∂(labelMeasure V) =
      spinA A a (res A σ) (res A τ) := by
  have hint : Integrable (fun p : Label V =>
      cellVec A p σ * conj (cellVec A p τ) *
        ((((A.card - 2 * p.2.card : ℕ) : ℝ) / 2 + 1 : ℝ) : ℂ) *
        (nvec (dirVec p.1) a : ℂ)) (labelMeasure V) := by
    refine integrable_of_label_slices _ fun B => ?_
    obtain ⟨F1, hF1c, hF1e⟩ := continuous_cellVec_slice A B σ
    obtain ⟨F2, hF2c, hF2e⟩ := continuous_cellVec_slice A B τ
    refine ⟨fun χ => F1 χ * conj (F2 χ) *
        ((((A.card - 2 * B.card : ℕ) : ℝ) / 2 + 1 : ℝ) : ℂ) * (nvec χ a : ℂ), ?_, fun z => by
      rw [hF1e z, hF2e z]⟩
    exact ((hF1c.mul (Complex.continuous_conj.comp hF2c)).mul continuous_const).mul
      (Complex.continuous_ofReal.comp (continuous_nvec_real a))
  rw [integral_labelMeasure_eq_sum _ hint]
  rw [sum_finset_by_card A]
  · have hstep : ∀ ν ∈ Finset.range (A.card / 2 + 1),
        (∑ B ∈ A.powersetCard ν,
          ∫ z : Dir,
            cellVec A (z, B) σ * conj (cellVec A (z, B) τ) *
              ((((A.card - 2 * B.card : ℕ) : ℝ) / 2 + 1 : ℝ) : ℂ) *
              (nvec (dirVec z) a : ℂ) ∂dirMeasure) =
        (spinA A a * spinProj A (A.card - 2 * ν)) (res A σ) (res A τ) := by
      intro ν hν_mem
      have hν : 2 * ν ≤ A.card := by have := Finset.mem_range.mp hν_mem; omega
      have hintB : ∀ B ∈ A.powersetCard ν,
          Integrable (fun z : Dir =>
            cellVec A (z, B) σ * conj (cellVec A (z, B) τ) *
              ((((A.card - 2 * B.card : ℕ) : ℝ) / 2 + 1 : ℝ) : ℂ) *
              (nvec (dirVec z) a : ℂ)) dirMeasure := by
        intro B _
        obtain ⟨F1, hF1c, hF1e⟩ := continuous_cellVec_slice A B σ
        obtain ⟨F2, hF2c, hF2e⟩ := continuous_cellVec_slice A B τ
        have : (fun z : Dir => cellVec A (z, B) σ * conj (cellVec A (z, B) τ) *
              ((((A.card - 2 * B.card : ℕ) : ℝ) / 2 + 1 : ℝ) : ℂ) *
              (nvec (dirVec z) a : ℂ)) =
            fun z => F1 (dirVec z) * conj (F2 (dirVec z)) *
              ((((A.card - 2 * B.card : ℕ) : ℝ) / 2 + 1 : ℝ) : ℂ) *
              (nvec (dirVec z) a : ℂ) := funext fun z => by rw [hF1e z, hF2e z]
        rw [this]
        exact integrable_comp_dirVec _
          (((hF1c.mul (Complex.continuous_conj.comp hF2c)).mul continuous_const).mul
            (Complex.continuous_ofReal.comp (continuous_nvec_real a)))
      rw [← integral_finset_sum _ hintB]
      have hintegrand : ∀ z : Dir,
          (∑ B ∈ A.powersetCard ν,
            cellVec A (z, B) σ * conj (cellVec A (z, B) τ) *
              ((((A.card - 2 * B.card : ℕ) : ℝ) / 2 + 1 : ℝ) : ℂ) *
              (nvec (dirVec z) a : ℂ)) =
          ((((A.card - 2 * ν : ℕ) : ℂ) + 1) * (((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1)) *
            ((nvec (dirVec z) a : ℂ) * topProj A (dirVec z) ν (res A σ) (res A τ)) := by
        intro z
        have h1 : ∀ B ∈ A.powersetCard ν,
            cellVec A (z, B) σ * conj (cellVec A (z, B) τ) *
              ((((A.card - 2 * B.card : ℕ) : ℝ) / 2 + 1 : ℝ) : ℂ) *
              (nvec (dirVec z) a : ℂ) =
            (cellVec A (z, B) σ * conj (cellVec A (z, B) τ)) *
              (((((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1)) * (nvec (dirVec z) a : ℂ)) := by
          intro B hB
          rw [(Finset.mem_powersetCard.mp hB).2]
          push_cast
          ring
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, sum_cellVec_outer A z ν hν σ τ]
        ring
      simp_rw [hintegrand]
      rw [integral_const_mul, integral_topProj_one A ν hν a (res A σ) (res A τ)]
    rw [Finset.sum_congr rfl hstep]
    have hsum : (∑ ν ∈ Finset.range (A.card / 2 + 1),
        (spinA A a * spinProj A (A.card - 2 * ν)) (res A σ) (res A τ)) =
        (spinA A a * ∑ ν ∈ Finset.range (A.card / 2 + 1), spinProj A (A.card - 2 * ν))
          (res A σ) (res A τ) := by
      rw [Finset.mul_sum]
      simp [Matrix.sum_apply]
    rw [hsum, sum_spinProj_eq_one A, mul_one]
  · intro B hB
    simp_rw [show ∀ z : Dir, cellVec A (z, B) σ = 0 from fun z => by simp [cellVec, hB]]
    simp

private lemma measurePreserving_funUnique {ι α : Type*} [Fintype ι] [Unique ι]
    [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν] :
    MeasurePreserving (MeasurableEquiv.funUnique ι α) (Measure.pi fun _ : ι => ν) ν := by
  refine ⟨(MeasurableEquiv.funUnique ι α).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (MeasurableEquiv.funUnique ι α).measurable hs]
  have hpre : (MeasurableEquiv.funUnique ι α) ⁻¹' s = Set.univ.pi fun _ : ι => s := by
    ext f
    simp [MeasurableEquiv.funUnique, Unique.forall_iff]
  rw [hpre, Measure.pi_pi, Fintype.prod_unique]

private lemma integral_pi_isEmpty {ι α : Type*} [Fintype ι] [IsEmpty ι]
    [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν] :
    ∫ _ : ι → α, (1 : ℂ) ∂(Measure.pi fun _ : ι => ν) = 1 := by
  rw [integral_const]
  have huniv : (Measure.pi fun _ : ι => ν) Set.univ = 1 := by
    have : (Set.univ : Set (ι → α)) = Set.univ.pi fun _ : ι => Set.univ := by ext; simp
    rw [this, Measure.pi_pi]
    simp
  simp [Measure.real, huniv]

private lemma integral_pi_prod {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν]
    (g : ι → α → ℂ) :
    ∫ ω : ι → α, (∏ k : ι, g k (ω k)) ∂(Measure.pi fun _ : ι => ν) =
      ∏ k : ι, ∫ p : α, g k p ∂ν := by
  suffices ∀ (n : ℕ) {κ : Type _} [Fintype κ] [DecidableEq κ] (g : κ → α → ℂ),
      Fintype.card κ = n →
      ∫ ω : κ → α, (∏ k : κ, g k (ω k)) ∂(Measure.pi fun _ : κ => ν) =
        ∏ k : κ, ∫ p : α, g k p ∂ν from
    this (Fintype.card ι) g rfl
  intro n
  induction n with
  | zero =>
    intro κ _ _ g hcard
    haveI : IsEmpty κ := Fintype.card_eq_zero_iff.mp hcard
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact integral_pi_isEmpty ν
  | succ n ih =>
    intro κ _ _ g hcard
    classical
    have hne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i₀⟩ := hne
    let p : κ → Prop := fun i => i = i₀
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => α) p
    have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : κ => ν) p
    have hrewrite :
        (fun ω : κ → α => ∏ k : κ, g k (ω k)) =
        fun ω =>
          (∏ k : {i // p i}, g k.1 ((e ω).1 k)) * (∏ k : {i // ¬ p i}, g k.1 ((e ω).2 k)) := by
      ext ω
      rw [← Fintype.prod_subtype_mul_prod_subtype p (fun k => g k (ω k))]
      convert rfl <;> rfl
    rw [hrewrite, hmp.integral_comp' (g := fun z =>
        (∏ k : {i // p i}, g k.1 (z.1 k)) * (∏ k : {i // ¬ p i}, g k.1 (z.2 k))),
      integral_prod_mul
        (f := fun x : {i // p i} → α => ∏ k : {i // p i}, g k.1 (x k))
        (g := fun y : {i // ¬ p i} → α => ∏ k : {i // ¬ p i}, g k.1 (y k))]
    have huniv : (Finset.univ : Finset {i // p i}) = {⟨i₀, rfl⟩} := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact hi
    have h1 : ∫ x : {i // p i} → α, (∏ k : {i // p i}, g k.1 (x k))
          ∂(Measure.pi fun _ : {i // p i} => ν) = ∫ y : α, g i₀ y ∂ν := by
      letI : Unique {i // p i} := ⟨⟨⟨i₀, rfl⟩⟩, fun ⟨i, hi⟩ => Subtype.ext hi⟩
      have hmp1 := measurePreserving_funUnique (ι := {i // p i}) ν
      have hr1 : (fun x : {i // p i} → α => ∏ k : {i // p i}, g k.1 (x k)) =
          fun x => g i₀ ((MeasurableEquiv.funUnique {i // p i} α) x) := by
        ext x
        rw [Fintype.prod_unique]
        rfl
      have h1' : ∫ x : {i // p i} → α, (∏ k : {i // p i}, g k.1 (x k))
            ∂(Measure.pi fun _ : {i // p i} => ν) = ∫ y : α, g i₀ y ∂ν := by
        rw [hr1, hmp1.integral_comp' (g := fun y => g i₀ y)]
      convert h1'
    have hcard' : Fintype.card {i // ¬ p i} = n := by
      have hsum := Fintype.card_subtype_compl p
      have h1c : Fintype.card {i // p i} = 1 := by
        change (Finset.univ : Finset {i // p i}).card = 1
        rw [huniv, Finset.card_singleton]
      omega
    have hprod_p : (∏ k : {i // p i}, ∫ y : α, g k.1 y ∂ν) = ∫ y : α, g i₀ y ∂ν := by
      rw [huniv, Finset.prod_singleton]
    rw [← Fintype.prod_subtype_mul_prod_subtype p (fun k => ∫ y : α, g k y ∂ν)]
    refine congrArg₂ (· * ·) ?_ ?_
    · convert h1.trans hprod_p.symm
    · convert ih (fun k => g k.1) hcard'

private lemma measurable_finset_prod_complex {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x => ∏ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simpa using measurable_const
  | @insert a s ha ih =>
    have heq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma integrable_pi_prod_of_meas_bound {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι]
    (g : ι → Label V → ℂ)
    (hg : ∀ k : ι, Measurable (g k) ∧ ∃ C : ℝ, ∀ p : Label V, ‖g k p‖ ≤ C) :
    Integrable (fun ω : ι → Label V => ∏ k : ι, g k (ω k))
      (Measure.pi fun _ : ι => labelMeasure V) := by
  haveI := isFiniteMeasure_pi_label (V := V) (ι := ι)
  have hmeas : Measurable fun ω : ι → Label V => ∏ k : ι, g k (ω k) :=
    measurable_finset_prod_complex Finset.univ (fun k (ω : ι → Label V) => g k (ω k)) fun k _ =>
      (hg k).1.comp (measurable_pi_apply k)
  choose C hC using fun k => (hg k).2
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (∏ k : ι, max 0 (C k)) (Filter.Eventually.of_forall fun ω => ?_)
  rw [norm_prod]
  exact finset_prod_le_prod_of_nonneg Finset.univ _ _ (fun k _ => norm_nonneg _)
    fun k _ => (hC k (ω k)).trans (le_max_right 0 (C k))

private lemma siteOp_mul_siteOp_ne {V : Type*} [Fintype V] [DecidableEq V]
    {x y : V} (hxy : x ≠ y) (m₁ m₂ : Matrix (Fin 2) (Fin 2) ℂ) (σ τ : Cfg V) :
    (siteOp x m₁ * siteOp y m₂) σ τ =
      if ∀ z : V, z ≠ x → z ≠ y → σ z = τ z then m₁ (σ x) (τ x) * m₂ (σ y) (τ y) else 0 := by
  simp only [Matrix.mul_apply, siteOp, Matrix.of_apply]
  by_cases h : ∀ z : V, z ≠ x → z ≠ y → σ z = τ z
  · rw [if_pos h]
    let κ₀ : Cfg V := Function.update σ x (τ x)
    rw [Finset.sum_eq_single κ₀]
    · have hc1 : ∀ z, z ≠ x → σ z = κ₀ z := fun z hz => by simp [κ₀, hz]
      have hc2 : ∀ z, z ≠ y → κ₀ z = τ z := by
        intro z hz
        by_cases hzx : z = x
        · subst hzx; simp [κ₀]
        · simp [κ₀, hzx, h z hzx hz]
      have hκx : κ₀ x = τ x := by simp [κ₀]
      have hκy : κ₀ y = σ y := by simp [κ₀, hxy.symm]
      rw [if_pos hc1, if_pos hc2, hκx, hκy]
    · intro κ _ hne
      by_cases hc1 : ∀ z, z ≠ x → σ z = κ z
      · by_cases hc2 : ∀ z, z ≠ y → κ z = τ z
        · exfalso
          apply hne
          ext z
          by_cases hzx : z = x
          · subst hzx; simp [κ₀, hc2 z hxy]
          · simp [κ₀, hzx, (hc1 z hzx).symm]
        · simp [hc2]
      · simp [hc1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun κ _ => ?_
    by_cases hc1 : ∀ z, z ≠ x → σ z = κ z
    · have hc2 : ¬ ∀ z, z ≠ y → κ z = τ z := fun hc2 =>
        h fun z hzx hzy => (hc1 z hzx).trans (hc2 z hzy)
      simp [hc2]
    · simp [hc1]

private lemma spinA_mul_spinA_cell {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (cell : V → ι) (X : Finset V) {i j : ι} (hij : i ≠ j)
    (a : Fin 3) {σ τ : Cfg V} (hXσ : ∀ x ∈ X, σ x = 0) (hXτ : ∀ x ∈ X, τ x = 0) :
    let A (k : ι) := Finset.univ.filter fun x : V => cell x = k ∧ x ∉ X
    (spinA (A i) a * spinA (A j) a) σ τ =
      spinA (A i) a (res (A i) σ) (res (A i) τ) *
      spinA (A j) a (res (A j) σ) (res (A j) τ) *
      ∏ k ∈ (Finset.univ.erase i).erase j, (if ∀ z ∈ A k, σ z = τ z then (1 : ℂ) else 0) := by
  intro A
  let m : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • sigma a
  let Prest : ℂ :=
    ∏ k ∈ (Finset.univ.erase i).erase j, (if ∀ z ∈ A k, σ z = τ z then (1 : ℂ) else 0)
  have hPeq : Prest = if ∀ k ∈ (Finset.univ.erase i).erase j, ∀ z ∈ A k, σ z = τ z then 1 else 0 := by
    dsimp [Prest]
    by_cases hp : ∀ k ∈ (Finset.univ.erase i).erase j, ∀ z ∈ A k, σ z = τ z
    · rw [if_pos hp]
      exact Finset.prod_eq_one fun k hk => if_pos (hp k hk)
    · rw [if_neg hp]
      push_neg at hp
      rcases hp with ⟨k, hk, z, hz, hne⟩
      refine Finset.prod_eq_zero hk ?_
      rw [if_neg]
      exact fun hc => hne (hc z hz)
  have hLHS : (spinA (A i) a * spinA (A j) a) σ τ =
      ∑ x ∈ A i, ∑ y ∈ A j, (siteOp x m * siteOp y m) σ τ := by
    unfold spinA
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.sum_apply]
    rfl
  have hRHS : spinA (A i) a (res (A i) σ) (res (A i) τ) *
        spinA (A j) a (res (A j) σ) (res (A j) τ) * Prest =
      ∑ x ∈ A i, ∑ y ∈ A j,
        siteOp x m (res (A i) σ) (res (A i) τ) *
        siteOp y m (res (A j) σ) (res (A j) τ) * Prest := by
    unfold spinA
    simp only [Matrix.sum_apply]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  have hxi : cell x = i ∧ x ∉ X := (Finset.mem_filter.mp hx).2
  have hyj : cell y = j ∧ y ∉ X := (Finset.mem_filter.mp hy).2
  have hxy : x ≠ y := fun h => hij (hxi.1.symm.trans (h.symm ▸ hyj.1))
  rw [siteOp_mul_siteOp_ne hxy m m σ τ, hPeq]
  have hsite_x : siteOp x m (res (A i) σ) (res (A i) τ) =
      if ∀ z ∈ A i, z ≠ x → σ z = τ z then m (σ x) (τ x) else 0 := by
    simp only [siteOp, Matrix.of_apply]
    have hiff : (∀ z, z ≠ x → res (A i) σ z = res (A i) τ z) ↔ (∀ z ∈ A i, z ≠ x → σ z = τ z) := by
      constructor
      · intro hc z hz hzx
        have := hc z hzx
        simpa [res, hz] using this
      · intro hc z hzx
        by_cases hz : z ∈ A i
        · simp [res, hz, hc z hz hzx]
        · simp [res, hz]
    by_cases hc : ∀ z ∈ A i, z ≠ x → σ z = τ z
    · rw [if_pos (hiff.mpr hc), if_pos hc]
      simp [res, hx]
    · rw [if_neg (mt hiff.mp hc), if_neg hc]
  have hsite_y : siteOp y m (res (A j) σ) (res (A j) τ) =
      if ∀ z ∈ A j, z ≠ y → σ z = τ z then m (σ y) (τ y) else 0 := by
    simp only [siteOp, Matrix.of_apply]
    have hiff : (∀ z, z ≠ y → res (A j) σ z = res (A j) τ z) ↔ (∀ z ∈ A j, z ≠ y → σ z = τ z) := by
      constructor
      · intro hc z hz hzy
        have := hc z hzy
        simpa [res, hz] using this
      · intro hc z hzy
        by_cases hz : z ∈ A j
        · simp [res, hz, hc z hz hzy]
        · simp [res, hz]
    by_cases hc : ∀ z ∈ A j, z ≠ y → σ z = τ z
    · rw [if_pos (hiff.mpr hc), if_pos hc]
      simp [res, hy]
    · rw [if_neg (mt hiff.mp hc), if_neg hc]
  rw [hsite_x, hsite_y]
  have hcond : (∀ z : V, z ≠ x → z ≠ y → σ z = τ z) ↔
      (∀ z ∈ A i, z ≠ x → σ z = τ z) ∧
      (∀ z ∈ A j, z ≠ y → σ z = τ z) ∧
      (∀ k ∈ (Finset.univ.erase i).erase j, ∀ z ∈ A k, σ z = τ z) := by
    constructor
    · intro h
      refine ⟨fun z hz hzx => h z hzx fun hzy => hij ((Finset.mem_filter.mp hz).2.1.symm.trans (hzy.symm ▸ hyj.1)),
        fun z hz hzy => h z (fun hzx => hij (hxi.1.symm.trans (hzx ▸ (Finset.mem_filter.mp hz).2.1))) hzy,
        fun k hk z hz => ?_⟩
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      have hzk : cell z = k := (Finset.mem_filter.mp hz).2.1
      exact h z (fun hzx => hki (hzk.symm.trans (hzx.symm ▸ hxi.1)))
        (fun hzy => hkj (hzk.symm.trans (hzy.symm ▸ hyj.1)))
    · rintro ⟨h1, h2, h3⟩ z hzx hzy
      by_cases hzX : z ∈ X
      · rw [hXσ z hzX, hXτ z hzX]
      · have hzA : z ∈ A (cell z) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hzX⟩
        by_cases hci : cell z = i
        · exact h1 z (hci ▸ hzA) hzx
        · by_cases hcj : cell z = j
          · exact h2 z (hcj ▸ hzA) hzy
          · exact h3 (cell z) (Finset.mem_erase.mpr ⟨hcj, Finset.mem_erase.mpr ⟨hci, Finset.mem_univ _⟩⟩) z hzA
  by_cases hc : ∀ z : V, z ≠ x → z ≠ y → σ z = τ z
  · obtain ⟨h1, h2, h3⟩ := hcond.mp hc
    rw [if_pos hc, if_pos h1, if_pos h2, if_pos h3, mul_one]
  · rw [if_neg hc]
    by_cases h1 : ∀ z ∈ A i, z ≠ x → σ z = τ z
    · by_cases h2 : ∀ z ∈ A j, z ≠ y → σ z = τ z
      · have h3 : ¬ ∀ k ∈ (Finset.univ.erase i).erase j, ∀ z ∈ A k, σ z = τ z :=
          fun h3 => hc (hcond.mpr ⟨h1, h2, h3⟩)
        rw [if_pos h1, if_pos h2, if_neg h3, mul_zero]
      · rw [if_pos h1, if_neg h2, mul_zero, zero_mul]
    · rw [if_neg h1, zero_mul, zero_mul]

/-- **Hook D-6 (Pointwise-in-`X` cell spin identity (L3) / eq. (3.1)):**
For any finite set of sites `V`, partition `cell : V → ι`, hole set `X`, two distinct cells `i ≠ j`,
and spin vector `f : Cfg V → ℂ` carrying dummy spin `0` on `X`,
`⟨S_D · S_{D'}⟩ = ∫ ‖f_ω‖^2 (j_D + 1) (j_{D'} + 1) (n_D · n_{D'}) dω`. -/
theorem cell_spin_dot_integral {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (cell : V → ι) (X : Finset V) (i j : ι) (hij : i ≠ j)
    (f : Cfg V → ℂ) (hf : ∀ σ, (∃ x ∈ X, σ x ≠ 0) → f σ = 0) :
    let D := Finset.univ.filter fun x : V => cell x = i ∧ x ∉ X
    let D' := Finset.univ.filter fun x : V => cell x = j ∧ x ∉ X
    (∑ a : Fin 3, quad (spinA D a * spinA D' a) f) =
      ∫ ω : ι → Label V,
        ‖∑ σ : Cfg V, (∏ k : ι, conj (cellVec (Finset.univ.filter fun x => cell x = k ∧ x ∉ X) (ω k) σ)) * f σ‖ ^ 2 *
        (((D.card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) *
        (((D'.card - 2 * (ω j).2.card : ℕ) : ℝ) / 2 + 1) *
        (∑ a : Fin 3, nvec (dirVec (ω i).1) a * nvec (dirVec (ω j).1) a)
      ∂(Measure.pi fun _ : ι => labelMeasure V) := by
  intro D D'
  let A (k : ι) : Finset V := Finset.univ.filter fun x : V => cell x = k ∧ x ∉ X
  let μ : Measure (ι → Label V) := Measure.pi fun _ : ι => labelMeasure V
  haveI := isFiniteMeasure_labelMeasure (V := V)
  haveI := isFiniteMeasure_pi_label (V := V) (ι := ι)
  let fac (a : Fin 3) (σ τ : Cfg V) (k : ι) (p : Label V) : ℂ :=
    if k = i then
      cellVec (A i) p σ * conj (cellVec (A i) p τ) *
        (((((A i).card - 2 * p.2.card : ℕ) : ℝ) / 2 + 1 : ℝ) : ℂ) *
        (nvec (dirVec p.1) a : ℂ)
    else if k = j then
      cellVec (A j) p σ * conj (cellVec (A j) p τ) *
        (((((A j).card - 2 * p.2.card : ℕ) : ℝ) / 2 + 1 : ℝ) : ℂ) *
        (nvec (dirVec p.1) a : ℂ)
    else
      cellVec (A k) p σ * conj (cellVec (A k) p τ)
  have hfac_mb : ∀ a σ τ k,
      Measurable (fac a σ τ k) ∧ ∃ C : ℝ, ∀ p : Label V, ‖fac a σ τ k p‖ ≤ C := by
    intro a σ τ k
    refine label_meas_bound (fac a σ τ k) fun B => ?_
    obtain ⟨F1, hF1c, hF1e⟩ := continuous_cellVec_slice (A k) B σ
    obtain ⟨F2, hF2c, hF2e⟩ := continuous_cellVec_slice (A k) B τ
    by_cases hki : k = i
    · subst hki
      refine ⟨fun χ => F1 χ * conj (F2 χ) *
          (((((A k).card - 2 * B.card : ℕ) : ℝ) / 2 + 1 : ℝ) : ℂ) * (nvec χ a : ℂ), ?_,
        fun z => by simp [fac, hF1e z, hF2e z]⟩
      exact ((hF1c.mul (Complex.continuous_conj.comp hF2c)).mul continuous_const).mul
        (Complex.continuous_ofReal.comp (continuous_nvec_real a))
    · by_cases hkj : k = j
      · subst hkj
        refine ⟨fun χ => F1 χ * conj (F2 χ) *
            (((((A k).card - 2 * B.card : ℕ) : ℝ) / 2 + 1 : ℝ) : ℂ) * (nvec χ a : ℂ), ?_,
          fun z => by simp [fac, hki, hF1e z, hF2e z]⟩
        exact ((hF1c.mul (Complex.continuous_conj.comp hF2c)).mul continuous_const).mul
          (Complex.continuous_ofReal.comp (continuous_nvec_real a))
      · exact ⟨fun χ => F1 χ * conj (F2 χ), hF1c.mul (Complex.continuous_conj.comp hF2c),
          fun z => by simp [fac, hki, hkj, hF1e z, hF2e z]⟩
  have hint_prod : ∀ a σ τ,
      Integrable (fun ω : ι → Label V => (conj (f σ) * f τ) * ∏ k : ι, fac a σ τ k (ω k)) μ := by
    intro a σ τ
    exact (integrable_pi_prod_of_meas_bound (fac a σ τ) (hfac_mb a σ τ)).const_mul _
  have hprod_eq : ∀ (a : Fin 3) (σ τ : Cfg V) (ω : ι → Label V),
      ∏ k : ι, fac a σ τ k (ω k) =
        (∏ k : ι, cellVec (A k) (ω k) σ * conj (cellVec (A k) (ω k) τ)) *
          ((((D.card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1 : ℝ) : ℂ) *
          ((((D'.card - 2 * (ω j).2.card : ℕ) : ℝ) / 2 + 1 : ℝ) : ℂ) *
          (nvec (dirVec (ω i).1) a : ℂ) * (nvec (dirVec (ω j).1) a : ℂ) := by
    intro a σ τ ω
    rw [← Finset.mul_prod_erase Finset.univ (fun k => fac a σ τ k (ω k)) (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => fac a σ τ k (ω k))
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k => cellVec (A k) (ω k) σ * conj (cellVec (A k) (ω k) τ)) (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i)
      (fun k => cellVec (A k) (ω k) σ * conj (cellVec (A k) (ω k) τ))
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest :
        ∏ k ∈ (Finset.univ.erase i).erase j, fac a σ τ k (ω k) =
        ∏ k ∈ (Finset.univ.erase i).erase j,
          cellVec (A k) (ω k) σ * conj (cellVec (A k) (ω k) τ) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      simp [fac, hki, hkj]
    rw [hrest]
    simp only [fac, ↓reduceIte, hij.symm]
    dsimp only [A, D, D']
    ring
  have hpointwise : ∀ ω : ι → Label V,
      ‖∑ σ : Cfg V, (∏ k : ι, conj (cellVec (A k) (ω k) σ)) * f σ‖ ^ 2 *
        (((D.card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) *
        (((D'.card - 2 * (ω j).2.card : ℕ) : ℝ) / 2 + 1) *
        (∑ a : Fin 3, nvec (dirVec (ω i).1) a * nvec (dirVec (ω j).1) a) =
      (∑ a : Fin 3, ∑ σ : Cfg V, ∑ τ : Cfg V,
        (conj (f σ) * f τ) * ∏ k : ι, fac a σ τ k (ω k)).re := by
    intro ω
    let z : ℂ := ∑ σ : Cfg V, (∏ k : ι, conj (cellVec (A k) (ω k) σ)) * f σ
    have hznorm : ‖z‖ ^ 2 = (conj z * z).re := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hzprod : conj z * z =
        ∑ σ : Cfg V, ∑ τ : Cfg V,
          (conj (f σ) * f τ) * ∏ k : ι, cellVec (A k) (ω k) σ * conj (cellVec (A k) (ω k) τ) := by
      dsimp [z]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [map_mul, map_prod]
      simp_rw [starRingEnd_self_apply]
      rw [Finset.prod_mul_distrib]
      ring
    let r : ℝ := (((D.card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) *
      (((D'.card - 2 * (ω j).2.card : ℕ) : ℝ) / 2 + 1) *
      (∑ a : Fin 3, nvec (dirVec (ω i).1) a * nvec (dirVec (ω j).1) a)
    have hmul : ‖z‖ ^ 2 * (((D.card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) *
        (((D'.card - 2 * (ω j).2.card : ℕ) : ℝ) / 2 + 1) *
        (∑ a : Fin 3, nvec (dirVec (ω i).1) a * nvec (dirVec (ω j).1) a) =
        ((conj z * z) * (r : ℂ)).re := by
      have hr : ‖z‖ ^ 2 * (((D.card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) *
          (((D'.card - 2 * (ω j).2.card : ℕ) : ℝ) / 2 + 1) *
          (∑ a : Fin 3, nvec (dirVec (ω i).1) a * nvec (dirVec (ω j).1) a) =
          ‖z‖ ^ 2 * r := by dsimp [r]; ring
      rw [hr, hznorm, Complex.mul_re (conj z * z) (r : ℂ), Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hmul, hzprod]
    congr 1
    dsimp [r]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hprod_eq a σ τ ω]
    push_cast
    ring
  symm
  change ∫ ω, _ ∂μ = _
  refine (integral_congr_ae (Filter.Eventually.of_forall hpointwise)).trans ?_
  have hint_all : Integrable (fun ω : ι → Label V =>
      ∑ a : Fin 3, ∑ σ : Cfg V, ∑ τ : Cfg V,
        (conj (f σ) * f τ) * ∏ k : ι, fac a σ τ k (ω k)) μ :=
    integrable_finset_sum _ fun a _ =>
      integrable_finset_sum _ fun σ _ =>
        integrable_finset_sum _ fun τ _ => hint_prod a σ τ
  have hre_int : (∫ ω : ι → Label V, (∑ a : Fin 3, ∑ σ : Cfg V, ∑ τ : Cfg V,
      (conj (f σ) * f τ) * ∏ k : ι, fac a σ τ k (ω k)).re ∂μ) =
      (∫ ω : ι → Label V, ∑ a : Fin 3, ∑ σ : Cfg V, ∑ τ : Cfg V,
        (conj (f σ) * f τ) * ∏ k : ι, fac a σ τ k (ω k) ∂μ).re :=
    Complex.reCLM.integral_comp_comm hint_all
  refine hre_int.trans ?_
  rw [integral_finset_sum _ (fun a _ =>
    integrable_finset_sum _ fun σ _ => integrable_finset_sum _ fun τ _ => hint_prod a σ τ)]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hsum_σ : (∫ ω : ι → Label V, ∑ σ : Cfg V, ∑ τ : Cfg V,
      (conj (f σ) * f τ) * ∏ k : ι, fac a σ τ k (ω k) ∂μ) =
      ∑ σ : Cfg V, ∑ τ : Cfg V,
        (conj (f σ) * f τ) * ∫ ω : ι → Label V, ∏ k : ι, fac a σ τ k (ω k) ∂μ := by
    rw [integral_finset_sum _ (fun σ _ => integrable_finset_sum _ fun τ _ => hint_prod a σ τ)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_finset_sum _ (fun τ _ => hint_prod a σ τ)]
    refine Finset.sum_congr rfl fun τ _ => integral_const_mul _ _
  rw [hsum_σ]
  have hint_fac : ∀ σ τ : Cfg V,
      (conj (f σ) * f τ) * (∫ ω : ι → Label V, ∏ k : ι, fac a σ τ k (ω k) ∂μ) =
        conj (f σ) * ((spinA D a * spinA D' a) σ τ * f τ) := by
    intro σ τ
    by_cases hfσ : f σ = 0
    · simp [hfσ]
    · by_cases hfτ : f τ = 0
      · simp [hfτ]
      · have hXσ : ∀ x ∈ X, σ x = 0 := by
          intro x hx
          by_contra hne
          exact hfσ (hf σ ⟨x, hx, hne⟩)
        have hXτ : ∀ x ∈ X, τ x = 0 := by
          intro x hx
          by_contra hne
          exact hfτ (hf τ ⟨x, hx, hne⟩)
        rw [integral_pi_prod (labelMeasure V) (fac a σ τ)]
        rw [← Finset.mul_prod_erase Finset.univ
          (fun k => ∫ p, fac a σ τ k p ∂(labelMeasure V)) (Finset.mem_univ i)]
        rw [← Finset.mul_prod_erase (Finset.univ.erase i)
          (fun k => ∫ p, fac a σ τ k p ∂(labelMeasure V))
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        have hi_int : ∫ p, fac a σ τ i p ∂(labelMeasure V) =
            spinA (A i) a (res (A i) σ) (res (A i) τ) := by
          simp only [fac, ↓reduceIte]
          exact integral_cellVec_spin (A i) a σ τ
        have hj_int : ∫ p, fac a σ τ j p ∂(labelMeasure V) =
            spinA (A j) a (res (A j) σ) (res (A j) τ) := by
          simp only [fac, hij.symm, ↓reduceIte]
          exact integral_cellVec_spin (A j) a σ τ
        have hrest_int :
            ∏ k ∈ (Finset.univ.erase i).erase j, ∫ p, fac a σ τ k p ∂(labelMeasure V) =
            ∏ k ∈ (Finset.univ.erase i).erase j,
              (if ∀ z ∈ A k, σ z = τ z then (1 : ℂ) else 0) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkj : k ≠ j := Finset.ne_of_mem_erase hk
          have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          simp only [fac, hki, hkj, ↓reduceIte]
          exact integral_cellVec_outer (A k) σ τ
        rw [hi_int, hj_int, hrest_int]
        have hmat := spinA_mul_spinA_cell cell X hij a hXσ hXτ
        dsimp only at hmat
        have hassoc :
            spinA (A i) a (res (A i) σ) (res (A i) τ) *
              (spinA (A j) a (res (A j) σ) (res (A j) τ) *
                ∏ k ∈ (Finset.univ.erase i).erase j,
                  (if ∀ z ∈ A k, σ z = τ z then (1 : ℂ) else 0)) =
            (spinA D a * spinA D' a) σ τ := by
          rw [← mul_assoc]
          exact hmat.symm
        rw [hassoc]
        ring
  simp_rw [hint_fac]
  simp only [quad, dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Finset.mul_sum]

private lemma cell_resolution_integral {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (cell : V → ι) (X : Finset V)
    (f : Cfg V → ℂ) (hf : ∀ σ, (∃ x ∈ X, σ x ≠ 0) → f σ = 0) :
    let D (k : ι) := Finset.univ.filter fun x : V => cell x = k ∧ x ∉ X
    (∫ ω : ι → Label V,
      ‖∑ σ : Cfg V, (∏ k : ι, conj (cellVec (D k) (ω k) σ)) * f σ‖ ^ 2
      ∂(Measure.pi fun _ : ι => labelMeasure V)) = sqn f := by
  intro D
  let μ : Measure (ι → Label V) := Measure.pi fun _ : ι => labelMeasure V
  haveI := isFiniteMeasure_labelMeasure (V := V)
  haveI := isFiniteMeasure_pi_label (V := V) (ι := ι)
  let fac (σ τ : Cfg V) (k : ι) (p : Label V) : ℂ :=
    cellVec (D k) p σ * conj (cellVec (D k) p τ)
  have hfac_mb : ∀ σ τ k,
      Measurable (fac σ τ k) ∧ ∃ C : ℝ, ∀ p : Label V, ‖fac σ τ k p‖ ≤ C := by
    intro σ τ k
    refine label_meas_bound (fac σ τ k) fun B => ?_
    obtain ⟨F1, hF1c, hF1e⟩ := continuous_cellVec_slice (D k) B σ
    obtain ⟨F2, hF2c, hF2e⟩ := continuous_cellVec_slice (D k) B τ
    exact ⟨fun χ => F1 χ * conj (F2 χ), hF1c.mul (Complex.continuous_conj.comp hF2c),
      fun z => by simp [fac, hF1e z, hF2e z]⟩
  have hint_prod : ∀ σ τ,
      Integrable (fun ω : ι → Label V => (conj (f σ) * f τ) * ∏ k : ι, fac σ τ k (ω k)) μ := by
    intro σ τ
    exact (integrable_pi_prod_of_meas_bound (fac σ τ) (hfac_mb σ τ)).const_mul _
  have hpointwise : ∀ ω : ι → Label V,
      ‖∑ σ : Cfg V, (∏ k : ι, conj (cellVec (D k) (ω k) σ)) * f σ‖ ^ 2 =
      (∑ σ : Cfg V, ∑ τ : Cfg V, (conj (f σ) * f τ) * ∏ k : ι, fac σ τ k (ω k)).re := by
    intro ω
    let z : ℂ := ∑ σ : Cfg V, (∏ k : ι, conj (cellVec (D k) (ω k) σ)) * f σ
    have hznorm : ‖z‖ ^ 2 = (conj z * z).re := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hznorm]
    congr 1
    dsimp [z]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_mul, map_prod]
    simp_rw [starRingEnd_self_apply]
    simp only [fac]
    rw [Finset.prod_mul_distrib]
    ring
  change ∫ ω, _ ∂μ = _
  simp_rw [hpointwise]
  have hint_all : Integrable (fun ω : ι → Label V =>
      ∑ σ : Cfg V, ∑ τ : Cfg V, (conj (f σ) * f τ) * ∏ k : ι, fac σ τ k (ω k)) μ :=
    integrable_finset_sum _ fun σ _ => integrable_finset_sum _ fun τ _ => hint_prod σ τ
  have hre_int : (∫ ω : ι → Label V, (∑ σ : Cfg V, ∑ τ : Cfg V,
      (conj (f σ) * f τ) * ∏ k : ι, fac σ τ k (ω k)).re ∂μ) =
      (∫ ω : ι → Label V, ∑ σ : Cfg V, ∑ τ : Cfg V,
        (conj (f σ) * f τ) * ∏ k : ι, fac σ τ k (ω k) ∂μ).re :=
    Complex.reCLM.integral_comp_comm hint_all
  refine hre_int.trans ?_
  have hsum_σ : (∫ ω : ι → Label V, ∑ σ : Cfg V, ∑ τ : Cfg V,
      (conj (f σ) * f τ) * ∏ k : ι, fac σ τ k (ω k) ∂μ) =
      ∑ σ : Cfg V, ∑ τ : Cfg V,
        (conj (f σ) * f τ) * ∫ ω : ι → Label V, ∏ k : ι, fac σ τ k (ω k) ∂μ := by
    rw [integral_finset_sum _ (fun σ _ => integrable_finset_sum _ fun τ _ => hint_prod σ τ)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_finset_sum _ (fun τ _ => hint_prod σ τ)]
    refine Finset.sum_congr rfl fun τ _ => integral_const_mul _ _
  rw [hsum_σ]
  have hterm : ∀ σ τ : Cfg V,
      (conj (f σ) * f τ) * (∫ ω : ι → Label V, ∏ k : ι, fac σ τ k (ω k) ∂μ) =
        if σ = τ then conj (f σ) * f σ else 0 := by
    intro σ τ
    by_cases hfσ : f σ = 0
    · by_cases hστ : σ = τ
      · subst hστ; simp [hfσ]
      · simp [hfσ, hστ]
    · by_cases hfτ : f τ = 0
      · by_cases hστ : σ = τ
        · subst hστ; exact absurd hfτ hfσ
        · simp [hfτ, hστ]
      · have hXσ : ∀ x ∈ X, σ x = 0 := fun x hx => by
          by_contra hne; exact hfσ (hf σ ⟨x, hx, hne⟩)
        have hXτ : ∀ x ∈ X, τ x = 0 := fun x hx => by
          by_contra hne; exact hfτ (hf τ ⟨x, hx, hne⟩)
        rw [integral_pi_prod (labelMeasure V) (fac σ τ)]
        have hintk : ∀ k : ι, ∫ p, fac σ τ k p ∂(labelMeasure V) =
            if ∀ x ∈ D k, σ x = τ x then (1 : ℂ) else 0 := fun k =>
          integral_cellVec_outer (D k) σ τ
        simp_rw [hintk]
        by_cases hστ : σ = τ
        · subst hστ
          simp
        · rw [if_neg hστ]
          have hex : ∃ k : ι, ¬ ∀ x ∈ D k, σ x = τ x := by
            have hne : ∃ x : V, σ x ≠ τ x := by
              by_contra hall
              push_neg at hall
              exact hστ (funext hall)
            rcases hne with ⟨x, hxne⟩
            have hxX : x ∉ X := fun hx => hxne ((hXσ x hx).trans (hXτ x hx).symm)
            refine ⟨cell x, fun hc => hxne (hc x ?_)⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hxX⟩
          rcases hex with ⟨k, hk⟩
          have hp0 : (∏ k' : ι, if ∀ x ∈ D k', σ x = τ x then (1 : ℂ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
          rw [hp0, mul_zero]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum, sqn]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma nvec_norm_sq (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) :
    ∑ a : Fin 3, nvec χ a ^ 2 = 1 := by
  have hs0 : sigma 0 = !![0, 1; 1, 0] := rfl
  have hs1 : sigma 1 = !![0, -Complex.I; Complex.I, 0] := rfl
  have hs2 : sigma 2 = !![1, 0; 0, -1] := rfl
  have hunit : (χ 0).re ^ 2 + (χ 0).im ^ 2 + (χ 1).re ^ 2 + (χ 1).im ^ 2 = 1 := by
    have h1 : (ip χ χ).re = 1 := by rw [hχ]; simp
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
      Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h1
    linear_combination h1
  rw [Fin.sum_univ_three]
  simp [nvec, hs0, hs1, hs2, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Complex.star_def, Complex.mul_re, Complex.mul_im]
  linear_combination ((χ 0).re ^ 2 + (χ 0).im ^ 2 + (χ 1).re ^ 2 + (χ 1).im ^ 2 + 1) * hunit

private lemma quad_self_mul_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (M : Op V) (hM : star M = M) (f : Cfg V → ℂ) :
    0 ≤ quad (M * M) f := by
  have h : quad (M * M) f = sqn (M *ᵥ f) := by
    simp only [quad, sqn]
    rw [← Matrix.mulVec_mulVec]
    have hdot : ∀ g : Cfg V → ℂ, star f ⬝ᵥ M *ᵥ g = star (M *ᵥ f) ⬝ᵥ g := by
      intro g
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_sum, map_mul,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
      have hent : conj (M τ σ) = M σ τ := by
        have := congrFun (congrFun hM σ) τ
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def]
          using this
      rw [hent]
      ring
    rw [hdot (M *ᵥ f), dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [h]
  exact Finset.sum_nonneg fun σ _ => sq_nonneg _

/-- **Sum over cells `D ⊂ W` lower bound (Section 4.3, equation after (L3)):**
Summing `cell_spin_dot_integral` over all pairs `i, j ∈ I_W` (with diagonal terms `i = j`
bounded by `(j_D + 1)^2 ≤ (|D|/2 + 1)^2`),
`⟨(S'_W)^2⟩ ≥ ∫ ‖f_ω‖^2 |∑_{i ∈ I_W} (j_i + 1) n_i|^2 dω - ∑_{i ∈ I_W} (|D_i|/2 + 1)^2 * ‖f‖^2`. -/
theorem cell_sum_spinSq_lower {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (cell : V → ι) (X : Finset V) (I_W : Finset ι)
    (f : Cfg V → ℂ) (hf : ∀ σ, (∃ x ∈ X, σ x ≠ 0) → f σ = 0) :
    let D (i : ι) := Finset.univ.filter fun x : V => cell x = i ∧ x ∉ X
    let S'_op (a : Fin 3) : Op V := ∑ i ∈ I_W, spinA (D i) a
    (∫ ω : ι → Label V,
        ‖∑ σ : Cfg V, (∏ k : ι, conj (cellVec (D k) (ω k) σ)) * f σ‖ ^ 2 *
          (∑ a : Fin 3, (∑ i ∈ I_W, ((((D i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) *
            nvec (dirVec (ω i).1) a) ^ 2)
        ∂(Measure.pi fun _ : ι => labelMeasure V)) -
      (∑ i ∈ I_W, (((D i).card : ℝ) / 2 + 1) ^ 2) * sqn f ≤
    ∑ a : Fin 3, quad (S'_op a * S'_op a) f := by
  intro D S'_op
  let μ : Measure (ι → Label V) := Measure.pi fun _ : ι => labelMeasure V
  haveI := isFiniteMeasure_labelMeasure (V := V)
  haveI := isFiniteMeasure_pi_label (V := V) (ι := ι)
  let W (ω : ι → Label V) : ℝ :=
    ‖∑ σ : Cfg V, (∏ k : ι, conj (cellVec (D k) (ω k) σ)) * f σ‖ ^ 2
  let v (ω : ι → Label V) (i : ι) (a : Fin 3) : ℝ :=
    ((((D i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) * nvec (dirVec (ω i).1) a
  have hW_mb : Measurable W ∧ ∃ C : ℝ, ∀ ω : ι → Label V, ‖W ω‖ ≤ C := by
    have hcell_mb : ∀ (k : ι) (σ : Cfg V),
        Measurable (fun p : Label V => conj (cellVec (D k) p σ)) ∧
        ∃ C : ℝ, ∀ p : Label V, ‖conj (cellVec (D k) p σ)‖ ≤ C := by
      intro k σ
      refine label_meas_bound _ fun B => ?_
      obtain ⟨F, hFc, hFe⟩ := continuous_cellVec_slice (D k) B σ
      exact ⟨fun χ => conj (F χ), Complex.continuous_conj.comp hFc, fun z => by rw [hFe z]⟩
    have hsum_meas : Measurable fun ω : ι → Label V =>
        ∑ σ : Cfg V, (∏ k : ι, conj (cellVec (D k) (ω k) σ)) * f σ := by
      refine Finset.measurable_sum Finset.univ fun σ _ => ?_
      refine (measurable_finset_prod_complex Finset.univ
        (fun k (ω : ι → Label V) => conj (cellVec (D k) (ω k) σ))
        (fun k _ => (hcell_mb k σ).1.comp (measurable_pi_apply k))).mul measurable_const
    have hW_meas : Measurable W := (hsum_meas.norm).pow_const 2
    choose C hC using fun k σ => (hcell_mb k σ).2
    let M : ℝ := ∑ σ : Cfg V, (∏ k : ι, max 0 (C k σ)) * ‖f σ‖
    refine ⟨hW_meas, M ^ 2, fun ω => ?_⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖∑ σ : Cfg V, (∏ k : ι, conj (cellVec (D k) (ω k) σ)) * f σ‖ ≤ M := by
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [norm_mul, norm_prod]
      exact mul_le_mul_of_nonneg_right
        (finset_prod_le_prod_of_nonneg Finset.univ _ _ (fun k _ => norm_nonneg _)
          fun k _ => (hC k σ (ω k)).trans (le_max_right 0 (C k σ)))
        (norm_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hv_mb : ∀ (i : ι) (a : Fin 3),
      Measurable (fun ω : ι → Label V => v ω i a) ∧
      ∃ C : ℝ, ∀ ω : ι → Label V, ‖v ω i a‖ ≤ C := by
    intro i a
    have hslice : Measurable (fun p : Label V =>
          ((((D i).card - 2 * p.2.card : ℕ) : ℝ) / 2 + 1) * nvec (dirVec p.1) a) ∧
        ∃ C : ℝ, ∀ p : Label V,
          ‖((((D i).card - 2 * p.2.card : ℕ) : ℝ) / 2 + 1) * nvec (dirVec p.1) a‖ ≤ C := by
      refine label_meas_bound _ fun B => ?_
      exact ⟨fun χ => ((((D i).card - 2 * B.card : ℕ) : ℝ) / 2 + 1) * nvec χ a,
        continuous_const.mul (continuous_nvec_real a), fun _ => rfl⟩
    obtain ⟨hm, C, hC⟩ := hslice
    exact ⟨hm.comp (measurable_pi_apply i), C, fun ω => hC (ω i)⟩
  have hW_int : Integrable W μ :=
    Integrable.of_bound hW_mb.1.aestronglyMeasurable hW_mb.2.choose
      (Filter.Eventually.of_forall hW_mb.2.choose_spec)
  have hpair_int : ∀ i j : ι,
      Integrable (fun ω : ι → Label V => W ω * ∑ a : Fin 3, v ω i a * v ω j a) μ := by
    intro i j
    have hmeas : Measurable fun ω : ι → Label V => W ω * ∑ a : Fin 3, v ω i a * v ω j a :=
      hW_mb.1.mul (Finset.measurable_sum Finset.univ fun a _ => (hv_mb i a).1.mul (hv_mb j a).1)
    obtain ⟨CW, hCW⟩ := hW_mb.2
    choose Ci hCi using fun a => (hv_mb i a).2
    choose Cj hCj using fun a => (hv_mb j a).2
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (max 0 CW * ∑ a : Fin 3, max 0 (Ci a) * max 0 (Cj a))
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul]
    refine mul_le_mul ((hCW ω).trans (le_max_right 0 CW))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_))
      (norm_nonneg _) (le_max_left 0 CW)
    rw [norm_mul]
    exact mul_le_mul ((hCi a ω).trans (le_max_right 0 (Ci a)))
      ((hCj a ω).trans (le_max_right 0 (Cj a))) (norm_nonneg _) (le_max_left 0 (Ci a))
  have hexpand_int :
      (∫ ω : ι → Label V, W ω * ∑ a : Fin 3, (∑ i ∈ I_W, v ω i a) ^ 2 ∂μ) =
        ∑ i ∈ I_W, ∑ j ∈ I_W, ∫ ω : ι → Label V, W ω * ∑ a : Fin 3, v ω i a * v ω j a ∂μ := by
    have hpt : ∀ ω : ι → Label V,
        W ω * ∑ a : Fin 3, (∑ i ∈ I_W, v ω i a) ^ 2 =
          ∑ i ∈ I_W, ∑ j ∈ I_W, W ω * ∑ a : Fin 3, v ω i a * v ω j a := by
      intro ω
      have h1 : ∑ a : Fin 3, (∑ i ∈ I_W, v ω i a) ^ 2 =
          ∑ i ∈ I_W, ∑ j ∈ I_W, ∑ a : Fin 3, v ω i a * v ω j a := by
        simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
    simp_rw [hpt]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hpair_int i j)]
    refine Finset.sum_congr rfl fun i _ => integral_finset_sum _ (fun j _ => hpair_int i j)
  have hdiag_le : ∀ i ∈ I_W,
      (∫ ω : ι → Label V, W ω * ∑ a : Fin 3, v ω i a * v ω i a ∂μ) ≤
        (((D i).card : ℝ) / 2 + 1) ^ 2 * sqn f := by
    intro i _
    have hpt : ∀ ω : ι → Label V,
        W ω * ∑ a : Fin 3, v ω i a * v ω i a ≤ (((D i).card : ℝ) / 2 + 1) ^ 2 * W ω := by
      intro ω
      have hsq : ∑ a : Fin 3, v ω i a * v ω i a =
          ((((D i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) ^ 2 := by
        have h1 : ∀ a : Fin 3, v ω i a * v ω i a =
            ((((D i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) ^ 2 *
              nvec (dirVec (ω i).1) a ^ 2 := fun a => by dsimp [v]; ring
        rw [Finset.sum_congr rfl fun a _ => h1 a, ← Finset.mul_sum,
          nvec_norm_sq _ (dirVec_unit _), mul_one]
      rw [hsq, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hnat : ((D i).card - 2 * (ω i).2.card : ℕ) ≤ (D i).card := Nat.sub_le _ _
      have hreal : (((D i).card - 2 * (ω i).2.card : ℕ) : ℝ) ≤ ((D i).card : ℝ) :=
        Nat.cast_le.mpr hnat
      have hnonneg : (0 : ℝ) ≤ (((D i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1 := by
        positivity
      exact pow_le_pow_left₀ hnonneg (by linarith) 2
    calc (∫ ω : ι → Label V, W ω * ∑ a : Fin 3, v ω i a * v ω i a ∂μ)
        ≤ ∫ ω : ι → Label V, (((D i).card : ℝ) / 2 + 1) ^ 2 * W ω ∂μ :=
          integral_mono (hpair_int i i) (hW_int.const_mul _) hpt
      _ = (((D i).card : ℝ) / 2 + 1) ^ 2 * ∫ ω : ι → Label V, W ω ∂μ := integral_const_mul _ _
      _ = (((D i).card : ℝ) / 2 + 1) ^ 2 * sqn f := by
          dsimp only [W, μ]
          rw [cell_resolution_integral cell X f hf]
  have hoff_eq : ∀ i ∈ I_W, ∀ j ∈ I_W.erase i,
      (∫ ω : ι → Label V, W ω * ∑ a : Fin 3, v ω i a * v ω j a ∂μ) =
        ∑ a : Fin 3, quad (spinA (D i) a * spinA (D j) a) f := by
    intro i _ j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hpt : ∀ ω : ι → Label V,
        W ω * ∑ a : Fin 3, v ω i a * v ω j a =
          W ω * ((((D i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) *
            ((((D j).card - 2 * (ω j).2.card : ℕ) : ℝ) / 2 + 1) *
            (∑ a : Fin 3, nvec (dirVec (ω i).1) a * nvec (dirVec (ω j).1) a) := by
      intro ω
      have h1 : ∀ a : Fin 3, v ω i a * v ω j a =
          ((((D i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) *
            ((((D j).card - 2 * (ω j).2.card : ℕ) : ℝ) / 2 + 1) *
            (nvec (dirVec (ω i).1) a * nvec (dirVec (ω j).1) a) := fun a => by dsimp [v]; ring
      simp_rw [h1, ← Finset.mul_sum]
      ring
    simp_rw [hpt]
    exact (cell_spin_dot_integral cell X i j hij f hf).symm
  have hRHS_expand :
      (∑ a : Fin 3, quad (S'_op a * S'_op a) f) =
        ∑ i ∈ I_W, ∑ j ∈ I_W, ∑ a : Fin 3, quad (spinA (D i) a * spinA (D j) a) f := by
    have hq_sum : ∀ a : Fin 3,
        quad (S'_op a * S'_op a) f =
          ∑ i ∈ I_W, ∑ j ∈ I_W, quad (spinA (D i) a * spinA (D j) a) f := by
      intro a
      dsimp [S'_op]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      simp only [quad, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    simp_rw [hq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hbound :
      (∑ i ∈ I_W, ∑ j ∈ I_W, ∫ ω : ι → Label V, W ω * ∑ a : Fin 3, v ω i a * v ω j a ∂μ) ≤
        (∑ i ∈ I_W, (((D i).card : ℝ) / 2 + 1) ^ 2) * sqn f +
          ∑ i ∈ I_W, ∑ j ∈ I_W, ∑ a : Fin 3, quad (spinA (D i) a * spinA (D j) a) f := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.add_sum_erase I_W _ hi, ← Finset.add_sum_erase I_W _ hi]
    have h1 := hdiag_le i hi
    have h2 : ∑ j ∈ I_W.erase i, ∫ ω : ι → Label V, W ω * ∑ a : Fin 3, v ω i a * v ω j a ∂μ =
        ∑ j ∈ I_W.erase i, ∑ a : Fin 3, quad (spinA (D i) a * spinA (D j) a) f :=
      Finset.sum_congr rfl fun j hj => hoff_eq i hi j hj
    have h3 : 0 ≤ ∑ a : Fin 3, quad (spinA (D i) a * spinA (D i) a) f :=
      Finset.sum_nonneg fun a _ => quad_self_mul_nonneg (spinA (D i) a) (spinA_star (D i) a) f
    linarith
  change (∫ ω : ι → Label V, W ω * ∑ a : Fin 3, (∑ i ∈ I_W, v ω i a) ^ 2 ∂μ) -
      (∑ i ∈ I_W, (((D i).card : ℝ) / 2 + 1) ^ 2) * sqn f ≤
    ∑ a : Fin 3, quad (S'_op a * S'_op a) f
  rw [hexpand_int, hRHS_expand]
  linarith

/-! ## Helper lemmas for Fock-space spin operators -/

private lemma orbSign_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (k i : ι) :
    orbSign k i * orbSign k i = 1 := by
  unfold orbSign
  split_ifs <;> norm_num

private lemma jwSign_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (S : Finset ι) :
    jwSign i S * jwSign i S = 1 := by
  unfold jwSign
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k _ => orbSign_sq k i

private lemma orbSign_add_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) : orbSign i j + orbSign j i = 0 := by
  unfold orbSign
  have hne : Fintype.equivFin ι i ≠ Fintype.equivFin ι j :=
    fun h => hij ((Fintype.equivFin ι).injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h, if_neg (not_lt_of_gt h)]; norm_num
  · rw [if_neg (not_lt_of_gt h), if_pos h]; norm_num

private lemma orbSign_mul_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) : orbSign i j * orbSign j i = -1 := by
  unfold orbSign
  have hne : Fintype.equivFin ι i ≠ Fintype.equivFin ι j :=
    fun h => hij ((Fintype.equivFin ι).injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h, if_neg (not_lt_of_gt h)]; norm_num
  · rw [if_neg (not_lt_of_gt h), if_pos h]; norm_num

private lemma jwSign_insert {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (S : Finset ι) (hj : j ∉ S) :
    jwSign i (insert j S) = orbSign j i * jwSign i S := by
  unfold jwSign
  exact Finset.prod_insert hj

private lemma jwSign_eq_orbSign_mul_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (S : Finset ι) (hj : j ∈ S) :
    jwSign i S = orbSign j i * jwSign i (S.erase j) := by
  rw [← jwSign_insert i j (S.erase j) (by simp), Finset.insert_erase hj]

private def fockBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) : Fock ι :=
  WithLp.toLp 2 fun T => if T = S then (1 : ℂ) else 0

private lemma fock_apply_eq_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : Fock ι) (S : Finset ι) :
    ψ S = ⟪fockBasis S, ψ⟫_ℂ := by
  rw [PiLp.inner_apply]
  rw [Finset.sum_eq_single S]
  · simp [fockBasis, RCLike.inner_apply]
  · intro T _ hne
    simp [fockBasis, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma create_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (ψ : Fock ι) (S : Finset ι) :
    (create i ψ) S = if i ∈ S then (jwSign i (S.erase i) : ℂ) * ψ (S.erase i) else 0 := by
  rw [fock_apply_eq_inner, create, LinearMap.adjoint_inner_right, PiLp.inner_apply]
  have hterm : ∀ T : Finset ι,
      inner ℂ (annihilate i (fockBasis S) T) (ψ T) =
        if i ∉ T ∧ insert i T = S then (jwSign i T : ℂ) * ψ T else 0 := by
    intro T
    change inner ℂ (if i ∈ T then (0 : ℂ) else (jwSign i T : ℂ) *
      (if insert i T = S then (1 : ℂ) else 0)) (ψ T) = _
    by_cases hT : i ∈ T
    · simp [hT]
    · by_cases hins : insert i T = S
      · simp [hT, hins, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
      · simp [hT, hins]
  simp_rw [hterm]
  by_cases hi : i ∈ S
  · rw [if_pos hi, Finset.sum_eq_single (S.erase i)]
    · simp [Finset.insert_erase hi]
    · intro T _ hTne
      rw [if_neg]
      rintro ⟨hnot, hins⟩
      apply hTne
      rw [← hins, Finset.erase_insert hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hi, Finset.sum_eq_zero]
    intro T _
    rw [if_neg]
    rintro ⟨_, hins⟩
    exact hi (hins ▸ Finset.mem_insert_self i T)

private lemma create_mul_annihilate_same {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (ψ : Fock ι) (S : Finset ι) :
    ((create i * annihilate i) ψ) S = if i ∈ S then ψ S else 0 := by
  change (create i (annihilate i ψ)) S = _
  rw [create_apply]
  by_cases hi : i ∈ S
  · rw [if_pos hi, if_pos hi]
    change (jwSign i (S.erase i) : ℂ) *
      (if i ∈ S.erase i then 0 else (jwSign i (S.erase i) : ℂ) * ψ (insert i (S.erase i))) = ψ S
    have hnot : i ∉ S.erase i := by simp
    rw [if_neg hnot, Finset.insert_erase hi, ← mul_assoc, ← Complex.ofReal_mul, jwSign_sq]
    simp
  · simp [hi]

private lemma create_mul_annihilate_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (ψ : Fock ι) (S : Finset ι) :
    ((create i * annihilate j) ψ) S =
      if i ∈ S ∧ j ∉ S then
        ((jwSign i (S.erase i) * jwSign j (S.erase i) : ℝ) : ℂ) * ψ (insert j (S.erase i))
      else 0 := by
  change (create i (annihilate j ψ)) S = _
  rw [create_apply]
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    change (jwSign i (S.erase i) : ℂ) *
      (if j ∈ S.erase i then 0 else (jwSign j (S.erase i) : ℂ) * ψ (insert j (S.erase i))) = _
    have hjiff : j ∈ S.erase i ↔ j ∈ S := Finset.mem_erase.trans (by simp [hij.symm])
    by_cases hj : j ∈ S
    · simp [hi, hj, hjiff.mpr hj]
    · have hj' : j ∉ S.erase i := mt hjiff.mp hj
      rw [if_neg hj', if_pos ⟨hi, hj⟩, Complex.ofReal_mul]
      ring
  · simp [hi]

private lemma annihilate_anticomm {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    annihilate i * annihilate j + annihilate j * annihilate i = 0 := by
  ext ψ S
  simp only [LinearMap.add_apply, LinearMap.zero_apply,
    WithLp.ofLp_add, WithLp.ofLp_zero, Pi.add_apply, Pi.zero_apply]
  change (if i ∈ S then (0 : ℂ) else (jwSign i S : ℂ) *
      (if j ∈ insert i S then 0 else (jwSign j (insert i S) : ℂ) * ψ (insert j (insert i S)))) +
    (if j ∈ S then 0 else (jwSign j S : ℂ) *
      (if i ∈ insert j S then 0 else (jwSign i (insert j S) : ℂ) * ψ (insert i (insert j S)))) = 0
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ S <;> simp [hi]
  · by_cases hi : i ∈ S
    · by_cases hj : j ∈ S <;> simp [hi, hj]
    · by_cases hj : j ∈ S
      · simp [hi, hj]
      · have hji : j ∉ insert i S := by simp [hj, Ne.symm hij]
        have hij' : i ∉ insert j S := by simp [hi, hij]
        rw [if_neg hi, if_neg hji, if_neg hj, if_neg hij',
          Finset.insert_comm, jwSign_insert j i S hi, jwSign_insert i j S hj]
        push_cast
        have hsum : (orbSign i j : ℂ) + (orbSign j i : ℂ) = 0 := by
          rw [← Complex.ofReal_add, orbSign_add_symm hij, Complex.ofReal_zero]
        linear_combination
          (jwSign i S : ℂ) * (jwSign j S : ℂ) * ψ (insert i (insert j S)) * hsum

private lemma adjoint_mul_end {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A B : Module.End ℂ E) :
    LinearMap.adjoint (A * B) = LinearMap.adjoint B * LinearMap.adjoint A :=
  LinearMap.adjoint_comp A B

private lemma create_anticomm {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    create i * create j + create j * create i = 0 := by
  have h := congrArg LinearMap.adjoint (annihilate_anticomm j i)
  simp only [map_add, map_zero, adjoint_mul_end] at h
  simpa [create] using h

private lemma annihilate_create_anticomm_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) :
    annihilate i * create j + create j * annihilate i = 0 := by
  ext ψ S
  change (annihilate i (create j ψ)) S + (create j (annihilate i ψ)) S = 0
  rw [create_apply]
  change (if i ∈ S then (0 : ℂ) else (jwSign i S : ℂ) * (create j ψ) (insert i S)) +
    (if j ∈ S then (jwSign j (S.erase j) : ℂ) * (annihilate i ψ) (S.erase j) else 0) = 0
  rw [create_apply]
  change (if i ∈ S then (0 : ℂ) else (jwSign i S : ℂ) *
      (if j ∈ insert i S then (jwSign j ((insert i S).erase j) : ℂ) * ψ ((insert i S).erase j) else 0)) +
    (if j ∈ S then (jwSign j (S.erase j) : ℂ) *
      (if i ∈ S.erase j then 0 else (jwSign i (S.erase j) : ℂ) * ψ (insert i (S.erase j))) else 0) = 0
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · have hi' : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
      simp [hi, hj, hi']
    · simp [hi, hj]
  · by_cases hj : j ∈ S
    · have hj_ins : j ∈ insert i S := Finset.mem_insert_of_mem hj
      have hi_er : i ∉ S.erase j := fun h => hi (Finset.mem_of_mem_erase h)
      have hcomm : (insert i S).erase j = insert i (S.erase j) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hkj, rfl | hkS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hkj, hkS⟩
        · rintro (rfl | ⟨hkj, hkS⟩)
          · exact ⟨hij, Or.inl rfl⟩
          · exact ⟨hkj, Or.inr hkS⟩
      rw [if_neg hi, if_pos hj_ins, if_pos hj, if_neg hi_er, hcomm,
        jwSign_eq_orbSign_mul_erase i j S hj, jwSign_insert j i (S.erase j) hi_er]
      push_cast
      have hprod : (orbSign j i : ℂ) * (orbSign i j : ℂ) = -1 := by
        rw [← Complex.ofReal_mul, mul_comm, orbSign_mul_symm hij]
        simp
      linear_combination
        (jwSign i (S.erase j) : ℂ) * (jwSign j (S.erase j) : ℂ) * ψ (insert i (S.erase j)) * hprod
    · have hj_ins : j ∉ insert i S := by simp [hj, Ne.symm hij]
      simp [hi, hj, hj_ins]

private lemma singleOp_apply {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    (singleOp x ψ) S =
      if ((x, (0 : Fin 2)) ∈ S ∧ (x, (1 : Fin 2)) ∉ S) ∨
         ((x, (1 : Fin 2)) ∈ S ∧ (x, (0 : Fin 2)) ∉ S) then ψ S else 0 := by
  have hsn : ∀ φ : Fock (V × Fin 2), (siteNumber x φ) S =
      ((if (x, (0 : Fin 2)) ∈ S then (1 : ℂ) else 0) +
       (if (x, (1 : Fin 2)) ∈ S then 1 else 0)) * φ S := by
    intro φ
    simp only [siteNumber, Fin.sum_univ_two, LinearMap.add_apply, WithLp.ofLp_add, Pi.add_apply,
      create_mul_annihilate_same]
    by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S <;> simp [h0, h1]
    ring
  change (siteNumber x ((2 - siteNumber x) ψ)) S = _
  rw [hsn]
  have hsub : ((2 - siteNumber x) ψ) S = 2 * ψ S - (siteNumber x ψ) S := by
    simp only [LinearMap.sub_apply, WithLp.ofLp_sub, Pi.sub_apply]
    change ((2 : Module.End ℂ _) ψ) S - _ = _
    have h2 : ((2 : Module.End ℂ (Fock (V × Fin 2))) ψ) S = 2 * ψ S := by
      have h2end : (2 : Module.End ℂ (Fock (V × Fin 2))) = 1 + 1 := (one_add_one_eq_two).symm
      rw [h2end]
      simp [two_mul]
    rw [h2]
  rw [hsub, hsn]
  by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S <;>
    simp [h0, h1] <;> ring

private lemma hasHoleOp_comm_create_annihilate {V : Type*} [Fintype V] [DecidableEq V]
    (W : Finset V) (x : V) (σ τ : Fin 2) :
    hasHoleOp W * (create (x, σ) * annihilate (x, τ)) =
      (create (x, σ) * annihilate (x, τ)) * hasHoleOp W := by
  ext ψ S
  by_cases hστ : σ = τ
  · subst hστ
    change (hasHoleOp W ((create (x, σ) * annihilate (x, σ)) ψ)) S =
      ((create (x, σ) * annihilate (x, σ)) (hasHoleOp W ψ)) S
    change (if ∃ y ∈ W, (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S then
        ((create (x, σ) * annihilate (x, σ)) ψ) S else 0) = _
    rw [create_mul_annihilate_same, create_mul_annihilate_same]
    change _ = if (x, σ) ∈ S then
        (if ∃ y ∈ W, (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S then ψ S else 0) else 0
    by_cases h1 : ∃ y ∈ W, (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S <;>
      by_cases h2 : (x, σ) ∈ S <;> simp only [h1, h2, ↓reduceIte]
  · have hne : (x, σ) ≠ (x, τ) := fun h => hστ (congrArg Prod.snd h)
    change (hasHoleOp W ((create (x, σ) * annihilate (x, τ)) ψ)) S =
      ((create (x, σ) * annihilate (x, τ)) (hasHoleOp W ψ)) S
    change (if ∃ y ∈ W, (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S then
        ((create (x, σ) * annihilate (x, τ)) ψ) S else 0) = _
    rw [create_mul_annihilate_ne hne, create_mul_annihilate_ne hne]
    by_cases hocc : (x, σ) ∈ S ∧ (x, τ) ∉ S
    · rw [if_pos hocc, if_pos hocc]
      let S' := insert (x, τ) (S.erase (x, σ))
      have hhole_iff : (∃ y ∈ W, (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S) ↔
          (∃ y ∈ W, (y, (0 : Fin 2)) ∉ S' ∧ (y, (1 : Fin 2)) ∉ S') := by
        refine exists_congr fun y => and_congr_right fun _ => ?_
        by_cases hyx : y = x
        · subst hyx
          have hnot1 : ¬ ((y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S) := by
            rintro ⟨h0, h1⟩
            fin_cases σ
            · exact h0 hocc.1
            · exact h1 hocc.1
          have hnot2 : ¬ ((y, (0 : Fin 2)) ∉ S' ∧ (y, (1 : Fin 2)) ∉ S') := by
            rintro ⟨h0, h1⟩
            have hmem : (y, τ) ∈ S' := Finset.mem_insert_self _ _
            fin_cases τ
            · exact h0 hmem
            · exact h1 hmem
          exact iff_of_false hnot1 hnot2
        · have h0 : (y, (0 : Fin 2)) ∈ S' ↔ (y, (0 : Fin 2)) ∈ S := by
            simp [S', hyx]
          have h1 : (y, (1 : Fin 2)) ∈ S' ↔ (y, (1 : Fin 2)) ∈ S := by
            simp [S', hyx]
          simp [h0, h1]
      change (if ∃ y ∈ W, (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S then
          ((jwSign (x, σ) (S.erase (x, σ)) * jwSign (x, τ) (S.erase (x, σ)) : ℝ) : ℂ) * ψ S' else 0) =
        ((jwSign (x, σ) (S.erase (x, σ)) * jwSign (x, τ) (S.erase (x, σ)) : ℝ) : ℂ) *
          (if ∃ y ∈ W, (y, (0 : Fin 2)) ∉ S' ∧ (y, (1 : Fin 2)) ∉ S' then ψ S' else 0)
      by_cases hh : ∃ y ∈ W, (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S
      · rw [if_pos hh, if_pos (hhole_iff.mp hh)]
      · rw [if_neg hh, if_neg (mt hhole_iff.mpr hh), mul_zero]
    · rw [if_neg hocc, if_neg hocc]
      split_ifs <;> rfl

/-- **Commutation of `hasHoleOp W` with `boxSpinSq W` and upper bound `S_W^2 ≤ (|W|/2)(|W|/2 + 1)`:** -/
theorem hasHoleOp_comm_boxSpinSq {V : Type*} [Fintype V] [DecidableEq V] (W : Finset V) :
    hasHoleOp W * boxSpinSq W = boxSpinSq W * hasHoleOp W := by
  have hspin : ∀ (a : Fin 3) (x : V), Commute (hasHoleOp W) (spinOp a x) := by
    intro a x
    unfold spinOp
    refine (commute_finset_sum_left Finset.univ _ _ fun σ _ =>
      commute_finset_sum_left Finset.univ _ _ fun τ _ => ?_).symm
    have hc : Commute (hasHoleOp W) (create (x, σ) * annihilate (x, τ)) :=
      hasHoleOp_comm_create_annihilate W x σ τ
    exact hc.symm.smul_left _
  have hcomp : ∀ a : Fin 3, Commute (hasHoleOp W) (boxSpinComp W a) := by
    intro a
    unfold boxSpinComp
    exact (commute_finset_sum_left W _ _ fun x _ => (hspin a x).symm).symm
  unfold boxSpinSq
  exact (commute_finset_sum_left Finset.univ _ _ fun a _ =>
    ((hcomp a).symm.mul_left (hcomp a).symm)).symm.eq

private lemma spinOp_expand_0 {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    spinOp 0 x = (1 / 2 : ℂ) • (create (x, (0 : Fin 2)) * annihilate (x, (1 : Fin 2)) +
      create (x, (1 : Fin 2)) * annihilate (x, (0 : Fin 2))) := by
  have hp0 : pauli 0 = !![0, 1; 1, 0] := rfl
  simp [spinOp, hp0, Fin.sum_univ_two, smul_add]

private lemma spinOp_expand_1 {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    spinOp 1 x = (-Complex.I / 2) • (create (x, (0 : Fin 2)) * annihilate (x, (1 : Fin 2))) +
      (Complex.I / 2) • (create (x, (1 : Fin 2)) * annihilate (x, (0 : Fin 2))) := by
  have hp1 : pauli 1 = !![0, -Complex.I; Complex.I, 0] := rfl
  simp [spinOp, hp1, Fin.sum_univ_two]

private lemma spinOp_expand_2 {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    spinOp 2 x = (1 / 2 : ℂ) • (create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2)) -
      create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2))) := by
  have hp2 : pauli 2 = !![1, 0; 0, -1] := rfl
  simp [spinOp, hp2, Fin.sum_univ_two, neg_div, smul_sub, sub_eq_add_neg]

private lemma spinOp_sq {V : Type*} [Fintype V] [DecidableEq V] (a : Fin 3) (x : V) :
    spinOp a x * spinOp a x = (1 / 4 : ℂ) • singleOp x := by
  let E01 := create (x, (0 : Fin 2)) * annihilate (x, (1 : Fin 2))
  let E10 := create (x, (1 : Fin 2)) * annihilate (x, (0 : Fin 2))
  let E00 := create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2))
  let E11 := create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2))
  have hne01 : (x, (0 : Fin 2)) ≠ (x, (1 : Fin 2)) := by simp
  have hne10 : (x, (1 : Fin 2)) ≠ (x, (0 : Fin 2)) := by simp
  have h01_01 : E01 * E01 = 0 := by
    ext ψ S
    change ((create (x, (0 : Fin 2)) * annihilate (x, (1 : Fin 2))) (E01 ψ)) S = 0
    rw [create_mul_annihilate_ne hne01]
    by_cases h : (x, (0 : Fin 2)) ∈ S ∧ (x, (1 : Fin 2)) ∉ S
    · rw [if_pos h]
      change _ * ((create (x, (0 : Fin 2)) * annihilate (x, (1 : Fin 2))) ψ) _ = 0
      rw [create_mul_annihilate_ne hne01, if_neg, mul_zero]
      rintro ⟨h0, _⟩
      simp at h0
    · rw [if_neg h]
  have h10_10 : E10 * E10 = 0 := by
    ext ψ S
    change ((create (x, (1 : Fin 2)) * annihilate (x, (0 : Fin 2))) (E10 ψ)) S = 0
    rw [create_mul_annihilate_ne hne10]
    by_cases h : (x, (1 : Fin 2)) ∈ S ∧ (x, (0 : Fin 2)) ∉ S
    · rw [if_pos h]
      change _ * ((create (x, (1 : Fin 2)) * annihilate (x, (0 : Fin 2))) ψ) _ = 0
      rw [create_mul_annihilate_ne hne10, if_neg, mul_zero]
      rintro ⟨h1, _⟩
      simp at h1
    · rw [if_neg h]
  have h01_10 : ∀ ψ S, ((E01 * E10) ψ) S =
      if (x, (0 : Fin 2)) ∈ S ∧ (x, (1 : Fin 2)) ∉ S then ψ S else 0 := by
    intro ψ S
    change ((create (x, (0 : Fin 2)) * annihilate (x, (1 : Fin 2)))
      ((create (x, (1 : Fin 2)) * annihilate (x, (0 : Fin 2))) ψ)) S = _
    rw [create_mul_annihilate_ne hne01]
    by_cases h : (x, (0 : Fin 2)) ∈ S ∧ (x, (1 : Fin 2)) ∉ S
    · rw [if_pos h, if_pos h, create_mul_annihilate_ne hne10]
      set T := S.erase (x, (0 : Fin 2))
      have h1T : (x, (1 : Fin 2)) ∉ T := fun hm => h.2 (Finset.mem_of_mem_erase hm)
      have h0T : (x, (0 : Fin 2)) ∉ T := by simp [T]
      have hcond' : (x, (1 : Fin 2)) ∈ insert (x, (1 : Fin 2)) T ∧
          (x, (0 : Fin 2)) ∉ insert (x, (1 : Fin 2)) T := ⟨Finset.mem_insert_self _ _, by simp [h0T]⟩
      rw [if_pos hcond']
      have her : (insert (x, (1 : Fin 2)) T).erase (x, (1 : Fin 2)) = T := Finset.erase_insert h1T
      have hins : insert (x, (0 : Fin 2)) T = S := Finset.insert_erase h.1
      rw [her, hins, ← mul_assoc, ← Complex.ofReal_mul]
      have hsq : (jwSign (x, (0 : Fin 2)) T * jwSign (x, (1 : Fin 2)) T) *
          (jwSign (x, (1 : Fin 2)) T * jwSign (x, (0 : Fin 2)) T) = 1 := by
        calc (jwSign (x, (0 : Fin 2)) T * jwSign (x, (1 : Fin 2)) T) *
              (jwSign (x, (1 : Fin 2)) T * jwSign (x, (0 : Fin 2)) T)
            = (jwSign (x, (0 : Fin 2)) T * jwSign (x, (0 : Fin 2)) T) *
              (jwSign (x, (1 : Fin 2)) T * jwSign (x, (1 : Fin 2)) T) := by ring
          _ = 1 * 1 := by rw [jwSign_sq, jwSign_sq]
          _ = 1 := one_mul 1
      rw [hsq, Complex.ofReal_one, one_mul]
    · simp [h]
  have h10_01 : ∀ ψ S, ((E10 * E01) ψ) S =
      if (x, (1 : Fin 2)) ∈ S ∧ (x, (0 : Fin 2)) ∉ S then ψ S else 0 := by
    intro ψ S
    change ((create (x, (1 : Fin 2)) * annihilate (x, (0 : Fin 2)))
      ((create (x, (0 : Fin 2)) * annihilate (x, (1 : Fin 2))) ψ)) S = _
    rw [create_mul_annihilate_ne hne10]
    by_cases h : (x, (1 : Fin 2)) ∈ S ∧ (x, (0 : Fin 2)) ∉ S
    · rw [if_pos h, if_pos h, create_mul_annihilate_ne hne01]
      set T := S.erase (x, (1 : Fin 2))
      have h0T : (x, (0 : Fin 2)) ∉ T := fun hm => h.2 (Finset.mem_of_mem_erase hm)
      have h1T : (x, (1 : Fin 2)) ∉ T := by simp [T]
      have hcond' : (x, (0 : Fin 2)) ∈ insert (x, (0 : Fin 2)) T ∧
          (x, (1 : Fin 2)) ∉ insert (x, (0 : Fin 2)) T := ⟨Finset.mem_insert_self _ _, by simp [h1T]⟩
      rw [if_pos hcond']
      have her : (insert (x, (0 : Fin 2)) T).erase (x, (0 : Fin 2)) = T := Finset.erase_insert h0T
      have hins : insert (x, (1 : Fin 2)) T = S := Finset.insert_erase h.1
      rw [her, hins, ← mul_assoc, ← Complex.ofReal_mul]
      have hsq : (jwSign (x, (1 : Fin 2)) T * jwSign (x, (0 : Fin 2)) T) *
          (jwSign (x, (0 : Fin 2)) T * jwSign (x, (1 : Fin 2)) T) = 1 := by
        calc (jwSign (x, (1 : Fin 2)) T * jwSign (x, (0 : Fin 2)) T) *
              (jwSign (x, (0 : Fin 2)) T * jwSign (x, (1 : Fin 2)) T)
            = (jwSign (x, (1 : Fin 2)) T * jwSign (x, (1 : Fin 2)) T) *
              (jwSign (x, (0 : Fin 2)) T * jwSign (x, (0 : Fin 2)) T) := by ring
          _ = 1 * 1 := by rw [jwSign_sq, jwSign_sq]
          _ = 1 := one_mul 1
      rw [hsq, Complex.ofReal_one, one_mul]
    · simp [h]
  have hsum_off : E01 * E10 + E10 * E01 = singleOp x := by
    ext ψ S
    simp only [LinearMap.add_apply, WithLp.ofLp_add, Pi.add_apply, h01_10, h10_01, singleOp_apply]
    by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S <;> simp [h0, h1]
  have hdiag_sq : (E00 - E11) * (E00 - E11) = singleOp x := by
    ext ψ S
    change ((E00 - E11) ((E00 - E11) ψ)) S = (singleOp x ψ) S
    simp only [LinearMap.sub_apply, WithLp.ofLp_sub, Pi.sub_apply, E00, E11,
      create_mul_annihilate_same, singleOp_apply]
    by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S <;> simp [h0, h1]
  fin_cases a
  · change spinOp 0 x * spinOp 0 x = _
    rw [spinOp_expand_0]
    change ((1 / 2 : ℂ) • (E01 + E10)) * ((1 / 2 : ℂ) • (E01 + E10)) = _
    rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, h01_01, h10_10, zero_add, add_zero, hsum_off]
    congr 1
    norm_num
  · change spinOp 1 x * spinOp 1 x = _
    rw [spinOp_expand_1]
    change ((-Complex.I / 2) • E01 + (Complex.I / 2) • E10) *
      ((-Complex.I / 2) • E01 + (Complex.I / 2) • E10) = _
    rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, h01_01, h10_10, smul_zero, smul_zero,
      zero_add, add_zero]
    have hc1 : (-Complex.I / 2) * (Complex.I / 2) = (1 / 4 : ℂ) := by
      linear_combination -Complex.I_sq / 4
    have hc2 : (Complex.I / 2) * (-Complex.I / 2) = (1 / 4 : ℂ) := by
      linear_combination -Complex.I_sq / 4
    rw [hc1, hc2, ← smul_add, hsum_off]
  · change spinOp 2 x * spinOp 2 x = _
    rw [spinOp_expand_2]
    change ((1 / 2 : ℂ) • (E00 - E11)) * ((1 / 2 : ℂ) • (E00 - E11)) = _
    rw [smul_mul_smul_comm, hdiag_sq]
    congr 1
    norm_num

private lemma spinOp_isSymmetric {V : Type*} [Fintype V] [DecidableEq V] (a : Fin 3) (x : V) :
    (spinOp a x).IsSymmetric := by
  have hadj : LinearMap.adjoint (spinOp a x) = spinOp a x := by
    unfold spinOp
    rw [map_sum]
    simp_rw [map_sum, map_smulₛₗ, adjoint_mul_end, create, LinearMap.adjoint_adjoint]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    have hpauli : conj (pauli a τ σ / 2) = pauli a σ τ / 2 := by
      have hp0 : pauli 0 = !![0, 1; 1, 0] := rfl
      have hp1 : pauli 1 = !![0, -Complex.I; Complex.I, 0] := rfl
      have hp2 : pauli 2 = !![1, 0; 0, -1] := rfl
      have h2 : conj (2 : ℂ) = 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
      fin_cases a <;> fin_cases σ <;> fin_cases τ <;> simp [hp0, hp1, hp2, neg_div, h2]
    rw [hpauli]
  intro u v
  rw [← hadj, LinearMap.adjoint_inner_left, hadj]

private lemma diagOp_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finset ι → Prop) [DecidablePred P] (A : Module.End ℂ (Fock ι))
    (hA : ∀ ψ S, A ψ S = if P S then ψ S else 0) :
    LinearMap.adjoint A = A := by
  apply LinearMap.ext; intro ψ
  apply ext_inner_left ℂ; intro χ
  rw [LinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hA, hA]
  by_cases h : P S <;> simp [h]

private lemma singleOp_mul_create_annihilate_same_site {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) {σ τ : Fin 2} (hστ : σ ≠ τ) :
    singleOp x * (create (x, σ) * annihilate (x, τ)) = create (x, σ) * annihilate (x, τ) ∧
    (create (x, σ) * annihilate (x, τ)) * singleOp x = create (x, σ) * annihilate (x, τ) := by
  have hne : (x, σ) ≠ (x, τ) := fun h => hστ (congrArg Prod.snd h)
  constructor
  · ext ψ S
    change (singleOp x ((create (x, σ) * annihilate (x, τ)) ψ)) S = _
    rw [singleOp_apply, create_mul_annihilate_ne hne]
    by_cases hocc : (x, σ) ∈ S ∧ (x, τ) ∉ S
    · have hsing : ((x, (0 : Fin 2)) ∈ S ∧ (x, (1 : Fin 2)) ∉ S) ∨
          ((x, (1 : Fin 2)) ∈ S ∧ (x, (0 : Fin 2)) ∉ S) := by
        fin_cases σ <;> fin_cases τ
        · exact absurd rfl hστ
        · exact Or.inl hocc
        · exact Or.inr hocc
        · exact absurd rfl hστ
      rw [if_pos hsing, if_pos hocc]
    · rw [if_neg hocc]
      split_ifs <;> rfl
  · ext ψ S
    change ((create (x, σ) * annihilate (x, τ)) (singleOp x ψ)) S = _
    rw [create_mul_annihilate_ne hne, create_mul_annihilate_ne hne]
    by_cases hocc : (x, σ) ∈ S ∧ (x, τ) ∉ S
    · rw [if_pos hocc, if_pos hocc, singleOp_apply]
      set S' := insert (x, τ) (S.erase (x, σ))
      have hsing' : ((x, (0 : Fin 2)) ∈ S' ∧ (x, (1 : Fin 2)) ∉ S') ∨
          ((x, (1 : Fin 2)) ∈ S' ∧ (x, (0 : Fin 2)) ∉ S') := by
        have hmem1 : (x, τ) ∈ S' := Finset.mem_insert_self _ _
        have hmem2 : (x, σ) ∉ S' := by simp [S', hne]
        fin_cases σ <;> fin_cases τ
        · exact absurd rfl hστ
        · exact Or.inr ⟨hmem1, hmem2⟩
        · exact Or.inl ⟨hmem1, hmem2⟩
        · exact absurd rfl hστ
      rw [if_pos hsing']
    · rw [if_neg hocc, if_neg hocc]

private lemma singleOp_comm_create_annihilate_other_site {V : Type*} [Fintype V] [DecidableEq V]
    {x y : V} (hxy : x ≠ y) {σ τ : Fin 2} (hστ : σ ≠ τ) :
    singleOp y * (create (x, σ) * annihilate (x, τ)) =
      (create (x, σ) * annihilate (x, τ)) * singleOp y := by
  have hne : (x, σ) ≠ (x, τ) := fun h => hστ (congrArg Prod.snd h)
  ext ψ S
  change (singleOp y ((create (x, σ) * annihilate (x, τ)) ψ)) S =
    ((create (x, σ) * annihilate (x, τ)) (singleOp y ψ)) S
  rw [singleOp_apply, create_mul_annihilate_ne hne, create_mul_annihilate_ne hne]
  by_cases hocc : (x, σ) ∈ S ∧ (x, τ) ∉ S
  · rw [if_pos hocc, if_pos hocc, singleOp_apply]
    set S' := insert (x, τ) (S.erase (x, σ))
    have h0 : (y, (0 : Fin 2)) ∈ S' ↔ (y, (0 : Fin 2)) ∈ S := by simp [S', Ne.symm hxy]
    have h1 : (y, (1 : Fin 2)) ∈ S' ↔ (y, (1 : Fin 2)) ∈ S := by simp [S', Ne.symm hxy]
    by_cases hs : ((y, (0 : Fin 2)) ∈ S ∧ (y, (1 : Fin 2)) ∉ S) ∨
        ((y, (1 : Fin 2)) ∈ S ∧ (y, (0 : Fin 2)) ∉ S)
    · have hs' : ((y, (0 : Fin 2)) ∈ S' ∧ (y, (1 : Fin 2)) ∉ S') ∨
          ((y, (1 : Fin 2)) ∈ S' ∧ (y, (0 : Fin 2)) ∉ S') := by simpa [h0, h1] using hs
      rw [if_pos hs, if_pos hs']
    · have hs' : ¬ (((y, (0 : Fin 2)) ∈ S' ∧ (y, (1 : Fin 2)) ∉ S') ∨
          ((y, (1 : Fin 2)) ∈ S' ∧ (y, (0 : Fin 2)) ∉ S')) := by simpa [h0, h1] using hs
      rw [if_neg hs, if_neg hs', mul_zero]
  · rw [if_neg hocc, if_neg hocc]
    split_ifs <;> rfl

private lemma end_mul_apply {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (A B : Module.End ℂ E) (ψ : E) : (A * B) ψ = A (B ψ) := rfl

private lemma diag_apply_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Module.End ℂ (Fock ι)} {f g : Finset ι → ℂ}
    (hA : ∀ ψ S, (A ψ) S = f S * ψ S) (hB : ∀ ψ S, (B ψ) S = g S * ψ S) :
    ∀ ψ S, ((A * B) ψ) S = (f S * g S) * ψ S := by
  intro ψ S
  rw [end_mul_apply, hA, hB, mul_assoc]

private lemma singletOp_eq_half_adjoint_mul {V : Type*} [Fintype V] [DecidableEq V]
    {x y : V} (hxy : x ≠ y) :
    let K := (annihilate (x, (0 : Fin 2)) * annihilate (y, (1 : Fin 2)) -
        annihilate (x, (1 : Fin 2)) * annihilate (y, (0 : Fin 2))) *
      (singleOp x * singleOp y)
    singletOp x y = (1 / 2 : ℂ) • (LinearMap.adjoint K * K) := by
  intro K
  let Q := singleOp x * singleOp y
  let c1 := annihilate (x, (0 : Fin 2))
  let c2 := annihilate (y, (1 : Fin 2))
  let c3 := annihilate (x, (1 : Fin 2))
  let c4 := annihilate (y, (0 : Fin 2))
  let d1 := create (x, (0 : Fin 2))
  let d2 := create (y, (1 : Fin 2))
  let d3 := create (x, (1 : Fin 2))
  let d4 := create (y, (0 : Fin 2))
  have hQ_adj : LinearMap.adjoint Q = Q := by
    refine diagOp_adjoint
      (fun S => (((x, (0 : Fin 2)) ∈ S ∧ (x, (1 : Fin 2)) ∉ S) ∨
          ((x, (1 : Fin 2)) ∈ S ∧ (x, (0 : Fin 2)) ∉ S)) ∧
        (((y, (0 : Fin 2)) ∈ S ∧ (y, (1 : Fin 2)) ∉ S) ∨
          ((y, (1 : Fin 2)) ∈ S ∧ (y, (0 : Fin 2)) ∉ S)))
      Q fun ψ S => ?_
    change (singleOp x (singleOp y ψ)) S = _
    rw [singleOp_apply, singleOp_apply]
    split_ifs <;> simp_all
  have hA_adj : LinearMap.adjoint (c1 * c2 - c3 * c4) = d2 * d1 - d4 * d3 := by
    rw [map_sub, adjoint_mul_end, adjoint_mul_end]
    rfl
  have hKK : LinearMap.adjoint K * K = Q * ((d2 * d1 - d4 * d3) * (c1 * c2 - c3 * c4)) * Q := by
    change LinearMap.adjoint ((c1 * c2 - c3 * c4) * Q) * ((c1 * c2 - c3 * c4) * Q) = _
    rw [adjoint_mul_end, hQ_adj, hA_adj]
    simp [mul_assoc]
  have hswap_dd : ∀ {i j : V × Fin 2}, i ≠ j → create i * create j = -(create j * create i) :=
    fun {i j} _ => eq_neg_of_add_eq_zero_left (create_anticomm i j)
  have hswap_dc : ∀ {i j : V × Fin 2}, i ≠ j → create i * annihilate j = -(annihilate j * create i) :=
    fun {i j} hij => eq_neg_of_add_eq_zero_right (annihilate_create_anticomm_ne hij.symm)
  have h21 : (y, (1 : Fin 2)) ≠ (x, (0 : Fin 2)) := fun h => hxy (congrArg Prod.fst h).symm
  have h23 : (y, (1 : Fin 2)) ≠ (x, (1 : Fin 2)) := fun h => hxy (congrArg Prod.fst h).symm
  have h43 : (y, (0 : Fin 2)) ≠ (x, (1 : Fin 2)) := fun h => hxy (congrArg Prod.fst h).symm
  have h41 : (y, (0 : Fin 2)) ≠ (x, (0 : Fin 2)) := fun h => hxy (congrArg Prod.fst h).symm
  have ht1 : d2 * d1 * (c1 * c2) = (d1 * c1) * (d2 * c2) := by
    calc d2 * d1 * (c1 * c2)
        = (-(d1 * d2)) * (c1 * c2) := by rw [hswap_dd h21]
      _ = -(d1 * (d2 * c1) * c2) := by simp [mul_assoc]
      _ = -(d1 * (-(c1 * d2)) * c2) := by rw [hswap_dc h21]
      _ = (d1 * c1) * (d2 * c2) := by simp [mul_assoc]
  have ht2 : d2 * d1 * (c3 * c4) = (d1 * c3) * (d2 * c4) := by
    calc d2 * d1 * (c3 * c4)
        = (-(d1 * d2)) * (c3 * c4) := by rw [hswap_dd h21]
      _ = -(d1 * (d2 * c3) * c4) := by simp [mul_assoc]
      _ = -(d1 * (-(c3 * d2)) * c4) := by rw [hswap_dc h23]
      _ = (d1 * c3) * (d2 * c4) := by simp [mul_assoc]
  have ht3 : d4 * d3 * (c1 * c2) = (d3 * c1) * (d4 * c2) := by
    calc d4 * d3 * (c1 * c2)
        = (-(d3 * d4)) * (c1 * c2) := by rw [hswap_dd h43]
      _ = -(d3 * (d4 * c1) * c2) := by simp [mul_assoc]
      _ = -(d3 * (-(c1 * d4)) * c2) := by rw [hswap_dc h41]
      _ = (d3 * c1) * (d4 * c2) := by simp [mul_assoc]
  have ht4 : d4 * d3 * (c3 * c4) = (d3 * c3) * (d4 * c4) := by
    calc d4 * d3 * (c3 * c4)
        = (-(d3 * d4)) * (c3 * c4) := by rw [hswap_dd h43]
      _ = -(d3 * (d4 * c3) * c4) := by simp [mul_assoc]
      _ = -(d3 * (-(c3 * d4)) * c4) := by rw [hswap_dc h43]
      _ = (d3 * c3) * (d4 * c4) := by simp [mul_assoc]
  have hAA : (d2 * d1 - d4 * d3) * (c1 * c2 - c3 * c4) =
      (d1 * c1) * (d2 * c2) + (d3 * c3) * (d4 * c4) -
        ((d1 * c3) * (d2 * c4) + (d3 * c1) * (d4 * c2)) := by
    rw [sub_mul, mul_sub, mul_sub, ht1, ht2, ht3, ht4]
    abel
  have hQ_off1 : Q * ((d1 * c3) * (d2 * c4)) * Q = (d1 * c3) * (d2 * c4) := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hx := singleOp_mul_create_annihilate_same_site x h01
    have hy := singleOp_mul_create_annihilate_same_site y h10
    have hcx := singleOp_comm_create_annihilate_other_site hxy h01
    have hcy := singleOp_comm_create_annihilate_other_site hxy.symm h10
    calc (singleOp x * singleOp y) * ((d1 * c3) * (d2 * c4)) * (singleOp x * singleOp y)
        = singleOp x * (singleOp y * (d1 * c3)) * (d2 * c4) * singleOp x * singleOp y := by
          simp [mul_assoc]
      _ = singleOp x * ((d1 * c3) * singleOp y) * (d2 * c4) * singleOp x * singleOp y := by
          rw [hcx]
      _ = (singleOp x * (d1 * c3)) * (singleOp y * (d2 * c4)) * singleOp x * singleOp y := by
          simp [mul_assoc]
      _ = (d1 * c3) * (d2 * c4) * singleOp x * singleOp y := by rw [hx.1, hy.1]
      _ = (d1 * c3) * ((d2 * c4) * singleOp x) * singleOp y := by simp [mul_assoc]
      _ = (d1 * c3) * (singleOp x * (d2 * c4)) * singleOp y := by rw [← hcy]
      _ = ((d1 * c3) * singleOp x) * ((d2 * c4) * singleOp y) := by simp [mul_assoc]
      _ = (d1 * c3) * (d2 * c4) := by rw [hx.2, hy.2]
  have hQ_off2 : Q * ((d3 * c1) * (d4 * c2)) * Q = (d3 * c1) * (d4 * c2) := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hx := singleOp_mul_create_annihilate_same_site x h10
    have hy := singleOp_mul_create_annihilate_same_site y h01
    have hcx := singleOp_comm_create_annihilate_other_site hxy h10
    have hcy := singleOp_comm_create_annihilate_other_site hxy.symm h01
    calc (singleOp x * singleOp y) * ((d3 * c1) * (d4 * c2)) * (singleOp x * singleOp y)
        = singleOp x * (singleOp y * (d3 * c1)) * (d4 * c2) * singleOp x * singleOp y := by
          simp [mul_assoc]
      _ = singleOp x * ((d3 * c1) * singleOp y) * (d4 * c2) * singleOp x * singleOp y := by
          rw [hcx]
      _ = (singleOp x * (d3 * c1)) * (singleOp y * (d4 * c2)) * singleOp x * singleOp y := by
          simp [mul_assoc]
      _ = (d3 * c1) * (d4 * c2) * singleOp x * singleOp y := by rw [hx.1, hy.1]
      _ = (d3 * c1) * ((d4 * c2) * singleOp x) * singleOp y := by simp [mul_assoc]
      _ = (d3 * c1) * (singleOp x * (d4 * c2)) * singleOp y := by rw [← hcy]
      _ = ((d3 * c1) * singleOp x) * ((d4 * c2) * singleOp y) := by simp [mul_assoc]
      _ = (d3 * c1) * (d4 * c2) := by rw [hx.2, hy.2]
  have hdiag : (1 / 4 : ℂ) • Q - (1 / 4 : ℂ) • ((d1 * c1 - d3 * c3) * (d4 * c4 - d2 * c2)) =
      (1 / 2 : ℂ) • (Q * ((d1 * c1) * (d2 * c2) + (d3 * c3) * (d4 * c4)) * Q) := by
    have hn_diag : ∀ (o : V × Fin 2) (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)),
        ((create o * annihilate o) ψ) S = (if o ∈ S then (1 : ℂ) else 0) * ψ S := fun o ψ S => by
      rw [create_mul_annihilate_same]
      split_ifs <;> simp
    have hs_diag : ∀ (z : V) (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)),
        (singleOp z ψ) S =
          (if ((z, (0 : Fin 2)) ∈ S ∧ (z, (1 : Fin 2)) ∉ S) ∨
              ((z, (1 : Fin 2)) ∈ S ∧ (z, (0 : Fin 2)) ∉ S) then (1 : ℂ) else 0) * ψ S :=
      fun z ψ S => by
        rw [singleOp_apply]
        split_ifs <;> simp
    have hQ_diag : ∀ (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)),
        (Q ψ) S =
          ((if ((x, (0 : Fin 2)) ∈ S ∧ (x, (1 : Fin 2)) ∉ S) ∨
              ((x, (1 : Fin 2)) ∈ S ∧ (x, (0 : Fin 2)) ∉ S) then (1 : ℂ) else 0) *
           (if ((y, (0 : Fin 2)) ∈ S ∧ (y, (1 : Fin 2)) ∉ S) ∨
              ((y, (1 : Fin 2)) ∈ S ∧ (y, (0 : Fin 2)) ∉ S) then (1 : ℂ) else 0)) * ψ S :=
      diag_apply_mul (hs_diag x) (hs_diag y)
    have h1_diag : ∀ (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)),
        ((d1 * c1) ψ) S = (if (x, (0 : Fin 2)) ∈ S then (1 : ℂ) else 0) * ψ S :=
      hn_diag (x, (0 : Fin 2))
    have h2_diag : ∀ (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)),
        ((d2 * c2) ψ) S = (if (y, (1 : Fin 2)) ∈ S then (1 : ℂ) else 0) * ψ S :=
      hn_diag (y, (1 : Fin 2))
    have h3_diag : ∀ (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)),
        ((d3 * c3) ψ) S = (if (x, (1 : Fin 2)) ∈ S then (1 : ℂ) else 0) * ψ S :=
      hn_diag (x, (1 : Fin 2))
    have h4_diag : ∀ (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)),
        ((d4 * c4) ψ) S = (if (y, (0 : Fin 2)) ∈ S then (1 : ℂ) else 0) * ψ S :=
      hn_diag (y, (0 : Fin 2))
    have hdx_diag : ∀ (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)),
        ((d1 * c1 - d3 * c3) ψ) S =
          ((if (x, (0 : Fin 2)) ∈ S then (1 : ℂ) else 0) -
           (if (x, (1 : Fin 2)) ∈ S then (1 : ℂ) else 0)) * ψ S := fun ψ S => by
      rw [LinearMap.sub_apply, WithLp.ofLp_sub, Pi.sub_apply, h1_diag, h3_diag, ← sub_mul]
    have hdy_diag : ∀ (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)),
        ((d4 * c4 - d2 * c2) ψ) S =
          ((if (y, (0 : Fin 2)) ∈ S then (1 : ℂ) else 0) -
           (if (y, (1 : Fin 2)) ∈ S then (1 : ℂ) else 0)) * ψ S := fun ψ S => by
      rw [LinearMap.sub_apply, WithLp.ofLp_sub, Pi.sub_apply, h4_diag, h2_diag, ← sub_mul]
    have hdxy_diag := diag_apply_mul hdx_diag hdy_diag
    have h12_diag := diag_apply_mul h1_diag h2_diag
    have h34_diag := diag_apply_mul h3_diag h4_diag
    have hsum_diag : ∀ (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)),
        (((d1 * c1) * (d2 * c2) + (d3 * c3) * (d4 * c4)) ψ) S =
          ((if (x, (0 : Fin 2)) ∈ S then (1 : ℂ) else 0) *
            (if (y, (1 : Fin 2)) ∈ S then (1 : ℂ) else 0) +
           (if (x, (1 : Fin 2)) ∈ S then (1 : ℂ) else 0) *
            (if (y, (0 : Fin 2)) ∈ S then (1 : ℂ) else 0)) * ψ S := fun ψ S => by
      rw [LinearMap.add_apply, WithLp.ofLp_add, Pi.add_apply, h12_diag, h34_diag, ← add_mul]
    have hQsumQ_diag := diag_apply_mul (diag_apply_mul hQ_diag hsum_diag) hQ_diag
    ext ψ S
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hQ_diag, hdxy_diag, hQsumQ_diag]
    by_cases hx0 : (x, (0 : Fin 2)) ∈ S <;> by_cases hx1 : (x, (1 : Fin 2)) ∈ S <;>
      by_cases hy0 : (y, (0 : Fin 2)) ∈ S <;> by_cases hy1 : (y, (1 : Fin 2)) ∈ S <;>
      simp only [hx0, hx1, hy0, hy1, true_and, false_and, not_true_eq_false, not_false_eq_true,
        and_true, and_false, or_self, or_true, or_false, ↓reduceIte] <;> ring
  have hspin_sum : ∑ a : Fin 3, spinOp a x * spinOp a y =
      (1 / 2 : ℂ) • ((d1 * c3) * (d2 * c4) + (d3 * c1) * (d4 * c2)) +
      (1 / 4 : ℂ) • ((d1 * c1 - d3 * c3) * (d4 * c4 - d2 * c2)) := by
    rw [Fin.sum_univ_three, spinOp_expand_0, spinOp_expand_0, spinOp_expand_1, spinOp_expand_1,
      spinOp_expand_2, spinOp_expand_2]
    change (1 / 2 : ℂ) • (d1 * c3 + d3 * c1) * ((1 / 2 : ℂ) • (d4 * c2 + d2 * c4)) +
        ((-Complex.I / 2) • (d1 * c3) + (Complex.I / 2) • (d3 * c1)) *
          ((-Complex.I / 2) • (d4 * c2) + (Complex.I / 2) • (d2 * c4)) +
        (1 / 2 : ℂ) • (d1 * c1 - d3 * c3) * ((1 / 2 : ℂ) • (d4 * c4 - d2 * c2)) = _
    rw [smul_mul_smul_comm, smul_mul_smul_comm]
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add]
    conv_lhs => simp only [smul_mul_smul_comm, smul_add]
    have h1 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
    have h2 : (-Complex.I / 2) * (-Complex.I / 2) = -1 / 4 := by
      linear_combination Complex.I_sq / 4
    have h3 : (-Complex.I / 2) * (Complex.I / 2) = 1 / 4 := by
      linear_combination -Complex.I_sq / 4
    have h4 : (Complex.I / 2) * (-Complex.I / 2) = 1 / 4 := by
      linear_combination -Complex.I_sq / 4
    have h5 : (Complex.I / 2) * (Complex.I / 2) = -1 / 4 := by
      linear_combination Complex.I_sq / 4
    rw [h1, h2, h3, h4, h5]
    have hcomb : ∀ (A B C D : Module.End ℂ (Fock (V × Fin 2))),
        ((1 / 4 : ℂ) • A + (1 / 4 : ℂ) • B + ((1 / 4 : ℂ) • C + (1 / 4 : ℂ) • D)) +
          ((-1 / 4 : ℂ) • A + (1 / 4 : ℂ) • B + ((1 / 4 : ℂ) • C + (-1 / 4 : ℂ) • D)) =
        (1 / 2 : ℂ) • (B + C) := by
      intro A B C D
      ext ψ S
      simp only [LinearMap.add_apply, LinearMap.smul_apply,
        WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hcomb]
  have hQ_off : Q * ((d1 * c3) * (d2 * c4) + (d3 * c1) * (d4 * c2)) * Q =
      (d1 * c3) * (d2 * c4) + (d3 * c1) * (d4 * c2) := by
    rw [mul_add, add_mul, hQ_off1, hQ_off2]
  have hRHS : (1 / 2 : ℂ) • (LinearMap.adjoint K * K) =
      (1 / 2 : ℂ) • (Q * ((d1 * c1) * (d2 * c2) + (d3 * c3) * (d4 * c4)) * Q) -
        (1 / 2 : ℂ) • ((d1 * c3) * (d2 * c4) + (d3 * c1) * (d4 * c2)) := by
    rw [hKK, hAA, mul_sub, sub_mul, hQ_off, smul_sub]
  rw [singletOp, hspin_sum, hRHS, ← hdiag]
  change (1 / 4 : ℂ) • Q - ((1 / 2 : ℂ) • ((d1 * c3) * (d2 * c4) + (d3 * c1) * (d4 * c2)) +
      (1 / 4 : ℂ) • ((d1 * c1 - d3 * c3) * (d4 * c4 - d2 * c2))) =
    (1 / 4 : ℂ) • Q - (1 / 4 : ℂ) • ((d1 * c1 - d3 * c3) * (d4 * c4 - d2 * c2)) -
      (1 / 2 : ℂ) • ((d1 * c3) * (d2 * c4) + (d3 * c1) * (d4 * c2))
  abel

private lemma trace_eq_sum_inner_onb {E ι' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι'] [DecidableEq ι']
    (b : OrthonormalBasis ι' ℂ E) (T : Module.End ℂ E) :
    LinearMap.trace ℂ E T = ∑ i, ⟪b i, T (b i)⟫_ℂ := by
  have hcoord : ∀ (v : E) (i : ι'), b.toBasis.repr v i = ⟪b i, v⟫_ℂ := by
    intro v i
    conv_rhs => rw [← b.toBasis.sum_repr v]
    rw [inner_sum, Finset.sum_eq_single i]
    · simp [inner_smul_right, OrthonormalBasis.coe_toBasis, orthonormal_iff_ite.mp b.orthonormal i i]
    · intro j _ hji
      simp [inner_smul_right, OrthonormalBasis.coe_toBasis, orthonormal_iff_ite.mp b.orthonormal i j,
        hji.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [LinearMap.trace_eq_matrix_trace (R := ℂ) (b := b.toBasis)]
  change ∑ i, (LinearMap.toMatrix b.toBasis b.toBasis T) i i = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.toMatrix_apply, hcoord, OrthonormalBasis.coe_toBasis]

private lemma stateExpect_eq_eigen_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Module.End ℂ (Fock ι)} (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1) :
    ∃ (n : ℕ) (b : OrthonormalBasis (Fin n) ℂ (Fock ι)) (ev : Fin n → ℝ),
      (∀ i, 0 ≤ ev i) ∧ (∑ i, ev i = 1) ∧
      ∀ A : Module.End ℂ (Fock ι),
        stateExpect A ρ = ∑ i, ev i * (⟪b i, A (b i)⟫_ℂ).re := by
  have hρ : ρ.IsSymmetric := hpos.1
  have hn : Module.finrank ℂ (Fock ι) = Fintype.card (Finset ι) := finrank_euclideanSpace
  let b := hρ.eigenvectorBasis hn
  let ev := hρ.eigenvalues hn
  have heig : ∀ i, ρ (b i) = (ev i : ℂ) • b i := fun i => by
    have h := hρ.apply_eigenvectorBasis hn i
    first
    | exact h
    | exact h.trans (algebraMap_smul ℂ (ev i) (b i)).symm
    | simpa [b, ev] using h
  have hbb : ∀ i, ⟪b i, b i⟫_ℂ = 1 := fun i => by
    simpa using orthonormal_iff_ite.mp b.orthonormal i i
  have hev_nonneg : ∀ i, 0 ≤ ev i := by
    intro i
    have h := hpos.2 (b i)
    simpa [heig i, inner_smul_left, inner_smul_right, hbb i] using h
  have hev_sum : ∑ i, ev i = 1 := by
    have h1 := congrArg Complex.re htr
    rw [trace_eq_sum_inner_onb b ρ, Complex.re_sum] at h1
    simpa [heig, inner_smul_right, hbb] using h1
  refine ⟨Fintype.card (Finset ι), b, ev, hev_nonneg, hev_sum, fun A => ?_⟩
  unfold stateExpect
  rw [trace_eq_sum_inner_onb b (A * ρ), Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (⟪b i, A (ρ (b i))⟫_ℂ).re = _
  rw [heig i, map_smul, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma stateExpect_nonneg_of_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Module.End ℂ (Fock ι)} (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    {A : Module.End ℂ (Fock ι)} (hA : ∀ ψ : Fock ι, 0 ≤ (⟪ψ, A ψ⟫_ℂ).re) :
    0 ≤ stateExpect A ρ := by
  obtain ⟨_, b, ev, hev, _, hform⟩ := stateExpect_eq_eigen_sum hpos htr
  rw [hform A]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hev i) (hA (b i))

private lemma stateExpect_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B ρ : Module.End ℂ (Fock ι)) :
    stateExpect (A + B) ρ = stateExpect A ρ + stateExpect B ρ := by
  simp [stateExpect, add_mul]

private lemma stateExpect_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B ρ : Module.End ℂ (Fock ι)) :
    stateExpect (A - B) ρ = stateExpect A ρ - stateExpect B ρ := by
  simp [stateExpect, sub_mul]

private lemma stateExpect_real_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (A ρ : Module.End ℂ (Fock ι)) :
    stateExpect ((c : ℂ) • A) ρ = c * stateExpect A ρ := by
  simp only [stateExpect, smul_mul_assoc, map_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma stateExpect_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (A : α → Module.End ℂ (Fock ι)) (ρ : Module.End ℂ (Fock ι)) :
    stateExpect (∑ x ∈ s, A x) ρ = ∑ x ∈ s, stateExpect (A x) ρ := by
  simp [stateExpect, Finset.sum_mul, Complex.re_sum]

private lemma inner_self_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Module.End ℂ (Fock ι)) (ψ : Fock ι) :
    0 ≤ (⟪ψ, (LinearMap.adjoint K * K) ψ⟫_ℂ).re := by
  change 0 ≤ (⟪ψ, LinearMap.adjoint K (K ψ)⟫_ℂ).re
  rw [LinearMap.adjoint_inner_right, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun S _ => ?_
  rw [RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (K ψ S).re, sq_nonneg (K ψ S).im]

private lemma diag_sub_inner_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finset ι → Prop) [DecidablePred P] (A : Module.End ℂ (Fock ι))
    (hA : ∀ ψ S, A ψ S = if P S then ψ S else 0) (ψ : Fock ι) :
    0 ≤ (⟪ψ, (1 - A) ψ⟫_ℂ).re := by
  rw [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun S _ => ?_
  have h1 : ((1 : Module.End ℂ (Fock ι)) ψ) = ψ := rfl
  simp only [LinearMap.sub_apply, h1, WithLp.ofLp_sub, Pi.sub_apply, hA]
  by_cases h : P S
  · simp [h]
  · simp only [h, ↓reduceIte, sub_zero, RCLike.inner_apply, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (ψ S).re, sq_nonneg (ψ S).im]

private lemma end_sum_apply {E α : Type*} [AddCommMonoid E] [Module ℂ E]
    (s : Finset α) (f : α → Module.End ℂ E) (ψ : E) :
    (∑ i ∈ s, f i) ψ = ∑ i ∈ s, f i ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma ofReal_mul_re (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma abs_re_le_norm_complex (z : ℂ) : |z.re| ≤ ‖z‖ := by
  have h1 : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [abs_le]
  constructor <;> nlinarith [norm_nonneg z, mul_self_nonneg z.im]

theorem boxSpinSq_le_upper {V : Type*} [Fintype V] [DecidableEq V] (W : Finset V)
    (ρ : Module.End ℂ (Fock (V × Fin 2))) (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1) :
    stateExpect (boxSpinSq W) ρ ≤ ((1 / 2 : ℝ) * (W.card : ℝ)) * ((1 / 2 : ℝ) * (W.card : ℝ) + 1) ∧
    stateExpect (hasHoleOp W * boxSpinSq W) ρ ≤
      stateExpect (hasHoleOp W) ρ * (((1 / 2 : ℝ) * (W.card : ℝ)) * ((1 / 2 : ℝ) * (W.card : ℝ) + 1)) := by
  let C : ℝ := ((1 / 2 : ℝ) * (W.card : ℝ)) * ((1 / 2 : ℝ) * (W.card : ℝ) + 1)
  let M : Module.End ℂ (Fock (V × Fin 2)) := (C : ℂ) • 1 - boxSpinSq W
  have hbox_expand : boxSpinSq W =
      ∑ x ∈ W, (3 / 4 : ℂ) • singleOp x +
      ∑ x ∈ W, ∑ y ∈ W.erase x, ((1 / 4 : ℂ) • (singleOp x * singleOp y) - singletOp x y) := by
    have h1 : boxSpinSq W = ∑ x ∈ W, ∑ y ∈ W, ∑ a : Fin 3, spinOp a x * spinOp a y := by
      unfold boxSpinSq boxSpinComp
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [h1]
    have h2 : ∀ x ∈ W,
        (∑ y ∈ W, ∑ a : Fin 3, spinOp a x * spinOp a y) =
          (3 / 4 : ℂ) • singleOp x +
          ∑ y ∈ W.erase x, ((1 / 4 : ℂ) • (singleOp x * singleOp y) - singletOp x y) := by
      intro x hx
      rw [← Finset.add_sum_erase W _ hx]
      congr 1
      · simp_rw [spinOp_sq, Fin.sum_univ_three, ← add_smul]
        congr 1
        norm_num
      · refine Finset.sum_congr rfl fun y _ => ?_
        unfold singletOp
        abel
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib]
  have hC_sum : (C : ℂ) • (1 : Module.End ℂ (Fock (V × Fin 2))) =
      ∑ x ∈ W, (3 / 4 : ℂ) • 1 + ∑ x ∈ W, ∑ y ∈ W.erase x, (1 / 4 : ℂ) • 1 := by
    have hcard_erase : ∀ x ∈ W, (W.erase x).card = W.card - 1 := fun x hx => Finset.card_erase_of_mem hx
    have hcard_cast : ∑ x ∈ W, ((W.erase x).card : ℂ) = (W.card : ℂ) * ((W.card : ℂ) - 1) := by
      by_cases hW : W.card = 0
      · have hWe : W = ∅ := Finset.card_eq_zero.mp hW
        simp [hWe]
      · have hposW : 1 ≤ W.card := Nat.one_le_iff_ne_zero.mpr hW
        have hsum : ∑ x ∈ W, ((W.erase x).card : ℂ) = ∑ _x ∈ W, ((W.card : ℂ) - 1) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [hcard_erase x hx, Nat.cast_sub hposW, Nat.cast_one]
        rw [hsum, Finset.sum_const, nsmul_eq_mul]
    have h1 : (∑ x ∈ W, (3 / 4 : ℂ) • (1 : Module.End ℂ (Fock (V × Fin 2)))) =
        ((W.card : ℂ) * (3 / 4 : ℂ)) • 1 := by
      rw [← Finset.sum_smul, Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ x ∈ W, ∑ y ∈ W.erase x, (1 / 4 : ℂ) • (1 : Module.End ℂ (Fock (V × Fin 2)))) =
        ((W.card : ℂ) * ((W.card : ℂ) - 1) * (1 / 4 : ℂ)) • 1 := by
      have hinner : ∀ x ∈ W,
          (∑ _y ∈ W.erase x, (1 / 4 : ℂ) • (1 : Module.End ℂ (Fock (V × Fin 2)))) =
            (((W.erase x).card : ℂ) * (1 / 4 : ℂ)) • 1 := fun x _ => by
        rw [← Finset.sum_smul, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_smul, ← Finset.sum_mul, hcard_cast]
    rw [h1, h2, ← add_smul]
    congr 1
    dsimp [C]
    push_cast
    ring
  have hM_eq : M =
      ∑ x ∈ W, (3 / 4 : ℂ) • (1 - singleOp x) +
      ∑ x ∈ W, ∑ y ∈ W.erase x, ((1 / 4 : ℂ) • (1 - singleOp x * singleOp y) + singletOp x y) := by
    dsimp only [M]
    rw [hC_sum, hbox_expand]
    simp_rw [smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  have hM_inner : ∀ ψ : Fock (V × Fin 2), 0 ≤ (⟪ψ, M ψ⟫_ℂ).re := by
    intro ψ
    rw [hM_eq]
    simp only [LinearMap.add_apply, end_sum_apply, LinearMap.smul_apply,
      inner_add_right, inner_sum, inner_smul_right, Complex.add_re, Complex.re_sum]
    refine add_nonneg (Finset.sum_nonneg fun x _ => ?_) (Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun y hy => ?_)
    · rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; rfl, ofReal_mul_re]
      exact mul_nonneg (by norm_num) (diag_sub_inner_nonneg _ (singleOp x) (singleOp_apply x) ψ)
    · have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
      refine add_nonneg ?_ ?_
      · rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, ofReal_mul_re]
        refine mul_nonneg (by norm_num)
          (diag_sub_inner_nonneg
            (fun S => (((x, (0 : Fin 2)) ∈ S ∧ (x, (1 : Fin 2)) ∉ S) ∨
                ((x, (1 : Fin 2)) ∈ S ∧ (x, (0 : Fin 2)) ∉ S)) ∧
              (((y, (0 : Fin 2)) ∈ S ∧ (y, (1 : Fin 2)) ∉ S) ∨
                ((y, (1 : Fin 2)) ∈ S ∧ (y, (0 : Fin 2)) ∉ S)))
            (singleOp x * singleOp y) (fun φ S => by
              change (singleOp x (singleOp y φ)) S = _
              rw [singleOp_apply, singleOp_apply]
              split_ifs <;> simp_all) ψ)
      · rw [singletOp_eq_half_adjoint_mul hxy]
        simp only [LinearMap.smul_apply, inner_smul_right]
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ofReal_mul_re]
        exact mul_nonneg (by norm_num) (inner_self_re_nonneg _ ψ)
  constructor
  · have hnn := stateExpect_nonneg_of_inner hpos htr hM_inner
    have hexp : stateExpect M ρ = C - stateExpect (boxSpinSq W) ρ := by
      dsimp only [M]
      rw [stateExpect_sub, stateExpect_real_smul]
      simp [stateExpect, htr]
    change stateExpect (boxSpinSq W) ρ ≤ C
    linarith
  · let P := hasHoleOp W
    have hP_sym : P.IsSymmetric := by
      intro u v
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun S _ => ?_
      change inner ℂ (if ∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then u S else 0) (v S) =
        inner ℂ (u S) (if ∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then v S else 0)
      split_ifs <;> simp
    have hP_sq : P * P = P := by
      ext ψ S
      change (if ∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then
          (if ∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then ψ S else 0) else 0) =
        if ∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then ψ S else 0
      split_ifs <;> rfl
    have hP_comm : P * boxSpinSq W = boxSpinSq W * P := hasHoleOp_comm_boxSpinSq W
    have hPM_eq : P * M * P = (C : ℂ) • P - P * boxSpinSq W := by
      calc P * ((C : ℂ) • 1 - boxSpinSq W) * P
          = (C : ℂ) • (P * P) - P * (boxSpinSq W * P) := by
            simp only [mul_sub, sub_mul, mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one]
        _ = (C : ℂ) • P - P * (P * boxSpinSq W) := by
            rw [hP_sq, ← hP_comm]
        _ = (C : ℂ) • P - (P * P) * boxSpinSq W := by simp only [mul_assoc]
        _ = (C : ℂ) • P - P * boxSpinSq W := by rw [hP_sq]
    have hPMP_inner : ∀ ψ : Fock (V × Fin 2), 0 ≤ (⟪ψ, (P * M * P) ψ⟫_ℂ).re := by
      intro ψ
      rw [end_mul_apply, end_mul_apply, ← hP_sym ψ (M (P ψ))]
      exact hM_inner (P ψ)
    have hnn := stateExpect_nonneg_of_inner hpos htr hPMP_inner
    rw [hPM_eq, stateExpect_sub, stateExpect_real_smul] at hnn
    change stateExpect (P * boxSpinSq W) ρ ≤ stateExpect P ρ * C
    linarith

private lemma spinOp_norm_le {V : Type*} [Fintype V] [DecidableEq V]
    (a : Fin 3) (x : V) (ψ : Fock (V × Fin 2)) :
    ‖spinOp a x ψ‖ ≤ (1 / 2 : ℝ) * ‖ψ‖ := by
  have h1 : ‖spinOp a x ψ‖ ^ 2 = (⟪spinOp a x ψ, spinOp a x ψ⟫_ℂ).re := by
    rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sq_norm, Complex.normSq_apply]
    ring
  have h2 : ⟪spinOp a x ψ, spinOp a x ψ⟫_ℂ = ⟪ψ, (spinOp a x * spinOp a x) ψ⟫_ℂ :=
    spinOp_isSymmetric a x ψ (spinOp a x ψ)
  have h3 : (⟪ψ, ((1 / 4 : ℂ) • singleOp x) ψ⟫_ℂ).re ≤ (1 / 4 : ℝ) * ‖ψ‖ ^ 2 := by
    rw [LinearMap.smul_apply, inner_smul_right]
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, ofReal_mul_re]
    rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Complex.re_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => ?_) (by norm_num)
    rw [singleOp_apply]
    split_ifs
    · rw [RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.sq_norm, Complex.normSq_apply]
      exact le_of_eq (by ring)
    · simp only [inner_zero_right, Complex.zero_re]
      exact sq_nonneg _
  rw [spinOp_sq] at h2
  rw [h2] at h1
  nlinarith [norm_nonneg (spinOp a x ψ), norm_nonneg ψ]

private lemma abs_stateExpect_spinDot_le {V : Type*} [Fintype V] [DecidableEq V]
    (x y : V) (ρ : Module.End ℂ (Fock (V × Fin 2)))
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1) :
    |stateExpect (∑ a : Fin 3, spinOp a x * spinOp a y) ρ| ≤ 3 / 4 := by
  obtain ⟨_, b, ev, hev, hev_sum, hform⟩ := stateExpect_eq_eigen_sum hpos htr
  rw [stateExpect_sum]
  calc |∑ a : Fin 3, stateExpect (spinOp a x * spinOp a y) ρ|
      ≤ ∑ a : Fin 3, |stateExpect (spinOp a x * spinOp a y) ρ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin 3, (1 / 4 : ℝ) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [hform]
        calc |∑ i, ev i * (⟪b i, (spinOp a x * spinOp a y) (b i)⟫_ℂ).re|
            ≤ ∑ i, |ev i * (⟪b i, (spinOp a x * spinOp a y) (b i)⟫_ℂ).re| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, ev i * (1 / 4 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul, abs_of_nonneg (hev i)]
              refine mul_le_mul_of_nonneg_left ?_ (hev i)
              have hsym : ⟪b i, (spinOp a x * spinOp a y) (b i)⟫_ℂ =
                  ⟪spinOp a x (b i), spinOp a y (b i)⟫_ℂ :=
                (spinOp_isSymmetric a x (b i) (spinOp a y (b i))).symm
              rw [hsym]
              have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
              calc |(⟪spinOp a x (b i), spinOp a y (b i)⟫_ℂ).re|
                  ≤ ‖⟪spinOp a x (b i), spinOp a y (b i)⟫_ℂ‖ := abs_re_le_norm_complex _
                _ ≤ ‖spinOp a x (b i)‖ * ‖spinOp a y (b i)‖ := norm_inner_le_norm _ _
                _ ≤ ((1 / 2 : ℝ) * ‖b i‖) * ((1 / 2 : ℝ) * ‖b i‖) :=
                    mul_le_mul (spinOp_norm_le a x (b i)) (spinOp_norm_le a y (b i))
                      (norm_nonneg _) (by positivity)
                _ = 1 / 4 := by rw [hbi]; norm_num
          _ = 1 / 4 := by rw [← Finset.sum_mul, hev_sum, one_mul]
    _ = 3 / 4 := by norm_num [Fin.sum_univ_three]

/-- **Comparing `S_W^2` and `S'_{W'}^2` for a sub-box `W' ⊆ W`:**
`|(⟨S_W^2⟩ - ⟨S_{W'}^2⟩)| ≤ 2 * |W| * |W \ W'|`. -/
theorem boxSpinSq_sub_subset_le {V : Type*} [Fintype V] [DecidableEq V] (W W' : Finset V)
    (hsub : W' ⊆ W) (ρ : Module.End ℂ (Fock (V × Fin 2)))
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1) :
    |stateExpect (boxSpinSq W) ρ - stateExpect (boxSpinSq W') ρ| ≤
      2 * (W.card : ℝ) * ((W \ W').card : ℝ) := by
  let D := W \ W'
  have hdisj : Disjoint W' D := Finset.disjoint_left.mpr fun x hx hD =>
    (Finset.mem_sdiff.mp hD).2 hx
  have hunion : W' ∪ D = W := Finset.union_sdiff_of_subset hsub
  have hcomp : ∀ a : Fin 3, boxSpinComp W a = boxSpinComp W' a + boxSpinComp D a := by
    intro a
    unfold boxSpinComp
    rw [← hunion, Finset.sum_union hdisj]
  have hdiff : boxSpinSq W - boxSpinSq W' =
      (∑ x ∈ W', ∑ y ∈ D, ∑ a : Fin 3, spinOp a x * spinOp a y) +
      (∑ x ∈ D, ∑ y ∈ W', ∑ a : Fin 3, spinOp a x * spinOp a y) +
      (∑ x ∈ D, ∑ y ∈ D, ∑ a : Fin 3, spinOp a x * spinOp a y) := by
    have h1 : boxSpinSq W - boxSpinSq W' =
        ∑ a : Fin 3, (boxSpinComp W' a * boxSpinComp D a +
          boxSpinComp D a * boxSpinComp W' a +
          boxSpinComp D a * boxSpinComp D a) := by
      unfold boxSpinSq
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hcomp a, add_mul, mul_add, mul_add]
      abel
    have hblock : ∀ (U₁ U₂ : Finset V),
        ∑ a : Fin 3, boxSpinComp U₁ a * boxSpinComp U₂ a =
          ∑ x ∈ U₁, ∑ y ∈ U₂, ∑ a : Fin 3, spinOp a x * spinOp a y := by
      intro U₁ U₂
      unfold boxSpinComp
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, hblock W' D, hblock D W', hblock D D]
  have hblock_le : ∀ (U₁ U₂ : Finset V),
      |stateExpect (∑ x ∈ U₁, ∑ y ∈ U₂, ∑ a : Fin 3, spinOp a x * spinOp a y) ρ| ≤
        (U₁.card : ℝ) * (U₂.card : ℝ) * (3 / 4 : ℝ) := by
    intro U₁ U₂
    rw [stateExpect_sum]
    rw [Finset.sum_congr rfl fun x _ =>
      stateExpect_sum U₂ (fun y => ∑ a : Fin 3, spinOp a x * spinOp a y) ρ]
    calc |∑ x ∈ U₁, ∑ y ∈ U₂, stateExpect (∑ a : Fin 3, spinOp a x * spinOp a y) ρ|
        ≤ ∑ x ∈ U₁, |∑ y ∈ U₂, stateExpect (∑ a : Fin 3, spinOp a x * spinOp a y) ρ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ U₁, ∑ y ∈ U₂, |stateExpect (∑ a : Fin 3, spinOp a x * spinOp a y) ρ| :=
          Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ U₁, ∑ _y ∈ U₂, (3 / 4 : ℝ) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            abs_stateExpect_spinDot_le x y ρ hpos htr
      _ = (U₁.card : ℝ) * (U₂.card : ℝ) * (3 / 4 : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
  rw [← stateExpect_sub, hdiff, stateExpect_add, stateExpect_add]
  have hcard : (W'.card : ℝ) + (D.card : ℝ) = (W.card : ℝ) := by
    have hnat : W'.card + D.card = W.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact_mod_cast hnat
  have hb1 := hblock_le W' D
  have hb2 := hblock_le D W'
  have hb3 := hblock_le D D
  have htri : |stateExpect (∑ x ∈ W', ∑ y ∈ D, ∑ a : Fin 3, spinOp a x * spinOp a y) ρ +
      stateExpect (∑ x ∈ D, ∑ y ∈ W', ∑ a : Fin 3, spinOp a x * spinOp a y) ρ +
      stateExpect (∑ x ∈ D, ∑ y ∈ D, ∑ a : Fin 3, spinOp a x * spinOp a y) ρ| ≤
      |stateExpect (∑ x ∈ W', ∑ y ∈ D, ∑ a : Fin 3, spinOp a x * spinOp a y) ρ| +
      |stateExpect (∑ x ∈ D, ∑ y ∈ W', ∑ a : Fin 3, spinOp a x * spinOp a y) ρ| +
      |stateExpect (∑ x ∈ D, ∑ y ∈ D, ∑ a : Fin 3, spinOp a x * spinOp a y) ρ| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hW'0 : (0 : ℝ) ≤ (W'.card : ℝ) := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg _
  change _ ≤ 2 * (W.card : ℝ) * (D.card : ℝ)
  nlinarith

end HubbardFerro.Spins
