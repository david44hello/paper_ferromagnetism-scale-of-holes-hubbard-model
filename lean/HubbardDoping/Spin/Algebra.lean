-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Spin.Defs

/-! # Commutators and singlet projections -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Spin

open scoped BigOperators ComplexConjugate Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

open Finset (sum_congr sum_comm mem_univ mem_range sum_eq_single sum_const sum_sub_distrib sum_add_distrib)
open Function (update update_self update_of_ne update_eq_self update_idem update_comm update_injective)
open Matrix (star_apply mul_apply one_apply_eq one_apply_ne mulVec_mulVec smul_mulVec one_mulVec add_mulVec sub_mulVec mulVec_smul)

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "𝓗" => Cfg V → ℂ
local notation "𝟏" => (1 : Op V)
local notation "¼" => (1 / 4 : ℂ)
local notation "½" => (1 / 2 : ℂ)
local notation "𝓡" A:max => Finset.range (Finset.card A / 2 + 1)
local notation "ι" => Complex.I
local notation "ς" a:max => (1 / 2 : ℂ) • sigma a
local notation "ϖ" x:max a:max => siteOp x ((1 / 2 : ℂ) • sigma a)
private lemma op_ext {M N : Op V} (h : ∀ (Ψ : 𝓗) (σ : Cfg V), (M *ᵥ Ψ) σ = (N *ᵥ Ψ) σ) : M = N :=
  Matrix.ext_iff_mulVec.mpr fun Ψ => funext (h Ψ)
private lemma sOa (x : V) (m : M₂) (σ τ : Cfg V) :
    siteOp x m σ τ = if ∀ y, y ≠ x → σ y = τ y then m (σ x) (τ x) else 0 := rfl
private lemma sOv (x : V) (m : M₂) (Ψ : 𝓗) (σ : Cfg V) :
    (siteOp x m *ᵥ Ψ) σ = ∑ i : Fin 2, m (σ x) i * Ψ (update σ x i) := by
  change ∑ τ, siteOp x m σ τ * Ψ τ = _
  symm
  refine Fintype.sum_of_injective (fun i : Fin 2 => update σ x i)
    (update_injective σ x) _ _ ?_ ?_
  · intro τ hτ
    have hn : ¬ ∀ y, y ≠ x → σ y = τ y := by
      intro h
      apply hτ
      refine ⟨τ x, ?_⟩
      funext y
      change update σ x (τ x) y = τ y
      by_cases hy : y = x
      · rw [hy, update_self]
      · rw [update_of_ne hy, h y hy]
    change siteOp x m σ τ * Ψ τ = 0
    rw [sOa, ite_eq_right hn, zero_mul]
  · intro i
    have hp : ∀ y, y ≠ x → σ y = update σ x i y := fun y hy => (update_of_ne hy i σ).symm
    change m (σ x) i * Ψ (update σ x i)
      = siteOp x m σ (update σ x i) * Ψ (update σ x i)
    rw [sOa, ite_eq_left hp, update_self]

theorem siteOp_mul (x : V) (m m' : Matrix (Fin 2) (Fin 2) ℂ) : siteOp x m * siteOp x m' = siteOp x (m * m') := by
  refine op_ext fun Ψ σ => ?_
  rw [← mulVec_mulVec]
  simp only [sOv, update_self, update_idem, mul_apply, Fin.sum_univ_two]
  ring

theorem siteOp_commute {x y : V} (h : x ≠ y) (m m' : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (siteOp x m) (siteOp y m') := by
  rw [commute_iff_eq]
  refine op_ext fun Ψ σ => ?_
  have h1 : ∀ i : Fin 2, update σ x i y = σ y := fun i => update_of_ne h.symm i σ
  have h2 : ∀ i : Fin 2, update σ y i x = σ x := fun i => update_of_ne h i σ
  have h3 : ∀ i j : Fin 2, update (update σ y j) x i
      = update (update σ x i) y j := fun i j => update_comm h.symm j i σ
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  simp only [sOv, h1, h2, h3, Fin.sum_univ_two]
  ring

theorem siteOp_star (x : V) (m : Matrix (Fin 2) (Fin 2) ℂ) : star (siteOp x m) = siteOp x (star m) := by
  refine Matrix.ext fun σ τ => ?_
  rw [star_apply, sOa, sOa]
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · have h' : ∀ y, y ≠ x → τ y = σ y := fun y hy => (h y hy).symm
    rw [ite_eq_left h, ite_eq_left h', star_apply]
  · have h' : ¬ ∀ y, y ≠ x → τ y = σ y := fun k => h fun y hy => (k y hy).symm
    rw [ite_eq_right h, ite_eq_right h', star_zero]
private lemma sOs (x : V) (c : ℂ) (m : M₂) : siteOp x (c • m) = c • siteOp x m := by
  refine Matrix.ext fun σ τ => ?_
  rw [Matrix.smul_apply, sOa, sOa]
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · rw [ite_eq_left h, ite_eq_left h, Matrix.smul_apply]
  · rw [ite_eq_right h, ite_eq_right h, smul_zero]
private lemma sO1 (x : V) : siteOp x (1 : M₂) = 𝟏 := by
  refine op_ext fun Ψ σ => ?_
  rw [sOv, one_mulVec, sum_eq_single (σ x)]
  · rw [one_apply_eq, one_mul, update_eq_self]
  · intro i _ hi
    rw [one_apply_ne hi.symm, zero_mul]
  · exact fun hn => absurd (mem_univ _) hn
private lemma fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ a, P a
  | 0 => h0
  | 1 => h1
  | 2 => h2
private lemma fin2 {P : Fin 2 → Prop} (h : P 0 ∧ P 1) : ∀ i, P i := Fin.forall_fin_two.mpr h
private lemma ext2 {A B : M₂} (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B :=
  Matrix.ext (fin2 ⟨fin2 ⟨h00, h01⟩, fin2 ⟨h10, h11⟩⟩)
private lemma sv : (sigma 0 0 0 = 0 ∧ sigma 0 0 1 = 1 ∧ sigma 0 1 0 = 1 ∧ sigma 0 1 1 = 0) ∧
    (sigma 1 0 0 = 0 ∧ sigma 1 0 1 = -ι ∧ sigma 1 1 0 = ι ∧ sigma 1 1 1 = 0) ∧
    (sigma 2 0 0 = 1 ∧ sigma 2 0 1 = 0 ∧ sigma 2 1 0 = 0 ∧ sigma 2 1 1 = -1) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
private lemma ov : (1 : M₂) 0 0 = 1 ∧ (1 : M₂) 0 1 = 0 ∧ (1 : M₂) 1 0 = 0 ∧ (1 : M₂) 1 1 = 1 :=
  ⟨one_apply_eq 0, one_apply_ne (by decide), one_apply_ne (by decide), one_apply_eq 1⟩
private lemma half_sq (a : Fin 3) : ς a * ς a = ¼ • (1 : M₂) := by
  have hI := Complex.I_mul_I
  revert a
  refine fin3 ?_ ?_ ?_ <;> refine ext2 ?_ ?_ ?_ ?_ <;>
    simp only [mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, sv, ov] <;>
    first | ring1 | linear_combination ¼ * hI | linear_combination (-1 / 4 : ℂ) * hI
private lemma h_pr : ς 0 * ς 1 = (ι / 2) • ς 2 ∧ ς 1 * ς 0 = (-(ι / 2)) • ς 2 ∧ ς 1 * ς 2 = (ι / 2) • ς 0 ∧
    ς 2 * ς 1 = (-(ι / 2)) • ς 0 ∧
    ς 2 * ς 0 = (ι / 2) • ς 1 ∧
    ς 0 * ς 2 = (-(ι / 2)) • ς 1 := by
  have hI := Complex.I_mul_I
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine ext2 ?_ ?_ ?_ ?_ <;>
    simp only [mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, sv] <;>
    first | ring1 | linear_combination ¼ * hI | linear_combination (-1 / 4 : ℂ) * hI
private lemma shm (z : ℂ) : star (½ * z) = ½ * star z := by
  have h : star ½ = 1 / 2 := by simp
  rw [star_mul, h, mul_comm]
private lemma star_I' : star ι = -ι := Complex.conj_I
private lemma half_star (a : Fin 3) : star (ς a) = ς a := by
  revert a
  refine fin3 ?_ ?_ ?_ <;> refine ext2 ?_ ?_ ?_ ?_ <;>
    simp only [star_apply, Matrix.smul_apply, smul_eq_mul, shm, sv, star_zero, star_one, star_neg, star_I', neg_neg]
private lemma exchange (F : Fin 2 → Fin 2 → ℂ) (k l : Fin 2) : (∑ i, (ς 0) k i * ∑ j, (ς 0) l j * F i j) +
      (∑ i, (ς 1) k i * ∑ j, (ς 1) l j * F i j) +
      (∑ i, (ς 2) k i * ∑ j, (ς 2) l j * F i j) =
    F l k / 2 - F k l / 4 := by
  have hI := Complex.I_mul_I
  revert k l
  refine fin2 ⟨fin2 ⟨?_, ?_⟩, fin2 ⟨?_, ?_⟩⟩ <;>
    simp only [Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, sv]
  · linear_combination (F 1 1 / 4) * hI
  · linear_combination (-(F 1 0) / 4) * hI
  · linear_combination (-(F 0 1) / 4) * hI
  · linear_combination (F 0 0 / 4) * hI
private lemma site_sq (x : V) (a : Fin 3) : ϖ x a * ϖ x a = ¼ • 𝟏 := by
  rw [siteOp_mul, half_sq, sOs, sO1]
private lemma s_pr (x : V) : ϖ x 0 * ϖ x 1 = (ι / 2) • ϖ x 2 ∧ ϖ x 1 * ϖ x 0 = (-(ι / 2)) • ϖ x 2 ∧
    ϖ x 1 * ϖ x 2 = (ι / 2) • ϖ x 0 ∧ ϖ x 2 * ϖ x 1 = (-(ι / 2)) • ϖ x 0 ∧
    ϖ x 2 * ϖ x 0 = (ι / 2) • ϖ x 1 ∧ ϖ x 0 * ϖ x 2 = (-(ι / 2)) • ϖ x 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h_pr
  have g : ∀ (m m' n : M₂) (c : ℂ), m * m' = c • n → siteOp x m * siteOp x m' = c • siteOp x n := by
    intro m m' n c h
    rw [siteOp_mul, h, sOs]
  exact ⟨g _ _ _ _ h1, g _ _ _ _ h2, g _ _ _ _ h3, g _ _ _ _ h4, g _ _ _ _ h5, g _ _ _ _ h6⟩
private lemma site_comm (x : V) (a : Fin 3) : ϖ x a * ϖ x (a + 1) - ϖ x (a + 1) * ϖ x a = ι • ϖ x (a + 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := s_pr x
  have g : ∀ u v w : Op V, u = (ι / 2) • w → v = (-(ι / 2)) • w → u - v = ι • w := by
    intro u v w hu hv
    rw [hu, hv]
    module
  revert a
  exact fin3 (g _ _ _ h1 h2) (g _ _ _ h3 h4) (g _ _ _ h5 h6)
private lemma sA_ins {s : V} {A : Finset V} (hs : s ∉ A) (a : Fin 3) :
    spinA (insert s A) a = ϖ s a + spinA A a := by
  unfold spinA
  exact Finset.sum_insert hs
private lemma scs {s : V} {A : Finset V} (hs : s ∉ A) (m : M₂) (a : Fin 3) :
    Commute (siteOp s m) (spinA A a) := by
  unfold spinA
  refine Commute.sum_right _ _ _ fun y hy => siteOp_commute ?_ _ _
  rintro rfl
  exact hs hy

theorem spinA_isSelfAdjoint (A : Finset V) (a : Fin 3) : IsSelfAdjoint (spinA A a) := by
  rw [isSelfAdjoint_iff]
  unfold spinA
  rw [star_sum]
  exact sum_congr rfl fun x _ => by rw [siteOp_star, half_star]

/-- `[S_a, S_{a+1}] = i S_{a+2}`, indices modulo 3. -/
theorem spinA_comm (A : Finset V) (a : Fin 3) :
    spinA A a * spinA A (a + 1) - spinA A (a + 1) * spinA A a = Complex.I • spinA A (a + 2) := by
  induction A using Finset.induction_on with
  | empty => simp [spinA]
  | insert s A hs ih =>
    have h1 := (scs hs (ς a) (a + 1)).eq
    have h2 := (scs hs (ς (a + 1)) a).eq
    rw [sA_ins hs a, sA_ins hs (a + 1), sA_ins hs (a + 2), smul_add, ← site_comm s a, ← ih]
    simp only [add_mul, mul_add, h1, h2]
    abel

theorem spinA_commute_of_disjoint {A A' : Finset V} (h : Disjoint A A') (a b : Fin 3) :
    Commute (spinA A a) (spinA A' b) := by
  unfold spinA
  refine Commute.sum_left _ _ _ fun x hx => Commute.sum_right _ _ _ fun y hy => siteOp_commute ?_ _ _
  rintro rfl
  exact Finset.disjoint_left.mp h hx hy

theorem totSq_isSelfAdjoint (A : Finset V) : IsSelfAdjoint (totSq A) := by
  rw [isSelfAdjoint_iff]
  unfold totSq
  rw [star_sum]
  exact sum_congr rfl fun a _ => by rw [star_mul, (spinA_isSelfAdjoint A a).star_eq]
private lemma totSq_eq (A : Finset V) :
    totSq A = spinA A 0 * spinA A 0 + spinA A 1 * spinA A 1 + spinA A 2 * spinA A 2 := by
  unfold totSq
  rw [Fin.sum_univ_three]

variable {R : Type*} [Ring R] [Algebra ℂ R]
private lemma cas (x y z : R) (c : ℂ)
    (h1 : x * y - y * x = c • z) (h3 : z * x - x * z = c • y) : Commute (x * x + y * y + z * z) x := by
  rw [commute_iff_eq, ← sub_eq_zero]
  have e : (x * x + y * y + z * z) * x - x * (x * x + y * y + z * z)
      = (z * (z * x - x * z) + (z * x - x * z) * z) - (y * (x * y - y * x) + (x * y - y * x) * y) := by
    noncomm_ring
  rw [e, h1, h3, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
  abel

theorem totSq_commute (A : Finset V) (a : Fin 3) : Commute (totSq A) (spinA A a) := by
  rw [totSq_eq]
  revert a
  refine fin3 ?_ ?_ ?_
  · exact cas _ _ _ _ (spinA_comm A 0) (spinA_comm A 2)
  · rw [add_assoc, add_comm]
    exact cas _ _ _ _ (spinA_comm A 1) (spinA_comm A 0)
  · rw [add_comm, ← add_assoc]
    exact cas _ _ _ _ (spinA_comm A 2) (spinA_comm A 1)

/-- For `A ⊆ C` the squares of the total spins commute, and `S_A²` commutes with every component of `S_C`. -/
theorem totSq_commute_of_subset {A C : Finset V} (h : A ⊆ C) (a : Fin 3) : Commute (totSq A) (spinA C a) := by
  have e : spinA C a = spinA (C \ A) a + spinA A a := by
    unfold spinA
    exact (Finset.sum_sdiff h).symm
  have hc : ∀ b, Commute (spinA A b) (spinA (C \ A) a) :=
    fun b => spinA_commute_of_disjoint Finset.disjoint_sdiff b a
  rw [e]
  refine Commute.add_right ?_ (totSq_commute A a)
  unfold totSq
  exact Commute.sum_left _ _ _ fun b _ => (hc b).mul_left (hc b)
omit [Fintype V] in
private lemma sw2 (p q : V) (σ : Cfg V) : swapCfg p q (swapCfg p q σ) = σ := by
  funext y
  change σ (Equiv.swap p q (Equiv.swap p q y)) = σ y
  rw [Equiv.swap_apply_self]
omit [Fintype V] in
private lemma sw_iff (p q : V) (σ τ : Cfg V) : σ = swapCfg p q τ ↔ swapCfg p q σ = τ := by
  exact ⟨fun h => by rw [h, sw2], fun h => by rw [← h, sw2]⟩
omit [Fintype V] in
private lemma sw_up (p q : V) (σ : Cfg V) :
    swapCfg p q σ = update (update σ p (σ q)) q (σ p) := by
  funext y
  change σ (Equiv.swap p q y) = _
  by_cases hq : y = q
  · rw [hq, Equiv.swap_apply_right, update_self]
  · rw [update_of_ne hq]
    by_cases hp : y = p
    · rw [hp, Equiv.swap_apply_left, update_self]
    · rw [update_of_ne hp, Equiv.swap_apply_of_ne_of_ne hp hq]
private lemma pOa (p q : V) (σ τ : Cfg V) :
    pairOp p q σ τ = ((if σ = τ then 1 else 0) - (if σ = swapCfg p q τ then 1 else 0)) / 2 := rfl
private lemma pOv (p q : V) (Ψ : 𝓗) (σ : Cfg V) :
    (pairOp p q *ᵥ Ψ) σ = (Ψ σ - Ψ (swapCfg p q σ)) / 2 := by
  have h1 : ∀ θ : Cfg V, ∑ τ, (if θ = τ then (1 : ℂ) else 0) * Ψ τ = Ψ θ := fun θ => by simp
  have h2 : ∀ τ : Cfg V, pairOp p q σ τ * Ψ τ = ½ *
      ((if σ = τ then (1 : ℂ) else 0) * Ψ τ - (if swapCfg p q σ = τ then (1 : ℂ) else 0) * Ψ τ) := by
    intro τ
    have h3 : (if σ = swapCfg p q τ then (1 : ℂ) else 0) = if swapCfg p q σ = τ then (1 : ℂ) else 0 := by
      by_cases h : swapCfg p q σ = τ
      · rw [ite_eq_left h, ite_eq_left ((sw_iff p q σ τ).mpr h)]
      · rw [ite_eq_right h, ite_eq_right (fun k => h ((sw_iff p q σ τ).mp k))]
    rw [pOa, h3]
    ring
  change ∑ τ, pairOp p q σ τ * Ψ τ = _
  rw [sum_congr rfl fun τ _ => h2 τ, ← Finset.mul_sum, sum_sub_distrib, h1, h1]
  ring

theorem pairOp_eq {p q : V} (h : p ≠ q) :
    pairOp p q = (1 / 4 : ℂ) • (1 : Op V) -
      ∑ a, siteOp p ((1 / 2 : ℂ) • sigma a) * siteOp q ((1 / 2 : ℂ) • sigma a) := by
  refine op_ext fun Ψ σ => ?_
  have key : ∀ a : Fin 3, ((ϖ p a * ϖ q a) *ᵥ Ψ) σ =
      ∑ i, (ς a) (σ p) i * ∑ j, (ς a) (σ q) j * Ψ (update (update σ p i) q j) := by
    intro a
    rw [← mulVec_mulVec, sOv]
    refine sum_congr rfl fun i _ => ?_
    rw [sOv, update_of_ne h.symm]
  have hx := exchange (fun i j => Ψ (update (update σ p i) q j)) (σ p) (σ q)
  have e2 : update (update σ p (σ p)) q (σ q) = σ := by
    rw [update_eq_self, update_eq_self]
  beta_reduce at hx
  rw [e2, ← sw_up p q, ← key 0, ← key 1, ← key 2] at hx
  rw [pOv, sub_mulVec, Pi.sub_apply, smul_mulVec, one_mulVec, Pi.smul_apply,
    smul_eq_mul, Fin.sum_univ_three, add_mulVec, add_mulVec, Pi.add_apply, Pi.add_apply]
  linear_combination hx
private lemma pair_term (a b : ℂ) :
    ‖a - b‖ ^ 2 / 4 = ((star a * ((a - b) / 2)).re + (star b * ((b - a) / 2)).re) / 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.sub_re, Complex.sub_im]
  ring

/-- The singlet projection is a Hermitian projection, and `pairE` is its expectation. -/
theorem pairOp_proj {p q : V} (h : p ≠ q) : IsSelfAdjoint (pairOp p q) ∧ pairOp p q * pairOp p q = pairOp p q ∧
    ∀ Ψ : Cfg V → ℂ, quad (pairOp p q) Ψ = pairE p q Ψ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pairOp_eq h, isSelfAdjoint_iff, star_sub, star_smul, star_one, star_sum]
    have h4 : star ¼ = 1 / 4 := by simp
    rw [h4]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [star_mul, siteOp_star, siteOp_star, half_star]
    exact (siteOp_commute h.symm _ _).eq
  · refine op_ext fun Ψ σ => ?_
    rw [← mulVec_mulVec]
    simp only [pOv, sw2]
    ring
  · intro Ψ
    obtain ⟨g, hg⟩ : ∃ g : Cfg V → ℝ, ∀ τ, g τ = (star (Ψ τ) * ((Ψ τ - Ψ (swapCfg p q τ)) / 2)).re :=
      ⟨_, fun _ => rfl⟩
    have hinv : Function.Involutive (swapCfg p q) := sw2 p q
    have hb : ∑ τ, g (swapCfg p q τ) = ∑ τ, g τ := hinv.bijective.sum_comp g
    have h1 : quad (pairOp p q) Ψ = ∑ τ, g τ := by
      unfold quad
      change (∑ τ, star (Ψ τ) * (pairOp p q *ᵥ Ψ) τ).re = _
      rw [Complex.re_sum]
      refine sum_congr rfl fun τ _ => ?_
      rw [pOv, hg]
    have h2 : pairE p q Ψ = ∑ τ, (g τ + g (swapCfg p q τ)) / 2 := by
      unfold pairE
      refine sum_congr rfl fun τ _ => ?_
      rw [hg τ, hg (swapCfg p q τ), sw2]
      exact pair_term _ _
    rw [h1, h2, ← Finset.sum_div, sum_add_distrib, hb]
    ring
private def dotS (p q : V) : Op V := ∑ a, ϖ p a * ϖ q a
private lemma pOd {p q : V} (h : p ≠ q) : pairOp p q = ¼ • 𝟏 - dotS p q := pairOp_eq h
private lemma dotS_self (p : V) : dotS p p = (3 / 4 : ℂ) • 𝟏 := by
  unfold dotS
  rw [Fin.sum_univ_three, site_sq, site_sq, site_sq]
  module
private lemma totSq_dotS (A : Finset V) : totSq A = ∑ p ∈ A, ∑ q ∈ A, dotS p q := by
  simp only [totSq, spinA, dotS, Finset.sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_comm
omit [DecidableEq V] in
private lemma sum_qu (A : Finset V) (f : V → Op V) :
    ∑ q ∈ A, (¼ • 𝟏 - f q) = ((A.card : ℂ) / 4) • 𝟏 - ∑ q ∈ A, f q := by
  have e : (A.card : ℂ) * (1 / 4) = (A.card : ℂ) / 4 := by ring
  rw [sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, e]

/-- The Casimir identity: the sum of `P_{pq}` over the ordered pairs of different sites of `A`. -/
theorem sum_pairOp (A : Finset V) :
    ∑ p ∈ A, ∑ q ∈ A.erase p, pairOp p q =
      (((A.card : ℂ) * (A.card - 1)) / 4 + 3 * A.card / 4) • (1 : Op V) - totSq A := by
  have hp : ∀ p ∈ A, ∑ q ∈ A.erase p, pairOp p q =
      ((A.card : ℂ) / 4 + 1 / 2) • 𝟏 - ∑ q ∈ A, dotS p q := by
    intro p hp
    have e1 : ∑ q ∈ A.erase p, pairOp p q = ∑ q ∈ A.erase p, (¼ • 𝟏 - dotS p q) :=
      sum_congr rfl fun q hq => pOd (Finset.ne_of_mem_erase hq).symm
    have e2 := Finset.add_sum_erase A (fun q => ¼ • 𝟏 - dotS p q) hp
    beta_reduce at e2
    rw [sum_qu A (dotS p), dotS_self] at e2
    rw [e1, eq_sub_of_add_eq' e2]
    module
  have e : (A.card : ℂ) * ((A.card : ℂ) / 4 + 1 / 2) = ((A.card : ℂ) * (A.card - 1)) / 4 + 3 * A.card / 4 := by
    ring
  rw [sum_congr rfl hp, sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, e,
    totSq_dotS]

/-- A spin `s` outside of `A`: the sum of `P_{sp}` over `p ∈ A`. -/
theorem sum_pairOp_site (A : Finset V) (s : V) (hs : s ∉ A) :
    ∑ p ∈ A, pairOp s p = ((A.card : ℂ) / 4) • (1 : Op V) - ∑ a, spinA {s} a * spinA A a := by
  have e1 : ∑ p ∈ A, pairOp s p = ∑ p ∈ A, (¼ • 𝟏 - dotS s p) := by
    refine sum_congr rfl fun p hp => pOd ?_
    rintro rfl
    exact hs hp
  have e2 : ∑ a, spinA {s} a * spinA A a = ∑ p ∈ A, dotS s p := by
    simp only [spinA, dotS, Finset.sum_singleton, Finset.mul_sum]
    exact sum_comm
  rw [e1, sum_qu A (dotS s), e2]

variable {N : Type*} [Fintype N] [DecidableEq N]
private lemma cts (M : Matrix N N ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ M) :=
  (Matrix.finite_real_spectrum (A := M)).continuousOn f
private lemma sP_sq (M : Matrix N N ℂ) (l : ℝ) : specProj M l * specProj M l = specProj M l := by
  unfold specProj
  rw [← cfc_mul _ _ M (cts M _) (cts M _)]
  refine cfc_congr fun t _ => ?_
  by_cases h : t = l <;> simp [h]
private lemma sP_ne (M : Matrix N N ℂ) {l l' : ℝ} (hl : l ≠ l') : specProj M l * specProj M l' = 0 := by
  unfold specProj
  rw [← cfc_mul _ _ M (cts M _) (cts M _)]
  refine (cfc_congr (g := fun _ : ℝ => (0 : ℝ)) fun t _ => ?_).trans (cfc_const_zero ℝ M)
  by_cases h : t = l
  · have h' : ¬ l = l' := hl
    simp [h, h']
  · simp [h]
private lemma sP_zero (M : Matrix N N ℂ) {l : ℝ}
    (hl : l ∉ spectrum ℝ M) : specProj M l = 0 := by
  unfold specProj
  refine (cfc_congr (g := fun _ : ℝ => (0 : ℝ)) fun t ht => ?_).trans (cfc_const_zero ℝ M)
  exact ite_eq_right fun e : t = l => hl (e ▸ ht)
omit [Fintype N] [DecidableEq N] in
private lemma rsm (r : ℝ) (M : Matrix N N ℂ) : r • M = (r : ℂ) • M := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
private lemma mul_sP (M : Matrix N N ℂ) (l : ℝ)
    (hM : IsSelfAdjoint M) : M * specProj M l = (l : ℂ) • specProj M l := by
  have h1 : cfc (fun x : ℝ => x) M = M := cfc_id' ℝ M hM
  have h2 := cfc_mul (fun x : ℝ => x) (fun t : ℝ => if t = l then (1 : ℝ) else 0) M (cts M _) (cts M _)
  have h3 := cfc_const_mul l (fun t : ℝ => if t = l then (1 : ℝ) else 0) M (cts M _)
  have h4 : cfc (fun t : ℝ => t * (if t = l then (1 : ℝ) else 0)) M
      = cfc (fun t : ℝ => l * (if t = l then (1 : ℝ) else 0)) M := by
    refine cfc_congr fun t _ => ?_
    by_cases h : t = l <;> simp [h]
  rw [h1] at h2
  unfold specProj
  rw [← rsm]
  exact h2.symm.trans (h4.trans h3)
private def lam (k : ℕ) : ℝ := (k : ℝ) / 2 * ((k : ℝ) / 2 + 1)
private lemma lam_inj {k k' : ℕ} (h : lam k = lam k') : k = k' := by
  unfold lam at h
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h0' : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
  have h1 : ((k : ℝ) - k') * ((k : ℝ) + k' + 2) = 0 := by linear_combination 4 * h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact_mod_cast sub_eq_zero.mp h2
  · exfalso
    linarith
private lemma sPe (A : Finset V) (k : ℕ) : spinProj A k = specProj (totSq A) (lam k) := rfl
private def Good (A : Finset V) : Prop :=
  ∀ t ∈ spectrum ℝ (totSq A), ∃ k : ℕ, k ≤ A.card ∧ (A.card - k) % 2 = 0 ∧ t = lam k
private lemma sum_sP (A : Finset V) (h : Good A) :
    ∑ ν ∈ 𝓡 A, spinProj A (A.card - 2 * ν) = 1 := by
  have h1 : cfc (∑ ν ∈ 𝓡 A,
      fun t : ℝ => if t = lam (A.card - 2 * ν) then (1 : ℝ) else 0) (totSq A) =
      ∑ ν ∈ 𝓡 A, spinProj A (A.card - 2 * ν) :=
    cfc_sum (fun (ν : ℕ) (t : ℝ) => if t = lam (A.card - 2 * ν) then (1 : ℝ) else 0) (totSq A) _
      (fun _ _ => cts _ _)
  rw [← h1]
  refine (cfc_congr (g := fun _ : ℝ => (1 : ℝ)) ?_).trans
    (cfc_const_one ℝ (totSq A) (totSq_isSelfAdjoint A))
  intro t ht
  obtain ⟨k, hk1, hk2, hk3⟩ := h t ht
  rw [Finset.sum_apply, sum_eq_single ((A.card - k) / 2)]
  · refine ite_eq_left ?_
    have e : A.card - 2 * ((A.card - k) / 2) = k := by omega
    rw [e]
    exact hk3
  · intro ν hν hne
    refine ite_eq_right ?_
    intro e
    have e1 := lam_inj (hk3.symm.trans e)
    have e2 := mem_range.mp hν
    omega
  · intro hn
    refine absurd (mem_range.mpr ?_) hn
    omega
private lemma eigvec (N : Op V) (t : ℝ) (ht : t ∈ spectrum ℝ N) :
    ∃ v : 𝓗, v ≠ 0 ∧ N *ᵥ v = (t : ℂ) • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at ht
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ht
  refine ⟨v, hv, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, rsm, sub_mulVec, smul_mulVec, one_mulVec] at h
  exact (sub_eq_zero.mp h).symm
private lemma sds (u : 𝓗) : star u ⬝ᵥ u = ((sqn u : ℝ) : ℂ) := by
  unfold sqn
  rw [Complex.ofReal_sum]
  change ∑ τ, star (u τ) * u τ = _
  refine sum_congr rfl fun τ _ => ?_
  rw [Complex.ofReal_pow]
  exact Complex.conj_mul' (u τ)
private lemma sqn_nonneg (u : 𝓗) : 0 ≤ sqn u := Finset.sum_nonneg fun τ _ => sq_nonneg ‖u τ‖
private lemma sqn_pos {u : 𝓗} (hu : u ≠ 0) : 0 < sqn u := by
  obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hu
  refine Finset.sum_pos' (fun τ _ => sq_nonneg ‖u τ‖) ⟨τ, mem_univ τ, ?_⟩
  exact pow_pos (norm_pos_iff.mpr hτ) 2
private lemma dot_sq {S : Op V} (hS : IsSelfAdjoint S) (v : 𝓗) :
    star v ⬝ᵥ ((S * S) *ᵥ v) = ((sqn (S *ᵥ v) : ℝ) : ℂ) := by
  have h : star (S *ᵥ v) = star v ᵥ* S := by
    rw [Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, hS.star_eq]
  rw [← sds, h, ← mulVec_mulVec]
  exact Matrix.dotProduct_mulVec _ _ _
private lemma eig_nonneg (A : Finset V) (t : ℝ) {v : 𝓗} (hv : v ≠ 0)
    (h : totSq A *ᵥ v = (t : ℂ) • v) : 0 ≤ t := by
  have h1 : star v ⬝ᵥ (totSq A *ᵥ v) = ((∑ a, sqn (spinA A a *ᵥ v) : ℝ) : ℂ) := by
    unfold totSq
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
    exact sum_congr rfl fun a _ => dot_sq (spinA_isSelfAdjoint A a) v
  have h2 : star v ⬝ᵥ (totSq A *ᵥ v) = ((t * sqn v : ℝ) : ℂ) := by
    rw [h, dotProduct_smul, sds, smul_eq_mul, Complex.ofReal_mul]
  have h3 : t * sqn v = ∑ a, sqn (spinA A a *ᵥ v) := Complex.ofReal_injective (h2.symm.trans h1)
  have h4 : 0 ≤ ∑ a, sqn (spinA A a *ᵥ v) := Finset.sum_nonneg fun a _ => sqn_nonneg _
  by_contra hneg
  exact absurd (mul_neg_of_neg_of_pos (not_le.mp hneg) (sqn_pos hv)) (not_lt.mpr (h4.trans_eq h3.symm))
private lemma aux_smul (q a b c : R) (h : a - b = ι • c) :
    (ι / 2) • (q * a) = (-1 / 2 : ℂ) • (q * c) + (ι / 2) • (q * b) := by
  have e : a = ι • c + b := sub_eq_iff_eq_add.mp h
  have hI : ι / 2 * ι = -1 / 2 := by linear_combination ½ * Complex.I_mul_I
  rw [e, mul_add, mul_smul_comm, smul_add, smul_smul, hI]
private lemma cross_sq (p S : Fin 3 → R)
    (hc : ∀ i j, Commute (S i) (p j)) (hq : ∀ i, p i * p i = ¼ • (1 : R))
    (q01 : p 0 * p 1 = (ι / 2) • p 2) (q10 : p 1 * p 0 = (-(ι / 2)) • p 2)
    (q12 : p 1 * p 2 = (ι / 2) • p 0) (q21 : p 2 * p 1 = (-(ι / 2)) • p 0)
    (q20 : p 2 * p 0 = (ι / 2) • p 1) (q02 : p 0 * p 2 = (-(ι / 2)) • p 1)
    (c01 : S 0 * S 1 - S 1 * S 0 = ι • S 2) (c12 : S 1 * S 2 - S 2 * S 1 = ι • S 0)
    (c20 : S 2 * S 0 - S 0 * S 2 = ι • S 1) :
    (p 0 * S 0 + p 1 * S 1 + p 2 * S 2) * (p 0 * S 0 + p 1 * S 1 + p 2 * S 2) =
      ¼ • (S 0 * S 0 + S 1 * S 1 + S 2 * S 2) - ½ • (p 0 * S 0 + p 1 * S 1 + p 2 * S 2) := by
  have sw : ∀ i j, p i * S i * (p j * S j) = p i * p j * (S i * S j) :=
    fun i j => (hc i j).mul_mul_mul_comm (p i) (S j)
  have t2 := aux_smul (p 2) _ _ _ c01
  have t0 := aux_smul (p 0) _ _ _ c12
  have t1 := aux_smul (p 1) _ _ _ c20
  simp only [add_mul, mul_add, sw, hq, q01, q10, q12, q21, q20, q02, smul_mul_assoc, one_mul]
  rw [t0, t1, t2]
  module
private lemma ex_sq (p S : R) (hq : p * p = ¼ • (1 : R))
    (hc : Commute S p) : (p + S) * (p + S) = ¼ • (1 : R) + S * S + (2 : ℂ) • (p * S) := by
  rw [add_mul, mul_add, mul_add, hq, hc.eq]
  module
private def cX (s : V) (A : Finset V) : Op V := ϖ s 0 * spinA A 0 + ϖ s 1 * spinA A 1 + ϖ s 2 * spinA A 2
private lemma tS_ins {s : V} {A : Finset V} (hs : s ∉ A) :
    totSq (insert s A) = (3 / 4 : ℂ) • 𝟏 + totSq A + (2 : ℂ) • cX s A := by
  rw [totSq_eq, totSq_eq, sA_ins hs 0, sA_ins hs 1, sA_ins hs 2,
    ex_sq _ _ (site_sq s 0) (scs hs _ 0).symm, ex_sq _ _ (site_sq s 1) (scs hs _ 1).symm,
    ex_sq _ _ (site_sq s 2) (scs hs _ 2).symm]
  unfold cX
  module
private lemma cX_sq {s : V} {A : Finset V} (hs : s ∉ A) :
    cX s A * cX s A = ¼ • totSq A - ½ • cX s A := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := s_pr s
  rw [totSq_eq]
  exact cross_sq (fun a => ϖ s a) (fun a => spinA A a)
    (fun i j => (scs hs (ς j) i).symm) (fun i => site_sq s i)
    h1 h2 h3 h4 h5 h6 (spinA_comm A 0) (spinA_comm A 1) (spinA_comm A 2)
private lemma step {s : V} {A : Finset V} (hs : s ∉ A) (k : ℕ) (t : ℝ) {w : 𝓗} (hw : w ≠ 0)
    (hN : totSq (insert s A) *ᵥ w = (t : ℂ) • w) (hM : totSq A *ᵥ w = (lam k : ℂ) • w) :
    ∃ k' : ℕ, (k' = k + 1 ∨ k' + 1 = k) ∧ t = lam k' := by
  have ht := eig_nonneg (insert s A) t hw hN
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x = ((t : ℂ) - (lam k : ℂ) - 3 / 4) / 2 := ⟨_, rfl⟩
  have hX : cX s A *ᵥ w = x • w := by
    have h1 := hN
    rw [tS_ins hs, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hM] at h1
    have h2 : (2 : ℂ) • (cX s A *ᵥ w) = (t : ℂ) • w - ((3 / 4 : ℂ) • w + (lam k : ℂ) • w) := eq_sub_of_add_eq' h1
    have h3 : cX s A *ᵥ w = ½ • ((2 : ℂ) • (cX s A *ᵥ w)) := by module
    rw [h3, h2, hx]
    module
  have hXX : x • x • w = ¼ • ((lam k : ℂ) • w) - ½ • (x • w) := by
    have h1 : (cX s A * cX s A) *ᵥ w = x • x • w := by
      rw [← mulVec_mulVec, hX, mulVec_smul, hX]
    rw [← h1, cX_sq hs, sub_mulVec, smul_mulVec, smul_mulVec, hM, hX]
  have hz : (x * x - (¼ * (lam k : ℂ) - ½ * x)) • w = 0 := by
    rw [sub_smul, sub_smul, mul_smul, mul_smul, mul_smul, ← hXX, sub_self]
  have hz' := (smul_eq_zero.mp hz).resolve_right hw
  have hr : (t - lam k - 3 / 4) / 2 * ((t - lam k - 3 / 4) / 2)
      - (1 / 4 * lam k - 1 / 2 * ((t - lam k - 3 / 4) / 2)) = 0 := by
    apply Complex.ofReal_injective
    push_cast
    rw [hx] at hz'
    linear_combination hz'
  have hp : (t - lam (k + 1)) * (t - ((k : ℝ) / 2 - 1 / 2) * ((k : ℝ) / 2 + 1 / 2)) = 0 := by
    unfold lam at hr ⊢
    push_cast
    linear_combination 4 * hr
  rcases mul_eq_zero.mp hp with h1 | h1
  · exact ⟨k + 1, Or.inl rfl, sub_eq_zero.mp h1⟩
  · have h2 := sub_eq_zero.mp h1
    cases k with
    | zero =>
      exfalso
      norm_num at h2
      linarith
    | succ m =>
      refine ⟨m, Or.inr rfl, ?_⟩
      rw [h2]
      unfold lam
      push_cast
      ring
private lemma good (A : Finset V) : Good A := by
  induction A using Finset.induction_on with
  | empty =>
    intro t ht
    obtain ⟨v, hv, h⟩ := eigvec _ t ht
    have h0 : totSq (∅ : Finset V) = 0 := by simp [totSq, spinA]
    rw [h0, Matrix.zero_mulVec] at h
    have h1 := (smul_eq_zero.mp h.symm).resolve_right hv
    have h2 : t = 0 := by exact_mod_cast h1
    refine ⟨0, by simp, by simp, ?_⟩
    rw [h2]
    simp [lam]
  | insert s A hs ih =>
    intro t ht
    obtain ⟨v, hv, h⟩ := eigvec _ t ht
    have hex : ∃ ν ∈ 𝓡 A, spinProj A (A.card - 2 * ν) *ᵥ v ≠ 0 := by
      by_contra hcon
      apply hv
      calc v = 𝟏 *ᵥ v := (one_mulVec v).symm
        _ = (∑ ν ∈ 𝓡 A, spinProj A (A.card - 2 * ν)) *ᵥ v := by rw [sum_sP A ih]
        _ = ∑ ν ∈ 𝓡 A, spinProj A (A.card - 2 * ν) *ᵥ v := Matrix.sum_mulVec _ _ _
        _ = 0 := Finset.sum_eq_zero fun ν hν => by
            by_contra hne
            exact hcon ⟨ν, hν, hne⟩
    obtain ⟨ν, hν, hw⟩ := hex
    obtain ⟨k, hk⟩ : ∃ k, k = A.card - 2 * ν := ⟨_, rfl⟩
    rw [← hk] at hw
    have hb := fun b => totSq_commute_of_subset (Finset.subset_insert s A) b
    have hcomm : Commute (totSq A) (totSq (insert s A)) :=
      Commute.sum_right _ _ _ fun b _ => (hb b).mul_right (hb b)
    have hPN : Commute (spinProj A k) (totSq (insert s A)) := by
      unfold spinProj specProj
      exact hcomm.cfc_real _
    have hN : totSq (insert s A) *ᵥ (spinProj A k *ᵥ v) = (t : ℂ) • (spinProj A k *ᵥ v) := by
      rw [mulVec_mulVec, ← hPN.eq, ← mulVec_mulVec, h, mulVec_smul]
    have hM : totSq A *ᵥ (spinProj A k *ᵥ v) = (lam k : ℂ) • (spinProj A k *ᵥ v) := by
      rw [mulVec_mulVec, sPe, mul_sP _ _ (totSq_isSelfAdjoint A), smul_mulVec]
    obtain ⟨k', hk', hval⟩ := step hs k t hw hN hM
    have hr := mem_range.mp hν
    refine ⟨k', ?_, ?_, hval⟩
    all_goals
      rw [Finset.card_insert_of_notMem hs]
      omega

/-- The projections `P_k` on total spin `k/2`: Hermitian projections that commute with the total spin, orthogonal for
different `k`, with sum one over `k ≤ |A|`, and zero unless `k ≤ |A|` has the parity of `|A|`. -/
theorem spinProj_facts (A : Finset V) :
    (∀ k, IsSelfAdjoint (spinProj A k) ∧ spinProj A k * spinProj A k = spinProj A k ∧
      totSq A * spinProj A k = ((((k : ℝ) / 2 * ((k : ℝ) / 2 + 1) : ℝ)) : ℂ) • spinProj A k) ∧
    (∀ k k', k ≠ k' → spinProj A k * spinProj A k' = 0) ∧
    (∀ k, spinProj A k ≠ 0 → k ≤ A.card ∧ (A.card - k) % 2 = 0) ∧
    ∑ ν ∈ Finset.range (A.card / 2 + 1), spinProj A (A.card - 2 * ν) = 1 := by
  refine ⟨fun k => ⟨?_, ?_, ?_⟩, ?_, ?_, sum_sP A (good A)⟩
  · exact cfc_predicate _ (totSq A)
  · exact sP_sq _ _
  · exact mul_sP _ _ (totSq_isSelfAdjoint A)
  · intro k k' hk
    exact sP_ne (totSq A) (l := lam k) (l' := lam k') fun e => hk (lam_inj e)
  · intro k hk
    by_contra hcon
    apply hk
    refine sP_zero (totSq A) (l := lam k) fun ht => hcon ?_
    obtain ⟨k', h1, h2, h3⟩ := good A _ ht
    rw [lam_inj h3]
    exact ⟨h1, h2⟩

/-- What commutes with `S_A²` commutes with the projections. -/
theorem spinProj_commute (A : Finset V) (k : ℕ) (M : Op V) (h : Commute (totSq A) M) : Commute (spinProj A k) M := by
  unfold spinProj specProj
  exact h.cfc_real _

end HubbardDoping.Spin
