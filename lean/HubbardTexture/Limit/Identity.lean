-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Limit.Defs

/-! # Lemma A.3: the bounded form in momentum space -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open MeasureTheory
open scoped Matrix

/-! ### Vectors of `ℂ²` -/

private lemma star_mul_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma norm_sub_sq_c (a b : ℂ) : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (star b * a).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im]
  ring

private lemma dot_self_re (u : Fin 2 → ℂ) : (star u ⬝ᵥ u).re = sq2 u := by
  simp only [sq2, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.add_re, star_mul_re]

private lemma sq2_sub (u v : Fin 2 → ℂ) : sq2 (u - v) = sq2 u + sq2 v - 2 * (star v ⬝ᵥ u).re := by
  simp only [sq2, dotProduct, Fin.sum_univ_two, Pi.star_apply, Pi.sub_apply, Complex.add_re, norm_sub_sq_c]
  ring

private lemma sq2_comm (u v : Fin 2 → ℂ) : sq2 (u - v) = sq2 (v - u) := by
  unfold sq2
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev]

private lemma dot_re_symm (u v : Fin 2 → ℂ) : (star u ⬝ᵥ v).re = (star v ⬝ᵥ u).re := by
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def, Complex.add_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma dot_adj {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : Aᴴ = A) (u v : Fin 2 → ℂ) :
    star u ⬝ᵥ A *ᵥ v = star (A *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.star_mulVec, hA, Matrix.dotProduct_mulVec]

private lemma dot_proj_re {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsProj A) (u : Fin 2 → ℂ) :
    (star u ⬝ᵥ A *ᵥ u).re = sq2 (A *ᵥ u) := by
  have h1 : A *ᵥ (A *ᵥ u) = A *ᵥ u := by rw [Matrix.mulVec_mulVec, hA.2]
  calc (star u ⬝ᵥ A *ᵥ u).re = (star u ⬝ᵥ A *ᵥ (A *ᵥ u)).re := by rw [h1]
    _ = (star (A *ᵥ u) ⬝ᵥ (A *ᵥ u)).re := by rw [dot_adj hA.1 u (A *ᵥ u)]
    _ = sq2 (A *ᵥ u) := dot_self_re _

private lemma dot_expand (u v : Fin 2 → ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    star u ⬝ᵥ A *ᵥ v = ∑ b, ∑ c, star (u b) * A b c * v c := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]

/-! ### Position space -/

private def sumN (Ω : Finset Z3) (ψ : Z3 → Fin 2 → ℂ) : ℝ := ∑ y ∈ Ω, sq2 (ψ y)

private def sumC (Ω : Finset Z3) (ψ : Z3 → Fin 2 → ℂ) (k : Z3) : ℝ := ∑ y ∈ Ω, (star (ψ y) ⬝ᵥ ψ (y + k)).re

private def sumB (Ω : Finset Z3) (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : Z3 → Fin 2 → ℂ) (k : Z3) : ℝ :=
  ∑ y ∈ Ω, sq2 (P y *ᵥ ψ (y + k))

private def posS (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : Z3 → Fin 2 → ℂ) (k : Z3) : ℝ :=
  ∑' x, (formP (P x) (ψ (x + k) - ψ x) + formP (P (x + k)) (ψ (x + k) - ψ x))

private lemma hasSum_N (Ω : Finset Z3) (ψ : Z3 → Fin 2 → ℂ) (h0 : ∀ x, x ∉ Ω → ψ x = 0) :
    HasSum (fun y => sq2 (ψ y)) (sumN Ω ψ) :=
  hasSum_sum_of_ne_finset_zero (s := Ω) (f := fun y => sq2 (ψ y)) fun y hy => by simp [h0 y hy, sq2]

private lemma hasSum_C (Ω : Finset Z3) (ψ : Z3 → Fin 2 → ℂ) (h0 : ∀ x, x ∉ Ω → ψ x = 0) (k : Z3) :
    HasSum (fun y => (star (ψ y) ⬝ᵥ ψ (y + k)).re) (sumC Ω ψ k) :=
  hasSum_sum_of_ne_finset_zero (s := Ω) (f := fun y => (star (ψ y) ⬝ᵥ ψ (y + k)).re) fun y hy => by simp [h0 y hy]

private lemma hasSum_B (Ω : Finset Z3) (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ) (hP : ∀ x, x ∉ Ω → P x = 0)
    (ψ : Z3 → Fin 2 → ℂ) (k : Z3) :
    HasSum (fun y => sq2 (P y *ᵥ ψ (y + k))) (sumB Ω P ψ k) :=
  hasSum_sum_of_ne_finset_zero (s := Ω) (f := fun y => sq2 (P y *ᵥ ψ (y + k))) fun y hy => by simp [hP y hy, sq2]

private lemma sumC_zero (Ω : Finset Z3) (ψ : Z3 → Fin 2 → ℂ) : sumC Ω ψ 0 = sumN Ω ψ := by
  unfold sumC sumN
  exact Finset.sum_congr rfl fun y _ => by rw [add_zero, dot_self_re]

private lemma sumC_neg (Ω : Finset Z3) (ψ : Z3 → Fin 2 → ℂ) (h0 : ∀ x, x ∉ Ω → ψ x = 0) (k : Z3) :
    sumC Ω ψ (-k) = sumC Ω ψ k := by
  have h1 := ((Equiv.addRight k).hasSum_iff (f := fun y => (star (ψ y) ⬝ᵥ ψ (y + -k)).re)).mpr (hasSum_C Ω ψ h0 (-k))
  have e : (fun y => (star (ψ y) ⬝ᵥ ψ (y + -k)).re) ∘ (Equiv.addRight k) =
      fun x => (star (ψ x) ⬝ᵥ ψ (x + k)).re := by
    funext x
    simp only [Function.comp_apply, Equiv.coe_addRight, add_neg_cancel_right]
    exact dot_re_symm _ _
  rw [e] at h1
  exact h1.unique (hasSum_C Ω ψ h0 k)

private lemma hasSum_D1 (Ω : Finset Z3) (ψ : Z3 → Fin 2 → ℂ) (h0 : ∀ x, x ∉ Ω → ψ x = 0) (k : Z3) :
    HasSum (fun x => sq2 (ψ (x + k) - ψ x)) (sumN Ω ψ + sumN Ω ψ - 2 * sumC Ω ψ k) := by
  have h1 : HasSum (fun x => sq2 (ψ (x + k))) (sumN Ω ψ) :=
    ((Equiv.addRight k).hasSum_iff (f := fun y => sq2 (ψ y))).mpr (hasSum_N Ω ψ h0)
  have e : (fun x => sq2 (ψ (x + k) - ψ x)) =
      fun x => sq2 (ψ (x + k)) + sq2 (ψ x) - 2 * (star (ψ x) ⬝ᵥ ψ (x + k)).re := funext fun x => sq2_sub _ _
  rw [e]
  exact (h1.add (hasSum_N Ω ψ h0)).sub ((hasSum_C Ω ψ h0 k).mul_left 2)

private lemma hasSum_D2 (Ω : Finset Z3) (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ) (hproj : ∀ x, IsProj (P x))
    (hP : ∀ x, x ∉ Ω → P x = 0) (ψ : Z3 → Fin 2 → ℂ) (h0 : ∀ x, x ∉ Ω → ψ x = 0) (hc : ∀ x, P x *ᵥ ψ x = ψ x)
    (k : Z3) :
    HasSum (fun x => sq2 (P x *ᵥ (ψ (x + k) - ψ x))) (sumB Ω P ψ k + sumN Ω ψ - 2 * sumC Ω ψ k) := by
  have e : (fun x => sq2 (P x *ᵥ (ψ (x + k) - ψ x))) =
      fun x => sq2 (P x *ᵥ ψ (x + k)) + sq2 (ψ x) - 2 * (star (ψ x) ⬝ᵥ ψ (x + k)).re := by
    funext x
    rw [Matrix.mulVec_sub, hc x, sq2_sub, dot_adj (hproj x).1 (ψ x) (ψ (x + k)), hc x]
  rw [e]
  exact ((hasSum_B Ω P hP ψ k).add (hasSum_N Ω ψ h0)).sub ((hasSum_C Ω ψ h0 k).mul_left 2)

private lemma hasSum_D3 (Ω : Finset Z3) (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ) (hproj : ∀ x, IsProj (P x))
    (hP : ∀ x, x ∉ Ω → P x = 0) (ψ : Z3 → Fin 2 → ℂ) (h0 : ∀ x, x ∉ Ω → ψ x = 0) (hc : ∀ x, P x *ᵥ ψ x = ψ x)
    (k : Z3) :
    HasSum (fun x => sq2 (P (x + k) *ᵥ (ψ (x + k) - ψ x))) (sumB Ω P ψ (-k) + sumN Ω ψ - 2 * sumC Ω ψ k) := by
  have h1 := ((Equiv.addRight k).hasSum_iff (f := fun y => sq2 (P y *ᵥ (ψ (y + -k) - ψ y)))).mpr
    (hasSum_D2 Ω P hproj hP ψ h0 hc (-k))
  have e : (fun y => sq2 (P y *ᵥ (ψ (y + -k) - ψ y))) ∘ (Equiv.addRight k) =
      fun x => sq2 (P (x + k) *ᵥ (ψ (x + k) - ψ x)) := by
    funext x
    simp only [Function.comp_apply, Equiv.coe_addRight, add_neg_cancel_right]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, sq2_comm]
  rw [e, sumC_neg Ω ψ h0 k] at h1
  exact h1

private lemma posS_eq (Ω : Finset Z3) (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ) (hproj : ∀ x, IsProj (P x))
    (hP : ∀ x, x ∉ Ω → P x = 0) (ψ : Z3 → Fin 2 → ℂ) (h0 : ∀ x, x ∉ Ω → ψ x = 0) (hc : ∀ x, P x *ᵥ ψ x = ψ x)
    (k : Z3) :
    posS P ψ k = (4 - 2 * theta0) * sumN Ω ψ - 4 * sumC Ω ψ k + theta0 * (sumB Ω P ψ k + sumB Ω P ψ (-k)) := by
  have d1 := (hasSum_D1 Ω ψ h0 k).mul_left alpha0
  have d2 := (hasSum_D2 Ω P hproj hP ψ h0 hc k).mul_left theta0
  have d3 := (hasSum_D3 Ω P hproj hP ψ h0 hc k).mul_left theta0
  have h := ((d1.add d2).add (d1.add d3)).tsum_eq
  have hα : alpha0 = 1 - theta0 := by
    unfold alpha0 theta0
    norm_num
  have h' : posS P ψ k = alpha0 * (sumN Ω ψ + sumN Ω ψ - 2 * sumC Ω ψ k) +
      theta0 * (sumB Ω P ψ k + sumN Ω ψ - 2 * sumC Ω ψ k) +
      (alpha0 * (sumN Ω ψ + sumN Ω ψ - 2 * sumC Ω ψ k) +
        theta0 * (sumB Ω P ψ (-k) + sumN Ω ψ - 2 * sumC Ω ψ k)) := h
  rw [h', hα]
  ring

/-! ### Monomials on the torus -/

private lemma int_circle (n : ℤ) : ∫ t : UnitAddCircle, (fourier n t : ℂ) = if n = 0 then 1 else 0 := by
  by_cases h : n = 0
  · rw [ite_eq_left h, h]
    have h1 : ∀ t : UnitAddCircle, (fourier 0 t : ℂ) = 1 := fun t => fourier_zero
    simp only [h1]
    first
      | (rw [integral_const, measureReal_def, UnitAddCircle.measure_univ]; simp)
      | simp [measureReal_def]
  · rw [ite_eq_right h]
    exact integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index h one_pos)

private lemma int_mFourier (n : Z3) :
    ∫ p : TorMom 3, (UnitAddTorus.mFourier n p : ℂ) = if n = 0 then 1 else 0 := by
  have h1 : ∫ p : TorMom 3, (UnitAddTorus.mFourier n p : ℂ) = ∏ i, ∫ t : UnitAddCircle, (fourier (n i) t : ℂ) :=
    integral_fintype_prod_volume_eq_prod (fun (i : Fin 3) (t : UnitAddCircle) => (fourier (n i) t : ℂ))
  rw [h1]
  simp only [int_circle]
  by_cases h : n = 0
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun i _ => ite_eq_left (by rw [h]; rfl)
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private lemma mF_integrable (n : Z3) :
    Integrable (fun p : TorMom 3 => (UnitAddTorus.mFourier n p : ℂ)) volume :=
  (UnitAddTorus.mFourier n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma mF_sub (n : Z3) (p q : TorMom 3) :
    (UnitAddTorus.mFourier n (p - q) : ℂ) = UnitAddTorus.mFourier n p * UnitAddTorus.mFourier (-n) q := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.sub_apply, Pi.neg_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [fourier_apply, sub_eq_add_neg, zsmul_add, zsmul_neg, neg_zsmul, AddCircle.toCircle_add, Circle.coe_mul]

private lemma mF_star (n : Z3) (p : TorMom 3) :
    star (UnitAddTorus.mFourier (-n) p : ℂ) = UnitAddTorus.mFourier n p := by
  have h := UnitAddTorus.mFourier_neg (n := -n) (x := p)
  rw [neg_neg] at h
  exact h.symm

private lemma mF_norm (k : Z3) (p : TorMom 3) :
    ((‖(UnitAddTorus.mFourier k p : ℂ) - 1‖ ^ 2 : ℝ) : ℂ) =
      2 - UnitAddTorus.mFourier k p - UnitAddTorus.mFourier (-k) p := by
  have h1 : (UnitAddTorus.mFourier k p : ℂ) * UnitAddTorus.mFourier (-k) p = 1 := by
    rw [← UnitAddTorus.mFourier_add, add_neg_cancel, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply]
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sub, map_one, ← UnitAddTorus.mFourier_neg]
  linear_combination h1

/-- The integral of a finite sum of monomials in which one index vanishes. -/
private lemma trig_int (Ω : Finset Z3) (g : Z3 → Z3) (a : Z3 → ℂ) (x₀ : Z3) (hg : ∀ x, g x = 0 ↔ x = x₀)
    (h0 : x₀ ∉ Ω → a x₀ = 0) :
    Integrable (fun p : TorMom 3 => ∑ x ∈ Ω, (UnitAddTorus.mFourier (g x) p : ℂ) * a x) volume ∧
      ∫ p : TorMom 3, ∑ x ∈ Ω, (UnitAddTorus.mFourier (g x) p : ℂ) * a x = a x₀ := by
  have hi : ∀ x ∈ Ω, Integrable (fun p : TorMom 3 => (UnitAddTorus.mFourier (g x) p : ℂ) * a x) volume :=
    fun x _ => (mF_integrable (g x)).mul_const (a x)
  refine ⟨integrable_finsetSum Ω hi, ?_⟩
  rw [integral_finsetSum Ω hi]
  simp only [integral_mul_const, int_mFourier]
  by_cases h : x₀ ∈ Ω
  · rw [Finset.sum_eq_single_of_mem x₀ h
      (fun x _ hx => by rw [ite_eq_right (fun e => hx ((hg x).mp e)), zero_mul]), ite_eq_left ((hg x₀).mpr rfl), one_mul]
  · rw [h0 h]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hne : ¬ g x = 0 := fun e => h (by rw [← (hg x).mp e]; exact hx)
    rw [ite_eq_right hne, zero_mul]

private lemma latHat_eq (Ω : Finset Z3) (f : Z3 → ℂ) (hf : ∀ x, x ∉ Ω → f x = 0) (p : TorMom 3) :
    latHat f p = ∑ x ∈ Ω, (UnitAddTorus.mFourier (-x) p : ℂ) * f x := by
  unfold latHat
  exact tsum_eq_sum fun x hx => by rw [hf x hx, mul_zero]

private lemma hat_int (Ω : Finset Z3) (f : Z3 → ℂ) (hf : ∀ x, x ∉ Ω → f x = 0) (n : Z3) :
    Integrable (fun p : TorMom 3 => (UnitAddTorus.mFourier n p : ℂ) * latHat f p) volume ∧
      ∫ p : TorMom 3, (UnitAddTorus.mFourier n p : ℂ) * latHat f p = f n := by
  have h : (fun p : TorMom 3 => (UnitAddTorus.mFourier n p : ℂ) * latHat f p) =
      fun p => ∑ x ∈ Ω, (UnitAddTorus.mFourier (n + -x) p : ℂ) * f x := by
    funext p
    rw [latHat_eq Ω f hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [UnitAddTorus.mFourier_add, mul_assoc]
  rw [h]
  refine trig_int Ω (fun x => n + -x) f n (fun x => ?_) (hf n)
  constructor
  · intro e
    exact (add_neg_eq_zero.mp e).symm
  · intro e
    rw [e]
    exact add_neg_cancel n

private lemma hat_int_star (Ω : Finset Z3) (f : Z3 → ℂ) (hf : ∀ x, x ∉ Ω → f x = 0) (n : Z3) :
    Integrable (fun p : TorMom 3 => (UnitAddTorus.mFourier n p : ℂ) * star (latHat f p)) volume ∧
      ∫ p : TorMom 3, (UnitAddTorus.mFourier n p : ℂ) * star (latHat f p) = star (f (-n)) := by
  have h : (fun p : TorMom 3 => (UnitAddTorus.mFourier n p : ℂ) * star (latHat f p)) =
      fun p => ∑ x ∈ Ω, (UnitAddTorus.mFourier (n + x) p : ℂ) * star (f x) := by
    funext p
    rw [latHat_eq Ω f hf, star_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [star_mul', mF_star, UnitAddTorus.mFourier_add, mul_assoc]
  rw [h]
  refine trig_int Ω (fun x => n + x) (fun x => star (f x)) (-n) (fun x => ?_) (fun hx => ?_)
  · constructor
    · intro e
      exact (neg_eq_of_add_eq_zero_right e).symm
    · intro e
      rw [e]
      exact add_neg_cancel n
  · show star (f (-n)) = 0
    rw [hf (-n) hx, star_zero]

/-! ### Double integrals -/

/-- `F` is integrable on the product of two tori, with integral `a`. -/
private structure HasI (F : TorMom 3 × TorMom 3 → ℂ) (a : ℂ) : Prop where
  int : Integrable F ((volume : Measure (TorMom 3)).prod (volume : Measure (TorMom 3)))
  val : ∫ z, F z ∂((volume : Measure (TorMom 3)).prod (volume : Measure (TorMom 3))) = a

private lemma hasI_add {F G : TorMom 3 × TorMom 3 → ℂ} {a b : ℂ} (hF : HasI F a) (hG : HasI G b) :
    HasI (fun z => F z + G z) (a + b) :=
  ⟨hF.int.add hG.int, by rw [integral_add hF.int hG.int, hF.val, hG.val]⟩

private lemma hasI_sub {F G : TorMom 3 × TorMom 3 → ℂ} {a b : ℂ} (hF : HasI F a) (hG : HasI G b) :
    HasI (fun z => F z - G z) (a - b) :=
  ⟨hF.int.sub hG.int, by rw [integral_sub hF.int hG.int, hF.val, hG.val]⟩

private lemma hasI_mul {F : TorMom 3 × TorMom 3 → ℂ} {a : ℂ} (c : ℂ) (hF : HasI F a) :
    HasI (fun z => c * F z) (c * a) :=
  ⟨hF.int.const_mul c, by rw [integral_const_mul, hF.val]⟩

private lemma hasI_sum {ι : Type*} (s : Finset ι) {F : ι → TorMom 3 × TorMom 3 → ℂ} {a : ι → ℂ}
    (hF : ∀ i, HasI (F i) (a i)) : HasI (fun z => ∑ i ∈ s, F i z) (∑ i ∈ s, a i) := by
  refine ⟨integrable_finsetSum s fun i _ => (hF i).int, ?_⟩
  rw [integral_finsetSum s fun i _ => (hF i).int]
  exact Finset.sum_congr rfl fun i _ => (hF i).val

private lemma hasI_prod {f g : TorMom 3 → ℂ} {a b : ℂ} (hf : Integrable f volume) (hg : Integrable g volume)
    (ha : ∫ p, f p = a) (hb : ∫ p, g p = b) : HasI (fun z => f z.1 * g z.2) (a * b) := by
  refine ⟨hf.mul_prod hg, ?_⟩
  rw [← ha, ← hb]
  exact integral_prod_mul f g

/-- One entry of the kernel of `P` between two scalar functions. -/
private lemma entry_int (Ω : Finset Z3) (f q g : Z3 → ℂ) (hf : ∀ x, x ∉ Ω → f x = 0) (hq : ∀ x, x ∉ Ω → q x = 0)
    (hg : ∀ x, x ∉ Ω → g x = 0) (n m : Z3) :
    HasI (fun z => ((UnitAddTorus.mFourier n z.1 : ℂ) * UnitAddTorus.mFourier m z.2) *
        (star (latHat f z.2) * latHat q (z.2 - z.1) * latHat g z.1))
      (∑ y ∈ Ω, star (f (y - m)) * q y * g (y + n)) := by
  have h : (fun z : TorMom 3 × TorMom 3 => ((UnitAddTorus.mFourier n z.1 : ℂ) * UnitAddTorus.mFourier m z.2) *
        (star (latHat f z.2) * latHat q (z.2 - z.1) * latHat g z.1)) =
      fun z => ∑ y ∈ Ω, q y * (((UnitAddTorus.mFourier (n + y) z.1 : ℂ) * latHat g z.1) *
        ((UnitAddTorus.mFourier (m + -y) z.2 : ℂ) * star (latHat f z.2))) := by
    funext z
    rw [latHat_eq Ω q hq, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mF_sub, neg_neg, UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_add]
    ring
  have hv : (∑ y ∈ Ω, star (f (y - m)) * q y * g (y + n)) =
      ∑ y ∈ Ω, q y * (g (n + y) * star (f (-(m + -y)))) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    have e1 : -(m + -y) = y - m := by abel
    rw [e1, add_comm n y]
    ring
  rw [h, hv]
  refine hasI_sum Ω fun y => hasI_mul (q y) ?_
  have g1 := hat_int Ω g hg (n + y)
  have f1 := hat_int_star Ω f hf (m + -y)
  have hp := hasI_prod g1.1 f1.1 g1.2 f1.2
  exact hp

private def kerX (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : Z3 → Fin 2 → ℂ) (z : TorMom 3 × TorMom 3) : ℂ :=
  star (latHatVec ψ z.2) ⬝ᵥ latHatMat P (z.2 - z.1) *ᵥ latHatVec ψ z.1

private def monX (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : Z3 → Fin 2 → ℂ) (n m : Z3) (z : TorMom 3 × TorMom 3) : ℂ :=
  ((UnitAddTorus.mFourier n z.1 : ℂ) * UnitAddTorus.mFourier m z.2) * kerX P ψ z

private def valA (Ω : Finset Z3) (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : Z3 → Fin 2 → ℂ) (n m : Z3) : ℂ :=
  ∑ y ∈ Ω, star (ψ (y - m)) ⬝ᵥ P y *ᵥ ψ (y + n)

/-- The formula for `A(n, n')`. -/
private lemma monX_int (Ω : Finset Z3) (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ) (hP : ∀ x, x ∉ Ω → P x = 0)
    (ψ : Z3 → Fin 2 → ℂ) (h0 : ∀ x, x ∉ Ω → ψ x = 0) (n m : Z3) :
    HasI (monX P ψ n m) (valA Ω P ψ n m) := by
  have h : monX P ψ n m = fun z => ∑ b : Fin 2, ∑ c : Fin 2,
      ((UnitAddTorus.mFourier n z.1 : ℂ) * UnitAddTorus.mFourier m z.2) *
        (star (latHat (fun x => ψ x b) z.2) * latHat (fun x => P x b c) (z.2 - z.1) *
          latHat (fun x => ψ x c) z.1) := by
    funext z
    unfold monX kerX
    rw [dot_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    rfl
  have hv : valA Ω P ψ n m =
      ∑ b : Fin 2, ∑ c : Fin 2, ∑ y ∈ Ω, star (ψ (y - m) b) * P y b c * ψ (y + n) c := by
    unfold valA
    simp only [dot_expand]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  rw [h, hv]
  refine hasI_sum Finset.univ fun b => hasI_sum Finset.univ fun c => ?_
  exact entry_int Ω (fun x => ψ x b) (fun x => P x b c) (fun x => ψ x c)
    (fun x hx => by simp [h0 x hx]) (fun x hx => by simp [hP x hx]) (fun x hx => by simp [h0 x hx]) n m

/-! ### One shift -/

private def wgt (k : Z3) (z : TorMom 3 × TorMom 3) : ℝ :=
  ‖(UnitAddTorus.mFourier k z.1 : ℂ) - 1‖ ^ 2 + ‖(UnitAddTorus.mFourier k z.2 : ℂ) - 1‖ ^ 2 -
    theta0 * ‖(UnitAddTorus.mFourier k (z.1 - z.2) : ℂ) - 1‖ ^ 2

private lemma wgt_mul (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : Z3 → Fin 2 → ℂ) (k : Z3) (z : TorMom 3 × TorMom 3) :
    ((wgt k z : ℝ) : ℂ) * kerX P ψ z =
      ((4 - 2 * theta0 : ℝ) : ℂ) * monX P ψ 0 0 z - monX P ψ k 0 z - monX P ψ (-k) 0 z - monX P ψ 0 k z
        - monX P ψ 0 (-k) z + (theta0 : ℂ) * monX P ψ k (-k) z + (theta0 : ℂ) * monX P ψ (-k) k z := by
  have h := mF_norm k (z.1 - z.2)
  rw [mF_sub k, mF_sub (-k), neg_neg] at h
  rw [wgt, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, mF_norm, mF_norm, mF_sub k, h]
  simp only [monX, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, UnitAddTorus.mFourier_zero,
    ContinuousMap.one_apply]
  ring

private lemma valA_re_left (Ω : Finset Z3) (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ) (hproj : ∀ x, IsProj (P x))
    (ψ : Z3 → Fin 2 → ℂ) (hc : ∀ x, P x *ᵥ ψ x = ψ x) (n : Z3) : (valA Ω P ψ n 0).re = sumC Ω ψ n := by
  unfold valA sumC
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sub_zero, dot_adj (hproj y).1 (ψ y) (ψ (y + n)), hc y]

private lemma valA_re_right (Ω : Finset Z3) (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : Z3 → Fin 2 → ℂ) (hc : ∀ x, P x *ᵥ ψ x = ψ x) (m : Z3) : (valA Ω P ψ 0 m).re = sumC Ω ψ (-m) := by
  unfold valA sumC
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [add_zero, hc y, dot_re_symm (ψ (y - m)) (ψ y), sub_eq_add_neg]

private lemma valA_re_both (Ω : Finset Z3) (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ) (hproj : ∀ x, IsProj (P x))
    (ψ : Z3 → Fin 2 → ℂ) (n : Z3) : (valA Ω P ψ n (-n)).re = sumB Ω P ψ n := by
  unfold valA sumB
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sub_neg_eq_add, dot_proj_re (hproj y)]

/-- The identity for one function and one shift. -/
private lemma shift_int (Ω : Finset Z3) (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ) (hproj : ∀ x, IsProj (P x))
    (hP : ∀ x, x ∉ Ω → P x = 0) (ψ : Z3 → Fin 2 → ℂ) (h0 : ∀ x, x ∉ Ω → ψ x = 0) (hc : ∀ x, P x *ᵥ ψ x = ψ x)
    (k : Z3) :
    Integrable (fun z => wgt k z * (kerX P ψ z).re) ((volume : Measure (TorMom 3)).prod (volume : Measure (TorMom 3))) ∧
      ∫ z, wgt k z * (kerX P ψ z).re ∂((volume : Measure (TorMom 3)).prod (volume : Measure (TorMom 3))) =
        posS P ψ k := by
  have A := monX_int Ω P hP ψ h0
  have h1 := hasI_add (hasI_add (hasI_sub (hasI_sub (hasI_sub (hasI_sub
    (hasI_mul ((4 - 2 * theta0 : ℝ) : ℂ) (A 0 0)) (A k 0)) (A (-k) 0)) (A 0 k)) (A 0 (-k)))
    (hasI_mul (theta0 : ℂ) (A k (-k)))) (hasI_mul (theta0 : ℂ) (A (-k) k))
  have hF : (fun z => ((wgt k z : ℝ) : ℂ) * kerX P ψ z) = _ := funext (wgt_mul P ψ k)
  have hre : (fun z => wgt k z * (kerX P ψ z).re) = fun z => (((wgt k z : ℝ) : ℂ) * kerX P ψ z).re :=
    funext fun z => (Complex.re_ofReal_mul _ _).symm
  have h2 : HasI (fun z => ((wgt k z : ℝ) : ℂ) * kerX P ψ z)
      (((4 - 2 * theta0 : ℝ) : ℂ) * valA Ω P ψ 0 0 - valA Ω P ψ k 0 - valA Ω P ψ (-k) 0 - valA Ω P ψ 0 k
        - valA Ω P ψ 0 (-k) + (theta0 : ℂ) * valA Ω P ψ k (-k) + (theta0 : ℂ) * valA Ω P ψ (-k) k) := by
    rw [hF]
    exact h1
  have b1 := valA_re_both Ω P hproj ψ k
  have b2 := valA_re_both Ω P hproj ψ (-k)
  rw [neg_neg] at b2
  have hv : (((4 - 2 * theta0 : ℝ) : ℂ) * valA Ω P ψ 0 0 - valA Ω P ψ k 0 - valA Ω P ψ (-k) 0 - valA Ω P ψ 0 k
        - valA Ω P ψ 0 (-k) + (theta0 : ℂ) * valA Ω P ψ k (-k) + (theta0 : ℂ) * valA Ω P ψ (-k) k).re =
      posS P ψ k := by
    rw [Complex.add_re, Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, b1, b2,
      valA_re_left Ω P hproj ψ hc 0, valA_re_left Ω P hproj ψ hc k, valA_re_left Ω P hproj ψ hc (-k),
      valA_re_right Ω P ψ hc k, valA_re_right Ω P ψ hc (-k), neg_neg, sumC_neg Ω ψ h0 k, sumC_zero,
      posS_eq Ω P hproj hP ψ h0 hc k]
    ring
  rw [hre]
  refine ⟨h2.int.re, ?_⟩
  have h3 := integral_re h2.int
  rw [h2.val] at h3
  exact h3.trans hv

/-! ### The mean over the scales -/

/-- `scaleAvg` is a finite linear combination of values. -/
private lemma scaleAvg_lin (n₀ s₀ : ℕ) : ∃ (T : Finset (Σ _ : ℕ, ℕ)) (c : (Σ _ : ℕ, ℕ) → ℝ),
    ∀ φ : ℕ → ℝ, scaleAvg n₀ s₀ φ = ∑ q ∈ T, c q * φ q.2 := by
  refine ⟨(Finset.range n₀).sigma fun i => Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀),
    fun q => 1 / (n₀ : ℝ) * (1 / ((2 : ℝ) ^ q.1 * s₀)), fun φ => ?_⟩
  rw [Finset.sum_sigma]
  unfold scaleAvg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  show _ = 1 / (n₀ : ℝ) * (1 / ((2 : ℝ) ^ i * s₀)) * φ s
  ring

/-- **Lemma A.3.** For a frame `ψ_1, …, ψ_n` of functions that are carried by `P`, and `P` of finite support, the bounded form is
the form of equation (5.2) with the weight `w`. -/
theorem lemma_A_3 {n : ℕ} (n₀ s₀ : ℕ) (hs : 1 ≤ s₀) (Ω : Finset Z3) (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x, IsProj (P x)) (hP : ∀ x, x ∉ Ω → P x = 0) (ψ : Fin n → Z3 → Fin 2 → ℂ) (hψ : IsLatFrame P ψ) :
    ∑ j, latQbar n₀ s₀ P (ψ j) =
      pairQ volume theta0 (latW n₀ s₀) (latHatMat P) (fun j => latHatVec (ψ j)) := by
  obtain ⟨T, c, hT⟩ := scaleAvg_lin n₀ s₀
  have h0 : ∀ j x, x ∉ Ω → ψ j x = 0 := by
    intro j x hx
    rw [← hψ.carried j x, hP x hx, Matrix.zero_mulVec]
  have hkey := fun (j : Fin n) (k : Z3) => shift_int Ω P hproj hP (ψ j) (h0 j) (hψ.carried j) k
  have hL : ∀ j, latQbar n₀ s₀ P (ψ j) =
      ∑ a : Fin 3, ∑ q ∈ T, c q * (1 / (2 * (q.2 : ℝ) ^ 2) * posS P (ψ j) (stepZ q.2 a)) := by
    intro j
    unfold latQbar
    exact Finset.sum_congr rfl fun a _ => hT _
  have hW : ∀ t, latW n₀ s₀ t =
      ∑ a : Fin 3, ∑ q ∈ T, c q * (‖(UnitAddTorus.mFourier (stepZ q.2 a) t : ℂ) - 1‖ ^ 2 / (q.2 : ℝ) ^ 2) := by
    intro t
    unfold latW
    exact Finset.sum_congr rfl fun a _ => hT _
  have hpt : ∀ z : TorMom 3 × TorMom 3,
      (latW n₀ s₀ z.1 + latW n₀ s₀ z.2 - theta0 * latW n₀ s₀ (z.1 - z.2)) * (∑ j, kerX P (ψ j) z).re =
        ∑ j, ∑ a : Fin 3, ∑ q ∈ T,
          c q / (q.2 : ℝ) ^ 2 * (wgt (stepZ q.2 a) z * (kerX P (ψ j) z).re) := by
    intro z
    have hw : latW n₀ s₀ z.1 + latW n₀ s₀ z.2 - theta0 * latW n₀ s₀ (z.1 - z.2) =
        ∑ a : Fin 3, ∑ q ∈ T, c q / (q.2 : ℝ) ^ 2 * wgt (stepZ q.2 a) z := by
      rw [hW, hW, hW, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold wgt
      ring
    rw [hw, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => mul_assoc _ _ _
  have i3 := fun (j : Fin n) (a : Fin 3) (q : Σ _ : ℕ, ℕ) =>
    (hkey j (stepZ q.2 a)).1.const_mul (c q / (q.2 : ℝ) ^ 2)
  have i2 := fun (j : Fin n) (a : Fin 3) => integrable_finsetSum T fun q _ => i3 j a q
  have i1 := fun (j : Fin n) => integrable_finsetSum (Finset.univ : Finset (Fin 3)) fun a _ => i2 j a
  have hI : ∫ z : TorMom 3 × TorMom 3,
      (latW n₀ s₀ z.1 + latW n₀ s₀ z.2 - theta0 * latW n₀ s₀ (z.1 - z.2)) * (∑ j, kerX P (ψ j) z).re
        ∂((volume : Measure (TorMom 3)).prod (volume : Measure (TorMom 3))) =
      ∑ j, ∑ a : Fin 3, ∑ q ∈ T, c q / (q.2 : ℝ) ^ 2 * posS P (ψ j) (stepZ q.2 a) := by
    refine (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans ?_
    refine (integral_finsetSum _ fun j _ => i1 j).trans (Finset.sum_congr rfl fun j _ => ?_)
    refine (integral_finsetSum _ fun a _ => i2 j a).trans (Finset.sum_congr rfl fun a _ => ?_)
    refine (integral_finsetSum _ fun q _ => i3 j a q).trans (Finset.sum_congr rfl fun q _ => ?_)
    rw [integral_const_mul, (hkey j (stepZ q.2 a)).2]
  have hQ : pairQ volume theta0 (latW n₀ s₀) (latHatMat P) (fun j => latHatVec (ψ j)) =
      1 / 2 * ∫ z : TorMom 3 × TorMom 3,
        (latW n₀ s₀ z.1 + latW n₀ s₀ z.2 - theta0 * latW n₀ s₀ (z.1 - z.2)) * (∑ j, kerX P (ψ j) z).re
          ∂((volume : Measure (TorMom 3)).prod (volume : Measure (TorMom 3))) := rfl
  rw [hQ, hI, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hL j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

end HubbardTexture
