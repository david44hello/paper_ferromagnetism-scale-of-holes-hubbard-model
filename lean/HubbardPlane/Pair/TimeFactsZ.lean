-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Pair.TimeKernel
public import HubbardTexture.Pair.Lattice

/-! # The kernels for `ℤ^d` -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open MeasureTheory
open HubbardTexture (IsProj TorMom latHatMat latHatVec IsLatFrame)
open scoped ENNReal Matrix ComplexConjugate

variable {d n : ℕ}

section Aux

open HubbardTexture (latHat pairZsq)
open UnitAddTorus (mFourier mFourier_neg mFourier_add mFourierCoeff)
open Filter.Eventually (of_forall)
open Matrix (trace_fin_two zero_mulVec one_mulVec sub_mulVec)

variable {m : ℕ}
set_option quotPrecheck false
local notation:max "Sf(" f ")" => Summable fun x => ‖f x‖
local notation:max "L1(" A ")" => ∀ a b, Summable fun x => ‖A x a b‖
local notation:max "L2(" P ")" => ∀ a b, Summable fun x => ‖flipP (P x) a b‖
local notation:max "EN(" A ", " a ", " b ")" => fun x => A x a b
local notation:max "PR(" P ")" => ∀ x, IsProj (P x) ∧ (P x).trace.re ≤ 1
local notation:max "TS(" P ")" => Summable fun x => (P x).trace.re
local notation "V2" => Fin 2 → ℂ
local notation "iS" => integral_finsetSum _
local notation:max "fP(" P ")" => fun x => flipP (P x)
local notation "SC" => Finset.sum_congr rfl
local notation "VV" => Measure.prod (volume : Measure (TorMom d)) volume
local notation "vT" => (volume : Measure (TorMom d))
local notation "TT" => TorMom d × TorMom d
local notation "TD" => TorMom d
local notation "MM" => Matrix (Fin m) (Fin m) ℂ
local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ
local notation "ZD" => (Fin d → ℤ)
local notation "mF" => mFourier
local notation "UU" => Finset.univ
local notation:max "FM(" A ", " f ")" => ∫ z : TT, star (f z.1) ⬝ᵥ latHatMat A (z.1 - z.2) *ᵥ f z.2 ∂VV
local notation:max "PL(" u ")" => HasSum (fun x : ZD=>‖∫ p,mF x p * u p‖ ^ 2) (∫ p,‖u p‖ ^ 2)
private lemma F2 {p : Fin 2 -> Prop} (h : p 0 ∧ p 1) : ∀ i,p i := Fin.forall_fin_two.mpr h

private lemma l_ic {α : Type*} [MeasurableSpace α] {μ : Measure α} {F G : α -> ℂ} (h : ∀ p,F p = G p) : ∫ p,F p ∂μ = ∫ p,G p ∂μ := by
 rw [show F = G from funext h]
private lemma l_hs {κ : Type*} {F G : κ -> ℂ} {a b : ℂ} (h : HasSum F a) (h1 : ∀ x,F x = G x) (h2 : a = b) : HasSum G b := by
 rw [<- h2,<- show F = G from funext h1]
 exact h
private lemma l_cj (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
 rw [Complex.conj_mul',Complex.ofReal_pow]
private lemma l_nl (x : ZD) (p : TD) : ‖mF x p‖ ≤ 1 := (ContinuousMap.norm_coe_le_norm _ p).trans UnitAddTorus.mFourier_norm.le
private lemma l_term (x : ZD) (p : TD) (z : ℂ) : ‖mF x p * z‖ ≤ ‖z‖ := by
 rw [norm_mul]
 exact mul_le_of_le_one_left (norm_nonneg _) (l_nl _ _)
private lemma l_sub (x : ZD) (p q : TD) : mF x (p - q) = mF x p * mF (-x) q := by
 simp only [mFourier,ContinuousMap.coe_mk,<- Finset.prod_mul_distrib]
 refine Finset.prod_congr rfl fun i _=>?_
 simp only [fourier_apply,Pi.sub_apply,Pi.neg_apply]
 rw [sub_eq_add_neg,smul_add,smul_neg,<- neg_smul,AddCircle.toCircle_add,Circle.coe_mul]
private lemma l_negp (x : ZD) (p : TD) : mF x (-p) = mF (-x) p := by
 simp only [mFourier,ContinuousMap.coe_mk,fourier_apply,Pi.neg_apply,smul_neg,neg_smul]
private lemma l_prob1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
attribute [local instance] l_prob1
private lemma l_prob : IsProbabilityMeasure vT := inferInstanceAs (IsProbabilityMeasure (volume : Measure (Fin d -> UnitAddCircle)))
attribute [local instance] l_prob
private lemma l_int1 (k : ℤ) : ∫ t : UnitAddCircle,fourier k t = if k = 0 then (1 : ℂ) else 0 := by
 have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) k) 0
 rw [fourierCoeff,AddCircle.integral_haarAddCircle] at h
 simp only [neg_zero,fourier_zero,one_smul,inv_one,Pi.single_apply] at h
 refine h.trans ?_
 by_cases hk : k = 0
 ·simp [hk]
 ·have hk' : ¬ (0 : ℤ) = k := fun h'=>hk h'.symm
  simp [hk,hk']
private lemma l_int (x : ZD) : ∫ t : TD,mF x t = if x = 0 then (1 : ℂ) else 0 := by
 have h : ∫ t : TD,mF x t = ∏ i,∫ t : UnitAddCircle,fourier (x i) t := integral_fintype_prod_volume_eq_prod (fun (i : Fin d) (t : UnitAddCircle)=>(fourier (x i) t : ℂ))
 rw [h]
 simp only [l_int1]
 by_cases hx : x = 0
 ·subst hx
  simp
 ·obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hi' : ¬ x i = 0 := hi
  rw [ite_eq_right hx]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi')
private lemma l_ci {F : TD -> ℂ} (hF : Continuous F) : Integrable F := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
private lemma l_ciR {F : TD -> ℝ} (hF : Continuous F) : Integrable F := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
private lemma l_summ (f : ZD -> ℂ) (hf : Sf(f)) (p : TD) : Summable fun x=>mF (-x) p * f x := Summable.of_norm_bounded hf fun x=>l_term _ _ _
private lemma l_cont (f : ZD -> ℂ) (hf : Sf(f)) : Continuous (latHat f) := by
 show Continuous fun p : TD=>∑' x,mF (-x) p * f x
 exact continuous_tsum (fun x=>(mF (-x)).continuous.mul continuous_const) hf fun x p=>l_term _ _ _
private lemma l_bound (f : ZD -> ℂ) (hf : Sf(f)) (p : TD) : ‖latHat f p‖ ≤ ∑' x,‖f x‖ := tsum_of_norm_bounded hf.hasSum fun x=>l_term _ _ _
private lemma l_mI (x : ZD) {g : TD -> ℂ} (hg : Integrable g) : Integrable fun p=>mF x p * g p := hg.bdd_mul (c := 1) (mF x).continuous.aestronglyMeasurable (of_forall fun p=>l_nl _ p)
private lemma l_conjI {g : TD -> ℂ} (hg : Integrable g) : Integrable fun p=>conj (g p) := hg.mono (Complex.continuous_conj.comp_aestronglyMeasurable hg.1) (of_forall fun p=>(Complex.norm_conj (g p)).le)
private lemma l_exch (f : ZD -> ℂ) (hf : Sf(f)) (g : TD -> ℂ) (hg : Integrable g) : HasSum (fun x=>f x * ∫ p,mF (-x) p * g p) (∫ p,latHat f p * g p) := by
 have hs : Summable fun x : ZD=>∫ p : TD,‖f x * (mF (-x) p * g p)‖ := by
  refine Summable.of_nonneg_of_le (fun x=>integral_nonneg fun p=>norm_nonneg _) (fun x=>?_)
   (hf.mul_right (∫ p : TD,‖g p‖))
  have h1 : ∫ p : TD,‖f x * (mF (-x) p * g p)‖ ≤ ∫ p : TD,‖f x‖ * ‖g p‖ := by
   refine integral_mono ((l_mI (-x) hg).const_mul (f x)).norm (hg.norm.const_mul ‖f x‖) fun p=>?_
   show ‖f x * (mF (-x) p * g p)‖ ≤ ‖f x‖ * ‖g p‖
   rw [norm_mul]
   exact mul_le_mul_of_nonneg_left (l_term _ _ _) (norm_nonneg _)
  exact h1.trans (integral_const_mul _ _).le
 have h := hasSum_integral_of_summable_integral_norm (μ := vT)
  (F := fun (x : ZD) (p : TD)=>f x * (mF (-x) p * g p))
  (fun x=>(l_mI (-x) hg).const_mul (f x)) hs
 refine l_hs h (fun x=>integral_const_mul (f x) _) (l_ic fun p=>?_)
 show ∑' x,f x * (mF (-x) p * g p) = (∑' x,mF (-x) p * f x) * g p
 rw [<- tsum_mul_right]
 exact tsum_congr fun x=>by ring
private lemma l_coef (f : ZD -> ℂ) (hf : Sf(f)) (y : ZD) : ∫ p,latHat f p * mF y p = f y := by
 have h := l_exch f hf (fun p=>mF y p) (l_ci (mF y).continuous)
 have e : ∀ x : ZD,f x * ∫ p : TD,mF (-x) p * mF y p = if x = y then f y else 0 := by
  intro x
  have e1 : ∫ p : TD,mF (-x) p * mF y p = if -x + y = 0 then (1 : ℂ) else 0 := by
   rw [<- l_int]
   exact l_ic fun p=>mFourier_add.symm
  rw [e1]
  by_cases hxy : x = y
  ·subst hxy
   simp
  ·have h0 : ¬ -x + y = 0 := fun h0=>hxy (neg_add_eq_zero.mp h0)
   rw [ite_eq_right h0,ite_eq_right hxy,mul_zero]
 exact (l_hs h e rfl).unique (hasSum_ite_eq y (f y))
private lemma l_cG (v : TD -> ℂ) (x : ZD) : ∫ p,mF (-x) p * conj (v p) = conj (∫ p,mF x p * v p) := by
 rw [<- integral_conj]
 refine l_ic fun p=>?_
 rw [mFourier_neg,map_mul]
private lemma l_pair (g : ZD -> ℂ) (hg : Sf(g)) (v : TD -> ℂ) (hv : Integrable v) : HasSum (fun x=>conj (g x) * ∫ p,mF x p * v p) (∫ p,conj (latHat g p) * v p) := by
 have h := Complex.hasSum_conj'.mpr (l_exch g hg (fun p=>conj (v p)) (l_conjI hv))
 refine l_hs h (fun x=>?_) ?_
 ·rw [l_cG,map_mul,Complex.conj_conj]
 ·rw [<- integral_conj]
  refine l_ic fun p=>?_
  rw [map_mul,Complex.conj_conj]
private lemma l_pars (f g : ZD -> ℂ) (hf : Sf(f)) (hg : Sf(g)) : HasSum (fun x=>conj (f x) * g x) (∫ p,conj (latHat f p) * latHat g p) := by
 refine l_hs (l_pair f hf (latHat g) (l_ci (l_cont g hg))) (fun x=>?_) rfl
 have e : ∫ p,mF x p * latHat g p = g x := by
  rw [<- l_coef g hg x]
  exact l_ic fun p=>mul_comm _ _
 rw [e]
private lemma l_conv (f g : ZD -> ℂ) (hf : Sf(f)) (hg : Sf(g)) (p : TD) : HasSum (fun x=>mF (-x) p * (f x * g x)) (∫ q,latHat f (p - q) * latHat g q) := by
 have hf' : Summable fun x=>‖conj (mF (-x) p * f x)‖ := by
  simp only [Complex.norm_conj]
  exact (l_summ f hf p).norm
 have h := l_pars (fun x=>conj (mF (-x) p * f x)) g hf' hg
 refine l_hs h (fun x=>?_) (l_ic fun q=>?_)
 ·rw [Complex.conj_conj,mul_assoc]
 ·have e : conj (latHat (fun x=>conj (mF (-x) p * f x)) q) = latHat f (p - q) := by
   show conj (∑' x,mF (-x) q * conj (mF (-x) p * f x)) = ∑' x,mF (-x) (p - q) * f x
   rw [Complex.conj_tsum]
   refine tsum_congr fun x=>?_
   rw [map_mul,Complex.conj_conj,l_sub,mFourier_neg (n := -x)]
   ring
  rw [e]
private lemma l_planch (f : ZD -> ℂ) (hf : Sf(f)) : HasSum (fun x=>‖f x‖ ^ 2) (∫ p,‖latHat f p‖ ^ 2) := by
 have h : HasSum (fun x=>((‖f x‖ ^ 2 : ℝ) : ℂ)) ((∫ p,‖latHat f p‖ ^ 2 : ℝ) : ℂ) := by
  refine l_hs (l_pars f f hf hf) (fun x=>l_cj _) ?_
  rw [<- integral_complex_ofReal]
  exact l_ic fun p=>l_cj _
 exact Complex.hasSum_ofReal.mp h
private lemma l_bilI (g : ZD -> ℂ) (hg : Sf(g)) (u v : TD -> ℂ) (hu : Integrable u) (hv : Integrable v) : Integrable (fun z : TT=>u z.1 * latHat g (z.1 - z.2) * v z.2) VV := by
 have hc : Continuous fun z : TT=>latHat g (z.1 - z.2) := (l_cont g hg).comp (continuous_fst.sub continuous_snd)
 have h := (hu.mul_prod hv).bdd_mul (c := ∑' x,‖g x‖) hc.aestronglyMeasurable (of_forall fun z=>l_bound g hg _)
 have e : (fun z : TT=>u z.1 * latHat g (z.1 - z.2) * v z.2) = fun z=>latHat g (z.1 - z.2) * (u z.1 * v z.2) := funext fun z=>by ring
 rw [e]
 exact h
private lemma l_bil (g : ZD -> ℂ) (hg : Sf(g)) (u v : TD -> ℂ) (hu : Integrable u) (hv : Integrable v) : HasSum (fun x=>g x * ((∫ p,mF (-x) p * u p) * ∫ p,mF x p * v p)) (∫ z : TT,u z.1 * latHat g (z.1 - z.2) * v z.2 ∂VV) := by
 have hI : ∀ x : ZD,Integrable (fun z : TT=>g x * ((mF (-x) z.1 * u z.1) * (mF x z.2 * v z.2)))
   VV := fun x=>((l_mI (-x) hu).mul_prod (l_mI x hv)).const_mul (g x)
 have hs : Summable fun x : ZD=>∫ z : TT,‖g x * ((mF (-x) z.1 * u z.1) * (mF x z.2 * v z.2))‖ ∂VV := by
  refine Summable.of_nonneg_of_le (fun x=>integral_nonneg fun p=>norm_nonneg _) (fun x=>?_)
   (hg.mul_right (∫ z : TT,‖u z.1 * v z.2‖ ∂VV))
  have h1 : ∫ z : TT,‖g x * ((mF (-x) z.1 * u z.1) * (mF x z.2 * v z.2))‖ ∂VV ≤ ∫ z : TT,‖g x‖ * ‖u z.1 * v z.2‖ ∂VV := by
   refine integral_mono (hI x).norm ((hu.mul_prod hv).norm.const_mul ‖g x‖) fun z=>?_
   show ‖g x * ((mF (-x) z.1 * u z.1) * (mF x z.2 * v z.2))‖ ≤ ‖g x‖ * ‖u z.1 * v z.2‖
   have e : g x * ((mF (-x) z.1 * u z.1) * (mF x z.2 * v z.2)) = g x * (mF (-x) z.1 * (mF x z.2 * (u z.1 * v z.2))) := by ring
   rw [e,norm_mul]
   exact mul_le_mul_of_nonneg_left ((l_term _ _ _).trans (l_term _ _ _)) (norm_nonneg _)
  exact h1.trans (integral_const_mul _ _).le
 have h := hasSum_integral_of_summable_integral_norm (μ := VV)
  (F := fun (x : ZD) (z : TT)=>g x * ((mF (-x) z.1 * u z.1) * (mF x z.2 * v z.2))) hI hs
 refine l_hs h (fun x=>?_) (l_ic fun z=>?_)
 ·refine (integral_const_mul (g x) _).trans ?_
  exact congrArg (fun c : ℂ=>g x * c)
   (integral_prod_mul (fun p : TD=>mF (-x) p * u p) (fun p : TD=>mF x p * v p))
 ·show ∑' x,g x * ((mF (-x) z.1 * u z.1) * (mF x z.2 * v z.2)) = u z.1 * (∑' x,mF (-x) (z.1 - z.2) * g x) * v z.2
  rw [<- tsum_mul_left,<- tsum_mul_right]
  refine tsum_congr fun x=>?_
  rw [l_sub,neg_neg]
  ring
private lemma l_tr (A : MM) (h : IsProj A) : A.trace.re = ∑ a,∑ b,‖A a b‖ ^ 2 := by
 obtain ⟨hs,hi⟩ := h
 have h1 : ∀ a,A a a = ((∑ b,‖A a b‖ ^ 2 : ℝ) : ℂ) := by
  intro a
  have h2 : (A * A) a a = A a a := congrFun (congrFun hi a) a
  rw [Matrix.mul_apply] at h2
  rw [<- h2,Complex.ofReal_sum]
  refine SC fun b _=>?_
  have h3 : conj (A a b) = A b a := congrFun (congrFun hs b) a
  rw [<- h3,mul_comm]
  exact l_cj _
 have h4 : A.trace = ∑ a,((∑ b,‖A a b‖ ^ 2 : ℝ) : ℂ) := SC fun a _=>h1 a
 rw [h4,Complex.re_sum]
 exact SC fun a _=>Complex.ofReal_re _
private lemma l_entry (A : MM) (h : IsProj A) (a b : Fin m) : ‖A a b‖ ^ 2 ≤ A.trace.re := by
 rw [l_tr A h]
 exact (Finset.single_le_sum (f := fun b=>‖A a b‖ ^ 2) (fun _ _=>by positivity) (Finset.mem_univ b)).trans
  (Finset.single_le_sum (f := fun a=>∑ b,‖A a b‖ ^ 2) (fun _ _=>by positivity) (Finset.mem_univ a))
private lemma l_ms {κ : Type*} (F G : κ -> Fin m -> ℂ) (hF : ∀ c,Summable fun x=>‖F x c‖ ^ 2) (hG : ∀ c,Summable fun x=>‖G x c‖ ^ 2) (h : κ -> ℂ) (hh : ∀ x,h x = ∑ c,F x c * G x c) : Summable fun x=>‖h x‖ := by
 have hs : Summable fun x=>∑ c,(‖F x c‖ ^ 2 + ‖G x c‖ ^ 2) := summable_sum fun c _=>(hF c).add (hG c)
 refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun x=>?_) hs
 rw [hh]
 refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _=>?_)
 rw [norm_mul]
 nlinarith [sq_nonneg (‖F x c‖ - ‖G x c‖),sq_nonneg (‖F x c‖ + ‖G x c‖)]
private lemma l_form (A : MM) (h : IsProj A) (g : Fin m -> ℂ) : ∑ a,∑ b,A a b * (conj (g a) * g b) = ((∑ a,‖(A *ᵥ g) a‖ ^ 2 : ℝ) : ℂ) := by
 have h1 : ∑ a,∑ b,A a b * (conj (g a) * g b) = star g ⬝ᵥ (A *ᵥ g) := by
  show _ = ∑ a,conj (g a) * ∑ b,A a b * g b
  refine SC fun a _=>?_
  rw [Finset.mul_sum]
  exact SC fun b _=>by ring
 have h2 : star (A *ᵥ g) ⬝ᵥ (A *ᵥ g) = star g ⬝ᵥ (A *ᵥ g) := by
  rw [Matrix.star_mulVec,h.1,<- Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,h.2]
 rw [h1,<- h2,Complex.ofReal_sum]
 exact SC fun a _=>l_cj ((A *ᵥ g) a)
private def ltG (f : TD -> Fin m -> ℂ) (x : ZD) (a : Fin m) : ℂ := ∫ p,mF x p * f p a
private lemma t_form (P : ZD -> MM) (hj : ∀ x,IsProj (P x)) (hP : L1(P)) (f : TD -> Fin m -> ℂ) (hf : ∀ a,Integrable fun p=>f p a) : HasSum (fun x=>∑ a,‖(P x *ᵥ ltG f x) a‖ ^ 2) (FM(P,f)).re := by
 have H := hasSum_sum (s := UU) fun (a : Fin m) _=>hasSum_sum (s := UU) fun (b : Fin m) _=>l_bil EN(P,a,b) (hP a b) (fun p=>conj (f p a)) (fun p=>f p b) (l_conjI (hf a)) (hf b)
 have hint : ∀ a b,Integrable (fun z : TT=>conj (f z.1 a) * latHat EN(P,a,b) (z.1 - z.2) * f z.2 b)
   VV := fun a b=>l_bilI EN(P,a,b) (hP a b) (fun p=>conj (f p a)) (fun p=>f p b) (l_conjI (hf a)) (hf b)
 have hI : FM(P,f) = ∑ a,∑ b,∫ z : TT,conj (f z.1 a) * latHat EN(P,a,b) (z.1 - z.2) * f z.2 b ∂VV := by
  calc
   _ = ∫ z : TT,∑ a,∑ b,conj (f z.1 a) * latHat EN(P,a,b) (z.1 - z.2) * f z.2 b ∂VV := by
     refine l_ic fun z=>?_
     show ∑ a,conj (f z.1 a) * ∑ b,latHat EN(P,a,b) (z.1 - z.2) * f z.2 b = _
     simp only [Finset.mul_sum,mul_assoc]
   _ = ∑ a,∫ z : TT,∑ b,conj (f z.1 a) * latHat EN(P,a,b) (z.1 - z.2) * f z.2 b ∂VV := iS fun a _=>integrable_finsetSum _ fun b _=>hint a b
   _ = _ := SC fun a _=>iS fun b _=>hint a b
 have hx : ∀ x : ZD,∑ a,∑ b,P x a b * ((∫ p,mF (-x) p * conj (f p a)) * ∫ p,mF x p * f p b) = ((∑ a,‖(P x *ᵥ ltG f x) a‖ ^ 2 : ℝ) : ℂ) := by
  intro x
  rw [<- l_form (P x) (hj x) (ltG f x)]
  refine SC fun a _=>SC fun b _=>?_
  rw [l_cG (fun p=>f p a) x]
  rfl
 have H1 := l_hs H hx hI.symm
 exact Complex.hasSum_re H1
private lemma t_l2 (P : ZD -> MM) (hj : ∀ x,IsProj (P x)) (htr : TS(P)) (a b : Fin m) : Summable fun x=>‖P x a b‖ ^ 2 := Summable.of_nonneg_of_le (fun x=>by positivity) (fun x=>l_entry (P x) (hj x) a b) htr
private lemma t_l1 (P : ZD -> MM) (hj : ∀ x,IsProj (P x)) (htr : TS(P)) (a b : Fin m) : Summable fun x=>‖P x a b‖ := l_ms (fun x c=>P x a c) (fun x c=>P x c b) (fun c=>t_l2 P hj htr a c)
  (fun c=>t_l2 P hj htr c b) EN(P,a,b) fun x=>by
   have h := congrFun (congrFun (hj x).2 a) b
   rw [Matrix.mul_apply] at h
   exact h.symm
private lemma t_v1 (P : ZD -> MM) (hj : ∀ x,IsProj (P x)) (htr : TS(P)) (ψ : Fin n -> ZD -> Fin m -> ℂ) (hψ : IsLatFrame P ψ) (j : Fin n) (a : Fin m) : Summable fun x=>‖ψ j x a‖ := l_ms (fun x c=>P x a c) (fun x c=>ψ j x c) (fun c=>t_l2 P hj htr a c)
  (fun c=>hψ.square_summable j c) (fun x=>ψ j x a) fun x=>(congrFun (hψ.carried j x) a).symm
private lemma t_cross (A : ZD -> MM) (φ : ZD -> Fin m -> ℂ) (hA : L1(A)) (hφ : ∀ a,Summable fun x=>‖φ x a‖) (h0 : ∀ x,A x *ᵥ φ x = 0) (p : TD) (a : Fin m) : ∫ q,(latHatMat A (p - q) *ᵥ latHatVec φ q) a = 0 := by
 have h := hasSum_sum (s := UU) fun (b : Fin m) _=>l_conv EN(A,a,b) (fun x=>φ x b) (hA a b) (hφ b) p
 calc
  _ = ∑ b,∫ q,latHat EN(A,a,b) (p - q) * latHat (fun x=>φ x b) q := integral_finsetSum UU
     (f := fun b q=>latHat EN(A,a,b) (p - q) * latHat (fun x=>φ x b) q)
     fun b _=>l_ci (((l_cont _ (hA a b)).comp (continuous_const.sub continuous_id)).mul
      (l_cont _ (hφ b)))
  _ = ∑' x,∑ b,mF (-x) p * (A x a b * φ x b) := h.tsum_eq.symm
  _ = ∑' _ : ZD,(0 : ℂ) := by
    refine tsum_congr fun x=>?_
    rw [<- Finset.mul_sum]
    have e : ∑ b,A x a b * φ x b = 0 := congrFun (h0 x) a
    rw [e,mul_zero]
  _ = 0 := tsum_zero
private lemma t_zsq (A : ZD -> MM) (hA : L1(A)) : Integrable (pairZsq (latHatMat A)) vT ∧ ∫ k,pairZsq (latHatMat A) k ∂vT = ∑' x,∑ a,∑ b,‖A x a b‖ ^ 2 := by
 have hc : ∀ a b,Continuous fun k=>‖latHat EN(A,a,b) k‖ ^ 2 := fun a b=>(l_cont _ (hA a b)).norm.pow 2
 have hc1 : ∀ a,Continuous fun k=>∑ b,‖latHat EN(A,a,b) k‖ ^ 2 := fun a=>continuous_finsetSum _ fun b _=>hc a b
 have hc2 : Continuous fun k=>∑ a,∑ b,‖latHat EN(A,a,b) k‖ ^ 2 := continuous_finsetSum _ fun a _=>hc1 a
 refine ⟨l_ciR hc2,?_⟩
 have h := hasSum_sum (s := UU) fun (a : Fin m) _=>hasSum_sum (s := UU) fun (b : Fin m) _=>l_planch EN(A,a,b) (hA a b)
 calc
  _ = ∫ k,∑ a,∑ b,‖latHat EN(A,a,b) k‖ ^ 2 := rfl
  _ = ∑ a,∫ k,∑ b,‖latHat EN(A,a,b) k‖ ^ 2 := iS fun a _=>l_ciR (hc1 a)
  _ = ∑ a,∑ b,∫ k,‖latHat EN(A,a,b) k‖ ^ 2 := SC fun a _=>iS fun b _=>l_ciR (hc a b)
  _ = ∑' x,∑ a,∑ b,‖A x a b‖ ^ 2 := h.tsum_eq.symm
private lemma t_ms : (AddCircle.measureSpace 1 : MeasureSpace UnitAddCircle) = instMeasureSpaceUnitAddCircle := by
 have h : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).trans (by rw [ENNReal.ofReal_one,one_smul])
 exact congrArg (fun μ : Measure UnitAddCircle=>(⟨μ⟩ : MeasureSpace UnitAddCircle)) h
section
attribute [local instance] instMeasureSpaceUnitAddCircle
private lemma t_pl0 (u : TD -> ℂ) (hL : MemLp u 2) : PL(u) := by
 obtain ⟨F,hF⟩ : ∃ F : Lp ℂ 2 vT,∀ᵐ p : TD,F p = u p := ⟨hL.toLp u,hL.coeFn_toLp⟩
 have h := UnitAddTorus.hasSum_sq_mFourierCoeff F
 have e1 : ∫ p : TD,‖F p‖ ^ 2 = ∫ p,‖u p‖ ^ 2 := by
  refine integral_congr_ae ?_
  filter_upwards [hF] with p hp
  rw [hp]
 have e2 : ∀ x : ZD,mFourierCoeff F (-x) = ∫ p,mF x p * u p := by
  intro x
  rw [mFourierCoeff,neg_neg]
  refine integral_congr_ae ?_
  filter_upwards [hF] with p hp
  rw [hp,smul_eq_mul]
 have h3 := (Equiv.neg ZD).hasSum_iff.mpr h
 have h4 : HasSum (fun x : ZD=>‖mFourierCoeff F (-x)‖ ^ 2) (∫ p : TD,‖F p‖ ^ 2) := h3
 rw [e1] at h4
 rw [show (fun x : ZD=>‖∫ p,mF x p * u p‖ ^ 2) = fun x=>‖mFourierCoeff F (-x)‖ ^ 2 from funext fun x=>by rw [e2 x]]
 exact h4
end
private lemma t_pl1 (I : MeasureSpace UnitAddCircle) (e : I = instMeasureSpaceUnitAddCircle) (u : TD -> ℂ) (hL : MemLp u 2) : PL(u) := by
 subst e
 exact t_pl0 u hL
private lemma t_planch (u : TD -> ℂ) (hm : Measurable u) (h2 : Integrable fun p=>‖u p‖ ^ 2) : PL(u) := by
 have hL : MemLp u 2 vT := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr h2
 exact t_pl1 (AddCircle.measureSpace 1) t_ms u hL
private lemma t_mv (A : M2) (v : V2) (i : Fin 2) : (A *ᵥ v) i = A i 0 * v 0 + A i 1 * v 1 := Fin.sum_univ_two fun j=>A i j * v j
private lemma t_mm (A : M2) (h : A * A = A) (i j : Fin 2) : A i 0 * A 0 j + A i 1 * A 1 j = A i j := by
 have h1 := congrFun (congrFun h i) j
 rw [Matrix.mul_apply,Fin.sum_univ_two] at h1
 exact h1
private lemma t_cj (A : M2) (h : IsProj A) (i j : Fin 2) : conj (A i j) = A j i := congrFun (congrFun h.1 j) i
private lemma t_cases (A : M2) (h : IsProj A) (h1 : A.trace.re ≤ 1) : A = 0 ∨ A.trace = 1 := by
 have e00 := t_mm A h.2 0 0
 have e01 := t_mm A h.2 0 1
 have e11 := t_mm A h.2 1 1
 have hc : A 1 0 = conj (A 0 1) := (t_cj A h 0 1).symm
 rw [trace_fin_two] at h1 ⊢
 by_cases hb : A 0 1 = 0
 ·have hc' : A 1 0 = 0 := by rw [hc,hb,map_zero]
  have ha : A 0 0 * (A 0 0 - 1) = 0 := by linear_combination e00 - A 1 0 * hb
  have hd : A 1 1 * (A 1 1 - 1) = 0 := by linear_combination e11 - A 1 0 * hb
  rcases mul_eq_zero.mp ha with ha | ha
  ·rcases mul_eq_zero.mp hd with hd | hd
   ·left
    have h4 : ∀ i j,A i j = 0 := F2 ⟨F2 ⟨ha,hb⟩,F2 ⟨hc',hd⟩⟩
    exact Matrix.ext fun i j=>h4 i j
   ·right
    linear_combination ha + hd
  ·rcases mul_eq_zero.mp hd with hd | hd
   ·right
    linear_combination ha + hd
   ·exfalso
    rw [sub_eq_zero.mp ha,sub_eq_zero.mp hd,Complex.add_re,Complex.one_re] at h1
    linarith
 ·right
  refine mul_right_cancel₀ hb ?_
  linear_combination e01
private lemma t_ent (A : M2) : flipP A 0 0 = A 1 1 ∧ flipP A 0 1 = -A 0 1 ∧ flipP A 1 0 = -A 1 0 ∧ flipP A 1 1 = A 0 0 := by
 refine ⟨?_,?_,?_,?_⟩ <;> simp [flipP,trace_fin_two]
private lemma t_zero : flipP (0 : M2) = 0 := by
 simp [flipP]
private lemma t_one (A : M2) (h : A.trace = 1) : flipP A = 1 - A := by
 rw [flipP,h,one_smul]
private lemma t_proj (A : M2) (h : IsProj A) (h1 : A.trace.re ≤ 1) : IsProj (flipP A) := by
 rcases t_cases A h h1 with h0 | h0
 ·rw [h0,t_zero]
  exact ⟨Matrix.conjTranspose_zero,mul_zero _⟩
 ·rw [t_one A h0]
  refine ⟨?_,?_⟩
  ·rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,h.1]
  ·rw [sub_mul,one_mul,mul_sub,mul_one,h.2,sub_self,sub_zero]
private lemma t_trace (A : M2) : (flipP A).trace = A.trace := by
 obtain ⟨h0,-,-,h3⟩ := t_ent A
 rw [trace_fin_two,trace_fin_two,h0,h3,add_comm]
private lemma t_vec (A : M2) (h : IsProj A) (h1 : A.trace.re ≤ 1) (v : V2) (hv : A *ᵥ v = v) : flipP A *ᵥ v = 0 ∧ A *ᵥ trev v = 0 ∧ flipP A *ᵥ trev v = trev v := by
 rcases t_cases A h h1 with h0 | h0
 ·have hv0 : v = 0 := by rw [<- hv,h0,zero_mulVec]
  have ht0 : trev v = 0 := by
   rw [hv0]
   exact funext (F2 ⟨by
    show conj (0 : ℂ) = 0
    exact map_zero _,by
    show -conj (0 : ℂ) = 0
    rw [map_zero,neg_zero]⟩)
  rw [ht0,h0,t_zero]
  exact ⟨zero_mulVec _,zero_mulVec _,zero_mulVec _⟩
 ·have ht : A 0 0 + A 1 1 = 1 := by rw [<- h0,trace_fin_two]
  have v0 : A 0 0 * v 0 + A 0 1 * v 1 = v 0 := (t_mv A v 0).symm.trans (congrFun hv 0)
  have v1 : A 1 0 * v 0 + A 1 1 * v 1 = v 1 := (t_mv A v 1).symm.trans (congrFun hv 1)
  have w0 : conj (A 0 0 * v 0 + A 0 1 * v 1) = conj (v 0) := by rw [v0]
  have w1 : conj (A 1 0 * v 0 + A 1 1 * v 1) = conj (v 1) := by rw [v1]
  rw [map_add,map_mul,map_mul,t_cj A h,t_cj A h] at w0 w1
  have ht' : A *ᵥ trev v = 0 := by
   refine funext (F2 ⟨?_,?_⟩)
   ·rw [t_mv]
    show A 0 0 * conj (v 1) + A 0 1 * -conj (v 0) = 0
    linear_combination conj (v 1) * ht - w1
   ·rw [t_mv]
    show A 1 0 * conj (v 1) + A 1 1 * -conj (v 0) = 0
    linear_combination w0 - conj (v 0) * ht
  rw [t_one A h0]
  refine ⟨?_,ht',?_⟩
  ·rw [sub_mulVec,one_mulVec,hv,sub_self]
  ·rw [sub_mulVec,one_mulVec,ht',sub_zero]
private lemma t_pt (A : M2) (h : IsProj A) (h1 : A.trace.re ≤ 1) (g : V2) : ∑ a,‖(A *ᵥ g) a‖ ^ 2 + ∑ a,‖(flipP A *ᵥ g) a‖ ^ 2 ≤ ∑ a,‖g a‖ ^ 2 := by
 have h' := t_proj A h h1
 rcases t_cases A h h1 with h0 | h0
 ·rw [h0,t_zero]
  calc
   _ = (0 : ℝ) := by simp [zero_mulVec]
   _ ≤ _ := by positivity
 ·have ht : A 0 0 + A 1 1 = 1 := by rw [<- h0,trace_fin_two]
  obtain ⟨f0,f1,f2,f3⟩ := t_ent A
  have key : ((∑ a,‖(A *ᵥ g) a‖ ^ 2 + ∑ a,‖(flipP A *ᵥ g) a‖ ^ 2 : ℝ) : ℂ) = ((∑ a,‖g a‖ ^ 2 : ℝ) : ℂ) := by
   have hS : ((∑ a,‖g a‖ ^ 2 : ℝ) : ℂ) = ∑ a,conj (g a) * g a := by
    rw [Complex.ofReal_sum]
    exact SC fun a _=>(l_cj (g a)).symm
   rw [Complex.ofReal_add,<- l_form A h g,<- l_form (flipP A) h' g,hS]
   simp only [Fin.sum_univ_two,f0,f1,f2,f3]
   linear_combination (conj (g 0) * g 0 + conj (g 1) * g 1) * ht
  exact (Complex.ofReal_injective key).le
private lemma t_sign (A : M2) (a b : Fin 2) : signN A a b = A a b - flipP A a b := by
 have h : signN A = A - flipP A := by
  rw [signN,flipP,two_smul,sub_sub_eq_add_sub]
 rw [h,Matrix.sub_apply]
private lemma t_sq (A : M2) (h : IsProj A) (h1 : A.trace.re ≤ 1) : ∑ a,∑ b,‖signN A a b‖ ^ 2 = 2 * A.trace.re := by
 rcases t_cases A h h1 with h0 | h0
 ·rw [h0]
  simp [signN]
 ·have ht : A 0 0 + A 1 1 = 1 := by rw [<- h0,trace_fin_two]
  have e00 := t_mm A h.2 0 0
  obtain ⟨f0,f1,f2,f3⟩ := t_ent A
  have key : ((∑ a,∑ b,‖signN A a b‖ ^ 2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by
   rw [Complex.ofReal_ofNat]
   simp only [Fin.sum_univ_two,Complex.ofReal_add,<- l_cj,t_sign,f0,f1,f2,f3,map_sub,map_neg,t_cj A h]
   linear_combination (2 * (A 0 0 + A 1 1 + 1) - 8 * A 0 0) * ht + 8 * e00
  rw [h0,Complex.one_re,mul_one]
  exact Complex.ofReal_injective key
private lemma t_dot (u v : V2) : star (trev u) ⬝ᵥ trev v = conj (star u ⬝ᵥ v) := by
 have e1 : star (trev u) ⬝ᵥ trev v = conj (conj (u 1)) * conj (v 1) + conj (-conj (u 0)) * -conj (v 0) := Fin.sum_univ_two fun i=>star (trev u i) * trev v i
 have e2 : star u ⬝ᵥ v = conj (u 0) * v 0 + conj (u 1) * v 1 := Fin.sum_univ_two fun i=>star (u i) * v i
 rw [e1,e2]
 simp only [map_add,map_mul,map_neg,Complex.conj_conj]
 ring
private lemma t_frame (P : ZD -> M2) (hj : PR(P)) (ψ : Fin n -> ZD -> V2) (hψ : IsLatFrame P ψ) : IsLatFrame fP(P) fun j x=>trev (ψ j x) := by
 refine ⟨fun j=>F2 ⟨?_,?_⟩,fun i j=>?_,fun j x=>?_⟩
 ·refine (hψ.square_summable j 1).congr fun x=>?_
  show ‖ψ j x 1‖ ^ 2 = ‖conj (ψ j x 1)‖ ^ 2
  rw [Complex.norm_conj]
 ·refine (hψ.square_summable j 0).congr fun x=>?_
  show ‖ψ j x 0‖ ^ 2 = ‖-conj (ψ j x 0)‖ ^ 2
  rw [norm_neg,Complex.norm_conj]
 ·calc
   ∑' x,star (trev (ψ i x)) ⬝ᵥ trev (ψ j x) = ∑' x,conj (star (ψ i x) ⬝ᵥ ψ j x) := tsum_congr fun x=>t_dot _ _
   _ = conj (∑' x,star (ψ i x) ⬝ᵥ ψ j x) := (Complex.conj_tsum _).symm
   _ = conj (if i = j then 1 else 0) := by rw [hψ.orthonormal i j]
   _ = if i = j then 1 else 0 := by
     by_cases hij : i = j
     ·rw [ite_eq_left hij,map_one]
     ·rw [ite_eq_right hij,map_zero]
 ·exact (t_vec (P x) (hj x).1 (hj x).2 (ψ j x) (hψ.carried j x)).2.2
private lemma t_hat0 (f : ZD -> ℂ) (p : TD) : latHat (fun x=>conj (f x)) p = conj (latHat f (-p)) := by
 show ∑' x,mF (-x) p * conj (f x) = conj (∑' x,mF (-x) (-p) * f x)
 rw [Complex.conj_tsum]
 refine tsum_congr fun x=>?_
 rw [map_mul,l_negp,mFourier_neg (n := -x),Complex.conj_conj]
private lemma t_hat (φ : ZD -> V2) : latHatVec (fun x=>trev (φ x)) = trevHat (latHatVec φ) := by
 refine funext fun p=>funext (F2 ⟨?_,?_⟩)
 ·exact t_hat0 (fun x=>φ x 1) p
 ·show latHat (fun x=>-conj (φ x 0)) p = -conj (latHat (fun x=>φ x 0) (-p))
  rw [<- t_hat0 (fun x=>φ x 0) p]
  show ∑' x,mF (-x) p * -conj (φ x 0) = -(∑' x,mF (-x) p * conj (φ x 0))
  rw [<- tsum_neg]
  exact tsum_congr fun x=>mul_neg _ _
private lemma t_sum (P : ZD -> M2) (hj : PR(P)) (hP : L1(P)) (hP' : L2(P)) (f : TD -> V2) (hfm : Measurable f) (h1 : Integrable fun p=>∑ a,‖f p a‖) (h2 : Integrable fun p=>∑ a,‖f p a‖ ^ 2) : (FM(P,f)).re + (FM(fP(P),f)).re ≤ ∫ p,∑ a,‖f p a‖ ^ 2 := by
 have hm : ∀ a,Measurable fun p=>f p a := measurable_pi_iff.mp hfm
 have hf : ∀ a,Integrable fun p=>f p a := fun a=>h1.mono' (hm a).aestronglyMeasurable (of_forall fun p=>Finset.single_le_sum (f := fun a=>‖f p a‖) (fun _ _=>norm_nonneg _) (Finset.mem_univ a))
 have hf2 : ∀ a,Integrable fun p=>‖f p a‖ ^ 2 := fun a=>h2.mono' ((hm a).norm.pow_const 2).aestronglyMeasurable (of_forall fun p=>by
   rw [Real.norm_of_nonneg (by positivity)]
   exact Finset.single_le_sum (f := fun a=>‖f p a‖ ^ 2) (fun _ _=>by positivity) (Finset.mem_univ a))
 have hG : HasSum (fun x=>∑ a,‖ltG f x a‖ ^ 2) (∫ p,∑ a,‖f p a‖ ^ 2) := by
  rw [integral_finsetSum UU fun a _=>hf2 a]
  exact hasSum_sum fun a _=>t_planch (fun p=>f p a) (hm a) (hf2 a)
 exact hasSum_le (fun x=>t_pt (P x) (hj x).1 (hj x).2 (ltG f x))
  ((t_form P (fun x=>(hj x).1) hP f hf).add
   (t_form fP(P) (fun x=>t_proj _ (hj x).1 (hj x).2) hP' f hf)) hG
private lemma t_add (P : ZD -> M2) (hP : L1(P)) (hP' : L2(P)) : (latHatMat fun x=>signN (P x)) = fun k : TD=>latHatMat P k - latHatMat fP(P) k := by
 refine funext fun k=>Matrix.ext fun a b=>?_
 show ∑' x,mF (-x) k * signN (P x) a b = ∑' x,mF (-x) k * P x a b - ∑' x,mF (-x) k * flipP (P x) a b
 refine (tsum_congr fun x=>?_).trans
  (Summable.tsum_sub (l_summ EN(P,a,b) (hP a b) k)
   (l_summ (fun x=>flipP (P x) a b) (hP' a b) k))
 rw [t_sign,mul_sub]
private lemma t_plN (P : ZD -> M2) (hj : PR(P)) (hP : L1(P)) (hP' : L2(P)) : Integrable (pairZsq fun k : TD=>latHatMat P k - latHatMat fP(P) k) ∧ ∫ k : TD,pairZsq (fun k=>latHatMat P k - latHatMat fP(P) k) k = 2 * ∑' x,(P x).trace.re := by
 rw [<- t_add P hP hP']
 have hN : ∀ a b,Summable fun x=>‖signN (P x) a b‖ := fun a b=>Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
   (fun x=>by
    rw [t_sign]
    exact norm_sub_le _ _) ((hP a b).add (hP' a b))
 obtain ⟨h1,h2⟩ := t_zsq (fun x=>signN (P x)) hN
 refine ⟨h1,h2.trans ?_⟩
 rw [<- tsum_mul_left]
 exact tsum_congr fun x=>t_sq (P x) (hj x).1 (hj x).2
end Aux

/-- The kernels for `X = ℤ^d`. -/
theorem timeData_lattice (P : (Fin d → ℤ) → Matrix (Fin 2) (Fin 2) ℂ) (hproj : ∀ x, IsProj (P x) ∧ (P x).trace.re ≤ 1)
    (htr : Summable fun x => (P x).trace.re) (ψ : Fin n → (Fin d → ℤ) → Fin 2 → ℂ) (hψ : IsLatFrame P ψ) (W : TorMom d → ℝ)
    (hW : Measurable W) (hW0 : ∀ p, 0 ≤ W p) (hW1 : ∃ C, ∀ p, W p ≤ C) :
    TimeData (volume : Measure (TorMom d)) W (latHatMat P) (latHatMat fun x => flipP (P x)) (fun j => latHatVec (ψ j))
        (∑' x, (P x).trace.re) ∧
      (latHatMat fun x => signN (P x)) = fun k => latHatMat P k - latHatMat (fun x => flipP (P x)) k := by
 have hp : ∀ x, IsProj (P x) := fun x => (hproj x).1
 have hp' : ∀ x, IsProj (flipP (P x)) := fun x => t_proj _ (hproj x).1 (hproj x).2
 have htr' : Summable fun x => (flipP (P x)).trace.re := by
  simp only [t_trace]
  exact htr
 have hψ' := t_frame P hproj ψ hψ
 have hPa := t_l1 P hp htr
 have hPa' := t_l1 (fun x => flipP (P x)) hp' htr'
 have hψa := t_v1 P hp htr ψ hψ
 have hψa' := t_v1 (fun x => flipP (P x)) hp' htr' (fun j x => trev (ψ j x)) hψ'
 have hv := fun (j : Fin n) (x : Fin d → ℤ) => t_vec (P x) (hproj x).1 (hproj x).2 (ψ j x) (hψ.carried j x)
 have eV : ∑' x, (flipP (P x)).trace.re = ∑' x, (P x).trace.re := tsum_congr fun x => by rw [t_trace]
 have eT : (fun j => latHatVec fun x => trev (ψ j x)) = fun j => trevHat (latHatVec (ψ j)) :=
  funext fun j => t_hat (ψ j)
 have D' : HubbardTexture.PairData (volume : Measure (TorMom d)) W (latHatMat fun x => flipP (P x))
   (fun j => latHatVec fun x => trev (ψ j x)) (∑' x, (flipP (P x)).trace.re) :=
  HubbardTexture.pairData_lattice (fun x => flipP (P x)) hp' htr' (fun j x => trev (ψ j x)) hψ' W hW hW0 hW1
 rw [eT, eV] at D'
 refine ⟨⟨HubbardTexture.pairData_lattice P hp htr ψ hψ W hW hW0 hW1, D', ?_, ?_, ?_, ?_⟩, t_add P hPa hPa'⟩
 · exact fun j p a => t_cross (fun x => flipP (P x)) (ψ j) hPa' (hψa j) (fun x => (hv j x).1) p a
 · intro j p a
   have h := t_cross P (fun x => trev (ψ j x)) hPa (hψa' j) (fun x => (hv j x).2.1) p a
   rw [t_hat (ψ j)] at h
   exact h
 · exact fun f hfm h1 h2 => t_sum P hproj hPa hPa' f hfm h1 h2
 · exact t_plN P hproj hPa hPa'

end HubbardPlane
