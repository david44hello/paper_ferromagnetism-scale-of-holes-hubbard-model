-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Pair.TimeKernel
public import HubbardTexture.Pair.Continuum

/-! # The kernels for `ℝ^d` -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open MeasureTheory
open HubbardTexture (IsProj hatMat hatVec IsFrame)
open scoped ENNReal Matrix ComplexConjugate

variable {d n : ℕ}

section Aux
open HubbardTexture (hatC pairZsq)
open scoped FourierTransform SchwartzMap InnerProductSpace
variable {m : ℕ}
local notation "MD" => Mom d
local notation "M2" => Mom d × Mom d
local notation "mM" => momMeasure d
local notation "mV" => (volume : Measure (Mom d))
local notation "mP" => Measure.prod (momMeasure d) (momMeasure d)
local notation "LL" => Lp ℂ 2 (volume : Measure (Mom d))
local notation "MM" => Matrix (Fin m) (Fin m) ℂ
local notation "aA" => ae_of_all _
local notation "SC" => Finset.sum_congr rfl
local notation "iS" => integral_finsetSum _
local notation "IS" => integrable_finsetSum _
local notation "IU" => integrable_finsetSum Finset.univ
local notation "mT" => memLp_two_iff_integrable_sq_norm
local notation:max "ex(" p ", " x ")" => Complex.exp (Complex.I * ((inner ℝ p x : ℝ) : ℂ))
local notation:max "ey(" p ", " x ")" => Complex.exp (-(Complex.I * ((inner ℝ p x : ℝ) : ℂ)))
local notation "MC" => Mom d → ℂ
local notation "NC" => RCLike.norm_conj
local notation "cJ" => Complex.continuous_conj
local notation "MV" => Mom d → Fin m → ℂ
local notation "PM" => Mom d → Matrix (Fin m) (Fin m) ℂ
local notation "V2" => Fin 2 → ℂ
local notation "M2V" => Mom d → Fin 2 → ℂ
local notation "PT" => Mom d → Matrix (Fin 2) (Fin 2) ℂ
local notation "Tp" => (2 * Real.pi)
local notation "CA" => integral_congr_ae
local notation "JJ" => Complex.conj_conj
local notation "CK" => integral_const_mul
local notation "NN" => sq_nonneg
section Gen
variable {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
private lemma ic {f g : α -> ℂ} (h : ∀ x, f x = g x) : ∫ x, f x ∂μ = ∫ x, g x ∂μ := CA (aA h)
private lemma gc {f g : α -> ℂ} (hf : Integrable f μ) (h : ∀ x, f x = g x) : Integrable g μ := hf.congr (aA h)
private lemma bI [TopologicalSpace α] [OpensMeasurableSpace α] {b g : α -> ℂ} {c : ℝ} (hg : Integrable g μ)
  (hb : Continuous b) (h : ∀ x, ‖b x‖ <= c) : Integrable (fun x => b x * g x) μ :=
 hg.bdd_mul hb.aestronglyMeasurable (aA h)
private lemma Ib [TopologicalSpace α] [OpensMeasurableSpace α] {b g : α -> ℂ} {c : ℝ} (hg : Integrable g μ)
  (hb : Continuous b) (h : ∀ x, ‖b x‖ <= c) : Integrable (fun x => g x * b x) μ :=
 hg.mul_bdd hb.aestronglyMeasurable (aA h)
private lemma cI {g : α -> ℂ} (hg : Integrable g μ) : Integrable (fun x => conj (g x)) μ :=
 hg.mono ((cJ).comp_aestronglyMeasurable hg.1) (aA fun x => (NC (g x)).le)
private lemma cM {g : α -> ℂ} (hg : MemLp g 2 μ) : MemLp (fun x => conj (g x)) 2 μ :=
 hg.of_le ((cJ).comp_aestronglyMeasurable hg.aestronglyMeasurable) (aA fun x => (NC (g x)).le)
private lemma l2mul {u v : α -> ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : Integrable (fun x => u x * v x) μ := by
 have mu := hu.aestronglyMeasurable
 have mv := hv.aestronglyMeasurable
 refine (((mT mu).1 hu).add ((mT mv).1 hv)).mono' (mu.mul mv) (aA fun x => ?_)
 change ‖u x * v x‖ <= ‖u x‖ ^ 2 + ‖v x‖ ^ 2
 rw [norm_mul]
 nlinarith [NN (‖u x‖ - ‖v x‖), NN ‖u x‖, NN ‖v x‖]
end Gen
private lemma ep (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := Complex.norm_exp_I_mul_ofReal t
private lemma ec' (t : ℝ) : conj (Complex.exp (Complex.I * (t : ℂ))) = Complex.exp (-(Complex.I * (t : ℂ))) := by
 rw [<- Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
private lemma en (t : ℝ) : ‖Complex.exp (-(Complex.I * (t : ℂ)))‖ = 1 := by rw [<- ec', NC, ep]
private lemma ec (t : ℝ) : conj (Complex.exp (-(Complex.I * (t : ℂ)))) = Complex.exp (Complex.I * (t : ℂ)) := by
 rw [<- ec', JJ]
private lemma e1 (p q x : MD) : ey(p - q, x) = conj (ex(p, x)) * ex(q, x) := by
 rw [ec', <- Complex.exp_add, inner_sub_left, Complex.ofReal_sub]
 congr 1
 ring
variable {X : Type*} [TopologicalSpace X] {u v : X -> Mom d}
private lemma cE (hu : Continuous u) (hv : Continuous v) : Continuous fun z => ex(u z, v z) :=
 by
  have h : Continuous fun z => (inner ℝ (u z) (v z) : ℝ) := hu.inner hv
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp h))
private lemma cE' (hu : Continuous u) (hv : Continuous v) : Continuous fun z => ey(u z, v z) :=
 ((cJ).comp (cE hu hv)).congr fun _ => ec' _
private lemma tp : (0 : ℝ) < 2 * Real.pi := by positivity
private lemma sf (d : ℕ) : SFinite (momMeasure d) := by
 rw [momMeasure]
 infer_instance
private lemma emb (d : ℕ) : MeasurableEmbedding (fun p : Mom d => Tp⁻¹ • p) :=
 measurableEmbedding_const_smul₀ (inv_ne_zero tp.ne')
private lemma mp (d : ℕ) :
  MeasurePreserving (fun p : Mom d => Tp⁻¹ • p) (momMeasure d) (volume : Measure (Mom d)) := by
 have h := Measure.map_addHaar_smul (volume : Measure (Mom d)) (inv_ne_zero tp.ne')
 have hf : Module.finrank ℝ (Mom d) = d := finrank_euclideanSpace_fin
 have hm := (emb d).measurable
 have h0 : (0 : ℝ) < Tp ^ d := pow_pos tp d
 have hc : (Tp ^ d)⁻¹ * |((Tp⁻¹) ^ d)⁻¹| = 1 := by
  rw [inv_pow, inv_inv, abs_of_pos h0]
  exact inv_mul_cancel₀ h0.ne'
 refine ⟨hm, ?_⟩
 rw [momMeasure, Measure.map_smul _ hm.aemeasurable, h, hf, smul_smul,
  <- ENNReal.ofReal_mul (inv_nonneg.2 h0.le), hc, ENNReal.ofReal_one, one_smul]
private lemma hat_eq (f : MC) (p : MD) : hatC f p = 𝓕 f (Tp⁻¹ • p) := by
 rw [hatC, Real.fourier_eq']
 refine ic fun x => ?_
 have r : -2 * Real.pi * ⟪x, Tp⁻¹ • p⟫_ℝ = -⟪p, x⟫_ℝ := by
  rw [real_inner_smul_right, real_inner_comm x p]
  linear_combination (-⟪x, p⟫_ℝ) * mul_inv_cancel₀ tp.ne'
 rw [r, Complex.ofReal_neg, smul_eq_mul, neg_mul, mul_comm Complex.I]
private lemma db {μ : Measure MD} {k : MD -> MC} (h1 : ∀ x p, ‖k x p‖ = 1) (u : MC) (x : MD) :
  ‖∫ p, k x p * u p ∂μ‖ <= ∫ p, ‖u p‖ ∂μ := by
 have h : ∀ p, ‖k x p * u p‖ = ‖u p‖ := fun p => by rw [norm_mul, h1, one_mul]
 exact (norm_integral_le_integral_norm _).trans (CA (aA h)).le
private lemma hat_le (f : MC) (p : MD) : ‖hatC f p‖ <= ∫ x, ‖f x‖ :=
 db (k := fun p x => ey(p, x)) (fun _ _ => en _) f p
private lemma F_cont {f : MC} (hf : Integrable f) : Continuous (𝓕 f) :=
 VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf
private lemma hat_cont {f : MC} (hf : Integrable f) : Continuous (hatC f) :=
 ((F_cont hf).comp (continuous_const_smul Tp⁻¹)).congr fun p => (hat_eq f p).symm
private def invC (u : MC) (x : MD) : ℂ := ∫ p, ex(p, x) * u p ∂mM
private def invV (u : MV) (x : MD) (a : Fin m) : ℂ := invC (fun p => u p a) x
private lemma inv_le (u : MC) (x : MD) : ‖invC u x‖ <= ∫ p, ‖u p‖ ∂mM :=
 db (k := fun x p => ex(p, x)) (fun _ _ => ep _) u x
private def cc (d : ℕ) : ℝ := (Tp ^ d)⁻¹
private lemma cc_pos (d : ℕ) : 0 < cc d := inv_pos.2 (pow_pos tp d)
private lemma mm_eq (d : ℕ) : momMeasure d = ENNReal.ofReal (cc d) • (volume : Measure (Mom d)) := rfl
private lemma mI {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : MD -> E) :
  ∫ p, f p ∂mM = cc d • ∫ p, f p := by rw [mm_eq, integral_smul_measure, ENNReal.toReal_ofReal (cc_pos d).le]
private lemma inv_eq (u : MC) (x : MD) : invC u x = (cc d : ℂ) * conj (hatC (fun p => conj (u p)) x) := by
 rw [invC, mI, Complex.real_smul]
 unfold hatC
 rw [<- integral_conj]
 refine congrArg _ (ic fun p => ?_)
 rw [map_mul, ec, JJ, real_inner_comm]
private lemma toV {E : Type*} [NormedAddCommGroup E] {u : MD -> E} (h : Integrable u mM) : Integrable u :=
 (integrable_smul_measure (ENNReal.ofReal_pos.2 (cc_pos d)).ne' ENNReal.ofReal_ne_top).1 h
private lemma inv_cont {u : MC} (hu : Integrable u mM) : Continuous (invC u) :=
 (continuous_const.mul ((cJ).comp (hat_cont (cI (toV hu))))).congr fun x => (inv_eq u x).symm
private lemma fourier_ae {f : MC} (h1 : Integrable f) (h2 : MemLp f 2) :
  ∀ᵐ x, (𝓕 (h2.toLp f) : LL) x = 𝓕 f x := by
 refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
  (F_cont h1).locallyIntegrable fun g hg hs => ?_
 have hs' : HasCompactSupport (fun x => ((g x : ℝ) : ℂ)) :=
  hs.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
 let φ : 𝓢(MD, ℂ) := hs'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
 have hφ : ∀ x, φ x = ((g x : ℝ) : ℂ) := fun x => rfl
 have h : ∫ x, (𝓕 φ : 𝓢(MD, ℂ)) x • (h2.toLp f) x = ∫ x, φ x • (𝓕 (h2.toLp f) : LL) x := by
  have := DFunLike.congr_fun (Lp.fourier_toTemperedDistribution_eq (h2.toLp f)) φ
  rwa [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
   Lp.toTemperedDistribution_apply] at this
 have s := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := mV) (ν := mV) (L := innerₗ MD)
  Real.continuous_fourierChar continuous_inner φ.integrable h1
 rw [flip_innerₗ] at s
 have e : ∀ x, (𝓕 φ : 𝓢(MD, ℂ)) x = 𝓕 (φ : MC) x := fun x => congrFun (SchwartzMap.fourier_coe φ) x
 calc ∫ x, g x • (𝓕 (h2.toLp f) : LL) x
     = ∫ x, φ x • (𝓕 (h2.toLp f) : LL) x := ic fun x => by rw [hφ, Complex.real_smul, smul_eq_mul]
   _ = ∫ x, (𝓕 φ : 𝓢(MD, ℂ)) x • (h2.toLp f) x := h.symm
   _ = ∫ x, 𝓕 (φ : MC) x • f x := by
      refine CA ?_
      filter_upwards [h2.coeFn_toLp] with x hx
      rw [hx, e]
   _ = ∫ x, φ x • 𝓕 f x := s
   _ = ∫ x, g x • 𝓕 f x := ic fun x => by rw [hφ, Complex.real_smul, smul_eq_mul]
private lemma parsC {f g : MC} (f1 : Integrable f) (f2 : MemLp f 2) (g1 : Integrable g) (g2 : MemLp g 2) :
  Integrable (fun p => conj (hatC f p) * hatC g p) mM ∧
   ∫ p, conj (hatC f p) * hatC g p ∂mM = ∫ x, conj (f x) * g x := by
 have F := fourier_ae f1 f2
 have G := fourier_ae g1 g2
 have F2 : MemLp (𝓕 f) 2 mV := (Lp.memLp (𝓕 (f2.toLp f) : LL)).ae_eq F
 have G2 : MemLp (𝓕 g) 2 mV := (Lp.memLp (𝓕 (g2.toLp g) : LL)).ae_eq G
 have h1 := l2mul (cM F2) G2
 have h2 : ∫ ξ, conj (𝓕 f ξ) * 𝓕 g ξ = ∫ x, conj (f x) * g x := by
  have h := Lp.inner_fourier_eq (f2.toLp f) (g2.toLp g)
  rw [L2.inner_def, L2.inner_def] at h
  refine Eq.trans (CA ?_) (h.trans (CA ?_))
  · filter_upwards [F, G] with ξ u v
    rw [u, v, RCLike.inner_apply']
  · filter_upwards [f2.coeFn_toLp, g2.coeFn_toLp] with ξ u v
    rw [u, v, RCLike.inner_apply']
 have e : ∀ p, (fun ξ => conj (𝓕 f ξ) * 𝓕 g ξ) (Tp⁻¹ • p) = conj (hatC f p) * hatC g p := fun p => by
  rw [hat_eq f p, hat_eq g p]
 exact ⟨gc (((mp d).integrable_comp_emb (emb d)).2 h1) e,
  (ic e).symm.trans (((mp d).integral_comp (emb d) _).trans h2)⟩
private lemma nsq {g : MC} (g1 : Integrable g) (g2 : MemLp g 2) :
  Integrable (fun p => ‖hatC g p‖ ^ 2) mM ∧ ∫ p, ‖hatC g p‖ ^ 2 ∂mM = ∫ x, ‖g x‖ ^ 2 := by
 obtain ⟨h1, h2⟩ := parsC g1 g2 g1 g2
 have e : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by rw [Complex.conj_mul', Complex.ofReal_pow]
 have e' : ∀ p, ‖conj (hatC g p) * hatC g p‖ = ‖hatC g p‖ ^ 2 := fun p => by rw [norm_mul, NC, sq]
 refine ⟨h1.norm.congr (aA e'), Complex.ofReal_injective ?_⟩
 rw [<- integral_complex_ofReal, <- integral_complex_ofReal]
 exact (ic fun p => (e _).symm).trans (h2.trans (ic fun x => e _))
private lemma triple {K u v : MC} (hK : Integrable K) (hu : Integrable u mM) (hv : Integrable v mM) :
  Integrable (fun z : M2 => conj (u z.1) * hatC K (z.1 - z.2) * v z.2) mP ∧
  ∫ z : M2, conj (u z.1) * hatC K (z.1 - z.2) * v z.2 ∂mP = ∫ x, conj (invC u x) * K x * invC v x := by
 haveI := sf d
 have huv : Integrable (fun z : M2 => conj (u z.1) * v z.2) mP := (cI hu).mul_prod hv
 constructor
 · refine gc (bI (b := fun z : M2 => hatC K (z.1 - z.2)) huv
    ((hat_cont hK).comp (continuous_fst.sub continuous_snd)) fun z => hat_le K _) fun z => ?_
   ring
 have h0 : Integrable (fun y : M2 × MD => ey(y.1.1 - y.1.2, y.2) * ((conj (u y.1.1) * v y.1.2) * K y.2))
   (Measure.prod mP mV) :=
  bI (huv.mul_prod hK) (cE' ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst))
   continuous_snd) fun y => (en _).le
 have hI : Integrable (Function.uncurry fun (z : M2) (x : MD) =>
   conj (u z.1) * (ey(z.1 - z.2, x) * K x) * v z.2) (Measure.prod mP mV) := by
  refine gc h0 fun y => ?_
  change _ = conj (u y.1.1) * (ey(y.1.1 - y.1.2, y.2) * K y.2) * v y.1.2
  ring
 refine Eq.trans (ic fun z => ?_) ((integral_integral_swap hI).trans (ic fun x => ?_))
 · rw [hatC, <- CK, <- integral_mul_const]
 have e : ∀ z : M2, conj (u z.1) * (ey(z.1 - z.2, x) * K x) * v z.2 =
   K x * (conj (ex(z.1, x) * u z.1) * (ex(z.2, x) * v z.2)) := fun z => by
  rw [e1, map_mul]
  ring
 rw [ic e, CK, integral_prod_mul (fun p : MD => conj (ex(p, x) * u p))
  (fun p : MD => ex(p, x) * v p), integral_conj]
 change K x * (conj (invC u x) * invC v x) = _
 ring
private lemma rep {K g : MC} (K1 : Integrable K) (K2 : MemLp K 2) (g1 : Integrable g) (g2 : MemLp g 2)
  (p : MD) : Integrable (fun q => hatC K (p - q) * hatC g q) mM ∧
  ∫ q, hatC K (p - q) * hatC g q ∂mM = ∫ x, ey(p, x) * (K x * g x) := by
 have h1 : Integrable (fun x => conj (ey(p, x) * K x)) :=
  cI (bI K1 (cE' continuous_const continuous_id) fun x => (en _).le)
 have hn : ∀ x, ‖conj (ey(p, x) * K x)‖ <= ‖K x‖ := fun x => by rw [NC, norm_mul, en, one_mul]
 have h2 : MemLp (fun x => conj (ey(p, x) * K x)) 2 := K2.of_le h1.1 (aA hn)
 have e : ∀ q, conj (hatC (fun x => conj (ey(p, x) * K x)) q) * hatC g q = hatC K (p - q) * hatC g q := fun q => by
  congr 1
  unfold hatC
  rw [<- integral_conj]
  refine ic fun x => ?_
  rw [e1 p q x]
  simp only [map_mul, ec, ec', JJ]
  ring
 obtain ⟨a, b⟩ := parsC h1 h2 g1 g2
 refine ⟨gc a e, (ic e).symm.trans (b.trans (ic fun x => ?_))⟩
 rw [JJ, mul_assoc]
private lemma sle {f : Fin m -> ℝ} (h : ∀ i, 0 <= f i) (a : Fin m) : f a <= ∑ i, f i :=
 Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ a)
private lemma pr_conj {A : MM} (h : IsProj A) (a b : Fin m) : conj (A a b) = A b a := congrFun (congrFun h.1 b) a
private lemma pr_sum {A : MM} (h : IsProj A) : ∑ a, ∑ b, ‖A a b‖ ^ 2 = A.trace.re := by
 have h1 : (A * A).trace = ∑ a, ∑ b, A a b * A b a := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
 rw [h.2] at h1
 rw [h1, Complex.re_sum]
 refine SC fun a _ => ?_
 rw [Complex.re_sum]
 refine SC fun b _ => ?_
 rw [<- pr_conj h a b, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
private lemma pr_row {A : MM} (h : IsProj A) (a : Fin m) : ∑ c, ‖A a c‖ ^ 2 <= A.trace.re := by
 rw [<- pr_sum h]
 exact sle (f := fun a => ∑ c, ‖A a c‖ ^ 2) (fun i => Finset.sum_nonneg fun j _ => NN _) a
private lemma dot2 (u v : Fin m -> ℂ) (A : MM) : star u ⬝ᵥ A *ᵥ v = ∑ a, ∑ b, conj (u a) * A a b * v b := by
 change ∑ a, conj (u a) * ∑ b, A a b * v b = _
 refine SC fun a _ => ?_
 rw [Finset.mul_sum]
 exact SC fun b _ => (mul_assoc _ _ _).symm
local notation "M22" => Matrix (Fin 2) (Fin 2) ℂ
local notation:max "fl(" P ")" => fun x => flipP (P x)
local notation "TF" => Matrix.trace_fin_two
local notation "Su" => Fin.sum_univ_two
local notation:max "qf(" A ", " u ")" => star u ⬝ᵥ A *ᵥ u
private lemma F2 {p : Fin 2 → Prop} (h : p 0 ∧ p 1) : ∀ i, p i := Fin.forall_fin_two.2 h
private def EI (P : PM) : Prop := ∀ a b, Integrable (fun x => P x a b) ∧ MemLp (fun x => P x a b) 2
private def VI (φ : MV) : Prop := ∀ a, Integrable (fun x => φ x a) ∧ MemLp (fun x => φ x a) 2
private lemma trev_0 (v : V2) : trev v 0 = conj (v 1) := rfl
private lemma trev_1 (v : V2) : trev v 1 = -conj (v 0) := rfl
private lemma f00 (A : M22) : flipP A 0 0 = A 1 1 := by simp [flipP, Matrix.trace_fin_two]
private lemma f01 (A : M22) : flipP A 0 1 = -A 0 1 := by simp [flipP, Matrix.one_apply]
private lemma f10 (A : M22) : flipP A 1 0 = -A 1 0 := by simp [flipP, Matrix.one_apply]
private lemma f11 (A : M22) : flipP A 1 1 = A 0 0 := by simp [flipP, Matrix.trace_fin_two]
private lemma mv2 (A : M22) (v : V2) (i : Fin 2) : (A *ᵥ v) i = A i 0 * v 0 + A i 1 * v 1 := by
 change ∑ j, A i j * v j = _
 rw [Su]
private lemma dotE (u v : V2) : star u ⬝ᵥ v = conj (u 0) * v 0 + conj (u 1) * v 1 := by
 change ∑ a, conj (u a) * v a = _
 rw [Su]
private lemma sq2 {A : M22} (h : IsProj A) (i j : Fin 2) : A i 0 * A 0 j + A i 1 * A 1 j = A i j := by
 have e := congrFun (congrFun h.2 i) j
 rwa [Matrix.mul_apply, Su] at e
private lemma flip_flip (A : M22) : flipP (flipP A) = A := by
 refine Matrix.ext (F2 ⟨F2 ⟨?_, ?_⟩, F2 ⟨?_, ?_⟩⟩)
 · rw [f00, f11]
 · rw [f01, f01, neg_neg]
 · rw [f10, f10, neg_neg]
 · rw [f11, f00]
private lemma flip_trace (A : M22) : (flipP A).trace = A.trace := by
 rw [TF, TF, f00, f11, add_comm]
private lemma flip_proj {A : M22} (h : IsProj A) : IsProj (flipP A) := by
 refine ⟨by rw [flipP, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, <- Matrix.trace_conjTranspose,
  Matrix.conjTranspose_one, h.1], Matrix.ext (F2 ⟨F2 ⟨?_, ?_⟩, F2 ⟨?_, ?_⟩⟩)⟩
 all_goals (rw [Matrix.mul_apply, Su]; simp only [f00, f01, f10, f11])
 · linear_combination sq2 h 1 1
 · linear_combination -(sq2 h 0 1)
 · linear_combination -(sq2 h 1 0)
 · linear_combination sq2 h 0 0
private lemma trev_mul {A : M22} (h : IsProj A) (v : V2) : trev (A *ᵥ v) = flipP A *ᵥ trev v := by
 refine funext (F2 ⟨?_, ?_⟩)
 · rw [trev_0, mv2, mv2, trev_0, trev_1, f00, f01, map_add, map_mul, map_mul, pr_conj h, pr_conj h]
   ring
 · rw [trev_1, mv2, mv2, trev_0, trev_1, f10, f11, map_add, map_mul, map_mul, pr_conj h, pr_conj h]
   ring
private lemma star_trev (u v : V2) : star (trev u) ⬝ᵥ trev v = conj (star u ⬝ᵥ v) := by
 rw [dotE, dotE, trev_0, trev_0, trev_1, trev_1]
 simp only [map_add, map_mul, map_neg, JJ]
 ring
private lemma sum_form (A : M22) (v : V2) :
  qf(A, v) + qf(flipP A, v) = A.trace * ((‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
 rw [dotE, dotE, mv2, mv2, mv2, mv2, f00, f01, f10, f11, TF, Complex.ofReal_add,
  Complex.ofReal_pow, Complex.ofReal_pow, <- Complex.conj_mul', <- Complex.conj_mul']
 ring
private lemma sign_eq (A : M22) : signN A = A - flipP A := by
 unfold signN flipP
 rw [two_smul]
 abel
section
variable {A : M22} (h : IsProj A) (ht : A.trace.re <= 1)
include h ht
private lemma det0 : A 0 0 * A 1 1 = A 0 1 * A 1 0 := by
 have z : A 0 1 * (1 - (A 0 0 + A 1 1)) = 0 := by linear_combination -(sq2 h 0 1)
 rcases mul_eq_zero.1 z with hb | hs
 · have ha : A 0 0 * (A 0 0 - 1) = 0 := by linear_combination sq2 h 0 0 - A 1 0 * hb
   have he : A 1 1 * (A 1 1 - 1) = 0 := by linear_combination sq2 h 1 1 - A 1 0 * hb
   rcases mul_eq_zero.1 ha with a0 | a1
   · rw [a0, hb, zero_mul, zero_mul]
   · rcases mul_eq_zero.1 he with b0 | b1
     · rw [b0, hb, mul_zero, zero_mul]
     · exfalso
       rw [TF, sub_eq_zero.1 a1, sub_eq_zero.1 b1, Complex.add_re, Complex.one_re] at ht
       norm_num at ht
 · linear_combination (-(A 0 0)) * hs - sq2 h 0 0
private lemma flip_kill {v : V2} (hv : A *ᵥ v = v) : flipP A *ᵥ v = 0 := by
 have v0 := congrFun hv 0
 have v1 := congrFun hv 1
 rw [mv2] at v0 v1
 refine funext (F2 ⟨?_, ?_⟩)
 · change (flipP A *ᵥ v) 0 = (0 : ℂ)
   rw [mv2, f00, f01]
   linear_combination (-(A 1 1)) * v0 + A 0 1 * v1 + v 0 * det0 h ht
 · change (flipP A *ᵥ v) 1 = (0 : ℂ)
   rw [mv2, f10, f11]
   linear_combination (-(A 0 0)) * v1 + A 1 0 * v0 + v 1 * det0 h ht
private lemma kill_trev {v : V2} (hv : A *ᵥ v = v) : A *ᵥ trev v = 0 := by
 have hw : flipP A *ᵥ trev v = trev v := by rw [<- trev_mul h, hv]
 have k := flip_kill (flip_proj h) (by rw [flip_trace]; exact ht) hw
 rwa [flip_flip] at k
private lemma sign_sq : 2 * A.trace.re = ∑ a, ∑ b, ‖signN A a b‖ ^ 2 := by
 have q : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := fun z => by rw [Complex.conj_mul', Complex.ofReal_pow]
 have key : ((∑ a, ∑ b, ‖signN A a b‖ ^ 2 : ℝ) : ℂ) = A.trace + A.trace := by
  rw [Su, Su, Su, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_add, q, q, q, q, sign_eq, TF]
  simp only [Matrix.sub_apply, f00, f01, f10, f11, map_sub, map_neg, pr_conj h]
  linear_combination 2 * sq2 h 0 0 + 2 * sq2 h 1 1 - 4 * det0 h ht
 have k := congrArg Complex.re key
 rw [Complex.ofReal_re, Complex.add_re] at k
 rw [k, two_mul]
end
private lemma hatC_conj (f : MC) (p : MD) : hatC (fun x => conj (f x)) p = conj (hatC f (-p)) := by
 unfold hatC
 rw [<- integral_conj]
 refine ic fun x => ?_
 rw [inner_neg_left, map_mul, ec, Complex.ofReal_neg, mul_neg]
private lemma hatC_neg (f : MC) (p : MD) : hatC (fun x => -f x) p = -hatC f p := by
 unfold hatC
 rw [<- integral_neg]
 exact ic fun x => mul_neg _ _
private lemma hatC_sub {f g : MC} (hf : Integrable f) (hg : Integrable g) (p : MD) :
  hatC (fun x => f x - g x) p = hatC f p - hatC g p := by
 have c : Continuous fun x : MD => ey(p, x) := cE' continuous_const continuous_id
 unfold hatC
 rw [<- integral_sub (bI hf c fun x => (en _).le) (bI hg c fun x => (en _).le)]
 exact ic fun x => mul_sub _ _ _
private lemma hat_trev (φ : M2V) : hatVec (fun x => trev (φ x)) = trevHat (hatVec φ) := by
 refine funext fun p => funext (F2 ⟨?_, ?_⟩)
 · exact hatC_conj (fun x => φ x 1) p
 · change hatC (fun x => -conj (φ x 0)) p = -conj (hatC (fun x => φ x 0) (-p))
   rw [<- hatC_conj (fun x => φ x 0) p]
   exact hatC_neg (fun x => conj (φ x 0)) p
private lemma entI {P : PM} (hP : Measurable P) (hproj : ∀ x, IsProj (P x))
  (htr : Integrable fun x => (P x).trace.re) : EI P := by
 have Pm : ∀ a b, Measurable fun x => P x a b := fun a b => hP.eval_matrix
 have P2 : ∀ a b, MemLp (fun x => P x a b) 2 := fun a b => (mT (Pm a b).aestronglyMeasurable).2 (htr.mono' ((Pm a b).norm.pow_const 2).aestronglyMeasurable
  (aA fun x => by
   rw [Real.norm_of_nonneg (NN _)]
   exact (sle (f := fun c => ‖P x a c‖ ^ 2) (fun i => NN _) b).trans (pr_row (hproj x) a)))
 refine fun a b => ⟨(IU fun c _ => l2mul (P2 a c) (P2 c b)).congr (aA fun x => ?_), P2 a b⟩
 exact congrFun (congrFun (hproj x).2 a) b
private lemma frI {P : PM} (h : EI P) {ψ : Fin n -> MV} (hψ : IsFrame P ψ) (j : Fin n) :
  VI (ψ j) := fun a => by
 have ψ2 : ∀ a, MemLp (fun x => ψ j x a) 2 := fun a =>
  (mT ((measurable_pi_apply a).comp (hψ.measurable j)).aestronglyMeasurable).2 (hψ.square_integrable j a)
 refine ⟨(IU fun b _ => l2mul (h a b).2 (ψ2 b)).congr ?_, ψ2 a⟩
 filter_upwards [hψ.carried j] with x hx
 exact congrFun hx a
private lemma flip_meas {P : PT} (hP : Measurable P) : Measurable fl(P) := by
 have Pm : ∀ a b, Measurable fun x => P x a b := fun a b => hP.eval_matrix
 have h : Measurable (fun (x : MD) (a b : Fin 2) => flipP (P x) a b) := by
  have H : ∀ a b, Measurable fun x => flipP (P x) a b := by
   refine F2 ⟨F2 ⟨?_, ?_⟩, F2 ⟨?_, ?_⟩⟩
   all_goals simp only [f00, f01, f10, f11]
   exacts [Pm 1 1, (Pm 0 1).neg, (Pm 1 0).neg, Pm 0 0]
  exact measurable_pi_iff.2 fun a => measurable_pi_iff.2 (H a)
 exact h
private lemma flip_frame {P : PT} (hproj : ∀ x, IsProj (P x)) {ψ : Fin n -> M2V}
  (hψ : IsFrame P ψ) : IsFrame fl(P) (fun j x => trev (ψ j x)) := by
 have pm : ∀ j a, Measurable fun x => ψ j x a := fun j a => (measurable_pi_apply a).comp (hψ.measurable j)
 refine ⟨fun j => ?_, fun j => ?_, fun i j => ?_, fun j => ?_, fun j k => ?_⟩
 · have h0 : Measurable fun x => conj (ψ j x 1) := (cJ).measurable.comp (pm j 1)
   have h1 : Measurable fun x => -conj (ψ j x 0) := ((cJ).measurable.comp (pm j 0)).neg
   exact measurable_pi_iff.2 (F2 ⟨h0, h1⟩)
 · refine F2 ⟨(hψ.square_integrable j 1).congr (aA fun x => ?_), (hψ.square_integrable j 0).congr (aA fun x => ?_)⟩
   · change ‖ψ j x 1‖ ^ 2 = ‖conj (ψ j x 1)‖ ^ 2
     rw [NC]
   · change ‖ψ j x 0‖ ^ 2 = ‖-conj (ψ j x 0)‖ ^ 2
     rw [norm_neg, NC]
 · refine (ic fun x => star_trev (ψ i x) (ψ j x)).trans ?_
   rw [integral_conj, hψ.orthonormal i j]
   split_ifs
   · exact map_one _
   · exact map_zero _
 · filter_upwards [hψ.carried j] with x hx
   exact (trev_mul (hproj x) (ψ j x)).symm.trans (congrArg trev hx)
 · obtain ⟨C, hC⟩ := hψ.decay j k
   refine ⟨C, fun p => ?_⟩
   have h0 := hC (-p) 0
   have h1 := hC (-p) 1
   rw [norm_neg p] at h0 h1
   rw [hat_trev]
   refine F2 ⟨?_, ?_⟩
   · change (1 + ‖p‖) ^ k * ‖conj (hatVec (ψ j) (-p) 1)‖ <= C
     rw [NC]
     exact h1
   · change (1 + ‖p‖) ^ k * ‖-conj (hatVec (ψ j) (-p) 0)‖ <= C
     rw [norm_neg, NC]
     exact h0
private lemma conv0 {Q : PM} {φ : MV} (hQ : EI Q) (hφ : VI φ)
  (hz : ∀ᵐ x, Q x *ᵥ φ x = 0) (p : MD) (a : Fin m) :
  ∫ q, (hatMat Q (p - q) *ᵥ hatVec φ q) a ∂mM = 0 := by
 have R := fun b => rep (hQ a b).1 (hQ a b).2 (hφ b).1 (hφ b).2 p
 have J : ∀ b, Integrable fun x => ey(p, x) * (Q x a b * φ x b) := fun b =>
  bI (l2mul (hQ a b).2 (hφ b).2) (cE' continuous_const continuous_id) fun x => (en _).le
 change ∫ q, ∑ b, hatC (fun x => Q x a b) (p - q) * hatC (fun x => φ x b) q ∂mM = 0
 rw [iS fun b _ => (R b).1, SC fun b _ => (R b).2, <- iS fun b _ => J b]
 refine integral_eq_zero_of_ae ?_
 filter_upwards [hz] with x hx
 have e : ∑ b, Q x a b * φ x b = 0 := congrFun hx a
 change ∑ b, ey(p, x) * (Q x a b * φ x b) = 0
 rw [<- Finset.mul_sum, e, mul_zero]
private lemma formT {P : PM} (hP : EI P) {f : MV}
  (g1 : ∀ a, Integrable (fun p => f p a) mM) :
  Integrable (fun x => qf(P x, invV f x)) ∧
   ∫ z : M2, star (f z.1) ⬝ᵥ hatMat P (z.1 - z.2) *ᵥ f z.2 ∂mP = ∫ x, qf(P x, invV f x) := by
 have k1 : ∀ a b, Integrable fun x => conj (invV f x a) * P x a b * invV f x b := fun a b =>
  Ib (bI (hP a b).1 ((cJ).comp (inv_cont (g1 a)))
   fun x => (NC _).le.trans (inv_le _ x)) (inv_cont (g1 b)) (inv_le _)
 have D2 := fun x => dot2 (invV f x) (invV f x) (P x)
 refine ⟨gc (IU fun a _ => IU fun b _ => k1 a b) fun x => (D2 x).symm, ?_⟩
 have t := fun a b => triple (hP a b).1 (g1 a) (g1 b)
 have h : ∀ z : M2, star (f z.1) ⬝ᵥ hatMat P (z.1 - z.2) *ᵥ f z.2 =
   ∑ a, ∑ b, conj (f z.1 a) * hatC (fun x => P x a b) (z.1 - z.2) * f z.2 b := fun z => dot2 _ _ _
 refine ((ic h).trans ?_).trans (ic fun x => (D2 x).symm)
 rw [iS fun a _ => IS fun b _ => (t a b).1, iS fun a _ => IS fun b _ => k1 a b]
 refine SC fun a _ => ?_
 rw [iS fun b _ => (t a b).1, iS fun b _ => k1 a b]
 exact SC fun b _ => (t a b).2
private lemma invL2 {u : MC} (u1 : Integrable u mM) (u2 : Integrable (fun p => ‖u p‖ ^ 2) mM) :
  Integrable (fun x => ‖invC u x‖ ^ 2) ∧ ∫ x, ‖invC u x‖ ^ 2 = ∫ p, ‖u p‖ ^ 2 ∂mM := by
 have w1 := toV u1
 obtain ⟨I, E⟩ := nsq (cI w1) (cM ((mT w1.1).2 (toV u2)))
 rw [mI, smul_eq_mul] at E
 have E' : ∫ p, ‖conj (u p)‖ ^ 2 = ∫ p, ‖u p‖ ^ 2 := CA (aA fun p => by
  change ‖conj (u p)‖ ^ 2 = ‖u p‖ ^ 2
  rw [NC])
 have e : ∀ x, cc d ^ 2 * ‖hatC (fun p => conj (u p)) x‖ ^ 2 = ‖invC u x‖ ^ 2 := fun x => by
  rw [inv_eq, norm_mul, NC, mul_pow, Complex.norm_real, Real.norm_of_nonneg (cc_pos d).le]
 refine ⟨((toV I).const_mul (cc d ^ 2)).congr (aA e), ?_⟩
 rw [mI, smul_eq_mul, <- E', <- E]
 refine (CA (aA e)).symm.trans ?_
 rw [CK]
 ring
private lemma re_le {A B : MC} {S : MD -> ℝ} (iA : Integrable A) (iB : Integrable B) (hS : Integrable S)
  (h : ∀ x, (A x + B x).re <= S x) : (∫ x, A x).re + (∫ x, B x).re <= ∫ x, S x := by
 have I : Integrable fun x => A x + B x := iA.add iB
 have R : ∫ x, (A x + B x).re = (∫ x, (A x + B x)).re := integral_re (𝕜 := ℂ) I
 have J : Integrable fun x => (A x + B x).re := I.re
 rw [<- Complex.add_re, <- integral_add iA iB, <- R]
 exact integral_mono J hS h
private lemma sum_le_aux {P : PT} (hP : EI P) (hQ : EI fl(P))
  (ht : ∀ x, (P x).trace.re <= 1) (f : M2V)
  (fm : Measurable f) (f1 : Integrable (fun p => ∑ a, ‖f p a‖) mM)
  (f2 : Integrable (fun p => ∑ a, ‖f p a‖ ^ 2) mM) :
  (∫ z : M2, star (f z.1) ⬝ᵥ hatMat P (z.1 - z.2) *ᵥ f z.2 ∂mP).re +
   (∫ z : M2, star (f z.1) ⬝ᵥ hatMat fl(P) (z.1 - z.2) *ᵥ f z.2 ∂mP).re <=
    ∫ p, ∑ a, ‖f p a‖ ^ 2 ∂mM := by
 have ma : ∀ a, Measurable fun p => f p a := fun a => (measurable_pi_apply a).comp fm
 have g1 : ∀ a, Integrable (fun p => f p a) mM := fun a =>
  f1.mono' (ma a).aestronglyMeasurable (aA fun p => sle (f := fun a => ‖f p a‖) (fun i => norm_nonneg _) a)
 have g2 : ∀ a, Integrable (fun p => ‖f p a‖ ^ 2) mM := fun a =>
  f2.mono' ((ma a).norm.pow_const 2).aestronglyMeasurable (aA fun p => by
   rw [Real.norm_of_nonneg (NN _)]
   exact sle (f := fun a => ‖f p a‖ ^ 2) (fun i => NN _) a)
 obtain ⟨i1, t1⟩ := formT hP g1
 obtain ⟨i2, t2⟩ := formT hQ g1
 have H := fun a => invL2 (g1 a) (g2 a)
 have S : ∫ x, ∑ a, ‖invC (fun p => f p a) x‖ ^ 2 = ∫ p, ∑ a, ‖f p a‖ ^ 2 ∂mM := by
  rw [iS fun a _ => (H a).1, iS fun a _ => g2 a]
  exact SC fun a _ => (H a).2
 rw [t1, t2, <- S]
 refine re_le i1 i2 (IU fun a _ => (H a).1) fun x => ?_
 change (qf(P x, invV f x) + qf(flipP (P x), invV f x)).re <= ∑ a, ‖invV f x a‖ ^ 2
 rw [sum_form, Complex.re_mul_ofReal, Su]
 exact mul_le_of_le_one_left (add_nonneg (NN _) (NN _)) (ht x)
private lemma planch {N : PM} (hN : EI N) :
  Integrable (pairZsq (hatMat N)) mM ∧ ∫ k, pairZsq (hatMat N) k ∂mM = ∫ x, ∑ a, ∑ b, ‖N x a b‖ ^ 2 := by
 have H := fun a b => nsq (hN a b).1 (hN a b).2
 have Ns : ∀ a b, Integrable fun x => ‖N x a b‖ ^ 2 := fun a b => (mT (hN a b).1.1).1 (hN a b).2
 refine ⟨IU fun a _ => IU fun b _ => (H a b).1, ?_⟩
 change ∫ k, ∑ a, ∑ b, ‖hatC (fun x => N x a b) k‖ ^ 2 ∂mM = _
 rw [iS fun a _ => IS fun b _ => (H a b).1, iS fun a _ => IS fun b _ => Ns a b]
 refine SC fun a _ => ?_
 rw [iS fun b _ => (H a b).1, iS fun b _ => Ns a b]
 exact SC fun b _ => (H a b).2
end Aux

/-- The kernels for `X = ℝ^d`. -/
theorem timeData_continuum (P : Mom d → Matrix (Fin 2) (Fin 2) ℂ) (hP : Measurable P)
    (hproj : ∀ x, IsProj (P x) ∧ (P x).trace.re ≤ 1) (htr : Integrable fun x => (P x).trace.re) (ψ : Fin n → Mom d → Fin 2 → ℂ)
    (hψ : IsFrame P ψ) (W : Mom d → ℝ) (hW : Measurable W) (hW0 : ∀ p, 0 ≤ W p) (hW1 : ∃ C, ∀ p, W p ≤ C * (1 + ‖p‖ ^ 2)) :
    TimeData (momMeasure d) W (hatMat P) (hatMat fun x => flipP (P x)) (fun j => hatVec (ψ j)) (∫ x, (P x).trace.re) ∧
      (hatMat fun x => signN (P x)) = fun k => hatMat P k - hatMat (fun x => flipP (P x)) k := by
 have hp := fun x => (hproj x).1
 have qp : ∀ x, IsProj (flipP (P x)) := fun x => flip_proj (hp x)
 have qt : ∀ x, (flipP (P x)).trace.re = (P x).trace.re := fun x => by rw [flip_trace]
 have qtr : Integrable fun x => (flipP (P x)).trace.re := by
  simp only [qt]
  exact htr
 have qm := flip_meas hP
 have qf := flip_frame hp hψ
 have eP := entI hP hp htr
 have eQ := entI qm qp qtr
 have D := HubbardTexture.pairData_continuum P hP hp htr ψ hψ W hW hW0 hW1
 have D' := HubbardTexture.pairData_continuum _ qm qp qtr _ qf W hW hW0 hW1
 have ht : ∀ j, hatVec (fun x => trev (ψ j x)) = trevHat (hatVec (ψ j)) := fun j => hat_trev (ψ j)
 simp only [ht, qt] at D'
 have E : (hatMat fun x => signN (P x)) = fun k => hatMat P k - hatMat (fun x => flipP (P x)) k := by
  refine funext fun k => Matrix.ext fun a b => ?_
  simp only [sign_eq]
  exact hatC_sub (eP a b).1 (eQ a b).1 k
 have eN : EI fun x => signN (P x) := fun a b => by
  simp only [sign_eq]
  exact ⟨(eP a b).1.sub (eQ a b).1, (eP a b).2.sub (eQ a b).2⟩
 refine ⟨⟨D, D', fun j p a => ?_, fun j p a => ?_, sum_le_aux eP eQ fun x => (hproj x).2, ?_⟩, E⟩
 · refine conv0 eQ (frI eP hψ j) ?_ p a
   filter_upwards [hψ.carried j] with x hx
   exact flip_kill (hp x) (hproj x).2 hx
 · have e : ∫ q, (hatMat P (p - q) *ᵥ hatVec (fun x => trev (ψ j x)) q) a ∂momMeasure d = 0 := by
    refine conv0 eP (frI eQ qf j) ?_ p a
    filter_upwards [hψ.carried j] with x hx
    exact kill_trev (hp x) (hproj x).2 hx
   rw [ht j] at e
   exact e
 · have z := planch eN
   rw [E] at z
   have s : ∀ x, ∑ a, ∑ b, ‖signN (P x) a b‖ ^ 2 = 2 * (P x).trace.re := fun x =>
    (sign_sq (hp x) (hproj x).2).symm
   exact ⟨z.1, z.2.trans ((integral_congr_ae (ae_of_all _ s)).trans (integral_const_mul _ _))⟩

end HubbardPlane
