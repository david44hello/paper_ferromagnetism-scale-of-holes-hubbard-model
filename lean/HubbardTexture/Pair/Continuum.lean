-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Defs
public import HubbardTexture.Pair.Kernel

/-! # The kernels for `X = ℝ^d` -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open MeasureTheory
open scoped ENNReal Matrix InnerProductSpace

variable {d m n : ℕ}

section Aux
open scoped ComplexConjugate FourierTransform SchwartzMap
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
section Gen
variable {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
private lemma ic {f g : α → ℂ} (h : ∀ x, f x = g x) : ∫ x, f x ∂μ = ∫ x, g x ∂μ := integral_congr_ae (aA h)
private lemma gc {f g : α → ℂ} (hf : Integrable f μ) (h : ∀ x, f x = g x) : Integrable g μ := hf.congr (aA h)
private lemma bI [TopologicalSpace α] [OpensMeasurableSpace α] {b g : α → ℂ} {c : ℝ} (hg : Integrable g μ)
  (hb : Continuous b) (h : ∀ x, ‖b x‖ ≤ c) : Integrable (fun x => b x * g x) μ :=
 hg.bdd_mul hb.aestronglyMeasurable (aA h)
private lemma Ib [TopologicalSpace α] [OpensMeasurableSpace α] {b g : α → ℂ} {c : ℝ} (hg : Integrable g μ)
  (hb : Continuous b) (h : ∀ x, ‖b x‖ ≤ c) : Integrable (fun x => g x * b x) μ :=
 hg.mul_bdd hb.aestronglyMeasurable (aA h)
private lemma cI {g : α → ℂ} (hg : Integrable g μ) : Integrable (fun x => conj (g x)) μ :=
 hg.mono (Complex.continuous_conj.comp_aestronglyMeasurable hg.1) (aA fun x => (RCLike.norm_conj (g x)).le)
private lemma cM {g : α → ℂ} (hg : MemLp g 2 μ) : MemLp (fun x => conj (g x)) 2 μ :=
 hg.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable)
  (aA fun x => (RCLike.norm_conj (g x)).le)
private lemma l2mul {u v : α → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : Integrable (fun x => u x * v x) μ := by
 have mu := hu.aestronglyMeasurable
 have mv := hv.aestronglyMeasurable
 refine (((mT mu).1 hu).add ((mT mv).1 hv)).mono' (mu.mul mv) (aA fun x => ?_)
 change ‖u x * v x‖ ≤ ‖u x‖ ^ 2 + ‖v x‖ ^ 2
 rw [norm_mul]
 nlinarith [sq_nonneg (‖u x‖ - ‖v x‖), sq_nonneg ‖u x‖, sq_nonneg ‖v x‖]
private lemma pos3 {A B C : α → ℂ} (iA : Integrable A μ) (iB : Integrable B μ) (iC : Integrable C μ)
  (h : ∀ᵐ x ∂μ, 0 ≤ (A x - B x + C x).re) : 0 ≤ (∫ x, A x ∂μ - ∫ x, B x ∂μ + ∫ x, C x ∂μ).re := by
 have V : ∫ x, (A x - B x + C x) ∂μ = ∫ x, A x ∂μ - ∫ x, B x ∂μ + ∫ x, C x ∂μ :=
  (integral_add (iA.sub iB) iC).trans (congrArg₂ (· + ·) (integral_sub iA iB) rfl)
 have R : 0 ≤ ∫ x, (A x - B x + C x).re ∂μ := integral_nonneg_of_ae h
 rw [← V]
 exact R.trans_eq (integral_re (𝕜 := ℂ) ((iA.sub iB).add iC))
end Gen
private lemma ep (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := Complex.norm_exp_I_mul_ofReal t
private lemma ec' (t : ℝ) : conj (Complex.exp (Complex.I * (t : ℂ))) = Complex.exp (-(Complex.I * (t : ℂ))) := by
 rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
private lemma en (t : ℝ) : ‖Complex.exp (-(Complex.I * (t : ℂ)))‖ = 1 := by rw [← ec', RCLike.norm_conj, ep]
private lemma ec (t : ℝ) : conj (Complex.exp (-(Complex.I * (t : ℂ)))) = Complex.exp (Complex.I * (t : ℂ)) := by
 rw [← ec', Complex.conj_conj]
private lemma e1 (p q x : MD) : ey(p - q, x) = conj (ex(p, x)) * ex(q, x) := by
 rw [ec', ← Complex.exp_add, inner_sub_left, Complex.ofReal_sub]
 congr 1
 ring
private lemma cE {X : Type*} [TopologicalSpace X] {u v : X → MD} (hu : Continuous u) (hv : Continuous v) :
  Continuous fun z => ex(u z, v z) :=
 Complex.continuous_exp.comp (continuous_const.mul
  (Complex.continuous_ofReal.comp ((continuous_inner (𝕜 := ℝ)).comp (hu.prodMk hv))))
private lemma cE' {X : Type*} [TopologicalSpace X] {u v : X → MD} (hu : Continuous u) (hv : Continuous v) :
  Continuous fun z => ey(u z, v z) := (Complex.continuous_conj.comp (cE hu hv)).congr fun _ => ec' _
private lemma tp : (0 : ℝ) < 2 * Real.pi := by positivity
private lemma sf (d : ℕ) : SFinite (momMeasure d) := by
 rw [momMeasure]
 infer_instance
private lemma emb (d : ℕ) : MeasurableEmbedding (fun p : Mom d => (2 * Real.pi)⁻¹ • p) :=
 measurableEmbedding_const_smul₀ (inv_ne_zero tp.ne')
private lemma mp (d : ℕ) :
  MeasurePreserving (fun p : Mom d => (2 * Real.pi)⁻¹ • p) (momMeasure d) (volume : Measure (Mom d)) := by
 have h := Measure.map_addHaar_smul (volume : Measure (Mom d)) (inv_ne_zero tp.ne')
 have hf : Module.finrank ℝ (Mom d) = d := finrank_euclideanSpace_fin
 have hm := (emb d).measurable
 have h0 : (0 : ℝ) < (2 * Real.pi) ^ d := pow_pos tp d
 have hc : ((2 * Real.pi) ^ d)⁻¹ * |(((2 * Real.pi)⁻¹) ^ d)⁻¹| = 1 := by
  rw [inv_pow, inv_inv, abs_of_pos h0]
  exact inv_mul_cancel₀ h0.ne'
 refine ⟨hm, ?_⟩
 rw [momMeasure, Measure.map_smul _ hm.aemeasurable, h, hf, smul_smul,
  ← ENNReal.ofReal_mul (inv_nonneg.2 h0.le), hc, ENNReal.ofReal_one, one_smul]
private lemma hat_eq (f : MD → ℂ) (p : MD) : hatC f p = 𝓕 f ((2 * Real.pi)⁻¹ • p) := by
 rw [hatC, Real.fourier_eq']
 refine ic fun x => ?_
 have r : -2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ • p⟫_ℝ = -⟪p, x⟫_ℝ := by
  rw [real_inner_smul_right, real_inner_comm x p]
  calc -2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪x, p⟫_ℝ)
      = -((2 * Real.pi) * (2 * Real.pi)⁻¹) * ⟪x, p⟫_ℝ := by ring
    _ = -⟪x, p⟫_ℝ := by rw [mul_inv_cancel₀ tp.ne', neg_mul, one_mul]
 rw [r, Complex.ofReal_neg, smul_eq_mul, neg_mul, mul_comm Complex.I]
private lemma db {μ : Measure MD} {k : MD → MD → ℂ} (h1 : ∀ x p, ‖k x p‖ = 1) (u : MD → ℂ) (x : MD) :
  ‖∫ p, k x p * u p ∂μ‖ ≤ ∫ p, ‖u p‖ ∂μ := by
 have h : ∀ p, ‖k x p * u p‖ = ‖u p‖ := fun p => by rw [norm_mul, h1, one_mul]
 exact (norm_integral_le_integral_norm _).trans (integral_congr_ae (aA h)).le
private lemma dc {μ : Measure MD} {k : MD → MD → ℂ} (hk : Continuous fun z : M2 => k z.1 z.2)
  (h1 : ∀ x p, ‖k x p‖ = 1) {u : MD → ℂ} (hu : Integrable u μ) : Continuous fun x => ∫ p, k x p * u p ∂μ := by
 have h : ∀ x p, ‖k x p * u p‖ ≤ ‖u p‖ := fun x p => by rw [norm_mul, h1, one_mul]
 have c1 : ∀ x, Continuous fun p => k x p := fun x => hk.comp (continuous_const.prodMk continuous_id)
 have c2 : ∀ p, Continuous fun x => k x p := fun p => hk.comp (continuous_id.prodMk continuous_const)
 exact continuous_of_dominated (F := fun x p => k x p * u p) (bound := fun p => ‖u p‖)
  (fun x => (c1 x).aestronglyMeasurable.mul hu.1) (fun x => aA (h x)) hu.norm
  (aA fun p => (c2 p).mul continuous_const)
private lemma hat_le (f : MD → ℂ) (p : MD) : ‖hatC f p‖ ≤ ∫ x, ‖f x‖ :=
 db (k := fun p x => ey(p, x)) (fun _ _ => en _) f p
private lemma hat_cont {f : MD → ℂ} (hf : Integrable f) : Continuous (hatC f) :=
 dc (k := fun p x => ey(p, x)) (cE' continuous_fst continuous_snd) (fun _ _ => en _) hf
private def invC (u : MD → ℂ) (x : MD) : ℂ := ∫ p, ex(p, x) * u p ∂mM
private def invV (u : MD → Fin m → ℂ) (x : MD) (a : Fin m) : ℂ := invC (fun p => u p a) x
private lemma inv_le (u : MD → ℂ) (x : MD) : ‖invC u x‖ ≤ ∫ p, ‖u p‖ ∂mM :=
 db (k := fun x p => ex(p, x)) (fun _ _ => ep _) u x
private lemma inv_cont {u : MD → ℂ} (hu : Integrable u mM) : Continuous (invC u) :=
 dc (k := fun x p => ex(p, x)) (cE continuous_snd continuous_fst) (fun _ _ => ep _) hu
private lemma fourier_ae {f : MD → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
  ∀ᵐ x, (𝓕 (h2.toLp f) : LL) x = 𝓕 f x := by
 have hc : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h1
 refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
  hc.locallyIntegrable fun g hg hs => ?_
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
 have e : ∀ x, (𝓕 φ : 𝓢(MD, ℂ)) x = 𝓕 (φ : MD → ℂ) x := fun x => congrFun (SchwartzMap.fourier_coe φ) x
 calc ∫ x, g x • (𝓕 (h2.toLp f) : LL) x
     = ∫ x, φ x • (𝓕 (h2.toLp f) : LL) x := ic fun x => by rw [hφ, Complex.real_smul, smul_eq_mul]
   _ = ∫ x, (𝓕 φ : 𝓢(MD, ℂ)) x • (h2.toLp f) x := h.symm
   _ = ∫ x, 𝓕 (φ : MD → ℂ) x • f x := by
      refine integral_congr_ae ?_
      filter_upwards [h2.coeFn_toLp] with x hx
      rw [hx, e]
   _ = ∫ x, φ x • 𝓕 f x := s
   _ = ∫ x, g x • 𝓕 f x := ic fun x => by rw [hφ, Complex.real_smul, smul_eq_mul]
private lemma pars {f g : MD → ℂ} (f1 : Integrable f) (f2 : MemLp f 2) (g1 : Integrable g) (g2 : MemLp g 2) :
  Integrable (fun ξ => conj (𝓕 f ξ) * 𝓕 g ξ) ∧ ∫ ξ, conj (𝓕 f ξ) * 𝓕 g ξ = ∫ x, conj (f x) * g x := by
 have F := fourier_ae f1 f2
 have G := fourier_ae g1 g2
 have F2 : MemLp (𝓕 f) 2 mV := (Lp.memLp (𝓕 (f2.toLp f) : LL)).ae_eq F
 have G2 : MemLp (𝓕 g) 2 mV := (Lp.memLp (𝓕 (g2.toLp g) : LL)).ae_eq G
 refine ⟨l2mul (cM F2) G2, ?_⟩
 have h := Lp.inner_fourier_eq (f2.toLp f) (g2.toLp g)
 rw [L2.inner_def, L2.inner_def] at h
 refine Eq.trans (integral_congr_ae ?_) (h.trans (integral_congr_ae ?_))
 · filter_upwards [F, G] with ξ u v
   rw [u, v, RCLike.inner_apply']
 · filter_upwards [f2.coeFn_toLp, g2.coeFn_toLp] with ξ u v
   rw [u, v, RCLike.inner_apply']
private lemma parsC {f g : MD → ℂ} (f1 : Integrable f) (f2 : MemLp f 2) (g1 : Integrable g) (g2 : MemLp g 2) :
  Integrable (fun p => conj (hatC f p) * hatC g p) mM ∧
   ∫ p, conj (hatC f p) * hatC g p ∂mM = ∫ x, conj (f x) * g x := by
 obtain ⟨h1, h2⟩ := pars f1 f2 g1 g2
 have e : ∀ p, (fun ξ => conj (𝓕 f ξ) * 𝓕 g ξ) ((2 * Real.pi)⁻¹ • p) = conj (hatC f p) * hatC g p := fun p => by
  rw [hat_eq f p, hat_eq g p]
 exact ⟨gc (((mp d).integrable_comp_emb (emb d)).2 h1) e,
  (ic e).symm.trans (((mp d).integral_comp (emb d) _).trans h2)⟩
private lemma nsq {g : MD → ℂ} (g1 : Integrable g) (g2 : MemLp g 2) :
  Integrable (fun p => ‖hatC g p‖ ^ 2) mM ∧ ∫ p, ‖hatC g p‖ ^ 2 ∂mM = ∫ x, ‖g x‖ ^ 2 := by
 obtain ⟨h1, h2⟩ := parsC g1 g2 g1 g2
 have e : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by rw [Complex.conj_mul', Complex.ofReal_pow]
 have e' : ∀ p, ‖conj (hatC g p) * hatC g p‖ = ‖hatC g p‖ ^ 2 := fun p => by rw [norm_mul, RCLike.norm_conj, sq]
 refine ⟨h1.norm.congr (aA e'), Complex.ofReal_injective ?_⟩
 rw [← integral_complex_ofReal, ← integral_complex_ofReal]
 exact (ic fun p => (e _).symm).trans (h2.trans (ic fun x => e _))
private lemma swap {g u : MD → ℂ} (hg : Integrable g) (hu : Integrable u mM) :
  ∫ p, conj (hatC g p) * u p ∂mM = ∫ x, conj (g x) * invC u x := by
 haveI := sf d
 have h0 : Integrable (fun z : M2 => ex(z.1, z.2) * (u z.1 * conj (g z.2))) (Measure.prod mM mV) :=
  bI (hu.mul_prod (cI hg)) (cE continuous_fst continuous_snd) fun z => (ep _).le
 have hI : Integrable (Function.uncurry fun p x : MD => conj (g x) * (ex(p, x) * u p)) (Measure.prod mM mV) := by
  refine gc h0 fun z => ?_
  change _ = conj (g z.2) * (ex(z.1, z.2) * u z.1)
  ring
 refine Eq.trans (ic fun p => ?_) ((integral_integral_swap hI).trans (ic fun x => integral_const_mul _ _))
 rw [hatC, ← integral_conj, ← integral_mul_const]
 refine ic fun x => ?_
 rw [map_mul, ec]
 ring
private lemma triple {K u v : MD → ℂ} (hK : Integrable K) (hu : Integrable u mM) (hv : Integrable v mM) :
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
 · rw [hatC, ← integral_const_mul, ← integral_mul_const]
 have e : ∀ z : M2, conj (u z.1) * (ey(z.1 - z.2, x) * K x) * v z.2 =
   K x * (conj (ex(z.1, x) * u z.1) * (ex(z.2, x) * v z.2)) := fun z => by
  rw [e1, map_mul]
  ring
 rw [ic e, integral_const_mul, integral_prod_mul (fun p : MD => conj (ex(p, x) * u p))
  (fun p : MD => ex(p, x) * v p), integral_conj]
 change K x * (conj (invC u x) * invC v x) = _
 ring
private lemma rep {K g : MD → ℂ} (K1 : Integrable K) (K2 : MemLp K 2) (g1 : Integrable g) (g2 : MemLp g 2)
  (p : MD) : Integrable (fun q => hatC K (p - q) * hatC g q) mM ∧
  ∫ q, hatC K (p - q) * hatC g q ∂mM = ∫ x, ey(p, x) * (K x * g x) := by
 have h1 : Integrable (fun x => conj (ey(p, x) * K x)) :=
  cI (bI K1 (cE' continuous_const continuous_id) fun x => (en _).le)
 have hn : ∀ x, ‖conj (ey(p, x) * K x)‖ ≤ ‖K x‖ := fun x => by rw [RCLike.norm_conj, norm_mul, en, one_mul]
 have h2 : MemLp (fun x => conj (ey(p, x) * K x)) 2 := K2.of_le h1.1 (aA hn)
 have e : ∀ q, conj (hatC (fun x => conj (ey(p, x) * K x)) q) * hatC g q = hatC K (p - q) * hatC g q := fun q => by
  congr 1
  unfold hatC
  rw [← integral_conj]
  refine ic fun x => ?_
  rw [e1 p q x]
  simp only [map_mul, ec, ec', Complex.conj_conj]
  ring
 obtain ⟨a, b⟩ := parsC h1 h2 g1 g2
 refine ⟨gc a e, (ic e).symm.trans (b.trans (ic fun x => ?_))⟩
 rw [Complex.conj_conj, mul_assoc]
private lemma sle {f : Fin m → ℝ} (h : ∀ i, 0 ≤ f i) (a : Fin m) : f a ≤ ∑ i, f i :=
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
 rw [← pr_conj h a b, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
private lemma pr_row {A : MM} (h : IsProj A) (a : Fin m) : ∑ c, ‖A a c‖ ^ 2 ≤ A.trace.re := by
 rw [← pr_sum h]
 exact sle (f := fun a => ∑ c, ‖A a c‖ ^ 2) (fun i => Finset.sum_nonneg fun j _ => sq_nonneg _) a
private lemma pr_le {A : MM} (h : IsProj A) (a b : Fin m) : ‖A a b‖ ≤ A.trace.re := by
 have e := (congrFun (congrFun h.2 a) b).symm
 rw [Matrix.mul_apply] at e
 have h1 := pr_row h a
 have h2 := pr_row h b
 have h3 : ∀ c, ‖A c b‖ = ‖A b c‖ := fun c => by rw [← pr_conj h c b, RCLike.norm_conj]
 calc ‖A a b‖ = ‖∑ c, A a c * A c b‖ := congrArg norm e
   _ ≤ ∑ c, ‖A a c * A c b‖ := norm_sum_le _ _
   _ ≤ ∑ c, 1 / 2 * (‖A a c‖ ^ 2 + ‖A b c‖ ^ 2) := Finset.sum_le_sum fun c _ => by
      rw [norm_mul, h3 c]
      nlinarith [sq_nonneg (‖A a c‖ - ‖A b c‖)]
   _ ≤ A.trace.re := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      linarith
private lemma dot2 (u v : Fin m → ℂ) (A : MM) : star u ⬝ᵥ A *ᵥ v = ∑ a, ∑ b, conj (u a) * A a b * v b := by
 change ∑ a, conj (u a) * ∑ b, A a b * v b = _
 refine SC fun a _ => ?_
 rw [Finset.mul_sum]
 exact SC fun b _ => (mul_assoc _ _ _).symm
private lemma pr_symm {A : MM} (h : IsProj A) (u v : Fin m → ℂ) : star u ⬝ᵥ A *ᵥ v = star (A *ᵥ u) ⬝ᵥ v := by
 rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, h.1]
private lemma pr_nn {A : MM} (h : IsProj A) (u : Fin m → ℂ) : 0 ≤ (star u ⬝ᵥ A *ᵥ u).re := by
 have e : star u ⬝ᵥ A *ᵥ u = star (A *ᵥ u) ⬝ᵥ (A *ᵥ u) := by
  rw [← pr_symm h u (A *ᵥ u), Matrix.mulVec_mulVec, h.2]
 rw [e]
 change 0 ≤ (∑ a, conj ((A *ᵥ u) a) * (A *ᵥ u) a).re
 rw [Complex.re_sum]
 refine Finset.sum_nonneg fun a _ => ?_
 rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
 exact Complex.normSq_nonneg _
private lemma bess_pt {A : MM} (h : IsProj A) (F : Fin m → ℂ) (ψ : Fin n → Fin m → ℂ)
  (hψ : ∀ j, A *ᵥ ψ j = ψ j) (s : Fin n → ℂ) :
  0 ≤ (star F ⬝ᵥ A *ᵥ F - 2 * ∑ j, conj (s j) * (star (ψ j) ⬝ᵥ F) +
   ∑ i, ∑ j, conj (s i) * s j * (star (ψ i) ⬝ᵥ ψ j)).re := by
 obtain ⟨W, hW⟩ : ∃ W : Fin m → ℂ, W = ∑ j, s j • ψ j := ⟨_, rfl⟩
 have hAW : A *ᵥ W = W := by
  have t := map_sum (Matrix.mulVecLin A) (fun j => s j • ψ j) Finset.univ
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hψ] at t
  rw [hW]
  exact t
 have sl : ∀ v, star W ⬝ᵥ v = ∑ j, conj (s j) * (star (ψ j) ⬝ᵥ v) := fun v => by
  rw [hW, star_sum, sum_dotProduct]
  refine SC fun j _ => ?_
  rw [star_smul, smul_dotProduct, smul_eq_mul, starRingEnd_apply]
 have sr : ∀ v : Fin m → ℂ, v ⬝ᵥ W = ∑ j, s j * (v ⬝ᵥ ψ j) := fun v => by
  rw [hW, dotProduct_sum]
  refine SC fun j _ => ?_
  rw [dotProduct_smul, smul_eq_mul]
 have e2 : star W ⬝ᵥ W = ∑ i, ∑ j, conj (s i) * s j * (star (ψ i) ⬝ᵥ ψ j) := by
  rw [sl W]
  refine SC fun i _ => ?_
  rw [sr, Finset.mul_sum]
  exact SC fun j _ => (mul_assoc _ _ _).symm
 have e3 : star W ⬝ᵥ A *ᵥ F = star W ⬝ᵥ F := by rw [pr_symm h, hAW]
 have e4 : star F ⬝ᵥ W = conj (star W ⬝ᵥ F) := by
  change ∑ a, conj (F a) * W a = conj (∑ a, conj (W a) * F a)
  rw [map_sum]
  exact SC fun a _ => by rw [map_mul, Complex.conj_conj, mul_comm]
 have q := pr_nn h (F - W)
 rw [Matrix.mulVec_sub, hAW, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, e3, e4] at q
 rw [← sl F, ← e2, two_mul]
 simp only [Complex.sub_re, Complex.add_re, Complex.conj_re] at q ⊢
 linarith
private lemma bess {P : MD → MM} (hproj : ∀ x, IsProj (P x)) {ψ : Fin n → MD → Fin m → ℂ}
  (hc : ∀ j, ∀ᵐ x, P x *ᵥ ψ j x = ψ j x)
  (ho : ∀ i j, ∫ x, star (ψ i x) ⬝ᵥ ψ j x = if i = j then 1 else 0) {F : MD → Fin m → ℂ}
  (i1 : Integrable fun x => star (F x) ⬝ᵥ P x *ᵥ F x) (i2 : ∀ j, Integrable fun x => star (ψ j x) ⬝ᵥ F x)
  (i3 : ∀ i j, Integrable fun x => star (ψ i x) ⬝ᵥ ψ j x) :
  ∑ j, ‖∫ x, star (ψ j x) ⬝ᵥ F x‖ ^ 2 ≤ (∫ x, star (F x) ⬝ᵥ P x *ᵥ F x).re := by
 obtain ⟨s, hs⟩ : ∃ s : Fin n → ℂ, ∀ j, s j = ∫ x, star (ψ j x) ⬝ᵥ F x := ⟨_, fun _ => rfl⟩
 have g1 : ∑ j, ‖∫ x, star (ψ j x) ⬝ᵥ F x‖ ^ 2 = ∑ j, ‖s j‖ ^ 2 := SC fun j _ => by rw [hs j]
 have j2 := fun j => (i2 j).const_mul (conj (s j))
 have j3 := fun i j => (i3 i j).const_mul (conj (s i) * s j)
 have V2 : ∫ x, 2 * ∑ j, conj (s j) * (star (ψ j x) ⬝ᵥ F x) = 2 * ∑ j, conj (s j) * s j := by
  rw [integral_const_mul, iS fun j _ => j2 j]
  congr 1
  exact SC fun j _ => by rw [integral_const_mul, ← hs j]
 have V3 : ∫ x, ∑ i, ∑ j, conj (s i) * s j * (star (ψ i x) ⬝ᵥ ψ j x) = ∑ i, conj (s i) * s i := by
  rw [iS fun i _ => IS fun j _ => j3 i j]
  refine SC fun i _ => ?_
  have t : ∀ j, ∫ x, conj (s i) * s j * (star (ψ i x) ⬝ᵥ ψ j x) = conj (s i) * s j * (if i = j then 1 else 0) :=
   fun j => by rw [integral_const_mul, ho i j]
  rw [iS fun j _ => j3 i j, SC fun j _ => t j]
  simp
 have R := pos3 i1 ((IU fun j _ => j2 j).const_mul 2) (IU fun i _ => IU fun j _ => j3 i j) (by
   filter_upwards [ae_all_iff.2 hc] with x hx
   exact bess_pt (hproj x) (F x) (fun j => ψ j x) hx s)
 have hS : (∑ j, conj (s j) * s j).re = ∑ j, ‖s j‖ ^ 2 := by
  rw [Complex.re_sum]
  exact SC fun j _ => by rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
 rw [V2, V3, two_mul, Complex.add_re, Complex.sub_re, Complex.add_re, hS] at R
 rw [g1]
 linarith
private lemma base_int (d : ℕ) : Integrable (fun p : Mom d => ((1 + ‖p‖) ^ (d + 1))⁻¹) (momMeasure d) := by
 have h : Integrable (fun p : Mom d => (1 + ‖p‖) ^ (-((d + 1 : ℕ) : ℝ))) volume :=
  integrable_one_add_norm (by
   rw [finrank_euclideanSpace_fin]
   exact_mod_cast Nat.lt_succ_self d)
 have e : ∀ p : Mom d, (1 + ‖p‖) ^ (-((d + 1 : ℕ) : ℝ)) = ((1 + ‖p‖) ^ (d + 1))⁻¹ := fun p => by
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
 rw [momMeasure]
 exact (h.congr (aA e)).smul_measure ENNReal.ofReal_ne_top
private lemma dec {w : MD → ℝ} (hw : Measurable w) (hw0 : ∀ p, 0 ≤ w p) {C : ℝ}
  (hC : ∀ p, w p ≤ C * (1 + ‖p‖ ^ 2)) {u : MD → Fin m → ℂ} (hu : ∀ a, Measurable fun p => u p a) {D : ℝ}
  (hD : ∀ p a, (1 + ‖p‖) ^ (d + 3) * ‖u p a‖ ≤ D) :
  Integrable (fun p => (1 + w p) * ∑ a, ‖u p a‖) mM ∧
   Integrable (fun p => (1 + w p) ^ 2 * ∑ a, ‖u p a‖ ^ 2) mM := by
 obtain ⟨B, hB⟩ : ∃ B, B = (1 + |C|) * |D| := ⟨_, rfl⟩
 have key : ∀ p a, (1 + w p) * ‖u p a‖ ≤ B * ((1 + ‖p‖) ^ (d + 1))⁻¹ := by
  intro p a
  have hr : 0 ≤ ‖p‖ := norm_nonneg p
  have hq : 0 < (1 + ‖p‖) ^ (d + 1) := by positivity
  rw [le_mul_inv_iff₀ hq, hB]
  have h1 : 1 + w p ≤ (1 + |C|) * (1 + ‖p‖) ^ 2 := by
   have h2 : 1 + ‖p‖ ^ 2 ≤ (1 + ‖p‖) ^ 2 := by nlinarith
   have h3 : C * (1 + ‖p‖ ^ 2) ≤ |C| * (1 + ‖p‖) ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
     (mul_le_mul_of_nonneg_left h2 (abs_nonneg C))
   nlinarith [hC p, sq_nonneg ‖p‖]
  calc (1 + w p) * ‖u p a‖ * (1 + ‖p‖) ^ (d + 1)
      ≤ ((1 + |C|) * (1 + ‖p‖) ^ 2) * ‖u p a‖ * (1 + ‖p‖) ^ (d + 1) :=
       mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) hq.le
    _ = (1 + |C|) * ((1 + ‖p‖) ^ (d + 3) * ‖u p a‖) := by ring
    _ ≤ (1 + |C|) * |D| := mul_le_mul_of_nonneg_left ((hD p a).trans (le_abs_self D)) (by positivity)
 have nn : ∀ p a, 0 ≤ (1 + w p) * ‖u p a‖ := fun p a => mul_nonneg (by linarith [hw0 p]) (norm_nonneg _)
 have ms : ∀ a, Measurable fun p => (1 + w p) * ‖u p a‖ := fun a => (measurable_const.add hw).mul (hu a).norm
 constructor
 · simp only [Finset.mul_sum]
   refine IS fun a _ => ((base_int d).const_mul B).mono' (ms a).aestronglyMeasurable (aA fun p => ?_)
   rw [Real.norm_of_nonneg (nn p a)]
   exact key p a
 · simp only [Finset.mul_sum, ← mul_pow]
   refine IS fun a _ => ((base_int d).const_mul (B ^ 2)).mono' ((ms a).pow_const 2).aestronglyMeasurable
    (aA fun p => ?_)
   rw [Real.norm_of_nonneg (sq_nonneg _)]
   have q0 : 0 ≤ ((1 + ‖p‖) ^ (d + 1))⁻¹ := by positivity
   have q1 : ((1 + ‖p‖) ^ (d + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg p]))
   refine (pow_le_pow_left₀ (nn p a) (key p a) 2).trans ?_
   rw [mul_pow, sq (_⁻¹)]
   exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left q0 q1) (sq_nonneg _)
/-- The kernels of `P` and `Γ` for `X = ℝ^d` have the properties that the proof of Theorem 5.3 uses, for every
measurable weight with `0 ≤ w(p) ≤ C (1 + |p|²)`. -/
theorem pairData_continuum (P : Mom d → Matrix (Fin m) (Fin m) ℂ) (hP : Measurable P) (hproj : ∀ x, IsProj (P x))
    (htr : Integrable fun x => (P x).trace.re) (ψ : Fin n → Mom d → Fin m → ℂ) (hψ : IsFrame P ψ) (w : Mom d → ℝ)
    (hw : Measurable w) (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∃ C, ∀ p, w p ≤ C * (1 + ‖p‖ ^ 2)) :
    PairData (momMeasure d) w (hatMat P) (fun j => hatVec (ψ j)) (∫ x, (P x).trace.re) := by
 have Pm : ∀ a b, Measurable fun x => P x a b := fun a b => hP.eval_matrix
 have P1 : ∀ a b, Integrable fun x => P x a b := fun a b =>
  htr.mono' (Pm a b).aestronglyMeasurable (aA fun x => pr_le (hproj x) a b)
 have Ps : ∀ a b, Integrable fun x => ‖P x a b‖ ^ 2 := fun a b =>
  htr.mono' ((Pm a b).norm.pow_const 2).aestronglyMeasurable (aA fun x => by
   rw [Real.norm_of_nonneg (sq_nonneg _)]
   exact (sle (f := fun c => ‖P x a c‖ ^ 2) (fun i => sq_nonneg _) b).trans (pr_row (hproj x) a))
 have P2 : ∀ a b, MemLp (fun x => P x a b) 2 := fun a b => (mT (Pm a b).aestronglyMeasurable).2 (Ps a b)
 have ψ2 : ∀ j a, MemLp (fun x => ψ j x a) 2 := fun j a =>
  (mT ((measurable_pi_apply a).comp (hψ.measurable j)).aestronglyMeasurable).2 (hψ.square_integrable j a)
 have ψ1 : ∀ j a, Integrable fun x => ψ j x a := fun j a =>
  (IU fun b _ => l2mul (P2 a b) (ψ2 j b)).congr (by
   filter_upwards [hψ.carried j] with x hx
   exact congrFun hx a)
 have hm : ∀ j a, Measurable fun p => hatVec (ψ j) p a := fun j a => (hat_cont (ψ1 j a)).measurable
 have k3 := fun i j a => l2mul (cM (ψ2 i a)) (ψ2 j a)
 refine ⟨?_, fun j => measurable_pi_iff.2 (hm j), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · have h : Measurable (fun (k : MD) (a b : Fin m) => hatC (fun x => P x a b) k) :=
    measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => (hat_cont (P1 a b)).measurable
   exact h
 · refine ⟨∑ a, ∑ b, ∫ x, ‖P x a b‖, fun k a b => (hat_le (fun x => P x a b) k).trans ?_⟩
   have nn : ∀ a b, 0 ≤ ∫ x, ‖P x a b‖ := fun a b => integral_nonneg fun x => norm_nonneg _
   exact (sle (f := fun b => ∫ x, ‖P x a b‖) (nn a) b).trans
    (sle (f := fun a => ∑ b, ∫ x, ‖P x a b‖) (fun i => Finset.sum_nonneg fun j _ => nn i j) a)
 · intro k
   ext a b
   change hatC (fun x => P x a b) (-k) = conj (hatC (fun x => P x b a) k)
   unfold hatC
   rw [← integral_conj]
   refine ic fun x => ?_
   rw [inner_neg_left, map_mul, ec, pr_conj (hproj x) b a, Complex.ofReal_neg, mul_neg, neg_neg]
 · intro j
   obtain ⟨C, hC⟩ := hw1
   obtain ⟨D, hD⟩ := hψ.decay j (d + 3)
   exact dec hw hw0 hC (hm j) hD
 · intro i j
   have N := fun a => parsC (ψ1 i a) (ψ2 i a) (ψ1 j a) (ψ2 j a)
   refine Eq.trans ?_ (hψ.orthonormal i j)
   change ∫ p, ∑ a, conj (hatC (fun x => ψ i x a) p) * hatC (fun x => ψ j x a) p ∂mM =
    ∫ x, ∑ a, conj (ψ i x a) * ψ j x a
   rw [iS fun a _ => (N a).1, iS fun a _ => k3 i j a]
   exact SC fun a _ => (N a).2
 · intro j p a
   have R := fun b => rep (P1 a b) (P2 a b) (ψ1 j b) (ψ2 j b) p
   have J : ∀ b, Integrable fun x => ey(p, x) * (P x a b * ψ j x b) := fun b =>
    bI (l2mul (P2 a b) (ψ2 j b)) (cE' continuous_const continuous_id) fun x => (en _).le
   change ∫ q, ∑ b, hatC (fun x => P x a b) (p - q) * hatC (fun x => ψ j x b) q ∂mM = ∫ x, ey(p, x) * ψ j x a
   rw [iS fun b _ => (R b).1, SC fun b _ => (R b).2, ← iS fun b _ => J b]
   refine integral_congr_ae ?_
   filter_upwards [hψ.carried j] with x hx
   rw [← Finset.mul_sum]
   exact congrArg _ (congrFun hx a)
 · have N := fun a b => nsq (P1 a b) (P2 a b)
   refine ⟨IS fun a _ => IS fun b _ => (N a b).1, ?_⟩
   change ∫ k, ∑ a, ∑ b, ‖hatC (fun x => P x a b) k‖ ^ 2 ∂mM = _
   have t : ∀ x, (P x).trace.re = ∑ a, ∑ b, ‖P x a b‖ ^ 2 := fun x => (pr_sum (hproj x)).symm
   rw [integral_congr_ae (aA t), iS fun a _ => IS fun b _ => (N a b).1, iS fun a _ => IS fun b _ => Ps a b]
   refine SC fun a _ => ?_
   rw [iS fun b _ => (N a b).1, iS fun b _ => Ps a b]
   exact SC fun b _ => (N a b).2
 · intro f fm f1 _
   have g1 : ∀ a, Integrable (fun p => f p a) mM := fun a =>
    f1.mono' ((measurable_pi_apply a).comp fm).aestronglyMeasurable (aA fun p =>
     sle (f := fun a => ‖f p a‖) (fun i => norm_nonneg _) a)
   have k2 : ∀ j a, Integrable fun x => conj (ψ j x a) * invV f x a := fun j a =>
    Ib (cI (ψ1 j a)) (inv_cont (g1 a)) (inv_le _)
   have k1 : ∀ a b, Integrable fun x => conj (invV f x a) * P x a b * invV f x b := fun a b =>
    Ib (bI (P1 a b) (Complex.continuous_conj.comp (inv_cont (g1 a)))
     fun x => (RCLike.norm_conj _).le.trans (inv_le _ x)) (inv_cont (g1 b)) (inv_le _)
   have S : ∀ j, ∫ p, star (hatVec (ψ j) p) ⬝ᵥ f p ∂mM = ∫ x, star (ψ j x) ⬝ᵥ invV f x := fun j => by
    have k : ∀ a, Integrable (fun p => conj (hatC (fun x => ψ j x a) p) * f p a) mM := fun a =>
     bI (g1 a) (Complex.continuous_conj.comp (hat_cont (ψ1 j a)))
      fun p => (RCLike.norm_conj _).le.trans (hat_le _ p)
    change ∫ p, ∑ a, conj (hatC (fun x => ψ j x a) p) * f p a ∂mM = ∫ x, ∑ a, conj (ψ j x a) * invV f x a
    rw [iS fun a _ => k a, iS fun a _ => k2 j a]
    exact SC fun a _ => swap (ψ1 j a) (g1 a)
   have D2 := fun x => dot2 (invV f x) (invV f x) (P x)
   have T : ∫ z : M2, star (f z.1) ⬝ᵥ hatMat P (z.1 - z.2) *ᵥ f z.2 ∂mP =
     ∫ x, star (invV f x) ⬝ᵥ P x *ᵥ invV f x := by
    have t := fun a b => triple (P1 a b) (g1 a) (g1 b)
    have h : ∀ z : M2, star (f z.1) ⬝ᵥ hatMat P (z.1 - z.2) *ᵥ f z.2 =
      ∑ a, ∑ b, conj (f z.1 a) * hatC (fun x => P x a b) (z.1 - z.2) * f z.2 b := fun z => dot2 _ _ _
    refine ((ic h).trans ?_).trans (ic fun x => (D2 x).symm)
    rw [iS fun a _ => IS fun b _ => (t a b).1, iS fun a _ => IS fun b _ => k1 a b]
    refine SC fun a _ => ?_
    rw [iS fun b _ => (t a b).1, iS fun b _ => k1 a b]
    exact SC fun b _ => (t a b).2
   have B := bess hproj hψ.carried hψ.orthonormal (F := invV f)
    (gc (IU fun a _ => IU fun b _ => k1 a b) fun x => (D2 x).symm)
    (fun j => IU fun a _ => k2 j a) (fun i j => IU fun a _ => k3 i j a)
   refine le_of_eq_of_le (SC fun j _ => ?_) (B.trans_eq (congrArg Complex.re T.symm))
   exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (S j)
end Aux
end HubbardTexture
