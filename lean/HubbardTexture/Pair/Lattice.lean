-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Defs
public import HubbardTexture.Pair.Continuum

/-! # The kernels for `X = ℤ^d` -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open MeasureTheory
open scoped ENNReal Matrix

variable {d m n : ℕ}

open scoped ComplexConjugate
open UnitAddTorus (mFourier)

/-! ### General helpers -/

private lemma lt_ic {α : Type*} [MeasurableSpace α] {μ : Measure α} {F G : α → ℂ} (h : ∀ p, F p = G p) :
    ∫ p, F p ∂μ = ∫ p, G p ∂μ := by
  rw [show F = G from funext h]

private lemma lt_hs {κ : Type*} {F G : κ → ℂ} {a b : ℂ} (h : HasSum F a) (h1 : ∀ x, F x = G x) (h2 : a = b) :
    HasSum G b := by
  rw [← h2, ← show F = G from funext h1]
  exact h

private lemma lt_cj (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul', Complex.ofReal_pow]

/-! ### The monomials -/

private lemma lt_norm_le (x : Fin d → ℤ) (p : TorMom d) : ‖mFourier x p‖ ≤ 1 :=
  (ContinuousMap.norm_coe_le_norm _ p).trans UnitAddTorus.mFourier_norm.le

private lemma lt_term (x : Fin d → ℤ) (p : TorMom d) (z : ℂ) : ‖mFourier x p * z‖ ≤ ‖z‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (lt_norm_le _ _)

private lemma lt_sub (x : Fin d → ℤ) (p q : TorMom d) :
    mFourier x (p - q) = mFourier x p * mFourier (-x) q := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [fourier_apply, Pi.sub_apply, Pi.neg_apply]
  rw [sub_eq_add_neg, smul_add, smul_neg, ← neg_smul, AddCircle.toCircle_add, Circle.coe_mul]

private lemma lt_negp (x : Fin d → ℤ) (p : TorMom d) : mFourier x (-p) = mFourier (-x) p := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_apply, Pi.neg_apply, smul_neg, neg_smul]

private lemma lt_prob1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

attribute [local instance] lt_prob1

private lemma lt_prob : IsProbabilityMeasure (volume : Measure (TorMom d)) :=
  inferInstanceAs (IsProbabilityMeasure (volume : Measure (Fin d → UnitAddCircle)))

attribute [local instance] lt_prob

private lemma lt_int1 (k : ℤ) : ∫ t : UnitAddCircle, fourier k t = if k = 0 then (1 : ℂ) else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) k) 0
  rw [fourierCoeff, AddCircle.integral_haarAddCircle] at h
  simp only [neg_zero, fourier_zero, one_smul, inv_one, Pi.single_apply] at h
  refine h.trans ?_
  by_cases hk : k = 0
  · simp [hk]
  · have hk' : ¬ (0 : ℤ) = k := fun h' => hk h'.symm
    simp [hk, hk']

private lemma lt_int (x : Fin d → ℤ) : ∫ t : TorMom d, mFourier x t = if x = 0 then (1 : ℂ) else 0 := by
  have h : ∫ t : TorMom d, mFourier x t = ∏ i, ∫ t : UnitAddCircle, fourier (x i) t :=
    integral_fintype_prod_volume_eq_prod (fun (i : Fin d) (t : UnitAddCircle) => (fourier (x i) t : ℂ))
  rw [h]
  simp only [lt_int1]
  by_cases hx : x = 0
  · subst hx
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hi' : ¬ x i = 0 := hi
    rw [ite_eq_right hx]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi')

/-! ### Fourier series with summable coefficients -/

private lemma lt_ci {F : TorMom d → ℂ} (hF : Continuous F) : Integrable F :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

private lemma lt_ciR {F : TorMom d → ℝ} (hF : Continuous F) : Integrable F :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

private lemma lt_summ (f : (Fin d → ℤ) → ℂ) (hf : Summable fun x => ‖f x‖) (p : TorMom d) :
    Summable fun x => mFourier (-x) p * f x :=
  Summable.of_norm_bounded hf fun x => lt_term _ _ _

private lemma lt_cont (f : (Fin d → ℤ) → ℂ) (hf : Summable fun x => ‖f x‖) : Continuous (latHat f) := by
  show Continuous fun p : TorMom d => ∑' x, mFourier (-x) p * f x
  exact continuous_tsum (fun x => (mFourier (-x)).continuous.mul continuous_const) hf fun x p => lt_term _ _ _

private lemma lt_bound (f : (Fin d → ℤ) → ℂ) (hf : Summable fun x => ‖f x‖) (p : TorMom d) :
    ‖latHat f p‖ ≤ ∑' x, ‖f x‖ :=
  tsum_of_norm_bounded hf.hasSum fun x => lt_term _ _ _

private lemma lt_mI (x : Fin d → ℤ) {g : TorMom d → ℂ} (hg : Integrable g) :
    Integrable fun p => mFourier x p * g p :=
  hg.bdd_mul (c := 1) (mFourier x).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => lt_norm_le _ p)

private lemma lt_conjI {g : TorMom d → ℂ} (hg : Integrable g) : Integrable fun p => conj (g p) :=
  hg.mono (Complex.continuous_conj.comp_aestronglyMeasurable hg.1)
    (Filter.Eventually.of_forall fun p => (Complex.norm_conj (g p)).le)

/-- Exchange of the sum and the integral against an integrable function. -/
private lemma lt_exch (f : (Fin d → ℤ) → ℂ) (hf : Summable fun x => ‖f x‖) (g : TorMom d → ℂ) (hg : Integrable g) :
    HasSum (fun x => f x * ∫ p, mFourier (-x) p * g p) (∫ p, latHat f p * g p) := by
  have hs : Summable fun x : Fin d → ℤ => ∫ p : TorMom d, ‖f x * (mFourier (-x) p * g p)‖ := by
    refine Summable.of_nonneg_of_le (fun x => integral_nonneg fun p => norm_nonneg _) (fun x => ?_)
      (hf.mul_right (∫ p : TorMom d, ‖g p‖))
    have h1 : ∫ p : TorMom d, ‖f x * (mFourier (-x) p * g p)‖ ≤ ∫ p : TorMom d, ‖f x‖ * ‖g p‖ := by
      refine integral_mono ((lt_mI (-x) hg).const_mul (f x)).norm (hg.norm.const_mul ‖f x‖) fun p => ?_
      show ‖f x * (mFourier (-x) p * g p)‖ ≤ ‖f x‖ * ‖g p‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (lt_term _ _ _) (norm_nonneg _)
    exact h1.trans (integral_const_mul _ _).le
  have h := hasSum_integral_of_summable_integral_norm (μ := (volume : Measure (TorMom d)))
    (F := fun (x : Fin d → ℤ) (p : TorMom d) => f x * (mFourier (-x) p * g p))
    (fun x => (lt_mI (-x) hg).const_mul (f x)) hs
  refine lt_hs h (fun x => integral_const_mul (f x) _) (lt_ic fun p => ?_)
  show ∑' x, f x * (mFourier (-x) p * g p) = (∑' x, mFourier (-x) p * f x) * g p
  rw [← tsum_mul_right]
  exact tsum_congr fun x => by ring

private lemma lt_coef (f : (Fin d → ℤ) → ℂ) (hf : Summable fun x => ‖f x‖) (y : Fin d → ℤ) :
    ∫ p, latHat f p * mFourier y p = f y := by
  have h := lt_exch f hf (fun p => mFourier y p) (lt_ci (mFourier y).continuous)
  have e : ∀ x : Fin d → ℤ, f x * ∫ p : TorMom d, mFourier (-x) p * mFourier y p = if x = y then f y else 0 := by
    intro x
    have e1 : ∫ p : TorMom d, mFourier (-x) p * mFourier y p = if -x + y = 0 then (1 : ℂ) else 0 := by
      rw [← lt_int]
      exact lt_ic fun p => UnitAddTorus.mFourier_add.symm
    rw [e1]
    by_cases hxy : x = y
    · subst hxy
      simp
    · have h0 : ¬ -x + y = 0 := fun h0 => hxy (neg_add_eq_zero.mp h0)
      rw [ite_eq_right h0, ite_eq_right hxy, mul_zero]
  exact (lt_hs h e rfl).unique (hasSum_ite_eq y (f y))

/-- `∫ conj (∑ E_x f_x) g`, with `g` integrable. -/
private lemma lt_cG (v : TorMom d → ℂ) (x : Fin d → ℤ) :
    ∫ p, mFourier (-x) p * conj (v p) = conj (∫ p, mFourier x p * v p) := by
  rw [← integral_conj]
  refine lt_ic fun p => ?_
  rw [UnitAddTorus.mFourier_neg, map_mul]

private lemma lt_pair (g : (Fin d → ℤ) → ℂ) (hg : Summable fun x => ‖g x‖) (v : TorMom d → ℂ) (hv : Integrable v) :
    HasSum (fun x => conj (g x) * ∫ p, mFourier x p * v p) (∫ p, conj (latHat g p) * v p) := by
  have h := Complex.hasSum_conj'.mpr (lt_exch g hg (fun p => conj (v p)) (lt_conjI hv))
  refine lt_hs h (fun x => ?_) ?_
  · rw [lt_cG, map_mul, Complex.conj_conj]
  · rw [← integral_conj]
    refine lt_ic fun p => ?_
    rw [map_mul, Complex.conj_conj]

/-- Parseval's identity for summable coefficients. -/
private lemma lt_pars (f g : (Fin d → ℤ) → ℂ) (hf : Summable fun x => ‖f x‖) (hg : Summable fun x => ‖g x‖) :
    HasSum (fun x => conj (f x) * g x) (∫ p, conj (latHat f p) * latHat g p) := by
  refine lt_hs (lt_pair f hf (latHat g) (lt_ci (lt_cont g hg))) (fun x => ?_) rfl
  have e : ∫ p, mFourier x p * latHat g p = g x := by
    rw [← lt_coef g hg x]
    exact lt_ic fun p => mul_comm _ _
  rw [e]

private lemma lt_conv (f g : (Fin d → ℤ) → ℂ) (hf : Summable fun x => ‖f x‖) (hg : Summable fun x => ‖g x‖)
    (p : TorMom d) :
    HasSum (fun x => mFourier (-x) p * (f x * g x)) (∫ q, latHat f (p - q) * latHat g q) := by
  have hf' : Summable fun x => ‖conj (mFourier (-x) p * f x)‖ := by
    simp only [Complex.norm_conj]
    exact (lt_summ f hf p).norm
  have h := lt_pars (fun x => conj (mFourier (-x) p * f x)) g hf' hg
  refine lt_hs h (fun x => ?_) (lt_ic fun q => ?_)
  · rw [Complex.conj_conj, mul_assoc]
  · have e : conj (latHat (fun x => conj (mFourier (-x) p * f x)) q) = latHat f (p - q) := by
      show conj (∑' x, mFourier (-x) q * conj (mFourier (-x) p * f x)) = ∑' x, mFourier (-x) (p - q) * f x
      rw [Complex.conj_tsum]
      refine tsum_congr fun x => ?_
      rw [map_mul, Complex.conj_conj, lt_sub, UnitAddTorus.mFourier_neg (n := -x)]
      ring
    rw [e]

private lemma lt_planch (f : (Fin d → ℤ) → ℂ) (hf : Summable fun x => ‖f x‖) :
    HasSum (fun x => ‖f x‖ ^ 2) (∫ p, ‖latHat f p‖ ^ 2) := by
  have h : HasSum (fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ)) ((∫ p, ‖latHat f p‖ ^ 2 : ℝ) : ℂ) := by
    refine lt_hs (lt_pars f f hf hf) (fun x => lt_cj _) ?_
    rw [← integral_complex_ofReal]
    exact lt_ic fun p => lt_cj _
  exact Complex.hasSum_ofReal.mp h

/-! ### The bilinear form -/

private lemma lt_bilI (g : (Fin d → ℤ) → ℂ) (hg : Summable fun x => ‖g x‖) (u v : TorMom d → ℂ) (hu : Integrable u)
    (hv : Integrable v) :
    Integrable (fun z : TorMom d × TorMom d => u z.1 * latHat g (z.1 - z.2) * v z.2)
      ((volume : Measure (TorMom d)).prod volume) := by
  have hc : Continuous fun z : TorMom d × TorMom d => latHat g (z.1 - z.2) :=
    (lt_cont g hg).comp (continuous_fst.sub continuous_snd)
  have h := (hu.mul_prod hv).bdd_mul (c := ∑' x, ‖g x‖) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => lt_bound g hg _)
  have e : (fun z : TorMom d × TorMom d => u z.1 * latHat g (z.1 - z.2) * v z.2) =
      fun z => latHat g (z.1 - z.2) * (u z.1 * v z.2) := funext fun z => by ring
  rw [e]
  exact h

private lemma lt_bil (g : (Fin d → ℤ) → ℂ) (hg : Summable fun x => ‖g x‖) (u v : TorMom d → ℂ) (hu : Integrable u)
    (hv : Integrable v) :
    HasSum (fun x => g x * ((∫ p, mFourier (-x) p * u p) * ∫ p, mFourier x p * v p))
      (∫ z : TorMom d × TorMom d, u z.1 * latHat g (z.1 - z.2) * v z.2
        ∂(volume : Measure (TorMom d)).prod volume) := by
  have hI : ∀ x : Fin d → ℤ, Integrable (fun z : TorMom d × TorMom d =>
      g x * ((mFourier (-x) z.1 * u z.1) * (mFourier x z.2 * v z.2)))
      ((volume : Measure (TorMom d)).prod volume) :=
    fun x => ((lt_mI (-x) hu).mul_prod (lt_mI x hv)).const_mul (g x)
  have hs : Summable fun x : Fin d → ℤ => ∫ z : TorMom d × TorMom d,
      ‖g x * ((mFourier (-x) z.1 * u z.1) * (mFourier x z.2 * v z.2))‖
        ∂(volume : Measure (TorMom d)).prod volume := by
    refine Summable.of_nonneg_of_le (fun x => integral_nonneg fun p => norm_nonneg _) (fun x => ?_)
      (hg.mul_right (∫ z : TorMom d × TorMom d, ‖u z.1 * v z.2‖ ∂(volume : Measure (TorMom d)).prod volume))
    have h1 : ∫ z : TorMom d × TorMom d, ‖g x * ((mFourier (-x) z.1 * u z.1) * (mFourier x z.2 * v z.2))‖
          ∂(volume : Measure (TorMom d)).prod volume ≤
        ∫ z : TorMom d × TorMom d, ‖g x‖ * ‖u z.1 * v z.2‖ ∂(volume : Measure (TorMom d)).prod volume := by
      refine integral_mono (hI x).norm ((hu.mul_prod hv).norm.const_mul ‖g x‖) fun z => ?_
      show ‖g x * ((mFourier (-x) z.1 * u z.1) * (mFourier x z.2 * v z.2))‖ ≤ ‖g x‖ * ‖u z.1 * v z.2‖
      have e : g x * ((mFourier (-x) z.1 * u z.1) * (mFourier x z.2 * v z.2)) =
          g x * (mFourier (-x) z.1 * (mFourier x z.2 * (u z.1 * v z.2))) := by ring
      rw [e, norm_mul]
      exact mul_le_mul_of_nonneg_left ((lt_term _ _ _).trans (lt_term _ _ _)) (norm_nonneg _)
    exact h1.trans (integral_const_mul _ _).le
  have h := hasSum_integral_of_summable_integral_norm (μ := (volume : Measure (TorMom d)).prod volume)
    (F := fun (x : Fin d → ℤ) (z : TorMom d × TorMom d) =>
      g x * ((mFourier (-x) z.1 * u z.1) * (mFourier x z.2 * v z.2))) hI hs
  refine lt_hs h (fun x => ?_) (lt_ic fun z => ?_)
  · refine (integral_const_mul (g x) _).trans ?_
    exact congrArg (fun c : ℂ => g x * c)
      (integral_prod_mul (fun p : TorMom d => mFourier (-x) p * u p) (fun p : TorMom d => mFourier x p * v p))
  · show ∑' x, g x * ((mFourier (-x) z.1 * u z.1) * (mFourier x z.2 * v z.2)) =
      u z.1 * (∑' x, mFourier (-x) (z.1 - z.2) * g x) * v z.2
    rw [← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [lt_sub, neg_neg]
    ring

/-! ### Projections -/

private lemma lt_tr (A : Matrix (Fin m) (Fin m) ℂ) (h : IsProj A) : A.trace.re = ∑ a, ∑ b, ‖A a b‖ ^ 2 := by
  obtain ⟨hs, hi⟩ := h
  have h1 : ∀ a, A a a = ((∑ b, ‖A a b‖ ^ 2 : ℝ) : ℂ) := by
    intro a
    have h2 : (A * A) a a = A a a := congrFun (congrFun hi a) a
    rw [Matrix.mul_apply] at h2
    rw [← h2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h3 : conj (A a b) = A b a := congrFun (congrFun hs b) a
    rw [← h3, mul_comm]
    exact lt_cj _
  have h4 : A.trace = ∑ a, ((∑ b, ‖A a b‖ ^ 2 : ℝ) : ℂ) := Finset.sum_congr rfl fun a _ => h1 a
  rw [h4, Complex.re_sum]
  exact Finset.sum_congr rfl fun a _ => Complex.ofReal_re _

private lemma lt_entry (A : Matrix (Fin m) (Fin m) ℂ) (h : IsProj A) (a b : Fin m) : ‖A a b‖ ^ 2 ≤ A.trace.re := by
  rw [lt_tr A h]
  exact (Finset.single_le_sum (f := fun b => ‖A a b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖A a b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ a))

private lemma lt_ms {κ : Type*} (F G : κ → Fin m → ℂ) (hF : ∀ c, Summable fun x => ‖F x c‖ ^ 2)
    (hG : ∀ c, Summable fun x => ‖G x c‖ ^ 2) (h : κ → ℂ) (hh : ∀ x, h x = ∑ c, F x c * G x c) :
    Summable fun x => ‖h x‖ := by
  have hs : Summable fun x => ∑ c, (‖F x c‖ ^ 2 + ‖G x c‖ ^ 2) := summable_sum fun c _ => (hF c).add (hG c)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) hs
  rw [hh]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [norm_mul]
  nlinarith [sq_nonneg (‖F x c‖ - ‖G x c‖), sq_nonneg (‖F x c‖ + ‖G x c‖)]

private lemma lt_carry (A : Matrix (Fin m) (Fin m) ℂ) (h : IsProj A) (v g : Fin m → ℂ) (hv : A *ᵥ v = v) :
    star v ⬝ᵥ g = star v ⬝ᵥ (A *ᵥ g) := by
  have h1 := Matrix.star_mulVec A v
  rw [h.1, hv] at h1
  rw [Matrix.dotProduct_mulVec, ← h1]

private lemma lt_form (A : Matrix (Fin m) (Fin m) ℂ) (h : IsProj A) (g : Fin m → ℂ) :
    ∑ a, ∑ b, A a b * (conj (g a) * g b) = ((∑ a, ‖(A *ᵥ g) a‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ∑ a, ∑ b, A a b * (conj (g a) * g b) = star g ⬝ᵥ (A *ᵥ g) := by
    show _ = ∑ a, conj (g a) * ∑ b, A a b * g b
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : star (A *ᵥ g) ⬝ᵥ (A *ᵥ g) = star g ⬝ᵥ (A *ᵥ g) := by
    rw [Matrix.star_mulVec, h.1, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h.2]
  rw [h1, ← h2, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun a _ => lt_cj ((A *ᵥ g) a)

/-! ### Bessel's inequality in `ℓ²` -/

private lemma lt_lp {κ : Type*} (w : κ → Fin m → ℂ) (hw : Summable fun x => ∑ a, ‖w x a‖ ^ 2) :
    ∃ W : lp (fun _ : κ => EuclideanSpace ℂ (Fin m)) 2, ∀ x, W x = WithLp.toLp 2 (w x) := by
  have h : Memℓp (fun x : κ => (WithLp.toLp 2 (w x) : EuclideanSpace ℂ (Fin m))) 2 := by
    refine memℓp_gen ?_
    have e : (fun x : κ => ‖(WithLp.toLp 2 (w x) : EuclideanSpace ℂ (Fin m))‖ ^ (2 : ℝ≥0∞).toReal) =
        fun x => ∑ a, ‖w x a‖ ^ 2 := by
      funext x
      have e1 : ‖(WithLp.toLp 2 (w x) : EuclideanSpace ℂ (Fin m))‖ ^ (2 : ℝ≥0∞).toReal =
          ‖(WithLp.toLp 2 (w x) : EuclideanSpace ℂ (Fin m))‖ ^ 2 := by
        rw [ENNReal.toReal_ofNat, Real.rpow_ofNat]
      exact e1.trans (EuclideanSpace.norm_sq_eq _)
    rw [e]
    exact hw
  exact ⟨⟨_, h⟩, fun _ => rfl⟩

private lemma lt_bessel {κ : Type*} (v : Fin n → κ → Fin m → ℂ) (u : κ → Fin m → ℂ) (S : ℝ)
    (hv : ∀ j a, Summable fun x => ‖v j x a‖ ^ 2) (hu : HasSum (fun x => ∑ a, ‖u x a‖ ^ 2) S)
    (ho : ∀ i j, ∑' x, star (v i x) ⬝ᵥ v j x = if i = j then 1 else 0) :
    ∑ j, ‖∑' x, star (v j x) ⬝ᵥ u x‖ ^ 2 ≤ S := by
  have hV : ∀ j, ∃ W : lp (fun _ : κ => EuclideanSpace ℂ (Fin m)) 2, ∀ x, W x = WithLp.toLp 2 (v j x) :=
    fun j => lt_lp (v j) (summable_sum fun a _ => hv j a)
  choose V hV using hV
  obtain ⟨W, hW⟩ := lt_lp u hu.summable
  have hin : ∀ (X Y : lp (fun _ : κ => EuclideanSpace ℂ (Fin m)) 2) (s t : κ → Fin m → ℂ),
      (∀ x, X x = WithLp.toLp 2 (s x)) → (∀ x, Y x = WithLp.toLp 2 (t x)) →
      inner ℂ X Y = ∑' x, star (s x) ⬝ᵥ t x := by
    intro X Y s t hX hY
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun x => ?_
    rw [hX x, hY x, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have horth : Orthonormal ℂ V :=
    orthonormal_iff_ite.mpr fun i j => (hin _ _ _ _ (hV i) (hV j)).trans (ho i j)
  have hN : ‖W‖ ^ 2 = S := by
    have h0 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) W
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h0
    rw [h0, ← hu.tsum_eq]
    refine tsum_congr fun x => ?_
    rw [hW x]
    exact EuclideanSpace.norm_sq_eq _
  have h := horth.sum_inner_products_le (s := Finset.univ) W
  rw [hN] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h
  rw [hin (V j) W _ _ (hV j) hW]

/-- `∫ e^{i p·x} f(p) dp`, entry by entry. -/
private def ltG (f : TorMom d → Fin m → ℂ) (x : Fin d → ℤ) (a : Fin m) : ℂ := ∫ p, mFourier x p * f p a

/-- The positivity statement `P - Γ ≥ 0`. -/
private lemma lt_positive (P : (Fin d → ℤ) → Matrix (Fin m) (Fin m) ℂ) (hproj : ∀ x, IsProj (P x))
    (hPa : ∀ a b, Summable fun x => ‖P x a b‖) (ψ : Fin n → (Fin d → ℤ) → Fin m → ℂ) (hψ : IsLatFrame P ψ)
    (hψa : ∀ j a, Summable fun x => ‖ψ j x a‖) (f : TorMom d → Fin m → ℂ)
    (hf : ∀ a, Integrable fun p => f p a) :
    ∑ j, ‖∫ p, star (latHatVec (ψ j) p) ⬝ᵥ f p‖ ^ 2 ≤
      (∫ z : TorMom d × TorMom d, star (f z.1) ⬝ᵥ latHatMat P (z.1 - z.2) *ᵥ f z.2
        ∂(volume : Measure (TorMom d)).prod volume).re := by
  have H := hasSum_sum (s := Finset.univ) fun (a : Fin m) _ => hasSum_sum (s := Finset.univ) fun (b : Fin m) _ =>
    lt_bil (fun x => P x a b) (hPa a b) (fun p => conj (f p a)) (fun p => f p b) (lt_conjI (hf a)) (hf b)
  have hint : ∀ a b, Integrable (fun z : TorMom d × TorMom d =>
      conj (f z.1 a) * latHat (fun x => P x a b) (z.1 - z.2) * f z.2 b)
      ((volume : Measure (TorMom d)).prod volume) := fun a b =>
    lt_bilI (fun x => P x a b) (hPa a b) (fun p => conj (f p a)) (fun p => f p b) (lt_conjI (hf a)) (hf b)
  have hI : ∫ z : TorMom d × TorMom d, star (f z.1) ⬝ᵥ latHatMat P (z.1 - z.2) *ᵥ f z.2
        ∂(volume : Measure (TorMom d)).prod volume =
      ∑ a, ∑ b, ∫ z : TorMom d × TorMom d, conj (f z.1 a) * latHat (fun x => P x a b) (z.1 - z.2) * f z.2 b
        ∂(volume : Measure (TorMom d)).prod volume := by
    calc _ = ∫ z : TorMom d × TorMom d, ∑ a, ∑ b,
            conj (f z.1 a) * latHat (fun x => P x a b) (z.1 - z.2) * f z.2 b
            ∂(volume : Measure (TorMom d)).prod volume := by
          refine lt_ic fun z => ?_
          show ∑ a, conj (f z.1 a) * ∑ b, latHat (fun x => P x a b) (z.1 - z.2) * f z.2 b = _
          simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ a, ∫ z : TorMom d × TorMom d, ∑ b,
            conj (f z.1 a) * latHat (fun x => P x a b) (z.1 - z.2) * f z.2 b
            ∂(volume : Measure (TorMom d)).prod volume :=
          integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b
      _ = _ := Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun b _ => hint a b
  have hx : ∀ x : Fin d → ℤ,
      ∑ a, ∑ b, P x a b * ((∫ p, mFourier (-x) p * conj (f p a)) * ∫ p, mFourier x p * f p b) =
        ((∑ a, ‖(P x *ᵥ ltG f x) a‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [← lt_form (P x) (hproj x) (ltG f x)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [lt_cG (fun p => f p a) x]
    rfl
  have H1 := lt_hs H hx hI.symm
  have H2 : HasSum (fun x => ∑ a, ‖(P x *ᵥ ltG f x) a‖ ^ 2)
      (∫ z : TorMom d × TorMom d, star (f z.1) ⬝ᵥ latHatMat P (z.1 - z.2) *ᵥ f z.2
        ∂(volume : Measure (TorMom d)).prod volume).re := Complex.hasSum_re H1
  have hcj : ∀ j, ∫ p, star (latHatVec (ψ j) p) ⬝ᵥ f p = ∑' x, star (ψ j x) ⬝ᵥ (P x *ᵥ ltG f x) := by
    intro j
    have h := hasSum_sum (s := Finset.univ) fun (a : Fin m) _ =>
      lt_pair (fun x => ψ j x a) (hψa j a) (fun p => f p a) (hf a)
    have hi : ∀ a, Integrable fun p => conj (latHat (fun x => ψ j x a) p) * f p a := fun a =>
      (hf a).bdd_mul (c := ∑' x, ‖ψ j x a‖)
        (Complex.continuous_conj.comp (lt_cont _ (hψa j a))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => (Complex.norm_conj _).le.trans (lt_bound _ (hψa j a) p))
    calc _ = ∑ a, ∫ p, conj (latHat (fun x => ψ j x a) p) * f p a :=
          integral_finsetSum Finset.univ (f := fun a p => conj (latHat (fun x => ψ j x a) p) * f p a)
            fun a _ => hi a
      _ = ∑' x, ∑ a, conj (ψ j x a) * ∫ p, mFourier x p * f p a := h.tsum_eq.symm
      _ = _ := tsum_congr fun x => lt_carry (P x) (hproj x) (ψ j x) (ltG f x) (hψ.carried j x)
  calc _ = ∑ j, ‖∑' x, star (ψ j x) ⬝ᵥ (P x *ᵥ ltG f x)‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => congrArg (fun c : ℂ => ‖c‖ ^ 2) (hcj j)
    _ ≤ _ := lt_bessel ψ (fun x => P x *ᵥ ltG f x) _ hψ.square_summable H2 hψ.orthonormal

/-- The kernels of `P` and `Γ` for `X = ℤ^d` have the properties that the proof of Theorem 5.3 uses, for every bounded
measurable weight `w ≥ 0`. -/
theorem pairData_lattice (P : (Fin d → ℤ) → Matrix (Fin m) (Fin m) ℂ) (hproj : ∀ x, IsProj (P x))
    (htr : Summable fun x => (P x).trace.re) (ψ : Fin n → (Fin d → ℤ) → Fin m → ℂ) (hψ : IsLatFrame P ψ)
    (w : TorMom d → ℝ) (hw : Measurable w) (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∃ C, ∀ p, w p ≤ C) :
    PairData (volume : Measure (TorMom d)) w (latHatMat P) (fun j => latHatVec (ψ j)) (∑' x, (P x).trace.re) := by
  have hP2 : ∀ a b, Summable fun x => ‖P x a b‖ ^ 2 := fun a b =>
    Summable.of_nonneg_of_le (fun x => by positivity) (fun x => lt_entry (P x) (hproj x) a b) htr
  have hPa : ∀ a b, Summable fun x => ‖P x a b‖ := fun a b =>
    lt_ms (fun x c => P x a c) (fun x c => P x c b) (fun c => hP2 a c) (fun c => hP2 c b) (fun x => P x a b)
      fun x => by
        have h := congrFun (congrFun (hproj x).2 a) b
        rw [Matrix.mul_apply] at h
        exact h.symm
  have hψa : ∀ j a, Summable fun x => ‖ψ j x a‖ := fun j a =>
    lt_ms (fun x c => P x a c) (fun x c => ψ j x c) (fun c => hP2 a c) (fun c => hψ.square_summable j c)
      (fun x => ψ j x a) fun x => (congrFun (hψ.carried j x) a).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurable.of_eval_matrix _ fun a b => (lt_cont _ (hPa a b)).measurable
  · intro j
    exact measurable_pi_iff.mpr fun a => (lt_cont _ (hψa j a)).measurable
  · refine ⟨∑ a, ∑ b, ∑' x, ‖P x a b‖, fun k a b => (lt_bound _ (hPa a b) k).trans ?_⟩
    have h0 : ∀ a b, 0 ≤ ∑' x, ‖P x a b‖ := fun a b => tsum_nonneg fun x => norm_nonneg _
    exact (Finset.single_le_sum (f := fun b => ∑' x, ‖P x a b‖) (fun b _ => h0 a b) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ∑' x, ‖P x a b‖)
        (fun a _ => Finset.sum_nonneg fun b _ => h0 a b) (Finset.mem_univ a))
  · intro k
    ext a b
    show ∑' x, mFourier (-x) (-k) * P x a b = conj (∑' x, mFourier (-x) k * P x b a)
    rw [Complex.conj_tsum]
    refine tsum_congr fun x => ?_
    have h1 : conj (P x b a) = P x a b := congrFun (congrFun (hproj x).1 a) b
    rw [lt_negp, UnitAddTorus.mFourier_neg (n := -x), map_mul, h1]
  · intro j
    obtain ⟨C, hC⟩ := hw1
    have hb : ∀ p a, ‖latHatVec (ψ j) p a‖ ≤ ∑' x, ‖ψ j x a‖ := fun p a => lt_bound _ (hψa j a) p
    have hc : ∀ a, Continuous fun p => latHatVec (ψ j) p a := fun a => lt_cont _ (hψa j a)
    have h1 : Continuous fun p => ∑ a, ‖latHatVec (ψ j) p a‖ := continuous_finsetSum _ fun a _ => (hc a).norm
    have h2 : Continuous fun p => ∑ a, ‖latHatVec (ψ j) p a‖ ^ 2 :=
      continuous_finsetSum _ fun a _ => (hc a).norm.pow 2
    have m1 : Measurable fun p => (1 + w p) * ∑ a, ‖latHatVec (ψ j) p a‖ := (hw.const_add 1).mul h1.measurable
    have m2 : Measurable fun p => (1 + w p) ^ 2 * ∑ a, ‖latHatVec (ψ j) p a‖ ^ 2 :=
      ((hw.const_add 1).pow_const 2).mul h2.measurable
    constructor
    · refine Integrable.of_bound m1.aestronglyMeasurable ((1 + C) * ∑ a, ∑' x, ‖ψ j x a‖)
        (Filter.Eventually.of_forall fun p => ?_)
      have hwp := hw0 p
      have hCp := hC p
      show ‖(1 + w p) * ∑ a, ‖latHatVec (ψ j) p a‖‖ ≤ _
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith) (Finset.sum_le_sum fun a _ => hb p a) (by positivity) (by linarith)
    · refine Integrable.of_bound m2.aestronglyMeasurable ((1 + C) ^ 2 * ∑ a, (∑' x, ‖ψ j x a‖) ^ 2)
        (Filter.Eventually.of_forall fun p => ?_)
      have hwp := hw0 p
      have hCp := hC p
      show ‖(1 + w p) ^ 2 * ∑ a, ‖latHatVec (ψ j) p a‖ ^ 2‖ ≤ _
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2)
        (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hb p a) 2) (by positivity) (by positivity)
  · intro i j
    have h := hasSum_sum (s := Finset.univ) fun (a : Fin m) _ =>
      lt_pars (fun x => ψ i x a) (fun x => ψ j x a) (hψa i a) (hψa j a)
    calc _ = ∑ a, ∫ p, conj (latHat (fun x => ψ i x a) p) * latHat (fun x => ψ j x a) p :=
          integral_finsetSum Finset.univ
            (f := fun a p => conj (latHat (fun x => ψ i x a) p) * latHat (fun x => ψ j x a) p)
            fun a _ => lt_ci ((Complex.continuous_conj.comp (lt_cont _ (hψa i a))).mul (lt_cont _ (hψa j a)))
      _ = ∑' x, ∑ a, conj (ψ i x a) * ψ j x a := h.tsum_eq.symm
      _ = _ := hψ.orthonormal i j
  · intro j p a
    have h := hasSum_sum (s := Finset.univ) fun (b : Fin m) _ =>
      lt_conv (fun x => P x a b) (fun x => ψ j x b) (hPa a b) (hψa j b) p
    calc _ = ∑ b, ∫ q, latHat (fun x => P x a b) (p - q) * latHat (fun x => ψ j x b) q :=
          integral_finsetSum Finset.univ
            (f := fun b q => latHat (fun x => P x a b) (p - q) * latHat (fun x => ψ j x b) q)
            fun b _ => lt_ci (((lt_cont _ (hPa a b)).comp (continuous_const.sub continuous_id)).mul
              (lt_cont _ (hψa j b)))
      _ = ∑' x, ∑ b, mFourier (-x) p * (P x a b * ψ j x b) := h.tsum_eq.symm
      _ = ∑' x, mFourier (-x) p * ψ j x a := by
          refine tsum_congr fun x => ?_
          rw [← Finset.mul_sum]
          exact congrArg (fun c : ℂ => mFourier (-x) p * c) (congrFun (hψ.carried j x) a)
      _ = _ := rfl
  · have hc : ∀ a b, Continuous fun k => ‖latHat (fun x => P x a b) k‖ ^ 2 := fun a b =>
      (lt_cont _ (hPa a b)).norm.pow 2
    have hc1 : ∀ a, Continuous fun k => ∑ b, ‖latHat (fun x => P x a b) k‖ ^ 2 := fun a =>
      continuous_finsetSum _ fun b _ => hc a b
    have hc2 : Continuous fun k => ∑ a, ∑ b, ‖latHat (fun x => P x a b) k‖ ^ 2 :=
      continuous_finsetSum _ fun a _ => hc1 a
    refine ⟨lt_ciR hc2, ?_⟩
    have h := hasSum_sum (s := Finset.univ) fun (a : Fin m) _ => hasSum_sum (s := Finset.univ) fun (b : Fin m) _ =>
      lt_planch (fun x => P x a b) (hPa a b)
    calc _ = ∫ k, ∑ a, ∑ b, ‖latHat (fun x => P x a b) k‖ ^ 2 := rfl
      _ = ∑ a, ∫ k, ∑ b, ‖latHat (fun x => P x a b) k‖ ^ 2 :=
          integral_finsetSum _ fun a _ => lt_ciR (hc1 a)
      _ = ∑ a, ∑ b, ∫ k, ‖latHat (fun x => P x a b) k‖ ^ 2 :=
          Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun b _ => lt_ciR (hc a b)
      _ = ∑' x, ∑ a, ∑ b, ‖P x a b‖ ^ 2 := h.tsum_eq.symm
      _ = _ := tsum_congr fun x => (lt_tr (P x) (hproj x)).symm
  · intro f hfm h1 _
    have hf : ∀ a, Integrable fun p => f p a := fun a =>
      h1.mono' (measurable_pi_iff.mp hfm a).aestronglyMeasurable (Filter.Eventually.of_forall fun p =>
        Finset.single_le_sum (f := fun a => ‖f p a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a))
    exact lt_positive P hproj hPa ψ hψ hψa f hf

end HubbardTexture
