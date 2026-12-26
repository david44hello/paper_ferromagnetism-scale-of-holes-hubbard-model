-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Limit.PairTerm
public import HubbardTexture.Pair.Lattice

/-! # Integrals of trigonometric polynomials against Fourier transforms of functions of finite support

For functions `ψ` and `N` with finite support, the integral of `|e^{ik·p} - 1|² |ψ̂(p)|²` over the torus and the double integral of
`|e^{ik·(p-p')} - 1|² ⟨ψ̂(p'), N̂(p' - p) ψ̂(p)⟩` are sums over the lattice. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open MeasureTheory
open HubbardTexture (TorMom latHat latHatMat latHatVec)
open scoped Matrix ComplexConjugate

/-! ### Functions with a known integral -/

/-- `F` is integrable with integral `a`. -/
structure HasInt {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : Measure α) (F : α → E) (a : E) :
    Prop where
  int : Integrable F ν
  val : ∫ z, F z ∂ν = a

section HasInt

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

theorem HasInt.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : α → E} {a b : E} (hF : HasInt ν F a)
    (hG : HasInt ν G b) : HasInt ν (fun z => F z - G z) (a - b) :=
  ⟨hF.int.sub hG.int, by rw [integral_sub hF.int hG.int, hF.val, hG.val]⟩

theorem HasInt.mul {F : α → ℂ} {a : ℂ} (c : ℂ) (hF : HasInt ν F a) : HasInt ν (fun z => c * F z) (c * a) :=
  ⟨hF.int.const_mul c, by rw [integral_const_mul, hF.val]⟩

theorem HasInt.mulR {F : α → ℝ} {a : ℝ} (c : ℝ) (hF : HasInt ν F a) : HasInt ν (fun z => c * F z) (c * a) :=
  ⟨hF.int.const_mul c, by rw [integral_const_mul, hF.val]⟩

theorem HasInt.sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {F : ι → α → E} {a : ι → E}
    (hF : ∀ i, HasInt ν (F i) (a i)) : HasInt ν (fun z => ∑ i ∈ s, F i z) (∑ i ∈ s, a i) := by
  refine ⟨integrable_finsetSum s fun i _ => (hF i).int, ?_⟩
  rw [integral_finsetSum s fun i _ => (hF i).int]
  exact Finset.sum_congr rfl fun i _ => (hF i).val

theorem HasInt.re {F : α → ℂ} {a : ℂ} (hF : HasInt ν F a) : HasInt ν (fun z => (F z).re) a.re := by
  refine ⟨hF.int.re, ?_⟩
  have h := integral_re hF.int
  rw [hF.val] at h
  exact h

theorem HasInt.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : α → E} {a b : E} (hF : HasInt ν F a)
    (h : ∀ z, G z = F z) (hab : a = b) : HasInt ν G b := by
  rw [funext h, ← hab]; exact hF

end HasInt

/-! ### Monomials -/

private lemma int_circle (n : ℤ) : ∫ t : UnitAddCircle, (fourier n t : ℂ) = if n = 0 then 1 else 0 := by
  by_cases h : n = 0
  · rw [ite_eq_left h, h]
    have h1 : ∀ t : UnitAddCircle, (fourier 0 t : ℂ) = 1 := fun t => fourier_zero
    simp only [h1]
    rw [integral_const, measureReal_def, UnitAddCircle.measure_univ]
    simp
  · rw [ite_eq_right h]
    exact integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index h one_pos)

private lemma int_mFourier (n : Z2) :
    ∫ p : TorMom 2, (UnitAddTorus.mFourier n p : ℂ) = if n = 0 then 1 else 0 := by
  have h1 : ∫ p : TorMom 2, (UnitAddTorus.mFourier n p : ℂ) = ∏ i, ∫ t : UnitAddCircle, (fourier (n i) t : ℂ) :=
    integral_fintype_prod_volume_eq_prod (fun (i : Fin 2) (t : UnitAddCircle) => (fourier (n i) t : ℂ))
  rw [h1]
  simp only [int_circle]
  by_cases h : n = 0
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun i _ => ite_eq_left (by rw [h]; rfl)
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private lemma mF_integrable (n : Z2) :
    Integrable (fun p : TorMom 2 => (UnitAddTorus.mFourier n p : ℂ)) volume :=
  (UnitAddTorus.mFourier n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma mF_sub (n : Z2) (p q : TorMom 2) :
    (UnitAddTorus.mFourier n (p - q) : ℂ) = UnitAddTorus.mFourier n p * UnitAddTorus.mFourier (-n) q := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.sub_apply, Pi.neg_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [fourier_apply, sub_eq_add_neg, zsmul_add, zsmul_neg, neg_zsmul, AddCircle.toCircle_add, Circle.coe_mul]

private lemma mF_neg_arg (n : Z2) (p : TorMom 2) : (UnitAddTorus.mFourier n (-p) : ℂ) = UnitAddTorus.mFourier (-n) p := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply]
  exact Finset.prod_congr rfl fun i _ => by simp only [fourier_apply, zsmul_neg, neg_zsmul]

private lemma mF_star (n : Z2) (p : TorMom 2) :
    star (UnitAddTorus.mFourier (-n) p : ℂ) = UnitAddTorus.mFourier n p := by
  have h := UnitAddTorus.mFourier_neg (n := -n) (x := p)
  rw [neg_neg] at h
  exact h.symm

private lemma mF_norm (k : Z2) (p : TorMom 2) :
    ((‖(UnitAddTorus.mFourier k p : ℂ) - 1‖ ^ 2 : ℝ) : ℂ) =
      2 - UnitAddTorus.mFourier k p - UnitAddTorus.mFourier (-k) p := by
  have h1 : (UnitAddTorus.mFourier k p : ℂ) * UnitAddTorus.mFourier (-k) p = 1 := by
    rw [← UnitAddTorus.mFourier_add, add_neg_cancel, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply]
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sub, map_one, ← UnitAddTorus.mFourier_neg]
  linear_combination h1

/-- The integral of a finite sum of monomials in which one index vanishes. -/
private lemma trig_int (Ω : Finset Z2) (g : Z2 → Z2) (a : Z2 → ℂ) (x₀ : Z2) (hg : ∀ x, g x = 0 ↔ x = x₀)
    (h0 : x₀ ∉ Ω → a x₀ = 0) :
    Integrable (fun p : TorMom 2 => ∑ x ∈ Ω, (UnitAddTorus.mFourier (g x) p : ℂ) * a x) volume ∧
      ∫ p : TorMom 2, ∑ x ∈ Ω, (UnitAddTorus.mFourier (g x) p : ℂ) * a x = a x₀ := by
  have hi : ∀ x ∈ Ω, Integrable (fun p : TorMom 2 => (UnitAddTorus.mFourier (g x) p : ℂ) * a x) volume :=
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

private lemma latHat_eq (Ω : Finset Z2) (f : Z2 → ℂ) (hf : ∀ x, x ∉ Ω → f x = 0) (p : TorMom 2) :
    latHat f p = ∑ x ∈ Ω, (UnitAddTorus.mFourier (-x) p : ℂ) * f x := by
  unfold latHat
  exact tsum_eq_sum fun x hx => by rw [hf x hx, mul_zero]

private lemma hat_int (Ω : Finset Z2) (f : Z2 → ℂ) (hf : ∀ x, x ∉ Ω → f x = 0) (n : Z2) :
    Integrable (fun p : TorMom 2 => (UnitAddTorus.mFourier n p : ℂ) * latHat f p) volume ∧
      ∫ p : TorMom 2, (UnitAddTorus.mFourier n p : ℂ) * latHat f p = f n := by
  have h : (fun p : TorMom 2 => (UnitAddTorus.mFourier n p : ℂ) * latHat f p) =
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

private lemma hat_int_star (Ω : Finset Z2) (f : Z2 → ℂ) (hf : ∀ x, x ∉ Ω → f x = 0) (n : Z2) :
    Integrable (fun p : TorMom 2 => (UnitAddTorus.mFourier n p : ℂ) * star (latHat f p)) volume ∧
      ∫ p : TorMom 2, (UnitAddTorus.mFourier n p : ℂ) * star (latHat f p) = star (f (-n)) := by
  have h : (fun p : TorMom 2 => (UnitAddTorus.mFourier n p : ℂ) * star (latHat f p)) =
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

/-! ### Single integrals -/

private lemma single_entry (Ω : Finset Z2) (f g : Z2 → ℂ) (hf : ∀ x, x ∉ Ω → f x = 0) (hg : ∀ x, x ∉ Ω → g x = 0) (n : Z2) :
    HasInt (volume : Measure (TorMom 2)) (fun p => (UnitAddTorus.mFourier n p : ℂ) * (star (latHat f p) * latHat g p))
      (∑ y ∈ Ω, star (f (y - n)) * g y) := by
  refine (HasInt.sum Ω fun y => HasInt.mul (g y)
    ⟨(hat_int_star Ω f hf (n + -y)).1, (hat_int_star Ω f hf (n + -y)).2⟩).congr (fun p => ?_) ?_
  · rw [latHat_eq Ω g hg, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [UnitAddTorus.mFourier_add]
    ring
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [show -(n + -y) = y - n by abel, mul_comm]

private lemma single_int (Ω : Finset Z2) (ψ : Z2 → Fin 2 → ℂ) (h0 : ∀ x, x ∉ Ω → ψ x = 0) (n : Z2) :
    HasInt (volume : Measure (TorMom 2)) (fun p => (UnitAddTorus.mFourier n p : ℂ) * (star (latHatVec ψ p) ⬝ᵥ latHatVec ψ p))
      (∑ y ∈ Ω, star (ψ (y - n)) ⬝ᵥ ψ y) := by
  refine (HasInt.sum Finset.univ fun b : Fin 2 => single_entry Ω (fun x => ψ x b) (fun x => ψ x b)
    (fun x hx => by simp [h0 x hx]) (fun x hx => by simp [h0 x hx]) n).congr (fun p => ?_) ?_
  · rw [dotProduct, Finset.mul_sum]; rfl
  · rw [Finset.sum_comm]; rfl

/-- `∫ |e^{ik·p} - 1|² |ψ̂(p)|² dp` as a sum over the lattice. -/
theorem first_int (Ω : Finset Z2) (ψ : Z2 → Fin 2 → ℂ) (h0 : ∀ x, x ∉ Ω → ψ x = 0) (k : Z2) :
    HasInt (volume : Measure (TorMom 2))
      (fun p => ‖(UnitAddTorus.mFourier k p : ℂ) - 1‖ ^ 2 * ∑ a, ‖latHatVec ψ p a‖ ^ 2)
      (2 * ∑ y ∈ Ω, sq2 (ψ y) - ∑ y ∈ Ω, (star (ψ y) ⬝ᵥ ψ (y - k)).re - ∑ y ∈ Ω, (star (ψ y) ⬝ᵥ ψ (y + k)).re) := by
  have A := single_int Ω ψ h0
  refine (((HasInt.mul 2 (A 0)).sub (A k)).sub (A (-k))).re.congr (fun p => ?_) ?_
  · have h1 : ∑ a, ‖latHatVec ψ p a‖ ^ 2 = (star (latHatVec ψ p) ⬝ᵥ latHatVec ψ p).re := (dot_self_re _).symm
    rw [h1, ← Complex.re_ofReal_mul, mF_norm]
    congr 1
    rw [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply]
    ring
  · simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.re_sum,
      dot_self_re, sub_neg_eq_add]
    simp only [dot_re_symm (ψ _) (ψ _)]

/-! ### Double integrals -/

/-- `⟨ψ̂(p'), N̂(p' - p) ψ̂(p)⟩`. -/
def kerN (N : Z2 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : Z2 → Fin 2 → ℂ) (z : TorMom 2 × TorMom 2) : ℂ :=
  star (latHatVec ψ z.2) ⬝ᵥ latHatMat N (z.2 - z.1) *ᵥ latHatVec ψ z.1

private lemma dot_expand (u v : Fin 2 → ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    star u ⬝ᵥ A *ᵥ v = ∑ b, ∑ c, star (u b) * A b c * v c := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]

/-- One entry of the kernel of `N` between two scalar functions. -/
private lemma entry_int (Ω : Finset Z2) (f q g : Z2 → ℂ) (hf : ∀ x, x ∉ Ω → f x = 0) (hq : ∀ x, x ∉ Ω → q x = 0)
    (hg : ∀ x, x ∉ Ω → g x = 0) (n m : Z2) :
    HasInt ((volume : Measure (TorMom 2)).prod (volume : Measure (TorMom 2)))
      (fun z => ((UnitAddTorus.mFourier n z.1 : ℂ) * UnitAddTorus.mFourier m z.2) *
        (star (latHat f z.2) * latHat q (z.2 - z.1) * latHat g z.1))
      (∑ y ∈ Ω, star (f (y - m)) * q y * g (y + n)) := by
  have h1 : ∀ y, HasInt ((volume : Measure (TorMom 2)).prod (volume : Measure (TorMom 2)))
      (fun z => ((UnitAddTorus.mFourier (n + y) z.1 : ℂ) * latHat g z.1) *
        ((UnitAddTorus.mFourier (m + -y) z.2 : ℂ) * star (latHat f z.2))) (g (n + y) * star (f (-(m + -y)))) := by
    intro y
    have g1 := hat_int Ω g hg (n + y)
    have f1 := hat_int_star Ω f hf (m + -y)
    refine ⟨g1.1.mul_prod f1.1, ?_⟩
    rw [← g1.2, ← f1.2]
    exact integral_prod_mul (fun p : TorMom 2 => (UnitAddTorus.mFourier (n + y) p : ℂ) * latHat g p)
      (fun p : TorMom 2 => (UnitAddTorus.mFourier (m + -y) p : ℂ) * star (latHat f p))
  refine (HasInt.sum Ω fun y => HasInt.mul (q y) (h1 y)).congr (fun z => ?_) ?_
  · rw [latHat_eq Ω q hq, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mF_sub, neg_neg, UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_add]
    ring
  · refine Finset.sum_congr rfl fun y _ => ?_
    have e1 : -(m + -y) = y - m := by abel
    rw [e1, add_comm n y]
    ring

private lemma mon_int (Ω : Finset Z2) (N : Z2 → Matrix (Fin 2) (Fin 2) ℂ) (hN : ∀ x, x ∉ Ω → N x = 0)
    (ψ : Z2 → Fin 2 → ℂ) (h0 : ∀ x, x ∉ Ω → ψ x = 0) (n m : Z2) :
    HasInt ((volume : Measure (TorMom 2)).prod (volume : Measure (TorMom 2)))
      (fun z => ((UnitAddTorus.mFourier n z.1 : ℂ) * UnitAddTorus.mFourier m z.2) * kerN N ψ z)
      (∑ y ∈ Ω, star (ψ (y - m)) ⬝ᵥ N y *ᵥ ψ (y + n)) := by
  refine (HasInt.sum Finset.univ fun b : Fin 2 => HasInt.sum Finset.univ fun c : Fin 2 =>
    entry_int Ω (fun x => ψ x b) (fun x => N x b c) (fun x => ψ x c) (fun x hx => by simp [h0 x hx])
      (fun x hx => by simp [hN x hx]) (fun x hx => by simp [h0 x hx]) n m).congr (fun z => ?_) ?_
  · rw [kerN, dot_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    rfl
  · symm
    simp only [dot_expand]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- `∬ |e^{ik·(p-p')} - 1|² ⟨ψ̂(p'), N̂(p' - p) ψ̂(p)⟩ dp dp'` as a sum over the lattice. -/
theorem second_int (Ω : Finset Z2) (N : Z2 → Matrix (Fin 2) (Fin 2) ℂ) (hN : ∀ x, x ∉ Ω → N x = 0) (ψ : Z2 → Fin 2 → ℂ)
    (h0 : ∀ x, x ∉ Ω → ψ x = 0) (k : Z2) :
    HasInt ((volume : Measure (TorMom 2)).prod (volume : Measure (TorMom 2)))
      (fun z => ‖(UnitAddTorus.mFourier k (z.1 - z.2) : ℂ) - 1‖ ^ 2 * (kerN N ψ z).re)
      (2 * ∑ y ∈ Ω, (star (ψ y) ⬝ᵥ N y *ᵥ ψ y).re - ∑ y ∈ Ω, (star (ψ (y + k)) ⬝ᵥ N y *ᵥ ψ (y + k)).re -
        ∑ y ∈ Ω, (star (ψ (y - k)) ⬝ᵥ N y *ᵥ ψ (y - k)).re) := by
  have A := mon_int Ω N hN ψ h0
  refine (((HasInt.mul 2 (A 0 0)).sub (A k (-k))).sub (A (-k) k)).re.congr (fun z => ?_) ?_
  · rw [← Complex.re_ofReal_mul, mF_norm, mF_sub k, mF_sub (-k), neg_neg]
    congr 1
    simp only [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply]
    ring
  · simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.re_sum,
      sub_neg_eq_add, add_zero, ← sub_eq_add_neg]

/-! ### Time reversal -/

/-- `(𝒯 ψ)^(p) = 𝒯 (ψ̂(-p))` for functions of finite support. -/
theorem trevHat_latHatVec (Ω : Finset Z2) (ψ : Z2 → Fin 2 → ℂ) (h0 : ∀ x, x ∉ Ω → ψ x = 0) :
    trevHat (latHatVec ψ) = latHatVec fun x => trev (ψ x) := by
  have h : ∀ (f : Z2 → ℂ), (∀ x, x ∉ Ω → f x = 0) → ∀ p : TorMom 2, conj (latHat f (-p)) = latHat (fun x => conj (f x)) p := by
    intro f hf p
    rw [latHat_eq Ω f hf, latHat_eq Ω (fun x => conj (f x)) (fun x hx => by simp [hf x hx]), map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, mF_neg_arg, neg_neg, ← UnitAddTorus.mFourier_neg]
  have hn : ∀ (f : Z2 → ℂ) (p : TorMom 2), latHat (fun x => -f x) p = -latHat f p := by
    intro f p
    simp only [latHat, mul_neg, tsum_neg]
  funext p a
  fin_cases a
  · exact h (fun x => ψ x 1) (fun x hx => by simp [h0 x hx]) p
  · change -conj (latHat (fun x => ψ x 0) (-p)) = latHat (fun x => -conj (ψ x 0)) p
    rw [hn, h (fun x => ψ x 0) (fun x hx => by simp [h0 x hx]) p]

end HubbardPlane
