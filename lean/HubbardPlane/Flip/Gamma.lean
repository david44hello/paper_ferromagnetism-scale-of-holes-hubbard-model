-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Limit.Defs

/-! # The energy of a dipole on `ℤ²` (Section 4)

In momentum space the energy of the field of a dipole is `∫ 4 sin² p_a / ∑_b (2 - 2 cos p_b) dp / (2π)² = 2 γ` with `γ = 1 - 2 / π`. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open MeasureTheory
open HubbardTexture (TorMom)

/-- `∑_a (2 - 2 cos p_a)` at the momentum `p = 2π t`. -/
def latSymbol (t : TorMom 2) : ℝ := ∑ a, ‖(UnitAddTorus.mFourier (stepZ 1 a) t : ℂ) - 1‖ ^ 2

/-- `4 sin² p_a` at the momentum `p = 2π t`. -/
def dipSymbol (a : Fin 2) (t : TorMom 2) : ℝ :=
  ‖(UnitAddTorus.mFourier (stepZ 1 a) t : ℂ) - UnitAddTorus.mFourier (-stepZ 1 a) t‖ ^ 2

/-! ### Algebra -/

/-- The derivative of `(p + 2 arctan (r sin p / (1 - r cos p))) / S`, with `x = cos p` and `y = sin p`. -/
private lemma de_alg1 (r S c x y : ℝ) (hxy : y ^ 2 + x ^ 2 = 1) (hS : 0 < S) (hr : r ^ 2 + r * S = 1)
    (hr0 : 0 < r) (hc : c = 2 * r + S) (h1 : 0 < 1 - r * x) (h2 : 0 < c - 2 * x) :
    (1 + 2 * (1 / (1 + (r * y / (1 - r * x)) ^ 2) *
      ((r * x * (1 - r * x) - r * y * (-(r * -y))) / (1 - r * x) ^ 2))) / S = 1 / (c - 2 * x) := by
  have hd : (1 - r * x) ^ 2 + (r * y) ^ 2 = r * (c - 2 * x) := by
    rw [hc]; linear_combination r ^ 2 * hxy - hr
  have hd0 : 0 < r * (c - 2 * x) := mul_pos hr0 h2
  have h2' : c - 2 * x ≠ 0 := h2.ne'
  have hD : (1 - r * x) ^ 2 ≠ 0 := pow_ne_zero 2 h1.ne'
  have e1 : 1 + (r * y / (1 - r * x)) ^ 2 = r * (c - 2 * x) / (1 - r * x) ^ 2 := by
    rw [← hd, div_pow, add_div, div_self hD]
  have e3 : r * x * (1 - r * x) - r * y * (-(r * -y)) = r * x - r ^ 2 := by
    linear_combination (-r ^ 2) * hxy
  have e2 : 1 / (1 + (r * y / (1 - r * x)) ^ 2) *
      ((r * x * (1 - r * x) - r * y * (-(r * -y))) / (1 - r * x) ^ 2) = (r * x - r ^ 2) / (r * (c - 2 * x)) := by
    rw [e1, e3, one_div_div, div_mul_div_comm, mul_comm (r * (c - 2 * x)) ((1 - r * x) ^ 2),
      mul_div_mul_left _ _ hD]
  have e4 : (r * x - r ^ 2) / (r * (c - 2 * x)) = (x - r) / (c - 2 * x) := by
    rw [div_eq_div_iff hd0.ne' h2']; ring
  rw [e2, div_eq_div_iff hS.ne' h2']
  rw [e4]
  have e5 : (1 + 2 * ((x - r) / (c - 2 * x))) * (c - 2 * x) = (c - 2 * x) + 2 * (x - r) := by
    rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h2']
  rw [e5, hc]; ring

/-- The derivative of `2 x R - 4 arctan (x / R)` with `x = cos (u / 2)`, `y = sin (u / 2)` and `R = (1 + y²)^{1/2}`. -/
private lemma de_alg2 (x y R : ℝ) (hxy : y ^ 2 + x ^ 2 = 1) (hR : 0 < R) (hR2 : R ^ 2 = 1 + y * y) :
    2 * ((-y * (1 / 2)) * R + x * ((x * (1 / 2) * y + y * (x * (1 / 2))) / (2 * R))) -
      4 * (1 / (1 + (x / R) ^ 2) *
        (((-y * (1 / 2)) * R - x * ((x * (1 / 2) * y + y * (x * (1 / 2))) / (2 * R))) / R ^ 2)) =
      2 * x ^ 2 * (y / R) := by
  have hR' := hR.ne'
  have e1 : 1 + (x / R) ^ 2 = 2 / R ^ 2 := by
    have : R ^ 2 + x ^ 2 = 2 := by linear_combination hR2 + hxy
    rw [← this, div_pow, add_div, div_self (pow_ne_zero 2 hR')]
  have eQ : (x * (1 / 2) * y + y * (x * (1 / 2))) / (2 * R) = x * y * (1 / 2) / R := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hR') hR']; ring
  have eT : x * (x * y * (1 / 2) / R) * R = x * (x * y * (1 / 2)) := by
    rw [mul_assoc x (x * y * (1 / 2) / R) R, div_mul_cancel₀ _ hR']
  have e2 : (-y * (1 / 2)) * R - x * (x * y * (1 / 2) / R) = -y / R := by
    rw [eq_div_iff hR', sub_mul]
    linear_combination (-y / 2) * hR2 + (-y / 2) * hxy - eT
  have e3 : (-y * (1 / 2)) * R + x * (x * y * (1 / 2) / R) = y * (x ^ 2 - 1) / R := by
    rw [eq_div_iff hR', add_mul]
    linear_combination (-y / 2) * hR2 + (-y / 2) * hxy + eT
  have e4 : 1 / (2 / R ^ 2) * (-y / R / R ^ 2) = -y / R / 2 := by
    rw [one_div_div, div_mul_div_comm, mul_comm (2 : ℝ) (R ^ 2), mul_div_mul_left _ _ (pow_ne_zero 2 hR')]
  rw [eQ, e1, e2, e3, e4]
  ring

/-- The square root in the second integral. -/
private lemma de_alg3 (C x y R : ℝ) (hxy : y ^ 2 + x ^ 2 = 1) (hC : C = 2 * x ^ 2 - 1) (hy : 0 ≤ y) (hR : 0 < R)
    (hR2 : R ^ 2 = 1 + y * y) : (1 + C) * Real.sqrt ((1 - C) / (3 - C)) = 2 * x ^ 2 * (y / R) := by
  have h1 : 1 - C = 2 * y ^ 2 := by rw [hC]; linear_combination -2 * hxy
  have h2 : 3 - C = 2 * R ^ 2 := by rw [hC, hR2]; linear_combination -2 * hxy
  have h3 : (1 - C) / (3 - C) = (y / R) ^ 2 := by
    rw [h1, h2, div_pow, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  rw [h3, Real.sqrt_sq (div_nonneg hy hR.le), hC]
  ring

/-- The first integral, with its factor. -/
private lemma de_alg4 (X s q : ℝ) (hq : q ≠ 0) (hs : s ^ 2 + X ^ 2 = 1) (hX : X < 1) :
    4 * s ^ 2 * (q⁻¹ * (q / Real.sqrt ((4 - 2 * X) ^ 2 - 4))) =
      2 * ((1 + X) * Real.sqrt ((1 - X) / (3 - X))) := by
  have h1 : 0 < 1 - X := by linarith
  have h3 : 0 < 3 - X := by linarith
  have hT : 0 < Real.sqrt ((1 - X) / (3 - X)) := Real.sqrt_pos.2 (div_pos h1 h3)
  have hT2 : Real.sqrt ((1 - X) / (3 - X)) ^ 2 = (1 - X) / (3 - X) := Real.sq_sqrt (div_pos h1 h3).le
  generalize Real.sqrt ((1 - X) / (3 - X)) = T at hT hT2 ⊢
  have hT3 : T ^ 2 * (3 - X) = 1 - X := by
    rw [hT2, div_mul_cancel₀ _ h3.ne']
  have e1 : (4 - 2 * X) ^ 2 - 4 = (2 * (3 - X) * T) ^ 2 := by
    linear_combination (-4 * (3 - X)) * hT3
  have hp : 0 < 2 * (3 - X) * T := mul_pos (mul_pos two_pos h3) hT
  rw [e1, Real.sqrt_sq hp.le, ← mul_div_assoc, inv_mul_cancel₀ hq, mul_one_div, div_eq_iff hp.ne']
  linear_combination 4 * hs - 4 * (1 + X) * hT3

/-! ### The integral over the second momentum -/

/-- The integral over the second momentum: `(2π)⁻¹ ∫ dp / (c - 2 cos p) = (c² - 4)^{-1/2}` for `c > 2`. -/
theorem integral_inv_cos (c : ℝ) (hc : 2 < c) :
    ∫ p in (-Real.pi)..Real.pi, 1 / (c - 2 * Real.cos p) = 2 * Real.pi / Real.sqrt (c ^ 2 - 4) := by
  have hpos : 0 < c ^ 2 - 4 := by nlinarith
  have hS : 0 < Real.sqrt (c ^ 2 - 4) := Real.sqrt_pos.2 hpos
  have hS2 : Real.sqrt (c ^ 2 - 4) ^ 2 = c ^ 2 - 4 := Real.sq_sqrt hpos.le
  generalize Real.sqrt (c ^ 2 - 4) = S at hS hS2 ⊢
  obtain ⟨r, hr⟩ : ∃ r : ℝ, c = 2 * r + S := ⟨(c - S) / 2, by ring⟩
  have hrS : r ^ 2 + r * S = 1 := by
    rw [hr] at hS2; linear_combination (-1 / 4 : ℝ) * hS2
  have hSc : S < c := lt_of_pow_lt_pow_left₀ 2 (by linarith) (by rw [hS2]; linarith)
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by nlinarith [mul_pos hr0 hS]
  have h2 : ∀ p : ℝ, 0 < c - 2 * Real.cos p := fun p => by linarith [Real.cos_le_one p]
  have h1 : ∀ p : ℝ, 0 < 1 - r * Real.cos p := fun p => by
    nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one p) hr0.le]
  have hder : ∀ p ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun p : ℝ => (p + 2 * Real.arctan (r * Real.sin p / (1 - r * Real.cos p))) / S)
        (1 / (c - 2 * Real.cos p)) p := by
    intro p _
    have d1 : HasDerivAt (fun p : ℝ => r * Real.sin p) (r * Real.cos p) p := (Real.hasDerivAt_sin p).const_mul r
    have d2 : HasDerivAt (fun p : ℝ => 1 - r * Real.cos p) (-(r * -Real.sin p)) p :=
      ((Real.hasDerivAt_cos p).const_mul r).const_sub 1
    have d3 : HasDerivAt (fun p : ℝ => r * Real.sin p / (1 - r * Real.cos p))
        ((r * Real.cos p * (1 - r * Real.cos p) - r * Real.sin p * (-(r * -Real.sin p))) /
          (1 - r * Real.cos p) ^ 2) p := d1.fun_div d2 (h1 p).ne'
    have d4 : HasDerivAt (fun p : ℝ => 2 * Real.arctan (r * Real.sin p / (1 - r * Real.cos p)))
        (2 * (1 / (1 + (r * Real.sin p / (1 - r * Real.cos p)) ^ 2) *
          ((r * Real.cos p * (1 - r * Real.cos p) - r * Real.sin p * (-(r * -Real.sin p))) /
            (1 - r * Real.cos p) ^ 2))) p := d3.arctan.const_mul 2
    have d5 : HasDerivAt (fun p : ℝ => p + 2 * Real.arctan (r * Real.sin p / (1 - r * Real.cos p)))
        (1 + 2 * (1 / (1 + (r * Real.sin p / (1 - r * Real.cos p)) ^ 2) *
          ((r * Real.cos p * (1 - r * Real.cos p) - r * Real.sin p * (-(r * -Real.sin p))) /
            (1 - r * Real.cos p) ^ 2))) p := (hasDerivAt_id p).add d4
    exact (d5.div_const S).congr_deriv
      (de_alg1 r S c (Real.cos p) (Real.sin p) (Real.sin_sq_add_cos_sq p) hS hrS hr0 hr (h1 p) (h2 p))
  have hcont : Continuous fun p : ℝ => 1 / (c - 2 * Real.cos p) :=
    continuous_const.div (continuous_const.sub (continuous_const.mul Real.continuous_cos)) fun p => (h2 p).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable _ _)]
  simp only [Real.sin_neg, Real.sin_pi, neg_zero, mul_zero, zero_div, Real.arctan_zero]
  ring

/-! ### The integral over the first momentum -/

/-- The remaining integral over the first momentum. -/
theorem integral_dipole :
    ∫ u in (0 : ℝ)..Real.pi, (1 + Real.cos u) * Real.sqrt ((1 - Real.cos u) / (3 - Real.cos u)) = Real.pi - 2 := by
  have hq : ∀ u : ℝ, 0 < 1 + Real.sin (u / 2) * Real.sin (u / 2) := fun u => by
    nlinarith [mul_self_nonneg (Real.sin (u / 2))]
  have hR : ∀ u : ℝ, 0 < Real.sqrt (1 + Real.sin (u / 2) * Real.sin (u / 2)) := fun u => Real.sqrt_pos.2 (hq u)
  have hR2 : ∀ u : ℝ, Real.sqrt (1 + Real.sin (u / 2) * Real.sin (u / 2)) ^ 2 =
      1 + Real.sin (u / 2) * Real.sin (u / 2) := fun u => Real.sq_sqrt (hq u).le
  have hcongr : ∫ u in (0 : ℝ)..Real.pi, (1 + Real.cos u) * Real.sqrt ((1 - Real.cos u) / (3 - Real.cos u)) =
      ∫ u in (0 : ℝ)..Real.pi, 2 * Real.cos (u / 2) ^ 2 *
        (Real.sin (u / 2) / Real.sqrt (1 + Real.sin (u / 2) * Real.sin (u / 2))) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hu
    have hC : Real.cos u = 2 * Real.cos (u / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; congr 1; ring
    exact de_alg3 (Real.cos u) (Real.cos (u / 2)) (Real.sin (u / 2)) _ (Real.sin_sq_add_cos_sq _) hC
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.1]) (by linarith [hu.2, Real.pi_pos])) (hR u) (hR2 u)
  have hder : ∀ u ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun u : ℝ => 2 * (Real.cos (u / 2) * Real.sqrt (1 + Real.sin (u / 2) * Real.sin (u / 2))) -
          4 * Real.arctan (Real.cos (u / 2) / Real.sqrt (1 + Real.sin (u / 2) * Real.sin (u / 2))))
        (2 * Real.cos (u / 2) ^ 2 *
          (Real.sin (u / 2) / Real.sqrt (1 + Real.sin (u / 2) * Real.sin (u / 2)))) u := by
    intro u _
    have d0 : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) u := (hasDerivAt_id u).div_const 2
    have dx : HasDerivAt (fun u : ℝ => Real.cos (u / 2)) (-Real.sin (u / 2) * (1 / 2)) u := d0.cos
    have dy : HasDerivAt (fun u : ℝ => Real.sin (u / 2)) (Real.cos (u / 2) * (1 / 2)) u := d0.sin
    have dq : HasDerivAt (fun u : ℝ => 1 + Real.sin (u / 2) * Real.sin (u / 2))
        (Real.cos (u / 2) * (1 / 2) * Real.sin (u / 2) + Real.sin (u / 2) * (Real.cos (u / 2) * (1 / 2))) u :=
      (dy.mul dy).const_add 1
    have dR := dq.sqrt (hq u).ne'
    have dA := ((dx.mul dR).const_mul 2).sub (((dx.fun_div dR (hR u).ne').arctan).const_mul 4)
    exact dA.congr_deriv (de_alg2 (Real.cos (u / 2)) (Real.sin (u / 2))
      (Real.sqrt (1 + Real.sin (u / 2) * Real.sin (u / 2))) (Real.sin_sq_add_cos_sq _) (hR u) (hR2 u))
  have cs : Continuous fun u : ℝ => Real.sin (u / 2) := Real.continuous_sin.comp (continuous_id.div_const 2)
  have cc : Continuous fun u : ℝ => Real.cos (u / 2) := Real.continuous_cos.comp (continuous_id.div_const 2)
  have hcont : Continuous fun u : ℝ => 2 * Real.cos (u / 2) ^ 2 *
      (Real.sin (u / 2) / Real.sqrt (1 + Real.sin (u / 2) * Real.sin (u / 2))) :=
    (continuous_const.mul (cc.pow 2)).mul
      (cs.div (Real.continuous_sqrt.comp (continuous_const.add (cs.mul cs))) fun u => (hR u).ne')
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable _ _)]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_div, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero,
    add_zero, Real.sqrt_one, div_one, Real.arctan_zero, Real.arctan_one, mul_one]
  ring

/-! ### The two symbols on the circle -/

open scoped ComplexConjugate

/-- `|e^{ip} - 1|²`. -/
private def deW (x : UnitAddCircle) : ℝ := ‖(fourier 1 x : ℂ) - 1‖ ^ 2

/-- `|e^{ip} - e^{-ip}|²`. -/
private def deD (x : UnitAddCircle) : ℝ := ‖(fourier 1 x : ℂ) - conj (fourier 1 x : ℂ)‖ ^ 2

private lemma de_step (a : Fin 2) (t : TorMom 2) :
    (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ) = fourier 1 (t a) := by
  have h : stepZ 1 a = Pi.single a (1 : ℤ) := by simp [stepZ]
  rw [h]
  exact UnitAddTorus.mFourier_single t a

private lemma de_lat (t : TorMom 2) : latSymbol t = deW (t 0) + deW (t 1) := by
  unfold latSymbol deW
  rw [Fin.sum_univ_two, de_step 0 t, de_step 1 t]

private lemma de_dip (a : Fin 2) (t : TorMom 2) : dipSymbol a t = deD (t a) := by
  unfold dipSymbol deD
  rw [UnitAddTorus.mFourier_neg, de_step a t]

private lemma de_W_nonneg (x : UnitAddCircle) : 0 ≤ deW x := sq_nonneg _

private lemma de_D_nonneg (x : UnitAddCircle) : 0 ≤ deD x := sq_nonneg _

private lemma de_D_le (x : UnitAddCircle) : deD x ≤ 4 * deW x := by
  unfold deD deW
  generalize (fourier 1 x : ℂ) = z
  have h1 : ‖conj z - 1‖ = ‖z - 1‖ := by
    have h : conj z - 1 = conj (z - 1) := by rw [map_sub, map_one]
    rw [h, Complex.norm_conj]
  have h2 : ‖z - conj z‖ ≤ ‖z - 1‖ + ‖conj z - 1‖ := by
    have h : z - conj z = (z - 1) - (conj z - 1) := by ring
    rw [h]
    exact norm_sub_le _ _
  rw [h1] at h2
  nlinarith [norm_nonneg (z - conj z), norm_nonneg (z - 1)]

private lemma de_W_cont : Continuous deW := by
  have h : Continuous fun x : UnitAddCircle => (fourier 1 x : ℂ) := map_continuous _
  show Continuous fun x : UnitAddCircle => ‖(fourier 1 x : ℂ) - 1‖ ^ 2
  exact (h.sub continuous_const).norm.pow 2

private lemma de_D_cont : Continuous deD := by
  have h : Continuous fun x : UnitAddCircle => (fourier 1 x : ℂ) := map_continuous _
  show Continuous fun x : UnitAddCircle => ‖(fourier 1 x : ℂ) - conj (fourier 1 x : ℂ)‖ ^ 2
  exact (h.sub (Complex.continuous_conj.comp h)).norm.pow 2

private lemma de_exp (s : ℝ) : (fourier 1 (s : UnitAddCircle) : ℂ) =
    (⟨Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)⟩ : ℂ) := by
  have h : (fourier 1 (s : UnitAddCircle) : ℂ) = Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [h]
  apply Complex.ext
  · exact Complex.exp_ofReal_mul_I_re _
  · exact Complex.exp_ofReal_mul_I_im _

private lemma de_W_coe (s : ℝ) : deW (s : UnitAddCircle) = 2 - 2 * Real.cos (2 * Real.pi * s) := by
  unfold deW
  rw [de_exp, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * s)

private lemma de_D_coe (s : ℝ) : deD (s : UnitAddCircle) = 4 * Real.sin (2 * Real.pi * s) ^ 2 := by
  unfold deD
  rw [de_exp, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

/-! ### The integral over the two momenta -/

/-- The integrand on the product of two circles. -/
private def deG (z : UnitAddCircle × UnitAddCircle) : ℝ := deD z.1 / (deW z.1 + deW z.2)

private lemma de_G_int :
    Integrable deG ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)) := by
  have hm : Measurable deG :=
    (de_D_cont.measurable.comp measurable_fst).div
      ((de_W_cont.measurable.comp measurable_fst).add (de_W_cont.measurable.comp measurable_snd))
  refine Integrable.of_bound hm.aestronglyMeasurable 4 (Filter.Eventually.of_forall fun z => ?_)
  have h1 := de_W_nonneg z.1
  have h2 := de_W_nonneg z.2
  have h3 := de_D_nonneg z.1
  have h4 := de_D_le z.1
  have h5 : 0 ≤ deG z := div_nonneg h3 (add_nonneg h1 h2)
  rw [Real.norm_eq_abs, abs_of_nonneg h5]
  show deD z.1 / (deW z.1 + deW z.2) ≤ 4
  exact div_le_of_le_mul₀ (add_nonneg h1 h2) (by norm_num) (by linarith)

/-- The mean over the second momentum. -/
private def deH (u : ℝ) : ℝ := 2 * ((1 + Real.cos u) * Real.sqrt ((1 - Real.cos u) / (3 - Real.cos u)))

private lemma de_inner_real (u : ℝ) :
    ∫ r in (-1 / 2 : ℝ)..(-1 / 2 + 1), 4 * Real.sin u ^ 2 /
      ((2 - 2 * Real.cos u) + (2 - 2 * Real.cos (2 * Real.pi * r))) = deH u := by
  have hs := Real.sin_sq_add_cos_sq u
  rcases (Real.cos_le_one u).eq_or_lt with h | h
  · have h0 : Real.sin u ^ 2 = 0 := by rw [h] at hs; linarith
    unfold deH
    rw [h0, h]
    simp
  · have hq : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have b1 : 2 * Real.pi * (-1 / 2) = -Real.pi := by ring
    have b2 : 2 * Real.pi * (-1 / 2 + 1) = Real.pi := by ring
    have e1 : ∫ r in (-1 / 2 : ℝ)..(-1 / 2 + 1), 4 * Real.sin u ^ 2 /
        ((2 - 2 * Real.cos u) + (2 - 2 * Real.cos (2 * Real.pi * r))) =
        ∫ r in (-1 / 2 : ℝ)..(-1 / 2 + 1), 4 * Real.sin u ^ 2 *
          (1 / ((4 - 2 * Real.cos u) - 2 * Real.cos (2 * Real.pi * r))) := by
      refine intervalIntegral.integral_congr fun r _ => ?_
      show 4 * Real.sin u ^ 2 / ((2 - 2 * Real.cos u) + (2 - 2 * Real.cos (2 * Real.pi * r))) =
        4 * Real.sin u ^ 2 * (1 / ((4 - 2 * Real.cos u) - 2 * Real.cos (2 * Real.pi * r)))
      have e : (2 - 2 * Real.cos u) + (2 - 2 * Real.cos (2 * Real.pi * r)) =
        (4 - 2 * Real.cos u) - 2 * Real.cos (2 * Real.pi * r) := by ring
      rw [mul_one_div, e]
    have e2 : ∫ r in (-1 / 2 : ℝ)..(-1 / 2 + 1), 1 / ((4 - 2 * Real.cos u) - 2 * Real.cos (2 * Real.pi * r)) =
        (2 * Real.pi)⁻¹ * ∫ p in (-Real.pi)..Real.pi, 1 / ((4 - 2 * Real.cos u) - 2 * Real.cos p) := by
      have h3 := intervalIntegral.integral_comp_mul_left (a := (-1 / 2 : ℝ)) (b := (-1 / 2 + 1 : ℝ))
        (fun p : ℝ => 1 / ((4 - 2 * Real.cos u) - 2 * Real.cos p)) hq
      rw [b1, b2] at h3
      exact h3
    rw [e1, intervalIntegral.integral_const_mul, e2, integral_inv_cos (4 - 2 * Real.cos u) (by linarith)]
    exact de_alg4 (Real.cos u) (Real.sin u) (2 * Real.pi) hq hs h

private lemma de_inner (s : ℝ) :
    ∫ y : UnitAddCircle, deG ((s : UnitAddCircle), y) = deH (2 * Real.pi * s) := by
  refine (UnitAddCircle.intervalIntegral_preimage (-1 / 2)
    fun y : UnitAddCircle => deG ((s : UnitAddCircle), y)).symm.trans ?_
  refine Eq.trans ?_ (de_inner_real (2 * Real.pi * s))
  refine intervalIntegral.integral_congr fun r _ => ?_
  show deD (s : UnitAddCircle) / (deW (s : UnitAddCircle) + deW (r : UnitAddCircle)) =
    4 * Real.sin (2 * Real.pi * s) ^ 2 /
      ((2 - 2 * Real.cos (2 * Real.pi * s)) + (2 - 2 * Real.cos (2 * Real.pi * r)))
  rw [de_D_coe, de_W_coe, de_W_coe]

private lemma de_H_cont : Continuous deH := by
  have h : ∀ u : ℝ, 3 - Real.cos u ≠ 0 := fun u => by
    have h1 := Real.cos_le_one u
    exact ne_of_gt (by linarith)
  show Continuous fun u : ℝ => 2 * ((1 + Real.cos u) * Real.sqrt ((1 - Real.cos u) / (3 - Real.cos u)))
  exact continuous_const.mul ((continuous_const.add Real.continuous_cos).mul
    (Real.continuous_sqrt.comp ((continuous_const.sub Real.continuous_cos).div
      (continuous_const.sub Real.continuous_cos) h)))

private lemma de_H_int : ∫ u in (-Real.pi)..Real.pi, deH u = 4 * (Real.pi - 2) := by
  have h1 : ∫ u in (0 : ℝ)..Real.pi, deH u = 2 * (Real.pi - 2) := by
    unfold deH
    rw [intervalIntegral.integral_const_mul, integral_dipole]
  have h2 : ∫ u in (-Real.pi)..0, deH u = ∫ u in (0 : ℝ)..Real.pi, deH u := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) deH
    rw [neg_zero] at h
    refine h.symm.trans ?_
    refine intervalIntegral.integral_congr fun u _ => ?_
    show deH (-u) = deH u
    unfold deH
    rw [Real.cos_neg]
  have h3 : (∫ u in (-Real.pi)..0, deH u) + (∫ u in (0 : ℝ)..Real.pi, deH u) = ∫ u in (-Real.pi)..Real.pi, deH u :=
    intervalIntegral.integral_add_adjacent_intervals (de_H_cont.intervalIntegrable _ _)
      (de_H_cont.intervalIntegrable _ _)
  rw [← h3, h2, h1]
  ring

private lemma de_G_val :
    ∫ z, deG z ∂((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)) = 2 - 4 / Real.pi := by
  have hq : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have b1 : 2 * Real.pi * (-1 / 2) = -Real.pi := by ring
  have b2 : 2 * Real.pi * (-1 / 2 + 1) = Real.pi := by ring
  have e0 : ∫ z, deG z ∂((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)) =
      ∫ x : UnitAddCircle, ∫ y : UnitAddCircle, deG (x, y) := integral_prod _ de_G_int
  have e1 : ∫ x : UnitAddCircle, ∫ y : UnitAddCircle, deG (x, y) =
      ∫ s in (-1 / 2 : ℝ)..(-1 / 2 + 1), deH (2 * Real.pi * s) :=
    (UnitAddCircle.intervalIntegral_preimage (-1 / 2)
      fun x : UnitAddCircle => ∫ y : UnitAddCircle, deG (x, y)).symm.trans
      (intervalIntegral.integral_congr fun s _ => de_inner s)
  have e2 : ∫ s in (-1 / 2 : ℝ)..(-1 / 2 + 1), deH (2 * Real.pi * s) =
      (2 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi, deH u := by
    have h := intervalIntegral.integral_comp_mul_left (a := (-1 / 2 : ℝ)) (b := (-1 / 2 + 1 : ℝ)) deH hq
    rw [b1, b2] at h
    exact h
  rw [e0, e1, e2, de_H_int]
  have e3 : (2 * Real.pi)⁻¹ * (4 * (Real.pi - 2)) = 2 * (Real.pi * Real.pi⁻¹) - 4 / Real.pi := by ring
  rw [e3, mul_inv_cancel₀ Real.pi_ne_zero, mul_one]

/-- Transport along a measure preserving map. -/
private lemma de_transfer (φ : TorMom 2 → UnitAddCircle × UnitAddCircle)
    (hφ : MeasurePreserving φ (volume : Measure (TorMom 2))
      ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)))
    (q : TorMom 2 → ℝ) (hq : ∀ t, q t = deG (φ t)) :
    Integrable q ∧ ∫ t : TorMom 2, q t = 2 - 4 / Real.pi := by
  obtain rfl : q = deG ∘ φ := funext hq
  refine ⟨(hφ.integrable_comp de_G_int.aestronglyMeasurable).2 de_G_int, ?_⟩
  have hm : AEStronglyMeasurable deG (Measure.map φ (volume : Measure (TorMom 2))) := by
    rw [hφ.map_eq]; exact de_G_int.aestronglyMeasurable
  have h := integral_map hφ.measurable.aemeasurable hm
  rw [hφ.map_eq, de_G_val] at h
  exact h.symm

/-- The energy of the field of a dipole is `2 γ = 2 - 4 / π`. -/
theorem dipole_energy (a : Fin 2) : Integrable (fun t : TorMom 2 => dipSymbol a t / latSymbol t) ∧
    ∫ t : TorMom 2, dipSymbol a t / latSymbol t = 2 - 4 / Real.pi := by
  have m0 : MeasurePreserving (fun t : TorMom 2 => (t 0, t 1)) (volume : Measure (TorMom 2))
      ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)) :=
    volume_preserving_finTwoArrow UnitAddCircle
  have m1 : MeasurePreserving (fun t : TorMom 2 => (t 1, t 0)) (volume : Measure (TorMom 2))
      ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)) :=
    Measure.measurePreserving_swap.comp m0
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  rcases ha with rfl | rfl
  · refine de_transfer _ m0 _ fun t => ?_
    show dipSymbol 0 t / latSymbol t = deG (t 0, t 1)
    rw [de_dip, de_lat]
    rfl
  · refine de_transfer _ m1 _ fun t => ?_
    show dipSymbol 1 t / latSymbol t = deG (t 1, t 0)
    rw [de_dip, de_lat, add_comm (deW (t 0)) (deW (t 1))]
    rfl

end HubbardPlane
