-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.Radial

/-! # The neighborhood of `|p| = |p + K| = 1` -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set
open scoped ENNReal

private lemma corner_inv_sqrt_integral (X : ℝ) (hX : 0 < X) :
    (∫⁻ s in Ioo 0 X, ENNReal.ofReal (1 / √s)) = ENNReal.ofReal (2 * √X) := by
  have hi :
      IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 X := by
    first
    | apply intervalIntegral.intervalIntegrable_rpow' <;> norm_num
    | apply intervalIntegrable_rpow' <;> norm_num
  have hioc :
      IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Ioc 0 X) := by
    first
    | exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hX.le).mp hi
    | exact (intervalIntegral.intervalIntegrable_iff_integrableOn_Ioc_of_le hX.le).mp hi
    | exact hi.1
  have hint :
      IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Ioo 0 X) :=
    hioc.mono_set Ioo_subset_Ioc_self
  have hval :
      (∫ s in Ioo 0 X, s ^ (-(1 / 2 : ℝ))) = 2 * √X := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hX.le]
    first
    | rw [integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ)))]
    | rw [intervalIntegral.integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ)))]
    norm_num [Real.sqrt_eq_rpow] <;> ring
  calc
    (∫⁻ s in Ioo 0 X, ENNReal.ofReal (1 / √s)) =
        ∫⁻ s in Ioo 0 X, ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      congr 1
      rw [Real.sqrt_eq_rpow, Real.rpow_neg (le_of_lt hs.1), one_div]
    _ = ENNReal.ofReal (∫ s in Ioo 0 X, s ^ (-(1 / 2 : ℝ))) := by
      symm
      apply ofReal_integral_eq_lintegral_ofReal hint
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact Real.rpow_nonneg (le_of_lt hs.1) _
    _ = ENNReal.ofReal (2 * √X) := by rw [hval]

private lemma corner_reciprocal_bound {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    1 / (s + t) ≤ (1 / 2 : ℝ) * ((1 / √s) * (1 / √t)) := by
  have hsr : 0 < √s := Real.sqrt_pos.2 hs
  have htr : 0 < √t := Real.sqrt_pos.2 ht
  have hden : 0 < 2 * √s * √t := by positivity
  have hmean : 2 * √s * √t ≤ s + t := by
    nlinarith only [
      sq_nonneg (√s - √t),
      Real.sq_sqrt (le_of_lt hs),
      Real.sq_sqrt (le_of_lt ht)]
  calc
    1 / (s + t) ≤ 1 / (2 * √s * √t) :=
      one_div_le_one_div_of_le hden hmean
    _ = (1 / 2 : ℝ) * ((1 / √s) * (1 / √t)) := by
      field_simp [ne_of_gt hsr, ne_of_gt htr] <;> ring

private lemma corner_integral_sqrt_bound (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    ∫⁻ z in Ioo 0 X ×ˢ Ioo 0 Y, ENNReal.ofReal (1 / (z.1 + z.2)) ≤
      ENNReal.ofReal (2 * √X * √Y) := by
  let f : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (1 / √s)
  have hf : Measurable f := by
    dsimp [f]
    fun_prop
  have hinner (s : ℝ) :
      (∫⁻ t in Ioo 0 Y, f s * f t) =
        f s * (∫⁻ t in Ioo 0 Y, f t) := by
    apply lintegral_const_mul <;> fun_prop
  have hprod :
      (∫⁻ z in Ioo 0 X ×ˢ Ioo 0 Y, f z.1 * f z.2) =
        (∫⁻ s in Ioo 0 X, f s) * (∫⁻ t in Ioo 0 Y, f t) := by
    rw [Measure.volume_eq_prod]
    simp only [← Measure.prod_restrict, measurableSet_Ioo]
    calc
      _ = ∫⁻ s in Ioo 0 X, ∫⁻ t in Ioo 0 Y, f s * f t := by
        apply lintegral_prod <;> fun_prop
      _ = _ := by
        simp_rw [hinner]
        apply lintegral_mul_const <;> fun_prop
  have hXf : (∫⁻ s in Ioo 0 X, f s) = ENNReal.ofReal (2 * √X) :=
    corner_inv_sqrt_integral X hX
  have hYf : (∫⁻ t in Ioo 0 Y, f t) = ENNReal.ofReal (2 * √Y) :=
    corner_inv_sqrt_integral Y hY
  calc
    (∫⁻ z in Ioo 0 X ×ˢ Ioo 0 Y, ENNReal.ofReal (1 / (z.1 + z.2))) ≤
        ∫⁻ z in Ioo 0 X ×ˢ Ioo 0 Y,
          ENNReal.ofReal (1 / 2 : ℝ) * (f z.1 * f z.2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
      calc
        ENNReal.ofReal (1 / (z.1 + z.2)) ≤
            ENNReal.ofReal ((1 / 2 : ℝ) * ((1 / √z.1) * (1 / √z.2))) :=
          ENNReal.ofReal_le_ofReal (corner_reciprocal_bound hz.1.1 hz.2.1)
        _ = ENNReal.ofReal (1 / 2 : ℝ) * (f z.1 * f z.2) := by
          dsimp only [f]
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / √z.1)]
    _ = ENNReal.ofReal (1 / 2 : ℝ) *
        (∫⁻ z in Ioo 0 X ×ˢ Ioo 0 Y, f z.1 * f z.2) := by
      apply lintegral_const_mul <;> fun_prop
    _ = ENNReal.ofReal (1 / 2 : ℝ) *
        (ENNReal.ofReal (2 * √X) * ENNReal.ofReal (2 * √Y)) := by
      rw [hprod, hXf, hYf]
    _ = ENNReal.ofReal ((1 / 2 : ℝ) * ((2 * √X) * (2 * √Y))) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * √X)]
    _ = ENNReal.ofReal (2 * √X * √Y) := by
      congr 1
      ring

/-- `∫∫ ds dt / (s + t) ≤ 2 √(X Y) ≤ τ X + Y / τ` over `(0, X) × (0, Y)`. -/
theorem corner_integral (X Y τ : ℝ) (hX : 0 < X) (hY : 0 < Y) (hτ : 0 < τ) :
    ∫⁻ z in Ioo 0 X ×ˢ Ioo 0 Y, ENNReal.ofReal (1 / (z.1 + z.2)) ≤
      ENNReal.ofReal (τ * X + Y / τ) := by
  refine (corner_integral_sqrt_bound X Y hX hY).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hsX : (√X) ^ 2 = X := Real.sq_sqrt (le_of_lt hX)
  have hsY : (√Y) ^ 2 = Y := Real.sq_sqrt (le_of_lt hY)
  have hid :
      τ * (τ * X + Y / τ - 2 * √X * √Y) = (τ * √X - √Y) ^ 2 := by
    calc
      τ * (τ * X + Y / τ - 2 * √X * √Y) =
          τ ^ 2 * X + Y - 2 * τ * √X * √Y := by
        field_simp [ne_of_gt hτ] <;> ring
      _ = τ ^ 2 * (√X) ^ 2 + (√Y) ^ 2 - 2 * τ * √X * √Y := by
        rw [hsX, hsY]
      _ = (τ * √X - √Y) ^ 2 := by ring
  have hp : 0 ≤ τ * (τ * X + Y / τ - 2 * √X * √Y) := by
    rw [hid]
    exact sq_nonneg _
  by_contra hn
  have hneg : τ * X + Y / τ - 2 * √X * √Y < 0 := by
    linarith only [lt_of_not_ge hn]
  exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg hτ hneg)

/-- Between two points at distance `κ` the cosine is at most one in absolute value. -/
theorem dSet_cos {κ : ℝ} {z : ℝ × ℝ} (hz : z ∈ dSet κ) :
    0 < z.2 ∧ (z.1 + z.2 - κ ^ 2) ^ 2 ≤ 4 * z.1 * z.2 := by
  have hA : 0 < z.1 := hz.1
  have hd : (z.2 - z.1 - κ ^ 2) ^ 2 < 4 * κ ^ 2 * z.1 := hz.2
  have hc : (z.1 + z.2 - κ ^ 2) ^ 2 < 4 * z.1 * z.2 := by
    nlinarith only [hd]
  have hp : 0 < 4 * z.1 * z.2 :=
    lt_of_le_of_lt (sq_nonneg (z.1 + z.2 - κ ^ 2)) hc
  have hB : 0 < z.2 := by
    by_contra hn
    have hnprod : 4 * z.1 * z.2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hA]) (le_of_not_gt hn)
    exact (not_lt_of_ge hnprod) hp
  exact ⟨hB, le_of_lt hc⟩

private lemma corner_quad_nonneg {A B a b c : ℝ}
    (hA : 0 < A) (hc : c ^ 2 ≤ 4 * A * B) :
    0 ≤ A * a ^ 2 + B * b ^ 2 - a * b * c := by
  have hr : 0 ≤ (4 * A * B - c ^ 2) * b ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg b)
  have hs : 0 ≤ (2 * A * a - b * c) ^ 2 := sq_nonneg _
  have hid :
      4 * A * (A * a ^ 2 + B * b ^ 2 - a * b * c) =
        (2 * A * a - b * c) ^ 2 + (4 * A * B - c ^ 2) * b ^ 2 := by
    ring
  have hp : 0 ≤ 4 * A * (A * a ^ 2 + B * b ^ 2 - a * b * c) := by
    rw [hid]
    exact add_nonneg hs hr
  by_contra hn
  have hn' : A * a ^ 2 + B * b ^ 2 - a * b * c < 0 := lt_of_not_ge hn
  exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg (by linarith only [hA]) hn')

private lemma corner_sgn2_sq (i j : Bool) : sgn2 i j ^ 2 = 1 := by
  cases i <;> cases j <;> norm_num [sgn2]

theorem nSide_nonneg (i j : Bool) {κ : ℝ} {z : ℝ × ℝ} (hz : z ∈ dSet κ) :
    0 ≤ nSide i j z.1 z.2 (κ ^ 2) := by
  have hc :
      (sgn2 i j * (z.1 + z.2 - κ ^ 2)) ^ 2 ≤ 4 * z.1 * z.2 := by
    rw [mul_pow, corner_sgn2_sq i j, one_mul]
    exact (dSet_cos hz).2
  have hq := corner_quad_nonneg
    (a := ySide i z.1) (b := ySide j z.2)
    (show 0 < z.1 from hz.1) hc
  unfold nSide
  nlinarith only [hq]

private lemma corner_nSide_le_twice (i j : Bool) {κ : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ dSet κ) :
    nSide i j z.1 z.2 (κ ^ 2) ≤
      2 * (z.1 * ySide i z.1 ^ 2 + z.2 * ySide j z.2 ^ 2) := by
  have hc :
      (-(sgn2 i j * (z.1 + z.2 - κ ^ 2))) ^ 2 ≤ 4 * z.1 * z.2 := by
    rw [neg_sq, mul_pow, corner_sgn2_sq i j, one_mul]
    exact (dSet_cos hz).2
  have hq := corner_quad_nonneg
    (a := ySide i z.1) (b := ySide j z.2)
    (show 0 < z.1 from hz.1) hc
  unfold nSide
  nlinarith only [hq]

private lemma corner_yIn_energy {A : ℝ} (hA : A ≤ 1) :
    A * yIn A ^ 2 ≤ 0.038025 * (1 - A) := by
  dsimp [yIn]
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hA)]
  nlinarith only [sq_nonneg (1 - A)]

private lemma corner_yOut_factor_bounds {A : ℝ} (h1 : 1 ≤ A) (h2 : A ≤ 1.1) :
    0 ≤ 1 + 1 / (2 * A) - 0.5355 / A ^ 2 ∧
      1 + 1 / (2 * A) - 0.5355 / A ^ 2 ≤ 1.0121 := by
  have hA : 0 < A := by linarith only [h1]
  let q : ℝ := 1 / A
  have hq0 : 0 ≤ q := by
    dsimp [q]
    positivity
  have hql : (10 / 11 : ℝ) ≤ q := by
    dsimp [q]
    apply (le_div_iff₀ hA).2
    nlinarith only [h2]
  have hqu : q ≤ 1 := by
    dsimp [q]
    apply (div_le_iff₀ hA).2
    nlinarith only [h1]
  have hf :
      1 + 1 / (2 * A) - 0.5355 / A ^ 2 = 1 + q / 2 - 0.5355 * q ^ 2 := by
    dsimp [q]
    field_simp [ne_of_gt hA] <;> ring
  have hq2 : q ^ 2 ≤ 1 := by
    have hp : 0 ≤ (1 - q) * (1 + q) :=
      mul_nonneg (sub_nonneg.mpr hqu) (by linarith only [hq0])
    nlinarith only [hp]
  have hdec : 0 ≤ (q - 10 / 11) * (0.5355 * (q + 10 / 11) - 1 / 2) :=
    mul_nonneg (sub_nonneg.mpr hql) (by nlinarith only [hql])
  rw [hf]
  constructor
  · nlinarith only [hq0, hq2]
  · nlinarith only [hdec]

private lemma corner_yOut_nonneg {A : ℝ} (h1 : 1 ≤ A) (h2 : A ≤ 1.1) :
    0 ≤ yOut A := by
  unfold yOut
  exact mul_nonneg (Real.sqrt_nonneg _) (corner_yOut_factor_bounds h1 h2).1

private lemma corner_yOut_energy {A : ℝ} (h1 : 1 ≤ A) (h2 : A ≤ 1.1) :
    A * yOut A ^ 2 ≤ 0.3565 * (A - 1) := by
  have hA : 0 < A := by linarith only [h1]
  let f : ℝ := 1 + 1 / (2 * A) - 0.5355 / A ^ 2
  have hf0 : 0 ≤ f := (corner_yOut_factor_bounds h1 h2).1
  have hf1 : f ≤ 1.0121 := (corner_yOut_factor_bounds h1 h2).2
  have hq : 1 / A ≤ 1 := by
    apply (div_le_iff₀ hA).2
    nlinarith only [h1]
  have hrad : 0 ≤ theta0 * (1 - 1 / A) :=
    mul_nonneg (by norm_num [theta0]) (by linarith only [hq])
  have hs : (√(theta0 * (1 - 1 / A))) ^ 2 = theta0 * (1 - 1 / A) :=
    Real.sq_sqrt hrad
  have hAid : A * (theta0 * (1 - 1 / A)) = theta0 * (A - 1) := by
    field_simp [ne_of_gt hA] <;> ring
  have hid : A * yOut A ^ 2 = (theta0 * f ^ 2) * (A - 1) := by
    calc
      A * yOut A ^ 2 = (A * (theta0 * (1 - 1 / A))) * f ^ 2 := by
        dsimp [yOut, f]
        rw [mul_pow, hs]
        ring
      _ = (theta0 * f ^ 2) * (A - 1) := by
        rw [hAid]
        ring
  have hfsq : f ^ 2 ≤ (1.0121 : ℝ) ^ 2 := by
    have hp : 0 ≤ (1.0121 - f) * (1.0121 + f) :=
      mul_nonneg (sub_nonneg.mpr hf1) (by linarith only [hf0])
    nlinarith only [hp]
  have hc : theta0 * f ^ 2 ≤ 0.3565 := by
    dsimp [theta0]
    nlinarith only [hfsq]
  rw [hid]
  exact mul_le_mul_of_nonneg_right hc (by linarith only [h1])

private lemma corner_mixed_bound {P Q t u v : ℝ}
    (hQ : 0 ≤ Q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hPa : P ≤ 0.038025 * u) (hQb : Q ≤ 0.3565 * v)
    (ht : t ^ 2 ≤ 4 * P * Q) :
    P + Q + t ≤ 0.3946 * (u + v) := by
  have hPQ : P * Q ≤ (0.038025 * u) * (0.3565 * v) :=
    mul_le_mul hPa hQb hQ (by positivity)
  have ht2 : t ^ 2 ≤ (0.3565 * u + 0.038025 * v) ^ 2 := by
    nlinarith only [ht, hPQ, sq_nonneg (0.3565 * u - 0.038025 * v)]
  have hw : 0 ≤ 0.3565 * u + 0.038025 * v := by positivity
  have htbound : t ≤ 0.3565 * u + 0.038025 * v := by
    by_contra hn
    have hlt : 0.3565 * u + 0.038025 * v < t := lt_of_not_ge hn
    have hp :
        0 < (t - (0.3565 * u + 0.038025 * v)) *
          (t + (0.3565 * u + 0.038025 * v)) :=
      mul_pos (by linarith only [hlt]) (by linarith only [hlt, hw])
    nlinarith only [ht2, hp]
  linarith only [hPa, hQb, htbound, hu, hv]

private lemma corner_outside_bound {A B k h a b : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hh : 1 ≤ h) (hk : k ≤ 2 * h)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    A * a ^ 2 + B * b ^ 2 - a * b * (A + B - k) ≤
      h * (A * a ^ 2 + B * b ^ 2) := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hcross : (k - A - B) * (a * b) ≤ (2 * (h - 1)) * (a * b) :=
    mul_le_mul_of_nonneg_right (by linarith only [hk, hA, hB]) hab
  have hEa : 0 ≤ (A - 1) * a ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hA) (sq_nonneg a)
  have hEb : 0 ≤ (B - 1) * b ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hB) (sq_nonneg b)
  have hE : 2 * (a * b) ≤ A * a ^ 2 + B * b ^ 2 := by
    nlinarith only [hEa, hEb, sq_nonneg (a - b)]
  have hscaled :=
    mul_le_mul_of_nonneg_left hE (show 0 ≤ h - 1 by linarith only [hh])
  nlinarith only [hcross, hscaled]

theorem corner_in_in {κ : ℝ} {z : ℝ × ℝ} (hz : z ∈ dSet κ)
    (h1 : z.1 ≤ 1) (h2 : z.2 ≤ 1) :
    nSide true true z.1 z.2 (κ ^ 2) ≤ 0.07605 * ((1 - z.1) + (1 - z.2)) := by
  have hn :
      nSide true true z.1 z.2 (κ ^ 2) ≤
        2 * (z.1 * yIn z.1 ^ 2 + z.2 * yIn z.2 ^ 2) := by
    simpa [ySide] using corner_nSide_le_twice true true hz
  have hE1 := corner_yIn_energy h1
  have hE2 := corner_yIn_energy h2
  linarith only [hn, hE1, hE2]

theorem corner_in_out {κ : ℝ} {z : ℝ × ℝ} (hz : z ∈ dSet κ)
    (h1 : z.1 ≤ 1) (h2 : 1 ≤ z.2) (h3 : z.2 ≤ 1.1) :
    nSide true false z.1 z.2 (κ ^ 2) ≤ 0.3946 * ((1 - z.1) + (z.2 - 1)) := by
  have hQ : 0 ≤ z.2 * yOut z.2 ^ 2 :=
    mul_nonneg (by linarith only [h2]) (sq_nonneg _)
  have hcross :
      (yIn z.1 * yOut z.2 * (z.1 + z.2 - κ ^ 2)) ^ 2 ≤
        4 * (z.1 * yIn z.1 ^ 2) * (z.2 * yOut z.2 ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right (dSet_cos hz).2
      (mul_nonneg (sq_nonneg (yIn z.1)) (sq_nonneg (yOut z.2)))
    convert hmul using 1 <;> ring
  have hbound := corner_mixed_bound hQ
    (show 0 ≤ 1 - z.1 by linarith only [h1])
    (show 0 ≤ z.2 - 1 by linarith only [h2])
    (corner_yIn_energy h1) (corner_yOut_energy h2 h3) hcross
  simpa [nSide, ySide, sgn2] using hbound

theorem corner_out_out {κ h : ℝ} {z : ℝ × ℝ} (hz : z ∈ dSet κ)
    (h1 : 1 ≤ z.1) (h2 : z.1 ≤ 1.1) (h3 : 1 ≤ z.2)
    (h4 : z.2 ≤ 1.1) (hh : 1 ≤ h) (hκ : κ ^ 2 ≤ 2 * h) :
    nSide false false z.1 z.2 (κ ^ 2) ≤
      0.357 * h * ((z.1 - 1) + (z.2 - 1)) := by
  have hn :
      nSide false false z.1 z.2 (κ ^ 2) ≤
        h * (z.1 * yOut z.1 ^ 2 + z.2 * yOut z.2 ^ 2) := by
    simpa [nSide, ySide, sgn2] using
      corner_outside_bound h1 h3 hh hκ
        (corner_yOut_nonneg h1 h2) (corner_yOut_nonneg h3 h4)
  have hE :
      z.1 * yOut z.1 ^ 2 + z.2 * yOut z.2 ^ 2 ≤
        0.3565 * ((z.1 - 1) + (z.2 - 1)) := by
    linarith only [corner_yOut_energy h1 h2, corner_yOut_energy h3 h4]
  calc
    nSide false false z.1 z.2 (κ ^ 2) ≤
        h * (z.1 * yOut z.1 ^ 2 + z.2 * yOut z.2 ^ 2) := hn
    _ ≤ h * (0.3565 * ((z.1 - 1) + (z.2 - 1))) :=
      mul_le_mul_of_nonneg_left hE (by linarith only [hh])
    _ ≤ 0.357 * h * ((z.1 - 1) + (z.2 - 1)) := by
      have hp : 0 ≤ h * ((z.1 - 1) + (z.2 - 1)) :=
        mul_nonneg (by linarith only [hh]) (by linarith only [h1, h3])
      nlinarith only [hp]

/-- The same without a condition on `κ`. -/
theorem corner_out_out' {κ : ℝ} {z : ℝ × ℝ} (hz : z ∈ dSet κ)
    (h1 : 1 ≤ z.1) (h2 : z.1 ≤ 1.1) (h3 : 1 ≤ z.2)
    (h4 : z.2 ≤ 1.1) :
    nSide false false z.1 z.2 (κ ^ 2) ≤ 0.714 * ((z.1 - 1) + (z.2 - 1)) := by
  have hn :
      nSide false false z.1 z.2 (κ ^ 2) ≤
        2 * (z.1 * yOut z.1 ^ 2 + z.2 * yOut z.2 ^ 2) := by
    simpa [ySide] using corner_nSide_le_twice false false hz
  have hE1 := corner_yOut_energy h1 h2
  have hE2 := corner_yOut_energy h3 h4
  linarith only [hn, hE1, hE2, h1, h3]

end HubbardFerro.Cert3D
