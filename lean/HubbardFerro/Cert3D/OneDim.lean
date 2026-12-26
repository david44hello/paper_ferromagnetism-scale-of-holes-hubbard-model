-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.Radial
public import HubbardTexture.Box.Interp

/-! # Interpolation of the radial function

All interpolations are linear in `A = r²`. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open Set
open scoped BigOperators

theorem yIn_sq {A : ℝ} (h1 : A ≤ 1) : yIn A ^ 2 = 0.038025 * (1 - A) := by
  unfold yIn
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr h1)]
  norm_num

theorem yIn_anti {A B : ℝ} (h : A ≤ B) : yIn B ≤ yIn A := by
  unfold yIn
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sub_le_sub_left h 1)) (by norm_num)

theorem yIn_interp {a b x : ℝ} (hab : a < b) (h1 : b ≤ 1) (hx : x ∈ Icc a b) :
    |yIn x - lin a b (yIn a) (yIn b) x| ≤ ((yIn b - yIn a) ^ 2 / 4) / (yIn a + yIn b) := by
  have ha : 0 < yIn a := by
    unfold yIn
    apply mul_pos (by norm_num)
    exact Real.sqrt_pos.mpr (by linarith)
  have hb : 0 ≤ yIn b := by
    unfold yIn
    positivity
  have hpos : 0 < yIn a + yIn b := by linarith
  have hε :
      |yIn x ^ 2 - lin a b (yIn a ^ 2) (yIn b ^ 2) x| ≤ (0 : ℝ) := by
    rw [yIn_sq (hx.2.trans h1), yIn_sq (hab.le.trans h1), yIn_sq h1]
    have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    have hlin :
        lin a b (0.038025 * (1 - a)) (0.038025 * (1 - b)) x =
          0.038025 * (1 - x) := by
      unfold lin
      apply (div_eq_iff hba).mpr
      ring
    simp only [hlin, sub_self, abs_zero, le_refl]
  simpa only [zero_add] using
    (sqrt_interp hab hx hpos (Or.inr ⟨yIn_anti hx.2, yIn_anti hx.1⟩) hε)

theorem xIn_interp {a b x : ℝ} (hab : a < b) (h1 : b ≤ 1) (hx : x ∈ Icc a b) :
    |x * yIn x ^ 2 - lin a b (a * yIn a ^ 2) (b * yIn b ^ 2) x| ≤
      0.038025 * (b - a) ^ 2 / 4 := by
  rw [yIn_sq (hx.2.trans h1), yIn_sq (hab.le.trans h1), yIn_sq h1]
  have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have herr :
      x * (0.038025 * (1 - x)) -
          lin a b (a * (0.038025 * (1 - a))) (b * (0.038025 * (1 - b))) x =
        0.038025 * (x - a) * (b - x) := by
    unfold lin
    field_simp [hba] <;> ring
  have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
  have hbx : 0 ≤ b - x := sub_nonneg.mpr hx.2
  have hprod : 0 ≤ (0.038025 : ℝ) * (x - a) * (b - x) := by positivity
  rw [herr, abs_of_nonneg hprod]
  nlinarith [sq_nonneg (2 * x - a - b)]

private lemma yOut_factor_pos {A : ℝ} (h1 : 1 ≤ A) :
    0 < 1 + 1 / (2 * A) - 0.5355 / A ^ 2 := by
  have hA : 0 < A := by linarith
  have hA2 : (1 : ℝ) ≤ A ^ 2 := by
    nlinarith [sq_nonneg (A - 1)]
  have hdiv : (0.5355 : ℝ) / A ^ 2 ≤ 0.5355 := by
    apply (div_le_iff₀ (sq_pos_of_pos hA)).mpr
    nlinarith
  have hhalf : (0 : ℝ) ≤ 1 / (2 * A) := by positivity
  linarith

theorem yOut_nonneg {A : ℝ} (h1 : 1 ≤ A) : 0 ≤ yOut A := by
  unfold yOut
  exact mul_nonneg (Real.sqrt_nonneg _) (yOut_factor_pos h1).le

theorem yOut_sq {A : ℝ} (h1 : 1 ≤ A) :
    yOut A ^ 2 =
      theta0 * (1 - 1.821 * A⁻¹ ^ 2 + 0.2855 * A⁻¹ ^ 3 +
        0.82226025 * A⁻¹ ^ 4 - 0.28676025 * A⁻¹ ^ 5) := by
  have hA : 0 < A := by linarith
  have hq : (1 : ℝ) / A ≤ 1 := by
    apply (div_le_iff₀ hA).mpr
    linarith
  have hrad : 0 ≤ theta0 * (1 - 1 / A) :=
    mul_nonneg (by norm_num [theta0]) (sub_nonneg.mpr hq)
  unfold yOut
  rw [mul_pow, Real.sq_sqrt hrad]
  field_simp [ne_of_gt hA] <;> ring

private def outSecant (p q : ℝ) : ℝ :=
  1.821 * (p + q) -
    0.2855 * (p ^ 2 + p * q + q ^ 2) -
    0.82226025 * (p ^ 3 + p ^ 2 * q + p * q ^ 2 + q ^ 3) +
    0.28676025 * (p ^ 4 + p ^ 3 * q + p ^ 2 * q ^ 2 + p * q ^ 3 + q ^ 4)

private def bernstein4 (i : ℕ) (t : ℝ) : ℝ :=
  (Nat.choose 4 i : ℝ) * t ^ i * (1 - t) ^ (4 - i)

private def outSecantRatio (i k : ℕ) : ℝ :=
  (Nat.choose i k : ℝ) / (Nat.choose 4 k : ℝ)

private def outSecantCoeff (i j : ℕ) : ℝ :=
  1.821 * (outSecantRatio i 1 + outSecantRatio j 1) -
    0.2855 * (outSecantRatio i 2 +
      outSecantRatio i 1 * outSecantRatio j 1 + outSecantRatio j 2) -
    0.82226025 * (outSecantRatio i 3 +
      outSecantRatio i 2 * outSecantRatio j 1 +
      outSecantRatio i 1 * outSecantRatio j 2 + outSecantRatio j 3) +
    0.28676025 * (outSecantRatio i 4 +
      outSecantRatio i 3 * outSecantRatio j 1 +
      outSecantRatio i 2 * outSecantRatio j 2 +
      outSecantRatio i 1 * outSecantRatio j 3 + outSecantRatio j 4)

set_option maxHeartbeats 0 in
private lemma outSecant_nonneg {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) : 0 ≤ outSecant p q := by
  have hcoeff :
      ∀ i ∈ Finset.range 5, ∀ j ∈ Finset.range 5, 0 ≤ outSecantCoeff i j := by
    intro i hi j hj
    have hi5 : i < 5 := Finset.mem_range.mp hi
    have hj5 : j < 5 := Finset.mem_range.mp hj
    interval_cases i <;> interval_cases j <;>
      norm_num [outSecantCoeff, outSecantRatio, Nat.choose]
  have hp0 : 0 ≤ p := hp.1
  have hq0 : 0 ≤ q := hq.1
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hq1 : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
  have hbp : ∀ i : ℕ, 0 ≤ bernstein4 i p := by
    intro i
    unfold bernstein4
    positivity
  have hbq : ∀ j : ℕ, 0 ≤ bernstein4 j q := by
    intro j
    unfold bernstein4
    positivity
  have hrepr :
      outSecant p q =
        ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
          outSecantCoeff i j * bernstein4 i p * bernstein4 j q := by
    norm_num [Finset.sum_range_succ, outSecant, outSecantCoeff,
      outSecantRatio, bernstein4, Nat.choose] <;> ring
  rw [hrepr]
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (mul_nonneg (hcoeff i hi j hj) (hbp i)) (hbq j)

theorem yOut_mono {A B : ℝ} (h1 : 1 ≤ A) (h : A ≤ B) : yOut A ≤ yOut B := by
  have hB1 : 1 ≤ B := h1.trans h
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hAI : A⁻¹ ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact (inv_pos.mpr hA0).le
    · have hi : (1 : ℝ) / A ≤ 1 := by
        apply (div_le_iff₀ hA0).mpr
        linarith
      simpa only [one_div] using hi
  have hBI : B⁻¹ ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact (inv_pos.mpr hB0).le
    · have hi : (1 : ℝ) / B ≤ 1 := by
        apply (div_le_iff₀ hB0).mpr
        linarith
      simpa only [one_div] using hi
  have hq : B⁻¹ ≤ A⁻¹ := by
    simpa only [one_div] using (one_div_le_one_div_of_le hA0 h)
  have hdiff :
      yOut B ^ 2 - yOut A ^ 2 =
        theta0 * (A⁻¹ - B⁻¹) * outSecant A⁻¹ B⁻¹ := by
    rw [yOut_sq hB1, yOut_sq h1]
    unfold outSecant
    ring
  have hn : 0 ≤ yOut B ^ 2 - yOut A ^ 2 := by
    rw [hdiff]
    exact mul_nonneg
      (mul_nonneg (by norm_num [theta0]) (sub_nonneg.mpr hq))
      (outSecant_nonneg hAI hBI)
  exact (sq_le_sq₀ (yOut_nonneg h1) (yOut_nonneg hB1)).mp (sub_nonneg.mp hn)

private def bernsteinN (n i : ℕ) (t : ℝ) : ℝ :=
  (Nat.choose n i : ℝ) * t ^ i * (1 - t) ^ (n - i)

private lemma bernstein_abs_sum {n : ℕ} {t M : ℝ} {c : ℕ → ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hsum : (∑ i ∈ Finset.range (n + 1), bernsteinN n i t) = 1)
    (hc : ∀ i ∈ Finset.range (n + 1), |c i| ≤ M) :
    |∑ i ∈ Finset.range (n + 1), c i * bernsteinN n i t| ≤ M := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hw : ∀ i, 0 ≤ bernsteinN n i t := by
    intro i
    unfold bernsteinN
    positivity
  apply abs_le.mpr
  constructor
  · calc
      -M = ∑ i ∈ Finset.range (n + 1), (-M) * bernsteinN n i t := by
        rw [← Finset.mul_sum, hsum, mul_one]
      _ ≤ ∑ i ∈ Finset.range (n + 1), c i * bernsteinN n i t := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right (abs_le.mp (hc i hi)).1 (hw i)
  · calc
      (∑ i ∈ Finset.range (n + 1), c i * bernsteinN n i t) ≤
          ∑ i ∈ Finset.range (n + 1), M * bernsteinN n i t := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right (abs_le.mp (hc i hi)).2 (hw i)
      _ = M := by rw [← Finset.mul_sum, hsum, mul_one]

private def cubicCoeff (c₀ c₁ c₂ c₃ : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then c₀
  else if i = 1 then c₀ + c₁ / 3
  else if i = 2 then c₀ + 2 * c₁ / 3 + c₂ / 3
  else c₀ + c₁ + c₂ + c₃

set_option maxHeartbeats 0 in
private lemma cubic_abs_le {c₀ c₁ c₂ c₃ M q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1)
    (hc : ∀ i ∈ Finset.range 4, |cubicCoeff c₀ c₁ c₂ c₃ i| ≤ M) :
    |c₀ + c₁ * q + c₂ * q ^ 2 + c₃ * q ^ 3| ≤ M := by
  have hsum : (∑ i ∈ Finset.range (3 + 1), bernsteinN 3 i q) = 1 := by
    norm_num [Finset.sum_range_succ, bernsteinN, Nat.choose] <;> ring
  have hrepr :
      c₀ + c₁ * q + c₂ * q ^ 2 + c₃ * q ^ 3 =
        ∑ i ∈ Finset.range (3 + 1), cubicCoeff c₀ c₁ c₂ c₃ i * bernsteinN 3 i q := by
    norm_num [Finset.sum_range_succ, cubicCoeff, bernsteinN, Nat.choose] <;> ring
  rw [hrepr]
  exact bernstein_abs_sum hq hsum hc

private def outSqCurv (q : ℝ) : ℝ :=
  -10.926 * q ^ 4 + 3.426 * q ^ 5 + 16.445205 * q ^ 6 - 8.6028075 * q ^ 7

private def outXCurv (q : ℝ) : ℝ :=
  -3.642 * q ^ 3 + 1.713 * q ^ 4 + 9.867123 * q ^ 5 - 5.735205 * q ^ 6

private lemma outSqCurv_abs_eleven {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    |outSqCurv q| ≤ 11 * q ^ 4 := by
  have hc :
      |(-10.926 : ℝ) + 3.426 * q + 16.445205 * q ^ 2 + (-8.6028075) * q ^ 3| ≤ 11 := by
    apply cubic_abs_le hq
    intro i hi
    have hi4 : i < 4 := Finset.mem_range.mp hi
    interval_cases i <;> norm_num [cubicCoeff]
  have hrepr :
      outSqCurv q =
        q ^ 4 * ((-10.926 : ℝ) + 3.426 * q +
          16.445205 * q ^ 2 + (-8.6028075) * q ^ 3) := by
    unfold outSqCurv
    ring
  calc
    |outSqCurv q| =
        q ^ 4 * |(-10.926 : ℝ) + 3.426 * q +
          16.445205 * q ^ 2 + (-8.6028075) * q ^ 3| := by
      rw [hrepr, abs_mul, abs_of_nonneg (pow_nonneg hq.1 4)]
    _ ≤ q ^ 4 * 11 := mul_le_mul_of_nonneg_left hc (pow_nonneg hq.1 4)
    _ = 11 * q ^ 4 := by ring

private lemma outXCurv_abs {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    |outXCurv q| ≤ 3.7 * q ^ 3 := by
  have hc :
      |(-3.642 : ℝ) + 1.713 * q + 9.867123 * q ^ 2 + (-5.735205) * q ^ 3| ≤ 3.7 := by
    apply cubic_abs_le hq
    intro i hi
    have hi4 : i < 4 := Finset.mem_range.mp hi
    interval_cases i <;> norm_num [cubicCoeff]
  have hrepr :
      outXCurv q =
        q ^ 3 * ((-3.642 : ℝ) + 1.713 * q +
          9.867123 * q ^ 2 + (-5.735205) * q ^ 3) := by
    unfold outXCurv
    ring
  calc
    |outXCurv q| =
        q ^ 3 * |(-3.642 : ℝ) + 1.713 * q +
          9.867123 * q ^ 2 + (-5.735205) * q ^ 3| := by
      rw [hrepr, abs_mul, abs_of_nonneg (pow_nonneg hq.1 3)]
    _ ≤ q ^ 3 * 3.7 := mul_le_mul_of_nonneg_left hc (pow_nonneg hq.1 3)
    _ = 3.7 * q ^ 3 := by ring

private def quarterMoment (m i k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    ((Nat.choose k j : ℝ) * (m : ℝ) ^ (k - j) / (4 : ℝ) ^ k) *
      ((Nat.choose i j : ℝ) / (Nat.choose 7 j : ℝ))

private def outSqQuarterCoeff (m i : ℕ) : ℝ :=
  -10.926 * quarterMoment m i 4 + 3.426 * quarterMoment m i 5 +
    16.445205 * quarterMoment m i 6 - 8.6028075 * quarterMoment m i 7

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private lemma outSqCurv_abs_one_quarter (m : ℕ) (hm : m < 4) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    |outSqCurv (((m : ℝ) + t) / 4)| ≤ 1 := by
  have hc : ∀ i ∈ Finset.range 8, |outSqQuarterCoeff m i| ≤ 1 := by
    intro i hi
    have hi8 : i < 8 := Finset.mem_range.mp hi
    interval_cases m <;> interval_cases i <;>
      norm_num [outSqQuarterCoeff, quarterMoment, Finset.sum_range_succ, Nat.choose]
  have hsum : (∑ i ∈ Finset.range (7 + 1), bernsteinN 7 i t) = 1 := by
    norm_num [Finset.sum_range_succ, bernsteinN, Nat.choose] <;> ring
  have hrepr :
      outSqCurv (((m : ℝ) + t) / 4) =
        ∑ i ∈ Finset.range (7 + 1), outSqQuarterCoeff m i * bernsteinN 7 i t := by
    interval_cases m <;>
      norm_num [outSqCurv, outSqQuarterCoeff, quarterMoment,
        Finset.sum_range_succ, bernsteinN, Nat.choose] <;> ring
  rw [hrepr]
  exact bernstein_abs_sum ht hsum hc

private lemma outSqCurv_abs_one_interval (m : ℕ) (hm : m < 4) {q : ℝ}
    (hlo : (m : ℝ) ≤ 4 * q) (hhi : 4 * q ≤ (m : ℝ) + 1) :
    |outSqCurv q| ≤ 1 := by
  have ht : 4 * q - (m : ℝ) ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith
  have he := outSqCurv_abs_one_quarter m hm ht
  have heq : ((m : ℝ) + (4 * q - (m : ℝ))) / 4 = q := by ring
  rwa [heq] at he

private lemma outSqCurv_abs_one {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    |outSqCurv q| ≤ 1 := by
  by_cases h₀ : q ≤ (1 : ℝ) / 4
  · exact outSqCurv_abs_one_interval 0 (by decide)
      (by norm_num <;> linarith [hq.1]) (by norm_num <;> linarith)
  by_cases h₁ : q ≤ (1 : ℝ) / 2
  · exact outSqCurv_abs_one_interval 1 (by decide)
      (by norm_num <;> linarith) (by norm_num <;> linarith)
  by_cases h₂ : q ≤ (3 : ℝ) / 4
  · exact outSqCurv_abs_one_interval 2 (by decide)
      (by norm_num <;> linarith) (by norm_num <;> linarith)
  · exact outSqCurv_abs_one_interval 3 (by decide)
      (by norm_num <;> linarith) (by norm_num <;> linarith [hq.2])

private lemma inv_mem_unit {y : ℝ} (hy : 1 ≤ y) :
    y⁻¹ ∈ Icc (0 : ℝ) 1 := by
  have hy0 : 0 < y := by linarith
  constructor
  · exact (inv_pos.mpr hy0).le
  · have he : (1 : ℝ) / y ≤ 1 := by
      apply (div_le_iff₀ hy0).mpr
      linarith
    simpa only [one_div] using he

private lemma inv_pow_le {a y : ℝ} (ha : 0 < a) (hay : a ≤ y) (n : ℕ) :
    y⁻¹ ^ n ≤ a⁻¹ ^ n := by
  have hy : 0 < y := lt_of_lt_of_le ha hay
  have hi : y⁻¹ ≤ a⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le ha hay
  exact pow_le_pow_left₀ (inv_pos.mpr hy).le hi n

private lemma outSqSecond_bound {a y : ℝ} (ha : 1 ≤ a) (hay : a ≤ y) :
    |theta0 * outSqCurv y⁻¹| ≤ theta0 * min 1 (11 / a ^ 4) := by
  have ha0 : 0 < a := by linarith
  have hq := inv_mem_unit (ha.trans hay)
  have hlarge : |outSqCurv y⁻¹| ≤ 11 / a ^ 4 := by
    calc
      |outSqCurv y⁻¹| ≤ 11 * y⁻¹ ^ 4 := outSqCurv_abs_eleven hq
      _ ≤ 11 * a⁻¹ ^ 4 :=
        mul_le_mul_of_nonneg_left (inv_pow_le ha0 hay 4) (by norm_num)
      _ = 11 / a ^ 4 := by
        field_simp [ne_of_gt ha0]
  have hθ : 0 ≤ theta0 := by norm_num [theta0]
  rw [abs_mul, abs_of_nonneg hθ]
  exact mul_le_mul_of_nonneg_left (le_min (outSqCurv_abs_one hq) hlarge) hθ

private lemma outXSecond_bound {a y : ℝ} (ha : 1 ≤ a) (hay : a ≤ y) :
    |theta0 * outXCurv y⁻¹| ≤ 3.7 * theta0 / a ^ 3 := by
  have ha0 : 0 < a := by linarith
  have hq := inv_mem_unit (ha.trans hay)
  have hlarge : |outXCurv y⁻¹| ≤ 3.7 / a ^ 3 := by
    calc
      |outXCurv y⁻¹| ≤ 3.7 * y⁻¹ ^ 3 := outXCurv_abs hq
      _ ≤ 3.7 * a⁻¹ ^ 3 :=
        mul_le_mul_of_nonneg_left (inv_pow_le ha0 hay 3) (by norm_num)
      _ = 3.7 / a ^ 3 := by
        field_simp [ne_of_gt ha0]
  have hθ : 0 ≤ theta0 := by norm_num [theta0]
  calc
    |theta0 * outXCurv y⁻¹| = theta0 * |outXCurv y⁻¹| := by
      rw [abs_mul, abs_of_nonneg hθ]
    _ ≤ theta0 * (3.7 / a ^ 3) := mul_le_mul_of_nonneg_left hlarge hθ
    _ = 3.7 * theta0 / a ^ 3 := by ring

private lemma invPow_hasDerivAt (n : ℕ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun z : ℝ => z⁻¹ ^ (n + 1))
      (-((n + 1 : ℕ) : ℝ) * y⁻¹ ^ (n + 2)) y := by
  have hi : HasDerivAt (fun z : ℝ => z⁻¹) (-(y⁻¹ ^ 2)) y := by
    convert hasDerivAt_inv hy using 1 <;> field_simp [hy] <;> ring
  convert hi.pow (n + 1) using 1 <;>
    simp only [Nat.add_sub_cancel, pow_add] <;> ring

private def outSqPoly (y : ℝ) : ℝ :=
  theta0 * (1 - 1.821 * y⁻¹ ^ 2 + 0.2855 * y⁻¹ ^ 3 +
    0.82226025 * y⁻¹ ^ 4 - 0.28676025 * y⁻¹ ^ 5)

private def outSqDeriv (y : ℝ) : ℝ :=
  theta0 * (3.642 * y⁻¹ ^ 3 - 0.8565 * y⁻¹ ^ 4 -
    3.289041 * y⁻¹ ^ 5 + 1.43380125 * y⁻¹ ^ 6)

private def outXPoly (y : ℝ) : ℝ :=
  theta0 * (y - 1.821 * y⁻¹ + 0.2855 * y⁻¹ ^ 2 +
    0.82226025 * y⁻¹ ^ 3 - 0.28676025 * y⁻¹ ^ 4)

private def outXDeriv (y : ℝ) : ℝ :=
  theta0 * (1 + 1.821 * y⁻¹ ^ 2 - 0.571 * y⁻¹ ^ 3 -
    2.46678075 * y⁻¹ ^ 4 + 1.147041 * y⁻¹ ^ 5)

private lemma outSqPoly_hasDerivAt {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt outSqPoly (outSqDeriv y) y := by
  have h2 := invPow_hasDerivAt 1 hy
  have h3 := invPow_hasDerivAt 2 hy
  have h4 := invPow_hasDerivAt 3 hy
  have h5 := invPow_hasDerivAt 4 hy
  have hd :=
    (((((hasDerivAt_const y (1 : ℝ)).sub (h2.const_mul (1.821 : ℝ))).add
      (h3.const_mul (0.2855 : ℝ))).add
      (h4.const_mul (0.82226025 : ℝ))).sub
      (h5.const_mul (0.28676025 : ℝ))).const_mul theta0
  convert hd using 1
  · funext z
    simp [outSqPoly]
  · dsimp [outSqDeriv]
    ring

private lemma outSqDeriv_hasDerivAt {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt outSqDeriv (theta0 * outSqCurv y⁻¹) y := by
  have h3 := invPow_hasDerivAt 2 hy
  have h4 := invPow_hasDerivAt 3 hy
  have h5 := invPow_hasDerivAt 4 hy
  have h6 := invPow_hasDerivAt 5 hy
  have hd :=
    ((((h3.const_mul (3.642 : ℝ)).sub
      (h4.const_mul (0.8565 : ℝ))).sub
      (h5.const_mul (3.289041 : ℝ))).add
      (h6.const_mul (1.43380125 : ℝ))).const_mul theta0
  convert hd using 1
  · funext z
    simp [outSqDeriv]
  · dsimp [outSqCurv]
    ring

private lemma outXPoly_hasDerivAt {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt outXPoly (outXDeriv y) y := by
  have h1 := invPow_hasDerivAt 0 hy
  have h2 := invPow_hasDerivAt 1 hy
  have h3 := invPow_hasDerivAt 2 hy
  have h4 := invPow_hasDerivAt 3 hy
  have hd :=
    (((((hasDerivAt_id y).sub (h1.const_mul (1.821 : ℝ))).add
      (h2.const_mul (0.2855 : ℝ))).add
      (h3.const_mul (0.82226025 : ℝ))).sub
      (h4.const_mul (0.28676025 : ℝ))).const_mul theta0
  convert hd using 1
  · funext z
    simp [outXPoly]
  · dsimp [outXDeriv]
    ring

private lemma outXDeriv_hasDerivAt {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt outXDeriv (theta0 * outXCurv y⁻¹) y := by
  have h2 := invPow_hasDerivAt 1 hy
  have h3 := invPow_hasDerivAt 2 hy
  have h4 := invPow_hasDerivAt 3 hy
  have h5 := invPow_hasDerivAt 4 hy
  have hd :=
    (((((hasDerivAt_const y (1 : ℝ)).add
      (h2.const_mul (1.821 : ℝ))).sub
      (h3.const_mul (0.571 : ℝ))).sub
      (h4.const_mul (2.46678075 : ℝ))).add
      (h5.const_mul (1.147041 : ℝ))).const_mul theta0
  convert hd using 1
  · funext z
    simp [outXDeriv]
  · dsimp [outXCurv]
    ring

private lemma outXPoly_eq {y : ℝ} (hy : 1 ≤ y) :
    y * yOut y ^ 2 = outXPoly y := by
  have hy0 : y ≠ 0 := by linarith
  rw [yOut_sq hy]
  unfold outXPoly
  field_simp [hy0] <;> ring

private lemma yOut_sq_interp_estimate {a b x : ℝ} (hab : a < b) (h1 : 1 ≤ a)
    (hx : x ∈ Icc a b) :
    |yOut x ^ 2 - lin a b (yOut a ^ 2) (yOut b ^ 2) x| ≤
      theta0 * min 1 (11 / a ^ 4) * (b - a) ^ 2 / 8 := by
  have ha0 : 0 < a := by linarith
  have hy0 : ∀ y ∈ Icc a b, y ≠ 0 := by
    intro y hy
    exact ne_of_gt (lt_of_lt_of_le ha0 hy.1)
  have he := interp_bound (f := outSqPoly) (f' := outSqDeriv)
    (f'' := fun y => theta0 * outSqCurv y⁻¹)
    (M := theta0 * min 1 (11 / a ^ 4)) hab hx
    (fun y hy => outSqPoly_hasDerivAt (hy0 y hy))
    (fun y hy => outSqDeriv_hasDerivAt (hy0 y hy))
    (fun y hy => outSqSecond_bound h1 hy.1)
  simpa only [outSqPoly, yOut_sq (h1.trans hx.1), yOut_sq h1,
    yOut_sq (h1.trans hab.le)] using he

theorem yOut_sq_interp {a b x : ℝ} (hab : a < b) (h1 : 1 ≤ a) (hx : x ∈ Icc a b) :
    |yOut x ^ 2 - lin a b (yOut a ^ 2) (yOut b ^ 2) x| ≤
      theta0 * min 1 (11 / a ^ 4) * (b - a) ^ 2 / 8 := by
  exact yOut_sq_interp_estimate hab h1 hx

theorem yOut_interp {a b x : ℝ} (hab : a < b) (h1 : 1 ≤ a) (hx : x ∈ Icc a b) :
    |yOut x - lin a b (yOut a) (yOut b) x|
      ≤ (theta0 * min 1 (11 / a ^ 4) * (b - a) ^ 2 / 8 +
        (yOut b - yOut a) ^ 2 / 4) / (yOut a + yOut b) := by
  have hb1 : 1 < b := lt_of_le_of_lt h1 hab
  have hb0 : 0 < b := by linarith
  have hq : (1 : ℝ) / b < 1 := by
    apply (div_lt_iff₀ hb0).mpr
    linarith
  have hrad : 0 < theta0 * (1 - 1 / b) :=
    mul_pos (by norm_num [theta0]) (sub_pos.mpr hq)
  have hb : 0 < yOut b := by
    unfold yOut
    exact mul_pos (Real.sqrt_pos.mpr hrad) (yOut_factor_pos hb1.le)
  have hpos : 0 < yOut a + yOut b :=
    add_pos_of_nonneg_of_pos (yOut_nonneg h1) hb
  exact sqrt_interp hab hx hpos
    (Or.inl ⟨yOut_mono h1 hx.1, yOut_mono (h1.trans hx.1) hx.2⟩)
    (yOut_sq_interp hab h1 hx)

private lemma xOut_interp_estimate {a b x : ℝ} (hab : a < b) (h1 : 1 ≤ a)
    (hx : x ∈ Icc a b) :
    |x * yOut x ^ 2 - lin a b (a * yOut a ^ 2) (b * yOut b ^ 2) x| ≤
      3.7 * theta0 / a ^ 3 * (b - a) ^ 2 / 8 := by
  have ha0 : 0 < a := by linarith
  have hy0 : ∀ y ∈ Icc a b, y ≠ 0 := by
    intro y hy
    exact ne_of_gt (lt_of_lt_of_le ha0 hy.1)
  have he := interp_bound (f := outXPoly) (f' := outXDeriv)
    (f'' := fun y => theta0 * outXCurv y⁻¹)
    (M := 3.7 * theta0 / a ^ 3) hab hx
    (fun y hy => outXPoly_hasDerivAt (hy0 y hy))
    (fun y hy => outXDeriv_hasDerivAt (hy0 y hy))
    (fun y hy => outXSecond_bound h1 hy.1)
  simpa only [outXPoly_eq (h1.trans hx.1), outXPoly_eq h1,
    outXPoly_eq (h1.trans hab.le)] using he

theorem xOut_interp {a b x : ℝ} (hab : a < b) (h1 : 1 ≤ a) (hx : x ∈ Icc a b) :
    |x * yOut x ^ 2 - lin a b (a * yOut a ^ 2) (b * yOut b ^ 2) x| ≤
      3.7 * theta0 / a ^ 3 * (b - a) ^ 2 / 8 := by
  exact xOut_interp_estimate hab h1 hx

end HubbardFerro.Cert3D
