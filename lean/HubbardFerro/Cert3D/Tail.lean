-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.Radial

/-! # Both points far from the ball -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set
open scoped ENNReal

/-- Outside the ball `Φ₀(p)` is close to `√θ p`: `|Φ₀(p) - √θ p| ≤ 0.911 √θ |p|⁻³`. -/
theorem yOut_close {A : ℝ} (h1 : 1.1 ≤ A) :
    √theta0 * (1 - 0.911 / A ^ 2) ≤ yOut A ∧ yOut A ≤ √theta0 := by
  have hA : 0 < A := by linarith
  have hθ : 0 ≤ theta0 := by norm_num [theta0]
  let q : ℝ := 1 / A
  have hq : 0 ≤ q := by
    dsimp [q]
    positivity
  have hqmax : q ≤ (10 / 11 : ℝ) := by
    dsimp [q]
    apply (div_le_iff₀ hA).2
    linarith
  have hqone : q ≤ 1 := by linarith only [hqmax]
  have hq_sq : q ^ 2 ≤ (10 / 11 : ℝ) ^ 2 :=
    (sq_le_sq₀ hq (by norm_num : (0 : ℝ) ≤ 10 / 11)).2 hqmax
  have hq2 : q ^ 2 ≤ (0.8265 : ℝ) := by
    nlinarith only [hq_sq]
  have hq2q : q ^ 2 ≤ q := by
    nlinarith only [mul_nonneg hq (sub_nonneg.mpr hqone)]
  have hq3 : q ^ 3 ≤ (0.8265 : ℝ) * q := by
    nlinarith only [mul_nonneg hq (sub_nonneg.mpr hq2)]
  let p : ℝ := 1 + q / 2 - 0.5355 * q ^ 2
  let s : ℝ := √(1 - q) * p
  have hp : 0 ≤ p := by
    dsimp [p]
    nlinarith only [hq, hq2]
  have hs : 0 ≤ s := mul_nonneg (Real.sqrt_nonneg _) hp
  have hsq : s ^ 2 = (1 - q) * p ^ 2 := by
    dsimp [s]
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hqone)]
  have hubr :
      0 ≤ 1.821 - 0.2855 * q - 0.82226025 * q ^ 2 + 0.28676025 * q ^ 3 := by
    nlinarith only [hqone, hq2, pow_nonneg hq 3]
  have huident :
      1 - s ^ 2 =
        q ^ 2 * (1.821 - 0.2855 * q - 0.82226025 * q ^ 2 + 0.28676025 * q ^ 3) := by
    rw [hsq]
    dsimp [p]
    ring
  have hsupper : s ≤ 1 := by
    have hs2 : s ^ 2 ≤ 1 := by
      nlinarith only [huident, mul_nonneg (sq_nonneg q) hubr]
    exact (sq_le_sq₀ hs (by norm_num : (0 : ℝ) ≤ 1)).mp (by simpa using hs2)
  have hlbr :
      0 ≤ 0.001 + 0.2855 * q - 0.00766075 * q ^ 2 - 0.28676025 * q ^ 3 := by
    nlinarith only [hq, hq3, hq2q]
  have hlident :
      s ^ 2 - (1 - 0.911 * q ^ 2) ^ 2 =
        q ^ 2 * (0.001 + 0.2855 * q - 0.00766075 * q ^ 2 - 0.28676025 * q ^ 3) := by
    rw [hsq]
    dsimp [p]
    ring
  have ht : 0 ≤ 1 - 0.911 * q ^ 2 := by
    nlinarith only [hq2]
  have hslower : 1 - 0.911 * q ^ 2 ≤ s := by
    apply (sq_le_sq₀ ht hs).mp
    nlinarith only [hlident, mul_nonneg (sq_nonneg q) hlbr]
  have hpout : 1 + 1 / (2 * A) - 0.5355 / A ^ 2 = p := by
    dsimp [p, q]
    field_simp [ne_of_gt hA] <;> ring
  have hout : yOut A = √theta0 * s := by
    unfold yOut
    rw [Real.sqrt_mul hθ, hpout]
    dsimp [s, q]
    ring
  have heq : 1 - 0.911 / A ^ 2 = 1 - 0.911 * q ^ 2 := by
    dsimp [q]
    field_simp [ne_of_gt hA] <;> ring
  constructor
  · rw [hout, heq]
    exact mul_le_mul_of_nonneg_left hslower (Real.sqrt_nonneg _)
  · rw [hout]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hsupper (Real.sqrt_nonneg theta0)

private lemma yOut_error {A : ℝ} (hA : 1.1 ≤ A) :
    ∃ η : ℝ, 0 ≤ η ∧ η ≤ 0.911 / A ^ 2 ∧ yOut A = √theta0 * (1 - η) := by
  obtain ⟨hl, hu⟩ := yOut_close hA
  have ht : 0 < √theta0 := Real.sqrt_pos.2 (by norm_num [theta0])
  refine ⟨(√theta0 - yOut A) / √theta0, ?_, ?_, ?_⟩
  · exact div_nonneg (sub_nonneg.mpr hu) (le_of_lt ht)
  · apply (div_le_iff₀ ht).2
    nlinarith only [hl]
  · field_simp [ne_of_gt ht] <;> ring

private lemma sqrt_decay_identity {A : ℝ} (hA : 0 < A) :
    (0.911 / A ^ 2) * √A = 0.911 / (A * √A) := by
  have hs : 0 < √A := Real.sqrt_pos.2 hA
  apply (eq_div_iff (mul_ne_zero (ne_of_gt hA) (ne_of_gt hs))).2
  calc
    (0.911 / A ^ 2 * √A) * (A * √A)
        = (0.911 / A ^ 2) * (A * (√A) ^ 2) := by ring
    _ = 0.911 := by
      rw [Real.sq_sqrt (le_of_lt hA)]
      field_simp [ne_of_gt hA] <;> ring

private lemma radial_pair_abs_bounds {κ A B : ℝ}
    (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : (B - A - κ ^ 2) ^ 2 ≤ 4 * κ ^ 2 * A) :
    |A - B + κ ^ 2| ≤ 2 * κ * √A ∧
      |A - B - κ ^ 2| ≤ 2 * κ * √B ∧
      |A + B - κ ^ 2| ≤ 2 * √A * √B := by
  refine ⟨?_, ?_, ?_⟩
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2 * κ * √A)).mp
    rw [sq_abs]
    calc
      (A - B + κ ^ 2) ^ 2 = (B - A - κ ^ 2) ^ 2 := by ring
      _ ≤ 4 * κ ^ 2 * A := hD
      _ = 4 * κ ^ 2 * (√A) ^ 2 := by rw [Real.sq_sqrt hA]
      _ = (2 * κ * √A) ^ 2 := by ring
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2 * κ * √B)).mp
    rw [sq_abs]
    calc
      (A - B - κ ^ 2) ^ 2 =
          (B - A - κ ^ 2) ^ 2 - 4 * κ ^ 2 * A + 4 * κ ^ 2 * B := by ring
      _ ≤ 4 * κ ^ 2 * B := by nlinarith only [hD]
      _ = 4 * κ ^ 2 * (√B) ^ 2 := by rw [Real.sq_sqrt hB]
      _ = (2 * κ * √B) ^ 2 := by ring
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2 * √A * √B)).mp
    rw [sq_abs]
    calc
      (A + B - κ ^ 2) ^ 2 =
          (B - A - κ ^ 2) ^ 2 - 4 * κ ^ 2 * A + 4 * A * B := by ring
      _ ≤ 4 * A * B := by nlinarith only [hD]
      _ = 4 * (√A) ^ 2 * (√B) ^ 2 := by
        rw [Real.sq_sqrt hA, Real.sq_sqrt hB]
      _ = (2 * √A * √B) ^ 2 := by ring

private lemma pair_error_bound {A B κ η ζ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hgeo1 : |A - B + κ ^ 2| ≤ 2 * κ * √A)
    (hgeo2 : |A - B - κ ^ 2| ≤ 2 * κ * √B)
    (hgeo3 : |A + B - κ ^ 2| ≤ 2 * √A * √B) :
    |(-η) * (A - B + κ ^ 2) + ζ * (A - B - κ ^ 2) +
        (η ^ 2 * A + ζ ^ 2 * B - η * ζ * (A + B - κ ^ 2))|
      ≤ 2 * κ * (η * √A + ζ * √B) + (η * √A + ζ * √B) ^ 2 := by
  have hT : 0 ≤ η ^ 2 * A + ζ ^ 2 * B := by positivity
  calc
    |(-η) * (A - B + κ ^ 2) + ζ * (A - B - κ ^ 2) +
        (η ^ 2 * A + ζ ^ 2 * B - η * ζ * (A + B - κ ^ 2))|
        ≤ |(-η) * (A - B + κ ^ 2) + ζ * (A - B - κ ^ 2)| +
          |η ^ 2 * A + ζ ^ 2 * B - η * ζ * (A + B - κ ^ 2)| := abs_add_le _ _
    _ ≤ (|(-η) * (A - B + κ ^ 2)| + |ζ * (A - B - κ ^ 2)|) +
          (|η ^ 2 * A + ζ ^ 2 * B| + |η * ζ * (A + B - κ ^ 2)|) :=
      add_le_add (abs_add_le _ _) (abs_sub _ _)
    _ = η * |A - B + κ ^ 2| + ζ * |A - B - κ ^ 2| +
          (η ^ 2 * A + ζ ^ 2 * B + η * ζ * |A + B - κ ^ 2|) := by
      simp only [abs_mul, abs_neg, abs_of_nonneg hη, abs_of_nonneg hζ, abs_of_nonneg hT]
    _ ≤ η * (2 * κ * √A) + ζ * (2 * κ * √B) +
          (η ^ 2 * A + ζ ^ 2 * B + η * ζ * (2 * √A * √B)) := by
      have hfirst := mul_le_mul_of_nonneg_left hgeo1 hη
      have hsecond := mul_le_mul_of_nonneg_left hgeo2 hζ
      have hthird := mul_le_mul_of_nonneg_left hgeo3 (mul_nonneg hη hζ)
      linarith only [hfirst, hsecond, hthird]
    _ = 2 * κ * (η * √A + ζ * √B) +
          (η ^ 2 * (√A) ^ 2 + ζ ^ 2 * (√B) ^ 2 + 2 * η * ζ * √A * √B) := by
      rw [Real.sq_sqrt hA, Real.sq_sqrt hB]
      ring
    _ = 2 * κ * (η * √A + ζ * √B) + (η * √A + ζ * √B) ^ 2 := by ring

/-- So `|Φ₀(p) - Φ₀(p')|²` is close to `θ |p - p'|²`. -/
theorem nSide_close {κ r : ℝ} {z : ℝ × ℝ}
    (hκ : 0 < κ) (hr : 1.1 ≤ r) (hz : z ∈ dSet κ) (h1 : r ^ 2 ≤ z.1)
    (h2 : z.1 ≤ z.2) :
    |nSide false false z.1 z.2 (κ ^ 2) - theta0 * κ ^ 2|
      ≤ theta0 * (1.822 / (z.1 * √z.1) * (2 * κ + 1.822 / r ^ 3)) := by
  let A : ℝ := z.1
  let B : ℝ := z.2
  change r ^ 2 ≤ A at h1
  change A ≤ B at h2
  change |nSide false false A B (κ ^ 2) - theta0 * κ ^ 2|
    ≤ theta0 * (1.822 / (A * √A) * (2 * κ + 1.822 / r ^ 3))
  have hθ : 0 ≤ theta0 := by norm_num [theta0]
  have hrpos : 0 < r := by linarith
  have hApos : 0 < A := hz.1
  have hBpos : 0 < B := lt_of_lt_of_le hApos h2
  have hAout : 1.1 ≤ A := by
    nlinarith only [hr, h1, sq_nonneg (r - 1.1)]
  have hBout : 1.1 ≤ B := le_trans hAout h2
  have hD : (B - A - κ ^ 2) ^ 2 ≤ 4 * κ ^ 2 * A := le_of_lt hz.2
  obtain ⟨hgeo1, hgeo2, hgeo3⟩ :=
    radial_pair_abs_bounds (le_of_lt hκ) (le_of_lt hApos) (le_of_lt hBpos) hD
  obtain ⟨η, hη0, hη, hηout⟩ := yOut_error hAout
  obtain ⟨ζ, hζ0, hζ, hζout⟩ := yOut_error hBout
  let σ : ℝ := η * √A + ζ * √B
  let w : ℝ := 1.822 / (A * √A)
  let v : ℝ := 1.822 / r ^ 3
  let D : ℝ := -η * (A - B + κ ^ 2) + ζ * (A - B - κ ^ 2) +
    (η ^ 2 * A + ζ ^ 2 * B - η * ζ * (A + B - κ ^ 2))
  have hN :
      nSide false false A B (κ ^ 2) - theta0 * κ ^ 2 = theta0 * D := by
    change A * yOut A ^ 2 + B * yOut B ^ 2 -
      1 * (yOut A * yOut B * (A + B - κ ^ 2)) - theta0 * κ ^ 2 = theta0 * D
    rw [hηout, hζout]
    calc
      _ = (√theta0) ^ 2 * (D + κ ^ 2) - theta0 * κ ^ 2 := by
        dsimp [D]
        ring
      _ = theta0 * D := by
        rw [Real.sq_sqrt hθ]
        ring
  have hDabs : |D| ≤ 2 * κ * σ + σ ^ 2 := by
    dsimp [D, σ]
    exact pair_error_bound (le_of_lt hApos) (le_of_lt hBpos) hη0 hζ0 hgeo1 hgeo2 hgeo3
  have hηa : η * √A ≤ 0.911 / (A * √A) := by
    calc
      η * √A ≤ (0.911 / A ^ 2) * √A :=
        mul_le_mul_of_nonneg_right hη (Real.sqrt_nonneg A)
      _ = 0.911 / (A * √A) := sqrt_decay_identity hApos
  have hζb : ζ * √B ≤ 0.911 / (B * √B) := by
    calc
      ζ * √B ≤ (0.911 / B ^ 2) * √B :=
        mul_le_mul_of_nonneg_right hζ (Real.sqrt_nonneg B)
      _ = 0.911 / (B * √B) := sqrt_decay_identity hBpos
  have hden : 0 < A * √A := mul_pos hApos (Real.sqrt_pos.2 hApos)
  have hBA : A * √A ≤ B * √B :=
    mul_le_mul h2 (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg A) (le_of_lt hBpos)
  have hζa : ζ * √B ≤ 0.911 / (A * √A) :=
    hζb.trans (div_le_div_of_nonneg_left (by norm_num) hden hBA)
  have hσw : σ ≤ w := by
    calc
      σ ≤ 0.911 / (A * √A) + 0.911 / (A * √A) := add_le_add hηa hζa
      _ = w := by
        dsimp [w]
        ring
  have hσ0 : 0 ≤ σ := by
    dsimp [σ]
    positivity
  have hw0 : 0 ≤ w := by
    dsimp [w]
    positivity
  have hra : r ≤ √A := by
    apply (sq_le_sq₀ (le_of_lt hrpos) (Real.sqrt_nonneg A)).mp
    simpa only [Real.sq_sqrt (le_of_lt hApos)] using h1
  have hdenr : r ^ 3 ≤ A * √A := by
    calc
      r ^ 3 = r ^ 2 * r := by ring
      _ ≤ A * √A := mul_le_mul h1 hra (le_of_lt hrpos) (le_of_lt hApos)
  have hwv : w ≤ v :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hrpos 3) hdenr
  have hDfinal : |D| ≤ w * (2 * κ + v) := by
    calc
      |D| ≤ 2 * κ * σ + σ ^ 2 := hDabs
      _ = σ * (2 * κ + σ) := by ring
      _ ≤ w * (2 * κ + w) :=
        mul_le_mul hσw (by linarith only [hσw]) (by positivity) hw0
      _ ≤ w * (2 * κ + v) :=
        mul_le_mul_of_nonneg_left (by linarith only [hwv]) hw0
  calc
    |nSide false false A B (κ ^ 2) - theta0 * κ ^ 2| = theta0 * |D| := by
      rw [hN, abs_mul, abs_of_nonneg hθ]
    _ ≤ theta0 * (w * (2 * κ + v)) := mul_le_mul_of_nonneg_left hDfinal hθ

private lemma tail_pointwise_bound {κ R A B : ℝ}
    (hκ : 0 < κ) (hR : 1.1 ≤ R)
    (hU : 0 < 2 * R ^ 2 - 2 - theta0 * κ ^ 2 -
      theta0 * (1.822 / R ^ 3 * (2 * κ + 1.822 / R ^ 3)))
    (hz : (A, B) ∈ dSet κ) (hAR : R ^ 2 ≤ A) (hAB : A ≤ B) :
    phi A B (κ ^ 2) ≤
      (theta0 ^ 2 * (2 * κ + 1.822 / R ^ 3) ^ 2 * 3.32 /
        (4 * (2 * R ^ 2 - 2 - theta0 * κ ^ 2 -
          theta0 * (1.822 / R ^ 3 * (2 * κ + 1.822 / R ^ 3))))) / A ^ 3 := by
  let N : ℝ := nSide false false A B (κ ^ 2)
  let W : ℝ := 1.822 / R ^ 3
  let T : ℝ := 2 * κ + W
  let U : ℝ := 2 * R ^ 2 - 2 - theta0 * κ ^ 2 - theta0 * (W * T)
  let w : ℝ := 1.822 / (A * √A)
  change phi A B (κ ^ 2) ≤ (theta0 ^ 2 * T ^ 2 * 3.32 / (4 * U)) / A ^ 3
  have hθ : 0 ≤ theta0 := by norm_num [theta0]
  have hRp : 0 < R := by linarith
  have hAp : 0 < A := hz.1
  have hUpos : 0 < U := hU
  have hAout : 1.1 ≤ A := by
    nlinarith only [hR, hAR, sq_nonneg (R - 1.1)]
  have hAn : ¬ A < 1 := by linarith only [hAout]
  have hBn : ¬ B < 1 := by linarith only [hAout, hAB]
  have hw0 : 0 ≤ w := by
    dsimp [w]
    positivity
  have hT0 : 0 ≤ T := by
    dsimp [T, W]
    positivity
  have hNerr : |N - theta0 * κ ^ 2| ≤ theta0 * (w * T) :=
    nSide_close hκ hR hz hAR hAB
  have hRroot : R ≤ √A := by
    apply (sq_le_sq₀ (le_of_lt hRp) (Real.sqrt_nonneg A)).mp
    simpa only [Real.sq_sqrt (le_of_lt hAp)] using hAR
  have hdenr : R ^ 3 ≤ A * √A := by
    calc
      R ^ 3 = R ^ 2 * R := by ring
      _ ≤ A * √A := mul_le_mul hAR hRroot (le_of_lt hRp) (le_of_lt hAp)
  have hwW : w ≤ W := by
    dsimp only [w, W]
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hRp 3) hdenr
  have hNupper : N ≤ theta0 * κ ^ 2 + theta0 * (W * T) := by
    have hstep : N - theta0 * κ ^ 2 ≤ theta0 * (w * T) :=
      (le_abs_self _).trans hNerr
    have hright : theta0 * (w * T) ≤ theta0 * (W * T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwW hT0) hθ
    linarith only [hstep, hright]
  have hden : U ≤ A - 1 + (B - 1) - N := by
    dsimp only [U]
    linarith only [hAR, hAB, hNupper]
  have hdenpos : 0 < 4 * (A - 1 + (B - 1) - N) :=
    mul_pos (by norm_num) (lt_of_lt_of_le hUpos hden)
  have hnum : (theta0 * κ ^ 2 - N) ^ 2 ≤ (theta0 * (w * T)) ^ 2 := by
    have herr : |theta0 * κ ^ 2 - N| ≤ theta0 * (w * T) := by
      rw [abs_sub_comm]
      exact hNerr
    have hsq := (sq_le_sq₀ (abs_nonneg (theta0 * κ ^ 2 - N))
      (mul_nonneg hθ (mul_nonneg hw0 hT0))).2 herr
    simpa only [sq_abs] using hsq
  have hw2 : w ^ 2 = (1.822 : ℝ) ^ 2 / A ^ 3 := by
    dsimp only [w]
    rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hAp)]
    congr 1 <;> ring
  have hnumloose : (theta0 * (w * T)) ^ 2 ≤ theta0 ^ 2 * T ^ 2 * 3.32 / A ^ 3 := by
    calc
      (theta0 * (w * T)) ^ 2 = theta0 ^ 2 * T ^ 2 * w ^ 2 := by ring
      _ = theta0 ^ 2 * T ^ 2 * (1.822 : ℝ) ^ 2 / A ^ 3 := by
        rw [hw2]
        ring
      _ ≤ theta0 ^ 2 * T ^ 2 * 3.32 / A ^ 3 := by
        apply div_le_div_of_nonneg_right ?_ (le_of_lt (pow_pos hAp 3))
        exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have hphi : phi A B (κ ^ 2) =
      (theta0 * κ ^ 2 - N) ^ 2 / (4 * (A - 1 + (B - 1) - N)) := by
    simp [phi, hAn, hBn, phiSide, bSide, uSide, mSide, eSide, N]
  calc
    phi A B (κ ^ 2) =
        (theta0 * κ ^ 2 - N) ^ 2 / (4 * (A - 1 + (B - 1) - N)) := hphi
    _ ≤ (theta0 ^ 2 * T ^ 2 * 3.32 / A ^ 3) /
        (4 * (A - 1 + (B - 1) - N)) :=
      div_le_div_of_nonneg_right (hnum.trans hnumloose) (le_of_lt hdenpos)
    _ ≤ (theta0 ^ 2 * T ^ 2 * 3.32 / A ^ 3) / (4 * U) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos (by norm_num) hUpos)
        (mul_le_mul_of_nonneg_left hden (by norm_num))
    _ = (theta0 ^ 2 * T ^ 2 * 3.32 / (4 * U)) / A ^ 3 := by ring

private lemma tail_rpow_neg_two (A : ℝ) :
    A ^ (-2 : ℝ) = 1 / A ^ 2 := by
  rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  simp [zpow_neg, one_div]

private lemma tail_rpow_neg_three (A : ℝ) :
    A ^ (-3 : ℝ) = 1 / A ^ 3 := by
  rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  simp [zpow_neg, one_div]

private lemma tail_radial_lintegral (κ R C : ℝ)
    (hκ : 0 ≤ κ) (hR : 0 < R) (hC : 0 ≤ C) :
    (∫⁻ A : ℝ in Ici (R ^ 2),
      ENNReal.ofReal
        (C * κ * (2 / R * A ^ (-2 : ℝ) + κ * A ^ (-3 : ℝ)))) =
      ENNReal.ofReal (C * κ * (2 / R ^ 3 + κ / (2 * R ^ 4))) := by
  have hR2 : 0 < R ^ 2 := pow_pos hR 2
  have hi2 : IntegrableOn (fun A : ℝ => A ^ (-2 : ℝ)) (Ioi (R ^ 2)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hR2
  have hi3 : IntegrableOn (fun A : ℝ => A ^ (-3 : ℝ)) (Ioi (R ^ 2)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hR2
  have hint : IntegrableOn
      (fun A : ℝ => C * κ * (2 / R * A ^ (-2 : ℝ) + κ * A ^ (-3 : ℝ)))
      (Ioi (R ^ 2)) :=
    ((hi2.const_mul (2 / R)).add (hi3.const_mul κ)).const_mul (C * κ)
  have hnonneg : ∀ᵐ A : ℝ ∂volume.restrict (Ioi (R ^ 2)),
      0 ≤ C * κ * (2 / R * A ^ (-2 : ℝ) + κ * A ^ (-3 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with A hA
    have hAp : 0 < A := hR2.trans hA
    positivity
  have hval :
      (∫ A : ℝ in Ioi (R ^ 2),
        C * κ * (2 / R * A ^ (-2 : ℝ) + κ * A ^ (-3 : ℝ))) =
      C * κ * (2 / R ^ 3 + κ / (2 * R ^ 4)) := by
    rw [integral_const_mul,
      integral_add (hi2.const_mul (2 / R)) (hi3.const_mul κ),
      integral_const_mul, integral_const_mul]
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR2,
      integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hR2]
    rw [show (-2 : ℝ) + 1 = -1 by norm_num,
      show (-3 : ℝ) + 1 = -2 by norm_num,
      Real.rpow_neg_one, tail_rpow_neg_two]
    field_simp [ne_of_gt hR] <;> ring
  have hrestr :
      (volume : Measure ℝ).restrict (Ici (R ^ 2)) =
        volume.restrict (Ioi (R ^ 2)) := by
    apply Measure.restrict_congr_set
    have hne : ∀ᵐ A : ℝ ∂volume, A ≠ R ^ 2 := by
      apply (ae_iff).2
      simp
    filter_upwards [hne] with A hA
    apply propext
    change R ^ 2 ≤ A ↔ R ^ 2 < A
    constructor
    · intro hle
      exact lt_of_le_of_ne hle (Ne.symm hA)
    · exact le_of_lt
  rw [hrestr, ← ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  exact congrArg ENNReal.ofReal hval

private lemma tail_strip_lintegral (κ R C : ℝ)
    (hκ : 0 ≤ κ) (hR : 0 < R) (hC : 0 ≤ C) :
    ∫⁻ z in {z : ℝ × ℝ |
        R ^ 2 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ (√z.1 + κ) ^ 2},
      ENNReal.ofReal (C / z.1 ^ 3)
      ≤ ENNReal.ofReal (C * κ * (2 / R ^ 3 + κ / (2 * R ^ 4))) := by
  let T : Set (ℝ × ℝ) :=
    {z | R ^ 2 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ (√z.1 + κ) ^ 2}
  let f : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (C / z.1 ^ 3)
  have htop : Measurable (fun z : ℝ × ℝ => (√z.1 + κ) ^ 2) := by
    fun_prop
  have hT : MeasurableSet T := by
    dsimp only [T]
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd htop))
  change (∫⁻ z in T, f z) ≤ _
  calc
    (∫⁻ z in T, f z) = ∫⁻ z, T.indicator f z :=
      (lintegral_indicator hT f).symm
    _ ≤ ∫⁻ A : ℝ, ∫⁻ B : ℝ, T.indicator f (A, B) := by
      rw [Measure.volume_eq_prod]
      exact lintegral_prod_le _
    _ ≤ ∫⁻ A : ℝ in Ici (R ^ 2),
        ENNReal.ofReal
          (C * κ * (2 / R * A ^ (-2 : ℝ) + κ * A ^ (-3 : ℝ))) := by
      rw [← lintegral_indicator measurableSet_Ici]
      apply lintegral_mono
      intro A
      by_cases hA : R ^ 2 ≤ A
      · have hAi : A ∈ Ici (R ^ 2) := hA
        rw [Set.indicator_of_mem hAi]
        have hAp : 0 < A := lt_of_lt_of_le (pow_pos hR 2) hA
        have hfun :
            (fun B : ℝ => T.indicator f (A, B)) =
              (Icc A ((√A + κ) ^ 2)).indicator
                (fun _ : ℝ => ENNReal.ofReal (C / A ^ 3)) := by
          funext B
          simp only [T, f, Set.indicator, Set.mem_setOf_eq, Set.mem_Icc, hA, true_and]
        have hinner :
            (∫⁻ B : ℝ, T.indicator f (A, B)) =
              ENNReal.ofReal (C / A ^ 3) *
                ENNReal.ofReal ((√A + κ) ^ 2 - A) := by
          rw [hfun, lintegral_indicator measurableSet_Icc]
          simp [Real.volume_Icc]
        have hRa : R ≤ √A := by
          apply (sq_le_sq₀ (le_of_lt hR) (Real.sqrt_nonneg A)).mp
          simpa only [Real.sq_sqrt (le_of_lt hAp)] using hA
        have hroot : √A ≤ A / R := by
          apply (le_div_iff₀ hR).2
          calc
            √A * R ≤ √A * √A :=
              mul_le_mul_of_nonneg_left hRa (Real.sqrt_nonneg A)
            _ = A := by
              simpa only [pow_two] using Real.sq_sqrt (le_of_lt hAp)
        have hlength : (√A + κ) ^ 2 - A = κ * (2 * √A + κ) := by
          calc
            (√A + κ) ^ 2 - A = (√A) ^ 2 - A + κ * (2 * √A + κ) := by ring
            _ = κ * (2 * √A + κ) := by
              rw [Real.sq_sqrt (le_of_lt hAp)]
              ring
        have hca : 0 ≤ C / A ^ 3 :=
          div_nonneg hC (le_of_lt (pow_pos hAp 3))
        change (∫⁻ B : ℝ, T.indicator f (A, B)) ≤ _
        rw [hinner, ← ENNReal.ofReal_mul hca]
        apply ENNReal.ofReal_le_ofReal
        rw [tail_rpow_neg_two, tail_rpow_neg_three, hlength]
        calc
          C / A ^ 3 * (κ * (2 * √A + κ))
              ≤ C / A ^ 3 * (κ * (2 * (A / R) + κ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith only [hroot]) hκ) hca
          _ = C * κ * (2 / R * (1 / A ^ 2) + κ * (1 / A ^ 3)) := by
            field_simp [ne_of_gt hAp, ne_of_gt hR] <;> ring
      · have hAi : A ∉ Ici (R ^ 2) := hA
        rw [Set.indicator_of_notMem hAi]
        simp [T, Set.indicator, hA]
    _ = ENNReal.ofReal (C * κ * (2 / R ^ 3 + κ / (2 * R ^ 4))) :=
      tail_radial_lintegral κ R C hκ hR hC

private lemma tail_bound_integral (κ R : ℝ) (hκ : 0 < κ) (hR : 1.1 ≤ R)
    (hU : 0 < 2 * R ^ 2 - 2 - theta0 * κ ^ 2 -
      theta0 * (1.822 / R ^ 3 * (2 * κ + 1.822 / R ^ 3))) :
    ∫⁻ z in dSet κ ∩ {z | R ^ 2 ≤ z.1 ∧ z.1 ≤ z.2}, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2))
      ≤ ENNReal.ofReal (theta0 ^ 2 * (2 * κ + 1.822 / R ^ 3) ^ 2 * 3.32 * κ *
          (2 / R ^ 3 + κ / (2 * R ^ 4)) /
          (4 * (2 * R ^ 2 - 2 - theta0 * κ ^ 2 -
            theta0 * (1.822 / R ^ 3 * (2 * κ + 1.822 / R ^ 3))))) := by
  let U : ℝ := 2 * R ^ 2 - 2 - theta0 * κ ^ 2 -
    theta0 * (1.822 / R ^ 3 * (2 * κ + 1.822 / R ^ 3))
  let C : ℝ := theta0 ^ 2 * (2 * κ + 1.822 / R ^ 3) ^ 2 * 3.32 / (4 * U)
  let S : Set (ℝ × ℝ) := dSet κ ∩ {z | R ^ 2 ≤ z.1 ∧ z.1 ≤ z.2}
  let T : Set (ℝ × ℝ) :=
    {z | R ^ 2 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ (√z.1 + κ) ^ 2}
  have hRp : 0 < R := by linarith
  have hUpos : 0 < U := hU
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hS : MeasurableSet S := by
    dsimp only [S]
    refine MeasurableSet.inter ?_ ?_
    · change MeasurableSet {z : ℝ × ℝ |
        0 < z.1 ∧ (z.2 - z.1 - κ ^ 2) ^ 2 < 4 * κ ^ 2 * z.1}
      have hf : Measurable (fun z : ℝ × ℝ => (z.2 - z.1 - κ ^ 2) ^ 2) := by
        fun_prop
      have hg : Measurable (fun z : ℝ × ℝ => 4 * κ ^ 2 * z.1) := by
        fun_prop
      exact (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt hf hg)
    · exact (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_snd)
  have hT : MeasurableSet T := by
    have htop : Measurable (fun z : ℝ × ℝ => (√z.1 + κ) ^ 2) := by
      fun_prop
    dsimp only [T]
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd htop))
  have hST : S ⊆ T := by
    intro z hz
    obtain ⟨hzD, hzA, hzAB⟩ := hz
    refine ⟨hzA, hzAB, ?_⟩
    obtain ⟨hg, _, _⟩ := radial_pair_abs_bounds (le_of_lt hκ)
      (le_of_lt hzD.1) ((le_of_lt hzD.1).trans hzAB) (le_of_lt hzD.2)
    have hglo := (abs_le.mp hg).1
    have hs : (√z.1) ^ 2 = z.1 := Real.sq_sqrt (le_of_lt hzD.1)
    nlinarith only [hglo, hs]
  change (∫⁻ z in S, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2))) ≤ _
  calc
    (∫⁻ z in S, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2)))
        ≤ ∫⁻ z in S, ENNReal.ofReal (C / z.1 ^ 3) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with z hz
      exact ENNReal.ofReal_le_ofReal
        (tail_pointwise_bound hκ hR hU hz.1 hz.2.1 hz.2.2)
    _ ≤ ∫⁻ z in T, ENNReal.ofReal (C / z.1 ^ 3) := by
      rw [← lintegral_indicator hS, ← lintegral_indicator hT]
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ S
      · simp only [Set.indicator_of_mem hz, Set.indicator_of_mem (hST hz)]
        exact le_rfl
      · rw [Set.indicator_of_notMem hz]
        exact bot_le
    _ ≤ ENNReal.ofReal (C * κ * (2 / R ^ 3 + κ / (2 * R ^ 4))) :=
      tail_strip_lintegral κ R C (le_of_lt hκ) hRp hC
    _ = ENNReal.ofReal (theta0 ^ 2 * (2 * κ + 1.822 / R ^ 3) ^ 2 * 3.32 * κ *
          (2 / R ^ 3 + κ / (2 * R ^ 4)) /
          (4 * (2 * R ^ 2 - 2 - theta0 * κ ^ 2 -
            theta0 * (1.822 / R ^ 3 * (2 * κ + 1.822 / R ^ 3))))) := by
      apply congrArg ENNReal.ofReal
      dsimp only [C, U]
      ring

/-- The part of the integral with `R ≤ |p| ≤ |p + K|`. -/
theorem tail_bound (κ R : ℝ) (hκ : 0 < κ) (hR : 1.1 ≤ R)
    (hU : 0 < 2 * R ^ 2 - 2 - theta0 * κ ^ 2 -
      theta0 * (1.822 / R ^ 3 * (2 * κ + 1.822 / R ^ 3))) :
    ∫⁻ z in dSet κ ∩ {z | R ^ 2 ≤ z.1 ∧ z.1 ≤ z.2}, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2))
      ≤ ENNReal.ofReal (theta0 ^ 2 * (2 * κ + 1.822 / R ^ 3) ^ 2 * 3.32 * κ *
          (2 / R ^ 3 + κ / (2 * R ^ 4)) /
          (4 * (2 * R ^ 2 - 2 - theta0 * κ ^ 2 -
            theta0 * (1.822 / R ^ 3 * (2 * κ + 1.822 / R ^ 3))))) := by
  exact tail_bound_integral κ R hκ hR hU

end HubbardFerro.Cert3D
