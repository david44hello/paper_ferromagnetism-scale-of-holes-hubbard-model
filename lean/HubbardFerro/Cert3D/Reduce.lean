-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.Radial

/-! # The integrand of `Ξ₀` in the two squared radii -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-- `ξ(r)² ≤ 0.4345 |r² - 1|`. -/
theorem xi_sq_le (r : ℝ) (hr : 0 ≤ r) : xi r ^ 2 ≤ 0.4345 * |r ^ 2 - 1| := by
  by_cases hout : 1 ≤ r
  · have hrpos : 0 < r := by linarith
    have hrne : r ≠ 0 := ne_of_gt hrpos
    have hr2 : 1 ≤ r ^ 2 := by
      nlinarith [sq_nonneg (r - 1)]
    let s : ℝ := 1 / r ^ 2
    have hs0 : 0 ≤ s := by
      dsimp [s]
      positivity
    have hs1 : s ≤ 1 := by
      dsimp [s]
      apply (div_le_iff₀ (by positivity : 0 < r ^ 2)).2
      nlinarith
    have hs2 : s ^ 2 ≤ s := by
      nlinarith only [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
    have hq0 : 0 ≤ 1 + s / 2 - 0.5355 * s ^ 2 := by
      nlinarith only [hs0, hs1, hs2]
    have hq1 : 1 + s / 2 - 0.5355 * s ^ 2 ≤ 1.117 := by
      nlinarith only [sq_nonneg (1071 * s - 500)]
    have hq2 : (1 + s / 2 - 0.5355 * s ^ 2) ^ 2 ≤ (1.117 : ℝ) ^ 2 := by
      nlinarith only [mul_self_le_mul_self hq0 hq1]
    have hfac :
        1 + 1 / (2 * r ^ 2) - 0.5355 / r ^ 4 =
          1 + s / 2 - 0.5355 * s ^ 2 := by
      dsimp [s]
      field_simp [hrne] <;> ring
    have hrad : 0 ≤ theta0 * (r ^ 2 - 1) :=
      mul_nonneg (by norm_num [theta0]) (sub_nonneg.mpr hr2)
    rw [xi, if_pos hout, mul_pow, Real.sq_sqrt hrad, hfac,
      abs_of_nonneg (sub_nonneg.mpr hr2)]
    have hmul := mul_le_mul_of_nonneg_left hq2 hrad
    norm_num [theta0] at hmul ⊢
    nlinarith only [hr2, hmul]
  · have hrl : r < 1 := lt_of_not_ge hout
    have hr2 : r ^ 2 ≤ 1 := by
      nlinarith only [mul_self_le_mul_self hr (le_of_lt hrl)]
    have hrad : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr hr2
    simp only [xi, if_neg hout, mul_pow, Real.sq_sqrt hrad]
    rw [abs_of_nonpos (by linarith : r ^ 2 - 1 ≤ 0)]
    nlinarith only [hr2, sq_nonneg (1 - r ^ 2)]

theorem norm_Phi0 (p : Mom 3) : ‖Phi0 p‖ ^ 2 ≤ xi ‖p‖ ^ 2 := by
  by_cases hp : p = 0
  · subst p
    norm_num [Phi0, xi]
  · have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
    have hnorm : ‖Phi0 p‖ = |xi ‖p‖| := by
      simp only [Phi0, norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (norm_nonneg p)]
      exact div_mul_cancel₀ _ hn
    exact le_of_eq (by rw [hnorm, sq_abs])

/-- **Lemma 5.4.** `U₀(p, p') ≥ 0.131 (|e| + |e'|)`. -/
theorem lemma_5_4 (p p' : Mom 3) :
    0.131 * (|wSq p - 1| + |wSq p' - 1|) ≤ pairU wSq 1 Phi0 p p' := by
  have hnorm := mul_self_le_mul_self
    (norm_nonneg (Phi0 p - Phi0 p')) (norm_sub_le (Phi0 p) (Phi0 p'))
  have hdiff :
      ‖Phi0 p - Phi0 p'‖ ^ 2 ≤ 2 * ‖Phi0 p‖ ^ 2 + 2 * ‖Phi0 p'‖ ^ 2 := by
    nlinarith only [hnorm, sq_nonneg (‖Phi0 p‖ - ‖Phi0 p'‖)]
  have hp := (norm_Phi0 p).trans (xi_sq_le ‖p‖ (norm_nonneg p))
  have hp' := (norm_Phi0 p').trans (xi_sq_le ‖p'‖ (norm_nonneg p'))
  dsimp only [pairU, wSq]
  nlinarith only [hdiff, hp, hp']

private lemma reduce_xi_div_eq_yOut (r : ℝ) (hr : 1 ≤ r) :
    xi r / r = yOut (r ^ 2) := by
  have hrpos : 0 < r := by linarith
  have hrne : r ≠ 0 := ne_of_gt hrpos
  have hrad :
      theta0 * (r ^ 2 - 1) = r ^ 2 * (theta0 * (1 - 1 / r ^ 2)) := by
    field_simp [hrne] <;> ring
  have hsqrt :
      √(theta0 * (r ^ 2 - 1)) = r * √(theta0 * (1 - 1 / r ^ 2)) := by
    rw [hrad, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq (le_of_lt hrpos)]
  rw [xi, if_pos hr, hsqrt]
  unfold yOut
  rw [show (r ^ 2) ^ 2 = r ^ 4 by ring]
  field_simp [hrne] <;> ring

/-- `Φ₀(p) = ± (|ξ| / r) p`. -/
theorem Phi0_eq (p : Mom 3) :
    Phi0 p = (if ‖p‖ ^ 2 < 1 then -yIn (‖p‖ ^ 2) else yOut (‖p‖ ^ 2)) • p := by
  by_cases hp : p = 0
  · subst p
    simp [Phi0]
  · have hpn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
    unfold Phi0
    apply congrArg (fun a : ℝ => a • p)
    by_cases hi : ‖p‖ ^ 2 < 1
    · have hr : ¬1 ≤ ‖p‖ := by
        intro h
        nlinarith [sq_nonneg (‖p‖ - 1)]
      rw [if_pos hi, xi, if_neg hr, yIn]
      field_simp [hpn] <;> ring
    · have hi' : 1 ≤ ‖p‖ ^ 2 := le_of_not_gt hi
      have hr : 1 ≤ ‖p‖ := by
        by_contra h
        have hlt : ‖p‖ < 1 := lt_of_not_ge h
        have hprod : 0 < (1 - ‖p‖) * (1 + ‖p‖) :=
          mul_pos (sub_pos.mpr hlt) (by positivity)
        nlinarith
      rw [if_neg hi]
      exact reduce_xi_div_eq_yOut ‖p‖ hr

/-- `|Φ₀(p) - Φ₀(p')|²` in the squared radii. -/
theorem norm_Phi0_sub_sq (p K : Mom 3) :
    ‖Phi0 p - Phi0 (p + K)‖ ^ 2 =
      nSide (decide (‖p‖ ^ 2 < 1)) (decide (‖p + K‖ ^ 2 < 1))
        (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := by
  have hinner :
      2 * inner ℝ p (p + K) = ‖p‖ ^ 2 + ‖p + K‖ ^ 2 - ‖K‖ ^ 2 := by
    have h := norm_sub_sq_real p (p + K)
    have hk : p - (p + K) = -K := by abel
    rw [hk, norm_neg] at h
    linarith
  have hexp (a b : ℝ) :
      ‖a • p - b • (p + K)‖ ^ 2 =
        a ^ 2 * ‖p‖ ^ 2 + b ^ 2 * ‖p + K‖ ^ 2 -
          a * b * (‖p‖ ^ 2 + ‖p + K‖ ^ 2 - ‖K‖ ^ 2) := by
    rw [norm_sub_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_smul_right]
    rw [← hinner]
    ring
  rw [Phi0_eq p, Phi0_eq (p + K), hexp]
  by_cases ha : ‖p‖ ^ 2 < 1 <;> by_cases hb : ‖p + K‖ ^ 2 < 1 <;>
    simp [ha, hb, nSide, ySide, sgn2] <;> ring

private lemma reduce_abs_sub_one (A : ℝ) :
    |A - 1| = if A < 1 then 1 - A else A - 1 := by
  by_cases h : A < 1
  · rw [if_pos h, abs_of_neg (by linarith : A - 1 < 0)]
    ring
  · rw [if_neg h, abs_of_nonneg (by linarith : 0 ≤ A - 1)]

private lemma reduce_max_one_sub (A : ℝ) :
    max 0 (1 - A) = if A < 1 then 1 - A else 0 := by
  by_cases h : A < 1
  · rw [if_pos h, max_eq_right (by linarith : (0 : ℝ) ≤ 1 - A)]
  · rw [if_neg h, max_eq_left (by linarith : 1 - A ≤ (0 : ℝ))]

private lemma reduce_eSide_decide (A : ℝ) :
    eSide (decide (A < 1)) A = |A - 1| := by
  rw [reduce_abs_sub_one]
  by_cases h : A < 1 <;> simp [eSide, h]

private lemma reduce_pairU_eq_uSide (p K : Mom 3) :
    pairU wSq 1 Phi0 p (p + K) =
      uSide (decide (‖p‖ ^ 2 < 1)) (decide (‖p + K‖ ^ 2 < 1))
        (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := by
  simp only [pairU, uSide, wSq, norm_Phi0_sub_sq, reduce_eSide_decide]

/-- The integrand of `Ξ₀` in the squared radii. -/
theorem beta0_eq (K p : Mom 3) :
    beta0 K p =
      pPart (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) -
        phi (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := by
  have hdiff : wSq (p - (p + K)) = ‖K‖ ^ 2 := by
    have hvec : p - (p + K) = -K := by abel
    simp [hvec, wSq]
  have hbound := lemma_5_4 p (p + K)
  simp only [pairU, wSq, norm_Phi0_sub_sq] at hbound
  unfold beta0 pairBeta negE pairU pairE
  simp only [norm_Phi0_sub_sq p K, hdiff]
  simp only [wSq]
  unfold pPart phi phiSide uSide bSide
  generalize hA : ‖p‖ ^ 2 = A at hbound ⊢
  generalize hB : ‖p + K‖ ^ 2 = B at hbound ⊢
  generalize hk : ‖K‖ ^ 2 = k at hbound ⊢
  generalize hN :
    nSide (decide (A < 1)) (decide (B < 1)) A B k = N at hbound ⊢
  simp only [reduce_abs_sub_one, reduce_max_one_sub] at hbound ⊢
  by_cases ha : A < 1
  · by_cases hb : B < 1
    · simp [ha, hb, eSide, mSide] at hbound ⊢
      have hpos : 0 < 1 - A + (1 - B) - N := by
        linarith
      have hden : 1 - A + (1 - B) - N ≠ 0 := ne_of_gt hpos
      field_simp [hden] <;> ring
    · simp [ha, hb, eSide, mSide] <;> ring
  · by_cases hb : B < 1
    · simp [ha, hb, eSide, mSide] <;> ring
    · simp [ha, hb, eSide, mSide] <;> ring

/-- `phi` is not negative at the pairs `(|p|², |p + K|²)`. -/
theorem phi_nonneg (K p : Mom 3) :
    0 ≤ phi (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := by
  have hbase : 0 ≤ 0.131 * (|wSq p - 1| + |wSq (p + K) - 1|) :=
    mul_nonneg (by norm_num) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hu := hbase.trans (lemma_5_4 p (p + K))
  rw [reduce_pairU_eq_uSide p K] at hu
  unfold phi phiSide
  exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hu)

theorem measurable_phi (k : ℝ) : Measurable fun z : ℝ × ℝ => phi z.1 z.2 k := by
  have hside (i j : Bool) :
      Measurable (fun z : ℝ × ℝ => phiSide i j z.1 z.2 k) := by
    cases i <;> cases j <;>
      simp [phiSide, bSide, uSide, nSide, eSide, mSide, sgn2, ySide, yIn, yOut] <;>
      fun_prop
  have hA : MeasurableSet {z : ℝ × ℝ | z.1 < 1} :=
    measurableSet_lt measurable_fst measurable_const
  have hB : MeasurableSet {z : ℝ × ℝ | z.2 < 1} :=
    measurableSet_lt measurable_snd measurable_const
  have heq :
      (fun z : ℝ × ℝ => phi z.1 z.2 k) =
        (fun z : ℝ × ℝ =>
          if z.1 < 1 then
            if z.2 < 1 then phiSide true true z.1 z.2 k
            else phiSide true false z.1 z.2 k
          else
            if z.2 < 1 then phiSide false true z.1 z.2 k
            else phiSide false false z.1 z.2 k) := by
    funext z
    by_cases ha : z.1 < 1 <;> by_cases hb : z.2 < 1 <;>
      simp [phi, ha, hb]
  rw [heq]
  exact Measurable.ite hA
    (Measurable.ite hB (hside true true) (hside true false))
    (Measurable.ite hB (hside false true) (hside false false))

end HubbardFerro.Cert3D
