-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.EndsTools

/-! # Large `|K|` in two dimensions

For `|K| ≥ 10` and `|p| ≤ |p + K|` we have `4 β₀ ≥ (1 - |p|²)₊ - ε(|p|)` with an explicit function `ε`. So `4 β₀` is at
least the sum of two radial functions, one around each of the two points. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

/-- `|p - h(|p|²) p|` as a function of `r = |p|`. -/
def tauF (r : ℝ) : ℝ := (1 - hh (r ^ 2)) * r

theorem tauF_in {r : ℝ} (h0 : 0 ≤ r) (h : r < 1) : tauF r = r := by
  unfold tauF hh
  rw [ite_eq_right (by nlinarith)]; ring

theorem tauF_out {r : ℝ} (h : 1 ≤ r) : tauF r = 1 / r ^ 3 := by
  unfold tauF hh
  rw [ite_eq_left (by nlinarith)]
  field_simp; ring

/-- `|2 b - G| ≤ (θ/4) δ (2 |K| + δ)`, where `δ` bounds the change of `p - h(|p|²) p`. -/
theorem num_bound (K p : Mom 2) {δ : ℝ} (hδ : tauF ‖p‖ + tauF ‖p + K‖ ≤ δ) :
    |theta1 / 4 * ‖K‖ ^ 2 - (gF theta1 (‖p‖ ^ 2) + gF theta1 (‖p + K‖ ^ 2)
      - 2 * iF theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)) / 2| ≤ 0.13375 * (δ * (2 * ‖K‖ + δ)) := by
  have hθ : 0 ≤ theta1 := by norm_num [theta1]
  let σ : Mom 2 → Mom 2 := fun p => (1 - hh (‖p‖ ^ 2)) • p
  have hσ : ∀ p, ‖σ p‖ = tauF ‖p‖ := fun p => by
    simp only [σ, tauF]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hh_le_one _))]
  have hΦ : ∀ p, Phi0 theta1 p = Real.sqrt (theta1 / 2) • (p - σ p) := fun p => by
    rw [Phi0_eq, mul_smul]
    simp only [σ, sub_smul, one_smul, sub_sub_cancel]
  have hd : ‖σ (p + K) - σ p‖ ≤ δ := (norm_sub_le _ _).trans (by rw [hσ, hσ]; linarith)
  have hG : (gF theta1 (‖p‖ ^ 2) + gF theta1 (‖p + K‖ ^ 2)
      - 2 * iF theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)) / 2 = theta1 / 4 * ‖K - (σ (p + K) - σ p)‖ ^ 2 := by
    rw [← pairG_eq hθ]
    unfold pairG
    rw [hΦ, hΦ, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity),
      show p - σ p - (p + K - σ (p + K)) = -(K - (σ (p + K) - σ p)) by abel, norm_neg]
    ring
  rw [hG]
  generalize σ (p + K) - σ p = v at hd
  have h1 := norm_sub_norm_le K v
  have h2 := norm_sub_le K v
  have h3 := norm_nonneg (K - v)
  have h4 := norm_nonneg v
  have h5 := norm_nonneg K
  have h6 : |‖K‖ ^ 2 - ‖K - v‖ ^ 2| ≤ δ * (2 * ‖K‖ + δ) := by
    rw [abs_le]
    constructor
    · nlinarith
    · have h7 : ‖K‖ - ‖K - v‖ ≤ δ := by linarith
      rcases le_total ‖K‖ ‖K - v‖ with h | h
      · nlinarith [mul_nonneg (h4.trans hd) (by linarith : 0 ≤ 2 * ‖K‖ + δ)]
      · nlinarith [mul_le_mul h7 (by linarith : ‖K‖ + ‖K - v‖ ≤ 2 * ‖K‖ + δ) (by linarith) (h4.trans hd)]
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  have : theta1 / 4 = 0.13375 := by norm_num [theta1]
  rw [this]
  exact mul_le_mul_of_nonneg_left h6 (by norm_num)

/-- `D₀` for two points outside the disk. -/
theorem dF_out {K p : Mom 2} (h1 : 1 ≤ ‖p‖) (h2 : 1 ≤ ‖p + K‖) :
    0.2325 * (‖p‖ ^ 2 + ‖p + K‖ ^ 2) - 0.2675 * (‖p‖ * ‖p + K‖) - 1
      ≤ dF theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := by
  have hθ : 0 ≤ theta1 := by norm_num [theta1]
  have hs : ∀ q : Mom 2, ‖Phi0 theta1 q‖ ≤ Real.sqrt (theta1 / 2) * ‖q‖ := fun q => by
    rw [Phi0_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hh_nonneg _))]
    have := mul_le_mul_of_nonneg_left (hh_le_one (‖q‖ ^ 2)) (Real.sqrt_nonneg (theta1 / 2))
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hr : Real.sqrt (theta1 / 2) ^ 2 = 0.2675 := by rw [Real.sq_sqrt (by positivity)]; norm_num [theta1]
  have hg : ∀ q : Mom 2, gF theta1 (‖q‖ ^ 2) ≤ 0.2675 * ‖q‖ ^ 2 := fun q => by
    rw [← Phi0_normSq hθ, ← hr, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hs q) 2
  have hi : -(0.2675 * (‖p‖ * ‖p + K‖)) ≤ iF theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := by
    rw [← Phi0_inner hθ]
    have h3 := neg_le_of_abs_le (abs_real_inner_le_norm (Phi0 theta1 p) (Phi0 theta1 (p + K)))
    have h4 := mul_le_mul (hs p) (hs (p + K)) (norm_nonneg _) (by positivity)
    calc -(0.2675 * (‖p‖ * ‖p + K‖)) = -(Real.sqrt (theta1 / 2) * ‖p‖ * (Real.sqrt (theta1 / 2) * ‖p + K‖)) := by
          rw [← hr]; ring
      _ ≤ _ := (neg_le_neg h4).trans h3
  unfold dF
  rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by nlinarith)]
  linarith [hg p, hg (p + K)]

/-- `D₀` for `p` inside and `p + K` outside the disk. -/
theorem dF_mixed {K p : Mom 2} (h1 : ‖p‖ < 1) (h2 : 1 ≤ ‖p + K‖) :
    0.2325 * ‖p + K‖ ^ 2 - 0.5 ≤ dF theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := by
  have hθ : 0 ≤ theta1 := by norm_num [theta1]
  have h0 := norm_nonneg p
  have hA : ‖p‖ ^ 2 < 1 := by nlinarith
  have hh0 : hh (‖p‖ ^ 2) = 0 := by unfold hh; rw [ite_eq_right (not_le.2 hA)]
  have hg0 : gF theta1 (‖p‖ ^ 2) = 0 := by unfold gF; rw [hh0]; ring
  have hi0 : iF theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) = 0 := by unfold iF; rw [hh0]; ring
  have hg : gF theta1 (‖p + K‖ ^ 2) ≤ 0.2675 * ‖p + K‖ ^ 2 := by
    unfold gF
    have h3 : hh (‖p + K‖ ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (hh_nonneg _) (hh_le_one _)
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖p + K‖)
    norm_num [theta1]
    linarith
  unfold dF
  rw [hg0, hi0, abs_of_neg (by linarith), abs_of_nonneg (by nlinarith)]
  linarith

private theorem quot_le {N D N₀ D₀ : ℝ} (h1 : |N| ≤ N₀) (h2 : 0 < D₀) (h3 : D₀ ≤ 2 * D) :
    N ^ 2 / (2 * D) ≤ N₀ ^ 2 / D₀ :=
  div_le_div₀ (sq_nonneg _) (sq_le_sq' (neg_le_of_abs_le h1) (le_of_abs_le h1)) h2 h3

/-- The function `ε(r)`, for `r < 1` together with `r²`. -/
def wL (r : ℝ) : ℝ :=
  if r < 1 then r ^ 2 + (0.2675 * r + 0.1006) ^ 2 / 0.3666
  else if r < 1.5 then 0.31 / r ^ 6 else if r < 2.5 then 0.47 / r ^ 6 else 3.69 / r ^ 6

/-- The indicator function of `r < 1`. -/
def uOne (r : ℝ) : ℝ := if r < 1 then 1 else 0

theorem wL_nonneg {r : ℝ} (h : 0 ≤ r) : 0 ≤ wL r := by
  unfold wL; split_ifs <;> positivity

theorem measurable_wL : Measurable wL :=
  Measurable.ite measurableSet_Iio (by fun_prop) (Measurable.ite measurableSet_Iio (by fun_prop)
    (Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)))

/-- `p` inside the disk. -/
private theorem large_in {K p : Mom 2} (hK : 10 ≤ ‖K‖) (h1 : ‖p‖ < 1) :
    1 - wL ‖p‖ ≤ q4 theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := by
  have h0 := norm_nonneg p
  have h2 : ‖K‖ - ‖p‖ ≤ ‖p + K‖ := by
    have := norm_sub_le (p + K) p
    rw [add_sub_cancel_left] at this; linarith
  have h9 : 9 ≤ ‖p + K‖ := by linarith
  have hD := dF_mixed h1 (by linarith : 1 ≤ ‖p + K‖)
  have hτ : tauF ‖p‖ + tauF ‖p + K‖ ≤ ‖p‖ + 0.0014 := by
    rw [tauF_in h0 h1, tauF_out (by linarith)]
    have : 1 / ‖p + K‖ ^ 3 ≤ 1 / 9 ^ 3 := by gcongr
    linarith
  have hN := num_bound K p hτ
  have hA : ‖p‖ ^ 2 < 1 := by nlinarith
  have hF : fF (‖p‖ ^ 2) (‖p + K‖ ^ 2) = 1 - ‖p‖ ^ 2 := by
    unfold fF
    rw [max_eq_right (by linarith), max_eq_left (by nlinarith)]; ring
  unfold q4 wL
  rw [ite_eq_left h1, hF]
  have hN' : |nF theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)| ≤ (0.2675 * ‖p‖ + 0.1006) * ‖K‖ := by
    unfold nF
    rw [hF, add_sub_assoc]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - ‖p‖ ^ 2)]
    nlinarith
  have hD' : 0.3666 * ‖K‖ ^ 2 ≤ 2 * dF theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := by
    have : (‖K‖ - 1) ^ 2 ≤ ‖p + K‖ ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have h3 := quot_le hN' (by positivity) hD'
  have h4 : ((0.2675 * ‖p‖ + 0.1006) * ‖K‖) ^ 2 / (0.3666 * ‖K‖ ^ 2) = (0.2675 * ‖p‖ + 0.1006) ^ 2 / 0.3666 := by
    have : ‖K‖ ≠ 0 := by positivity
    field_simp
  rw [h4] at h3
  linarith

/-- `p` outside the disk, one of the three ranges. -/
private theorem large_out {K p : Mom 2} (hK : 10 ≤ ‖K‖) (h1 : 1 ≤ ‖p‖) (h2 : ‖p‖ ≤ ‖p + K‖) {a c d e : ℝ} (ha : 0 ≤ a)
    (hd : 0 < d) (h3 : 1 / ‖p + K‖ ^ 3 ≤ a * (1 / ‖p‖ ^ 3)) (h4 : (1 + a) * (1 / ‖p‖ ^ 3) ≤ c * ‖K‖)
    (h5 : d * ‖K‖ ^ 2 ≤ 2 * dF theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2))
    (h6 : (0.13375 * (1 + a) * (2 + c)) ^ 2 ≤ e * d) :
    -(e / ‖p‖ ^ 6) ≤ q4 theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := by
  have hp : 0 < ‖p‖ := by linarith
  have hk : 0 < ‖K‖ := by linarith
  have hτ : tauF ‖p‖ + tauF ‖p + K‖ ≤ (1 + a) * (1 / ‖p‖ ^ 3) := by
    rw [tauF_out h1, tauF_out (h1.trans h2)]; linarith
  have hN := num_bound K p hτ
  have hF : fF (‖p‖ ^ 2) (‖p + K‖ ^ 2) = 0 := by
    unfold fF
    rw [max_eq_left (by nlinarith), max_eq_left (by nlinarith)]; ring
  unfold q4
  have hN' : |nF theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)| ≤ 0.13375 * (1 + a) * (2 + c) * (1 / ‖p‖ ^ 3) * ‖K‖ := by
    unfold nF
    rw [hF, zero_add]
    refine hN.trans ?_
    have h7 : 0 ≤ (1 + a) * (1 / ‖p‖ ^ 3) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 h7]
  have h8 := quot_le hN' (by positivity) h5
  have h9 : (0.13375 * (1 + a) * (2 + c) * (1 / ‖p‖ ^ 3) * ‖K‖) ^ 2 / (d * ‖K‖ ^ 2)
      = (0.13375 * (1 + a) * (2 + c)) ^ 2 / d * (1 / ‖p‖ ^ 6) := by
    field_simp
  have h10 : (0.13375 * (1 + a) * (2 + c)) ^ 2 / d ≤ e := (div_le_iff₀ hd).2 h6
  have h11 := mul_le_mul_of_nonneg_right h10 (by positivity : 0 ≤ 1 / ‖p‖ ^ 6)
  rw [hF]
  rw [h9] at h8
  have : e / ‖p‖ ^ 6 = e * (1 / ‖p‖ ^ 6) := by ring
  linarith

/-- The bound for `|p| ≤ |p + K|`. -/
theorem large_half {K p : Mom 2} (hK : 10 ≤ ‖K‖) (h2 : ‖p‖ ≤ ‖p + K‖) :
    uOne ‖p‖ - wL ‖p‖ ≤ q4 theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := by
  have h0 := norm_nonneg p
  have h3 : ‖K‖ ≤ ‖p‖ + ‖p + K‖ := by
    have := norm_sub_le (p + K) p
    rw [add_sub_cancel_left] at this; linarith
  unfold uOne
  by_cases h1 : ‖p‖ < 1
  · rw [ite_eq_left h1]; exact large_in hK h1
  rw [ite_eq_right h1]
  rw [not_lt] at h1
  have hD := dF_out h1 (h1.trans h2)
  have hsum : ‖K‖ ^ 2 ≤ (‖p‖ + ‖p + K‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg K) h3 2
  have hp : 0 < ‖p‖ := by linarith
  have e3 : ∀ x : ℝ, x * (1 / ‖p‖ ^ 3) = x / ‖p‖ ^ 3 := fun x => by ring
  unfold wL
  rw [ite_eq_right (not_lt.2 h1), zero_sub]
  split_ifs with h4 h5
  · have h6 : 8.5 ≤ ‖p + K‖ := by linarith
    have hdif : (0.7 * ‖K‖) ^ 2 ≤ (‖p + K‖ - ‖p‖) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    refine large_out (a := 0.0056) (c := 0.10056) (d := 0.2582) hK h1 h2 (by norm_num) (by norm_num) ?_ ?_ ?_ (by norm_num)
    · rw [e3, div_le_div_iff₀ (by positivity) (by positivity)]
      have h7 : ‖p‖ ^ 3 ≤ 1.5 ^ 3 := pow_le_pow_left₀ h0 h4.le 3
      have h8 : (8.5 : ℝ) ^ 3 ≤ ‖p + K‖ ^ 3 := pow_le_pow_left₀ (by norm_num) h6 3
      norm_num at h7 h8 ⊢; linarith
    · have : 1 / ‖p‖ ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ h1
      linarith
    · nlinarith
  · have h6 : 7.5 ≤ ‖p + K‖ := by linarith
    have hdif : (0.5 * ‖K‖) ^ 2 ≤ (‖p + K‖ - ‖p‖) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    refine large_out (a := 0.0371) (c := 0.031) (d := 0.1703) hK h1 h2 (by norm_num) (by norm_num) ?_ ?_ ?_ (by norm_num)
    · rw [e3, div_le_div_iff₀ (by positivity) (by positivity)]
      have h7 : ‖p‖ ^ 3 ≤ 2.5 ^ 3 := pow_le_pow_left₀ h0 h5.le 3
      have h8 : (7.5 : ℝ) ^ 3 ≤ ‖p + K‖ ^ 3 := pow_le_pow_left₀ (by norm_num) h6 3
      norm_num at h7 h8 ⊢; linarith
    · have : 1 / ‖p‖ ^ 3 ≤ 1 / 1.5 ^ 3 := by gcongr; exact not_lt.1 h4
      norm_num at this ⊢; linarith
    · nlinarith
  · refine large_out (a := 1) (c := 0.0128) (d := 0.07875) hK h1 h2 (by norm_num) (by norm_num) ?_ ?_ ?_ (by norm_num)
    · rw [one_mul]; gcongr
    · have : 1 / ‖p‖ ^ 3 ≤ 1 / 2.5 ^ 3 := by gcongr; exact not_lt.1 h5
      norm_num at this ⊢; linarith
    · nlinarith [sq_nonneg (‖p + K‖ - ‖p‖)]

theorem uOne_le_wL {r : ℝ} (h : 1 ≤ r) : uOne r - wL r ≤ 0 := by
  unfold uOne; rw [ite_eq_right (not_lt.2 h)]
  linarith [wL_nonneg (by linarith : 0 ≤ r)]

/-- `4 β₀` is at least the sum of two radial functions. -/
theorem large_point {K : Mom 2} (hK : 10 ≤ ‖K‖) (p : Mom 2) :
    (uOne ‖p‖ - wL ‖p‖) + (uOne ‖p + K‖ - wL ‖p + K‖) ≤ q4 theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := by
  have h3 : ‖K‖ ≤ ‖p‖ + ‖p + K‖ := by
    have := norm_sub_le (p + K) p
    rw [add_sub_cancel_left] at this; linarith
  rcases le_total ‖p‖ ‖p + K‖ with h | h
  · linarith [large_half hK h, uOne_le_wL (by linarith : 1 ≤ ‖p + K‖)]
  · have h4 := large_half (K := -K) (p := p + K) (by rwa [norm_neg]) (by rwa [add_neg_cancel_right])
    rw [add_neg_cancel_right, norm_neg, q4_swap] at h4
    linarith [uOne_le_wL (by linarith : 1 ≤ ‖p‖)]

/-! ### The integral -/

private theorem lint_pow {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b) (hC : 0 ≤ C) :
    ∫⁻ r in Ioo a b, ENNReal.ofReal (r * (C / r ^ 6)) = ENNReal.ofReal (C / 4 * (1 / a ^ 4 - 1 / b ^ 4)) := by
  have hne : ∀ x ∈ Icc a b, x ≠ 0 := fun x hx => (ha.trans_le hx.1).ne'
  rw [lint_ftc (F := fun r => -(C / 4) * (r ^ 4)⁻¹) hab]
  · congr 1; simp only [one_div]; ring
  · exact continuousOn_const.mul ((continuousOn_id.pow 4).inv₀ fun x hx => pow_ne_zero 4 (hne x hx))
  · intro x hx
    have hx0 : x ≠ 0 := hne x (Ioo_subset_Icc_self hx)
    refine (((hasDerivAt_pow 4 x).inv (pow_ne_zero 4 hx0)).const_mul (-(C / 4))).congr_deriv ?_
    field_simp; norm_num
  · intro x hx
    have : 0 < x := ha.trans hx.1
    positivity

private theorem lint_pow_Ioi {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) :
    ∫⁻ r in Ioi a, ENNReal.ofReal (r * (C / r ^ 6)) = ENNReal.ofReal (C / 4 * (1 / a ^ 4)) := by
  rw [lint_ftc_Ioi (F := fun r => -(C / 4) * (r ^ 4)⁻¹) (l := 0)]
  · congr 1; simp only [one_div]; ring
  · intro x hx
    have hx0 : x ≠ 0 := (ha.trans_le hx).ne'
    refine (((hasDerivAt_pow 4 x).inv (pow_ne_zero 4 hx0)).const_mul (-(C / 4))).congr_deriv ?_
    field_simp; norm_num
  · intro x hx
    have : 0 < x := ha.trans hx
    positivity
  · have h := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) (n := 4) (by norm_num))).const_mul (-(C / 4))
    simpa using h

theorem lint_wL : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (wL r) ≤ ENNReal.ofReal 0.4875 := by
  have hsub : Ioi (0 : ℝ) ⊆ ((Ioo 0 1 ∪ Ico 1 1.5) ∪ Ico 1.5 2.5) ∪ Ici 2.5 := by
    intro r hr
    have hr0 : 0 < r := hr
    rcases lt_or_ge r 1 with h | h
    · exact Or.inl (Or.inl (Or.inl ⟨hr0, h⟩))
    rcases lt_or_ge r 1.5 with h' | h'
    · exact Or.inl (Or.inl (Or.inr ⟨h, h'⟩))
    rcases lt_or_ge r 2.5 with h'' | h''
    · exact Or.inl (Or.inr ⟨h', h''⟩)
    · exact Or.inr h''
  have p1 : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * ENNReal.ofReal (wL r) ≤ ENNReal.ofReal 0.3616 := by
    rw [setLIntegral_congr_fun (g := fun r => ENNReal.ofReal (r * (r ^ 2 + (0.2675 * r + 0.1006) ^ 2 / 0.3666)))
      measurableSet_Ioo fun r hr => by
        simp only [wL]; rw [ite_eq_left hr.2, ← ENNReal.ofReal_mul hr.1.le]]
    rw [lint_ftc (F := fun r => r ^ 4 / 4 + (0.2675 ^ 2 * r ^ 4 / 4 + 2 * 0.2675 * 0.1006 * r ^ 3 / 3 + 0.1006 ^ 2 * r ^ 2 / 2)
      / 0.3666) zero_le_one (by fun_prop)]
    · exact ENNReal.ofReal_le_ofReal (by norm_num)
    · intro x _
      have h4 := (hasDerivAt_pow 4 x)
      have h3 := (hasDerivAt_pow 3 x)
      have h2 := (hasDerivAt_pow 2 x)
      refine ((h4.div_const 4).add ((((h4.const_mul (0.2675 ^ 2)).div_const 4).add
        ((h3.const_mul (2 * 0.2675 * 0.1006)).div_const 3)).add
        ((h2.const_mul (0.1006 ^ 2)).div_const 2) |>.div_const 0.3666)).congr_deriv ?_
      norm_num; ring
    · intro x hx
      have := hx.1
      positivity
  have p2 : ∫⁻ r in Ico (1 : ℝ) 1.5, ENNReal.ofReal r * ENNReal.ofReal (wL r) ≤ ENNReal.ofReal 0.0623 := by
    rw [setLIntegral_congr_fun (g := fun r => ENNReal.ofReal (r * (0.31 / r ^ 6)))
      measurableSet_Ico fun r hr => by
        simp only [wL]
        rw [ite_eq_right (not_lt.2 hr.1), ite_eq_left hr.2, ← ENNReal.ofReal_mul (by linarith [hr.1])],
      setLIntegral_congr Ioo_ae_eq_Ico.symm, lint_pow one_pos (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have p3 : ∫⁻ r in Ico (1.5 : ℝ) 2.5, ENNReal.ofReal r * ENNReal.ofReal (wL r) ≤ ENNReal.ofReal 0.0203 := by
    rw [setLIntegral_congr_fun (g := fun r => ENNReal.ofReal (r * (0.47 / r ^ 6)))
      measurableSet_Ico fun r hr => by
        simp only [wL]
        rw [ite_eq_right (not_lt.2 (by linarith [hr.1])), ite_eq_right (not_lt.2 hr.1), ite_eq_left hr.2,
          ← ENNReal.ofReal_mul (by linarith [hr.1])],
      setLIntegral_congr Ioo_ae_eq_Ico.symm, lint_pow (by norm_num) (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have p4 : ∫⁻ r in Ici (2.5 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (wL r) ≤ ENNReal.ofReal 0.0237 := by
    rw [setLIntegral_congr_fun (g := fun r => ENNReal.ofReal (r * (3.69 / r ^ 6)))
      measurableSet_Ici fun r hr => by
        have hr' : (2.5 : ℝ) ≤ r := hr
        simp only [wL]
        rw [ite_eq_right (not_lt.2 (by linarith)), ite_eq_right (not_lt.2 (by linarith)),
          ite_eq_right (not_lt.2 hr'), ← ENNReal.ofReal_mul (by linarith)],
      setLIntegral_congr Ioi_ae_eq_Ici.symm, lint_pow_Ioi (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  calc _ ≤ _ := lintegral_mono_set hsub
    _ ≤ _ := (lintegral_union_le _ _ _).trans (add_le_add_left ((lintegral_union_le _ _ _).trans
        (add_le_add_left (lintegral_union_le _ _ _) _)) _)
    _ ≤ ENNReal.ofReal 0.3616 + ENNReal.ofReal 0.0623 + ENNReal.ofReal 0.0203 + ENNReal.ofReal 0.0237 := by
        gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem lint_wL_plane : ∫⁻ p : Mom 2, ENNReal.ofReal (wL ‖p‖) ≤ ENNReal.ofReal (0.975 * Real.pi) := by
  have hpi := Real.pi_pos
  have h := lint_plane 0 (f := fun r _ => ENNReal.ofReal (wL r))
    ((measurable_wL.comp measurable_fst).ennreal_ofReal)
  rw [h, setLIntegral_const, Real.volume_Ioo]
  calc _ ≤ ENNReal.ofReal 0.4875 * ENNReal.ofReal (Real.pi - -Real.pi) := by gcongr; exact lint_wL
    _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

theorem uOne_eq (p : Mom 2) : uOne ‖p‖ = (Metric.ball (0 : Mom 2) 1).indicator (fun _ => (1 : ℝ)) p := by
  unfold uOne
  by_cases h : ‖p‖ < 1
  · rw [ite_eq_left h, indicator_of_mem (by simpa using h)]
  · rw [ite_eq_right h, indicator_of_notMem (by simpa using h)]

theorem integrable_uOne : Integrable fun p : Mom 2 => uOne ‖p‖ := by
  simp only [uOne_eq]
  exact (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)

theorem integral_uOne : ∫ p : Mom 2, uOne ‖p‖ = Real.pi := by
  simp only [uOne_eq]
  rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    EuclideanSpace.volume_ball_fin_two]
  simp [Real.pi_pos.le]

/-- Large `|K|`. -/
theorem H_large_ten (K : Mom 2) (hK : 10 ≤ ‖K‖) :
    Integrable (beta0 theta1 K) ∧ 0.020 * (4 / ‖K‖ ^ 2) ≤ Hfun theta1 K := by
  have hpi := Real.pi_pos
  have hk : 0 < ‖K‖ := by linarith
  have hU2 : Integrable fun p : Mom 2 => uOne ‖p + K‖ := integrable_uOne.comp_add_right K
  have hUi : ∫ p : Mom 2, (uOne ‖p‖ + uOne ‖p + K‖) = 2 * Real.pi := by
    rw [integral_add integrable_uOne hU2, integral_add_right_eq_self (fun p : Mom 2 => uOne ‖p‖) K, integral_uOne]
    ring
  refine ends_of_int hk (I₀ := 0.05 * Real.pi) (integrable_of_lint (measurable_beta4 _ K)
    (integrable_uOne.add hU2) (fun p => ?_) ?_ ?_) ?_
  · refine (q4_le K p).trans ?_
    have h : ∀ r : ℝ, 0 ≤ r → max 0 (1 - r ^ 2) ≤ uOne r := fun r hr => by
      unfold uOne
      split_ifs with h1
      · exact max_le (by norm_num) (by nlinarith)
      · exact max_le le_rfl (by nlinarith [not_lt.1 h1])
    exact add_le_add (h _ (norm_nonneg _)) (h _ (norm_nonneg _))
  · simp only [Pi.add_apply]; rw [hUi]; linarith
  · simp only [Pi.add_apply]; rw [hUi]
    calc _ ≤ ∫⁻ p : Mom 2, (ENNReal.ofReal (wL ‖p‖) + ENNReal.ofReal (wL ‖p + K‖)) := by
          refine lintegral_mono fun p => ?_
          rw [← ENNReal.ofReal_add (wL_nonneg (norm_nonneg _)) (wL_nonneg (norm_nonneg _))]
          exact ENNReal.ofReal_le_ofReal (by linarith [large_point hK p])
      _ = (∫⁻ p : Mom 2, ENNReal.ofReal (wL ‖p‖)) + ∫⁻ p : Mom 2, ENNReal.ofReal (wL ‖p + K‖) :=
          lintegral_add_left (measurable_wL.comp measurable_norm).ennreal_ofReal _
      _ = (∫⁻ p : Mom 2, ENNReal.ofReal (wL ‖p‖)) + ∫⁻ p : Mom 2, ENNReal.ofReal (wL ‖p‖) := by
          rw [lintegral_add_right_eq_self (fun p : Mom 2 => ENNReal.ofReal (wL ‖p‖)) K]
      _ ≤ _ := by
          refine (add_le_add lint_wL_plane lint_wL_plane).trans ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  · field_simp; norm_num

end HubbardFerro.Cert2D
