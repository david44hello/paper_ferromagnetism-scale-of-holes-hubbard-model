-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.SmallAngle
public import HubbardFerro.Cert2D.SmallRadial

/-! # Small `|K|` in two dimensions

The bounds for the integral over the radius are integrated over the angle. For `|K| ≤ 1/10` the main terms give
`(2/3) (1 - |K|²/4) - θ`, and the errors are of order `|K|² log (1/|K|)` and `|K|`. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

/-- The integral over the radius at a fixed angle, with `c = |cos φ|`. -/
theorem inner_bound {k c : ℝ} (hk0 : 0 < k) (hk : k ≤ 1 / 10) (hc0 : 0 < c) (hc : c ≤ 1) :
    ∫⁻ r in Ioi (0 : ℝ), wInt k (k * c) r ≤ ENNReal.ofReal
      ((4 + 0.13375 * k ^ 2 + k ^ 4 * (0.0565 * (-Real.log k) - 0.090)) + 0.0565 * k ^ 4 * (-Real.log c)
        + k ^ 4 * (3.258 * (-Real.log k) - 5.280) * c ^ 4
        + (-(k ^ 2 * (1 - k ^ 2 / 4)) / 3 + 0.0634 * k ^ 3 + 1.853 * k ^ 4) * c ^ 2) := by
  have hk2 : k ^ 2 ≤ 0.01 := (pow_le_pow_left₀ hk0.le hk 2).trans (by norm_num)
  have hκk : k * c ≤ k := mul_le_of_le_one_right hk0.le hc
  have hκ2 : (k * c) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by positivity) hκk 2
  have hin : 0 ≤ 1 - k ^ 2 / 4 + (k * c) ^ 2 / 4 := by linarith [sq_nonneg (k * c)]
  have h : SmallData k (k * c) (√(1 - k ^ 2 / 4 + (k * c) ^ 2 / 4)) :=
    { k0 := hk0
      k1 := hk
      κ0 := by positivity
      κk := hκk
      m0 := by
        refine Real.le_sqrt_of_sq_le ?_
        norm_num; linarith [sq_nonneg (k * c)]
      m1 := Real.sqrt_le_one.2 (by linarith)
      hm := Real.sq_sqrt hin }
  refine (h.rad_all hc0.le hc rfl).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [h.hm, Real.log_mul hk0.ne' hc0.ne']
  have hlk : 0 ≤ -Real.log k := neg_nonneg.2 (Real.log_nonpos hk0.le (by linarith))
  have hlc : 0 ≤ -Real.log c := neg_nonneg.2 (Real.log_nonpos hc0.le hc)
  have hk4 : 0 ≤ k ^ 4 := by positivity
  have hc2 : c ^ 2 ≤ 1 := pow_le_one₀ hc0.le hc
  have h1 : k ^ 4 * c ^ 2 ≤ k ^ 4 := mul_le_of_le_one_right hk4 hc2
  have h2 : 0 ≤ k ^ 4 * c ^ 4 := by positivity
  have h3 : k ^ 3 * c ^ 3 ≤ k ^ 3 * c ^ 2 := by
    have : c ^ 3 ≤ c ^ 2 := pow_le_pow_of_le_one hc0.le hc (by norm_num)
    gcongr
  have h7 : 0 ≤ k ^ 3 * c ^ 2 := by positivity
  have h8 : 0 ≤ k ^ 4 * c ^ 2 := by positivity
  have h4 : 0 ≤ k ^ 4 * (-Real.log k) := mul_nonneg hk4 hlk
  have h5 : 0 ≤ k ^ 4 * (-Real.log c) := mul_nonneg hk4 hlc
  have h6 : k ^ 4 * (c ^ 4 * (-Real.log c)) ≤ k ^ 4 * ((c ^ 2 - c ^ 4) / 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hk4
    have e : -Real.log c = Real.log ((c ^ 2)⁻¹) / 2 := by rw [Real.log_inv, Real.log_pow]; push_cast; ring
    have e2 : Real.log ((c ^ 2)⁻¹) ≤ (c ^ 2)⁻¹ - 1 := Real.log_le_sub_one_of_pos (by positivity)
    calc c ^ 4 * (-Real.log c) ≤ c ^ 4 * (((c ^ 2)⁻¹ - 1) / 2) := by rw [e]; gcongr
      _ = (c ^ 2 - c ^ 4) / 2 := by field_simp
  linarith

/-- `4 β₀` in polar coordinates around the midpoint. -/
theorem small_polar (K : Mom 2) :
    ∫⁻ p : Mom 2, ENNReal.ofReal (uTwo ‖p + (1 / 2 : ℝ) • K‖ - q4 theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2))
      = ∫⁻ x in Ioo (-Real.pi) Real.pi, ∫⁻ r in Ioi (0 : ℝ), wInt ‖K‖ (‖K‖ * |Real.cos x|) r := by
  let G : ℝ → ℝ → ℝ≥0∞ := fun r y =>
    ENNReal.ofReal (uTwo r - q4 theta1 (r ^ 2 + ‖K‖ ^ 2 / 4 - y) (r ^ 2 + ‖K‖ ^ 2 / 4 + y) (‖K‖ ^ 2))
  have hG : Measurable fun z : ℝ × ℝ => G z.1 z.2 := by
    have h1 := (measurable_q4 theta1 (‖K‖ ^ 2)).comp
      (f := fun z : ℝ × ℝ => (z.1 ^ 2 + ‖K‖ ^ 2 / 4 - z.2, z.1 ^ 2 + ‖K‖ ^ 2 / 4 + z.2)) (by fun_prop)
    exact ((measurable_uTwo.comp measurable_fst).sub h1).ennreal_ofReal
  rw [← lintegral_sub_right_eq_self _ ((1 / 2 : ℝ) • K)]
  have e : ∀ q : Mom 2, ENNReal.ofReal (uTwo ‖q - (1 / 2 : ℝ) • K + (1 / 2 : ℝ) • K‖
      - q4 theta1 (‖q - (1 / 2 : ℝ) • K‖ ^ 2) (‖q - (1 / 2 : ℝ) • K + K‖ ^ 2) (‖K‖ ^ 2)) = G ‖q‖ ⟪q, K⟫ := by
    intro q
    have e1 : ‖q - (1 / 2 : ℝ) • K‖ ^ 2 = ‖q‖ ^ 2 + ‖K‖ ^ 2 / 4 - ⟪q, K⟫ := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul]; norm_num; ring
    have e2 : ‖q - (1 / 2 : ℝ) • K + K‖ ^ 2 = ‖q‖ ^ 2 + ‖K‖ ^ 2 / 4 + ⟪q, K⟫ := by
      have : q - (1 / 2 : ℝ) • K + K = q + (1 / 2 : ℝ) • K := by module
      rw [this, norm_add_sq_real, real_inner_smul_right, norm_smul]; norm_num; ring
    rw [sub_add_cancel, e1, e2]
  simp only [e]
  rw [lint_plane K hG]
  refine lintegral_congr fun x => lintegral_congr fun r => ?_
  simp only [G, wInt]
  rcases le_total 0 (Real.cos x) with h | h
  · rw [abs_of_nonneg h, show ‖K‖ * Real.cos x * r = r * Real.cos x * ‖K‖ by ring]
  · rw [abs_of_nonpos h, show ‖K‖ * -Real.cos x * r = -(r * Real.cos x * ‖K‖) by ring, sub_neg_eq_add,
      ← sub_eq_add_neg, q4_swap]

theorem uTwo_eq (p : Mom 2) : uTwo ‖p‖ = (Metric.ball (0 : Mom 2) 2).indicator (fun _ => (2 : ℝ)) p := by
  unfold uTwo
  by_cases h : ‖p‖ < 2
  · rw [ite_eq_left h, indicator_of_mem (by simpa using h)]
  · rw [ite_eq_right h, indicator_of_notMem (by simpa using h)]

theorem integrable_uTwo : Integrable fun p : Mom 2 => uTwo ‖p‖ := by
  simp only [uTwo_eq]
  exact (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)

theorem integral_uTwo : ∫ p : Mom 2, uTwo ‖p‖ = 8 * Real.pi := by
  simp only [uTwo_eq]
  rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, Measure.real,
    EuclideanSpace.volume_ball_fin_two]
  simp [Real.pi_pos.le]
  ring

/-- `4 β₀ ≤ 2` for a midpoint in the disk of radius `2`, and `4 β₀ ≤ 0` otherwise. -/
theorem small_upper {K : Mom 2} (hK : ‖K‖ ≤ 1 / 10) (p : Mom 2) :
    q4 theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) ≤ uTwo ‖p + (1 / 2 : ℝ) • K‖ := by
  refine (q4_le K p).trans ?_
  unfold uTwo fF
  split_ifs with h
  · have h1 : max 0 (1 - ‖p‖ ^ 2) ≤ 1 := max_le zero_le_one (by linarith [sq_nonneg ‖p‖])
    have h2 : max 0 (1 - ‖p + K‖ ^ 2) ≤ 1 := max_le zero_le_one (by linarith [sq_nonneg ‖p + K‖])
    linarith
  · have hh : ‖(1 / 2 : ℝ) • K‖ ≤ 0.05 := by rw [norm_smul]; norm_num; linarith
    have h1 := norm_add_le p ((1 / 2 : ℝ) • K)
    have h2 := norm_sub_le (p + K) ((1 / 2 : ℝ) • K)
    rw [show p + K - (1 / 2 : ℝ) • K = p + (1 / 2 : ℝ) • K by module] at h2
    have h3 : 1 ≤ ‖p‖ := by linarith
    have h4 : 1 ≤ ‖p + K‖ := by linarith
    rw [max_eq_left (by linarith [one_le_pow₀ h3 (n := 2)]), max_eq_left (by linarith [one_le_pow₀ h4 (n := 2)])]
    norm_num

/-- `k² log (1/k) ≤ k/10 + 1.3295 k²`. -/
theorem sq_mul_log_le {k : ℝ} (hk0 : 0 < k) : k ^ 2 * (-Real.log k) ≤ k / 10 + 1.3295 * k ^ 2 := by
  have h1 : Real.log ((10 * k)⁻¹) ≤ (10 * k)⁻¹ - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log ((10 * k)⁻¹) = -Real.log 10 - Real.log k := by
    rw [Real.log_inv, Real.log_mul (by norm_num) hk0.ne']; ring
  have h3 : Real.log 10 ≤ 2.3295 := by
    rw [show (10 : ℝ) = 2 ^ 3 * 1.25 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.25 by norm_num)
    push_cast
    linarith [Real.log_two_lt_d9]
  have h4 : -Real.log k ≤ (10 * k)⁻¹ + 1.3295 := by linarith
  calc k ^ 2 * (-Real.log k) ≤ k ^ 2 * ((10 * k)⁻¹ + 1.3295) := by gcongr
    _ = _ := by field_simp

/-- Small `|K|`. -/
theorem H_small_tenth (K : Mom 2) (hK0 : 0 < ‖K‖) (hK : ‖K‖ ≤ 1 / 10) :
    Integrable (beta0 theta1 K) ∧ 0.020 ≤ Hfun theta1 K := by
  have hpi := Real.pi_pos
  obtain ⟨k, hk⟩ : ∃ k, k = ‖K‖ := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; exact hK0
  have hk1 : k ≤ 1 / 10 := by rw [hk]; exact hK
  have hk2 : k ^ 2 ≤ 0.01 := (pow_le_pow_left₀ hk0.le hk1 2).trans (by norm_num)
  have hk4 : k ^ 4 ≤ 0.01 * k ^ 2 := by
    calc k ^ 4 = k ^ 2 * k ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hk3 : k ^ 3 ≤ 0.1 * k ^ 2 := by
    calc k ^ 3 = k * k ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  have hlk : 0 ≤ -Real.log k := neg_nonneg.2 (Real.log_nonpos hk0.le (by linarith))
  have hlog := sq_mul_log_le hk0
  have hlog4 : k ^ 4 * (-Real.log k) ≤ k ^ 2 * (k / 10 + 1.3295 * k ^ 2) := by
    calc k ^ 4 * (-Real.log k) = k ^ 2 * (k ^ 2 * (-Real.log k)) := by ring
      _ ≤ _ := by gcongr
  have hlog40 : 0 ≤ k ^ 4 * (-Real.log k) := by positivity
  have hU2 : Integrable fun p : Mom 2 => uTwo ‖p + (1 / 2 : ℝ) • K‖ := integrable_uTwo.comp_add_right _
  have hUi : ∫ p : Mom 2, uTwo ‖p + (1 / 2 : ℝ) • K‖ = 8 * Real.pi := by
    rw [integral_add_right_eq_self (fun p : Mom 2 => uTwo ‖p‖), integral_uTwo]
  refine ends_of_int hK0 (I₀ := 0.010 * Real.pi * k ^ 2) (integrable_of_lint (measurable_beta4 _ K) hU2
    (small_upper hK) ?_ ?_) (le_of_eq (by rw [hk]; ring))
  · rw [hUi]
    have : 0.010 * Real.pi * k ^ 2 ≤ 0.010 * Real.pi * 0.01 := by gcongr
    linarith
  rw [hUi, small_polar K, ← hk]
  have hz : ∫⁻ x in Ioo (-Real.pi) Real.pi, ∫⁻ r in Ioi (0 : ℝ), wInt k (k * |Real.cos x|) r
      ≤ ∫⁻ x in Ioo (-Real.pi) Real.pi, ENNReal.ofReal
        ((4 + 0.13375 * k ^ 2 + k ^ 4 * (0.0565 * (-Real.log k) - 0.090)) + 0.0565 * k ^ 4 * (-Real.log (Real.cos x))
        + k ^ 4 * (3.258 * (-Real.log k) - 5.280) * Real.cos x ^ 4
        + (-(k ^ 2 * (1 - k ^ 2 / 4)) / 3 + 0.0634 * k ^ 3 + 1.853 * k ^ 4) * Real.cos x ^ 2) := by
    refine lintegral_mono_ae (ae_restrict_of_ae (ae_cos_ne_zero.mono fun x hx => ?_))
    have h1 := inner_bound hk0 hk1 (abs_pos.2 hx) (Real.abs_cos_le_one x)
    rwa [Real.log_abs, sq_abs, show |Real.cos x| ^ 4 = Real.cos x ^ 4 by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]] at h1
  refine hz.trans ?_
  have hk40 : 0 ≤ k ^ 4 := by positivity
  have hk20 : 0 ≤ k ^ 2 := by positivity
  have hk30 : 0 ≤ k ^ 3 := by positivity
  rw [lint_angle (by positivity)]
  · refine ENNReal.ofReal_le_ofReal ?_
    have key : 2 * (4 + 0.13375 * k ^ 2 + k ^ 4 * (0.0565 * (-Real.log k) - 0.090)) + 2 * Real.log 2 * (0.0565 * k ^ 4)
        + 3 / 4 * (k ^ 4 * (3.258 * (-Real.log k) - 5.280))
        + (-(k ^ 2 * (1 - k ^ 2 / 4)) / 3 + 0.0634 * k ^ 3 + 1.853 * k ^ 4) ≤ 8 - 0.010 * k ^ 2 := by
      have h2 : Real.log 2 * k ^ 4 ≤ 0.6931471808 * k ^ 4 := by gcongr; exact Real.log_two_lt_d9.le
      have h3 : k ^ 2 * (k / 10 + 1.3295 * k ^ 2) = k ^ 3 / 10 + 1.3295 * k ^ 4 := by ring
      rw [h3] at hlog4
      linarith
    calc _ ≤ Real.pi * (8 - 0.010 * k ^ 2) := mul_le_mul_of_nonneg_left key hpi.le
      _ = _ := by ring
  · have h4 : |k ^ 4 * (3.258 * (-Real.log k) - 5.280)| ≤ 1 := by
      rw [abs_le]
      constructor
      · linarith
      · have h5 : k ^ 2 * (k / 10 + 1.3295 * k ^ 2) ≤ 0.01 * (0.01 + 1.3295 * 0.01) := by gcongr; linarith
        linarith
    have h5 : |-(k ^ 2 * (1 - k ^ 2 / 4)) / 3 + 0.0634 * k ^ 3 + 1.853 * k ^ 4| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    linarith

end HubbardFerro.Cert2D
