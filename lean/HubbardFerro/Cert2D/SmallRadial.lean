-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.SmallMixed
public import HubbardFerro.Cert2D.SmallOut

/-! # Small `|K|` in two dimensions: the integral over the radius

For a fixed angle let `κ = |K| |cos φ|` and `m² = 1 - |K|²/4 + κ²/4`. Both points are inside for `r < m - κ/2`, one of them
is inside for `m - κ/2 < r < m + κ/2`, and both are outside for `r > m + κ/2`. On each part the lower bound for `4 β₀` has an
elementary antiderivative. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Twice the indicator function of `r < 2`. -/
def uTwo (r : ℝ) : ℝ := if r < 2 then 2 else 0

theorem uTwo_nonneg (r : ℝ) : 0 ≤ uTwo r := by unfold uTwo; split_ifs <;> norm_num

theorem measurable_uTwo : Measurable uTwo := Measurable.ite measurableSet_Iio measurable_const measurable_const

/-- The relations between `k = |K|`, `κ` and `m`. -/
structure SmallData (k κ m : ℝ) : Prop where
  k0 : 0 < k
  k1 : k ≤ 1 / 10
  κ0 : 0 < κ
  κk : κ ≤ k
  m0 : 0.9987 ≤ m
  m1 : m ≤ 1
  hm : m ^ 2 = 1 - k ^ 2 / 4 + κ ^ 2 / 4

/-- The integrand in polar coordinates. -/
def wInt (k κ r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal r * ENNReal.ofReal (uTwo r - q4 theta1 (r ^ 2 + k ^ 2 / 4 - κ * r) (r ^ 2 + k ^ 2 / 4 + κ * r) (k ^ 2))

namespace SmallData

variable {k κ m : ℝ}

theorem κ1 (h : SmallData k κ m) : κ ≤ 1 / 10 := h.κk.trans h.k1

theorem edge (h : SmallData k κ m) : 1 - k ^ 2 / 4 - (m - κ / 2) ^ 2 = κ * (m - κ / 2) := by
  have := h.hm; linear_combination -this

theorem edge' (h : SmallData k κ m) : (m + κ / 2) ^ 2 + k ^ 2 / 4 = 1 + κ * (m + κ / 2) := by
  have := h.hm; linear_combination this

/-- Both points inside. -/
theorem rad_in (h : SmallData k κ m) :
    ∫⁻ r in Ioo 0 (m - κ / 2), wInt k κ r
      ≤ ENNReal.ofReal ((1 + 0.13375 * k ^ 2) * (m - κ / 2) ^ 2 + 0.004473 * k ^ 4 * (-Real.log κ + 0.0542)) := by
  have hk := h.k0
  have hκ := h.κ0
  have hκ1 := h.κ1
  have hm0 := h.m0
  have hm1 := h.m1
  have hρ : 0 < m - κ / 2 := by linarith
  have hE : ∀ r ∈ Icc 0 (m - κ / 2), κ * (m - κ / 2) ≤ 1 - k ^ 2 / 4 - r ^ 2 := fun r hr => by
    have := pow_le_pow_left₀ hr.1 hr.2 2
    linarith [h.edge]
  have hEp : ∀ r ∈ Icc 0 (m - κ / 2), 0 < 1 - k ^ 2 / 4 - r ^ 2 := fun r hr =>
    lt_of_lt_of_le (mul_pos hκ hρ) (hE r hr)
  rw [setLIntegral_congr_fun (g := fun r => ENNReal.ofReal (r * (2 + 0.2675 * k ^ 2
    + (0.13375 * k ^ 2) ^ 2 / (2 * (1 - k ^ 2 / 4 - r ^ 2))))) measurableSet_Ioo fun r hr => by
      have h1 : r ^ 2 + k ^ 2 / 4 + κ * r < 1 := by
        have h2 : r ^ 2 + k ^ 2 / 4 + κ * r - 1 = (r - (m - κ / 2)) * (r + (m + κ / 2)) := by
          linear_combination h.hm
        have h3 : (r - (m - κ / 2)) * (r + (m + κ / 2)) < 0 :=
          mul_neg_of_neg_of_pos (by linarith [hr.2]) (by linarith [hr.1])
        linarith
      have h2 : 0 < κ * r := mul_pos hκ hr.1
      simp only [wInt, uTwo]
      rw [ite_eq_left (by linarith [hr.2]), q4_in (by linarith) h1, ← ENNReal.ofReal_mul hr.1.le]
      congr 2
      rw [show 2 - (r ^ 2 + k ^ 2 / 4 - κ * r) - (r ^ 2 + k ^ 2 / 4 + κ * r) = 2 * (1 - k ^ 2 / 4 - r ^ 2) by ring]
      ring]
  rw [lint_ftc (F := fun r => (1 + 0.13375 * k ^ 2) * r ^ 2
    - (0.13375 * k ^ 2) ^ 2 / 4 * Real.log (1 - k ^ 2 / 4 - r ^ 2)) hρ.le]
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [h.edge, Real.log_mul hκ.ne' hρ.ne']
    have l1 : Real.log (1 - k ^ 2 / 4 - 0 ^ 2) ≤ 0 := by
      refine Real.log_nonpos ?_ ?_
      · exact (hEp 0 ⟨le_rfl, hρ.le⟩).le
      · linarith [sq_nonneg k]
    have l2 : -Real.log (m - κ / 2) ≤ 0.0542 := by
      rw [← Real.log_inv]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      have : (m - κ / 2)⁻¹ ≤ (0.9487 : ℝ)⁻¹ := by gcongr; linarith
      refine (sub_le_sub_right this 1).trans (by norm_num)
    have l3 : 0 ≤ -Real.log κ := neg_nonneg.2 (Real.log_nonpos hκ.le (by linarith))
    have hk4 : 0 ≤ k ^ 4 := by positivity
    have e : (0.13375 * k ^ 2) ^ 2 / 4 = 0.004472265625 * k ^ 4 := by ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left l1 hk4
    have h2 := mul_le_mul_of_nonneg_left l2 hk4
    have h3 := mul_nonneg hk4 l3
    linarith
  · have hc : ContinuousOn (fun r : ℝ => Real.log (1 - k ^ 2 / 4 - r ^ 2)) (Icc 0 (m - κ / 2)) :=
      ContinuousOn.log (by fun_prop) fun r hr => (hEp r hr).ne'
    exact (by fun_prop : ContinuousOn (fun r : ℝ => (1 + 0.13375 * k ^ 2) * r ^ 2) _).sub (continuousOn_const.mul hc)
  · intro x hx
    have hx0 := (hEp x (Ioo_subset_Icc_self hx)).ne'
    have h1 : HasDerivAt (fun r : ℝ => 1 - k ^ 2 / 4 - r ^ 2) (-(2 * x)) x :=
      ((hasDerivAt_pow 2 x).const_sub (1 - k ^ 2 / 4)).congr_deriv (by norm_num)
    refine (((hasDerivAt_pow 2 x).const_mul (1 + 0.13375 * k ^ 2)).sub
      ((h1.log hx0).const_mul ((0.13375 * k ^ 2) ^ 2 / 4))).congr_deriv ?_
    field_simp; norm_num; ring
  · intro x hx
    have h1 := hEp x (Ioo_subset_Icc_self hx)
    have := hx.1
    positivity

private theorem hd_poly (a1 a2 a3 a4 a5 a6 a7 r1 x : ℝ) :
    HasDerivAt (fun r => a1 * (r - r1) + a2 * (r - r1) ^ 2 + a3 * (r - r1) ^ 3 + a4 * (r - r1) ^ 4 + a5 * (r - r1) ^ 5
      + a6 * (r - r1) ^ 6 + a7 * (r - r1) ^ 7)
      (a1 + 2 * a2 * (x - r1) + 3 * a3 * (x - r1) ^ 2 + 4 * a4 * (x - r1) ^ 3 + 5 * a5 * (x - r1) ^ 4
        + 6 * a6 * (x - r1) ^ 5 + 7 * a7 * (x - r1) ^ 6) x := by
  have h : HasDerivAt (fun r : ℝ => r - r1) 1 x := (hasDerivAt_id x).sub_const r1
  exact ((((((h.const_mul a1).add ((h.pow 2).const_mul a2)).add ((h.pow 3).const_mul a3)).add
    ((h.pow 4).const_mul a4)).add ((h.pow 5).const_mul a5)).add ((h.pow 6).const_mul a6)).add
    ((h.pow 7).const_mul a7) |>.congr_deriv (by push_cast; ring)

/-- One point inside. -/
theorem rad_mixed (h : SmallData k κ m) :
    ∫⁻ r in Ico (m - κ / 2) (m + κ / 2), wInt k κ r
      ≤ ENNReal.ofReal ((m + κ / 2) ^ 2 - (m - κ / 2) ^ 2
        - (m ^ 2 * κ ^ 2 / 3 - κ ^ 4 / 60 - 0.2675 * k ^ 2 * (m * κ / 2 - κ ^ 2 / 6))
        + (6.65 / 105 * κ ^ 3 + 2.42 / 12 * k ^ 2 * κ ^ 2 + 0.0163 * k ^ 4 + 1.012 * κ ^ 4)) := by
  have hk := h.k0
  have hκ := h.κ0
  have hκ1 := h.κ1
  have hm0 := h.m0
  have hm1 := h.m1
  have hκn : κ ≠ 0 := hκ.ne'
  have hρ : 0 < m - κ / 2 := by linarith
  have eA : ∀ r, r ^ 2 + k ^ 2 / 4 - κ * r
      = 1 - (κ - (r - (m - κ / 2))) * (2 * m - κ + (r - (m - κ / 2))) := fun r => by linear_combination h.hm
  have eB : ∀ r, r ^ 2 + k ^ 2 / 4 + κ * r
      = 1 + (r - (m - κ / 2)) * (2 * m + (r - (m - κ / 2))) := fun r => by linear_combination h.hm
  let U : ℝ → ℝ := fun w => (κ - w) * (2 * m - κ + w) * (w * (2 * m + w) - 0.2675 * k ^ 2) / (2 * κ)
    - 6.65 * w ^ 2 * (κ - w) ^ 4 / κ ^ 4 - 2.42 * k ^ 2 * (κ - w) * w ^ 2 / κ ^ 2 - (0.0163 * k ^ 4 + 5.06 * w ^ 4) / κ
  have hle : ∀ r ∈ Ico (m - κ / 2) (m + κ / 2), wInt k κ r ≤ ENNReal.ofReal (2 * r - U (r - (m - κ / 2))) := by
    intro r hr
    have hr0 : 0 < r := hρ.trans_le hr.1
    have h1 := small_mixed (k := k) hκ hκ1 hm0 hm1 (by linarith [hr.1] : 0 ≤ r - (m - κ / 2)) (by linarith [hr.2])
    rw [show m - κ / 2 + (r - (m - κ / 2)) = r by ring] at h1
    simp only [wInt, uTwo]
    rw [ite_eq_left (by linarith [hr.2]), eA, eB, ← ENNReal.ofReal_mul hr0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [U]
    linarith
  have hpos : ∀ r ∈ Ico (m - κ / 2) (m + κ / 2), 0 ≤ 2 * r - U (r - (m - κ / 2)) := by
    intro r hr
    have hr0 : 0 < r := hρ.trans_le hr.1
    have h1 := small_mixed (k := k) hκ hκ1 hm0 hm1 (by linarith [hr.1] : 0 ≤ r - (m - κ / 2)) (by linarith [hr.2])
    rw [show m - κ / 2 + (r - (m - κ / 2)) = r by ring] at h1
    have h2 : q4 theta1 (1 - (κ - (r - (m - κ / 2))) * (2 * m - κ + (r - (m - κ / 2))))
        (1 + (r - (m - κ / 2)) * (2 * m + (r - (m - κ / 2)))) (k ^ 2) ≤ 1 := by
      have hw0 : 0 ≤ r - (m - κ / 2) := by linarith [hr.1]
      have hw1 : r - (m - κ / 2) ≤ 0.1 := by linarith [hr.2]
      refine q4_mixed_le ?_ ?_ ?_ ?_
      · rw [← eA]
        have : r ^ 2 - κ * r = r * (r - κ) := by ring
        have h3 : 0 ≤ r * (r - κ) := mul_nonneg hr0.le (by linarith [hr.1])
        linarith [sq_nonneg k]
      · have := mul_pos (by linarith [hr.2] : 0 < κ - (r - (m - κ / 2)))
          (by linarith : 0 < 2 * m - κ + (r - (m - κ / 2)))
        linarith
      · have := mul_nonneg hw0 (by linarith : 0 ≤ 2 * m + (r - (m - κ / 2)))
        linarith
      · have := mul_le_mul hw1 (by linarith : 2 * m + (r - (m - κ / 2)) ≤ 2.1) (by linarith) (by norm_num)
        linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hr0.le
    simp only [U]
    linarith
  refine (setLIntegral_mono' measurableSet_Ico hle).trans ?_
  rw [setLIntegral_congr Ioo_ae_eq_Ico.symm]
  let a1 : ℝ := -(0.2675 * k ^ 2) * (2 * m - κ) / 2 - 0.0163 * k ^ 4 / κ
  let a2 : ℝ := (2 * m * κ * (2 * m - κ) - 0.2675 * k ^ 2 * (κ - (2 * m - κ))) / (2 * κ) / 2
  let a3 : ℝ := ((κ * (2 * m - κ) + 2 * m * (κ - (2 * m - κ)) + 0.2675 * k ^ 2) / (2 * κ) - 6.65 - 2.42 * k ^ 2 / κ) / 3
  let a4 : ℝ := (((κ - (2 * m - κ)) - 2 * m) / (2 * κ) + 26.6 / κ + 2.42 * k ^ 2 / κ ^ 2) / 4
  let a5 : ℝ := (-1 / (2 * κ) - 39.9 / κ ^ 2 - 5.06 / κ) / 5
  let a6 : ℝ := 26.6 / κ ^ 3 / 6
  let a7 : ℝ := -6.65 / κ ^ 4 / 7
  rw [lint_ftc (F := fun r => r ^ 2 - (a1 * (r - (m - κ / 2)) + a2 * (r - (m - κ / 2)) ^ 2 + a3 * (r - (m - κ / 2)) ^ 3
    + a4 * (r - (m - κ / 2)) ^ 4 + a5 * (r - (m - κ / 2)) ^ 5 + a6 * (r - (m - κ / 2)) ^ 6
    + a7 * (r - (m - κ / 2)) ^ 7)) (by linarith) (by fun_prop)]
  · refine le_of_eq (congrArg _ ?_)
    have e : m + κ / 2 - (m - κ / 2) = κ := by ring
    have e2 : a1 * κ + a2 * κ ^ 2 + a3 * κ ^ 3 + a4 * κ ^ 4 + a5 * κ ^ 5 + a6 * κ ^ 6 + a7 * κ ^ 7
        = (m ^ 2 * κ ^ 2 / 3 - κ ^ 4 / 60 - 0.2675 * k ^ 2 * (m * κ / 2 - κ ^ 2 / 6))
        - (6.65 / 105 * κ ^ 3 + 2.42 / 12 * k ^ 2 * κ ^ 2 + 0.0163 * k ^ 4 + 1.012 * κ ^ 4) := by
      simp only [a1, a2, a3, a4, a5, a6, a7]
      field_simp
      ring
    simp only [e, sub_self]
    rw [e2]; ring
  · intro x _
    refine ((hasDerivAt_pow 2 x).sub (hd_poly a1 a2 a3 a4 a5 a6 a7 (m - κ / 2) x)).congr_deriv ?_
    generalize x - (m - κ / 2) = w
    simp only [a1, a2, a3, a4, a5, a6, a7, U]
    field_simp
    norm_num
    ring
  · exact fun x hx => hpos x (Ioo_subset_Ico_self hx)

private theorem log_bound {t : ℝ} (ht : 0 < t) :
    -(Real.log (1 - (1 + t)⁻¹) + (1 + t)⁻¹ + (1 + t)⁻¹ ^ 2 / 2 + (1 + t)⁻¹ ^ 3 / 3) ≤ -Real.log t + 4 * t - 11 / 6 := by
  have h1 : 0 < 1 + t := by linarith
  have e : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
  rw [e, Real.log_div ht.ne' h1.ne']
  have h2 : Real.log (1 + t) ≤ t := by linarith [Real.log_le_sub_one_of_pos h1]
  obtain ⟨v, hv⟩ : ∃ v, v = (1 + t)⁻¹ := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; positivity
  have hv1 : 1 - t ≤ v := by
    rw [hv, ← one_div, le_div_iff₀ h1]; nlinarith [sq_nonneg t]
  rw [← hv]
  have h3 : 2 * v - 1 ≤ v ^ 2 := by nlinarith [sq_nonneg (v - 1)]
  have h4 : 3 * v - 2 ≤ v ^ 3 := by nlinarith [mul_nonneg (sq_nonneg (v - 1)) (by linarith : 0 ≤ v + 2)]
  linarith

/-- Both points outside: the error term. -/
theorem rad_out (h : SmallData k κ m) {C : ℝ} (hC : 0 ≤ C) :
    ∫⁻ r in Ioi (m + κ / 2), ENNReal.ofReal (r * (C / ((r ^ 2 + k ^ 2 / 4 - 1) * (r ^ 2 + k ^ 2 / 4) ^ 4)))
      ≤ ENNReal.ofReal (C / 2 * (-Real.log κ - 1.411)) := by
  have hk := h.k0
  have hκ := h.κ0
  have hκ1 := h.κ1
  have hm0 := h.m0
  have hm1 := h.m1
  have hρ : 0 < m + κ / 2 := by linarith
  have ht : 0 < κ * (m + κ / 2) := mul_pos hκ hρ
  have hS : ∀ r ∈ Ici (m + κ / 2), 1 < r ^ 2 + k ^ 2 / 4 := fun r hr => by
    have := pow_le_pow_left₀ hρ.le hr 2
    linarith [h.edge']
  rw [lint_ftc_Ioi (l := 0) (F := fun r => C / 2 * (Real.log (1 - (r ^ 2 + k ^ 2 / 4)⁻¹) + (r ^ 2 + k ^ 2 / 4)⁻¹
    + (r ^ 2 + k ^ 2 / 4)⁻¹ ^ 2 / 2 + (r ^ 2 + k ^ 2 / 4)⁻¹ ^ 3 / 3))]
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [h.edge', zero_sub, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ((log_bound ht).trans ?_) (by positivity)
    rw [Real.log_mul hκ.ne' hρ.ne']
    have l2 : -Real.log (m + κ / 2) ≤ 0.0014 := by
      rw [← Real.log_inv]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      have : (m + κ / 2)⁻¹ ≤ (0.9987 : ℝ)⁻¹ := by gcongr; linarith
      refine (sub_le_sub_right this 1).trans (by norm_num)
    have l3 : κ * (m + κ / 2) ≤ 1 / 10 * 1.05 := mul_le_mul hκ1 (by linarith) hρ.le (by norm_num)
    linarith
  · intro x hx
    have h1 := hS x hx
    obtain ⟨S, hS'⟩ : ∃ S, S = x ^ 2 + k ^ 2 / 4 := ⟨_, rfl⟩
    have hd : HasDerivAt (fun r : ℝ => r ^ 2 + k ^ 2 / 4) (2 * x) x :=
      ((hasDerivAt_pow 2 x).add_const (k ^ 2 / 4)).congr_deriv (by norm_num)
    have hv := hd.inv (by linarith : x ^ 2 + k ^ 2 / 4 ≠ 0)
    have hne : 1 - (x ^ 2 + k ^ 2 / 4)⁻¹ ≠ 0 := by
      have : (x ^ 2 + k ^ 2 / 4)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
      linarith
    refine (((((hv.const_sub 1).log hne).add hv).add ((hv.pow 2).div_const 2)).add
      ((hv.pow 3).div_const 3) |>.const_mul (C / 2)).congr_deriv ?_
    simp only [Pi.inv_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
    rw [← hS'] at h1 hne ⊢
    have h2 : S ≠ 0 := by linarith
    have h3 : S - 1 ≠ 0 := by linarith
    have h4 : 1 - S⁻¹ = (S - 1) / S := by field_simp
    rw [h4]
    field_simp
    ring
  · intro x hx
    have h1 := hS x (le_of_lt hx)
    have h2 : 0 < x := hρ.trans hx
    have h3 : 0 < x ^ 2 + k ^ 2 / 4 - 1 := by linarith
    positivity
  · have h1 : Tendsto (fun r : ℝ => (r ^ 2 + k ^ 2 / 4)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero))
    have h2 : ContinuousAt (fun v : ℝ => C / 2 * (Real.log (1 - v) + v + v ^ 2 / 2 + v ^ 3 / 3)) 0 := by
      have h3 : ContinuousAt (fun v : ℝ => Real.log (1 - v)) 0 :=
        ContinuousAt.log (by fun_prop) (by norm_num)
      fun_prop
    have h3 := h2.tendsto.comp h1
    simpa [Function.comp_def] using h3

/-- Both points outside. -/
theorem rad_far (h : SmallData k κ m) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1) (hκc : κ = k * c) :
    ∫⁻ r in Ici (m + κ / 2), wInt k κ r
      ≤ ENNReal.ofReal (4 - (m + κ / 2) ^ 2)
        + ENNReal.ofReal ((0.1039 + 6.516 * c ^ 4) * k ^ 4 / 2 * (-Real.log κ - 1.411)) := by
  have hk := h.k0
  have hκ := h.κ0
  have hκ1 := h.κ1
  have hm0 := h.m0
  have hm1 := h.m1
  have hρ : 0 < m + κ / 2 := by linarith
  have hC : 0 ≤ (0.1039 + 6.516 * c ^ 4) * k ^ 4 := by positivity
  have hle : ∀ r ∈ Ici (m + κ / 2), wInt k κ r ≤ (Iio (2 : ℝ)).indicator (fun r => ENNReal.ofReal (2 * r)) r
      + ENNReal.ofReal (r * ((0.1039 + 6.516 * c ^ 4) * k ^ 4 / ((r ^ 2 + k ^ 2 / 4 - 1) * (r ^ 2 + k ^ 2 / 4) ^ 4))) := by
    intro r hr
    have hr' : m + κ / 2 ≤ r := hr
    have hr0 : 0 < r := hρ.trans_le hr
    have h1 : κ * r ≤ r ^ 2 + k ^ 2 / 4 - 1 := by
      have h2 : r ^ 2 + k ^ 2 / 4 - 1 - κ * r = (r - (m + κ / 2)) * (r + (m - κ / 2)) := by
        linear_combination h.hm
      have h3 := mul_nonneg (by linarith : 0 ≤ r - (m + κ / 2)) (by linarith : 0 ≤ r + (m - κ / 2))
      linarith
    have hE : 0 < r ^ 2 + k ^ 2 / 4 - 1 := lt_of_lt_of_le (mul_pos hκ hr0) h1
    have h2 := small_out hk.le h.k1 hc0 hc hE (by ring) hr0.le (by rw [← hκc]; exact h1)
    rw [← hκc, show 1 + (r ^ 2 + k ^ 2 / 4 - 1) = r ^ 2 + k ^ 2 / 4 by ring] at h2
    have h3 : ∀ x, (Iio (2 : ℝ)).indicator (fun r => ENNReal.ofReal (2 * r)) x = ENNReal.ofReal (x * uTwo x) := fun x => by
      unfold uTwo
      by_cases hx : x < 2
      · rw [indicator_of_mem (by exact hx), ite_eq_left hx, mul_comm]
      · rw [indicator_of_notMem (by exact hx), ite_eq_right hx]; simp
    rw [h3, ← ENNReal.ofReal_add (mul_nonneg hr0.le (uTwo_nonneg r)) (by positivity)]
    unfold wInt
    rw [← ENNReal.ofReal_mul hr0.le, ← mul_add]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hr0.le)
  refine (setLIntegral_mono' measurableSet_Ici hle).trans ?_
  rw [lintegral_add_left (Measurable.indicator (by fun_prop) measurableSet_Iio)]
  refine add_le_add ?_ ?_
  · rw [setLIntegral_indicator measurableSet_Iio, show Iio (2 : ℝ) ∩ Ici (m + κ / 2) = Ico (m + κ / 2) 2 by
      rw [inter_comm]; rfl, setLIntegral_congr Ioo_ae_eq_Ico.symm]
    rw [lint_ftc (F := fun r => r ^ 2) (by linarith) (by fun_prop)]
    · exact ENNReal.ofReal_le_ofReal (by norm_num)
    · intro x _; exact (hasDerivAt_pow 2 x).congr_deriv (by norm_num)
    · intro x hx; have := hx.1; linarith
  · rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
    exact h.rad_out hC

/-- The whole integral over the radius. -/
theorem rad_all (h : SmallData k κ m) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1) (hκc : κ = k * c) :
    ∫⁻ r in Ioi (0 : ℝ), wInt k κ r ≤ ENNReal.ofReal
      (4 + 0.13375 * k ^ 2 * (m ^ 2 - κ ^ 2 / 12) - (m ^ 2 * κ ^ 2 / 3 - κ ^ 4 / 60)
        + (6.65 / 105 * κ ^ 3 + 2.42 / 12 * k ^ 2 * κ ^ 2 + 0.0163 * k ^ 4 + 1.012 * κ ^ 4)
        + 0.004473 * k ^ 4 * (-Real.log κ + 0.0542)
        + (0.1039 + 6.516 * c ^ 4) * k ^ 4 / 2 * (-Real.log κ - 1.411)) := by
  have hk := h.k0
  have hκ := h.κ0
  have hκ1 := h.κ1
  have hm0 := h.m0
  have hm1 := h.m1
  have hsub : Ioi (0 : ℝ) ⊆ (Ioo 0 (m - κ / 2) ∪ Ico (m - κ / 2) (m + κ / 2)) ∪ Ici (m + κ / 2) := by
    intro r hr
    rcases lt_or_ge r (m - κ / 2) with h1 | h1
    · exact Or.inl (Or.inl ⟨hr, h1⟩)
    rcases lt_or_ge r (m + κ / 2) with h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr h2
  have hL : 1.411 ≤ -Real.log κ := by
    have h1 : Real.log κ ≤ Real.log (1 / 8) := Real.log_le_log hκ (by linarith)
    have h2 : Real.log (1 / 8) = -(3 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have hp1 : 0 ≤ (1 + 0.13375 * k ^ 2) * (m - κ / 2) ^ 2 + 0.004473 * k ^ 4 * (-Real.log κ + 0.0542) := by
    have : 0 ≤ -Real.log κ + 0.0542 := by linarith
    positivity
  have hp2 : 0 ≤ (m + κ / 2) ^ 2 - (m - κ / 2) ^ 2
        - (m ^ 2 * κ ^ 2 / 3 - κ ^ 4 / 60 - 0.2675 * k ^ 2 * (m * κ / 2 - κ ^ 2 / 6))
        + (6.65 / 105 * κ ^ 3 + 2.42 / 12 * k ^ 2 * κ ^ 2 + 0.0163 * k ^ 4 + 1.012 * κ ^ 4) := by
    have e : (m + κ / 2) ^ 2 - (m - κ / 2) ^ 2 = 2 * m * κ := by ring
    have h1 : m ^ 2 * κ ^ 2 ≤ m * κ := by
      rw [← mul_pow, sq]
      exact mul_le_of_le_one_left (by positivity) (by have := mul_le_mul hm1 (by linarith : κ ≤ 1) hκ.le zero_le_one; linarith)
    have h2 : 0 ≤ 0.2675 * k ^ 2 * (m * κ / 2 - κ ^ 2 / 6) := by
      refine mul_nonneg (by positivity) ?_
      have : m * κ / 2 - κ ^ 2 / 6 = κ * (m / 2 - κ / 6) := by ring
      rw [this]; exact mul_nonneg hκ.le (by linarith)
    have h3 : 0 ≤ 6.65 / 105 * κ ^ 3 + 2.42 / 12 * k ^ 2 * κ ^ 2 + 0.0163 * k ^ 4 + 1.012 * κ ^ 4 := by positivity
    have h4 : 0 ≤ m * κ := by positivity
    have h5 : 0 ≤ κ ^ 4 := by positivity
    linarith
  have hp3 : 0 ≤ 4 - (m + κ / 2) ^ 2 := by
    have := pow_le_pow_left₀ (by linarith) (by linarith : m + κ / 2 ≤ 1.05) 2
    linarith
  have hp4 : 0 ≤ (0.1039 + 6.516 * c ^ 4) * k ^ 4 / 2 * (-Real.log κ - 1.411) :=
    mul_nonneg (by positivity) (by linarith)
  calc _ ≤ _ := lintegral_mono_set hsub
    _ ≤ _ := (lintegral_union_le _ _ _).trans (add_le_add_left (lintegral_union_le _ _ _) _)
    _ ≤ _ := add_le_add (add_le_add h.rad_in h.rad_mixed) (h.rad_far hc0 hc hκc)
    _ = _ := by
        rw [← ENNReal.ofReal_add hp1 hp2, ← ENNReal.ofReal_add hp3 hp4,
          ← ENNReal.ofReal_add (add_nonneg hp1 hp2) (add_nonneg hp3 hp4)]
        congr 1
        ring

end SmallData

end HubbardFerro.Cert2D
