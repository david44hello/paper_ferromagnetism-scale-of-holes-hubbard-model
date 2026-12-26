-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.Majorant

/-! # The pairs with `|p|² ≥ R` and `|p + K|² ≥ R` -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

open MeasureTheory Set
open scoped ENNReal

/-- The bound of the denominator at the distance `R`. -/
def tailD (k R : ℝ) : ℝ := (2 - theta1) * (2 * R) - 4 - theta1 * (k + 8 * k * (1 / R ^ 2) * (1 + 1 / R ^ 2))

/-! ### The bound at a point -/

private lemma nn_alg {A B : ℝ} (k : ℝ) (hA : 0 < A) (hB : 0 < B) :
    A * (1 - 1 / A ^ 2) ^ 2 + B * (1 - 1 / B ^ 2) ^ 2 - (1 - 1 / A ^ 2) * (1 - 1 / B ^ 2) * (A + B - k) =
      k * ((1 - (1 / A) ^ 2) * (1 - (1 / B) ^ 2)) +
        (A - B) ^ 2 * (A + B) * (1 + 1 / A * (1 / B)) * ((1 / A) ^ 2 * (1 / B) ^ 2) := by
  have hA' := hA.ne'
  have hB' := hB.ne'
  field_simp
  all_goals ring

/-- The second term of `N`. -/
private lemma second_term {A B k x y r : ℝ} (hk : 0 ≤ k) (hA : 0 < A) (hB : 0 < B) (hx : A * x = 1) (hy : B * y = 1)
    (x0 : 0 < x) (y0 : 0 < y) (hxy : x * y ≤ r) (hq : (A - B) ^ 2 ≤ 2 * k * (A + B)) :
    0 ≤ (A - B) ^ 2 * (A + B) * (1 + x * y) * (x ^ 2 * y ^ 2) ∧
      (A - B) ^ 2 * (A + B) * (1 + x * y) * (x ^ 2 * y ^ 2) ≤ 2 * k * (x + y) ^ 2 * (1 + r) := by
  constructor
  · positivity
  have e : (A + B) * (x * y) = x + y := by linear_combination y * hx + x * hy
  have t0 : 0 ≤ (A + B) * (1 + x * y) * (x ^ 2 * y ^ 2) := by positivity
  have t1 : 0 ≤ 2 * k * (x + y) ^ 2 := by positivity
  calc (A - B) ^ 2 * (A + B) * (1 + x * y) * (x ^ 2 * y ^ 2)
      = (A - B) ^ 2 * ((A + B) * (1 + x * y) * (x ^ 2 * y ^ 2)) := by ring
    _ ≤ 2 * k * (A + B) * ((A + B) * (1 + x * y) * (x ^ 2 * y ^ 2)) := mul_le_mul_of_nonneg_right hq t0
    _ = 2 * k * ((A + B) * (x * y)) ^ 2 * (1 + x * y) := by ring
    _ = 2 * k * (x + y) ^ 2 * (1 + x * y) := by rw [e]
    _ ≤ 2 * k * (x + y) ^ 2 * (1 + r) := mul_le_mul_of_nonneg_left (by linarith) t1

/-- The bound of `k - N`. -/
private lemma num_alg {k x y r S : ℝ} (hk : 0 ≤ k) (x0 : 0 < x) (y0 : 0 < y) (x1 : x ≤ 1) (hr : 0 ≤ r)
    (h0 : 0 ≤ S) (h1 : S ≤ 2 * k * (x + y) ^ 2 * (1 + r)) :
    (k - (k * ((1 - x ^ 2) * (1 - y ^ 2)) + S)) ^ 2 ≤ (2 * k * (x + y) ^ 2 * (1 + r)) ^ 2 := by
  have hxy : 0 < x * y := mul_pos x0 y0
  have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ x0.le x1
  have e : k - (k * ((1 - x ^ 2) * (1 - y ^ 2)) + S) = k * (x ^ 2 + y ^ 2 - x ^ 2 * y ^ 2) - S := by ring
  have a0 : 0 ≤ k * (x ^ 2 + y ^ 2 - x ^ 2 * y ^ 2) := by
    refine mul_nonneg hk ?_
    have h := mul_nonneg (sub_nonneg.2 hx2) (sq_nonneg y)
    nlinarith [sq_nonneg x]
  have a1 : k * (x ^ 2 + y ^ 2 - x ^ 2 * y ^ 2) ≤ k * (x + y) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ hk
    nlinarith [sq_nonneg (x * y)]
  have hP : 0 ≤ k * (x + y) ^ 2 := mul_nonneg hk (sq_nonneg _)
  have a2 : k * (x + y) ^ 2 ≤ 2 * k * (x + y) ^ 2 * (1 + r) := by
    have h := mul_nonneg hP hr
    have h' : 2 * k * (x + y) ^ 2 * (1 + r) = 2 * (k * (x + y) ^ 2) + 2 * (k * (x + y) ^ 2 * r) := by ring
    rw [h']
    linarith
  rw [e]
  exact sq_le_sq' (by linarith) (by linarith)

/-- The bound of the denominator. -/
private lemma den_alg {θ A B R c N u v : ℝ} (hθ : 0 ≤ θ) (hR : 0 < R) (hA : R ≤ A) (hB : R ≤ B) (hc : 0 ≤ c)
    (hN : N ≤ c) (hu : u ≤ A) (hv : v ≤ B) :
    (A + B) / (2 * R) * ((2 - θ) * (2 * R) - 4 - θ * c) ≤ 2 * ((A - 1) + (B - 1)) - θ * (N + u + v) := by
  have hR2 : 0 < 2 * R := by linarith
  have key : ∀ m : ℝ, 1 ≤ m → m * (2 * R) = A + B →
      m * ((2 - θ) * (2 * R) - 4 - θ * c) ≤ 2 * ((A - 1) + (B - 1)) - θ * (N + u + v) := by
    intro m hm e
    have h1 : 0 ≤ (m - 1) * (4 + θ * c) :=
      mul_nonneg (by linarith) (by linarith [mul_nonneg hθ hc])
    have h2 : θ * (N + u + v) ≤ θ * (c + A + B) := mul_le_mul_of_nonneg_left (by linarith) hθ
    have h3 : m * ((2 - θ) * (2 * R) - 4 - θ * c) = (2 - θ) * (m * (2 * R)) - m * (4 + θ * c) := by ring
    rw [h3, e]
    nlinarith [h1, h2]
  refine key _ ?_ (div_mul_cancel₀ _ hR2.ne')
  rw [le_div_iff₀ hR2]
  linarith

private lemma quot_alg {θ E k r x y A B R T d : ℝ} (hR : 0 < R) (hT : 0 < T) (hA : 0 < A) (hB : 0 < B)
    (hx : A * x = 1) (hy : B * y = 1) (x0 : 0 < x) (y0 : 0 < y)
    (hE : E ^ 2 ≤ (2 * k * (x + y) ^ 2 * (1 + r)) ^ 2) (hd : (A + B) / (2 * R) * T ≤ d) :
    (θ * E) ^ 2 / (8 * d) ≤ 8 * R * θ ^ 2 * k ^ 2 * (1 + r) ^ 2 / T * (x ^ 5 + y ^ 5) := by
  have hd0 : 0 < (A + B) / (2 * R) * T := by positivity
  have hd1 : 0 < d := lt_of_lt_of_le hd0 hd
  have hd8 : 0 < 8 * d := by linarith
  have p1 : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
    have a : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
    have b : ((x + y) ^ 2) ^ 2 ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) a 2
    have c : (2 * (x ^ 2 + y ^ 2)) ^ 2 ≤ 8 * (x ^ 4 + y ^ 4) := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
    have e : (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
    rw [e]
    exact b.trans c
  have p2 : x ^ 4 + y ^ 4 ≤ (A + B) * (x ^ 5 + y ^ 5) := by
    have a : (A + B) * (x ^ 5 + y ^ 5) = x ^ 4 + y ^ 4 + (A * y ^ 5 + B * x ^ 5) := by
      linear_combination x ^ 4 * hx + y ^ 4 * hy
    have b : 0 ≤ A * y ^ 5 + B * x ^ 5 := by positivity
    rw [a]
    linarith
  have p3 : (x + y) ^ 4 ≤ 8 * ((A + B) * (x ^ 5 + y ^ 5)) :=
    p1.trans (mul_le_mul_of_nonneg_left p2 (by norm_num))
  have hq : ∀ X Y Z : ℝ, 8 * R * X / T * Y * (8 * (Z / (2 * R) * T)) = 32 * X * Y * Z := by
    intro X Y Z
    have hR' := hR.ne'
    have hT' := hT.ne'
    field_simp
    all_goals ring
  have hq' : 4 * (θ * k * (1 + r)) ^ 2 * (8 * ((A + B) * (x ^ 5 + y ^ 5))) =
      8 * R * θ ^ 2 * k ^ 2 * (1 + r) ^ 2 / T * (x ^ 5 + y ^ 5) * (8 * ((A + B) / (2 * R) * T)) := by
    have h := hq (θ ^ 2 * k ^ 2 * (1 + r) ^ 2) (x ^ 5 + y ^ 5) (A + B)
    have h' : 8 * R * θ ^ 2 * k ^ 2 * (1 + r) ^ 2 = 8 * R * (θ ^ 2 * k ^ 2 * (1 + r) ^ 2) := by ring
    rw [h', h]
    ring
  rw [div_le_iff₀ hd8]
  calc (θ * E) ^ 2 = θ ^ 2 * E ^ 2 := by ring
    _ ≤ θ ^ 2 * (2 * k * (x + y) ^ 2 * (1 + r)) ^ 2 := mul_le_mul_of_nonneg_left hE (sq_nonneg θ)
    _ = 4 * (θ * k * (1 + r)) ^ 2 * (x + y) ^ 4 := by ring
    _ ≤ 4 * (θ * k * (1 + r)) ^ 2 * (8 * ((A + B) * (x ^ 5 + y ^ 5))) :=
        mul_le_mul_of_nonneg_left p3 (by positivity)
    _ = 8 * R * θ ^ 2 * k ^ 2 * (1 + r) ^ 2 / T * (x ^ 5 + y ^ 5) * (8 * ((A + B) / (2 * R) * T)) := hq'
    _ ≤ 8 * R * θ ^ 2 * k ^ 2 * (1 + r) ^ 2 / T * (x ^ 5 + y ^ 5) * (8 * d) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by norm_num)) (by positivity)

private lemma hh_out {A : ℝ} (h : 1 ≤ A) : hh A = 1 - 1 / A ^ 2 := by
  simp [hh, h]

private lemma wF_out {A : ℝ} (h : 1 ≤ A) : wF A ≤ A := by
  have h0 : 0 < A := by linarith
  have h1 : 0 ≤ 1 / A ^ 2 := by positivity
  have h2 : 1 / A ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have h3 : (1 - 1 / A ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  rw [wF, hh_out h]
  exact mul_le_of_le_one_right h0.le h3

/-- The bound of `phi` at a point. -/
private lemma phi_tail_le {A B k R : ℝ} (hk : 0 ≤ k) (hR : 1 < R) (hA : R ≤ A) (hB : R ≤ B) (hw : 0 ≤ w2 A B k)
    (hD : 0 < tailD k R) :
    phi theta1 A B k ≤ 8 * R * theta1 ^ 2 * k ^ 2 * (1 + 1 / R ^ 2) ^ 2 / tailD k R / A ^ 5 +
      8 * R * theta1 ^ 2 * k ^ 2 * (1 + 1 / R ^ 2) ^ 2 / tailD k R / B ^ 5 := by
  have R0 : 0 < R := by linarith
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  have A1 : 1 ≤ A := by linarith
  have B1 : 1 ≤ B := by linarith
  have hx : A * (1 / A) = 1 := mul_one_div_cancel A0.ne'
  have hy : B * (1 / B) = 1 := mul_one_div_cancel B0.ne'
  have x0 : 0 < 1 / A := by positivity
  have y0 : 0 < 1 / B := by positivity
  have z0 : 0 < 1 / R := by positivity
  have hr : 0 ≤ 1 / R ^ 2 := by positivity
  have x2 : 1 / A ≤ 1 / R := one_div_le_one_div_of_le R0 hA
  have y2 : 1 / B ≤ 1 / R := one_div_le_one_div_of_le R0 hB
  have z1 : 1 / R ≤ 1 := by
    rw [div_le_one R0]
    linarith
  have x1 : 1 / A ≤ 1 := x2.trans z1
  have er : 1 / R ^ 2 = 1 / R * (1 / R) := by ring
  have hxy : 1 / A * (1 / B) ≤ 1 / R ^ 2 := by
    rw [er]
    exact mul_le_mul x2 y2 y0.le z0.le
  have hθ : 0 ≤ theta1 := by norm_num [theta1]
  have hq : (A - B) ^ 2 ≤ 2 * k * (A + B) := by
    unfold w2 at hw
    nlinarith [sq_nonneg k]
  obtain ⟨s0, s1⟩ := second_term hk A0 B0 hx hy x0 y0 hxy hq
  have hN : nn A B k = k * ((1 - (1 / A) ^ 2) * (1 - (1 / B) ^ 2)) +
      (A - B) ^ 2 * (A + B) * (1 + 1 / A * (1 / B)) * ((1 / A) ^ 2 * (1 / B) ^ 2) := by
    unfold nn wF
    rw [hh_out A1, hh_out B1]
    exact nn_alg k A0 B0
  have hE := num_alg hk x0 y0 x1 hr s0 s1
  rw [← hN] at hE
  have hNc : nn A B k ≤ k + 8 * k * (1 / R ^ 2) * (1 + 1 / R ^ 2) := by
    have a1 : (1 - (1 / A) ^ 2) * (1 - (1 / B) ^ 2) ≤ 1 := by
      have b1 : (1 / A) ^ 2 ≤ 1 := pow_le_one₀ x0.le x1
      have b2 := mul_nonneg (sub_nonneg.2 b1) (sq_nonneg (1 / B))
      nlinarith [sq_nonneg (1 / A)]
    have a2 : k * ((1 - (1 / A) ^ 2) * (1 - (1 / B) ^ 2)) ≤ k :=
      (mul_le_mul_of_nonneg_left a1 hk).trans_eq (mul_one k)
    have a3 : (1 / A + 1 / B) ^ 2 ≤ (2 * (1 / R)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have a4 : 2 * k * (1 / A + 1 / B) ^ 2 * (1 + 1 / R ^ 2) ≤ 2 * k * (2 * (1 / R)) ^ 2 * (1 + 1 / R ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a3 (by positivity)) (by positivity)
    have a5 : 2 * k * (2 * (1 / R)) ^ 2 * (1 + 1 / R ^ 2) = 8 * k * (1 / R ^ 2) * (1 + 1 / R ^ 2) := by
      ring
    rw [hN]
    exact add_le_add a2 (s1.trans (a4.trans_eq a5))
  have hc : 0 ≤ k + 8 * k * (1 / R ^ 2) * (1 + 1 / R ^ 2) := by positivity
  have hden := den_alg hθ R0 hA hB hc hNc (wF_out A1) (wF_out B1)
  have hdd : dd theta1 A B k = 2 * ((A - 1) + (B - 1)) - theta1 * (nn A B k + wF A + wF B) := by
    unfold dd
    rw [abs_of_nonneg (sub_nonneg.2 A1), abs_of_nonneg (sub_nonneg.2 B1)]
  have hden' : (A + B) / (2 * R) * tailD k R ≤ dd theta1 A B k := by
    rw [hdd]
    exact hden
  have htt : tt theta1 A B k = theta1 * (k - nn A B k) := by
    have hn : ¬(A < 1 ∧ B < 1) := fun h => absurd h.1 (not_lt.2 A1)
    have f0 : fF A B = 0 := by
      have g1 : max 0 (1 - A) = 0 := max_eq_left (by linarith)
      have g2 : max 0 (1 - B) = 0 := max_eq_left (by linarith)
      unfold fF
      rw [g1, g2, add_zero]
    unfold tt
    split_ifs
    rw [f0]
    ring
  have hfin := quot_alg (θ := theta1) R0 hD A0 B0 hx hy x0 y0 hE hden'
  unfold phi
  rw [htt]
  have hsplit : ∀ C : ℝ, C * ((1 / A) ^ 5 + (1 / B) ^ 5) = C / A ^ 5 + C / B ^ 5 := by
    intro C
    ring
  exact hfin.trans (le_of_eq (hsplit _))

/-! ### The integral -/

private lemma lint_pow5 {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) :
    ∫⁻ x in Ioi R, ENNReal.ofReal (C / x ^ 5) = ENNReal.ofReal (C / (4 * R ^ 4)) := by
  have hd : ∀ x ∈ Ici R, HasDerivAt (fun x : ℝ => -(C / 4) * (x ^ 4)⁻¹) (C / x ^ 5) x := by
    intro x hx
    have hx1 : 0 < x := lt_of_lt_of_le hR (Set.mem_Ici.1 hx)
    have hx0 : x ≠ 0 := hx1.ne'
    have h1 := ((hasDerivAt_pow 4 x).fun_inv (pow_ne_zero 4 hx0)).const_mul (-(C / 4))
    have e : -(C / 4) * (-(((4 : ℕ) : ℝ) * x ^ (4 - 1)) / (x ^ 4) ^ 2) = C / x ^ 5 := by
      have e4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
      have e3 : (4 - 1 : ℕ) = 3 := rfl
      rw [e4, e3]
      field_simp
      all_goals ring
    exact h1.congr_deriv e
  have h0 : ∀ x ∈ Ioi R, 0 ≤ C / x ^ 5 := by
    intro x hx
    have hx1 : 0 < x := lt_trans hR (Set.mem_Ioi.1 hx)
    positivity
  have hl : Filter.Tendsto (fun x : ℝ => -(C / 4) * (x ^ 4)⁻¹) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ 4) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num)
    have h2 : Filter.Tendsto (fun x : ℝ => (x ^ 4)⁻¹) Filter.atTop (nhds 0) := h1.inv_tendsto_atTop
    have h3 := h2.const_mul (-(C / 4))
    rw [mul_zero] at h3
    exact h3
  have e : 0 - -(C / 4) * (R ^ 4)⁻¹ = C / (4 * R ^ 4) := by ring
  exact (lint_ftc_Ioi hd h0 hl).trans (congrArg ENNReal.ofReal e)

/-- The radial majorant. -/
private lemma tail_fun {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧ (∀ a, R ≤ a → G a = ENNReal.ofReal (C / a ^ 5)) ∧
      ∫⁻ a in Ioi (0 : ℝ), G a ≤ ENNReal.ofReal (C / (4 * R ^ 4)) := by
  have hm : Measurable fun a : ℝ => ENNReal.ofReal (C / a ^ 5) :=
    ((measurable_id.pow_const 5).const_div C).ennreal_ofReal
  refine ⟨(Ici R).indicator fun a : ℝ => ENNReal.ofReal (C / a ^ 5), hm.indicator measurableSet_Ici, ?_, ?_⟩
  · intro a ha
    exact Set.indicator_of_mem (Set.mem_Ici.2 ha) _
  · calc ∫⁻ a in Ioi (0 : ℝ), (Ici R).indicator (fun a : ℝ => ENNReal.ofReal (C / a ^ 5)) a
        ≤ ∫⁻ a : ℝ, (Ici R).indicator (fun a : ℝ => ENNReal.ofReal (C / a ^ 5)) a := setLIntegral_le_lintegral _ _
      _ = ∫⁻ a in Ici R, ENNReal.ofReal (C / a ^ 5) := lintegral_indicator measurableSet_Ici _
      _ = ∫⁻ a in Ioi R, ENNReal.ofReal (C / a ^ 5) := (setLIntegral_congr Ioi_ae_eq_Ici).symm
      _ = ENNReal.ofReal (C / (4 * R ^ 4)) := lint_pow5 hR hC

private lemma lint_rad (K : Mom 2) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ p : Mom 2, G (‖p‖ ^ 2) = (∫⁻ a in Ioi (0 : ℝ), G a) * ENNReal.ofReal Real.pi := by
  have h : ∫⁻ p : Mom 2, G (‖p‖ ^ 2) = ∫⁻ a in Ioi (0 : ℝ), ∫⁻ _ψ in Ioo 0 Real.pi, G a :=
    lint_radii K (F := fun z : ℝ × ℝ => G z.1) (hG.comp measurable_fst)
  simp only [setLIntegral_const, Real.volume_Ioo, sub_zero] at h
  rw [h, lintegral_mul_const _ hG]

private lemma lint_shift (K : Mom 2) (G : ℝ → ℝ≥0∞) :
    ∫⁻ p : Mom 2, G (‖p + K‖ ^ 2) = ∫⁻ p : Mom 2, G (‖p‖ ^ 2) := by
  have h : ∫⁻ p : Mom 2, G (‖-(p + K) + K‖ ^ 2) = ∫⁻ p : Mom 2, G (‖p + K‖ ^ 2) :=
    lintegral_reflect K (fun p : Mom 2 => G (‖p + K‖ ^ 2))
  have e : ∀ p : Mom 2, ‖-(p + K) + K‖ = ‖p‖ := fun p => (reflect_norm K p).2
  simp only [e] at h
  exact h.symm

private lemma farI_le (K : Mom 2) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (h : ∀ A B : ℝ, R ≤ A → R ≤ B → 0 ≤ w2 A B (‖K‖ ^ 2) →
      phi theta1 A B (‖K‖ ^ 2) ≤ C / A ^ 5 + C / B ^ 5) :
    farI K R ≤ ENNReal.ofReal (C / (4 * R ^ 4) * Real.pi + C / (4 * R ^ 4) * Real.pi) := by
  obtain ⟨G, hG, hG1, hG2⟩ := tail_fun hR hC
  have hfar : farI K R ≤ ∫⁻ p : Mom 2, (G (‖p‖ ^ 2) + G (‖p + K‖ ^ 2)) := by
    unfold farI
    refine le_trans (setLIntegral_mono' (g := fun p : Mom 2 => G (‖p‖ ^ 2) + G (‖p + K‖ ^ 2))
      (measurableSet_farS K R) ?_) (setLIntegral_le_lintegral _ _)
    intro p hp
    have hp' : R ≤ ‖p‖ ^ 2 ∧ R ≤ ‖p + K‖ ^ 2 := hp
    have q1 : 0 ≤ C / (‖p‖ ^ 2) ^ 5 := div_nonneg hC (pow_nonneg (sq_nonneg _) 5)
    have q2 : 0 ≤ C / (‖p + K‖ ^ 2) ^ 5 := div_nonneg hC (pow_nonneg (sq_nonneg _) 5)
    show ENNReal.ofReal (phi theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)) ≤ G (‖p‖ ^ 2) + G (‖p + K‖ ^ 2)
    rw [hG1 _ hp'.1, hG1 _ hp'.2, ← ENNReal.ofReal_add q1 q2]
    exact ENNReal.ofReal_le_ofReal (h _ _ hp'.1 hp'.2 (w2_nonneg K p))
  have hm : Measurable fun p : Mom 2 => G (‖p‖ ^ 2) := hG.comp measurable_sq0
  have hsum : ∫⁻ p : Mom 2, (G (‖p‖ ^ 2) + G (‖p + K‖ ^ 2)) =
      (∫⁻ p : Mom 2, G (‖p‖ ^ 2)) + ∫⁻ p : Mom 2, G (‖p + K‖ ^ 2) := lintegral_add_left hm _
  have hc : 0 ≤ C / (4 * R ^ 4) := by positivity
  have hcp : 0 ≤ C / (4 * R ^ 4) * Real.pi := mul_nonneg hc Real.pi_pos.le
  have hone : ∫⁻ p : Mom 2, G (‖p‖ ^ 2) ≤ ENNReal.ofReal (C / (4 * R ^ 4) * Real.pi) := by
    rw [lint_rad K hG, ENNReal.ofReal_mul hc]
    exact mul_le_mul' hG2 le_rfl
  refine hfar.trans ?_
  rw [hsum, lint_shift K G, ENNReal.ofReal_add hcp hcp]
  exact add_le_add hone hone

/-- **The tail.** -/
theorem tail_bound (K : Mom 2) {R : ℝ} (hR : 1 < R) (hD : 0 < tailD (‖K‖ ^ 2) R) :
    farI K R ≤ ENNReal.ofReal
      (4 * Real.pi * theta1 ^ 2 * (‖K‖ ^ 2) ^ 2 * (1 + 1 / R ^ 2) ^ 2 / (tailD (‖K‖ ^ 2) R * R ^ 3)) := by
  have R0 : 0 < R := by linarith
  have hC : 0 ≤ 8 * R * theta1 ^ 2 * (‖K‖ ^ 2) ^ 2 * (1 + 1 / R ^ 2) ^ 2 / tailD (‖K‖ ^ 2) R := by
    refine div_nonneg ?_ hD.le
    positivity
  have key : ∀ T t k u P : ℝ, T ≠ 0 →
      8 * R * t ^ 2 * k ^ 2 * u ^ 2 / T / (4 * R ^ 4) * P + 8 * R * t ^ 2 * k ^ 2 * u ^ 2 / T / (4 * R ^ 4) * P =
        4 * P * t ^ 2 * k ^ 2 * u ^ 2 / (T * R ^ 3) := by
    intro T t k u P hT
    have hR' := R0.ne'
    field_simp
    all_goals ring
  refine (farI_le K R0 hC fun A B hA hB hw => phi_tail_le (sq_nonneg _) hR hA hB hw hD).trans ?_
  exact le_of_eq (congrArg ENNReal.ofReal (key _ _ _ _ _ hD.ne'))

end HubbardFerro.Cert2D
