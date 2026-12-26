-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.Defs

/-! # Lemma 5.5 in two dimensions, and the integrand `4 β₀` in the squared radii

For `A = |p|²`, `B = |p + K|²` and `k = |K|²` the integrand of `J₀` is a function `q4 θ A B k / 4`. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-- `Φ₀(p) = (θ / 2)^{1/2} h(|p|²) p` with `h(A) = 1 - A⁻²` for `A ≥ 1`, and zero for `A < 1`. -/
def hh (A : ℝ) : ℝ := if 1 ≤ A then 1 - 1 / A ^ 2 else 0

/-- `|Φ₀(p)|²` as a function of `A = |p|²`. -/
def gF (θ A : ℝ) : ℝ := θ / 2 * (A * hh A ^ 2)

/-- `⟨Φ₀(p), Φ₀(p')⟩`. -/
def iF (θ A B k : ℝ) : ℝ := θ / 2 * (hh A * hh B * ((A + B - k) / 2))

/-- `D₀`. -/
def dF (θ A B k : ℝ) : ℝ := (|A - 1| + |B - 1|) / 2 - gF θ A - gF θ B + iF θ A B k

/-- `2 F`. -/
def fF (A B : ℝ) : ℝ := max 0 (1 - A) + max 0 (1 - B)

/-- `2 F + 2 b - G`. -/
def nF (θ A B k : ℝ) : ℝ := fF A B + θ / 4 * k - (gF θ A + gF θ B - 2 * iF θ A B k) / 2

/-- `4 β₀`. -/
def q4 (θ A B k : ℝ) : ℝ := fF A B - nF θ A B k ^ 2 / (2 * dF θ A B k)

theorem hh_nonneg (A : ℝ) : 0 ≤ hh A := by
  unfold hh
  split_ifs with h
  · rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  · exact le_rfl

theorem hh_le_one (A : ℝ) : hh A ≤ 1 := by
  unfold hh
  split_ifs with h
  · have : 0 ≤ 1 / A ^ 2 := by positivity
    linarith
  · norm_num

theorem Phi0_eq (θ : ℝ) (p : Mom 2) : Phi0 θ p = (Real.sqrt (θ / 2) * hh (‖p‖ ^ 2)) • p := by
  have h : 1 ≤ ‖p‖ ↔ 1 ≤ ‖p‖ ^ 2 := by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith [norm_nonneg p]
  unfold Phi0 hh
  by_cases h1 : 1 ≤ ‖p‖
  · rw [ite_eq_left h1, ite_eq_left (h.1 h1), ← pow_mul]
  · rw [ite_eq_right h1, ite_eq_right (fun h' => h1 (h.2 h'))]
    simp

theorem Phi0_normSq {θ : ℝ} (hθ : 0 ≤ θ) (p : Mom 2) : ‖Phi0 θ p‖ ^ 2 = gF θ (‖p‖ ^ 2) := by
  rw [Phi0_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  unfold gF; ring

theorem inner_add_right_self (p K : Mom 2) : ⟪p, p + K⟫ = (‖p‖ ^ 2 + ‖p + K‖ ^ 2 - ‖K‖ ^ 2) / 2 := by
  have h := norm_sub_sq_real p (p + K)
  have hk : p - (p + K) = -K := by abel
  rw [hk, norm_neg] at h
  linarith

theorem Phi0_inner {θ : ℝ} (hθ : 0 ≤ θ) (p K : Mom 2) :
    ⟪Phi0 θ p, Phi0 θ (p + K)⟫ = iF θ (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := by
  rw [Phi0_eq, Phi0_eq, real_inner_smul_left, real_inner_smul_right, inner_add_right_self]
  have h : Real.sqrt (θ / 2) * Real.sqrt (θ / 2) = θ / 2 := Real.mul_self_sqrt (by positivity)
  unfold iF
  linear_combination (hh (‖p‖ ^ 2) * hh (‖p + K‖ ^ 2) * ((‖p‖ ^ 2 + ‖p + K‖ ^ 2 - ‖K‖ ^ 2) / 2)) * h

theorem pairD_eq {θ : ℝ} (hθ : 0 ≤ θ) (p K : Mom 2) :
    pairD wSq 1 (Phi0 θ) p (p + K) = dF θ (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := by
  unfold pairD dF wSq
  rw [Phi0_normSq hθ, Phi0_normSq hθ, Phi0_inner hθ]

theorem pairG_eq {θ : ℝ} (hθ : 0 ≤ θ) (p K : Mom 2) :
    pairG (Phi0 θ) p (p + K) =
      (gF θ (‖p‖ ^ 2) + gF θ (‖p + K‖ ^ 2) - 2 * iF θ (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)) / 2 := by
  unfold pairG
  rw [norm_sub_sq_real, Phi0_normSq hθ, Phi0_normSq hθ, Phi0_inner hθ]
  ring

/-- The integrand of `J₀` in the squared radii. -/
theorem beta0_eq {θ : ℝ} (hθ : 0 ≤ θ) (K p : Mom 2) :
    4 * beta0 θ K p = q4 θ (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := by
  have hF : 2 * pairF wSq 1 p (p + K) = fF (‖p‖ ^ 2) (‖p + K‖ ^ 2) := by
    unfold pairF negE wSq fF; ring
  have hb : 2 * pairB θ wSq p (p + K) = θ / 4 * ‖K‖ ^ 2 := by
    unfold pairB wSq
    rw [show p - (p + K) = -K by abel, norm_neg]; ring
  unfold beta0 pairBeta
  rw [hF, hb, pairG_eq hθ, pairD_eq hθ]
  unfold q4 nF
  linear_combination hF - (fF (‖p‖ ^ 2) (‖p + K‖ ^ 2) + θ / 4 * ‖K‖ ^ 2 - (gF θ (‖p‖ ^ 2) + gF θ (‖p + K‖ ^ 2)
    - 2 * iF θ (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)) / 2) ^ 2 * (by
      rw [mul_inv, mul_inv]; ring :
      4 * (8 * dF θ (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2))⁻¹ = (2 * dF θ (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2))⁻¹)

/-! ### Lemma 5.5 -/

/-- `|Φ₀(p)|² ≤ (16/27) θ (|p|² - 1)₊`. -/
theorem gF_le {θ : ℝ} (hθ : 0 ≤ θ) (A : ℝ) : gF θ A ≤ 16 / 27 * θ * max 0 (A - 1) := by
  unfold gF hh
  split_ifs with h
  · rw [max_eq_right (by linarith)]
    have hA : 0 < A := by linarith
    obtain ⟨s, hs⟩ : ∃ s, s = 1 / A := ⟨_, rfl⟩
    have hs0 : 0 < s := by rw [hs]; positivity
    have e : A * (1 - 1 / A ^ 2) ^ 2 = (A - 1) * ((1 - s) * (1 + s) ^ 2) := by
      rw [hs]; field_simp; ring
    have h1 : (1 - s) * (1 + s) ^ 2 ≤ 32 / 27 := by nlinarith [mul_nonneg (sq_nonneg (s - 1 / 3)) (by linarith : 0 ≤ s + 5 / 3)]
    rw [e]
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ A - 1)
    nlinarith [mul_le_mul_of_nonneg_left h2 hθ]
  · have : 0 ≤ max 0 (A - 1) := le_max_left _ _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity

theorem gF_nonneg {θ : ℝ} (hθ : 0 ≤ θ) {A : ℝ} (hA : 0 ≤ A) : 0 ≤ gF θ A := by
  unfold gF; positivity

theorem max_le_abs (A : ℝ) : max 0 (A - 1) ≤ |A - 1| := max_le (abs_nonneg _) (le_abs_self _)

/-- **Lemma 5.5** for every `θ ≥ 0`. (The constant is positive for `θ < 9/16`.) -/
theorem lemma_5_5_general {θ : ℝ} (hθ : 0 ≤ θ) :
    (∀ p : Mom 2, ‖Phi0 θ p‖ ^ 2 ≤ 16 / 27 * θ * max 0 (‖p‖ ^ 2 - 1)) ∧
      ∀ p p' : Mom 2, (1 / 2 - 8 * θ / 9) * (|‖p‖ ^ 2 - 1| + |‖p'‖ ^ 2 - 1|) ≤ pairD wSq 1 (Phi0 θ) p p' := by
  have h1 : ∀ p : Mom 2, ‖Phi0 θ p‖ ^ 2 ≤ 16 / 27 * θ * max 0 (‖p‖ ^ 2 - 1) := fun p => by
    rw [Phi0_normSq hθ]; exact gF_le hθ _
  refine ⟨h1, fun p p' => ?_⟩
  have h2 : ∀ p : Mom 2, ‖Phi0 θ p‖ ^ 2 ≤ 16 / 27 * θ * |‖p‖ ^ 2 - 1| := fun p =>
    (h1 p).trans (mul_le_mul_of_nonneg_left (max_le_abs _) (by positivity))
  have h3 := norm_add_sq_real (Phi0 θ p) (Phi0 θ p')
  have h4 := sq_nonneg ‖Phi0 θ p + Phi0 θ p'‖
  unfold pairD wSq
  nlinarith [h2 p, h2 p']

/-- **Lemma 5.5.** -/
theorem lemma_5_5 : (∀ p : Mom 2, ‖Phi0 theta1 p‖ ^ 2 ≤ 16 / 27 * theta1 * max 0 (‖p‖ ^ 2 - 1)) ∧
    ∀ p p' : Mom 2, 0.020 * (|‖p‖ ^ 2 - 1| + |‖p'‖ ^ 2 - 1|) ≤ pairD wSq 1 (Phi0 theta1) p p' := by
  have h := lemma_5_5_general (θ := theta1) (by norm_num [theta1])
  refine ⟨h.1, fun p p' => le_trans ?_ (h.2 p p')⟩
  have : 0 ≤ |‖p‖ ^ 2 - 1| + |‖p'‖ ^ 2 - 1| := by positivity
  exact mul_le_mul_of_nonneg_right (by norm_num [theta1]) this

/-! ### Simple facts about `4 β₀` -/

theorem dF_nonneg (K p : Mom 2) : 0 ≤ dF theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := by
  rw [← pairD_eq (by norm_num [theta1])]
  exact le_trans (by positivity) (lemma_5_5.2 p (p + K))

/-- `4 β₀ ≤ 2 F`. -/
theorem q4_le (K p : Mom 2) :
    q4 theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) ≤ fF (‖p‖ ^ 2) (‖p + K‖ ^ 2) := by
  unfold q4
  have := div_nonneg (sq_nonneg (nF theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)))
    (mul_nonneg zero_le_two (dF_nonneg K p))
  linarith

theorem q4_swap (θ A B k : ℝ) : q4 θ A B k = q4 θ B A k := by
  have h1 : fF A B = fF B A := by unfold fF; ring
  have h2 : iF θ A B k = iF θ B A k := by unfold iF; ring
  have h3 : dF θ A B k = dF θ B A k := by unfold dF; rw [h2]; ring
  have h4 : nF θ A B k = nF θ B A k := by unfold nF; rw [h1, h2]; ring
  unfold q4; rw [h1, h3, h4]

@[fun_prop]
theorem measurable_hh : Measurable hh :=
  Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

theorem measurable_q4 (θ k : ℝ) : Measurable fun z : ℝ × ℝ => q4 θ z.1 z.2 k := by
  unfold q4 nF dF fF gF iF
  fun_prop

theorem measurable_beta4 (θ : ℝ) (K : Mom 2) :
    Measurable fun p : Mom 2 => q4 θ (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) :=
  (measurable_q4 θ (‖K‖ ^ 2)).comp (f := fun p : Mom 2 => (‖p‖ ^ 2, ‖p + K‖ ^ 2)) (by fun_prop)

end HubbardFerro.Cert2D
