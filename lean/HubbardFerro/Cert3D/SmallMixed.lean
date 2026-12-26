-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.Large

/-! # Small `|K|`: one point inside the ball and one outside

Let `x = 1 - A`, `s = B - A` and `t = s - x = B - 1`. All three are at most `2.01 |K|`. Up to a few percent
`|Φ₀(p) - Φ₀(p')|² = (c √x + d √t)²`, so `phi` is nearly homogeneous of degree one in `(x, t)`. It is at most
`0.068 s - 0.76 x + 2.25 x² / s - 0.546 x³ / s²` plus a term of order `|K|⁴ / s`. The two inequalities behind this are
inequalities for binary forms of degree 8 in `(√x, √t)`. They are proved in sectors, where all coefficients are positive
in the coordinates along the two boundary rays. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set
open scoped ENNReal

/-- The square of the factor outside the ball. -/
theorem yOut_sq_eq {B : ℝ} (hB : 1 ≤ B) :
    yOut B ^ 2 = 0.348 * (1 - 1 / B) * (1 + 1 / (2 * B) - 0.5355 / B ^ 2) ^ 2 := by
  have hB0 : 0 < B := by linarith
  have h1 : 0 ≤ 1 - 1 / B := by rw [sub_nonneg, div_le_one hB0]; exact hB
  unfold yOut
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num [theta0]) h1)]
  rfl

/-- `ξ(r)² ≈ 0.3228 (r² - 1)` next to the sphere. -/
theorem xi_near {B : ℝ} (hB : 1 ≤ B) (hB1 : B ≤ 1.0201) :
    0.3228 * (B - 1) ≤ B * yOut B ^ 2 ∧ B * yOut B ^ 2 ≤ 0.3315 * (B - 1) := by
  have hB0 : 0 < B := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = 1 / B := ⟨_, rfl⟩
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hB0]; exact hB
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq2 : 1 - q ≤ 0.0201 := by
    have : q * B = 1 := by rw [hq]; field_simp
    nlinarith
  have e : B * yOut B ^ 2 = 0.348 * (B - 1) * (1 + q / 2 - 0.5355 * q ^ 2) ^ 2 := by
    rw [yOut_sq_eq hB, hq]; field_simp
  have z1 : 0.9645 ≤ 1 + q / 2 - 0.5355 * q ^ 2 := by nlinarith
  have z2 : 1 + q / 2 - 0.5355 * q ^ 2 ≤ 0.97598 := by nlinarith [sq_nonneg (1 - q)]
  have z3 : 0.93026 ≤ (1 + q / 2 - 0.5355 * q ^ 2) ^ 2 := by nlinarith
  have z4 : (1 + q / 2 - 0.5355 * q ^ 2) ^ 2 ≤ 0.95255 := by nlinarith
  rw [e]
  have hb : 0 ≤ B - 1 := by linarith
  constructor
  · have := mul_le_mul_of_nonneg_left z3 hb
    nlinarith
  · have := mul_le_mul_of_nonneg_left z4 hb
    nlinarith

/-- The majorant times `s²`, as a form in `(√x, √t)`. -/
def majForm (a b : ℝ) : ℝ :=
  0.068 * (a ^ 2 + b ^ 2) ^ 3 - 0.76 * a ^ 2 * (a ^ 2 + b ^ 2) ^ 2 + 2.25 * a ^ 4 * (a ^ 2 + b ^ 2) - 0.546 * a ^ 6

/-- The upper bound of `|Φ₀(p) - Φ₀(p')|²`. -/
def nUp (a b : ℝ) : ℝ := 0.038025 * a ^ 2 + 0.3315 * b ^ 2 + 0.2246 * a * b

/-- The lower bound of `|Φ₀(p) - Φ₀(p')|²`. -/
def nLo (a b : ℝ) : ℝ := 0.0372 * a ^ 2 + 0.3228 * b ^ 2 + 0.219 * a * b

private theorem sector {a b a₀ b₀ a₁ b₁ : ℝ} (hD : a₁ * b₀ - a₀ * b₁ = 1) (h0 : 0 ≤ a * b₀ - b * a₀)
    (h1 : 0 ≤ a₁ * b - b₁ * a) {F : ℝ → ℝ → Prop}
    (H : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → F (p * a₁ + q * a₀) (p * b₁ + q * b₀)) :
    F a b := by
  have := H _ _ h0 h1
  have e1 : (a * b₀ - b * a₀) * a₁ + (a₁ * b - b₁ * a) * a₀ = a := by linear_combination a * hD
  have e2 : (a * b₀ - b * a₀) * b₁ + (a₁ * b - b₁ * a) * b₀ = b := by linear_combination b * hD
  rwa [e1, e2] at this

theorem form_up {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ 4 * (a ^ 2 + b ^ 2 - nUp a b) * majForm a b - 1.003 * (2 * a ^ 2 - nUp a b) ^ 2 * (a ^ 2 + b ^ 2) ^ 2 := by
  let F : ℝ → ℝ → Prop := fun a b =>
    0 ≤ 4 * (a ^ 2 + b ^ 2 - nUp a b) * majForm a b - 1.003 * (2 * a ^ 2 - nUp a b) ^ 2 * (a ^ 2 + b ^ 2) ^ 2
  rcases le_total (2 * a) b with h | h
  · refine sector (a₀ := 0) (b₀ := 1) (a₁ := 1) (b₁ := 2) (F := F) (by norm_num) (by linarith) (by linarith) ?_
    intro p q hp hq
    simp only [F, nUp, majForm]
    ring_nf
    positivity
  rcases le_total a b with h' | h'
  · refine sector (a₀ := 1) (b₀ := 2) (a₁ := 1) (b₁ := 1) (F := F) (by norm_num) (by linarith) (by linarith) ?_
    intro p q hp hq
    simp only [F, nUp, majForm]
    ring_nf
    positivity
  · refine sector (a₀ := 1) (b₀ := 1) (a₁ := 1) (b₁ := 0) (F := F) (by norm_num) (by linarith) (by linarith) ?_
    intro p q hp hq
    simp only [F, nUp, majForm]
    ring_nf
    positivity

theorem form_lo {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ 4 * (a ^ 2 + b ^ 2 - nUp a b) * majForm a b - 1.003 * (2 * a ^ 2 - nLo a b) ^ 2 * (a ^ 2 + b ^ 2) ^ 2 := by
  let F : ℝ → ℝ → Prop := fun a b =>
    0 ≤ 4 * (a ^ 2 + b ^ 2 - nUp a b) * majForm a b - 1.003 * (2 * a ^ 2 - nLo a b) ^ 2 * (a ^ 2 + b ^ 2) ^ 2
  rcases le_total (2 * a) b with h | h
  · refine sector (a₀ := 0) (b₀ := 1) (a₁ := 1) (b₁ := 2) (F := F) (by norm_num) (by linarith) (by linarith) ?_
    intro p q hp hq
    simp only [F, nUp, nLo, majForm]
    ring_nf
    positivity
  rcases le_total a b with h' | h'
  · refine sector (a₀ := 1) (b₀ := 2) (a₁ := 1) (b₁ := 1) (F := F) (by norm_num) (by linarith) (by linarith) ?_
    intro p q hp hq
    simp only [F, nUp, nLo, majForm]
    ring_nf
    positivity
  rcases le_total a (2 * b) with h'' | h''
  · refine sector (a₀ := 1) (b₀ := 1) (a₁ := 2) (b₁ := 1) (F := F) (by norm_num) (by linarith) (by linarith) ?_
    intro p q hp hq
    simp only [F, nUp, nLo, majForm]
    ring_nf
    positivity
  · refine sector (a₀ := 2) (b₀ := 1) (a₁ := 1) (b₁ := 0) (F := F) (by norm_num) (by linarith) (by linarith) ?_
    intro p q hp hq
    simp only [F, nUp, nLo, majForm]
    ring_nf
    positivity

theorem nUp_le (a b : ℝ) : nUp a b ≤ 0.37 * (a ^ 2 + b ^ 2) := by
  unfold nUp
  nlinarith [sq_nonneg (0.576 * a - 0.196 * b)]

/-- The majorant of `phi`, apart from the term with `|K|⁴`. -/
def maj (x s : ℝ) : ℝ := 0.068 * s - 0.76 * x + 2.25 * x ^ 2 / s - 0.546 * x ^ 3 / s ^ 2

theorem maj_eq {a b : ℝ} (h : 0 < a ^ 2 + b ^ 2) :
    maj (a ^ 2) (a ^ 2 + b ^ 2) = majForm a b / (a ^ 2 + b ^ 2) ^ 2 := by
  unfold maj majForm
  field_simp

/-- The estimate with `N` between its two bounds. -/
theorem mixed_alg {a b N k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a ^ 2 + b ^ 2) (h1 : nLo a b ≤ N)
    (h2 : N ≤ nUp a b) :
    (2 * a ^ 2 + 0.348 * k - N) ^ 2 / (4 * (a ^ 2 + b ^ 2 - N))
      ≤ maj (a ^ 2) (a ^ 2 + b ^ 2) + 16.1 * k ^ 2 / (a ^ 2 + b ^ 2) := by
  have h3 := nUp_le a b
  have hU : 0 < a ^ 2 + b ^ 2 - nUp a b := by linarith
  have hX : 1.003 * (2 * a ^ 2 - N) ^ 2 * (a ^ 2 + b ^ 2) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 - nUp a b) * majForm a b := by
    have hs2 : 0 ≤ (a ^ 2 + b ^ 2) ^ 2 := by positivity
    rcases le_total N (2 * a ^ 2) with h | h
    · have := form_lo ha hb
      have h4 : (2 * a ^ 2 - N) ^ 2 ≤ (2 * a ^ 2 - nLo a b) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h5 := mul_le_mul_of_nonneg_right h4 hs2
      linarith
    · have := form_up ha hb
      have h4 : (N - 2 * a ^ 2) ^ 2 ≤ (nUp a b - 2 * a ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h5 := mul_le_mul_of_nonneg_right h4 hs2
      have e1 : (N - 2 * a ^ 2) ^ 2 = (2 * a ^ 2 - N) ^ 2 := by ring
      have e2 : (nUp a b - 2 * a ^ 2) ^ 2 = (2 * a ^ 2 - nUp a b) ^ 2 := by ring
      rw [e1, e2] at h5
      linarith
  have hsq : (2 * a ^ 2 + 0.348 * k - N) ^ 2 ≤ 1.003 * (2 * a ^ 2 - N) ^ 2 + 40.5 * k ^ 2 := by
    nlinarith [sq_nonneg (0.003 * (2 * a ^ 2 - N) - 0.348 * k), sq_nonneg k]
  rw [maj_eq hs]
  calc (2 * a ^ 2 + 0.348 * k - N) ^ 2 / (4 * (a ^ 2 + b ^ 2 - N))
      ≤ (1.003 * (2 * a ^ 2 - N) ^ 2 + 40.5 * k ^ 2) / (4 * (a ^ 2 + b ^ 2 - nUp a b)) := by gcongr
    _ = 1.003 * (2 * a ^ 2 - N) ^ 2 / (4 * (a ^ 2 + b ^ 2 - nUp a b))
        + 40.5 * k ^ 2 / (4 * (a ^ 2 + b ^ 2 - nUp a b)) :=
        add_div _ _ _
    _ ≤ majForm a b / (a ^ 2 + b ^ 2) ^ 2 + 40.5 * k ^ 2 / (4 * (0.63 * (a ^ 2 + b ^ 2))) := by
        refine add_le_add ?_ ?_
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        · have h6 : 0.63 * (a ^ 2 + b ^ 2) ≤ a ^ 2 + b ^ 2 - nUp a b := by linarith
          gcongr
    _ ≤ _ := by
        have : 40.5 * k ^ 2 / (4 * (0.63 * (a ^ 2 + b ^ 2))) = (40.5 / 2.52) * k ^ 2 / (a ^ 2 + b ^ 2) := by
          field_simp; ring
        rw [this]
        gcongr
        norm_num

/-- The majorant is not negative. -/
theorem maj_nonneg {x s : ℝ} (hx : 0 ≤ x) (hxs : x ≤ s) (hs : 0 < s) : 0 ≤ maj x s := by
  have ha := Real.sqrt_nonneg x
  have hb := Real.sqrt_nonneg (s - x)
  have ha2 : √x ^ 2 = x := Real.sq_sqrt hx
  have hb2 : √(s - x) ^ 2 = s - x := Real.sq_sqrt (by linarith)
  have hsum : √x ^ 2 + √(s - x) ^ 2 = s := by rw [ha2, hb2]; ring
  have h1 := form_up ha hb
  have h3 := nUp_le (√x) (√(s - x))
  have hU : 0 < √x ^ 2 + √(s - x) ^ 2 - nUp (√x) (√(s - x)) := by rw [hsum] at *; linarith
  have h4 : 0 ≤ 4 * (√x ^ 2 + √(s - x) ^ 2 - nUp (√x) (√(s - x))) * majForm (√x) (√(s - x)) := by
    have : 0 ≤ 1.003 * (2 * √x ^ 2 - nUp (√x) (√(s - x))) ^ 2 * (√x ^ 2 + √(s - x) ^ 2) ^ 2 := by positivity
    linarith
  have h5 : 0 ≤ majForm (√x) (√(s - x)) := nonneg_of_mul_nonneg_right h4 (by linarith)
  have := maj_eq (a := √x) (b := √(s - x)) (by rw [hsum]; exact hs)
  rw [hsum, ha2] at this
  rw [this]
  positivity

/-- The two bounds of `|Φ₀(p) - Φ₀(p')|²`. -/
private theorem n_bounds {A B k a b y r : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hk0 : 0 < k) (hk : k ≤ 0.0001)
    (hs : B - A ≤ 0.0201) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hy0 : 0 ≤ y) (hr0 : 1 ≤ r) (ha2 : a ^ 2 = 1 - A)
    (hb2 : b ^ 2 = B - 1) (hr2 : r ^ 2 = B) (x1 : 0.3228 * (B - 1) ≤ B * y ^ 2) (x2 : B * y ^ 2 ≤ 0.3315 * (B - 1))
    (hc : (A + B - k) ^ 2 ≤ 4 * A * B) :
    nLo a b ≤ A * (0.195 * a) ^ 2 + B * y ^ 2 + 0.195 * a * y * (A + B - k) ∧
      A * (0.195 * a) ^ 2 + B * y ^ 2 + 0.195 * a * y * (A + B - k) ≤ nUp a b := by
  have hr : 0 ≤ r := by linarith
  have hab : 0 ≤ a * b := mul_nonneg ha0 hb0
  have hb1 : 0 ≤ B - 1 := by rw [← hb2]; positivity
  have ha3 : 0 ≤ a ^ 2 := sq_nonneg a
  constructor
  · have e1 : 0.0372 * a ^ 2 ≤ A * (0.195 * a) ^ 2 := by
      have h1 : 0.9799 * a ^ 2 ≤ A * a ^ 2 := mul_le_mul_of_nonneg_right (by linarith) ha3
      have h2 : A * (0.195 * a) ^ 2 = 0.038025 * (A * a ^ 2) := by ring
      linarith
    have e2 : 0.568 * b ≤ r * y := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, hr2, hb2]; linarith
    have e3 : 1.9798 * r ≤ A + B - k := by nlinarith [sq_nonneg (r - 1)]
    have e4 : 0.195 * a * y * (1.9798 * r) ≤ 0.195 * a * y * (A + B - k) := by gcongr
    have e5 : 0.195 * a * 1.9798 * (0.568 * b) ≤ 0.195 * a * 1.9798 * (r * y) := by gcongr
    have e6 : 0.195 * a * y * (1.9798 * r) = 0.195 * a * 1.9798 * (r * y) := by ring
    have e7 : 0.195 * a * 1.9798 * (0.568 * b) = 0.219282648 * (a * b) := by ring
    have e8 : nLo a b = 0.0372 * a ^ 2 + 0.3228 * (B - 1) + 0.219 * (a * b) := by unfold nLo; rw [hb2]; ring
    rw [e8]
    linarith
  · have e1 : A * (0.195 * a) ^ 2 ≤ 0.038025 * a ^ 2 := by
      have h1 : A * a ^ 2 ≤ 1 * a ^ 2 := mul_le_mul_of_nonneg_right hA1 ha3
      have h2 : A * (0.195 * a) ^ 2 = 0.038025 * (A * a ^ 2) := by ring
      linarith
    have e2 : (0.195 * a * y * (A + B - k)) ^ 2 ≤ (0.2246 * a * b) ^ 2 := by
      calc (0.195 * a * y * (A + B - k)) ^ 2 = 0.038025 * a ^ 2 * y ^ 2 * (A + B - k) ^ 2 := by ring
        _ ≤ 0.038025 * a ^ 2 * y ^ 2 * (4 * A * B) := by gcongr
        _ = 0.1521 * a ^ 2 * (B * y ^ 2) * A := by ring
        _ ≤ 0.1521 * a ^ 2 * (0.3315 * (B - 1)) * 1 := by gcongr
        _ = 0.05042115 * a ^ 2 * b ^ 2 := by rw [hb2]; ring
        _ ≤ 0.05044516 * a ^ 2 * b ^ 2 := by gcongr; norm_num
        _ = _ := by ring
    have e3 := (abs_le.1 (abs_le_of_sq_le_sq e2 (by positivity))).2
    have e8 : nUp a b = 0.038025 * a ^ 2 + 0.3315 * (B - 1) + 0.2246 * a * b := by unfold nUp; rw [hb2]
    rw [e8]
    linarith

/-- The estimate of `phi` for one point inside and one outside. -/
theorem mixed_point {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 100) {z : ℝ × ℝ} (hz : z ∈ dSet κ) (h1 : z.1 < 1)
    (h2 : 1 ≤ z.2) :
    z.2 - z.1 ≤ 2.01 * κ ∧
      phi z.1 z.2 (κ ^ 2) ≤ maj (1 - z.1) (z.2 - z.1) + 16.1 * (κ ^ 2) ^ 2 / (z.2 - z.1) := by
  obtain ⟨A, B⟩ := z
  obtain ⟨hA, hd⟩ := hz
  simp only at *
  have hk : κ ^ 2 ≤ 0.01 * κ := by nlinarith
  have hk0 : 0 < κ ^ 2 := by positivity
  have hs : B - A ≤ 2.01 * κ := by
    have h3 : (B - A - κ ^ 2) ^ 2 ≤ (2 * κ) ^ 2 := by nlinarith
    have := (abs_le.1 (abs_le_of_sq_le_sq h3 (by positivity))).2
    linarith
  refine ⟨hs, ?_⟩
  have hB0 : 0 < B := by linarith
  have ha0 := Real.sqrt_nonneg (1 - A)
  have hb0 := Real.sqrt_nonneg (B - 1)
  have ha2 : √(1 - A) ^ 2 = 1 - A := Real.sq_sqrt (by linarith)
  have hb2 : √(B - 1) ^ 2 = B - 1 := Real.sq_sqrt (by linarith)
  have hr0 : 1 ≤ √B := Real.one_le_sqrt.2 h2
  have hr2 : √B ^ 2 = B := Real.sq_sqrt hB0.le
  have hy0 := yOut_nonneg h2
  obtain ⟨x1, x2⟩ := xi_near h2 (by linarith)
  have hc : (A + B - κ ^ 2) ^ 2 ≤ 4 * A * B := by nlinarith
  have hy : ySgn A = -(0.195 * √(1 - A)) := by unfold ySgn yIn; rw [ite_eq_left h1]
  have hm : max 0 (1 - A) = 1 - A := max_eq_right (by linarith)
  have hth : theta0 = 0.348 := rfl
  have hb : bOut A B (κ ^ 2) = 2 * (1 - A) + 0.348 * κ ^ 2
      - (A * (0.195 * √(1 - A)) ^ 2 + B * yOut B ^ 2 + 0.195 * √(1 - A) * yOut B * (A + B - κ ^ 2)) := by
    unfold bOut
    rw [hy, hm, hth]
    ring
  rw [phi_eq_out h2, hb, hth]
  have hsum : √(1 - A) ^ 2 + √(B - 1) ^ 2 = B - A := by rw [ha2, hb2]; ring
  generalize yOut B = y at *
  generalize √(1 - A) = a at *
  generalize √(B - 1) = b at *
  generalize √B = r at *
  obtain ⟨hN1, hN2⟩ := n_bounds hA.le h1.le hk0 (by linarith) (by linarith) ha0 hb0 hy0 hr0 ha2 hb2 hr2 x1 x2 hc
  have hpos : 0 < a ^ 2 + b ^ 2 := by rw [hsum]; linarith
  have hmain := mixed_alg (k := κ ^ 2) ha0 hb0 hpos hN1 hN2
  rw [hsum, ha2] at hmain
  refine le_trans (le_of_eq ?_) hmain
  congr 2
  ring

/-- `∫∫ (majorant + 16.1 |K|⁴ / s) dx ds` over `0 < x < s < S`. -/
theorem maj_integral {S k : ℝ} (hS : 0 ≤ S) :
    ∫⁻ s in Ioo 0 S, ∫⁻ x in Ioo 0 s, ENNReal.ofReal (maj x s + 16.1 * k ^ 2 / s)
      = ENNReal.ofReal (0.1005 * S ^ 3 + 16.1 * k ^ 2 * S) := by
  have h1 : ∀ s ∈ Ioo 0 S, ∫⁻ x in Ioo 0 s, ENNReal.ofReal (maj x s + 16.1 * k ^ 2 / s)
      = ENNReal.ofReal (0.3015 * s ^ 2 + 16.1 * k ^ 2) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    rw [lint_ftc (F := fun x => 0.068 * s * x - 0.38 * x ^ 2 + 0.75 / s * x ^ 3 - 0.1365 / s ^ 2 * x ^ 4
      + 16.1 * k ^ 2 / s * x) hs0.le (by fun_prop) ?_ ?_]
    · congr 1
      field_simp
      ring
    · intro x _
      have e1 := (hasDerivAt_id x).const_mul (0.068 * s)
      have e2 := (hasDerivAt_pow 2 x).const_mul 0.38
      have e3 := (hasDerivAt_pow 3 x).const_mul (0.75 / s)
      have e4 := (hasDerivAt_pow 4 x).const_mul (0.1365 / s ^ 2)
      have e5 := (hasDerivAt_id x).const_mul (16.1 * k ^ 2 / s)
      refine HasDerivAt.congr_deriv ((((e1.sub e2).add e3).sub e4).add e5) ?_
      unfold maj
      push_cast
      ring
    · intro x hx
      have := maj_nonneg hx.1.le hx.2.le hs0
      positivity
  rw [setLIntegral_congr_fun measurableSet_Ioo h1,
    lint_ftc (F := fun s => 0.1005 * s ^ 3 + 16.1 * k ^ 2 * s) hS (by fun_prop) ?_ (fun s _ => by positivity)]
  · congr 1
    ring
  · intro s _
    have e1 := (hasDerivAt_pow 3 s).const_mul 0.1005
    have e2 := (hasDerivAt_id s).const_mul (16.1 * k ^ 2)
    refine HasDerivAt.congr_deriv (e1.add e2) ?_
    push_cast
    ring

/-- The part of the integral with one point inside and one outside. -/
theorem mixed_half {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 100) :
    ∫⁻ z in dSet κ ∩ {z | z.1 < 1 ∧ 1 ≤ z.2}, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2)) ≤ ENNReal.ofReal (0.82 * κ ^ 3) := by
  have hT : MeasurableSet (dSet κ ∩ {z : ℝ × ℝ | z.1 < 1 ∧ 1 ≤ z.2}) :=
    (measurableSet_dSet κ).inter ((measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_le measurable_const measurable_snd))
  refine (region_mixed hT (S := 2.01 * κ) (Q := fun x s => maj x s + 16.1 * (κ ^ 2) ^ 2 / s)
    (by unfold maj; fun_prop) fun z hz => ?_).trans ?_
  · obtain ⟨h1, h2, h3⟩ := hz
    obtain ⟨h4, h5⟩ := mixed_point hκ0 hκ h1 h2 h3
    exact ⟨by linarith, by linarith, h4, h5⟩
  · rw [maj_integral (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : κ ^ 2 ≤ 1 / 10000 := by nlinarith
    have h2 : 0 < κ ^ 3 := by positivity
    have h3 : κ ^ 3 * κ ^ 2 ≤ κ ^ 3 * (1 / 10000) := by gcongr
    have e : 0.1005 * (2.01 * κ) ^ 3 + 16.1 * (κ ^ 2) ^ 2 * (2.01 * κ)
        = 0.1005 * 2.01 ^ 3 * κ ^ 3 + 32.361 * (κ ^ 3 * κ ^ 2) := by
      ring
    rw [e]
    norm_num at *
    nlinarith

end HubbardFerro.Cert3D
