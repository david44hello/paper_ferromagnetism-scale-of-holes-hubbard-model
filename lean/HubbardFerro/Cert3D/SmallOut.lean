-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.SmallMixed

/-! # Small `|K|`: both points outside the ball

Let `s = A - 1`, `d = B - A ≥ 0` and `y, y'` the two factors. Then `|Φ₀(p) - Φ₀(p')|² = N₁ + y y' |K|²` with
`N₁ = (y' - y) (B y' - A y)`. Next to the sphere `N₁` is about `0.3228 (√(s + d) - √s)² ≤ 0.3228 d² / (d + 4 s)`, and
farther out it is at most `0.27 d² / (B s)`. So `phi` is small. The part `A ≥ 1 / |K|` is the tail. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set
open scoped ENNReal

theorem yOut_le {A : ℝ} (h : 1 ≤ A) : yOut A ≤ √theta0 :=
  (yOut_mono h (le_max_left A 1.1)).trans (yOut_close (le_max_right A 1.1)).2

/-- `phi` for two points outside, with a lower bound `V` of `𝒰`. -/
theorem out_split {A B k V : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B) (hk : 0 ≤ k) (hV : 0 < V)
    (hU : V ≤ A + B - 2 - (yOut B - yOut A) * (B * yOut B - A * yOut A) - yOut A * yOut B * k) :
    phi A B k ≤ (0.121104 * k ^ 2 + ((yOut B - yOut A) * (B * yOut B - A * yOut A)) ^ 2) / (4 * V) := by
  have hB : 1 ≤ B := hA.trans hAB
  have hy0 := yOut_nonneg hA
  have hy1 := yOut_mono hA hAB
  have hy2 := yOut_le hB
  obtain ⟨hs, -, -⟩ := sqrt_theta0
  have hyy : yOut A * yOut B ≤ 0.348 := by
    calc yOut A * yOut B ≤ √theta0 * √theta0 :=
          mul_le_mul (hy1.trans hy2) hy2 (hy0.trans hy1) (Real.sqrt_nonneg _)
      _ = 0.348 := by rw [← hs]; ring
  have hyy0 : 0 ≤ yOut A * yOut B := mul_nonneg hy0 (hy0.trans hy1)
  have hth : theta0 = 0.348 := rfl
  have hS : ySgn A = yOut A := by unfold ySgn; rw [ite_eq_right (by linarith)]
  have hb : bOut A B k = (0.348 - yOut A * yOut B) * k - (yOut B - yOut A) * (B * yOut B - A * yOut A) := by
    unfold bOut
    rw [hS, max_eq_left (by linarith : 1 - A ≤ 0), hth]
    ring
  have hN : 0 ≤ (yOut B - yOut A) * (B * yOut B - A * yOut A) := by
    refine mul_nonneg (by linarith) ?_
    have : A * yOut A ≤ B * yOut B := mul_le_mul hAB hy1 hy0 (by linarith)
    linarith
  rw [phi_eq_out hB, hb, hth]
  have hUe : A + B - 2 - 0.348 * k + ((0.348 - yOut A * yOut B) * k - (yOut B - yOut A) * (B * yOut B - A * yOut A))
      = A + B - 2 - (yOut B - yOut A) * (B * yOut B - A * yOut A) - yOut A * yOut B * k := by ring
  rw [hUe]
  generalize (yOut B - yOut A) * (B * yOut B - A * yOut A) = n at *
  generalize yOut A * yOut B = m at *
  have hu0 : 0 ≤ (0.348 - m) * k := mul_nonneg (by linarith) hk
  have hu1 : (0.348 - m) * k ≤ 0.348 * k := mul_le_mul_of_nonneg_right (by linarith) hk
  have hsq : ((0.348 - m) * k - n) ^ 2 ≤ 0.121104 * k ^ 2 + n ^ 2 := by
    have h1 : ((0.348 - m) * k) ^ 2 ≤ (0.348 * k) ^ 2 := pow_le_pow_left₀ hu0 hu1 2
    have h2 := mul_nonneg hu0 hN
    nlinarith
  gcongr

/-! ### Next to the sphere -/

private theorem near_alg {A B a b y y' r r' σ u v : ℝ} (hσ : σ ^ 2 = 0.348) (ha : 0 ≤ a) (hab : a ≤ b)
    (ha2 : a ^ 2 = A - 1) (hb2 : b ^ 2 = B - 1) (hr : r ^ 2 = A) (hr' : r' ^ 2 = B) (hy : 0 ≤ y) (hy' : 0 ≤ y')
    (h1 : r * y = σ * a * u) (h2 : r' * y' = σ * b * v) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v - u ≤ 0.571 * (B - A))
    (hv1 : v ≤ 0.9645 + 0.571 * (B - 1)) :
    (y' - y) * (B * y' - A * y) * ((B - A) + 4 * (A - 1)) ≤ 0.348 * (0.9645 + 1.713 * (B - 1)) ^ 2 * (B - A) ^ 2 := by
  have hb : 0 ≤ b := ha.trans hab
  have hd : B - A = (b - a) * (b + a) := by linear_combination ha2 - hb2
  have hba : 0 ≤ b - a := by linarith
  have e1 : (y' - y) * (B * y' - A * y) ≤ (σ * (b * v - a * u)) ^ 2 := by
    have h3 : σ * (b * v - a * u) = r' * y' - r * y := by rw [h1, h2]; ring
    have h4 : (r' * y' - r * y) ^ 2 - (y' - y) * (B * y' - A * y) = (r - r') ^ 2 * (y * y') := by
      rw [← hr, ← hr']; ring
    have h5 : 0 ≤ (r - r') ^ 2 * (y * y') := by positivity
    rw [h3]; linarith
  have e2 : 0 ≤ b * v - a * u := by
    have := mul_le_mul hab huv hu hb
    linarith
  have e3 : b * v - a * u ≤ (b - a) * (0.9645 + 1.713 * b ^ 2) := by
    have h3 : a * (v - u) ≤ a * (0.571 * ((b - a) * (b + a))) := by rw [← hd]; gcongr
    have h4 : (b - a) * v ≤ (b - a) * (0.9645 + 0.571 * b ^ 2) := by rw [hb2]; gcongr
    have h5 : a * (b + a) ≤ 2 * b ^ 2 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 hba
    nlinarith
  have e4 : (b * v - a * u) ^ 2 ≤ ((b - a) * (0.9645 + 1.713 * b ^ 2)) ^ 2 := pow_le_pow_left₀ e2 e3 2
  have e5 : 0 ≤ (B - A) + 4 * (A - 1) := by rw [hd, ← ha2]; positivity
  have e6 : (B - A) + 4 * (A - 1) ≤ (b + a) ^ 2 := by rw [hd, ← ha2]; nlinarith
  calc (y' - y) * (B * y' - A * y) * ((B - A) + 4 * (A - 1))
      ≤ (σ * (b * v - a * u)) ^ 2 * ((B - A) + 4 * (A - 1)) := by gcongr
    _ = 0.348 * (b * v - a * u) ^ 2 * ((B - A) + 4 * (A - 1)) := by rw [mul_pow, hσ]
    _ ≤ 0.348 * ((b - a) * (0.9645 + 1.713 * b ^ 2)) ^ 2 * (b + a) ^ 2 := by gcongr
    _ = _ := by rw [hd, ← hb2]; ring

/-- The polynomial factor of `yOut` next to the sphere. -/
private theorem zeta_near {A B : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B) (hB1 : B ≤ 1.1211) :
    0.9645 ≤ 1 + 1 / (2 * A) - 0.5355 / A ^ 2 ∧
      1 + 1 / (2 * A) - 0.5355 / A ^ 2 ≤ 1 + 1 / (2 * B) - 0.5355 / B ^ 2 ∧
      (1 + 1 / (2 * B) - 0.5355 / B ^ 2) - (1 + 1 / (2 * A) - 0.5355 / A ^ 2) ≤ 0.571 * (B - A) ∧
      1 + 1 / (2 * B) - 0.5355 / B ^ 2 ≤ 0.9645 + 0.571 * (B - 1) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = 1 / A := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 1 / B := ⟨_, rfl⟩
  have eA : 1 + 1 / (2 * A) - 0.5355 / A ^ 2 = 1 + q / 2 - 0.5355 * q ^ 2 := by rw [hq]; field_simp
  have eB : 1 + 1 / (2 * B) - 0.5355 / B ^ 2 = 1 + w / 2 - 0.5355 * w ^ 2 := by rw [hw]; field_simp
  have hqA : q * A = 1 := by rw [hq]; field_simp
  have hwB : w * B = 1 := by rw [hw]; field_simp
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hA0]; exact hA
  have hwq : w ≤ q := by rw [hq, hw]; gcongr
  have hw0 : 0.89 ≤ w := by rw [hw, le_div_iff₀ hB0]; linarith
  have hdiff : q - w ≤ B - A := by
    have h1 : q - w = q * w * (B - A) := by linear_combination w * hqA - q * hwB
    have h2 : q * w ≤ 1 := by nlinarith
    rw [h1]; nlinarith
  have hw1 : 1 - w ≤ B - 1 := by
    have h1 : 1 - w = w * (B - 1) := by linear_combination -hwB
    rw [h1]; nlinarith
  rw [eA, eB]
  refine ⟨by nlinarith, ?_, ?_, by nlinarith⟩
  · have : 0 ≤ (q - w) * (0.5355 * (q + w) - 0.5) := mul_nonneg (by linarith) (by linarith)
    linarith
  · have h1 : (q - w) * (0.5355 * (q + w) - 0.5) ≤ (q - w) * 0.571 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith

/-- `N₁ (d + 4 s) ≤ θ (0.9645 + 1.713 (B - 1))² d²`. -/
theorem out_near {A B : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B) (hB1 : B ≤ 1.1211) :
    (yOut B - yOut A) * (B * yOut B - A * yOut A) * ((B - A) + 4 * (A - 1))
      ≤ 0.348 * (0.9645 + 1.713 * (B - 1)) ^ 2 * (B - A) ^ 2 := by
  have hB : 1 ≤ B := hA.trans hAB
  obtain ⟨z1, z2, z3, z4⟩ := zeta_near hA hAB hB1
  have key : ∀ x : ℝ, 1 ≤ x → 0 ≤ 1 + 1 / (2 * x) - 0.5355 / x ^ 2 →
      √x * yOut x = √theta0 * √(x - 1) * (1 + 1 / (2 * x) - 0.5355 / x ^ 2) := by
    intro x hx hz
    have hx0 : 0 < x := by linarith
    have hth : 0 ≤ theta0 := by norm_num [theta0]
    unfold yOut
    rw [← mul_assoc, ← Real.sqrt_mul hx0.le, ← Real.sqrt_mul hth]
    congr 2
    field_simp
  exact near_alg sqrt_theta0.1 (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith))
    (Real.sq_sqrt (by linarith)) (Real.sq_sqrt (by linarith)) (Real.sq_sqrt (by linarith)) (Real.sq_sqrt (by linarith))
    (yOut_nonneg hA) (yOut_nonneg hB) (key A hA (by linarith)) (key B hB (by linarith)) (by linarith) z2 z3 z4

/-- The factors next to the sphere. -/
theorem yy_near {A B : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B) (hB1 : B ≤ 1.1211) :
    yOut A * yOut B ≤ 0.19 * (A - 1 + (B - 1)) := by
  have key : ∀ x : ℝ, 1 ≤ x → x ≤ 1.1211 → yOut x ^ 2 ≤ 0.38 * (x - 1) := by
    intro x hx hx1
    have hx0 : 0 < x := by linarith
    obtain ⟨z1, -, -, z4⟩ := zeta_near hx le_rfl hx1
    have h1 : 1 - 1 / x ≤ x - 1 := by
      have : (1 - 1 / x) * x = x - 1 := by field_simp
      have h2 : 0 ≤ 1 - 1 / x := by rw [sub_nonneg, div_le_one hx0]; exact hx
      nlinarith
    have h2 : (1 + 1 / (2 * x) - 0.5355 / x ^ 2) ^ 2 ≤ 1.034 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [yOut_sq_eq hx]
    calc 0.348 * (1 - 1 / x) * (1 + 1 / (2 * x) - 0.5355 / x ^ 2) ^ 2 ≤ 0.348 * (x - 1) * 1.034 ^ 2 := by
          have : 0 ≤ x - 1 := by linarith
          gcongr
      _ ≤ _ := by nlinarith
  have h1 := key A hA (hAB.trans hB1)
  have h2 := key B (hA.trans hAB) hB1
  nlinarith [sq_nonneg (yOut A - yOut B)]

theorem out_near_poly {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 0.1211) :
    (0.348 * (0.9645 + 1.713 * t) ^ 2) ^ 2
      ≤ 0.156 * (1 + 15.1 * t) * (1 - 0.348 * (0.9645 + 1.713 * t) ^ 2 - 0.00002) := by
  have h2 : 0 ≤ 0.1211 - t := by linarith
  have b0 : 0 ≤ (0.1211 - t) ^ 4 := by positivity
  have b1 : 0 ≤ t * (0.1211 - t) ^ 3 := by positivity
  have b2 : 0 ≤ t ^ 2 * (0.1211 - t) ^ 2 := by positivity
  have b3 : 0 ≤ t ^ 3 * (0.1211 - t) := by positivity
  have b4 : 0 ≤ t ^ 4 := by positivity
  nlinarith

/-- The majorant next to the sphere. -/
def outMaj (C μ s d : ℝ) : ℝ := C * (1 + μ * (s + d)) * d ^ 4 / (d + 3.17 * s) ^ 3

theorem cube_mean {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) : (d + 3.17 * s) ^ 3 ≤ (d + 4 * s) ^ 2 * (d + 2 * s) := by
  have h1 : 0 ≤ d ^ 2 * s := by positivity
  have h2 : 0 ≤ d * s ^ 2 := by positivity
  have h3 : 0 ≤ s ^ 3 := by positivity
  nlinarith

/-- The estimate of the fraction next to the sphere. Here `m` stands for `y y' |K|²`. -/
private theorem near_frac {n c g s d k : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (hP : 0 < d + 2 * s) (hn : 0 ≤ n)
    (h1 : n * (d + 4 * s) ≤ c * d ^ 2) (hc0 : 0 ≤ c) (hc : c ≤ 0.478)
    (hg : c ^ 2 ≤ 0.156 * g * (1 - c - 0.00002)) :
    n ≤ c * (d + 2 * s) ∧
    (0.121104 * k ^ 2 + n ^ 2) / (4 * ((d + 2 * s) * (1 - c - 0.00002)))
      ≤ 0.039 * g * d ^ 4 / (d + 3.17 * s) ^ 3 + 0.06 * k ^ 2 / (d + s) := by
  have h4 : 0 < d + 4 * s := by linarith
  have h317 : 0 < d + 3.17 * s := by linarith
  have h11 : 0 < d + s := by linarith
  have hv : 0.521 ≤ 1 - c - 0.00002 := by linarith
  have hv0 : 0 < 1 - c - 0.00002 := by linarith
  have hd2 : d ^ 2 ≤ (d + 2 * s) * (d + 4 * s) := by nlinarith [mul_nonneg hs hd]
  refine ⟨?_, ?_⟩
  · have : n * (d + 4 * s) ≤ c * (d + 2 * s) * (d + 4 * s) := by
      calc n * (d + 4 * s) ≤ c * d ^ 2 := h1
        _ ≤ c * ((d + 2 * s) * (d + 4 * s)) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right this h4
  · rw [add_div, add_comm]
    refine add_le_add ?_ ?_
    · have h5 : n ^ 2 * (d + 4 * s) ^ 2 ≤ c ^ 2 * d ^ 4 := by
        have := pow_le_pow_left₀ (mul_nonneg hn h4.le) h1 2
        calc n ^ 2 * (d + 4 * s) ^ 2 = (n * (d + 4 * s)) ^ 2 := by ring
          _ ≤ (c * d ^ 2) ^ 2 := this
          _ = _ := by ring
      have h6 := cube_mean hs hd
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc n ^ 2 * (d + 3.17 * s) ^ 3 ≤ n ^ 2 * ((d + 4 * s) ^ 2 * (d + 2 * s)) := by gcongr
        _ = n ^ 2 * (d + 4 * s) ^ 2 * (d + 2 * s) := by ring
        _ ≤ c ^ 2 * d ^ 4 * (d + 2 * s) := by gcongr
        _ ≤ 0.156 * g * (1 - c - 0.00002) * d ^ 4 * (d + 2 * s) := by gcongr
        _ = _ := by ring
    · calc 0.121104 * k ^ 2 / (4 * ((d + 2 * s) * (1 - c - 0.00002)))
          ≤ 0.121104 * k ^ 2 / (4 * ((d + s) * 0.521)) := by gcongr; linarith
        _ = (0.121104 / 2.084) * k ^ 2 / (d + s) := by field_simp; ring
        _ ≤ _ := by gcongr; norm_num

theorem out_near_point {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 100) {z : ℝ × ℝ} (hz : z ∈ dSet κ) (h1 : 1 ≤ z.1)
    (h2 : z.1 ≤ z.2) (h3 : z.1 ≤ 1.1) :
    z.2 - z.1 ≤ 2.11 * κ ∧
      phi z.1 z.2 (κ ^ 2) ≤ outMaj 0.039 15.1 (z.1 - 1) (z.2 - z.1)
        + 0.06 * (κ ^ 2) ^ 2 / ((z.2 - z.1) + (z.1 - 1)) := by
  obtain ⟨A, B⟩ := z
  obtain ⟨hA, hd⟩ := hz
  simp only at *
  have hk : κ ^ 2 ≤ 0.01 * κ := by nlinarith
  have hk1 : κ ^ 2 ≤ 0.0001 := by nlinarith
  have hk0 : 0 < κ ^ 2 := by positivity
  have hs : B - A ≤ 2.11 * κ := by
    have h4 : (B - A - κ ^ 2) ^ 2 ≤ (2.098 * κ) ^ 2 := by nlinarith
    have := (abs_le.1 (abs_le_of_sq_le_sq h4 (by positivity))).2
    linarith
  refine ⟨hs, ?_⟩
  have hB1 : B ≤ 1.1211 := by linarith
  have hmaj : outMaj 0.039 15.1 (A - 1) (B - A)
      = 0.039 * (1 + 15.1 * (B - 1)) * (B - A) ^ 4 / ((B - A) + 3.17 * (A - 1)) ^ 3 := by
    unfold outMaj; congr 3; ring
  rcases (show 0 ≤ (B - A) + 2 * (A - 1) by linarith).eq_or_lt with h0 | hP
  · have hA1 : A = 1 := by linarith
    have hBe : B = 1 := by linarith
    subst hA1; subst hBe
    have hy : yOut 1 = 0 := by unfold yOut; simp
    have hS : ySgn 1 = 0 := by unfold ySgn; rw [ite_eq_right (by norm_num)]; exact hy
    have : phi 1 1 (κ ^ 2) = 0 := by
      rw [phi_eq_out le_rfl]
      have hb : bOut 1 1 (κ ^ 2) = theta0 * κ ^ 2 := by unfold bOut; rw [hS, hy]; simp
      have e : 1 + 1 - 2 - theta0 * κ ^ 2 + bOut 1 1 (κ ^ 2) = 0 := by rw [hb]; ring
      rw [e]; simp
    rw [this, hmaj]
    simp
  have hn := out_near h1 h2 hB1
  have hyy := yy_near h1 h2 hB1
  have hn0 : 0 ≤ (yOut B - yOut A) * (B * yOut B - A * yOut A) := by
    have hy0 := yOut_nonneg h1
    have hy1 := yOut_mono h1 h2
    refine mul_nonneg (by linarith) ?_
    have : A * yOut A ≤ B * yOut B := mul_le_mul h2 hy1 hy0 (by linarith)
    linarith
  have ht0 : 0 ≤ B - 1 := by linarith
  have hc0 : 0 ≤ 0.348 * (0.9645 + 1.713 * (B - 1)) ^ 2 := by positivity
  have hc1 : 0.348 * (0.9645 + 1.713 * (B - 1)) ^ 2 ≤ 0.478 := by
    have hsq : (0.9645 + 1.713 * (B - 1)) ^ 2 ≤ 1.172 ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  obtain ⟨f1, f2⟩ := near_frac (k := κ ^ 2) (s := A - 1) (d := B - A) (by linarith) (by linarith) hP hn0 hn hc0 hc1
    (out_near_poly ht0 (by linarith))
  rw [hmaj]
  refine le_trans (out_split h1 h2 hk0.le (mul_pos hP (by linarith)) ?_) f2
  have h5 : yOut A * yOut B * κ ^ 2 ≤ 0.00002 * ((B - A) + 2 * (A - 1)) := by
    calc yOut A * yOut B * κ ^ 2 ≤ 0.19 * (A - 1 + (B - 1)) * 0.0001 := by
          have : 0 ≤ 0.19 * (A - 1 + (B - 1)) := by linarith
          gcongr
      _ ≤ _ := by linarith
  linarith

/-! ### Farther out -/

/-- The increase of the square of the factor. -/
theorem y_sq_diff {A B : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    yOut B ^ 2 - yOut A ^ 2 ≤ 0.522 * (B - A) / (A * B) := by
  have hB : 1 ≤ B := hA.trans hAB
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  let G : ℝ → ℝ := fun q => 1 - 1.821 * q ^ 2 + 0.2855 * q ^ 3 + 0.82226025 * q ^ 4 - 0.28676025 * q ^ 5 + 1.5 * q
  have hG : ∀ q, HasDerivAt G (1.5 - 3.642 * q + 0.8565 * q ^ 2 + 3.289041 * q ^ 3 - 1.43380125 * q ^ 4) q := by
    intro q
    have e2 := (hasDerivAt_pow 2 q).const_mul 1.821
    have e3 := (hasDerivAt_pow 3 q).const_mul 0.2855
    have e4 := (hasDerivAt_pow 4 q).const_mul 0.82226025
    have e5 := (hasDerivAt_pow 5 q).const_mul 0.28676025
    have e1 := (hasDerivAt_id q).const_mul 1.5
    refine HasDerivAt.congr_deriv (((((e2.const_sub 1).add e3).add e4).sub e5).add e1) ?_
    push_cast
    ring
  have hmono : MonotoneOn G (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun q _ => (hG q).continuousAt.continuousWithinAt)
      (fun q _ => (hG q).differentiableAt.differentiableWithinAt) fun q hq => ?_
    rw [interior_Icc] at hq
    rw [(hG q).deriv]
    have h0 : 0 ≤ q := hq.1.le
    have h1 : 0 ≤ 1 - q := by linarith [hq.2]
    have b : ∀ i j : ℕ, 0 ≤ q ^ i * (1 - q) ^ j := fun i j => by positivity
    linarith [b 0 8, b 1 7, b 2 6, b 3 5, b 4 4, b 5 3, b 6 2, b 7 1, b 8 0]
  have hi1 : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA
  have hi2 : B⁻¹ ≤ A⁻¹ := inv_anti₀ hA0 hAB
  have h := hmono (a := B⁻¹) (b := A⁻¹) ⟨by positivity, hi2.trans hi1⟩ ⟨by positivity, hi1⟩ hi2
  have e : 0.522 * (B - A) / (A * B) = 0.522 * (A⁻¹ - B⁻¹) := by field_simp
  have hth : theta0 = 0.348 := rfl
  rw [yOut_sq hA, yOut_sq hB, e, hth]
  simp only [G] at h
  linarith

private theorem mid_alg {A s B d y y' : ℝ} (hs : 0 < s) (hAs : A = 1 + s) (hB : B = A + d) (hd : 0 ≤ d) (hy : 0 ≤ y)
    (hy' : y ≤ y') (h1 : y' ^ 2 - y ^ 2 ≤ 0.522 * d / (A * B)) (h2 : 0.3228 * s / A ≤ y ^ 2) :
    (y' - y) * (B * y' - A * y) ≤ 0.261 * d ^ 2 / (B * s) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  obtain ⟨e, he⟩ : ∃ e, e = 0.522 * d / (A * B) := ⟨_, rfl⟩
  rw [← he] at h1
  have hD : 0 ≤ y' - y := by linarith
  have h3 : 2 * y * (y' - y) ≤ e := by nlinarith [sq_nonneg (y' - y)]
  have h4 : 4 * y ^ 2 * (y' - y) ^ 2 ≤ e ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h3 2
    calc 4 * y ^ 2 * (y' - y) ^ 2 = (2 * y * (y' - y)) ^ 2 := by ring
      _ ≤ _ := this
  have h5 : (y' - y) ^ 2 * (1.2912 * s) ≤ e ^ 2 * A := by
    have h6 : 0.3228 * s ≤ y ^ 2 * A := by rwa [div_le_iff₀ hA0] at h2
    calc (y' - y) ^ 2 * (1.2912 * s) = 4 * (y' - y) ^ 2 * (0.3228 * s) := by ring
      _ ≤ 4 * (y' - y) ^ 2 * (y ^ 2 * A) := by gcongr
      _ = 4 * y ^ 2 * (y' - y) ^ 2 * A := by ring
      _ ≤ _ := by gcongr
  have h6 : (y' - y) ^ 2 ≤ e ^ 2 * A / (1.2912 * s) := by rwa [le_div_iff₀ (by positivity)]
  calc (y' - y) * (B * y' - A * y) = B * (y' - y) ^ 2 + d * (2 * y * (y' - y)) / 2 := by rw [hB]; ring
    _ ≤ B * (e ^ 2 * A / (1.2912 * s)) + d * e / 2 := by gcongr
    _ = d ^ 2 / (A * B * s) * (0.522 ^ 2 / 1.2912 + 0.261 * s) := by rw [he]; field_simp; ring
    _ ≤ d ^ 2 / (A * B * s) * (0.261 * A) := by
        have : 0.522 ^ 2 / 1.2912 + 0.261 * s ≤ 0.261 * A := by rw [hAs]; norm_num; linarith
        gcongr
    _ = _ := by field_simp

theorem out_mid {A B : ℝ} (hA : 1 < A) (hAB : A ≤ B) :
    (yOut B - yOut A) * (B * yOut B - A * yOut A) ≤ 0.261 * (B - A) ^ 2 / (B * (A - 1)) := by
  have hA0 : 0 < A := by linarith
  refine mid_alg (by linarith) (by ring) (by ring) (by linarith) (yOut_nonneg hA.le) (yOut_mono hA.le hAB)
    (y_sq_diff hA.le hAB) ?_
  rw [yOut_sq_eq hA.le]
  obtain ⟨q, hq⟩ : ∃ q, q = 1 / A := ⟨_, rfl⟩
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hA0]; exact hA.le
  have hq0 : 0 < q := by rw [hq]; positivity
  have e1 : 1 + 1 / (2 * A) - 0.5355 / A ^ 2 = 1 + q / 2 - 0.5355 * q ^ 2 := by rw [hq]; field_simp
  have e2 : 0.3228 * (A - 1) / A = 0.3228 * (1 - 1 / A) := by field_simp
  rw [e1, e2, ← hq]
  have z1 : 0.9645 ≤ 1 + q / 2 - 0.5355 * q ^ 2 := by nlinarith
  have z3 : 0.93026 ≤ (1 + q / 2 - 0.5355 * q ^ 2) ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left z3 (by linarith : 0 ≤ 1 - q)
  linarith

theorem out_mid_point {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 100) {z : ℝ × ℝ} (hz : z ∈ dSet κ) (h1 : 1.1 ≤ z.1)
    (h2 : z.1 ≤ z.2) :
    phi z.1 z.2 (κ ^ 2) ≤ (κ ^ 2) ^ 2 * (0.0153 / (z.1 - 1) + 0.141 / (z.1 - 1) ^ 3) := by
  obtain ⟨A, B⟩ := z
  obtain ⟨hA, hd⟩ := hz
  simp only at *
  have hk0 : 0 < κ ^ 2 := by positivity
  have hk1 : κ ^ 2 ≤ 0.0001 := by nlinarith
  have hA1 : 1 ≤ A := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hn := out_mid (by linarith : 1 < A) h2
  have hy0 := yOut_nonneg hA1
  have hy1 := yOut_mono hA1 h2
  have hn0 : 0 ≤ (yOut B - yOut A) * (B * yOut B - A * yOut A) := by
    refine mul_nonneg (by linarith) ?_
    have : A * yOut A ≤ B * yOut B := mul_le_mul h2 hy1 hy0 (by linarith)
    linarith
  have hyy : yOut A * yOut B ≤ 0.348 := by
    calc yOut A * yOut B ≤ √theta0 * √theta0 :=
          mul_le_mul (hy1.trans (yOut_le hB1)) (yOut_le hB1) (hy0.trans hy1) (Real.sqrt_nonneg _)
      _ = 0.348 := by rw [← sqrt_theta0.1]; ring
  have hsplit := fun V => out_split (k := κ ^ 2) (V := V) hA1 h2 hk0.le
  generalize (yOut B - yOut A) * (B * yOut B - A * yOut A) = n at *
  generalize yOut A * yOut B = m at *
  obtain ⟨s, hs⟩ : ∃ s, s = A - 1 := ⟨_, rfl⟩
  have hs1 : 0.1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hd2 : (B - A) ^ 2 ≤ 4.0501 * κ ^ 2 * A := by
    have h3 : (B - A) ^ 2 ≤ 1.01 * (B - A - κ ^ 2) ^ 2 + 101 * (κ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (0.1 * (B - A - κ ^ 2) - 10 * κ ^ 2)]
    have h4 : 101 * (κ ^ 2) ^ 2 ≤ 0.0101 * κ ^ 2 * A := by
      calc 101 * (κ ^ 2) ^ 2 = 101 * κ ^ 2 * κ ^ 2 := by ring
        _ ≤ 101 * κ ^ 2 * 0.0001 := by gcongr
        _ = 0.0101 * κ ^ 2 * 1 := by ring
        _ ≤ _ := by gcongr
    linarith
  have hn1 : n ≤ 1.0571 * κ ^ 2 / s := by
    refine hn.trans ?_
    rw [← hs, div_le_div_iff₀ (by positivity) hs0]
    have h3 : κ ^ 2 * A ≤ κ ^ 2 * B := by gcongr
    have h5 : 0 ≤ κ ^ 2 * A := by positivity
    have h4 : 0.261 * (B - A) ^ 2 ≤ 1.0571 * κ ^ 2 * B := by linarith
    calc 0.261 * (B - A) ^ 2 * s ≤ 1.0571 * κ ^ 2 * B * s := by gcongr
      _ = _ := by ring
  have hn2 : n ≤ 0.0011 := by
    refine hn1.trans ?_
    rw [div_le_iff₀ hs0]
    linarith
  have hm : m * κ ^ 2 ≤ 0.0001 := by nlinarith
  refine (hsplit (1.985 * s) (by positivity) (by rw [hs]; linarith)).trans ?_
  have hn3 : n ^ 2 ≤ 1.1175 * (κ ^ 2) ^ 2 / s ^ 2 := by
    calc n ^ 2 ≤ (1.0571 * κ ^ 2 / s) ^ 2 := pow_le_pow_left₀ hn0 hn1 2
      _ = 1.11746041 * (κ ^ 2) ^ 2 / s ^ 2 := by rw [div_pow, mul_pow]; norm_num
      _ ≤ _ := by gcongr; norm_num
  rw [← hs]
  calc (0.121104 * (κ ^ 2) ^ 2 + n ^ 2) / (4 * (1.985 * s))
      ≤ (0.121104 * (κ ^ 2) ^ 2 + 1.1175 * (κ ^ 2) ^ 2 / s ^ 2) / (4 * (1.985 * s)) := by gcongr
    _ = (κ ^ 2) ^ 2 * ((0.121104 / 7.94) / s + (1.1175 / 7.94) / s ^ 3) := by field_simp; ring
    _ ≤ _ := by gcongr <;> norm_num

/-! ### The integrals -/

/-- The inner integral of the majorant. -/
theorem outMaj_inner {C μ a d : ℝ} (hC : 0 ≤ C) (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hd : 0 < d) :
    ∫⁻ s in Ioo 0 a, ENNReal.ofReal (outMaj C μ s d)
      ≤ ENNReal.ofReal (C * (0.1578 * d ^ 2 + μ * (0.2076 * d ^ 3))) := by
  have hpos : ∀ s : ℝ, 0 ≤ s → 0 < d + 3.17 * s := fun s hs => by linarith
  rw [lint_ftc (F := fun s => C * (μ * d ^ 3 / 2 * (s ^ 2 / (d + 3.17 * s) ^ 2)
    - (1 + μ * d) * d ^ 4 / 6.34 * (1 / (d + 3.17 * s) ^ 2))) ha ?_ ?_ ?_]
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 : a ^ 2 / (d + 3.17 * a) ^ 2 ≤ 1 / 3.17 ^ 2 := by
      rw [div_le_div_iff₀ (by have := hpos a ha; positivity) (by norm_num)]
      nlinarith [mul_nonneg ha hd.le]
    have h2 : 0 ≤ 1 / (d + 3.17 * a) ^ 2 := by positivity
    have h3 : μ * d ^ 3 / 2 * (a ^ 2 / (d + 3.17 * a) ^ 2) ≤ μ * d ^ 3 / 2 * (1 / 3.17 ^ 2) := by gcongr
    have h4 : 0 ≤ (1 + μ * d) * d ^ 4 / 6.34 * (1 / (d + 3.17 * a) ^ 2) := by positivity
    have h5 : (1 + μ * d) * d ^ 4 / 6.34 * (1 / (d + 3.17 * 0) ^ 2) = (d ^ 2 + μ * d ^ 3) / 6.34 := by
      field_simp; ring
    have h6 : 0 ≤ μ * d ^ 3 := by positivity
    have h7 : 0 ≤ d ^ 2 := by positivity
    rw [h5, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hC
    norm_num at *
    linarith
  · refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub (ContinuousOn.mul continuousOn_const
      (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)) (ContinuousOn.mul continuousOn_const
      (ContinuousOn.div (by fun_prop) (by fun_prop) ?_))) <;>
    · intro s hs
      have := hpos s hs.1
      positivity
  · intro s hs
    have h0 := hpos s hs.1.le
    have e0 : HasDerivAt (fun s : ℝ => d + 3.17 * s) 3.17 s := by
      simpa using ((hasDerivAt_id s).const_mul 3.17).const_add d
    have e1 := ((hasDerivAt_pow 2 s).div (e0.pow 2) (pow_ne_zero 2 h0.ne')).const_mul (μ * d ^ 3 / 2)
    have e2 := (((hasDerivAt_const s (1 : ℝ)).div (e0.pow 2) (pow_ne_zero 2 h0.ne')).const_mul
      ((1 + μ * d) * d ^ 4 / 6.34))
    refine HasDerivAt.congr_deriv ((e1.sub e2).const_mul C) ?_
    unfold outMaj
    simp only [Pi.pow_apply]
    push_cast
    field_simp
    ring
  · intro s hs
    have h0 := hpos s hs.1.le
    have := hs.1
    unfold outMaj
    positivity

theorem outMaj_integral {C μ a D : ℝ} (hC : 0 ≤ C) (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hD : 0 ≤ D) :
    ∫⁻ d in Ioo 0 D, ∫⁻ s in Ioo 0 a, ENNReal.ofReal (outMaj C μ s d)
      ≤ ENNReal.ofReal (C * (0.0526 * D ^ 3 + μ * (0.0519 * D ^ 4))) := by
  refine (setLIntegral_mono' measurableSet_Ioo fun d hd => outMaj_inner hC hμ ha hd.1).trans (le_of_eq ?_)
  rw [lint_ftc (F := fun d => C * (0.0526 * d ^ 3 + μ * (0.0519 * d ^ 4))) hD (by fun_prop) ?_ ?_]
  · congr 1; ring
  · intro d _
    have e1 := (hasDerivAt_pow 3 d).const_mul 0.0526
    have e2 := ((hasDerivAt_pow 4 d).const_mul 0.0519).const_mul μ
    refine HasDerivAt.congr_deriv ((e1.add e2).const_mul C) ?_
    push_cast
    ring
  · intro d hd
    have := hd.1
    positivity

theorem inv_integral {c a D : ℝ} (hc : 0 ≤ c) (ha0 : 0 ≤ a) (ha : a ≤ 1) (hD0 : 0 ≤ D) (hD : D ≤ 0.0211) :
    ∫⁻ d in Ioo 0 D, ∫⁻ s in Ioo 0 a, ENNReal.ofReal (c / (d + s)) ≤ ENNReal.ofReal (0.3 * c) := by
  have hin : ∀ d ∈ Ioo 0 D, ∫⁻ s in Ioo 0 a, ENNReal.ofReal (c / (d + s)) ≤ ENNReal.ofReal (c / √d) := by
    intro d hd
    have hd0 : 0 < d := hd.1
    have hr : 0 < √d := Real.sqrt_pos.2 hd0
    have hr2 : √d ^ 2 = d := Real.sq_sqrt hd0.le
    refine (setLIntegral_mono' (g := fun s => ENNReal.ofReal (c / √d * (1 / (2 * √s)))) measurableSet_Ioo
      fun s hs => ENNReal.ofReal_le_ofReal ?_).trans ?_
    · have hs0 : 0 < s := hs.1
      have hq : 0 < √s := Real.sqrt_pos.2 hs0
      have hq2 : √s ^ 2 = s := Real.sq_sqrt hs0.le
      have h1 : 2 * √d * √s ≤ d + s := by nlinarith [sq_nonneg (√d - √s)]
      calc c / (d + s) ≤ c / (2 * √d * √s) := by gcongr
        _ = _ := by field_simp
    · rw [lint_ftc (F := fun s => c / √d * √s) ha0 (by fun_prop) ?_ ?_]
      · refine ENNReal.ofReal_le_ofReal ?_
        have h1 : √a ≤ 1 := Real.sqrt_le_one.2 ha
        have h2 : 0 ≤ c / √d := by positivity
        rw [Real.sqrt_zero]
        nlinarith
      · intro s hs
        exact (Real.hasDerivAt_sqrt hs.1.ne').const_mul (c / √d)
      · intro s hs
        have := hs.1
        positivity
  refine (setLIntegral_mono' measurableSet_Ioo hin).trans ?_
  rw [lint_ftc (F := fun d => 2 * c * √d) hD0 (by fun_prop) ?_ ?_]
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 : √D ≤ 0.15 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    rw [Real.sqrt_zero]
    nlinarith
  · intro d hd
    refine HasDerivAt.congr_deriv ((Real.hasDerivAt_sqrt hd.1.ne').const_mul (2 * c)) ?_
    have : 0 < √d := Real.sqrt_pos.2 hd.1
    field_simp
  · intro d hd
    have := hd.1
    positivity

/-- The iterated integral of a sum. -/
theorem iter_add {f g : ℝ → ℝ → ℝ} (hf : Measurable fun p : ℝ × ℝ => f p.1 p.2) {a D : ℝ} :
    ∫⁻ d in Ioo 0 D, ∫⁻ s in Ioo 0 a, ENNReal.ofReal (f s d + g s d)
      ≤ (∫⁻ d in Ioo 0 D, ∫⁻ s in Ioo 0 a, ENNReal.ofReal (f s d))
        + ∫⁻ d in Ioo 0 D, ∫⁻ s in Ioo 0 a, ENNReal.ofReal (g s d) := by
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (f p.1 p.2) := hf.ennreal_ofReal
  rw [← lintegral_add_left hm.lintegral_prod_left']
  refine lintegral_mono fun d => ?_
  have hd : Measurable fun s : ℝ => ENNReal.ofReal (f s d) := hm.comp (measurable_id.prodMk measurable_const)
  calc ∫⁻ s in Ioo 0 a, ENNReal.ofReal (f s d + g s d)
      ≤ ∫⁻ s in Ioo 0 a, (ENNReal.ofReal (f s d) + ENNReal.ofReal (g s d)) :=
        lintegral_mono fun s => ENNReal.ofReal_add_le
    _ = _ := lintegral_add_left hd _

/-- The part next to the sphere. -/
theorem out_near_half {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 100) :
    ∫⁻ z in dSet κ ∩ {z | z.1 ≤ z.2} ∩ {z | z.1 ∈ Icc 1 1.1}, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2))
      ≤ ENNReal.ofReal (0.0256 * κ ^ 3) := by
  have hm : Measurable fun p : ℝ × ℝ => outMaj 0.039 15.1 p.1 p.2 := by unfold outMaj; fun_prop
  refine (region_out ((measurableSet_half κ).inter (measurable_fst measurableSet_Icc)) (a := 0.1) (D := 2.11 * κ)
    (Q := fun s d => outMaj 0.039 15.1 s d + 0.06 * (κ ^ 2) ^ 2 / (d + s)) (hm.add (by fun_prop))
    fun z hz => ?_).trans ?_
  · obtain ⟨h1, h2⟩ := out_near_point hκ0 hκ hz.1.1 hz.2.1 hz.1.2 hz.2.2
    have h3 := hz.1.2
    exact ⟨by linarith [hz.2.1], by linarith [hz.2.2], by linarith [show z.1 ≤ z.2 from h3], h1, h2⟩
  · refine (iter_add hm).trans ((add_le_add (outMaj_integral (by norm_num) (by norm_num) (by norm_num) (by positivity))
      (inv_integral (by positivity) (by norm_num) (by norm_num) (by positivity) (by linarith))).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : 0 < κ ^ 3 := by positivity
    have h3 : κ ^ 3 * κ ≤ κ ^ 3 * (1 / 100) := by gcongr
    have e : 0.039 * (0.0526 * (2.11 * κ) ^ 3 + 15.1 * (0.0519 * (2.11 * κ) ^ 4)) + 0.3 * (0.06 * (κ ^ 2) ^ 2)
        = (0.039 * 0.0526 * 2.11 ^ 3) * κ ^ 3 + (0.039 * 15.1 * 0.0519 * 2.11 ^ 4 + 0.018) * (κ ^ 3 * κ) := by ring
    rw [e]
    norm_num at *
    linarith

/-- The part `1.1 ≤ A ≤ 1 / |K|`. -/
theorem out_mid_half {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 100) :
    ∫⁻ z in dSet κ ∩ {z | z.1 ≤ z.2} ∩ {z | z.1 ∈ Icc 1.1 κ⁻¹}, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2))
      ≤ ENNReal.ofReal (0.0045 * κ ^ 3) := by
  have hi : (1.1 : ℝ) ≤ κ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hκ0]; norm_num; linarith
  refine (region_band hκ0 ((measurableSet_half κ).inter (measurable_fst measurableSet_Icc)) (fun z hz => hz.1.1)
    (g := fun _ => 0) (h := fun x => (κ ^ 2) ^ 2 * (0.0153 / (x - 1) + 0.141 / (x - 1) ^ 3)) (by fun_prop) (by fun_prop)
    (a := 1.1) (b := κ⁻¹) (by norm_num) (fun _ _ => le_rfl) (fun x hx => ?_) fun z hz => ?_).trans ?_
  · have : 0 < x - 1 := by linarith [hx.1]
    positivity
  · refine ⟨hz.2.1, hz.2.2, ?_⟩
    rw [zero_mul, zero_add]
    exact out_mid_point hκ0 hκ hz.1.1 hz.2.1 hz.1.2
  have hbd : ∀ x ∈ Ioo 1.1 κ⁻¹, 0 * (16 / 3 * κ ^ 3 * (x * √x))
      + (κ ^ 2) ^ 2 * (0.0153 / (x - 1) + 0.141 / (x - 1) ^ 3) * (4 * κ * √x)
        ≤ 4 * κ ^ 5 * (0.141 / (x - 1) ^ 3 + 0.0858 / (x - 1) ^ 2 + 0.0115) := by
    intro x hx
    have hs : 0 < x - 1 := by linarith [hx.1]
    have hx0 : 0 < x := by linarith
    have hr : √x ≤ 1 + (x - 1) / 2 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    obtain ⟨i, hi⟩ : ∃ i, i = 1 / (x - 1) := ⟨_, rfl⟩
    have hi1 : i * (x - 1) = 1 := by rw [hi]; field_simp
    have hi0 : 0 < i := by rw [hi]; positivity
    have e1 : 0.0153 / (x - 1) + 0.141 / (x - 1) ^ 3 = 0.0153 * i + 0.141 * i ^ 3 := by rw [hi]; field_simp
    have e2 : 0.141 / (x - 1) ^ 3 + 0.0858 / (x - 1) ^ 2 + 0.0115 = 0.141 * i ^ 3 + 0.0858 * i ^ 2 + 0.0115 := by
      rw [hi]; field_simp
    rw [e1, e2]
    calc 0 * (16 / 3 * κ ^ 3 * (x * √x)) + (κ ^ 2) ^ 2 * (0.0153 * i + 0.141 * i ^ 3) * (4 * κ * √x)
        ≤ 0 * (16 / 3 * κ ^ 3 * (x * √x))
            + (κ ^ 2) ^ 2 * (0.0153 * i + 0.141 * i ^ 3) * (4 * κ * (1 + (x - 1) / 2)) := by
          gcongr
      _ = 4 * κ ^ 5 * ((0.0153 * i + 0.141 * i ^ 3) * (1 + (x - 1) / 2)) := by ring
      _ = 4 * κ ^ 5 * (0.141 * i ^ 3 + 0.0705 * i ^ 2 + 0.0153 * i + 0.00765) := by
          congr 1
          linear_combination (0.00765 + 0.0705 * i ^ 2) * hi1
      _ ≤ _ := by
          have : i ≤ i ^ 2 + 0.25 := by nlinarith [sq_nonneg (i - 0.5)]
          have h5 : 0 < 4 * κ ^ 5 := by positivity
          refine mul_le_mul_of_nonneg_left ?_ h5.le
          linarith
  refine (setLIntegral_mono' measurableSet_Ioo fun x hx => ENNReal.ofReal_le_ofReal (hbd x hx)).trans ?_
  have hne : ∀ x ∈ Icc 1.1 κ⁻¹, x - 1 ≠ 0 := fun x hx => by linarith [hx.1]
  rw [lint_ftc (F := fun x => 4 * κ ^ 5 * (0.0115 * x - 0.0705 * (1 / (x - 1) ^ 2) - 0.0858 * (1 / (x - 1)))) hi ?_ ?_ ?_]
  · refine ENNReal.ofReal_le_ofReal ?_
    have hs : 0 < κ⁻¹ - 1 := by linarith
    have h1 : 0 ≤ 1 / (κ⁻¹ - 1) ^ 2 := by positivity
    have h2 : 0 ≤ 1 / (κ⁻¹ - 1) := by positivity
    have h3 : 0 < κ ^ 5 := by positivity
    calc _ = 4 * κ ^ 5 * (0.0115 * κ⁻¹ - 0.0705 * (1 / (κ⁻¹ - 1) ^ 2) - 0.0858 * (1 / (κ⁻¹ - 1)) + 7.908 - 0.01265) := by
          norm_num; ring
      _ ≤ 4 * κ ^ 5 * (0.0115 * κ⁻¹ + 7.908) := by gcongr; linarith
      _ = κ ^ 3 * (0.046 * κ + 31.632 * κ ^ 2) := by field_simp; ring
      _ ≤ κ ^ 3 * 0.0045 := by gcongr; nlinarith
      _ = _ := by ring
  · refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub (ContinuousOn.sub (by fun_prop)
      (ContinuousOn.mul continuousOn_const (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)))
      (ContinuousOn.mul continuousOn_const (ContinuousOn.div (by fun_prop) (by fun_prop) hne)))
    exact fun x hx => pow_ne_zero 2 (hne x hx)
  · intro x hx
    have hs : x - 1 ≠ 0 := hne x (Ioo_subset_Icc_self hx)
    have e0 : HasDerivAt (fun x : ℝ => x - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have e1 := (hasDerivAt_id x).const_mul 0.0115
    have e2 := ((hasDerivAt_const x (1 : ℝ)).div (e0.pow 2) (pow_ne_zero 2 hs)).const_mul 0.0705
    have e3 := ((hasDerivAt_const x (1 : ℝ)).div e0 hs).const_mul 0.0858
    refine HasDerivAt.congr_deriv (((e1.sub e2).sub e3).const_mul (4 * κ ^ 5)) ?_
    simp only [Pi.pow_apply]
    push_cast
    field_simp
    ring
  · intro x hx
    have : 0 < x - 1 := by linarith [hx.1]
    positivity

/-- The part `A ≥ 1 / |K|`. -/
theorem out_far_half {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 100) :
    ∫⁻ z in dSet κ ∩ {z | κ⁻¹ ≤ z.1 ∧ z.1 ≤ z.2}, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2))
      ≤ ENNReal.ofReal (0.0001 * κ ^ 3) := by
  have hi : (100 : ℝ) ≤ κ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hκ0]; norm_num; linarith
  obtain ⟨R, hR⟩ : ∃ R, R = √κ⁻¹ := ⟨_, rfl⟩
  have hR2 : R ^ 2 = κ⁻¹ := by rw [hR]; exact Real.sq_sqrt (by positivity)
  have hR10 : 10 ≤ R := by rw [hR]; exact Real.le_sqrt_of_sq_le (by linarith)
  have hR0 : 0 < R := by linarith
  have hk1 : κ ^ 2 ≤ 0.0001 := by nlinarith
  have hR2κ : R ^ 2 * κ = 1 := by rw [hR2]; field_simp
  have hR3 : 1 / R ^ 3 ≤ 0.1 * κ := by
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = 0.1 * 10 * (R ^ 2 * κ) := by rw [hR2κ]; norm_num
      _ ≤ 0.1 * R * (R ^ 2 * κ) := by gcongr
      _ = _ := by ring
  have hR4 : κ / (2 * R ^ 4) ≤ 0.01 * κ := by
    rw [div_le_iff₀ (by positivity)]
    have : (10 : ℝ) ^ 4 ≤ R ^ 4 := by gcongr
    nlinarith
  have hw : 1.822 / R ^ 3 ≤ 0.2 * κ := by
    have : 1.822 / R ^ 3 = 1.822 * (1 / R ^ 3) := by ring
    rw [this]; linarith
  have hw0 : 0 ≤ 1.822 / R ^ 3 := by positivity
  have h2R : 2 / R ^ 3 ≤ 0.2 * κ := by
    have : 2 / R ^ 3 = 2 * (1 / R ^ 3) := by ring
    rw [this]; linarith
  have hth : theta0 = 0.348 := rfl
  have hV : κ⁻¹ ≤ 2 * R ^ 2 - 2 - theta0 * κ ^ 2 - theta0 * (1.822 / R ^ 3 * (2 * κ + 1.822 / R ^ 3)) := by
    have h1 : 1.822 / R ^ 3 * (2 * κ + 1.822 / R ^ 3) ≤ 0.2 * κ * (2 * κ + 0.2 * κ) := by gcongr
    have h2 : 0.2 * κ * (2 * κ + 0.2 * κ) = 0.44 * κ ^ 2 := by ring
    rw [hth, hR2]
    linarith
  have := tail_bound κ R hκ0 (by linarith) (lt_of_lt_of_le (by positivity) hV)
  rw [hR2] at this
  refine this.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← hR2]
  calc _ ≤ theta0 ^ 2 * (2 * κ + 0.2 * κ) ^ 2 * 3.32 * κ * (0.2 * κ + 0.01 * κ) / (4 * κ⁻¹) := by
        have : 0 ≤ theta0 := by rw [hth]; norm_num
        gcongr
    _ = κ ^ 3 * ((0.348 ^ 2 * 2.2 ^ 2 * 3.32 * 0.21 / 4) * κ ^ 2) := by rw [hth]; field_simp; ring
    _ ≤ κ ^ 3 * 0.0001 := by
        gcongr
        norm_num at *
        linarith
    _ = _ := by ring

end HubbardFerro.Cert3D
