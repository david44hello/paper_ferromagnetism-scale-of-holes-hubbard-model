-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.SmallPoint

/-! # Small `|K|` in two dimensions: both points outside -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

/-- The numerator for two points outside. -/
private theorem nF_out {A B k : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    nF theta1 A B k = 0.13375 * (k * ((A ^ 2 + B ^ 2 - 1) / (A * B) ^ 2)
      - (B - A) ^ 2 * ((A + B) * (1 + 1 / (A * B))) / (A * B) ^ 2) := by
  have hA0 : A ≠ 0 := by positivity
  have hB0 : B ≠ 0 := by positivity
  unfold nF fF gF iF
  rw [hh_of_le hA, hh_of_le hB, max_eq_left (by linarith), max_eq_left (by linarith)]
  norm_num [theta1]
  field_simp
  ring

private theorem out_x {S t P x : ℝ} (hS1 : 1 ≤ S) (ht3 : t ^ 2 ≤ 0.01 * S) (hP3 : 0.9801 * S ^ 4 ≤ P ^ 2)
    (hx : x = ((S - t) ^ 2 + (S + t) ^ 2 - 1) / P ^ 2) : 0 ≤ x ∧ x ≤ 2.0612 / S ^ 2 := by
  have hS0 : 0 < S := by linarith
  have hS2 : S ≤ S ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hS0.le hS1
  have hP0 : 0 < P ^ 2 := lt_of_lt_of_le (by positivity) hP3
  have e : (S - t) ^ 2 + (S + t) ^ 2 - 1 = 2 * S ^ 2 + 2 * t ^ 2 - 1 := by ring
  rw [e] at hx
  constructor
  · rw [hx]; exact div_nonneg (by linarith [sq_nonneg t]) hP0.le
  · rw [hx, div_le_div_iff₀ hP0 (by positivity)]
    calc (2 * S ^ 2 + 2 * t ^ 2 - 1) * S ^ 2 ≤ 2.02 * S ^ 2 * S ^ 2 := by gcongr; linarith
      _ = 2.02 * S ^ 4 := by ring
      _ ≤ 2.0612 * 0.9801 * S ^ 4 := by gcongr; norm_num
      _ = 2.0612 * (0.9801 * S ^ 4) := by ring
      _ ≤ _ := by gcongr

private theorem out_y {S c r P y : ℝ} (hS1 : 1 ≤ S) (hrS : r ^ 2 ≤ S) (hP1 : 1 ≤ P) (hP3 : 0.9801 * S ^ 4 ≤ P ^ 2)
    (hy : y = 8 * (c ^ 2 * r ^ 2) * (S * (1 + 1 / P)) / P ^ 2) : 0 ≤ y ∧ y ≤ 16.326 * c ^ 2 / S ^ 2 := by
  have hS0 : 0 < S := by linarith
  have hP0 : 0 < P := by linarith
  have h1 : 1 / P ≤ 1 := by rw [div_le_one hP0]; exact hP1
  constructor
  · rw [hy]; positivity
  · rw [hy, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 8 * (c ^ 2 * r ^ 2) * (S * (1 + 1 / P)) * S ^ 2 ≤ 8 * (c ^ 2 * S) * (S * (1 + 1)) * S ^ 2 := by gcongr
      _ = 16 * (c ^ 2 * S ^ 4) := by ring
      _ ≤ 16.326 * 0.9801 * (c ^ 2 * S ^ 4) := by gcongr; norm_num
      _ = 16.326 * c ^ 2 * (0.9801 * S ^ 4) := by ring
      _ ≤ _ := by gcongr

private theorem out_sq {k c S x y : ℝ} (hS : 0 < S) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx1 : x ≤ 2.0612 / S ^ 2)
    (hy1 : y ≤ 16.326 * c ^ 2 / S ^ 2) :
    (0.13375 * k ^ 2 * (x - y)) ^ 2 ≤ k ^ 4 * (0.07601 + 4.7683 * c ^ 4) / S ^ 4 := by
  have h1 : x ^ 2 ≤ (2.0612 / S ^ 2) ^ 2 := pow_le_pow_left₀ hx0 hx1 2
  have h2 : y ^ 2 ≤ (16.326 * c ^ 2 / S ^ 2) ^ 2 := pow_le_pow_left₀ hy0 hy1 2
  have h3 : 0 ≤ x * y := mul_nonneg hx0 hy0
  calc (0.13375 * k ^ 2 * (x - y)) ^ 2 = 0.0178890625 * k ^ 4 * (x ^ 2 + y ^ 2 - 2 * (x * y)) := by ring
    _ ≤ 0.0178890625 * k ^ 4 * ((2.0612 / S ^ 2) ^ 2 + (16.326 * c ^ 2 / S ^ 2) ^ 2) := by
        gcongr; linarith
    _ = k ^ 4 * (0.0178890625 * 2.0612 ^ 2 + 0.0178890625 * 16.326 ^ 2 * c ^ 4) / S ^ 4 := by
        field_simp
    _ ≤ _ := by gcongr <;> norm_num

private theorem out_D {S t k : ℝ} (ht0 : 0 ≤ t) (hA1 : 1 ≤ S - t) (hk : k ≤ 1) :
    0.7318 * (S - 1) ≤ 2 * dF theta1 (S - t) (S + t) k := by
  have hθ : 0 ≤ theta1 := by norm_num [theta1]
  have g1 := gF_le hθ (S - t)
  have g2 := gF_le hθ (S + t)
  rw [max_eq_right (by linarith)] at g1 g2
  have g3 : 0 ≤ iF theta1 (S - t) (S + t) k := by
    unfold iF
    have : 0 ≤ (S - t + (S + t) - k) / 2 := by linarith
    have h1 := hh_nonneg (S - t)
    have h2 := hh_nonneg (S + t)
    positivity
  have h3 : 16 / 27 * theta1 ≤ 0.31705 := by norm_num [theta1]
  have h4 : 0 ≤ S - t - 1 := by linarith
  have h5 : 0 ≤ S + t - 1 := by linarith
  have g1' : gF theta1 (S - t) ≤ 0.31705 * (S - t - 1) := g1.trans (mul_le_mul_of_nonneg_right h3 h4)
  have g2' : gF theta1 (S + t) ≤ 0.31705 * (S + t - 1) := g2.trans (mul_le_mul_of_nonneg_right h3 h5)
  unfold dF
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  linarith

/-- Both points outside, with `E = r² + |K|²/4 - 1`. -/
theorem small_out {k c r E : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ 1 / 10) (hc0 : 0 ≤ c) (hc : c ≤ 1) (hE : 0 < E)
    (hr : r ^ 2 = 1 - k ^ 2 / 4 + E) (hr0 : 0 ≤ r) (hA : k * c * r ≤ E) :
    -((0.1039 + 6.516 * c ^ 4) * k ^ 4 / (E * (1 + E) ^ 4))
      ≤ q4 theta1 (1 + E - k * c * r) (1 + E + k * c * r) (k ^ 2) := by
  have hc2 : c ^ 2 ≤ 1 := pow_le_one₀ hc0 hc
  have hk2 : k ^ 2 ≤ 0.01 := (pow_le_pow_left₀ hk0 hk 2).trans (by norm_num)
  have hrS : r ^ 2 ≤ 1 + E := by linarith [sq_nonneg k]
  have ht0 : 0 ≤ k * c * r := by positivity
  have ht2 : (k * c * r) ^ 2 = k ^ 2 * (c ^ 2 * r ^ 2) := by ring
  have hcr : c ^ 2 * r ^ 2 ≤ 1 + E := (mul_le_of_le_one_left (sq_nonneg r) hc2).trans hrS
  have ht3 : (k * c * r) ^ 2 ≤ 0.01 * (1 + E) := by
    rw [ht2]; exact mul_le_mul hk2 hcr (by positivity) (by norm_num)
  have hE' : E = 1 + E - 1 := by ring
  have hA1 : 1 ≤ 1 + E - k * c * r := by linarith
  have hS1 : 1 ≤ 1 + E := by linarith
  have key : (0.1039 + 6.516 * c ^ 4) * k ^ 4 / (E * (1 + E) ^ 4)
      = (0.1039 + 6.516 * c ^ 4) * k ^ 4 / ((1 + E - 1) * (1 + E) ^ 4) := by rw [← hE']
  rw [key]
  have hE1 : 0 < 1 + E - 1 := by linarith
  clear key hE' hr hA hE
  generalize k * c * r = t at *
  generalize 1 + E = S at *
  have hS0 : 0 < S := by linarith
  have hS2 : S ≤ S ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hS0.le hS1
  have hB1 : 1 ≤ S + t := by linarith
  have hP1 : 1 ≤ (S - t) * (S + t) := one_le_mul_of_one_le_of_one_le hA1 hB1
  have hP2 : 0.99 * S ^ 2 ≤ (S - t) * (S + t) := by
    have : (S - t) * (S + t) = S ^ 2 - t ^ 2 := by ring
    linarith
  have hP3 : 0.9801 * S ^ 4 ≤ ((S - t) * (S + t)) ^ 2 := by
    calc 0.9801 * S ^ 4 = (0.99 * S ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hP2 2
  obtain ⟨hx0, hx1⟩ := out_x hS1 ht3 hP3 rfl
  obtain ⟨hy0, hy1⟩ := out_y (c := c) hS1 hrS hP1 hP3 rfl
  have hN : nF theta1 (S - t) (S + t) (k ^ 2) = 0.13375 * k ^ 2 * (((S - t) ^ 2 + (S + t) ^ 2 - 1) / ((S - t) * (S + t)) ^ 2
      - 8 * (c ^ 2 * r ^ 2) * (S * (1 + 1 / ((S - t) * (S + t)))) / ((S - t) * (S + t)) ^ 2) := by
    rw [nF_out hA1 hB1]
    have : (S + t - (S - t)) ^ 2 = 4 * (k ^ 2 * (c ^ 2 * r ^ 2)) := by rw [← ht2]; ring
    rw [this]; ring
  have hN2 := out_sq (k := k) hS0 hx0 hy0 hx1 hy1
  rw [← hN] at hN2
  have hDD := out_D ht0 hA1 (by linarith : k ^ 2 ≤ 1)
  have hF : fF (S - t) (S + t) = 0 := by
    unfold fF; rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  have hk4 : 0 ≤ k ^ 4 := by positivity
  have hc4 : 0 ≤ c ^ 4 := by positivity
  unfold q4
  rw [hF, zero_sub]
  refine neg_le_neg ?_
  calc nF theta1 (S - t) (S + t) (k ^ 2) ^ 2 / (2 * dF theta1 (S - t) (S + t) (k ^ 2))
      ≤ (k ^ 4 * (0.07601 + 4.7683 * c ^ 4) / S ^ 4) / (0.7318 * (S - 1)) :=
        div_le_div₀ (by positivity) hN2 (by positivity) hDD
    _ = (0.07601 + 4.7683 * c ^ 4) / 0.7318 * (k ^ 4 / ((S - 1) * S ^ 4)) := by field_simp
    _ ≤ (0.1039 + 6.516 * c ^ 4) * (k ^ 4 / ((S - 1) * S ^ 4)) := by
        gcongr
        rw [div_le_iff₀ (by norm_num)]
        linarith
    _ = _ := by ring

end HubbardFerro.Cert2D
