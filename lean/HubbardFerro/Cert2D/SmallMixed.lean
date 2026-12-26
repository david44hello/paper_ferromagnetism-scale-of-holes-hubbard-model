-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.SmallPoint

/-! # Small `|K|` in two dimensions: one point inside -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

/-- The identity behind the bound for one point inside. -/
private theorem mixed_identity {a d t g η κ : ℝ} (hκ : κ ≠ 0) (hD : t - g ≠ 0) (h : a + d = 2 * t) :
    t / κ * (a - (a + η - g / 2) ^ 2 / (2 * (t - g))) = a * (d - 2 * η) / (2 * κ)
      - g * a * (t - d) / (2 * (t - g)) / κ - η * a * g / (t - g) / κ - t * (η - g / 2) ^ 2 / (2 * (t - g)) / κ := by
  obtain rfl : d = 2 * t - a := by linarith
  field_simp
  ring

/-- The term with `|Φ₀(p')|²` for a point `p'` close to the circle. -/
private theorem mixed_p1 {κ w m a d t g : ℝ} (hκ0 : 0 < κ) (hw : w < κ) (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (ha0 : 0 < a) (ha1 : a ≤ 2 * (κ - w)) (hd0 : 0 ≤ d) (hg0 : 0 ≤ g) (hg1 : g ≤ 1.07 * d ^ 2)
    (hg2 : g ≤ 4.7187 * w ^ 2) (ht0 : 0.9487 * κ ≤ t) (ht1 : t ≤ 0.105) (hDp : 0 < t - g)
    (htd : t - d = m * (κ - 2 * w) - (w ^ 2 + (κ - w) ^ 2) / 2) :
    g * a * (t - d) / (2 * (t - g)) / κ ≤ 6.65 * w ^ 2 * (κ - w) ^ 4 / κ ^ 4 := by
  have hu : 0 < κ - w := by linarith
  rcases le_total t d with h | h
  · have h1 : g * a * (t - d) / (2 * (t - g)) / κ ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hκ0.le
      apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    exact h1.trans (by positivity)
  have hs : 0 ≤ (w ^ 2 + (κ - w) ^ 2) / 2 := by positivity
  have h3 : 0 ≤ κ - 2 * w := by
    by_contra h3
    rw [not_le] at h3
    have := mul_nonneg hm (by linarith : 0 ≤ -(κ - 2 * w))
    have h4 : 0 < (w ^ 2 + (κ - w) ^ 2) / 2 := by positivity
    linarith
  have h1 : t - d ≤ κ - 2 * w := by
    have := mul_le_mul_of_nonneg_right hm1 h3
    linarith
  have h4 : g ≤ 0.11235 * t := by
    have h5 : d ^ 2 ≤ 0.105 * t := by
      rw [sq]; exact mul_le_mul (h.trans ht1) h hd0 (by norm_num)
    linarith
  have h5 : 0.8421 * κ ≤ t - g := by linarith
  have h6 : 27 * κ ^ 2 * (κ - 2 * w) ≤ 32 * (κ - w) ^ 3 := by
    have := mul_nonneg (by linarith : 0 ≤ 5 * κ - 2 * w) (sq_nonneg (4 * w - κ))
    linear_combination this
  have h7 : g * a * (t - d) ≤ 4.7187 * w ^ 2 * (2 * (κ - w)) * (κ - 2 * w) := by gcongr
  have h9 : g * a * (t - d) * κ ^ 2 ≤ 11.19 * (w ^ 2 * (κ - w) ^ 4) := by
    calc g * a * (t - d) * κ ^ 2 ≤ 4.7187 * w ^ 2 * (2 * (κ - w)) * (κ - 2 * w) * κ ^ 2 := by gcongr
      _ = 9.4374 / 27 * (w ^ 2 * (κ - w)) * (27 * κ ^ 2 * (κ - 2 * w)) := by ring
      _ ≤ 9.4374 / 27 * (w ^ 2 * (κ - w)) * (32 * (κ - w) ^ 3) := by gcongr
      _ = 9.4374 * 32 / 27 * (w ^ 2 * (κ - w) ^ 4) := by ring
      _ ≤ _ := by gcongr; norm_num
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc g * a * (t - d) * κ ^ 4 = g * a * (t - d) * κ ^ 2 * κ ^ 2 := by ring
    _ ≤ 11.19 * (w ^ 2 * (κ - w) ^ 4) * κ ^ 2 := by gcongr
    _ ≤ 6.65 * 2 * 0.8421 * (w ^ 2 * (κ - w) ^ 4) * κ ^ 2 := by gcongr; norm_num
    _ = 6.65 * (w ^ 2 * (κ - w) ^ 4) * (2 * (0.8421 * κ) * κ) := by ring
    _ ≤ 6.65 * (w ^ 2 * (κ - w) ^ 4) * (2 * (t - g) * κ) := by gcongr
    _ = _ := by ring

private theorem mixed_p2 {k κ w a t g : ℝ} (hκ0 : 0 < κ) (hw : w < κ) (ha1 : a ≤ 2 * (κ - w))
    (hg0 : 0 ≤ g) (hg2 : g ≤ 4.7187 * w ^ 2) (hD : 0.5223 * κ ≤ t - g) :
    0.13375 * k ^ 2 * a * g / (t - g) / κ ≤ 2.42 * k ^ 2 * (κ - w) * w ^ 2 / κ ^ 2 := by
  have hu : 0 < κ - w := by linarith
  have hDp : 0 < t - g := lt_of_lt_of_le (by positivity) hD
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc 0.13375 * k ^ 2 * a * g * κ ^ 2 ≤ 0.13375 * k ^ 2 * (2 * (κ - w)) * (4.7187 * w ^ 2) * κ ^ 2 := by gcongr
    _ = 1.26225225 * (k ^ 2 * (κ - w) * w ^ 2 * κ ^ 2) := by ring
    _ ≤ 2.42 * 0.5223 * (k ^ 2 * (κ - w) * w ^ 2 * κ ^ 2) := by gcongr; norm_num
    _ = 2.42 * k ^ 2 * (κ - w) * w ^ 2 * (0.5223 * κ * κ) := by ring
    _ ≤ 2.42 * k ^ 2 * (κ - w) * w ^ 2 * ((t - g) * κ) := by gcongr

private theorem mixed_p3 {k κ w t g : ℝ} (hκ0 : 0 < κ) (ht : 0 < t)
    (hg0 : 0 ≤ g) (hg2 : g ≤ 4.7187 * w ^ 2) (hD : 0.5506 * t ≤ t - g) :
    t * (0.13375 * k ^ 2 - g / 2) ^ 2 / (2 * (t - g)) / κ ≤ (0.0163 * k ^ 4 + 5.06 * w ^ 4) / κ := by
  have hDp : 0 < t - g := lt_of_lt_of_le (by positivity) hD
  refine div_le_div_of_nonneg_right ?_ hκ0.le
  rw [div_le_iff₀ (by positivity)]
  have h2 : g ^ 2 ≤ (4.7187 * w ^ 2) ^ 2 := pow_le_pow_left₀ hg0 hg2 2
  have h5 : 0 ≤ k ^ 2 * g := by positivity
  have h6 : 0 ≤ k ^ 4 := by positivity
  have h7 : 0 ≤ w ^ 4 := by positivity
  have h1 : (0.13375 * k ^ 2 - g / 2) ^ 2 ≤ (0.0163 * k ^ 4 + 5.06 * w ^ 4) * 1.1012 := by
    have e1 : (0.13375 * k ^ 2 - g / 2) ^ 2 = 0.0178890625 * k ^ 4 + g ^ 2 / 4 - 0.13375 * (k ^ 2 * g) := by ring
    have e2 : (4.7187 * w ^ 2) ^ 2 = 22.26612969 * w ^ 4 := by ring
    rw [e1]; rw [e2] at h2
    linarith
  calc t * (0.13375 * k ^ 2 - g / 2) ^ 2 ≤ t * ((0.0163 * k ^ 4 + 5.06 * w ^ 4) * 1.1012) := by gcongr
    _ = (0.0163 * k ^ 4 + 5.06 * w ^ 4) * (2 * (0.5506 * t)) := by ring
    _ ≤ _ := by gcongr

/-- One point inside, with `w = r - (m - κ/2)`. -/
theorem small_mixed {k κ m w : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) (hm : 0.9987 ≤ m) (hm1 : m ≤ 1)
    (hw0 : 0 ≤ w) (hw : w < κ) :
    (κ - w) * (2 * m - κ + w) * (w * (2 * m + w) - 0.2675 * k ^ 2) / (2 * κ) - 6.65 * w ^ 2 * (κ - w) ^ 4 / κ ^ 4
      - 2.42 * k ^ 2 * (κ - w) * w ^ 2 / κ ^ 2 - (0.0163 * k ^ 4 + 5.06 * w ^ 4) / κ
      ≤ (m - κ / 2 + w) * q4 theta1 (1 - (κ - w) * (2 * m - κ + w)) (1 + w * (2 * m + w)) (k ^ 2) := by
  have hu : 0 < κ - w := by linarith
  have ha0 : 0 < (κ - w) * (2 * m - κ + w) := mul_pos hu (by linarith)
  have ha1 : (κ - w) * (2 * m - κ + w) ≤ 2 * (κ - w) := by
    have h : (κ - w) * (2 * m - κ + w) ≤ (κ - w) * 2 := mul_le_mul_of_nonneg_left (by linarith) hu.le
    linarith
  have hd0 : 0 ≤ w * (2 * m + w) := mul_nonneg hw0 (by linarith)
  have hd1 : w * (2 * m + w) ≤ w * 2.1 := mul_le_mul_of_nonneg_left (by linarith) hw0
  have ht0 : 0.9487 * κ ≤ κ * (m - κ / 2 + w) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) hκ0.le
  have ht1 : κ * (m - κ / 2 + w) ≤ 0.105 :=
    (mul_le_mul hκ (by linarith : m - κ / 2 + w ≤ 1.05) (by linarith) (by norm_num)).trans (by norm_num)
  have hadt : (κ - w) * (2 * m - κ + w) + w * (2 * m + w) = 2 * (κ * (m - κ / 2 + w)) := by ring
  have htd : κ * (m - κ / 2 + w) - w * (2 * m + w) = m * (κ - 2 * w) - (w ^ 2 + (κ - w) ^ 2) / 2 := by ring
  have e3 : m - κ / 2 + w = κ * (m - κ / 2 + w) / κ := by field_simp
  rw [e3]
  generalize κ * (m - κ / 2 + w) = t at *
  generalize (κ - w) * (2 * m - κ + w) = a at *
  generalize w * (2 * m + w) = d at *
  have htp : 0 < t := lt_of_lt_of_le (by positivity) ht0
  rw [q4_mixed (by linarith) (by linarith)]
  have hg0 : 0 ≤ gF theta1 (1 + d) := gF_nonneg (by norm_num [theta1]) (by linarith)
  have hg1 : gF theta1 (1 + d) ≤ 1.07 * d ^ 2 := by
    have := gF_le_sq (B := 1 + d) (by linarith)
    rwa [add_sub_cancel_left] at this
  generalize gF theta1 (1 + d) = g at *
  have hg2 : g ≤ 4.7187 * w ^ 2 := by
    have := pow_le_pow_left₀ hd0 hd1 2
    linarith
  have hg3 : g ≤ 0.4494 * t := by
    have : d ^ 2 ≤ 0.21 * (2 * t) := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) hd0 (by norm_num)
    linarith
  have hD : 0.5506 * t ≤ t - g := by linarith
  have hDp : 0 < t - g := lt_of_lt_of_le (by positivity) hD
  have e1 : 1 - (1 - a) + 0.13375 * k ^ 2 - g / 2 = a + 0.13375 * k ^ 2 - g / 2 := by ring
  have e2 : (1 + d - (1 - a)) / 2 - g = t - g := by linarith
  rw [e1, e2, sub_sub_cancel, mixed_identity hκ0.ne' hDp.ne' hadt]
  have e4 : 0.2675 * k ^ 2 = 2 * (0.13375 * k ^ 2) := by ring
  rw [e4]
  have p1 := mixed_p1 hκ0 hw (by linarith) hm1 ha0 ha1 hd0 hg0 hg1 hg2 ht0 ht1 hDp htd
  have p2 := mixed_p2 (k := k) hκ0 hw ha1 hg0 hg2 (by linarith : 0.5223 * κ ≤ t - g)
  have p3 := mixed_p3 (k := k) hκ0 htp hg0 hg2 hD
  linarith

/-- One point inside: `4 β₀ ≤ 1`. -/
theorem q4_mixed_le {A B k : ℝ} (hA0 : 0 ≤ A) (hA : A < 1) (hB : 1 ≤ B) (hB2 : B ≤ 1.3) : q4 theta1 A B k ≤ 1 := by
  rw [q4_mixed hA hB]
  have hg1 := gF_le_sq hB
  have hD : 0 ≤ 2 * ((B - A) / 2 - gF theta1 B) := by nlinarith
  have := div_nonneg (sq_nonneg (1 - A + 0.13375 * k - gF theta1 B / 2)) hD
  linarith


end HubbardFerro.Cert2D
