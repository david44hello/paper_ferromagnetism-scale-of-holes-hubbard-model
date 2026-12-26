-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.EndsTools
public import HubbardFerro.Cert3D.OneDim
public import HubbardFerro.Cert3D.Tail

/-! # Large `|K|`

For `|K| ≥ 100` and `A ≤ B` the second point is far from the ball, and `Φ₀(p') - Φ₀(p)` is `√θ K` up to
`g' p' - g p` with `g = O(|p|⁻⁴)` for large `|p|`. The integral over `A ≤ B` is split at `A = 1.1`, `|K|²/100` and
`|K|²/4`. Its bound is `0.85 |K|`, and the exact part is `32 |K| / 15`. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set
open scoped ENNReal

/-- `± |ξ(r)| / r`, the factor in `Φ₀(p) = Y p`, as a function of `A = r²`. -/
def ySgn (A : ℝ) : ℝ := if A < 1 then -yIn A else yOut A

/-- The numerator `b` for a second point outside the ball. -/
def bOut (A B k : ℝ) : ℝ :=
  2 * max 0 (1 - A) + theta0 * k - (A * ySgn A ^ 2 + B * yOut B ^ 2 - ySgn A * yOut B * (A + B - k))

/-- `phi` for a second point outside the ball. -/
theorem phi_eq_out {A B k : ℝ} (hB : 1 ≤ B) :
    phi A B k = bOut A B k ^ 2 / (4 * (A + B - 2 - theta0 * k + bOut A B k)) := by
  have h2 : decide (B < 1) = false := by simp [hB]
  unfold phi
  rw [h2]
  by_cases hA : A < 1
  · have h1 : decide (A < 1) = true := by simp [hA]
    have hb : bSide true false A B k = bOut A B k := by
      simp only [bSide, bOut, ySgn, hA, nSide, mSide, sgn2, ySide, ite_true, Bool.and_false, Bool.cond_true,
        Bool.cond_false,
        max_eq_right (sub_nonneg.2 hA.le)]
      norm_num
    rw [h1]; unfold phiSide; rw [hb]
    congr 2
    simp only [uSide, bOut, ySgn, hA, nSide, eSide, sgn2, ySide, ite_true, Bool.cond_true, Bool.cond_false,
        max_eq_right (sub_nonneg.2 hA.le)]
    norm_num
    ring
  · have h1 : decide (A < 1) = false := by simp [hA]
    have hA' : 1 - A ≤ 0 := by linarith [not_lt.1 hA]
    have hb : bSide false false A B k = bOut A B k := by
      simp only [bSide, bOut, ySgn, hA, nSide, mSide, sgn2, ySide, ite_false, Bool.and_false, Bool.cond_false,
        max_eq_left hA']
      norm_num
    rw [h1]; unfold phiSide; rw [hb]
    congr 2
    simp only [uSide, bOut, ySgn, hA, nSide, eSide, sgn2, ySide, ite_false, Bool.cond_false,
        max_eq_left hA']
    norm_num
    ring

theorem sqrt_theta0 : √theta0 ^ 2 = 0.348 ∧ 0.589 ≤ √theta0 ∧ √theta0 ≤ 0.59 := by
  have h0 : (0 : ℝ) ≤ theta0 := by norm_num [theta0]
  refine ⟨by rw [Real.sq_sqrt h0]; rfl, Real.le_sqrt_of_sq_le (by norm_num [theta0]), ?_⟩
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num [theta0]⟩

/-- `b` in terms of the distances `g`, `g'` of the factors from `√θ`. -/
theorem bOut_eq (A B k : ℝ) :
    bOut A B k = √theta0 * (ySgn A - √theta0) * (B - A - k)
      + (2 * max 0 (1 - A) - √theta0 * (yOut B - √theta0) * (B - A + k)
        - (B * (yOut B - √theta0) ^ 2 + A * (ySgn A - √theta0) ^ 2
            - (ySgn A - √theta0) * (yOut B - √theta0) * (A + B - k))) := by
  have h : theta0 = √theta0 ^ 2 := by rw [sqrt_theta0.1]; rfl
  unfold bOut
  linear_combination k * h

/-- The terms with `g'` are small. -/
theorem err_bound {A B k g g' : ℝ} (hA : 0 < A) (hd : (B - A - k) ^ 2 < 4 * k * A) (hk : 10000 ≤ k) (hB : k / 4 ≤ B)
    (hg' : g' ^ 2 ≤ 0.289 / B ^ 4) :
    |√theta0 * g' * (B - A + k)| ≤ 5.1 / k ∧ 0 ≤ B * g' ^ 2 + A * g ^ 2 - g * g' * (A + B - k) ∧
      B * g' ^ 2 + A * g ^ 2 - g * g' * (A + B - k) ≤ 2 * (0.289 / B ^ 3 + A * g ^ 2) := by
  obtain ⟨hs, -, -⟩ := sqrt_theta0
  have hB0 : 0 < B := by linarith
  have hk0 : 0 < k := by linarith
  have hBg : B * g' ^ 2 ≤ 0.289 / B ^ 3 := by
    calc B * g' ^ 2 ≤ B * (0.289 / B ^ 4) := mul_le_mul_of_nonneg_left hg' hB0.le
      _ = 0.289 / B ^ 3 := by field_simp
  have hc : (A + B - k) ^ 2 ≤ 4 * A * B := by nlinarith
  have hform : ∀ t : ℝ, 0 ≤ B * g' ^ 2 + A * t ^ 2 - t * g' * (A + B - k) := by
    intro t
    have h1 : 0 ≤ 4 * A * (B * g' ^ 2 + A * t ^ 2 - t * g' * (A + B - k)) := by
      have : 4 * A * (B * g' ^ 2 + A * t ^ 2 - t * g' * (A + B - k))
          = (2 * A * t - g' * (A + B - k)) ^ 2 + (4 * A * B - (A + B - k) ^ 2) * g' ^ 2 := by ring
      rw [this]
      have := mul_nonneg (sub_nonneg.2 hc) (sq_nonneg g')
      positivity
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  refine ⟨?_, hform g, ?_⟩
  · have h1 : (B - A + k) ^ 2 ≤ 4 * k * B := by nlinarith
    have h2 : (√theta0 * g' * (B - A + k)) ^ 2 ≤ (5.1 / k) ^ 2 := by
      calc (√theta0 * g' * (B - A + k)) ^ 2 = 0.348 * (g' ^ 2 * (B - A + k) ^ 2) := by rw [← hs]; ring
        _ ≤ 0.348 * (0.289 / B ^ 4 * (4 * k * B)) := by gcongr
        _ = 0.402288 * k / B ^ 3 := by field_simp; ring
        _ ≤ 0.402288 * k / (k / 4) ^ 3 := by gcongr
        _ = 25.746432 / k ^ 2 := by field_simp; ring
        _ ≤ 26.01 / k ^ 2 := by gcongr; norm_num
        _ = _ := by rw [div_pow]; norm_num
    exact abs_le_of_sq_le_sq h2 (by positivity)
  · have := hform (-g)
    have e : A * (-g) ^ 2 = A * g ^ 2 := by ring
    linarith

/-- The factor of a point with `A ≥ 1.1`. -/
theorem gap_out {A : ℝ} (h : 1.1 ≤ A) : (yOut A - √theta0) ^ 2 ≤ 0.289 / A ^ 4 := by
  obtain ⟨h1, h2⟩ := yOut_close h
  obtain ⟨hs, hs1, -⟩ := sqrt_theta0
  have hA : 0 < A := by linarith
  have h3 : 0 ≤ √theta0 - yOut A := by linarith
  have h4 : √theta0 - yOut A ≤ √theta0 * (0.911 / A ^ 2) := by linarith
  calc (yOut A - √theta0) ^ 2 = (√theta0 - yOut A) ^ 2 := by ring
    _ ≤ (√theta0 * (0.911 / A ^ 2)) ^ 2 := pow_le_pow_left₀ h3 h4 2
    _ = 0.348 * 0.829921 / A ^ 4 := by rw [mul_pow, hs, div_pow]; ring
    _ ≤ _ := by gcongr; norm_num

/-- The factor of a point with `A ≤ 1.1`. -/
theorem gap_near {A : ℝ} (h0 : 0 < A) (h : A ≤ 1.1) : |ySgn A - √theta0| ≤ 0.785 := by
  obtain ⟨hs, hs1, hs2⟩ := sqrt_theta0
  unfold ySgn
  split_ifs with h1
  · have h2 : 0 ≤ yIn A := by unfold yIn; positivity
    have h3 : yIn A ≤ 0.195 := by
      unfold yIn
      have : √(1 - A) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
      linarith
    rw [abs_le]; constructor <;> linarith
  · have h2 : 0 ≤ yOut A := yOut_nonneg (not_lt.1 h1)
    have h3 : yOut A ≤ √theta0 := (yOut_mono (not_lt.1 h1) h).trans (yOut_close le_rfl).2
    rw [abs_le]; constructor <;> linarith

/-- `x² / (4 U)` for `x = u + e`. -/
theorem frac_bound {u e U V : ℝ} (hV : 0 < V) (hU : V ≤ U) : (u + e) ^ 2 / (4 * U) ≤ (u ^ 2 + e ^ 2) / (2 * V) := by
  have h1 : (u + e) ^ 2 ≤ 2 * (u ^ 2 + e ^ 2) := by nlinarith [sq_nonneg (u - e)]
  calc (u + e) ^ 2 / (4 * U) ≤ (2 * (u ^ 2 + e ^ 2)) / (4 * V) := by gcongr
    _ = _ := by field_simp; ring

theorem half_facts {κ : ℝ} (hκ : 100 ≤ κ) {z : ℝ × ℝ} (hz : z ∈ dSet κ) (h : z.1 ≤ z.2) :
    0 < z.1 ∧ κ ^ 2 / 4 ≤ z.2 ∧ (z.2 - z.1 - κ ^ 2) ^ 2 < 4 * κ ^ 2 * z.1 ∧ |z.2 - z.1 - κ ^ 2| ≤ 2 * κ * √z.1 := by
  have hκ0 : 0 < κ := by linarith
  obtain ⟨h1, h2, -, -, h5⟩ := dSet_sqrt hκ0 hz
  have h6 : √z.1 ≤ √z.2 := Real.sqrt_le_sqrt h
  have h7 : √z.2 ^ 2 = z.2 := Real.sq_sqrt h2.le
  have h8 : √z.1 ^ 2 = z.1 := Real.sq_sqrt h1.le
  refine ⟨h1, by nlinarith, hz.2, ?_⟩
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, h8]
  linarith [hz.2]

/-- The lower bound of `𝒰` for `A ≤ 1.1`. -/
private theorem near_U {A w k κ u e : ℝ} (hA : 0 < A) (hk : 10000 ≤ k) (hκk : 100 * κ ≤ k) (hu : |u| ≤ 0.98 * κ)
    (he : |e| ≤ 4) (hw : |w| ≤ 2.1 * κ) : 0.62 * k ≤ A + (w + A + k) - 2 - 0.348 * k + (u + e) := by
  have h1 := (abs_le.1 hu).1
  have h2 := (abs_le.1 he).1
  have h3 := (abs_le.1 hw).1
  linarith

/-- The lower bound of `𝒰` for `A ≥ 1.1`. -/
private theorem far_U {A a w κ u e q v : ℝ} (hκ : 0 < κ) (ha : a ^ 2 = A) (hk : 10000 ≤ κ ^ 2)
    (hκk : 100 * κ ≤ κ ^ 2) (hu : |u| ≤ 0.64 * κ) (he : |e| ≤ 3) (hw : |w| ≤ 2 * κ * a) (hq : q ≤ 1 / 2)
    (h2 : a ≤ q * κ) (hv : v ≤ 0.645 - 2 * q * (1 - q)) :
    v * κ ^ 2 ≤ A + (w + A + κ ^ 2) - 2 - 0.348 * κ ^ 2 + (u + e) := by
  have h1' := (abs_le.1 hu).1
  have h2' := (abs_le.1 he).1
  have h3' := (abs_le.1 hw).1
  have h5 : 0 ≤ (1 - q) * κ - a := by nlinarith
  have h6 : 0 ≤ (q * κ - a) * ((1 - q) * κ - a) := mul_nonneg (by linarith) h5
  have h7 : v * κ ^ 2 ≤ (0.645 - 2 * q * (1 - q)) * κ ^ 2 := by gcongr
  have h8 : (q * κ - a) * ((1 - q) * κ - a) = q * (1 - q) * κ ^ 2 - κ * a + A := by rw [← ha]; ring
  rw [h8] at h6
  have h9 : (0.645 - 2 * q * (1 - q)) * κ ^ 2 = 0.645 * κ ^ 2 - 2 * (q * (1 - q) * κ ^ 2) := by ring
  rw [h9] at h7
  linarith

/-- The estimate for `A ≤ 1.1` with the parts of `b` as variables. -/
private theorem near_alg {s₀ g t f m A B w κ : ℝ} (hs : s₀ ^ 2 = 0.348) (hs0 : 0 ≤ s₀) (hs1 : s₀ ≤ 0.59)
    (hκ : 100 ≤ κ) (hA : 0 < A) (h1 : A ≤ 1.1) (hB : 2500 ≤ B) (h4 : B = w + A + κ ^ 2) (hg : |g| ≤ 0.785)
    (ht : |t| ≤ 5.1 / κ ^ 2) (hf0 : 0 ≤ f) (hf : f ≤ 2 * (0.289 / B ^ 3 + A * g ^ 2)) (hw : |w| ≤ 2 * κ * √A)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (s₀ * g * w + (2 * m - t - f)) ^ 2 / (4 * (A + B - 2 - 0.348 * κ ^ 2 + (s₀ * g * w + (2 * m - t - f))))
      ≤ 0.174 / κ ^ 2 * w ^ 2 + 13 / κ ^ 2 := by
  have hκ0 : 0 < κ := by linarith
  have hk : 10000 ≤ κ ^ 2 := by nlinarith
  have hκk : 100 * κ ≤ κ ^ 2 := by nlinarith
  have hk0 : 0 < κ ^ 2 := by positivity
  have hg2 : g ^ 2 ≤ 0.6163 := by
    have := abs_le.1 hg
    nlinarith
  have ha : √A ≤ 1.05 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have hw2 : |w| ≤ 2.1 * κ := by
    have := mul_le_mul_of_nonneg_left ha hκ0.le
    linarith
  have hu : |s₀ * g * w| ≤ 0.98 * κ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs0]
    calc s₀ * |g| * |w| ≤ 0.59 * 0.785 * (2.1 * κ) := by gcongr
      _ ≤ _ := by linarith
  have ht' : |t| ≤ 0.01 := ht.trans (by rw [div_le_iff₀ hk0]; linarith)
  have hB3 : 0.289 / B ^ 3 ≤ 0.01 := by
    rw [div_le_iff₀ (by positivity)]
    have : (2500 : ℝ) ^ 3 ≤ B ^ 3 := by gcongr
    linarith
  have hAg : A * g ^ 2 ≤ 1.1 * 0.6163 := by gcongr
  have he : |2 * m - t - f| ≤ 4 := by
    have := abs_le.1 ht'
    rw [abs_le]; constructor <;> linarith
  have he2 : (2 * m - t - f) ^ 2 ≤ 16 := by
    calc (2 * m - t - f) ^ 2 = |2 * m - t - f| ^ 2 := (sq_abs _).symm
      _ ≤ 4 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) he 2
      _ = 16 := by norm_num
  have hU : 0.62 * κ ^ 2 ≤ A + B - 2 - 0.348 * κ ^ 2 + (s₀ * g * w + (2 * m - t - f)) := by
    rw [h4]
    exact near_U hA hk hκk hu he hw2
  refine (frac_bound (by positivity) hU).trans ?_
  have hu2 : (s₀ * g * w) ^ 2 ≤ 0.348 * 0.6163 * w ^ 2 := by
    rw [mul_pow, mul_pow, hs]; gcongr
  calc ((s₀ * g * w) ^ 2 + (2 * m - t - f) ^ 2) / (2 * (0.62 * κ ^ 2))
        ≤ (0.348 * 0.6163 * w ^ 2 + 16) / (2 * (0.62 * κ ^ 2)) := by gcongr
    _ = (0.348 * 0.6163 / 1.24) / κ ^ 2 * w ^ 2 + (16 / 1.24) / κ ^ 2 := by field_simp; ring
    _ ≤ _ := by gcongr <;> norm_num

/-- The part `A ≤ 1.1`. -/
theorem large_near {κ : ℝ} (hκ : 100 ≤ κ) {z : ℝ × ℝ} (hz : z ∈ dSet κ) (h : z.1 ≤ z.2) (h1 : z.1 ≤ 1.1) :
    phi z.1 z.2 (κ ^ 2) ≤ 0.174 / κ ^ 2 * (z.2 - z.1 - κ ^ 2) ^ 2 + 13 / κ ^ 2 := by
  obtain ⟨hA, hB, hd, hw⟩ := half_facts hκ hz h
  have hk : 10000 ≤ κ ^ 2 := by nlinarith
  have hB1 : 2500 ≤ z.2 := by linarith
  obtain ⟨e1, e2, e3⟩ := err_bound (g := ySgn z.1 - √theta0) hA hd hk hB (gap_out (A := z.2) (by linarith))
  rw [phi_eq_out (by linarith), bOut_eq]
  exact near_alg sqrt_theta0.1 (Real.sqrt_nonneg _) sqrt_theta0.2.2 hκ hA h1 hB1 (by ring) (gap_near hA h1) e1 e2 e3 hw
    (le_max_left _ _) (max_le (by norm_num) (by linarith))

/-- The estimate for `A ≥ 1.1` with the parts of `b` as variables. -/
private theorem far_alg {s₀ g t f A B w κ q v : ℝ} (hs : s₀ ^ 2 = 0.348) (hκ : 100 ≤ κ) (h1 : 1.1 ≤ A)
    (hAB : A ≤ B) (h4 : B = w + A + κ ^ 2) (hg : g ^ 2 ≤ 0.289 / A ^ 4) (ht : |t| ≤ 5.1 / κ ^ 2) (hf0 : 0 ≤ f)
    (hf : f ≤ 2 * (0.289 / B ^ 3 + A * g ^ 2)) (hd : w ^ 2 ≤ 4 * κ ^ 2 * A) (hw : |w| ≤ 2 * κ * √A)
    (hq : 0 < q) (hq1 : q ≤ 1 / 2) (h2 : √A ≤ q * κ) (hv : 0 < v) (hv1 : v ≤ 0.645 - 2 * q * (1 - q)) :
    (s₀ * g * w + (-t - f)) ^ 2 / (4 * (A + B - 2 - 0.348 * κ ^ 2 + (s₀ * g * w + (-t - f))))
      ≤ 0.1006 / (2 * v) / κ ^ 2 / A ^ 4 * w ^ 2 + 9 / (2 * v) / κ ^ 2 / A ^ 2 := by
  have hA : 0 < A := by linarith
  have hκ0 : 0 < κ := by linarith
  have hk : 10000 ≤ κ ^ 2 := by nlinarith
  have hκk : 100 * κ ≤ κ ^ 2 := by nlinarith
  have hk0 : 0 < κ ^ 2 := by positivity
  have ha2 : √A ^ 2 = A := Real.sq_sqrt hA.le
  have ha0 : 0 ≤ √A := Real.sqrt_nonneg _
  have hAk : A ≤ κ ^ 2 / 4 := by
    have h3 : √A ^ 2 ≤ (q * κ) ^ 2 := pow_le_pow_left₀ ha0 h2 2
    have h' : q ^ 2 ≤ 1 / 4 := by nlinarith
    calc A = √A ^ 2 := ha2.symm
      _ ≤ q ^ 2 * κ ^ 2 := by rw [← mul_pow]; exact h3
      _ ≤ 1 / 4 * κ ^ 2 := by gcongr
      _ = _ := by ring
  have hAg : A * g ^ 2 ≤ 0.289 / A ^ 3 := by
    calc A * g ^ 2 ≤ A * (0.289 / A ^ 4) := mul_le_mul_of_nonneg_left hg hA.le
      _ = 0.289 / A ^ 3 := by field_simp
  have hBA : 0.289 / B ^ 3 ≤ 0.289 / A ^ 3 := by gcongr
  have hA2 : 1.21 ≤ A ^ 2 := by nlinarith
  have hA3 : 0.289 / A ^ 3 ≤ 0.27 / A := by
    rw [div_le_div_iff₀ (by positivity) hA]
    have : A ^ 3 = A ^ 2 * A := by ring
    rw [this]
    nlinarith
  have ht' : |t| ≤ 1.275 / A := by
    refine ht.trans ?_
    rw [div_le_div_iff₀ hk0 hA]
    linarith
  have he : |-t - f| ≤ 3 / A := by
    have h1' := abs_le.1 ht'
    have h2' : 3 / A = 1.275 / A + 4 * (0.27 / A) + 0.645 / A := by ring
    have h3' : 0 ≤ 0.645 / A := by positivity
    rw [abs_le]; constructor <;> linarith
  have he2 : (-t - f) ^ 2 ≤ 9 / A ^ 2 := by
    calc (-t - f) ^ 2 = |-t - f| ^ 2 := (sq_abs _).symm
      _ ≤ (3 / A) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) he 2
      _ = _ := by rw [div_pow]; norm_num
  have hu2 : (s₀ * g * w) ^ 2 ≤ 0.1006 / A ^ 4 * w ^ 2 := by
    calc (s₀ * g * w) ^ 2 = 0.348 * g ^ 2 * w ^ 2 := by rw [mul_pow, mul_pow, hs]
      _ ≤ 0.348 * (0.289 / A ^ 4) * w ^ 2 := by gcongr
      _ = 0.100572 / A ^ 4 * w ^ 2 := by ring
      _ ≤ _ := by gcongr; norm_num
  have hu : |s₀ * g * w| ≤ 0.64 * κ := by
    refine abs_le_of_sq_le_sq (hu2.trans ?_) (by positivity)
    calc 0.1006 / A ^ 4 * w ^ 2 ≤ 0.1006 / A ^ 4 * (4 * κ ^ 2 * A) := by gcongr
      _ = 0.4024 / A ^ 3 * κ ^ 2 := by field_simp; ring
      _ ≤ 0.4024 / 1 ^ 3 * κ ^ 2 := by gcongr; linarith
      _ ≤ _ := by rw [mul_pow]; nlinarith
  have hU : v * κ ^ 2 ≤ A + B - 2 - 0.348 * κ ^ 2 + (s₀ * g * w + (-t - f)) := by
    have h6 : 3 / A ≤ 3 := by rw [div_le_iff₀ hA]; linarith
    rw [h4]
    have := far_U hκ0 ha2 hk hκk hu (he.trans h6) hw hq1 h2 hv1
    linarith
  refine (frac_bound (by positivity) hU).trans ?_
  calc ((s₀ * g * w) ^ 2 + (-t - f) ^ 2) / (2 * (v * κ ^ 2))
        ≤ (0.1006 / A ^ 4 * w ^ 2 + 9 / A ^ 2) / (2 * (v * κ ^ 2)) := by gcongr
    _ = _ := by field_simp

/-- The part `A ≥ 1.1`, with a lower bound for `𝒰`. -/
theorem large_far {κ q v : ℝ} (hκ : 100 ≤ κ) {z : ℝ × ℝ} (hz : z ∈ dSet κ) (h : z.1 ≤ z.2) (h1 : 1.1 ≤ z.1)
    (hq : 0 < q) (hq1 : q ≤ 1 / 2) (h2 : √z.1 ≤ q * κ) (hv : 0 < v) (hv1 : v ≤ 0.645 - 2 * q * (1 - q)) :
    phi z.1 z.2 (κ ^ 2) ≤ 0.1006 / (2 * v) / κ ^ 2 / z.1 ^ 4 * (z.2 - z.1 - κ ^ 2) ^ 2
      + 9 / (2 * v) / κ ^ 2 / z.1 ^ 2 := by
  obtain ⟨hA, hB, hd, hw⟩ := half_facts hκ hz h
  have hk : 10000 ≤ κ ^ 2 := by nlinarith
  have hy : ySgn z.1 = yOut z.1 := by
    unfold ySgn; rw [ite_eq_right (by linarith)]
  have hg' := gap_out (A := z.2) (by linarith)
  have hg := gap_out h1
  rw [← hy] at hg
  obtain ⟨e1, e2, e3⟩ := err_bound (g := ySgn z.1 - √theta0) hA hd hk hB hg'
  rw [phi_eq_out (by linarith), bOut_eq, max_eq_left (by linarith : 1 - z.1 ≤ 0), mul_zero, zero_sub]
  exact far_alg sqrt_theta0.1 hκ h1 h (by ring) hg e1 e2 e3 hd.le hw hq hq1 h2 hv hv1

/-- `∫ (g A^(3/2) / A⁴ + h √A / A²) dA` over `(a, b)`. -/
theorem far_integral {a b g h : ℝ} (ha : 0 < a) (hab : a ≤ b) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (g * (x * √x) / x ^ 4 + h * √x / x ^ 2)
      ≤ ENNReal.ofReal (2 / 3 * g * √a / a ^ 2 + 2 * h * √a / a) := by
  have hb : 0 < b := ha.trans_le hab
  rw [lint_ftc (F := fun x => -(2 / 3 * g * √x / x ^ 2) - 2 * h * √x / x) hab ?_ ?_ ?_]
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 ≤ 2 / 3 * g * √b / b ^ 2 := by positivity
    have h2 : 0 ≤ 2 * h * √b / b := by positivity
    linarith
  · have : ∀ x ∈ Icc a b, x ≠ 0 := fun x hx => (ha.trans_le hx.1).ne'
    refine ContinuousOn.sub (ContinuousOn.neg (ContinuousOn.div (by fun_prop) (by fun_prop) ?_))
      (ContinuousOn.div (by fun_prop) (by fun_prop) this)
    exact fun x hx => pow_ne_zero 2 (this x hx)
  · intro x hx
    have hx0 : 0 < x := ha.trans hx.1
    have hr : 0 < √x := Real.sqrt_pos.2 hx0
    have hr2 : √x ^ 2 = x := Real.sq_sqrt hx0.le
    have hs := Real.hasDerivAt_sqrt hx0.ne'
    have h1 := ((hs.const_mul (2 / 3 * g)).div (hasDerivAt_pow 2 x) (by positivity)).neg
    have h2 := (hs.const_mul (2 * h)).div (hasDerivAt_id x) hx0.ne'
    refine HasDerivAt.congr_deriv (h1.sub h2) ?_
    simp only [id]
    push_cast
    have hx4 : x = √x ^ 2 := hr2.symm
    generalize √x = r at *
    subst hx4
    field_simp
    ring
  · intro x hx
    have hx0 : 0 < x := ha.trans hx.1
    positivity

/-- `∫ (g A^(3/2) + h √A) dA` over `(0, 1.1)`. -/
private theorem near_integral {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) :
    ∫⁻ x in Ioo 0 1.1, ENNReal.ofReal (g * (x * √x) + h * √x) ≤ ENNReal.ofReal (0.508 * g + 0.8 * h) := by
  rw [lint_ftc (F := fun x => 2 / 5 * g * (x ^ 2 * √x) + 2 / 3 * h * (x * √x)) (by norm_num) (by fun_prop) ?_ ?_]
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 : √1.1 ≤ (1.0489 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h2 : g * √1.1 ≤ g * 1.0489 := by gcongr
    have h3 : h * √1.1 ≤ h * 1.0489 := by gcongr
    norm_num at *
    nlinarith
  · intro x hx
    have hx0 : 0 < x := hx.1
    have hr : 0 < √x := Real.sqrt_pos.2 hx0
    have hr2 : √x ^ 2 = x := Real.sq_sqrt hx0.le
    have hs := Real.hasDerivAt_sqrt hx0.ne'
    have h1 := ((hasDerivAt_pow 2 x).mul hs).const_mul (2 / 5 * g)
    have h2 := ((hasDerivAt_id x).mul hs).const_mul (2 / 3 * h)
    refine HasDerivAt.congr_deriv (h1.add h2) ?_
    simp only [id]
    push_cast
    have hx4 : x = √x ^ 2 := hr2.symm
    generalize √x = r at *
    subst hx4
    field_simp
    ring
  · intro x hx
    have hx0 : 0 < x := hx.1
    positivity

theorem measurableSet_half (κ : ℝ) : MeasurableSet (dSet κ ∩ {z : ℝ × ℝ | z.1 ≤ z.2}) :=
  (measurableSet_dSet κ).inter (measurableSet_le measurable_fst measurable_snd)

/-- The integral over a part `a ≤ A ≤ b` with `1.1 ≤ a`. -/
theorem large_far_part {κ q v a b : ℝ} (hκ : 100 ≤ κ) (ha : 1.1 ≤ a) (hab : a ≤ b)
    (hq : 0 < q) (hq1 : q ≤ 1 / 2) (hb : b = (q * κ) ^ 2) (hv : 0 < v) (hv1 : v ≤ 0.645 - 2 * q * (1 - q)) :
    ∫⁻ z in dSet κ ∩ {z | z.1 ≤ z.2} ∩ {z | z.1 ∈ Icc a b}, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2))
      ≤ ENNReal.ofReal (0.17885 / v * κ * √a / a ^ 2 + 36 / v / κ * √a / a) := by
  have hκ0 : 0 < κ := by linarith
  have ha0 : 0 < a := by linarith
  refine (region_band hκ0 ((measurableSet_half κ).inter (measurable_fst measurableSet_Icc))
    (fun z hz => hz.1.1) (g := fun x => 0.1006 / (2 * v) / κ ^ 2 / x ^ 4) (h := fun x => 9 / (2 * v) / κ ^ 2 / x ^ 2)
    (by fun_prop) (by fun_prop) (a := a) (b := b) ha0.le (fun x hx => ?_) (fun x hx => ?_) (fun z hz => ?_)).trans ?_
  · have : 0 < x := ha0.trans_le hx.1
    positivity
  · have : 0 < x := ha0.trans_le hx.1
    positivity
  · refine ⟨hz.2.1, hz.2.2, large_far hκ hz.1.1 hz.1.2 (ha.trans hz.2.1) hq hq1 ?_ hv hv1⟩
    rw [← Real.sqrt_sq (by positivity : 0 ≤ q * κ), ← hb]
    exact Real.sqrt_le_sqrt hz.2.2
  · have h1 := far_integral (g := 0.1006 / (2 * v) * (16 / 3) * κ) (h := 18 / v / κ) ha0 hab (by positivity)
      (by positivity)
    refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_)) (h1.trans ?_)
    · have : 0 < x := ha0.trans hx.1
      congr 1
      field_simp
      ring
    · refine ENNReal.ofReal_le_ofReal ?_
      have h2 : 2 / 3 * (0.1006 / (2 * v) * (16 / 3) * κ) * √a / a ^ 2 ≤ 0.17885 / v * κ * √a / a ^ 2 := by
        have : 2 / 3 * (0.1006 / (2 * v) * (16 / 3) * κ) = (2 / 3 * 0.1006 / 2 * (16 / 3)) / v * κ := by field_simp
        rw [this]
        gcongr
        norm_num
      have h3 : 2 * (18 / v / κ) * √a / a = 36 / v / κ * √a / a := by ring
      rw [h3]
      linarith

/-- The four parts together: the integral over `A ≤ B` is at most `0.85 |K|`. -/
theorem large_half {κ : ℝ} (hκ : 100 ≤ κ) :
    ∫⁻ z in dSet κ ∩ {z | z.1 ≤ z.2}, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2)) ≤ ENNReal.ofReal (0.85 * κ) := by
  have hκ0 : 0 < κ := by linarith
  have hk : 10000 ≤ κ ^ 2 := by nlinarith
  have hi : κ⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hκ0 (by norm_num)]; norm_num; exact hκ
  have hi0 : 0 < κ⁻¹ := by positivity
  let T := dSet κ ∩ {z : ℝ × ℝ | z.1 ≤ z.2}
  have hsub : T ⊆ (T ∩ {z | z.1 ∈ Icc 0 1.1}) ∪ (T ∩ {z | z.1 ∈ Icc 1.1 ((1 / 10 * κ) ^ 2)})
      ∪ (T ∩ {z | z.1 ∈ Icc ((1 / 10 * κ) ^ 2) ((1 / 2 * κ) ^ 2)})
      ∪ (dSet κ ∩ {z | (κ / 2) ^ 2 ≤ z.1 ∧ z.1 ≤ z.2}) := by
    intro z hz
    have h0 : 0 < z.1 := hz.1.1
    rcases le_total z.1 1.1 with h1 | h1
    · exact Or.inl (Or.inl (Or.inl ⟨hz, h0.le, h1⟩))
    rcases le_total z.1 ((1 / 10 * κ) ^ 2) with h2 | h2
    · exact Or.inl (Or.inl (Or.inr ⟨hz, h1, h2⟩))
    rcases le_total z.1 ((1 / 2 * κ) ^ 2) with h3 | h3
    · exact Or.inl (Or.inr ⟨hz, h2, h3⟩)
    · refine Or.inr ⟨hz.1, ?_, hz.2⟩
      have : (κ / 2) ^ 2 = (1 / 2 * κ) ^ 2 := by ring
      rw [this]; exact h3
  have p1 : ∫⁻ z in T ∩ {z | z.1 ∈ Icc 0 1.1}, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2)) ≤ ENNReal.ofReal (0.48 * κ) := by
    refine (region_band hκ0 ((measurableSet_half κ).inter (measurable_fst measurableSet_Icc))
      (fun z hz => hz.1.1) (g := fun _ => 0.174 / κ ^ 2) (h := fun _ => 13 / κ ^ 2)
      (by fun_prop) (by fun_prop) (a := 0) (b := 1.1) le_rfl (fun x _ => by positivity) (fun x _ => by positivity)
      (fun z hz => ⟨hz.2.1, hz.2.2, large_near hκ hz.1.1 hz.1.2 hz.2.2⟩)).trans ?_
    have h1 := near_integral (g := 0.928 * κ) (h := 52 * κ⁻¹) (by positivity) (by positivity)
    refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_)) (h1.trans ?_)
    · congr 1
      field_simp
      ring
    · refine ENNReal.ofReal_le_ofReal ?_
      nlinarith
  have hb1 : (1.1 : ℝ) ≤ (1 / 10 * κ) ^ 2 := by rw [mul_pow]; linarith
  have p2 : ∫⁻ z in T ∩ {z | z.1 ∈ Icc 1.1 ((1 / 10 * κ) ^ 2)}, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2))
      ≤ ENNReal.ofReal (0.35 * κ) := by
    refine (large_far_part (q := 1 / 10) (v := 0.465) hκ le_rfl hb1 (by norm_num) (by norm_num) rfl (by norm_num)
      (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : √1.1 ≤ (1.0489 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    calc 0.17885 / 0.465 * κ * √1.1 / 1.1 ^ 2 + 36 / 0.465 / κ * √1.1 / 1.1
        ≤ 0.17885 / 0.465 * κ * 1.0489 / 1.1 ^ 2 + 36 / 0.465 / κ * 1.0489 / 1.1 := by gcongr
      _ = (0.17885 / 0.465 * 1.0489 / 1.1 ^ 2) * κ + (36 / 0.465 * 1.0489 / 1.1) * κ⁻¹ := by ring
      _ ≤ 0.35 * κ := by norm_num; nlinarith
  have p3 : ∫⁻ z in T ∩ {z | z.1 ∈ Icc ((1 / 10 * κ) ^ 2) ((1 / 2 * κ) ^ 2)}, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2))
      ≤ ENNReal.ofReal (0.01 * κ) := by
    refine (large_far_part (q := 1 / 2) (v := 0.145) hκ hb1 (by gcongr; norm_num) (by norm_num) (by norm_num) rfl
      (by norm_num) (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.sqrt_sq (by positivity)]
    have e1 : 0.17885 / 0.145 * κ * (1 / 10 * κ) / ((1 / 10 * κ) ^ 2) ^ 2
        + 36 / 0.145 / κ * (1 / 10 * κ) / (1 / 10 * κ) ^ 2
        = (0.17885 / 0.145 * 1000) * κ⁻¹ ^ 2 + (360 / 0.145) * κ⁻¹ ^ 2 := by field_simp; ring
    rw [e1]
    have : (κ ^ 2)⁻¹ ≤ 1 / 10000 := by rw [← inv_pow]; nlinarith
    norm_num
    linarith
  have p4 : ∫⁻ z in dSet κ ∩ {z | (κ / 2) ^ 2 ≤ z.1 ∧ z.1 ≤ z.2}, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2))
      ≤ ENNReal.ofReal (0.01 * κ) := by
    have hw0 : 0 ≤ 1.822 / (κ / 2) ^ 3 := by positivity
    have hw1 : 1.822 / (κ / 2) ^ 3 ≤ 0.01 := by
      rw [div_le_iff₀ (by positivity)]
      have : (50 : ℝ) ^ 3 ≤ (κ / 2) ^ 3 := by gcongr; linarith
      linarith
    have hth : theta0 = 0.348 := rfl
    have hV : 0.15 * κ ^ 2 ≤ 2 * (κ / 2) ^ 2 - 2 - theta0 * κ ^ 2
        - theta0 * (1.822 / (κ / 2) ^ 3 * (2 * κ + 1.822 / (κ / 2) ^ 3)) := by
      have h1 : 1.822 / (κ / 2) ^ 3 * (2 * κ + 1.822 / (κ / 2) ^ 3) ≤ 0.01 * (2 * κ + 0.01) := by gcongr
      rw [hth]
      nlinarith
    refine (tail_bound κ (κ / 2) hκ0 (by linarith) (lt_of_lt_of_le (by positivity) hV)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    calc _ ≤ theta0 ^ 2 * (2 * κ + 0.01 * κ) ^ 2 * 3.32 * κ * (2 / (κ / 2) ^ 3 + κ / (2 * (κ / 2) ^ 4))
          / (4 * (0.15 * κ ^ 2)) := by
          have h3 : 1.822 / (κ / 2) ^ 3 ≤ 0.01 * κ := by linarith
          have : 0 ≤ theta0 := by rw [hth]; norm_num
          gcongr
      _ = (0.348 ^ 2 * 2.01 ^ 2 * 3.32 * 24 / 0.6) * κ⁻¹ ^ 2 := by rw [hth]; field_simp; ring
      _ ≤ 0.01 * κ := by
          have : (κ ^ 2)⁻¹ ≤ 1 / 10000 := by rw [← inv_pow]; nlinarith
          norm_num
          linarith
  calc _ ≤ _ := lintegral_mono_set hsub
    _ ≤ _ := (lintegral_union_le _ _ _).trans (add_le_add_left ((lintegral_union_le _ _ _).trans
        (add_le_add_left (lintegral_union_le _ _ _) _)) _)
    _ ≤ ENNReal.ofReal (0.48 * κ) + ENNReal.ofReal (0.35 * κ) + ENNReal.ofReal (0.01 * κ)
        + ENNReal.ofReal (0.01 * κ) := by
        gcongr
    _ = ENNReal.ofReal (0.85 * κ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Large `|K|`. -/
theorem gInt_large : ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 100 ≤ κ →
    gInt κ ≤ ENNReal.ofReal (pInt κ - c * κ) := by
  refine ⟨1 / 10, by norm_num, fun κ hκ => ?_⟩
  refine (gInt_le_half κ).trans ((mul_le_mul_right (large_half hκ) 2).trans ?_)
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold pInt
  rw [ite_eq_right (by linarith)]
  linarith

end HubbardFerro.Cert3D
