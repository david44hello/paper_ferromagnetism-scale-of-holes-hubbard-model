-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.SmallOut
public import HubbardFerro.Cert3D.Corner

/-! # Small `|K|`: both points inside the ball

Here `ξ` is small, and `phi` is about `0.0008 d⁴ / (d + 3.17 s)³` with `s = 1 - B` and `d = B - A ≥ 0`. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set
open scoped ENNReal

/-- The estimate with `a = √(1 - A)`, `b = √(1 - B)` and `N` between `0` and its upper bound. -/
private theorem in_alg {a b k d s N : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (hs : s = b ^ 2) (hd : d = a ^ 2 - b ^ 2)
    (hs0 : 0 < s) (hk0 : 0 ≤ k) (hk : k ≤ 0.0001) (ha1 : a ≤ 1) (hN0 : 0 ≤ N)
    (hN : N ≤ 0.038025 * ((a - b) ^ 2 + k * (a * b))) :
    (N + 0.348 * k) ^ 2 / (4 * (d + 2 * s - N))
      ≤ 0.0008 * d ^ 4 / (d + 3.17 * s) ^ 3 + 0.08 * k ^ 2 / (d + s) := by
  have ha : 0 ≤ a := hb.trans hab
  have hd0 : 0 ≤ d := by rw [hd]; nlinarith
  have hP : 0 < d + 2 * s := by linarith
  have hP2 : d + 2 * s = a ^ 2 + b ^ 2 := by rw [hd, hs]; ring
  have hab0 : 0 ≤ a * b := mul_nonneg ha hb
  have hab1 : a * b ≤ 1 := by nlinarith
  have e1 : (a - b) ^ 2 ≤ d + 2 * s := by rw [hP2]; nlinarith
  have e2 : a * b ≤ (d + 2 * s) / 2 := by rw [hP2]; nlinarith [sq_nonneg (a - b)]
  have hkab : k * (a * b) ≤ 0.0001 * ((d + 2 * s) / 2) := by gcongr
  have hU : 0.96 * (d + 2 * s) ≤ d + 2 * s - N := by linarith
  have hkab' : k * (a * b) ≤ k := by nlinarith
  have hx : (N + 0.348 * k) ^ 2 ≤ 0.0029 * (a - b) ^ 4 + 0.2981 * k ^ 2 := by
    have h1 : N + 0.348 * k ≤ 0.038025 * (a - b) ^ 2 + 0.386025 * k := by linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : 0 ≤ (0.038025 * (a - b) ^ 2 - 0.386025 * k) ^ 2 := sq_nonneg _
    have h4 : 0 ≤ (a - b) ^ 4 := by positivity
    have h5 : 0 ≤ k ^ 2 := by positivity
    nlinarith
  have hq : (a - b) ^ 4 * (d + 4 * s) ^ 2 ≤ d ^ 4 := by
    have h1 : (a - b) ^ 2 * (d + 4 * s) ≤ d ^ 2 := by
      have h2 : d + 4 * s ≤ (a + b) ^ 2 := by rw [hd, hs]; nlinarith
      calc (a - b) ^ 2 * (d + 4 * s) ≤ (a - b) ^ 2 * (a + b) ^ 2 := by gcongr
        _ = d ^ 2 := by rw [hd]; ring
    have h3 := pow_le_pow_left₀ (by positivity) h1 2
    calc (a - b) ^ 4 * (d + 4 * s) ^ 2 = ((a - b) ^ 2 * (d + 4 * s)) ^ 2 := by ring
      _ ≤ (d ^ 2) ^ 2 := h3
      _ = _ := by ring
  have h6 := cube_mean hs0.le hd0
  calc (N + 0.348 * k) ^ 2 / (4 * (d + 2 * s - N))
      ≤ (0.0029 * (a - b) ^ 4 + 0.2981 * k ^ 2) / (4 * (0.96 * (d + 2 * s))) := by gcongr
    _ = 0.0029 * (a - b) ^ 4 / (4 * (0.96 * (d + 2 * s))) + 0.2981 * k ^ 2 / (4 * (0.96 * (d + 2 * s))) := add_div _ _ _
    _ ≤ _ := by
        refine add_le_add ?_ ?_
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc 0.0029 * (a - b) ^ 4 * (d + 3.17 * s) ^ 3
              ≤ 0.0029 * (a - b) ^ 4 * ((d + 4 * s) ^ 2 * (d + 2 * s)) := by gcongr
            _ = 0.0029 * ((a - b) ^ 4 * (d + 4 * s) ^ 2) * (d + 2 * s) := by ring
            _ ≤ 0.0029 * d ^ 4 * (d + 2 * s) := by gcongr
            _ ≤ 0.003072 * d ^ 4 * (d + 2 * s) := by gcongr; norm_num
            _ = _ := by ring
        · calc 0.2981 * k ^ 2 / (4 * (0.96 * (d + 2 * s))) ≤ 0.2981 * k ^ 2 / (4 * (0.96 * (d + s))) := by
                gcongr; linarith
            _ = (0.2981 / 3.84) * k ^ 2 / (d + s) := by field_simp; ring
            _ ≤ _ := by gcongr; norm_num

theorem in_point {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 100) {z : ℝ × ℝ} (hz : z ∈ dSet κ) (h1 : z.1 ≤ z.2)
    (h2 : z.2 < 1) :
    z.2 - z.1 ≤ 2.01 * κ ∧
      phi z.1 z.2 (κ ^ 2) ≤ outMaj 0.0008 0 (1 - z.2) (z.2 - z.1) + 0.08 * (κ ^ 2) ^ 2 / ((z.2 - z.1) + (1 - z.2)) := by
  have hN0 := nSide_nonneg true true hz
  obtain ⟨A, B⟩ := z
  obtain ⟨hA, hd⟩ := hz
  simp only at *
  have hk : κ ^ 2 ≤ 0.01 * κ := by nlinarith
  have hk1 : κ ^ 2 ≤ 0.0001 := by nlinarith
  have hk0 : 0 < κ ^ 2 := by positivity
  have hs : B - A ≤ 2.01 * κ := by
    have h3 : (B - A - κ ^ 2) ^ 2 ≤ (2 * κ) ^ 2 := by nlinarith
    have := (abs_le.1 (abs_le_of_sq_le_sq h3 (by positivity))).2
    linarith
  refine ⟨hs, ?_⟩
  have hA1 : A < 1 := by linarith
  have ha0 := Real.sqrt_nonneg (1 - A)
  have hb0 := Real.sqrt_nonneg (1 - B)
  have ha2 : √(1 - A) ^ 2 = 1 - A := Real.sq_sqrt (by linarith)
  have hb2 : √(1 - B) ^ 2 = 1 - B := Real.sq_sqrt (by linarith)
  have hab : √(1 - B) ≤ √(1 - A) := Real.sqrt_le_sqrt (by linarith)
  have ha1 : √(1 - A) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hNe : nSide true true A B (κ ^ 2) = 0.038025 * (A * √(1 - A) ^ 2 + B * √(1 - B) ^ 2
      - √(1 - A) * √(1 - B) * (A + B - κ ^ 2)) := by
    simp only [nSide, ySide, sgn2, yIn, Bool.cond_true, beq_self_eq_true]
    ring
  have hphi : phi A B (κ ^ 2) = (nSide true true A B (κ ^ 2) + 0.348 * κ ^ 2) ^ 2
      / (4 * ((B - A) + 2 * (1 - B) - nSide true true A B (κ ^ 2))) := by
    have e1 : decide (A < 1) = true := by simp [hA1]
    have e2 : decide (B < 1) = true := by simp [h2]
    unfold phi phiSide
    rw [e1, e2]
    simp only [bSide, uSide, eSide, Bool.and_self, Bool.cond_true]
    have hth : theta0 = 0.348 := rfl
    rw [hth]
    congr 2
    ring
  have hN : nSide true true A B (κ ^ 2)
      ≤ 0.038025 * ((√(1 - A) - √(1 - B)) ^ 2 + κ ^ 2 * (√(1 - A) * √(1 - B))) := by
    rw [hNe]
    generalize √(1 - A) = a at *
    generalize √(1 - B) = b at *
    have h3 : 0 ≤ (a - b) * ((1 - A) * a - (1 - B) * b) := by
      refine mul_nonneg (by linarith) ?_
      have : (1 - B) * b ≤ (1 - A) * a := by gcongr
      linarith
    nlinarith
  rw [hphi]
  have hmaj : outMaj 0.0008 0 (1 - B) (B - A) = 0.0008 * (B - A) ^ 4 / ((B - A) + 3.17 * (1 - B)) ^ 3 := by
    unfold outMaj; ring
  rw [hmaj]
  exact in_alg hb0 hab hb2.symm (by rw [ha2, hb2]; ring) (by linarith) hk0.le hk1 ha1 hN0 hN

/-- The part of the integral with both points inside. -/
theorem in_half {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 100) :
    ∫⁻ z in dSet κ ∩ {z | z.1 ≤ z.2} ∩ {z | z.2 < 1}, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2))
      ≤ ENNReal.ofReal (0.001 * κ ^ 3) := by
  have hm : Measurable fun p : ℝ × ℝ => outMaj 0.0008 0 p.1 p.2 := by unfold outMaj; fun_prop
  refine (region_in ((measurableSet_half κ).inter (measurableSet_lt measurable_snd measurable_const)) (a := 1)
    (D := 2.01 * κ) (Q := fun s d => outMaj 0.0008 0 s d + 0.08 * (κ ^ 2) ^ 2 / (d + s))
    (hm.add (by fun_prop)) fun z hz => ?_).trans ?_
  · obtain ⟨h1, h2⟩ := in_point hκ0 hκ hz.1.1 hz.1.2 hz.2
    have h3 : z.1 ≤ z.2 := hz.1.2
    have h4 : z.2 < 1 := hz.2
    have h5 : 0 < z.1 := hz.1.1.1
    exact ⟨by linarith, by linarith, by linarith, h1, h2⟩
  · refine (iter_add hm).trans ((add_le_add (outMaj_integral (by norm_num) le_rfl (by norm_num) (by positivity))
      (inv_integral (by positivity) (by norm_num) le_rfl (by positivity) (by linarith))).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : 0 < κ ^ 3 := by positivity
    have h3 : κ ^ 3 * κ ≤ κ ^ 3 * (1 / 100) := by gcongr
    have e : 0.0008 * (0.0526 * (2.01 * κ) ^ 3 + 0 * (0.0519 * (2.01 * κ) ^ 4)) + 0.3 * (0.08 * (κ ^ 2) ^ 2)
        = (0.0008 * 0.0526 * 2.01 ^ 3) * κ ^ 3 + 0.024 * (κ ^ 3 * κ) := by ring
    rw [e]
    norm_num at *
    linarith

end HubbardFerro.Cert3D
