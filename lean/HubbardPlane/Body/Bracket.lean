-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Body.NoiseInt
public import HubbardPlane.Body.Scales
public import HubbardPlane.Flip.Hops
public import HubbardPlane.Jump.Main
public import HubbardPlane.Wall.Marks
import all HubbardDoping.Body.Bonds
import all HubbardDoping.Body.Reduce

/-! # The energies integrated over the labels (Appendix A.7, Step 1) -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body
open MeasureTheory

/-! ### Arithmetic and integration helpers -/

section Arith

private lemma br_div_anti {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) : a / c ≤ a / b := by
  have hc : 0 < c := by linarith
  rw [div_le_iff₀ hc]
  have h1 : a / b * b ≤ a / b * c := mul_le_mul_of_nonneg_left hbc (by positivity)
  have h2 : a / b * b = a := div_mul_cancel₀ a hb.ne'
  linarith

private lemma br_scale {C t κ k h : ℝ} (ht : 0 < t) :
    C / t * ((κ ^ 2 + 1 / t ^ 2) * t ^ 2 * k + h / t ^ 4) =
      C * κ ^ 2 * t * k + C / t * k + C / t * (h / t ^ 4) := by
  field_simp

/-- The hypothesis on the weak bonds in Proposition A.2. -/
private lemma br_weak_arith {C₆ t κ k kw W h : ℝ} (hC₆ : 0 < C₆) (hκ : 0 < κ) (ht : 1 ≤ t)
    (hk : 0 ≤ k) (hkw : kw ≤ k) (hh : 0 ≤ h)
    (h1 : 8 / κ ≤ t) (h2 : C₆ * κ ≤ 1 / 8) (h3 : 4 * C₆ / κ ≤ t) (h4 : C₆ ≤ t)
    (hW : W ≤ 2 * kw + (C₆ * κ ^ 2 * t * k + C₆ / t * k + C₆ / t * (h / t ^ 4))) :
    W ≤ κ * t * k + h / t ^ 4 := by
  have ht0 : 0 < t := by linarith
  have hH : 0 ≤ h / t ^ 4 := by positivity
  have hκtk : 0 ≤ κ * t * k := by positivity
  have e1 : 2 * k ≤ 1 / 4 * (κ * t * k) := by
    have hκt : 8 ≤ κ * t := by
      have := (div_le_iff₀ hκ).1 h1
      linarith
    have := mul_le_mul_of_nonneg_right hκt hk
    linarith
  have e2 : C₆ * κ ^ 2 * t * k ≤ 1 / 8 * (κ * t * k) := by
    have := mul_le_mul_of_nonneg_right h2 hκtk
    calc C₆ * κ ^ 2 * t * k = C₆ * κ * (κ * t * k) := by ring
      _ ≤ _ := this
  have e3 : C₆ / t * k ≤ 1 / 4 * (κ * t * k) := by
    have hC1 : C₆ / t ≤ C₆ := (div_le_iff₀ ht0).2 (by nlinarith)
    have hC2 : 4 * C₆ ≤ κ * t := by
      have := (div_le_iff₀ hκ).1 h3
      linarith
    have hC3 : C₆ / t ≤ 1 / 4 * (κ * t) := by linarith
    have := mul_le_mul_of_nonneg_right hC3 hk
    linarith
  have e4 : C₆ / t * (h / t ^ 4) ≤ 1 * (h / t ^ 4) := by
    have hCt : C₆ / t ≤ 1 := (div_le_one ht0).2 h4
    exact mul_le_mul_of_nonneg_right hCt hH
  linarith

/-- The bound on the average of `energyA`. -/
private lemma br_A_arith {C C₈ C' δ ε l k ki G FD J h : ℝ}
    (hC : 3000 * (C₈ + 1) ≤ C) (hC₈ : 0 < C₈) (hC' : 0 < C')
    (hδ : 0 < δ) (hδC : δ < 1 / C) (hε : 0 < ε) (hl : 0 < l)
    (hk : 0 ≤ k) (hki : ki ≤ k) (hG : 0 ≤ G) (hh : 0 ≤ h)
    (hFD : FD + (1 - δ) * alpha2 * G ≤ ki)
    (hJ : J ≤ (1 + C₈ * δ) * G + C₈ * δ * k + C' / l ^ 5 * h)
    (hC'l : C' / l ^ 5 ≤ δ * ε ^ 2) :
    FD + alpha0 * J ≤ (1 + C * δ) * k + C * δ * ε ^ 2 * h := by
  have ha0 : 0 ≤ alpha0 := by unfold alpha0; norm_num
  have ha01 : alpha0 ≤ 1 := by unfold alpha0; norm_num
  have hC0 : 0 < C := by linarith
  have hδ1 : 3000 * (C₈ * δ) + 3000 * δ ≤ 1 := by
    have h1 : δ * C ≤ 1 := ((lt_div_iff₀ hC0).1 hδC).le
    have h2 : δ * (3000 * (C₈ + 1)) ≤ δ * C := mul_le_mul_of_nonneg_left hC hδ.le
    linarith [show 3000 * (C₈ * δ) + 3000 * δ = δ * (3000 * (C₈ + 1)) by ring]
  have hGcoef : alpha0 * (1 + C₈ * δ) ≤ (1 - δ) * alpha2 := by
    have hC8δ : 0 ≤ C₈ * δ := by positivity
    unfold alpha0 alpha2
    linarith
  have e1 : alpha0 * J ≤ alpha0 * ((1 + C₈ * δ) * G + C₈ * δ * k + C' / l ^ 5 * h) :=
    mul_le_mul_of_nonneg_left hJ ha0
  have e2 : alpha0 * (1 + C₈ * δ) * G ≤ (1 - δ) * alpha2 * G :=
    mul_le_mul_of_nonneg_right hGcoef hG
  have e3 : alpha0 * (C₈ * δ * k) ≤ C * δ * k := by
    have h1 : alpha0 * C₈ ≤ C := by linarith [mul_le_mul_of_nonneg_right ha01 hC₈.le]
    have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ δ * k by positivity)
    linarith [show alpha0 * (C₈ * δ * k) = alpha0 * C₈ * (δ * k) by ring,
              show C * δ * k = C * (δ * k) by ring]
  have e4 : alpha0 * (C' / l ^ 5 * h) ≤ C * δ * ε ^ 2 * h := by
    have h1 : C' / l ^ 5 * h ≤ δ * ε ^ 2 * h := mul_le_mul_of_nonneg_right hC'l hh
    have h2 : alpha0 * (C' / l ^ 5 * h) ≤ 1 * (δ * ε ^ 2 * h) :=
      mul_le_mul ha01 h1 (by positivity) zero_le_one
    have h3 : 1 ≤ C := by linarith
    have h4 : 1 * (δ * ε ^ 2 * h) ≤ C * (δ * ε ^ 2 * h) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    linarith [show C * δ * ε ^ 2 * h = C * (δ * ε ^ 2 * h) by ring]
  linarith [show alpha0 * ((1 + C₈ * δ) * G + C₈ * δ * k + C' / l ^ 5 * h) =
      alpha0 * (1 + C₈ * δ) * G + alpha0 * (C₈ * δ * k) + alpha0 * (C' / l ^ 5 * h) by ring]

/-- The bound on `δ` times the average of `energyB`. -/
private lemma br_B_arith {C C₆ δ κ ε t k kw W₁ W₂ M h : ℝ}
    (hC : C₆ + 3 ≤ C) (hC₆ : 0 < C₆) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκ : 0 < κ) (hκδ : κ ≤ δ ^ 2) (hε : 0 < ε) (ht : 1 ≤ t)
    (hk : 0 ≤ k) (hkw : kw ≤ k) (hh : 0 ≤ h)
    (hl1 : 2 / δ ^ 3 ≤ t) (hl2 : C₆ / δ ^ 3 ≤ t)
    (hl5_1 : 1 / t ^ 5 ≤ ε ^ 2) (hl5_2 : C₆ / δ ^ 3 / t ^ 5 ≤ ε ^ 2)
    (hW : W₁ ≤ W₂)
    (hW₂ : W₂ ≤ 2 * kw + (C₆ * κ ^ 2 * t * k + C₆ / t * k + C₆ / t * (h / t ^ 4)))
    (hM : M ≤ C₆ / κ ^ 4 * (t ^ 2 * k + h / t ^ 4)) :
    δ * (1 / (δ ^ 3 * t) * W₁ + κ ^ 4 / (C₆ * t ^ 2) * M) ≤ C * δ * (k + ε ^ 2 * h) := by
  have ht0 : 0 < t := by linarith
  have hw0 : 0 ≤ 1 / (δ ^ 2 * t) := by positivity
  have h1 : δ * (1 / (δ ^ 3 * t) * W₁) = 1 / (δ ^ 2 * t) * W₁ := by field_simp
  have h2 : δ * (κ ^ 4 / (C₆ * t ^ 2) * M) ≤ δ * (k + h / t ^ 6) := by
    have hm0 : δ * (κ ^ 4 / (C₆ * t ^ 2) * M) = δ * (κ ^ 4 / (C₆ * t ^ 2)) * M := by ring
    have hm1 := mul_le_mul_of_nonneg_left hM (show 0 ≤ δ * (κ ^ 4 / (C₆ * t ^ 2)) by positivity)
    have hm2 : δ * (κ ^ 4 / (C₆ * t ^ 2)) * (C₆ / κ ^ 4 * (t ^ 2 * k + h / t ^ 4)) = δ * (k + h / t ^ 6) := by
      field_simp
    linarith
  have h3 : 1 / (δ ^ 2 * t) * W₁ ≤
      2 / (δ ^ 2 * t) * k + C₆ * (κ ^ 2 / δ ^ 2) * k + C₆ / (δ ^ 2 * t ^ 2) * k + C₆ / (δ ^ 2 * t ^ 6) * h := by
    have hw1 : 1 / (δ ^ 2 * t) * W₁ ≤
        1 / (δ ^ 2 * t) * (2 * k + (C₆ * κ ^ 2 * t * k + C₆ / t * k + C₆ / t * (h / t ^ 4))) :=
      mul_le_mul_of_nonneg_left (hW.trans (hW₂.trans (by linarith))) hw0
    have hw2 : 1 / (δ ^ 2 * t) * (2 * k + (C₆ * κ ^ 2 * t * k + C₆ / t * k + C₆ / t * (h / t ^ 4))) =
        2 / (δ ^ 2 * t) * k + C₆ * (κ ^ 2 / δ ^ 2) * k + C₆ / (δ ^ 2 * t ^ 2) * k + C₆ / (δ ^ 2 * t ^ 6) * h := by
      field_simp
      ring
    linarith
  have ht56 : t ^ 5 ≤ t ^ 6 := by
    have : t ^ 5 * 1 ≤ t ^ 5 * t := mul_le_mul_of_nonneg_left ht (by positivity)
    linarith [show t ^ 5 * t = t ^ 6 by ring]
  have t1 : 2 / (δ ^ 2 * t) ≤ δ := by
    rw [div_le_iff₀ (by positivity : 0 < δ ^ 2 * t)]
    have := (div_le_iff₀ (by positivity : 0 < δ ^ 3)).1 hl1
    linarith [show δ * (δ ^ 2 * t) = t * δ ^ 3 by ring]
  have t2 : κ ^ 2 / δ ^ 2 ≤ δ := by
    have hκ2 : κ ^ 2 ≤ (δ ^ 2) ^ 2 := pow_le_pow_left₀ hκ.le hκδ 2
    have hδ3 : δ ^ 2 ≤ δ := by nlinarith
    rw [div_le_iff₀ (by positivity : 0 < δ ^ 2)]
    have : (δ ^ 2) ^ 2 ≤ δ * δ ^ 2 := by
      calc (δ ^ 2) ^ 2 = δ ^ 2 * δ ^ 2 := by ring
        _ ≤ δ * δ ^ 2 := mul_le_mul_of_nonneg_right hδ3 (by positivity)
    linarith
  have t3 : C₆ / (δ ^ 2 * t ^ 2) ≤ δ := by
    rw [div_le_iff₀ (by positivity : 0 < δ ^ 2 * t ^ 2)]
    have h0 : C₆ ≤ t * δ ^ 3 := (div_le_iff₀ (by positivity : 0 < δ ^ 3)).1 hl2
    have htt : t ≤ t ^ 2 := by nlinarith
    have h1' : t * δ ^ 3 ≤ t ^ 2 * δ ^ 3 := mul_le_mul_of_nonneg_right htt (by positivity)
    linarith [show δ * (δ ^ 2 * t ^ 2) = t ^ 2 * δ ^ 3 by ring]
  have t4 : C₆ / (δ ^ 2 * t ^ 6) ≤ δ * ε ^ 2 := by
    have hdiv : C₆ / (δ ^ 2 * t ^ 6) ≤ C₆ / (δ ^ 2 * t ^ 5) :=
      br_div_anti hC₆.le (by positivity) (mul_le_mul_of_nonneg_left ht56 (by positivity))
    have hEq : C₆ / (δ ^ 2 * t ^ 5) = δ * (C₆ / δ ^ 3 / t ^ 5) := by field_simp
    have hmul : δ * (C₆ / δ ^ 3 / t ^ 5) ≤ δ * ε ^ 2 := mul_le_mul_of_nonneg_left hl5_2 hδ.le
    linarith
  have t5 : 1 / t ^ 6 ≤ ε ^ 2 := by
    have hdiv : 1 / t ^ 6 ≤ 1 / t ^ 5 := br_div_anti zero_le_one (by positivity) ht56
    linarith
  have e1 : 2 / (δ ^ 2 * t) * k ≤ δ * k := mul_le_mul_of_nonneg_right t1 hk
  have e2 : C₆ * (κ ^ 2 / δ ^ 2) * k ≤ C₆ * δ * k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t2 hC₆.le) hk
  have e3 : C₆ / (δ ^ 2 * t ^ 2) * k ≤ δ * k := mul_le_mul_of_nonneg_right t3 hk
  have e4 : C₆ / (δ ^ 2 * t ^ 6) * h ≤ δ * ε ^ 2 * h := mul_le_mul_of_nonneg_right t4 hh
  have e5 : δ * (h / t ^ 6) ≤ δ * ε ^ 2 * h := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t5 hh) hδ.le
    linarith [show δ * (1 / t ^ 6 * h) = δ * (h / t ^ 6) by ring,
              show δ * (ε ^ 2 * h) = δ * ε ^ 2 * h by ring]
  have e6 : (C₆ + 3) * (δ * k) ≤ C * (δ * k) := mul_le_mul_of_nonneg_right hC (by positivity)
  have e7 : 2 * (δ * ε ^ 2 * h) ≤ C * (δ * ε ^ 2 * h) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith [show δ * (1 / (δ ^ 3 * t) * W₁ + κ ^ 4 / (C₆ * t ^ 2) * M) =
      δ * (1 / (δ ^ 3 * t) * W₁) + δ * (κ ^ 4 / (C₆ * t ^ 2) * M) by ring,
    show C * δ * (k + ε ^ 2 * h) = C * (δ * k) + C * (δ * ε ^ 2 * h) by ring,
    show (C₆ + 3) * (δ * k) = δ * k + C₆ * δ * k + δ * k + δ * k by ring,
    show δ * (k + h / t ^ 6) = δ * k + δ * (h / t ^ 6) by ring]

/-- The bound on `D` times the average of `energyC`. -/
private lemma br_C_arith {C C₆ C₇ C₉ D c δ ε t s₀ S F E k h : ℝ}
    (hC : 1 ≤ C) (hC₆ : 0 < C₆) (hC₇ : 0 < C₇) (hC₉ : 0 < C₉)
    (hD : 1 ≤ D) (hc : 0 < c) (hδ : 0 < δ) (hε : 0 < ε) (ht : 1 ≤ t)
    (hs₀ : c / ε ≤ s₀) (hk : 0 ≤ k) (hh : 0 ≤ h)
    (hS : S ≤ C₉ / t ^ 2 * h)
    (hF : F ≤ C₉ / t ^ 2 * k)
    (hE : E ≤ C₆ * (C₇ * (k / t + h / t ^ 5)))
    (hlk : D * (C₉ + C₆ * C₇) / δ ≤ t)
    (hl3 : 2 * D * C₉ / (c * δ) / t ^ 3 ≤ ε)
    (hl5 : 2 * D * C₆ * C₇ / δ / t ^ 5 ≤ ε ^ 2) :
    D * ((s₀ * t)⁻¹ * S + F + t⁻¹ * E) ≤ C * δ * (k + ε ^ 2 * h) := by
  have ht0 : 0 < t := by linarith
  have hD0 : 0 < D := by linarith
  have hs₀0 : 0 < s₀ := by
    have : 0 < c / ε := by positivity
    linarith
  have h1 : (s₀ * t)⁻¹ * S + F + t⁻¹ * E ≤
      C₉ / (s₀ * t ^ 3) * h + (C₉ + C₆ * C₇) / t ^ 2 * k + C₆ * C₇ / t ^ 6 * h := by
    have a1 : (s₀ * t)⁻¹ * S ≤ (s₀ * t)⁻¹ * (C₉ / t ^ 2 * h) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    have a2 : t⁻¹ * E ≤ t⁻¹ * (C₆ * (C₇ * (k / t + h / t ^ 5))) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    have a3 : (s₀ * t)⁻¹ * (C₉ / t ^ 2 * h) + C₉ / t ^ 2 * k + t⁻¹ * (C₆ * (C₇ * (k / t + h / t ^ 5))) =
        C₉ / (s₀ * t ^ 3) * h + (C₉ + C₆ * C₇) / t ^ 2 * k + C₆ * C₇ / t ^ 6 * h := by
      field_simp
      ring
    linarith
  have h2 : D * ((s₀ * t)⁻¹ * S + F + t⁻¹ * E) ≤
      D * (C₉ + C₆ * C₇) / t ^ 2 * k + (D * C₉ / (s₀ * t ^ 3) + D * C₆ * C₇ / t ^ 6) * h := by
    have b1 := mul_le_mul_of_nonneg_left h1 hD0.le
    have b2 : D * (C₉ / (s₀ * t ^ 3) * h + (C₉ + C₆ * C₇) / t ^ 2 * k + C₆ * C₇ / t ^ 6 * h) =
        D * (C₉ + C₆ * C₇) / t ^ 2 * k + (D * C₉ / (s₀ * t ^ 3) + D * C₆ * C₇ / t ^ 6) * h := by
      ring
    linarith
  have tk : D * (C₉ + C₆ * C₇) / t ^ 2 ≤ δ := by
    rw [div_le_iff₀ (by positivity : 0 < t ^ 2)]
    have h0 : D * (C₉ + C₆ * C₇) ≤ t * δ := (div_le_iff₀ hδ).1 hlk
    have htt : t ≤ t ^ 2 := by nlinarith
    have h1' : t * δ ≤ t ^ 2 * δ := mul_le_mul_of_nonneg_right htt hδ.le
    linarith
  have th1 : D * C₉ / (s₀ * t ^ 3) ≤ δ / 2 * ε ^ 2 := by
    have hs1 : 1 / s₀ ≤ ε / c := by
      rw [div_le_iff₀ hs₀0]
      have h0 : c ≤ s₀ * ε := (div_le_iff₀ hε).1 hs₀
      have h1' : c / c ≤ s₀ * ε / c := div_le_div_of_nonneg_right h0 hc.le
      have hcc : c / c = 1 := div_self hc.ne'
      have hsr : s₀ * ε / c = ε / c * s₀ := by ring
      linarith
    have ht1 : D * C₉ / t ^ 3 ≤ c * (δ / 2) * ε := by
      have h0 : 2 * D * C₉ / (c * δ) ≤ ε * t ^ 3 := (div_le_iff₀ (by positivity : 0 < t ^ 3)).1 hl3
      have h1' : 2 * D * C₉ ≤ ε * t ^ 3 * (c * δ) := (div_le_iff₀ (by positivity : 0 < c * δ)).1 h0
      rw [div_le_iff₀ (by positivity : 0 < t ^ 3)]
      linarith [show c * (δ / 2) * ε * t ^ 3 = ε * t ^ 3 * (c * δ) / 2 by ring]
    have hmul : (1 / s₀) * (D * C₉ / t ^ 3) ≤ (ε / c) * (c * (δ / 2) * ε) :=
      mul_le_mul hs1 ht1 (by positivity) (by positivity)
    have eL : (1 / s₀) * (D * C₉ / t ^ 3) = D * C₉ / (s₀ * t ^ 3) := by field_simp
    have eR : (ε / c) * (c * (δ / 2) * ε) = δ / 2 * ε ^ 2 := by field_simp
    linarith
  have th2 : D * C₆ * C₇ / t ^ 6 ≤ δ / 2 * ε ^ 2 := by
    have ht56 : t ^ 5 ≤ t ^ 6 := by
      have : t ^ 5 * 1 ≤ t ^ 5 * t := mul_le_mul_of_nonneg_left ht (by positivity)
      linarith [show t ^ 5 * t = t ^ 6 by ring]
    have hdiv : D * C₆ * C₇ / t ^ 6 ≤ D * C₆ * C₇ / t ^ 5 :=
      br_div_anti (by positivity) (by positivity) ht56
    have h0 : D * C₆ * C₇ / t ^ 5 = δ / 2 * (2 * D * C₆ * C₇ / δ / t ^ 5) := by field_simp
    have h1' : δ / 2 * (2 * D * C₆ * C₇ / δ / t ^ 5) ≤ δ / 2 * ε ^ 2 :=
      mul_le_mul_of_nonneg_left hl5 (by positivity)
    linarith
  have ek : D * (C₉ + C₆ * C₇) / t ^ 2 * k ≤ δ * k := mul_le_mul_of_nonneg_right tk hk
  have eh : (D * C₉ / (s₀ * t ^ 3) + D * C₆ * C₇ / t ^ 6) * h ≤ δ * ε ^ 2 * h := by
    have := mul_le_mul_of_nonneg_right
      (show D * C₉ / (s₀ * t ^ 3) + D * C₆ * C₇ / t ^ 6 ≤ δ * ε ^ 2 by linarith) hh
    linarith
  have eC : 1 * (δ * (k + ε ^ 2 * h)) ≤ C * (δ * (k + ε ^ 2 * h)) :=
    mul_le_mul_of_nonneg_right hC (by positivity)
  linarith [show C * δ * (k + ε ^ 2 * h) = C * (δ * (k + ε ^ 2 * h)) by ring,
            show 1 * (δ * (k + ε ^ 2 * h)) = δ * k + δ * ε ^ 2 * h by ring]

private lemma br_s0_ge {Dstar c δ ε t s₀ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hε : 0 < ε) (ht : 0 < t)
    (hD : 1 / (c * δ ^ 4) ≤ Dstar) (hS4 : Dstar * ε * t ≤ 1) (hs₀ : c / ε ≤ s₀) :
    t / δ ^ 4 ≤ s₀ := by
  have h1 : 1 / (c * δ ^ 4) * (ε * t) ≤ Dstar * (ε * t) :=
    mul_le_mul_of_nonneg_right hD (by positivity)
  have h2 : 1 / (c * δ ^ 4) * (ε * t) ≤ 1 := by
    have : Dstar * (ε * t) = Dstar * ε * t := by ring
    linarith
  have h3 : t / δ ^ 4 ≤ c / ε := by
    rw [div_le_iff₀ (by positivity : 0 < δ ^ 4)]
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ c * δ ^ 4 / ε by positivity)
    have eL : c * δ ^ 4 / ε * (1 / (c * δ ^ 4) * (ε * t)) = t := by field_simp
    have eR : c * δ ^ 4 / ε * 1 = c / ε * δ ^ 4 := by field_simp
    linarith
  linarith

private lemma br_beta_s0 {Dstar C₆ c δ κ ε t s₀ : ℝ} (hC₆ : 0 < C₆) (hc : 0 < c) (hδ : 0 < δ)
    (hκ : 0 < κ) (hε : 0 < ε) (ht : 0 < t)
    (hD : C₆ / (c * δ * κ ^ 4) ≤ Dstar) (hS3 : Dstar * ε * t ^ 2 ≤ 1) (hs₀ : c / ε ≤ s₀) :
    1 ≤ δ * (κ ^ 4 / (C₆ * t ^ 2)) * s₀ := by
  have h1 : C₆ / (c * δ * κ ^ 4) * (ε * t ^ 2) ≤ Dstar * (ε * t ^ 2) :=
    mul_le_mul_of_nonneg_right hD (by positivity)
  have h2 : C₆ / (c * δ * κ ^ 4) * (ε * t ^ 2) ≤ 1 := by
    have : Dstar * (ε * t ^ 2) = Dstar * ε * t ^ 2 := by ring
    linarith
  have h3 : 1 ≤ δ * (κ ^ 4 / (C₆ * t ^ 2)) * (c / ε) := by
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ δ * (κ ^ 4 / (C₆ * t ^ 2)) * (c / ε) by positivity)
    have eL : δ * (κ ^ 4 / (C₆ * t ^ 2)) * (c / ε) * (C₆ / (c * δ * κ ^ 4) * (ε * t ^ 2)) = 1 := by
      field_simp
    linarith
  have h4 : δ * (κ ^ 4 / (C₆ * t ^ 2)) * (c / ε) ≤ δ * (κ ^ 4 / (C₆ * t ^ 2)) * s₀ :=
    mul_le_mul_of_nonneg_left hs₀ (by positivity)
  linarith

private lemma br_sq_le {A c p : ℂ} (hp : ‖p‖ ≤ 1) : ‖A - p * c‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
  have h1 : ‖A - p * c‖ ≤ ‖A‖ + ‖c‖ := by
    have h2 : ‖p * c‖ ≤ ‖c‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hp
    have h3 := norm_sub_le A (p * c)
    linarith
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖A‖ - ‖c‖)]

private lemma br_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {φ ψ : Ω → ℝ} (h : Integrable φ μ)
    (h' : Integrable ψ μ) : Integrable (fun ω => φ ω + ψ ω) μ := h.add h'

private lemma br_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {φ ψ : Ω → ℝ} (h : Integrable φ μ)
    (h' : Integrable ψ μ) : Integrable (fun ω => φ ω - ψ ω) μ := h.sub h'

end Arith

variable {L : ℕ} [NeZero L]

/-- The free energy without the dipoles, and the energy of the jumps, for one label. -/
def energyA (b l : ℕ) (v : T2 L) (δ κ : ℝ) (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ Y : Finset (T2 L), (freeE l v ω (amplAt l v Y (amp sg f Y) ω) - (1 - δ) * kap0 * dipE b l v Y ω (amplAt l v Y (amp sg f Y) ω) +
    alpha0 * jumpSum κ l v Y ω (amplAt l v Y (amp sg f Y) ω) (nAmp l v Y (amp sg f Y) ω))

/-- The energy on the weak bonds and the weight of the marked sites. -/
def energyB (b l : ℕ) (v : T2 L) (κ w β₁ : ℝ) (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ Y : Finset (T2 L), (w * weakSum κ l v Y ω (amplAt l v Y (amp sg f Y) ω) + β₁ * markSum b κ l v Y ω (amplAt l v Y (amp sg f Y) ω))

/-- The noise. -/
def energyC (l s₀ : ℕ) (v : T2 L) (κ : ℝ) (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ Y : Finset (T2 L), (rawSize l v Y ω (nAmp l v Y (amp sg f Y) ω) / ((s₀ : ℝ) * l) + rawFree l v Y ω (nAmp l v Y (amp sg f Y) ω) +
    rawWeak κ l v Y ω (nAmp l v Y (amp sg f Y) ω) / l)

/-! ### Measurability and integrability -/

section Meas

private lemma br_meas_flipped (l : ℕ) (v y : T2 L) :
    Measurable fun ω : T2 L → Label (T2 L) => Flipped l v ω y :=
  measurableSet_setOfPred.1 (HubbardDoping.Body.measurable_label_set (V := T2 L) (cellIdx l v y) (fun B => y ∈ B))

private lemma br_meas_isolated (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (y : T2 L) :
    Measurable fun ω : T2 L → Label (T2 L) => Isolated b l v Y ω y := by
  unfold Isolated
  exact Measurable.forall fun z => Measurable.imp measurable_const
    (Measurable.and measurable_const (Measurable.and measurable_const
      (Measurable.imp measurable_const (br_meas_flipped l v z).not)))

private lemma br_meas_weakWall (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (I I' : T2 L) :
    Measurable fun ω : T2 L → Label (T2 L) => WeakWall κ l v Y ω I I' := by
  unfold WeakWall cellAngle
  exact Measurable.and measurable_const
    (Measurable.and
      (measurableSet_setOfPred.1 (HubbardDoping.Body.measurable_label_set (V := T2 L) I
        (fun B => (B.card : ℝ) ≤ κ ^ 2 * (l : ℝ))))
      (Measurable.and
        (measurableSet_setOfPred.1 (HubbardDoping.Body.measurable_label_set (V := T2 L) I'
          (fun B => (B.card : ℝ) ≤ κ ^ 2 * (l : ℝ))))
        (measurableSet_setOfPred.1 (measurableSet_le
          (HubbardDoping.Body.measurable_angle_labels (V := T2 L) I I') measurable_const))))

private lemma br_meas_weakB (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (a : Fin 2) (x : T2 L) :
    Measurable fun ω : T2 L → Label (T2 L) => WeakB κ l v Y ω a x := by
  unfold WeakB
  exact Measurable.and measurable_const (Measurable.and (br_meas_flipped l v x).not
    (Measurable.and (br_meas_flipped l v (x + ee a)).not
      (br_meas_weakWall κ l v Y (cellIdx l v x) (cellIdx l v (x + ee a)))))

private lemma br_meas_dropB (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (a : Fin 2) (x : T2 L) :
    Measurable fun ω : T2 L → Label (T2 L) => DropB κ l v Y ω a x := by
  unfold DropB
  exact Measurable.and (measurableSet_setOfPred.1 (HubbardDoping.Body.measurable_freeBond l v a x)).not
    (br_meas_weakB κ l v Y a x).not

private lemma br_meas_marked (b : ℕ) (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (x : T2 L) :
    Measurable fun ω : T2 L → Label (T2 L) => Marked b κ l v Y ω x := by
  unfold Marked
  exact Measurable.and (br_meas_flipped l v x).not (Measurable.exists fun a => Measurable.or
    (Measurable.and (br_meas_dropB κ l v Y a x)
      (Measurable.and (br_meas_flipped l v (x + ee a)) (br_meas_isolated b l v Y (x + ee a))).not)
    (Measurable.and (br_meas_dropB κ l v Y a (x - ee a))
      (Measurable.and (br_meas_flipped l v (x - ee a)) (br_meas_isolated b l v Y (x - ee a))).not))

private lemma br_meas_phase (l : ℕ) (v : T2 L) (a : Fin 2) (x : T2 L) :
    Measurable fun ω : T2 L → Label (T2 L) => bondPhase l v ω a x := by
  by_cases h : cellIdx l v x = cellIdx l v (x + Pi.single a 1)
  · have e : (fun ω : T2 L → Label (T2 L) => bondPhase l v ω a x) = fun _ => 1 := by
      funext ω
      unfold bondPhase
      rw [ite_eq_left h]
    rw [e]
    exact measurable_const
  · have e : (fun ω : T2 L → Label (T2 L) => bondPhase l v ω a x) = fun ω =>
        (fun p : Label (T2 L) × Label (T2 L) => wallPhase (dirVec p.1.1) (dirVec p.2.1))
          (ω (cellIdx l v x), ω (cellIdx l v (x + Pi.single a 1))) := by
      funext ω
      unfold bondPhase
      rw [ite_eq_right h]
    rw [e]
    exact HubbardDoping.Body.measurable_pair_apply _ HubbardDoping.Body.measurable_wallPhase _ _

omit [NeZero L] in
private lemma br_phase_le (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (a : Fin 2) (x : T2 L) :
    ‖bondPhase l v ω a x‖ ≤ 1 := by
  unfold bondPhase
  split_ifs
  · exact le_of_eq norm_one
  · exact HubbardDoping.Body.norm_wallPhase_le _ _

private lemma br_meas_ampl (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (x : T2 L) :
    Measurable fun ω : T2 L → Label (T2 L) => amplAt l v Y g ω x := by
  unfold amplAt
  exact HubbardDoping.Body.measurable_ampl _ _ _

private lemma br_int_ampl (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (hg : IsHoleFamily Y g)
    (x : T2 L) : Integrable (fun ω => ‖amplAt l v Y g ω x‖ ^ 2) (allMeasure (T2 L) (T2 L)) := by
  unfold amplAt
  exact (HubbardDoping.Body.integral_ampl _ _ _ (hg.2 x)).1

open Classical in
private lemma br_int_weak (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (hg : IsHoleFamily Y g) (a : Fin 2) (x : T2 L) :
    Integrable (fun ω => if WeakB κ l v Y ω a x then
      ‖amplAt l v Y g ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0)
      (allMeasure (T2 L) (T2 L)) := by
  refine (HubbardDoping.Body.dominated_integral (allMeasure (T2 L) (T2 L)) _
    (fun ω => ‖amplAt l v Y g ω (x + ee a)‖ ^ 2)
    (fun ω => ‖amplAt l v Y g ω x‖ ^ 2) ?_ ?_ (br_int_ampl l v Y g hg _) (br_int_ampl l v Y g hg _) ?_
    _ _ rfl le_rfl).1
  · exact HubbardDoping.Body.measurable_ite_sq _ (measurableSet_setOfPred.2 (br_meas_weakB κ l v Y a x)) _ _ _
      (br_meas_ampl l v Y g (x + ee a)) (br_meas_phase l v a x) (br_meas_ampl l v Y g x)
  · intro ω
    split_ifs
    · positivity
    · exact le_rfl
  · intro ω
    split_ifs
    · exact br_sq_le (br_phase_le l v ω a x)
    · positivity

open Classical in
private lemma br_int_marked (b : ℕ) (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (hg : IsHoleFamily Y g) (x : T2 L) :
    Integrable (fun ω => if Marked b κ l v Y ω x then ‖amplAt l v Y g ω x‖ ^ 2 else 0)
      (allMeasure (T2 L) (T2 L)) := by
  unfold amplAt
  exact (HubbardDoping.Body.restricted_ampl_integral _ _ _ (hg.2 x) _
    (measurableSet_setOfPred.2 (br_meas_marked b κ l v Y x))).1

private lemma br_weakB_mono {κ : ℝ} {l : ℕ} {v : T2 L} {Y : Finset (T2 L)} {ω : T2 L → Label (T2 L)} {a : Fin 2}
    {x : T2 L} (h : WeakB κ l v Y ω a x) : WeakB (2 * κ) l v Y ω a x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have e2 : κ ^ 2 ≤ (2 * κ) ^ 2 := by nlinarith [sq_nonneg κ]
  have e1 : κ ^ 2 * (l : ℝ) ≤ (2 * κ) ^ 2 * (l : ℝ) :=
    mul_le_mul_of_nonneg_right e2 (Nat.cast_nonneg l)
  exact ⟨h1, h2, h3, h4, h5.trans e1, h6.trans e1, h7.trans e2⟩

end Meas

/-! ### Sums over the positions of the other holes -/

section Sums

private def brFD (b l : ℕ) (v : T2 L) (δ : ℝ) (g : Finset (T2 L) → T2 L → Cfg (T2 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T2 L), ∫ ω, (freeE l v ω (amplAt l v Y (g Y) ω) -
    (1 - δ) * kap0 * dipE b l v Y ω (amplAt l v Y (g Y) ω)) ∂allMeasure (T2 L) (T2 L)

private def brG (b l : ℕ) (v : T2 L) (g : Finset (T2 L) → T2 L → Cfg (T2 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T2 L), ∫ ω, gradM b l v Y (g Y) ω ∂allMeasure (T2 L) (T2 L)

private def brJ (κ : ℝ) (l : ℕ) (v : T2 L) (g : Finset (T2 L) → T2 L → Cfg (T2 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T2 L), ∑ a, ∑ x, ∫ ω, jumpE κ l v Y (g Y) ω a x ∂allMeasure (T2 L) (T2 L)

open Classical in
private def brW (κ : ℝ) (l : ℕ) (v : T2 L) (g : Finset (T2 L) → T2 L → Cfg (T2 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T2 L), ∑ a, ∑ x, ∫ ω, weakE κ l v Y (g Y) ω a x ∂allMeasure (T2 L) (T2 L)

open Classical in
private def brM (b : ℕ) (κ : ℝ) (l : ℕ) (v : T2 L) (g : Finset (T2 L) → T2 L → Cfg (T2 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T2 L), ∑ x, ∫ ω, (if Marked b κ l v Y ω x then ‖amplAt l v Y (g Y) ω x‖ ^ 2 else 0)
    ∂allMeasure (T2 L) (T2 L)

open Classical in
private def brKi (l : ℕ) (v : T2 L) (g : Finset (T2 L) → T2 L → Cfg (T2 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T2 L), ∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec (g Y) a x) else 0

open Classical in
private def brKw (l : ℕ) (v : T2 L) (g : Finset (T2 L) → T2 L → Cfg (T2 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T2 L), ∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then 0 else sqn (hopVec (g Y) a x)

open Classical in
private def brRawWeakSum (κ : ℝ) (l : ℕ) (v : T2 L) (sg : T2 L → T2 L → ℝ)
    (f : Finset (T2 L) → Cfg (T2 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T2 L), ∑ a, ∑ x, ∑ e : Bool, ∫ ω, (if WeakB κ l v Y ω a x then
    ‖nAmp l v Y (amp sg f Y) ω (cellIdx l v (if e then x + ee a else x)) (x + ee a) -
      bondPhase l v ω a x * nAmp l v Y (amp sg f Y) ω (cellIdx l v (if e then x + ee a else x)) x‖ ^ 2 else 0)
    ∂allMeasure (T2 L) (T2 L)

private lemma br_kin (l : ℕ) (v : T2 L) (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ) :
    brKi l v (amp sg f) + brKw l v (amp sg f) = kinSum sg f := by
  unfold brKi brKw kinSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · exact add_zero _
  · exact zero_add _

private lemma br_ki_nonneg (l : ℕ) (v : T2 L) (g : Finset (T2 L) → T2 L → Cfg (T2 L) → ℂ) : 0 ≤ brKi l v g := by
  unfold brKi
  refine Finset.sum_nonneg fun Y _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · exact HubbardDoping.Body.reduction_sqn_nonneg _
  · exact le_rfl

private lemma br_kw_nonneg (l : ℕ) (v : T2 L) (g : Finset (T2 L) → T2 L → Cfg (T2 L) → ℂ) : 0 ≤ brKw l v g := by
  unfold brKw
  refine Finset.sum_nonneg fun Y _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · exact le_rfl
  · exact HubbardDoping.Body.reduction_sqn_nonneg _

private lemma br_gradM_nonneg (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) : 0 ≤ gradM b l v Y g ω := by
  unfold gradM
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · positivity
  · exact le_rfl

private lemma br_G_nonneg (b l : ℕ) (v : T2 L) (g : Finset (T2 L) → T2 L → Cfg (T2 L) → ℂ) :
    0 ≤ brG b l v g :=
  Finset.sum_nonneg fun Y _ => integral_nonneg fun ω => br_gradM_nonneg b l v Y (g Y) ω

open Classical in
private lemma br_rawWeakSum_nonneg (κ : ℝ) (l : ℕ) (v : T2 L) (sg : T2 L → T2 L → ℝ)
    (f : Finset (T2 L) → Cfg (T2 L) → ℂ) : 0 ≤ brRawWeakSum κ l v sg f := by
  unfold brRawWeakSum
  refine Finset.sum_nonneg fun Y _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun e _ => integral_nonneg fun ω => ?_
  change (0 : ℝ) ≤ _
  split_ifs <;> first | positivity | exact le_refl (0 : ℝ)

private lemma br_jumpSum_eq (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) :
    jumpSum κ l v Y ω (amplAt l v Y g ω) (nAmp l v Y g ω) = ∑ a, ∑ x, jumpE κ l v Y g ω a x := by
  unfold jumpSum jumpE jumpOf jumpAmp
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : WeakWall κ l v Y ω (wallL l v a x) (nxtCell l (wallL l v a x) a) <;> simp [wallCell, h]

/-- Proposition 4.3, summed over `Y`. -/
private lemma br_hops (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L) (v : T2 L)
    (g : Finset (T2 L) → T2 L → Cfg (T2 L) → ℂ) (hg : ∀ Y, IsHoleFamily Y (g Y)) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    brFD b l v δ g + (1 - δ) * alpha2 * brG b l v g ≤ brKi l v g := by
  have h : ∀ Y : Finset (T2 L),
      ∫ ω, (freeE l v ω (amplAt l v Y (g Y) ω) - (1 - δ) * kap0 * dipE b l v Y ω (amplAt l v Y (g Y) ω))
        ∂allMeasure (T2 L) (T2 L) +
      (1 - δ) * alpha2 * ∫ ω, gradM b l v Y (g Y) ω ∂allMeasure (T2 L) (T2 L) ≤
      ∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec (g Y) a x) else 0 :=
    fun Y => (prop_4_3 b l hb hl hL v Y (g Y) (hg Y) δ hδ hδ1).2.2.2
  have hs := Finset.sum_le_sum fun Y (_ : Y ∈ (Finset.univ : Finset (Finset (T2 L)))) => h Y
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  exact hs

private lemma br_weak_mono (κ : ℝ) (l : ℕ) (v : T2 L) (g : Finset (T2 L) → T2 L → Cfg (T2 L) → ℂ)
    (hg : ∀ Y, IsHoleFamily Y (g Y)) : brW κ l v g ≤ brW (2 * κ) l v g := by
  classical
  unfold brW weakE
  refine Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ => ?_
  refine integral_mono (br_int_weak κ l v Y (g Y) (hg Y) a x) (br_int_weak (2 * κ) l v Y (g Y) (hg Y) a x) fun ω => ?_
  by_cases h : WeakB κ l v Y ω a x
  · have h' := br_weakB_mono h
    dsimp only
    rw [ite_eq_left h, ite_eq_left h']
  · dsimp only
    rw [ite_eq_right h]
    split_ifs
    · positivity
    · exact le_rfl

private lemma br_energyA_total (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L) (v : T2 L) (δ κ : ℝ)
    (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ) (hf : ∀ X, Dummy X (f X))
    (hj : ∀ Y a x, Integrable (fun ω => jumpE κ l v Y (amp sg f Y) ω a x) (allMeasure (T2 L) (T2 L))) :
    Integrable (energyA b l v δ κ sg f) (allMeasure (T2 L) (T2 L)) ∧
    ∫ ω, energyA b l v δ κ sg f ω ∂allMeasure (T2 L) (T2 L) =
      brFD b l v δ (amp sg f) + alpha0 * brJ κ l v (amp sg f) := by
  have hg : ∀ Y, IsHoleFamily Y (amp sg f Y) := HubbardDoping.Body.reduction_amp_hole sg f hf
  have hY : ∀ Y : Finset (T2 L),
      Integrable (fun ω => freeE l v ω (amplAt l v Y (amp sg f Y) ω) -
          (1 - δ) * kap0 * dipE b l v Y ω (amplAt l v Y (amp sg f Y) ω) +
        alpha0 * jumpSum κ l v Y ω (amplAt l v Y (amp sg f Y) ω) (nAmp l v Y (amp sg f Y) ω))
        (allMeasure (T2 L) (T2 L)) ∧
      ∫ ω, (freeE l v ω (amplAt l v Y (amp sg f Y) ω) -
          (1 - δ) * kap0 * dipE b l v Y ω (amplAt l v Y (amp sg f Y) ω) +
        alpha0 * jumpSum κ l v Y ω (amplAt l v Y (amp sg f Y) ω) (nAmp l v Y (amp sg f Y) ω))
        ∂allMeasure (T2 L) (T2 L) =
      ∫ ω, (freeE l v ω (amplAt l v Y (amp sg f Y) ω) -
          (1 - δ) * kap0 * dipE b l v Y ω (amplAt l v Y (amp sg f Y) ω)) ∂allMeasure (T2 L) (T2 L) +
        alpha0 * ∑ a, ∑ x, ∫ ω, jumpE κ l v Y (amp sg f Y) ω a x ∂allMeasure (T2 L) (T2 L) := by
    intro Y
    obtain ⟨i1, i2, _, _⟩ := prop_4_3 b l hb hl hL v Y (amp sg f Y) (hg Y) 0 le_rfl zero_le_one
    have hfd := br_sub i1 (i2.const_mul ((1 - δ) * kap0))
    have hj1 : ∀ a, Integrable (fun ω => ∑ x, jumpE κ l v Y (amp sg f Y) ω a x) (allMeasure (T2 L) (T2 L)) :=
      fun a => integrable_finsetSum Finset.univ fun x _ => hj Y a x
    have hj2 : Integrable (fun ω => ∑ a, ∑ x, jumpE κ l v Y (amp sg f Y) ω a x) (allMeasure (T2 L) (T2 L)) :=
      integrable_finsetSum Finset.univ fun a _ => hj1 a
    have hjeq : (fun ω => jumpSum κ l v Y ω (amplAt l v Y (amp sg f Y) ω) (nAmp l v Y (amp sg f Y) ω)) =
        fun ω => ∑ a, ∑ x, jumpE κ l v Y (amp sg f Y) ω a x :=
      funext fun ω => br_jumpSum_eq κ l v Y (amp sg f Y) ω
    have hj3 : Integrable (fun ω => jumpSum κ l v Y ω (amplAt l v Y (amp sg f Y) ω) (nAmp l v Y (amp sg f Y) ω))
        (allMeasure (T2 L) (T2 L)) := hjeq ▸ hj2
    refine ⟨br_add hfd (hj3.const_mul alpha0), ?_⟩
    have hjint : ∫ ω, jumpSum κ l v Y ω (amplAt l v Y (amp sg f Y) ω) (nAmp l v Y (amp sg f Y) ω)
        ∂allMeasure (T2 L) (T2 L) =
        ∑ a, ∑ x, ∫ ω, jumpE κ l v Y (amp sg f Y) ω a x ∂allMeasure (T2 L) (T2 L) := by
      simp_rw [br_jumpSum_eq]
      rw [integral_finsetSum Finset.univ fun a _ => hj1 a]
      exact Finset.sum_congr rfl fun a _ => integral_finsetSum Finset.univ fun x _ => hj Y a x
    rw [integral_add hfd (hj3.const_mul alpha0), integral_const_mul, hjint]
  constructor
  · exact integrable_finsetSum Finset.univ fun Y _ => (hY Y).1
  · refine (integral_finsetSum Finset.univ fun Y _ => (hY Y).1).trans ?_
    rw [Finset.sum_congr rfl fun Y _ => (hY Y).2, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl

open Classical in
private lemma br_energyB_total (b l : ℕ) (v : T2 L) (κ w β₁ : ℝ)
    (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ) (hf : ∀ X, Dummy X (f X)) :
    Integrable (energyB b l v κ w β₁ sg f) (allMeasure (T2 L) (T2 L)) ∧
    ∫ ω, energyB b l v κ w β₁ sg f ω ∂allMeasure (T2 L) (T2 L) =
      w * brW κ l v (amp sg f) + β₁ * brM b κ l v (amp sg f) := by
  have hg : ∀ Y, IsHoleFamily Y (amp sg f Y) := HubbardDoping.Body.reduction_amp_hole sg f hf
  have hY : ∀ Y : Finset (T2 L),
      Integrable (fun ω => w * weakSum κ l v Y ω (amplAt l v Y (amp sg f Y) ω) +
        β₁ * markSum b κ l v Y ω (amplAt l v Y (amp sg f Y) ω)) (allMeasure (T2 L) (T2 L)) ∧
      ∫ ω, (w * weakSum κ l v Y ω (amplAt l v Y (amp sg f Y) ω) +
        β₁ * markSum b κ l v Y ω (amplAt l v Y (amp sg f Y) ω)) ∂allMeasure (T2 L) (T2 L) =
      w * (∑ a, ∑ x, ∫ ω, weakE κ l v Y (amp sg f Y) ω a x ∂allMeasure (T2 L) (T2 L)) +
        β₁ * (∑ x, ∫ ω, (if Marked b κ l v Y ω x then ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2 else 0)
          ∂allMeasure (T2 L) (T2 L)) := by
    intro Y
    have w0 := br_int_weak κ l v Y (amp sg f Y) (hg Y)
    have m0 := br_int_marked b κ l v Y (amp sg f Y) (hg Y)
    have w1 : ∀ a, Integrable (fun ω => ∑ x, weakE κ l v Y (amp sg f Y) ω a x) (allMeasure (T2 L) (T2 L)) :=
      fun a => integrable_finsetSum Finset.univ fun x _ => w0 a x
    have w2 : Integrable (fun ω => weakSum κ l v Y ω (amplAt l v Y (amp sg f Y) ω)) (allMeasure (T2 L) (T2 L)) :=
      integrable_finsetSum Finset.univ fun a _ => w1 a
    have m1 : Integrable (fun ω => markSum b κ l v Y ω (amplAt l v Y (amp sg f Y) ω)) (allMeasure (T2 L) (T2 L)) :=
      integrable_finsetSum Finset.univ fun x _ => m0 x
    refine ⟨br_add (w2.const_mul w) (m1.const_mul β₁), ?_⟩
    rw [integral_add (w2.const_mul w) (m1.const_mul β₁), integral_const_mul, integral_const_mul]
    congr 1
    · congr 1
      change ∫ ω, (∑ a, ∑ x, weakE κ l v Y (amp sg f Y) ω a x) ∂allMeasure (T2 L) (T2 L) = _
      rw [integral_finsetSum Finset.univ fun a _ => w1 a]
      exact Finset.sum_congr rfl fun a _ => integral_finsetSum Finset.univ fun x _ => w0 a x
    · congr 1
      exact integral_finsetSum Finset.univ fun x _ => m0 x
  constructor
  · exact integrable_finsetSum Finset.univ fun Y _ => (hY Y).1
  · refine (integral_finsetSum Finset.univ fun Y _ => (hY Y).1).trans ?_
    rw [Finset.sum_congr rfl fun Y _ => (hY Y).2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl

open Classical in
private lemma br_energyC_total (l s₀ : ℕ) (v : T2 L) (κ : ℝ)
    (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ)
    (hiS : Integrable (fun ω => ∑ Y : Finset (T2 L), rawSize l v Y ω (nAmp l v Y (amp sg f Y) ω))
      (allMeasure (T2 L) (T2 L)))
    (hiF : Integrable (fun ω => ∑ Y : Finset (T2 L), rawFree l v Y ω (nAmp l v Y (amp sg f Y) ω))
      (allMeasure (T2 L) (T2 L)))
    (hiW : ∀ Y a x (e : Bool), Integrable (fun ω => if WeakB κ l v Y ω a x then
      ‖nAmp l v Y (amp sg f Y) ω (cellIdx l v (if e then x + ee a else x)) (x + ee a) -
        bondPhase l v ω a x * nAmp l v Y (amp sg f Y) ω (cellIdx l v (if e then x + ee a else x)) x‖ ^ 2 else 0)
      (allMeasure (T2 L) (T2 L))) :
    Integrable (energyC l s₀ v κ sg f) (allMeasure (T2 L) (T2 L)) ∧
    ∫ ω, energyC l s₀ v κ sg f ω ∂allMeasure (T2 L) (T2 L) =
      ((s₀ : ℝ) * l)⁻¹ * (∫ ω, (∑ Y : Finset (T2 L), rawSize l v Y ω (nAmp l v Y (amp sg f Y) ω))
        ∂allMeasure (T2 L) (T2 L)) +
      (∫ ω, (∑ Y : Finset (T2 L), rawFree l v Y ω (nAmp l v Y (amp sg f Y) ω))
        ∂allMeasure (T2 L) (T2 L)) +
      (l : ℝ)⁻¹ * brRawWeakSum κ l v sg f := by
  have hW1 : ∀ Y a x, Integrable (fun ω => ∑ e : Bool, if WeakB κ l v Y ω a x then
      ‖nAmp l v Y (amp sg f Y) ω (cellIdx l v (if e then x + ee a else x)) (x + ee a) -
        bondPhase l v ω a x * nAmp l v Y (amp sg f Y) ω (cellIdx l v (if e then x + ee a else x)) x‖ ^ 2 else 0)
      (allMeasure (T2 L) (T2 L)) :=
    fun Y a x => integrable_finsetSum Finset.univ fun e _ => hiW Y a x e
  have hW2 : ∀ Y a, Integrable (fun ω => ∑ x, ∑ e : Bool, if WeakB κ l v Y ω a x then
      ‖nAmp l v Y (amp sg f Y) ω (cellIdx l v (if e then x + ee a else x)) (x + ee a) -
        bondPhase l v ω a x * nAmp l v Y (amp sg f Y) ω (cellIdx l v (if e then x + ee a else x)) x‖ ^ 2 else 0)
      (allMeasure (T2 L) (T2 L)) :=
    fun Y a => integrable_finsetSum Finset.univ fun x _ => hW1 Y a x
  have hW3 : ∀ Y, Integrable (fun ω => rawWeak κ l v Y ω (nAmp l v Y (amp sg f Y) ω))
      (allMeasure (T2 L) (T2 L)) :=
    fun Y => integrable_finsetSum Finset.univ fun a _ => hW2 Y a
  have hW4 : Integrable (fun ω => ∑ Y : Finset (T2 L), rawWeak κ l v Y ω (nAmp l v Y (amp sg f Y) ω))
      (allMeasure (T2 L) (T2 L)) :=
    integrable_finsetSum Finset.univ fun Y _ => hW3 Y
  have hWint : ∫ ω, (∑ Y : Finset (T2 L), rawWeak κ l v Y ω (nAmp l v Y (amp sg f Y) ω))
      ∂allMeasure (T2 L) (T2 L) = brRawWeakSum κ l v sg f := by
    rw [integral_finsetSum Finset.univ fun Y _ => hW3 Y]
    refine Finset.sum_congr rfl fun Y _ => ?_
    unfold rawWeak
    rw [integral_finsetSum Finset.univ fun a _ => hW2 Y a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum Finset.univ fun x _ => hW1 Y a x]
    exact Finset.sum_congr rfl fun x _ => integral_finsetSum Finset.univ fun e _ => hiW Y a x e
  have heq : ∀ ω, energyC l s₀ v κ sg f ω =
      ((s₀ : ℝ) * l)⁻¹ * (∑ Y : Finset (T2 L), rawSize l v Y ω (nAmp l v Y (amp sg f Y) ω)) +
      (∑ Y : Finset (T2 L), rawFree l v Y ω (nAmp l v Y (amp sg f Y) ω)) +
      (l : ℝ)⁻¹ * (∑ Y : Finset (T2 L), rawWeak κ l v Y ω (nAmp l v Y (amp sg f Y) ω)) := by
    intro ω
    unfold energyC
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun Y _ => div_eq_inv_mul _ _
    · exact Finset.sum_congr rfl fun Y _ => div_eq_inv_mul _ _
  have j1 := br_add (hiS.const_mul ((s₀ : ℝ) * l)⁻¹) hiF
  have j2 := br_add j1 (hW4.const_mul (l : ℝ)⁻¹)
  refine ⟨(funext heq).symm ▸ j2, ?_⟩
  simp_rw [heq]
  rw [integral_add j1 (hW4.const_mul (l : ℝ)⁻¹), integral_add (hiS.const_mul ((s₀ : ℝ) * l)⁻¹) hiF,
    integral_const_mul, integral_const_mul, hWint]

end Sums

/-- The scales and one translation of the cells, such that the energies are bounded by the kinetic energy. -/
theorem bracket_average (hloop : LoopBound 2) (htwo : TwoHoleBound 2) : ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C →
    ∀ (b : ℕ) (D c : ℝ), 1 ≤ b → 1 ≤ D → 0 < c → ∃ κ ε₀ C₁ : ℝ, 0 < κ ∧ κ ≤ δ ^ 2 ∧ 0 < ε₀ ∧ 0 < C₁ ∧
    ∀ (ε : ℝ) (L : ℕ) [NeZero L] (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ) (s₀ : ℕ), 0 < ε → ε ≤ ε₀ → C₁ / ε ≤ L →
      c / ε ≤ s₀ → IsSignRule sg → (∀ X, Dummy X (f X)) →
      ∃ (l : ℕ) (v : T2 L) (w β₁ : ℝ), D ≤ l ∧ D * l ≤ L ∧ (l : ℝ) / δ ^ 4 ≤ s₀ ∧ 1 / δ ^ 3 ≤ w * l ∧ 0 < w ∧ 0 < β₁ ∧ 1 ≤ δ * β₁ * s₀ ∧
        Integrable (energyA b l v δ κ sg f) (allMeasure _ _) ∧ Integrable (energyB b l v κ w β₁ sg f) (allMeasure _ _) ∧
        Integrable (energyC l s₀ v κ sg f) (allMeasure _ _) ∧
        ∫ ω, energyA b l v δ κ sg f ω ∂allMeasure _ _ ≤ (1 + C * δ) * kinSum sg f + C * δ * ε ^ 2 * holeSum sg f ∧
        δ * ∫ ω, energyB b l v κ w β₁ sg f ω ∂allMeasure _ _ ≤ C * δ * (kinSum sg f + ε ^ 2 * holeSum sg f) ∧
        D * ∫ ω, energyC l s₀ v κ sg f ω ∂allMeasure _ _ ≤ C * δ * (kinSum sg f + ε ^ 2 * holeSum sg f) := by
  obtain ⟨C₈, hC₈, h8⟩ := prop_A_2 hloop htwo
  obtain ⟨C₆, hC₆, h6⟩ := prop_A_1 hloop htwo
  obtain ⟨C₇, hC₇, h7⟩ := noise_weak hloop htwo
  obtain ⟨C₉, hC₉, h9⟩ := noise_total
  let C : ℝ := 3000 * (C₈ + 1) * (C₆ + 1)
  have hC_eq : C = 3000 * (C₈ + 1) * (C₆ + 1) := rfl
  have hC1 : 1 ≤ C := by nlinarith
  have hC0 : 0 < C := by linarith
  have hC_A : 3000 * (C₈ + 1) ≤ C := by nlinarith
  have hC_B : C₆ + 3 ≤ C := by nlinarith
  refine ⟨C, hC1, fun δ hδ hδC b D c hb hD hc => ?_⟩
  have hδ8 : δ < 1 / C₈ := hδC.trans_le (one_div_le_one_div_of_le hC₈ (by nlinarith))
  have hδ1 : δ ≤ 1 := hδC.le.trans ((div_le_one hC0).2 hC1)
  obtain ⟨κ₀, hκ₀, h8⟩ := h8 δ hδ hδ8 b hb
  let κ : ℝ := min κ₀ (min (δ ^ 2) (min (1 / 8) (1 / (8 * (C₆ + 1)))))
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hκ_0 : κ ≤ κ₀ := min_le_left _ _
  have hκδ : κ ≤ δ ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ8 : κ ≤ 1 / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ6 : κ ≤ 1 / (8 * (C₆ + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hC₆κ : C₆ * κ ≤ 1 / 8 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (C₆ + 1))).1 hκ6
    linarith
  obtain ⟨l₈, C', hC', h8⟩ := h8 κ hκ hκ_0
  have hD0 : 0 < D := by linarith
  have p1 : 0 < 1 / (c * δ ^ 4) := by positivity
  have p2 : 0 < C₆ / (c * δ * κ ^ 4) := by positivity
  have p3 : 0 < 2 * D * C₉ / (c * δ) := by positivity
  have p4 : 0 < C' / δ := by positivity
  have p5 : 0 < C₆ / δ ^ 3 := by positivity
  have p6 : 0 < 2 * D * C₆ * C₇ / δ := by positivity
  have q1 : 0 < 8 / κ := by positivity
  have q2 : 0 < 4 * C₆ / κ := by positivity
  have q3 : 0 < 2 / δ ^ 3 := by positivity
  have q4 : 0 < D * (C₉ + C₆ * C₇) / δ := by positivity
  have q5 : (0 : ℝ) ≤ (8 * b + 4 : ℕ) := Nat.cast_nonneg _
  have q6 : (0 : ℝ) ≤ (l₈ : ℕ) := Nat.cast_nonneg _
  let Dstar : ℝ := D + C₈ + C₆ + C₇ + 4 + 1 / (c * δ ^ 4) + C₆ / (c * δ * κ ^ 4) +
    2 * D * C₉ / (c * δ) + C' / δ + C₆ / δ ^ 3 + 2 * D * C₆ * C₇ / δ
  let l0star : ℝ := D + (8 * b + 4 : ℕ) + (l₈ : ℕ) + 5 + 8 / κ + 4 * C₆ / κ + C₆ +
    2 / δ ^ 3 + C₆ / δ ^ 3 + D * (C₉ + C₆ * C₇) / δ
  have hDstar_eq : Dstar = D + C₈ + C₆ + C₇ + 4 + 1 / (c * δ ^ 4) + C₆ / (c * δ * κ ^ 4) +
    2 * D * C₉ / (c * δ) + C' / δ + C₆ / δ ^ 3 + 2 * D * C₆ * C₇ / δ := rfl
  have hl0star_eq : l0star = D + (8 * b + 4 : ℕ) + (l₈ : ℕ) + 5 + 8 / κ + 4 * C₆ / κ + C₆ +
    2 / δ ^ 3 + C₆ / δ ^ 3 + D * (C₉ + C₆ * C₇) / δ := rfl
  have hDstar_pos : 0 < Dstar := by linarith
  obtain ⟨ε₀, C₁, hε₀, hC₁, hsc⟩ := scale_choice Dstar 1 l0star hDstar_pos one_pos
  refine ⟨κ, ε₀, C₁, hκ, hκδ, hε₀, hC₁, fun ε L _ sg f s₀ hε hεle hL hcs₀ hsg hf => ?_⟩
  obtain ⟨l, hl1, hl0, hS3, hS4, hS5, hS6, hSL⟩ := hsc ε hε hεle
  rw [one_mul] at hS5 hS6
  obtain ⟨hDLstar, hl0L⟩ := hSL (L : ℝ) hL
  have ht1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
  have ht0 : (0 : ℝ) < (l : ℝ) := by linarith
  have hl5 : 5 ≤ l := Nat.cast_le.1 (by push_cast; linarith : ((5 : ℕ) : ℝ) ≤ (l : ℝ))
  have hl8 : l₈ ≤ l := Nat.cast_le.1 (by linarith : (l₈ : ℝ) ≤ (l : ℝ))
  have hbL : 8 * b + 4 ≤ L := Nat.cast_le.1 (by linarith : ((8 * b + 4 : ℕ) : ℝ) ≤ (L : ℝ))
  have h4L : 4 * l ≤ L := Nat.cast_le.1 (by
    have h4D : (4 : ℝ) ≤ Dstar := by linarith
    have := mul_le_mul_of_nonneg_right h4D ht0.le
    push_cast
    linarith : ((4 * l : ℕ) : ℝ) ≤ (L : ℝ))
  have hDL : D * (l : ℝ) ≤ (L : ℝ) := (mul_le_mul_of_nonneg_right (by linarith : D ≤ Dstar) ht0.le).trans hDLstar
  have hL6 : C₆ * (l : ℝ) ≤ (L : ℝ) := (mul_le_mul_of_nonneg_right (by linarith : C₆ ≤ Dstar) ht0.le).trans hDLstar
  have hL7 : C₇ * (l : ℝ) ≤ (L : ℝ) := (mul_le_mul_of_nonneg_right (by linarith : C₇ ≤ Dstar) ht0.le).trans hDLstar
  have hL8 : C₈ * (l : ℝ) ≤ (L : ℝ) := (mul_le_mul_of_nonneg_right (by linarith : C₈ ≤ Dstar) ht0.le).trans hDLstar
  obtain ⟨h7_int, h7_sum⟩ := h7 L l κ sg f hl5 hL7 hκ hκ8 hsg hf
  obtain ⟨v, hM_all, hW2, hEv⟩ := h6 L l κ sg f (fun v => brRawWeakSum κ l v sg f)
    (C₇ * (kinSum sg f / l + holeSum sg f / (l : ℝ) ^ 5)) hl5 hL6 hκ hκ8 hsg hf
    (fun v => br_rawWeakSum_nonneg κ l v sg f) h7_sum
  have hg : ∀ Y, IsHoleFamily Y (amp sg f Y) := HubbardDoping.Body.reduction_amp_hole sg f hf
  have hk : 0 ≤ kinSum sg f := HubbardDoping.Body.reduction_kin_nonneg sg f
  have hh : 0 ≤ holeSum sg f := HubbardDoping.Body.reduction_hole_nonneg sg f
  have hkin := br_kin l v sg f
  have hki0 := br_ki_nonneg l v (amp sg f)
  have hkw0 := br_kw_nonneg l v (amp sg f)
  have hki_le : brKi l v (amp sg f) ≤ kinSum sg f := by linarith
  have hkw_le : brKw l v (amp sg f) ≤ kinSum sg f := by linarith
  have hM' : brM b κ l v (amp sg f) ≤
      C₆ / κ ^ 4 * ((l : ℝ) ^ 2 * kinSum sg f + holeSum sg f / (l : ℝ) ^ 4) := hM_all b
  have hW2' : brW (2 * κ) l v (amp sg f) ≤ 2 * brKw l v (amp sg f) +
      (C₆ * κ ^ 2 * l * kinSum sg f + C₆ / l * kinSum sg f + C₆ / l * (holeSum sg f / (l : ℝ) ^ 4)) := by
    have h0 : brW (2 * κ) l v (amp sg f) ≤ 2 * brKw l v (amp sg f) +
        C₆ / l * ((κ ^ 2 + 1 / (l : ℝ) ^ 2) * (l : ℝ) ^ 2 * kinSum sg f + holeSum sg f / (l : ℝ) ^ 4) := hW2
    rw [br_scale ht0] at h0
    exact h0
  have hweak : brW (2 * κ) l v (amp sg f) ≤ κ * l * kinSum sg f + holeSum sg f / (l : ℝ) ^ 4 :=
    br_weak_arith hC₆ hκ ht1 hk hkw_le hh (by linarith) hC₆κ (by linarith) (by linarith) hW2'
  obtain ⟨h8_int, h8_bound⟩ := h8 L l v sg f hl8 hL8 hsg hf hweak
  obtain ⟨h9_intS, h9_S, h9_intF, h9_F⟩ := h9 L l v sg f hl5 h4L hf
  let w : ℝ := 1 / (δ ^ 3 * (l : ℝ))
  let β₁ : ℝ := κ ^ 4 / (C₆ * (l : ℝ) ^ 2)
  obtain ⟨hA_int, hA_eq⟩ := br_energyA_total b l hb hl1 hbL v δ κ sg f hf h8_int
  obtain ⟨hB_int, hB_eq⟩ := br_energyB_total b l v κ w β₁ sg f hf
  obtain ⟨hC_int, hC_eq⟩ := br_energyC_total l s₀ v κ sg f h9_intS h9_intF (h7_int v)
  have hA_bound : ∫ ω, energyA b l v δ κ sg f ω ∂allMeasure _ _ ≤
      (1 + C * δ) * kinSum sg f + C * δ * ε ^ 2 * holeSum sg f := by
    rw [hA_eq]
    have hFD := br_hops b l hb hl1 hbL v (amp sg f) hg δ hδ.le hδ1
    have hG0 := br_G_nonneg b l v (amp sg f)
    have hC'l : C' / (l : ℝ) ^ 5 ≤ δ * ε ^ 2 := by
      have h1 : C' / δ / (l : ℝ) ^ 5 ≤ ε ^ 2 :=
        (div_le_div_of_nonneg_right (by linarith : C' / δ ≤ Dstar) (by positivity)).trans hS6
      have h2 := mul_le_mul_of_nonneg_left h1 hδ.le
      have h3 : δ * (C' / δ / (l : ℝ) ^ 5) = C' / (l : ℝ) ^ 5 := by field_simp
      linarith
    exact br_A_arith hC_A hC₈ hC' hδ hδC hε ht0 hk hki_le hG0 hh hFD h8_bound hC'l
  have hB_bound : δ * ∫ ω, energyB b l v κ w β₁ sg f ω ∂allMeasure _ _ ≤
      C * δ * (kinSum sg f + ε ^ 2 * holeSum sg f) := by
    rw [hB_eq]
    have h1l5 : 1 / (l : ℝ) ^ 5 ≤ ε ^ 2 :=
      (div_le_div_of_nonneg_right (by linarith : (1 : ℝ) ≤ Dstar) (by positivity)).trans hS6
    have hC6l5 : C₆ / δ ^ 3 / (l : ℝ) ^ 5 ≤ ε ^ 2 :=
      (div_le_div_of_nonneg_right (by linarith : C₆ / δ ^ 3 ≤ Dstar) (by positivity)).trans hS6
    exact br_B_arith hC_B hC₆ hδ hδ1 hκ hκδ hε ht1 hk hkw_le hh (by linarith) (by linarith)
      h1l5 hC6l5 (br_weak_mono κ l v (amp sg f) hg) hW2' hM'
  have hC_bound : D * ∫ ω, energyC l s₀ v κ sg f ω ∂allMeasure _ _ ≤
      C * δ * (kinSum sg f + ε ^ 2 * holeSum sg f) := by
    rw [hC_eq]
    have hl3 : 2 * D * C₉ / (c * δ) / (l : ℝ) ^ 3 ≤ ε :=
      (div_le_div_of_nonneg_right (by linarith : 2 * D * C₉ / (c * δ) ≤ Dstar) (by positivity)).trans hS5
    have hl5 : 2 * D * C₆ * C₇ / δ / (l : ℝ) ^ 5 ≤ ε ^ 2 :=
      (div_le_div_of_nonneg_right (by linarith : 2 * D * C₆ * C₇ / δ ≤ Dstar) (by positivity)).trans hS6
    exact br_C_arith hC1 hC₆ hC₇ hC₉ hD hc hδ hε ht1 hcs₀ hk hh h9_S h9_F hEv
      (by linarith) hl3 hl5
  refine ⟨l, v, w, β₁, by linarith, hDL, br_s0_ge hc hδ hε ht0 (by linarith) hS4 hcs₀,
    le_of_eq (by dsimp only [w]; field_simp), by dsimp only [w]; positivity,
    by dsimp only [β₁]; positivity, br_beta_s0 hC₆ hc hδ hκ hε ht0 (by linarith) hS3 hcs₀,
    hA_int, hB_int, hC_int, hA_bound, hB_bound, hC_bound⟩

end HubbardPlane
