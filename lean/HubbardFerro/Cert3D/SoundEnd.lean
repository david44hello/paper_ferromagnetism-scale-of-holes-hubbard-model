-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.SoundSum
public import HubbardFerro.Cert3D.Tail

/-! # An accepted interval of `|K|` gives the bound for all `|K|` in it -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set Cert
open scoped ENNReal

theorem exactN_in {κ : ℕ} (h : κ ≤ 131072) :
    (exactN κ : ℝ) = (κ : ℝ) ^ 3 * (10432 * 2 ^ 48 + 52 * (κ : ℝ) ^ 3 - 3824 * κ * 2 ^ 32) * 2 ^ 68 := by
  have e : exactN κ = κ ^ 3 * (10432 * 2 ^ 48 + 52 * κ ^ 3 - 3824 * κ * 2 ^ 32) * 2 ^ 68 := by
    unfold exactN; rw [Nat.ble_eq.mpr h, Bool.cond_true]
    simp only [Nat.mul_eq, Nat.sub_eq, Nat.add_eq, Nat.pow_eq]
  have h1 : 3824 * κ * 2 ^ 32 ≤ 10432 * 2 ^ 48 + 52 * κ ^ 3 := by
    have h2 : 3824 * κ * 2 ^ 32 ≤ 3824 * 131072 * 2 ^ 32 := by gcongr
    have h3 : 3824 * 131072 * 2 ^ 32 ≤ 10432 * 2 ^ 48 := by norm_num
    exact le_trans h2 (le_trans h3 (Nat.le_add_right _ _))
  rw [e, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1]; push_cast; ring

theorem exactN_out {κ : ℕ} (h : 131072 < κ) : (exactN κ : ℝ) = (κ : ℝ) * 2 ^ 144 * 204800 := by
  have hb : Nat.ble κ 131072 = false := by
    rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; omega
  have e : exactN κ = κ * 2 ^ 144 * 204800 := by
    unfold exactN; rw [hb, Bool.cond_false]
    simp only [Nat.mul_eq, Nat.pow_eq]
  rw [e]; push_cast; ring

/-- The exact part in the units of the certificate. -/
theorem exactN_spec (κ : ℕ) : (exactN κ : ℝ) = 3 * unitW * pInt ((κ : ℝ) / 65536) := by
  rcases Nat.lt_or_ge 131072 κ with h | h
  · have h1 : ¬ (κ : ℝ) / 65536 ≤ 2 := by
      rw [not_le, lt_div_iff₀ (by norm_num)]; have : ((131072 : ℕ) : ℝ) < κ := by exact_mod_cast h
      push_cast at this; linarith
    rw [exactN_out h]; unfold pInt unitW oR; rw [if_neg h1]; ring
  · have h1 : (κ : ℝ) / 65536 ≤ 2 := by
      rw [div_le_iff₀ (by norm_num)]; have : (κ : ℝ) ≤ ((131072 : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this; linarith
    rw [exactN_in h]; unfold pInt unitW oR; rw [if_pos h1]; ring

/-- The third power lies little below its chord as a function of the square. -/
theorem cube_chord {a b x l : ℝ} (ha : 0 < a) (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    (h : x ^ 2 = (1 - l) * a ^ 2 + l * b ^ 2) :
    (1 - l) * a ^ 3 + l * b ^ 3 - x ^ 3 ≤ 3 * (b - a) ^ 2 * b ^ 2 / (8 * a) := by
  have hb : 0 < b := by linarith
  have hx : 0 < x := by linarith
  have hD : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have hl : l = (x ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2) := by rw [eq_div_iff hD.ne']; linarith
  have key : (1 - l) * a ^ 3 + l * b ^ 3 - x ^ 3 = (x - a) * (b - x) * (x * b + a * x + a * b) / (a + b) := by
    rw [hl]; have h1 : a + b ≠ 0 := by positivity
    have h2 : b ^ 2 - a ^ 2 ≠ 0 := hD.ne'
    field_simp; ring
  rw [key]
  have h1 : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by nlinarith [sq_nonneg (x - a - (b - x))]
  have h1' : 0 ≤ (x - a) * (b - x) := mul_nonneg (by linarith) (by linarith)
  have h2 : x * b + a * x + a * b ≤ 3 * b ^ 2 := by nlinarith
  have h3 : (x - a) * (b - x) * (x * b + a * x + a * b) ≤ (b - a) ^ 2 / 4 * (3 * b ^ 2) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : 0 ≤ (b - a) ^ 2 * b ^ 2 := by positivity
  nlinarith

theorem pInt_of_two_le {x : ℝ} (h : 2 ≤ x) : pInt x = 32 * x / 15 := by
  unfold pInt
  split_ifs with h1
  · have : x = 2 := le_antisymm h1 h
    rw [this]; norm_num
  · rfl

/-- The exact part lies little below its chord as a function of `|K|²`. -/
theorem pInt_chord {κ l : ℝ} {κ₁ κ₂ : ℕ} (hκ : Mix κ κ₁ κ₂ l) (h0 : 0 < κ₁) (h12 : κ₁ < κ₂)
    (h2 : κ₂ ≤ 131072 ∨ 131072 ≤ κ₁) :
    (1 - l) * pInt ((κ₁ : ℝ) / 65536) + l * pInt ((κ₂ : ℝ) / 65536) ≤ pInt κ + chordN κ₁ κ₂ / unitW := by
  have l0 := hκ.l0
  have l1 : 0 ≤ 1 - l := by linarith [hκ.l1]
  set a : ℝ := (κ₁ : ℝ) / 65536 with ha
  set b : ℝ := (κ₂ : ℝ) / 65536 with hb
  have ha0 : 0 < a := by have : (0 : ℝ) < κ₁ := by exact_mod_cast h0
                         positivity
  have hab : a < b := by have : (κ₁ : ℝ) < κ₂ := by exact_mod_cast h12
                         rw [ha, hb]; gcongr
  have hax : a ≤ κ := by rw [ha, div_le_iff₀ (by norm_num)]; linarith [hκ.low]
  have hxb : κ ≤ b := by rw [hb, le_div_iff₀ (by norm_num)]; linarith [hκ.upp]
  have hsq : κ ^ 2 = (1 - l) * a ^ 2 + l * b ^ 2 := by
    rw [hκ.sq, ha, hb]; unfold oR; push_cast; ring
  have hκ0 := hκ.pos
  have hW := unitW_pos
  rcases h2 with h2 | h2
  · have hb2 : b ≤ 2 := by
      rw [hb, div_le_iff₀ (by norm_num)]; have : (κ₂ : ℝ) ≤ ((131072 : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at this; linarith
    have e : chordN κ₁ κ₂ = 20896 * 2 ^ 112 * (κ₂ - κ₁) ^ 2 * κ₂ ^ 2 / κ₁ + 1 := by
      have hb' : Nat.ble 131072 κ₁ = false := by rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; omega
      unfold chordN; rw [hb', Bool.cond_false]
      simp only [Nat.mul_eq, Nat.sub_eq, Nat.add_eq, Nat.pow_eq, ndiv]
    have h3 : 652 / 375 * (3 * (b - a) ^ 2 * b ^ 2 / (8 * a)) ≤ chordN κ₁ κ₂ / unitW := by
      rw [le_div_iff₀ hW, e]
      refine le_trans ?_ (floor_le _ _)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow (κ₂ - κ₁), Nat.cast_sub h12.le]; push_cast
      have hκ1pos : (0 : ℝ) < (κ₁ : ℝ) := by exact_mod_cast h0
      have hκ1ne : (κ₁ : ℝ) ≠ 0 := hκ1pos.ne'
      rw [ha, hb]; unfold unitW oR
      rw [le_div_iff₀ hκ1pos]
      have eq1 : 652 / 375 * (3 * ((κ₂ : ℝ) / 65536 - (κ₁ : ℝ) / 65536) ^ 2 * ((κ₂ : ℝ) / 65536) ^ 2 /
          (8 * ((κ₁ : ℝ) / 65536))) * (32000 * 4294967296 ^ 5) * (κ₁ : ℝ) =
          (20864 * 2 ^ 112) * (((κ₂ : ℝ) - (κ₁ : ℝ)) ^ 2 * (κ₂ : ℝ) ^ 2) := by
        field_simp; ring
      rw [eq1]
      have hsqnn : 0 ≤ ((κ₂ : ℝ) - (κ₁ : ℝ)) ^ 2 * (κ₂ : ℝ) ^ 2 := by positivity
      nlinarith
    have h4 := cube_chord ha0 hab hax hxb hsq
    have e4 : (1 - l) * a ^ 4 + l * b ^ 4 - κ ^ 4 = l * (1 - l) * (b ^ 2 - a ^ 2) ^ 2 := by
      have : κ ^ 4 = (κ ^ 2) ^ 2 := by ring
      rw [this, hsq]; ring
    have e6 : (1 - l) * a ^ 6 + l * b ^ 6 - κ ^ 6 = l * (1 - l) * (b ^ 2 - a ^ 2) ^ 2 * (a ^ 2 + b ^ 2 + κ ^ 2) := by
      have : κ ^ 6 = (κ ^ 2) ^ 3 := by ring
      rw [this, hsq]; ring
    have h5 : a ^ 2 + b ^ 2 + κ ^ 2 ≤ 12 := by nlinarith
    have h6 : 0 ≤ l * (1 - l) * (b ^ 2 - a ^ 2) ^ 2 := by positivity
    have h7 : l * (1 - l) * (b ^ 2 - a ^ 2) ^ 2 * (a ^ 2 + b ^ 2 + κ ^ 2) ≤ l * (1 - l) * (b ^ 2 - a ^ 2) ^ 2 * 12 :=
      mul_le_mul_of_nonneg_left h5 h6
    unfold pInt
    rw [if_pos (by linarith), if_pos hb2, if_pos (by linarith)]
    have e1 : (1 - l) * (a ^ 3 * (652 / 375 - 956 / 1500 * a + 52 / 6000 * a ^ 3))
        + l * (b ^ 3 * (652 / 375 - 956 / 1500 * b + 52 / 6000 * b ^ 3))
        - κ ^ 3 * (652 / 375 - 956 / 1500 * κ + 52 / 6000 * κ ^ 3)
        = 652 / 375 * ((1 - l) * a ^ 3 + l * b ^ 3 - κ ^ 3) - 956 / 1500 * ((1 - l) * a ^ 4 + l * b ^ 4 - κ ^ 4)
          + 52 / 6000 * ((1 - l) * a ^ 6 + l * b ^ 6 - κ ^ 6) := by ring
    rw [e4, e6] at e1
    nlinarith
  · have ha2 : 2 ≤ a := by
      rw [ha, le_div_iff₀ (by norm_num)]; have : ((131072 : ℕ) : ℝ) ≤ κ₁ := by exact_mod_cast h2
      push_cast at this; linarith
    rw [pInt_of_two_le ha2, pInt_of_two_le (by linarith), pInt_of_two_le (by linarith)]
    have h4 : (1 - l) * a + l * b ≤ κ := by
      refine abs_le_of_sq_le_sq' ?_ hκ0.le |>.2
      rw [hsq]; nlinarith [mul_nonneg (mul_nonneg l0 l1) (sq_nonneg (a - b))]
    have h5 : (0 : ℝ) ≤ chordN κ₁ κ₂ / unitW := by positivity
    linarith

/-- The part `R ≤ |p| ≤ |p + K|`. -/
theorem tail_spec {κ l : ℝ} {κ₁ κ₂ R : ℕ} (hκ : Mix κ κ₁ κ₂ l) (h : tailN κ₂ R < big) :
    ∫⁻ z in dSet κ ∩ {z | rr R ≤ z.1 ∧ z.1 ≤ z.2}, phiE κ z ≤ mixW l (tailN κ₂ R) (tailN κ₂ R) := by
  set w := 1822 * 2 ^ 64 / (1000 * R ^ 3) + 1 with hw
  set u := 2000 * R ^ 2 - (2000 * 4294967296 + 348 * κ₂ ^ 2 + 348 * (w * (2 * κ₂ + w))) with hu
  have e0 : tailN κ₂ R = bif Nat.blt 0 u && Nat.ble 72090 R then
      40206528 * 2 ^ 192 * (2 * κ₂ + w) ^ 2 * κ₂ * (4 * R + κ₂) / (25 * R ^ 4 * u) + 1 else big := by
    have ew : Nat.add (Nat.div (Nat.mul 1822 (Nat.pow 2 64)) (Nat.mul 1000 (Nat.pow R 3))) 1 = w := by
      rw [hw]; simp only [Nat.mul_eq, Nat.add_eq, Nat.pow_eq, ndiv]
    unfold tailN
    rw [ew]
    simp only [Nat.mul_eq, Nat.sub_eq, Nat.add_eq, Nat.pow_eq, ndiv]
    rw [← hu]
  rw [e0] at h ⊢
  obtain ⟨hc, -⟩ := cond_big h
  clear h
  rw [hc, Bool.cond_true]
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
  obtain ⟨hu0, hR⟩ := hc
  have hRr : (72090 : ℝ) ≤ R := by exact_mod_cast hR
  have hle : 2000 * 4294967296 + 348 * κ₂ ^ 2 + 348 * (w * (2 * κ₂ + w)) ≤ 2000 * R ^ 2 := by
    rw [hu] at hu0; exact (Nat.sub_pos_iff_lt.mp hu0).le
  have hur : (u : ℝ) = 2000 * (R : ℝ) ^ 2 - (2000 * oR + 348 * (κ₂ : ℝ) ^ 2 + 348 * (w * (2 * κ₂ + w))) := by
    rw [hu, Nat.cast_sub hle]; unfold oR; push_cast; ring
  have hu0r : (0 : ℝ) < u := by exact_mod_cast hu0
  have ho := oR_pos
  set r : ℝ := (R : ℝ) / 65536 with hr
  have hr1 : 1.1 ≤ r := by rw [hr, le_div_iff₀ (by norm_num)]; linarith
  have hr0 : 0 < r := by linarith
  set W : ℝ := 1.822 / r ^ 3 with hWd
  set W' : ℝ := (w : ℝ) / 65536 with hW'
  have hWW : W ≤ W' := by
    have h1 := floor_le (1822 * 2 ^ 64) (1000 * R ^ 3)
    rw [← hw] at h1
    have hR0 : (0 : ℝ) < R := by linarith
    rw [hW', le_div_iff₀ (by norm_num)]
    refine le_trans (le_of_eq ?_) h1
    rw [hWd, hr]; push_cast; field_simp; ring
  have hW0 : 0 < W := by positivity
  set K : ℝ := (κ₂ : ℝ) / 65536 with hK
  have hκK : κ ≤ K := by rw [hK, le_div_iff₀ (by norm_num)]; linarith [hκ.upp]
  have hκ0 := hκ.pos
  set U : ℝ := 2 * r ^ 2 - 2 - theta0 * κ ^ 2 - theta0 * (W * (2 * κ + W)) with hUd
  have hθ : (0 : ℝ) ≤ theta0 := by norm_num [theta0]
  have hUu : (u : ℝ) / (1000 * oR) ≤ U := by
    have e1 : (u : ℝ) / (1000 * oR) = 2 * r ^ 2 - 2 - theta0 * K ^ 2 - theta0 * (W' * (2 * K + W')) := by
      rw [hur, hr, hK, hW']; unfold theta0 oR; field_simp; ring
    rw [e1, hUd]
    have h1 : theta0 * κ ^ 2 ≤ theta0 * K ^ 2 := by gcongr
    have h2 : theta0 * (W * (2 * κ + W)) ≤ theta0 * (W' * (2 * K + W')) := by gcongr
    linarith
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hUu
  have main := tail_bound κ r hκ0 hr1 hU0
  have hset : dSet κ ∩ {z | rr R ≤ z.1 ∧ z.1 ≤ z.2} = dSet κ ∩ {z | r ^ 2 ≤ z.1 ∧ z.1 ≤ z.2} := by rw [rr_sq]
  rw [hset]
  refine le_trans main (ENNReal.ofReal_le_ofReal ?_)
  set N := 40206528 * 2 ^ 192 * (2 * κ₂ + w) ^ 2 * κ₂ * (4 * R + κ₂) / (25 * R ^ 4 * u) + 1 with hN
  have e2 : ((1 - l) * (N : ℝ) + l * N) / unitW = N / unitW := by ring
  rw [e2]
  have hR0 : (0 : ℝ) < R := by linarith
  calc theta0 ^ 2 * (2 * κ + W) ^ 2 * 3.32 * κ * (2 / r ^ 3 + κ / (2 * r ^ 4)) / (4 * U)
      ≤ theta0 ^ 2 * (2 * K + W') ^ 2 * 3.32 * K * (2 / r ^ 3 + K / (2 * r ^ 4)) / (4 * ((u : ℝ) / (1000 * oR))) := by gcongr
    _ = (40206528 * 2 ^ 192 * (2 * κ₂ + w) ^ 2 * κ₂ * (4 * R + κ₂)) / (25 * (R : ℝ) ^ 4 * u) / unitW := by
        rw [hr, hK, hW']; unfold theta0 oR unitW oR; field_simp; ring
    _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ unitW_pos.le
        refine le_trans (le_of_eq ?_) (floor_le _ _)
        push_cast; ring

/-- Every `κ` between the ends has its ratio. -/
theorem exists_mix {κ₁ κ₂ : ℕ} (h0 : 0 < κ₁) (h12 : κ₁ < κ₂) {κ : ℝ} (h₁ : (κ₁ : ℝ) ≤ 65536 * κ)
    (h₂ : 65536 * κ ≤ κ₂) : ∃ l, Mix κ κ₁ κ₂ l := by
  have h0r : (0 : ℝ) < κ₁ := by exact_mod_cast h0
  have h12r : (κ₁ : ℝ) < κ₂ := by exact_mod_cast h12
  have hκ0 : 0 < κ := by linarith
  have hD : 0 < (κ₂ : ℝ) ^ 2 - (κ₁ : ℝ) ^ 2 := by nlinarith
  refine ⟨((65536 * κ) ^ 2 - (κ₁ : ℝ) ^ 2) / ((κ₂ : ℝ) ^ 2 - (κ₁ : ℝ) ^ 2), hκ0, ?_, ?_, ?_, h₁, h₂⟩
  · exact div_nonneg (by nlinarith) hD.le
  · rw [div_le_one hD]; nlinarith
  · obtain ⟨l, hl⟩ : ∃ l, l = ((65536 * κ) ^ 2 - (κ₁ : ℝ) ^ 2) / ((κ₂ : ℝ) ^ 2 - (κ₁ : ℝ) ^ 2) := ⟨_, rfl⟩
    rw [← hl]
    have : l * ((κ₂ : ℝ) ^ 2 - (κ₁ : ℝ) ^ 2) = (65536 * κ) ^ 2 - (κ₁ : ℝ) ^ 2 := by rw [hl, div_mul_cancel₀ _ hD.ne']
    rw [eq_div_iff oR_pos.ne']; unfold oR; push_cast; nlinarith

theorem endOK_spec {κ₁ κ₂ R w s : ℕ} {e : Bool} {cols : List (ℕ × ℕ)} (he : endOK κ₁ κ₂ e R w s cols = true) :
    origin κ₁ κ₂ (nr w) (ny w) s + (columns κ₁ κ₂ e R cols (nr w) (ny w) + tailN κ₂ R) < big ∧
      6000 * (2 * (origin κ₁ κ₂ (nr w) (ny w) s + (columns κ₁ κ₂ e R cols (nr w) (ny w) + tailN κ₂ R)) + chordN κ₁ κ₂)
        ≤ 1999 * exactN (bif e then κ₁ else κ₂) := by
  unfold endOK at he
  dsimp only at he
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at he
  exact he

/-- The comparison of the numbers at the end. -/
theorem final_numbers {S₁ S₂ c P₁ P₂ p l W : ℝ} (hW : 0 < W) (l0 : 0 ≤ l) (l1 : 0 ≤ 1 - l) (hc0 : 0 ≤ c)
    (d₁ : 6000 * (2 * S₁ + c) ≤ 1999 * (3 * W * P₁)) (d₂ : 6000 * (2 * S₂ + c) ≤ 1999 * (3 * W * P₂))
    (hch : (1 - l) * P₁ + l * P₂ ≤ p + c / W) : 2 * (((1 - l) * S₁ + l * S₂) / W) ≤ (1 - 1 / 2000) * p := by
  have f₁ := mul_le_mul_of_nonneg_left d₁ l1
  have f₂ := mul_le_mul_of_nonneg_left d₂ l0
  have g : 2 * ((1 - l) * S₁ + l * S₂) + c ≤ (1 - 1 / 2000) * W * ((1 - l) * P₁ + l * P₂) := by linarith
  have g2 : 2 * (((1 - l) * S₁ + l * S₂) / W) = (2 * ((1 - l) * S₁ + l * S₂)) / W := by ring
  rw [g2, div_le_iff₀ hW]
  have g3 : ((1 - l) * P₁ + l * P₂) * W ≤ p * W + c := by
    have := mul_le_mul_of_nonneg_right hch hW.le
    have e : (p + c / W) * W = p * W + c := by field_simp
    rw [e] at this; exact this
  linarith

/-- **An accepted interval.** -/
theorem interval_spec {κ₁ κ₂ R w s : ℕ} {cols : List (ℕ × ℕ)} (h : intervalOK κ₁ κ₂ R w s cols = true) {κ : ℝ}
    (h₁ : (κ₁ : ℝ) ≤ 65536 * κ) (h₂ : 65536 * κ ≤ κ₂) :
    gInt κ ≤ ENNReal.ofReal ((1 - 1 / 2000) * pInt κ) := by
  unfold intervalOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    Nat.blt_eq, Nat.blt_eq, Nat.ble_eq, Nat.ble_eq] at h
  obtain ⟨h0, h12, h2, hw, he₁, he₂⟩ := h
  have hN : NodeP (nr w) (ny w) := hw
  obtain ⟨l, hκ⟩ := exists_mix h0 h12 h₁ h₂
  have l0 := hκ.l0
  have l1 : 0 ≤ 1 - l := sub_nonneg.mpr hκ.l1
  obtain ⟨b₁, c₁⟩ := endOK_spec he₁
  obtain ⟨b₂, c₂⟩ := endOK_spec he₂
  rw [Bool.cond_true] at c₁
  rw [Bool.cond_false] at c₂
  have q₁ := lt_of_le_of_lt (Nat.le_add_left _ _) b₁
  have q₂ := lt_of_le_of_lt (Nat.le_add_left _ _) b₂
  have I₁ := origin_spec hκ h12 hN (lt_of_le_of_lt (Nat.le_add_right _ _) b₁)
  have I₂ := columns_spec hκ h0 h12 cols (nr w) (ny w) hN (lt_of_le_of_lt (Nat.le_add_right _ _) q₁)
    (lt_of_le_of_lt (Nat.le_add_right _ _) q₂)
  have I₃ := tail_spec (R := R) hκ (lt_of_le_of_lt (Nat.le_add_left _ _) q₁)
  clear b₁ b₂ q₁ q₂ he₁ he₂
  generalize origin κ₁ κ₂ (nr w) (ny w) s = P at I₁ c₁ c₂
  generalize columns κ₁ κ₂ true R cols (nr w) (ny w) = C₁ at I₂ c₁
  generalize columns κ₁ κ₂ false R cols (nr w) (ny w) = C₂ at I₂ c₂
  generalize tailN κ₂ R = T at I₃ c₁ c₂
  have half : ∫⁻ z in dSet κ ∩ {z | z.1 ≤ z.2}, phiE κ z ≤ mixW l (P + (C₁ + T)) (P + (C₂ + T)) := by
    rw [← mixW_add l0 hκ.l1, ← mixW_add l0 hκ.l1]
    refine le_trans (lintegral_mono_set ?_) (le_trans (lintegral_union_le _ _ _) (add_le_add I₁
      (le_trans (lintegral_union_le _ _ _) (add_le_add I₂ I₃))))
    rintro z ⟨hz, hz1⟩
    rcases lt_or_ge z.1 (rr (nr w)) with g | g
    · exact Or.inl ⟨hz, g⟩
    · rcases lt_or_ge z.1 (rr R) with g' | g'
      · exact Or.inr (Or.inl ⟨hz, g, g', hz1⟩)
      · exact Or.inr (Or.inr ⟨hz, g', hz1⟩)
  have hfull : gInt κ = 2 * ∫⁻ z in dSet κ ∩ {z | z.1 ≤ z.2}, phiE κ z :=
    lintegral_half (dSet κ) (measurableSet_dSet κ) (fun z hz => swap_mem_dSet hz) (phiE κ)
      (fun z => by unfold phiE; rw [Prod.fst_swap, Prod.snd_swap, phi_swap])
  rw [hfull]
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  refine le_trans (mul_le_mul_right half 2) ?_
  unfold mixW
  rw [e2, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hW := unitW_pos
  have hch := pInt_chord hκ h0 h12 h2
  have d₁ : 6000 * (2 * ((P + (C₁ + T) : ℕ) : ℝ) + chordN κ₁ κ₂) ≤ 1999 * (3 * unitW * pInt ((κ₁ : ℝ) / 65536)) := by
    rw [← exactN_spec]; exact_mod_cast c₁
  have d₂ : 6000 * (2 * ((P + (C₂ + T) : ℕ) : ℝ) + chordN κ₁ κ₂) ≤ 1999 * (3 * unitW * pInt ((κ₂ : ℝ) / 65536)) := by
    rw [← exactN_spec]; exact_mod_cast c₂
  exact final_numbers hW l0 l1 (Nat.cast_nonneg _) d₁ d₂ hch

/-- **An accepted chain.** -/
theorem chain_spec {a b : ℕ} (h : Chain a b) : ∀ κ : ℝ, (a : ℝ) ≤ 65536 * κ → 65536 * κ < b →
    gInt κ ≤ ENNReal.ofReal ((1 - 1 / 2000) * pInt κ) := by
  induction h with
  | refl => intro κ h1 h2; linarith
  | step _ h' ih =>
    intro κ h1 h2
    rename_i b c R w s cols _
    rcases lt_or_ge (65536 * κ) (b : ℝ) with h3 | h3
    · exact ih κ h1 h3
    · exact interval_spec h' h3 h2.le

end HubbardFerro.Cert3D
