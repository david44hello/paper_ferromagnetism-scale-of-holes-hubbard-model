-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.SoundRect

/-! # The computed bound of a rectangle that ends at `|p| = |p + K| = 1` -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set Cert
open scoped ENNReal

theorem touches_iff {m n : ℕ} : touches m n = true ↔ m = 65536 ∨ n = 65536 := by
  unfold touches; rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq]

theorem rectOf_near {m₀ m₁ y₀ y₁ κ₁ κ₂ : ℕ} {e : Bool} {n₀ n₁ v₀ v₁ : ℕ} (hn : oneSide n₀ n₁ = true) (hv : 0 < v₀ + v₁)
    (ht : (touches m₀ m₁ && touches n₀ n₁) = true) :
    rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ e n₀ n₁ v₀ v₁
      = bif nearOK (m₁ * m₁) && nearOK (n₁ * n₁) then
          near (inside m₁) (inside n₁) (m₁ * m₁ - m₀ * m₀) (n₁ * n₁ - n₀ * n₀) (bif e then κ₁ * κ₁ else κ₂ * κ₂) (κ₂ * κ₂)
        else big := by
  have hv' : Nat.blt 0 (Nat.add v₀ v₁) = true := by rw [Nat.blt_eq]; exact hv
  unfold rectOf withData rect
  rw [hn, hv', ht]; rfl

/-- The interval of squared radii next to 1. -/
theorem nearS_eq {m n : ℕ} (h : oneSide m n = true) (ht : touches m n = true) :
    Ico (rr m) (rr n) = nearS (inside n) (((n * n - m * m : ℕ) : ℝ) / oR) := by
  obtain ⟨hlt, h2⟩ := oneSide_spec h
  have hsq := Nat.mul_self_lt_mul_self hlt
  have e1 : ((n * n - m * m : ℕ) : ℝ) / oR = rr n - rr m := by
    rw [Nat.cast_sub hsq.le]; unfold rr; rw [sub_div]
  rw [e1]
  rcases touches_iff.mp ht with h3 | h3
  · subst h3
    have e2 : inside n = false := inside_false_iff.mpr hlt
    rw [e2, rr_one]; unfold nearS; simp
  · subst h3
    have e2 : inside 65536 = true := inside_iff.mpr le_rfl
    rw [e2, rr_one]; unfold nearS; simp

theorem nearV_cast (i j : Bool) (X Y k : ℕ) :
    nearVR i j ((X : ℝ) / oR) (Y / oR) (k / oR) = nearV i j X Y k / (100000 * oR) := by
  have ho := oR_pos
  have hm : ∀ u v : ℝ, max (u / (100000 * oR)) (v / (100000 * oR)) = max u v / (100000 * oR) := fun u v =>
    (max_div_div_right (by positivity) u v)
  cases i <;> cases j
  · have e : nearV false false X Y k = max (34800 * k) (71400 * (X + Y)) := by
      simp only [nearV, Bool.cond_false, mx_eq, Nat.mul_eq, Nat.add_eq]
    rw [e, Nat.cast_max, ← hm]; simp only [nearVR, Bool.cond_false]
    congr 1 <;> push_cast <;> field_simp <;> ring
  · have e : nearV false true X Y k = max (34800 * k + 200000 * Y) (39460 * (X + Y)) := by
      simp only [nearV, Bool.cond_false, Bool.cond_true, mx_eq, Nat.mul_eq, Nat.add_eq]
    rw [e, Nat.cast_max, ← hm]; simp only [nearVR, Bool.cond_false, Bool.cond_true]
    congr 1 <;> push_cast <;> field_simp <;> ring
  · have e : nearV true false X Y k = max (34800 * k + 200000 * X) (39460 * (X + Y)) := by
      simp only [nearV, Bool.cond_false, Bool.cond_true, mx_eq, Nat.mul_eq, Nat.add_eq]
    rw [e, Nat.cast_max, ← hm]; simp only [nearVR, Bool.cond_false, Bool.cond_true]
    congr 1 <;> push_cast <;> field_simp <;> ring
  · have e : nearV true true X Y k = 34800 * k + 7605 * (X + Y) := by
      simp only [nearV, Bool.cond_true, Nat.mul_eq, Nat.add_eq]
    rw [e]; simp only [nearVR, Bool.cond_true]
    push_cast; field_simp; ring

/-- `nearVR` is convex in `k`. -/
theorem nearVR_convex (i j : Bool) {X Y k₁ k₂ l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) :
    nearVR i j X Y ((1 - l) * k₁ + l * k₂) ≤ (1 - l) * nearVR i j X Y k₁ + l * nearVR i j X Y k₂ := by
  have l1' : 0 ≤ 1 - l := by linarith
  have hm : ∀ a b a₁ b₁ a₂ b₂ : ℝ, a = (1 - l) * a₁ + l * a₂ → b = (1 - l) * b₁ + l * b₂ →
      max a b ≤ (1 - l) * max a₁ b₁ + l * max a₂ b₂ := by
    intro a b a₁ b₁ a₂ b₂ h1 h2
    have p1 := mul_le_mul_of_nonneg_left (le_max_left a₁ b₁) l1'
    have p2 := mul_le_mul_of_nonneg_left (le_max_right a₁ b₁) l1'
    have p3 := mul_le_mul_of_nonneg_left (le_max_left a₂ b₂) l0
    have p4 := mul_le_mul_of_nonneg_left (le_max_right a₂ b₂) l0
    exact max_le (by linarith) (by linarith)
  cases i <;> cases j <;> simp only [nearVR, Bool.cond_true, Bool.cond_false]
  · exact hm _ _ _ _ _ _ (by ring) (by ring)
  · exact hm _ _ _ _ _ _ (by ring) (by ring)
  · exact hm _ _ _ _ _ _ (by ring) (by ring)
  · exact le_of_eq (by ring)

theorem nearVR_nonneg (i j : Bool) {X Y k : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hk : 0 ≤ k) : 0 ≤ nearVR i j X Y k := by
  cases i <;> cases j <;> simp only [nearVR, Bool.cond_true, Bool.cond_false]
  · exact le_trans (by positivity) (le_max_left _ _)
  · exact le_trans (by positivity) (le_max_left _ _)
  · exact le_trans (by positivity) (le_max_left _ _)
  · positivity

theorem nearQ_pos (i j : Bool) (k : ℕ) : 0 < nearQ i j k := by
  cases i <;> cases j <;> simp only [nearQ, Bool.cond_true, Bool.cond_false]
  · rcases h1 : Nat.ble k 8589934592 with _ | _
    · rcases h2 : Nat.ble k 17179869184 with _ | _
      · show 0 < 286; norm_num
      · have h3 := Nat.ble_eq.mp h2
        have h4 : 179 * k / 4294967296 ≤ 716 := by omega
        show 0 < 1000 - (179 * k / 4294967296 + 1)
        omega
    · show 0 < 643; norm_num
  all_goals norm_num

theorem nearQ_le (i j : Bool) {k : ℕ} {t : ℝ} (ht : t ≤ (k : ℝ) / oR) : (nearQ i j k : ℝ) / 1000 ≤ nearQR i j t := by
  have ho := oR_pos
  cases i <;> cases j <;> simp only [nearQ, nearQR, Bool.cond_true, Bool.cond_false]
  · rcases h1 : Nat.ble k 8589934592 with _ | _
    · have h1' : 8589934592 < k := by
        by_contra h; rw [Nat.ble_eq.mpr (by omega)] at h1; exact absurd h1 (by decide)
      rcases h2 : Nat.ble k 17179869184 with _ | _
      · have : ((286 : ℕ) : ℝ) / 1000 = 0.286 := by norm_num
        show ((286 : ℕ) : ℝ) / 1000 ≤ _
        rw [this]; split_ifs <;> first | (norm_num; done) | linarith
      · have h3 := Nat.ble_eq.mp h2
        have h4 : 179 * k / 4294967296 ≤ 716 := by omega
        have h5 := div_le_floor (179 * k) 4294967296
        show ((1000 - (179 * k / 4294967296 + 1) : ℕ) : ℝ) / 1000 ≤ _
        rw [Nat.cast_sub (by omega)]
        rw [oR_cast] at h5
        set f := 179 * k / 4294967296
        have h6 : 2 < (k : ℝ) / oR := by
          rw [lt_div_iff₀ ho]; have : ((8589934592 : ℕ) : ℝ) < k := by exact_mod_cast h1'
          have e : 2 * oR = ((8589934592 : ℕ) : ℝ) := by unfold oR; norm_num
          rw [e]; exact this
        have h7 : ((179 * k : ℕ) : ℝ) / oR = 179 * (k / oR) := by push_cast; ring
        rw [h7] at h5
        push_cast
        split_ifs <;> linarith
    · have h3 := Nat.ble_eq.mp h1
      have h6 : (k : ℝ) / oR ≤ 2 := by
        rw [div_le_iff₀ ho]; have : (k : ℝ) ≤ ((8589934592 : ℕ) : ℝ) := by exact_mod_cast h3
        have e : 2 * oR = ((8589934592 : ℕ) : ℝ) := by unfold oR; norm_num
        rw [e]; exact this
      show ((643 : ℕ) : ℝ) / 1000 ≤ _
      rw [if_pos (by linarith)]; norm_num
  all_goals norm_num

theorem nearOK_spec {a : ℕ} (h : nearOK a = true) : 10 * a ≤ 47244640256 := by
  unfold nearOK at h; rw [Nat.ble_eq, Nat.mul_eq] at h; exact h

theorem near_eq (i j : Bool) (X Y k k₂ : ℕ) :
    near i j X Y k k₂ = nearV i j X Y k ^ 2 * mn (2 * X + 2 * Y) (mn (4 * X + Y) (X + 4 * Y)) * Nat.pow 2 64
      / (2500 * nearQ i j k₂) + 1 := by
  unfold near
  generalize Nat.pow 2 64 = c
  simp only [Nat.mul_eq, Nat.pow_eq, ndiv, Nat.add_eq]

theorem rect_spec_near {m₀ m₁ y₀ y₁ n₀ n₁ v₀ v₁ κ₁ κ₂ : ℕ} (hm : oneSide m₀ m₁ = true) (hκκ : κ₁ ≤ κ₂)
    (ht : (touches m₀ m₁ && touches n₀ n₁) = true) {κ l : ℝ} (hκ : Mix κ κ₁ κ₂ l)
    (h₁ : rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ true n₀ n₁ v₀ v₁ < big) :
    ∫⁻ z in dSet κ ∩ cellS m₀ m₁ n₀ n₁, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2))
      ≤ ENNReal.ofReal (((1 - l) * rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ true n₀ n₁ v₀ v₁
          + l * rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ false n₀ n₁ v₀ v₁) / unitW) := by
  obtain ⟨hn, hv⟩ := rectOf_big h₁
  rw [rectOf_near hn hv ht] at h₁ ⊢
  rw [rectOf_near hn hv ht]
  rcases hok : (nearOK (m₁ * m₁) && nearOK (n₁ * n₁)) with _ | _
  · rw [hok, Bool.cond_false] at h₁; exact absurd h₁ (lt_irrefl _)
  clear h₁
  simp only [Bool.cond_true, Bool.cond_false]
  rw [Bool.and_eq_true] at hok ht
  have ho := oR_pos
  have hmlt := Nat.mul_self_lt_mul_self (oneSide_spec hm).1
  have hnlt := Nat.mul_self_lt_mul_self (oneSide_spec hn).1
  set i := inside m₁ with hi
  set j := inside n₁ with hj
  set X := m₁ * m₁ - m₀ * m₀ with hX
  set Y := n₁ * n₁ - n₀ * n₀ with hY
  have hX0 : 0 < X := by omega
  have hY0 : 0 < Y := by omega
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX0
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY0
  have small : ∀ {m n : ℕ}, oneSide m n = true → touches m n = true → nearOK (n * n) = true → inside n = false →
      ((n * n - m * m : ℕ) : ℝ) / oR ≤ 0.1 := by
    intro m n h1 h2 h3 h4
    have h5 := inside_false_iff.mp h4
    have h6 : m = 65536 := by rcases touches_iff.mp h2 with h | h <;> omega
    have h7 : 10 * (n * n) ≤ 47244640256 := nearOK_spec h3
    have h8 : 10 * (n * n - m * m) ≤ 4294967296 := by subst h6; omega
    have h9 : 10 * ((n * n - m * m : ℕ) : ℝ) ≤ oR := by rw [← oR_cast]; exact_mod_cast h8
    rw [div_le_iff₀ ho]; linarith
  have set_eq : cellS m₀ m₁ n₀ n₁ = nearS i ((X : ℝ) / oR) ×ˢ nearS j ((Y : ℝ) / oR) := by
    unfold cellS; rw [nearS_eq hm ht.1, nearS_eq hn ht.2]
  rw [set_eq]
  set k₁ := κ₁ * κ₁ with hk₁
  set k₂ := κ₂ * κ₂ with hk₂
  have hk12 : k₁ ≤ k₂ := Nat.mul_le_mul hκκ hκκ
  set V₁ := nearV i j X Y k₁
  set V₂ := nearV i j X Y k₂
  set Q := nearQ i j k₂
  set I := mn (2 * X + 2 * Y) (mn (4 * X + Y) (X + 4 * Y)) with hI
  have hQ : 0 < Q := nearQ_pos i j k₂
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have l0 := hκ.l0
  have l1 : 0 ≤ 1 - l := by linarith [hκ.l1]
  -- the squares
  have hsq : κ ^ 2 = (1 - l) * ((k₁ : ℝ) / oR) + l * ((k₂ : ℝ) / oR) := by rw [hκ.sq]; ring
  have hsq2 : κ ^ 2 ≤ (k₂ : ℝ) / oR := by
    have : (k₁ : ℝ) / oR ≤ (k₂ : ℝ) / oR := by have : (k₁ : ℝ) ≤ k₂ := by exact_mod_cast hk12
                                               gcongr
    rw [hsq]; nlinarith
  set v₁' := (V₁ : ℝ) / (100000 * oR)
  set v₂' := (V₂ : ℝ) / (100000 * oR)
  have hV : nearVR i j ((X : ℝ) / oR) (Y / oR) (κ ^ 2) ≤ (1 - l) * v₁' + l * v₂' := by
    rw [hsq]; refine le_trans (nearVR_convex i j l0 hκ.l1) (le_of_eq ?_)
    rw [nearV_cast, nearV_cast]
  -- the choice of the weight
  obtain ⟨τ, hτ, hτI⟩ : ∃ τ : ℝ, 0 < τ ∧ τ * ((X : ℝ) / oR) + (Y / oR) / τ = (I : ℝ) / (2 * oR) := by
    have hIe : I = min (2 * X + 2 * Y) (min (4 * X + Y) (X + 4 * Y)) := by rw [hI, mn_eq, mn_eq]
    rcases min_choice (2 * X + 2 * Y) (min (4 * X + Y) (X + 4 * Y)) with h | h
    · refine ⟨1, one_pos, ?_⟩; rw [hIe, h]; push_cast; field_simp
    · rcases min_choice (4 * X + Y) (X + 4 * Y) with h' | h'
      · refine ⟨2, two_pos, ?_⟩; rw [hIe, h, h']; push_cast; field_simp; ring
      · refine ⟨1 / 2, by norm_num, ?_⟩; rw [hIe, h, h']; push_cast; field_simp; ring
  have main := near_phi i j (κ := κ) (X := (X : ℝ) / oR) (Y := (Y : ℝ) / oR) (q := (Q : ℝ) / 1000)
    (V := (1 - l) * v₁' + l * v₂') (τ := τ) (by positivity) (by positivity)
    (fun h => small hm ht.1 hok.1 h) (fun h => small hn ht.2 hok.2 h) (by positivity) (nearQ_le i j hsq2) hV hτ
  refine le_trans main (ENNReal.ofReal_le_ofReal ?_)
  rw [hτI]
  have conv : ((1 - l) * v₁' + l * v₂') ^ 2 ≤ (1 - l) * v₁' ^ 2 + l * v₂' ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg l0 l1) (sq_nonneg (v₁' - v₂'))]
  have hc := c64
  have low : ∀ V c : ℕ, (c : ℝ) = oR ^ 2 →
      (V : ℝ) ^ 2 * I * oR ^ 2 / (2500 * Q) ≤ ((V ^ 2 * I * c / (2500 * Q) + 1 : ℕ) : ℝ) := by
    intro V c hc
    have h := div_le_floor (V ^ 2 * I * c) (2500 * Q)
    rw [← hc, Nat.cast_add, Nat.cast_one]; refine le_trans (le_of_eq ?_) h
    push_cast; ring
  have n₁ : (V₁ : ℝ) ^ 2 * I * oR ^ 2 / (2500 * Q) ≤ (near i j X Y k₁ k₂ : ℝ) := by rw [near_eq]; exact low V₁ _ hc
  have n₂ : (V₂ : ℝ) ^ 2 * I * oR ^ 2 / (2500 * Q) ≤ (near i j X Y k₂ k₂ : ℝ) := by rw [near_eq]; exact low V₂ _ hc
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg _
  calc ((1 - l) * v₁' + l * v₂') ^ 2 / (4 * ((Q : ℝ) / 1000)) * ((I : ℝ) / (2 * oR))
      ≤ ((1 - l) * v₁' ^ 2 + l * v₂' ^ 2) / (4 * ((Q : ℝ) / 1000)) * ((I : ℝ) / (2 * oR)) := by gcongr
    _ = ((1 - l) * ((V₁ : ℝ) ^ 2 * I * oR ^ 2 / (2500 * Q)) + l * ((V₂ : ℝ) ^ 2 * I * oR ^ 2 / (2500 * Q))) / unitW := by
        unfold unitW; simp only [v₁', v₂']; field_simp; ring
    _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ unitW_pos.le
        exact add_le_add (mul_le_mul_of_nonneg_left n₁ l1) (mul_le_mul_of_nonneg_left n₂ l0)

/-- The bound of the integral over a rectangle. -/
theorem rect_spec {m₀ m₁ y₀ y₁ n₀ n₁ v₀ v₁ κ₁ κ₂ : ℕ} (hm : oneSide m₀ m₁ = true) (hy : 0 < y₀ + y₁)
    (hN₀ : NodeP m₀ y₀) (hN₁ : NodeP m₁ y₁) (hM₀ : NodeP n₀ v₀) (hM₁ : NodeP n₁ v₁) (hκκ : κ₁ ≤ κ₂)
    {κ l : ℝ} (hκ : Mix κ κ₁ κ₂ l)
    (h₁ : rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ true n₀ n₁ v₀ v₁ < big) (h₂ : rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ false n₀ n₁ v₀ v₁ < big) :
    ∫⁻ z in dSet κ ∩ cellS m₀ m₁ n₀ n₁, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2))
      ≤ ENNReal.ofReal (((1 - l) * rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ true n₀ n₁ v₀ v₁
          + l * rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ false n₀ n₁ v₀ v₁) / unitW) := by
  rcases ht : (touches m₀ m₁ && touches n₀ n₁) with _ | _
  · exact le_trans (lintegral_mono_set inter_subset_right) (rect_spec_far hm hy hN₀ hN₁ hM₀ hM₁ hκκ ht hκ h₁ h₂)
  · exact rect_spec_near hm hκκ ht hκ h₁

end HubbardFerro.Cert3D
