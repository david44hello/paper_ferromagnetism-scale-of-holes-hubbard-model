-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.SoundInt
public import HubbardFerro.Cert2D.Near

/-! # What an accepted cell means for the integrals -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

open MeasureTheory Set Cert
open scoped ENNReal

/-- The coordinate of `A` in the column. -/
def sCo (a₀ a₁ : ℕ) (A : ℝ) : ℝ := (A - (a₀ : ℝ) / oR) / ((a₁ : ℝ) / oR - (a₀ : ℝ) / oR)

/-- The majorant of a column. -/
def rCol (C : Col) (a₀ a₁ : ℕ) (l k A B : ℝ) : ℝ :=
  ((1 - sCo a₀ a₁ A) * ((C.hi - oR * B) * C.s₀₀ + (oR * B - C.lo) * C.s₀₁)
    + sCo a₀ a₁ A * ((C.hi - oR * B) * C.s₁₀ + (oR * B - C.lo) * C.s₁₁)) / 2 ^ 96 - mix l C.z₁ C.z₂ / 2 ^ 96
    + C.g / oR * w2 A B k

theorem measurable_rCol (C : Col) (a₀ a₁ : ℕ) (l k : ℝ) : Measurable fun z : ℝ × ℝ => rCol C a₀ a₁ l k z.1 z.2 := by
  unfold rCol sCo w2; fun_prop

/-- The majorant at a corner. -/
def cc (C : Col) (s₀ s₁ z k a b : ℕ) : ℝ := ((upN C s₀ s₁ a b : ℝ) - z - C.g * vN a b k) / 2 ^ 96

theorem upN_cast {C : Col} {b : ℕ} (h0 : C.lo ≤ b) (h1 : b ≤ C.hi) (s₀ s₁ a : ℕ) :
    (upN C s₀ s₁ a b : ℝ) = ((C.hi : ℝ) - b) * s₀ + ((b : ℝ) - C.lo) * s₁ + C.g * ((4 * a * b : ℕ) : ℝ) := by
  have e : upN C s₀ s₁ a b = (C.hi - b) * s₀ + (b - C.lo) * s₁ + C.g * (4 * a * b) := by
    unfold upN; simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  rw [e]; push_cast [Nat.cast_sub h0, Nat.cast_sub h1]; ring

theorem cc_eq {C : Col} {b : ℕ} (h0 : C.lo ≤ b) (h1 : b ≤ C.hi) (s₀ s₁ z k a : ℕ) :
    cc C s₀ s₁ z k a b = (((C.hi : ℝ) - b) * s₀ + ((b : ℝ) - C.lo) * s₁) / 2 ^ 96 - (z : ℝ) / 2 ^ 96
      + C.g / oR * w2 ((a : ℝ) / oR) ((b : ℝ) / oR) ((k : ℝ) / oR) := by
  have ho := oR_pos
  have h := w2_cast a b k
  unfold cc
  rw [upN_cast h0 h1]
  have e : C.g / oR * w2 ((a : ℝ) / oR) ((b : ℝ) / oR) ((k : ℝ) / oR) =
      C.g * (((4 * a * b : ℕ) : ℝ) - vN a b k) / 2 ^ 96 := by
    rw [← h, show (2 : ℝ) ^ 96 = oR ^ 3 by norm_num [oR]]; field_simp
  rw [e]; ring

theorem tri_eq_bl (x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ s t l : ℝ) :
    tri x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ s t l =
      bl (mix l x₀₀ y₀₀) (mix l x₀₁ y₀₁) (mix l x₁₀ y₁₀) (mix l x₁₁ y₁₁) s t := by
  unfold tri bl mix; ring

theorem tri_nonneg {x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ s t l : ℝ} (h₀₀ : 0 ≤ x₀₀) (h₀₁ : 0 ≤ x₀₁) (h₁₀ : 0 ≤ x₁₀) (h₁₁ : 0 ≤ x₁₁)
    (g₀₀ : 0 ≤ y₀₀) (g₀₁ : 0 ≤ y₀₁) (g₁₀ : 0 ≤ y₁₀) (g₁₁ : 0 ≤ y₁₁) (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (l0 : 0 ≤ l) (l1 : l ≤ 1) : 0 ≤ tri x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ s t l := by
  rw [tri_eq_bl]
  exact bl_nonneg (mix_nonneg l0 l1 h₀₀ g₀₀) (mix_nonneg l0 l1 h₀₁ g₀₁) (mix_nonneg l0 l1 h₁₀ g₁₀) (mix_nonneg l0 l1 h₁₁ g₁₁)
    hs hs1 ht ht1

section

variable {K : Mom 2} {tn k₁ k₂ a₀ a₁ b₀ b₁ : ℕ} {l : ℝ}

/-- The majorant is at least the interpolation of its values at the corners. -/
theorem rCol_ge (h : Ctx K tn k₁ k₂ a₀ a₁ l) {C : Col} (hb : b₀ < b₁) (hlo : C.lo ≤ b₀) (hhi : b₁ ≤ C.hi) {A B : ℝ}
    (hA : A ∈ Icc ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR)) (hB : B ∈ Icc ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR)) :
    tri (cc C C.s₀₀ C.s₀₁ C.z₁ k₁ a₀ b₀) (cc C C.s₀₀ C.s₀₁ C.z₁ k₁ a₀ b₁) (cc C C.s₁₀ C.s₁₁ C.z₁ k₁ a₁ b₀)
      (cc C C.s₁₀ C.s₁₁ C.z₁ k₁ a₁ b₁) (cc C C.s₀₀ C.s₀₁ C.z₂ k₂ a₀ b₀) (cc C C.s₀₀ C.s₀₁ C.z₂ k₂ a₀ b₁)
      (cc C C.s₁₀ C.s₁₁ C.z₂ k₂ a₁ b₀) (cc C C.s₁₀ C.s₁₁ C.z₂ k₂ a₁ b₁)
      ((A - (a₀ : ℝ) / oR) / ((a₁ : ℝ) / oR - (a₀ : ℝ) / oR)) ((B - (b₀ : ℝ) / oR) / ((b₁ : ℝ) / oR - (b₀ : ℝ) / oR)) l
      ≤ rCol C a₀ a₁ l (‖K‖ ^ 2) A B := by
  have ho := oR_pos
  have hw := w2_ge (h.cellW hb) hA hB
  obtain ⟨-, -, -, eB⟩ := (h.cellW hb).coord hA hB
  have hlo1 : C.lo ≤ b₁ := hlo.trans hb.le
  have hhi0 : b₀ ≤ C.hi := hb.le.trans hhi
  have hg : 0 ≤ (C.g : ℝ) / oR := by positivity
  have h1 := mul_le_mul_of_nonneg_left hw hg
  rw [cc_eq hlo hhi0, cc_eq hlo1 hhi, cc_eq hlo hhi0, cc_eq hlo1 hhi, cc_eq hlo hhi0, cc_eq hlo1 hhi, cc_eq hlo hhi0, cc_eq hlo1 hhi]
  unfold rCol sCo
  generalize (A - (a₀ : ℝ) / oR) / ((a₁ : ℝ) / oR - (a₀ : ℝ) / oR) = s at *
  generalize (B - (b₀ : ℝ) / oR) / ((b₁ : ℝ) / oR - (b₀ : ℝ) / oR) = t at *
  have e1 : oR * B = (1 - t) * b₀ + t * b₁ := by rw [eB]; field_simp; ring
  rw [e1]
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl h1)
  unfold tri bl mix; ring

/-- The known part. -/
def pKn (a₁ b₁ : ℕ) (k A : ℝ) : ℝ :=
  if a₁ ≤ 4294967296 then (if b₁ ≤ 4294967296 then 2 + theta1 * k / 2 else 2 * A) else 0

theorem posN_eq (tn a₁ b₁ k a : ℕ) :
    posN tn a₁ b₁ k a = if a₁ ≤ 4294967296 then (if b₁ ≤ 4294967296 then 2 ^ 97 + tn * k * 2 ^ 64 / 2000 + 1 else a * 2 ^ 65) else 0 := by
  unfold posN; rw [bif_ble, bif_ble]; simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, ndiv]

theorem pKn_nonneg (h : Ctx K tn k₁ k₂ a₀ a₁ l) {A : ℝ} (hA : 0 ≤ A) : 0 ≤ pKn a₁ b₁ (‖K‖ ^ 2) A := by
  have : 0 ≤ theta1 := by norm_num [theta1]
  unfold pKn; split_ifs <;> positivity

theorem pKn_le (h : Ctx K tn k₁ k₂ a₀ a₁ l) (hb : b₀ < b₁) {A B : ℝ} (hA : A ∈ Icc ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR))
    (hB : B ∈ Icc ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR)) :
    pKn a₁ b₁ (‖K‖ ^ 2) A ≤ tri ((posN tn a₁ b₁ k₁ a₀ : ℝ) / 2 ^ 96) ((posN tn a₁ b₁ k₁ a₀ : ℝ) / 2 ^ 96)
      ((posN tn a₁ b₁ k₁ a₁ : ℝ) / 2 ^ 96) ((posN tn a₁ b₁ k₁ a₁ : ℝ) / 2 ^ 96) ((posN tn a₁ b₁ k₂ a₀ : ℝ) / 2 ^ 96)
      ((posN tn a₁ b₁ k₂ a₀ : ℝ) / 2 ^ 96) ((posN tn a₁ b₁ k₂ a₁ : ℝ) / 2 ^ 96) ((posN tn a₁ b₁ k₂ a₁ : ℝ) / 2 ^ 96)
      ((A - (a₀ : ℝ) / oR) / ((a₁ : ℝ) / oR - (a₀ : ℝ) / oR)) ((B - (b₀ : ℝ) / oR) / ((b₁ : ℝ) / oR - (b₀ : ℝ) / oR)) l := by
  have ho := oR_pos
  obtain ⟨-, -, eA, -⟩ := (h.cellW hb).coord hA hB
  have l0 := h.l0
  have l1 := h.l1
  simp only [posN_eq]
  unfold pKn
  split_ifs with c1 c2
  · have q : ∀ k : ℕ, 2 + theta1 * ((k : ℝ) / oR) / 2 ≤ ((2 ^ 97 + tn * k * 2 ^ 64 / 2000 + 1 : ℕ) : ℝ) / 2 ^ 96 := by
      intro k
      rw [le_div_iff₀ (by positivity)]
      have hd := div_le_succ (tn * k * 2 ^ 64) 2000
      rw [h.hθ]
      push_cast at hd ⊢
      have e : (2 + (tn : ℝ) / 1000 * ((k : ℝ) / oR) / 2) * 2 ^ 96 =
          158456325028528675187087900672 + (tn : ℝ) * k * 18446744073709551616 / 2000 := by
        unfold oR; field_simp; ring
      rw [e]; linarith
    have q1 := q k₁
    have q2 := q k₂
    have hm := mix_mono l0 l1 q1 q2
    refine le_trans (le_of_eq ?_) (hm.trans (le_of_eq ?_))
    · rw [h.hk]; unfold mix; ring
    · unfold mix tri bl; ring
  · have e : ∀ a : ℕ, ((a * 2 ^ 65 : ℕ) : ℝ) / 2 ^ 96 = 2 * ((a : ℝ) / oR) := by
      intro a; push_cast; unfold oR; field_simp; ring
    simp only [e]
    generalize (A - (a₀ : ℝ) / oR) / ((a₁ : ℝ) / oR - (a₀ : ℝ) / oR) = s at *
    generalize (B - (b₀ : ℝ) / oR) / ((b₁ : ℝ) / oR - (b₀ : ℝ) / oR) = t at *
    rw [eA]; apply le_of_eq; unfold tri bl; ring
  · simp [tri, bl]

theorem fac_eq (a₀ a₁ b₁ : ℕ) : fac a₀ a₁ b₁ =
    if a₁ ≤ 4294967296 then (if b₁ ≤ 4294967296 then 1 else 2) else if b₁ ≤ a₀ then 0 else if b₁ ≤ a₁ then 1 else 2 := by
  unfold fac; rw [bif_ble, bif_ble, bif_ble, bif_ble]

theorem errN_eq (k₁ k₂ a₀ a₁ b₀ b₁ eA eB : ℕ) : errN k₁ k₂ a₀ a₁ b₀ b₁ eA eB =
    4 * (eA + eB) + (a₁ + b₁ + k₂) * 2 ^ 35 + if a₁ ≤ 4294967296 then 0 else
      eA + eB + 3 * (eA * max (b₁ - k₁) (k₂ - b₀) + eB * max (a₁ - k₁) (k₂ - a₀)) / 2 ^ 32 + 1 := by
  unfold errN; rw [bif_ble, mx_eq, mx_eq]; simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, ndiv]

theorem mixN_eq (a₁ b₁ a : ℕ) : mixN a₁ b₁ a =
    if a₁ ≤ 4294967296 ∧ ¬ b₁ ≤ 4294967296 then 4000 * (4294967296 - a) * 2 ^ 64 else 0 := by
  unfold mixN; rw [mixed_cond]; simp only [Nat.mul_eq, Nat.pow_eq, Nat.sub_eq]

theorem div_le_one_nat {x : ℕ} (hx : x ≤ 4294967296) : (x : ℝ) / oR ≤ 1 := by
  rw [div_le_one oR_pos, ← oR_cast]; exact_mod_cast hx

theorem one_le_div_nat {x : ℕ} (hx : 4294967296 ≤ x) : 1 ≤ (x : ℝ) / oR := by
  rw [le_div_iff₀ oR_pos, one_mul, ← oR_cast]; exact_mod_cast hx

/-- The error of the checker is a bound of the error of `nn`. -/
theorem errD_spec (k₁ k₂ a₀ a₁ b₀ b₁ eA eB E : ℕ) (hE : E = errN k₁ k₂ a₀ a₁ b₀ b₁ eA eB) :
    ErrD ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((eA : ℝ) / 2 ^ 96) ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR) ((eB : ℝ) / 2 ^ 96)
      ((k₁ : ℝ) / oR) ((k₂ : ℝ) / oR) (1 / oR) ((E : ℝ) / 2 ^ 96) := by
  have ho := oR_pos
  have e35 : 8 * (1 / oR) * ((a₁ : ℝ) / oR + (b₁ : ℝ) / oR + (k₂ : ℝ) / oR) = (((a₁ + b₁ + k₂) * 2 ^ 35 : ℕ) : ℝ) / 2 ^ 96 := by
    push_cast; unfold oR; field_simp; ring
  rw [errN_eq] at hE
  by_cases c : a₁ ≤ 4294967296
  · refine ⟨Or.inl ⟨div_le_one_nat c, ?_⟩⟩
    rw [ite_eq_left c] at hE
    have hA0 : (0 : ℝ) ≤ eA := Nat.cast_nonneg _
    rw [e35, hE, le_div_iff₀ (by positivity)]
    have : (4 * ((eB : ℝ) / 2 ^ 96) + (((a₁ + b₁ + k₂) * 2 ^ 35 : ℕ) : ℝ) / 2 ^ 96) * 2 ^ 96 =
        4 * (eB : ℝ) + (((a₁ + b₁ + k₂) * 2 ^ 35 : ℕ) : ℝ) := by field_simp
    rw [this, Nat.cast_add, Nat.cast_add, Nat.cast_mul 4, Nat.cast_add]; push_cast; linarith
  · rw [ite_eq_right c] at hE
    have sb : ∀ x y : ℕ, (x : ℝ) - y ≤ ((x - y : ℕ) : ℝ) := fun x y => by
      rw [sub_le_iff_le_add]
      have : x ≤ x - y + y := by omega
      exact_mod_cast this
    have mk : ∀ x y z w : ℕ, (x : ℝ) / oR - (y : ℝ) / oR ≤ ((max (x - y) (z - w) : ℕ) : ℝ) / oR ∧
        (z : ℝ) / oR - (w : ℝ) / oR ≤ ((max (x - y) (z - w) : ℕ) : ℝ) / oR := by
      intro x y z w
      constructor <;> rw [← sub_div] <;> refine div_le_div_of_nonneg_right ((sb _ _).trans ?_) ho.le
      · exact_mod_cast le_max_left _ _
      · exact_mod_cast le_max_right _ _
    refine ⟨Or.inr ⟨((max (a₁ - k₁) (k₂ - a₀) : ℕ) : ℝ) / oR, ((max (b₁ - k₁) (k₂ - b₀) : ℕ) : ℝ) / oR, (mk _ _ _ _).1,
      (mk _ _ _ _).2, (mk _ _ _ _).1, (mk _ _ _ _).2, ?_⟩⟩
    generalize max (a₁ - k₁) (k₂ - a₀) = Ma at *
    generalize max (b₁ - k₁) (k₂ - b₀) = Mb at *
    have hd := div_le_succ (3 * (eA * Mb + eB * Ma)) (2 ^ 32)
    rw [e35, hE, le_div_iff₀ (by positivity)]
    have e2 : (5 * ((eA : ℝ) / 2 ^ 96 + (eB : ℝ) / 2 ^ 96) + 3 * ((eA : ℝ) / 2 ^ 96 * ((Mb : ℝ) / oR) + (eB : ℝ) / 2 ^ 96 * ((Ma : ℝ) / oR))
        + (((a₁ + b₁ + k₂) * 2 ^ 35 : ℕ) : ℝ) / 2 ^ 96) * 2 ^ 96 =
        5 * ((eA : ℝ) + eB) + ((3 * (eA * Mb + eB * Ma) : ℕ) : ℝ) / ((2 ^ 32 : ℕ) : ℝ) + (((a₁ + b₁ + k₂) * 2 ^ 35 : ℕ) : ℝ) := by
      have : ((2 ^ 32 : ℕ) : ℝ) = oR := by norm_num [oR]
      rw [this]; push_cast; field_simp
    rw [e2]
    generalize 3 * (eA * Mb + eB * Ma) / 2 ^ 32 = Q at *
    generalize (a₁ + b₁ + k₂) * 2 ^ 35 = Z at *
    push_cast at hd ⊢
    linarith

/-- The number `4 (1 - A)` of the checker. -/
theorem mixN_spec (h : Ctx K tn k₁ k₂ a₀ a₁ l) (hS : SideN a₀ a₁ b₀ b₁) (h0 : fac a₀ a₁ b₁ ≠ 0)
    (hsB : b₁ ≤ 4294967296 ∨ 4294967296 ≤ b₀) :
    ((a₁ : ℝ) / oR ≤ 1 ∧ 1 ≤ (b₀ : ℝ) / oR ∧ (mixN a₁ b₁ a₀ : ℝ) / (1000 * 2 ^ 96) = 4 * (1 - (a₀ : ℝ) / oR) ∧
        (mixN a₁ b₁ a₁ : ℝ) / (1000 * 2 ^ 96) = 4 * (1 - (a₁ : ℝ) / oR)) ∨
      (((a₁ : ℝ) / oR ≤ 1 ∧ (b₁ : ℝ) / oR ≤ 1 ∨ 1 ≤ (a₀ : ℝ) / oR ∧ 1 ≤ (b₀ : ℝ) / oR) ∧
        (mixN a₁ b₁ a₀ : ℝ) / (1000 * 2 ^ 96) = 0 ∧ (mixN a₁ b₁ a₁ : ℝ) / (1000 * 2 ^ 96) = 0) := by
  have ho := oR_pos
  have hMc : ∀ a : ℕ, a ≤ a₁ → (mixN a₁ b₁ a : ℝ) / (1000 * 2 ^ 96) =
      if a₁ ≤ 4294967296 ∧ ¬ b₁ ≤ 4294967296 then 4 * (1 - (a : ℝ) / oR) else 0 := by
    intro a ha
    rw [mixN_eq]
    split_ifs with c
    · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (ha.trans c.1), oR_cast]
      push_cast; unfold oR; field_simp; ring
    · simp
  rw [hMc a₀ h.ha.le, hMc a₁ le_rfl]
  by_cases c1 : a₁ ≤ 4294967296
  · by_cases c2 : b₁ ≤ 4294967296
    · right
      refine ⟨Or.inl ⟨div_le_one_nat c1, div_le_one_nat c2⟩, ?_, ?_⟩ <;> rw [ite_eq_right (fun h => h.2 c2)]
    · left
      refine ⟨div_le_one_nat c1, one_le_div_nat (hsB.resolve_left c2), ?_, ?_⟩ <;> rw [ite_eq_left ⟨c1, c2⟩]
  · right
    have ha0 := h.hs.resolve_left c1
    have hb0 : 4294967296 ≤ b₀ := by
      rcases hS.s with ⟨c, -⟩ | ⟨-, d | d⟩
      · exact absurd c c1
      · rw [fac_eq, ite_eq_right c1, ite_eq_left d] at h0; exact absurd rfl h0
      · exact ha0.trans d
    refine ⟨Or.inr ⟨one_le_div_nat ha0, one_le_div_nat hb0⟩, ?_, ?_⟩ <;> rw [ite_eq_right (fun h => c1 h.1)]

theorem pairN_eq (tn F k a b u v M E Ew : ℕ) :
    pairN tn F k a b u v M E Ew = if F = 0 then 0 else F * phiN tn k a b u v M (tn * E) (tn * (E + Ew)) := by
  unfold pairN
  generalize hp : phiN tn k a b u v M (Nat.mul tn E) (Nat.mul tn (Nat.add E Ew)) = p
  by_cases h0 : F = 0
  · have hb0 : Nat.beq F 0 = true := by rw [Nat.beq_eq]; exact h0
    rw [ite_eq_left h0, hb0, Bool.cond_true]
  · have hb0 : Nat.beq F 0 = false := by rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact h0
    rw [ite_eq_right h0, hb0, Bool.cond_false, Nat.mul_eq]

/-- The pair term with its factor is at most the interpolation of the numbers of the checker. -/
theorem phi_tri (h : Ctx K tn k₁ k₂ a₀ a₁ l) (hS : SideN a₀ a₁ b₀ b₁) (hs : SmallN tn k₁ k₂ a₀ a₁ b₀ b₁) {A B : ℝ}
    (hA : A ∈ Ico ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR)) (hB : B ∈ Ico ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR)) :
    (fac a₀ a₁ b₁ : ℝ) * phi theta1 A B (‖K‖ ^ 2) ≤
      tri ((hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₀ b₀ : ℝ) / 2 ^ 96) ((hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₀ b₁ : ℝ) / 2 ^ 96)
        ((hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₁ b₀ : ℝ) / 2 ^ 96) ((hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₁ b₁ : ℝ) / 2 ^ 96)
        ((hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₀ b₀ : ℝ) / 2 ^ 96) ((hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₀ b₁ : ℝ) / 2 ^ 96)
        ((hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₁ b₀ : ℝ) / 2 ^ 96) ((hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₁ b₁ : ℝ) / 2 ^ 96)
        ((A - (a₀ : ℝ) / oR) / ((a₁ : ℝ) / oR - (a₀ : ℝ) / oR)) ((B - (b₀ : ℝ) / oR) / ((b₁ : ℝ) / oR - (b₀ : ℝ) / oR)) l := by
  have ho := oR_pos
  obtain ⟨F, hF⟩ : ∃ F, F = fac a₀ a₁ b₁ := ⟨_, rfl⟩
  obtain ⟨eA, heA⟩ : ∃ e, e = eN a₀ a₁ := ⟨_, rfl⟩
  obtain ⟨eB, heB⟩ : ∃ e, e = eN b₀ b₁ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = errN k₁ k₂ a₀ a₁ b₀ b₁ eA eB := ⟨_, rfl⟩
  have hCe : ∀ k a b, hC tn k₁ k₂ a₀ a₁ b₀ b₁ k a b = if F = 0 then 0 else
      F * phiN tn k a b (uN a) (uN b) (mixN a₁ b₁ a) (tn * E) (tn * (E + 4 * (eA + eB))) := by
    intro k a b
    rw [hC, pairN_eq, ← hF, ← heA, ← heB, ← hE]
  rw [← hF]
  by_cases h0 : F = 0
  · simp only [hCe, h0, if_true]; simp [tri, bl]
  -- now `F` is 1 or 2
  have hF1 : 1 ≤ F := Nat.one_le_iff_ne_zero.mpr h0
  have hsB : b₁ ≤ 4294967296 ∨ 4294967296 ≤ b₀ := by
    rcases hS.s with ⟨-, c⟩ | ⟨c, d⟩
    · exact c
    · rw [fac_eq] at hF
      have ha0 := h.hs.resolve_left (by omega)
      rcases d with d | d
      · rw [ite_eq_right (by omega), ite_eq_left d] at hF; exact absurd hF h0
      · exact Or.inr (ha0.trans d)
  have cW := h.cellW hS.lt
  have hθ : 0 ≤ theta1 := by norm_num [theta1]
  have rdiv : ∀ x : ℕ, x ≤ 4294967296 → (x : ℝ) / oR ≤ 1 := fun x hx => by
    rw [div_le_one ho, ← oR_cast]; exact_mod_cast hx
  have rdiv' : ∀ x : ℕ, 4294967296 ≤ x → 1 ≤ (x : ℝ) / oR := fun x hx => by
    rw [le_div_iff₀ ho, one_mul, ← oR_cast]; exact_mod_cast hx
  have cD : CellD ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((uN a₀ : ℝ) / oR) ((uN a₁ : ℝ) / oR) ((eA : ℝ) / 2 ^ 96) ((b₀ : ℝ) / oR)
      ((b₁ : ℝ) / oR) ((uN b₀ : ℝ) / oR) ((uN b₁ : ℝ) / oR) ((eB : ℝ) / 2 ^ 96) ((k₁ : ℝ) / oR) ((k₂ : ℝ) / oR) l (‖K‖ ^ 2)
      (1 / oR) := by
    have hk12 : (k₁ : ℝ) ≤ k₂ := by exact_mod_cast h.k12.le
    exact {
      c := cW
      hb0 := by positivity
      hk1 := by positivity
      hk12 := by gcongr
      sA := by rw [heA]; exact eN_spec h.ha h.hs
      sB := by rw [heB]; exact eN_spec hS.lt hsB
      ε0 := by positivity
      ε1 := by norm_num [oR]
      u₀l := (uN_spec a₀).1
      u₀u := (uN_spec a₀).2
      u₁l := (uN_spec a₁).1
      u₁u := (uN_spec a₁).2
      v₀l := (uN_spec b₀).1
      v₀u := (uN_spec b₀).2
      v₁l := (uN_spec b₁).1
      v₁u := (uN_spec b₁).2 }
  have eD := errD_spec k₁ k₂ a₀ a₁ b₀ b₁ eA eB E hE
  have hsA : (a₁ : ℝ) / oR ≤ 1 ∨ 1 ≤ (a₀ : ℝ) / oR := h.hs.imp (rdiv a₁) (rdiv' a₀)
  have hsB' : (b₁ : ℝ) / oR ≤ 1 ∨ 1 ≤ (b₀ : ℝ) / oR := hsB.imp (rdiv b₁) (rdiv' b₀)
  have hM := mixN_spec h hS (by rw [← hF]; exact h0) hsB
  -- the corners
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℕ → ℕ → ℕ, Φ = fun k a b =>
      phiN tn k a b (uN a) (uN b) (mixN a₁ b₁ a) (tn * E) (tn * (E + 4 * (eA + eB))) := ⟨_, rfl⟩
  have hsm : ∀ a b k, (a = a₀ ∨ a = a₁) → (b = b₀ ∨ b = b₁) → (k = k₁ ∨ k = k₂) → Φ k a b < 2 ^ 600 := by
    intro a b k ha hb hk
    have h1 := hs a b k ha hb hk
    rw [hCe, ite_eq_right h0] at h1
    rw [hΦ]
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hF1) h1
  have hET : ((tn * E : ℕ) : ℝ) / (1000 * 2 ^ 96) = theta1 * ((E : ℝ) / 2 ^ 96) := by rw [h.hθ]; push_cast; field_simp
  have hED : ((tn * (E + 4 * (eA + eB)) : ℕ) : ℝ) / (1000 * 2 ^ 96) =
      theta1 * ((E : ℝ) / 2 ^ 96 + 4 * ((eA : ℝ) / 2 ^ 96 + (eB : ℝ) / 2 ^ 96)) := by rw [h.hθ]; push_cast; field_simp
  have sp : ∀ a b k, (a = a₀ ∨ a = a₁) → (b = b₀ ∨ b = b₁) → (k = k₁ ∨ k = k₂) → _ := fun a b k ha hb hk => by
    have h1 := hsm a b k ha hb hk
    rw [hΦ] at h1
    have h2 := phiN_spec h1
    rw [hET, hED, ← h.hθ] at h2
    exact h2
  have o0 : ∀ x y : ℕ, x = x ∨ x = y := fun x y => Or.inl rfl
  have o1 : ∀ x y : ℕ, y = x ∨ y = y := fun x y => Or.inr rfl
  have s1 := sp a₀ b₀ k₁ (o0 _ _) (o0 _ _) (o0 _ _)
  have s2 := sp a₀ b₁ k₁ (o0 _ _) (o1 _ _) (o0 _ _)
  have s3 := sp a₁ b₀ k₁ (o1 _ _) (o0 _ _) (o0 _ _)
  have s4 := sp a₁ b₁ k₁ (o1 _ _) (o1 _ _) (o0 _ _)
  have s5 := sp a₀ b₀ k₂ (o0 _ _) (o0 _ _) (o1 _ _)
  have s6 := sp a₀ b₁ k₂ (o0 _ _) (o1 _ _) (o1 _ _)
  have s7 := sp a₁ b₀ k₂ (o1 _ _) (o0 _ _) (o1 _ _)
  have s8 := sp a₁ b₁ k₂ (o1 _ _) (o1 _ _) (o1 _ _)
  have main := phi_cell hθ cD eD hsA hsB' hM rfl rfl s1.1 s2.1 s3.1 s4.1 s5.1 s6.1 s7.1 s8.1 s1.2 s2.2 s3.2 s4.2 s5.2 s6.2
    s7.2 s8.2 hA hB
  have hFr : (0 : ℝ) ≤ F := Nat.cast_nonneg _
  refine (mul_le_mul_of_nonneg_left main hFr).trans (le_of_eq ?_)
  simp only [hCe, h0, if_false]
  push_cast
  unfold tri bl; ring

/-- The integrand of the column in terms of the pair term and the known part. -/
theorem gCol_le (h : Ctx K tn k₁ k₂ a₀ a₁ l) (hS : SideN a₀ a₁ b₀ b₁) {A B : ℝ} (hφ : 0 ≤ phi theta1 A B (‖K‖ ^ 2))
    (hA : A ∈ Ico ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR)) (hB : B ∈ Ico ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR)) :
    gCol theta1 (‖K‖ ^ 2) ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) A B ≤
      (fac a₀ a₁ b₁ : ℝ) * phi theta1 A B (‖K‖ ^ 2) + pKn a₁ b₁ (‖K‖ ^ 2) A := by
  have ho := oR_pos
  rw [fac_eq]
  unfold gCol pKn
  by_cases c1 : a₁ ≤ 4294967296
  · rw [ite_eq_left (div_le_one_nat c1), ite_eq_left c1, ite_eq_left c1]
    unfold gIn
    rcases hS.s with ⟨-, c2⟩ | ⟨c, -⟩
    swap
    · omega
    by_cases c3 : b₁ ≤ 4294967296
    · rw [ite_eq_left (lt_of_lt_of_le hB.2 (div_le_one_nat c3)), ite_eq_left c3, ite_eq_left c3]
      push_cast; linarith
    · have : ¬ B < 1 := not_lt.mpr ((one_le_div_nat (c2.resolve_left c3)).trans hB.1)
      rw [ite_eq_right this, ite_eq_right c3, ite_eq_right c3]
      push_cast; linarith
  · have c0 := h.hs.resolve_left c1
    have c2 : ¬ (a₁ : ℝ) / oR ≤ 1 := by
      rw [not_le, lt_div_iff₀ ho, one_mul, ← oR_cast]; exact_mod_cast not_le.mp c1
    rw [ite_eq_right c2, ite_eq_right c1, ite_eq_right c1, add_zero]
    unfold gOut
    have cd : ∀ x y : ℕ, x ≤ y → (x : ℝ) / oR ≤ (y : ℝ) / oR := fun x y hxy => by
      have : (x : ℝ) ≤ y := by exact_mod_cast hxy
      gcongr
    by_cases c3 : b₁ ≤ a₀
    · rw [ite_eq_left (lt_of_lt_of_le hB.2 (cd _ _ c3)), ite_eq_left c3]; simp
    · have c4 : a₀ ≤ b₀ := by
        rcases hS.s with ⟨c, -⟩ | ⟨-, c | c⟩
        · exact absurd c c1
        · exact absurd c c3
        · exact c
      rw [ite_eq_right (not_lt.mpr ((cd _ _ c4).trans hB.1)), ite_eq_right c3]
      by_cases c5 : b₁ ≤ a₁
      · rw [ite_eq_left (lt_of_lt_of_le hB.2 (cd _ _ c5)), ite_eq_left c5]; simp
      · rw [ite_eq_right c5]
        split_ifs <;> push_cast <;> linarith

/-- Four functions that are not negative. -/
theorem lint_four {α : Type*} [MeasurableSpace α] {ν : Measure α} {S : Set α} (hSm : MeasurableSet S) {g x r y : α → ℝ}
    (hx : Measurable x) (hr : Measurable r) (hg0 : ∀ p ∈ S, 0 ≤ g p)
    (hx0 : ∀ p ∈ S, 0 ≤ x p) (hr0 : ∀ p ∈ S, 0 ≤ r p) (hy0 : ∀ p ∈ S, 0 ≤ y p) (h : ∀ p ∈ S, g p + x p ≤ r p + y p) :
    (∫⁻ p in S, ENNReal.ofReal (g p) ∂ν) + (∫⁻ p in S, ENNReal.ofReal (x p) ∂ν) ≤
      (∫⁻ p in S, ENNReal.ofReal (r p) ∂ν) + ∫⁻ p in S, ENNReal.ofReal (y p) ∂ν := by
  rw [← lintegral_add_right _ hx.ennreal_ofReal, ← lintegral_add_left hr.ennreal_ofReal]
  refine setLIntegral_mono' hSm fun p hp => ?_
  rw [← ENNReal.ofReal_add (hg0 p hp) (hx0 p hp), ← ENNReal.ofReal_add (hr0 p hp) (hy0 p hp)]
  exact ENNReal.ofReal_le_ofReal (h p hp)

/-- The difference at a corner. -/
theorem corner_sub {C : Col} {s₀ s₁ z P x k a b : ℕ} (h : lowN C.g z P x a b k ≤ upN C s₀ s₁ a b) :
    ((upN C s₀ s₁ a b - lowN C.g z P x a b k : ℕ) : ℝ) / 2 ^ 96 = cc C s₀ s₁ z k a b - ((P : ℝ) / 2 ^ 96 + (x : ℝ) / 2 ^ 96) := by
  have e : lowN C.g z P x a b k = z + P + x + C.g * vN a b k := by unfold lowN; simp only [Nat.add_eq, Nat.mul_eq]
  rw [Nat.cast_sub h, e]; unfold cc; push_cast; ring

/-- What an accepted cell gives. -/
def CellR (K : Mom 2) (C : Col) (a₀ a₁ : ℕ) (l : ℝ) (b₀ b₁ p₀ p₁ p₂ q₀ q₁ q₂ : ℕ) : Prop :=
  (∀ A ∈ Ico ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR), ∀ B ∈ Ico ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR), 0 ≤ rCol C a₀ a₁ l (‖K‖ ^ 2) A B) ∧
  (∫⁻ p in cellS K ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR),
      ENNReal.ofReal (gCol theta1 (‖K‖ ^ 2) ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) (‖p‖ ^ 2) (‖p + K‖ ^ 2)))
    + ENNReal.ofReal (bern l q₀ q₁ q₂ / 2 ^ 128) ≤
  (∫⁻ p in cellS K ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR),
      ENNReal.ofReal (rCol C a₀ a₁ l (‖K‖ ^ 2) (‖p‖ ^ 2) (‖p + K‖ ^ 2)))
    + ENNReal.ofReal (bern l p₀ p₁ p₂ / 2 ^ 128)

theorem gCol_nonneg (h : Ctx K tn k₁ k₂ a₀ a₁ l) (p : Mom 2) :
    0 ≤ gCol theta1 (‖K‖ ^ 2) ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) (‖p‖ ^ 2) (‖p + K‖ ^ 2) := by
  have h1 := phi_nonneg K p
  have h2 : 0 ≤ theta1 := by norm_num [theta1]
  unfold gCol gIn gOut
  split_ifs <;> positivity

/-- The four positions of a cell with the corner `A = B = 1`; one of them does not count. -/
theorem corner_cases (h : Ctx K tn k₁ k₂ a₀ a₁ l) (hS : SideN a₀ a₁ b₀ b₁) {j : ℕ} (hn : NearN tn k₁ k₂ a₀ a₁ b₀ b₁ j)
    (hF : fac a₀ a₁ b₁ ≠ 0) :
    (a₁ = 4294967296 ∧ b₀ = 4294967296) ∨ (a₁ = 4294967296 ∧ b₁ = 4294967296) ∨ (a₀ = 4294967296 ∧ b₀ = 4294967296) := by
  have h1 := h.ha
  have h2 := hS.lt
  rw [fac_eq] at hF
  rcases hn.ha with c | c <;> rcases hn.hb with d | d
  · exact Or.inr (Or.inr ⟨c, d⟩)
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)] at hF; exact absurd rfl hF
  · exact Or.inl ⟨c, d⟩
  · exact Or.inr (Or.inl ⟨c, d⟩)

/-- The integral of `1 / (|A - 1| + |B - 1|)`. -/
theorem recip_int (h : Ctx K tn k₁ k₂ a₀ a₁ l) (hS : SideN a₀ a₁ b₀ b₁) {j : ℕ} (hn : NearN tn k₁ k₂ a₀ a₁ b₀ b₁ j)
    (hF : fac a₀ a₁ b₁ ≠ 0) :
    ∫⁻ p in cellS K ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR),
      ENNReal.ofReal (recip (‖p‖ ^ 2) (‖p + K‖ ^ 2)) ≤ ENNReal.ofReal ((j : ℝ) / oR) := by
  have ho := oR_pos
  have hW := h.cellW hS.lt
  have hX : 0 < (a₁ : ℝ) / oR - (a₀ : ℝ) / oR := by linarith [hW.ha]
  have hY : 0 < (b₁ : ℝ) / oR - (b₀ : ℝ) / oR := by linarith [hW.hb]
  have hO : ((4294967296 : ℕ) : ℝ) / oR = 1 := by rw [oR_cast]; exact div_self ho.ne'
  have hJ0 : 0 ≤ (j : ℝ) / oR := by positivity
  have hk1 : (k₁ : ℝ) / oR ≤ ‖K‖ ^ 2 := by
    have h1 : (k₁ : ℝ) / oR ≤ (k₂ : ℝ) / oR := by
      have : (k₁ : ℝ) ≤ k₂ := by exact_mod_cast h.k12.le
      gcongr
    have l0 := h.l0
    have l1 := h.l1
    rw [h.hk]; nlinarith
  have eX : (a₁ : ℝ) / oR - (a₀ : ℝ) / oR + ((b₁ : ℝ) / oR - (b₀ : ℝ) / oR) = (((a₁ - a₀) + (b₁ - b₀) : ℕ) : ℝ) / oR := by
    push_cast [Nat.cast_sub h.ha.le, Nat.cast_sub hS.lt.le]; ring
  rcases hn.hj with hj | hj
  · -- the bound that does not use the weight
    have conv : ∀ c : ℕ, c * ((a₁ - a₀) + (b₁ - b₀)) * 2 ^ 64 ≤ j ^ 2 * k₁ →
        (c : ℝ) * ((a₁ : ℝ) / oR - (a₀ : ℝ) / oR + ((b₁ : ℝ) / oR - (b₀ : ℝ) / oR)) ≤ ((j : ℝ) / oR) ^ 2 * ‖K‖ ^ 2 := by
      intro c hc
      have h1 : ((c * ((a₁ - a₀) + (b₁ - b₀)) * 2 ^ 64 : ℕ) : ℝ) ≤ ((j ^ 2 * k₁ : ℕ) : ℝ) := by exact_mod_cast hc
      rw [eX]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hk1 (by positivity))
      rw [Nat.cast_mul, Nat.cast_mul c] at h1
      push_cast at h1 ⊢
      rw [show (18446744073709551616 : ℝ) = oR ^ 2 by norm_num [oR]] at h1
      rw [div_pow, div_mul_div_comm, ← mul_div_assoc, div_le_div_iff₀ ho (by positivity)]
      calc _ = (c : ℝ) * (((a₁ - a₀ : ℕ) : ℝ) + ((b₁ - b₀ : ℕ) : ℝ)) * oR ^ 2 * oR := by ring
        _ ≤ (j : ℝ) ^ 2 * k₁ * oR := by gcongr
    rcases corner_cases h hS hn hF with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩
    · have hb : ¬ b₁ ≤ 4294967296 := by have := hS.lt; omega
      rw [ite_eq_left ⟨c.le, hb⟩] at hj
      have h1 := conv 4 hj
      have e1 : (a₁ : ℝ) / oR = 1 := by rw [c]; exact hO
      have e2 : (b₀ : ℝ) / oR = 1 := by rw [d]; exact hO
      rw [e1] at hX h1 ⊢
      rw [e2] at hY h1 ⊢
      have := near_mixed h.hK hX hY hJ0 (by push_cast at h1; exact h1)
      rwa [sub_sub_cancel, add_sub_cancel] at this
    · rw [ite_eq_right (by omega)] at hj
      have h1 := conv 20 hj
      have e1 : (a₁ : ℝ) / oR = 1 := by rw [c]; exact hO
      have e2 : (b₁ : ℝ) / oR = 1 := by rw [d]; exact hO
      rw [e1] at hX h1 ⊢
      rw [e2] at hY h1 ⊢
      have := near_in h.hK hX hY hJ0 (by push_cast at h1; exact h1)
      rwa [sub_sub_cancel, sub_sub_cancel] at this
    · have ha : ¬ a₁ ≤ 4294967296 := by have := h.ha; omega
      rw [ite_eq_right (fun h => ha h.1)] at hj
      have h1 := conv 20 hj
      have e1 : (a₀ : ℝ) / oR = 1 := by rw [c]; exact hO
      have e2 : (b₀ : ℝ) / oR = 1 := by rw [d]; exact hO
      rw [e1] at hX h1 ⊢
      rw [e2] at hY h1 ⊢
      have := near_out h.hK hX hY hJ0 (by push_cast at h1; exact h1)
      rwa [add_sub_cancel, add_sub_cancel] at this
  · -- the bound with the weight
    have key : ∀ a b k : ℕ, (a = a₀ ∨ a = a₁) → (b = b₀ ∨ b = b₁) → (k = k₁ ∨ k = k₂) →
        ((a₁ : ℝ) / oR - (a₀ : ℝ) / oR + ((b₁ : ℝ) / oR - (b₀ : ℝ) / oR)) ^ 2 ≤
          ((j : ℝ) / oR) ^ 2 * w2 ((a : ℝ) / oR) ((b : ℝ) / oR) ((k : ℝ) / oR) := by
      intro a b k ha hb hk
      have h1 : ((((a₁ - a₀) + (b₁ - b₀)) ^ 2 * 2 ^ 64 + j ^ 2 * vN a b k : ℕ) : ℝ) ≤ ((j ^ 2 * (4 * a * b) : ℕ) : ℝ) := by
        exact_mod_cast hj a b k ha hb hk
      have h2 := w2_cast a b k
      rw [eX, div_pow, div_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul (j ^ 2), Nat.cast_mul (j ^ 2)] at h1
      rw [show ((2 ^ 64 : ℕ) : ℝ) = oR ^ 2 by norm_num [oR]] at h1
      have h3 : ((((a₁ - a₀) + (b₁ - b₀) : ℕ) : ℝ) ^ 2) * oR ^ 2 ≤
          ((j : ℝ) ^ 2 * w2 ((a : ℝ) / oR) ((b : ℝ) / oR) ((k : ℝ) / oR)) * oR ^ 2 := by
        rw [mul_assoc, h2]; push_cast at h1 ⊢; linarith
      exact le_of_mul_le_mul_right h3 (by positivity)
    have hp : ∀ a b k : ℕ, (a = a₀ ∨ a = a₁) → (b = b₀ ∨ b = b₁) → (k = k₁ ∨ k = k₂) →
        0 < w2 ((a : ℝ) / oR) ((b : ℝ) / oR) ((k : ℝ) / oR) := by
      intro a b k ha hb hk
      have h1 := key a b k ha hb hk
      have h2 : 0 < ((a₁ : ℝ) / oR - (a₀ : ℝ) / oR + ((b₁ : ℝ) / oR - (b₀ : ℝ) / oR)) ^ 2 := by positivity
      by_contra hc
      have : ((j : ℝ) / oR) ^ 2 * w2 ((a : ℝ) / oR) ((b : ℝ) / oR) ((k : ℝ) / oR) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.mp hc)
      linarith
    have l' : ∀ x y : ℕ, x = x ∨ x = y := fun x y => Or.inl rfl
    have r' : ∀ x y : ℕ, y = x ∨ y = y := fun x y => Or.inr rfl
    have hPW : PosW ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR) ((k₁ : ℝ) / oR) ((k₂ : ℝ) / oR) :=
      ⟨hp _ _ _ (l' _ _) (l' _ _) (l' _ _), hp _ _ _ (l' _ _) (r' _ _) (l' _ _), hp _ _ _ (r' _ _) (l' _ _) (l' _ _),
        hp _ _ _ (r' _ _) (r' _ _) (l' _ _), hp _ _ _ (l' _ _) (l' _ _) (r' _ _), hp _ _ _ (l' _ _) (r' _ _) (r' _ _),
        hp _ _ _ (r' _ _) (l' _ _) (r' _ _), hp _ _ _ (r' _ _) (r' _ _) (r' _ _)⟩
    refine near_weight h.hK hW hPW ?_ ?_ hJ0 ?_
    · exact hn.ha.imp (fun c => by rw [c]; exact hO) (fun c => by rw [c]; exact hO)
    · exact hn.hb.imp (fun c => by rw [c]; exact hO) (fun c => by rw [c]; exact hO)
    · rintro a (rfl | rfl) b (rfl | rfl) k (rfl | rfl)
      · exact key _ _ _ (l' _ _) (l' _ _) (l' _ _)
      · exact key _ _ _ (l' _ _) (l' _ _) (r' _ _)
      · exact key _ _ _ (l' _ _) (r' _ _) (l' _ _)
      · exact key _ _ _ (l' _ _) (r' _ _) (r' _ _)
      · exact key _ _ _ (r' _ _) (l' _ _) (l' _ _)
      · exact key _ _ _ (r' _ _) (l' _ _) (r' _ _)
      · exact key _ _ _ (r' _ _) (r' _ _) (l' _ _)
      · exact key _ _ _ (r' _ _) (r' _ _) (r' _ _)

theorem nearN_eq (tn k₂ F a₀ a₁ b₀ b₁ j : ℕ) : nearN tn k₂ F a₀ a₁ b₀ b₁ j =
    F * (tn * k₂ * 2 ^ 32 + 8 * tn * ((a₁ - a₀) + (b₁ - b₀)) ^ 2 +
      if a₁ ≤ 4294967296 ∧ ¬ b₁ ≤ 4294967296 then 4000 * (a₁ - a₀) * 2 ^ 32 else 0) ^ 2 * j
      / (8000 * (8589934592000 - 12 * tn * ((a₁ - a₀) + (b₁ - b₀)))) + 1 := by
  unfold nearN; rw [mixed_cond]; simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, ndiv]

/-- The part with the corner `A = B = 1`. -/
theorem near_part (h : Ctx K tn k₁ k₂ a₀ a₁ l) (hS : SideN a₀ a₁ b₀ b₁) {j : ℕ} (hn : NearN tn k₁ k₂ a₀ a₁ b₀ b₁ j) :
    ∫⁻ p in cellS K ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR),
      ENNReal.ofReal ((fac a₀ a₁ b₁ : ℝ) * phi theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)) ≤
    ENNReal.ofReal ((nearN tn k₂ (fac a₀ a₁ b₁) a₀ a₁ b₀ b₁ j : ℝ) / 2 ^ 128) := by
  have ho := oR_pos
  by_cases hF : fac a₀ a₁ b₁ = 0
  · rw [hF]; simp
  have hrec := recip_int h hS hn hF
  have hcas := corner_cases h hS hn hF
  have hW := h.cellW hS.lt
  have hθ : 0 ≤ theta1 := by norm_num [theta1]
  have hO : ((4294967296 : ℕ) : ℝ) / oR = 1 := by rw [oR_cast]; exact div_self ho.ne'
  generalize fac a₀ a₁ b₁ = F at *
  obtain ⟨X, hX⟩ : ∃ X, X = (a₁ : ℝ) / oR - (a₀ : ℝ) / oR := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (b₁ : ℝ) / oR - (b₀ : ℝ) / oR := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; linarith [hW.ha]
  have hY0 : 0 < Y := by rw [hY]; linarith [hW.hb]
  obtain ⟨S, hSd⟩ : ∃ S, S = (a₁ - a₀) + (b₁ - b₀) := ⟨_, rfl⟩
  have hSr : X + Y = (S : ℝ) / oR := by
    rw [hX, hY, hSd]; push_cast [Nat.cast_sub h.ha.le, Nat.cast_sub hS.lt.le]; ring
  have hXr : X = ((a₁ - a₀ : ℕ) : ℝ) / oR := by rw [hX, Nat.cast_sub h.ha.le]; ring
  have hq := hn.hS
  rw [← hSd] at hq
  have hqr : 2 - 12 * theta1 * (X + Y) = ((8589934592000 - 12 * tn * S : ℕ) : ℝ) / (1000 * oR) := by
    rw [hSr, h.hθ, Nat.cast_sub hq.le]; push_cast
    rw [show (8589934592000 : ℝ) = 2000 * oR by norm_num [oR]]; field_simp; ring
  have hq0 : (0 : ℝ) < ((8589934592000 - 12 * tn * S : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hq
  have hq1 : 0 < 2 - 12 * theta1 * (X + Y) := by rw [hqr]; positivity
  obtain ⟨V, hV⟩ : ∃ V, V = tn * k₂ * 2 ^ 32 + 8 * tn * S ^ 2 +
      if a₁ ≤ 4294967296 ∧ ¬ b₁ ≤ 4294967296 then 4000 * (a₁ - a₀) * 2 ^ 32 else 0 := ⟨_, rfl⟩
  have hk2 : ‖K‖ ^ 2 ≤ (k₂ : ℝ) / oR := by
    have h1 : (k₁ : ℝ) / oR ≤ (k₂ : ℝ) / oR := by
      have : (k₁ : ℝ) ≤ k₂ := by exact_mod_cast h.k12.le
      gcongr
    have l0 := h.l0
    have l1 := h.l1
    rw [h.hk]; nlinarith
  have hVr : (V : ℝ) / (1000 * oR ^ 2) = theta1 * ((k₂ : ℝ) / oR) + 8 * theta1 * (X + Y) ^ 2 +
      (if a₁ ≤ 4294967296 ∧ ¬ b₁ ≤ 4294967296 then 4 * X else 0) := by
    rw [hV, hSr, hXr, h.hθ]
    split_ifs
    · push_cast; rw [show (4294967296 : ℝ) = oR by norm_num [oR]]; field_simp; ring
    · push_cast; rw [show (4294967296 : ℝ) = oR by norm_num [oR]]; field_simp; ring
  -- the bound at a point
  have hpt : ∀ p ∈ cellS K ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR),
      phi theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) ≤
        ((V : ℝ) / (1000 * oR ^ 2)) ^ 2 / (8 * (2 - 12 * theta1 * (X + Y))) * recip (‖p‖ ^ 2) (‖p + K‖ ^ 2) := by
    intro p hp
    have hA : ‖p‖ ^ 2 ∈ Ico ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) := hp.1
    have hB : ‖p + K‖ ^ 2 ∈ Ico ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR) := hp.2
    refine phi_near (X := X) (Y := Y) (w2_nonneg K p) (by positivity) (by positivity) (by positivity) ?_ ?_ (by linarith) ?_ ?_
    · rw [hX, abs_le]
      rcases hn.ha with c | c
      · have e1 : (a₀ : ℝ) / oR = 1 := by rw [c]; exact hO
        rw [e1] at hA ⊢; constructor <;> linarith [hA.1, hA.2]
      · have e1 : (a₁ : ℝ) / oR = 1 := by rw [c]; exact hO
        rw [e1] at hA ⊢; constructor <;> linarith [hA.1, hA.2]
    · rw [hY, abs_le]
      rcases hn.hb with c | c
      · have e1 : (b₀ : ℝ) / oR = 1 := by rw [c]; exact hO
        rw [e1] at hB ⊢; constructor <;> linarith [hB.1, hB.2]
      · have e1 : (b₁ : ℝ) / oR = 1 := by rw [c]; exact hO
        rw [e1] at hB ⊢; constructor <;> linarith [hB.1, hB.2]
    · rw [hVr]
      have h1 := mul_le_mul_of_nonneg_left hk2 hθ
      have h2 : (if ‖p‖ ^ 2 < 1 ∧ 1 ≤ ‖p + K‖ ^ 2 then 4 * X else 0) ≤
          if a₁ ≤ 4294967296 ∧ ¬ b₁ ≤ 4294967296 then 4 * X else 0 := by
        by_cases c : a₁ ≤ 4294967296 ∧ ¬ b₁ ≤ 4294967296
        · rw [ite_eq_left c]; split_ifs
          · exact le_rfl
          · positivity
        · rw [ite_eq_right c]
          rw [ite_eq_right]
          rintro ⟨d1, d2⟩
          apply c
          constructor
          · rcases h.hs with e | e
            · exact e
            · exact absurd ((one_le_div_nat e).trans hA.1) (not_le.mpr d1)
          · intro e
            exact absurd (lt_of_lt_of_le hB.2 (div_le_one_nat e)) (not_lt.mpr d2)
      linarith
    · intro hA1
      rcases hcas with ⟨c, -⟩ | ⟨c, -⟩ | ⟨-, d⟩
      · have e1 : (a₁ : ℝ) / oR = 1 := by rw [c]; exact hO
        rw [e1] at hA; exact absurd hA.2 (not_lt.mpr hA1)
      · have e1 : (a₁ : ℝ) / oR = 1 := by rw [c]; exact hO
        rw [e1] at hA; exact absurd hA.2 (not_lt.mpr hA1)
      · have e1 : (b₀ : ℝ) / oR = 1 := by rw [d]; exact hO
        rw [e1] at hB; exact hB.1
  obtain ⟨c, hc⟩ : ∃ c, c = (F : ℝ) * (((V : ℝ) / (1000 * oR ^ 2)) ^ 2 / (8 * (2 - 12 * theta1 * (X + Y)))) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have h1 : ∫⁻ p in cellS K ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR),
      ENNReal.ofReal ((F : ℝ) * phi theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)) ≤
      ∫⁻ p in cellS K ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR),
        ENNReal.ofReal c * ENNReal.ofReal (recip (‖p‖ ^ 2) (‖p + K‖ ^ 2)) := by
    refine setLIntegral_mono' (measurableSet_cellS _ _ _ _ _) fun p hp => ?_
    rw [← ENNReal.ofReal_mul hc0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpt p hp) (Nat.cast_nonneg _)
  refine h1.trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hrec _).trans ?_
  rw [← ENNReal.ofReal_mul hc0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hd := div_le_succ (F * V ^ 2 * j) (8000 * (8589934592000 - 12 * tn * S))
  rw [nearN_eq, ← hSd, ← hV, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hd
  rw [hc, hqr, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul 8000, Nat.cast_pow, show (2 : ℝ) ^ 128 = oR ^ 4 by norm_num [oR]]
  push_cast
  have := hq0.ne'
  field_simp
  ring

/-- The interpolation in the cell of eight natural numbers in units of `2⁻⁹⁶`. -/
def triN (a₀ a₁ b₀ b₁ : ℕ) (l : ℝ) (x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ : ℕ) (A B : ℝ) : ℝ :=
  onCell ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR)
    (bl (mix l ((x₀₀ : ℝ) / 2 ^ 96) ((y₀₀ : ℝ) / 2 ^ 96)) (mix l ((x₀₁ : ℝ) / 2 ^ 96) ((y₀₁ : ℝ) / 2 ^ 96))
      (mix l ((x₁₀ : ℝ) / 2 ^ 96) ((y₁₀ : ℝ) / 2 ^ 96)) (mix l ((x₁₁ : ℝ) / 2 ^ 96) ((y₁₁ : ℝ) / 2 ^ 96))) A B

theorem triN_eq (a₀ a₁ b₀ b₁ : ℕ) (l : ℝ) (x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ : ℕ) (A B : ℝ) :
    triN a₀ a₁ b₀ b₁ l x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ A B =
      tri ((x₀₀ : ℝ) / 2 ^ 96) ((x₀₁ : ℝ) / 2 ^ 96) ((x₁₀ : ℝ) / 2 ^ 96) ((x₁₁ : ℝ) / 2 ^ 96)
          ((y₀₀ : ℝ) / 2 ^ 96) ((y₀₁ : ℝ) / 2 ^ 96) ((y₁₀ : ℝ) / 2 ^ 96) ((y₁₁ : ℝ) / 2 ^ 96)
          ((A - (a₀ : ℝ) / oR) / ((a₁ : ℝ) / oR - (a₀ : ℝ) / oR)) ((B - (b₀ : ℝ) / oR) / ((b₁ : ℝ) / oR - (b₀ : ℝ) / oR)) l := by
  rw [tri_eq_bl]; rfl

theorem triN_nonneg (h : Ctx K tn k₁ k₂ a₀ a₁ l) (hb : b₀ < b₁) (x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ : ℕ) {A B : ℝ}
    (hA : A ∈ Ico ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR)) (hB : B ∈ Ico ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR)) :
    0 ≤ triN a₀ a₁ b₀ b₁ l x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ A B := by
  obtain ⟨⟨s0, s1⟩, ⟨t0, t1⟩, -, -⟩ := (h.cellW hb).coord ⟨hA.1, hA.2.le⟩ ⟨hB.1, hB.2.le⟩
  have mxn : ∀ x y : ℕ, 0 ≤ mix l ((x : ℝ) / 2 ^ 96) ((y : ℝ) / 2 ^ 96) := fun x y =>
    mix_nonneg h.l0 h.l1 (by positivity) (by positivity)
  exact bl_nonneg (mxn _ _) (mxn _ _) (mxn _ _) (mxn _ _) s0 s1 t0 t1

theorem measurable_triN (K : Mom 2) (a₀ a₁ b₀ b₁ : ℕ) (l : ℝ) (x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ : ℕ) :
    Measurable fun p : Mom 2 => triN a₀ a₁ b₀ b₁ l x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ (‖p‖ ^ 2) (‖p + K‖ ^ 2) :=
  (measurable_onCell (continuous_bl _ _ _ _)).comp (measurable_pair K)

/-- The majorant is at least the sum of the known part, the numbers `x, y`, and the differences `r, t`. -/
theorem resid_key (h : Ctx K tn k₁ k₂ a₀ a₁ l) (hb : b₀ < b₁) {C : Col} (hlo : C.lo ≤ b₀) (hhi : b₁ ≤ C.hi)
    {x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ : ℕ}
    (hr : ResidN tn k₁ k₂ a₀ a₁ C b₀ b₁ x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁)
    (e₀₀ : r₀₀ = upN C C.s₀₀ C.s₀₁ a₀ b₀ - lowN C.g C.z₁ (posN tn a₁ b₁ k₁ a₀) x₀₀ a₀ b₀ k₁)
    (e₀₁ : r₀₁ = upN C C.s₀₀ C.s₀₁ a₀ b₁ - lowN C.g C.z₁ (posN tn a₁ b₁ k₁ a₀) x₀₁ a₀ b₁ k₁)
    (e₁₀ : r₁₀ = upN C C.s₁₀ C.s₁₁ a₁ b₀ - lowN C.g C.z₁ (posN tn a₁ b₁ k₁ a₁) x₁₀ a₁ b₀ k₁)
    (e₁₁ : r₁₁ = upN C C.s₁₀ C.s₁₁ a₁ b₁ - lowN C.g C.z₁ (posN tn a₁ b₁ k₁ a₁) x₁₁ a₁ b₁ k₁)
    (f₀₀ : t₀₀ = upN C C.s₀₀ C.s₀₁ a₀ b₀ - lowN C.g C.z₂ (posN tn a₁ b₁ k₂ a₀) y₀₀ a₀ b₀ k₂)
    (f₀₁ : t₀₁ = upN C C.s₀₀ C.s₀₁ a₀ b₁ - lowN C.g C.z₂ (posN tn a₁ b₁ k₂ a₀) y₀₁ a₀ b₁ k₂)
    (f₁₀ : t₁₀ = upN C C.s₁₀ C.s₁₁ a₁ b₀ - lowN C.g C.z₂ (posN tn a₁ b₁ k₂ a₁) y₁₀ a₁ b₀ k₂)
    (f₁₁ : t₁₁ = upN C C.s₁₀ C.s₁₁ a₁ b₁ - lowN C.g C.z₂ (posN tn a₁ b₁ k₂ a₁) y₁₁ a₁ b₁ k₂) {A B : ℝ}
    (hA : A ∈ Ico ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR)) (hB : B ∈ Ico ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR)) :
    pKn a₁ b₁ (‖K‖ ^ 2) A + triN a₀ a₁ b₀ b₁ l x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ A B
      + triN a₀ a₁ b₀ b₁ l r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ A B ≤ rCol C a₀ a₁ l (‖K‖ ^ 2) A B := by
  have hA' : A ∈ Icc ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) := ⟨hA.1, hA.2.le⟩
  have hB' : B ∈ Icc ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR) := ⟨hB.1, hB.2.le⟩
  have g1 := rCol_ge h hb hlo hhi hA' hB'
  have g2 := pKn_le (b₀ := b₀) (b₁ := b₁) h hb hA' hB'
  have q₀₀ := corner_sub hr.h₀₀
  have q₀₁ := corner_sub hr.h₀₁
  have q₁₀ := corner_sub hr.h₁₀
  have q₁₁ := corner_sub hr.h₁₁
  have w₀₀ := corner_sub hr.l₀₀
  have w₀₁ := corner_sub hr.l₀₁
  have w₁₀ := corner_sub hr.l₁₀
  have w₁₁ := corner_sub hr.l₁₁
  rw [← e₀₀] at q₀₀
  rw [← e₀₁] at q₀₁
  rw [← e₁₀] at q₁₀
  rw [← e₁₁] at q₁₁
  rw [← f₀₀] at w₀₀
  rw [← f₀₁] at w₀₁
  rw [← f₁₀] at w₁₀
  rw [← f₁₁] at w₁₁
  refine le_trans ?_ g1
  refine le_trans (add_le_add (add_le_add g2 le_rfl) le_rfl) (le_of_eq ?_)
  rw [triN_eq, triN_eq, q₀₀, q₀₁, q₁₀, q₁₁, w₀₀, w₀₁, w₁₀, w₁₁]
  unfold tri bl; ring

theorem bern_zero (l : ℝ) : ENNReal.ofReal (bern l ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) / 2 ^ 128) = 0 := by
  unfold bern; simp

theorem mem_cell {p : Mom 2} (hp : p ∈ cellS K ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR)) :
    ‖p‖ ^ 2 ∈ Ico ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ∧ ‖p + K‖ ^ 2 ∈ Ico ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR) := hp

theorem measurable_rColK (K : Mom 2) (C : Col) (a₀ a₁ : ℕ) (l : ℝ) :
    Measurable fun p : Mom 2 => rCol C a₀ a₁ l (‖K‖ ^ 2) (‖p‖ ^ 2) (‖p + K‖ ^ 2) :=
  Measurable.comp (g := fun z : ℝ × ℝ => rCol C a₀ a₁ l (‖K‖ ^ 2) z.1 z.2) (f := fun p : Mom 2 => (‖p‖ ^ 2, ‖p + K‖ ^ 2))
    (measurable_rCol C a₀ a₁ l (‖K‖ ^ 2)) (measurable_pair K)

theorem int_lower' (h : Ctx K tn k₁ k₂ a₀ a₁ l) (hb : b₀ < b₁) {m : ℕ}
    (hw : WeighN k₁ k₂ a₀ a₁ b₀ b₁ m) (r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ : ℕ) :
    ENNReal.ofReal (bern l (intN a₀ a₁ b₀ b₁ m (dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₁ r₀₀ r₀₁ r₁₀ r₁₁))
      (intN a₀ a₁ b₀ b₁ m (dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₂ r₀₀ r₀₁ r₁₀ r₁₁ + dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₁ t₀₀ t₀₁ t₁₀ t₁₁))
      (intN a₀ a₁ b₀ b₁ m (dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₂ t₀₀ t₀₁ t₁₀ t₁₁)) / 2 ^ 128) ≤
    ∫⁻ p in cellS K ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR),
      ENNReal.ofReal (triN a₀ a₁ b₀ b₁ l r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ (‖p‖ ^ 2) (‖p + K‖ ^ 2)) := by
  unfold triN; exact int_lower h hb hw r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁

section kinds

variable {C : Col} {x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ : ℕ}

/-- The pointwise conditions for a cell, where `x, y` are the numbers contained in the majorant. -/
def KeyR (K : Mom 2) (C : Col) (a₀ a₁ b₀ b₁ : ℕ) (l : ℝ) (x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ : ℕ) :
    Prop :=
  ∀ A ∈ Ico ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR), ∀ B ∈ Ico ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR),
    pKn a₁ b₁ (‖K‖ ^ 2) A + triN a₀ a₁ b₀ b₁ l x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ A B
      + triN a₀ a₁ b₀ b₁ l r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ A B ≤ rCol C a₀ a₁ l (‖K‖ ^ 2) A B

theorem KeyR.pos (h : Ctx K tn k₁ k₂ a₀ a₁ l) (hb : b₀ < b₁)
    (hk : KeyR K C a₀ a₁ b₀ b₁ l x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁) :
    ∀ A ∈ Ico ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR), ∀ B ∈ Ico ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR), 0 ≤ rCol C a₀ a₁ l (‖K‖ ^ 2) A B := by
  intro A hA B hB
  have ho := oR_pos
  have g1 := hk A hA B hB
  have g2 := pKn_nonneg (b₁ := b₁) h ((by positivity : (0 : ℝ) ≤ (a₀ : ℝ) / oR).trans hA.1)
  have g3 := triN_nonneg h hb x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ hA hB
  have g4 := triN_nonneg h hb r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ hA hB
  linarith

theorem zone_real (h : Ctx K tn k₁ k₂ a₀ a₁ l) (hS : SideN a₀ a₁ b₀ b₁)
    (hk : KeyR K C a₀ a₁ b₀ b₁ l x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁)
    (hφ : ∀ A ∈ Ico ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR), ∀ B ∈ Ico ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR),
      (fac a₀ a₁ b₁ : ℝ) * phi theta1 A B (‖K‖ ^ 2) ≤ triN a₀ a₁ b₀ b₁ l x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ A B) :
    CellR K C a₀ a₁ l b₀ b₁ 0 0 0 0 0 0 := by
  refine ⟨hk.pos h hS.lt, ?_⟩
  rw [bern_zero, add_zero, add_zero]
  refine setLIntegral_mono' (measurableSet_cellS _ _ _ _ _) fun p hp => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨hA, hB⟩ := mem_cell hp
  have g1 := hk _ hA _ hB
  have g2 := gCol_le h hS (phi_nonneg K p) hA hB
  have g3 := hφ _ hA _ hB
  have g4 := triN_nonneg h hS.lt r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ hA hB
  linarith

theorem inner_real (h : Ctx K tn k₁ k₂ a₀ a₁ l) (hS : SideN a₀ a₁ b₀ b₁) {m : ℕ} (hw : WeighN k₁ k₂ a₀ a₁ b₀ b₁ m)
    (hk : KeyR K C a₀ a₁ b₀ b₁ l x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁)
    (hφ : ∀ A ∈ Ico ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR), ∀ B ∈ Ico ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR),
      (fac a₀ a₁ b₁ : ℝ) * phi theta1 A B (‖K‖ ^ 2) ≤ triN a₀ a₁ b₀ b₁ l x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ A B) :
    CellR K C a₀ a₁ l b₀ b₁ 0 0 0 (intN a₀ a₁ b₀ b₁ m (dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₁ r₀₀ r₀₁ r₁₀ r₁₁))
      (intN a₀ a₁ b₀ b₁ m (dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₂ r₀₀ r₀₁ r₁₀ r₁₁ + dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₁ t₀₀ t₀₁ t₁₀ t₁₁))
      (intN a₀ a₁ b₀ b₁ m (dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₂ t₀₀ t₀₁ t₁₀ t₁₁)) := by
  refine ⟨hk.pos h hS.lt, ?_⟩
  rw [bern_zero, add_zero]
  refine (add_le_add le_rfl (int_lower' h hS.lt hw r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁)).trans ?_
  rw [← lintegral_add_right _ (measurable_triN K a₀ a₁ b₀ b₁ l r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁).ennreal_ofReal]
  refine setLIntegral_mono' (measurableSet_cellS _ _ _ _ _) fun p hp => ?_
  obtain ⟨hA, hB⟩ := mem_cell hp
  have g1 := hk _ hA _ hB
  have g2 := gCol_le h hS (phi_nonneg K p) hA hB
  have g3 := hφ _ hA _ hB
  have g4 := triN_nonneg h hS.lt r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ hA hB
  rw [← ENNReal.ofReal_add (gCol_nonneg h p) g4]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem steep_real (h : Ctx K tn k₁ k₂ a₀ a₁ l) (hS : SideN a₀ a₁ b₀ b₁) {m : ℕ} (hw : WeighN k₁ k₂ a₀ a₁ b₀ b₁ m)
    (hk : KeyR K C a₀ a₁ b₀ b₁ l 0 0 0 0 0 0 0 0 r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁)
    (hφ : ∀ A ∈ Ico ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR), ∀ B ∈ Ico ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR),
      (fac a₀ a₁ b₁ : ℝ) * phi theta1 A B (‖K‖ ^ 2) ≤ triN a₀ a₁ b₀ b₁ l x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ A B) :
    CellR K C a₀ a₁ l b₀ b₁ (intN a₀ a₁ b₀ b₁ m (dotU a₀ a₁ b₀ b₁ m k₁ x₀₀ x₀₁ x₁₀ x₁₁) + 1)
      (intN a₀ a₁ b₀ b₁ m (dotU a₀ a₁ b₀ b₁ m k₂ x₀₀ x₀₁ x₁₀ x₁₁ + dotU a₀ a₁ b₀ b₁ m k₁ y₀₀ y₀₁ y₁₀ y₁₁) + 1)
      (intN a₀ a₁ b₀ b₁ m (dotU a₀ a₁ b₀ b₁ m k₂ y₀₀ y₀₁ y₁₀ y₁₁) + 1)
      (intN a₀ a₁ b₀ b₁ m (dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₁ r₀₀ r₀₁ r₁₀ r₁₁))
      (intN a₀ a₁ b₀ b₁ m (dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₂ r₀₀ r₀₁ r₁₀ r₁₁ + dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₁ t₀₀ t₀₁ t₁₀ t₁₁))
      (intN a₀ a₁ b₀ b₁ m (dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₂ t₀₀ t₀₁ t₁₀ t₁₁)) := by
  refine ⟨hk.pos h hS.lt, ?_⟩
  refine (add_le_add le_rfl (int_lower' h hS.lt hw r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁)).trans
    (le_trans ?_ (add_le_add le_rfl (int_upper h hS.lt hw x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁)))
  have g := lint_four (ν := volume) (measurableSet_cellS K ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR))
    (g := fun p => gCol theta1 (‖K‖ ^ 2) ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) (‖p‖ ^ 2) (‖p + K‖ ^ 2))
    (y := fun p => triN a₀ a₁ b₀ b₁ l x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ (‖p‖ ^ 2) (‖p + K‖ ^ 2))
    (measurable_triN K a₀ a₁ b₀ b₁ l r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁) (measurable_rColK K C a₀ a₁ l)
    (fun p _ => gCol_nonneg h p)
    (fun p hp => triN_nonneg h hS.lt r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ (mem_cell hp).1 (mem_cell hp).2)
    (fun p hp => hk.pos h hS.lt _ (mem_cell hp).1 _ (mem_cell hp).2)
    (fun p hp => triN_nonneg h hS.lt x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ (mem_cell hp).1 (mem_cell hp).2) (fun p hp => ?_)
  · exact g
  · obtain ⟨hA, hB⟩ := mem_cell hp
    have g1 := hk _ hA _ hB
    have g2 := gCol_le h hS (phi_nonneg K p) hA hB
    have g3 := hφ _ hA _ hB
    have g5 := triN_nonneg h hS.lt 0 0 0 0 0 0 0 0 hA hB
    linarith

theorem corner_real (h : Ctx K tn k₁ k₂ a₀ a₁ l) (hS : SideN a₀ a₁ b₀ b₁) {j : ℕ} (hn : NearN tn k₁ k₂ a₀ a₁ b₀ b₁ j)
    (hk : KeyR K C a₀ a₁ b₀ b₁ l 0 0 0 0 0 0 0 0 r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁) :
    CellR K C a₀ a₁ l b₀ b₁ (nearN tn k₂ (fac a₀ a₁ b₁) a₀ a₁ b₀ b₁ j) (2 * nearN tn k₂ (fac a₀ a₁ b₁) a₀ a₁ b₀ b₁ j)
      (nearN tn k₂ (fac a₀ a₁ b₁) a₀ a₁ b₀ b₁ j) 0 0 0 := by
  refine ⟨hk.pos h hS.lt, ?_⟩
  have hnp := near_part h hS hn
  generalize nearN tn k₂ (fac a₀ a₁ b₁) a₀ a₁ b₀ b₁ j = N at *
  have e : bern l (N : ℝ) ((2 * N : ℕ) : ℝ) (N : ℝ) = N := by unfold bern; push_cast; ring
  rw [bern_zero, add_zero, e]
  refine le_trans ?_ (add_le_add le_rfl hnp)
  rw [← lintegral_add_left (measurable_rColK K C a₀ a₁ l).ennreal_ofReal]
  refine setLIntegral_mono' (measurableSet_cellS _ _ _ _ _) fun p hp => ?_
  obtain ⟨hA, hB⟩ := mem_cell hp
  have g1 := hk _ hA _ hB
  have g2 := gCol_le h hS (phi_nonneg K p) hA hB
  have g4 := triN_nonneg h hS.lt r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ hA hB
  have g5 := triN_nonneg h hS.lt 0 0 0 0 0 0 0 0 hA hB
  have g7 : 0 ≤ (fac a₀ a₁ b₁ : ℝ) * phi theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) :=
    mul_nonneg (Nat.cast_nonneg _) (phi_nonneg K p)
  rw [← ENNReal.ofReal_add (hk.pos h hS.lt _ hA _ hB) g7]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end kinds

/-- **An accepted cell.** -/
theorem cell_real (h : Ctx K tn k₁ k₂ a₀ a₁ l) (hS : SideN a₀ a₁ b₀ b₁) {C : Col} (hlo : C.lo ≤ b₀) (hhi : b₁ ≤ C.hi)
    {p₀ p₁ p₂ q₀ q₁ q₂ : ℕ} (hc : CellN tn k₁ k₂ a₀ a₁ C b₀ b₁ p₀ p₁ p₂ q₀ q₁ q₂) : CellR K C a₀ a₁ l b₀ b₁ p₀ p₁ p₂ q₀ q₁ q₂ := by
  cases hc with
  | zone hs hr =>
    exact zone_real h hS (fun A hA B hB => resid_key h hS.lt hlo hhi hr rfl rfl rfl rfl rfl rfl rfl rfl hA hB)
      (fun A hA B hB => by rw [triN_eq]; exact phi_tri h hS hs hA hB)
  | inner m hs hw hr =>
    exact inner_real h hS hw (fun A hA B hB => resid_key h hS.lt hlo hhi hr rfl rfl rfl rfl rfl rfl rfl rfl hA hB)
      (fun A hA B hB => by rw [triN_eq]; exact phi_tri h hS hs hA hB)
  | steep m hs hw hr =>
    exact steep_real h hS hw (fun A hA B hB => resid_key h hS.lt hlo hhi hr rfl rfl rfl rfl rfl rfl rfl rfl hA hB)
      (fun A hA B hB => by rw [triN_eq]; exact phi_tri h hS hs hA hB)
  | corner j hn hr =>
    exact corner_real h hS hn (fun A hA B hB => resid_key h hS.lt hlo hhi hr rfl rfl rfl rfl rfl rfl rfl rfl hA hB)

end

end HubbardFerro.Cert2D
