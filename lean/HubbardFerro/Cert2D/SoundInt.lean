-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.SoundCell

/-! # The integrals over a cell in the units of the certificate -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

open MeasureTheory Set Cert
open scoped ENNReal

/-- A quadratic polynomial by its three coefficients. The middle one is counted twice. -/
def bern (l x₀ x₁ x₂ : ℝ) : ℝ := (1 - l) ^ 2 * x₀ + l * (1 - l) * x₁ + l ^ 2 * x₂

theorem bern_mono {l x₀ x₁ x₂ y₀ y₁ y₂ : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) (h₀ : x₀ ≤ y₀) (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) :
    bern l x₀ x₁ x₂ ≤ bern l y₀ y₁ y₂ := by
  have h3 : 0 ≤ 1 - l := by linarith
  unfold bern; gcongr

theorem bern_nonneg {l x₀ x₁ x₂ : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) (h₀ : 0 ≤ x₀) (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) :
    0 ≤ bern l x₀ x₁ x₂ := by
  have h3 : 0 ≤ 1 - l := by linarith
  unfold bern; positivity

theorem bern_add (l x₀ x₁ x₂ y₀ y₁ y₂ : ℝ) :
    bern l (x₀ + y₀) (x₁ + y₁) (x₂ + y₂) = bern l x₀ x₁ x₂ + bern l y₀ y₁ y₂ := by unfold bern; ring

/-- The affine function of `l`. -/
def mix (l x y : ℝ) : ℝ := (1 - l) * x + l * y

theorem mix_nonneg {l x y : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ mix l x y := by
  have h3 : 0 ≤ 1 - l := by linarith
  unfold mix; positivity

theorem mix_mono {l x y x' y' : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) (hx : x ≤ x') (hy : y ≤ y') : mix l x y ≤ mix l x' y' := by
  have h3 : 0 ≤ 1 - l := by linarith
  unfold mix; gcongr

/-- The context of a column: the interval of `k`, and the two ends. -/
structure Ctx (K : Mom 2) (tn k₁ k₂ a₀ a₁ : ℕ) (l : ℝ) : Prop where
  hK : 0 < ‖K‖
  hθ : theta1 = (tn : ℝ) / 1000
  k0 : 0 < k₁
  k12 : k₁ < k₂
  l0 : 0 ≤ l
  l1 : l ≤ 1
  hk : ‖K‖ ^ 2 = (1 - l) * ((k₁ : ℝ) / oR) + l * ((k₂ : ℝ) / oR)
  ha : a₀ < a₁
  hs : a₁ ≤ 4294967296 ∨ 4294967296 ≤ a₀

theorem Ctx.cellW {K : Mom 2} {tn k₁ k₂ a₀ a₁ b₀ b₁ : ℕ} {l : ℝ} (h : Ctx K tn k₁ k₂ a₀ a₁ l) (hb : b₀ < b₁) :
    CellW ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR) ((k₁ : ℝ) / oR) ((k₂ : ℝ) / oR) l (‖K‖ ^ 2) := by
  have ho := oR_pos
  have h1 : (a₀ : ℝ) < a₁ := by exact_mod_cast h.ha
  have h2 : (b₀ : ℝ) < b₁ := by exact_mod_cast hb
  exact ⟨by positivity, by gcongr, by gcongr, h.l0, h.l1, h.hk⟩

theorem corn_pos {M d a b k : ℕ} (h : CornN M d a b k) : 0 < w2 ((a : ℝ) / oR) ((b : ℝ) / oR) ((k : ℝ) / oR) := by
  have ho := oR_pos
  have h1 : (vN a b k : ℝ) < ((4 * a * b : ℕ) : ℝ) := by exact_mod_cast h.1
  have h2 : 0 < w2 ((a : ℝ) / oR) ((b : ℝ) / oR) ((k : ℝ) / oR) * oR ^ 2 := by rw [w2_cast]; linarith
  exact (mul_pos_iff_of_pos_right (by positivity)).mp h2

theorem WeighN.posW {k₁ k₂ a₀ a₁ b₀ b₁ m : ℕ} (h : WeighN k₁ k₂ a₀ a₁ b₀ b₁ m) :
    PosW ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR) ((k₁ : ℝ) / oR) ((k₂ : ℝ) / oR) :=
  ⟨corn_pos h.h₀₀, corn_pos h.h₀₁, corn_pos h.h₁₀, corn_pos h.h₁₁, corn_pos h.l₀₀, corn_pos h.l₀₁, corn_pos h.l₁₀,
    corn_pos h.l₁₁⟩

theorem dot_cast (x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ : ℕ) :
    (dot x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ : ℝ) = dotR x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ := by
  unfold dot dotR; simp only [Nat.add_eq, Nat.mul_eq]; push_cast; ring

theorem dotR_mono {x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ z₀₀ z₀₁ z₁₀ z₁₁ : ℝ} (h₀₀ : 0 ≤ x₀₀) (h₀₁ : 0 ≤ x₀₁) (h₁₀ : 0 ≤ x₁₀)
    (h₁₁ : 0 ≤ x₁₁) (g₀₀ : y₀₀ ≤ z₀₀) (g₀₁ : y₀₁ ≤ z₀₁) (g₁₀ : y₁₀ ≤ z₁₀) (g₁₁ : y₁₁ ≤ z₁₁) :
    dotR x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ ≤ dotR x₀₀ x₀₁ x₁₀ x₁₁ z₀₀ z₀₁ z₁₀ z₁₁ := by
  unfold dotR; gcongr

/-- The sums over the corners as a polynomial in `l`. -/
theorem dotR_mix (l r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ v₀₀ v₀₁ v₁₀ v₁₁ w₀₀ w₀₁ w₁₀ w₁₁ : ℝ) :
    dotR (mix l r₀₀ t₀₀) (mix l r₀₁ t₀₁) (mix l r₁₀ t₁₀) (mix l r₁₁ t₁₁) (mix l v₀₀ w₀₀) (mix l v₀₁ w₀₁) (mix l v₁₀ w₁₀)
      (mix l v₁₁ w₁₁) =
    bern l (dotR r₀₀ r₀₁ r₁₀ r₁₁ v₀₀ v₀₁ v₁₀ v₁₁)
      (dotR r₀₀ r₀₁ r₁₀ r₁₁ w₀₀ w₀₁ w₁₀ w₁₁ + dotR t₀₀ t₀₁ t₁₀ t₁₁ v₀₀ v₀₁ v₁₀ v₁₁)
      (dotR t₀₀ t₀₁ t₁₀ t₁₁ w₀₀ w₀₁ w₁₀ w₁₁) := by
  unfold dotR mix bern; ring

theorem dotR_scale (c d x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ : ℝ) :
    dotR (x₀₀ / c) (x₀₁ / c) (x₁₀ / c) (x₁₁ / c) (y₀₀ / d) (y₀₁ / d) (y₁₀ / d) (y₁₁ / d) =
      dotR x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ / (c * d) := by
  unfold dotR; rw [← div_div]; ring

/-- The factor in front of the sums. -/
theorem factor_eq {a₀ a₁ b₀ b₁ m : ℕ} (ha : a₀ < a₁) (hb : b₀ < b₁) (hm : 0 < m) (x : ℝ) :
    ((a₁ : ℝ) / oR - (a₀ : ℝ) / oR) * ((b₁ : ℝ) / oR - (b₀ : ℝ) / oR) / (72 * ((m : ℝ) / oR) ^ 3) * (x / (2 ^ 96 * oR ^ 2)) =
      (((a₁ - a₀) * (b₁ - b₀) : ℕ) : ℝ) * x / ((72 * m ^ 3 : ℕ) : ℝ) / 2 ^ 128 := by
  have ho := oR_pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  push_cast [Nat.cast_sub ha.le, Nat.cast_sub hb.le]
  have e1 : (79228162514264337593543950336 : ℝ) = oR ^ 3 := by norm_num [oR]
  have e2 : (340282366920938463463374607431768211456 : ℝ) = oR ^ 4 := by norm_num [oR]
  rw [show (2 : ℝ) ^ 96 = oR ^ 3 by norm_num [oR], show (2 : ℝ) ^ 128 = oR ^ 4 by norm_num [oR]]
  field_simp

theorem intN_le (a₀ a₁ b₀ b₁ m s : ℕ) :
    (intN a₀ a₁ b₀ b₁ m s : ℝ) ≤ (((a₁ - a₀) * (b₁ - b₀) : ℕ) : ℝ) * s / ((72 * m ^ 3 : ℕ) : ℝ) := by
  unfold intN
  refine (floor_le _ _).trans (le_of_eq ?_)
  rw [Nat.cast_mul]

theorem le_intN (a₀ a₁ b₀ b₁ m s : ℕ) :
    (((a₁ - a₀) * (b₁ - b₀) : ℕ) : ℝ) * s / ((72 * m ^ 3 : ℕ) : ℝ) ≤ ((intN a₀ a₁ b₀ b₁ m s + 1 : ℕ) : ℝ) := by
  unfold intN
  refine (le_of_eq ?_).trans (div_le_succ _ _)
  rw [Nat.cast_mul _ s]

theorem wLow_le {k₁ k₂ a₀ a₁ b₀ b₁ m a b k : ℕ} (ha : a₀ < a₁) (hb : b₀ < b₁) (hk : k₁ < k₂)
    (h : CornN (3 * m ^ 2) (dN k₁ k₂ a₀ a₁ b₀ b₁) a b k) :
    (wLow (3 * m ^ 2) (dN k₁ k₂ a₀ a₁ b₀ b₁) a b k : ℝ) / oR ^ 2 ≤
      3 * ((m : ℝ) / oR) ^ 2 - w2 ((a : ℝ) / oR) ((b : ℝ) / oR) ((k : ℝ) / oR) -
        ((((a₁ : ℝ) / oR - (a₀ : ℝ) / oR) ^ 2 + ((b₁ : ℝ) / oR - (b₀ : ℝ) / oR) ^ 2) / 6
          + ((k₂ : ℝ) / oR - (k₁ : ℝ) / oR) ^ 2 / 4) := by
  have ho := oR_pos
  have e : wLow (3 * m ^ 2) (dN k₁ k₂ a₀ a₁ b₀ b₁) a b k = 3 * m ^ 2 + vN a b k - (4 * a * b + dN k₁ k₂ a₀ a₁ b₀ b₁) := by
    unfold wLow; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  have hd := div_le_succ (2 * ((a₁ - a₀) ^ 2 + (b₁ - b₀) ^ 2) + 3 * (k₂ - k₁) ^ 2) 12
  rw [e, Nat.cast_sub h.2, div_le_iff₀ (by positivity)]
  have hw := w2_cast a b k
  have e2 : (3 * ((m : ℝ) / oR) ^ 2 - w2 ((a : ℝ) / oR) ((b : ℝ) / oR) ((k : ℝ) / oR) -
        ((((a₁ : ℝ) / oR - (a₀ : ℝ) / oR) ^ 2 + ((b₁ : ℝ) / oR - (b₀ : ℝ) / oR) ^ 2) / 6
          + ((k₂ : ℝ) / oR - (k₁ : ℝ) / oR) ^ 2 / 4)) * oR ^ 2 =
      3 * (m : ℝ) ^ 2 - w2 ((a : ℝ) / oR) ((b : ℝ) / oR) ((k : ℝ) / oR) * oR ^ 2
        - (2 * (((a₁ : ℝ) - a₀) ^ 2 + ((b₁ : ℝ) - b₀) ^ 2) + 3 * ((k₂ : ℝ) - k₁) ^ 2) / 12 := by
    field_simp; ring
  rw [e2, hw]
  unfold dN
  push_cast [Nat.cast_sub ha.le, Nat.cast_sub hb.le, Nat.cast_sub hk.le] at hd ⊢
  linarith

theorem le_wUp {a b k m : ℕ} (h : vN a b k < 4 * a * b) :
    ((m : ℝ) / oR) ^ 2 + ((m : ℝ) / oR) ^ 4 * (1 / w2 ((a : ℝ) / oR) ((b : ℝ) / oR) ((k : ℝ) / oR)) ≤ (wUp m a b k : ℝ) / oR ^ 2 := by
  have ho := oR_pos
  have e : wUp m a b k = m ^ 2 + (m ^ 4 / (4 * a * b - vN a b k) + 1) := by
    unfold wUp; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.pow_eq, ndiv]; ring
  have hw := w2_cast a b k
  have h1 : (vN a b k : ℝ) < ((4 * a * b : ℕ) : ℝ) := by exact_mod_cast h
  have hd := div_le_succ (m ^ 4) (4 * a * b - vN a b k)
  rw [Nat.cast_sub h.le, ← hw] at hd
  have hw0 : 0 < w2 ((a : ℝ) / oR) ((b : ℝ) / oR) ((k : ℝ) / oR) := by
    have h2 : 0 < w2 ((a : ℝ) / oR) ((b : ℝ) / oR) ((k : ℝ) / oR) * oR ^ 2 := by rw [hw]; linarith
    exact (mul_pos_iff_of_pos_right (by positivity)).mp h2
  rw [e, le_div_iff₀ (by positivity), Nat.cast_add]
  have e2 : (((m : ℝ) / oR) ^ 2 + ((m : ℝ) / oR) ^ 4 * (1 / w2 ((a : ℝ) / oR) ((b : ℝ) / oR) ((k : ℝ) / oR))) * oR ^ 2 =
      ((m ^ 2 : ℕ) : ℝ) + ((m ^ 4 : ℕ) : ℝ) / (w2 ((a : ℝ) / oR) ((b : ℝ) / oR) ((k : ℝ) / oR) * oR ^ 2) := by
    push_cast; have := hw0.ne'; field_simp
  rw [e2]; linarith

/-- **The integral that is subtracted.** -/
theorem int_lower {K : Mom 2} {tn k₁ k₂ a₀ a₁ b₀ b₁ m : ℕ} {l : ℝ} (h : Ctx K tn k₁ k₂ a₀ a₁ l) (hb : b₀ < b₁)
    (hw : WeighN k₁ k₂ a₀ a₁ b₀ b₁ m) (r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ : ℕ) :
    ENNReal.ofReal (bern l (intN a₀ a₁ b₀ b₁ m (dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₁ r₀₀ r₀₁ r₁₀ r₁₁))
      (intN a₀ a₁ b₀ b₁ m (dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₂ r₀₀ r₀₁ r₁₀ r₁₁ + dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₁ t₀₀ t₀₁ t₁₀ t₁₁))
      (intN a₀ a₁ b₀ b₁ m (dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₂ t₀₀ t₀₁ t₁₀ t₁₁)) / 2 ^ 128) ≤
    ∫⁻ p in cellS K ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR),
      ENNReal.ofReal (onCell ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR)
        (bl (mix l ((r₀₀ : ℝ) / 2 ^ 96) ((t₀₀ : ℝ) / 2 ^ 96)) (mix l ((r₀₁ : ℝ) / 2 ^ 96) ((t₀₁ : ℝ) / 2 ^ 96))
          (mix l ((r₁₀ : ℝ) / 2 ^ 96) ((t₁₀ : ℝ) / 2 ^ 96)) (mix l ((r₁₁ : ℝ) / 2 ^ 96) ((t₁₁ : ℝ) / 2 ^ 96)))
        (‖p‖ ^ 2) (‖p + K‖ ^ 2)) := by
  have ho := oR_pos
  have l0 := h.l0
  have l1 := h.l1
  have hm : (0 : ℝ) < (m : ℝ) / oR := by have : (0 : ℝ) < m := by exact_mod_cast hw.m0
                                         positivity
  have nn : ∀ x y : ℕ, 0 ≤ mix l ((x : ℝ) / 2 ^ 96) ((y : ℝ) / 2 ^ 96) := fun x y =>
    mix_nonneg l0 l1 (by positivity) (by positivity)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (cell_lower h.hK (h.cellW hb) hw.posW hm (nn r₀₀ t₀₀) (nn r₀₁ t₀₁) (nn r₁₀ t₁₀) (nn r₁₁ t₁₁))
  have hX : 0 ≤ ((a₁ : ℝ) / oR - (a₀ : ℝ) / oR) * ((b₁ : ℝ) / oR - (b₀ : ℝ) / oR) / (72 * ((m : ℝ) / oR) ^ 3) := by
    have h1 := (h.cellW hb).ha
    have h2 := (h.cellW hb).hb
    have h3 : 0 ≤ (a₁ : ℝ) / oR - (a₀ : ℝ) / oR := by linarith
    have h4 : 0 ≤ (b₁ : ℝ) / oR - (b₀ : ℝ) / oR := by linarith
    positivity
  have key : ∀ {a b : ℕ}, CornN (3 * m ^ 2) (dN k₁ k₂ a₀ a₁ b₀ b₁) a b k₁ → CornN (3 * m ^ 2) (dN k₁ k₂ a₀ a₁ b₀ b₁) a b k₂ →
      mix l ((wLow (3 * m ^ 2) (dN k₁ k₂ a₀ a₁ b₀ b₁) a b k₁ : ℝ) / oR ^ 2)
        ((wLow (3 * m ^ 2) (dN k₁ k₂ a₀ a₁ b₀ b₁) a b k₂ : ℝ) / oR ^ 2) ≤
      3 * ((m : ℝ) / oR) ^ 2 - ((1 - l) * w2 ((a : ℝ) / oR) ((b : ℝ) / oR) ((k₁ : ℝ) / oR)
        + l * w2 ((a : ℝ) / oR) ((b : ℝ) / oR) ((k₂ : ℝ) / oR)) -
        ((((a₁ : ℝ) / oR - (a₀ : ℝ) / oR) ^ 2 + ((b₁ : ℝ) / oR - (b₀ : ℝ) / oR) ^ 2) / 6
          + ((k₂ : ℝ) / oR - (k₁ : ℝ) / oR) ^ 2 / 4) := by
    intro a b c1 c2
    refine (mix_mono l0 l1 (wLow_le h.ha hb h.k12 c1) (wLow_le h.ha hb h.k12 c2)).trans (le_of_eq ?_)
    unfold mix; ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (dotR_mono (nn r₀₀ t₀₀) (nn r₀₁ t₀₁) (nn r₁₀ t₁₀) (nn r₁₁ t₁₁)
    (key hw.h₀₀ hw.l₀₀) (key hw.h₀₁ hw.l₀₁) (key hw.h₁₀ hw.l₁₀) (key hw.h₁₁ hw.l₁₁)) hX)
  rw [dotR_mix, dotR_scale, dotR_scale, dotR_scale, dotR_scale, ← dot_cast, ← dot_cast, ← dot_cast, ← dot_cast]
  have e : ∀ x₀ x₁ x₁' x₂ c : ℝ, c * bern l (x₀ / (2 ^ 96 * oR ^ 2)) (x₁ / (2 ^ 96 * oR ^ 2) + x₁' / (2 ^ 96 * oR ^ 2))
      (x₂ / (2 ^ 96 * oR ^ 2)) = bern l (c * (x₀ / (2 ^ 96 * oR ^ 2))) (c * ((x₁ + x₁') / (2 ^ 96 * oR ^ 2)))
        (c * (x₂ / (2 ^ 96 * oR ^ 2))) := by intro x₀ x₁ x₁' x₂ c; unfold bern; ring
  rw [e, factor_eq h.ha hb hw.m0, factor_eq h.ha hb hw.m0, factor_eq h.ha hb hw.m0]
  have e2 : ∀ x₀ x₁ x₂ : ℝ, bern l x₀ x₁ x₂ / 2 ^ 128 = bern l (x₀ / 2 ^ 128) (x₁ / 2 ^ 128) (x₂ / 2 ^ 128) := by
    intro x₀ x₁ x₂; unfold bern; ring
  rw [e2]
  refine bern_mono l0 l1 ?_ ?_ ?_ <;> refine div_le_div_of_nonneg_right ((intN_le _ _ _ _ _ _).trans (le_of_eq ?_)) (by positivity)
  · rfl
  · rw [Nat.cast_add]; rfl
  · rfl

/-- **The integral that is added.** -/
theorem int_upper {K : Mom 2} {tn k₁ k₂ a₀ a₁ b₀ b₁ m : ℕ} {l : ℝ} (h : Ctx K tn k₁ k₂ a₀ a₁ l) (hb : b₀ < b₁)
    (hw : WeighN k₁ k₂ a₀ a₁ b₀ b₁ m) (r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ : ℕ) :
    ∫⁻ p in cellS K ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR),
      ENNReal.ofReal (onCell ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((b₀ : ℝ) / oR) ((b₁ : ℝ) / oR)
        (bl (mix l ((r₀₀ : ℝ) / 2 ^ 96) ((t₀₀ : ℝ) / 2 ^ 96)) (mix l ((r₀₁ : ℝ) / 2 ^ 96) ((t₀₁ : ℝ) / 2 ^ 96))
          (mix l ((r₁₀ : ℝ) / 2 ^ 96) ((t₁₀ : ℝ) / 2 ^ 96)) (mix l ((r₁₁ : ℝ) / 2 ^ 96) ((t₁₁ : ℝ) / 2 ^ 96)))
        (‖p‖ ^ 2) (‖p + K‖ ^ 2)) ≤
    ENNReal.ofReal (bern l ((intN a₀ a₁ b₀ b₁ m (dotU a₀ a₁ b₀ b₁ m k₁ r₀₀ r₀₁ r₁₀ r₁₁) + 1 : ℕ) : ℝ)
      ((intN a₀ a₁ b₀ b₁ m (dotU a₀ a₁ b₀ b₁ m k₂ r₀₀ r₀₁ r₁₀ r₁₁ + dotU a₀ a₁ b₀ b₁ m k₁ t₀₀ t₀₁ t₁₀ t₁₁) + 1 : ℕ) : ℝ)
      ((intN a₀ a₁ b₀ b₁ m (dotU a₀ a₁ b₀ b₁ m k₂ t₀₀ t₀₁ t₁₀ t₁₁) + 1 : ℕ) : ℝ) / 2 ^ 128) := by
  have ho := oR_pos
  have l0 := h.l0
  have l1 := h.l1
  have hm : (0 : ℝ) < (m : ℝ) / oR := by have : (0 : ℝ) < m := by exact_mod_cast hw.m0
                                         positivity
  have nn : ∀ x y : ℕ, 0 ≤ mix l ((x : ℝ) / 2 ^ 96) ((y : ℝ) / 2 ^ 96) := fun x y =>
    mix_nonneg l0 l1 (by positivity) (by positivity)
  refine le_trans (cell_upper h.hK (h.cellW hb) hw.posW hm (nn r₀₀ t₀₀) (nn r₀₁ t₀₁) (nn r₁₀ t₁₀) (nn r₁₁ t₁₁))
    (ENNReal.ofReal_le_ofReal ?_)
  have hX : 0 ≤ ((a₁ : ℝ) / oR - (a₀ : ℝ) / oR) * ((b₁ : ℝ) / oR - (b₀ : ℝ) / oR) / (72 * ((m : ℝ) / oR) ^ 3) := by
    have h1 := (h.cellW hb).ha
    have h2 := (h.cellW hb).hb
    have h3 : 0 ≤ (a₁ : ℝ) / oR - (a₀ : ℝ) / oR := by linarith
    have h4 : 0 ≤ (b₁ : ℝ) / oR - (b₀ : ℝ) / oR := by linarith
    positivity
  have key : ∀ {a b : ℕ}, CornN (3 * m ^ 2) (dN k₁ k₂ a₀ a₁ b₀ b₁) a b k₁ → CornN (3 * m ^ 2) (dN k₁ k₂ a₀ a₁ b₀ b₁) a b k₂ →
      ((m : ℝ) / oR) ^ 2 + ((m : ℝ) / oR) ^ 4 * ((1 - l) * (1 / w2 ((a : ℝ) / oR) ((b : ℝ) / oR) ((k₁ : ℝ) / oR))
        + l * (1 / w2 ((a : ℝ) / oR) ((b : ℝ) / oR) ((k₂ : ℝ) / oR))) ≤
      mix l ((wUp m a b k₁ : ℝ) / oR ^ 2) ((wUp m a b k₂ : ℝ) / oR ^ 2) := by
    intro a b c1 c2
    refine (le_of_eq ?_).trans (mix_mono l0 l1 (le_wUp c1.1) (le_wUp c2.1))
    unfold mix; ring
  refine (mul_le_mul_of_nonneg_left (dotR_mono (nn r₀₀ t₀₀) (nn r₀₁ t₀₁) (nn r₁₀ t₁₀) (nn r₁₁ t₁₁)
    (key hw.h₀₀ hw.l₀₀) (key hw.h₀₁ hw.l₀₁) (key hw.h₁₀ hw.l₁₀) (key hw.h₁₁ hw.l₁₁)) hX).trans ?_
  rw [dotR_mix, dotR_scale, dotR_scale, dotR_scale, dotR_scale, ← dot_cast, ← dot_cast, ← dot_cast, ← dot_cast]
  have e : ∀ x₀ x₁ x₁' x₂ c : ℝ, c * bern l (x₀ / (2 ^ 96 * oR ^ 2)) (x₁ / (2 ^ 96 * oR ^ 2) + x₁' / (2 ^ 96 * oR ^ 2))
      (x₂ / (2 ^ 96 * oR ^ 2)) = bern l (c * (x₀ / (2 ^ 96 * oR ^ 2))) (c * ((x₁ + x₁') / (2 ^ 96 * oR ^ 2)))
        (c * (x₂ / (2 ^ 96 * oR ^ 2))) := by intro x₀ x₁ x₁' x₂ c; unfold bern; ring
  rw [e, factor_eq h.ha hb hw.m0, factor_eq h.ha hb hw.m0, factor_eq h.ha hb hw.m0]
  have e2 : ∀ x₀ x₁ x₂ : ℝ, bern l x₀ x₁ x₂ / 2 ^ 128 = bern l (x₀ / 2 ^ 128) (x₁ / 2 ^ 128) (x₂ / 2 ^ 128) := by
    intro x₀ x₁ x₂; unfold bern; ring
  rw [e2]
  refine bern_mono l0 l1 ?_ ?_ ?_ <;> refine div_le_div_of_nonneg_right ((le_of_eq ?_).trans (le_intN _ _ _ _ _ _)) (by positivity)
  · rfl
  · rw [Nat.cast_add]; rfl
  · rfl

end HubbardFerro.Cert2D
