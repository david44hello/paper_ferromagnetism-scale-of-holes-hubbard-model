-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.SoundNum

/-! # What an accepted cell means, for natural numbers -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

open Cert

/-- The majorant is large enough at the eight corners. -/
structure ResidN (tn k₁ k₂ a₀ a₁ : ℕ) (C : Col) (b₀ b₁ h₀₀ h₀₁ h₁₀ h₁₁ l₀₀ l₀₁ l₁₀ l₁₁ : ℕ) : Prop where
  h₀₀ : lowN C.g C.z₁ (posN tn a₁ b₁ k₁ a₀) h₀₀ a₀ b₀ k₁ ≤ upN C C.s₀₀ C.s₀₁ a₀ b₀
  h₀₁ : lowN C.g C.z₁ (posN tn a₁ b₁ k₁ a₀) h₀₁ a₀ b₁ k₁ ≤ upN C C.s₀₀ C.s₀₁ a₀ b₁
  h₁₀ : lowN C.g C.z₁ (posN tn a₁ b₁ k₁ a₁) h₁₀ a₁ b₀ k₁ ≤ upN C C.s₁₀ C.s₁₁ a₁ b₀
  h₁₁ : lowN C.g C.z₁ (posN tn a₁ b₁ k₁ a₁) h₁₁ a₁ b₁ k₁ ≤ upN C C.s₁₀ C.s₁₁ a₁ b₁
  l₀₀ : lowN C.g C.z₂ (posN tn a₁ b₁ k₂ a₀) l₀₀ a₀ b₀ k₂ ≤ upN C C.s₀₀ C.s₀₁ a₀ b₀
  l₀₁ : lowN C.g C.z₂ (posN tn a₁ b₁ k₂ a₀) l₀₁ a₀ b₁ k₂ ≤ upN C C.s₀₀ C.s₀₁ a₀ b₁
  l₁₀ : lowN C.g C.z₂ (posN tn a₁ b₁ k₂ a₁) l₁₀ a₁ b₀ k₂ ≤ upN C C.s₁₀ C.s₁₁ a₁ b₀
  l₁₁ : lowN C.g C.z₂ (posN tn a₁ b₁ k₂ a₁) l₁₁ a₁ b₁ k₂ ≤ upN C C.s₁₀ C.s₁₁ a₁ b₁

/-- The number that is added to `W²` for the error of its interpolation. -/
def dN (k₁ k₂ a₀ a₁ b₀ b₁ : ℕ) : ℕ := (2 * ((a₁ - a₀) ^ 2 + (b₁ - b₀) ^ 2) + 3 * (k₂ - k₁) ^ 2) / 12 + 1

/-- A corner in the interior of the domain. -/
def CornN (M d a b k : ℕ) : Prop := vN a b k < 4 * a * b ∧ 4 * a * b + d ≤ M + vN a b k

/-- The eight corners are in the interior of the domain. -/
structure WeighN (k₁ k₂ a₀ a₁ b₀ b₁ m : ℕ) : Prop where
  m0 : 0 < m
  h₀₀ : CornN (3 * m ^ 2) (dN k₁ k₂ a₀ a₁ b₀ b₁) a₀ b₀ k₁
  h₀₁ : CornN (3 * m ^ 2) (dN k₁ k₂ a₀ a₁ b₀ b₁) a₀ b₁ k₁
  h₁₀ : CornN (3 * m ^ 2) (dN k₁ k₂ a₀ a₁ b₀ b₁) a₁ b₀ k₁
  h₁₁ : CornN (3 * m ^ 2) (dN k₁ k₂ a₀ a₁ b₀ b₁) a₁ b₁ k₁
  l₀₀ : CornN (3 * m ^ 2) (dN k₁ k₂ a₀ a₁ b₀ b₁) a₀ b₀ k₂
  l₀₁ : CornN (3 * m ^ 2) (dN k₁ k₂ a₀ a₁ b₀ b₁) a₀ b₁ k₂
  l₁₀ : CornN (3 * m ^ 2) (dN k₁ k₂ a₀ a₁ b₀ b₁) a₁ b₀ k₂
  l₁₁ : CornN (3 * m ^ 2) (dN k₁ k₂ a₀ a₁ b₀ b₁) a₁ b₁ k₂

/-- The integral of the product of two bilinear functions over the cell, with the denominator `72 m³`. -/
def intN (a₀ a₁ b₀ b₁ m s : ℕ) : ℕ := (a₁ - a₀) * (b₁ - b₀) * s / (72 * m ^ 3)

/-- The sum over the corners with the lower weight for `k`. -/
def dotL (k₁ k₂ a₀ a₁ b₀ b₁ m k r₀₀ r₀₁ r₁₀ r₁₁ : ℕ) : ℕ :=
  dot r₀₀ r₀₁ r₁₀ r₁₁ (wLow (3 * m ^ 2) (dN k₁ k₂ a₀ a₁ b₀ b₁) a₀ b₀ k) (wLow (3 * m ^ 2) (dN k₁ k₂ a₀ a₁ b₀ b₁) a₀ b₁ k)
    (wLow (3 * m ^ 2) (dN k₁ k₂ a₀ a₁ b₀ b₁) a₁ b₀ k) (wLow (3 * m ^ 2) (dN k₁ k₂ a₀ a₁ b₀ b₁) a₁ b₁ k)

/-- The sum over the corners with the upper weight for `k`. -/
def dotU (a₀ a₁ b₀ b₁ m k r₀₀ r₀₁ r₁₀ r₁₁ : ℕ) : ℕ :=
  dot r₀₀ r₀₁ r₁₀ r₁₁ (wUp m a₀ b₀ k) (wUp m a₀ b₁ k) (wUp m a₁ b₀ k) (wUp m a₁ b₁ k)

theorem resid_inv {tn k₁ k₂ a₀ a₁ : ℕ} {C : Col} {b₀ b₁ h₀₀ h₀₁ h₁₀ h₁₁ l₀₀ l₀₁ l₁₀ l₁₁ : ℕ}
    {f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (h : resid tn k₁ k₂ a₀ a₁ C b₀ b₁ h₀₀ h₀₁ h₁₀ h₁₁ l₀₀ l₀₁ l₁₀ l₁₁ f = true) :
    ResidN tn k₁ k₂ a₀ a₁ C b₀ b₁ h₀₀ h₀₁ h₁₀ h₁₁ l₀₀ l₀₁ l₁₀ l₁₁ ∧
      f (upN C C.s₀₀ C.s₀₁ a₀ b₀ - lowN C.g C.z₁ (posN tn a₁ b₁ k₁ a₀) h₀₀ a₀ b₀ k₁)
        (upN C C.s₀₀ C.s₀₁ a₀ b₁ - lowN C.g C.z₁ (posN tn a₁ b₁ k₁ a₀) h₀₁ a₀ b₁ k₁)
        (upN C C.s₁₀ C.s₁₁ a₁ b₀ - lowN C.g C.z₁ (posN tn a₁ b₁ k₁ a₁) h₁₀ a₁ b₀ k₁)
        (upN C C.s₁₀ C.s₁₁ a₁ b₁ - lowN C.g C.z₁ (posN tn a₁ b₁ k₁ a₁) h₁₁ a₁ b₁ k₁)
        (upN C C.s₀₀ C.s₀₁ a₀ b₀ - lowN C.g C.z₂ (posN tn a₁ b₁ k₂ a₀) l₀₀ a₀ b₀ k₂)
        (upN C C.s₀₀ C.s₀₁ a₀ b₁ - lowN C.g C.z₂ (posN tn a₁ b₁ k₂ a₀) l₀₁ a₀ b₁ k₂)
        (upN C C.s₁₀ C.s₁₁ a₁ b₀ - lowN C.g C.z₂ (posN tn a₁ b₁ k₂ a₁) l₁₀ a₁ b₀ k₂)
        (upN C C.s₁₀ C.s₁₁ a₁ b₁ - lowN C.g C.z₂ (posN tn a₁ b₁ k₂ a₁) l₁₁ a₁ b₁ k₂) = true := by
  unfold resid at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8⟩, hf⟩ := h
  exact ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8⟩, hf⟩

theorem cornOK_inv {M d a b k : ℕ} (h : cornOK M d a b k = true) : CornN M d a b k := by
  unfold cornOK at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  exact h

theorem weigh_inv {k₁ k₂ a₀ a₁ b₀ b₁ m r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (h : weigh k₁ k₂ a₀ a₁ b₀ b₁ m r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ f = true) :
    WeighN k₁ k₂ a₀ a₁ b₀ b₁ m ∧
      f (intN a₀ a₁ b₀ b₁ m (dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₁ r₀₀ r₀₁ r₁₀ r₁₁))
        (intN a₀ a₁ b₀ b₁ m (dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₂ r₀₀ r₀₁ r₁₀ r₁₁ + dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₁ t₀₀ t₀₁ t₁₀ t₁₁))
        (intN a₀ a₁ b₀ b₁ m (dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₂ t₀₀ t₀₁ t₁₀ t₁₁)) = true := by
  unfold weigh at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩, hf⟩ := h
  exact ⟨⟨c0, cornOK_inv c1, cornOK_inv c2, cornOK_inv c3, cornOK_inv c4, cornOK_inv c5, cornOK_inv c6, cornOK_inv c7,
    cornOK_inv c8⟩, hf⟩

theorem weighUp_inv {k₁ k₂ a₀ a₁ b₀ b₁ m h₀₀ h₀₁ h₁₀ h₁₁ l₀₀ l₀₁ l₁₀ l₁₁ : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (h : weighUp k₁ k₂ a₀ a₁ b₀ b₁ m h₀₀ h₀₁ h₁₀ h₁₁ l₀₀ l₀₁ l₁₀ l₁₁ f = true) :
      f (intN a₀ a₁ b₀ b₁ m (dotU a₀ a₁ b₀ b₁ m k₁ h₀₀ h₀₁ h₁₀ h₁₁) + 1)
        (intN a₀ a₁ b₀ b₁ m (dotU a₀ a₁ b₀ b₁ m k₂ h₀₀ h₀₁ h₁₀ h₁₁ + dotU a₀ a₁ b₀ b₁ m k₁ l₀₀ l₀₁ l₁₀ l₁₁) + 1)
        (intN a₀ a₁ b₀ b₁ m (dotU a₀ a₁ b₀ b₁ m k₂ l₀₀ l₀₁ l₁₀ l₁₁) + 1) = true := h

/-- The conditions for a cell with the corner `A = B = 1`. -/
structure NearN (tn k₁ k₂ a₀ a₁ b₀ b₁ j : ℕ) : Prop where
  ha : a₀ = 4294967296 ∨ a₁ = 4294967296
  hb : b₀ = 4294967296 ∨ b₁ = 4294967296
  hS : 12 * tn * ((a₁ - a₀) + (b₁ - b₀)) < 8589934592000
  hj : (if a₁ ≤ 4294967296 ∧ ¬ b₁ ≤ 4294967296 then 4 else 20) * ((a₁ - a₀) + (b₁ - b₀)) * 2 ^ 64 ≤ j ^ 2 * k₁ ∨
    ∀ a b k, (a = a₀ ∨ a = a₁) → (b = b₀ ∨ b = b₁) → (k = k₁ ∨ k = k₂) →
      ((a₁ - a₀) + (b₁ - b₀)) ^ 2 * 2 ^ 64 + j ^ 2 * vN a b k ≤ j ^ 2 * (4 * a * b)

theorem mixed_cond (a b : ℕ) {α : Type*} (x y : α) :
    (bif (Nat.ble a 4294967296) && !(Nat.ble b 4294967296) then x else y) =
      if a ≤ 4294967296 ∧ ¬ b ≤ 4294967296 then x else y := by
  by_cases h1 : a ≤ 4294967296 <;> by_cases h2 : b ≤ 4294967296
  · rw [Nat.ble_eq.mpr h1, Nat.ble_eq.mpr h2, ite_eq_right (fun h => h.2 h2)]; rfl
  · have : Nat.ble b 4294967296 = false := by rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; exact h2
    rw [Nat.ble_eq.mpr h1, this, ite_eq_left ⟨h1, h2⟩]; rfl
  · have : Nat.ble a 4294967296 = false := by rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; exact h1
    rw [this, ite_eq_right (fun h => h1 h.1)]; rfl
  · have : Nat.ble a 4294967296 = false := by rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; exact h1
    rw [this, ite_eq_right (fun h => h1 h.1)]; rfl

theorem nearOK_inv {k₁ k₂ a₀ a₁ b₀ b₁ j : ℕ} (h : nearOK k₁ k₂ a₀ a₁ b₀ b₁ j = true) :
    (if a₁ ≤ 4294967296 ∧ ¬ b₁ ≤ 4294967296 then 4 else 20) * ((a₁ - a₀) + (b₁ - b₀)) * 2 ^ 64 ≤ j ^ 2 * k₁ ∨
    ∀ a b k, (a = a₀ ∨ a = a₁) → (b = b₀ ∨ b = b₁) → (k = k₁ ∨ k = k₂) →
      ((a₁ - a₀) + (b₁ - b₀)) ^ 2 * 2 ^ 64 + j ^ 2 * vN a b k ≤ j ^ 2 * (4 * a * b) := by
  unfold nearOK at h
  rw [mixed_cond] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with h | ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
  · exact Or.inl h
  · right
    rintro a b k (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> assumption

theorem near_inv {tn k₁ k₂ F a₀ a₁ b₀ b₁ j : ℕ} {f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (h : near tn k₁ k₂ F a₀ a₁ b₀ b₁ j f = true) :
    NearN tn k₁ k₂ a₀ a₁ b₀ b₁ j ∧ f (nearN tn k₂ F a₀ a₁ b₀ b₁ j) (2 * nearN tn k₂ F a₀ a₁ b₀ b₁ j)
      (nearN tn k₂ F a₀ a₁ b₀ b₁ j) 0 0 0 = true := by
  unfold near at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨c1, c2, c3, c4⟩, hf⟩ := h
  exact ⟨⟨c1, c2, c3, nearOK_inv c4⟩, hf⟩

/-- The pair term at a corner of the cell. -/
def hC (tn k₁ k₂ a₀ a₁ b₀ b₁ k a b : ℕ) : ℕ :=
  pairN tn (fac a₀ a₁ b₁) k a b (uN a) (uN b) (mixN a₁ b₁ a) (errN k₁ k₂ a₀ a₁ b₀ b₁ (eN a₀ a₁) (eN b₀ b₁))
    (4 * (eN a₀ a₁ + eN b₀ b₁))

/-- The pair terms at the eight corners are bounds (the denominators are positive). -/
def SmallN (tn k₁ k₂ a₀ a₁ b₀ b₁ : ℕ) : Prop :=
  ∀ a b k, (a = a₀ ∨ a = a₁) → (b = b₀ ∨ b = b₁) → (k = k₁ ∨ k = k₂) → hC tn k₁ k₂ a₀ a₁ b₀ b₁ k a b < 2 ^ 600

/-- The differences between the majorant and the other terms at a corner, if the pair term is included. -/
def rM (tn k₁ k₂ a₀ a₁ : ℕ) (C : Col) (b₀ b₁ s₀ s₁ z k a b : ℕ) : ℕ :=
  upN C s₀ s₁ a b - lowN C.g z (posN tn a₁ b₁ k a) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k a b) a b k

/-- The differences between the majorant and the other terms at a corner, without the pair term. -/
def rS (tn a₁ : ℕ) (C : Col) (b₁ s₀ s₁ z k a b : ℕ) : ℕ := upN C s₀ s₁ a b - lowN C.g z (posN tn a₁ b₁ k a) 0 a b k

/-- An accepted cell with the three coefficients of the terms to be added and of those to be subtracted. -/
inductive CellN (tn k₁ k₂ a₀ a₁ : ℕ) (C : Col) (b₀ b₁ : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | zone (hs : SmallN tn k₁ k₂ a₀ a₁ b₀ b₁)
      (hr : ResidN tn k₁ k₂ a₀ a₁ C b₀ b₁ (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₀ b₀) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₀ b₁)
        (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₁ b₀) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₁ b₁) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₀ b₀)
        (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₀ b₁) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₁ b₀) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₁ b₁)) :
      CellN tn k₁ k₂ a₀ a₁ C b₀ b₁ 0 0 0 0 0 0
  | inner (m : ℕ) (hs : SmallN tn k₁ k₂ a₀ a₁ b₀ b₁) (hw : WeighN k₁ k₂ a₀ a₁ b₀ b₁ m)
      (hr : ResidN tn k₁ k₂ a₀ a₁ C b₀ b₁ (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₀ b₀) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₀ b₁)
        (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₁ b₀) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₁ b₁) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₀ b₀)
        (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₀ b₁) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₁ b₀) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₁ b₁)) :
      CellN tn k₁ k₂ a₀ a₁ C b₀ b₁ 0 0 0
        (intN a₀ a₁ b₀ b₁ m (dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₁
          (rM tn k₁ k₂ a₀ a₁ C b₀ b₁ C.s₀₀ C.s₀₁ C.z₁ k₁ a₀ b₀) (rM tn k₁ k₂ a₀ a₁ C b₀ b₁ C.s₀₀ C.s₀₁ C.z₁ k₁ a₀ b₁)
          (rM tn k₁ k₂ a₀ a₁ C b₀ b₁ C.s₁₀ C.s₁₁ C.z₁ k₁ a₁ b₀) (rM tn k₁ k₂ a₀ a₁ C b₀ b₁ C.s₁₀ C.s₁₁ C.z₁ k₁ a₁ b₁)))
        (intN a₀ a₁ b₀ b₁ m (dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₂
          (rM tn k₁ k₂ a₀ a₁ C b₀ b₁ C.s₀₀ C.s₀₁ C.z₁ k₁ a₀ b₀) (rM tn k₁ k₂ a₀ a₁ C b₀ b₁ C.s₀₀ C.s₀₁ C.z₁ k₁ a₀ b₁)
          (rM tn k₁ k₂ a₀ a₁ C b₀ b₁ C.s₁₀ C.s₁₁ C.z₁ k₁ a₁ b₀) (rM tn k₁ k₂ a₀ a₁ C b₀ b₁ C.s₁₀ C.s₁₁ C.z₁ k₁ a₁ b₁)
          + dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₁
          (rM tn k₁ k₂ a₀ a₁ C b₀ b₁ C.s₀₀ C.s₀₁ C.z₂ k₂ a₀ b₀) (rM tn k₁ k₂ a₀ a₁ C b₀ b₁ C.s₀₀ C.s₀₁ C.z₂ k₂ a₀ b₁)
          (rM tn k₁ k₂ a₀ a₁ C b₀ b₁ C.s₁₀ C.s₁₁ C.z₂ k₂ a₁ b₀) (rM tn k₁ k₂ a₀ a₁ C b₀ b₁ C.s₁₀ C.s₁₁ C.z₂ k₂ a₁ b₁)))
        (intN a₀ a₁ b₀ b₁ m (dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₂
          (rM tn k₁ k₂ a₀ a₁ C b₀ b₁ C.s₀₀ C.s₀₁ C.z₂ k₂ a₀ b₀) (rM tn k₁ k₂ a₀ a₁ C b₀ b₁ C.s₀₀ C.s₀₁ C.z₂ k₂ a₀ b₁)
          (rM tn k₁ k₂ a₀ a₁ C b₀ b₁ C.s₁₀ C.s₁₁ C.z₂ k₂ a₁ b₀) (rM tn k₁ k₂ a₀ a₁ C b₀ b₁ C.s₁₀ C.s₁₁ C.z₂ k₂ a₁ b₁)))
  | steep (m : ℕ) (hs : SmallN tn k₁ k₂ a₀ a₁ b₀ b₁) (hw : WeighN k₁ k₂ a₀ a₁ b₀ b₁ m)
      (hr : ResidN tn k₁ k₂ a₀ a₁ C b₀ b₁ 0 0 0 0 0 0 0 0) :
      CellN tn k₁ k₂ a₀ a₁ C b₀ b₁
        (intN a₀ a₁ b₀ b₁ m (dotU a₀ a₁ b₀ b₁ m k₁ (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₀ b₀) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₀ b₁)
          (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₁ b₀) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₁ b₁)) + 1)
        (intN a₀ a₁ b₀ b₁ m (dotU a₀ a₁ b₀ b₁ m k₂ (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₀ b₀) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₀ b₁)
          (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₁ b₀) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₁ b₁)
          + dotU a₀ a₁ b₀ b₁ m k₁ (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₀ b₀) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₀ b₁)
          (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₁ b₀) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₁ b₁)) + 1)
        (intN a₀ a₁ b₀ b₁ m (dotU a₀ a₁ b₀ b₁ m k₂ (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₀ b₀) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₀ b₁)
          (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₁ b₀) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₁ b₁)) + 1)
        (intN a₀ a₁ b₀ b₁ m (dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₁
          (rS tn a₁ C b₁ C.s₀₀ C.s₀₁ C.z₁ k₁ a₀ b₀) (rS tn a₁ C b₁ C.s₀₀ C.s₀₁ C.z₁ k₁ a₀ b₁)
          (rS tn a₁ C b₁ C.s₁₀ C.s₁₁ C.z₁ k₁ a₁ b₀) (rS tn a₁ C b₁ C.s₁₀ C.s₁₁ C.z₁ k₁ a₁ b₁)))
        (intN a₀ a₁ b₀ b₁ m (dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₂
          (rS tn a₁ C b₁ C.s₀₀ C.s₀₁ C.z₁ k₁ a₀ b₀) (rS tn a₁ C b₁ C.s₀₀ C.s₀₁ C.z₁ k₁ a₀ b₁)
          (rS tn a₁ C b₁ C.s₁₀ C.s₁₁ C.z₁ k₁ a₁ b₀) (rS tn a₁ C b₁ C.s₁₀ C.s₁₁ C.z₁ k₁ a₁ b₁)
          + dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₁
          (rS tn a₁ C b₁ C.s₀₀ C.s₀₁ C.z₂ k₂ a₀ b₀) (rS tn a₁ C b₁ C.s₀₀ C.s₀₁ C.z₂ k₂ a₀ b₁)
          (rS tn a₁ C b₁ C.s₁₀ C.s₁₁ C.z₂ k₂ a₁ b₀) (rS tn a₁ C b₁ C.s₁₀ C.s₁₁ C.z₂ k₂ a₁ b₁)))
        (intN a₀ a₁ b₀ b₁ m (dotL k₁ k₂ a₀ a₁ b₀ b₁ m k₂
          (rS tn a₁ C b₁ C.s₀₀ C.s₀₁ C.z₂ k₂ a₀ b₀) (rS tn a₁ C b₁ C.s₀₀ C.s₀₁ C.z₂ k₂ a₀ b₁)
          (rS tn a₁ C b₁ C.s₁₀ C.s₁₁ C.z₂ k₂ a₁ b₀) (rS tn a₁ C b₁ C.s₁₀ C.s₁₁ C.z₂ k₂ a₁ b₁)))
  | corner (j : ℕ) (hn : NearN tn k₁ k₂ a₀ a₁ b₀ b₁ j) (hr : ResidN tn k₁ k₂ a₀ a₁ C b₀ b₁ 0 0 0 0 0 0 0 0) :
      CellN tn k₁ k₂ a₀ a₁ C b₀ b₁ (nearN tn k₂ (fac a₀ a₁ b₁) a₀ a₁ b₀ b₁ j) (2 * nearN tn k₂ (fac a₀ a₁ b₁) a₀ a₁ b₀ b₁ j)
        (nearN tn k₂ (fac a₀ a₁ b₁) a₀ a₁ b₀ b₁ j) 0 0 0

/-- The conditions on the ends of a cell. -/
structure SideN (a₀ a₁ b₀ b₁ : ℕ) : Prop where
  lt : b₀ < b₁
  s : (a₁ ≤ 4294967296 ∧ (b₁ ≤ 4294967296 ∨ 4294967296 ≤ b₀)) ∨ (4294967296 < a₁ ∧ (b₁ ≤ a₀ ∨ a₀ ≤ b₀))

theorem sideOK_inv {a₀ a₁ b₀ b₁ : ℕ} (h : sideOK a₀ a₁ b₀ b₁ = true) : SideN a₀ a₁ b₀ b₁ := by
  unfold sideOK at h
  rw [Bool.and_eq_true, Nat.blt_eq, bif_ble] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  split_ifs at h2 with h3
  · simp only [Bool.or_eq_true, Nat.ble_eq] at h2; exact Or.inl ⟨h3, h2⟩
  · simp only [Bool.or_eq_true, Nat.ble_eq] at h2; exact Or.inr ⟨by omega, h2⟩

theorem cell_inv {tn k₁ k₂ a₀ a₁ : ℕ} {C : Col} {b₀ b₁ kind m : ℕ} {f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (h : cell tn k₁ k₂ a₀ a₁ (uN a₀) (uN a₁) (eN a₀ a₁) C b₀ b₁ kind m f = true) :
    SideN a₀ a₁ b₀ b₁ ∧ ∃ p₀ p₁ p₂ q₀ q₁ q₂, CellN tn k₁ k₂ a₀ a₁ C b₀ b₁ p₀ p₁ p₂ q₀ q₁ q₂ ∧ f p₀ p₁ p₂ q₀ q₁ q₂ = true := by
  unfold cell at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hs, h⟩ := h
  refine ⟨sideOK_inv hs, ?_⟩
  rcases hk : Nat.beq kind 3 with _ | _
  · rw [hk, Bool.cond_false] at h
    simp only [Nat.mul_eq, Nat.add_eq] at h
    have h' : cellH tn k₁ k₂ a₀ a₁ C b₀ b₁ kind m (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₀ b₀) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₀ b₁)
        (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₁ b₀) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₁ a₁ b₁) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₀ b₀)
        (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₀ b₁) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₁ b₀) (hC tn k₁ k₂ a₀ a₁ b₀ b₁ k₂ a₁ b₁) f = true := by
      unfold hC; exact h
    clear h
    unfold cellH at h'
    rw [Bool.and_eq_true, Nat.blt_eq] at h'
    obtain ⟨hsum, h⟩ := h'
    simp only [Nat.add_eq] at hsum
    have hsm : SmallN tn k₁ k₂ a₀ a₁ b₀ b₁ := by
      rintro a b k (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> refine lt_of_le_of_lt ?_ hsum <;> omega
    rcases h0 : Nat.beq kind 0 with _ | _
    · rw [h0, Bool.cond_false] at h
      rcases h1 : Nat.beq kind 1 with _ | _
      · rw [h1, Bool.cond_false] at h
        obtain ⟨hr, h2⟩ := resid_inv h
        obtain ⟨hw, h3⟩ := weigh_inv h2
        exact ⟨_, _, _, _, _, _, .steep m hsm hw hr, weighUp_inv h3⟩
      · rw [h1, Bool.cond_true] at h
        obtain ⟨hr, h2⟩ := resid_inv h
        obtain ⟨hw, h3⟩ := weigh_inv h2
        exact ⟨_, _, _, _, _, _, .inner m hsm hw hr, h3⟩
    · rw [h0, Bool.cond_true] at h
      obtain ⟨hr, h2⟩ := resid_inv h
      exact ⟨_, _, _, _, _, _, .zone hsm hr, h2⟩
  · rw [hk, Bool.cond_true] at h
    obtain ⟨hr, h2⟩ := resid_inv h
    obtain ⟨hn, h3⟩ := near_inv h2
    exact ⟨_, _, _, _, _, _, .corner m hn hr, h3⟩

end HubbardFerro.Cert2D
