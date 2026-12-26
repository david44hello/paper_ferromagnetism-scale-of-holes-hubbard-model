-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib

/-! # Section 8: three kinds of cells

An abstract count. Members `ω` with weights and cells `i`; `t ω i` is the weighted volume of a cell, `S ω i` its
singlet number and `r ω i` its reading. `A` marks the cells with small vacancy amplitude, `C` the exceptional
cells. -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Split

open scoped BigOperators

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

/-- Double sum over members and cells. -/
def dsum (f : Ω → I → ℝ) : ℝ := ∑ ω, ∑ i, f ω i

lemma dsum_add (f g : Ω → I → ℝ) : dsum (fun ω i => f ω i + g ω i) = dsum f + dsum g := by
  simp [dsum, Finset.sum_add_distrib]

lemma dsum_mul (c : ℝ) (f : Ω → I → ℝ) : dsum (fun ω i => c * f ω i) = c * dsum f := by
  simp [dsum, Finset.mul_sum]

lemma dsum_mono {f g : Ω → I → ℝ} (h : ∀ ω i, f ω i ≤ g ω i) : dsum f ≤ dsum g :=
  Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun i _ => h ω i

lemma dsum_nonneg {f : Ω → I → ℝ} (h : ∀ ω i, 0 ≤ f ω i) : 0 ≤ dsum f :=
  Finset.sum_nonneg fun ω _ => Finset.sum_nonneg fun i _ => h ω i

section Count

variable {a e : ℝ} {t S r : Ω → I → ℝ} {A C : Ω → I → Prop}
  [∀ ω, DecidablePred (A ω)] [∀ ω, DecidablePred (C ω)]

/-- Weighted volume deficit on the cells of kind `A`. -/
def defA (a : ℝ) (t S : Ω → I → ℝ) (A : Ω → I → Prop) [∀ ω, DecidablePred (A ω)] : ℝ :=
  dsum fun ω i => if A ω i then a * t ω i - S ω i else 0

/-- Readings on the cells of neither kind. -/
def readB (t r : Ω → I → ℝ) (A C : Ω → I → Prop) [∀ ω, DecidablePred (A ω)]
    [∀ ω, DecidablePred (C ω)] : ℝ :=
  dsum fun ω i => if ¬A ω i ∧ ¬C ω i then r ω i * t ω i else 0

/-- Volume of the cells of kind `C`. -/
def volC (t : Ω → I → ℝ) (C : Ω → I → Prop) [∀ ω, DecidablePred (C ω)] : ℝ :=
  dsum fun ω i => if C ω i then t ω i else 0

/-- Total reading error. -/
def errR (t S r : Ω → I → ℝ) : ℝ := dsum fun ω i => |S ω i - r ω i * t ω i|

theorem low_singlets_le (ha : 0 < a) (he : 0 ≤ e) (ht : ∀ ω i, 0 ≤ t ω i) (hr : ∀ ω i, 0 ≤ r ω i)
    (hS : ∀ ω i, S ω i ≤ (a + e) * t ω i) :
    dsum (fun ω i => if r ω i ≤ a / 2 then S ω i else 0) ≤
      defA a t S A + 2 * errR t S r + readB t r A C + a / 2 * volC t C + e * dsum t := by
  unfold defA readB volC errR
  rw [← dsum_mul, ← dsum_mul, ← dsum_mul, ← dsum_add, ← dsum_add, ← dsum_add, ← dsum_add]
  refine dsum_mono fun ω i => ?_
  have h1 := ht ω i
  have h2 := mul_nonneg (hr ω i) h1
  have h3 := hS ω i
  have h4 := le_abs_self (S ω i - r ω i * t ω i)
  have h5 := neg_abs_le (S ω i - r ω i * t ω i)
  have h6 := mul_nonneg he h1
  have h7 := mul_nonneg ha.le h1
  by_cases hl : r ω i ≤ a / 2
  · have h8 := mul_le_mul_of_nonneg_right hl h1
    rw [ite_eq_left hl]
    split_ifs <;> first | nlinarith | (exfalso; tauto)
  · rw [ite_eq_right hl]
    split_ifs <;> nlinarith

theorem high_singlets_le (ha : 0 < a) (he : 0 ≤ e) (ht : ∀ ω i, 0 ≤ t ω i) (hr : ∀ ω i, 0 ≤ r ω i)
    (h0 : ∀ ω i, 0 ≤ S ω i) (hS : ∀ ω i, S ω i ≤ (a + e) * t ω i) :
    |dsum (fun ω i => if r ω i ≤ a / 2 then 0 else a * t ω i - S ω i)| ≤
      defA a t S A + 2 * readB t r A C + a * volC t C + 2 * e * dsum t := by
  rw [abs_le]
  constructor
  · have h1 : 0 ≤ dsum (fun ω i => if r ω i ≤ a / 2 then 0 else a * t ω i - S ω i) +
        (defA a t S A + 2 * readB t r A C + a * volC t C + 2 * e * dsum t) := by
      unfold defA readB volC
      rw [← dsum_mul, ← dsum_mul, ← dsum_mul, ← dsum_add, ← dsum_add, ← dsum_add, ← dsum_add]
      refine dsum_nonneg fun ω i => ?_
      have h1 := ht ω i
      have h2 := mul_nonneg (hr ω i) h1
      have h3 := hS ω i
      have h6 := mul_nonneg he h1
      have h7 := mul_nonneg ha.le h1
      by_cases hl : r ω i ≤ a / 2
      · rw [ite_eq_left hl]
        split_ifs <;> nlinarith
      · rw [ite_eq_right hl]
        split_ifs <;> nlinarith
    linarith
  · unfold defA readB volC
    rw [← dsum_mul, ← dsum_mul, ← dsum_mul, ← dsum_add, ← dsum_add, ← dsum_add]
    refine dsum_mono fun ω i => ?_
    have h1 := ht ω i
    have h2 := mul_nonneg (hr ω i) h1
    have h3 := hS ω i
    have h4 := h0 ω i
    have h6 := mul_nonneg he h1
    have h7 := mul_nonneg ha.le h1
    by_cases hl : r ω i ≤ a / 2
    · rw [ite_eq_left hl]
      split_ifs <;> nlinarith
    · have h8 := mul_le_mul_of_nonneg_right (not_le.mp hl).le h1
      rw [ite_eq_right hl]
      split_ifs <;> first | nlinarith | (exfalso; tauto)

theorem low_volume_le (he : 0 ≤ e) (ht : ∀ ω i, 0 ≤ t ω i)
    (hS : ∀ ω i, S ω i ≤ (a + e) * t ω i) :
    a / 2 * dsum (fun ω i => if r ω i ≤ a / 2 then t ω i else 0) ≤
      dsum (fun ω i => a * t ω i - S ω i) + errR t S r + e * dsum t := by
  unfold errR
  rw [← dsum_mul, ← dsum_mul, ← dsum_add, ← dsum_add]
  refine dsum_mono fun ω i => ?_
  have h1 := ht ω i
  have h3 := hS ω i
  have h4 := le_abs_self (S ω i - r ω i * t ω i)
  have h5 := abs_nonneg (S ω i - r ω i * t ω i)
  have h6 := mul_nonneg he h1
  by_cases hl : r ω i ≤ a / 2
  · have h8 := mul_le_mul_of_nonneg_right hl h1
    rw [ite_eq_left hl]
    nlinarith
  · rw [ite_eq_right hl]
    nlinarith

theorem large_volume_le (ha : 0 < a) (ht : ∀ ω i, 0 ≤ t ω i) (hr : ∀ ω i, 0 ≤ r ω i) :
    dsum (fun ω i => if A ω i then 0 else t ω i) ≤
      dsum (fun ω i => if r ω i ≤ a / 2 then t ω i else 0) + 2 / a * readB t r A C + volC t C := by
  unfold readB volC
  rw [← dsum_mul, ← dsum_add, ← dsum_add]
  refine dsum_mono fun ω i => ?_
  have h1 := ht ω i
  have h2 := mul_nonneg (hr ω i) h1
  have h3 : 0 ≤ 2 / a * (r ω i * t ω i) := by positivity
  by_cases hl : r ω i ≤ a / 2
  · rw [ite_eq_left hl]
    split_ifs <;> nlinarith
  · have h9 : t ω i ≤ 2 / a * (r ω i * t ω i) := by
      have h8 := mul_le_mul_of_nonneg_right (not_le.mp hl).le h1
      calc t ω i = 2 / a * (a / 2 * t ω i) := by field_simp
        _ ≤ _ := by gcongr
    rw [ite_eq_right hl]
    split_ifs <;> first | nlinarith | (exfalso; tauto)

end Count

end HubbardCoexistence.Phys.Split
