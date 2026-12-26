-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Bot
import Mathlib

/-!
# Quadratic partitions for sets of marks

From one-site cutoffs `χ z x` with `∑_z χ z x ^ 2 = 1` we build multipliers `setMult χ T X` for a finite
set `X` of marks. Every site picks a centre independently, the site `x` picks `z` with probability
`χ z x ^ 2`, and `setMult χ T X ^ 2` is the probability that the marks in `X` pick exactly the
centres `T`.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Localize

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Amplitude of an assignment of centres to all sites. -/
def assignAmp (χ : V → V → ℝ) (f : V → V) : ℝ := ∏ v, χ (f v) v

/-- Multiplier of the mark set `X` for the set `T` of centres. -/
def setMult (χ : V → V → ℝ) (T X : Finset V) : ℝ :=
  Real.sqrt (∑ f : V → V, if X.image f = T then assignAmp χ f ^ 2 else 0)

lemma setMult_sq (χ : V → V → ℝ) (T X : Finset V) :
    setMult χ T X ^ 2 = ∑ f : V → V, if X.image f = T then assignAmp χ f ^ 2 else 0 :=
  Real.sq_sqrt (Finset.sum_nonneg fun f _ => by split_ifs <;> positivity)

lemma sum_assignAmp_sq {χ : V → V → ℝ} (h1 : ∀ x, ∑ z, χ z x ^ 2 = 1) :
    ∑ f, assignAmp χ f ^ 2 = 1 := by
  unfold assignAmp
  simp_rw [← Finset.prod_pow]
  have h := Finset.prod_univ_sum (fun _ : V => (Finset.univ : Finset V)) (fun v z => χ z v ^ 2)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp [h1]

lemma sum_setMult_sq {χ : V → V → ℝ} (h1 : ∀ x, ∑ z, χ z x ^ 2 = 1) (X : Finset V) :
    ∑ T, setMult χ T X ^ 2 = 1 := by
  simp_rw [setMult_sq]
  rw [Finset.sum_comm]
  simp [sum_assignAmp_sq h1]

lemma exists_of_setMult_ne_zero {χ : V → V → ℝ} {T X : Finset V} (h : setMult χ T X ≠ 0) :
    ∃ f : V → V, X.image f = T ∧ ∀ v, χ (f v) v ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply h
  unfold setMult
  rw [Finset.sum_eq_zero, Real.sqrt_zero]
  intro f _
  split_ifs with hf
  · obtain ⟨v, hv⟩ := hcon f hf
    have : assignAmp χ f = 0 := Finset.prod_eq_zero (Finset.mem_univ v) hv
    simp [this]
  · rfl

lemma card_le_of_setMult_ne_zero {χ : V → V → ℝ} {T X : Finset V} (h : setMult χ T X ≠ 0) :
    T.card ≤ X.card := by
  obtain ⟨f, rfl, _⟩ := exists_of_setMult_ne_zero h
  exact Finset.card_image_le

lemma center_of_setMult_ne_zero {χ : V → V → ℝ} {T X : Finset V} (h : setMult χ T X ≠ 0)
    {x : V} (hx : x ∈ X) : ∃ z ∈ T, χ z x ≠ 0 := by
  obtain ⟨f, rfl, hf⟩ := exists_of_setMult_ne_zero h
  exact ⟨f x, Finset.mem_image_of_mem f hx, hf x⟩

/-- Exchange the value at `x` with an independent spare value. -/
def spareSwap (x : V) : (V → V) × V ≃ (V → V) × V where
  toFun p := (Function.update p.1 x p.2, p.1 x)
  invFun p := (Function.update p.1 x p.2, p.1 x)
  left_inv p := by simp
  right_inv p := by simp

lemma assignAmp_update (χ : V → V → ℝ) (f : V → V) (x z : V) :
    assignAmp χ (Function.update f x z) * χ (f x) x = assignAmp χ f * χ z x := by
  unfold assignAmp
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase Finset.univ (fun v => χ (f v) v) (Finset.mem_univ x)]
  have : ∏ v ∈ Finset.univ.erase x, χ (Function.update f x z v) v =
      ∏ v ∈ Finset.univ.erase x, χ (f v) v := by
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  rw [this, Function.update_self]
  ring

/-- The mark at `x` can use a spare independent choice of centre. -/
lemma setMult_insert_sq {χ : V → V → ℝ} (h1 : ∀ x, ∑ z, χ z x ^ 2 = 1) (T X : Finset V) {x : V}
    (hx : x ∉ X) :
    setMult χ T (insert x X) ^ 2 =
      ∑ p : (V → V) × V, (if insert p.2 (X.image p.1) = T then assignAmp χ p.1 * χ p.2 x else 0) ^ 2 := by
  rw [setMult_sq, ← (spareSwap x).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  have himg : ∀ z, X.image (Function.update f x z) = X.image f := fun z =>
    Finset.image_congr fun v hv => Function.update_of_ne (fun h : v = x => hx (h ▸ hv)) _ _
  simp only [spareSwap, Equiv.coe_fn_mk, himg, assignAmp_update, Finset.image_insert]
  split_ifs with h
  · simp_rw [mul_pow]
    rw [← Finset.mul_sum, h1, mul_one]
  · simp

lemma sq_sqrt_sub_sqrt_le {α : Type*} [Fintype α] (a b : α → ℝ) :
    (Real.sqrt (∑ i, a i ^ 2) - Real.sqrt (∑ i, b i ^ 2)) ^ 2 ≤ ∑ i, (a i - b i) ^ 2 := by
  have h := abs_norm_sub_norm_le (WithLp.toLp 2 a : EuclideanSpace ℝ α) (WithLp.toLp 2 b)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h2
  simpa [Real.norm_eq_abs, sq_abs] using h2

/-- Moving one mark changes the multipliers by no more than the one-site cutoffs. -/
theorem setMult_move {χ : V → V → ℝ} (h1 : ∀ x, ∑ z, χ z x ^ 2 = 1) (X : Finset V) {x y : V}
    (hx : x ∉ X) (hy : y ∉ X) :
    ∑ T, (setMult χ T (insert x X) - setMult χ T (insert y X)) ^ 2 ≤ ∑ z, (χ z x - χ z y) ^ 2 := by
  have hnn : ∀ T Y, 0 ≤ setMult χ T Y := fun T Y => Real.sqrt_nonneg _
  have key : ∀ T, (setMult χ T (insert x X) - setMult χ T (insert y X)) ^ 2 ≤
      ∑ p : (V → V) × V, (if insert p.2 (X.image p.1) = T
        then (assignAmp χ p.1 * (χ p.2 x - χ p.2 y)) ^ 2 else 0) := by
    intro T
    rw [← Real.sqrt_sq (hnn T (insert x X)), ← Real.sqrt_sq (hnn T (insert y X)),
      setMult_insert_sq h1 T X hx, setMult_insert_sq h1 T X hy]
    refine (sq_sqrt_sub_sqrt_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
    split_ifs
    · ring
    · simp
  refine (Finset.sum_le_sum fun T _ => key T).trans (le_of_eq ?_)
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_assignAmp_sq h1, one_mul]

end HubbardCoexistence.Phys.Localize
