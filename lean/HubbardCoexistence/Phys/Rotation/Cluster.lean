-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Rotation.Taylor
import Mathlib.Tactic

/-!
# Nested commutators of sums of local terms

If terms at positions that do not touch commute, a nested commutator of sums is a sum over connected
clusters, so its norm grows linearly in the number of positions.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Rot

open scoped BigOperators

variable {A : Type*} [NormedRing A] {β : Type*}

lemma norm_cm_le (X Y : A) : ‖cm X Y‖ ≤ 2 * (‖X‖ * ‖Y‖) := by
  unfold cm
  calc ‖X * Y - Y * X‖ ≤ ‖X * Y‖ + ‖Y * X‖ := norm_sub_le _ _
    _ ≤ ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

lemma cm_sum_left {R : Type*} [Ring R] (B : Finset β) (f : β → R) (Y : R) :
    cm (∑ i ∈ B, f i) Y = ∑ i ∈ B, cm (f i) Y := by
  simp only [cm, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

lemma cm_sum_right {R : Type*} [Ring R] (B : Finset β) (X : R) (f : β → R) :
    cm X (∑ i ∈ B, f i) = ∑ i ∈ B, cm X (f i) := by
  simp only [cm, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

/-- A commutator of two sums only sees touching pairs. -/
lemma cm_sum_sum {R : Type*} [Ring R] (B : Finset β) (r : β → β → Prop) [DecidableRel r]
    (f g : β → R) (hfg : ∀ i j, ¬r i j → cm (f i) (g j) = 0) :
    cm (∑ i ∈ B, f i) (∑ j ∈ B, g j) = ∑ i ∈ B, ∑ j ∈ B with r i j, cm (f i) (g j) := by
  rw [cm_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cm_sum_right, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rfl
  · exact hfg i j h

/-- Extensive bound for a doubly nested commutator. -/
theorem norm_cm_cm_le (B : Finset β) (r : β → β → Prop) [DecidableRel r] {K : ℕ}
    (hK : ∀ i, (B.filter fun j => r i j).card ≤ K) (f g h : β → A) {n : ℝ} (hn : 0 ≤ n)
    (hf : ∀ i, ‖f i‖ ≤ n) (hg : ∀ i, ‖g i‖ ≤ n) (hh : ∀ i, ‖h i‖ ≤ n)
    (hgh : ∀ i j, ¬r i j → cm (g i) (h j) = 0)
    (hfg : ∀ i j, ¬r i j → cm (g i) (f j) = 0) (hfh : ∀ i j, ¬r i j → cm (h i) (f j) = 0) :
    ‖cm (∑ i ∈ B, f i) (cm (∑ i ∈ B, g i) (∑ i ∈ B, h i))‖ ≤ 8 * n ^ 3 * K ^ 2 * B.card := by
  classical
  have h4 : ∀ i j k, ‖cm (f k) (cm (g i) (h j))‖ ≤ 4 * n ^ 3 := by
    intro i j k
    have e1 := norm_cm_le (f k) (cm (g i) (h j))
    have e2 := norm_cm_le (g i) (h j)
    have e3 : ‖g i‖ * ‖h j‖ ≤ n * n := mul_le_mul (hg i) (hh j) (norm_nonneg _) hn
    have e4 : ‖f k‖ * ‖cm (g i) (h j)‖ ≤ n * (2 * (n * n)) :=
      mul_le_mul (hf k) (e2.trans (by linarith)) (norm_nonneg _) hn
    calc _ ≤ _ := e1
      _ ≤ 2 * (n * (2 * (n * n))) := by linarith
      _ = _ := by ring
  have hz : ∀ i j k, ¬(r i k ∨ r j k) → cm (f k) (cm (g i) (h j)) = 0 := by
    intro i j k hk
    rw [not_or] at hk
    have a1 : g i * f k = f k * g i := sub_eq_zero.mp (hfg i k hk.1)
    have a2 : h j * f k = f k * h j := sub_eq_zero.mp (hfh j k hk.2)
    have a3 : f k * (g i * h j) = (g i * h j) * f k := by
      rw [← mul_assoc, ← a1, mul_assoc, ← a2, mul_assoc]
    have a4 : f k * (h j * g i) = (h j * g i) * f k := by
      rw [← mul_assoc, ← a2, mul_assoc, ← a1, mul_assoc]
    simp only [cm, mul_sub, sub_mul, a3, a4, sub_self]
  rw [cm_sum_sum B r g h hgh, cm_sum_right]
  have step : ∀ i ∈ B, ‖cm (∑ k ∈ B, f k) (∑ j ∈ B with r i j, cm (g i) (h j))‖ ≤
      8 * n ^ 3 * K ^ 2 := by
    intro i _
    rw [cm_sum_right]
    have inner : ∀ j, ‖cm (∑ k ∈ B, f k) (cm (g i) (h j))‖ ≤ 8 * n ^ 3 * K := by
      intro j
      rw [cm_sum_left]
      have : ∑ k ∈ B, cm (f k) (cm (g i) (h j)) =
          ∑ k ∈ B with (r i k ∨ r j k), cm (f k) (cm (g i) (h j)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with hk
        · rfl
        · exact hz i j k hk
      rw [this]
      have hc : ((B.filter fun k => r i k ∨ r j k).card : ℝ) ≤ 2 * K := by
        rw [Finset.filter_or]
        have := (Finset.card_union_le (B.filter fun k => r i k) (B.filter fun k => r j k)).trans
          (add_le_add (hK i) (hK j))
        have h2 : (((B.filter fun k => r i k) ∪ (B.filter fun k => r j k)).card : ℝ) ≤
            ((K + K : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h2
        linarith
      calc _ ≤ ∑ k ∈ B with (r i k ∨ r j k), ‖cm (f k) (cm (g i) (h j))‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ B with (r i k ∨ r j k), 4 * n ^ 3 := Finset.sum_le_sum fun k _ => h4 i j k
        _ = ((B.filter fun k => r i k ∨ r j k).card : ℝ) * (4 * n ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * K) * (4 * n ^ 3) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring
    calc _ ≤ ∑ j ∈ B with r i j, ‖cm (∑ k ∈ B, f k) (cm (g i) (h j))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ B with r i j, 8 * n ^ 3 * K := Finset.sum_le_sum fun j _ => inner j
      _ = ((B.filter fun j => r i j).card : ℝ) * (8 * n ^ 3 * K) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ K * (8 * n ^ 3 * K) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hK i) (by positivity)
      _ = _ := by ring
  calc _ ≤ ∑ i ∈ B, ‖cm (∑ k ∈ B, f k) (∑ j ∈ B with r i j, cm (g i) (h j))‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ B, 8 * n ^ 3 * K ^ 2 := Finset.sum_le_sum step
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end HubbardCoexistence.Phys.Rot
