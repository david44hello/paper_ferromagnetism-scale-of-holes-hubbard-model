-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Bot
import Mathlib

/-! # Choosing one localized component -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Localize

open scoped BigOperators InnerProductSpace

variable {κ : Type*} [Fintype κ]

/-- Energy lost by a quadratic partition, bounded by a Schur test. -/
lemma sum_qf_localized_le {α : Type*} [Fintype α] (A B : κ → κ → ℝ) (P : κ → Prop)
    (f : α → κ → ℝ) (hf : ∀ s, ∑ a, f a s ^ 2 = 1) (w : ℝ)
    (hB : ∀ s t, P s → P t → |A s t| * ∑ a, (f a s - f a t) ^ 2 ≤ B s t) (hB0 : ∀ s t, 0 ≤ B s t)
    (hrow : ∀ s, ∑ t, B s t ≤ w) (hcol : ∀ t, ∑ s, B s t ≤ w)
    {ψ : κ → ℝ} (hψ : SuppOn P ψ) :
    ∑ a, qf A (fun s => f a s • ψ s) ≤ qf A ψ + w / 2 * nsq ψ := by
  rw [ims_identity A f hf ψ]
  have h1 : -(∑ s, ∑ t, A s t * (∑ a, (f a s - f a t) ^ 2) * ⟪ψ s, ψ t⟫_ℝ) ≤
      qf B (fun s => |ψ s|) := by
    unfold qf
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have hD : 0 ≤ ∑ a, (f a s - f a t) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hs : P s
    · by_cases ht : P t
      · refine (neg_le_abs _).trans ?_
        simp only [RCLike.inner_apply, conj_trivial]
        rw [abs_mul, abs_mul, abs_of_nonneg hD, abs_mul]
        exact mul_le_mul_of_nonneg_right (hB s t hs ht) (by positivity)
      · simp [hψ t ht]
    · simp [hψ s hs]
  have h2 : qf B (fun s => |ψ s|) ≤ w * nsq ψ := by
    refine (le_abs_self _).trans ((abs_qf_le_of_row_sum B (fun _ => w) _ ?_ ?_).trans ?_)
    · intro s; simpa only [abs_of_nonneg (hB0 _ _)] using hrow s
    · intro t; simpa only [abs_of_nonneg (hB0 _ _)] using hcol t
    · unfold nsq
      rw [Finset.mul_sum]
      simp
  linarith

lemma sum_nsq_localized {α : Type*} [Fintype α] (f : α → κ → ℝ) (hf : ∀ s, ∑ a, f a s ^ 2 = 1)
    (ψ : κ → ℝ) : ∑ a, nsq (fun s => f a s • ψ s) = nsq ψ := by
  unfold nsq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp_rw [norm_smul, mul_pow]
  rw [← Finset.sum_mul]
  simp [hf]

/-- Some component of a quadratic partition has a bottom close to the full one. -/
theorem exists_localized {α : Type*} [Fintype α] (A B : κ → κ → ℝ) (P : κ → Prop)
    (hP : ∃ s, P s) (f : α → κ → ℝ) (hf : ∀ s, ∑ a, f a s ^ 2 = 1) (w : ℝ)
    (hB : ∀ s t, P s → P t → |A s t| * ∑ a, (f a s - f a t) ^ 2 ≤ B s t) (hB0 : ∀ s t, 0 ≤ B s t)
    (hrow : ∀ s, ∑ t, B s t ≤ w) (hcol : ∀ t, ∑ s, B s t ≤ w)
    (Q : α → κ → Prop) (hQ : ∀ a s, P s → f a s ≠ 0 → Q a s) :
    ∃ a, (∃ s, P s ∧ f a s ≠ 0) ∧ bot A (fun s => P s ∧ Q a s) ≤ bot A P + w / 2 := by
  obtain ⟨ψ, hψ, hn, hmin⟩ := exists_minimizer A hP
  by_contra hcon
  push Not at hcon
  have hle := sum_qf_localized_le A B P f hf w hB hB0 hrow hcol hψ
  have hsum := sum_nsq_localized f hf ψ
  rw [hn] at hsum hle
  have hsupp : ∀ a, SuppOn (fun s => P s ∧ Q a s) (fun s => f a s • ψ s) := by
    intro a s hs
    by_cases hp : P s
    · by_cases h0 : f a s = 0
      · simp [h0]
      · exact absurd ⟨hp, hQ a s hp h0⟩ hs
    · simp [hψ s hp]
  have hpos : ∀ a, 0 < nsq (fun s => f a s • ψ s) → ∃ s, P s ∧ f a s ≠ 0 := by
    intro a ha
    by_contra hne
    push Not at hne
    refine ha.ne' (nsq_eq_zero.mpr (funext fun s => ?_))
    by_cases hp : P s
    · simp [hne s hp]
    · simp [hψ s hp]
  have hterm : ∀ a, (bot A P + w / 2) * nsq (fun s => f a s • ψ s) ≤ qf A (fun s => f a s • ψ s) := by
    intro a
    refine le_trans ?_ (bot_mul_nsq_le A _ (hsupp a))
    rcases (nsq_nonneg (fun s => f a s • ψ s)).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · exact mul_le_mul_of_nonneg_right (hcon a (hpos a h0)).le h0.le
  obtain ⟨a, ha⟩ : ∃ a, 0 < nsq (fun s => f a s • ψ s) := by
    by_contra hne
    push Not at hne
    have : ∑ a, nsq (fun s => f a s • ψ s) ≤ 0 := Finset.sum_nonpos fun a _ => hne a
    linarith
  have hlt : ∑ a, (bot A P + w / 2) * nsq (fun s => f a s • ψ s) <
      ∑ a, qf A (fun s => f a s • ψ s) := by
    refine Finset.sum_lt_sum (fun a _ => hterm a) ⟨a, Finset.mem_univ a, ?_⟩
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (hcon a (hpos a ha)) ha)
      (bot_mul_nsq_le A _ (hsupp a))
  rw [← Finset.mul_sum, hsum] at hlt
  linarith

end HubbardCoexistence.Phys.Localize
