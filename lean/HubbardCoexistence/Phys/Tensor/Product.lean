-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Bot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bottoms of matrices of the form `A₁ ⊗ 1 + 1 ⊗ A₂`

Pairs of configurations are embedded in a larger configuration type by an injective map `j`.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Tensor

open scoped BigOperators InnerProductSpace

variable {κ κ₁ κ₂ : Type*} [Fintype κ] [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂]

/-- Matrix elements of `A₁ ⊗ 1 + 1 ⊗ A₂`. -/
def prodMat (A₁ : κ₁ → κ₁ → ℝ) (A₂ : κ₂ → κ₂ → ℝ) (a' : κ₁) (b' : κ₂) (a : κ₁) (b : κ₂) : ℝ :=
  (if b' = b then A₁ a' a else 0) + (if a' = a then A₂ b' b else 0)

omit [DecidableEq κ₁] [DecidableEq κ₂] in
lemma sum_join {j : κ₁ → κ₂ → κ} (hj : ∀ a b a' b', j a b = j a' b' → a = a' ∧ b = b')
    {F : κ → ℝ} (hF : ∀ s, (∀ a b, j a b ≠ s) → F s = 0) :
    ∑ s, F s = ∑ a, ∑ b, F (j a b) := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun q : κ₁ × κ₂ => j q.1 q.2) ?_ _ _ ?_ fun _ => rfl
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    obtain ⟨rfl, rfl⟩ := hj _ _ _ _ h
    rfl
  · intro s hs
    exact hF s fun a b h => hs ⟨(a, b), h⟩

omit [DecidableEq κ₁] [DecidableEq κ₂] in
lemma nsq_join {j : κ₁ → κ₂ → κ} (hj : ∀ a b a' b', j a b = j a' b' → a = a' ∧ b = b')
    {ψ : κ → ℝ} (hψ : ∀ s, (∀ a b, j a b ≠ s) → ψ s = 0) :
    nsq ψ = ∑ a, nsq fun b => ψ (j a b) := by
  unfold nsq
  exact sum_join hj fun s hs => by simp [hψ s hs]

lemma qf_join {j : κ₁ → κ₂ → κ} (hj : ∀ a b a' b', j a b = j a' b' → a = a' ∧ b = b')
    {ψ : κ → ℝ} (hψ : ∀ s, (∀ a b, j a b ≠ s) → ψ s = 0) {A : κ → κ → ℝ} {A₁ : κ₁ → κ₁ → ℝ}
    {A₂ : κ₂ → κ₂ → ℝ}
    (hA : ∀ a' b' a b, ψ (j a' b') ≠ 0 → ψ (j a b) ≠ 0 →
      A (j a' b') (j a b) = prodMat A₁ A₂ a' b' a b) :
    qf A ψ = ∑ b, qf A₁ (fun a => ψ (j a b)) + ∑ a, qf A₂ (fun b => ψ (j a b)) := by
  have h1 : qf A ψ = ∑ a', ∑ b', ∑ a, ∑ b,
      prodMat A₁ A₂ a' b' a b * ⟪ψ (j a' b'), ψ (j a b)⟫_ℝ := by
    unfold qf
    rw [sum_join hj fun s hs => by simp [hψ s hs]]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [sum_join hj fun s hs => by simp [hψ s hs]]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h' : ψ (j a' b') = 0
    · simp [h']
    by_cases h : ψ (j a b) = 0
    · simp [h]
    rw [hA a' b' a b h' h]
  rw [h1]
  unfold prodMat qf
  simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  congr 1
  · simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Lower bound: the other factor is a register. -/
theorem bot_add_bot_le (j : κ₁ → κ₂ → κ) (hj : ∀ a b a' b', j a b = j a' b' → a = a' ∧ b = b')
    {A : κ → κ → ℝ} {A₁ : κ₁ → κ₁ → ℝ} {A₂ : κ₂ → κ₂ → ℝ}
    {P : κ → Prop} {P₁ : κ₁ → Prop} {P₂ : κ₂ → Prop} (hP : ∃ s, P s)
    (hA : ∀ a' b' a b, P₁ a' → P₂ b' → P₁ a → P₂ b →
      A (j a' b') (j a b) = prodMat A₁ A₂ a' b' a b)
    (hdec : ∀ s, P s → ∃ a b, j a b = s ∧ P₁ a ∧ P₂ b) :
    bot A₁ P₁ + bot A₂ P₂ ≤ bot A P := by
  refine le_bot hP fun ψ h1 h2 => ?_
  have h0 : ∀ s, (∀ a b, j a b ≠ s) → ψ s = 0 := fun s hs => h1 s fun h => by
    obtain ⟨a, b, h, -⟩ := hdec s h
    exact hs a b h
  have hP₁ : ∀ a b, ¬P₁ a → ψ (j a b) = 0 := fun a b ha => h1 _ fun h => by
    obtain ⟨a', b', h, ha', -⟩ := hdec _ h
    exact ha ((hj _ _ _ _ h).1 ▸ ha')
  have hP₂ : ∀ a b, ¬P₂ b → ψ (j a b) = 0 := fun a b hb => h1 _ fun h => by
    obtain ⟨a', b', h, -, hb'⟩ := hdec _ h
    exact hb ((hj _ _ _ _ h).2 ▸ hb')
  have hsq : ∀ a b, ψ (j a b) ≠ 0 → P₁ a ∧ P₂ b := fun a b h =>
    ⟨by_contra fun ha => h (hP₁ a b ha), by_contra fun hb => h (hP₂ a b hb)⟩
  rw [qf_join hj h0 (A₁ := A₁) (A₂ := A₂) fun a' b' a b h' h =>
    hA a' b' a b (hsq _ _ h').1 (hsq _ _ h').2 (hsq _ _ h).1 (hsq _ _ h).2]
  have n2 : ∑ a, nsq (fun b => ψ (j a b)) = 1 := by rw [← nsq_join hj h0, h2]
  have n1 : ∑ b, nsq (fun a => ψ (j a b)) = 1 := by
    rw [← n2]; unfold nsq; exact Finset.sum_comm
  have e1 : bot A₁ P₁ ≤ ∑ b, qf A₁ (fun a => ψ (j a b)) := by
    rw [← mul_one (bot A₁ P₁), ← n1, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => bot_mul_nsq_le_real A₁ P₁ fun a ha => hP₁ a b ha
  have e2 : bot A₂ P₂ ≤ ∑ a, qf A₂ (fun b => ψ (j a b)) := by
    rw [← mul_one (bot A₂ P₂), ← n2, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => bot_mul_nsq_le_real A₂ P₂ fun b hb => hP₂ a b hb
  exact add_le_add e1 e2

/-- Upper bound: product of two minimizers. -/
theorem bot_le_bot_add (j : κ₁ → κ₂ → κ) (hj : ∀ a b a' b', j a b = j a' b' → a = a' ∧ b = b')
    {A B : κ → κ → ℝ} {A₁ : κ₁ → κ₁ → ℝ} {A₂ : κ₂ → κ₂ → ℝ}
    {P : κ → Prop} {P₁ : κ₁ → Prop} {P₂ : κ₂ → Prop} (h₁ : ∃ a, P₁ a) (h₂ : ∃ b, P₂ b)
    (hAB : ∀ ψ : κ → ℝ, qf A ψ ≤ qf B ψ)
    (hB : ∀ a' b' a b, P₁ a' → P₂ b' → P₁ a → P₂ b →
      B (j a' b') (j a b) = prodMat A₁ A₂ a' b' a b)
    (hP : ∀ a b, P₁ a → P₂ b → P (j a b)) :
    bot A P ≤ bot A₁ P₁ + bot A₂ P₂ := by
  obtain ⟨φ₁, s₁, n₁, q₁⟩ := exists_minimizer A₁ h₁
  obtain ⟨φ₂, s₂, n₂, q₂⟩ := exists_minimizer A₂ h₂
  have hinj : Function.Injective fun q : κ₁ × κ₂ => j q.1 q.2 := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    obtain ⟨rfl, rfl⟩ := hj _ _ _ _ h
    rfl
  let ψ : κ → ℝ := Function.extend (fun q : κ₁ × κ₂ => j q.1 q.2) (fun q => φ₁ q.1 * φ₂ q.2) 0
  have hψ : ∀ a b, ψ (j a b) = φ₁ a * φ₂ b := fun a b =>
    hinj.extend_apply (fun q => φ₁ q.1 * φ₂ q.2) 0 (a, b)
  have h0 : ∀ s, (∀ a b, j a b ≠ s) → ψ s = 0 := fun s hs =>
    Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hs q.1 q.2 hq
  have hsq : ∀ a b, ψ (j a b) ≠ 0 → P₁ a ∧ P₂ b := by
    intro a b h
    rw [hψ] at h
    exact ⟨by_contra fun ha => h (by simp [s₁ a ha]), by_contra fun hb => h (by simp [s₂ b hb])⟩
  have hsupp : SuppOn P ψ := by
    intro s hs
    by_contra hne
    have : ∃ a b, j a b = s := by
      by_contra hno
      push Not at hno
      exact hne (h0 s hno)
    obtain ⟨a, b, rfl⟩ := this
    obtain ⟨ha, hb⟩ := hsq a b hne
    exact hs (hP a b ha hb)
  have c1 : ∀ b, (fun a => ψ (j a b)) = fun a => φ₂ b • φ₁ a := fun b => by
    funext a; rw [hψ, smul_eq_mul, mul_comm]
  have c2 : ∀ a, (fun b => ψ (j a b)) = fun b => φ₁ a • φ₂ b := fun a => by
    funext b; rw [hψ, smul_eq_mul]
  have e1 : ∑ a, φ₁ a ^ 2 = 1 := by rw [← n₁]; simp [nsq]
  have e2 : ∑ b, φ₂ b ^ 2 = 1 := by rw [← n₂]; simp [nsq]
  have hn : nsq ψ = 1 := by
    rw [nsq_join hj h0]
    simp_rw [c2, nsq_smul, n₂, mul_one, e1]
  have hq : qf B ψ = bot A₁ P₁ + bot A₂ P₂ := by
    rw [qf_join hj h0 (A₁ := A₁) (A₂ := A₂) fun a' b' a b h' h =>
      hB a' b' a b (hsq _ _ h').1 (hsq _ _ h').2 (hsq _ _ h).1 (hsq _ _ h).2]
    simp_rw [c1, c2, qf_smul, q₁, q₂, ← Finset.sum_mul, e1, e2, one_mul]
  refine bot_le_of_trial hsupp (by rw [hn]; exact one_pos) ?_
  rw [hn, mul_one, ← hq]
  exact hAB ψ

end HubbardCoexistence.Phys.Tensor
