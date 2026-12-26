-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Winding.Background
import Mathlib

/-!
# Weighted Schur test along an injective change of variables, and the six interaction terms
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Wind

open scoped BigOperators

/-- Weighted Schur test. The term with label `l` at `x` couples `x` to the source `src x l`; the map
`(x, l) ↦ (src x l, lab x l)` is injective where the term does not vanish. -/
theorem schur {X L L' : Type*} [Fintype X] [Fintype L] [Fintype L'] (Ψ w : X → ℝ) (P : X → L → Prop)
    [∀ x l, Decidable (P x l)] (W t : X → L → ℝ) (src : X → L → X) (lab : X → L → L')
    (r : X → L' → ℝ) (d₁ d₂ : X → ℝ) (hW : ∀ x l, 0 ≤ W x l) (ht : ∀ x l, P x l → 0 < t x l)
    (h1 : ∀ x, Ψ x ≠ 0 → ∑ l, (if P x l then W x l * t x l else 0) ≤ d₁ x * w x)
    (h2 : ∀ x l, P x l → Ψ x ≠ 0 → Ψ (src x l) ≠ 0 → W x l / (4 * t x l) ≤ r (src x l) (lab x l))
    (hr : ∀ x l, 0 ≤ r x l)
    (h3 : ∀ x, Ψ x ≠ 0 → ∑ l, r x l ≤ d₂ x * w x)
    (inj : ∀ x l x' l', P x l → P x' l' → Ψ x ≠ 0 → Ψ x' ≠ 0 → Ψ (src x l) ≠ 0 →
      src x l = src x' l' → lab x l = lab x' l' → x = x' ∧ l = l') :
    ∑ x, ∑ l, (if P x l then W x l * (|Ψ x| * |Ψ (src x l)|) else 0) ≤
      ∑ x, (d₁ x + d₂ x) * (w x * Ψ x ^ 2) := by
  classical
  let F : X × L → ℝ := fun q => if P q.1 q.2 ∧ Ψ q.1 ≠ 0 ∧ Ψ (src q.1 q.2) ≠ 0 then
    W q.1 q.2 / (4 * t q.1 q.2) * Ψ (src q.1 q.2) ^ 2 else 0
  have hF : ∀ q, F q ≠ 0 → P q.1 q.2 ∧ Ψ q.1 ≠ 0 ∧ Ψ (src q.1 q.2) ≠ 0 := by
    intro q hq; by_contra h; exact hq (if_neg h)
  have step1 : ∀ x l, (if P x l then W x l * (|Ψ x| * |Ψ (src x l)|) else 0) ≤
      (if P x l then W x l * t x l else 0) * Ψ x ^ 2 + F (x, l) := by
    intro x l
    by_cases hP : P x l
    · rw [if_pos hP, if_pos hP]
      have h0 := hW x l
      have hF0 : 0 ≤ F (x, l) := by
        simp only [F]; split_ifs
        · have := (ht x l hP).le; positivity
        · exact le_rfl
      by_cases h4 : Ψ x = 0
      · simp [h4, hF0]
      by_cases h5 : Ψ (src x l) = 0
      · have := (ht x l hP).le
        simp only [h5, abs_zero, mul_zero]
        positivity
      have h6 := ht x l hP
      simp only [F, hP, h4, h5, ne_eq, not_false_eq_true, and_self, if_true]
      have h7 : |Ψ x| * |Ψ (src x l)| ≤ t x l * Ψ x ^ 2 + Ψ (src x l) ^ 2 / (4 * t x l) := by
        rw [← sq_abs (Ψ x), ← sq_abs (Ψ (src x l))]
        have h8 : t x l * |Ψ x| ^ 2 + |Ψ (src x l)| ^ 2 / (4 * t x l) - |Ψ x| * |Ψ (src x l)| =
            (2 * t x l * |Ψ x| - |Ψ (src x l)|) ^ 2 / (4 * t x l) := by
          field_simp; ring
        have h9 : 0 ≤ (2 * t x l * |Ψ x| - |Ψ (src x l)|) ^ 2 / (4 * t x l) := by positivity
        linarith
      calc _ ≤ W x l * (t x l * Ψ x ^ 2 + Ψ (src x l) ^ 2 / (4 * t x l)) :=
            mul_le_mul_of_nonneg_left h7 h0
        _ = _ := by ring
    · rw [if_neg hP, if_neg hP]
      simp [F, hP]
  have step2 : ∑ x, ∑ l, F (x, l) ≤ ∑ x, ∑ l, r x l * Ψ x ^ 2 := by
    rw [← Fintype.sum_prod_type, ← Fintype.sum_prod_type (f := fun q : X × L' => r q.1 q.2 * Ψ q.1 ^ 2)]
    refine sum_le_sum_inj (fun q => (src q.1 q.2, lab q.1 q.2)) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · rintro ⟨x, l⟩ _ hq ⟨x', l'⟩ _ hq' e
      obtain ⟨a1, a2, a3⟩ := hF _ hq
      obtain ⟨b1, b2, b3⟩ := hF _ hq'
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain ⟨f1, f2⟩ := inj x l x' l' a1 b1 a2 b2 a3 e1 e2
      rw [f1, f2]
    · rintro ⟨x, l⟩ _ hq
      obtain ⟨a1, a2, a3⟩ := hF _ hq
      simp only [F, a1, a2, a3, ne_eq, not_false_eq_true, and_self, if_true]
      exact mul_le_mul_of_nonneg_right (h2 x l a1 a2 a3) (sq_nonneg _)
    · rintro ⟨x, l⟩ _
      exact mul_nonneg (hr x l) (sq_nonneg _)
  calc _ ≤ ∑ x, ∑ l, ((if P x l then W x l * t x l else 0) * Ψ x ^ 2 + F (x, l)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun l _ => step1 x l
    _ = ∑ x, (∑ l, (if P x l then W x l * t x l else 0)) * Ψ x ^ 2 + ∑ x, ∑ l, F (x, l) := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ ∑ x, (∑ l, (if P x l then W x l * t x l else 0)) * Ψ x ^ 2 + ∑ x, (∑ l, r x l) * Ψ x ^ 2 := by
        simp_rw [Finset.sum_mul] at step2 ⊢; linarith
    _ ≤ _ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases h4 : Ψ x = 0
        · simp [h4]
        have h5 := h1 x h4
        have h6 := h3 x h4
        have h7 := sq_nonneg (Ψ x)
        nlinarith [mul_le_mul_of_nonneg_right h5 h7, mul_le_mul_of_nonneg_right h6 h7]

end HubbardCoexistence.Phys.Wind
