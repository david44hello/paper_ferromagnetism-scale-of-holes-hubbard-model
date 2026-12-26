-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Exclusion.Routes
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib

/-!
# Spin configurations and three spins one half

Among three sites two carry the same spin, so two transpositions sharing a site cannot both act as
minus the identity.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Exclusion

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H]

/-- Square-summable functions of the spin configuration. -/
abbrev SpinFn (V H : Type*) [Fintype V] [DecidableEq V] [NormedAddCommGroup H] : Type _ :=
  PiLp 2 (fun _ : V → Fin 2 => H)

lemma sum_comp_perm (σ : Equiv.Perm V) (G : (V → Fin 2) → ℝ) :
    ∑ τ : V → Fin 2, G (τ ∘ σ) = ∑ τ, G τ :=
  Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl (Fin 2))) G

/-- Site permutations act on spin configurations. -/
def spinAct (V H : Type*) [Fintype V] [DecidableEq V] [NormedAddCommGroup H] :
    PermAct V (SpinFn V H) where
  act σ φ := WithLp.toLp 2 fun τ => φ (τ ∘ σ)
  act_one φ := by ext τ; simp
  act_mul σ ρ φ := by ext τ; simp [Function.comp_assoc]
  act_sub σ φ χ := by ext τ; simp
  norm_act σ φ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact sum_comp_perm σ fun τ => ‖φ τ‖ ^ 2

omit [Fintype V] in
lemma swap_comp_eq {o w : V} {τ : V → Fin 2} (h : τ o = τ w) : τ ∘ Equiv.swap o w = τ := by
  funext v
  simp only [Function.comp_apply]
  by_cases h1 : v = o
  · subst h1; simp [h]
  · by_cases h2 : v = w
    · subst h2; simp [h]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

variable [NormedSpace ℝ H]

/-- Three spins one half: `‖φ‖²` is controlled by two symmetric combinations sharing a site. -/
theorem three_spin_bound {o w w' : V} (_h1 : o ≠ w) (h2 : o ≠ w') (h3 : w ≠ w')
    (φ : SpinFn V H) :
    ‖φ‖ ^ 2 ≤ 2 * ‖φ + (spinAct V H).act (Equiv.swap o w) φ‖ ^ 2 +
      2 * ‖φ + (spinAct V H).act (Equiv.swap o w') φ‖ ^ 2 := by
  set a : (V → Fin 2) → ℝ := fun τ => ‖φ τ + φ (τ ∘ Equiv.swap o w)‖ ^ 2 with ha
  set b : (V → Fin 2) → ℝ := fun τ => ‖φ τ + φ (τ ∘ Equiv.swap o w')‖ ^ 2 with hb
  have ea : ‖φ + (spinAct V H).act (Equiv.swap o w) φ‖ ^ 2 = ∑ τ, a τ := by
    rw [PiLp.norm_sq_eq_of_L2]; rfl
  have eb : ‖φ + (spinAct V H).act (Equiv.swap o w') φ‖ ^ 2 = ∑ τ, b τ := by
    rw [PiLp.norm_sq_eq_of_L2]; rfl
  have key : ∀ χ : H, ‖χ + χ‖ ^ 2 = 4 * ‖χ‖ ^ 2 := fun χ => by
    rw [← two_smul ℝ χ, norm_smul]; norm_num; ring
  have a0 : ∀ τ, 0 ≤ a τ := fun τ => by positivity
  have b0 : ∀ τ, 0 ≤ b τ := fun τ => by positivity
  have hpt : ∀ τ, ‖φ τ‖ ^ 2 ≤ 2 * a τ + (b τ + b (τ ∘ Equiv.swap o w)) := by
    intro τ
    by_cases e1 : τ o = τ w
    · have : a τ = 4 * ‖φ τ‖ ^ 2 := by simp only [ha, swap_comp_eq e1, key]
      nlinarith [a0 τ, b0 τ, b0 (τ ∘ Equiv.swap o w)]
    by_cases e2 : τ o = τ w'
    · have : b τ = 4 * ‖φ τ‖ ^ 2 := by simp only [hb, swap_comp_eq e2, key]
      nlinarith [a0 τ, b0 τ, b0 (τ ∘ Equiv.swap o w)]
    have e3 : τ w = τ w' := by omega
    set τ1 := τ ∘ Equiv.swap o w with hτ1
    have e4 : τ1 o = τ1 w' := by
      simp only [hτ1, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne h2.symm h3.symm, e3]
    have e5 : b τ1 = 4 * ‖φ τ1‖ ^ 2 := by simp only [hb, swap_comp_eq e4, key]
    have e6 : ‖φ τ‖ ≤ ‖φ τ + φ τ1‖ + ‖φ τ1‖ := by
      simpa using norm_sub_le (φ τ + φ τ1) (φ τ1)
    have e7 : a τ = ‖φ τ + φ τ1‖ ^ 2 := rfl
    nlinarith [b0 τ, sq_nonneg (‖φ τ + φ τ1‖ - ‖φ τ1‖), norm_nonneg (φ τ), norm_nonneg (φ τ1),
      norm_nonneg (φ τ + φ τ1), pow_le_pow_left₀ (norm_nonneg (φ τ)) e6 2]
  rw [ea, eb, PiLp.norm_sq_eq_of_L2]
  calc ∑ τ, ‖φ τ‖ ^ 2 ≤ ∑ τ, (2 * a τ + (b τ + b (τ ∘ Equiv.swap o w))) :=
        Finset.sum_le_sum fun τ _ => hpt τ
    _ = 2 * ∑ τ, a τ + 2 * ∑ τ, b τ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_comp_perm (Equiv.swap o w) b,
          Finset.mul_sum]
        ring

end HubbardCoexistence.Phys.Exclusion
