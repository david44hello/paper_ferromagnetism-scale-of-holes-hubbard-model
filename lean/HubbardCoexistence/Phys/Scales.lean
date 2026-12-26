-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HubbardCoexistence.Proofs

open scoped BigOperators

/-- Proposition 4.3 core: Choosing `ℓ = ⌈U^{1/(d+1)}⌉` bounds the localization-rotation error
`ℓ^{-2} + ℓ^{d-1}/U + ℓ^d/U^2 + 1/U` by `14 U^{-2/(d+1)}` for all `U ≥ 1`. -/
theorem sec_4_3_sparse_scale_opt (d : Dim) (U : ℝ) (hU : 1 ≤ U) :
    let ell : ℝ := ((Nat.ceil (U ^ ((1 : ℝ) / (d.toReal + 1))) : ℕ) : ℝ)
    1 ≤ ell ∧
    ell ^ (-(2 : ℝ)) + ell ^ (d.toReal - 1) / U + ell ^ d.toReal / U ^ 2 + 1 / U ≤
      14 * U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
  intro ell
  have hUpos : 0 < U := by linarith
  have hd_pos : 0 < d.toReal + 1 := by cases d <;> norm_num [Dim.toReal]
  have hx_ge1 : 1 ≤ U ^ ((1 : ℝ) / (d.toReal + 1)) := by
    exact Real.one_le_rpow hU (by positivity)
  have hx_pos : 0 < U ^ ((1 : ℝ) / (d.toReal + 1)) := by linarith
  have hx_le_ell : U ^ ((1 : ℝ) / (d.toReal + 1)) ≤ ell := Nat.le_ceil _
  have hell_ge1 : 1 ≤ ell := le_trans hx_ge1 hx_le_ell
  have hell_pos : 0 < ell := by linarith
  have hell_le_2x : ell ≤ 2 * U ^ ((1 : ℝ) / (d.toReal + 1)) := by
    have hlt : ell < U ^ ((1 : ℝ) / (d.toReal + 1)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  refine ⟨hell_ge1, ?_⟩
  have hterm1 : ell ^ (-(2 : ℝ)) ≤ U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
    calc ell ^ (-(2 : ℝ))
        ≤ (U ^ ((1 : ℝ) / (d.toReal + 1))) ^ (-(2 : ℝ)) := by
          exact Real.rpow_le_rpow_of_nonpos hx_pos hx_le_ell (by norm_num)
      _ = U ^ (((1 : ℝ) / (d.toReal + 1)) * (-(2 : ℝ))) := by
          rw [← Real.rpow_mul (le_of_lt hUpos)]
      _ = U ^ (-(2 : ℝ) / (d.toReal + 1)) := by ring_nf
  have hterm4 : 1 / U ≤ U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
    rw [one_div, ← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hU
    cases d <;> norm_num [Dim.toReal]
  have hterm2 : ell ^ (d.toReal - 1) / U ≤
      (2 : ℝ) ^ (d.toReal - 1) * U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
    have hd1_nonneg : 0 ≤ d.toReal - 1 := by cases d <;> norm_num [Dim.toReal]
    have hpow : ell ^ (d.toReal - 1) ≤ (2 * U ^ ((1 : ℝ) / (d.toReal + 1))) ^ (d.toReal - 1) :=
      Real.rpow_le_rpow (le_of_lt hell_pos) hell_le_2x hd1_nonneg
    calc ell ^ (d.toReal - 1) / U
        ≤ (2 * U ^ ((1 : ℝ) / (d.toReal + 1))) ^ (d.toReal - 1) / U :=
          div_le_div_of_nonneg_right hpow (le_of_lt hUpos)
      _ = (2 : ℝ) ^ (d.toReal - 1) *
            ((U ^ ((1 : ℝ) / (d.toReal + 1))) ^ (d.toReal - 1) * U ^ (-(1 : ℝ))) := by
          rw [Real.mul_rpow (by norm_num) (le_of_lt hx_pos), div_eq_mul_inv,
              ← Real.rpow_neg_one, mul_assoc]
      _ = (2 : ℝ) ^ (d.toReal - 1) * U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
          rw [← Real.rpow_mul (le_of_lt hUpos), ← Real.rpow_add hUpos]
          congr 2
          cases d <;> norm_num [Dim.toReal]
  have hterm3 : ell ^ d.toReal / U ^ 2 ≤
      (2 : ℝ) ^ d.toReal * U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
    have hd0_nonneg : 0 ≤ d.toReal := by cases d <;> norm_num [Dim.toReal]
    have hpow : ell ^ d.toReal ≤ (2 * U ^ ((1 : ℝ) / (d.toReal + 1))) ^ d.toReal :=
      Real.rpow_le_rpow (le_of_lt hell_pos) hell_le_2x hd0_nonneg
    have hU2_pos : 0 < U ^ 2 := by positivity
    calc ell ^ d.toReal / U ^ 2
        ≤ (2 * U ^ ((1 : ℝ) / (d.toReal + 1))) ^ d.toReal / U ^ 2 :=
          div_le_div_of_nonneg_right hpow (le_of_lt hU2_pos)
      _ = (2 : ℝ) ^ d.toReal *
            ((U ^ ((1 : ℝ) / (d.toReal + 1))) ^ d.toReal * U ^ (-(2 : ℝ))) := by
          rw [Real.mul_rpow (by norm_num) (le_of_lt hx_pos), div_eq_mul_inv]
          have hinv : (U ^ 2)⁻¹ = U ^ (-(2 : ℝ)) := by
            rw [Real.rpow_neg (le_of_lt hUpos), Real.rpow_two]
          rw [hinv, mul_assoc]
      _ = (2 : ℝ) ^ d.toReal * U ^ (((1 : ℝ) / (d.toReal + 1)) * d.toReal + -(2 : ℝ)) := by
          rw [← Real.rpow_mul (le_of_lt hUpos), ← Real.rpow_add hUpos]
      _ ≤ (2 : ℝ) ^ d.toReal * U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le hU
          cases d <;> norm_num [Dim.toReal]
  have hcoeff : 1 + (2 : ℝ) ^ (d.toReal - 1) + (2 : ℝ) ^ d.toReal + 1 ≤ 14 := by
    cases d <;> norm_num [Dim.toReal]
  have hrhs_pos : 0 ≤ U ^ (-(2 : ℝ) / (d.toReal + 1)) := by positivity
  calc ell ^ (-(2 : ℝ)) + ell ^ (d.toReal - 1) / U + ell ^ d.toReal / U ^ 2 + 1 / U
      ≤ U ^ (-(2 : ℝ) / (d.toReal + 1)) +
        (2 : ℝ) ^ (d.toReal - 1) * U ^ (-(2 : ℝ) / (d.toReal + 1)) +
        (2 : ℝ) ^ d.toReal * U ^ (-(2 : ℝ) / (d.toReal + 1)) +
        U ^ (-(2 : ℝ) / (d.toReal + 1)) := by linarith
    _ = (1 + (2 : ℝ) ^ (d.toReal - 1) + (2 : ℝ) ^ d.toReal + 1) *
          U ^ (-(2 : ℝ) / (d.toReal + 1)) := by ring
    _ ≤ 14 * U ^ (-(2 : ℝ) / (d.toReal + 1)) :=
        mul_le_mul_of_nonneg_right hcoeff hrhs_pos

/-- Helper: `polaronR d U` is strictly positive for `U > 0`, and `(polaronR d U)^(-2) = (4/U)^(2/(d+2))`. -/
lemma polaronR_pos (d : Dim) {U : ℝ} (hU : 0 < U) : 0 < polaronR d U := by
  unfold polaronR exchangeJ
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Helper: exact power identity `(polaronR d U)^(-2) = 4^(2/(d+2)) * U^(-2/(d+2))` for `U > 0`. -/
lemma polaronR_rpow_neg_two (d : Dim) {U : ℝ} (hU : 0 < U) :
    (polaronR d U) ^ (-(2 : ℝ)) =
      (4 : ℝ) ^ ((2 : ℝ) / (d.toReal + 2)) * U ^ (-(2 : ℝ) / (d.toReal + 2)) := by
  unfold polaronR exchangeJ
  rw [← Real.rpow_mul (by positivity)]
  have hexp : -(1 : ℝ) / (d.toReal + 2) * -(2 : ℝ) = (2 : ℝ) / (d.toReal + 2) := by ring
  rw [hexp, Real.div_rpow (by norm_num) (le_of_lt hU), div_eq_mul_inv,
      ← Real.rpow_neg (le_of_lt hU)]
  congr 2
  ring

/-- Helper: `exchangeJ U * (polaronR d U)^d = (polaronR d U)^(-2)` for `U > 0`. -/
lemma exchangeJ_mul_polaronR_pow_d (d : Dim) {U : ℝ} (hU : 0 < U) :
    exchangeJ U * (polaronR d U) ^ d.toReal = (polaronR d U) ^ (-(2 : ℝ)) := by
  have hJ_pos : 0 < exchangeJ U := by unfold exchangeJ; positivity
  unfold polaronR
  rw [← Real.rpow_mul (le_of_lt hJ_pos), ← Real.rpow_mul (le_of_lt hJ_pos)]
  conv_lhs => arg 1; rw [← Real.rpow_one (exchangeJ U)]
  rw [← Real.rpow_add hJ_pos]
  congr 1
  cases d <;> norm_num [Dim.toReal]

/-- Helper: `exchangeJ U * (polaronR d U)^(d + 2) = 1` for `U > 0`. -/
lemma exchangeJ_mul_polaronR_pow_d_add_two (d : Dim) {U : ℝ} (hU : 0 < U) :
    exchangeJ U * (polaronR d U) ^ (d.toReal + 2) = 1 := by
  have hJ_pos : 0 < exchangeJ U := by unfold exchangeJ; positivity
  unfold polaronR
  rw [← Real.rpow_mul (le_of_lt hJ_pos)]
  have hexp : -(1 : ℝ) / (d.toReal + 2) * (d.toReal + 2) = -(1 : ℝ) := by
    cases d <;> norm_num [Dim.toReal]
  rw [hexp, Real.rpow_neg_one]
  exact mul_inv_cancel₀ (ne_of_gt hJ_pos)

/-- Theorem 1.2 core: Error dominance `U^{-2/(d+1)} = o(R^{-2})` since `2/(d+1) > 2/(d+2)`. -/
theorem sec_5_error_dominance_over_R (d : Dim) (ε : ℝ) (hε : 0 < ε) :
    ∃ U₀ : ℝ, 1 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      U ^ (-(2 : ℝ) / (d.toReal + 1)) ≤ ε * (polaronR d U) ^ (-(2 : ℝ)) := by
  let α : ℝ := 2 / ((d.toReal + 1) * (d.toReal + 2))
  have hα_pos : 0 < α := by cases d <;> norm_num [α, Dim.toReal]
  let U₀ : ℝ := max 1 ((1 / ε) ^ (1 / α))
  refine ⟨U₀, le_max_left _ _, ?_⟩
  intro U hU
  have hU_ge1 : 1 ≤ U := le_trans (le_max_left _ _) hU
  have hU_pos : 0 < U := by linarith
  have hU_ge2 : (1 / ε) ^ (1 / α) ≤ U := le_trans (le_max_right _ _) hU
  have h4_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ ((2 : ℝ) / (d.toReal + 2)) := by
    apply Real.one_le_rpow (by norm_num)
    cases d <;> norm_num [Dim.toReal]
  have hpow_ge : 1 / ε ≤ U ^ α := by
    calc 1 / ε = ((1 / ε) ^ (1 / α)) ^ α := by
          rw [← Real.rpow_mul (by positivity)]
          have : (1 / α) * α = 1 := by field_simp
          rw [this, Real.rpow_one]
      _ ≤ U ^ α := Real.rpow_le_rpow (by positivity) hU_ge2 (le_of_lt hα_pos)
  have hneg_le : U ^ (-α) ≤ ε := by
    rw [Real.rpow_neg (le_of_lt hU_pos)]
    have hUα_pos : 0 < U ^ α := Real.rpow_pos_of_pos hU_pos α
    rw [inv_le_iff_one_le_mul₀ hUα_pos]
    have h1 := mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hε)
    have h2 : ε * (1 / ε) = 1 := by field_simp
    linarith
  rw [polaronR_rpow_neg_two d hU_pos]
  have hexp_split : -(2 : ℝ) / (d.toReal + 1) = -α + -(2 : ℝ) / (d.toReal + 2) := by
    cases d <;> norm_num [α, Dim.toReal]
  rw [hexp_split, Real.rpow_add hU_pos]
  calc U ^ (-α) * U ^ (-(2 : ℝ) / (d.toReal + 2))
      ≤ ε * U ^ (-(2 : ℝ) / (d.toReal + 2)) :=
        mul_le_mul_of_nonneg_right hneg_le (by positivity)
    _ ≤ ε * ((4 : ℝ) ^ ((2 : ℝ) / (d.toReal + 2)) * U ^ (-(2 : ℝ) / (d.toReal + 2))) := by
        have : U ^ (-(2 : ℝ) / (d.toReal + 2)) ≤
            (4 : ℝ) ^ ((2 : ℝ) / (d.toReal + 2)) * U ^ (-(2 : ℝ) / (d.toReal + 2)) :=
          le_mul_of_one_le_left (by positivity) h4_ge1
        exact mul_le_mul_of_nonneg_left this (le_of_lt hε)

end HubbardCoexistence.Proofs
