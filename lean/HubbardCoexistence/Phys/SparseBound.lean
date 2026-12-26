-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.TheoremTwo
import HubbardCoexistence.Phys.Scales
import Mathlib

/-!
# The energy bound per hole (Proposition 4.3)

`localized_bounds` at the length scale `⌈U^(1/(d+1))⌉`, where its three errors are of the same order.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open HubbardCoexistence.Proofs

namespace SparseBound

/-- The scale `n = ⌈U^(1/(d+1))⌉` balances the errors of `localized_bounds`. -/
lemma exists_scale (d : Dim) {U : ℝ} (hU : 1 ≤ U) : ∃ n : ℕ, 1 ≤ n ∧
    ((n : ℝ) ^ 2)⁻¹ + (n : ℝ) ^ (d.toNat - 1) / U + (n : ℝ) ^ d.toNat / U ^ 2 + 1 / U ≤
      14 * U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
  obtain ⟨hell, hopt⟩ := sec_4_3_sparse_scale_opt d U hU
  set n : ℕ := Nat.ceil (U ^ ((1 : ℝ) / (d.toReal + 1)))
  have hn1 : 1 ≤ n := by exact_mod_cast hell
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have e1 : (n : ℝ) ^ (-(2 : ℝ)) = ((n : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hnpos.le]; norm_num
  have e2 : (n : ℝ) ^ (d.toReal - 1) = (n : ℝ) ^ (d.toNat - 1) := by
    rw [← Real.rpow_natCast]; congr 1; cases d <;> norm_num [Dim.toReal, Dim.toNat]
  have e3 : (n : ℝ) ^ d.toReal = (n : ℝ) ^ d.toNat := by
    rw [← Real.rpow_natCast]; congr 1; cases d <;> norm_num [Dim.toReal, Dim.toNat]
  rw [e1, e2, e3] at hopt
  exact ⟨n, hn1, hopt⟩

end SparseBound

/-- Lower bound for the tagged energy and upper bound for the physical energy, with an error proportional
to the number of holes. -/
theorem sparse_bound (d : Dim) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ), IsEvenTorusSize L → U₀ ≤ U → 1 ≤ h → h ≤ torusSites d L →
      U * h / 2 + torusF d L U h - torusF d L U 0 - C * h * U ^ (-(2 : ℝ) / (d.toReal + 1)) ≤
          eTag (torusGraph d.toNat L) U h - eFree (torusGraph d.toNat L) U ∧
        torusE d L U h - torusE d L U 0 ≤
          U * h / 2 + torusF d L U h - torusF d L U 0 + C * h * U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
  obtain ⟨U₀, C, hU₀, hC, hloc⟩ := localized_bounds d
  refine ⟨U₀, C * 14, one_pos.trans_le hU₀, by positivity, fun L _ U h hL hU hh1 hhN => ?_⟩
  have hU1 : 1 ≤ U := hU₀.trans hU
  obtain ⟨n, hn1, hopt⟩ := SparseBound.exists_scale d hU1
  obtain ⟨hlo, hhi⟩ := hloc L U h n hL hU hh1 hhN hn1
  rw [torusE_eq, torusE_eq, torusF_eq d L hL U h hhN, torusF_eq d L hL U 0 (Nat.zero_le _), Nat.sub_zero]
  have hCh : 0 ≤ C * h := by positivity
  have herr := mul_le_mul_of_nonneg_left hopt hCh
  have hhU : 0 ≤ C * h * (1 / U) := by positivity
  constructor
  · refine le_trans ?_ hlo
    linarith
  · refine hhi.trans ?_
    rw [div_eq_mul_one_div (h : ℝ) U]
    linarith

end HubbardCoexistence.Phys
