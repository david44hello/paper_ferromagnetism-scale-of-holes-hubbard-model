-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Exclusion
public import HubbardCoexistence.Phys.Tensor
public import HubbardCoexistence.Phys.Bridge
public import HubbardCoexistence.Phys.CubeTrial.Exterior
public import HubbardCoexistence.Phys.CubeTrial.Cubes
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Proposition 3.2: the polarized-cube trial states

The torus is split into the union of `h` disjoint cubes of side `t`, with `s / 3 ≤ t ≤ s`, and its
complement. The cubes carry a polarized state with one vacancy each in the first Dirichlet mode
(`CubeTrial.Cubes`), the complement carries a state without vacancies (`CubeTrial.Exterior`). -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

namespace CubeTrial

theorem dim_toReal (d : Dim) : d.toReal = (d.toNat : ℝ) := by
  cases d <;> norm_num [Dim.toReal, Dim.toNat]

/-- Room for `h` disjoint cubes of side comparable to `s`. -/
theorem exists_side {n L h s : ℕ} (hn : n ≠ 0) (h1 : 1 ≤ h) (hL : h ≤ L ^ n) (hs : 1 ≤ s)
    (hfit : (h : ℝ) ^ ((1 : ℝ) / n) * s ≤ L) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ s ∧ s ≤ 3 * t ∧ h ≤ (L / t) ^ n := by
  rcases hs.eq_or_lt with rfl | hs2
  · exact ⟨1, le_rfl, le_rfl, by norm_num, by simpa using hL⟩
  · have ht : 1 ≤ s / 2 := by omega
    refine ⟨s / 2, ht, by omega, by omega, ?_⟩
    set a : ℝ := (h : ℝ) ^ ((1 : ℝ) / n) with ha
    have ha1 : 1 ≤ a := Real.one_le_rpow (by exact_mod_cast h1) (by positivity)
    have hah : a ^ n = h := by
      rw [ha, one_div]
      exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg h) hn
    have hlt : (L : ℝ) < (s / 2 : ℕ) * ((L / (s / 2) : ℕ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ L ht
    have ht' : (1 : ℝ) ≤ (s / 2 : ℕ) := by exact_mod_cast ht
    have hts : 2 * ((s / 2 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.mul_div_le s 2
    have hq : a ≤ (L / (s / 2) : ℕ) := by
      have h3 : ((s / 2 : ℕ) : ℝ) * (2 * a) < (s / 2 : ℕ) * ((L / (s / 2) : ℕ) + 1) := by
        have := mul_le_mul_of_nonneg_left hts (zero_le_one.trans ha1)
        linarith
      have h4 := lt_of_mul_lt_mul_left h3 (zero_le_one.trans ht')
      linarith
    have h5 : (h : ℝ) ≤ ((L / (s / 2) : ℕ) : ℝ) ^ n := by
      rw [← hah]
      exact pow_le_pow_left₀ (zero_le_one.trans ha1) hq n
    exact_mod_cast h5

/-- Corners of `h` disjoint cubes of side `t`. -/
theorem exists_corners {n L h t : ℕ} (hh : h ≤ (L / t) ^ n) :
    ∃ c : Fin h → Fin n → ℕ, Function.Injective c ∧ ∀ i j, c i j * t + t ≤ L := by
  obtain ⟨e⟩ : Nonempty (Fin h ↪ (Fin n → Fin (L / t))) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hh)
  refine ⟨fun i j => (e i j).val, ?_, ?_⟩
  · intro i i' hi
    exact e.injective (funext fun j => Fin.ext (congrFun hi j))
  · intro i j
    calc (e i j).val * t + t = ((e i j).val + 1) * t := by ring
      _ ≤ L / t * t := Nat.mul_le_mul_right t (e i j).isLt
      _ ≤ L := Nat.div_mul_le_self L t

/-- The Dirichlet cost of a cube of side comparable to `s`. -/
theorem one_sub_cos_le {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ 3 * t) :
    1 - Real.cos (Real.pi / (t + 1)) ≤ 72 / (s : ℝ) ^ 2 := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have ht : (0 : ℝ) < t + 1 := by positivity
  have hst' : (s : ℝ) ≤ 3 * t := by exact_mod_cast hst
  have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi / (t + 1))
  have h2 : Real.pi / (t + 1) ≤ 12 / s := by
    rw [div_le_div_iff₀ ht hs']
    have := mul_le_mul Real.pi_le_four hst' hs'.le (by norm_num)
    linarith
  have h3 : (Real.pi / (t + 1)) ^ 2 ≤ (12 / s) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have h4 : (12 / (s : ℝ)) ^ 2 = 2 * (72 / (s : ℝ) ^ 2) := by rw [div_pow]; ring
  linarith

/-- The trial energy with an explicit constant, in any dimension. -/
theorem cube_trial_nat {n L h s : ℕ} [NeZero L] (hn : n ≠ 0) (hL3 : 3 ≤ L) {J : ℝ} (hJ : 0 ≤ J)
    (h1 : 1 ≤ h) (hL : h ≤ L ^ n) (hs : 1 ≤ s) (hfit : (h : ℝ) ^ ((1 : ℝ) / n) * s ≤ L) :
    eTJ (torusGraph n L) J h - eTJ (torusGraph n L) J 0 + 2 * n * h ≤
      144 * n * h * (1 / (s : ℝ) ^ 2 + J * (s : ℝ) ^ n) := by
  obtain ⟨t, ht, hts, hst, hht⟩ := exists_side hn h1 hL hs hfit
  obtain ⟨c, hc, hcL⟩ := exists_corners hht
  have hup := tj_split_upper (torusGraph n L) (inCubes t c) J hJ h 0
    (le_card_inCubes ht hc hcL) (Nat.zero_le _)
  have hin := eTJ_cubes_le hL3 ht hc hcL J
  have hout := eTJ_compl_zero_le (torusGraph n L) (torus_degLe n L) (inCubes t c) hJ
  have hcard : (Fintype.card {x : Site n L // inCubes t c x} : ℝ) ≤ h * (s : ℝ) ^ n := by
    have h2 : (Fintype.card {x : Site n L // inCubes t c x} : ℝ) ≤ h * (t : ℝ) ^ n := by
      exact_mod_cast card_inCubes_le ht c
    have h3 : (t : ℝ) ≤ s := by exact_mod_cast hts
    exact h2.trans (by gcongr)
  have hcos := mul_le_mul_of_nonneg_left (one_sub_cos_le hs hst) (by positivity : (0 : ℝ) ≤ 2 * n * h)
  have hex : J * (3 * ((2 * n : ℕ) : ℝ) * Fintype.card {x : Site n L // inCubes t c x}) ≤
      J * (3 * ((2 * n : ℕ) : ℝ) * (h * (s : ℝ) ^ n)) := by gcongr
  have hpos : 0 ≤ (n : ℝ) * h * (J * (s : ℝ) ^ n) := by positivity
  push_cast at hex hout
  rw [Nat.add_zero] at hup
  have e1 : 2 * (n : ℝ) * h * (72 / (s : ℝ) ^ 2) = 144 * n * h * (1 / (s : ℝ) ^ 2) := by ring
  have e2 : J * (3 * (2 * (n : ℝ)) * (h * (s : ℝ) ^ n)) = 6 * (n * h * (J * (s : ℝ) ^ n)) := by ring
  have e3 : 144 * (n : ℝ) * h * (1 / (s : ℝ) ^ 2 + J * (s : ℝ) ^ n) =
      144 * n * h * (1 / (s : ℝ) ^ 2) + 144 * (n * h * (J * (s : ℝ) ^ n)) := by ring
  rw [e1] at hcos
  rw [e2] at hex
  rw [e3]
  linarith

end CubeTrial

/-- `h` disjoint polarized cubes with one hole each and an undoped background. -/
theorem cube_trial (d : Dim) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (J : ℝ) (h s : ℕ), IsEvenTorusSize L → 0 < J → 1 ≤ h →
      h ≤ torusSites d L → 1 ≤ s → (h : ℝ) ^ ((1 : ℝ) / d.toReal) * s ≤ L →
      eTJ (torusGraph d.toNat L) J h - eTJ (torusGraph d.toNat L) J 0 + 2 * d.toReal * h ≤
        C * h * ((s : ℝ) ^ (-(2 : ℝ)) + J * (s : ℝ) ^ d.toReal) := by
  have hn : d.toNat ≠ 0 := by cases d <;> simp [Dim.toNat]
  refine ⟨144 * d.toNat, by positivity, fun L _ J h s hL hJ h1 hhL hs hfit => ?_⟩
  rw [CubeTrial.dim_toReal] at hfit ⊢
  have := CubeTrial.cube_trial_nat hn (by have := hL.1; omega) hJ.le h1 hhL hs hfit
  rw [Real.rpow_natCast, Real.rpow_neg (Nat.cast_nonneg s), Real.rpow_two, ← one_div]
  exact this

end HubbardCoexistence.Phys
