-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Defs
public import Mathlib

/-! # The lowest Dirichlet energies of a lattice cube -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Weyl

open scoped BigOperators
open MeasureTheory

private lemma ballVol_pos_aux (d : ℕ) : 0 < ballVol d := by
  have hp : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    first
    | exact Metric.isOpen_ball.measure_pos volume ⟨0, by simp⟩
    | exact Metric.isOpen_ball.measure_pos ⟨0, by simp⟩
    | exact isOpen_ball.measure_pos volume ⟨0, by simp⟩
    | exact isOpen_ball.measure_pos ⟨0, by simp⟩
  have hf : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 : ℝ)).measure_lt_top
  exact ENNReal.toReal_pos (ne_of_gt hp) (ne_of_lt hf)

private lemma ballVol_two_aux : ballVol 2 = Real.pi := by
  norm_num [ballVol, EuclideanSpace.volume_ball_fin_two,
    ENNReal.toReal_mul, ENNReal.toReal_pow, Real.pi_pos.le]

private lemma ballVol_three_aux : ballVol 3 = 4 * Real.pi / 3 := by
  have hp₀ : 0 ≤ Real.pi := Real.pi_pos.le
  have hp₁ : 0 ≤ (4 / 3 : ℝ) * Real.pi := by positivity
  have hp₂ : 0 ≤ 4 * Real.pi / 3 := by positivity
  have hp₃ : 0 ≤ Real.pi * (4 / 3 : ℝ) := by positivity
  norm_num [ballVol, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal, hp₀, hp₁, hp₂, hp₃] <;>
    first
    | exact ENNReal.toReal_ofReal (by positivity)
    | ring
  all_goals
    exact ENNReal.toReal_ofReal (by positivity)

/-- `K_2 = 2 π`. -/
theorem weylK_two : weylK 2 = 2 * Real.pi := by
  norm_num [weylK, ballVol_two_aux, Real.rpow_neg_one]
  <;> field_simp [Real.pi_ne_zero]
  <;> ring

/-- `K_3 = (3/5) (6 π²)^{2/3}`. -/
theorem weylK_three : weylK 3 = 3 / 5 * (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) := by
  have hcube :
      ((2 * Real.pi) ^ 3) ^ ((2 : ℝ) / 3) = (2 * Real.pi) ^ 2 := by
    calc
      ((2 * Real.pi) ^ 3) ^ ((2 : ℝ) / 3)
          = ((2 * Real.pi) ^ (3 : ℝ)) ^ ((2 : ℝ) / 3) := by
              exact congrArg (fun x : ℝ => x ^ ((2 : ℝ) / 3))
                (Real.rpow_natCast (2 * Real.pi) 3).symm
      _ = (2 * Real.pi) ^ ((3 : ℝ) * ((2 : ℝ) / 3)) := by
              rw [← Real.rpow_mul (by positivity)]
      _ = (2 * Real.pi) ^ 2 := by norm_num
  have hbase :
      (6 * Real.pi ^ 2 : ℝ) =
        (2 * Real.pi) ^ 3 / (4 * Real.pi / 3) := by
    field_simp [Real.pi_ne_zero] <;> ring
  have hpow :
      (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) =
        (2 * Real.pi) ^ 2 * (4 * Real.pi / 3) ^ (-(2 : ℝ) / 3) := by
    rw [hbase, Real.div_rpow (by positivity) (by positivity), hcube]
    rw [show (-(2 : ℝ) / 3) = -((2 : ℝ) / 3) by ring,
      Real.rpow_neg (by positivity)]
    simp only [div_eq_mul_inv]
  calc
    weylK 3 =
        (3 / 5 : ℝ) *
          ((2 * Real.pi) ^ 2 * (4 * Real.pi / 3) ^ (-(2 : ℝ) / 3)) := by
      rw [weylK, ballVol_three_aux]
      norm_num only [Nat.cast_ofNat]
      <;> ring
    _ = 3 / 5 * (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) := by
      rw [← hpow]

private def lowModeRadius (d n : ℕ) : ℝ :=
  2 * ballVol d ^ (-(1 : ℝ) / d) * (n : ℝ) ^ ((1 : ℝ) / d) +
    Real.sqrt (d : ℝ)

private lemma select_low_weight_aux {α : Type*} [DecidableEq α]
    (w : α → ℝ) (b : ℕ → ℝ) (Q : α → Prop) (h : ℕ) :
    (∀ n : ℕ, 1 ≤ n → n ≤ h →
      ∃ P : Finset α, n ≤ P.card ∧ ∀ k ∈ P, Q k ∧ w k ≤ b n) →
    ∃ S : Finset α, S.card = h ∧ (∀ k ∈ S, Q k) ∧
      ∑ k ∈ S, w k ≤ ∑ n ∈ Finset.range h, b (n + 1) := by
  classical
  induction h with
  | zero =>
      intro hc
      refine ⟨∅, by simp, ?_, ?_⟩
      · intro k hk
        simp at hk
      · simp
  | succ h ih =>
      intro hc
      obtain ⟨S, hS, hQ, hSum⟩ :=
        ih (fun n hn hnh => hc n hn (le_trans hnh (Nat.le_succ h)))
      obtain ⟨P, hP, hPQ⟩ := hc (h + 1) (by omega) le_rfl
      have hlt : S.card < P.card := by omega
      obtain ⟨k, hkP, hkS⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨insert k S, ?_, ?_, ?_⟩
      · simp [hkS, hS]
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxeq | hx
        · subst x
          exact (hPQ k hkP).1
        · exact hQ x hx
      · rw [Finset.sum_insert hkS, Finset.sum_range_succ]
        calc
          w k + ∑ x ∈ S, w x ≤ b (h + 1) + ∑ x ∈ S, w x := by
            linarith only [(hPQ k hkP).2]
          _ ≤ b (h + 1) + ∑ n ∈ Finset.range h, b (n + 1) := by
            linarith only [hSum]
          _ = (∑ n ∈ Finset.range h, b (n + 1)) + b (h + 1) :=
            add_comm _ _

private lemma lowModeRadius_le_aux (d n h : ℕ)
    (hn : 1 ≤ n) (hnh : n ≤ h) :
    lowModeRadius d n ≤
      (2 * ballVol d ^ (-(1 : ℝ) / d) + Real.sqrt (d : ℝ)) *
        (h : ℝ) ^ ((1 : ℝ) / d) := by
  have hv : 0 ≤ ballVol d := ENNReal.toReal_nonneg
  have ha : 0 ≤ 2 * ballVol d ^ (-(1 : ℝ) / d) := by positivity
  have hp : 0 ≤ (1 : ℝ) / d := by positivity
  have hnh' : (n : ℝ) ≤ (h : ℝ) := by exact_mod_cast hnh
  have hh₀ : 1 ≤ h := le_trans hn hnh
  have hh : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh₀
  have hpow :
      (n : ℝ) ^ ((1 : ℝ) / d) ≤ (h : ℝ) ^ ((1 : ℝ) / d) :=
    Real.rpow_le_rpow (by positivity) hnh' hp
  have hone : 1 ≤ (h : ℝ) ^ ((1 : ℝ) / d) := by
    simpa using
      (Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by norm_num) hh hp)
  have hleft := mul_le_mul_of_nonneg_left hpow ha
  have hright := mul_le_mul_of_nonneg_left hone (Real.sqrt_nonneg (d : ℝ))
  dsimp only [lowModeRadius]
  nlinarith only [hleft, hright]

private lemma rpow_div_nat_pow_aux (d : ℕ) (hd : 1 ≤ d)
    (x c : ℝ) (hx : 0 ≤ x) :
    (x ^ (c / d)) ^ d = x ^ c := by
  have hdpos : (0 : ℝ) < d := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdpos
  calc
    (x ^ (c / d)) ^ d = (x ^ (c / d)) ^ (d : ℝ) :=
      (Real.rpow_natCast _ d).symm
    _ = x ^ ((c / d) * (d : ℝ)) := by
      rw [← Real.rpow_mul hx]
    _ = x ^ c := by
      congr 1
      field_simp [hdne]

private def foldedLatticeCell (d : ℕ) (k : Fin d → ℕ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j, (k j : ℝ) - 1 ≤ |x j| ∧ |x j| ≤ (k j : ℝ)}

private lemma foldedLatticeCell_volume_le_aux (d : ℕ) (k : Fin d → ℕ) :
    volume (foldedLatticeCell d k) ≤ (2 : ENNReal) ^ d := by
  classical
  let T : Fin d → Set ℝ := fun j =>
    Set.Icc ((k j : ℝ) - 1) (k j : ℝ) ∪
      Set.Icc (-(k j : ℝ)) (1 - (k j : ℝ))
  have hT : MeasurableSet (Set.pi Set.univ T) := by
    apply MeasurableSet.univ_pi
    intro j
    exact measurableSet_Icc.union measurableSet_Icc
  have hsubset :
      foldedLatticeCell d k ⊆
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
          (Set.pi Set.univ T) := by
    intro x hx
    change ∀ j ∈ Set.univ, x j ∈ T j
    intro j hj
    have hxj := hx j
    change
      (((k j : ℝ) - 1 ≤ x j ∧ x j ≤ (k j : ℝ)) ∨
        (-(k j : ℝ) ≤ x j ∧ x j ≤ 1 - (k j : ℝ)))
    by_cases hs : 0 ≤ x j
    · left
      simpa only [abs_of_nonneg hs] using hxj
    · right
      rw [abs_of_neg (lt_of_not_ge hs)] at hxj
      constructor <;> linarith only [hxj.1, hxj.2]
  calc
    volume (foldedLatticeCell d k) ≤
        volume ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
          (Set.pi Set.univ T)) :=
      measure_mono hsubset
    _ = volume (Set.pi Set.univ T) := by
      first
      | exact
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
            (Fin d)).measure_preimage hT
      | exact
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
            (Fin d)).measure_preimage hT.nullMeasurableSet
    _ = ∏ j, volume (T j) := by rw [volume_pi_pi]
    _ ≤ ∏ _j : Fin d, (2 : ENNReal) := by
      apply Finset.prod_le_prod'
      intro j hj
      calc
        volume (T j) ≤
            volume (Set.Icc ((k j : ℝ) - 1) (k j : ℝ)) +
              volume (Set.Icc (-(k j : ℝ)) (1 - (k j : ℝ))) :=
          measure_union_le _ _
        _ = 2 := by
          rw [Real.volume_Icc, Real.volume_Icc]
          have h₁ : (k j : ℝ) - ((k j : ℝ) - 1) = 1 := by ring
          have h₂ : (1 - (k j : ℝ)) - (-(k j : ℝ)) = 1 := by ring
          rw [h₁, h₂]
          norm_num
    _ = (2 : ENNReal) ^ d := by simp

private lemma exists_rounded_lattice_point_aux (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ k : Fin d → ℕ,
      (∀ j, 1 ≤ k j) ∧
      x ∈ foldedLatticeCell d k ∧
      (∀ j, (k j : ℝ) ≤ ‖x‖ + Real.sqrt (d : ℝ)) ∧
      (∑ j, (k j : ℝ) ^ 2) ≤ (‖x‖ + Real.sqrt (d : ℝ)) ^ 2 := by
  classical
  let k : Fin d → ℕ := fun j => ⌊|x j|⌋₊ + 1
  have hlower (j : Fin d) : (k j : ℝ) - 1 ≤ |x j| := by
    have hf := Nat.floor_le (abs_nonneg (x j))
    dsimp only [k]
    push_cast
    linarith only [hf]
  have hupper (j : Fin d) : |x j| ≤ (k j : ℝ) := by
    simpa only [k, Nat.cast_add, Nat.cast_one] using
      (Nat.lt_floor_add_one |x j|).le
  let a : EuclideanSpace ℝ (Fin d) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)) (fun j => |x j|)
  let z : EuclideanSpace ℝ (Fin d) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)) (fun j => (k j : ℝ))
  have ha_sq : ‖a‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    change (∑ j : Fin d, |x j| ^ 2) = ∑ j : Fin d, (x j) ^ 2
    simp only [sq_abs]
  have ha : ‖a‖ = ‖x‖ := by
    nlinarith only [ha_sq, norm_nonneg a, norm_nonneg x]
  have he_sq : ‖z - a‖ ^ 2 ≤ (d : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      (∑ j : Fin d, ((z - a) j) ^ 2) ≤ ∑ _j : Fin d, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        change ((k j : ℝ) - |x j|) ^ 2 ≤ 1
        have hδ₀ : 0 ≤ (k j : ℝ) - |x j| :=
          sub_nonneg.mpr (hupper j)
        have hδ₁ : (k j : ℝ) - |x j| ≤ 1 := by
          linarith only [hlower j]
        have hprod := mul_nonneg hδ₀ (sub_nonneg.mpr hδ₁)
        nlinarith only [hδ₁, hprod]
      _ = (d : ℝ) := by simp
  have he : ‖z - a‖ ≤ Real.sqrt (d : ℝ) := by
    have hsqrt : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) :=
      Real.sq_sqrt (by positivity)
    nlinarith only [he_sq, hsqrt, norm_nonneg (z - a),
      Real.sqrt_nonneg (d : ℝ)]
  have hz : ‖z‖ ≤ ‖x‖ + Real.sqrt (d : ℝ) := by
    calc
      ‖z‖ = ‖z - a + a‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - a‖ + ‖a‖ := norm_add_le _ _
      _ ≤ ‖x‖ + Real.sqrt (d : ℝ) := by
        rw [ha]
        linarith only [he]
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only [k]
    omega
  · change ∀ j, (k j : ℝ) - 1 ≤ |x j| ∧ |x j| ≤ (k j : ℝ)
    exact fun j => ⟨hlower j, hupper j⟩
  · intro j
    have hc := PiLp.norm_apply_le z j
    change |(k j : ℝ)| ≤ ‖z‖ at hc
    rw [abs_of_nonneg (by positivity)] at hc
    exact hc.trans hz
  · have hnorm : (∑ j, (k j : ℝ) ^ 2) = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      rfl
    rw [hnorm]
    have hprod := mul_nonneg (sub_nonneg.mpr hz)
      (show 0 ≤ (‖x‖ + Real.sqrt (d : ℝ)) + ‖z‖ by positivity)
    nlinarith only [hprod]

private lemma lattice_ball_volume_le_card_aux (d : ℕ) (hd : 1 ≤ d)
    (R : ℝ) (hR : 0 ≤ R) (P : Finset (Fin d → ℕ))
    (hP : ∀ k : Fin d → ℕ,
      (∀ j, 1 ≤ k j ∧ (k j : ℝ) ≤ R + Real.sqrt (d : ℝ)) →
      (∑ j, (k j : ℝ) ^ 2) ≤ (R + Real.sqrt (d : ℝ)) ^ 2 →
      k ∈ P) :
    ballVol d * R ^ d ≤ (2 : ℝ) ^ d * (P.card : ℝ) := by
  classical
  letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hcover :
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆
        ⋃ k ∈ P, foldedLatticeCell d k := by
    intro x hx
    have hxnorm : ‖x‖ < R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    obtain ⟨k, hkpos, hkcell, hkcoord, hksq⟩ :=
      exists_rounded_lattice_point_aux d x
    have hbound :
        ‖x‖ + Real.sqrt (d : ℝ) ≤ R + Real.sqrt (d : ℝ) := by
      linarith only [hxnorm]
    have hsqrad :
        (‖x‖ + Real.sqrt (d : ℝ)) ^ 2 ≤
          (R + Real.sqrt (d : ℝ)) ^ 2 := by
      have hprod := mul_nonneg (sub_nonneg.mpr hbound)
        (show 0 ≤ (R + Real.sqrt (d : ℝ)) +
          (‖x‖ + Real.sqrt (d : ℝ)) by positivity)
      nlinarith only [hprod]
    have hkP : k ∈ P :=
      hP k (fun j => ⟨hkpos j, (hkcoord j).trans hbound⟩)
        (hksq.trans hsqrad)
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hkP, hkcell⟩⟩
  have hμ :
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) ≤
        (2 : ENNReal) ^ d * (P.card : ENNReal) := by
    calc
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) ≤
          volume (⋃ k ∈ P, foldedLatticeCell d k) :=
        measure_mono hcover
      _ ≤ ∑ k ∈ P, volume (foldedLatticeCell d k) :=
        measure_biUnion_finset_le P (foldedLatticeCell d)
      _ ≤ ∑ _k ∈ P, (2 : ENNReal) ^ d := by
        apply Finset.sum_le_sum
        intro k hk
        exact foldedLatticeCell_volume_le_aux d k
      _ = (2 : ENNReal) ^ d * (P.card : ENNReal) := by
        simp [nsmul_eq_mul, mul_comm]
  have hball :
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal =
        ballVol d * R ^ d := by
    simp only [ballVol, EuclideanSpace.volume_ball, Fintype.card_fin,
      ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hR]
    ring
  have hreal := ENNReal.toReal_mono
    (show (2 : ENNReal) ^ d * (P.card : ENNReal) ≠ ⊤ by finiteness) hμ
  rw [hball] at hreal
  simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using hreal

private lemma positive_lattice_count_aux (d : ℕ) (hd : 1 ≤ d)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ P : Finset (Fin d → ℕ), n ≤ P.card ∧
      ∀ k ∈ P,
        (∀ j, 1 ≤ k j ∧ (k j : ℝ) ≤ lowModeRadius d n) ∧
          ∑ j, (k j : ℝ) ^ 2 ≤ (lowModeRadius d n) ^ 2 := by
  classical
  have hv : 0 < ballVol d := ballVol_pos_aux d
  let R : ℝ :=
    2 * ballVol d ^ (-(1 : ℝ) / d) * (n : ℝ) ^ ((1 : ℝ) / d)
  have hR : 0 ≤ R := by
    dsimp only [R]
    positivity
  have hvpow :
      (ballVol d ^ (-(1 : ℝ) / d)) ^ d = (ballVol d)⁻¹ := by
    simpa only [Real.rpow_neg_one] using
      (rpow_div_nat_pow_aux d hd (ballVol d) (-1) hv.le)
  have hnpow :
      ((n : ℝ) ^ ((1 : ℝ) / d)) ^ d = (n : ℝ) := by
    simpa only [Real.rpow_one] using
      (rpow_div_nat_pow_aux d hd (n : ℝ) 1 (by positivity))
  have hvolume :
      ballVol d * R ^ d = (2 : ℝ) ^ d * (n : ℝ) := by
    dsimp only [R]
    rw [mul_pow, mul_pow, hvpow, hnpow]
    field_simp [ne_of_gt hv] <;> ring
  obtain ⟨N, hN⟩ := exists_nat_gt (lowModeRadius d n)
  let P : Finset (Fin d → ℕ) :=
    (Fintype.piFinset (fun _ : Fin d => Finset.range N)).filter
      (fun k =>
        (∀ j, 1 ≤ k j ∧ (k j : ℝ) ≤ lowModeRadius d n) ∧
          ∑ j, (k j : ℝ) ^ 2 ≤ (lowModeRadius d n) ^ 2)
  have hmem (k : Fin d → ℕ) :
      k ∈ P ↔
        (∀ j, 1 ≤ k j ∧ (k j : ℝ) ≤ lowModeRadius d n) ∧
          ∑ j, (k j : ℝ) ^ 2 ≤ (lowModeRadius d n) ^ 2 := by
    constructor
    · intro hk
      exact (Finset.mem_filter.mp hk).2
    · intro hk
      apply Finset.mem_filter.mpr
      refine ⟨?_, hk⟩
      apply Fintype.mem_piFinset.mpr
      intro j
      apply Finset.mem_range.mpr
      exact_mod_cast ((hk.1 j).2.trans_lt hN)
  have hgeom :
      ballVol d * R ^ d ≤ (2 : ℝ) ^ d * (P.card : ℝ) :=
    lattice_ball_volume_le_card_aux d hd R hR P (by
      intro k hk hsq
      exact (hmem k).2 ⟨hk, hsq⟩)
  rw [hvolume] at hgeom
  have hcard_real : (n : ℝ) ≤ (P.card : ℝ) := by
    first
    | exact le_of_mul_le_mul_left hgeom (by positivity)
    | exact
        (mul_le_mul_iff_left₀
          (show (0 : ℝ) < (2 : ℝ) ^ d by positivity)).mp hgeom
    | exact
        (mul_le_mul_iff_right₀
          (show (0 : ℝ) < (2 : ℝ) ^ d by positivity)).mp hgeom
  have hcard : n ≤ P.card := by exact_mod_cast hcard_real
  exact ⟨P, hcard, fun k hk => (hmem k).1 hk⟩

private lemma sum_nat_rpow_le_aux (q : ℝ) (hq : 0 < q) (h : ℕ) :
    ∑ n ∈ Finset.range h, ((n + 1 : ℕ) : ℝ) ^ q ≤
      (h : ℝ) ^ (1 + q) / (1 + q) + (h : ℝ) ^ q := by
  have hm :
      MonotoneOn (fun x : ℝ => x ^ q)
        (Set.Icc (0 : ℝ) (0 + (h : ℝ))) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow hx.1 hxy hq.le
  have hsum :
      ∑ n ∈ Finset.range h, (n : ℝ) ^ q ≤
        ∫ x in (0 : ℝ)..(h : ℝ), x ^ q := by
    simpa only [zero_add] using
      (MonotoneOn.sum_le_integral (a := h) (x₀ := 0) hm)
  have hint :
      (∫ x in (0 : ℝ)..(h : ℝ), x ^ q) =
        (h : ℝ) ^ (1 + q) / (1 + q) := by
    rw [integral_rpow (Or.inl (by linarith : -1 < q))]
    have hq1 : 1 + q ≠ 0 := by linarith
    simp only [add_comm q 1, Real.zero_rpow hq1, sub_zero]
  have hshift :
      (∑ n ∈ Finset.range h, ((n + 1 : ℕ) : ℝ) ^ q) =
        (∑ n ∈ Finset.range h, (n : ℝ) ^ q) + (h : ℝ) ^ q := by
    clear hm hsum hint
    induction h with
    | zero =>
        simp [Real.zero_rpow (ne_of_gt hq)]
    | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
  rw [hint] at hsum
  rw [hshift]
  linarith only [hsum]

private lemma exists_coeff_le_rpow_aux (q c η : ℝ)
    (hq : 0 < q) (hη : 0 < η) :
    ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → c ≤ η * (h : ℝ) ^ q := by
  let t : ℝ := max 1 (c / η)
  have ht : 0 ≤ t := by
    dsimp [t]
    positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (t ^ (1 / q))
  refine ⟨N, ?_⟩
  intro h hh
  have hNh : (N : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hb :
      (t ^ (1 / q)) ^ q ≤ (h : ℝ) ^ q :=
    Real.rpow_le_rpow (by positivity) (le_trans hN.le hNh) hq.le
  have he : (1 / q) * q = (1 : ℝ) := by
    field_simp [ne_of_gt hq]
  have hid : (t ^ (1 / q)) ^ q = t := by
    rw [← Real.rpow_mul ht, he, Real.rpow_one]
  rw [hid] at hb
  have hc : c / η ≤ (h : ℝ) ^ q :=
    (le_max_right 1 (c / η)).trans hb
  have hc' := (div_le_iff₀ hη).mp hc
  nlinarith only [hc']

private lemma sum_shifted_power_sq_aux (a b p : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h →
      ∑ n ∈ Finset.range h, (a * ((n + 1 : ℕ) : ℝ) ^ p + b) ^ 2 ≤
        (a ^ 2 / (1 + 2 * p) + ε) * (h : ℝ) ^ (1 + 2 * p) := by
  have hη : 0 < ε / 3 := by positivity
  obtain ⟨N₁, hN₁⟩ :=
    exists_coeff_le_rpow_aux 1 (a ^ 2) (ε / 3) (by norm_num) hη
  obtain ⟨N₂, hN₂⟩ :=
    exists_coeff_le_rpow_aux p (2 * a * b) (ε / 3) hp hη
  obtain ⟨N₃, hN₃⟩ :=
    exists_coeff_le_rpow_aux (2 * p) (b ^ 2) (ε / 3) (by positivity) hη
  refine ⟨N₁ + N₂ + N₃ + 1, ?_⟩
  intro h hh
  have hhpos : (0 : ℝ) < (h : ℝ) := by
    exact_mod_cast (show 0 < h by omega)
  have h₁ : a ^ 2 ≤ ε / 3 * (h : ℝ) := by
    simpa only [Real.rpow_one] using hN₁ h (by omega)
  have h₂ : 2 * a * b ≤ ε / 3 * (h : ℝ) ^ p :=
    hN₂ h (by omega)
  have h₃ : b ^ 2 ≤ ε / 3 * (h : ℝ) ^ (2 * p) :=
    hN₃ h (by omega)
  have hpow_sq (x : ℝ) (hx : 0 ≤ x) :
      (x ^ p) ^ 2 = x ^ (2 * p) := by
    calc
      (x ^ p) ^ 2 = (x ^ p) ^ (2 : ℝ) :=
        (Real.rpow_natCast _ 2).symm
      _ = x ^ (p * (2 : ℝ)) := by
        rw [← Real.rpow_mul hx]
      _ = x ^ (2 * p) := by
        congr 1
        ring
  have hpow_add :
      (h : ℝ) ^ (1 + 2 * p) = (h : ℝ) * (h : ℝ) ^ (2 * p) := by
    rw [Real.rpow_add hhpos, Real.rpow_one]
  have hmoment := sum_nat_rpow_le_aux (2 * p) (by positivity) h
  have hfirst :
      ∑ n ∈ Finset.range h, ((n + 1 : ℕ) : ℝ) ^ p ≤
        (h : ℝ) * (h : ℝ) ^ p := by
    calc
      _ ≤ ∑ _n ∈ Finset.range h, (h : ℝ) ^ p := by
        apply Finset.sum_le_sum
        intro n hn
        have hle : n + 1 ≤ h := by
          have := Finset.mem_range.mp hn
          omega
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) hp.le
      _ = (h : ℝ) * (h : ℝ) ^ p := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hexpand :
      (∑ n ∈ Finset.range h, (a * ((n + 1 : ℕ) : ℝ) ^ p + b) ^ 2) =
        a ^ 2 * (∑ n ∈ Finset.range h, ((n + 1 : ℕ) : ℝ) ^ (2 * p)) +
          (2 * a * b) * (∑ n ∈ Finset.range h, ((n + 1 : ℕ) : ℝ) ^ p) +
          (h : ℝ) * b ^ 2 := by
    calc
      _ = ∑ n ∈ Finset.range h,
          (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ (2 * p) +
            (2 * a * b) * ((n + 1 : ℕ) : ℝ) ^ p + b ^ 2) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [← hpow_sq (((n + 1 : ℕ) : ℝ)) (by positivity)]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbig :
      (∑ n ∈ Finset.range h, (a * ((n + 1 : ℕ) : ℝ) ^ p + b) ^ 2) ≤
        a ^ 2 *
            ((h : ℝ) ^ (1 + 2 * p) / (1 + 2 * p) + (h : ℝ) ^ (2 * p)) +
          (2 * a * b) * ((h : ℝ) * (h : ℝ) ^ p) +
          (h : ℝ) * b ^ 2 := by
    rw [hexpand]
    exact add_le_add
      (add_le_add
        (mul_le_mul_of_nonneg_left hmoment (sq_nonneg a))
        (mul_le_mul_of_nonneg_left hfirst (by positivity)))
      le_rfl
  have hrem₁ := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ (h : ℝ) ^ (2 * p) by positivity)
  have hrem₂ := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ (h : ℝ) * (h : ℝ) ^ p by positivity)
  have hrem₃ := mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ (h : ℝ) by positivity)
  have hrem :
      a ^ 2 * (h : ℝ) ^ (2 * p) +
          (2 * a * b) * ((h : ℝ) * (h : ℝ) ^ p) +
          (h : ℝ) * b ^ 2 ≤
        ε * (h : ℝ) ^ (1 + 2 * p) := by
    rw [hpow_add]
    rw [← hpow_sq (h : ℝ) (by positivity)] at hrem₁ hrem₃ ⊢
    nlinarith only [hrem₁, hrem₂, hrem₃]
  calc
    _ ≤
        a ^ 2 *
            ((h : ℝ) ^ (1 + 2 * p) / (1 + 2 * p) + (h : ℝ) ^ (2 * p)) +
          (2 * a * b) * ((h : ℝ) * (h : ℝ) ^ p) +
          (h : ℝ) * b ^ 2 := hbig
    _ =
        a ^ 2 / (1 + 2 * p) * (h : ℝ) ^ (1 + 2 * p) +
          (a ^ 2 * (h : ℝ) ^ (2 * p) +
            (2 * a * b) * ((h : ℝ) * (h : ℝ) ^ p) +
            (h : ℝ) * b ^ 2) := by ring
    _ ≤
        a ^ 2 / (1 + 2 * p) * (h : ℝ) ^ (1 + 2 * p) +
          ε * (h : ℝ) ^ (1 + 2 * p) :=
      add_le_add le_rfl hrem
    _ = (a ^ 2 / (1 + 2 * p) + ε) * (h : ℝ) ^ (1 + 2 * p) := by
      ring

private lemma lowMode_leading_coefficient_aux (d : ℕ) (hd : 1 ≤ d) :
    (2 * ballVol d ^ (-(1 : ℝ) / d)) ^ 2 /
        (1 + 2 * ((1 : ℝ) / d)) =
      weylK d / Real.pi ^ 2 := by
  have hdpos : (0 : ℝ) < d := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdpos
  have hdadd : (d : ℝ) + 2 ≠ 0 := by positivity
  have hden : 1 + 2 * ((1 : ℝ) / d) ≠ 0 := by positivity
  have hv : 0 ≤ ballVol d := ENNReal.toReal_nonneg
  have hpow :
      (ballVol d ^ (-(1 : ℝ) / d)) ^ 2 =
        ballVol d ^ (-(2 : ℝ) / d) := by
    calc
      (ballVol d ^ (-(1 : ℝ) / d)) ^ 2 =
          (ballVol d ^ (-(1 : ℝ) / d)) ^ (2 : ℝ) :=
        (Real.rpow_natCast _ 2).symm
      _ = ballVol d ^ ((-(1 : ℝ) / d) * (2 : ℝ)) := by
        rw [← Real.rpow_mul hv]
      _ = ballVol d ^ (-(2 : ℝ) / d) := by
        congr 1
        ring
  rw [mul_pow, hpow, weylK]
  field_simp [hdne, hdadd, hden, Real.pi_ne_zero] <;> ring

private lemma lowModeRadius_sum_aux (d : ℕ) (hd : 1 ≤ d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h →
      ∑ n ∈ Finset.range h, (lowModeRadius d (n + 1)) ^ 2 ≤
        (weylK d / Real.pi ^ 2 + ε) * (h : ℝ) ^ (1 + (2 : ℝ) / d) := by
  have hv : 0 ≤ ballVol d := ENNReal.toReal_nonneg
  have ha : 0 ≤ 2 * ballVol d ^ (-(1 : ℝ) / d) := by positivity
  have hdpos : (0 : ℝ) < d := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hp : 0 < (1 : ℝ) / d := by positivity
  obtain ⟨h₀, hh₀⟩ :=
    sum_shifted_power_sq_aux
      (2 * ballVol d ^ (-(1 : ℝ) / d)) (Real.sqrt (d : ℝ))
      ((1 : ℝ) / d) ha (Real.sqrt_nonneg _) hp ε hε
  refine ⟨h₀, ?_⟩
  intro h hh
  have hs := hh₀ h hh
  have hexp : 1 + 2 * ((1 : ℝ) / d) = 1 + (2 : ℝ) / d := by ring
  rw [lowMode_leading_coefficient_aux d hd, hexp] at hs
  exact hs

private lemma exists_low_modes_aux (d : ℕ) (hd : 1 ≤ d) :
    ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h →
      ∃ S : Finset (Fin d → ℕ), S.card = h ∧
        (∀ k ∈ S, ∀ j,
          1 ≤ k j ∧ (k j : ℝ) ≤ A * (h : ℝ) ^ ((1 : ℝ) / d)) ∧
        ∑ k ∈ S, ∑ j, (k j : ℝ) ^ 2 ≤
          (weylK d / Real.pi ^ 2 + ε) * (h : ℝ) ^ (1 + (2 : ℝ) / d) := by
  classical
  let A : ℝ :=
    2 * ballVol d ^ (-(1 : ℝ) / d) + Real.sqrt (d : ℝ)
  have hv : 0 ≤ ballVol d := ENNReal.toReal_nonneg
  have hdpos : (0 : ℝ) < d := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hsqrt : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hdpos
  have hA : 0 < A := by
    dsimp [A]
    positivity
  refine ⟨A, hA, ?_⟩
  intro ε hε
  obtain ⟨h₀, hh₀⟩ := lowModeRadius_sum_aux d hd ε hε
  refine ⟨h₀, ?_⟩
  intro h hh
  let Q : (Fin d → ℕ) → Prop :=
    fun k => ∀ j, 1 ≤ k j ∧
      (k j : ℝ) ≤ A * (h : ℝ) ^ ((1 : ℝ) / d)
  have hc :
      ∀ n : ℕ, 1 ≤ n → n ≤ h →
        ∃ P : Finset (Fin d → ℕ), n ≤ P.card ∧
          ∀ k ∈ P, Q k ∧
            (∑ j, (k j : ℝ) ^ 2) ≤ (lowModeRadius d n) ^ 2 := by
    intro n hn hnh
    obtain ⟨P, hP, hPQ⟩ := positive_lattice_count_aux d hd n hn
    refine ⟨P, hP, ?_⟩
    intro k hk
    obtain ⟨hcoords, henergy⟩ := hPQ k hk
    refine ⟨?_, henergy⟩
    intro j
    refine ⟨(hcoords j).1, ?_⟩
    exact (hcoords j).2.trans (lowModeRadius_le_aux d n h hn hnh)
  obtain ⟨S, hS, hQ, hSum⟩ :=
    select_low_weight_aux
      (fun k : Fin d → ℕ => ∑ j, (k j : ℝ) ^ 2)
      (fun n => (lowModeRadius d n) ^ 2) Q h hc
  exact ⟨S, hS, hQ, hSum.trans (hh₀ h hh)⟩

/-- Many points `k` with positive integer coordinates and with a small sum of squares: for every `ε > 0` and all large
`h` there are `h` of them with `∑ |k|² ≤ (K_d / π² + ε) h^{1 + 2/d}`. Moreover all coordinates are at most
`A h^{1/d}`. -/
theorem exists_low_modes (d : ℕ) (hd : 1 ≤ d) : ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h →
    ∃ S : Finset (Fin d → ℕ), S.card = h ∧ (∀ k ∈ S, ∀ j, 1 ≤ k j ∧ (k j : ℝ) ≤ A * (h : ℝ) ^ ((1 : ℝ) / d)) ∧
      ∑ k ∈ S, ∑ j, (k j : ℝ) ^ 2 ≤ (weylK d / Real.pi ^ 2 + ε) * (h : ℝ) ^ (1 + (2 : ℝ) / d) := by
  exact exists_low_modes_aux d hd

end HubbardDoping.Weyl
