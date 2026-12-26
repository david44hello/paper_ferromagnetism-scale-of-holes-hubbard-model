-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Paper.Defs
public import HubbardDoping.Trace.Final

/-! # The constants of the main theorems -/

@[expose] public section

noncomputable section

namespace HubbardDoping

open HubbardCoexistence MeasureTheory
open HubbardDoping.Weyl (weylK)

private lemma dim_real_pos (d : Dim) : 0 < d.toReal := by
  cases d <;> norm_num [Dim.toReal]

private lemma dim_nat_ge_one (d : Dim) : 1 ≤ d.toNat := by
  cases d <;> norm_num [Dim.toNat]

private lemma rpow_pow_nat_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (x ^ y) ^ n = x ^ (y * (n : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]

private lemma rpow_neg_of_pos (x y : ℝ) (hx : 0 < x) :
    x ^ (-y) = x⁻¹ ^ y := by
  calc
    x ^ (-y) = x ^ ((-1 : ℝ) * y) := by congr 1 <;> ring
    _ = (x ^ (-1 : ℝ)) ^ y := Real.rpow_mul hx.le _ _
    _ = x⁻¹ ^ y := by rw [Real.rpow_neg_one]

private lemma inv_rpow_of_pos (x y : ℝ) (hx : 0 < x) :
    (x ^ y)⁻¹ = x⁻¹ ^ y := by
  calc
    (x ^ y)⁻¹ = (x ^ y) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
    _ = x ^ (y * (-1 : ℝ)) := (Real.rpow_mul hx.le _ _).symm
    _ = x ^ (-y) := by congr 1 <;> ring
    _ = x⁻¹ ^ y := rpow_neg_of_pos x y hx

private lemma le_of_mul_le_mul_pos_right {a b c : ℝ} (hc : 0 < c)
    (h : a * c ≤ b * c) : a ≤ b := by
  have h' : a ≤ b * c / c := (le_div_iff₀ hc).2 h
  simpa [hc.ne'] using h'

private lemma ballVol_pos_aux (d : ℕ) : 0 < Weyl.ballVol d := by
  have hpos :
      0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    first
    | exact measure_ball_pos volume _ zero_lt_one
    | exact measure_ball_pos _ zero_lt_one
    | exact measure_ball_pos _ _ zero_lt_one
    | exact isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
    | exact Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hfinite :
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ := by
    apply ne_of_lt
    first
    | exact measure_ball_lt_top
    | exact measure_ball_lt_top (0 : EuclideanSpace ℝ (Fin d)) (1 : ℝ)
    | exact measure_ball_lt_top volume (0 : EuclideanSpace ℝ (Fin d)) (1 : ℝ)
    | exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 : ℝ)).measure_lt_top)
  unfold Weyl.ballVol
  first
  | exact ENNReal.toReal_pos (ne_of_gt hpos) hfinite
  | exact ENNReal.toReal_pos hpos hfinite
  | exact ENNReal.toReal_pos_iff.mpr ⟨ne_of_gt hpos, hfinite⟩

theorem weylK_pos (d : ℕ) (hd : 1 ≤ d) : 0 < weylK d := by
  have hdn : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdn
  have hv := ballVol_pos_aux d
  unfold Weyl.weylK
  positivity

private lemma theta_two_sq : theta .d2 ^ 2 = (108 / 125 : ℝ) := by
  change (2 * (3 / 5 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = _
  rw [mul_pow, rpow_pow_nat_of_nonneg _ _ (by norm_num) 2]
  norm_num

private lemma theta_three_cube :
    theta .d3 ^ 3 = 6000 / (729 * Real.pi ^ 2) := by
  change ((100 / (27 * Real.pi)) ^ (2 / 3 : ℝ) *
    (3 / 5 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = _
  rw [mul_pow,
    rpow_pow_nat_of_nonneg _ _ (by positivity) 3,
    rpow_pow_nat_of_nonneg _ _ (by norm_num) 3]
  norm_num <;> field_simp [Real.pi_ne_zero] <;> ring

theorem theta_pos (d : Dim) : 0 < theta d ∧ theta d < 1 := by
  have hpos : 0 < theta d := by
    cases d <;> simp only [theta] <;> positivity
  refine ⟨hpos, ?_⟩
  cases d with
  | d2 =>
      have hs := theta_two_sq
      by_contra h
      have hle : 1 ≤ theta .d2 := le_of_not_gt h
      have hp : (1 : ℝ) ^ 2 ≤ theta .d2 ^ 2 := by
        gcongr <;> linarith
      nlinarith
  | d3 =>
      have hden : 0 < 729 * Real.pi ^ 2 := by positivity
      have hc : theta .d3 ^ 3 < 1 := by
        rw [theta_three_cube]
        apply (div_lt_one hden).2
        nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
      by_contra h
      have hle : 1 ≤ theta .d3 := le_of_not_gt h
      have hp : (1 : ℝ) ^ 3 ≤ theta .d3 ^ 3 := by
        gcongr <;> linarith
      norm_num at hp
      linarith

theorem theta_eq (d : Dim) : theta d = ltRatio d.toNat ^ (-(2 / d.toReal)) := by
  cases d with
  | d2 =>
      change 2 * (3 / 5 : ℝ) ^ (3 / 2 : ℝ) =
        ltRatio 2 ^ (-(2 / (2 : ℝ)))
      rw [Trace.ltRatio_two, show -(2 / (2 : ℝ)) = (-1 : ℝ) by norm_num]
      rw [Real.mul_rpow
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by positivity : (0 : ℝ) ≤ (5 / 3 : ℝ) ^ (3 / 2 : ℝ))]
      simp only [Real.rpow_neg_one]
      rw [inv_rpow_of_pos (5 / 3 : ℝ) (3 / 2 : ℝ) (by norm_num)]
      norm_num
  | d3 =>
      change (100 / (27 * Real.pi)) ^ (2 / 3 : ℝ) *
        (3 / 5 : ℝ) ^ (1 / 3 : ℝ) =
        ltRatio 3 ^ (-(2 / (3 : ℝ)))
      rw [Trace.ltRatio_three]
      rw [Real.mul_rpow
        (by positivity : (0 : ℝ) ≤ 27 * Real.pi / 100)
        (by positivity : (0 : ℝ) ≤ (5 / 3 : ℝ) ^ (1 / 2 : ℝ))]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5 / 3)]
      rw [rpow_neg_of_pos (27 * Real.pi / 100) (2 / 3 : ℝ) (by positivity)]
      rw [show (1 / 2 : ℝ) * (-(2 / 3 : ℝ)) = -(1 / 3 : ℝ) by norm_num]
      rw [rpow_neg_of_pos (5 / 3 : ℝ) (1 / 3 : ℝ) (by norm_num)]
      have hA : (27 * Real.pi / 100 : ℝ)⁻¹ = 100 / (27 * Real.pi) := by
        field_simp [Real.pi_ne_zero] <;> ring
      rw [hA]
      norm_num

theorem rhoStar_pos (d : Dim) (ha : 0 < exchangeDensity d.toNat) : 0 < rhoStar d ∧ 0 < kappa d := by
  have hd := dim_real_pos d
  have hK := weylK_pos d.toNat (dim_nat_ge_one d)
  have hr : 0 < rhoStar d := by
    unfold rhoStar
    positivity
  refine ⟨hr, ?_⟩
  unfold kappa
  positivity

private lemma ltConst_one_two :
    ltConst 1 2 = 1 / (8 * Real.pi) := by
  have hg2 : Real.Gamma (2 : ℝ) = 1 := by
    simpa [Real.Gamma_one] using
      (Real.Gamma_add_one (show (1 : ℝ) ≠ 0 by norm_num))
  have hg3 : Real.Gamma (3 : ℝ) = 2 := by
    simpa [hg2] using
      (Real.Gamma_add_one (show (2 : ℝ) ≠ 0 by norm_num))
  norm_num [ltConst, hg2, hg3] <;> ring

private lemma ltConst_one_three :
    ltConst 1 3 = 1 / (15 * Real.pi ^ 2) := by
  have hg2 : Real.Gamma (2 : ℝ) = 1 := by
    simpa [Real.Gamma_one] using
      (Real.Gamma_add_one (show (1 : ℝ) ≠ 0 by norm_num))
  have hg12 : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := by
    first
    | exact Real.Gamma_one_half_eq
    | exact Real.Gamma_one_half
  have hg32 : Real.Gamma (3 / 2 : ℝ) =
      (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    calc
      Real.Gamma (3 / 2 : ℝ) =
          (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
        simpa only [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] using
          (Real.Gamma_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num))
      _ = (1 / 2 : ℝ) * Real.sqrt Real.pi := by rw [hg12]
  have hg52 : Real.Gamma (5 / 2 : ℝ) =
      (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    calc
      Real.Gamma (5 / 2 : ℝ) =
          (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) := by
        simpa only [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] using
          (Real.Gamma_add_one (show (3 / 2 : ℝ) ≠ 0 by norm_num))
      _ = (3 / 4 : ℝ) * Real.sqrt Real.pi := by rw [hg32]; ring
  have hg72 : Real.Gamma (7 / 2 : ℝ) =
      (15 / 8 : ℝ) * Real.sqrt Real.pi := by
    calc
      Real.Gamma (7 / 2 : ℝ) =
          (5 / 2 : ℝ) * Real.Gamma (5 / 2 : ℝ) := by
        simpa only [show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num] using
          (Real.Gamma_add_one (show (5 / 2 : ℝ) ≠ 0 by norm_num))
      _ = (15 / 8 : ℝ) * Real.sqrt Real.pi := by rw [hg52]; ring
  have hfour : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    have hh : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow]
      norm_num
    calc
      (4 : ℝ) ^ (3 / 2 : ℝ) = ((4 : ℝ) ^ (1 / 2 : ℝ)) ^ 3 := by
        rw [rpow_pow_nat_of_nonneg _ _ (by norm_num) 3]
        norm_num
      _ = 8 := by rw [hh]; norm_num
  have hpi32 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    calc
      Real.pi ^ (3 / 2 : ℝ) = Real.pi ^ (1 + (1 / 2 : ℝ)) := by
        congr 1 <;> norm_num
      _ = Real.pi * Real.sqrt Real.pi := by
        rw [Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hden :
      (4 * Real.pi) ^ (3 / 2 : ℝ) * Real.Gamma (7 / 2 : ℝ) =
        15 * Real.pi ^ 2 := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le,
      hfour, hpi32, hg72]
    calc
      8 * (Real.pi * Real.sqrt Real.pi) *
          ((15 / 8 : ℝ) * Real.sqrt Real.pi) =
          15 * Real.pi * (Real.sqrt Real.pi) ^ 2 := by ring
      _ = 15 * Real.pi ^ 2 := by
        rw [Real.sq_sqrt Real.pi_pos.le]
        ring
  norm_num only [ltConst, Nat.cast_ofNat]
  rw [hg2, hden]

private lemma legendre_of_coefficient (d : Dim) (m : ℝ) (hm : 0 < m)
    (hcoef : m - ltRatio d.toNat * ltConst 1 d.toNat *
      m ^ (1 + d.toReal / 2) = theta d * weylK d.toNat) :
    ∀ ρ : ℝ, 0 < ρ →
      m * ρ ^ (2 / d.toReal) * ρ -
          ltRatio d.toNat * ltConst 1 d.toNat *
            (m * ρ ^ (2 / d.toReal)) ^ (1 + d.toReal / 2) =
        theta d * weylK d.toNat * ρ ^ (1 + 2 / d.toReal) := by
  intro ρ hρ
  have hd := dim_real_pos d
  have he : (2 / d.toReal) * (1 + d.toReal / 2) = 1 + 2 / d.toReal := by
    field_simp [hd.ne'] <;> ring
  have hρpow : ρ ^ (2 / d.toReal) * ρ = ρ ^ (1 + 2 / d.toReal) := by
    rw [Real.rpow_add hρ, Real.rpow_one]
    ring
  have hmul :
      (m * ρ ^ (2 / d.toReal)) ^ (1 + d.toReal / 2) =
        m ^ (1 + d.toReal / 2) * ρ ^ (1 + 2 / d.toReal) := by
    rw [Real.mul_rpow hm.le (Real.rpow_nonneg hρ.le _),
      ← Real.rpow_mul hρ.le, he]
  calc
    _ = m * (ρ ^ (2 / d.toReal) * ρ) -
        ltRatio d.toNat * ltConst 1 d.toNat *
          (m ^ (1 + d.toReal / 2) * ρ ^ (1 + 2 / d.toReal)) := by
      rw [hmul]
      ring
    _ = (m - ltRatio d.toNat * ltConst 1 d.toNat *
        m ^ (1 + d.toReal / 2)) * ρ ^ (1 + 2 / d.toReal) := by
      rw [hρpow]
      ring
    _ = _ := by rw [hcoef]

private lemma legendre_aux (d : Dim) : ∃ m : ℝ, 0 < m ∧ ∀ ρ : ℝ, 0 < ρ →
    m * ρ ^ (2 / d.toReal) * ρ - ltRatio d.toNat * ltConst 1 d.toNat * (m * ρ ^ (2 / d.toReal)) ^ (1 + d.toReal / 2) =
      theta d * weylK d.toNat * ρ ^ (1 + 2 / d.toReal) := by
  cases d with
  | d2 =>
      have hR : 0 < ltRatio 2 := by
        rw [Trace.ltRatio_two]
        positivity
      let m : ℝ := 4 * Real.pi / ltRatio 2
      have hm : 0 < m := by dsimp only [m]; positivity
      refine ⟨m, hm, legendre_of_coefficient .d2 m hm ?_⟩
      have ht : theta .d2 = (ltRatio 2)⁻¹ := by
        simpa [Dim.toNat, Dim.toReal, Real.rpow_neg_one] using theta_eq .d2
      change m - ltRatio 2 * ltConst 1 2 * m ^ (1 + (2 : ℝ) / 2) =
        theta .d2 * weylK 2
      rw [ltConst_one_two, Weyl.weylK_two, ht,
        show (1 + (2 : ℝ) / 2) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      dsimp only [m]
      field_simp [hR.ne', Real.pi_ne_zero] <;> ring
  | d3 =>
      have hR : 0 < ltRatio 3 := by
        rw [Trace.ltRatio_three]
        positivity
      have hbase : 0 < 6 * Real.pi ^ 2 / ltRatio 3 := by positivity
      let m : ℝ := (6 * Real.pi ^ 2 / ltRatio 3) ^ (2 / 3 : ℝ)
      have hm : 0 < m := by
        dsimp only [m]
        exact Real.rpow_pos_of_pos hbase _
      have hmpow : m ^ (3 / 2 : ℝ) = 6 * Real.pi ^ 2 / ltRatio 3 := by
        dsimp only [m]
        rw [← Real.rpow_mul hbase.le]
        norm_num
      have hmpow52 :
          m ^ (1 + (3 : ℝ) / 2) = m * (6 * Real.pi ^ 2 / ltRatio 3) := by
        rw [Real.rpow_add hm, Real.rpow_one, hmpow]
      have hmtheta : m = theta .d3 * (6 * Real.pi ^ 2) ^ (2 / 3 : ℝ) := by
        have ht : theta .d3 = ltRatio 3 ^ (-(2 / 3 : ℝ)) := by
          simpa only [Dim.toNat, Dim.toReal] using theta_eq .d3
        rw [ht, rpow_neg_of_pos _ _ hR]
        dsimp only [m]
        rw [div_eq_mul_inv,
          Real.mul_rpow (by positivity : (0 : ℝ) ≤ 6 * Real.pi ^ 2)
            (by positivity : (0 : ℝ) ≤ (ltRatio 3)⁻¹)]
        ring
      refine ⟨m, hm, legendre_of_coefficient .d3 m hm ?_⟩
      change m - ltRatio 3 * ltConst 1 3 * m ^ (1 + (3 : ℝ) / 2) =
        theta .d3 * weylK 3
      rw [ltConst_one_three, hmpow52, Weyl.weylK_three]
      calc
        _ = (3 / 5 : ℝ) * m := by
          field_simp [hR.ne', Real.pi_ne_zero] <;> ring
        _ = _ := by rw [hmtheta]; ring

/-- The Legendre transform of the classical energy with the constant `R_d`. -/
theorem legendre (d : Dim) : ∃ m : ℝ, 0 < m ∧ ∀ ρ : ℝ, 0 < ρ →
    m * ρ ^ (2 / d.toReal) * ρ - ltRatio d.toNat * ltConst 1 d.toNat * (m * ρ ^ (2 / d.toReal)) ^ (1 + d.toReal / 2) =
      theta d * weylK d.toNat * ρ ^ (1 + 2 / d.toReal) := by
  exact legendre_aux d

/-- `K_d (c/p)^{2/d} θ_d + a p / c` in the variable `q = p ρ_* / c`. -/
theorem energy_in_q (d : Dim) (ha : 0 < exchangeDensity d.toNat) (c p : ℝ) (hc : 0 < c) (hp : 0 < p) :
    theta d * weylK d.toNat * (c / p) ^ (2 / d.toReal) + exchangeDensity d.toNat * p / c =
      kappa d * (d.toReal * theta d * (p * rhoStar d / c) ^ (-(2 / d.toReal)) + 2 * (p * rhoStar d / c)) /
        (d.toReal + 2) := by
  have hd := dim_real_pos d
  have hd2 : 0 < d.toReal + 2 := by linarith
  have hK := weylK_pos d.toNat (dim_nat_ge_one d)
  have hr := (rhoStar_pos d ha).1
  have hbase : 0 < exchangeDensity d.toNat * d.toReal / (2 * weylK d.toNat) := by
    positivity
  have hexp : d.toReal / (d.toReal + 2) * (1 + 2 / d.toReal) = 1 := by
    field_simp [hd.ne', hd2.ne'] <;> ring
  have hpow : rhoStar d * rhoStar d ^ (2 / d.toReal) =
      exchangeDensity d.toNat * d.toReal / (2 * weylK d.toNat) := by
    calc
      rhoStar d * rhoStar d ^ (2 / d.toReal) =
          rhoStar d ^ (1 + 2 / d.toReal) := by
            rw [Real.rpow_add hr, Real.rpow_one]
      _ = exchangeDensity d.toNat * d.toReal / (2 * weylK d.toNat) := by
        unfold rhoStar
        rw [← Real.rpow_mul hbase.le, hexp, Real.rpow_one]
  have haeq : exchangeDensity d.toNat =
      2 * weylK d.toNat / d.toReal * rhoStar d * rhoStar d ^ (2 / d.toReal) := by
    calc
      exchangeDensity d.toNat =
          (2 * weylK d.toNat / d.toReal) *
            (exchangeDensity d.toNat * d.toReal / (2 * weylK d.toNat)) := by
              field_simp [hd.ne', hK.ne'] <;> ring
      _ = 2 * weylK d.toNat / d.toReal * rhoStar d *
          rhoStar d ^ (2 / d.toReal) := by
            rw [← hpow]
            ring
  have hq : 0 < p * rhoStar d / c := by positivity
  have hquot : rhoStar d * (p * rhoStar d / c)⁻¹ = c / p := by
    field_simp [hr.ne', hp.ne', hc.ne'] <;> ring
  have hscale : (c / p) ^ (2 / d.toReal) =
      rhoStar d ^ (2 / d.toReal) *
        (p * rhoStar d / c) ^ (-(2 / d.toReal)) := by
    rw [rpow_neg_of_pos (p * rhoStar d / c) (2 / d.toReal) hq]
    rw [← Real.mul_rpow hr.le
      (by positivity : (0 : ℝ) ≤ (p * rhoStar d / c)⁻¹)]
    rw [hquot]
  rw [hscale, haeq]
  unfold kappa
  field_simp [hd.ne', hd2.ne', hc.ne', hp.ne'] <;> ring

private lemma energy_min_three (q : ℝ) (hq : 0 < q) :
    theta .d3 ^ (3 / 5 : ℝ) * 5 ≤
      3 * theta .d3 * q ^ (-(2 / 3 : ℝ)) + 2 * q := by
  have ht := (theta_pos .d3).1
  let a : ℝ := theta .d3 ^ (1 / 5 : ℝ)
  let x : ℝ := q ^ (1 / 3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos ht _
  have hx : 0 < x := Real.rpow_pos_of_pos hq _
  have ha5 : a ^ 5 = theta .d3 := by
    dsimp only [a]
    rw [rpow_pow_nat_of_nonneg _ _ ht.le 5]
    norm_num
  have ha3 : a ^ 3 = theta .d3 ^ (3 / 5 : ℝ) := by
    dsimp only [a]
    rw [rpow_pow_nat_of_nonneg _ _ ht.le 3]
    norm_num
  have hx3 : x ^ 3 = q := by
    dsimp only [x]
    rw [rpow_pow_nat_of_nonneg _ _ hq.le 3]
    norm_num
  have hcancel : q ^ (-(2 / 3 : ℝ)) * x ^ 2 = 1 := by
    dsimp only [x]
    rw [rpow_pow_nat_of_nonneg _ _ hq.le 2, ← Real.rpow_add hq]
    norm_num
  have hrhs :
      (3 * theta .d3 * q ^ (-(2 / 3 : ℝ)) + 2 * q) * x ^ 2 =
        3 * a ^ 5 + 2 * x ^ 5 := by
    calc
      _ = 3 * theta .d3 * (q ^ (-(2 / 3 : ℝ)) * x ^ 2) +
          2 * q * x ^ 2 := by ring
      _ = 3 * theta .d3 + 2 * q * x ^ 2 := by rw [hcancel]; ring
      _ = 3 * a ^ 5 + 2 * x ^ 3 * x ^ 2 := by rw [ha5, hx3]
      _ = 3 * a ^ 5 + 2 * x ^ 5 := by ring
  apply le_of_mul_le_mul_pos_right (show (0 : ℝ) < x ^ 2 by positivity)
  rw [hrhs, ← ha3]
  have hpoly :
      0 ≤ (x - a) ^ 2 *
        (2 * x ^ 3 + 4 * a * x ^ 2 + 6 * a ^ 2 * x + 3 * a ^ 3) := by
    positivity
  nlinarith [hpoly]

/-- The smallest value of the energy. -/
theorem energy_min (d : Dim) (q : ℝ) (hq : 0 < q) :
    theta d ^ (d.toReal / (d.toReal + 2)) * (d.toReal + 2) ≤ d.toReal * theta d * q ^ (-(2 / d.toReal)) + 2 * q := by
  cases d with
  | d2 =>
      have ht := (theta_pos .d2).1
      have hs : (theta .d2 ^ (1 / 2 : ℝ)) ^ 2 = theta .d2 := by
        rw [rpow_pow_nat_of_nonneg _ _ ht.le 2]
        norm_num
      have hmain : theta .d2 ^ (1 / 2 : ℝ) * 4 ≤
          2 * theta .d2 * q⁻¹ + 2 * q := by
        apply le_of_mul_le_mul_pos_right hq
        have he : (2 * theta .d2 * q⁻¹ + 2 * q) * q =
            2 * theta .d2 + 2 * q ^ 2 := by
          field_simp [hq.ne'] <;> ring
        rw [he]
        nlinarith [sq_nonneg (q - theta .d2 ^ (1 / 2 : ℝ))]
      convert hmain using 1 <;> norm_num [Dim.toReal, Real.rpow_neg_one]
  | d3 =>
      convert energy_min_three q hq using 1 <;> norm_num [Dim.toReal]

private lemma root_two_quadratic {q : ℝ} (hq : q ∈ qRoots .d2) :
    q ^ 2 - 2 * q + theta .d2 = 0 := by
  have he := hq.2
  norm_num only [Dim.toReal, Real.rpow_neg_one] at he
  field_simp [ne_of_gt hq.1] at he
  nlinarith

private lemma q_roots_two_aux :
    qRoots .d2 = {qMinus .d2, qPlus .d2} ∧
      0 < qMinus .d2 ∧ qMinus .d2 < 1 ∧ 1 < qPlus .d2 := by
  let t : ℝ := Real.sqrt (1 - theta .d2)
  let a : ℝ := 1 - t
  let b : ℝ := 1 + t
  have hdisc : 0 < 1 - theta .d2 := by linarith [(theta_pos .d2).2]
  have ht0 : 0 < t := by
    dsimp only [t]
    exact Real.sqrt_pos.2 hdisc
  have htsq : t ^ 2 = 1 - theta .d2 := Real.sq_sqrt hdisc.le
  have ht1 : t < 1 := by
    nlinarith [(theta_pos .d2).1, sq_nonneg (t - 1)]
  have ha0 : 0 < a := by dsimp only [a]; linarith
  have ha1 : a < 1 := by dsimp only [a]; linarith
  have hb0 : 0 < b := by dsimp only [b]; linarith
  have hb1 : 1 < b := by dsimp only [b]; linarith
  have hab : a < b := by dsimp only [a, b]; linarith
  have hmem (q : ℝ) (hq : 0 < q)
      (he : q ^ 2 - 2 * q + theta .d2 = 0) : q ∈ qRoots .d2 := by
    refine ⟨hq, ?_⟩
    norm_num only [Dim.toReal, Real.rpow_neg_one]
    field_simp [hq.ne']
    nlinarith only [he]
  have hamem : a ∈ qRoots .d2 := by
    apply hmem a ha0
    dsimp only [a]
    nlinarith only [htsq]
  have hbmem : b ∈ qRoots .d2 := by
    apply hmem b hb0
    dsimp only [b]
    nlinarith only [htsq]
  have hset : qRoots .d2 = {a, b} := by
    ext q
    constructor
    · intro hq
      have he := root_two_quadratic hq
      have hfac : (q - a) * (q - b) = 0 := by
        dsimp only [a, b]
        nlinarith only [he, htsq]
      have hor : q = a ∨ q = b := by
        rcases mul_eq_zero.mp hfac with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (sub_eq_zero.mp h)
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hor
    · intro hq
      have hor : q = a ∨ q = b := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hq
      rcases hor with rfl | rfl
      · exact hamem
      · exact hbmem
  have hminus : qMinus .d2 = a := by
    simp only [qMinus, hset, csInf_pair, min_eq_left hab.le]
  have hplus : qPlus .d2 = b := by
    simp only [qPlus, hset, csSup_pair, max_eq_right hab.le]
  rw [hminus, hplus]
  exact ⟨hset, ha0, ha1, hb1⟩

private def rootPolyThree (x : ℝ) : ℝ :=
  3 * theta .d3 + 2 * x ^ 5 - 5 * x ^ 2

private lemma rootPolyThree_continuous : Continuous rootPolyThree := by
  unfold rootPolyThree
  fun_prop

private lemma rootPolyThree_deriv (x : ℝ) :
    deriv rootPolyThree x = 10 * x * (x ^ 3 - 1) := by
  have h : HasDerivAt rootPolyThree (10 * x * (x ^ 3 - 1)) x := by
    unfold rootPolyThree
    convert
      (((hasDerivAt_const x (3 * theta .d3)).add
        (((hasDerivAt_id x).pow 5).const_mul 2)).sub
        (((hasDerivAt_id x).pow 2).const_mul 5)) using 1 <;>
      first
      | (funext y; simp <;> ring)
      | (simp <;> ring)
  exact h.deriv

private lemma rootPolyThree_anti :
    StrictAntiOn rootPolyThree (Set.Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    rootPolyThree_continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [rootPolyThree_deriv]
  have hp : x ^ 3 < (1 : ℝ) ^ 3 := by
    gcongr <;> linarith [hx.1, hx.2]
  norm_num only [one_pow] at hp
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) hx.1) (sub_neg.mpr hp)

private lemma rootPolyThree_mono :
    StrictMonoOn rootPolyThree (Set.Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 1)
    rootPolyThree_continuous.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [rootPolyThree_deriv]
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hp : (1 : ℝ) ^ 3 < x ^ 3 := by
    gcongr <;> linarith only [show (1 : ℝ) < x from hx]
  norm_num only [one_pow] at hp
  exact mul_pos (mul_pos (by norm_num) hx0) (sub_pos.mpr hp)

private lemma rootPolyThree_roots :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ b < 2 ∧
      rootPolyThree a = 0 ∧ rootPolyThree b = 0 := by
  have h0 : 0 < rootPolyThree 0 := by
    dsimp [rootPolyThree]
    nlinarith [(theta_pos .d3).1]
  have h1 : rootPolyThree 1 < 0 := by
    dsimp [rootPolyThree]
    nlinarith [(theta_pos .d3).2]
  have h2 : 0 < rootPolyThree 2 := by
    dsimp [rootPolyThree]
    nlinarith [(theta_pos .d3).1]
  have hexA : (0 : ℝ) ∈ rootPolyThree '' Set.Icc 0 1 :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
      rootPolyThree_continuous.continuousOn ⟨h1.le, h0.le⟩
  have hexB : (0 : ℝ) ∈ rootPolyThree '' Set.Icc 1 2 :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
      rootPolyThree_continuous.continuousOn ⟨h1.le, h2.le⟩
  obtain ⟨a, ha, hPa⟩ := hexA
  obtain ⟨b, hb, hPb⟩ := hexB
  have ha0 : 0 < a := by
    by_contra h
    have he : a = 0 := le_antisymm (le_of_not_gt h) ha.1
    rw [he] at hPa
    linarith
  have ha1 : a < 1 := by
    by_contra h
    have he : a = 1 := le_antisymm ha.2 (le_of_not_gt h)
    rw [he] at hPa
    linarith
  have hb1 : 1 < b := by
    by_contra h
    have he : b = 1 := le_antisymm (le_of_not_gt h) hb.1
    rw [he] at hPb
    linarith
  have hb2 : b < 2 := by
    by_contra h
    have he : b = 2 := le_antisymm hb.2 (le_of_not_gt h)
    rw [he] at hPb
    linarith
  exact ⟨a, b, ha0, ha1, hb1, hb2, hPa, hPb⟩

private lemma cube_rpow_one_third (x : ℝ) (hx : 0 ≤ x) :
    (x ^ 3) ^ (1 / 3 : ℝ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma root_three_scale (q : ℝ) (hq : 0 < q) :
    (3 * theta .d3 * q ^ (-(2 / 3 : ℝ)) + 2 * q - 5) *
        (q ^ (1 / 3 : ℝ)) ^ 2 =
      rootPolyThree (q ^ (1 / 3 : ℝ)) := by
  let x : ℝ := q ^ (1 / 3 : ℝ)
  have hx3 : x ^ 3 = q := by
    dsimp only [x]
    rw [rpow_pow_nat_of_nonneg _ _ hq.le 3]
    norm_num
  have hcancel : q ^ (-(2 / 3 : ℝ)) * x ^ 2 = 1 := by
    dsimp only [x]
    rw [rpow_pow_nat_of_nonneg _ _ hq.le 2, ← Real.rpow_add hq]
    norm_num
  change (3 * theta .d3 * q ^ (-(2 / 3 : ℝ)) + 2 * q - 5) * x ^ 2 =
    rootPolyThree x
  unfold rootPolyThree
  calc
    _ = 3 * theta .d3 * (q ^ (-(2 / 3 : ℝ)) * x ^ 2) +
        2 * x ^ 3 * x ^ 2 - 5 * x ^ 2 := by
      rw [hx3]
      ring
    _ = _ := by rw [hcancel]; ring

private lemma root_three_polynomial_iff (q : ℝ) (hq : 0 < q) :
    q ∈ qRoots .d3 ↔ rootPolyThree (q ^ (1 / 3 : ℝ)) = 0 := by
  have hscale := root_three_scale q hq
  have hx : 0 < q ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hq _
  have hx2 : (q ^ (1 / 3 : ℝ)) ^ 2 ≠ 0 := by positivity
  constructor
  · intro hroot
    have he : 3 * theta .d3 * q ^ (-(2 / 3 : ℝ)) + 2 * q = 5 := by
      simpa only [Dim.toReal, show (3 : ℝ) + 2 = 5 by norm_num] using hroot.2
    rw [he] at hscale
    simpa using hscale.symm
  · intro hP
    have hz : (3 * theta .d3 * q ^ (-(2 / 3 : ℝ)) + 2 * q - 5) *
        (q ^ (1 / 3 : ℝ)) ^ 2 = 0 := hscale.trans hP
    have he := (mul_eq_zero.mp hz).resolve_right hx2
    refine ⟨hq, ?_⟩
    change 3 * theta .d3 * q ^ (-(2 / 3 : ℝ)) + 2 * q = (3 : ℝ) + 2
    linarith only [he]

private lemma roots_three_description :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ b < 2 ∧
      rootPolyThree a = 0 ∧ rootPolyThree b = 0 ∧
      qRoots .d3 = {a ^ 3, b ^ 3} := by
  obtain ⟨a, b, ha0, ha1, hb1, hb2, hPa, hPb⟩ := rootPolyThree_roots
  refine ⟨a, b, ha0, ha1, hb1, hb2, hPa, hPb, ?_⟩
  have hb0 : 0 < b := lt_trans zero_lt_one hb1
  have hmem (x : ℝ) (hx : 0 < x) (hPx : rootPolyThree x = 0) :
      x ^ 3 ∈ qRoots .d3 := by
    apply (root_three_polynomial_iff (x ^ 3) (by positivity)).2
    rw [cube_rpow_one_third x hx.le]
    exact hPx
  ext q
  constructor
  · intro hq
    let x : ℝ := q ^ (1 / 3 : ℝ)
    have hx : 0 < x := Real.rpow_pos_of_pos hq.1 _
    have hx3 : x ^ 3 = q := by
      dsimp only [x]
      rw [rpow_pow_nat_of_nonneg _ _ hq.1.le 3]
      norm_num
    have hPx : rootPolyThree x = 0 :=
      (root_three_polynomial_iff q hq.1).1 hq
    have hor : q = a ^ 3 ∨ q = b ^ 3 := by
      rcases le_total x 1 with hx1 | hx1
      · have hxa : x = a :=
          rootPolyThree_anti.injOn ⟨hx.le, hx1⟩ ⟨ha0.le, ha1.le⟩
            (hPx.trans hPa.symm)
        left
        rw [hxa] at hx3
        exact hx3.symm
      · have hxb : x = b :=
          rootPolyThree_mono.injOn hx1 hb1.le (hPx.trans hPb.symm)
        right
        rw [hxb] at hx3
        exact hx3.symm
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hor
  · intro hq
    have hor : q = a ^ 3 ∨ q = b ^ 3 := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hq
    rcases hor with rfl | rfl
    · exact hmem a ha0 hPa
    · exact hmem b hb0 hPb

private lemma q_roots_three_aux :
    qRoots .d3 = {qMinus .d3, qPlus .d3} ∧
      0 < qMinus .d3 ∧ qMinus .d3 < 1 ∧ 1 < qPlus .d3 := by
  obtain ⟨a, b, ha0, ha1, hb1, hb2, hPa, hPb, hset⟩ :=
    roots_three_description
  have hab : a ^ 3 < b ^ 3 := by
    gcongr <;> linarith
  have ha3 : a ^ 3 < 1 := by
    have h : a ^ 3 < (1 : ℝ) ^ 3 := by gcongr
    simpa using h
  have hb3 : 1 < b ^ 3 := by
    have h : (1 : ℝ) ^ 3 < b ^ 3 := by gcongr
    simpa using h
  have hminus : qMinus .d3 = a ^ 3 := by
    simp only [qMinus, hset, csInf_pair, min_eq_left hab.le]
  have hplus : qPlus .d3 = b ^ 3 := by
    simp only [qPlus, hset, csSup_pair, max_eq_right hab.le]
  rw [hminus, hplus]
  exact ⟨hset, by positivity, ha3, hb3⟩

theorem q_roots (d : Dim) :
    qRoots d = {qMinus d, qPlus d} ∧ 0 < qMinus d ∧ qMinus d < 1 ∧ 1 < qPlus d := by
  cases d with
  | d2 => exact q_roots_two_aux
  | d3 => exact q_roots_three_aux

private lemma theta_two_bounds :
    (0.9295 : ℝ) ≤ theta .d2 ∧ theta .d2 < 0.9296 := by
  have ht := (theta_pos .d2).1
  constructor
  · by_contra h
    have hle : theta .d2 ≤ (0.9295 : ℝ) := le_of_lt (lt_of_not_ge h)
    have hp : theta .d2 ^ 2 ≤ (0.9295 : ℝ) ^ 2 := by
      gcongr <;> linarith
    nlinarith [theta_two_sq]
  · by_contra h
    have hle : (0.9296 : ℝ) ≤ theta .d2 := le_of_not_gt h
    have hp : (0.9296 : ℝ) ^ 2 ≤ theta .d2 ^ 2 := by
      gcongr <;> linarith
    nlinarith [theta_two_sq]

private lemma theta_three_bounds :
    (0.9412 : ℝ) ≤ theta .d3 ∧ theta .d3 < 0.9413 := by
  have ht := (theta_pos .d3).1
  have hden : 0 < 729 * Real.pi ^ 2 := by positivity
  have hpiu : Real.pi ^ 2 ≤ (3.141593 : ℝ) ^ 2 := by
    gcongr <;> linarith [Real.pi_lt_d6, Real.pi_pos]
  have hpil : (3.141592 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by
    gcongr <;> linarith [Real.pi_gt_d6]
  have hlo : (0.9412 : ℝ) ^ 3 < theta .d3 ^ 3 := by
    rw [theta_three_cube]
    apply (lt_div_iff₀ hden).2
    nlinarith [hpiu]
  have hhi : theta .d3 ^ 3 < (0.9413 : ℝ) ^ 3 := by
    rw [theta_three_cube]
    apply (div_lt_iff₀ hden).2
    nlinarith [hpil]
  constructor
  · by_contra h
    have hle : theta .d3 ≤ (0.9412 : ℝ) := le_of_lt (lt_of_not_ge h)
    have hp : theta .d3 ^ 3 ≤ (0.9412 : ℝ) ^ 3 := by
      gcongr <;> linarith
    linarith
  · by_contra h
    have hle : (0.9413 : ℝ) ≤ theta .d3 := le_of_not_gt h
    have hp : (0.9413 : ℝ) ^ 3 ≤ theta .d3 ^ 3 := by
      gcongr <;> linarith
    linarith

private lemma roots_two_formula :
    qMinus .d2 = 1 - Real.sqrt (1 - theta .d2) ∧
      qPlus .d2 = 1 + Real.sqrt (1 - theta .d2) := by
  obtain ⟨heq, hm0, hm1, hp1⟩ := q_roots .d2
  have hm : qMinus .d2 ∈ qRoots .d2 := by rw [heq]; simp
  have hp : qPlus .d2 ∈ qRoots .d2 := by rw [heq]; simp
  have hnonneg : 0 ≤ 1 - theta .d2 := by linarith [(theta_pos .d2).2]
  have hs := Real.sq_sqrt hnonneg
  constructor
  · have hd : 1 - qMinus .d2 = Real.sqrt (1 - theta .d2) := by
      apply (sq_eq_sq₀ (by linarith : 0 ≤ 1 - qMinus .d2)
        (Real.sqrt_nonneg _)).mp
      nlinarith [root_two_quadratic hm]
    linarith
  · have hd : qPlus .d2 - 1 = Real.sqrt (1 - theta .d2) := by
      apply (sq_eq_sq₀ (by linarith : 0 ≤ qPlus .d2 - 1)
        (Real.sqrt_nonneg _)).mp
      nlinarith [root_two_quadratic hp]
    linarith

private lemma q_between_two_aux (η : ℝ) (hη : 0 < η) :
    ∃ s : ℝ, 0 < s ∧ ∀ q : ℝ, 0 < q →
      Dim.d2.toReal * theta .d2 * q ^ (-(2 / Dim.d2.toReal)) + 2 * q ≤
          Dim.d2.toReal + 2 + s →
        qMinus .d2 - η ≤ q ∧ q ≤ qPlus .d2 + η := by
  let s : ℝ := min 1 (η ^ 2 / 3)
  have hη2 : 0 < η ^ 2 := by positivity
  have hs0 : 0 < s := by
    dsimp only [s]
    exact lt_min zero_lt_one (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsη : s ≤ η ^ 2 / 3 := min_le_right _ _
  refine ⟨s, hs0, ?_⟩
  intro q hq he
  norm_num only [Dim.toReal, Real.rpow_neg_one] at he
  have hterm : 0 < 2 * theta .d2 * q⁻¹ := by
    have ht := (theta_pos .d2).1
    positivity
  have hq3 : q ≤ 3 := by linarith
  have hpoly : 2 * (q ^ 2 - 2 * q + theta .d2) ≤ s * q := by
    have hh := mul_le_mul_of_nonneg_right he hq.le
    have hmul : (2 * theta .d2 * q⁻¹ + 2 * q) * q =
        2 * theta .d2 + 2 * q ^ 2 := by
      field_simp [hq.ne'] <;> ring
    rw [hmul] at hh
    nlinarith only [hh]
  have hupper : s * q ≤ η ^ 2 := by
    calc
      s * q ≤ s * 3 := mul_le_mul_of_nonneg_left hq3 hs0.le
      _ ≤ η ^ 2 := by linarith only [hsη]
  have hnonneg : 0 ≤ 1 - theta .d2 := by linarith [(theta_pos .d2).2]
  have hsq := Real.sq_sqrt hnonneg
  obtain ⟨hm, hp⟩ := roots_two_formula
  have hfactor :
      q ^ 2 - 2 * q + theta .d2 = (q - qMinus .d2) * (q - qPlus .d2) := by
    rw [hm, hp]
    nlinarith only [hsq]
  have hab : qMinus .d2 < qPlus .d2 :=
    lt_trans (q_roots .d2).2.2.1 (q_roots .d2).2.2.2
  constructor
  · by_contra h
    have hlo : q < qMinus .d2 - η := lt_of_not_ge h
    have ha : η ≤ qMinus .d2 - q := by linarith
    have hb : η ≤ qPlus .d2 - q := by linarith
    have hprod : η ^ 2 ≤ (qMinus .d2 - q) * (qPlus .d2 - q) := by
      simpa only [pow_two] using
        (mul_le_mul ha hb hη.le (show 0 ≤ qMinus .d2 - q by linarith))
    have hlower : η ^ 2 ≤ q ^ 2 - 2 * q + theta .d2 := by
      rw [hfactor]
      nlinarith only [hprod]
    nlinarith only [hpoly, hupper, hlower, hη2]
  · by_contra h
    have hhi : qPlus .d2 + η < q := lt_of_not_ge h
    have ha : η ≤ q - qMinus .d2 := by linarith
    have hb : η ≤ q - qPlus .d2 := by linarith
    have hprod : η ^ 2 ≤ (q - qMinus .d2) * (q - qPlus .d2) := by
      simpa only [pow_two] using
        (mul_le_mul ha hb hη.le (show 0 ≤ q - qMinus .d2 by linarith))
    have hlower : η ^ 2 ≤ q ^ 2 - 2 * q + theta .d2 := by
      rw [hfactor]
      exact hprod
    nlinarith only [hpoly, hupper, hlower, hη2]

private lemma q_between_three_aux (η : ℝ) (hη : 0 < η) :
    ∃ s : ℝ, 0 < s ∧ ∀ q : ℝ, 0 < q →
      Dim.d3.toReal * theta .d3 * q ^ (-(2 / Dim.d3.toReal)) + 2 * q ≤
          Dim.d3.toReal + 2 + s →
        qMinus .d3 - η ≤ q ∧ q ≤ qPlus .d3 + η := by
  obtain ⟨a, b, ha0, ha1, hb1, hb2, hPa, hPb, hset⟩ :=
    roots_three_description
  have hab : a ^ 3 < b ^ 3 := by
    gcongr <;> linarith
  have hminus : qMinus .d3 = a ^ 3 := by
    simp only [qMinus, hset, csInf_pair, min_eq_left hab.le]
  have hplus : qPlus .d3 = b ^ 3 := by
    simp only [qPlus, hset, csSup_pair, max_eq_right hab.le]
  let K : Set ℝ := Set.Icc 0 2 ∩
    ({x : ℝ | x ^ 3 ≤ qMinus .d3 - η} ∪
      {x : ℝ | qPlus .d3 + η ≤ x ^ 3})
  have hclosed :
      IsClosed ({x : ℝ | x ^ 3 ≤ qMinus .d3 - η} ∪
        {x : ℝ | qPlus .d3 + η ≤ x ^ 3}) :=
    (isClosed_le (by fun_prop) continuous_const).union
      (isClosed_le continuous_const (by fun_prop))
  have hcompact : IsCompact K := by
    dsimp only [K]
    first
    | exact isCompact_Icc.inter_right hclosed
    | exact isCompact_Icc.inter_left hclosed
    | exact isCompact_Icc.of_isClosed_subset
        (isClosed_Icc.inter hclosed) (by intro x hx; exact hx.1)
  have hKpos (x : ℝ) (hx : x ∈ K) : 0 < rootPolyThree x := by
    rcases hx with ⟨hxI, hxL | hxR⟩
    · change x ^ 3 ≤ qMinus .d3 - η at hxL
      rw [hminus] at hxL
      have hxa : x < a := by
        by_contra h
        have hax : a ≤ x := le_of_not_gt h
        have hc : a ^ 3 ≤ x ^ 3 := by
          gcongr
        linarith
      have hp := rootPolyThree_anti
        ⟨hxI.1, le_trans hxa.le ha1.le⟩ ⟨ha0.le, ha1.le⟩ hxa
      rwa [hPa] at hp
    · change qPlus .d3 + η ≤ x ^ 3 at hxR
      rw [hplus] at hxR
      have hbx : b < x := by
        by_contra h
        have hxb : x ≤ b := le_of_not_gt h
        have hc : x ^ 3 ≤ b ^ 3 := by
          gcongr <;> linarith [hxI.1]
        linarith
      have hp := rootPolyThree_mono hb1.le (le_trans hb1.le hbx.le) hbx
      rwa [hPb] at hp
  have hsep : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
      ∀ x : ℝ, x ∈ Set.Icc 0 2 → rootPolyThree x ≤ 4 * s → x ∉ K := by
    by_cases hne : K.Nonempty
    · obtain ⟨z, hz, hm⟩ :=
        hcompact.exists_isMinOn hne rootPolyThree_continuous.continuousOn
      have hzpos := hKpos z hz
      let s : ℝ := min 1 (rootPolyThree z / 8)
      have hs0 : 0 < s := lt_min zero_lt_one (by positivity)
      have hs1 : s ≤ 1 := min_le_left _ _
      have hsz : s ≤ rootPolyThree z / 8 := min_le_right _ _
      refine ⟨s, hs0, hs1, ?_⟩
      intro x hxI hxP hxK
      have hzmin : rootPolyThree z ≤ rootPolyThree x := by
        first
        | exact hm hxK
        | exact hm x hxK
      linarith only [hzpos, hsz, hxP, hzmin]
    · refine ⟨1, zero_lt_one, le_rfl, ?_⟩
      intro x hxI hxP hxK
      exact hne ⟨x, hxK⟩
  obtain ⟨s, hs0, hs1, hsep⟩ := hsep
  refine ⟨s, hs0, ?_⟩
  intro q hq he
  have he' : 3 * theta .d3 * q ^ (-(2 / 3 : ℝ)) + 2 * q ≤ 5 + s := by
    simpa only [Dim.toReal, show (3 : ℝ) + 2 = 5 by norm_num] using he
  let x : ℝ := q ^ (1 / 3 : ℝ)
  have hx : 0 < x := Real.rpow_pos_of_pos hq _
  have hx3 : x ^ 3 = q := by
    dsimp only [x]
    rw [rpow_pow_nat_of_nonneg _ _ hq.le 3]
    norm_num
  have hterm : 0 < 3 * theta .d3 * q ^ (-(2 / 3 : ℝ)) := by
    have ht := (theta_pos .d3).1
    positivity
  have hq3 : q ≤ 3 := by linarith
  have hxle : x ≤ 2 := by
    by_contra h
    have hlarge : (2 : ℝ) < x := lt_of_not_ge h
    have hc : (2 : ℝ) ^ 3 < x ^ 3 := by
      gcongr
    nlinarith only [hc, hx3, hq3]
  have hxI : x ∈ Set.Icc (0 : ℝ) 2 := ⟨hx.le, hxle⟩
  have hx2 : x ^ 2 ≤ 4 := by nlinarith only [hx.le, hxle]
  have hscale := root_three_scale q hq
  change (3 * theta .d3 * q ^ (-(2 / 3 : ℝ)) + 2 * q - 5) * x ^ 2 =
    rootPolyThree x at hscale
  have hPE : rootPolyThree x ≤ s * x ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right he' (sq_nonneg x)
    nlinarith only [hh, hscale]
  have hbound : rootPolyThree x ≤ 4 * s := by
    have hh := mul_le_mul_of_nonneg_left hx2 hs0.le
    nlinarith only [hPE, hh]
  have hnot : x ∉ K := hsep x hxI hbound
  constructor
  · by_contra h
    apply hnot
    refine ⟨hxI, Or.inl ?_⟩
    change x ^ 3 ≤ qMinus .d3 - η
    rw [hx3]
    exact (lt_of_not_ge h).le
  · by_contra h
    apply hnot
    refine ⟨hxI, Or.inr ?_⟩
    change qPlus .d3 + η ≤ x ^ 3
    rw [hx3]
    exact (lt_of_not_ge h).le

/-- Values of `q` with almost the energy `d + 2` lie almost between the two solutions. -/
theorem q_between (d : Dim) (η : ℝ) (hη : 0 < η) : ∃ s : ℝ, 0 < s ∧ ∀ q : ℝ, 0 < q →
    d.toReal * theta d * q ^ (-(2 / d.toReal)) + 2 * q ≤ d.toReal + 2 + s → qMinus d - η ≤ q ∧ q ≤ qPlus d + η := by
  cases d with
  | d2 => exact q_between_two_aux η hη
  | d3 => exact q_between_three_aux η hη

private lemma q_two_bounds :
    (0.734 : ℝ) ≤ qMinus .d2 ∧ qPlus .d2 ≤ 1.266 := by
  have hnonneg : 0 ≤ 1 - theta .d2 := by linarith [(theta_pos .d2).2]
  have hs : Real.sqrt (1 - theta .d2) ≤ (0.266 : ℝ) := by
    by_contra h
    have hle : (0.266 : ℝ) ≤ Real.sqrt (1 - theta .d2) :=
      le_of_lt (lt_of_not_ge h)
    have hp : (0.266 : ℝ) ^ 2 ≤ (Real.sqrt (1 - theta .d2)) ^ 2 := by
      gcongr <;> linarith
    nlinarith [Real.sq_sqrt hnonneg, theta_two_bounds.1]
  obtain ⟨hm, hp⟩ := roots_two_formula
  constructor <;> linarith

private lemma root_three_bounds {q : ℝ} (hq : q ∈ qRoots .d3) :
    (0.687 : ℝ) ≤ q ∧ q ≤ 1.337 := by
  let x : ℝ := q ^ (1 / 3 : ℝ)
  have hx : 0 < x := Real.rpow_pos_of_pos hq.1 _
  have hx3 : x ^ 3 = q := by
    dsimp only [x]
    rw [rpow_pow_nat_of_nonneg _ _ hq.1.le 3]
    norm_num
  have hcancel : q ^ (-(2 / 3 : ℝ)) * x ^ 2 = 1 := by
    dsimp only [x]
    rw [rpow_pow_nat_of_nonneg _ _ hq.1.le 2, ← Real.rpow_add hq.1]
    norm_num
  have he : 3 * theta .d3 * q ^ (-(2 / 3 : ℝ)) + 2 * q = 5 := by
    simpa only [Dim.toReal, show (3 : ℝ) + 2 = 5 by norm_num] using hq.2
  have hscaled :
      (3 * theta .d3 * q ^ (-(2 / 3 : ℝ)) + 2 * q) * x ^ 2 =
        3 * theta .d3 + 2 * x ^ 5 := by
    calc
      _ = 3 * theta .d3 * (q ^ (-(2 / 3 : ℝ)) * x ^ 2) +
          2 * q * x ^ 2 := by ring
      _ = 3 * theta .d3 + 2 * x ^ 3 * x ^ 2 := by
        rw [hcancel, hx3]
        ring
      _ = 3 * theta .d3 + 2 * x ^ 5 := by ring
  rw [he] at hscaled
  have hroot : 3 * theta .d3 = 5 * x ^ 2 - 2 * x ^ 5 := by
    linarith
  constructor
  · by_contra h
    have hsmall : q < (0.687 : ℝ) := lt_of_not_ge h
    have hxr : x ≤ (0.8824 : ℝ) := by
      by_contra h
      have hxlarge : (0.8824 : ℝ) ≤ x := le_of_lt (lt_of_not_ge h)
      have hcube : (0.8824 : ℝ) ^ 3 ≤ x ^ 3 := by
        gcongr <;> linarith
      nlinarith only [hcube, hx3, hsmall]
    have hB :
        0 ≤ 5 * (0.8824 : ℝ) - 2 * (0.8824 : ℝ) ^ 4 +
          (5 - 8 * (0.8824 : ℝ) ^ 3) * x := by
      nlinarith only [hxr]
    have hprod :
        0 ≤ ((0.8824 : ℝ) - x) *
          (5 * (0.8824 : ℝ) - 2 * (0.8824 : ℝ) ^ 4 +
            (5 - 8 * (0.8824 : ℝ) ^ 3) * x) :=
      mul_nonneg (sub_nonneg.mpr hxr) hB
    have hrest :
        0 ≤ 2 * x * (x - (0.8824 : ℝ)) ^ 2 *
          (x ^ 2 + 2 * (0.8824 : ℝ) * x + 3 * (0.8824 : ℝ) ^ 2) := by
      positivity
    nlinarith only [hroot, theta_three_bounds.1, hprod, hrest]
  · by_contra h
    have hlarge : (1.337 : ℝ) < q := lt_of_not_ge h
    have hxr : (1.1016 : ℝ) ≤ x := by
      by_contra h
      have hxsmall : x ≤ (1.1016 : ℝ) := le_of_lt (lt_of_not_ge h)
      have hcube : x ^ 3 ≤ (1.1016 : ℝ) ^ 3 := by
        gcongr <;> linarith
      nlinarith only [hcube, hx3, hlarge]
    have hB :
        5 * (1.1016 : ℝ) - 2 * (1.1016 : ℝ) ^ 4 +
          (5 - 8 * (1.1016 : ℝ) ^ 3) * x ≤ 0 := by
      nlinarith only [hxr]
    have hprod :
        0 ≤ (x - (1.1016 : ℝ)) *
          (-(5 * (1.1016 : ℝ) - 2 * (1.1016 : ℝ) ^ 4 +
            (5 - 8 * (1.1016 : ℝ) ^ 3) * x)) :=
      mul_nonneg (sub_nonneg.mpr hxr) (neg_nonneg.mpr hB)
    have hrest :
        0 ≤ 2 * x * (x - (1.1016 : ℝ)) ^ 2 *
          (x ^ 2 + 2 * (1.1016 : ℝ) * x + 3 * (1.1016 : ℝ) ^ 2) := by
      positivity
    nlinarith only [hroot, theta_three_bounds.1, hprod, hrest]

private lemma q_three_bounds :
    (0.687 : ℝ) ≤ qMinus .d3 ∧ qPlus .d3 ≤ 1.337 := by
  have heq := (q_roots .d3).1
  have hm : qMinus .d3 ∈ qRoots .d3 := by rw [heq]; simp
  have hp : qPlus .d3 ∈ qRoots .d3 := by rw [heq]; simp
  exact ⟨(root_three_bounds hm).1, (root_three_bounds hp).2⟩

theorem numbers :
    (0.9295 ≤ theta .d2 ∧ theta .d2 < 0.9296) ∧ (0.9412 ≤ theta .d3 ∧ theta .d3 < 0.9413) ∧
    0.964 < theta .d2 ^ (1 / 2 : ℝ) ∧ 0.964 < theta .d3 ^ (3 / 5 : ℝ) ∧
    (0.734 ≤ qMinus .d2 ∧ qPlus .d2 ≤ 1.266) ∧ (0.687 ≤ qMinus .d3 ∧ qPlus .d3 ≤ 1.337) ∧
    qMinus .d2 = 1 - Real.sqrt (1 - theta .d2) ∧ qPlus .d2 = 1 + Real.sqrt (1 - theta .d2) := by
  refine ⟨theta_two_bounds, theta_three_bounds, ?_, ?_, q_two_bounds,
    q_three_bounds, roots_two_formula.1, roots_two_formula.2⟩
  · have ht := (theta_pos .d2).1
    have hu : 0 ≤ theta .d2 ^ (1 / 2 : ℝ) := by positivity
    have he : (theta .d2 ^ (1 / 2 : ℝ)) ^ 2 = theta .d2 := by
      rw [rpow_pow_nat_of_nonneg _ _ ht.le 2]
      norm_num
    by_contra h
    have hle : theta .d2 ^ (1 / 2 : ℝ) ≤ (0.964 : ℝ) := le_of_not_gt h
    have hp : (theta .d2 ^ (1 / 2 : ℝ)) ^ 2 ≤ (0.964 : ℝ) ^ 2 := by
      gcongr <;> linarith
    nlinarith [theta_two_bounds.1]
  · have ht := (theta_pos .d3).1
    have hu : 0 ≤ theta .d3 ^ (3 / 5 : ℝ) := by positivity
    have he : (theta .d3 ^ (3 / 5 : ℝ)) ^ 5 = theta .d3 ^ 3 := by
      rw [rpow_pow_nat_of_nonneg _ _ ht.le 5]
      norm_num
    have hlo : (0.9412 : ℝ) ^ 3 ≤ theta .d3 ^ 3 := by
      gcongr <;> linarith [theta_three_bounds.1]
    by_contra h
    have hle : theta .d3 ^ (3 / 5 : ℝ) ≤ (0.964 : ℝ) := le_of_not_gt h
    have hp : (theta .d3 ^ (3 / 5 : ℝ)) ^ 5 ≤ (0.964 : ℝ) ^ 5 := by
      gcongr <;> linarith
    nlinarith

end HubbardDoping
