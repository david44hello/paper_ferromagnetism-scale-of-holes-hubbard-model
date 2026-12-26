-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib

/-! # The logarithmic cutoff angle

`tau ε K v` is `1` for amplitudes `v` below `ε e^{-K}`, `0` above `ε`, and linear in `log v` in between. -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.PhaseCutoff

/-- Logarithmic ramp between the amplitudes `ε e^{-K}` and `ε`. -/
def tau (ε K v : ℝ) : ℝ := if v ≤ 0 then 1 else min 1 (max 0 ((Real.log ε - Real.log v) / K))

lemma tau_nonneg (ε K v : ℝ) : 0 ≤ tau ε K v := by
  unfold tau
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (le_max_left _ _)

lemma tau_le_one (ε K v : ℝ) : tau ε K v ≤ 1 := by
  unfold tau
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma tau_low {ε K v : ℝ} (hε : 0 < ε) (hK : 0 < K) (h : v ≤ ε * Real.exp (-K)) : tau ε K v = 1 := by
  unfold tau
  split_ifs with h0
  · rfl
  · have hv : 0 < v := not_le.mp h0
    have h1 : Real.log v ≤ Real.log ε - K := by
      have := Real.log_le_log hv h
      rwa [Real.log_mul hε.ne' (Real.exp_pos _).ne', Real.log_exp, ← sub_eq_add_neg] at this
    have h2 : 1 ≤ (Real.log ε - Real.log v) / K := by
      rw [le_div_iff₀ hK]; linarith
    rw [max_eq_right (zero_le_one.trans h2), min_eq_left h2]

lemma tau_high {ε K v : ℝ} (hε : 0 < ε) (hK : 0 < K) (h : ε ≤ v) : tau ε K v = 0 := by
  have hv : 0 < v := hε.trans_le h
  have h1 : (Real.log ε - Real.log v) / K ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [Real.log_le_log hε h]) hK.le
  unfold tau
  rw [ite_eq_right (not_le.mpr hv), max_eq_left h1, min_eq_right zero_le_one]

/-- The logarithmic mean is at least the geometric mean. -/
lemma mul_log_sub_sq_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    s * t * (Real.log s - Real.log t) ^ 2 ≤ (s - t) ^ 2 := by
  set u : ℝ := (Real.log s - Real.log t) / 2 with hu
  have h1 : u ^ 2 ≤ Real.sinh u ^ 2 := by
    rw [sq_le_sq, Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg u)
  have h2 : Real.exp (u + u) = s / t := by
    rw [hu, add_halves, Real.exp_sub, Real.exp_log hs, Real.exp_log ht]
  have h3 : Real.exp (-u + -u) = t / s := by
    rw [← neg_add, Real.exp_neg, h2, inv_div]
  have h4 : 4 * Real.sinh u ^ 2 = s / t + t / s - 2 := by
    rw [← h2, ← h3, Real.sinh_eq, Real.exp_add, Real.exp_add]
    have : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (-2) * this
  have h5 : s * t * (4 * Real.sinh u ^ 2) = (s - t) ^ 2 := by
    rw [h4]; field_simp; ring
  calc s * t * (Real.log s - Real.log t) ^ 2 = s * t * (4 * u ^ 2) := by rw [hu]; ring
    _ ≤ s * t * (4 * Real.sinh u ^ 2) := by gcongr
    _ = _ := h5

lemma tau_step {ε K s t : ℝ} (hK : 0 < K) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s * t * (tau ε K s - tau ε K t) ^ 2 ≤ (s - t) ^ 2 / K ^ 2 := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_mul, zero_mul]; positivity
  rcases ht.eq_or_lt with rfl | ht
  · rw [mul_zero, zero_mul]; positivity
  have h1 : |tau ε K s - tau ε K t| ≤ |(Real.log s - Real.log t) / K| := by
    unfold tau
    rw [ite_eq_right (not_le.mpr hs), ite_eq_right (not_le.mpr ht)]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    refine max_le (abs_nonneg _) ((abs_max_sub_max_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero]
    refine max_le (abs_nonneg _) (le_of_eq ?_)
    rw [← abs_neg]
    congr 1
    ring
  have h2 : (tau ε K s - tau ε K t) ^ 2 ≤ ((Real.log s - Real.log t) / K) ^ 2 := sq_le_sq.mpr h1
  calc s * t * (tau ε K s - tau ε K t) ^ 2 ≤ s * t * ((Real.log s - Real.log t) / K) ^ 2 := by gcongr
    _ = s * t * (Real.log s - Real.log t) ^ 2 / K ^ 2 := by rw [div_pow]; ring
    _ ≤ _ := by gcongr; exact mul_log_sub_sq_le hs ht

/-- Change of the angle `γ (π/2) τ(v)` along a bond, weighted by the amplitudes. -/
lemma angle_step {ε K s t a b w : ℝ} (hε : 0 < ε) (hK : 0 < K) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hab : |a - b| ≤ w) :
    s * t * (a * (Real.pi / 2 * tau ε K s) - b * (Real.pi / 2 * tau ε K t)) ^ 2 ≤
      Real.pi ^ 2 / 2 * ((s - t) ^ 2 / K ^ 2 + ε ^ 2 * w ^ 2) := by
  have hst := mul_nonneg hs ht
  have hstep := tau_step (ε := ε) hK hs ht
  have hπ := sq_nonneg Real.pi
  have e0 : 0 ≤ Real.pi ^ 2 / 2 * (ε ^ 2 * w ^ 2) := by positivity
  have e1 : 0 ≤ Real.pi ^ 2 / 2 * ((s - t) ^ 2 / K ^ 2) := by positivity
  set p := tau ε K s with hp
  set q := tau ε K t with hq
  have hp0 : 0 ≤ p := tau_nonneg _ _ _
  have hq0 : 0 ≤ q := tau_nonneg _ _ _
  have hq1 : q ≤ 1 := tau_le_one _ _ _
  have hmain : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → s * t * (c * (p - q)) ^ 2 ≤ (s - t) ^ 2 / K ^ 2 := by
    intro c h0 h1
    have h2 : c ^ 2 ≤ 1 := pow_le_one₀ h0 h1
    have h3 : 0 ≤ s * t * (p - q) ^ 2 := by positivity
    calc s * t * (c * (p - q)) ^ 2 = c ^ 2 * (s * t * (p - q) ^ 2) := by ring
      _ ≤ 1 * (s * t * (p - q) ^ 2) := by gcongr
      _ ≤ _ := by rw [one_mul]; exact hstep
  rcases le_or_gt ε t with h | h
  · have hq' : q = 0 := tau_high hε hK h
    have h1 := hmain a ha.1 ha.2
    rw [hq'] at h1 ⊢
    nlinarith
  rcases le_or_gt ε s with h' | h'
  · have hp' : p = 0 := tau_high hε hK h'
    have h1 := hmain b hb.1 hb.2
    rw [hp'] at h1 ⊢
    nlinarith
  have h1 := hmain a ha.1 ha.2
  have h2 : (q * (a - b)) ^ 2 ≤ w ^ 2 := by
    rw [mul_pow]
    have h3 : (a - b) ^ 2 ≤ w ^ 2 := sq_le_sq' (abs_le.mp hab).1 (abs_le.mp hab).2
    have h4 : q ^ 2 ≤ 1 := pow_le_one₀ hq0 hq1
    nlinarith [sq_nonneg (a - b), sq_nonneg q]
  have h3 : s * t * (q * (a - b)) ^ 2 ≤ ε ^ 2 * w ^ 2 := by
    have h4 : s * t ≤ ε ^ 2 := by nlinarith
    exact mul_le_mul h4 h2 (sq_nonneg _) (sq_nonneg _)
  have h4 : (a * (Real.pi / 2 * p) - b * (Real.pi / 2 * q)) ^ 2 ≤
      Real.pi ^ 2 / 2 * ((a * (p - q)) ^ 2 + (q * (a - b)) ^ 2) := by
    have : a * (Real.pi / 2 * p) - b * (Real.pi / 2 * q) =
        Real.pi / 2 * (a * (p - q) + q * (a - b)) := by ring
    rw [this, mul_pow]
    have h5 : (a * (p - q) + q * (a - b)) ^ 2 ≤ 2 * ((a * (p - q)) ^ 2 + (q * (a - b)) ^ 2) := by
      nlinarith [sq_nonneg (a * (p - q) - q * (a - b))]
    calc (Real.pi / 2) ^ 2 * (a * (p - q) + q * (a - b)) ^ 2
        ≤ (Real.pi / 2) ^ 2 * (2 * ((a * (p - q)) ^ 2 + (q * (a - b)) ^ 2)) := by gcongr
      _ = _ := by ring
  calc s * t * (a * (Real.pi / 2 * p) - b * (Real.pi / 2 * q)) ^ 2
      ≤ s * t * (Real.pi ^ 2 / 2 * ((a * (p - q)) ^ 2 + (q * (a - b)) ^ 2)) := by gcongr
    _ = Real.pi ^ 2 / 2 * (s * t * (a * (p - q)) ^ 2 + s * t * (q * (a - b)) ^ 2) := by ring
    _ ≤ _ := by gcongr

end HubbardCoexistence.Phys.PhaseCutoff
