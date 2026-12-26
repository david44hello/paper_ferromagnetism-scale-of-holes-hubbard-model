-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Body.Vec
public import HubbardTexture.Body.Coord

/-! # The potential, and the directions of the cells -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open scoped ComplexConjugate
open HubbardDoping.Spin HubbardDoping.Body

variable {L : ℕ} [NeZero L]

/-- The complex conjugate of the direction of the cell of `x`. -/
def cbar (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (x : T3 L) (i : Fin 2) : ℂ :=
  conj (dirVec (ω (cellIdx l v x)).1 i)

theorem cbar_unit (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (x : T3 L) : ip (cbar l v ω x) (cbar l v ω x) = 1 := by
  have h := dirVec_unit (ω (cellIdx l v x)).1
  simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def] at h
  simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, cbar, Complex.conj_conj]
  rw [← h]
  ring

theorem bondPhase_unit (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (a : Fin 3) (x : T3 L) :
    ‖bondPhase l v ω a x‖ = 1 := by
  unfold bondPhase
  split_ifs with h
  · simp
  · unfold wallPhase
    split_ifs with h'
    · simp
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h')]

theorem cellAngle_nonneg (ω : T3 L → Label (T3 L)) (I I' : T3 L) : 0 ≤ cellAngle ω I I' := by
  have h1 := dirVec_unit (ω I).1
  have h2 := dirVec_unit (ω I').1
  unfold cellAngle angle
  generalize dirVec (ω I).1 = u at *
  generalize dirVec (ω I').1 = w at *
  have e1 : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := by
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.conj_mul'] at h1
    exact_mod_cast h1
  have e2 : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 1 := by
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.conj_mul'] at h2
    exact_mod_cast h2
  have e3 : ‖ip u w‖ ^ 2 + ‖u 0 * w 1 - u 1 * w 0‖ ^ 2 = (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) := by
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [e1, e2] at e3
  have : 0 ≤ ‖u 0 * w 1 - u 1 * w 0‖ ^ 2 := sq_nonneg _
  linarith

theorem potV_nonneg (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (a : Fin 3) (x : T3 L) :
    0 ≤ potV κ l v Y ω a x := by
  unfold potV
  split_ifs
  · exact div_nonneg (cellAngle_nonneg _ _ _) (sq_nonneg _)
  · exact le_rfl

theorem potV_le (κ : ℝ) (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (a : Fin 3)
    (x : T3 L) : potV κ l v Y ω a x ≤ κ ^ 2 / (l : ℝ) ^ 2 := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hI : (wallL l v a x a).val < L / l := by
    unfold wallL
    split_ifs
    · exact cellIdx_val_lt l hl hL v x a
    · exact (nxt_prv_val_lt l hl hL _ a (cellIdx_val_lt l hl hL v x a)).2
  have hg : (l : ℝ) ≤ gapLen l (wallL l v a x) a := by exact_mod_cast gapLen_ge l hl hL _ a hI
  unfold potV
  split_ifs with h
  · exact div_le_div₀ (sq_nonneg _) h.2.2.2 (by positivity) (pow_le_pow_left₀ hl0.le hg 2)
  · positivity

/-- On one cell the potential depends only on the coordinate in the direction `a`. -/
theorem potV_layer (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (a : Fin 3) (x x' : T3 L)
    (h : cellIdx l v x = cellIdx l v x') (ha : x a = x' a) : potV κ l v Y ω a x = potV κ l v Y ω a x' := by
  have h1 : cellPos l v a x = cellPos l v a x' := by unfold cellPos; rw [h, ha]
  have h2 : wallL l v a x = wallL l v a x' := by
    unfold wallL Behind
    rw [h, h1]
  unfold potV
  rw [h2]

end HubbardTexture
