-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Limit.Defs
public import HubbardPlane.Pair.Time

/-! # Lemma A.4 for one pair of sites

`P` and `P'` are projections of rank one, `u` and `v` are the values of a function at two sites `x` and `x + k`. The contribution of
the pair to the form of Section 5 is at most the term of the bounded form. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardTexture (IsProj)
open scoped Matrix ComplexConjugate

/-! ### Vectors of `ℂ²` -/

theorem star_mul_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem dot_self_re (u : Fin 2 → ℂ) : (star u ⬝ᵥ u).re = sq2 u := by
  simp only [sq2, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.add_re, star_mul_re]

private theorem sq2_nonneg (u : Fin 2 → ℂ) : 0 ≤ sq2 u := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq2_zero : sq2 0 = 0 := by simp [sq2]

theorem sq2_neg (u : Fin 2 → ℂ) : sq2 (-u) = sq2 u := by simp [sq2]

theorem sq2_sub (u v : Fin 2 → ℂ) : sq2 (u - v) = sq2 u + sq2 v - 2 * (star v ⬝ᵥ u).re := by
  have h : ∀ a b : ℂ, ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (star b * a).re := by
    intro a b
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im]
    ring
  simp only [sq2, dotProduct, Fin.sum_univ_two, Pi.star_apply, Pi.sub_apply, Complex.add_re, h]
  ring

theorem dot_re_symm (u v : Fin 2 → ℂ) : (star u ⬝ᵥ v).re = (star v ⬝ᵥ u).re := by
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def, Complex.add_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

theorem dot_adj {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : Aᴴ = A) (u v : Fin 2 → ℂ) :
    star u ⬝ᵥ A *ᵥ v = star (A *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.star_mulVec, hA, Matrix.dotProduct_mulVec]

theorem dot_proj_re {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsProj A) (u : Fin 2 → ℂ) :
    (star u ⬝ᵥ A *ᵥ u).re = sq2 (A *ᵥ u) := by
  have h1 : A *ᵥ (A *ᵥ u) = A *ᵥ u := by rw [Matrix.mulVec_mulVec, hA.2]
  calc (star u ⬝ᵥ A *ᵥ u).re = (star u ⬝ᵥ A *ᵥ (A *ᵥ u)).re := by rw [h1]
    _ = (star (A *ᵥ u) ⬝ᵥ (A *ᵥ u)).re := by rw [dot_adj hA.1 u (A *ᵥ u)]
    _ = sq2 (A *ᵥ u) := dot_self_re _

/-- `‖v - P v‖² = ‖v‖² - ‖P v‖²` for a projection. -/
theorem sq2_sub_proj {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsProj A) (v : Fin 2 → ℂ) :
    sq2 (v - A *ᵥ v) = sq2 v - sq2 (A *ᵥ v) := by
  rw [sq2_sub, ← dot_adj hA.1, dot_proj_re hA]; ring

/-- If `P` has rank one and `P u = u`, then `‖P' u‖² = tr(P P') ‖u‖²`. -/
theorem sq2_proj_mulVec {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsProj A) (ht : A.trace = 1) (hB : IsProj B) {u : Fin 2 → ℂ}
    (hu : A *ᵥ u = u) : sq2 (B *ᵥ u) = (1 - projDist A B) * sq2 u := by
  have e0 : A 0 0 * u 0 + A 0 1 * u 1 = u 0 := by
    have := congrFun hu 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have e1 : A 1 0 * u 0 + A 1 1 * u 1 = u 1 := by
    have := congrFun hu 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have t : A 0 0 + A 1 1 = 1 := by rw [← ht, Matrix.trace_fin_two]
  have hh : ∀ a b, conj (A a b) = A b a := fun a b => by
    have := congrFun (congrFun hA.1 b) a
    rwa [Matrix.conjTranspose_apply] at this
  have c0 : A 0 0 * conj (u 0) + A 1 0 * conj (u 1) = conj (u 0) := by
    have := congrArg conj e0
    simpa only [map_add, map_mul, hh] using this
  have c1 : A 0 1 * conj (u 0) + A 1 1 * conj (u 1) = conj (u 1) := by
    have := congrArg conj e1
    simpa only [map_add, map_mul, hh] using this
  have hS : ((sq2 u : ℝ) : ℂ) = u 0 * conj (u 0) + u 1 * conj (u 1) := by
    rw [sq2, Fin.sum_univ_two, Complex.mul_conj', Complex.mul_conj']; push_cast; ring
  have key : (A * B).trace * ((sq2 u : ℝ) : ℂ) = star u ⬝ᵥ B *ᵥ u := by
    rw [hS, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Complex.star_def]
    linear_combination B 0 0 * (-conj (u 1) * e1 + u 0 * c0 + u 1 * conj (u 1) * t) +
      B 1 0 * (u 0 * c1 + conj (u 1) * e0 - u 0 * conj (u 1) * t) +
      B 0 1 * (u 1 * c0 + conj (u 0) * e1 - u 1 * conj (u 0) * t) +
      B 1 1 * (-conj (u 0) * e0 + u 1 * c1 + u 0 * conj (u 0) * t)
  rw [← dot_proj_re hB, ← key, Complex.re_mul_ofReal, projDist]; ring

theorem projDist_symm (A B : Matrix (Fin 2) (Fin 2) ℂ) : projDist A B = projDist B A := by
  rw [projDist, projDist, Matrix.trace_mul_comm]

/-! ### The matrix `N = 2 P - 1` -/

/-- `⟨v, N v⟩` with `N = 2 P - tr P`. -/
def formN (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) : ℝ := (star v ⬝ᵥ signN A *ᵥ v).re

theorem formN_zero (v : Fin 2 → ℂ) : formN 0 v = 0 := by simp [formN, signN]

theorem formN_vec_zero (A : Matrix (Fin 2) (Fin 2) ℂ) : formN A 0 = 0 := by simp [formN]

theorem formN_proj {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsProj A) (ht : A.trace = 1) (v : Fin 2 → ℂ) :
    formN A v = 2 * sq2 (A *ᵥ v) - sq2 v := by
  have h : star v ⬝ᵥ signN A *ᵥ v = 2 * (star v ⬝ᵥ A *ᵥ v) - star v ⬝ᵥ v := by
    rw [signN, ht, one_smul, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [formN, h, Complex.sub_re, dot_self_re, ← dot_proj_re hA]
  simp

/-- `𝒯 N 𝒯⁻¹ = -N`: the form of `N` changes its sign if `v` is replaced by `𝒯 v`. -/
theorem formN_trev (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) : formN A (trev v) = -formN A v := by
  have h : star (trev v) ⬝ᵥ signN A *ᵥ trev v = -(star v ⬝ᵥ signN A *ᵥ v) := by
    have t : signN A 0 0 + signN A 1 1 = 0 := by
      simp [signN, Matrix.trace_fin_two]; ring
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Complex.star_def, trev, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_neg, Complex.conj_conj]
    linear_combination (v 0 * conj (v 0) + v 1 * conj (v 1)) * t
  rw [formN, h, Complex.neg_re, formN]

/-! ### The three kinds of pairs -/

theorem alpha0_eq : alpha0 = 1 - theta0 := by norm_num [alpha0, theta0]

/-- Both sites lie in `Ω`. For `‖P - P'‖ ≤ δ` both sides are equal. -/
theorem pair_both (δ : ℝ) {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsProj A) (hB : IsProj B) (tA : A.trace = 1) (tB : B.trace = 1)
    {u v : Fin 2 → ℂ} (hu : A *ᵥ u = u) (hv : B *ᵥ v = v) :
    sq2 (v - u) - theta0 / 4 * (sq2 u + sq2 v - formN A v - formN B u) ≤ formXY δ A B (v - u) := by
  have h1 : sq2 (v - u) - sq2 (A *ᵥ (v - u)) = sq2 v - sq2 (A *ᵥ v) := by
    rw [← sq2_sub_proj hA, ← sq2_sub_proj hA, Matrix.mulVec_sub, hu, sub_sub_sub_cancel_right]
  have h2 : sq2 (v - u) - sq2 (B *ᵥ (v - u)) = sq2 u - sq2 (B *ᵥ u) := by
    rw [← sq2_sub_proj hB, ← sq2_sub_proj hB, Matrix.mulVec_sub, hv, ← sq2_neg (u - B *ᵥ u)]
    congr 1; abel
  have h3 : 0 ≤ sq2 v - sq2 (A *ᵥ v) := by rw [← sq2_sub_proj hA]; exact sq2_nonneg _
  have h4 : 0 ≤ sq2 u - sq2 (B *ᵥ u) := by rw [← sq2_sub_proj hB]; exact sq2_nonneg _
  have hθ : (0 : ℝ) ≤ theta0 := by norm_num [theta0]
  have e : theta0 / 4 * (sq2 u + sq2 v - formN A v - formN B u) =
      theta0 / 2 * ((sq2 v - sq2 (A *ᵥ v)) + (sq2 u - sq2 (B *ᵥ u))) := by
    rw [formN_proj hA tA, formN_proj hB tB]; ring
  rw [e, formXY]
  split_ifs
  · rw [alpha0_eq, ← h1, ← h2]
    exact le_of_eq (by ring)
  · have := mul_nonneg (div_nonneg hθ zero_le_two) (add_nonneg h3 h4)
    linarith

/-- One site lies in `Ω`. -/
theorem pair_one {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 8) {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsProj A) (hB : IsProj B)
    (tA : A.trace = 1) {u : Fin 2 → ℂ} (hu : A *ᵥ u = u) : (1 - theta0 / 4) * sq2 u ≤ formXY δ A B u ∧
      (1 - theta0 / 4) * sq2 u ≤ formXY δ B A u := by
  have h0 := sq2_nonneg u
  have h1 := sq2_proj_mulVec hA tA hB hu
  have h2 : projDist A B ≤ δ ^ 2 → sq2 u / 2 ≤ sq2 (B *ᵥ u) := by
    intro h
    have h3 : δ ^ 2 ≤ 1 / 2 := by nlinarith
    rw [h1]
    nlinarith
  have hθ : theta0 = 0.534 := rfl
  constructor
  · rw [formXY]
    split_ifs with h
    · rw [hu, alpha0_eq, hθ]; linarith [h2 h]
    · rw [hθ]; linarith
  · rw [formXY, projDist_symm]
    split_ifs with h
    · rw [hu, alpha0_eq, hθ]; linarith [h2 h]
    · rw [hθ]; linarith

end HubbardPlane
