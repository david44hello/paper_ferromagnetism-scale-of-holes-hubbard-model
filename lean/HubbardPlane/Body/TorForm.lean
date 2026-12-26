-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Body.Defs

/-! # The bounded form on the torus: means over the scales, a change of `F`, and a box of the torus as a subset of `ℤ²` -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin (ip)
open scoped ComplexConjugate Matrix

/-! ### Means over the scales -/

theorem scaleAvg_mono (n₀ s₀ : ℕ) {φ ψ : ℕ → ℝ} (h : ∀ s, s₀ ≤ s → s < 2 ^ n₀ * s₀ → φ s ≤ ψ s) :
    scaleAvg n₀ s₀ φ ≤ scaleAvg n₀ s₀ ψ := by
  unfold scaleAvg
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun s hs => ?_) (by positivity)) (by positivity)
  rw [Finset.mem_Ico] at hs
  have hi' : i + 1 ≤ n₀ := Finset.mem_range.1 hi
  have h2 : 2 ^ (i + 1) ≤ 2 ^ n₀ := Nat.pow_le_pow_right (by norm_num) hi'
  exact h s (le_trans (Nat.le_mul_of_pos_left s₀ (by positivity)) hs.1) (hs.2.trans_le (Nat.mul_le_mul_right s₀ h2))

theorem scaleAvg_affine (n₀ s₀ : ℕ) (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (φ : ℕ → ℝ) (A B : ℝ) :
    scaleAvg n₀ s₀ (fun s => A * φ s + B) = A * scaleAvg n₀ s₀ φ + B := by
  have hn0 : (n₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : n₀ ≠ 0)
  have hs0 : (s₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : s₀ ≠ 0)
  have h1 : ∀ i : ℕ, 1 / ((2 : ℝ) ^ i * s₀) * ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), (A * φ s + B) =
      A * (1 / ((2 : ℝ) ^ i * s₀) * ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), φ s) + B := by
    intro i
    have hc : 2 ^ (i + 1) * s₀ - 2 ^ i * s₀ = 2 ^ i * s₀ := by
      rw [show 2 ^ (i + 1) * s₀ = 2 ^ i * s₀ + 2 ^ i * s₀ by ring, Nat.add_sub_cancel]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, hc, nsmul_eq_mul]
    push_cast
    field_simp
  unfold scaleAvg
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  have h2 : ∀ X : ℝ, 1 / (n₀ : ℝ) * (A * X + n₀ * B) = A * (1 / (n₀ : ℝ) * X) + B := fun X => by field_simp
  exact h2 _

theorem scaleAvg_sum (n₀ s₀ : ℕ) {ι : Type*} (I : Finset ι) (φ : ι → ℕ → ℝ) :
    scaleAvg n₀ s₀ (fun s => ∑ i ∈ I, φ i s) = ∑ i ∈ I, scaleAvg n₀ s₀ (φ i) := by
  unfold scaleAvg
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg (fun t => 1 / (n₀ : ℝ) * t) (Finset.sum_congr rfl fun j _ => ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]

theorem scaleAvg_nonneg (n₀ s₀ : ℕ) {φ : ℕ → ℝ} (h : ∀ s, 0 ≤ φ s) : 0 ≤ scaleAvg n₀ s₀ φ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => h s))

/-! ### The form with the matrix `A` -/

private lemma sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma sq2_nonneg (u : Fin 2 → ℂ) : 0 ≤ sq2 u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma sq2_mul (c : ℂ) (u : Fin 2 → ℂ) : sq2 (fun i => u i * c) = sq2 u * ‖c‖ ^ 2 := by
  simp only [sq2, norm_mul, mul_pow, Finset.sum_mul]

private lemma sq2_smul (c : ℂ) (u : Fin 2 → ℂ) : sq2 (c • u) = ‖c‖ ^ 2 * sq2 u := by
  simp only [sq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma sq2_of_unit {χ : Fin 2 → ℂ} (h : ip χ χ = 1) : sq2 χ = 1 := by
  have e : ip χ χ = ((sq2 χ : ℝ) : ℂ) := by
    simp only [ip, sq2, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
    push_cast
    ring
  rw [e] at h
  exact_mod_cast h

private lemma sq2_sub_le (u w : Fin 2 → ℂ) : sq2 (u - w) ≤ 2 * sq2 u + 2 * sq2 w := by
  unfold sq2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(u - w) i‖ ≤ ‖u i‖ + ‖w i‖ := norm_sub_le _ _
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖u i‖ - ‖w i‖)]

private lemma sq2_parallelogram (u w : Fin 2 → ℂ) :
    sq2 (u + w) + sq2 (u - w) = 2 * sq2 u + 2 * sq2 w := by
  simp only [sq2, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, sq_norm_eq,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

private lemma real_add_sq_le (x y t : ℝ) (ht : 0 < t) :
    (x + y) ^ 2 ≤ (1 + t) * x ^ 2 + (1 + 1 / t) * y ^ 2 := by
  have h1 : 0 ≤ (t * x - y) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
  have h2 : (t * x - y) ^ 2 / t = t * x ^ 2 + (1 / t) * y ^ 2 - 2 * x * y := by
    field_simp
    ring
  rw [h2] at h1
  linarith [add_sq x y]

private lemma complex_add_sq_le (z w : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖z + w‖ ^ 2 ≤ (1 + t) * ‖z‖ ^ 2 + (1 + 1 / t) * ‖w‖ ^ 2 := by
  rw [sq_norm_eq, sq_norm_eq, sq_norm_eq, Complex.add_re, Complex.add_im]
  linarith [real_add_sq_le z.re w.re t ht, real_add_sq_le z.im w.im t ht]

private lemma sq2_add_le_t (u w : Fin 2 → ℂ) {t : ℝ} (ht : 0 < t) :
    sq2 (u + w) ≤ (1 + t) * sq2 u + (1 + 1 / t) * sq2 w := by
  unfold sq2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => complex_add_sq_le (u i) (w i) ht

private lemma chiP_mulVec (χ u : Fin 2 → ℂ) : chiP χ *ᵥ u = fun i => χ i * ip χ u := by
  funext i
  simp only [chiP, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, ip]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma sq2_chiP {χ : Fin 2 → ℂ} (h : ip χ χ = 1) (u : Fin 2 → ℂ) :
    sq2 (chiP χ *ᵥ u) = ‖ip χ u‖ ^ 2 := by
  rw [chiP_mulVec, sq2_mul, sq2_of_unit h, one_mul]

/-- Lagrange's identity in `ℂ²`. -/
private lemma lagrange_c2 (χ u : Fin 2 → ℂ) :
    ‖ip χ u‖ ^ 2 + ‖χ 0 * u 1 - χ 1 * u 0‖ ^ 2 = sq2 χ * sq2 u := by
  simp only [ip, sq2, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, sq_norm_eq,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma sq2_chiP_le {χ : Fin 2 → ℂ} (h : ip χ χ = 1) (u : Fin 2 → ℂ) :
    sq2 (chiP χ *ᵥ u) ≤ sq2 u := by
  rw [sq2_chiP h]
  have h1 := lagrange_c2 χ u
  rw [sq2_of_unit h, one_mul] at h1
  linarith [sq_nonneg ‖χ 0 * u 1 - χ 1 * u 0‖]

/-- The projection `|χ⟩⟨χ|` of a unit vector has rank one. -/
theorem chiP_proj {χ : Fin 2 → ℂ} (h : ip χ χ = 1) : HubbardTexture.IsProj (chiP χ) ∧ (chiP χ).trace = 1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext i j
    simp only [chiP, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_mul, star_star]
  · ext i j
    simp only [chiP, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have hip : ∑ k, star (χ k) * χ k = 1 := by simpa [ip, dotProduct] using h
    calc ∑ k, χ i * star (χ k) * (χ k * star (χ j))
        = χ i * (∑ k, star (χ k) * χ k) * star (χ j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = χ i * star (χ j) := by rw [hip, mul_one]
  · have hip : ∑ k, χ k * star (χ k) = 1 := by
      rw [← h]
      simp only [ip, dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    simpa [chiP, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply] using hip

/-- `A` lies between `α` and `1`. -/
theorem formXY_bounds (δ : ℝ) {χ χ' : Fin 2 → ℂ} (h : ip χ χ = 1) (h' : ip χ' χ' = 1) (u : Fin 2 → ℂ) :
    alpha0 * sq2 u ≤ formXY δ (chiP χ) (chiP χ') u ∧ formXY δ (chiP χ) (chiP χ') u ≤ sq2 u := by
  unfold formXY
  have hu : 0 ≤ sq2 u := sq2_nonneg u
  have h1 : 0 ≤ sq2 (chiP χ *ᵥ u) := sq2_nonneg _
  have h2 : 0 ≤ sq2 (chiP χ' *ᵥ u) := sq2_nonneg _
  have h3 : sq2 (chiP χ *ᵥ u) ≤ sq2 u := sq2_chiP_le h u
  have h4 : sq2 (chiP χ' *ᵥ u) ≤ sq2 u := sq2_chiP_le h' u
  simp only [alpha0, theta0]
  split_ifs <;> constructor <;> linarith

private lemma formXY_nonneg (δ : ℝ) {χ χ' : Fin 2 → ℂ} (h : ip χ χ = 1) (h' : ip χ' χ' = 1) (u : Fin 2 → ℂ) :
    0 ≤ formXY δ (chiP χ) (chiP χ') u :=
  (mul_nonneg (by norm_num [alpha0]) (sq2_nonneg u)).trans (formXY_bounds δ h h' u).1

/-- The parallelogram identity: the form is a quadratic form in the vector. -/
theorem formXY_parallelogram (δ : ℝ) (P P' : Matrix (Fin 2) (Fin 2) ℂ) (u w : Fin 2 → ℂ) :
    formXY δ P P' (u + w) + formXY δ P P' (u - w) = 2 * formXY δ P P' u + 2 * formXY δ P P' w := by
  by_cases h : projDist P P' ≤ δ ^ 2
  · simp only [formXY, if_pos h, Matrix.mulVec_add, Matrix.mulVec_sub]
    linear_combination alpha0 * sq2_parallelogram u w +
      theta0 / 2 * (sq2_parallelogram (P *ᵥ u) (P *ᵥ w) + sq2_parallelogram (P' *ᵥ u) (P' *ᵥ w))
  · simp only [formXY, if_neg h]
    exact sq2_parallelogram u w

theorem formXY_smul (δ : ℝ) (P P' : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (u : Fin 2 → ℂ) :
    formXY δ P P' (c • u) = ‖c‖ ^ 2 * formXY δ P P' u := by
  by_cases h : projDist P P' ≤ δ ^ 2
  · simp only [formXY, if_pos h, Matrix.mulVec_smul, sq2_smul]
    ring
  · simp only [formXY, if_neg h, sq2_smul]

/-- The change of `u` by `w`. -/
theorem formXY_add_le (δ : ℝ) {χ χ' : Fin 2 → ℂ} (h : ip χ χ = 1) (h' : ip χ' χ' = 1) (u w : Fin 2 → ℂ) {t : ℝ} (ht : 0 < t) :
    formXY δ (chiP χ) (chiP χ') (u + w) ≤ (1 + t) * formXY δ (chiP χ) (chiP χ') u + (1 + 1 / t) * formXY δ (chiP χ) (chiP χ') w := by
  by_cases hc : projDist (chiP χ) (chiP χ') ≤ δ ^ 2
  · simp only [formXY, if_pos hc, Matrix.mulVec_add]
    have h0 := mul_le_mul_of_nonneg_left (sq2_add_le_t u w ht) (by norm_num [alpha0] : 0 ≤ alpha0)
    have h1 := mul_le_mul_of_nonneg_left (sq2_add_le_t (chiP χ *ᵥ u) (chiP χ *ᵥ w) ht) (by norm_num [theta0] : 0 ≤ theta0 / 2)
    have h2 := mul_le_mul_of_nonneg_left (sq2_add_le_t (chiP χ' *ᵥ u) (chiP χ' *ᵥ w) ht) (by norm_num [theta0] : 0 ≤ theta0 / 2)
    calc alpha0 * sq2 (u + w) + theta0 / 2 * (sq2 (chiP χ *ᵥ u + chiP χ *ᵥ w) + sq2 (chiP χ' *ᵥ u + chiP χ' *ᵥ w))
        ≤ alpha0 * ((1 + t) * sq2 u + (1 + 1 / t) * sq2 w) +
          (theta0 / 2 * ((1 + t) * sq2 (chiP χ *ᵥ u) + (1 + 1 / t) * sq2 (chiP χ *ᵥ w)) +
           theta0 / 2 * ((1 + t) * sq2 (chiP χ' *ᵥ u) + (1 + 1 / t) * sq2 (chiP χ' *ᵥ w))) := by
          rw [mul_add]
          exact add_le_add h0 (add_le_add h1 h2)
      _ = (1 + t) * (alpha0 * sq2 u + theta0 / 2 * (sq2 (chiP χ *ᵥ u) + sq2 (chiP χ' *ᵥ u))) +
          (1 + 1 / t) * (alpha0 * sq2 w + theta0 / 2 * (sq2 (chiP χ *ᵥ w) + sq2 (chiP χ' *ᵥ w))) := by ring
  · simp only [formXY, if_neg hc]
    exact sq2_add_le_t u w ht

variable {L : ℕ} [NeZero L]

theorem torQ_nonneg (δ : ℝ) (χ F : T2 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1) (a : Fin 2) (s : ℕ) : 0 ≤ torQ δ χ F a s :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => formXY_nonneg δ (hχ x) (hχ _) _)

private lemma shift_sum (S : T2 L) (f : T2 L → ℝ) : ∑ x, f (x + S) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight S) f

private lemma torQ_add_le (δ : ℝ) (χ F R : T2 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1) (a : Fin 2) (s : ℕ)
    {t : ℝ} (ht : 0 < t) :
    torQ δ χ (fun x => F x + R x) a s ≤
      (1 + t) * torQ δ χ F a s + (1 + 1 / t) * (4 / (s : ℝ) ^ 2) * ∑ x, sq2 (R x) := by
  unfold torQ
  generalize (Pi.single a (s : ZMod L) : T2 L) = S
  have h1 : ∀ x, formXY δ (chiP (χ x)) (chiP (χ (x + S))) (F (x + S) + R (x + S) - (F x + R x)) ≤
      (1 + t) * formXY δ (chiP (χ x)) (chiP (χ (x + S))) (F (x + S) - F x) +
        (1 + 1 / t) * (2 * sq2 (R (x + S)) + 2 * sq2 (R x)) := by
    intro x
    have e : F (x + S) + R (x + S) - (F x + R x) = (F (x + S) - F x) + (R (x + S) - R x) := by abel
    rw [e]
    refine (formXY_add_le δ (hχ x) (hχ (x + S)) _ _ ht).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left ((formXY_bounds δ (hχ x) (hχ (x + S)) _).2.trans (sq2_sub_le _ _)) (by positivity)
  have h2 : ∑ x, formXY δ (chiP (χ x)) (chiP (χ (x + S))) (F (x + S) + R (x + S) - (F x + R x)) ≤
      (1 + t) * ∑ x, formXY δ (chiP (χ x)) (chiP (χ (x + S))) (F (x + S) - F x) +
        (1 + 1 / t) * (4 * ∑ x, sq2 (R x)) := by
    have h3 := shift_sum S fun x => sq2 (R x)
    have h4 : (1 + 1 / t) * (4 * ∑ x, sq2 (R x)) = ∑ x, (1 + 1 / t) * (2 * sq2 (R (x + S)) + 2 * sq2 (R x)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3]
      ring
    rw [h4, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => h1 x
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  ring

private lemma avg_add_le (δ : ℝ) (n₀ s₀ : ℕ) (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (χ F R : T2 L → Fin 2 → ℂ)
    (hχ : ∀ x, ip (χ x) (χ x) = 1) (a : Fin 2) {t : ℝ} (ht : 0 < t) :
    scaleAvg n₀ s₀ (torQ δ χ (fun x => F x + R x) a) ≤
      (1 + t) * scaleAvg n₀ s₀ (torQ δ χ F a) + (1 + 1 / t) * (4 / (s₀ : ℝ) ^ 2) * ∑ x, sq2 (R x) := by
  rw [← scaleAvg_affine n₀ s₀ hn hs]
  refine scaleAvg_mono n₀ s₀ fun s h _ => (torQ_add_le δ χ F R hχ a s ht).trans (add_le_add le_rfl ?_)
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast hs
  have h1 : (s₀ : ℝ) ≤ s := by exact_mod_cast h
  have h2 : 4 / (s : ℝ) ^ 2 ≤ 4 / (s₀ : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hs0.le h1 2)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (Finset.sum_nonneg fun x _ => sq2_nonneg _)

/-- A change of `F` by `R`. -/
theorem torQbar_add_le (δ : ℝ) (n₀ s₀ : ℕ) (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (χ F R : T2 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1)
    {t : ℝ} (ht : 0 < t) :
    torQbar δ n₀ s₀ χ (fun x => F x + R x) ≤
      (1 + t) * torQbar δ n₀ s₀ χ F + (1 + 1 / t) * (8 / (s₀ : ℝ) ^ 2) * ∑ x, sq2 (R x) := by
  unfold torQbar
  have h0 := avg_add_le δ n₀ s₀ hn hs χ F R hχ 0 ht
  have h1 := avg_add_le δ n₀ s₀ hn hs χ F R hχ 1 ht
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  calc scaleAvg n₀ s₀ (torQ δ χ (fun x => F x + R x) 0) + scaleAvg n₀ s₀ (torQ δ χ (fun x => F x + R x) 1)
      ≤ ((1 + t) * scaleAvg n₀ s₀ (torQ δ χ F 0) + (1 + 1 / t) * (4 / (s₀ : ℝ) ^ 2) * ∑ x, sq2 (R x)) +
        ((1 + t) * scaleAvg n₀ s₀ (torQ δ χ F 1) + (1 + 1 / t) * (4 / (s₀ : ℝ) ^ 2) * ∑ x, sq2 (R x)) :=
          add_le_add h0 h1
    _ = (1 + t) * (scaleAvg n₀ s₀ (torQ δ χ F 0) + scaleAvg n₀ s₀ (torQ δ χ F 1)) +
        (1 + 1 / t) * (8 / (s₀ : ℝ) ^ 2) * ∑ x, sq2 (R x) := by ring

/-! ### A box of the torus -/

/-- The point `c + v` of the torus for `v ∈ ℤ²`. -/
def torCh (c : T2 L) (v : Z2) : T2 L := fun j => c j + ((v j : ℤ) : ZMod L)

/-- The integer points of the box `∏ [0, m_j)`. -/
def boxZ (m : Fin 2 → ℕ) : Finset Z2 := Fintype.piFinset fun j => Finset.Ico (0 : ℤ) (m j : ℤ)

private lemma eq_of_cast {L : ℕ} {p q : ℤ} (h : (p : ZMod L) = q) (h1 : p - q < L) (h2 : q - p < L) : p = q := by
  have h3 : (L : ℤ) ∣ q - p := (ZMod.intCast_eq_intCast_iff_dvd_sub p q L).1 h
  have h4 := Int.eq_zero_of_abs_lt_dvd h3 (abs_lt.2 ⟨by omega, by omega⟩)
  omega

private lemma stepZ_apply (s : ℕ) (a j : Fin 2) : stepZ s a j = if j = a then (s : ℤ) else 0 := by
  simp [stepZ, Pi.single_apply]

omit [NeZero L] in
private lemma torCh_step (c : T2 L) (v : Z2) (s : ℕ) (a : Fin 2) :
    torCh c (v + stepZ s a) = torCh c v + Pi.single a (s : ZMod L) := by
  funext j
  by_cases hj : j = a
  · subst hj
    simp [torCh, stepZ, add_assoc]
  · simp [torCh, stepZ, hj]

private lemma mem_boxZ {m : Fin 2 → ℕ} {v : Z2} : v ∈ boxZ m ↔ ∀ j, 0 ≤ v j ∧ v j < m j := by
  simp [boxZ, Fintype.mem_piFinset]

omit [NeZero L] in
private lemma torCh_eq {c : T2 L} {v v' : Z2} (h : torCh c v = torCh c v') (h1 : ∀ j, v j - v' j < L)
    (h2 : ∀ j, v' j - v j < L) : v = v' := by
  funext j
  have h3 : c j + ((v j : ℤ) : ZMod L) = c j + ((v' j : ℤ) : ZMod L) := congrFun h j
  exact eq_of_cast (add_left_cancel h3) (h1 j) (h2 j)

private lemma formXY_zero (δ : ℝ) (P P' : Matrix (Fin 2) (Fin 2) ℂ) : formXY δ P P' 0 = 0 := by
  simp [formXY, sq2]

open Classical in
/-- A window of the torus as a subset of `ℤ²`, with the projections extended periodically. -/
theorem latQ_le_torQ (δ : ℝ) (c : T2 L) (m : Fin 2 → ℕ) (M : ℕ) (hm : ∀ j, m j ≤ M) (χ G : T2 L → Fin 2 → ℂ)
    (hχ : ∀ x, ip (χ x) (χ x) = 1) (hG : ∀ x, G x ≠ 0 → ∃ v ∈ boxZ m, x = torCh c v) (a : Fin 2) (s : ℕ) (hs : M + s ≤ L) :
    latQ δ (fun v => chiP (χ (torCh c v))) (fun v => if v ∈ boxZ m then G (torCh c v) else 0) a s ≤ torQ δ χ G a s := by
  obtain ⟨F, hF⟩ : ∃ F : Z2 → Fin 2 → ℂ, F = fun v => if v ∈ boxZ m then G (torCh c v) else 0 := ⟨_, rfl⟩
  have hFin : ∀ v, v ∈ boxZ m → F v = G (torCh c v) := fun v hv => by rw [hF]; exact if_pos hv
  have hFout : ∀ v, v ∉ boxZ m → F v = 0 := fun v hv => by rw [hF]; exact if_neg hv
  rw [← hF]
  obtain ⟨S, hS⟩ : ∃ S : Z2, S = stepZ s a := ⟨_, rfl⟩
  have hSj : ∀ j, 0 ≤ S j ∧ S j ≤ s := by
    intro j
    rw [hS, stepZ_apply]
    split_ifs <;> omega
  have hmj : ∀ j, (m j : ℤ) ≤ M := fun j => by exact_mod_cast hm j
  have hML : (M : ℤ) + s ≤ L := by exact_mod_cast hs
  obtain ⟨T, hT⟩ : ∃ T : Finset Z2, T = boxZ m ∪ (boxZ m).image fun v => v - S := ⟨_, rfl⟩
  have memT : ∀ v, v ∈ T ↔ v ∈ boxZ m ∨ v + S ∈ boxZ m := by
    intro v
    rw [hT, Finset.mem_union, Finset.mem_image]
    refine or_congr Iff.rfl ⟨?_, fun h => ⟨v + S, h, add_sub_cancel_right v S⟩⟩
    rintro ⟨w, hw, rfl⟩
    rwa [sub_add_cancel]
  have hTj : ∀ v ∈ T, ∀ j, -S j ≤ v j ∧ v j < m j := by
    intro v hv j
    rcases (memT v).1 hv with h | h
    · have h1 := mem_boxZ.1 h j
      have h2 := hSj j
      omega
    · have h1 := mem_boxZ.1 h j
      rw [Pi.add_apply] at h1
      have h2 := hSj j
      omega
  have hF1 : ∀ v ∈ T, F v = G (torCh c v) := by
    intro v hv
    by_cases hvb : v ∈ boxZ m
    · exact hFin v hvb
    · rw [hFout v hvb]
      by_contra hne
      obtain ⟨v', hv', he⟩ := hG (torCh c v) fun h => hne h.symm
      refine hvb ?_
      have : v = v' := torCh_eq he (fun j => ?_) fun j => ?_
      · rw [this]; exact hv'
      · have h1 := hTj v hv j
        have h2 := mem_boxZ.1 hv' j
        have h3 := hmj j
        omega
      · have h1 := hTj v hv j
        have h2 := mem_boxZ.1 hv' j
        have h3 := hmj j
        have h4 := hSj j
        omega
  have hF2 : ∀ v ∈ T, F (v + S) = G (torCh c (v + S)) := by
    intro v hv
    by_cases hvb : v + S ∈ boxZ m
    · exact hFin _ hvb
    · rw [hFout _ hvb]
      by_contra hne
      obtain ⟨v', hv', he⟩ := hG (torCh c (v + S)) fun h => hne h.symm
      refine hvb ?_
      have : v + S = v' := torCh_eq he (fun j => ?_) fun j => ?_
      · rw [this]; exact hv'
      · have h1 := hTj v hv j
        have h2 := mem_boxZ.1 hv' j
        have h3 := hmj j
        have h4 := hSj j
        rw [Pi.add_apply]
        omega
      · have h1 := hTj v hv j
        have h2 := mem_boxZ.1 hv' j
        have h3 := hmj j
        have h4 := hSj j
        rw [Pi.add_apply]
        omega
  have hinj : ∀ v ∈ T, ∀ v' ∈ T, torCh c v = torCh c v' → v = v' := by
    intro v hv v' hv' he
    refine torCh_eq he (fun j => ?_) fun j => ?_
    all_goals
      have h1 := hTj v hv j
      have h2 := hTj v' hv' j
      have h3 := hmj j
      have h4 := hSj j
      omega
  unfold latQ torQ
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← hS, tsum_eq_sum (s := T) (fun v hv => by
    have h1 : v ∉ boxZ m := fun h => hv ((memT v).2 (Or.inl h))
    have h2 : v + S ∉ boxZ m := fun h => hv ((memT v).2 (Or.inr h))
    rw [hFout _ h1, hFout _ h2, sub_zero, formXY_zero])]
  obtain ⟨g, hg⟩ : ∃ g : T2 L → ℝ, ∀ x, g x =
      formXY δ (chiP (χ x)) (chiP (χ (x + Pi.single a (s : ZMod L)))) (G (x + Pi.single a (s : ZMod L)) - G x) :=
    ⟨_, fun _ => rfl⟩
  have hg0 : ∀ x, 0 ≤ g x := fun x => by rw [hg]; exact formXY_nonneg δ (hχ x) (hχ _) _
  simp only [← hg]
  calc _ = ∑ v ∈ T, g (torCh c v) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have h1 : torCh c (v + S) = torCh c v + Pi.single a (s : ZMod L) := by rw [hS]; exact torCh_step c v s a
        rw [hF1 v hv, hF2 v hv, hg, h1]
    _ = ∑ x ∈ T.image (torCh c), g x := (Finset.sum_image fun v hv v' hv' h => hinj v hv v' hv' h).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hg0 x

end HubbardPlane
