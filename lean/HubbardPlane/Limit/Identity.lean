-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Limit.TorusInt
public import HubbardPlane.Limit.Frames
public import HubbardPlane.Limit.Weight

/-! # Lemma A.4: the bounded form and the form of Section 5 -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open MeasureTheory
open HubbardTexture (TorMom IsProj IsLatFrame latHatMat latHatVec pairX)
open scoped Matrix

variable {Ω : Finset Z2} {P : Z2 → Matrix (Fin 2) (Fin 2) ℂ} {ψ : Z2 → Fin 2 → ℂ}

theorem signN_cutP_out (P : Z2 → Matrix (Fin 2) (Fin 2) ℂ) {x : Z2} (hx : x ∉ Ω) : signN (cutP Ω P x) = 0 := by
  rw [cutP_out P hx]; simp [signN]

/-- The contribution of the pair `x, x + k` to the form of Section 5 is at most the term of the bounded form. -/
private lemma term_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 8) (hP : ∀ x, IsProj (P x) ∧ (P x).trace = 1)
    (h0 : ∀ x, x ∉ Ω → ψ x = 0) (hc : ∀ x, P x *ᵥ ψ x = ψ x) (k x : Z2) :
    (sq2 (ψ x) + sq2 (ψ (x + k)) - 2 * (star (ψ x) ⬝ᵥ ψ (x + k)).re) - theta0 / 4 * (sq2 (ψ x) + sq2 (ψ (x + k)) -
      formN (cutP Ω P x) (ψ (x + k)) - formN (cutP Ω P (x + k)) (ψ x)) ≤ formXY δ (P x) (P (x + k)) (ψ (x + k) - ψ x) := by
  have e : sq2 (ψ x) + sq2 (ψ (x + k)) - 2 * (star (ψ x) ⬝ᵥ ψ (x + k)).re = sq2 (ψ (x + k) - ψ x) := by rw [sq2_sub]; ring
  rw [e]
  by_cases hx : x ∈ Ω <;> by_cases hy : x + k ∈ Ω
  · rw [cutP_in P hx, cutP_in P hy]
    exact pair_both δ (hP x).1 (hP (x + k)).1 (hP x).2 (hP (x + k)).2 (hc x) (hc (x + k))
  · rw [h0 _ hy, cutP_out P hy, formN_vec_zero, formN_zero, zero_sub, sq2_neg, sq2_zero]
    have h := (pair_one hδ hδ1 (hP x).1 (hP (x + k)).1 (hP x).2 (hc x)).1
    have h1 : formXY δ (P x) (P (x + k)) (-ψ x) = formXY δ (P x) (P (x + k)) (ψ x) := by
      simp only [formXY, Matrix.mulVec_neg, sq2_neg]
    rw [h1]
    linarith
  · rw [h0 _ hx, cutP_out P hx, formN_vec_zero, formN_zero, sub_zero, sq2_zero]
    have h := (pair_one hδ hδ1 (hP (x + k)).1 (hP x).1 (hP (x + k)).2 (hc (x + k))).2
    linarith
  · rw [h0 _ hx, h0 _ hy, sub_zero, sq2_zero, formXY_zero, formN_vec_zero, formN_vec_zero]
    simp

/-- Lemma A.4 for one function and one shift, in position space. -/
private lemma shift_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 8) (hP : ∀ x, IsProj (P x) ∧ (P x).trace = 1)
    (h0 : ∀ x, x ∉ Ω → ψ x = 0) (hc : ∀ x, P x *ᵥ ψ x = ψ x) (k : Z2) :
    (2 * ∑ y ∈ Ω, sq2 (ψ y) - ∑ y ∈ Ω, (star (ψ y) ⬝ᵥ ψ (y - k)).re - ∑ y ∈ Ω, (star (ψ y) ⬝ᵥ ψ (y + k)).re) -
      theta0 / 4 * (2 * ∑ y ∈ Ω, formN (cutP Ω P y) (ψ y) - ∑ y ∈ Ω, formN (cutP Ω P y) (ψ (y + k)) -
        ∑ y ∈ Ω, formN (cutP Ω P y) (ψ (y - k))) ≤
      ∑' x, formXY δ (P x) (P (x + k)) (ψ (x + k) - ψ x) := by
  classical
  -- the sums over the lattice
  have sN : HasSum (fun y => sq2 (ψ y)) (∑ y ∈ Ω, sq2 (ψ y)) := hasSum_sum_of_ne_finset_zero fun y hy => by simp [h0 y hy, sq2]
  have sN' : HasSum (fun x => sq2 (ψ (x + k))) (∑ y ∈ Ω, sq2 (ψ y)) := ((Equiv.addRight k).hasSum_iff (f := fun y => sq2 (ψ y))).mpr sN
  have sC : HasSum (fun y => (star (ψ y) ⬝ᵥ ψ (y + k)).re) (∑ y ∈ Ω, (star (ψ y) ⬝ᵥ ψ (y + k)).re) :=
    hasSum_sum_of_ne_finset_zero fun y hy => by simp [h0 y hy]
  have sC' : HasSum (fun y => (star (ψ y) ⬝ᵥ ψ (y - k)).re) (∑ y ∈ Ω, (star (ψ y) ⬝ᵥ ψ (y - k)).re) :=
    hasSum_sum_of_ne_finset_zero fun y hy => by simp [h0 y hy]
  have sA : HasSum (fun y => formN (cutP Ω P y) (ψ (y + k))) (∑ y ∈ Ω, formN (cutP Ω P y) (ψ (y + k))) :=
    hasSum_sum_of_ne_finset_zero fun y hy => by rw [cutP_out P hy, formN_zero]
  have sA' : HasSum (fun y => formN (cutP Ω P y) (ψ (y - k))) (∑ y ∈ Ω, formN (cutP Ω P y) (ψ (y - k))) :=
    hasSum_sum_of_ne_finset_zero fun y hy => by rw [cutP_out P hy, formN_zero]
  -- the shifted sums
  have eC : ∑ y ∈ Ω, (star (ψ y) ⬝ᵥ ψ (y - k)).re = ∑ y ∈ Ω, (star (ψ y) ⬝ᵥ ψ (y + k)).re := by
    have h1 := ((Equiv.addRight k).hasSum_iff (f := fun y => (star (ψ y) ⬝ᵥ ψ (y - k)).re)).mpr sC'
    have e : (fun y => (star (ψ y) ⬝ᵥ ψ (y - k)).re) ∘ (Equiv.addRight k) = fun x => (star (ψ x) ⬝ᵥ ψ (x + k)).re := by
      funext x
      simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right]
      exact dot_re_symm _ _
    rw [e] at h1
    exact h1.unique sC
  have sB : HasSum (fun x => formN (cutP Ω P (x + k)) (ψ x)) (∑ y ∈ Ω, formN (cutP Ω P y) (ψ (y - k))) := by
    have h1 := ((Equiv.addRight k).hasSum_iff (f := fun y => formN (cutP Ω P y) (ψ (y - k)))).mpr sA'
    have e : (fun y => formN (cutP Ω P y) (ψ (y - k))) ∘ (Equiv.addRight k) = fun x => formN (cutP Ω P (x + k)) (ψ x) := by
      funext x
      simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right]
    rwa [e] at h1
  have eA : ∑ y ∈ Ω, formN (cutP Ω P y) (ψ y) = ∑ y ∈ Ω, sq2 (ψ y) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [cutP_in P hy, formN_proj (hP y).1 (hP y).2, hc y]; ring
  have hs := ((sN.add sN').sub (sC.mul_left 2)).sub ((((sN.add sN').sub sA).sub sB).mul_left (theta0 / 4))
  have hr : Summable fun x => formXY δ (P x) (P (x + k)) (ψ (x + k) - ψ x) := by
    refine summable_of_ne_finset_zero (s := Ω ∪ Ω.image fun y => y - k) fun x hx => ?_
    rw [Finset.mem_union, not_or, Finset.mem_image] at hx
    have h1 : ψ x = 0 := h0 x hx.1
    have h2 : ψ (x + k) = 0 := h0 _ fun h => hx.2 ⟨x + k, h, by abel⟩
    rw [h1, h2, sub_zero, formXY_zero]
  have key := hasSum_le (fun x => term_le hδ hδ1 hP h0 hc k x) hs hr.hasSum
  rw [eC, eA]
  linarith

/-- The double integral with `S · N`: time reversal gives the factor `2`. -/
private lemma pairSN_int {n : ℕ} (Ω : Finset Z2) (P : Z2 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin n → Z2 → Fin 2 → ℂ)
    (h0 : ∀ j x, x ∉ Ω → ψ j x = 0) (k : Z2) :
    HasInt ((volume : Measure (TorMom 2)).prod (volume : Measure (TorMom 2)))
      (fun z => ‖(UnitAddTorus.mFourier k (z.1 - z.2) : ℂ) - 1‖ ^ 2 *
        pairSN (latHatMat fun x => signN (cutP Ω P x)) (fun j => latHatVec (ψ j)) z.1 z.2)
      (∑ j, 2 * (2 * ∑ y ∈ Ω, formN (cutP Ω P y) (ψ j y) - ∑ y ∈ Ω, formN (cutP Ω P y) (ψ j (y + k)) -
        ∑ y ∈ Ω, formN (cutP Ω P y) (ψ j (y - k)))) := by
  have hN : ∀ x, x ∉ Ω → signN (cutP Ω P x) = 0 := fun x hx => signN_cutP_out P hx
  have h0' : ∀ j x, x ∉ Ω → trev (ψ j x) = 0 := fun j x hx => by
    rw [h0 j x hx]; ext i; fin_cases i <;> simp [trev]
  have A := fun j => second_int Ω (fun x => signN (cutP Ω P x)) hN (ψ j) (h0 j) k
  have B := fun j => second_int Ω (fun x => signN (cutP Ω P x)) hN (fun x => trev (ψ j x)) (h0' j) k
  refine (HasInt.sum Finset.univ fun j => (A j).sub (B j)).congr (fun z => ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · have e : ∀ φ : Fin n → Z2 → Fin 2 → ℂ, pairX (latHatMat fun x => signN (cutP Ω P x)) (fun j => latHatVec (φ j)) z.1 z.2 =
        ∑ j, (kerN (fun x => signN (cutP Ω P x)) (φ j) z).re := fun φ => Complex.re_sum _ _
    have e' : (fun j => trevHat (latHatVec (ψ j))) = fun j => latHatVec fun x => trev (ψ j x) :=
      funext fun j => trevHat_latHatVec Ω (ψ j) (h0 j)
    rw [pairSN, e', e ψ, e fun j x => trev (ψ j x), ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _
  · have t : ∀ g : Z2 → Z2, ∑ y ∈ Ω, (star (trev (ψ j (g y))) ⬝ᵥ signN (cutP Ω P y) *ᵥ trev (ψ j (g y))).re =
        -∑ y ∈ Ω, formN (cutP Ω P y) (ψ j (g y)) := by
      intro g
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ => formN_trev _ _
    rw [t fun y => y, t fun y => y + k, t fun y => y - k]
    unfold formN
    ring

/-- **Lemma A.4.** Let `Ω` be finite, `P(x)` projections of rank one, and `ψ_1, …, ψ_n` a frame of functions that vanish outside of `Ω` and
are carried by `P`. Then the bounded form is at least the form of equation (5.3) for `1_Ω P` with the weight `w`. -/
theorem lemma_A_4 {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 8) (n₀ s₀ : ℕ) (Ω : Finset Z2)
    (P : Z2 → Matrix (Fin 2) (Fin 2) ℂ) (hP : ∀ x, IsProj (P x) ∧ (P x).trace = 1) (ψ : Fin n → Z2 → Fin 2 → ℂ)
    (h0 : ∀ j x, x ∉ Ω → ψ j x = 0) (hψ : IsLatFrame (cutP Ω P) ψ) :
    timeQ volume theta0 (latW n₀ s₀) (latHatMat fun x => signN (cutP Ω P x)) (fun j => latHatVec (ψ j)) ≤
      ∑ j, latQbar δ n₀ s₀ P (ψ j) := by
  have hc : ∀ j x, P x *ᵥ ψ j x = ψ j x := by
    intro j x
    by_cases hx : x ∈ Ω
    · have h := hψ.carried j x
      rwa [cutP_in P hx] at h
    · rw [h0 j x hx, Matrix.mulVec_zero]
  set c : (Σ _ : ℕ, ℕ) → ℝ := fun q => scaleC n₀ s₀ q.1 * (1 / (q.2 : ℝ) ^ 2) with hcdef
  have hc0 : ∀ q, 0 ≤ c q := fun q => mul_nonneg (scaleC_nonneg _ _ _) (by positivity)
  have hW : ∀ t, latW n₀ s₀ t = ∑ a : Fin 2, ∑ q ∈ scaleSet n₀ s₀, c q * ‖(UnitAddTorus.mFourier (stepZ q.2 a) t : ℂ) - 1‖ ^ 2 := by
    intro t
    unfold latW
    refine Finset.sum_congr rfl fun a _ => (scaleAvg_eq _ _ _).trans (Finset.sum_congr rfl fun q _ => ?_)
    rw [hcdef]; ring
  -- the two integrals
  have A : HasInt (volume : Measure (TorMom 2)) (fun p => latW n₀ s₀ p * ∑ j, ∑ a, ‖latHatVec (ψ j) p a‖ ^ 2)
      (∑ a : Fin 2, ∑ q ∈ scaleSet n₀ s₀, c q * ∑ j, (2 * ∑ y ∈ Ω, sq2 (ψ j y) -
        ∑ y ∈ Ω, (star (ψ j y) ⬝ᵥ ψ j (y - stepZ q.2 a)).re - ∑ y ∈ Ω, (star (ψ j y) ⬝ᵥ ψ j (y + stepZ q.2 a)).re)) := by
    refine (HasInt.sum Finset.univ fun a : Fin 2 => HasInt.sum (scaleSet n₀ s₀) fun q => HasInt.mulR (c q)
      (HasInt.sum Finset.univ fun j => first_int Ω (ψ j) (h0 j) (stepZ q.2 a))).congr (fun p => ?_) rfl
    rw [hW, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_assoc, Finset.mul_sum]
  have B : HasInt ((volume : Measure (TorMom 2)).prod (volume : Measure (TorMom 2)))
      (fun z => latW n₀ s₀ (z.1 - z.2) * pairSN (latHatMat fun x => signN (cutP Ω P x)) (fun j => latHatVec (ψ j)) z.1 z.2)
      (∑ a : Fin 2, ∑ q ∈ scaleSet n₀ s₀, c q * ∑ j, 2 * (2 * ∑ y ∈ Ω, formN (cutP Ω P y) (ψ j y) -
        ∑ y ∈ Ω, formN (cutP Ω P y) (ψ j (y + stepZ q.2 a)) - ∑ y ∈ Ω, formN (cutP Ω P y) (ψ j (y - stepZ q.2 a)))) := by
    refine (HasInt.sum Finset.univ fun a : Fin 2 => HasInt.sum (scaleSet n₀ s₀) fun q => HasInt.mulR (c q)
      (pairSN_int Ω P ψ h0 (stepZ q.2 a))).congr (fun z => ?_) rfl
    rw [hW, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => mul_assoc _ _ _
  rw [timeQ, A.val, B.val]
  -- the bounded form
  have hL : ∑ j, latQbar δ n₀ s₀ P (ψ j) = ∑ a : Fin 2, ∑ q ∈ scaleSet n₀ s₀, c q * ∑ j,
      ∑' x, formXY δ (P x) (P (x + stepZ q.2 a)) (ψ j (x + stepZ q.2 a) - ψ j x) := by
    unfold latQbar
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [scaleAvg_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [latQ, hcdef, mul_assoc]
  rw [hL, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [mul_left_comm, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (hc0 q)
  refine le_trans (le_of_eq ?_) (shift_le hδ hδ1 hP (h0 j) (hc j) (stepZ q.2 a))
  ring

end HubbardPlane
