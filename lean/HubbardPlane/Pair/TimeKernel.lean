-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Pair.Time

/-! # The kernels of `S = Γ - Γ'` and `N = P - P'` (Section 5)

`P(x)` has rank at most one, and `P'(x) = 𝒯 P(x) 𝒯⁻¹`. So `P + P' = 1_Ω`, and `Γ, Q = P - Γ, Γ', Q' = P' - Γ'` are projections onto
orthogonal subspaces. With `T = Q - Q' = N - S` one has `S T = 0` and `S² = Γ + Γ'`. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open MeasureTheory
open HubbardTexture (PairData pairX pairYsq pairZsq)
open scoped ENNReal Matrix ComplexConjugate

/-- `|S|² (p, p') = tr S(p, p') S(p', p)` with `S = Γ - Γ'`. -/
def pairSS {M : Type*} [AddCommGroup M] {n : ℕ} (ψ : Fin n → M → Fin 2 → ℂ) (p p' : M) : ℝ :=
  pairYsq ψ p p' + pairYsq (fun j => trevHat (ψ j)) p p' -
    2 * (∑ i, ∑ j, (star (ψ i p) ⬝ᵥ trevHat (ψ j) p) * (star (trevHat (ψ j) p') ⬝ᵥ ψ i p')).re

/-- What the proof of Theorem 5.3 uses about the kernels of `P`, `P' = 𝒯 P 𝒯⁻¹` and `Γ`. `V` is `|Ω|`, and `W` is a weight that
controls the decay of `ψ̂_j`. -/
structure TimeData {M : Type*} [AddCommGroup M] [MeasurableSpace M] {n : ℕ} (ν : Measure M) (W : M → ℝ)
    (Ph Ph' : M → Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin n → M → Fin 2 → ℂ) (V : ℝ) : Prop where
  data : PairData ν W Ph ψ V
  data' : PairData ν W Ph' (fun j => trevHat (ψ j)) V
  /-- `P' ψ_j = 0` and `P 𝒯ψ_j = 0`. -/
  cross : ∀ j p a, ∫ p', (Ph' (p - p') *ᵥ ψ j p') a ∂ν = 0
  cross' : ∀ j p a, ∫ p', (Ph (p - p') *ᵥ trevHat (ψ j) p') a ∂ν = 0
  /-- `P + P' ≤ 1`. -/
  sum_le : ∀ f : M → Fin 2 → ℂ, Measurable f → Integrable (fun p => ∑ a, ‖f p a‖) ν →
    Integrable (fun p => ∑ a, ‖f p a‖ ^ 2) ν →
    (∫ z : M × M, star (f z.1) ⬝ᵥ Ph (z.1 - z.2) *ᵥ f z.2 ∂ν.prod ν).re +
      (∫ z : M × M, star (f z.1) ⬝ᵥ Ph' (z.1 - z.2) *ᵥ f z.2 ∂ν.prod ν).re ≤ ∫ p, ∑ a, ‖f p a‖ ^ 2 ∂ν
  /-- Plancherel for `N = P - P'`, with `tr N(x)² = 2 tr P(x)`. -/
  plancherel : Integrable (pairZsq fun k => Ph k - Ph' k) ν ∧ ∫ k, pairZsq (fun k => Ph k - Ph' k) k ∂ν = 2 * V

variable {M : Type*} [AddCommGroup M] [MeasurableSpace M] [MeasurableAdd₂ M] [MeasurableNeg M] {ν : Measure M} [SigmaFinite ν]
  [ν.IsAddLeftInvariant] [ν.IsNegInvariant] {n : ℕ} {W w : M → ℝ} {Ph Ph' : M → Matrix (Fin 2) (Fin 2) ℂ}
  {ψ : Fin n → M → Fin 2 → ℂ} {V : ℝ}

/-! The frame `(q, r)` has `n + n` functions and belongs to the kernel `P + P'`. -/

open Finset (univ mem_univ sum_comm mul_sum sum_add_distrib sum_sub_distrib sum_nonneg sum_le_sum single_le_sum)
open Fin (append_left append_right sum_univ_add addCases castAdd natAdd)
open MeasureTheory renaming integrable_finsetSum → isum, integral_finsetSum → lsum, integral_add → iadd, integral_const_mul → icm
open Real (norm_eq_abs)
open Complex (measurable_ofReal conj_re ofReal_re re_sum add_re sub_re ofReal_mul conj_ofReal conj_conj ofReal_sum ofReal_pow norm_real)

set_option quotPrecheck false
local notation "𝕍" => Fin 2 → ℂ
local notation "𝕄" => Matrix (Fin 2) (Fin 2) ℂ
local notation "ν₂" => Measure.prod ν ν
local notation:max "K(" A ", " f ", " g ", " z ")" => star (f (Prod.fst z)) ⬝ᵥ A (Prod.fst z - Prod.snd z) *ᵥ g (Prod.snd z)
local notation:max "Z(" u ", " f ", " p ")" => fun a => ((u p : ℝ) : ℂ) * f p a
local notation:max "R(" q ")" => fun j => trevHat (q j)
local notation:max "Gr(" u ")" => ∃ C, ∀ p, |u p| ≤ C * (1 + W p)
local notation:max "S(" f ", " p ")" => ∑ a, ‖f p a‖ ^ 2

local notation "Me" => Measurable
local notation "mr" => mul_le_mul_of_nonneg_right
local notation:max "E(" f ")" => ∀ a, Integrable (fun p => f p a) ν
local notation "X" => pairX
local notation "Y" => pairYsq
local notation:max "N(" A ", " B ")" => fun k => A k + B k
local notation:max "D(" A ", " B ")" => fun k => A k - B k

section
private lemma sc {ι β : Type*} [Fintype ι] [AddCommMonoid β] {f g : ι → β} (h : ∀ i, f i = g i) : ∑ i, f i = ∑ i, g i :=
 Finset.sum_congr rfl fun i _ => h i
private lemma fe (A : 𝕄) (u v : 𝕍) : star v ⬝ᵥ A *ᵥ u = ∑ a, ∑ b, conj (v a) * (A a b * u b) := by
 simp only [dotProduct, Matrix.mulVec, mul_sum, Pi.star_apply, RCLike.star_def]
private lemma fc (A : 𝕄) (u v : 𝕍) : star v ⬝ᵥ A *ᵥ u = conj (star u ⬝ᵥ Aᴴ *ᵥ v) := by
 rw [fe, fe, sum_comm]
 simp only [map_sum, map_mul, Matrix.conjTranspose_apply, RCLike.star_def, conj_conj]
 exact sc fun a => sc fun b => by ring
private lemma dc (u v : 𝕍) : star v ⬝ᵥ u = conj (star u ⬝ᵥ v) := by
 simp only [dotProduct, Pi.star_apply, RCLike.star_def, map_sum, map_mul, conj_conj]
 exact sc fun a => by ring
private lemma pl (c : ℂ) (u v : 𝕍) : (star v ⬝ᵥ fun a => c * u a) = c * (star v ⬝ᵥ u) := by
 simp only [dotProduct, mul_sum]
 exact sc fun a => by ring
private lemma ii {i j : Fin n} {f : Fin n → Fin (n + n)} (hf : ∀ i j, f i = f j → i = j) :
  (if i = j then (1 : ℂ) else 0) = if f i = f j then 1 else 0 := by
 by_cases h : i = j
 ·rw [if_pos h, if_pos (congrArg f h)]
 ·rw [if_neg h, if_neg fun e => h (hf i j e)]
private lemma ap {q r : Fin n → M → 𝕍} (c : (M → 𝕍) → Prop) (h : ∀ j, c (q j)) (h' : ∀ j, c (r j)) :
  ∀ j, c (Fin.append q r j) :=
 addCases (fun j => by rw [append_left]; exact h j) fun j => by rw [append_right]; exact h' j
private lemma dbl (x y : Fin 2 → 𝕍) : 2 * (∑ b, ∑ a, ‖x b a‖ ^ 2 + ∑ b, ∑ a, ‖y b a‖ ^ 2) -
  ∑ b, ∑ a, ‖x b a + y b a‖ ^ 2 = ∑ b, ∑ a, ‖x b a - y b a‖ ^ 2 := by
 have h : ∀ x y : ℂ, ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) - ‖x + y‖ ^ 2 := fun x y => by
  simp only [Complex.sq_norm, Complex.normSq_apply, add_re, Complex.add_im, sub_re, Complex.sub_im]
  ring
 simp only [h, sum_sub_distrib, ← mul_sum, sum_add_distrib]

variable (A B : M → 𝕄) (q r : Fin n → M → 𝕍) (p p' : M)
private lemma xs (h : ∀ k, A (-k) = (A k)ᴴ) : X A q p p' = X A q p' p := by
 unfold pairX
 rw [re_sum, re_sum]
 refine sc fun j => ?_
 rw [fc, ← h, neg_sub, conj_re]
private lemma ys : Y q p p' = Y q p' p := by
 unfold pairYsq
 rw [sum_comm]
 exact congrArg Complex.re (sc fun i => sc fun j => mul_comm _ _)
private lemma app_X : X A (Fin.append q r) p p' = X A q p p' + X A r p p' := by
 unfold pairX
 rw [sum_univ_add, add_re]
 simp only [append_left, append_right]
private lemma add_X : X N(A, B) q p p' = X A q p p' + X B q p p' := by
 unfold pairX
 rw [← add_re, ← sum_add_distrib]
 simp only [Matrix.add_mulVec, dotProduct_add]
private lemma sub_X : X D(A, B) q p p' = X A q p p' - X B q p p' := by
 unfold pairX
 rw [← sub_re, ← sum_sub_distrib]
 simp only [Matrix.sub_mulVec, dotProduct_sub]
private lemma app_Y : Y (Fin.append q r) p p' = Y q p p' + Y r p p' +
  2 * (∑ i, ∑ j, (star (q i p) ⬝ᵥ r j p) * (star (r j p') ⬝ᵥ q i p')).re := by
 have h1 : ∑ i, ∑ j, (star (r i p) ⬝ᵥ q j p) * (star (q j p') ⬝ᵥ r i p') =
   conj (∑ i, ∑ j, (star (q i p) ⬝ᵥ r j p) * (star (r j p') ⬝ᵥ q i p')) := by
  rw [map_sum, sum_comm]
  refine sc fun i => ?_
  rw [map_sum]
  refine sc fun j => ?_
  rw [map_mul, ← dc (q i p) (r j p), ← dc (r j p') (q i p')]
 have h2 := congrArg Complex.re h1
 rw [conj_re] at h2
 unfold pairYsq
 simp only [sum_univ_add, append_left, append_right, sum_add_distrib, add_re] at h2 ⊢
 linarith
private lemma ssm (c : ℝ) : c * pairSS q p p' = 2 * (c * Y q p p' + c * Y R(q) p p') -
  c * Y (Fin.append q R(q)) p p' := by
 rw [app_Y q R(q) p p']
 unfold pairSS
 ring
private lemma snm (c : ℝ) : c * pairSN D(A, B) q p p' =
  2 * (c * X A q p p' + c * X B R(q) p p') -
   c * X N(A, B) (Fin.append q R(q)) p p' := by
 unfold pairSN
 rw [sub_X A B q, sub_X A B R(q), app_X, add_X A B q, add_X A B R(q)]
 ring
private lemma cau : 0 ≤ pairSS q p p' ∧ pairSN A q p p' ^ 2 ≤ pairSS q p p' * pairZsq A (p' - p) := by
 have ex : ∀ v v' : Fin n → 𝕍, ∃ f : Fin n → ℤ → 𝕍, (∀ j, f j 0 = v j) ∧ ∀ j, f j 1 = v' j := fun v v' =>
  ⟨fun j x => if x = 0 then v j else v' j, fun j => if_pos rfl, fun j => if_neg one_ne_zero⟩
 obtain ⟨f, f0, f1⟩ := ex (fun j => q j p) fun j => q j p'
 obtain ⟨g, g0, g1⟩ := ex (fun j => -trevHat (q j) p) fun j => trevHat (q j) p'
 have h := HubbardTexture.pair_cauchy (Ph := fun _ : ℤ => A (p' - p)) (ψ := Fin.append f g) 0 1
 have hX : X (fun _ : ℤ => A (p' - p)) (Fin.append f g) 0 1 = pairSN A q p p' := by
  rw [app_X]
  unfold pairSN pairX
  simp only [f0, f1, g0, g1, Matrix.mulVec_neg, dotProduct_neg, Finset.sum_neg_distrib, Complex.neg_re]
  ring
 have hY : Y (Fin.append f g) 0 1 = pairSS q p p' := by
  rw [app_Y]
  unfold pairSS pairYsq
  simp only [f0, f1, g0, g1, star_neg, neg_dotProduct, dotProduct_neg, neg_neg, neg_mul, Finset.sum_neg_distrib,
   Complex.neg_re]
  ring
 rw [hX, hY] at h
 exact h

end

section

variable {α : Type*} [MeasurableSpace α] {ρ : Measure α}
private lemma icg {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : α → G} (h : ∀ x, f x = g x) :
  ∫ x, f x ∂ρ = ∫ x, g x ∂ρ := integral_congr_ae (ae_of_all _ h)
private lemma re_int {F : α → ℂ} (h : Integrable F ρ) : Integrable (fun z => (F z).re) ρ ∧ ∫ z, (F z).re ∂ρ = (∫ z, F z ∂ρ).re :=
 ⟨Complex.reCLM.integrable_comp h, Complex.reCLM.integral_comp_comm h⟩
private lemma ci {F : α → ℂ} (h : Integrable F ρ) : Integrable (fun z => conj (F z)) ρ :=
 h.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable h.1) (ae_of_all _ fun z => (Complex.norm_conj (F z)).le)
private lemma bi {κ F : α → ℂ} {B : ℝ} (hκ : Me κ) (hB : ∀ z, ‖κ z‖ ≤ B) (h : Integrable F ρ) :
  Integrable (fun z => κ z * F z) ρ :=
 (h.norm.const_mul B).mono' (hκ.aestronglyMeasurable.mul h.1) (ae_of_all _ fun z =>
  (norm_mul (κ z) (F z)).le.trans (mr (hB z) (norm_nonneg (F z))))
private lemma lin3 {F G H E : α → ℝ} (hF : Integrable F ρ) (hG : Integrable G ρ) (hH : Integrable H ρ) (e : ∀ z, E z = 2 * (F z + G z) - H z) :
  Integrable E ρ ∧ ∫ z, E z ∂ρ = 2 * (∫ z, F z ∂ρ + ∫ z, G z ∂ρ) - ∫ z, H z ∂ρ := by
 have h : Integrable (fun z => 2 * (F z + G z)) ρ := (hF.add hG).const_mul 2
 exact ⟨(h.sub hH).congr (ae_of_all _ fun z => (e z).symm), by rw [icg e, integral_sub h hH, icm, iadd hF hG]⟩
private lemma ei {f : M → 𝕍} (hf : Me f) (h : Integrable (fun p => ∑ a, ‖f p a‖) ν) (a : Fin 2) :
  Integrable (fun p => f p a) ν :=
 h.mono' (measurable_pi_iff.1 hf a).aestronglyMeasurable (ae_of_all _ fun p =>
  single_le_sum (f := fun a => ‖f p a‖) (fun _ _ => norm_nonneg _) (mem_univ a))

variable {P P' : M → 𝕄} {q r : Fin n → M → 𝕍} {V' : ℝ} {u : M → ℝ} (hW0 : ∀ p, 0 ≤ W p) (D : PairData ν W P q V)
 (D' : PairData ν W P' r V') (hu : Me u) (hu' : ∃ C, ∀ p, |u p| ≤ C * (1 + W p))

local notation:max "Q(" u ", " j ", " z ")" =>
 star Z(u, q j, (Prod.fst z)) ⬝ᵥ P (Prod.fst z - Prod.snd z) *ᵥ Z(u, q j, (Prod.snd z))
local notation:max "G(" u ", " i ", " j ", " p ")" => star (q i p) ⬝ᵥ Z(u, q j, p)

include D
private lemma ent_P (a b : Fin 2) : Me fun k => P k a b := by
 have h : @Measurable M (Fin 2 → 𝕍) _ _ P := D.meas_Ph
 exact measurable_pi_iff.1 (measurable_pi_iff.1 h a) b
private lemma ent_q (j : Fin n) (a : Fin 2) : Me fun p => q j p a := measurable_pi_iff.1 (D.meas_ψ j) a
private lemma ki {f g : M → 𝕍} (hf : E(f)) (hg : E(g)) :
  Integrable (fun z : M × M => K(P, f, g, z)) ν₂ := by
 obtain ⟨B, hB⟩ := D.bound_Ph
 simp only [fe]
 refine isum _ fun a _ => isum _ fun b _ => ?_
 have h : Integrable (fun z : M × M => conj (f z.1 a) * g z.2 b) ν₂ := (ci (hf a)).mul_prod (hg b)
 have hP : Me fun z : M × M => P (z.1 - z.2) a b := (ent_P D a b).comp (measurable_fst.sub measurable_snd)
 exact (bi hP (fun z => hB _ _ _) h).congr (ae_of_all _ fun z => by (try dsimp only); ring)
private lemma mv_int {g : M → 𝕍} (hg : E(g)) (p : M) (a : Fin 2) :
  Integrable (fun p' => (P (p - p') *ᵥ g p') a) ν := by
 obtain ⟨B, hB⟩ := D.bound_Ph
 simp only [Matrix.mulVec, dotProduct]
 exact isum _ fun b _ =>
  bi ((ent_P D a b).comp (measurable_const.sub measurable_id)) (fun z => hB _ _ _) (hg b)
private lemma fi {f g : M → 𝕍} (h : M → 𝕍) (hf : E(f)) (hg : E(g))
  (hr : ∀ p a, ∫ p', (P (p - p') *ᵥ g p') a ∂ν = h p a) :
  ∫ z, K(P, f, g, z) ∂ν₂ = ∫ p, star (f p) ⬝ᵥ h p ∂ν := by
 rw [integral_prod _ (ki D hf hg)]
 refine icg fun p => ?_
 calc ∫ p', star (f p) ⬝ᵥ P (p - p') *ᵥ g p' ∂ν = ∫ p', ∑ a, conj (f p a) * (P (p - p') *ᵥ g p') a ∂ν := rfl
  _ = ∑ a, conj (f p a) * h p a := by
    rw [lsum _ fun a _ => (mv_int D hg p a).const_mul _]
    exact sc fun a => by rw [icm, hr]
  _ = star (f p) ⬝ᵥ h p := rfl

include D' in
private lemma fa {f : M → 𝕍} (hf : E(f)) :
  ∫ z, star (f z.1) ⬝ᵥ (P (z.1 - z.2) + P' (z.1 - z.2)) *ᵥ f z.2 ∂ν₂ =
   ∫ z, K(P, f, f, z) ∂ν₂ + ∫ z, K(P', f, f, z) ∂ν₂ := by
 rw [← iadd (ki D hf hf) (ki D' hf hf)]
 exact icg fun z => by rw [Matrix.add_mulVec, dotProduct_add]

include hW0

omit D in
include hu' in
private lemma dom {E : Type*} [NormedAddCommGroup E] {F : M → E} {t G : M → ℝ} (hF : AEStronglyMeasurable F ν)
  (hG : Integrable (fun p => t p * G p) ν) (ht : ∀ p, 1 + W p ≤ t p) (h0 : ∀ p, 0 ≤ G p) (hb : ∀ p, ‖F p‖ ≤ |u p| * G p) :
  Integrable F ν := by
 obtain ⟨C, hC⟩ := hu'
 refine (hG.const_mul |C|).mono' hF (ae_of_all _ fun p => (hb p).trans ?_)
 have h1 : 0 ≤ 1 + W p := by linarith [hW0 p]
 have h2 : |u p| ≤ |C| * t p := (hC p).trans ((mr (le_abs_self C) h1).trans
  (mul_le_mul_of_nonneg_left (ht p) (abs_nonneg C)))
 rw [← mul_assoc]
 exact mr h2 (h0 p)

omit D in
private lemma os (p : M) : 1 + W p ≤ (1 + W p) ^ 2 := by nlinarith [hW0 p]

include hu hu'
private lemma int_u (j : Fin n) (a : Fin 2) : Integrable (fun p => (u p : ℂ) * q j p a) ν := by
 refine dom hW0 hu' ((measurable_ofReal.comp hu).mul (ent_q D j a)).aestronglyMeasurable (D.decay j).1
  (fun p => le_rfl) (fun p => sum_nonneg fun _ _ => norm_nonneg _) fun p => ?_
 rw [norm_mul, norm_real, norm_eq_abs]
 exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun a => ‖q j p a‖) (fun _ _ => norm_nonneg _) (mem_univ a))
  (abs_nonneg _)
private lemma int_sq (j : Fin n) : Integrable (fun p => u p * S(q j, p)) ν := by
 have hS : Me fun p => S(q j, p) :=
  univ.measurable_fun_sum fun a _ => (ent_q D j a).norm.pow_const 2
 have h0 : ∀ p, 0 ≤ S(q j, p) := fun p => sum_nonneg fun _ _ => sq_nonneg _
 refine dom hW0 hu' (hu.mul hS).aestronglyMeasurable (D.decay j).2 (os hW0) h0 fun p => ?_
 rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (h0 p)]
private lemma int_g (i j : Fin n) : Integrable (fun p => G(u, i, j, p)) ν := by
 have hm : Me fun p => G(u, i, j, p) :=
  univ.measurable_fun_sum fun a _ => (Complex.continuous_conj.measurable.comp (ent_q D i a)).mul
   ((measurable_ofReal.comp hu).mul (ent_q D j a))
 refine dom (t := fun p => (1 + W p) ^ 2) (G := fun p => S(q i, p) + S(q j, p)) hW0 hu' hm.aestronglyMeasurable
  (((D.decay i).2.add (D.decay j).2).congr (ae_of_all _ fun p => (mul_add _ _ _).symm)) (os hW0)
  (fun p => add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)) fun p => ?_
 rw [← sum_add_distrib, mul_sum]
 refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
 show ‖conj (q i p a) * ((u p : ℂ) * q j p a)‖ ≤ _
 rw [norm_mul, norm_mul, norm_real, norm_eq_abs, Complex.norm_conj, mul_left_comm]
 refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
 nlinarith [sq_nonneg (‖q i p a‖ - ‖q j p a‖), sq_nonneg ‖q i p a‖, sq_nonneg ‖q j p a‖]
private lemma di : Integrable (fun p => u p * ∑ j, S(q j, p)) ν :=
 (isum univ fun j _ => int_sq hW0 D hu hu' j).congr (ae_of_all _ fun p => (mul_sum _ _ _).symm)
private lemma intX : Integrable (fun z : M × M => u z.1 * u z.2 * X P q z.1 z.2) ν₂ ∧
  ∫ z, u z.1 * u z.2 * X P q z.1 z.2 ∂ν₂ =
   ∑ j, (∫ z, Q(u, j, z) ∂ν₂).re := by
 have hk := fun j => re_int (ki (f := fun p => Z(u, q j, p)) (g := fun p => Z(u, q j, p)) D
  (int_u hW0 D hu hu' j) (int_u hW0 D hu hu' j))
 have e : ∀ z : M × M, ∑ j, (Q(u, j, z)).re =
   u z.1 * u z.2 * X P q z.1 z.2 := fun z => by
  rw [xs P q z.1 z.2 D.herm]
  unfold pairX
  rw [re_sum, mul_sum]
  refine sc fun j => ?_
  rw [← Complex.re_ofReal_mul, fe, fe, mul_sum]
  refine congrArg Complex.re (sc fun a => ?_)
  rw [mul_sum]
  refine sc fun b => ?_
  rw [map_mul, conj_ofReal, ofReal_mul]
  ring
 refine ⟨(isum univ fun j _ => (hk j).1).congr (ae_of_all _ e), (icg e).symm.trans ?_⟩
 rw [lsum _ fun j _ => (hk j).1]
 exact sc fun j => (hk j).2
private lemma intY : Integrable (fun z : M × M => u z.1 * u z.2 * Y q z.1 z.2) ν₂ ∧
  ∫ z, u z.1 * u z.2 * Y q z.1 z.2 ∂ν₂ = ∑ j, ∑ i, ‖∫ p, G(u, i, j, p) ∂ν‖ ^ 2 := by
 have hk := fun j i => re_int ((int_g hW0 D hu hu' i j).mul_prod (ci (int_g hW0 D hu hu' i j)))
 have hs := fun j => isum univ fun i _ => (hk j i).1
 have e : ∀ z : M × M, ∑ j, ∑ i, ((star (q i z.1) ⬝ᵥ Z(u, q j, z.1)) * conj (star (q i z.2) ⬝ᵥ Z(u, q j, z.2))).re =
   u z.1 * u z.2 * Y q z.1 z.2 := fun z => by
  unfold pairYsq
  rw [sum_comm, re_sum, mul_sum]
  refine sc fun i => ?_
  rw [re_sum, mul_sum]
  refine sc fun j => ?_
  rw [← Complex.re_ofReal_mul, pl, pl, map_mul, conj_ofReal, ← dc, ofReal_mul]
  exact congrArg Complex.re (by ring)
 refine ⟨(isum univ fun j _ => hs j).congr (ae_of_all _ e), (icg e).symm.trans ?_⟩
 rw [lsum _ fun j _ => hs j]
 refine sc fun j => ?_
 rw [lsum _ fun i _ => (hk j i).1]
 refine sc fun i => (hk j i).2.trans ?_
 rw [integral_prod_mul (fun p => G(u, i, j, p)) (fun p => conj (G(u, i, j, p))),
  integral_conj, Complex.mul_conj', ← ofReal_pow, ofReal_re]

omit hu hu'

omit D in
private lemma og : ∃ C, ∀ p : M, |(1 : ℝ)| ≤ C * (1 + W p) := ⟨1, fun p => by rw [abs_one]; linarith [hW0 p]⟩
private lemma int_q (j : Fin n) (a : Fin 2) : Integrable (fun p => q j p a) ν := by
 have h := int_u hW0 D (measurable_const (a := (1 : ℝ))) (og hW0) j a
 simpa only [Complex.ofReal_one, one_mul] using h
private lemma wt (hW : Me W) {h : M × M → ℝ} (hh : Me h)
  (hh1 : ∃ C, ∀ z, |h z| ≤ C * ((1 + W z.1) * (1 + W z.2))) :
  Integrable (fun z => h z * X P q z.1 z.2) ν₂ ∧ Integrable (fun z => h z * Y q z.1 z.2) ν₂ := by
 obtain ⟨C, hC⟩ := hh1
 have w0 : ∀ p, 0 ≤ 1 + W p := fun p => by linarith [hW0 p]
 have key : ∀ k : M × M → ℝ, Integrable (fun z => (1 : ℝ) * 1 * k z) ν₂ →
   Integrable (fun z => (1 + W z.1) * (1 + W z.2) * k z) ν₂ → Integrable (fun z => h z * k z) ν₂ := fun k h1 h2 => by
  simp only [one_mul] at h1
  refine (h2.norm.const_mul |C|).mono' (hh.aestronglyMeasurable.mul h1.1) (ae_of_all _ fun z => ?_)
  have h0 := mul_nonneg (w0 z.1) (w0 z.2)
  show ‖h z * k z‖ ≤ |C| * ‖(1 + W z.1) * (1 + W z.2) * k z‖
  rw [norm_mul (h z) (k z), norm_mul ((1 + W z.1) * (1 + W z.2)) (k z), norm_eq_abs (h z),
   norm_eq_abs ((1 + W z.1) * (1 + W z.2)), abs_of_nonneg h0, ← mul_assoc]
  exact mr ((hC z).trans (mr (le_abs_self C) h0)) (norm_nonneg _)
 have m1 : Me fun _ : M => (1 : ℝ) := measurable_const
 have m2 : Me fun p => 1 + W p := measurable_const.add hW
 have g2 : Gr((fun p => 1 + W p)) := ⟨1, fun p => by rw [abs_of_nonneg (w0 p), one_mul]⟩
 exact ⟨key _ (intX hW0 D m1 (og hW0)).1 (intX hW0 D m2 g2).1,
  key _ (intY hW0 D m1 (og hW0)).1 (intY hW0 D m2 g2).1⟩

include D'
private lemma orth (hc : ∀ j p a, ∫ p', (P (p - p') *ᵥ r j p') a ∂ν = 0) (i j : Fin n) :
  ∫ p, star (q i p) ⬝ᵥ r j p ∂ν = 0 := by
 have hq := int_q hW0 D i
 have hr := int_q hW0 D' j
 calc ∫ p, star (q i p) ⬝ᵥ r j p ∂ν = ∫ p, conj (star (r j p) ⬝ᵥ q i p) ∂ν := icg fun p => dc (r j p) (q i p)
  _ = conj (∫ p, star (r j p) ⬝ᵥ q i p ∂ν) := integral_conj
  _ = conj (∫ z, K(P, r j, q i, z) ∂ν₂) := by
    rw [fi D (q i) hr hq (D.reproducing i)]
  _ = ∫ z, conj (K(P, r j, q i, z)) ∂ν₂ := integral_conj.symm
  _ = ∫ z, (fun y : M × M => K(P, q i, r j, y)) z.swap ∂ν₂ := icg fun z => by
    show conj (K(P, r j, q i, z)) = star (q i z.2) ⬝ᵥ P (z.2 - z.1) *ᵥ r j z.1
    rw [fc (P (z.2 - z.1)) (r j z.1) (q i z.2), ← D.herm, neg_sub]
  _ = ∫ y : M × M, K(P, q i, r j, y) ∂ν₂ := integral_prod_swap (fun y : M × M => K(P, q i, r j, y))
  _ = ∫ p, star (q i p) ⬝ᵥ (fun _ => 0) ∂ν := fi D (fun _ _ => 0) hq hr (hc j)
  _ = 0 := by simp [dotProduct]
private lemma comb (hc : ∀ j p a, ∫ p', (P' (p - p') *ᵥ q j p') a ∂ν = 0)
  (hc' : ∀ j p a, ∫ p', (P (p - p') *ᵥ r j p') a ∂ν = 0) (hN : Integrable (pairZsq fun k => P k - P' k) ν) :
  PairData ν W N(P, P') (Fin.append q r) (∫ k, pairZsq N(P, P') k ∂ν) := by
 have o1 := orth hW0 D D' hc'
 have o2 := orth hW0 D' D hc
 obtain ⟨B, hB⟩ := D.bound_Ph
 obtain ⟨B', hB'⟩ := D'.bound_Ph
 have rep : ∀ g : M → 𝕍, E(g) → ∀ p a, ∫ p', ((P (p - p') + P' (p - p')) *ᵥ g p') a ∂ν =
   ∫ p', (P (p - p') *ᵥ g p') a ∂ν + ∫ p', (P' (p - p') *ᵥ g p') a ∂ν := fun g hg p a => by
  rw [← iadd (mv_int D hg p a) (mv_int D' hg p a)]
  exact icg fun p' => congrFun (Matrix.add_mulVec _ _ _) a
 have ne : ∀ i j : Fin n, castAdd n i ≠ natAdd n j := fun i j e => by
  have h := congrArg Fin.val e
  change (i : ℕ) = n + (j : ℕ) at h
  have := i.isLt
  omega
 refine
  {meas_Ph := ?_, meas_ψ := ap Me D.meas_ψ D'.meas_ψ, bound_Ph := ⟨B + B', fun k a b => ?_⟩, herm := fun k => ?_,
   decay := ap (fun f => Integrable (fun p => (1 + W p) * ∑ a, ‖f p a‖) ν ∧ Integrable (fun p => (1 + W p) ^ 2 * S(f, p)) ν) D.decay D'.decay,
   orthonormal := ?_, reproducing := ap (fun f => ∀ p a, ∫ p', ((P (p - p') + P' (p - p')) *ᵥ f p') a ∂ν = f p a) (fun j p a => ?_) fun j p a => ?_,
   plancherel := ⟨?_, rfl⟩, positive := ?_ }
 ·have h : @Measurable M (Fin 2 → 𝕍) _ _ (fun k a b => P k a b + P' k a b) :=
   measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => (ent_P D a b).add (ent_P D' a b)
  exact h
 ·show ‖P k a b + P' k a b‖ ≤ B + B'
  exact (norm_add_le _ _).trans (add_le_add (hB k a b) (hB' k a b))
 ·show P (-k) + P' (-k) = (P k + P' k)ᴴ
  rw [D.herm, D'.herm, Matrix.conjTranspose_add]
 ·refine addCases (fun i => addCases (fun j => ?_) fun j => ?_) fun i => addCases (fun j => ?_) fun j => ?_
  ·rw [append_left, append_left, D.orthonormal]
   exact ii fun _ _ e => Fin.castAdd_injective n n e
  ·rw [append_left, append_right, o1, if_neg (ne i j)]
  ·rw [append_left, append_right, o2, if_neg fun e => ne j i e.symm]
  ·rw [append_right, append_right, D'.orthonormal]
   exact ii fun _ _ e => Fin.natAdd_injective n n e
 ·rw [rep _ (int_q hW0 D j), D.reproducing, hc, add_zero]
 ·rw [rep _ (int_q hW0 D' j), D'.reproducing, hc', zero_add]
 ·refine (lin3 D.plancherel.1 D'.plancherel.1 hN fun k => ?_).1
  have h := dbl (P k) (P' k)
  show ∑ b, ∑ a, ‖P k b a + P' k b a‖ ^ 2 = 2 * (∑ b, ∑ a, ‖P k b a‖ ^ 2 + ∑ b, ∑ a, ‖P' k b a‖ ^ 2) -
   ∑ b, ∑ a, ‖P k b a - P' k b a‖ ^ 2
  linarith
 ·intro f hf h1 h2
  rw [sum_univ_add]
  simp only [append_left, append_right]
  refine (add_le_add (D.positive f hf h1 h2) (D'.positive f hf h1 h2)).trans (le_of_eq ?_)
  rw [← add_re]
  exact congrArg Complex.re (fa D D' (ei hf h1)).symm

include hu hu'
private lemma da : ∫ p, u p * ∑ j, ∑ a, (‖q j p a‖ ^ 2 + ‖r j p a‖ ^ 2) ∂ν =
  ∫ p, u p * ∑ j, S(q j, p) ∂ν + ∫ p, u p * ∑ j, S(r j, p) ∂ν := by
 rw [← iadd (di hW0 D hu hu') (di hW0 D' hu hu')]
 exact icg fun p => by simp only [sum_add_distrib, mul_add]

omit hW0 D D' hu hu'
private lemma de (u : M → ℝ) (q r : Fin n → M → 𝕍) :
  ∫ p, u p * ∑ j, S(Fin.append q r j, p) ∂ν = ∫ p, u p * ∑ j, ∑ a, (‖q j p a‖ ^ 2 + ‖r j p a‖ ^ 2) ∂ν :=
 icg fun p => by
  rw [sum_univ_add]
  simp only [append_left, append_right, sum_add_distrib]
private lemma cmb (hW0 : ∀ p, 0 ≤ W p) (T : TimeData ν W P P' q V) :
  PairData ν W N(P, P') (Fin.append q R(q)) (∫ k, pairZsq N(P, P') k ∂ν) :=
 comb hW0 T.data T.data' T.cross T.cross' T.plancherel.1

include hW0 D hu hu'
private lemma dif : Integrable (fun z : M × M => u z.1 * u z.2 * (X P q z.1 z.2 - Y q z.1 z.2)) ν₂ ∧
  ∫ z, u z.1 * u z.2 * (X P q z.1 z.2 - Y q z.1 z.2) ∂ν₂ =
   ∑ j, (∫ z, Q(u, j, z) ∂ν₂).re -
    ∑ j, ∑ i, ‖∫ p, G(u, i, j, p) ∂ν‖ ^ 2 := by
 have x := intX hW0 D hu hu'
 have y := intY hW0 D hu hu'
 simp only [mul_sub]
 exact ⟨x.1.sub y.1, by rw [integral_sub x.1 y.1, x.2, y.2]⟩
private lemma wave (h2 : Gr((fun p => u p ^ 2))) (j : Fin n) : Me (fun p => Z(u, q j, p)) ∧
  Integrable (fun p => ∑ a, ‖(u p : ℂ) * q j p a‖) ν ∧ Integrable (fun p => ∑ a, ‖(u p : ℂ) * q j p a‖ ^ 2) ν ∧
  ∀ p, ∑ a, ‖(u p : ℂ) * q j p a‖ ^ 2 = u p ^ 2 * S(q j, p) := by
 have e : ∀ p, ∑ a, ‖(u p : ℂ) * q j p a‖ ^ 2 = u p ^ 2 * S(q j, p) := fun p => by
  rw [mul_sum]
  refine sc fun a => ?_
  rw [norm_mul, norm_real, norm_eq_abs, mul_pow, sq_abs]
 exact ⟨measurable_pi_iff.2 fun a => (measurable_ofReal.comp hu).mul (ent_q D j a),
  isum _ fun a _ => (int_u hW0 D hu hu' j a).norm,
  (int_sq hW0 D (hu.pow_const 2) h2 j).congr (ae_of_all _ fun p => (e p).symm), e⟩
private lemma tn (h2 : Gr((fun p => u p ^ 2))) :
  0 ≤ ∫ z, u z.1 * u z.2 * (X P q z.1 z.2 - Y q z.1 z.2) ∂ν₂ := by
 rw [(dif hW0 D hu hu').2, sub_nonneg]
 refine sum_le_sum fun j _ => ?_
 obtain ⟨hm, h3, h4, -⟩ := wave hW0 D hu hu' h2 j
 exact D.positive (fun p => Z(u, q j, p)) hm h3 h4
private lemma tl (h2 : Gr((fun p => u p ^ 2)))
  (hle : ∀ f : M → 𝕍, Me f → Integrable (fun p => ∑ a, ‖f p a‖) ν → Integrable (fun p => S(f, p)) ν →
   (∫ z, K(P, f, f, z) ∂ν₂).re ≤ ∫ p, S(f, p) ∂ν) :
  ∫ z, u z.1 * u z.2 * (X P q z.1 z.2 - Y q z.1 z.2) ∂ν₂ ≤ ∫ p, u p ^ 2 * ∑ j, S(q j, p) ∂ν := by
 have hd : ∫ p, u p ^ 2 * ∑ j, S(q j, p) ∂ν = ∑ j, ∫ p, u p ^ 2 * S(q j, p) ∂ν := by
  rw [← lsum _ fun j _ => int_sq hW0 D (hu.pow_const 2) h2 j]
  exact icg fun p => mul_sum _ _ _
 rw [(dif hW0 D hu hu').2, hd]
 refine (sub_le_self _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans (sum_le_sum fun j _ => ?_)
 obtain ⟨hm, h3, h4, e⟩ := wave hW0 D hu hu' h2 j
 exact (hle (fun p => Z(u, q j, p)) hm h3 h4).trans (le_of_eq (icg e))

end
private lemma diag (hW : Me W) (hW0 : ∀ p, 0 ≤ W p) (T : TimeData ν W Ph Ph' ψ V) {u : M → ℝ} (hu : Me u)
  (h : Gr(u)) : Integrable (fun z : M × M => u z.1 * pairSS ψ z.1 z.2) ν₂ ∧ ∫ z, u z.1 * pairSS ψ z.1 z.2 ∂ν₂ =
   ∫ p, u p * ∑ j, ∑ a, (‖ψ j p a‖ ^ 2 + ‖trevHat (ψ j) p a‖ ^ 2) ∂ν ∧
  ∫ z, u z.1 * pairSN D(Ph, Ph') ψ z.1 z.2 ∂ν₂ =
   ∫ p, u p * ∑ j, ∑ a, (‖ψ j p a‖ ^ 2 + ‖trevHat (ψ j) p a‖ ^ 2) ∂ν := by
 have A := HubbardTexture.lemma_5_1_a hW hW0 T.data u hu h
 have B := HubbardTexture.lemma_5_1_a hW hW0 T.data' u hu h
 have C := HubbardTexture.lemma_5_1_a hW hW0 (cmb hW0 T) u hu h
 have R := da hW0 T.data T.data' hu h
 have E := de (ν := ν) u ψ R(ψ)
 have s := lin3 A.2.1 B.2.1 C.2.1 fun z => ssm ψ z.1 z.2 (u z.1)
 refine ⟨s.1, s.2.trans ?_, (lin3 A.1 B.1 C.1 fun z => snm Ph Ph' ψ z.1 z.2 (u z.1)).2.trans ?_⟩
 ·rw [A.2.2.2, B.2.2.2, C.2.2.2, E, R]
  ring
 ·rw [A.2.2.1, B.2.2.1, C.2.2.1, E, R]
  ring

/-- `|S · N|² ≤ |S|² |N|²` for the matrices `S(p, p')` and `N(p, p')`, and `|S|² ≥ 0`. -/
theorem time_cauchy (Nh : M → Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin n → M → Fin 2 → ℂ) (p p' : M) :
    0 ≤ pairSS ψ p p' ∧ pairSN Nh ψ p p' ^ 2 ≤ pairSS ψ p p' * pairZsq Nh (p' - p) := by
 exact cau Nh ψ p p'

/-- `|S|²` and `S · N` are symmetric in `p` and `p'`. -/
theorem time_symm (T : TimeData ν W Ph Ph' ψ V) (p p' : M) :
    pairSS ψ p p' = pairSS ψ p' p ∧ pairSN (fun k => Ph k - Ph' k) ψ p p' = pairSN (fun k => Ph k - Ph' k) ψ p' p := by
 have hN : ∀ k, D(Ph, Ph') (-k) = (D(Ph, Ph') k)ᴴ := fun k => by
  show Ph (-k) - Ph' (-k) = (Ph k - Ph' k)ᴴ
  rw [T.data.herm, T.data'.herm, Matrix.conjTranspose_sub]
 constructor
 ·have h := ssm ψ p p' 1
  rw [ys ψ p p', ys R(ψ) p p', ys (Fin.append ψ R(ψ)) p p',
   ← ssm ψ p' p 1, one_mul, one_mul] at h
  exact h
 ·unfold pairSN
  rw [xs _ ψ p p' hN, xs _ R(ψ) p p' hN]

/-- The integrals with a product of two weights exist. -/
theorem time_integrable (hW : Measurable W) (hW0 : ∀ p, 0 ≤ W p) (T : TimeData ν W Ph Ph' ψ V) (h : M × M → ℝ) (hh : Measurable h)
    (hh1 : ∃ C, ∀ z, |h z| ≤ C * ((1 + W z.1) * (1 + W z.2))) :
    Integrable (fun z : M × M => h z * pairSS ψ z.1 z.2) (ν.prod ν) ∧
      Integrable (fun z : M × M => h z * pairSN (fun k => Ph k - Ph' k) ψ z.1 z.2) (ν.prod ν) := by
 have A := wt hW0 T.data hW hh hh1
 have B := wt hW0 T.data' hW hh hh1
 have C := wt hW0 (cmb hW0 T) hW hh hh1
 exact ⟨(lin3 A.2 B.2 C.2 fun z => ssm ψ z.1 z.2 (h z)).1, (lin3 A.1 B.1 C.1 fun z => snm Ph Ph' ψ z.1 z.2 (h z)).1⟩

/-- `S N = S² = Γ + Γ'`: for a function `u` of `p` alone both kernels have the integral `∫ u(p) tr (Γ + Γ')(p, p) dp`. In
particular the integral of `u(p) S · T` is zero. -/
theorem time_diagonal (hW : Measurable W) (hW0 : ∀ p, 0 ≤ W p) (T : TimeData ν W Ph Ph' ψ V) (u : M → ℝ) (hu : Measurable u)
    (hu1 : ∃ C, ∀ p, |u p| ≤ C * (1 + W p)) :
    ∫ z : M × M, u z.1 * pairSS ψ z.1 z.2 ∂ν.prod ν = ∫ p, u p * ∑ j, ∑ a, (‖ψ j p a‖ ^ 2 + ‖trevHat (ψ j) p a‖ ^ 2) ∂ν ∧
      ∫ z : M × M, u z.1 * pairSN (fun k => Ph k - Ph' k) ψ z.1 z.2 ∂ν.prod ν =
        ∫ p, u p * ∑ j, ∑ a, (‖ψ j p a‖ ^ 2 + ‖trevHat (ψ j) p a‖ ^ 2) ∂ν := by
 exact (diag hW hW0 T hu hu1).2

/-- **Lemma 5.2** for one real function `φ`: `Tr φ S φ T + Tr φ S² φ ≥ 0`. -/
theorem time_free (hW : Measurable W) (hW0 : ∀ p, 0 ≤ W p) (T : TimeData ν W Ph Ph' ψ V) (φ : M → ℝ) (hφ : Measurable φ)
    (hφ1 : ∃ C, ∀ p, φ p ^ 2 ≤ C * (1 + W p)) :
    0 ≤ ∫ z : M × M, (φ z.1 * φ z.2 * (pairSN (fun k => Ph k - Ph' k) ψ z.1 z.2 - pairSS ψ z.1 z.2) +
      1 / 2 * (φ z.1 ^ 2 + φ z.2 ^ 2) * pairSS ψ z.1 z.2) ∂ν.prod ν := by
 obtain ⟨c, hc⟩ := hφ1
 have hg2 : Gr((fun p => φ p ^ 2)) := ⟨c, fun p => by show |φ p ^ 2| ≤ _; rw [abs_of_nonneg (sq_nonneg _)]; exact hc p⟩
 have hg : Gr(φ) := ⟨1 + c, fun p => by
  have h1 : |φ p| ≤ 1 + φ p ^ 2 := by
   rw [← sq_abs]
   nlinarith [sq_nonneg (|φ p| - 1), sq_nonneg |φ p|]
  linarith [hc p, hW0 p]⟩
 have hm : Me fun p => φ p ^ 2 := hφ.pow_const 2
 have C := cmb hW0 T
 obtain ⟨s1, d1, -⟩ := diag hW hW0 T hm hg2
 have hs : ∀ z : M × M, φ z.2 ^ 2 * pairSS ψ z.2 z.1 = φ z.2 ^ 2 * pairSS ψ z.1 z.2 := fun z => by
  rw [(time_symm T z.2 z.1).1]
 have s2 : Integrable (fun z : M × M => φ z.2 ^ 2 * pairSS ψ z.1 z.2) ν₂ := s1.swap.congr (ae_of_all _ hs)
 have d2 : ∫ z, φ z.2 ^ 2 * pairSS ψ z.1 z.2 ∂ν₂ = ∫ z, φ z.1 ^ 2 * pairSS ψ z.1 z.2 ∂ν₂ :=
  (icg hs).symm.trans (integral_prod_swap fun z : M × M => φ z.1 ^ 2 * pairSS ψ z.1 z.2)
 have i1 := tn hW0 T.data hφ hg hg2
 have i2 := tn hW0 T.data' hφ hg hg2
 have i3 := tl hW0 C hφ hg hg2 fun f hf h1 h2 => by
  refine le_trans (le_of_eq ?_) (T.sum_le f hf h1 h2)
  rw [← Complex.add_re]
  exact congrArg Complex.re (fa T.data T.data' (ei hf h1))
 rw [de (fun p => φ p ^ 2) ψ R(ψ)] at i3
 have J := lin3 (E := fun z : M × M => φ z.1 * φ z.2 * (pairSN D(Ph, Ph') ψ z.1 z.2 - pairSS ψ z.1 z.2))
  (dif hW0 T.data hφ hg).1 (dif hW0 T.data' hφ hg).1 (dif hW0 C hφ hg).1 fun z => by
   show φ z.1 * φ z.2 * (pairSN D(Ph, Ph') ψ z.1 z.2 - pairSS ψ z.1 z.2) = _
   rw [mul_sub, ssm, snm]
   ring
 have s : Integrable (fun z : M × M => 1 / 2 * (φ z.1 ^ 2 + φ z.2 ^ 2) * pairSS ψ z.1 z.2) ν₂ :=
  ((s1.add s2).const_mul (1 / 2)).congr (ae_of_all _ fun z => by
   show 1 / 2 * (φ z.1 ^ 2 * pairSS ψ z.1 z.2 + φ z.2 ^ 2 * pairSS ψ z.1 z.2) = _
   ring)
 have t : ∫ z, 1 / 2 * (φ z.1 ^ 2 + φ z.2 ^ 2) * pairSS ψ z.1 z.2 ∂ν₂ =
   1 / 2 * (∫ z, φ z.1 ^ 2 * pairSS ψ z.1 z.2 ∂ν₂ + ∫ z, φ z.2 ^ 2 * pairSS ψ z.1 z.2 ∂ν₂) := by
  rw [← iadd s1 s2, ← icm]
  exact icg fun z => by ring
 rw [iadd J.1 s, J.2, t, d2, d1]
 linarith

end HubbardPlane
