-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Defs
public import HubbardTexture.Pair.Defs

/-! # The pair inequality in terms of kernels (Section 5)

`M` is momentum space with an invariant measure `ν`. The projections `P(x)` enter through the kernel `P̂(p - p')`, and `Γ`
through the Fourier transforms `ψ̂_j` of an orthonormal basis of its range. The structure `PairData` lists the facts on these
kernels that the proof uses. They are proved for `ℝ^d` and for `ℤ^d` in other files. -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open MeasureTheory
open scoped ENNReal Matrix ComplexConjugate

variable {M : Type*} [AddCommGroup M] [MeasurableSpace M]

/-- `y(p, p')² = tr |Γ(p, p')|²`. -/
def pairYsq {m n : ℕ} (ψ : Fin n → M → Fin m → ℂ) (p p' : M) : ℝ :=
  (∑ i, ∑ j, (star (ψ i p) ⬝ᵥ ψ j p) * (star (ψ j p') ⬝ᵥ ψ i p')).re

/-- What the proof of Theorem 5.3 uses about the kernels of `P` and `Γ`. `V` is `vol(P)`, and `w` is the weight. -/
structure PairData {m n : ℕ} (ν : Measure M) (w : M → ℝ) (Ph : M → Matrix (Fin m) (Fin m) ℂ)
    (ψ : Fin n → M → Fin m → ℂ) (V : ℝ) : Prop where
  meas_Ph : Measurable Ph
  meas_ψ : ∀ j, Measurable (ψ j)
  bound_Ph : ∃ B, ∀ k a b, ‖Ph k a b‖ ≤ B
  herm : ∀ k, Ph (-k) = (Ph k)ᴴ
  /-- `ψ̂_j` and `(1 + w) ψ̂_j` are integrable and square integrable. -/
  decay : ∀ j, Integrable (fun p => (1 + w p) * ∑ a, ‖ψ j p a‖) ν ∧
    Integrable (fun p => (1 + w p) ^ 2 * ∑ a, ‖ψ j p a‖ ^ 2) ν
  orthonormal : ∀ i j, ∫ p, star (ψ i p) ⬝ᵥ ψ j p ∂ν = if i = j then 1 else 0
  /-- `P ψ_j = ψ_j`. -/
  reproducing : ∀ j p a, ∫ p', (Ph (p - p') *ᵥ ψ j p') a ∂ν = ψ j p a
  /-- Plancherel for the entries of `P`, with `tr |P(x)|² = tr P(x)`. -/
  plancherel : Integrable (pairZsq Ph) ν ∧ ∫ k, pairZsq Ph k ∂ν = V
  /-- `P - Γ ≥ 0`. -/
  positive : ∀ f : M → Fin m → ℂ, Measurable f → Integrable (fun p => ∑ a, ‖f p a‖) ν →
    Integrable (fun p => ∑ a, ‖f p a‖ ^ 2) ν →
    ∑ j, ‖∫ p, star (ψ j p) ⬝ᵥ f p ∂ν‖ ^ 2 ≤ (∫ z : M × M, star (f z.1) ⬝ᵥ Ph (z.1 - z.2) *ᵥ f z.2 ∂ν.prod ν).re

variable [MeasurableAdd₂ M] [MeasurableNeg M] {ν : Measure M} [SigmaFinite ν] [ν.IsAddLeftInvariant] [ν.IsNegInvariant]
  {m n : ℕ} {w : M → ℝ} {Ph : M → Matrix (Fin m) (Fin m) ℂ} {ψ : Fin n → M → Fin m → ℂ} {V : ℝ}

private lemma form_eq {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (u v : Fin k → ℂ) :
    star v ⬝ᵥ A *ᵥ u = ∑ a, ∑ b, conj (v a) * (A a b * u b) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, RCLike.star_def]

private lemma form_conj {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (u v : Fin k → ℂ) :
    star v ⬝ᵥ A *ᵥ u = conj (star u ⬝ᵥ Aᴴ *ᵥ v) := by
  rw [form_eq, form_eq, Finset.sum_comm]
  simp only [map_sum, map_mul, Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_conj]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private lemma dot_conj {k : ℕ} (u v : Fin k → ℂ) : star v ⬝ᵥ u = conj (star u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, map_sum, map_mul, Complex.conj_conj]
  exact Finset.sum_congr rfl fun a _ => by ring

private lemma dot_self {k : ℕ} (v : Fin k → ℂ) : star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun a _ => Complex.conj_mul' (v a)

private lemma psymm (D : PairData ν w Ph ψ V) (p p' : M) :
    pairX Ph ψ p p' = pairX Ph ψ p' p ∧ pairYsq ψ p p' = pairYsq ψ p' p := by
  constructor
  · unfold pairX
    rw [Complex.re_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [form_conj, ← D.herm, neg_sub, Complex.conj_re]
  · unfold pairYsq
    rw [Finset.sum_comm]
    exact congrArg Complex.re
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _)

private lemma pXu (D : PairData ν w Ph ψ V) (c c' : ℝ) (p p' : M) :
    c * c' * pairX Ph ψ p p' =
      (∑ j, star (fun a => (c : ℂ) * ψ j p a) ⬝ᵥ Ph (p - p') *ᵥ (fun a => (c' : ℂ) * ψ j p' a)).re := by
  rw [(psymm D p p').1]
  unfold pairX
  rw [← Complex.re_ofReal_mul, Finset.mul_sum]
  refine congrArg Complex.re (Finset.sum_congr rfl fun j _ => ?_)
  rw [form_eq, form_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

private lemma pYu (ψ : Fin n → M → Fin m → ℂ) (c c' : ℝ) (p p' : M) :
    c * c' * pairYsq ψ p p' =
      (∑ i, ∑ j, ((c : ℂ) * (star (ψ i p) ⬝ᵥ ψ j p)) * ((c' : ℂ) * (star (ψ j p') ⬝ᵥ ψ i p'))).re := by
  unfold pairYsq
  rw [← Complex.re_ofReal_mul, Finset.mul_sum]
  refine congrArg Complex.re (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul]
  ring

private lemma re_int {α : Type*} [MeasurableSpace α] {ρ : Measure α} {F : α → ℂ} (h : Integrable F ρ) :
    Integrable (fun z => (F z).re) ρ ∧ ∫ z, (F z).re ∂ρ = (∫ z, F z ∂ρ).re :=
  ⟨Complex.reCLM.integrable_comp h, Complex.reCLM.integral_comp_comm h⟩

private lemma conj_int {α : Type*} [MeasurableSpace α] {ρ : Measure α} {F : α → ℂ} (h : Integrable F ρ) :
    Integrable (fun z => conj (F z)) ρ := by
  refine h.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable h.1) (ae_of_all _ fun z => ?_)
  exact (Complex.norm_conj (F z)).le

private lemma bdd_int {α : Type*} [MeasurableSpace α] {ρ : Measure α} {κ F : α → ℂ} {B : ℝ}
    (hκ : Measurable κ) (hB : ∀ z, ‖κ z‖ ≤ B) (h : Integrable F ρ) : Integrable (fun z => κ z * F z) ρ := by
  refine (h.norm.const_mul B).mono' (hκ.aestronglyMeasurable.mul h.1) (ae_of_all _ fun z => ?_)
  have h1 := mul_le_mul_of_nonneg_right (hB z) (norm_nonneg (F z))
  exact (norm_mul (κ z) (F z)).le.trans h1

private lemma ent_Ph (D : PairData ν w Ph ψ V) (a b : Fin m) : Measurable fun k => Ph k a b := by
  have h : @Measurable M (Fin m → Fin m → ℂ) _ _ Ph := D.meas_Ph
  exact measurable_pi_iff.1 (measurable_pi_iff.1 h a) b

private lemma ent_ψ (D : PairData ν w Ph ψ V) (j : Fin n) (a : Fin m) : Measurable fun p => ψ j p a :=
  measurable_pi_iff.1 (D.meas_ψ j) a

private lemma kern_int (D : PairData ν w Ph ψ V) (f g : M → Fin m → ℂ)
    (hf : ∀ a, Integrable (fun p => f p a) ν) (hg : ∀ a, Integrable (fun p => g p a) ν) :
    Integrable (fun z : M × M => star (f z.1) ⬝ᵥ Ph (z.1 - z.2) *ᵥ g z.2) (ν.prod ν) := by
  obtain ⟨B, hB⟩ := D.bound_Ph
  simp only [form_eq]
  refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
  have h : Integrable (fun z : M × M => conj (f z.1 a) * g z.2 b) (ν.prod ν) :=
    (conj_int (hf a)).mul_prod (hg b)
  have hP : Measurable fun z : M × M => Ph (z.1 - z.2) a b :=
    (ent_Ph D a b).comp (measurable_fst.sub measurable_snd)
  have e : (fun z : M × M => conj (f z.1 a) * (Ph (z.1 - z.2) a b * g z.2 b)) =
      fun z => Ph (z.1 - z.2) a b * (conj (f z.1 a) * g z.2 b) := by
    funext z
    ring
  rw [e]
  exact bdd_int hP (fun z => hB _ _ _) h

private lemma int_uψ (hw0 : ∀ p, 0 ≤ w p) (D : PairData ν w Ph ψ V) {u : M → ℝ} (hu : Measurable u)
    (hu' : ∃ C, ∀ p, |u p| ≤ C * (1 + w p)) (j : Fin n) (a : Fin m) :
    Integrable (fun p => (u p : ℂ) * ψ j p a) ν := by
  obtain ⟨C, hC⟩ := hu'
  have hm : Measurable fun p => (u p : ℂ) * ψ j p a :=
    (Complex.measurable_ofReal.comp hu).mul (ent_ψ D j a)
  refine ((D.decay j).1.const_mul |C|).mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have h0 : 0 ≤ 1 + w p := by linarith [hw0 p]
  have h1 : |u p| ≤ |C| * (1 + w p) := (hC p).trans (mul_le_mul_of_nonneg_right (le_abs_self C) h0)
  have h2 : ‖ψ j p a‖ ≤ ∑ a, ‖ψ j p a‖ :=
    Finset.single_le_sum (f := fun a => ‖ψ j p a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (abs_nonneg _) h0)

private lemma int_uψψ (hw0 : ∀ p, 0 ≤ w p) (D : PairData ν w Ph ψ V) {u : M → ℝ} (hu : Measurable u)
    (hu' : ∃ C, ∀ p, |u p| ≤ C * (1 + w p)) (i j : Fin n) :
    Integrable (fun p => (u p : ℂ) * (star (ψ i p) ⬝ᵥ ψ j p)) ν := by
  obtain ⟨C, hC⟩ := hu'
  simp only [dotProduct, Finset.mul_sum, Pi.star_apply, RCLike.star_def]
  refine integrable_finsetSum _ fun a _ => ?_
  have hc : Measurable fun p => conj (ψ i p a) := Complex.continuous_conj.measurable.comp (ent_ψ D i a)
  have hm : Measurable fun p => (u p : ℂ) * (conj (ψ i p a) * ψ j p a) :=
    (Complex.measurable_ofReal.comp hu).mul (hc.mul (ent_ψ D j a))
  have hI : Integrable (fun p => |C| * ((1 + w p) ^ 2 * ∑ a, ‖ψ i p a‖ ^ 2 +
      (1 + w p) ^ 2 * ∑ a, ‖ψ j p a‖ ^ 2)) ν := ((D.decay i).2.add (D.decay j).2).const_mul |C|
  refine hI.mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have h0 : 0 ≤ 1 + w p := by linarith [hw0 p]
  have h1 : |u p| ≤ |C| * (1 + w p) := (hC p).trans (mul_le_mul_of_nonneg_right (le_abs_self C) h0)
  have h2 : ∀ l : Fin n, ‖ψ l p a‖ ^ 2 ≤ ∑ a, ‖ψ l p a‖ ^ 2 := fun l =>
    Finset.single_le_sum (f := fun a => ‖ψ l p a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have h3 : ‖ψ i p a‖ * ‖ψ j p a‖ ≤ ∑ a, ‖ψ i p a‖ ^ 2 + ∑ a, ‖ψ j p a‖ ^ 2 := by
    nlinarith [h2 i, h2 j, sq_nonneg (‖ψ i p a‖ - ‖ψ j p a‖), sq_nonneg (‖ψ i p a‖), sq_nonneg (‖ψ j p a‖)]
  have hS : 0 ≤ ∑ a, ‖ψ i p a‖ ^ 2 + ∑ a, ‖ψ j p a‖ ^ 2 :=
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans h3
  have h4 : 1 + w p ≤ (1 + w p) ^ 2 := by nlinarith [hw0 p]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
  calc |u p| * (‖ψ i p a‖ * ‖ψ j p a‖)
      ≤ (|C| * (1 + w p)) * (∑ a, ‖ψ i p a‖ ^ 2 + ∑ a, ‖ψ j p a‖ ^ 2) :=
        mul_le_mul h1 h3 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (abs_nonneg _) h0)
    _ ≤ (|C| * (1 + w p) ^ 2) * (∑ a, ‖ψ i p a‖ ^ 2 + ∑ a, ‖ψ j p a‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)) hS
    _ = _ := by ring

private lemma int_sq (hw0 : ∀ p, 0 ≤ w p) (D : PairData ν w Ph ψ V) {u : M → ℝ} (hu : Measurable u)
    (hu' : ∃ C, ∀ p, |u p| ≤ C * (1 + w p)) (j : Fin n) :
    Integrable (fun p => u p * ∑ a, ‖ψ j p a‖ ^ 2) ν ∧
      (∫ p, (u p : ℂ) * (star (ψ j p) ⬝ᵥ ψ j p) ∂ν).re = ∫ p, u p * ∑ a, ‖ψ j p a‖ ^ 2 ∂ν := by
  have h := re_int (int_uψψ hw0 D hu hu' j j)
  have e : (fun p => ((u p : ℂ) * (star (ψ j p) ⬝ᵥ ψ j p)).re) = fun p => u p * ∑ a, ‖ψ j p a‖ ^ 2 := by
    funext p
    rw [dot_self, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [e] at h
  exact ⟨h.1, h.2.symm⟩

private lemma intX (hw0 : ∀ p, 0 ≤ w p) (D : PairData ν w Ph ψ V) {u v : M → ℝ} (hu : Measurable u)
    (hu' : ∃ C, ∀ p, |u p| ≤ C * (1 + w p)) (hv : Measurable v) (hv' : ∃ C, ∀ p, |v p| ≤ C * (1 + w p)) :
    Integrable (fun z : M × M => u z.1 * v z.2 * pairX Ph ψ z.1 z.2) (ν.prod ν) ∧
    ∫ z : M × M, u z.1 * v z.2 * pairX Ph ψ z.1 z.2 ∂ν.prod ν =
      (∑ j, ∫ z : M × M, star (fun a => (u z.1 : ℂ) * ψ j z.1 a) ⬝ᵥ
        Ph (z.1 - z.2) *ᵥ (fun a => (v z.2 : ℂ) * ψ j z.2 a) ∂ν.prod ν).re := by
  have hk : ∀ j, Integrable (fun z : M × M => star (fun a => (u z.1 : ℂ) * ψ j z.1 a) ⬝ᵥ
      Ph (z.1 - z.2) *ᵥ (fun a => (v z.2 : ℂ) * ψ j z.2 a)) (ν.prod ν) := fun j =>
    kern_int D (fun p a => (u p : ℂ) * ψ j p a) (fun p a => (v p : ℂ) * ψ j p a)
      (int_uψ hw0 D hu hu' j) (int_uψ hw0 D hv hv' j)
  have hs := re_int (integrable_finsetSum Finset.univ fun j _ => hk j)
  have e : (fun z : M × M => u z.1 * v z.2 * pairX Ph ψ z.1 z.2) = fun z =>
      (∑ j, star (fun a => (u z.1 : ℂ) * ψ j z.1 a) ⬝ᵥ
        Ph (z.1 - z.2) *ᵥ (fun a => (v z.2 : ℂ) * ψ j z.2 a)).re :=
    funext fun z => pXu D (u z.1) (v z.2) z.1 z.2
  rw [e]
  refine ⟨hs.1, hs.2.trans ?_⟩
  rw [integral_finsetSum _ fun j _ => hk j]

private lemma intY (hw0 : ∀ p, 0 ≤ w p) (D : PairData ν w Ph ψ V) {u v : M → ℝ} (hu : Measurable u)
    (hu' : ∃ C, ∀ p, |u p| ≤ C * (1 + w p)) (hv : Measurable v) (hv' : ∃ C, ∀ p, |v p| ≤ C * (1 + w p)) :
    Integrable (fun z : M × M => u z.1 * v z.2 * pairYsq ψ z.1 z.2) (ν.prod ν) ∧
    ∫ z : M × M, u z.1 * v z.2 * pairYsq ψ z.1 z.2 ∂ν.prod ν =
      (∑ i, ∑ j, (∫ p, (u p : ℂ) * (star (ψ i p) ⬝ᵥ ψ j p) ∂ν) *
        (∫ p, (v p : ℂ) * (star (ψ j p) ⬝ᵥ ψ i p) ∂ν)).re := by
  have hk : ∀ i j, Integrable (fun z : M × M => ((u z.1 : ℂ) * (star (ψ i z.1) ⬝ᵥ ψ j z.1)) *
      ((v z.2 : ℂ) * (star (ψ j z.2) ⬝ᵥ ψ i z.2))) (ν.prod ν) := fun i j =>
    (int_uψψ hw0 D hu hu' i j).mul_prod (int_uψψ hw0 D hv hv' j i)
  have hk' := fun (i : Fin n) => integrable_finsetSum Finset.univ fun j _ => hk i j
  have hs := re_int (integrable_finsetSum Finset.univ fun i _ => hk' i)
  have e : (fun z : M × M => u z.1 * v z.2 * pairYsq ψ z.1 z.2) = fun z =>
      (∑ i, ∑ j, ((u z.1 : ℂ) * (star (ψ i z.1) ⬝ᵥ ψ j z.1)) *
        ((v z.2 : ℂ) * (star (ψ j z.2) ⬝ᵥ ψ i z.2))).re :=
    funext fun z => pYu ψ (u z.1) (v z.2) z.1 z.2
  rw [e]
  refine ⟨hs.1, hs.2.trans (congrArg Complex.re ?_)⟩
  rw [integral_finsetSum _ fun i _ => hk' i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hk i j]
  exact Finset.sum_congr rfl fun j _ => integral_prod_mul
    (fun p => (u p : ℂ) * (star (ψ i p) ⬝ᵥ ψ j p)) (fun p => (v p : ℂ) * (star (ψ j p) ⬝ᵥ ψ i p))

private lemma one_growth (hw0 : ∀ p, 0 ≤ w p) : ∃ C, ∀ p : M, |(1 : ℝ)| ≤ C * (1 + w p) :=
  ⟨1, fun p => by rw [abs_one]; linarith [hw0 p]⟩

private lemma form_rep (hw0 : ∀ p, 0 ≤ w p) (D : PairData ν w Ph ψ V) {u : M → ℝ} (hu : Measurable u)
    (hu' : ∃ C, ∀ p, |u p| ≤ C * (1 + w p)) (j : Fin n) :
    ∫ z : M × M, star (fun a => (u z.1 : ℂ) * ψ j z.1 a) ⬝ᵥ
        Ph (z.1 - z.2) *ᵥ (fun a => ((1 : ℝ) : ℂ) * ψ j z.2 a) ∂ν.prod ν =
      ∫ p, (u p : ℂ) * (star (ψ j p) ⬝ᵥ ψ j p) ∂ν := by
  have hI := int_uψ hw0 D measurable_const (one_growth hw0) j
  have e1 : ∀ p a, ((1 : ℝ) : ℂ) * ψ j p a = ψ j p a := fun p a => by rw [Complex.ofReal_one, one_mul]
  simp only [e1] at hI ⊢
  rw [integral_prod _ (kern_int D (fun p a => (u p : ℂ) * ψ j p a) (fun p a => ψ j p a)
    (int_uψ hw0 D hu hu' j) hI)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  obtain ⟨B, hB⟩ := D.bound_Ph
  have h1 : ∀ a, Integrable (fun p' => (Ph (p - p') *ᵥ ψ j p') a) ν := fun a => by
    simp only [Matrix.mulVec, dotProduct]
    exact integrable_finsetSum _ fun b _ =>
      bdd_int ((ent_Ph D a b).comp (measurable_const.sub measurable_id)) (fun z => hB _ _ _) (hI b)
  have h2 : ∀ a, ∫ p', conj ((u p : ℂ) * ψ j p a) * (Ph (p - p') *ᵥ ψ j p') a ∂ν =
      (u p : ℂ) * (conj (ψ j p a) * ψ j p a) := fun a => by
    rw [integral_const_mul, D.reproducing, map_mul, Complex.conj_ofReal, mul_assoc]
  calc ∫ p', star (fun a => (u p : ℂ) * ψ j p a) ⬝ᵥ Ph (p - p') *ᵥ (fun a => ψ j p' a) ∂ν
      = ∫ p', ∑ a, conj ((u p : ℂ) * ψ j p a) * (Ph (p - p') *ᵥ ψ j p') a ∂ν := rfl
    _ = ∑ a, (u p : ℂ) * (conj (ψ j p a) * ψ j p a) := by
        rw [integral_finsetSum _ fun a _ => (h1 a).const_mul _]
        exact Finset.sum_congr rfl fun a _ => h2 a
    _ = (u p : ℂ) * (star (ψ j p) ⬝ᵥ ψ j p) := by
        exact (Finset.mul_sum _ _ _).symm

/-- **Lemma 5.1 (a)**, integrated against a function `u` of at most linear growth in `w`:
`∬ u(p) (y² - x) dp dp' = 0`, and both parts are integrable, also with `u(p')`. -/
theorem lemma_5_1_a (hw : Measurable w) (hw0 : ∀ p, 0 ≤ w p) (D : PairData ν w Ph ψ V) (u : M → ℝ) (hu : Measurable u)
    (hu' : ∃ C, ∀ p, |u p| ≤ C * (1 + w p)) :
    Integrable (fun z : M × M => u z.1 * pairX Ph ψ z.1 z.2) (ν.prod ν) ∧
    Integrable (fun z : M × M => u z.1 * pairYsq ψ z.1 z.2) (ν.prod ν) ∧
    ∫ z : M × M, u z.1 * pairX Ph ψ z.1 z.2 ∂ν.prod ν = ∫ p, u p * ∑ j, ∑ a, ‖ψ j p a‖ ^ 2 ∂ν ∧
    ∫ z : M × M, u z.1 * pairYsq ψ z.1 z.2 ∂ν.prod ν = ∫ p, u p * ∑ j, ∑ a, ‖ψ j p a‖ ^ 2 ∂ν := by
  have X := intX hw0 D hu hu' (measurable_const (a := (1 : ℝ))) (one_growth hw0)
  have Y := intY hw0 D hu hu' (measurable_const (a := (1 : ℝ))) (one_growth hw0)
  have hS : ∫ p, u p * ∑ j, ∑ a, ‖ψ j p a‖ ^ 2 ∂ν =
      ∑ j, (∫ p, (u p : ℂ) * (star (ψ j p) ⬝ᵥ ψ j p) ∂ν).re := by
    simp only [Finset.mul_sum (s := (Finset.univ : Finset (Fin n)))]
    rw [integral_finsetSum _ fun j _ => (int_sq hw0 D hu hu' j).1]
    exact Finset.sum_congr rfl fun j _ => (int_sq hw0 D hu hu' j).2.symm
  have hX : ∫ z : M × M, u z.1 * 1 * pairX Ph ψ z.1 z.2 ∂ν.prod ν =
      ∫ p, u p * ∑ j, ∑ a, ‖ψ j p a‖ ^ 2 ∂ν := by
    rw [hS, X.2, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => congrArg Complex.re (form_rep hw0 D hu hu' j)
  have hY : ∫ z : M × M, u z.1 * 1 * pairYsq ψ z.1 z.2 ∂ν.prod ν =
      ∫ p, u p * ∑ j, ∑ a, ‖ψ j p a‖ ^ 2 ∂ν := by
    rw [hS, Y.2, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => congrArg Complex.re ?_
    have h1 : ∀ j, ∫ p, ((1 : ℝ) : ℂ) * (star (ψ j p) ⬝ᵥ ψ i p) ∂ν = if j = i then 1 else 0 := fun j => by
      simp only [Complex.ofReal_one, one_mul]
      exact D.orthonormal j i
    simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have X1 := X.1
  have Y1 := Y.1
  simp only [mul_one] at X1 Y1 hX hY
  exact ⟨X1, Y1, hX, hY⟩

/-- `x` and `y²` are symmetric. -/
theorem pair_symm (D : PairData ν w Ph ψ V) (p p' : M) :
    pairX Ph ψ p p' = pairX Ph ψ p' p ∧ pairYsq ψ p p' = pairYsq ψ p' p := psymm D p p'

private lemma gam_sq {k l : ℕ} (f g : Fin l → Fin k → ℂ) :
    ((∑ b, ∑ a, ‖∑ j, f j a * conj (g j b)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (star (f i) ⬝ᵥ f j) * (star (g j) ⬝ᵥ g i) := by
  have h1 : ∀ i j, (star (f i) ⬝ᵥ f j) * (star (g j) ⬝ᵥ g i) =
      ∑ b, ∑ a, (f j a * conj (g j b)) * (conj (f i a) * g i b) := fun i j => by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    rw [mul_comm, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  have h2 : ∀ b a, ((‖∑ j, f j a * conj (g j b)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (f j a * conj (g j b)) * (conj (f i a) * g i b) := fun b a => by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum, Finset.sum_comm]
    simp only [map_mul, Complex.conj_conj]
  simp only [h1, Complex.ofReal_sum, h2]
  calc ∑ b, ∑ a, ∑ i, ∑ j, (f j a * conj (g j b)) * (conj (f i a) * g i b)
      = ∑ b, ∑ i, ∑ a, ∑ j, (f j a * conj (g j b)) * (conj (f i a) * g i b) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ i, ∑ b, ∑ a, ∑ j, (f j a * conj (g j b)) * (conj (f i a) * g i b) := Finset.sum_comm
    _ = ∑ i, ∑ b, ∑ j, ∑ a, (f j a * conj (g j b)) * (conj (f i a) * g i b) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ b, ∑ a, (f j a * conj (g j b)) * (conj (f i a) * g i b) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm

private lemma gam_x {k l : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (f g : Fin l → Fin k → ℂ) :
    ∑ j, star (g j) ⬝ᵥ A *ᵥ f j = ∑ b, ∑ a, (∑ j, f j a * conj (g j b)) * A b a := by
  simp only [form_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring

private lemma cs_mat {k : ℕ} (G A : Fin k → Fin k → ℂ) :
    (∑ b, ∑ a, G b a * A b a).re ^ 2 ≤ (∑ b, ∑ a, ‖G b a‖ ^ 2) * ∑ b, ∑ a, ‖A b a‖ ^ 2 := by
  have h1 : |(∑ b, ∑ a, G b a * A b a).re| ≤ ∑ b, ∑ a, ‖G b a‖ * ‖A b a‖ := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    refine Finset.sum_le_sum fun b _ => (norm_sum_le _ _).trans ?_
    exact Finset.sum_le_sum fun a _ => (norm_mul _ _).le
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k × Fin k))
    (fun z => ‖G z.1 z.2‖) (fun z => ‖A z.1 z.2‖)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h2
  refine le_trans ?_ h2
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- `x² ≤ y² z²`, and `y² ≥ 0`. -/
theorem pair_cauchy (p p' : M) :
    0 ≤ pairYsq ψ p p' ∧ pairX Ph ψ p p' ^ 2 ≤ pairYsq ψ p p' * pairZsq Ph (p' - p) := by
  have hy : pairYsq ψ p p' = ∑ b, ∑ a, ‖∑ j, ψ j p a * conj (ψ j p' b)‖ ^ 2 := by
    unfold pairYsq
    rw [← gam_sq (fun j => ψ j p) (fun j => ψ j p'), Complex.ofReal_re]
  constructor
  · rw [hy]
    exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  · rw [hy]
    unfold pairX pairZsq
    rw [gam_x (Ph (p' - p)) (fun j => ψ j p) (fun j => ψ j p')]
    exact cs_mat (fun b a => ∑ j, ψ j p a * conj (ψ j p' b)) (fun b a => Ph (p' - p) b a)

private lemma intK (hw0 : ∀ p, 0 ≤ w p) (D : PairData ν w Ph ψ V) {u v : M → ℝ} (hu : Measurable u)
    (hu' : ∃ C, ∀ p, |u p| ≤ C * (1 + w p)) (hv : Measurable v) (hv' : ∃ C, ∀ p, |v p| ≤ C * (1 + w p)) :
    Integrable (fun z : M × M => u z.1 * v z.2 * (pairX Ph ψ z.1 z.2 - pairYsq ψ z.1 z.2)) (ν.prod ν) := by
  simp only [mul_sub]
  exact (intX hw0 D hu hu' hv hv').1.sub (intY hw0 D hu hu' hv hv').1

private lemma growth_of_sq (hw0 : ∀ p, 0 ≤ w p) {φ : M → ℝ} (h : ∃ C, ∀ p, φ p ^ 2 ≤ C * (1 + w p)) :
    (∃ C, ∀ p, |φ p| ≤ C * (1 + w p)) ∧ ∃ C, ∀ p, |φ p ^ 2| ≤ C * (1 + w p) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨⟨1 + C, fun p => ?_⟩, ⟨C, fun p => ?_⟩⟩
  · have h1 : |φ p| ≤ 1 + φ p ^ 2 := by
      rw [← sq_abs]
      nlinarith [sq_nonneg (|φ p| - 1), sq_nonneg |φ p|]
    linarith [hC p, hw0 p]
  · rw [abs_of_nonneg (sq_nonneg _)]
    exact hC p

private lemma term_nonneg (hw0 : ∀ p, 0 ≤ w p) (D : PairData ν w Ph ψ V) {φ : M → ℝ} (hφ : Measurable φ)
    (h : ∃ C, ∀ p, φ p ^ 2 ≤ C * (1 + w p)) :
    0 ≤ ∫ z : M × M, φ z.1 * φ z.2 * (pairX Ph ψ z.1 z.2 - pairYsq ψ z.1 z.2) ∂ν.prod ν := by
  obtain ⟨hg, hg2⟩ := growth_of_sq hw0 h
  have X := intX hw0 D hφ hg hφ hg
  have Y := intY hw0 D hφ hg hφ hg
  simp only [mul_sub]
  rw [integral_sub X.1 Y.1, X.2, Y.2, sub_nonneg]
  have hc : ∀ i j, (∫ p, (φ p : ℂ) * (star (ψ i p) ⬝ᵥ ψ j p) ∂ν) * (∫ p, (φ p : ℂ) * (star (ψ j p) ⬝ᵥ ψ i p) ∂ν) =
      ((‖∫ p, (φ p : ℂ) * (star (ψ i p) ⬝ᵥ ψ j p) ∂ν‖ ^ 2 : ℝ) : ℂ) := fun i j => by
    have e : ∫ p, (φ p : ℂ) * (star (ψ j p) ⬝ᵥ ψ i p) ∂ν =
        conj (∫ p, (φ p : ℂ) * (star (ψ i p) ⬝ᵥ ψ j p) ∂ν) := by
      rw [← integral_conj]
      refine congrArg (fun F : M → ℂ => ∫ p, F p ∂ν) (funext fun p => ?_)
      rw [map_mul, Complex.conj_ofReal, dot_conj (ψ i p) (ψ j p)]
    rw [e, Complex.mul_conj', Complex.ofReal_pow]
  simp only [hc, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have hm : Measurable fun p => fun a => (φ p : ℂ) * ψ j p a :=
    measurable_pi_iff.2 fun a => (Complex.measurable_ofReal.comp hφ).mul (ent_ψ D j a)
  have h1 : Integrable (fun p => ∑ a, ‖(φ p : ℂ) * ψ j p a‖) ν :=
    integrable_finsetSum _ fun a _ => (int_uψ hw0 D hφ hg j a).norm
  have h2 : Integrable (fun p => ∑ a, ‖(φ p : ℂ) * ψ j p a‖ ^ 2) ν := by
    have h3 := (int_sq hw0 D (hφ.pow_const 2) hg2 j).1
    have e : (fun p => ∑ a, ‖(φ p : ℂ) * ψ j p a‖ ^ 2) = fun p => φ p ^ 2 * ∑ a, ‖ψ j p a‖ ^ 2 := by
      funext p
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [e]
    exact h3
  have hp := D.positive (fun p a => (φ p : ℂ) * ψ j p a) hm h1 h2
  refine le_trans (le_of_eq ?_) hp
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun p => (φ p : ℂ) * (star (ψ i p) ⬝ᵥ ψ j p)) =
      fun p => star (ψ i p) ⬝ᵥ fun a => (φ p : ℂ) * ψ j p a := by
    funext p
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  exact congrArg (fun F : M → ℂ => ‖∫ p, F p ∂ν‖ ^ 2) e

private lemma prod_bd (x y k : ℝ) : ‖x * y * k‖ ≤ (x ^ 2 + y ^ 2) * |k| := by
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]

private lemma basis_countable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [SecondCountableTopology F] {ι : Type*} {b : ι → F} (hb : Orthonormal ℝ b) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1 / 2)) ?_
    (fun i => Metric.isOpen_ball) (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  show Disjoint (Metric.ball (b i) (1 / 2)) (Metric.ball (b j) (1 / 2))
  refine Metric.ball_disjoint_ball ?_
  have h0 : (inner ℝ (b i) (b j) : ℝ) = 0 := hb.2 hij
  have h1 := norm_sub_sq_real (b i) (b j)
  rw [h0, hb.1 i, hb.1 j] at h1
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (b i - b j)]

/-- **Lemma 5.1 (b).** For a map `Φ` to a separable Hilbert space with `‖Φ‖² ≤ C (1 + w)`,
`∬ ⟨Φ(p), Φ(p')⟩ (x - y²) dp dp' ≥ 0`. -/
theorem lemma_5_1_b {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] (hw : Measurable w) (hw0 : ∀ p, 0 ≤ w p)
    (D : PairData ν w Ph ψ V) (Φ : M → F) (hΦ : Measurable Φ) (hΦ' : ∃ C, ∀ p, ‖Φ p‖ ^ 2 ≤ C * (1 + w p)) :
    Integrable (fun z : M × M => inner ℝ (Φ z.1) (Φ z.2) * (pairX Ph ψ z.1 z.2 - pairYsq ψ z.1 z.2)) (ν.prod ν) ∧
    0 ≤ ∫ z : M × M, inner ℝ (Φ z.1) (Φ z.2) * (pairX Ph ψ z.1 z.2 - pairYsq ψ z.1 z.2) ∂ν.prod ν := by
  have h1g : ∃ C, ∀ p : M, |(1 : ℝ)| ≤ C * (1 + w p) := one_growth hw0
  have hNg := (growth_of_sq (φ := fun p => ‖Φ p‖) hw0 hΦ').2
  have hNm : Measurable fun p => ‖Φ p‖ ^ 2 := hΦ.norm.pow_const 2
  have hK := (intK hw0 D (measurable_const (a := (1 : ℝ))) h1g (measurable_const (a := (1 : ℝ))) h1g).1
  have hN1 := (intK hw0 D hNm hNg (measurable_const (a := (1 : ℝ))) h1g).norm
  have hN2 := (intK hw0 D (measurable_const (a := (1 : ℝ))) h1g hNm hNg).norm
  simp only [mul_one, one_mul] at hK hN1 hN2
  have hB : Integrable (fun z : M × M => (‖Φ z.1‖ ^ 2 + ‖Φ z.2‖ ^ 2) *
      |pairX Ph ψ z.1 z.2 - pairYsq ψ z.1 z.2|) (ν.prod ν) := by
    have h := hN1.add hN2
    have e : (fun z : M × M => (‖Φ z.1‖ ^ 2 + ‖Φ z.2‖ ^ 2) * |pairX Ph ψ z.1 z.2 - pairYsq ψ z.1 z.2|) =
        (fun z : M × M => ‖‖Φ z.1‖ ^ 2 * (pairX Ph ψ z.1 z.2 - pairYsq ψ z.1 z.2)‖) +
        fun z : M × M => ‖‖Φ z.2‖ ^ 2 * (pairX Ph ψ z.1 z.2 - pairYsq ψ z.1 z.2)‖ := by
      funext z
      rw [Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (sq_nonneg ‖Φ z.1‖), abs_of_nonneg (sq_nonneg ‖Φ z.2‖), add_mul]
    rw [e]
    exact h
  have hin : Measurable fun z : M × M => (inner ℝ (Φ z.1) (Φ z.2) : ℝ) :=
    Measurable.inner (hΦ.comp measurable_fst) (hΦ.comp measurable_snd)
  constructor
  · refine hB.mono' (hin.aestronglyMeasurable.mul hK) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith [sq_nonneg (‖Φ z.1‖ - ‖Φ z.2‖), sq_nonneg ‖Φ z.1‖, sq_nonneg ‖Φ z.2‖]
  · obtain ⟨s, b, -⟩ := exists_hilbertBasis ℝ F
    haveI : Countable s := basis_countable b.orthonormal
    have hcm : ∀ i, Measurable fun p => (inner ℝ (b i) (Φ p) : ℝ) := fun i =>
      Measurable.inner measurable_const hΦ
    have hin2 : ∀ x y : F, HasSum (fun i => (inner ℝ (b i) x : ℝ) * inner ℝ (b i) y) (inner ℝ x y) := by
      intro x y
      have h := b.hasSum_inner_mul_inner x y
      have e : (fun i => (inner ℝ x (b i) : ℝ) * inner ℝ (b i) y) =
          fun i => (inner ℝ (b i) x : ℝ) * inner ℝ (b i) y :=
        funext fun i => by rw [real_inner_comm]
      rw [e] at h
      exact h
    have hsq : ∀ x : F, HasSum (fun i => (inner ℝ (b i) x : ℝ) ^ 2) (‖x‖ ^ 2) := by
      intro x
      have h := hin2 x x
      simp only [← pow_two] at h
      rw [real_inner_self_eq_norm_sq] at h
      exact h
    have hbs : ∀ z : M × M, HasSum (fun i => ((inner ℝ (b i) (Φ z.1) : ℝ) ^ 2 + (inner ℝ (b i) (Φ z.2) : ℝ) ^ 2) *
        |pairX Ph ψ z.1 z.2 - pairYsq ψ z.1 z.2|)
        ((‖Φ z.1‖ ^ 2 + ‖Φ z.2‖ ^ 2) * |pairX Ph ψ z.1 z.2 - pairYsq ψ z.1 z.2|) := fun z =>
      ((hsq (Φ z.1)).add (hsq (Φ z.2))).mul_right _
    have key := hasSum_integral_of_dominated_convergence (μ := ν.prod ν)
      (F := fun (i : s) (z : M × M) => (inner ℝ (b i) (Φ z.1) : ℝ) * inner ℝ (b i) (Φ z.2) *
        (pairX Ph ψ z.1 z.2 - pairYsq ψ z.1 z.2))
      (f := fun z : M × M => inner ℝ (Φ z.1) (Φ z.2) * (pairX Ph ψ z.1 z.2 - pairYsq ψ z.1 z.2))
      (fun i z => ((inner ℝ (b i) (Φ z.1) : ℝ) ^ 2 + (inner ℝ (b i) (Φ z.2) : ℝ) ^ 2) *
        |pairX Ph ψ z.1 z.2 - pairYsq ψ z.1 z.2|)
      (fun i => (((hcm i).comp measurable_fst).mul
        ((hcm i).comp measurable_snd)).aestronglyMeasurable.mul hK)
      (fun i => ae_of_all _ fun z => prod_bd _ _ _)
      (ae_of_all _ fun z => (hbs z).summable)
      (by
        have e : (fun z : M × M => ∑' i : s, ((inner ℝ (b i) (Φ z.1) : ℝ) ^ 2 +
            (inner ℝ (b i) (Φ z.2) : ℝ) ^ 2) * |pairX Ph ψ z.1 z.2 - pairYsq ψ z.1 z.2|) =
            fun z : M × M => (‖Φ z.1‖ ^ 2 + ‖Φ z.2‖ ^ 2) * |pairX Ph ψ z.1 z.2 - pairYsq ψ z.1 z.2| :=
          funext fun z => (hbs z).tsum_eq
        have h := hB
        rw [← e] at h
        exact h)
      (ae_of_all _ fun z => (hin2 (Φ z.1) (Φ z.2)).mul_right _)
    refine key.nonneg fun i => ?_
    refine term_nonneg hw0 D (hcm i) ?_
    obtain ⟨C, hC⟩ := hΦ'
    refine ⟨C, fun p => le_trans ?_ (hC p)⟩
    have h1 := abs_real_inner_le_norm (b i) (Φ p)
    rw [b.orthonormal.1 i, one_mul] at h1
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2

end HubbardTexture
