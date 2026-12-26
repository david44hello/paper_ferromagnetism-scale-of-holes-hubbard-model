-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Pair.Kernel

/-! # The pair inequality with a regularized function `𝒰`

The proof of Theorem 5.3 works in the same way if a bounded function `d(p) + d(p')` is added to `𝒰`. If `d ≥ δ > 0` near the
Fermi surface, then `𝒰` is bounded from below, and the function `β` is bounded. On a momentum space of finite measure a
lower bound `Ξ(K) ≥ -κ` then costs only `κ vol(P)`. -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open MeasureTheory
open scoped ENNReal Matrix ComplexConjugate

section Defs

variable {M : Type*} [AddCommGroup M] {F : Type*} [NormedAddCommGroup F]

/-- `𝒰(p, p') + d(p) + d(p')`. -/
def regU (w : M → ℝ) (μ : ℝ) (Φ : M → F) (d : M → ℝ) (p p' : M) : ℝ := pairU w μ Φ p p' + (d p + d p')

/-- `β` for the regularized `𝒰`. -/
def regB (θ : ℝ) (w : M → ℝ) (μ : ℝ) (Φ : M → F) (d : M → ℝ) (p p' : M) : ℝ :=
  negE w μ p + negE w μ p' - (regU w μ Φ d p p' - pairE θ w μ p p') ^ 2 / (4 * regU w μ Φ d p p')

end Defs

variable {M : Type*} [AddCommGroup M] [MeasurableSpace M]
variable [MeasurableAdd₂ M] [MeasurableNeg M] {ν : Measure M} [SigmaFinite ν] [ν.IsAddLeftInvariant] [ν.IsNegInvariant]
  {m n : ℕ} {w : M → ℝ} {Ph : M → Matrix (Fin m) (Fin m) ℂ} {ψ : Fin n → M → Fin m → ℂ} {V : ℝ}

/-- The pointwise inequality `z² b ≤ E x + U (y² - x) + m z²`: complete the square, with `x² ≤ y² z²`. -/
private theorem reg_pointwise {x y z E U m : ℝ} (hU : 0 < U) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x ^ 2 ≤ y * z) :
    (m - (U - E) ^ 2 / (4 * U)) * z ≤ E * x + U * (y - x) + m * z := by
  have key : 0 ≤ (2 * U) ^ 2 * y - 2 * (2 * U) * (U - E) * x + (U - E) ^ 2 * z := by
    rcases hz.eq_or_lt with h0 | h0
    · have h1 : x ^ 2 ≤ 0 := by
        rw [← h0, mul_zero] at h
        exact h
      have hx : x = 0 := by nlinarith [sq_nonneg x]
      have h2 := mul_nonneg (sq_nonneg (2 * U)) hy
      rw [hx, ← h0]
      linarith
    · have h1 : 0 ≤ ((2 * U) ^ 2 * y - 2 * (2 * U) * (U - E) * x + (U - E) ^ 2 * z) * z := by
        have h2 := sq_nonneg (2 * U * x - (U - E) * z)
        have h3 := mul_le_mul_of_nonneg_left h (sq_nonneg (2 * U))
        linarith
      exact (mul_nonneg_iff_of_pos_right h0).1 h1
  have e : E * x + U * (y - x) + m * z - (m - (U - E) ^ 2 / (4 * U)) * z =
      ((2 * U) ^ 2 * y - 2 * (2 * U) * (U - E) * x + (U - E) ^ 2 * z) / (4 * U) := by
    field_simp
    ring
  have h4 := div_nonneg key (by linarith : (0 : ℝ) ≤ 4 * U)
  linarith

/-- The last term of `b` is bounded if `U` is bounded from above and below and `E` is bounded. -/
private theorem reg_quot_bound {U E A B c : ℝ} (hc : 0 < c) (hcU : c ≤ U) (hA : |U| ≤ A) (hB : |E| ≤ B) :
    0 ≤ (U - E) ^ 2 / (4 * U) ∧ (U - E) ^ 2 / (4 * U) ≤ (A + B) ^ 2 / (4 * c) := by
  have hU : 0 < U := lt_of_lt_of_le hc hcU
  have h1 := abs_le.1 hA
  have h2 := abs_le.1 hB
  have h3 : (U - E) ^ 2 ≤ (A + B) ^ 2 := by
    apply sq_le_sq'
    · linarith [h1.1, h2.2]
    · linarith [h1.2, h2.1]
  exact ⟨div_nonneg (sq_nonneg _) (by linarith),
    div_le_div₀ (sq_nonneg _) h3 (by linarith) (by linarith)⟩

private theorem reg_negE_bound (hw0 : ∀ p, 0 ≤ w p) (μ : ℝ) (p : M) : 0 ≤ negE w μ p ∧ negE w μ p ≤ |μ| := by
  unfold negE
  exact ⟨le_max_left _ _, max_le (abs_nonneg μ) (by linarith [hw0 p, le_abs_self μ])⟩

private theorem reg_negE_meas (hw : Measurable w) (μ : ℝ) : Measurable (negE w μ) := by
  have h : Measurable (fun p => max 0 (μ - w p)) := measurable_const.max (measurable_const.sub hw)
  exact h

private theorem reg_E_bound (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∃ C, ∀ p, w p ≤ C) (θ μ : ℝ) :
    ∃ C, ∀ p p' : M, |pairE θ w μ p p'| ≤ C := by
  obtain ⟨C, hC⟩ := hw1
  refine ⟨2 * C + 2 * |μ| + |θ| * C, fun p p' => ?_⟩
  have h1 : |θ * w (p - p')| ≤ |θ| * C := by
    rw [abs_mul, abs_of_nonneg (hw0 _)]
    exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg θ)
  have h2 := abs_le.1 h1
  have h3 := abs_le.1 (le_refl |μ|)
  unfold pairE
  rw [abs_le]
  constructor
  · linarith [hw0 p, hw0 p', hC p, h2.2, h3.2]
  · linarith [hC p, hC p', h2.1, h3.1]

private theorem reg_U_bound {F : Type*} [NormedAddCommGroup F] (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∃ C, ∀ p, w p ≤ C)
    (Φ : M → F) (hΦ' : ∃ C, ∀ p, ‖Φ p‖ ≤ C) (d : M → ℝ) (hd' : ∃ C, ∀ p, |d p| ≤ C) (μ : ℝ) :
    ∃ C, ∀ p p' : M, |regU w μ Φ d p p'| ≤ C := by
  obtain ⟨C, hC⟩ := hw1
  obtain ⟨A, hA⟩ := hΦ'
  obtain ⟨B, hB⟩ := hd'
  have h1 : ∀ p, |w p - μ| ≤ C + |μ| := fun p => by
    have h3 := abs_le.1 (le_refl |μ|)
    rw [abs_le]
    constructor
    · linarith [hw0 p, hC p, h3.2]
    · linarith [hC p, h3.1]
  refine ⟨2 * (C + |μ|) + 2 * B + (A + A) ^ 2, fun p p' => ?_⟩
  have h2 : ‖Φ p - Φ p'‖ ^ 2 ≤ (A + A) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hA p) (hA p'))) 2
  have h4 := abs_le.1 (hB p)
  have h5 := abs_le.1 (hB p')
  have h6 := abs_nonneg (w p - μ)
  have h7 := abs_nonneg (w p' - μ)
  have h8 := sq_nonneg ‖Φ p - Φ p'‖
  have h9 := h1 p
  have h10 := h1 p'
  unfold regU pairU
  rw [abs_le]
  constructor
  · linarith [h4.1, h5.1]
  · linarith [h4.2, h5.2, sq_nonneg (A + A)]

private theorem reg_B_bound {F : Type*} [NormedAddCommGroup F] (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∃ C, ∀ p, w p ≤ C)
    (Φ : M → F) (hΦ' : ∃ C, ∀ p, ‖Φ p‖ ≤ C) (d : M → ℝ) (hd' : ∃ C, ∀ p, |d p| ≤ C) (θ μ : ℝ)
    (hU : ∃ c, 0 < c ∧ ∀ p p', c ≤ regU w μ Φ d p p') : ∃ C, ∀ p p' : M, |regB θ w μ Φ d p p'| ≤ C := by
  obtain ⟨A, hA⟩ := reg_U_bound hw0 hw1 Φ hΦ' d hd' μ
  obtain ⟨B, hB⟩ := reg_E_bound hw0 hw1 θ μ
  obtain ⟨c, hc, hcU⟩ := hU
  refine ⟨2 * |μ| + (A + B) ^ 2 / (4 * c), fun p p' => ?_⟩
  have h1 := reg_quot_bound hc (hcU p p') (hA p p') (hB p p')
  have h2 := reg_negE_bound hw0 μ p
  have h3 := reg_negE_bound hw0 μ p'
  unfold regB
  rw [abs_le]
  constructor
  · linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- `𝒰(p, p') = u(p) + u(p') + 2 ⟨Φ(p), Φ(p')⟩` with `u = |w - μ| + d - ‖Φ‖²`. -/
private theorem reg_U_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (Φ : M → F) (d : M → ℝ) (μ : ℝ)
    (p p' : M) : regU w μ Φ d p p' = (|w p - μ| + d p - ‖Φ p‖ ^ 2) + (|w p' - μ| + d p' - ‖Φ p'‖ ^ 2) +
      2 * inner ℝ (Φ p) (Φ p') := by
  unfold regU pairU
  rw [norm_sub_sq_real]
  ring

private theorem reg_E_meas (hw : Measurable w) (θ μ : ℝ) : Measurable (fun z : M × M => pairE θ w μ z.1 z.2) := by
  unfold pairE
  have h1 : Measurable (fun z : M × M => w z.1 - μ) := (hw.comp measurable_fst).sub measurable_const
  have h2 : Measurable (fun z : M × M => w z.2 - μ) := (hw.comp measurable_snd).sub measurable_const
  have h3 : Measurable (fun z : M × M => θ * w (z.1 - z.2)) :=
    measurable_const.mul (hw.comp (measurable_fst.sub measurable_snd))
  exact (h1.add h2).sub h3

private theorem reg_abs_meas {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun a => |f a|) := by
  have h := hf.norm
  simpa only [Real.norm_eq_abs] using h

private theorem reg_U_meas {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F] [MeasurableSpace F]
    [BorelSpace F] (hw : Measurable w) (Φ : M → F) (hΦ : Measurable Φ) (d : M → ℝ) (hd : Measurable d) (μ : ℝ) :
    Measurable (fun z : M × M => regU w μ Φ d z.1 z.2) := by
  have h1 : Measurable (fun p => |w p - μ|) := reg_abs_meas (hw.sub measurable_const)
  have h2 : Measurable (fun z : M × M => ‖Φ z.1 - Φ z.2‖ ^ 2) :=
    ((hΦ.comp measurable_fst).sub (hΦ.comp measurable_snd)).norm.pow_const 2
  unfold regU pairU
  exact (((h1.comp measurable_fst).add (h1.comp measurable_snd)).sub h2).add
    ((hd.comp measurable_fst).add (hd.comp measurable_snd))

private theorem reg_B_meas {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F] [MeasurableSpace F]
    [BorelSpace F] (hw : Measurable w) (Φ : M → F) (hΦ : Measurable Φ) (d : M → ℝ) (hd : Measurable d) (θ μ : ℝ) :
    Measurable (fun z : M × M => regB θ w μ Φ d z.1 z.2) := by
  have h1 := reg_U_meas hw Φ hΦ d hd μ
  have h2 := reg_E_meas hw θ μ
  have h3 := reg_negE_meas hw μ
  unfold regB
  have h4 : Measurable (fun z : M × M => 4 * regU w μ Φ d z.1 z.2) := measurable_const.mul h1
  exact ((h3.comp measurable_fst).add (h3.comp measurable_snd)).sub (((h1.sub h2).pow_const 2).div h4)

private theorem reg_Z_nonneg (k : M) : 0 ≤ pairZsq Ph k := by
  unfold pairZsq
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _

private theorem reg_Z_meas (h : Measurable Ph) : Measurable (pairZsq Ph) := by
  change Measurable (fun k => ∑ a, ∑ b, ‖Ph k a b‖ ^ 2)
  refine Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ => ?_
  have h1 : Measurable (fun k => Ph k a) := (measurable_pi_apply a).comp h
  have h2 : Measurable (fun k => Ph k a b) := (measurable_pi_apply b).comp h1
  exact h2.norm.pow_const 2

/-- The change of variables `p' = p + K` for a bounded function `G` against `Z(p' - p)`, with `Z ≥ 0` integrable. -/
private theorem reg_shear [IsFiniteMeasure ν] {Z : M → ℝ} (hZ : Measurable Z) (hZi : Integrable Z ν)
    (hZ0 : ∀ k, 0 ≤ Z k) {G : M × M → ℝ} (hG : Measurable G) {C : ℝ} (hC : ∀ z, |G z| ≤ C) :
    Integrable (fun z : M × M => G z * Z (z.2 - z.1)) (ν.prod ν) ∧
    Integrable (fun K => (∫ p, G (p, p + K) ∂ν) * Z K) ν ∧
    ∫ z : M × M, G z * Z (z.2 - z.1) ∂ν.prod ν = ∫ K, (∫ p, G (p, p + K) ∂ν) * Z K ∂ν := by
  have hS : MeasurePreserving (fun z : M × M => (z.1, z.1 + z.2)) (ν.prod ν) (ν.prod ν) :=
    measurePreserving_prod_add ν ν
  have hH : Measurable (fun z : M × M => G z * Z (z.2 - z.1)) :=
    hG.mul (hZ.comp (measurable_snd.sub measurable_fst))
  have hcomp : ∀ z : M × M,
      G (z.1, z.1 + z.2) * Z ((z.1 + z.2) - z.1) = G (z.1, z.1 + z.2) * Z z.2 := fun z => by
    rw [add_sub_cancel_left]
  have h1 : Integrable (fun z : M × M => G (z.1, z.1 + z.2) * Z z.2) (ν.prod ν) := by
    refine Integrable.mono' ((hZi.comp_snd ν).const_mul C)
      ((hG.comp hS.measurable).mul (hZ.comp measurable_snd)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    change ‖G (z.1, z.1 + z.2) * Z z.2‖ ≤ C * Z z.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hZ0 z.2)]
    exact mul_le_mul_of_nonneg_right (hC _) (hZ0 _)
  have h2 : Integrable (fun z : M × M => G z * Z (z.2 - z.1)) (ν.prod ν) := by
    refine (hS.integrable_comp hH.aestronglyMeasurable).1 ?_
    exact h1.congr (Filter.Eventually.of_forall fun z => (hcomp z).symm)
  have h3 : ∫ z : M × M, G z * Z (z.2 - z.1) ∂ν.prod ν =
      ∫ z : M × M, G (z.1, z.1 + z.2) * Z z.2 ∂ν.prod ν := by
    have h4 := integral_map (μ := ν.prod ν) hS.measurable.aemeasurable
      (f := fun z : M × M => G z * Z (z.2 - z.1)) hH.aestronglyMeasurable
    rw [hS.map_eq] at h4
    exact h4.trans (integral_congr_ae (Filter.Eventually.of_forall hcomp))
  refine ⟨h2, ?_, ?_⟩
  · have h5 := h1.integral_prod_right
    simpa only [integral_mul_const] using h5
  · rw [h3, integral_prod_symm _ h1]
    simp only [integral_mul_const]

/-- `x` is integrable, and `∬ x = n`. -/
private theorem reg_trace (hw : Measurable w) (hw0 : ∀ p, 0 ≤ w p) (D : PairData ν w Ph ψ V) :
    Integrable (fun z : M × M => pairX Ph ψ z.1 z.2) (ν.prod ν) ∧
    ∫ z : M × M, pairX Ph ψ z.1 z.2 ∂ν.prod ν = n := by
  obtain ⟨h1, -, h3, -⟩ := lemma_5_1_a hw hw0 D (fun _ => 1) measurable_const
    ⟨1, fun p => by simp only [abs_one, one_mul]; linarith [hw0 p]⟩
  simp only [one_mul] at h1 h3
  refine ⟨h1, h3.trans ?_⟩
  have hi : ∀ j, Integrable (fun p => ∑ a, ‖ψ j p a‖ ^ 2) ν := fun j => by
    have hm : Measurable (fun p => ∑ a, ‖ψ j p a‖ ^ 2) :=
      Finset.measurable_fun_sum _ fun a _ => ((measurable_pi_iff.1 (D.meas_ψ j)) a).norm.pow_const 2
    refine (D.decay j).2.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    have h0 : 0 ≤ ∑ a, ‖ψ j p a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    change ‖∑ a, ‖ψ j p a‖ ^ 2‖ ≤ (1 + w p) ^ 2 * ∑ a, ‖ψ j p a‖ ^ 2
    rw [Real.norm_of_nonneg h0]
    exact le_mul_of_one_le_left h0 (one_le_pow₀ (by linarith [hw0 p]))
  have h4 : ∀ j, ∫ p, ∑ a, ‖ψ j p a‖ ^ 2 ∂ν = 1 := fun j => by
    have h := D.orthonormal j j
    rw [ite_eq_left rfl] at h
    have e : ∀ p, star (ψ j p) ⬝ᵥ ψ j p = ((∑ a, ‖ψ j p a‖ ^ 2 : ℝ) : ℂ) := fun p => by
      rw [Complex.ofReal_sum]
      change ∑ a, star (ψ j p a) * ψ j p a = _
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.ofReal_pow]
      exact Complex.conj_mul' (ψ j p a)
    simp only [e] at h
    rw [integral_complex_ofReal] at h
    exact_mod_cast h
  rw [integral_finsetSum _ fun j _ => hi j]
  simp only [h4]
  simp

/-- `∬ U (y² - x) ≤ 0` for `U = u(p) + u(p') + 2 ⟨Φ(p), Φ(p')⟩`. -/
private theorem reg_cross {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] (hw : Measurable w) (hw0 : ∀ p, 0 ≤ w p)
    (D : PairData ν w Ph ψ V) (Φ : M → F) (hΦ : Measurable Φ) (hΦ' : ∃ C, ∀ p, ‖Φ p‖ ≤ C) (u : M → ℝ)
    (hu : Measurable u) (hu' : ∃ C, ∀ p, |u p| ≤ C) :
    Integrable (fun z : M × M => (u z.1 + u z.2 + 2 * inner ℝ (Φ z.1) (Φ z.2)) *
      (pairYsq ψ z.1 z.2 - pairX Ph ψ z.1 z.2)) (ν.prod ν) ∧
    ∫ z : M × M, (u z.1 + u z.2 + 2 * inner ℝ (Φ z.1) (Φ z.2)) *
      (pairYsq ψ z.1 z.2 - pairX Ph ψ z.1 z.2) ∂ν.prod ν ≤ 0 := by
  obtain ⟨C, hC⟩ := hu'
  obtain ⟨A, hA⟩ := hΦ'
  obtain ⟨h1, h2, h3, h4⟩ := lemma_5_1_a hw hw0 D u hu ⟨max C 0, fun p => ((hC p).trans (le_max_left C 0)).trans
    (le_mul_of_one_le_right (le_max_right C 0) (by linarith [hw0 p]))⟩
  obtain ⟨h5, h6⟩ := lemma_5_1_b hw hw0 D Φ hΦ ⟨A ^ 2, fun p =>
    (pow_le_pow_left₀ (norm_nonneg _) (hA p) 2).trans (le_mul_of_one_le_right (sq_nonneg _) (by linarith [hw0 p]))⟩
  obtain ⟨f, hf⟩ : ∃ f : M × M → ℝ, f = fun z => u z.1 * pairYsq ψ z.1 z.2 - u z.1 * pairX Ph ψ z.1 z.2 := ⟨_, rfl⟩
  have hf1 : Integrable f (ν.prod ν) := by
    rw [hf]
    exact h2.sub h1
  have hf0 : ∫ z, f z ∂ν.prod ν = 0 := by
    rw [hf]
    exact (integral_sub h2 h1).trans (by rw [h3, h4, sub_self])
  have hg1 : Integrable (fun z : M × M => f z.swap) (ν.prod ν) := hf1.swap
  have hg0 : ∫ z : M × M, f z.swap ∂ν.prod ν = 0 := (integral_prod_swap f).trans hf0
  have hfg : Integrable (fun z : M × M => f z + f z.swap) (ν.prod ν) := hf1.add hg1
  have h7 := h5.const_mul 2
  have e : ∀ z : M × M, (u z.1 + u z.2 + 2 * inner ℝ (Φ z.1) (Φ z.2)) *
      (pairYsq ψ z.1 z.2 - pairX Ph ψ z.1 z.2) = (f z + f z.swap) -
      2 * (inner ℝ (Φ z.1) (Φ z.2) * (pairX Ph ψ z.1 z.2 - pairYsq ψ z.1 z.2)) := fun z => by
    obtain ⟨s1, s2⟩ := pair_symm D z.1 z.2
    simp only [hf, Prod.fst_swap, Prod.snd_swap]
    rw [s1, s2]
    ring
  refine ⟨(hfg.sub h7).congr (Filter.Eventually.of_forall fun z => (e z).symm), ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_sub hfg h7, integral_add hf1 hg1, hf0, hg0,
    integral_const_mul]
  linarith

/-- Theorem 5.3 with the regularized `𝒰`, for bounded functions on a space of finite measure, and with a small defect `κ`. -/
theorem pair_core_reg {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] [IsFiniteMeasure ν] (hw : Measurable w)
    (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∃ C, ∀ p, w p ≤ C) (D : PairData ν w Ph ψ V) (Φ : M → F) (hΦ : Measurable Φ)
    (hΦ' : ∃ C, ∀ p, ‖Φ p‖ ≤ C) (d : M → ℝ) (hd : Measurable d) (hd' : ∃ C, ∀ p, |d p| ≤ C) {θ μ κ : ℝ}
    (hU : ∃ c, 0 < c ∧ ∀ p p', c ≤ regU w μ Φ d p p')
    (hκ : ∀ K, -κ ≤ 1 / 2 * ∫ p, regB θ w μ Φ d p (p + K) ∂ν) :
    -(V * (∫ p, negE w μ p ∂ν + κ)) ≤ pairQ ν θ w Ph ψ - μ * n := by
  obtain ⟨CE, hCE⟩ := reg_E_bound hw0 hw1 θ μ
  obtain ⟨CB, hCB⟩ := reg_B_bound hw0 hw1 Φ hΦ' d hd' θ μ hU
  obtain ⟨hZi, hZV⟩ := D.plancherel
  have hZ := reg_Z_meas D.meas_Ph
  have hZ0 := reg_Z_nonneg (Ph := Ph)
  have hEm := reg_E_meas hw θ μ
  have hNm := reg_negE_meas hw μ
  obtain ⟨hx, hxn⟩ := reg_trace hw hw0 D
  -- `∬ U (y² - x) ≤ 0`
  have ham : Measurable (fun p => |w p - μ|) := reg_abs_meas (hw.sub measurable_const)
  have hum : Measurable (fun p => |w p - μ| + d p - ‖Φ p‖ ^ 2) :=
    (ham.add hd).sub (hΦ.norm.pow_const 2)
  have hub : ∃ C, ∀ p, |(|w p - μ| + d p - ‖Φ p‖ ^ 2)| ≤ C := by
    obtain ⟨C, hC⟩ := reg_U_bound hw0 hw1 (fun _ => (0 : ℝ)) ⟨0, fun _ => by simp⟩ d hd' μ
    obtain ⟨A, hA⟩ := hΦ'
    refine ⟨C + A ^ 2, fun p => ?_⟩
    have h1 := abs_le.1 (hC p p)
    have h2 : ‖Φ p‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hA p) 2
    have h3 := sq_nonneg ‖Φ p‖
    simp only [regU, pairU, sub_self, norm_zero] at h1
    rw [abs_le]
    constructor
    · linarith [h1.1, h1.2]
    · linarith [h1.1, h1.2]
  obtain ⟨hc1, hc2⟩ := reg_cross hw hw0 D Φ hΦ hΦ' _ hum hub
  have hUi : Integrable (fun z : M × M => regU w μ Φ d z.1 z.2 * (pairYsq ψ z.1 z.2 - pairX Ph ψ z.1 z.2))
      (ν.prod ν) := by
    simpa only [reg_U_eq] using hc1
  have hU0 : ∫ z : M × M, regU w μ Φ d z.1 z.2 * (pairYsq ψ z.1 z.2 - pairX Ph ψ z.1 z.2) ∂ν.prod ν ≤ 0 := by
    simpa only [reg_U_eq] using hc2
  -- `E x`
  have hEx : Integrable (fun z : M × M => pairE θ w μ z.1 z.2 * pairX Ph ψ z.1 z.2) (ν.prod ν) := by
    refine (hx.norm.const_mul CE).mono' (hEm.aestronglyMeasurable.mul hx.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    change ‖pairE θ w μ z.1 z.2 * pairX Ph ψ z.1 z.2‖ ≤ CE * ‖pairX Ph ψ z.1 z.2‖
    rw [norm_mul, Real.norm_eq_abs (pairE θ w μ z.1 z.2)]
    exact mul_le_mul_of_nonneg_right (hCE _ _) (norm_nonneg _)
  have hQ : pairQ ν θ w Ph ψ =
      1 / 2 * (∫ z : M × M, pairE θ w μ z.1 z.2 * pairX Ph ψ z.1 z.2 ∂ν.prod ν + 2 * μ * n) := by
    have e : ∀ z : M × M, (w z.1 + w z.2 - θ * w (z.1 - z.2)) * pairX Ph ψ z.1 z.2 =
        pairE θ w μ z.1 z.2 * pairX Ph ψ z.1 z.2 + 2 * μ * pairX Ph ψ z.1 z.2 := fun z => by
      unfold pairE
      ring
    unfold pairQ
    rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_add hEx (hx.const_mul (2 * μ)),
      integral_const_mul, hxn]
  -- `∬ m z² = 2 V ∫ e₋`
  obtain ⟨hm1', -, hm3⟩ := reg_shear hZ hZi hZ0 (G := fun z : M × M => negE w μ z.1 + negE w μ z.2)
    ((hNm.comp measurable_fst).add (hNm.comp measurable_snd)) (C := 2 * |μ|) (fun z => by
      have h1 := reg_negE_bound hw0 μ z.1
      have h2 := reg_negE_bound hw0 μ z.2
      change |negE w μ z.1 + negE w μ z.2| ≤ 2 * |μ|
      rw [abs_of_nonneg (add_nonneg h1.1 h2.1)]
      linarith [h1.2, h2.2])
  have hm1 : Integrable (fun z : M × M => (negE w μ z.1 + negE w μ z.2) * pairZsq Ph (z.2 - z.1)) (ν.prod ν) := hm1'
  have hNi : Integrable (negE w μ) ν := by
    refine Integrable.of_bound hNm.aestronglyMeasurable |μ| (Filter.Eventually.of_forall fun p => ?_)
    have h1 := reg_negE_bound hw0 μ p
    rw [Real.norm_of_nonneg h1.1]
    exact h1.2
  have hN : ∀ K, ∫ p, (negE w μ p + negE w μ (p + K)) ∂ν = 2 * ∫ p, negE w μ p ∂ν := fun K => by
    rw [integral_add hNi (hNi.comp_add_right K), integral_add_right_eq_self (negE w μ) K]
    ring
  have hm : ∫ z : M × M, (negE w μ z.1 + negE w μ z.2) * pairZsq Ph (z.2 - z.1) ∂ν.prod ν =
      2 * (∫ p, negE w μ p ∂ν) * V := by
    refine hm3.trans ?_
    simp only [hN]
    rw [integral_const_mul, hZV]
  -- `∬ z² b ≥ -2 κ V`
  obtain ⟨hb1, hb2, hb3⟩ := reg_shear hZ hZi hZ0 (G := fun z : M × M => regB θ w μ Φ d z.1 z.2)
    (reg_B_meas hw Φ hΦ d hd θ μ) (C := CB) (fun z => hCB z.1 z.2)
  have hb : -2 * κ * V ≤ ∫ z : M × M, regB θ w μ Φ d z.1 z.2 * pairZsq Ph (z.2 - z.1) ∂ν.prod ν := by
    refine le_of_le_of_eq ?_ hb3.symm
    rw [← hZV, ← integral_const_mul]
    refine integral_mono (hZi.const_mul _) hb2 fun K => ?_
    have h1 : -2 * κ ≤ ∫ p, regB θ w μ Φ d p (p + K) ∂ν := by linarith [hκ K]
    exact mul_le_mul_of_nonneg_right h1 (hZ0 K)
  -- the pointwise inequality, integrated
  have hEU : Integrable (fun z : M × M => pairE θ w μ z.1 z.2 * pairX Ph ψ z.1 z.2 +
      regU w μ Φ d z.1 z.2 * (pairYsq ψ z.1 z.2 - pairX Ph ψ z.1 z.2)) (ν.prod ν) := hEx.add hUi
  have hmono : ∫ z : M × M, regB θ w μ Φ d z.1 z.2 * pairZsq Ph (z.2 - z.1) ∂ν.prod ν ≤
      ∫ z : M × M, (pairE θ w μ z.1 z.2 * pairX Ph ψ z.1 z.2 +
        regU w μ Φ d z.1 z.2 * (pairYsq ψ z.1 z.2 - pairX Ph ψ z.1 z.2) +
        (negE w μ z.1 + negE w μ z.2) * pairZsq Ph (z.2 - z.1)) ∂ν.prod ν := by
    refine integral_mono hb1 (hEU.add hm1) fun z => ?_
    obtain ⟨c, hc, hcU⟩ := hU
    obtain ⟨hy, hxy⟩ := pair_cauchy (Ph := Ph) (ψ := ψ) z.1 z.2
    have h1 := reg_pointwise (E := pairE θ w μ z.1 z.2) (m := negE w μ z.1 + negE w μ z.2)
      (lt_of_lt_of_le hc (hcU z.1 z.2)) hy (hZ0 (z.2 - z.1)) hxy
    exact h1
  rw [integral_add hEU hm1, integral_add hEx hUi, hm] at hmono
  rw [hQ]
  linarith

end HubbardTexture
