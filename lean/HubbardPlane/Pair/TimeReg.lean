-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Pair.TimeLower

/-! # The pair inequality with time reversal (Section 5), with a regularized denominator -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open MeasureTheory
open HubbardTexture (PairData pairX pairYsq pairZsq)
open scoped ENNReal Matrix ComplexConjugate

variable {M : Type*} [AddCommGroup M] [MeasurableSpace M] [MeasurableAdd₂ M] [MeasurableNeg M] {ν : Measure M} [SigmaFinite ν]
  [ν.IsAddLeftInvariant] [ν.IsNegInvariant] {n : ℕ} {W w : M → ℝ} {Ph Ph' : M → Matrix (Fin 2) (Fin 2) ℂ}
  {ψ : Fin n → M → Fin 2 → ℂ} {V : ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F]

/-- `β` with the regularized denominator `D + d(p) + d(p')`. -/
def regB (θ : ℝ) (w : M → ℝ) (μ : ℝ) (Φ : M → F) (d : M → ℝ) (p p' : M) : ℝ :=
  pairF w μ p p' / 2 - (2 * pairF w μ p p' + 2 * pairB θ w p p' - pairG Φ p p' + (d p + d p')) ^ 2 /
    (8 * (pairD w μ Φ p p' + (d p + d p')))

/-- The pointwise inequality `z² β ≤ ½ D s - ½ R x + ½ f z²`: complete the square, with `x² ≤ s z²`. -/
private theorem reg_pointwise {x s z D R f : ℝ} (hD : 0 < D) (hs : 0 ≤ s) (hz : 0 ≤ z) (h : x ^ 2 ≤ s * z) :
    (f / 2 - R ^ 2 / (8 * D)) * z ≤ 1 / 2 * D * s - 1 / 2 * R * x + 1 / 2 * f * z := by
  have key : 0 ≤ (2 * D) ^ 2 * s - 2 * (2 * D) * R * x + R ^ 2 * z := by
    rcases hz.eq_or_lt with h0 | h0
    · have h1 : x ^ 2 ≤ 0 := by
        rw [← h0, mul_zero] at h
        exact h
      have hx : x = 0 := by nlinarith [sq_nonneg x]
      have h2 := mul_nonneg (sq_nonneg (2 * D)) hs
      rw [hx, ← h0]
      linarith
    · have h1 : 0 ≤ ((2 * D) ^ 2 * s - 2 * (2 * D) * R * x + R ^ 2 * z) * z := by
        have h2 := sq_nonneg (2 * D * x - R * z)
        have h3 := mul_le_mul_of_nonneg_left h (sq_nonneg (2 * D))
        linarith
      exact (mul_nonneg_iff_of_pos_right h0).1 h1
  have e : 1 / 2 * D * s - 1 / 2 * R * x + 1 / 2 * f * z - (f / 2 - R ^ 2 / (8 * D)) * z =
      ((2 * D) ^ 2 * s - 2 * (2 * D) * R * x + R ^ 2 * z) / (8 * D) := by
    field_simp
    ring
  have h4 := div_nonneg key (by linarith : (0 : ℝ) ≤ 8 * D)
  linarith

/-- `β` is bounded if `f` and `R` are bounded and `D` is bounded from below. -/
private theorem reg_quot_bound {f R D c m r : ℝ} (hc : 0 < c) (hcD : c ≤ D) (hf0 : 0 ≤ f) (hf : f ≤ m) (hR : |R| ≤ r) :
    |f / 2 - R ^ 2 / (8 * D)| ≤ m / 2 + r ^ 2 / (8 * c) := by
  have hD : 0 < D := lt_of_lt_of_le hc hcD
  have h1 := abs_le.1 hR
  have h3 : R ^ 2 ≤ r ^ 2 := sq_le_sq' h1.1 h1.2
  have h4 : 0 ≤ R ^ 2 / (8 * D) := div_nonneg (sq_nonneg _) (by linarith)
  have h5 : R ^ 2 / (8 * D) ≤ r ^ 2 / (8 * c) := div_le_div₀ (sq_nonneg _) h3 (by linarith) (by linarith)
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-- The numerator `R = 2 F + 2 b - G + d + d'` is bounded. -/
private theorem reg_num_bound {f b G a a' m β g δ : ℝ} (hf0 : 0 ≤ f) (hf : f ≤ m) (hb : |b| ≤ β) (hG0 : 0 ≤ G) (hG : G ≤ g)
    (ha : |a| ≤ δ) (ha' : |a'| ≤ δ) : |2 * f + 2 * b - G + (a + a')| ≤ 2 * m + 2 * β + g + 2 * δ := by
  have h1 := abs_le.1 hb
  have h2 := abs_le.1 ha
  have h3 := abs_le.1 ha'
  rw [abs_le]
  constructor
  · linarith [h1.1, h2.1, h3.1]
  · linarith [h1.2, h2.2, h3.2]

private theorem reg_negE_bound (hw0 : ∀ p, 0 ≤ w p) {μ : ℝ} (hμ : 0 < μ) (p : M) : 0 ≤ negE w μ p ∧ negE w μ p ≤ μ := by
  unfold negE
  exact ⟨le_max_left _ _, max_le hμ.le (by linarith [hw0 p])⟩

private theorem reg_negE_meas (hw : Measurable w) (μ : ℝ) : Measurable (negE w μ) := by
  have h : Measurable (fun p => max 0 (μ - w p)) := measurable_const.max (measurable_const.sub hw)
  exact h

private theorem reg_F_bound (hw0 : ∀ p, 0 ≤ w p) {μ : ℝ} (hμ : 0 < μ) (p p' : M) :
    0 ≤ pairF w μ p p' ∧ pairF w μ p p' ≤ μ := by
  have h1 := reg_negE_bound hw0 hμ p
  have h2 := reg_negE_bound hw0 hμ p'
  unfold pairF
  constructor
  · linarith [h1.1, h2.1]
  · linarith [h1.2, h2.2]

private theorem reg_B_bound (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∃ C, ∀ p, w p ≤ C) (Φ : M → F) (hΦ1 : ∃ C, ∀ p, ‖Φ p‖ ≤ C)
    (d : M → ℝ) (hd1 : ∃ C, ∀ p, |d p| ≤ C) (θ : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hD : ∃ c, 0 < c ∧ ∀ p p', c ≤ pairD w μ Φ p p' + (d p + d p')) :
    ∃ C, ∀ p p' : M, |regB θ w μ Φ d p p'| ≤ C := by
  obtain ⟨C, hC⟩ := hw1
  obtain ⟨A, hA⟩ := hΦ1
  obtain ⟨B, hB⟩ := hd1
  obtain ⟨c, hc, hcD⟩ := hD
  refine ⟨μ / 2 + (2 * μ + 2 * (|θ / 8| * C) + (A + A) ^ 2 / 2 + 2 * B) ^ 2 / (8 * c), fun p p' => ?_⟩
  have hF := reg_F_bound hw0 hμ p p'
  have hb : |pairB θ w p p'| ≤ |θ / 8| * C := by
    unfold pairB
    rw [abs_mul, abs_of_nonneg (hw0 _)]
    exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
  have h2 : ‖Φ p - Φ p'‖ ^ 2 ≤ (A + A) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hA p) (hA p'))) 2
  have h3 := sq_nonneg ‖Φ p - Φ p'‖
  have hG0 : 0 ≤ pairG Φ p p' := by
    unfold pairG
    linarith
  have hG : pairG Φ p p' ≤ (A + A) ^ 2 / 2 := by
    unfold pairG
    linarith
  unfold regB
  exact reg_quot_bound hc (hcD p p') hF.1 hF.2 (reg_num_bound hF.1 hF.2 hb hG0 hG (hB p) (hB p'))

private theorem reg_abs_meas {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun a => |f a|) := by
  have h := hf.norm
  simpa only [Real.norm_eq_abs] using h

private theorem reg_F_meas (hw : Measurable w) (μ : ℝ) : Measurable (fun z : M × M => pairF w μ z.1 z.2) := by
  have h := reg_negE_meas hw μ
  unfold pairF
  exact ((h.comp measurable_fst).add (h.comp measurable_snd)).div_const 2

private theorem reg_D_meas (hw : Measurable w) (Φ : M → F) (hΦ : Measurable Φ) (μ : ℝ) :
    Measurable (fun z : M × M => pairD w μ Φ z.1 z.2) := by
  have h1 : Measurable (fun p => |w p - μ|) := reg_abs_meas (hw.sub measurable_const)
  have h2 : Measurable (fun p => ‖Φ p‖ ^ 2) := hΦ.norm.pow_const 2
  have h3 : Measurable (fun z : M × M => (inner ℝ (Φ z.1) (Φ z.2) : ℝ)) :=
    Measurable.inner (hΦ.comp measurable_fst) (hΦ.comp measurable_snd)
  unfold pairD
  exact (((((h1.comp measurable_fst).add (h1.comp measurable_snd)).div_const 2).sub (h2.comp measurable_fst)).sub
    (h2.comp measurable_snd)).add h3

private theorem reg_B_meas (hw : Measurable w) (Φ : M → F) (hΦ : Measurable Φ) (d : M → ℝ) (hd : Measurable d) (θ μ : ℝ) :
    Measurable (fun z : M × M => regB θ w μ Φ d z.1 z.2) := by
  have h1 := reg_F_meas hw μ
  have h2 := reg_D_meas hw Φ hΦ μ
  have h3 : Measurable (fun z : M × M => pairB θ w z.1 z.2) := by
    unfold pairB
    exact measurable_const.mul (hw.comp (measurable_fst.sub measurable_snd))
  have h4 : Measurable (fun z : M × M => pairG Φ z.1 z.2) := by
    unfold pairG
    exact (((hΦ.comp measurable_fst).sub (hΦ.comp measurable_snd)).norm.pow_const 2).div_const 2
  have h5 : Measurable (fun z : M × M => d z.1 + d z.2) := (hd.comp measurable_fst).add (hd.comp measurable_snd)
  have h6 : Measurable (fun z : M × M => 2 * pairF w μ z.1 z.2 + 2 * pairB θ w z.1 z.2 - pairG Φ z.1 z.2 + (d z.1 + d z.2)) :=
    (((measurable_const.mul h1).add (measurable_const.mul h3)).sub h4).add h5
  have h7 : Measurable (fun z : M × M => 8 * (pairD w μ Φ z.1 z.2 + (d z.1 + d z.2))) := measurable_const.mul (h2.add h5)
  unfold regB
  exact (h1.div_const 2).sub ((h6.pow_const 2).div h7)

private theorem reg_Z_nonneg (Nh : M → Matrix (Fin 2) (Fin 2) ℂ) (k : M) : 0 ≤ pairZsq Nh k := by
  unfold pairZsq
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _

private theorem reg_Z_meas (h : Measurable Ph) (h' : Measurable Ph') : Measurable (pairZsq fun k => Ph k - Ph' k) := by
  have e : (pairZsq fun k => Ph k - Ph' k) = fun k => ∑ a, ∑ b, ‖Ph k a b - Ph' k a b‖ ^ 2 := by
    funext k
    simp only [pairZsq, Matrix.sub_apply]
  rw [e]
  refine Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ => ?_
  have h1 : Measurable (fun k => Ph k a) := (measurable_pi_apply a).comp h
  have h2 : Measurable (fun k => Ph k a b) := (measurable_pi_apply b).comp h1
  have h3 : Measurable (fun k => Ph' k a) := (measurable_pi_apply a).comp h'
  have h4 : Measurable (fun k => Ph' k a b) := (measurable_pi_apply b).comp h3
  exact (h2.sub h4).norm.pow_const 2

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

/-- Theorem 5.3 with the regularized denominator, for bounded functions on a space of finite measure, and with a small defect `κ`. -/
theorem time_core_reg [IsFiniteMeasure ν] (hw : Measurable w) (hw0 : ∀ p, 0 ≤ w p) (hws : ∀ p, w (-p) = w p) (hw1 : ∃ C, ∀ p, w p ≤ C)
    (T : TimeData ν w Ph Ph' ψ V) (Φ : M → F) (hΦ : Measurable Φ) (hΦ1 : ∃ C, ∀ p, ‖Φ p‖ ≤ C) (d : M → ℝ) (hd : Measurable d)
    (hd1 : ∃ C, ∀ p, |d p| ≤ C) (θ μ κ : ℝ) (hμ : 0 < μ) (hD : ∃ c, 0 < c ∧ ∀ p p', c ≤ pairD w μ Φ p p' + (d p + d p'))
    (hκ : ∀ K, -κ ≤ ∫ p, regB θ w μ Φ d p (p + K) ∂ν) :
    -(V * (∫ p, negE w μ p ∂ν + 2 * κ)) ≤ timeQ ν θ w (fun k => Ph k - Ph' k) ψ - μ * n := by
  obtain ⟨CB, hCB⟩ := reg_B_bound hw0 hw1 Φ hΦ1 d hd1 θ hμ hD
  obtain ⟨hZi, hZV⟩ := T.plancherel
  have hZ := reg_Z_meas T.data.meas_Ph T.data'.meas_Ph
  have hZ0 := reg_Z_nonneg (fun k => Ph k - Ph' k)
  have hNm := reg_negE_meas hw μ
  have hNi : Integrable (negE w μ) ν := by
    refine Integrable.of_bound hNm.aestronglyMeasurable μ (Filter.Eventually.of_forall fun p => ?_)
    have h1 := reg_negE_bound hw0 hμ p
    rw [Real.norm_of_nonneg h1.1]
    exact h1.2
  -- the growth conditions of `time_lower` with the weight `w`
  have g1 : ∃ C, ∀ p, w p ≤ C * (1 + w p) := ⟨1, fun p => by linarith⟩
  have g2 : ∃ C, ∀ p p', w (p - p') ≤ C * ((1 + w p) * (1 + w p')) := by
    obtain ⟨C, hC⟩ := hw1
    refine ⟨C, fun p p' => (hC _).trans (le_mul_of_one_le_right ((hw0 0).trans (hC 0)) ?_)⟩
    exact one_le_mul_of_one_le_of_one_le (by linarith [hw0 p]) (by linarith [hw0 p'])
  have g3 : ∃ C, ∀ p, ‖Φ p‖ ^ 2 ≤ C * (1 + w p) := by
    obtain ⟨A, hA⟩ := hΦ1
    exact ⟨A ^ 2, fun p => (pow_le_pow_left₀ (norm_nonneg _) (hA p) 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) (by linarith [hw0 p]))⟩
  have g4 : ∃ C, ∀ p, |d p| ≤ C * (1 + w p) := by
    obtain ⟨B, hB⟩ := hd1
    exact ⟨B, fun p => (hB p).trans
      (le_mul_of_one_le_right ((abs_nonneg _).trans (hB p)) (by linarith [hw0 p]))⟩
  obtain ⟨hI, hle⟩ := time_lower hw hw0 hw hw0 hws g1 g2 T Φ hΦ g3 d hd g4 θ μ hμ hNi
  -- `∬ z² β ≥ -2 κ V`
  obtain ⟨hb1, hb2, hb3⟩ := reg_shear hZ hZi hZ0 (G := fun z : M × M => regB θ w μ Φ d z.1 z.2)
    (reg_B_meas hw Φ hΦ d hd θ μ) (C := CB) (fun z => hCB z.1 z.2)
  have hb : -κ * (2 * V) ≤
      ∫ z : M × M, regB θ w μ Φ d z.1 z.2 * pairZsq (fun k => Ph k - Ph' k) (z.2 - z.1) ∂ν.prod ν := by
    refine le_of_le_of_eq ?_ hb3.symm
    rw [← hZV, ← integral_const_mul]
    refine integral_mono (hZi.const_mul _) hb2 fun K => ?_
    exact mul_le_mul_of_nonneg_right (hκ K) (hZ0 K)
  -- the pointwise inequality, integrated
  have hmono := integral_mono hb1 hI fun z => by
    obtain ⟨c, hc, hcD⟩ := hD
    obtain ⟨hs, hxs⟩ := time_cauchy (fun k => Ph k - Ph' k) ψ z.1 z.2
    have h1 := reg_pointwise (f := pairF w μ z.1 z.2)
      (R := 2 * pairF w μ z.1 z.2 + 2 * pairB θ w z.1 z.2 - pairG Φ z.1 z.2 + (d z.1 + d z.2))
      (lt_of_lt_of_le hc (hcD z.1 z.2)) hs (hZ0 (z.2 - z.1)) hxs
    exact h1
  have hfin := hb.trans (hmono.trans hle)
  linarith

end HubbardPlane
