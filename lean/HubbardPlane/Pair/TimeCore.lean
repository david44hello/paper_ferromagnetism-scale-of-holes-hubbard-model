-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Pair.TimeLower

/-! # The pair inequality with time reversal (Section 5) -/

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

/-- The pointwise inequality: complete the square in `x`. -/
private lemma pc_real {z x s D F T : ℝ} (hz : 0 ≤ z) (hs : 0 ≤ s) (hx : x ^ 2 ≤ s * z) (hD : 0 < D) :
    z * (F / 2 - T ^ 2 / (8 * D)) ≤ 1 / 2 * D * s - 1 / 2 * T * x + 1 / 2 * F * z := by
  obtain ⟨q, hq⟩ : ∃ q, q = T ^ 2 / (8 * D) := ⟨_, rfl⟩
  have hq' : q * (8 * D) = T ^ 2 := by
    rw [hq]
    exact div_mul_cancel₀ _ (by positivity)
  rw [← hq]
  have key : 0 ≤ 1 / 2 * D * s - 1 / 2 * T * x + z * q := by
    rcases hz.eq_or_lt with hz0 | hzp
    · subst hz0
      have hx0 : x = 0 := by
        have h2 : x ^ 2 ≤ 0 := by linarith
        exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h2 (sq_nonneg x))
      have h3 := mul_nonneg hD.le hs
      rw [hx0]
      linarith
    · by_contra hneg
      have h4 : 0 < 8 * D * z := by positivity
      have h5 := mul_neg_of_neg_of_pos (not_le.1 hneg) h4
      have h6 : (1 / 2 * D * s - 1 / 2 * T * x + z * q) * (8 * D * z) =
          (2 * D * x - z * T) ^ 2 + 4 * D ^ 2 * (s * z - x ^ 2) := by
        linear_combination z ^ 2 * hq'
      have h7 : 0 ≤ 4 * D ^ 2 * (s * z - x ^ 2) := mul_nonneg (by positivity) (by linarith)
      have h8 := sq_nonneg (2 * D * x - z * T)
      linarith
  linarith

private lemma pc_coe (a b : NNReal) :
    (((a : ℝ≥0∞) : EReal) - ((b : ℝ≥0∞) : EReal)) = (((a : ℝ) - (b : ℝ) : ℝ) : EReal) := by
  rw [EReal.coe_sub, EReal.coe_nnreal_eq_coe_real, EReal.coe_nnreal_eq_coe_real]

private lemma pc_pt {z : ℝ} (hz : 0 ≤ z) {a b : ℝ≥0∞} (ha : a ≠ ⊤) :
    ((z : EReal) * ((a : EReal) - (b : EReal))).toENNReal + ENNReal.ofReal z * b =
      (-((z : EReal) * ((a : EReal) - (b : EReal)))).toENNReal + ENNReal.ofReal z * a := by
  rcases hz.eq_or_lt with h0 | hz'
  · subst h0
    simp
  lift a to NNReal using ha
  by_cases hb : b = ⊤
  · subst hb
    have h1 : ENNReal.ofReal z ≠ 0 := (ENNReal.ofReal_pos.2 hz').ne'
    rw [EReal.coe_ennreal_top, EReal.sub_top, EReal.coe_mul_bot_of_pos hz', EReal.neg_bot, EReal.toENNReal_bot,
      EReal.toENNReal_top, ENNReal.mul_top h1]
    simp
  · lift b to NNReal using hb
    rw [pc_coe, ← EReal.coe_mul, ← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
      ← ENNReal.ofReal_coe_nnreal (p := a), ← ENNReal.ofReal_coe_nnreal (p := b), ← ENNReal.ofReal_mul hz,
      ← ENNReal.ofReal_mul hz]
    have ha0 : 0 ≤ z * (a : ℝ) := mul_nonneg hz a.2
    have hb0 : 0 ≤ z * (b : ℝ) := mul_nonneg hz b.2
    have hs : z * ((a : ℝ) - b) = z * a - z * b := mul_sub _ _ _
    rcases le_total (a : ℝ) b with hab | hab
    · have h2 : z * ((a : ℝ) - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz (by linarith)
      have h4 : 0 ≤ -(z * ((a : ℝ) - b)) := by linarith
      rw [ENNReal.ofReal_of_nonpos h2, zero_add, ← ENNReal.ofReal_add h4 ha0]
      congr 1
      ring
    · have h2 : 0 ≤ z * ((a : ℝ) - b) := mul_nonneg hz (by linarith)
      have h4 : -(z * ((a : ℝ) - b)) ≤ 0 := by linarith
      rw [ENNReal.ofReal_of_nonpos h4, zero_add, ← ENNReal.ofReal_add h2 hb0]
      congr 1
      ring

private lemma pc_final {sp sn tp tn : ℝ≥0∞} {r : ℝ} (h : sp + tn ≤ sn + tp) (htp : tp ≠ ⊤) (htn : tn ≠ ⊤)
    (hr : tp.toReal - tn.toReal ≤ r) : (sp : EReal) - (sn : EReal) ≤ (r : EReal) := by
  by_cases hsn : sn = ⊤
  · subst hsn
    rw [EReal.coe_ennreal_top, EReal.sub_top]
    exact bot_le
  have hsp : sp ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hsn, htp⟩) ((by simp : sp ≤ sp + tn).trans h)
  lift sp to NNReal using hsp
  lift sn to NNReal using hsn
  lift tp to NNReal using htp
  lift tn to NNReal using htn
  have h' : (sp : ℝ) + tn ≤ sn + tp := by exact_mod_cast h
  rw [ENNReal.coe_toReal, ENNReal.coe_toReal] at hr
  rw [pc_coe]
  exact EReal.coe_le_coe_iff.2 (by linarith)

/-- Tonelli in `(K, p)`, with the passage from the iterated extended integral to the double integral. -/
private lemma pc_tonelli {z : M → ℝ} (hz : Measurable z) (hz0 : ∀ k, 0 ≤ z k) {f : M → M → EReal}
    (hA : Measurable fun q : M × M => (f q.1 q.2).toENNReal)
    (hB : Measurable fun q : M × M => (-f q.1 q.2).toENNReal)
    (hfin : ∀ᵐ K ∂ν, ∫⁻ p, (f p (p + K)).toENNReal ∂ν ≠ ⊤) {T : M × M → ℝ} (hT : Integrable T (ν.prod ν))
    (h1 : ∀ᵐ q : M × M ∂ν.prod ν, ENNReal.ofReal (z (q.2 - q.1)) * (f q.1 q.2).toENNReal ≤ ENNReal.ofReal (T q))
    (h2 : ∀ᵐ q : M × M ∂ν.prod ν, ENNReal.ofReal (-T q) ≤ ENNReal.ofReal (z (q.2 - q.1)) * (-f q.1 q.2).toENNReal)
    {r : ℝ} (hr : ∫ q, T q ∂ν.prod ν ≤ r) :
    eintegral ν (fun K => (z K : EReal) * eintegral ν (fun p => f p (p + K))) ≤ (r : EReal) := by
  have hS := measurePreserving_prod_add ν ν
  have ton : ∀ C : M × M → ℝ≥0∞, Measurable C →
      ∫⁻ K, ENNReal.ofReal (z K) * ∫⁻ p, C (p, p + K) ∂ν ∂ν =
        ∫⁻ q : M × M, ENNReal.ofReal (z (q.2 - q.1)) * C q ∂ν.prod ν := by
    intro C hC
    have hF : Measurable fun q : M × M => ENNReal.ofReal (z (q.2 - q.1)) * C q :=
      (ENNReal.measurable_ofReal.comp (hz.comp (measurable_snd.sub measurable_fst))).mul hC
    have e1 : ∫⁻ q : M × M, ENNReal.ofReal (z (q.1 + q.2 - q.1)) * C (q.1, q.1 + q.2) ∂ν.prod ν =
        ∫⁻ q : M × M, ENNReal.ofReal (z (q.2 - q.1)) * C q ∂ν.prod ν := hS.lintegral_comp hF
    have hF' : Measurable fun q : M × M => ENNReal.ofReal (z (q.1 + q.2 - q.1)) * C (q.1, q.1 + q.2) :=
      hF.comp hS.measurable
    have e2 : ∫⁻ q : M × M, ENNReal.ofReal (z (q.1 + q.2 - q.1)) * C (q.1, q.1 + q.2) ∂ν.prod ν =
        ∫⁻ K, ∫⁻ p, ENNReal.ofReal (z (p + K - p)) * C (p, p + K) ∂ν ∂ν := lintegral_prod_symm' _ hF'
    rw [← e1, e2]
    refine lintegral_congr fun K => ?_
    simp only [add_sub_cancel_left]
    have hCK : Measurable fun p => C (p, p + K) := hC.comp (measurable_id.prodMk (measurable_id.add_const K))
    exact (lintegral_const_mul _ hCK).symm
  have hm : ∀ C : M × M → ℝ≥0∞, Measurable C →
      Measurable fun K => ENNReal.ofReal (z K) * ∫⁻ p, C (p, p + K) ∂ν := by
    intro C hC
    have h3 : Measurable fun q : M × M => C (q.1, q.1 + q.2) := hC.comp hS.measurable
    exact (ENNReal.measurable_ofReal.comp hz).mul h3.lintegral_prod_left'
  have hP : ∫⁻ K, ENNReal.ofReal (z K) * ∫⁻ p, (f p (p + K)).toENNReal ∂ν ∂ν =
      ∫⁻ q : M × M, ENNReal.ofReal (z (q.2 - q.1)) * (f q.1 q.2).toENNReal ∂ν.prod ν :=
    ton (fun q => (f q.1 q.2).toENNReal) hA
  have hN : ∫⁻ K, ENNReal.ofReal (z K) * ∫⁻ p, (-f p (p + K)).toENNReal ∂ν ∂ν =
      ∫⁻ q : M × M, ENNReal.ofReal (z (q.2 - q.1)) * (-f q.1 q.2).toENNReal ∂ν.prod ν :=
    ton (fun q => (-f q.1 q.2).toENNReal) hB
  have hPm : Measurable fun K => ENNReal.ofReal (z K) * ∫⁻ p, (f p (p + K)).toENNReal ∂ν :=
    hm (fun q => (f q.1 q.2).toENNReal) hA
  have hNm : Measurable fun K => ENNReal.ofReal (z K) * ∫⁻ p, (-f p (p + K)).toENNReal ∂ν :=
    hm (fun q => (-f q.1 q.2).toENNReal) hB
  have hpt : (fun K => ((z K : EReal) * eintegral ν (fun p => f p (p + K))).toENNReal +
        ENNReal.ofReal (z K) * ∫⁻ p, (-f p (p + K)).toENNReal ∂ν) =ᵐ[ν]
      fun K => (-((z K : EReal) * eintegral ν (fun p => f p (p + K)))).toENNReal +
        ENNReal.ofReal (z K) * ∫⁻ p, (f p (p + K)).toENNReal ∂ν := by
    filter_upwards [hfin] with K hK
    exact pc_pt (a := ∫⁻ p, (f p (p + K)).toENNReal ∂ν) (b := ∫⁻ p, (-f p (p + K)).toENNReal ∂ν) (hz0 K) hK
  have key : (∫⁻ K, ((z K : EReal) * eintegral ν (fun p => f p (p + K))).toENNReal ∂ν) +
        ∫⁻ K, ENNReal.ofReal (z K) * ∫⁻ p, (-f p (p + K)).toENNReal ∂ν ∂ν =
      (∫⁻ K, (-((z K : EReal) * eintegral ν (fun p => f p (p + K)))).toENNReal ∂ν) +
        ∫⁻ K, ENNReal.ofReal (z K) * ∫⁻ p, (f p (p + K)).toENNReal ∂ν ∂ν :=
    (lintegral_add_right _ hNm).symm.trans ((lintegral_congr_ae hpt).trans (lintegral_add_right _ hPm))
  have hTp : ∫⁻ q, ENNReal.ofReal (T q) ∂ν.prod ν ≠ ⊤ := hT.lintegral_lt_top.ne
  have hTn : ∫⁻ q, ENNReal.ofReal (-T q) ∂ν.prod ν ≠ ⊤ := hT.neg.lintegral_lt_top.ne
  have hPle : ∫⁻ K, ENNReal.ofReal (z K) * ∫⁻ p, (f p (p + K)).toENNReal ∂ν ∂ν ≤
      ∫⁻ q, ENNReal.ofReal (T q) ∂ν.prod ν := hP.le.trans (lintegral_mono_ae h1)
  have hNle : ∫⁻ q, ENNReal.ofReal (-T q) ∂ν.prod ν ≤
      ∫⁻ K, ENNReal.ofReal (z K) * ∫⁻ p, (-f p (p + K)).toENNReal ∂ν ∂ν :=
    (lintegral_mono_ae h2).trans hN.symm.le
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hT] at hr
  have hfinal := pc_final ((add_le_add le_rfl hNle).trans (key.le.trans (add_le_add le_rfl hPle))) hTp hTn hr
  exact hfinal

/-- The shear map `(K, p) ↦ (p, p + K)` preserves the measure, so a property of almost every `(K, p)` holds for almost every
`(p, p')`. -/
private lemma pc_ae {g : M × M → ℝ} (hg : Measurable g) (h : ∀ᵐ K ∂ν, ∀ᵐ p ∂ν, 0 < g (p, p + K)) :
    ∀ᵐ q ∂ν.prod ν, 0 < g q := by
  have hS := measurePreserving_prod_add_swap ν ν
  have hs : MeasurableSet {q : M × M | 0 < g q} := measurableSet_lt measurable_const hg
  have hs' : MeasurableSet {q : M × M | 0 < g (q.2, q.2 + q.1)} :=
    measurableSet_lt measurable_const (hg.comp hS.measurable)
  have h1 : ∀ᵐ q : M × M ∂ν.prod ν, 0 < g (q.2, q.2 + q.1) := (Measure.ae_prod_iff_ae_ae hs').2 h
  have h2 := (ae_map_iff hS.measurable.aemeasurable hs).2 h1
  rw [hS.map_eq] at h2
  exact h2

private lemma pc_measD (hw : Measurable w) {Φ : M → F} (hΦ : Measurable Φ) (μ : ℝ) :
    Measurable fun q : M × M => pairD w μ Φ q.1 q.2 := by
  have h1 : Measurable fun q : M × M => w q.1 := hw.comp measurable_fst
  have h2 : Measurable fun q : M × M => w q.2 := hw.comp measurable_snd
  have h3 : Measurable fun q : M × M => Φ q.1 := hΦ.comp measurable_fst
  have h4 : Measurable fun q : M × M => Φ q.2 := hΦ.comp measurable_snd
  have h5 : Measurable fun q : M × M => (inner ℝ (Φ q.1) (Φ q.2) : ℝ) := h3.inner h4
  exact (((((h1.sub_const μ).abs.add (h2.sub_const μ).abs).div_const 2).sub (h3.norm.pow_const 2)).sub
    (h4.norm.pow_const 2)).add h5

private lemma pc_meas (hw : Measurable w) {Φ : M → F} (hΦ : Measurable Φ) (θ μ : ℝ) :
    Measurable fun q : M × M => pairBeta θ w μ Φ q.1 q.2 := by
  have h1 : Measurable fun q : M × M => w q.1 := hw.comp measurable_fst
  have h2 : Measurable fun q : M × M => w q.2 := hw.comp measurable_snd
  have h3 : Measurable fun q : M × M => w (q.1 - q.2) := hw.comp (measurable_fst.sub measurable_snd)
  have hF : Measurable fun q : M × M => pairF w μ q.1 q.2 :=
    (((measurable_const (a := (0 : ℝ))).max (h1.const_sub μ)).add
      ((measurable_const (a := (0 : ℝ))).max (h2.const_sub μ))).div_const 2
  have hB : Measurable fun q : M × M => pairB θ w q.1 q.2 := h3.const_mul (θ / 8)
  have hG : Measurable fun q : M × M => pairG Φ q.1 q.2 :=
    (((hΦ.comp measurable_fst).sub (hΦ.comp measurable_snd)).norm.pow_const 2).div_const 2
  have hN : Measurable fun q : M × M => (2 * pairF w μ q.1 q.2 + 2 * pairB θ w q.1 q.2 - pairG Φ q.1 q.2) ^ 2 :=
    (((hF.const_mul 2).add (hB.const_mul 2)).sub hG).pow_const 2
  exact (hF.div_const 2).sub (hN.div ((pc_measD hw hΦ μ).const_mul 8))

private lemma pc_measZ (T : TimeData ν W Ph Ph' ψ V) : Measurable (pairZsq fun k => Ph k - Ph' k) := by
  have e : (pairZsq fun k => Ph k - Ph' k) = fun k => ∑ a, ∑ b, ‖Ph k a b - Ph' k a b‖ ^ 2 := by
    funext k
    simp only [pairZsq, Matrix.sub_apply]
  rw [e]
  exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
    (((T.data.meas_Ph.eval_matrix (i := a) (j := b)).sub
      (T.data'.meas_Ph.eval_matrix (i := a) (j := b))).norm.pow_const 2)

/-- For almost every `K` the positive part of `β(p, p + K)` has a finite integral. -/
private lemma pc_finite {Φ : M → F} {θ μ : ℝ} (hint : Integrable (negE w μ) ν)
    (hD : ∀ᵐ K ∂ν, ∀ᵐ p ∂ν, 0 < pairD w μ Φ p (p + K)) :
    ∀ᵐ K ∂ν, ∫⁻ p, ((pairBeta θ w μ Φ p (p + K) : ℝ) : EReal).toENNReal ∂ν ≠ ⊤ := by
  filter_upwards [hD] with K hK
  have h1 : Integrable (fun p => pairF w μ p (p + K) / 2) ν :=
    ((hint.add (hint.comp_add_right K)).div_const 2).div_const 2
  refine ne_top_of_le_ne_top h1.lintegral_lt_top.ne (lintegral_mono_ae ?_)
  filter_upwards [hK] with p hp
  simp only [EReal.real_coe_toENNReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : 0 ≤ (2 * pairF w μ p (p + K) + 2 * pairB θ w p (p + K) - pairG Φ p (p + K)) ^ 2 /
      (8 * pairD w μ Φ p (p + K)) := div_nonneg (sq_nonneg _) (by linarith)
  unfold pairBeta
  exact sub_le_self _ h2

private lemma pc_zsq_nonneg (N : M → Matrix (Fin 2) (Fin 2) ℂ) (k : M) : 0 ≤ pairZsq N k :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _

private lemma pc_main (hW : Measurable W) (hW0 : ∀ p, 0 ≤ W p) (hw : Measurable w) (hw0 : ∀ p, 0 ≤ w p)
    (hws : ∀ p, w (-p) = w p)
    (hw1 : ∃ C, ∀ p, w p ≤ C * (1 + W p)) (hwd : ∃ C, ∀ p p', w (p - p') ≤ C * ((1 + W p) * (1 + W p')))
    (T : TimeData ν W Ph Ph' ψ V) (Φ : M → F) (hΦ : Measurable Φ) (hΦ1 : ∃ C, ∀ p, ‖Φ p‖ ^ 2 ≤ C * (1 + W p)) (θ μ : ℝ)
    (hμ : 0 < μ) (hint : Integrable (negE w μ) ν) (hD : ∀ᵐ K ∂ν, ∀ᵐ p ∂ν, 0 < pairD w μ Φ p (p + K)) :
    eintegral ν (fun K => (pairZsq (fun k => Ph k - Ph' k) K : EReal) * pairJ ν θ w μ Φ K) ≤
      ((timeQ ν θ w (fun k => Ph k - Ph' k) ψ - μ * n + V * ∫ p, negE w μ p ∂ν : ℝ) : EReal) := by
  have H := time_lower hW hW0 hw hw0 hws hw1 hwd T Φ hΦ hΦ1 (fun _ => 0) measurable_const
    ⟨0, fun p => by simp⟩ θ μ hμ hint
  simp only [add_zero] at H
  obtain ⟨hT, hr⟩ := H
  have hβ : Measurable fun q : M × M => pairBeta θ w μ Φ q.1 q.2 := pc_meas hw hΦ θ μ
  have hA : Measurable fun q : M × M => ((pairBeta θ w μ Φ q.1 q.2 : ℝ) : EReal).toENNReal := by
    simp only [EReal.real_coe_toENNReal]
    exact ENNReal.measurable_ofReal.comp hβ
  have hB : Measurable fun q : M × M => (-((pairBeta θ w μ Φ q.1 q.2 : ℝ) : EReal)).toENNReal := by
    simp only [← EReal.coe_neg, EReal.real_coe_toENNReal]
    exact ENNReal.measurable_ofReal.comp hβ.neg
  have hae : ∀ᵐ q : M × M ∂ν.prod ν, 0 < pairD w μ Φ q.1 q.2 :=
    pc_ae (g := fun q : M × M => pairD w μ Φ q.1 q.2) (pc_measD hw hΦ μ) hD
  have hz0 := pc_zsq_nonneg fun k => Ph k - Ph' k
  have hreal : ∀ q : M × M, 0 < pairD w μ Φ q.1 q.2 →
      pairZsq (fun k => Ph k - Ph' k) (q.2 - q.1) * pairBeta θ w μ Φ q.1 q.2 ≤
        1 / 2 * pairD w μ Φ q.1 q.2 * pairSS ψ q.1 q.2 -
          1 / 2 * (2 * pairF w μ q.1 q.2 + 2 * pairB θ w q.1 q.2 - pairG Φ q.1 q.2) *
            pairSN (fun k => Ph k - Ph' k) ψ q.1 q.2 +
          1 / 2 * pairF w μ q.1 q.2 * pairZsq (fun k => Ph k - Ph' k) (q.2 - q.1) := by
    intro q hq
    obtain ⟨hs, hx⟩ := time_cauchy (fun k => Ph k - Ph' k) ψ q.1 q.2
    unfold pairBeta
    exact pc_real (hz0 _) hs hx hq
  refine pc_tonelli (f := fun p p' => ((pairBeta θ w μ Φ p p' : ℝ) : EReal)) (pc_measZ T) hz0 hA hB
    (pc_finite hint hD) hT ?_ ?_ hr
  · filter_upwards [hae] with q hq
    simp only [EReal.real_coe_toENNReal]
    rw [← ENNReal.ofReal_mul (hz0 _)]
    exact ENNReal.ofReal_le_ofReal (hreal q hq)
  · filter_upwards [hae] with q hq
    simp only [← EReal.coe_neg, EReal.real_coe_toENNReal]
    rw [← ENNReal.ofReal_mul (hz0 _), mul_neg]
    exact ENNReal.ofReal_le_ofReal (neg_le_neg (hreal q hq))

/-- **Theorem 5.3** for the kernels. -/
theorem time_core (hW : Measurable W) (hW0 : ∀ p, 0 ≤ W p) (hw : Measurable w) (hw0 : ∀ p, 0 ≤ w p) (hws : ∀ p, w (-p) = w p)
    (hw1 : ∃ C, ∀ p, w p ≤ C * (1 + W p)) (hwd : ∃ C, ∀ p p', w (p - p') ≤ C * ((1 + W p) * (1 + W p')))
    (T : TimeData ν W Ph Ph' ψ V) (Φ : M → F) (hΦ : Measurable Φ) (hΦ1 : ∃ C, ∀ p, ‖Φ p‖ ^ 2 ≤ C * (1 + W p)) (θ μ : ℝ)
    (hμ : 0 < μ) (hint : Integrable (negE w μ) ν) (hD : ∀ᵐ K ∂ν, ∀ᵐ p ∂ν, 0 < pairD w μ Φ p (p + K)) :
    eintegral ν (fun K => (pairZsq (fun k => Ph k - Ph' k) K : EReal) * pairJ ν θ w μ Φ K) ≤
        ((timeQ ν θ w (fun k => Ph k - Ph' k) ψ - μ * n + V * ∫ p, negE w μ p ∂ν : ℝ) : EReal) ∧
      ((∀ᵐ K ∂ν, 0 ≤ pairJ ν θ w μ Φ K) →
        -(V * ∫ p, negE w μ p ∂ν) ≤ timeQ ν θ w (fun k => Ph k - Ph' k) ψ - μ * n) := by
  have h := pc_main hW hW0 hw hw0 hws hw1 hwd T Φ hΦ hΦ1 θ μ hμ hint hD
  refine ⟨h, fun hJ => ?_⟩
  have hz0 := pc_zsq_nonneg fun k => Ph k - Ph' k
  have h1 : ∫⁻ K, (-((pairZsq (fun k => Ph k - Ph' k) K : EReal) * pairJ ν θ w μ Φ K)).toENNReal ∂ν = 0 := by
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [hJ] with K hK
    exact EReal.toENNReal_of_nonpos (EReal.neg_le_zero.2 (EReal.mul_nonneg (EReal.coe_nonneg.2 (hz0 K)) hK))
  have h2 : (0 : EReal) ≤ eintegral ν (fun K => (pairZsq (fun k => Ph k - Ph' k) K : EReal) * pairJ ν θ w μ Φ K) := by
    have e : eintegral ν (fun K => (pairZsq (fun k => Ph k - Ph' k) K : EReal) * pairJ ν θ w μ Φ K) =
        ((∫⁻ K, ((pairZsq (fun k => Ph k - Ph' k) K : EReal) * pairJ ν θ w μ Φ K).toENNReal ∂ν : ℝ≥0∞) : EReal) -
          ((∫⁻ K, (-((pairZsq (fun k => Ph k - Ph' k) K : EReal) * pairJ ν θ w μ Φ K)).toENNReal ∂ν : ℝ≥0∞) :
            EReal) := rfl
    rw [e, h1, EReal.coe_ennreal_zero, sub_zero]
    exact EReal.coe_ennreal_nonneg _
  have h3 := EReal.coe_nonneg.1 (h2.trans h)
  linarith

end HubbardPlane
