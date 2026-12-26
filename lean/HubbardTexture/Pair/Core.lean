-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Pair.Kernel

/-! # Theorem 5.3 for the kernels -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open MeasureTheory
open scoped ENNReal Matrix ComplexConjugate

variable {M : Type*} [AddCommGroup M] [MeasurableSpace M]
variable [MeasurableAdd₂ M] [MeasurableNeg M] {ν : Measure M} [SigmaFinite ν] [ν.IsAddLeftInvariant] [ν.IsNegInvariant]
  {m n : ℕ} {w : M → ℝ} {Ph : M → Matrix (Fin m) (Fin m) ℂ} {ψ : Fin n → M → Fin m → ℂ} {V : ℝ}

private lemma pcCongr {α : Type*} [MeasurableSpace α] {m : Measure α} {f g : α → ℝ} {a : ℝ}
    (hf : Integrable f m ∧ ∫ x, f x ∂m = a) (h : ∀ x, g x = f x) : Integrable g m ∧ ∫ x, g x ∂m = a := by
  have : g = f := funext h
  rw [this]
  exact hf

private lemma pcAdd {α : Type*} [MeasurableSpace α] {m : Measure α} {f g : α → ℝ} {a b : ℝ}
    (hf : Integrable f m ∧ ∫ x, f x ∂m = a) (hg : Integrable g m ∧ ∫ x, g x ∂m = b) :
    Integrable (fun x => f x + g x) m ∧ ∫ x, (f x + g x) ∂m = a + b :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

private lemma pcMul {α : Type*} [MeasurableSpace α] {m : Measure α} {f : α → ℝ} {a : ℝ} (c : ℝ)
    (hf : Integrable f m ∧ ∫ x, f x ∂m = a) :
    Integrable (fun x => c * f x) m ∧ ∫ x, c * f x ∂m = c * a :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩

private lemma pcSwap {α : Type*} [MeasurableSpace α] {m : Measure α} [SFinite m] {f : α × α → ℝ} {a : ℝ}
    (hf : Integrable f (m.prod m) ∧ ∫ x, f x ∂m.prod m = a) :
    Integrable (fun q : α × α => f (q.2, q.1)) (m.prod m) ∧ ∫ q : α × α, f (q.2, q.1) ∂m.prod m = a :=
  ⟨hf.1.swap, (integral_prod_swap f).trans hf.2⟩

/-- The pointwise inequality, where `z² > 0` is not needed. -/
private lemma pc_real {z x Y U E s : ℝ} (hz : 0 ≤ z) (hY : 0 ≤ Y) (hx : x ^ 2 ≤ Y * z) (hU : 0 ≤ U)
    (h : U = 0 → E = 0) :
    z * (1 / 2 * (s - (U - E) ^ 2 / (4 * U))) ≤ 1 / 2 * (E * x + U * (Y - x) + s * z) := by
  rcases hU.eq_or_lt with h0 | hpos
  · subst h0
    rw [h rfl]
    have h1 : ((0 : ℝ) - 0) ^ 2 / (4 * 0) = 0 := by norm_num
    rw [h1]
    apply le_of_eq
    ring
  · obtain ⟨q, hq⟩ : ∃ q, q = (U - E) ^ 2 / (4 * U) := ⟨_, rfl⟩
    have hq' : q * (4 * U) = (U - E) ^ 2 := by
      rw [hq]
      exact div_mul_cancel₀ _ (by positivity)
    rw [← hq]
    have key : 0 ≤ E * x + U * (Y - x) + z * q := by
      rcases hz.eq_or_lt with hz0 | hzp
      · subst hz0
        have hx0 : x = 0 := by
          have h2 : x ^ 2 ≤ 0 := by linarith
          exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h2 (sq_nonneg x))
        have h3 := mul_nonneg hU hY
        rw [hx0]
        linarith
      · by_contra hneg
        have h4 : 0 < 4 * U * z := by positivity
        have h5 := mul_neg_of_neg_of_pos (not_le.1 hneg) h4
        have h6 : (E * x + U * (Y - x) + z * q) * (4 * U * z) =
            (2 * U * x - z * (U - E)) ^ 2 + 4 * U ^ 2 * (Y * z - x ^ 2) := by
          linear_combination z ^ 2 * hq'
        have h7 : 0 ≤ 4 * U ^ 2 * (Y * z - x ^ 2) := mul_nonneg (by positivity) (by linarith)
        have h8 := sq_nonneg (2 * U * x - z * (U - E))
        linarith
    linarith

private lemma pc_zero {z x Y U E s : ℝ} (hz : z = 0) (hY : 0 ≤ Y) (hx : x ^ 2 ≤ Y * z) (hU : 0 ≤ U) :
    0 ≤ 1 / 2 * (E * x + U * (Y - x) + s * z) := by
  subst hz
  have hx0 : x = 0 := by
    have h2 : x ^ 2 ≤ 0 := by linarith
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h2 (sq_nonneg x))
  have h3 := mul_nonneg hU hY
  rw [hx0]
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
    (hfin : ∀ K, ∫⁻ p, (f p (p + K)).toENNReal ∂ν ≠ ⊤) {T : M × M → ℝ} (hT : Integrable T (ν.prod ν))
    (h1 : ∀ q : M × M, ENNReal.ofReal (z (q.2 - q.1)) * (f q.1 q.2).toENNReal ≤ ENNReal.ofReal (T q))
    (h2 : ∀ q : M × M, ENNReal.ofReal (-T q) ≤ ENNReal.ofReal (z (q.2 - q.1)) * (-f q.1 q.2).toENNReal)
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
  have hpt : ∀ K, ((z K : EReal) * eintegral ν (fun p => f p (p + K))).toENNReal +
        ENNReal.ofReal (z K) * ∫⁻ p, (-f p (p + K)).toENNReal ∂ν =
      (-((z K : EReal) * eintegral ν (fun p => f p (p + K)))).toENNReal +
        ENNReal.ofReal (z K) * ∫⁻ p, (f p (p + K)).toENNReal ∂ν := fun K =>
    pc_pt (a := ∫⁻ p, (f p (p + K)).toENNReal ∂ν) (b := ∫⁻ p, (-f p (p + K)).toENNReal ∂ν) (hz0 K) (hfin K)
  have key : (∫⁻ K, ((z K : EReal) * eintegral ν (fun p => f p (p + K))).toENNReal ∂ν) +
        ∫⁻ K, ENNReal.ofReal (z K) * ∫⁻ p, (-f p (p + K)).toENNReal ∂ν ∂ν =
      (∫⁻ K, (-((z K : EReal) * eintegral ν (fun p => f p (p + K)))).toENNReal ∂ν) +
        ∫⁻ K, ENNReal.ofReal (z K) * ∫⁻ p, (f p (p + K)).toENNReal ∂ν ∂ν :=
    (lintegral_add_right _ hNm).symm.trans ((lintegral_congr hpt).trans (lintegral_add_right _ hPm))
  have hTp : ∫⁻ q, ENNReal.ofReal (T q) ∂ν.prod ν ≠ ⊤ := hT.lintegral_lt_top.ne
  have hTn : ∫⁻ q, ENNReal.ofReal (-T q) ∂ν.prod ν ≠ ⊤ := hT.neg.lintegral_lt_top.ne
  have hPle : ∫⁻ K, ENNReal.ofReal (z K) * ∫⁻ p, (f p (p + K)).toENNReal ∂ν ∂ν ≤
      ∫⁻ q, ENNReal.ofReal (T q) ∂ν.prod ν := hP.le.trans (lintegral_mono fun q => h1 q)
  have hNle : ∫⁻ q, ENNReal.ofReal (-T q) ∂ν.prod ν ≤
      ∫⁻ K, ENNReal.ofReal (z K) * ∫⁻ p, (-f p (p + K)).toENNReal ∂ν ∂ν :=
    (lintegral_mono fun q => h2 q).trans hN.symm.le
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hT] at hr
  have hfinal := pc_final ((add_le_add le_rfl hNle).trans (key.le.trans (add_le_add le_rfl hPle))) hTp hTn hr
  exact hfinal

/-- `∫ ∑_j ‖ψ_j‖² = n`. -/
private lemma pc_rho (D : PairData ν w Ph ψ V) : ∫ p, ∑ j, ∑ a, ‖ψ j p a‖ ^ 2 ∂ν = n := by
  have h1 : ∀ j, ∫ p, ∑ a, ‖ψ j p a‖ ^ 2 ∂ν = 1 := by
    intro j
    have h : ∫ p, star (ψ j p) ⬝ᵥ ψ j p ∂ν = 1 := (D.orthonormal j j).trans (by simp)
    have e : (fun p => star (ψ j p) ⬝ᵥ ψ j p) = fun p => ((∑ a, ‖ψ j p a‖ ^ 2 : ℝ) : ℂ) := by
      funext p
      simp only [dotProduct, Pi.star_apply]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.ofReal_pow]
      exact Complex.conj_mul' (ψ j p a)
    rw [e] at h
    have h2 : ((∫ p, ∑ a, ‖ψ j p a‖ ^ 2 ∂ν : ℝ) : ℂ) = 1 := integral_complex_ofReal.symm.trans h
    exact_mod_cast h2
  have h3 : ∀ j, Integrable (fun p => ∑ a, ‖ψ j p a‖ ^ 2) ν := fun j =>
    Integrable.of_integral_ne_zero (by rw [h1 j]; exact one_ne_zero)
  rw [integral_finsetSum _ fun j _ => h3 j]
  simp [h1]

private lemma pc_x {B : ℝ} (hB : ∀ k a b, ‖Ph k a b‖ ≤ B) (p p' : M) :
    |pairX Ph ψ p p'| ≤ ∑ j, (∑ a, ‖ψ j p' a‖) * (B * ∑ b, ‖ψ j p b‖) := by
  unfold pairX
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [Finset.sum_mul]
  simp only [dotProduct, Pi.star_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul, norm_star]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB _ _ _) (norm_nonneg _)

private lemma pc_Q (hw : Measurable w) (hw0 : ∀ p, 0 ≤ w p)
    (hwd : ∃ C, ∀ p p', w (p - p') ≤ C * (1 + w p) * (1 + w p')) (D : PairData ν w Ph ψ V) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθ1 : θ < 1) (hxm : AEStronglyMeasurable (fun q : M × M => pairX Ph ψ q.1 q.2) (ν.prod ν)) :
    Integrable (fun q : M × M => (w q.1 + w q.2 - θ * w (q.1 - q.2)) * pairX Ph ψ q.1 q.2) (ν.prod ν) := by
  obtain ⟨C, hC⟩ := hwd
  obtain ⟨B, hB⟩ := D.bound_Ph
  have hdom : Integrable (fun q : M × M => ∑ j, ((1 + C) * B) *
      (((1 + w q.1) * ∑ a, ‖ψ j q.1 a‖) * ((1 + w q.2) * ∑ a, ‖ψ j q.2 a‖))) (ν.prod ν) :=
    integrable_finsetSum _ fun j _ => ((D.decay j).1.mul_prod (D.decay j).1).const_mul _
  have hwm : Measurable fun q : M × M => w q.1 + w q.2 - θ * w (q.1 - q.2) :=
    ((hw.comp measurable_fst).add (hw.comp measurable_snd)).sub
      ((hw.comp (measurable_fst.sub measurable_snd)).const_mul θ)
  refine hdom.mono' (hwm.aestronglyMeasurable.mul hxm) (Filter.Eventually.of_forall fun q => ?_)
  have h1 := hw0 q.1
  have h2 := hw0 q.2
  have h3 := hw0 (q.1 - q.2)
  have h4 := hC q.1 q.2
  have h5 := mul_nonneg h1 h2
  have h6 : θ * w (q.1 - q.2) ≤ w (q.1 - q.2) := mul_le_of_le_one_left h3 hθ1.le
  have h7 := mul_nonneg hθ h3
  have ha : |w q.1 + w q.2 - θ * w (q.1 - q.2)| ≤ (1 + C) * ((1 + w q.1) * (1 + w q.2)) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  simp only [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul ha (pc_x hB q.1 q.2) (abs_nonneg _) ((abs_nonneg _).trans ha)).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma pc_zsq_neg (D : PairData ν w Ph ψ V) (k : M) : pairZsq Ph (-k) = pairZsq Ph k := by
  unfold pairZsq
  rw [D.herm k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.conjTranspose_apply, norm_star]

private lemma pc_conv {f g : M → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun q : M × M => f q.1 * g (q.2 - q.1)) (ν.prod ν) ∧
      ∫ q : M × M, f q.1 * g (q.2 - q.1) ∂ν.prod ν = (∫ p, f p ∂ν) * ∫ p, g p ∂ν := by
  have hS := measurePreserving_prod_neg_add ν ν
  have h1 : Integrable (fun q : M × M => f q.1 * g q.2) (ν.prod ν) := hf.mul_prod hg
  have h2 : (fun q : M × M => f q.1 * g (q.2 - q.1)) =
      (fun q : M × M => f q.1 * g q.2) ∘ fun q : M × M => (q.1, -q.1 + q.2) := by
    funext q
    simp only [Function.comp, sub_eq_neg_add]
  rw [h2]
  refine ⟨hS.integrable_comp_of_integrable h1, ?_⟩
  rw [← integral_prod_mul f g]
  have h3 := integral_map (μ := ν.prod ν) hS.measurable.aemeasurable
    (f := fun q : M × M => f q.1 * g q.2) (by rw [hS.map_eq]; exact h1.aestronglyMeasurable)
  rw [hS.map_eq] at h3
  exact h3.symm

/-- Steps (1) to (3). -/
private lemma pc_int {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] (hw : Measurable w) (hw0 : ∀ p, 0 ≤ w p)
    (hwd : ∃ C, ∀ p p', w (p - p') ≤ C * (1 + w p) * (1 + w p')) (D : PairData ν w Ph ψ V)
    (Φ : M → F) (hΦ : Measurable Φ) (hΦ' : ∃ C, ∀ p, ‖Φ p‖ ^ 2 ≤ C * (1 + w p)) {θ μ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hμ : 0 < μ) (hint : Integrable (negE w μ) ν) :
    Integrable (fun q : M × M => 1 / 2 * (pairE θ w μ q.1 q.2 * pairX Ph ψ q.1 q.2 +
      pairU w μ Φ q.1 q.2 * (pairYsq ψ q.1 q.2 - pairX Ph ψ q.1 q.2) +
      (negE w μ q.1 + negE w μ q.2) * pairZsq Ph (q.2 - q.1))) (ν.prod ν) ∧
    ∫ q : M × M, 1 / 2 * (pairE θ w μ q.1 q.2 * pairX Ph ψ q.1 q.2 +
      pairU w μ Φ q.1 q.2 * (pairYsq ψ q.1 q.2 - pairX Ph ψ q.1 q.2) +
      (negE w μ q.1 + negE w μ q.2) * pairZsq Ph (q.2 - q.1)) ∂ν.prod ν ≤
      pairQ ν θ w Ph ψ - μ * n + V * ∫ p, negE w μ p ∂ν := by
  have hub : ∃ C, ∀ p, |(|w p - μ| - ‖Φ p‖ ^ 2)| ≤ C * (1 + w p) := by
    obtain ⟨C, hC⟩ := hΦ'
    refine ⟨1 + μ + C, fun p => ?_⟩
    have h1 := hw0 p
    have h2 := hC p
    have h3 : |w p - μ| ≤ w p + μ := abs_le.2 ⟨by linarith, by linarith⟩
    have h4 := abs_nonneg (w p - μ)
    have h5 := mul_nonneg hμ.le h1
    have h6 := sq_nonneg ‖Φ p‖
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hum : Measurable fun p => |w p - μ| - ‖Φ p‖ ^ 2 := (hw.sub_const μ).abs.sub (hΦ.norm.pow_const 2)
  obtain ⟨a1, a2, a3, a4⟩ := lemma_5_1_a hw hw0 D (fun p => |w p - μ| - ‖Φ p‖ ^ 2) hum hub
  obtain ⟨c1, -, c3, -⟩ := lemma_5_1_a hw hw0 D (fun _ => μ) measurable_const
    ⟨μ, fun p => by rw [abs_of_pos hμ]; exact le_mul_of_one_le_right hμ.le (by linarith [hw0 p])⟩
  obtain ⟨b1, b2⟩ := lemma_5_1_b hw hw0 D Φ hΦ hΦ'
  have c4 : ∫ z : M × M, μ * pairX Ph ψ z.1 z.2 ∂ν.prod ν = μ * n := by
    refine c3.trans ?_
    show ∫ p, μ * ∑ j, ∑ a, ‖ψ j p a‖ ^ 2 ∂ν = μ * n
    rw [integral_const_mul, pc_rho D]
  have hxm : AEStronglyMeasurable (fun q : M × M => pairX Ph ψ q.1 q.2) (ν.prod ν) := by
    have h := (c1.const_mul μ⁻¹).aestronglyMeasurable
    refine h.congr (Filter.Eventually.of_forall fun q => ?_)
    exact inv_mul_cancel_left₀ hμ.ne' _
  have hQ : Integrable (fun q : M × M => (w q.1 + w q.2 - θ * w (q.1 - q.2)) * pairX Ph ψ q.1 q.2) (ν.prod ν) ∧
      ∫ q : M × M, (w q.1 + w q.2 - θ * w (q.1 - q.2)) * pairX Ph ψ q.1 q.2 ∂ν.prod ν = 2 * pairQ ν θ w Ph ψ :=
    ⟨pc_Q hw hw0 hwd D hθ hθ1 hxm, by unfold pairQ; ring⟩
  have hn := pc_conv hint D.plancherel.1
  rw [D.plancherel.2] at hn
  have hX := And.intro a1 a3
  have hY := And.intro a2 a4
  have H := pcMul (1 / 2) (pcAdd (pcAdd (pcAdd (pcAdd (pcAdd (pcAdd (pcAdd (pcAdd hQ (pcMul (-2) ⟨c1, c4⟩)) hY)
    (pcMul (-1) hX)) (pcSwap hY)) (pcMul (-1) (pcSwap hX))) (pcMul (-2) ⟨b1, rfl⟩)) hn) (pcSwap hn))
  have H' := pcCongr (g := fun q : M × M => 1 / 2 * (pairE θ w μ q.1 q.2 * pairX Ph ψ q.1 q.2 +
      pairU w μ Φ q.1 q.2 * (pairYsq ψ q.1 q.2 - pairX Ph ψ q.1 q.2) +
      (negE w μ q.1 + negE w μ q.2) * pairZsq Ph (q.2 - q.1))) H (by
    intro q
    have e1 := (pair_symm D q.2 q.1).1
    have e2 := (pair_symm D q.2 q.1).2
    have e3 : pairZsq Ph (q.1 - q.2) = pairZsq Ph (q.2 - q.1) := by
      rw [← neg_sub q.2 q.1, pc_zsq_neg D]
    have e4 := norm_sub_sq_real (Φ q.1) (Φ q.2)
    simp only [e1, e2, e3, pairE, pairU, e4]
    ring)
  refine ⟨H'.1, H'.2.le.trans ?_⟩
  linarith

section Beta

variable {F : Type*} [NormedAddCommGroup F]

private lemma pc_bot {θ μ : ℝ} {Φ : M → F} {p p' : M} (h : pairU w μ Φ p p' = 0 ∧ pairE θ w μ p p' ≠ 0) :
    ((1 / 2 : ℝ) : EReal) * pairBetaE θ w μ Φ p p' = ⊥ := by
  unfold pairBetaE
  rw [ite_eq_left h]
  exact EReal.coe_mul_bot_of_pos (by norm_num)

private lemma pc_fin {θ μ : ℝ} {Φ : M → F} {p p' : M} (h : ¬(pairU w μ Φ p p' = 0 ∧ pairE θ w μ p p' ≠ 0)) :
    ((1 / 2 : ℝ) : EReal) * pairBetaE θ w μ Φ p p' = ((1 / 2 * pairBeta θ w μ Φ p p' : ℝ) : EReal) := by
  unfold pairBetaE
  rw [ite_eq_right h, EReal.coe_mul]

variable [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]

private lemma pc_meas (hw : Measurable w) {Φ : M → F} (hΦ : Measurable Φ) (θ μ : ℝ) :
    Measurable (fun q : M × M => (((1 / 2 : ℝ) : EReal) * pairBetaE θ w μ Φ q.1 q.2).toENNReal) ∧
    Measurable (fun q : M × M => (-(((1 / 2 : ℝ) : EReal) * pairBetaE θ w μ Φ q.1 q.2)).toENNReal) := by
  classical
  have h1 : Measurable fun q : M × M => w q.1 := hw.comp measurable_fst
  have h2 : Measurable fun q : M × M => w q.2 := hw.comp measurable_snd
  have h3 : Measurable fun q : M × M => w (q.1 - q.2) := hw.comp (measurable_fst.sub measurable_snd)
  have hU : Measurable fun q : M × M => pairU w μ Φ q.1 q.2 :=
    ((h1.sub_const μ).abs.add (h2.sub_const μ).abs).sub
      (((hΦ.comp measurable_fst).sub (hΦ.comp measurable_snd)).norm.pow_const 2)
  have hE : Measurable fun q : M × M => pairE θ w μ q.1 q.2 :=
    ((h1.sub_const μ).add (h2.sub_const μ)).sub (h3.const_mul θ)
  have hβ : Measurable fun q : M × M => 1 / 2 * pairBeta θ w μ Φ q.1 q.2 :=
    ((((measurable_const (a := (0 : ℝ))).max (h1.const_sub μ)).add
      ((measurable_const (a := (0 : ℝ))).max (h2.const_sub μ))).sub
      (((hU.sub hE).pow_const 2).div (hU.const_mul 4))).const_mul (1 / 2)
  have hs : MeasurableSet {q : M × M | pairU w μ Φ q.1 q.2 = 0 ∧ pairE θ w μ q.1 q.2 ≠ 0} :=
    (hU (measurableSet_singleton 0)).inter (hE (measurableSet_singleton 0).compl)
  constructor
  · have e : (fun q : M × M => (((1 / 2 : ℝ) : EReal) * pairBetaE θ w μ Φ q.1 q.2).toENNReal) =
        fun q : M × M => if pairU w μ Φ q.1 q.2 = 0 ∧ pairE θ w μ q.1 q.2 ≠ 0 then 0 else
          ENNReal.ofReal (1 / 2 * pairBeta θ w μ Φ q.1 q.2) := by
      funext q
      by_cases h : pairU w μ Φ q.1 q.2 = 0 ∧ pairE θ w μ q.1 q.2 ≠ 0
      · rw [ite_eq_left h, pc_bot h, EReal.toENNReal_bot]
      · rw [ite_eq_right h, pc_fin h, EReal.real_coe_toENNReal]
    rw [e]
    exact Measurable.ite hs measurable_const (ENNReal.measurable_ofReal.comp hβ)
  · have e : (fun q : M × M => (-(((1 / 2 : ℝ) : EReal) * pairBetaE θ w μ Φ q.1 q.2)).toENNReal) =
        fun q : M × M => if pairU w μ Φ q.1 q.2 = 0 ∧ pairE θ w μ q.1 q.2 ≠ 0 then ⊤ else
          ENNReal.ofReal (-(1 / 2 * pairBeta θ w μ Φ q.1 q.2)) := by
      funext q
      by_cases h : pairU w μ Φ q.1 q.2 = 0 ∧ pairE θ w μ q.1 q.2 ≠ 0
      · rw [ite_eq_left h, pc_bot h, EReal.neg_bot, EReal.toENNReal_top]
      · rw [ite_eq_right h, pc_fin h, ← EReal.coe_neg, EReal.real_coe_toENNReal]
    rw [e]
    exact Measurable.ite hs measurable_const (ENNReal.measurable_ofReal.comp hβ.neg)

end Beta

/-- **Theorem 5.3** for the kernels. -/
theorem pair_core {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] (hw : Measurable w) (hw0 : ∀ p, 0 ≤ w p)
    (hws : ∀ p, w (-p) = w p) (hwd : ∃ C, ∀ p p', w (p - p') ≤ C * (1 + w p) * (1 + w p')) (D : PairData ν w Ph ψ V)
    (Φ : M → F) (hΦ : Measurable Φ) (hΦ' : ∃ C, ∀ p, ‖Φ p‖ ^ 2 ≤ C * (1 + w p)) {θ μ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hμ : 0 < μ) (hint : Integrable (negE w μ) ν) (hU : ∀ p p', 0 ≤ pairU w μ Φ p p') :
    eintegral ν (fun K => (pairZsq Ph K : EReal) * pairJ ν θ w μ Φ K) ≤
      ((pairQ ν θ w Ph ψ - μ * n + V * ∫ p, negE w μ p ∂ν : ℝ) : EReal) := by
  have hzm : Measurable (pairZsq Ph) :=
    Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
      ((D.meas_Ph.eval_matrix (i := a) (j := b)).norm.pow_const 2)
  have hz0 : ∀ k, 0 ≤ pairZsq Ph k := fun k =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  obtain ⟨hT, hr⟩ := pc_int hw hw0 hwd D Φ hΦ hΦ' hθ hθ1 hμ hint
  obtain ⟨hA, hB⟩ := pc_meas hw hΦ θ μ
  have hor : ∀ {p p' : M}, ¬(pairU w μ Φ p p' = 0 ∧ pairE θ w μ p p' ≠ 0) →
      pairU w μ Φ p p' = 0 → pairE θ w μ p p' = 0 := fun h h0 => by
    by_contra hne
    exact h ⟨h0, hne⟩
  refine pc_tonelli (f := fun p p' => ((1 / 2 : ℝ) : EReal) * pairBetaE θ w μ Φ p p') hzm hz0 hA hB ?_ hT ?_ ?_ hr
  · intro K
    have h1 : Integrable (fun p => 1 / 2 * (negE w μ p + negE w μ (p + K))) ν :=
      (hint.add (hint.comp_add_right K)).const_mul (1 / 2)
    refine ne_top_of_le_ne_top h1.lintegral_lt_top.ne (lintegral_mono fun p => ?_)
    by_cases h : pairU w μ Φ p (p + K) = 0 ∧ pairE θ w μ p (p + K) ≠ 0
    · simp only [pc_bot h, EReal.toENNReal_bot]
      simp
    · simp only [pc_fin h, EReal.real_coe_toENNReal]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : 0 ≤ (pairU w μ Φ p (p + K) - pairE θ w μ p (p + K)) ^ 2 / (4 * pairU w μ Φ p (p + K)) :=
        div_nonneg (sq_nonneg _) (by linarith [hU p (p + K)])
      unfold pairBeta
      linarith
  · intro q
    obtain ⟨hY, hx⟩ := pair_cauchy (Ph := Ph) (ψ := ψ) q.1 q.2
    by_cases h : pairU w μ Φ q.1 q.2 = 0 ∧ pairE θ w μ q.1 q.2 ≠ 0
    · simp only [pc_bot h, EReal.toENNReal_bot, mul_zero]
      simp
    · simp only [pc_fin h, EReal.real_coe_toENNReal]
      rw [← ENNReal.ofReal_mul (hz0 _)]
      exact ENNReal.ofReal_le_ofReal (pc_real (hz0 _) hY hx (hU _ _) (hor h))
  · intro q
    obtain ⟨hY, hx⟩ := pair_cauchy (Ph := Ph) (ψ := ψ) q.1 q.2
    by_cases h : pairU w μ Φ q.1 q.2 = 0 ∧ pairE θ w μ q.1 q.2 ≠ 0
    · simp only [pc_bot h, EReal.neg_bot, EReal.toENNReal_top]
      rcases (hz0 (q.2 - q.1)).eq_or_lt with h0 | h0
      · refine (ENNReal.ofReal_of_nonpos (neg_nonpos.2 (pc_zero h0.symm hY hx (hU _ _)))).le.trans ?_
        simp
      · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 h0).ne']
        exact le_top
    · simp only [pc_fin h, ← EReal.coe_neg, EReal.real_coe_toENNReal]
      rw [← ENNReal.ofReal_mul (hz0 _), mul_neg]
      exact ENNReal.ofReal_le_ofReal (neg_le_neg (pc_real (hz0 _) hY hx (hU _ _) (hor h)))

/-- **Theorem 5.3**, the last sentence: if `Ξ(K) ≥ 0` for almost all `K`, then `𝒬_θ(Γ) - μ Tr Γ ≥ -vol(P) ∫ (w - μ)_-`. -/
theorem pair_core_nonneg {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] (hw : Measurable w) (hw0 : ∀ p, 0 ≤ w p)
    (hws : ∀ p, w (-p) = w p) (hwd : ∃ C, ∀ p p', w (p - p') ≤ C * (1 + w p) * (1 + w p')) (D : PairData ν w Ph ψ V)
    (Φ : M → F) (hΦ : Measurable Φ) (hΦ' : ∃ C, ∀ p, ‖Φ p‖ ^ 2 ≤ C * (1 + w p)) {θ μ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hμ : 0 < μ) (hint : Integrable (negE w μ) ν) (hU : ∀ p p', 0 ≤ pairU w μ Φ p p')
    (hJ : ∀ᵐ K ∂ν, 0 ≤ pairJ ν θ w μ Φ K) :
    -(V * ∫ p, negE w μ p ∂ν) ≤ pairQ ν θ w Ph ψ - μ * n := by
  have h := pair_core hw hw0 hws hwd D Φ hΦ hΦ' hθ hθ1 hμ hint hU
  have hz0 : ∀ k, 0 ≤ pairZsq Ph k := fun k =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have h1 : ∫⁻ K, (-((pairZsq Ph K : EReal) * pairJ ν θ w μ Φ K)).toENNReal ∂ν = 0 := by
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [hJ] with K hK
    exact EReal.toENNReal_of_nonpos (EReal.neg_le_zero.2 (EReal.mul_nonneg (EReal.coe_nonneg.2 (hz0 K)) hK))
  have h2 : (0 : EReal) ≤ eintegral ν (fun K => (pairZsq Ph K : EReal) * pairJ ν θ w μ Φ K) := by
    have e : eintegral ν (fun K => (pairZsq Ph K : EReal) * pairJ ν θ w μ Φ K) =
        ((∫⁻ K, ((pairZsq Ph K : EReal) * pairJ ν θ w μ Φ K).toENNReal ∂ν : ℝ≥0∞) : EReal) -
          ((∫⁻ K, (-((pairZsq Ph K : EReal) * pairJ ν θ w μ Φ K)).toENNReal ∂ν : ℝ≥0∞) : EReal) := rfl
    rw [e, h1, EReal.coe_ennreal_zero, sub_zero]
    exact EReal.coe_ennreal_nonneg _
  have h3 := EReal.coe_nonneg.1 (h2.trans h)
  linarith

end HubbardTexture
