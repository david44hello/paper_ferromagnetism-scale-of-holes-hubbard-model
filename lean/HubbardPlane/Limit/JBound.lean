-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Limit.Pointwise
public import HubbardPlane.Limit.RhoInt

/-! # The lower bound for `J(K)` on the torus -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardTexture (TorMom)

open MeasureTheory

variable {ι : Type} [Fintype ι]
variable {μ R S δ ε : ℝ} {q : TorMom 2 → EuclideanSpace ℝ ι} {j : Mom 2 →ₗᵢ[ℝ] EuclideanSpace ℝ ι}

/-- For `K = 0` both points are equal, `b = G = 0`, and either `F = 0` or `D = F`. -/
theorem beta0_zero (p : Mom 2) : beta0 theta0 0 p = 0 := by
  have hG : pairG (Phi0 theta0) p p = 0 := by simp [pairG]
  have hB : pairB theta0 wSq p p = 0 := by simp [pairB, wSq]
  rw [beta0, add_zero, pairBeta, hG, hB]
  by_cases hp : 1 ≤ ‖p‖
  · have h1 : negE wSq 1 p = 0 := max_eq_left (by unfold wSq; nlinarith)
    rw [pairF, h1]; norm_num
  · have hp1 := not_le.1 hp
    have h0 : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
    have hF : pairF wSq 1 p p = 1 - ‖p‖ ^ 2 := by rw [pairF, negE, wSq, max_eq_right h0.le]; ring
    have hD : pairD wSq 1 (Phi0 theta0) p p = 1 - ‖p‖ ^ 2 := by
      have hΦ : Phi0 theta0 p = 0 := by rw [Phi0_rho, rho_in hp, sub_self, smul_zero]
      rw [pairD, hΦ, wSq, abs_of_neg (by linarith), norm_zero, inner_zero_left]; ring
    rw [hF, hD]
    have := h0.ne'
    field_simp
    ring

/-- Proposition 5.6 in the form that we use. -/
theorem beta0_facts (K : Mom 2) : Integrable (beta0 theta0 K) (momMeasure 2) ∧ 0 ≤ ∫ p, beta0 theta0 K p ∂momMeasure 2 := by
  by_cases hK : K = 0
  · have : beta0 theta0 K = fun _ => 0 := by rw [hK]; exact funext beta0_zero
    rw [this]; simp
  · obtain ⟨h1, h2⟩ := prop_5_6 K hK
    refine ⟨h1, ?_⟩
    have hK' : 0 < ‖K‖ := norm_pos_iff.2 hK
    have h3 : 0 ≤ Hfun theta0 K := le_trans (by positivity) h2
    rw [Hfun, J0] at h3
    by_contra hneg
    push Not at hneg
    have : (8 * ∫ p, beta0 theta0 K p ∂momMeasure 2) / (1 / (4 * Real.pi) * ‖K‖ ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by have := Real.pi_pos; positivity)
    linarith

/-- `β₀ ≤ 0` if both points are outside of the unit disk. -/
theorem beta0_nonpos (K x : Mom 2) (h : 1 ≤ ‖x‖) (h' : 1 ≤ ‖x + K‖) : beta0 theta0 K x ≤ 0 := by
  have h1 : negE wSq 1 x = 0 := max_eq_left (by unfold wSq; nlinarith)
  have h2 : negE wSq 1 (x + K) = 0 := max_eq_left (by unfold wSq; nlinarith)
  have h3 : 0 ≤ pairD wSq 1 (Phi0 theta0) x (x + K) := le_trans (by positivity) (lemma_5_5.2 x (x + K))
  have hF : pairF wSq 1 x (x + K) = 0 := by rw [pairF, h1, h2]; norm_num
  rw [beta0, pairBeta, hF]
  have := div_nonneg (sq_nonneg (2 * 0 + 2 * pairB theta0 wSq x (x + K) - pairG (Phi0 theta0) x (x + K)))
    (by linarith : (0 : ℝ) ≤ 8 * pairD wSq 1 (Phi0 theta0) x (x + K))
  linarith

theorem ballInd_eq (R : ℝ) : ballInd R = (Metric.closedBall (0 : Mom 2) R).indicator fun _ => (1 : ℝ) := by
  ext x
  by_cases h : ‖x‖ ≤ R
  · rw [ballInd, ite_eq_left h, Set.indicator_of_mem (mem_closedBall_zero_iff.2 h)]
  · rw [ballInd, ite_eq_right h, Set.indicator_of_notMem (mt mem_closedBall_zero_iff.1 h)]

theorem rhoIn_eq (R : ℝ) : rhoIn R = (Metric.closedBall (0 : Mom 2) R).indicator fun x => ‖rho x‖ ^ 2 := by
  ext x
  by_cases h : ‖x‖ ≤ R
  · rw [rhoIn, ite_eq_left h, Set.indicator_of_mem (mem_closedBall_zero_iff.2 h)]
  · rw [rhoIn, ite_eq_right h, Set.indicator_of_notMem (mt mem_closedBall_zero_iff.1 h)]

theorem rhoOut_eq (R : ℝ) : rhoOut R = (Metric.closedBall (0 : Mom 2) R)ᶜ.indicator fun x => ‖rho x‖ ^ 2 := by
  ext x
  by_cases h : ‖x‖ ≤ R
  · simp [rhoOut, h]
  · simp [rhoOut, h]

theorem betaIn_eq (R : ℝ) (K : Mom 2) :
    betaIn R K = (Metric.closedBall (0 : Mom 2) R ∪ Metric.closedBall (-K) R).indicator (beta0 theta0 K) := by
  ext x
  have hm : x ∈ Metric.closedBall (0 : Mom 2) R ∪ Metric.closedBall (-K) R ↔ ‖x‖ ≤ R ∨ ‖x + K‖ ≤ R := by
    rw [Set.mem_union, mem_closedBall_zero_iff, mem_closedBall_iff_norm, sub_neg_eq_add]
  by_cases h : ‖x‖ ≤ R ∨ ‖x + K‖ ≤ R
  · rw [betaIn, ite_eq_left h, Set.indicator_of_mem (hm.2 h)]
  · rw [betaIn, ite_eq_right h, Set.indicator_of_notMem (mt hm.1 h)]

theorem integrable_ballInd (R : ℝ) : Integrable (ballInd R) (momMeasure 2) := by
  rw [ballInd_eq, integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
  exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne

theorem integrable_rhoIn (R : ℝ) : Integrable (rhoIn R) (momMeasure 2) := by
  rw [rhoIn_eq]; exact integrable_rho_sq.indicator Metric.isClosed_closedBall.measurableSet

theorem integrable_rhoOut (R : ℝ) : Integrable (rhoOut R) (momMeasure 2) := by
  rw [rhoOut_eq]; exact integrable_rho_sq.indicator Metric.isClosed_closedBall.measurableSet.compl

theorem integrable_betaIn (R : ℝ) (K : Mom 2) : Integrable (betaIn R K) (momMeasure 2) := by
  rw [betaIn_eq]
  exact (beta0_facts K).1.indicator
    (Metric.isClosed_closedBall.measurableSet.union Metric.isClosed_closedBall.measurableSet)

/-- The volume of the ball of radius `R`. -/
def ballVol (R : ℝ) : ℝ := ∫ x, ballInd R x ∂momMeasure 2

/-- The tail of the integral of `|ρ|²`. -/
def rhoTail (R : ℝ) : ℝ := ∫ x, rhoOut R x ∂momMeasure 2

theorem ballVol_nonneg (R : ℝ) : 0 ≤ ballVol R := integral_nonneg (ballInd_nonneg R)

theorem rhoTail_nonneg (R : ℝ) : 0 ≤ rhoTail R := integral_nonneg (rhoOut_nonneg R)

theorem PairSetup.pi_div (H : PairSetup μ R S δ ε q j) : R < Real.pi / Real.sqrt μ := by
  linarith [H.box, H.hS, H.hR]

theorem integral_ballInd_tx (H : PairSetup μ R S δ ε q j) :
    ∫ t : TorMom 2, ballInd R (tx μ t) = μ * ballVol R := by
  refine integral_tx H.hμ (integrable_ballInd R).aestronglyMeasurable fun x hx => ite_eq_right fun h => hx ?_
  exact mem_boxS_of_norm_lt (h.trans_lt H.pi_div)

theorem integral_neg_tx (H : PairSetup μ R S δ ε q j) :
    ∫ t : TorMom 2, max 0 (1 - ‖tx μ t‖ ^ 2) = μ * L12 := by
  rw [← integral_negPart]
  refine integral_tx (g := fun x : Mom 2 => max 0 (1 - ‖x‖ ^ 2)) H.hμ integrable_negPart.aestronglyMeasurable fun x hx => ?_
  have h : ¬ ‖x‖ ≤ R := fun h => hx (mem_boxS_of_norm_lt (h.trans_lt H.pi_div))
  have := H.hR
  have := not_le.1 h
  exact max_eq_left (by nlinarith)

theorem integral_betaIn_tx (H : PairSetup μ R S δ ε q j) {K : Mom 2} (hK : ‖K‖ ≤ S) :
    0 ≤ ∫ t : TorMom 2, betaIn R K (tx μ t) := by
  have h0 : ∀ x, x ∉ boxS μ → betaIn R K x = 0 := by
    refine fun x hx => ite_eq_right fun h => hx (mem_boxS_of_norm_lt ?_)
    refine lt_of_le_of_lt ?_ H.box
    rcases h with h | h
    · linarith [norm_nonneg K]
    · have : x = x + K - K := by abel
      rw [this]
      exact (norm_sub_le _ _).trans (by linarith)
  rw [integral_tx H.hμ (integrable_betaIn R K).aestronglyMeasurable h0]
  have hμ := H.hμ
  refine mul_nonneg (by positivity) ((beta0_facts K).2.trans ?_)
  refine integral_mono (beta0_facts K).1 (integrable_betaIn R K) fun x => ?_
  by_cases h : ‖x‖ ≤ R ∨ ‖x + K‖ ≤ R
  · rw [betaIn, ite_eq_left h]
  · rw [betaIn, ite_eq_right h]
    push Not at h
    exact beta0_nonpos K x (by linarith [H.hR, h.1]) (by linarith [H.hR, h.2])

/-- The defect of the lower bound. -/
def defect (R δ ε : ℝ) : ℝ := (δ + 2 * ε) * ballVol R + 2 * rhoTail R

theorem defect_nonneg {R δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) : 0 ≤ defect R δ ε := by
  have := ballVol_nonneg R
  have := rhoTail_nonneg R
  unfold defect; positivity

theorem J_moderate (H : PairSetup μ R S δ ε q j) {k : TorMom 2} (hk : ‖tx μ k‖ ≤ S)
    (hI : Integrable fun t => tB μ R δ q j t (t + k)) :
    -(μ * defect R δ ε) ≤ ∫ t, tB μ R δ q j t (t + k) := by
  have hμ := H.hμ
  have hε := H.hε
  have hδ := H.hδ
  have i1 := integrable_tx hμ (integrable_betaIn R (tx μ k))
  have i2 := integrable_tx hμ (integrable_ballInd R)
  have i3 := integrable_tx hμ (integrable_rhoOut R)
  have i2' := integrable_tx_add i2 k
  have i3' := integrable_tx_add i3 k
  have iA : Integrable fun t : TorMom 2 => (δ / 2 + ε) * (ballInd R (tx μ t) + ballInd R (tx μ (t + k))) :=
    (i2.add i2').const_mul (δ / 2 + ε)
  have iB : Integrable fun t : TorMom 2 => rhoOut R (tx μ t) + rhoOut R (tx μ (t + k)) := i3.add i3'
  have iC : Integrable fun t : TorMom 2 =>
      betaIn R (tx μ k) (tx μ t) - (δ / 2 + ε) * (ballInd R (tx μ t) + ballInd R (tx μ (t + k))) := i1.sub iA
  have hmono := integral_mono_ae (iC.sub iB) hI
    ((ae_norm_tx_ne_one hμ).mono fun t ht => H.moderate hk t ht)
  have e : ∫ t : TorMom 2, betaIn R (tx μ k) (tx μ t) - (δ / 2 + ε) * (ballInd R (tx μ t) + ballInd R (tx μ (t + k))) -
      (rhoOut R (tx μ t) + rhoOut R (tx μ (t + k))) =
      (∫ t : TorMom 2, betaIn R (tx μ k) (tx μ t)) - (δ / 2 + ε) * (2 * ∫ t : TorMom 2, ballInd R (tx μ t)) -
        2 * ∫ t : TorMom 2, rhoOut R (tx μ t) := by
    rw [integral_sub iC iB, integral_sub i1 iA, integral_const_mul,
      integral_add i2 i2', integral_add i3 i3', integral_tx_add k fun t => ballInd R (tx μ t),
      integral_tx_add k fun t => rhoOut R (tx μ t)]
    ring
  have hmono' := e.symm.trans_le hmono
  have b1 := integral_betaIn_tx H hk
  have b3 := integral_tx_le hμ (integrable_rhoOut R) (rhoOut_nonneg R)
  rw [integral_ballInd_tx H] at hmono'
  have b4 : 0 ≤ μ * ballVol R := mul_nonneg (by positivity) (ballVol_nonneg R)
  have b5 : 0 ≤ ε * (μ * ballVol R) := mul_nonneg hε.le b4
  unfold defect
  unfold rhoTail
  linarith

theorem J_large (H : PairSetup μ R S δ ε q j) {k : TorMom 2} (hk : S < ‖tx μ k‖)
    (hI : Integrable fun t => tB μ R δ q j t (t + k)) :
    -(μ * defect R δ ε) ≤ ∫ t, tB μ R δ q j t (t + k) := by
  have hμ := H.hμ
  have hε := H.hε
  have hδ := H.hδ
  have i1 := integrable_tx hμ integrable_negPart
  have i2 := integrable_tx hμ (integrable_ballInd R)
  have i3 := integrable_tx hμ (integrable_rhoOut R)
  have i4 := integrable_tx hμ (integrable_rhoIn R)
  set κ : ℝ := theta0 ^ 2 / (16 * (1 - theta0)) with hκdef
  have iN : Integrable fun t : TorMom 2 => max 0 (1 - ‖tx μ t‖ ^ 2) / 4 := i1.div_const 4
  have iA : Integrable fun t : TorMom 2 => κ * rhoIn R (tx μ t) := i4.const_mul _
  have iB : Integrable fun t : TorMom 2 => ε * ballInd R (tx μ t) := i2.const_mul _
  have iD : Integrable fun t : TorMom 2 => max 0 (1 - ‖tx μ t‖ ^ 2) / 4 - κ * rhoIn R (tx μ t) := iN.sub iA
  have iE : Integrable fun t : TorMom 2 => max 0 (1 - ‖tx μ t‖ ^ 2) / 4 - κ * rhoIn R (tx μ t) - ε * ballInd R (tx μ t) :=
    iD.sub iB
  have iL : Integrable fun t : TorMom 2 => largeVal R ε (tx μ t) := iE.sub i3
  have e : ∫ t : TorMom 2, largeVal R ε (tx μ t) = (∫ t : TorMom 2, max 0 (1 - ‖tx μ t‖ ^ 2)) / 4 -
      κ * (∫ t : TorMom 2, rhoIn R (tx μ t)) - ε * (∫ t : TorMom 2, ballInd R (tx μ t)) -
      ∫ t : TorMom 2, rhoOut R (tx μ t) := by
    unfold largeVal
    rw [integral_sub iE i3, integral_sub iD iB, integral_sub iN iA, integral_const_mul, integral_const_mul, integral_div]
  have hmono := integral_mono (iL.add (integrable_tx_add iL k)) hI fun t => H.large_K hk t
  have hmono' : 2 * ∫ t : TorMom 2, largeVal R ε (tx μ t) ≤ ∫ t, tB μ R δ q j t (t + k) := by
    refine le_trans (le_of_eq ?_) hmono
    rw [integral_add' iL (integrable_tx_add iL k), integral_tx_add k fun t => largeVal R ε (tx μ t)]
    ring
  rw [e, integral_neg_tx H, integral_ballInd_tx H] at hmono'
  have b3 := integral_tx_le hμ (integrable_rhoOut R) (rhoOut_nonneg R)
  have b4 := integral_tx_le hμ (integrable_rhoIn R) (rhoIn_nonneg R)
  have b5 : ∫ x, rhoIn R x ∂momMeasure 2 ≤ ∫ x, ‖rho x‖ ^ 2 ∂momMeasure 2 := by
    refine integral_mono (integrable_rhoIn R) integrable_rho_sq fun x => ?_
    change rhoIn R x ≤ ‖rho x‖ ^ 2
    unfold rhoIn; split_ifs
    · exact le_rfl
    · positivity
  have hκ : 0 ≤ κ := by rw [hκdef]; norm_num [theta0]
  have b6 : κ * (∫ t : TorMom 2, rhoIn R (tx μ t)) ≤ μ * (L12 / 4) := by
    calc κ * (∫ t : TorMom 2, rhoIn R (tx μ t))
        ≤ κ * (μ * ∫ x, ‖rho x‖ ^ 2 ∂momMeasure 2) :=
          mul_le_mul_of_nonneg_left (b4.trans (mul_le_mul_of_nonneg_left b5 hμ.le)) hκ
      _ = μ * (κ * ∫ x, ‖rho x‖ ^ 2 ∂momMeasure 2) := by ring
      _ ≤ μ * (L12 / 4) := mul_le_mul_of_nonneg_left integral_rho_sq_le hμ.le
  have c4 : 0 ≤ μ * ballVol R := mul_nonneg hμ.le (ballVol_nonneg R)
  have c5 : 0 ≤ ε * (μ * ballVol R) := mul_nonneg hε.le c4
  have c6 : 0 ≤ δ * (μ * ballVol R) := mul_nonneg hδ.le c4
  unfold defect
  unfold rhoTail
  linarith

/-- The lower bound for `J(K)`. If the integral does not converge, then Lean's integral is zero, and nothing is to be proved. -/
theorem J_lower (H : PairSetup μ R S δ ε q j) (k : TorMom 2) :
    -(μ * defect R δ ε) ≤ ∫ t, tB μ R δ q j t (t + k) := by
  by_cases hI : Integrable fun t => tB μ R δ q j t (t + k)
  · rcases le_or_gt ‖tx μ k‖ S with hk | hk
    · exact J_moderate H hk hI
    · exact J_large H hk hI
  · rw [integral_undef hI]
    linarith [mul_nonneg H.hμ.le (defect_nonneg (R := R) H.hδ.le H.hε.le)]

/-- The integral of the negative part of `w - 1`, if `w ≥ |x|² - ε'` in the ball. -/
theorem integral_negE_le (H : PairSetup μ R S δ ε q j) {w : TorMom 2 → ℝ} (hwm : Measurable w)
    (hw : ∀ t, ‖q t‖ ^ 2 = w t) {ε' : ℝ} (hε' : 0 ≤ ε') (hclose : ∀ t, ‖tx μ t‖ ≤ R → ‖tx μ t‖ ^ 2 - ε' ≤ w t) :
    ∫ t, negE w 1 t ≤ μ * (L12 + ε' * ballVol R) := by
  have hμ := H.hμ
  have i1 := integrable_tx hμ integrable_negPart
  have i2 := (integrable_tx hμ (integrable_ballInd R)).const_mul ε'
  have hle : ∀ t, negE w 1 t ≤ max 0 (1 - ‖tx μ t‖ ^ 2) + ε' * ballInd R (tx μ t) := by
    intro t
    by_cases h : ‖tx μ t‖ ≤ R
    · have hb : ballInd R (tx μ t) = 1 := ite_eq_left h
      rw [hb, negE]
      refine max_le ?_ ?_
      · have := le_max_left 0 (1 - ‖tx μ t‖ ^ 2); linarith
      · have := le_max_right 0 (1 - ‖tx μ t‖ ^ 2); linarith [hclose t h]
    · have hb : ballInd R (tx μ t) = 0 := ite_eq_right h
      have := H.far t (not_le.1 h)
      rw [hw] at this
      rw [hb, negE, max_eq_left (by linarith)]
      have := le_max_left 0 (1 - ‖tx μ t‖ ^ 2); linarith
  have i0 : Integrable fun t => negE w 1 t := by
    refine (i1.add i2).mono' ((measurable_const.max (measurable_const.sub hwm)).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun t => ?_
    have h0 : 0 ≤ negE w 1 t := le_max_left _ _
    rw [Real.norm_of_nonneg h0]
    exact hle t
  refine (integral_mono i0 (i1.add i2) hle).trans (le_of_eq ?_)
  rw [integral_add' i1 i2, integral_const_mul, integral_neg_tx H, integral_ballInd_tx H]
  ring

end HubbardPlane
