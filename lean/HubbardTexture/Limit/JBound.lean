-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Limit.Pointwise
public import HubbardTexture.Limit.RhoInt

/-! # The lower bound for `Ξ(K)` on the torus -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open MeasureTheory

variable {ι : Type} [Fintype ι]
variable {μ R S δ ε : ℝ} {q : TorMom 3 → EuclideanSpace ℝ ι} {j : Mom 3 →ₗᵢ[ℝ] EuclideanSpace ℝ ι}

theorem beta0_zero (p : Mom 3) : beta0 0 p = 0 := by
  have h : ‖Phi0 p - Phi0 p‖ ^ 2 = 0 := by simp
  have h' : wSq (p - p) = 0 := by simp [wSq]
  rw [beta0, add_zero, pairBeta, pairU, pairE, h, h', negE]
  rcases le_total (wSq p) 1 with hp | hp
  · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    rcases hp.eq_or_lt with h1 | h1
    · rw [h1]; norm_num
    · have : (1 - wSq p) ≠ 0 := by linarith
      have h2 : -(wSq p - 1) + -(wSq p - 1) - 0 = 2 * (1 - wSq p) := by ring
      rw [h2]; field_simp; ring
  · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
    ring

/-- Proposition 5.5 in the form that we use. -/
theorem beta0_facts (K : Mom 3) : Integrable (beta0 K) (momMeasure 3) ∧ 0 ≤ ∫ p, beta0 K p ∂momMeasure 3 := by
  by_cases hK : K = 0
  · have : beta0 K = fun _ => 0 := by rw [hK]; exact funext beta0_zero
    rw [this]; simp
  · obtain ⟨h₀, hh, H⟩ := prop_5_5
    obtain ⟨h1, h2⟩ := H K hK
    refine ⟨h1, ?_⟩
    have hK' : 0 < ‖K‖ := norm_pos_iff.2 hK
    have h3 : 0 ≤ Hfun K := le_trans (by positivity) h2
    rw [Hfun, J0] at h3
    by_contra hneg
    push Not at hneg
    have : (1 / 2 * ∫ p, beta0 K p ∂momMeasure 3) / (1 / 2 * (1 / (6 * Real.pi ^ 2)) * ‖K‖ ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith

/-- `β₀ ≤ 0` if both points are outside of the unit ball. -/
theorem beta0_nonpos (K x : Mom 3) (h : 1 ≤ ‖x‖) (h' : 1 ≤ ‖x + K‖) : beta0 K x ≤ 0 := by
  have h1 : negE wSq 1 x = 0 := max_eq_left (by unfold wSq; nlinarith)
  have h2 : negE wSq 1 (x + K) = 0 := max_eq_left (by unfold wSq; nlinarith)
  have h3 : 0 ≤ pairU wSq 1 Phi0 x (x + K) := le_trans (by positivity) (lemma_5_4 x (x + K))
  rw [beta0, pairBeta, h1, h2]
  have := div_nonneg (sq_nonneg (pairU wSq 1 Phi0 x (x + K) - pairE theta0 wSq 1 x (x + K)))
    (by linarith : (0 : ℝ) ≤ 4 * pairU wSq 1 Phi0 x (x + K))
  linarith

theorem ballInd_eq (R : ℝ) : ballInd R = (Metric.closedBall (0 : Mom 3) R).indicator fun _ => (1 : ℝ) := by
  ext x
  by_cases h : ‖x‖ ≤ R
  · rw [ballInd, ite_eq_left h, Set.indicator_of_mem (mem_closedBall_zero_iff.2 h)]
  · rw [ballInd, ite_eq_right h, Set.indicator_of_notMem (mt mem_closedBall_zero_iff.1 h)]

theorem rhoIn_eq (R : ℝ) : rhoIn R = (Metric.closedBall (0 : Mom 3) R).indicator fun x => ‖rho x‖ ^ 2 := by
  ext x
  by_cases h : ‖x‖ ≤ R
  · rw [rhoIn, ite_eq_left h, Set.indicator_of_mem (mem_closedBall_zero_iff.2 h)]
  · rw [rhoIn, ite_eq_right h, Set.indicator_of_notMem (mt mem_closedBall_zero_iff.1 h)]

theorem rhoOut_eq (R : ℝ) : rhoOut R = (Metric.closedBall (0 : Mom 3) R)ᶜ.indicator fun x => ‖rho x‖ ^ 2 := by
  ext x
  by_cases h : ‖x‖ ≤ R
  · simp [rhoOut, h]
  · simp [rhoOut, h]

theorem betaIn_eq (R : ℝ) (K : Mom 3) :
    betaIn R K = (Metric.closedBall (0 : Mom 3) R ∪ Metric.closedBall (-K) R).indicator (beta0 K) := by
  ext x
  have hm : x ∈ Metric.closedBall (0 : Mom 3) R ∪ Metric.closedBall (-K) R ↔ ‖x‖ ≤ R ∨ ‖x + K‖ ≤ R := by
    rw [Set.mem_union, mem_closedBall_zero_iff, mem_closedBall_iff_norm, sub_neg_eq_add]
  by_cases h : ‖x‖ ≤ R ∨ ‖x + K‖ ≤ R
  · rw [betaIn, ite_eq_left h, Set.indicator_of_mem (hm.2 h)]
  · rw [betaIn, ite_eq_right h, Set.indicator_of_notMem (mt hm.1 h)]

theorem integrable_ballInd (R : ℝ) : Integrable (ballInd R) (momMeasure 3) := by
  rw [ballInd_eq, integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
  exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne

theorem integrable_rhoIn (R : ℝ) : Integrable (rhoIn R) (momMeasure 3) := by
  rw [rhoIn_eq]; exact integrable_rho_sq.indicator Metric.isClosed_closedBall.measurableSet

theorem integrable_rhoOut (R : ℝ) : Integrable (rhoOut R) (momMeasure 3) := by
  rw [rhoOut_eq]; exact integrable_rho_sq.indicator Metric.isClosed_closedBall.measurableSet.compl

theorem integrable_betaIn (R : ℝ) (K : Mom 3) : Integrable (betaIn R K) (momMeasure 3) := by
  rw [betaIn_eq]
  exact (beta0_facts K).1.indicator
    (Metric.isClosed_closedBall.measurableSet.union Metric.isClosed_closedBall.measurableSet)

/-- The volume of the ball of radius `R`. -/
def ballVol (R : ℝ) : ℝ := ∫ x, ballInd R x ∂momMeasure 3

/-- The tail of the integral of `|ρ|²`. -/
def rhoTail (R : ℝ) : ℝ := ∫ x, rhoOut R x ∂momMeasure 3

theorem ballVol_nonneg (R : ℝ) : 0 ≤ ballVol R := integral_nonneg (ballInd_nonneg R)

theorem rhoTail_nonneg (R : ℝ) : 0 ≤ rhoTail R := integral_nonneg (rhoOut_nonneg R)

theorem PairSetup.pi_div (H : PairSetup μ R S δ ε q j) : R < Real.pi / Real.sqrt μ := by
  linarith [H.box, H.hS, H.hR]

theorem integral_ballInd_tx (H : PairSetup μ R S δ ε q j) :
    ∫ t : TorMom 3, ballInd R (tx μ t) = μ ^ (3 / 2 : ℝ) * ballVol R := by
  refine integral_tx H.hμ (integrable_ballInd R).aestronglyMeasurable fun x hx => ite_eq_right fun h => hx ?_
  exact mem_boxS_of_norm_lt (h.trans_lt H.pi_div)

theorem integral_neg_tx (H : PairSetup μ R S δ ε q j) :
    ∫ t : TorMom 3, max 0 (1 - ‖tx μ t‖ ^ 2) = μ ^ (3 / 2 : ℝ) * L13 := by
  rw [← integral_negPart]
  refine integral_tx (g := fun x : Mom 3 => max 0 (1 - ‖x‖ ^ 2)) H.hμ integrable_negPart.aestronglyMeasurable fun x hx => ?_
  have h : ¬ ‖x‖ ≤ R := fun h => hx (mem_boxS_of_norm_lt (h.trans_lt H.pi_div))
  have := H.hR
  have := not_le.1 h
  exact max_eq_left (by nlinarith)

theorem integral_betaIn_tx (H : PairSetup μ R S δ ε q j) {K : Mom 3} (hK : ‖K‖ ≤ S) :
    0 ≤ ∫ t : TorMom 3, betaIn R K (tx μ t) := by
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
def defect (R δ ε : ℝ) : ℝ := (δ / 2 + 11 * ε) * ballVol R + 30 * rhoTail R

theorem defect_nonneg {R δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) : 0 ≤ defect R δ ε := by
  have := ballVol_nonneg R
  have := rhoTail_nonneg R
  unfold defect; positivity

theorem J_moderate (H : PairSetup μ R S δ ε q j) {k : TorMom 3} (hk : ‖tx μ k‖ ≤ S)
    (hI : Integrable fun t => tB μ R δ q j t (t + k)) :
    -(μ ^ (3 / 2 : ℝ) * defect R δ ε) ≤ 1 / 2 * ∫ t, tB μ R δ q j t (t + k) := by
  have hμ := H.hμ
  have hε := H.hε
  have hδ := H.hδ
  have i1 := integrable_tx hμ (integrable_betaIn R (tx μ k))
  have i2 := integrable_tx hμ (integrable_ballInd R)
  have i3 := integrable_tx hμ (integrable_rhoOut R)
  have i2' := integrable_tx_add i2 k
  have i3' := integrable_tx_add i3 k
  have iA : Integrable fun t : TorMom 3 => (δ / 2 + ε) * (ballInd R (tx μ t) + ballInd R (tx μ (t + k))) :=
    (i2.add i2').const_mul (δ / 2 + ε)
  have iB : Integrable fun t : TorMom 3 => 30 * (rhoOut R (tx μ t) + rhoOut R (tx μ (t + k))) :=
    (i3.add i3').const_mul 30
  have iC : Integrable fun t : TorMom 3 =>
      betaIn R (tx μ k) (tx μ t) - (δ / 2 + ε) * (ballInd R (tx μ t) + ballInd R (tx μ (t + k))) := i1.sub iA
  have hmono := integral_mono_ae (iC.sub iB) hI
    ((ae_norm_tx_ne_one hμ).mono fun t ht => H.moderate hk t ht)
  have e : ∫ t : TorMom 3, betaIn R (tx μ k) (tx μ t) - (δ / 2 + ε) * (ballInd R (tx μ t) + ballInd R (tx μ (t + k))) -
      30 * (rhoOut R (tx μ t) + rhoOut R (tx μ (t + k))) =
      (∫ t : TorMom 3, betaIn R (tx μ k) (tx μ t)) - (δ / 2 + ε) * (2 * ∫ t : TorMom 3, ballInd R (tx μ t)) -
        30 * (2 * ∫ t : TorMom 3, rhoOut R (tx μ t)) := by
    rw [integral_sub iC iB, integral_sub i1 iA, integral_const_mul, integral_const_mul,
      integral_add i2 i2', integral_add i3 i3', integral_tx_add k fun t => ballInd R (tx μ t),
      integral_tx_add k fun t => rhoOut R (tx μ t)]
    ring
  have hmono' := e.symm.trans_le hmono
  have b1 := integral_betaIn_tx H hk
  have b3 := integral_tx_le hμ (integrable_rhoOut R) (rhoOut_nonneg R)
  rw [integral_ballInd_tx H] at hmono'
  have b4 : 0 ≤ μ ^ (3 / 2 : ℝ) * ballVol R := mul_nonneg (by positivity) (ballVol_nonneg R)
  have b5 : 0 ≤ ε * (μ ^ (3 / 2 : ℝ) * ballVol R) := mul_nonneg hε.le b4
  unfold defect
  unfold rhoTail
  linarith

theorem J_large (H : PairSetup μ R S δ ε q j) {k : TorMom 3} (hk : S < ‖tx μ k‖)
    (hI : Integrable fun t => tB μ R δ q j t (t + k)) :
    -(μ ^ (3 / 2 : ℝ) * defect R δ ε) ≤ 1 / 2 * ∫ t, tB μ R δ q j t (t + k) := by
  have hμ := H.hμ
  have hε := H.hε
  have hδ := H.hδ
  have i1 := integrable_tx hμ integrable_negPart
  have i2 := integrable_tx hμ (integrable_ballInd R)
  have i3 := integrable_tx hμ (integrable_rhoOut R)
  have i4 := integrable_tx hμ (integrable_rhoIn R)
  have iA : Integrable fun t : TorMom 3 => theta0 / (1 - theta0) * rhoIn R (tx μ t) := i4.const_mul _
  have iB : Integrable fun t : TorMom 3 => 10 * ε * ballInd R (tx μ t) := i2.const_mul _
  have iC : Integrable fun t : TorMom 3 => 30 * rhoOut R (tx μ t) := i3.const_mul _
  have iD : Integrable fun t : TorMom 3 => max 0 (1 - ‖tx μ t‖ ^ 2) - theta0 / (1 - theta0) * rhoIn R (tx μ t) := i1.sub iA
  have iE : Integrable fun t : TorMom 3 => max 0 (1 - ‖tx μ t‖ ^ 2) - theta0 / (1 - theta0) * rhoIn R (tx μ t) -
      10 * ε * ballInd R (tx μ t) := iD.sub iB
  have iL : Integrable fun t : TorMom 3 => largeVal R ε (tx μ t) := iE.sub iC
  have e : ∫ t : TorMom 3, largeVal R ε (tx μ t) = (∫ t : TorMom 3, max 0 (1 - ‖tx μ t‖ ^ 2)) -
      theta0 / (1 - theta0) * (∫ t : TorMom 3, rhoIn R (tx μ t)) - 10 * ε * (∫ t : TorMom 3, ballInd R (tx μ t)) -
      30 * ∫ t : TorMom 3, rhoOut R (tx μ t) := by
    unfold largeVal
    rw [integral_sub iE iC, integral_sub iD iB, integral_sub i1 iA, integral_const_mul, integral_const_mul,
      integral_const_mul]
  have hmono := integral_mono (iL.add (integrable_tx_add iL k)) hI fun t => H.large_K hk t
  have hmono' : 2 * ∫ t : TorMom 3, largeVal R ε (tx μ t) ≤ ∫ t, tB μ R δ q j t (t + k) := by
    refine le_trans (le_of_eq ?_) hmono
    rw [integral_add' iL (integrable_tx_add iL k), integral_tx_add k fun t => largeVal R ε (tx μ t)]
    ring
  rw [e, integral_neg_tx H, integral_ballInd_tx H] at hmono'
  have b3 := integral_tx_le hμ (integrable_rhoOut R) (rhoOut_nonneg R)
  have b4 := integral_tx_le hμ (integrable_rhoIn R) (rhoIn_nonneg R)
  have hm : 0 < μ ^ (3 / 2 : ℝ) := by positivity
  have b5 : ∫ x, rhoIn R x ∂momMeasure 3 ≤ ∫ x, ‖rho x‖ ^ 2 ∂momMeasure 3 := by
    refine integral_mono (integrable_rhoIn R) integrable_rho_sq fun x => ?_
    change rhoIn R x ≤ ‖rho x‖ ^ 2
    unfold rhoIn; split_ifs
    · exact le_rfl
    · positivity
  have hκ : 0 ≤ theta0 / (1 - theta0) := by unfold theta0; norm_num
  have b6 : theta0 / (1 - theta0) * (∫ t : TorMom 3, rhoIn R (tx μ t)) ≤ μ ^ (3 / 2 : ℝ) * L13 := by
    calc theta0 / (1 - theta0) * (∫ t : TorMom 3, rhoIn R (tx μ t))
        ≤ theta0 / (1 - theta0) * (μ ^ (3 / 2 : ℝ) * ∫ x, ‖rho x‖ ^ 2 ∂momMeasure 3) :=
          mul_le_mul_of_nonneg_left (b4.trans (mul_le_mul_of_nonneg_left b5 hm.le)) hκ
      _ = μ ^ (3 / 2 : ℝ) * (theta0 / (1 - theta0) * ∫ x, ‖rho x‖ ^ 2 ∂momMeasure 3) := by ring
      _ ≤ μ ^ (3 / 2 : ℝ) * L13 := mul_le_mul_of_nonneg_left integral_rho_sq_le hm.le
  have c4 : 0 ≤ μ ^ (3 / 2 : ℝ) * ballVol R := mul_nonneg hm.le (ballVol_nonneg R)
  have c5 : 0 ≤ ε * (μ ^ (3 / 2 : ℝ) * ballVol R) := mul_nonneg hε.le c4
  have c6 : 0 ≤ δ * (μ ^ (3 / 2 : ℝ) * ballVol R) := mul_nonneg hδ.le c4
  unfold defect
  unfold rhoTail
  linarith

/-- The lower bound for `Ξ(K)`. If the integral does not converge, then Lean's integral is zero, and nothing is to be proved. -/
theorem J_lower (H : PairSetup μ R S δ ε q j) (k : TorMom 3) :
    -(μ ^ (3 / 2 : ℝ) * defect R δ ε) ≤ 1 / 2 * ∫ t, tB μ R δ q j t (t + k) := by
  by_cases hI : Integrable fun t => tB μ R δ q j t (t + k)
  · rcases le_or_gt ‖tx μ k‖ S with hk | hk
    · exact J_moderate H hk hI
    · exact J_large H hk hI
  · rw [integral_undef hI, mul_zero]
    have hμ := H.hμ
    linarith [mul_nonneg (by positivity : 0 ≤ μ ^ (3 / 2 : ℝ)) (defect_nonneg (R := R) H.hδ.le H.hε.le)]

/-- The integral of the negative part of `w - 1`, if `w ≥ |x|² - ε'` in the ball. -/
theorem integral_negE_le (H : PairSetup μ R S δ ε q j) {w : TorMom 3 → ℝ} (hwm : Measurable w)
    (hw : ∀ t, ‖q t‖ ^ 2 = w t) {ε' : ℝ} (hε' : 0 ≤ ε') (hclose : ∀ t, ‖tx μ t‖ ≤ R → ‖tx μ t‖ ^ 2 - ε' ≤ w t) :
    ∫ t, negE w 1 t ≤ μ ^ (3 / 2 : ℝ) * (L13 + ε' * ballVol R) := by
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

end HubbardTexture
