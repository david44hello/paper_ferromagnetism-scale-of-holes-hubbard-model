-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Limit.Coercive
public import HubbardPlane.Limit.Near
public import HubbardPlane.Limit.Far
public import HubbardPlane.Limit.Large
public import HubbardPlane.Limit.Transfer
public import HubbardPlane.Pair.TimeReg

/-! # The pair function on the torus: bounds for single pairs

The map is `Φ(p) = (θ / 2)^{1/2} (q(p) - j ρ(p))`, and the regularization is `δ` on the disk `|p| ≤ R`, zero outside. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardTexture (TorMom)

open MeasureTheory

variable {ι : Type} [Fintype ι]

/-- The map `Φ = (θ / 2)^{1/2} (q - j ρ)`. -/
def mapPhi (μ : ℝ) (q : TorMom 2 → EuclideanSpace ℝ ι) (j : Mom 2 →ₗᵢ[ℝ] EuclideanSpace ℝ ι) (t : TorMom 2) :
    EuclideanSpace ℝ ι := Real.sqrt (theta0 / 2) • (q t - j (rho (tx μ t)))

/-- The regularization. -/
def dReg (μ R δ : ℝ) (t : TorMom 2) : ℝ := if ‖tx μ t‖ ≤ R then δ else 0

/-- `D` and `β` in terms of vectors, for the points `t, t'` of the torus. -/
def tU (μ R δ : ℝ) (q : TorMom 2 → EuclideanSpace ℝ ι) (j : Mom 2 →ₗᵢ[ℝ] EuclideanSpace ℝ ι) (t t' : TorMom 2) : ℝ :=
  hU (dReg μ R δ t + dReg μ R δ t') (q t) (q t') (j (rho (tx μ t))) (j (rho (tx μ t')))

/-- See `tU`. -/
def tB (μ R δ : ℝ) (q : TorMom 2 → EuclideanSpace ℝ ι) (j : Mom 2 →ₗᵢ[ℝ] EuclideanSpace ℝ ι) (t t' : TorMom 2) : ℝ :=
  hB (dReg μ R δ t + dReg μ R δ t') (q t) (q t') (j (rho (tx μ t))) (j (rho (tx μ t')))

theorem tU_symm (μ R δ : ℝ) (q : TorMom 2 → EuclideanSpace ℝ ι) (j : Mom 2 →ₗᵢ[ℝ] EuclideanSpace ℝ ι) (t t' : TorMom 2) :
    tU μ R δ q j t t' = tU μ R δ q j t' t := by
  rw [tU, tU, hU_symm, add_comm]

theorem tB_symm (μ R δ : ℝ) (q : TorMom 2 → EuclideanSpace ℝ ι) (j : Mom 2 →ₗᵢ[ℝ] EuclideanSpace ℝ ι) (t t' : TorMom 2) :
    tB μ R δ q j t t' = tB μ R δ q j t' t := by
  rw [tB, tB, hB_symm, add_comm]

theorem regU_eq {μ R δ : ℝ} {q : TorMom 2 → EuclideanSpace ℝ ι} {j : Mom 2 →ₗᵢ[ℝ] EuclideanSpace ℝ ι}
    {w : TorMom 2 → ℝ} (h1 : ∀ t, ‖q t‖ ^ 2 = w t) (t t' : TorMom 2) :
    pairD w 1 (mapPhi μ q j) t t' + (dReg μ R δ t + dReg μ R δ t') = tU μ R δ q j t t' := by
  have hs : Real.sqrt (theta0 / 2) ^ 2 = theta0 / 2 := Real.sq_sqrt (by norm_num [theta0])
  have h0 := Real.sqrt_nonneg (theta0 / 2)
  rw [pairD, tU, hU, mapPhi, mapPhi, norm_smul, norm_smul, Real.norm_of_nonneg h0, inner_smul_left, inner_smul_right, mul_pow,
    mul_pow, hs, h1, h1]
  simp only [conj_trivial]
  linear_combination inner ℝ (q t - j (rho (tx μ t))) (q t' - j (rho (tx μ t'))) * hs

theorem regB_eq {μ R δ : ℝ} {q : TorMom 2 → EuclideanSpace ℝ ι} {j : Mom 2 →ₗᵢ[ℝ] EuclideanSpace ℝ ι}
    {w : TorMom 2 → ℝ} (h1 : ∀ t, ‖q t‖ ^ 2 = w t) (h2 : ∀ t t', ‖q t - q t'‖ ^ 2 = w (t - t')) (t t' : TorMom 2) :
    regB theta0 w 1 (mapPhi μ q j) (dReg μ R δ) t t' = tB μ R δ q j t t' := by
  have hs : Real.sqrt (theta0 / 2) ^ 2 = theta0 / 2 := Real.sq_sqrt (by norm_num [theta0])
  have h0 := Real.sqrt_nonneg (theta0 / 2)
  have e1 : pairF w 1 t t' = hF (q t) (q t') := by rw [pairF, hF, negE, negE, h1, h1]
  have e2 : 2 * pairB theta0 w t t' - pairG (mapPhi μ q j) t t' = hM (q t) (q t') (j (rho (tx μ t))) (j (rho (tx μ t'))) := by
    rw [pairB, pairG, hM, mapPhi, mapPhi, ← smul_sub, norm_smul, Real.norm_of_nonneg h0, mul_pow, hs, h2]; ring
  rw [regB, regU_eq h1, tB, hB, tU, e1, ← e2, ← add_sub_assoc]

/-- What the estimates of the pair function use about the momentum map, for given parameters: `R` is the radius of the
regularization, `S` separates moderate from large `K`. -/
structure PairSetup (μ R S δ ε : ℝ) (q : TorMom 2 → EuclideanSpace ℝ ι) (j : Mom 2 →ₗᵢ[ℝ] EuclideanSpace ℝ ι) : Prop where
  hμ : 0 < μ
  hR : 1 ≤ R
  hS : 2 * R ≤ S
  hδ : 0 < δ
  hδ1 : δ ≤ 1
  hε : 0 < ε
  box : R + S < Real.pi / Real.sqrt μ
  le : ∀ t, ‖q t‖ ^ 2 ≤ ‖tx μ t‖ ^ 2
  far : ∀ t, R < ‖tx μ t‖ → 1000 ≤ ‖q t‖ ^ 2
  near : ∀ t t' D, ‖tx μ t‖ ≤ R + S → ‖tx μ t'‖ ≤ R + S → δ ≤ D → D ≤ 2 * δ →
    δ / 2 ≤ hU D (q t) (q t') (j (rho (tx μ t))) (j (rho (tx μ t'))) ∧
      (‖tx μ t‖ ≠ 1 → pairBeta theta0 wSq 1 (Phi0 theta0) (tx μ t) (tx μ t') - δ / 2 - ε ≤
        hB D (q t) (q t') (j (rho (tx μ t))) (j (rho (tx μ t'))))
  large : ∀ t t' D, ‖tx μ t‖ ≤ R → S - R < ‖tx μ t'‖ → 0 ≤ D → D ≤ 2 →
    1 ≤ hU D (q t) (q t') (j (rho (tx μ t))) (j (rho (tx μ t'))) ∧
      max 0 (1 - ‖q t‖ ^ 2) / 4 - theta0 ^ 2 / (16 * (1 - theta0)) * ‖rho (tx μ t)‖ ^ 2 - ε ≤
        hB D (q t) (q t') (j (rho (tx μ t))) (j (rho (tx μ t')))

variable {μ R S δ ε : ℝ} {q : TorMom 2 → EuclideanSpace ℝ ι} {j : Mom 2 →ₗᵢ[ℝ] EuclideanSpace ℝ ι}

theorem dReg_in {t : TorMom 2} (h : ‖tx μ t‖ ≤ R) : dReg μ R δ t = δ := ite_eq_left h

theorem dReg_out {t : TorMom 2} (h : ¬ ‖tx μ t‖ ≤ R) : dReg μ R δ t = 0 := ite_eq_right h

theorem PairSetup.dReg_mem (H : PairSetup μ R S δ ε q j) (t : TorMom 2) : 0 ≤ dReg μ R δ t ∧ dReg μ R δ t ≤ δ := by
  by_cases h : ‖tx μ t‖ ≤ R
  · rw [dReg_in h]; exact ⟨H.hδ.le, le_rfl⟩
  · rw [dReg_out h]; exact ⟨le_rfl, H.hδ.le⟩

/-- Both points are outside of the ball. -/
theorem PairSetup.both_far (H : PairSetup μ R S δ ε q j) {t t' : TorMom 2} (h : ¬ ‖tx μ t‖ ≤ R) (h' : ¬ ‖tx μ t'‖ ≤ R) :
    1 ≤ tU μ R δ q j t t' ∧ -(‖rho (tx μ t)‖ ^ 2 + ‖rho (tx μ t')‖ ^ 2) ≤ tB μ R δ q j t t' := by
  have key := hB_far (q t) (q t') (j (rho (tx μ t))) (j (rho (tx μ t'))) (H.far t (not_le.1 h)) (H.far t' (not_le.1 h'))
    (by rw [j.norm_map]; exact norm_rho_le_one _) (by rw [j.norm_map]; exact norm_rho_le_one _)
  rw [j.norm_map, j.norm_map] at key
  rw [tU, tB, dReg_out h, dReg_out h', add_zero]
  exact key

/-- `D` is bounded from below for a pair with a point in the ball. -/
theorem PairSetup.tU_in (H : PairSetup μ R S δ ε q j) {t t' : TorMom 2} (h : ‖tx μ t‖ ≤ R) :
    min (δ / 2) 1 ≤ tU μ R δ q j t t' := by
  have hd := H.dReg_mem t'
  have h1 : δ ≤ dReg μ R δ t + dReg μ R δ t' := by rw [dReg_in h]; linarith
  have h2 : dReg μ R δ t + dReg μ R δ t' ≤ 2 * δ := by rw [dReg_in h]; linarith
  have hδ := H.hδ
  have hδ1 := H.hδ1
  have hR := H.hR
  have hS := H.hS
  by_cases h' : ‖tx μ t'‖ ≤ R + S
  · exact (min_le_left _ _).trans (H.near t t' _ (by linarith) h' h1 h2).1
  · exact (min_le_right _ _).trans (H.large t t' _ h (by linarith [not_le.1 h']) (by linarith) (by linarith)).1

/-- `D` is bounded from below. -/
theorem PairSetup.tU_lower (H : PairSetup μ R S δ ε q j) (t t' : TorMom 2) : min (δ / 2) 1 ≤ tU μ R δ q j t t' := by
  by_cases h : ‖tx μ t‖ ≤ R
  · exact H.tU_in h
  by_cases h' : ‖tx μ t'‖ ≤ R
  · rw [tU_symm]; exact H.tU_in h'
  · exact (min_le_right _ _).trans (H.both_far h h').1

/-- The indicator function of the ball `|x| ≤ R`. -/
def ballInd (R : ℝ) (x : Mom 2) : ℝ := if ‖x‖ ≤ R then 1 else 0

/-- `|ρ|²` outside of the ball. -/
def rhoOut (R : ℝ) (x : Mom 2) : ℝ := if ‖x‖ ≤ R then 0 else ‖rho x‖ ^ 2

/-- `|ρ|²` inside of the ball. -/
def rhoIn (R : ℝ) (x : Mom 2) : ℝ := if ‖x‖ ≤ R then ‖rho x‖ ^ 2 else 0

open Classical in
/-- `β₀(x, x + K)` for the pairs with a point in the ball. -/
def betaIn (R : ℝ) (K x : Mom 2) : ℝ := if ‖x‖ ≤ R ∨ ‖x + K‖ ≤ R then beta0 theta0 K x else 0

theorem rhoOut_nonneg (R : ℝ) (x : Mom 2) : 0 ≤ rhoOut R x := by
  unfold rhoOut; split_ifs <;> positivity

theorem rhoIn_nonneg (R : ℝ) (x : Mom 2) : 0 ≤ rhoIn R x := by
  unfold rhoIn; split_ifs <;> positivity

theorem ballInd_nonneg (R : ℝ) (x : Mom 2) : 0 ≤ ballInd R x := by
  unfold ballInd; split_ifs <;> norm_num

/-- The bound for moderate `K`. -/
theorem PairSetup.moderate (H : PairSetup μ R S δ ε q j) {k : TorMom 2} (hk : ‖tx μ k‖ ≤ S) (t : TorMom 2)
    (ht : ‖tx μ t‖ ≠ 1) :
    betaIn R (tx μ k) (tx μ t) - (δ / 2 + ε) * (ballInd R (tx μ t) + ballInd R (tx μ (t + k))) -
      (rhoOut R (tx μ t) + rhoOut R (tx μ (t + k))) ≤ tB μ R δ q j t (t + k) := by
  have hδ := H.hδ
  have hε := H.hε
  have hR := H.hR
  have o1 := rhoOut_nonneg R (tx μ t)
  have o2 := rhoOut_nonneg R (tx μ (t + k))
  have b1 := ballInd_nonneg R (tx μ t)
  have b2 := ballInd_nonneg R (tx μ (t + k))
  by_cases h : ‖tx μ t‖ ≤ R ∨ ‖tx μ (t + k)‖ ≤ R
  · have hadd := tx_add_of_near H.hμ t k hk h H.box
    have hD : δ ≤ dReg μ R δ t + dReg μ R δ (t + k) := by
      rcases h with h | h
      · rw [dReg_in h]; linarith [(H.dReg_mem (t + k)).1]
      · rw [dReg_in h]; linarith [(H.dReg_mem t).1]
    have hD2 : dReg μ R δ t + dReg μ R δ (t + k) ≤ 2 * δ := by
      linarith [(H.dReg_mem (t + k)).2, (H.dReg_mem t).2]
    have hb : 1 ≤ ballInd R (tx μ t) + ballInd R (tx μ (t + k)) := by
      rcases h with h | h
      · have : ballInd R (tx μ t) = 1 := ite_eq_left h
        linarith
      · have : ballInd R (tx μ (t + k)) = 1 := ite_eq_left h
        linarith
    have hn : ‖tx μ t‖ ≤ R + S ∧ ‖tx μ (t + k)‖ ≤ R + S := by
      have hk0 := norm_nonneg (tx μ k)
      rcases h with h | h
      · exact ⟨by linarith, (norm_tx_add_le H.hμ t k).trans (by linarith)⟩
      · refine ⟨?_, by linarith⟩
        have : tx μ t = tx μ (t + k) - tx μ k := by rw [hadd]; abel
        rw [this]
        exact (norm_sub_le _ _).trans (by linarith)
    have key := (H.near t (t + k) _ hn.1 hn.2 hD hD2).2 ht
    have hbeta : betaIn R (tx μ k) (tx μ t) = pairBeta theta0 wSq 1 (Phi0 theta0) (tx μ t) (tx μ (t + k)) := by
      rw [betaIn, ite_eq_left (by rwa [hadd] at h), beta0, hadd]
    rw [hbeta, tB]
    have : (δ / 2 + ε) * 1 ≤ (δ / 2 + ε) * (ballInd R (tx μ t) + ballInd R (tx μ (t + k))) :=
      mul_le_mul_of_nonneg_left hb (by linarith)
    linarith
  · push Not at h
    have h0 : betaIn R (tx μ k) (tx μ t) = 0 := by
      refine ite_eq_right ?_
      rintro (h1 | h1)
      · linarith [h.1]
      · have hS := H.hS
        have hbox := H.box
        have := tx_add_of_lt H.hμ t k (by linarith)
        rw [← this] at h1
        linarith [h.2]
    have key := (H.both_far (not_le.2 h.1) (not_le.2 h.2)).2
    have e1 : ballInd R (tx μ t) = 0 := ite_eq_right (not_le.2 h.1)
    have e2 : ballInd R (tx μ (t + k)) = 0 := ite_eq_right (not_le.2 h.2)
    have e3 : rhoOut R (tx μ t) = ‖rho (tx μ t)‖ ^ 2 := ite_eq_right (not_le.2 h.1)
    have e4 : rhoOut R (tx μ (t + k)) = ‖rho (tx μ (t + k))‖ ^ 2 := ite_eq_right (not_le.2 h.2)
    rw [h0, e1, e2, e3, e4]
    linarith

/-- A pair with the first point in the ball and a large distance. -/
theorem PairSetup.large_in (H : PairSetup μ R S δ ε q j) {t t' : TorMom 2} (h : ‖tx μ t‖ ≤ R) (h' : S - R < ‖tx μ t'‖) :
    max 0 (1 - ‖tx μ t‖ ^ 2) / 4 - theta0 ^ 2 / (16 * (1 - theta0)) * ‖rho (tx μ t)‖ ^ 2 - ε ≤ tB μ R δ q j t t' := by
  have hδ1 := H.hδ1
  have key := (H.large t t' (dReg μ R δ t + dReg μ R δ t') h h'
    (by linarith [(H.dReg_mem t).1, (H.dReg_mem t').1]) (by linarith [(H.dReg_mem t).2, (H.dReg_mem t').2])).2
  have hm : max 0 (1 - ‖tx μ t‖ ^ 2) ≤ max 0 (1 - ‖q t‖ ^ 2) := max_le_max le_rfl (by linarith [H.le t])
  rw [tB]
  linarith

/-- The value that a point contributes to the bound for large `K`. -/
def largeVal (R ε : ℝ) (x : Mom 2) : ℝ :=
  max 0 (1 - ‖x‖ ^ 2) / 4 - theta0 ^ 2 / (16 * (1 - theta0)) * rhoIn R x - ε * ballInd R x - rhoOut R x

theorem largeVal_in {R ε : ℝ} {x : Mom 2} (h : ‖x‖ ≤ R) :
    largeVal R ε x = max 0 (1 - ‖x‖ ^ 2) / 4 - theta0 ^ 2 / (16 * (1 - theta0)) * ‖rho x‖ ^ 2 - ε := by
  rw [largeVal, rhoIn, ballInd, rhoOut, ite_eq_left h, ite_eq_left h, ite_eq_left h]; ring

theorem largeVal_out {R ε : ℝ} (hR : 1 ≤ R) {x : Mom 2} (h : ¬ ‖x‖ ≤ R) : largeVal R ε x = -‖rho x‖ ^ 2 := by
  have h1 : 1 ≤ ‖x‖ := hR.trans (not_le.1 h).le
  have h2 : max 0 (1 - ‖x‖ ^ 2) = 0 := max_eq_left (by nlinarith)
  rw [largeVal, rhoIn, ballInd, rhoOut, ite_eq_right h, ite_eq_right h, ite_eq_right h, h2]; ring

/-- The bound for large `K`. -/
theorem PairSetup.large_K (H : PairSetup μ R S δ ε q j) {k : TorMom 2} (hk : S < ‖tx μ k‖) (t : TorMom 2) :
    largeVal R ε (tx μ t) + largeVal R ε (tx μ (t + k)) ≤ tB μ R δ q j t (t + k) := by
  have hR := H.hR
  have hS := H.hS
  have htri : ‖tx μ k‖ ≤ ‖tx μ (t + k)‖ + ‖tx μ t‖ := by
    have := norm_tx_add_le H.hμ (t + k) (-t)
    rw [norm_tx_neg H.hμ] at this
    rwa [show t + k + -t = k by abel] at this
  by_cases h : ‖tx μ t‖ ≤ R
  · have h' : S - R < ‖tx μ (t + k)‖ := by linarith
    have h'' : ¬ ‖tx μ (t + k)‖ ≤ R := by linarith
    rw [largeVal_in h, largeVal_out hR h'']
    linarith [H.large_in h h', sq_nonneg ‖rho (tx μ (t + k))‖]
  by_cases h' : ‖tx μ (t + k)‖ ≤ R
  · have h'' : S - R < ‖tx μ t‖ := by linarith
    rw [largeVal_in h', largeVal_out hR h, tB_symm]
    linarith [H.large_in h' h'', sq_nonneg ‖rho (tx μ t)‖]
  · rw [largeVal_out hR h, largeVal_out hR h']
    linarith [(H.both_far h h').2]

end HubbardPlane
