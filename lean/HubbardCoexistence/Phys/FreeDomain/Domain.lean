-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.FreeDomain.Eig
public import HubbardCoexistence.Phys.FreeDomain.Truncate
import Mathlib

/-! # The free-domain bound for one smooth function -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.FreeDomain

open scoped BigOperators ContDiff
open MeasureTheory

variable {d : ℕ}

/-- The superlevel domain of the truncation. -/
def levelSet (U : Space d → ℝ) (ρ t : ℝ) : Set (Space d) := {x | t / 2 < |ρ * U x|}

theorem levelSet_isOpen {U : Space d → ℝ} (hU : ContDiff ℝ ∞ U) (ρ t : ℝ) :
    IsOpen (levelSet U ρ t) :=
  isOpen_lt continuous_const (continuous_const.mul hU.continuous).abs

theorem levelSet_subset {U : Space d → ℝ} {ρ t : ℝ} (ht : 0 < t) :
    levelSet U ρ t ⊆ tsupport U := fun x hx => by
  by_contra h
  have h1 : t / 2 < |ρ * U x| := hx
  rw [image_eq_zero_of_notMem_tsupport h, mul_zero, abs_zero] at h1
  linarith

/-- The truncated function is a test function in the superlevel domain. -/
theorem trunc_isTest {U : Space d → ℝ} (hU : ContDiff ℝ ∞ U) (hUc : HasCompactSupport U)
    {ρ t : ℝ} (ht : 0 < t) {T : ℝ → ℝ} (hT : ContDiff ℝ ∞ T) (hT0 : ∀ s, |s| ≤ t → T s = 0) :
    IsTest (levelSet U ρ t) fun x => T (ρ * U x) := by
  refine ⟨hT.comp (contDiff_const.mul hU), hUc.mono fun x hx => ?_, ?_⟩
  · simp only [Function.mem_support] at hx ⊢
    intro h
    exact hx (hT0 _ (by rw [h, mul_zero, abs_zero]; exact ht.le))
  · have hcl : IsClosed {x | t ≤ |ρ * U x|} :=
      isClosed_le continuous_const (continuous_const.mul hU.continuous).abs
    have h1 : tsupport (fun x => T (ρ * U x)) ⊆ {x | t ≤ |ρ * U x|} := by
      refine closure_minimal (fun x hx => ?_) hcl
      by_contra h
      exact hx (hT0 _ (not_le.1 h).le)
    intro x hx
    have h2 : t ≤ |ρ * U x| := h1 hx
    change t / 2 < |ρ * U x|
    linarith

theorem trunc_energy {U : Space d → ℝ} (hU : ContDiff ℝ ∞ U) (hUc : HasCompactSupport U)
    {ρ t : ℝ} (ht : 0 < t) {T : ℝ → ℝ} (hT : ContDiff ℝ ∞ T) (hT0 : ∀ s, |s| ≤ t → T s = 0)
    (hT1 : ∀ s, |deriv T s| ≤ 1) :
    dirichletEnergy (fun x => T (ρ * U x)) ≤ ρ ^ 2 * dirichletEnergy U := by
  have hw := trunc_isTest hU hUc (ρ := ρ) ht hT hT0
  unfold dirichletEnergy
  rw [← integral_const_mul]
  refine integral_mono (integrable_energy hw.1 hw.2.1) ((integrable_energy hU hUc).const_mul _)
    fun x => ?_
  dsimp only
  have h1 : HasFDerivAt (fun x => ρ * U x) (ρ • fderiv ℝ U x) x :=
    ((test_diff hU) x).hasFDerivAt.const_mul ρ
  have h2 : HasFDerivAt (fun x => T (ρ * U x)) (deriv T (ρ * U x) • (ρ • fderiv ℝ U x)) x :=
    ((hT.differentiable (by simp)) (ρ * U x)).hasDerivAt.comp_hasFDerivAt x h1
  rw [h2.fderiv, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs ρ]
  have h3 : |deriv T (ρ * U x)| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (hT1 _)
  exact mul_le_of_le_one_left (by positivity) h3

theorem trunc_sq_ge {t s T : ℝ} (ht : 0 < t) (hT : |s| - 2 * t ≤ |T|) :
    (1 - t) * s ^ 2 - 4 * t ≤ T ^ 2 := by
  rw [← sq_abs s, ← sq_abs T]
  have h0 := abs_nonneg s
  have h1 := abs_nonneg T
  rcases le_total (2 * t) |s| with h | h
  · have h2 : (|s| - 2 * t) ^ 2 ≤ |T| ^ 2 := by
      apply pow_le_pow_left₀ (by linarith) hT
    nlinarith [mul_nonneg ht.le (sq_nonneg (|s| - 2)), sq_nonneg t]
  · nlinarith [mul_nonneg ht.le (sq_nonneg (|s| - 2)), mul_nonneg h0 (sub_nonneg.2 h),
      sq_nonneg |T|]

theorem trunc_mass {U : Space d → ℝ} (hU : ContDiff ℝ ∞ U) (hUc : HasCompactSupport U)
    {ρ t p l : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {T : ℝ → ℝ} (hT : ContDiff ℝ ∞ T)
    (hT0 : ∀ s, |s| ≤ t → T s = 0) (hT2 : ∀ s, |s| - 2 * t ≤ |T s|)
    {P : Set (Space d)} (hP : MeasurableSet P) (hPt : volume P ≠ ⊤) (hPv : (volume P).toReal ≤ p)
    (hout : ∫ x in Pᶜ, U x ^ 2 ≤ l) :
    (1 - t) * ρ ^ 2 * (l2Mass U - l) - 4 * t * p ≤ l2Mass fun x => T (ρ * U x) := by
  have hw := trunc_isTest hU hUc (ρ := ρ) ht hT hT0
  have hwi := integrable_sq hw.1 hw.2.1
  have hUi := integrable_sq hU hUc
  have hci : IntegrableOn (fun _ : Space d => 4 * t) P := integrableOn_const hPt
  have h1 : ∫ x in P, ((1 - t) * ρ ^ 2 * U x ^ 2 - 4 * t) ≤ l2Mass fun x => T (ρ * U x) := by
    calc _ ≤ ∫ x in P, T (ρ * U x) ^ 2 := by
          refine setIntegral_mono ((hUi.const_mul _).integrableOn.sub hci) hwi.integrableOn fun x => ?_
          dsimp only
          have := trunc_sq_ge ht (hT2 (ρ * U x))
          rw [mul_pow] at this
          linarith
      _ ≤ _ := setIntegral_le_integral hwi (Filter.Eventually.of_forall fun x => sq_nonneg _)
  rw [integral_sub (hUi.const_mul _).integrableOn hci, integral_const_mul, setIntegral_const,
    smul_eq_mul] at h1
  have h2 := integral_add_compl hP hUi
  have h3 : volume.real P ≤ p := hPv
  have h4 : 0 ≤ (1 - t) * ρ ^ 2 := mul_nonneg (by linarith) (sq_nonneg ρ)
  have h5 : l2Mass U - l ≤ ∫ x in P, U x ^ 2 := by unfold l2Mass; linarith
  have h6 := mul_le_mul_of_nonneg_left h5 h4
  have h7 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ 4 * t)
  linarith

theorem levelSet_volume {U : Space d → ℝ} (hU : ContDiff ℝ ∞ U) (hUc : HasCompactSupport U)
    {ρ t p l : ℝ} (ht : 0 < t) {P : Set (Space d)} (hP : MeasurableSet P) (hPt : volume P ≠ ⊤)
    (hPv : (volume P).toReal ≤ p) (hout : ∫ x in Pᶜ, U x ^ 2 ≤ l) :
    volume (levelSet U ρ t) ≠ ⊤ ∧
      (volume (levelSet U ρ t)).toReal ≤ p + 4 * ρ ^ 2 * l / t ^ 2 := by
  have hUi := integrable_sq hU hUc
  have hfin : volume (levelSet U ρ t) ≠ ⊤ :=
    ((measure_mono (levelSet_subset ht)).trans_lt hUc.isCompact.measure_lt_top).ne
  refine ⟨hfin, ?_⟩
  set Ω := levelSet U ρ t with hΩ
  have hΩm : MeasurableSet Ω := (levelSet_isOpen hU ρ t).measurableSet
  have hfin2 : volume (Ω ∩ Pᶜ) ≠ ⊤ := ((measure_mono Set.inter_subset_left).trans_lt hfin.lt_top).ne
  have h1 : volume.real Ω ≤ volume.real P + volume.real (Ω ∩ Pᶜ) := by
    refine (measureReal_mono (s₂ := P ∪ Ω ∩ Pᶜ) (fun x hx => ?_)
      (measure_union_lt_top hPt.lt_top hfin2.lt_top).ne).trans (measureReal_union_le _ _)
    by_cases h : x ∈ P
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  have h2 : volume.real (Ω ∩ Pᶜ) * (t / 2) ^ 2 ≤ ρ ^ 2 * l := by
    have e1 : volume.real (Ω ∩ Pᶜ) * (t / 2) ^ 2 = ∫ _ in Ω ∩ Pᶜ, (t / 2) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul]
    rw [e1]
    calc _ ≤ ∫ x in Ω ∩ Pᶜ, ρ ^ 2 * U x ^ 2 := by
          refine setIntegral_mono_on (integrableOn_const hfin2) (hUi.const_mul _).integrableOn
            (hΩm.inter hP.compl) fun x hx => ?_
          have h3 : t / 2 < |ρ * U x| := hx.1
          rw [← mul_pow, ← sq_abs (ρ * U x)]
          exact pow_le_pow_left₀ (by positivity) h3.le 2
      _ ≤ ∫ x in Pᶜ, ρ ^ 2 * U x ^ 2 :=
          setIntegral_mono_set (hUi.const_mul _).integrableOn
            (Filter.Eventually.of_forall fun x => by dsimp; positivity)
            (Filter.Eventually.of_forall fun x hx => hx.2)
      _ = ρ ^ 2 * ∫ x in Pᶜ, U x ^ 2 := integral_const_mul _ _
      _ ≤ _ := by gcongr
  have h3 : volume.real (Ω ∩ Pᶜ) ≤ 4 * ρ ^ 2 * l / t ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h4 : volume.real P ≤ p := hPv
  change volume.real Ω ≤ _
  linarith

/-- A ball of controlled volume whose first eigenvalue is controlled by the energy of `U`. -/
theorem domain_bound (hd : 1 ≤ d) (hFK : FaberKrahn d) {U : Space d → ℝ} (hU : ContDiff ℝ ∞ U)
    (hUc : HasCompactSupport U) {ρ t p l : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {P : Set (Space d)} (hP : MeasurableSet P) (hPt : volume P ≠ ⊤) (hPv : (volume P).toReal ≤ p)
    (hout : ∫ x in Pᶜ, U x ^ 2 ≤ l)
    (hm : 0 < (1 - t) * ρ ^ 2 * (l2Mass U - l) - 4 * t * p) :
    ∃ r : ℝ, 0 < r ∧
      (volume (Metric.ball (0 : Space d) r)).toReal ≤ p + 4 * ρ ^ 2 * l / t ^ 2 ∧
      dirichletEig 1 (Metric.ball (0 : Space d) r) *
        ((1 - t) * ρ ^ 2 * (l2Mass U - l) - 4 * t * p) ≤ ρ ^ 2 * dirichletEnergy U := by
  obtain ⟨T, hT, hT0, hT1, hT2⟩ := exists_trunc ht
  have hw := trunc_isTest hU hUc (ρ := ρ) ht hT hT0
  have hmass := trunc_mass hU hUc (ρ := ρ) ht ht1 hT hT0 hT2 hP hPt hPv hout
  obtain ⟨hfin, hvol⟩ := levelSet_volume hU hUc (ρ := ρ) ht hP hPt hPv hout
  have hne : (levelSet U ρ t).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 : (fun x => T (ρ * U x)) = fun _ => 0 := by
      funext x
      by_contra h2
      have := hw.2.2 (subset_tsupport _ h2)
      rw [h] at this
      exact this
    rw [h1] at hmass
    simp only [l2Mass, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero] at hmass
    exact absurd hm (not_lt.2 hmass)
  have hopen := levelSet_isOpen hU ρ t
  obtain ⟨r, hr, hrv⟩ := exists_ball_volume hd (hopen.measure_pos volume hne).ne' hfin
  refine ⟨r, hr, by rw [hrv]; exact hvol, ?_⟩
  have h1 := hFK (levelSet U ρ t) r hopen
    (hUc.isCompact.isBounded.subset (levelSet_subset ht)) hr hrv
  have h2 := eig_one_mul_le hw
  have h3 := trunc_energy hU hUc (ρ := ρ) ht hT hT0 hT1
  have h4 := dirichletEig_nonneg le_rfl (Metric.ball (0 : Space d) r)
  calc _ ≤ dirichletEig 1 (Metric.ball (0 : Space d) r) * l2Mass (fun x => T (ρ * U x)) := by gcongr
    _ ≤ dirichletEig 1 (levelSet U ρ t) * l2Mass (fun x => T (ρ * U x)) :=
        mul_le_mul_of_nonneg_right h1 (l2Mass_nonneg _)
    _ ≤ _ := h2.trans h3

end HubbardCoexistence.Phys.FreeDomain
