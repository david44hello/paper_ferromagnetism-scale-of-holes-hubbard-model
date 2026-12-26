-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Limit.JBound

/-! # The lower bound for frames

The parameters are chosen in the order `R`, then `δ` and `ε`, then `S`, then `η`, and `μ` in the end. -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open MeasureTheory

/-- The tail of the integral of `|ρ|²` is small for large `R`. -/
theorem rhoTail_small {ε : ℝ} (hε : 0 < ε) : ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R, R₁ ≤ R → rhoTail R ≤ ε := by
  have hlim : Filter.Tendsto (fun n : ℕ => rhoTail n) Filter.atTop (nhds (∫ _ : Mom 3, (0 : ℝ) ∂momMeasure 3)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖rho x‖ ^ 2)
      (fun n => (integrable_rhoOut n).aestronglyMeasurable) integrable_rho_sq
      (fun n => Filter.Eventually.of_forall fun x => ?_) (Filter.Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (rhoOut_nonneg _ _)]
      unfold rhoOut; split_ifs
      · positivity
      · exact le_rfl
    · obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
      refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop n).mono fun m hm => ?_)
      exact (ite_eq_left (hn.trans (by exact_mod_cast hm))).symm
  rw [integral_zero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨max 1 n, le_max_left _ _, fun R hR => ?_⟩
  refine le_trans ?_ (hn n le_rfl).le
  refine integral_mono (integrable_rhoOut R) (integrable_rhoOut n) fun x => ?_
  change rhoOut R x ≤ rhoOut n x
  by_cases h : ‖x‖ ≤ R
  · rw [rhoOut, ite_eq_left h]; exact rhoOut_nonneg _ _
  · have h' : ¬ ‖x‖ ≤ n := fun h1 => h (h1.trans ((le_max_right _ _).trans hR))
    rw [rhoOut, rhoOut, ite_eq_right h, ite_eq_right h']

/-- `ρ` is small far from the origin. -/
theorem norm_rho_small {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {p : Mom 3} (hp : 1 / ε ≤ ‖p‖) : ‖rho p‖ ≤ ε := by
  have h1 : 1 ≤ ‖p‖ := le_trans (by rw [le_div_iff₀ hε]; linarith) hp
  refine (norm_rho_outside p h1).trans ?_
  have hs : Real.sqrt theta0 ≤ 1 := Real.sqrt_le_one.2 (by unfold theta0; norm_num)
  have h2 : ‖p‖ ≤ ‖p‖ ^ 3 := by nlinarith [mul_le_mul h1 h1 (by norm_num) (by linarith)]
  have h3 : 1 ≤ ε * ‖p‖ := by rw [div_le_iff₀ hε] at hp; linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem pairQ_div {M : Type*} [AddCommGroup M] [MeasurableSpace M] {m n : ℕ} (ν : Measure M) (θ c : ℝ) (w : M → ℝ)
    (Ph : M → Matrix (Fin m) (Fin m) ℂ) (ψ : Fin n → M → Fin m → ℂ) :
    pairQ ν θ (fun p => w p / c) Ph ψ = pairQ ν θ w Ph ψ / c := by
  rw [pairQ, pairQ, mul_div_assoc, ← integral_div]
  congr 2
  ext z
  ring

theorem sq_close {H : Type*} [NormedAddCommGroup H] {x y : H} {A c : ℝ} (hy : ‖y‖ ≤ A) (hc : ‖x - y‖ ≤ c) :
    ‖y‖ ^ 2 - 2 * A * c ≤ ‖x‖ ^ 2 := by
  have h0 := norm_nonneg y
  have hc0 := (norm_nonneg _).trans hc
  have h1 : ‖y‖ ≤ ‖x‖ + c := by
    have := norm_sub_norm_le y x
    rw [norm_sub_rev] at this
    linarith
  rcases le_total c ‖y‖ with h | h
  · nlinarith [mul_le_mul_of_nonneg_right hy hc0, mul_self_nonneg c, pow_le_pow_left₀ (by linarith) (by linarith : ‖y‖ - c ≤ ‖x‖) 2]
  · nlinarith [mul_le_mul_of_nonneg_right hy hc0, sq_nonneg ‖x‖, mul_le_mul_of_nonneg_left h h0]

/-- The bound for one momentum map. -/
theorem pair_lower_of_setup {ι : Type} [Fintype ι] {n₀ s₀ : ℕ} {μ R S δ ε ε' : ℝ} {q : TorMom 3 → EuclideanSpace ℝ ι}
    {j : Mom 3 →ₗᵢ[ℝ] EuclideanSpace ℝ ι} (H : PairSetup μ R S δ ε q j) (hq : Continuous q)
    (h1 : ∀ t, ‖q t‖ ^ 2 = wS n₀ s₀ μ t) (h2 : ∀ t t', ‖q t - q t'‖ ^ 2 = wS n₀ s₀ μ (t - t')) (hε' : 0 ≤ ε')
    (hclose : ∀ t, ‖tx μ t‖ ≤ R → ‖tx μ t‖ ^ 2 - ε' ≤ wS n₀ s₀ μ t)
    (n : ℕ) (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin n → Z3 → Fin 2 → ℂ) (hproj : ∀ x, IsProj (P x))
    (htr : Summable fun x => (P x).trace.re) (hψ : IsLatFrame P ψ) :
    μ * n - (L13 + (ε' * ballVol R + defect R δ ε)) * μ ^ (5 / 2 : ℝ) * ∑' x, (P x).trace.re ≤
      pairQ volume theta0 (latW n₀ s₀) (latHatMat P) (fun j => latHatVec (ψ j)) := by
  have hμ := H.hμ
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Set.mem_univ _))
  have hwq : wS n₀ s₀ μ = fun t => ‖q t‖ ^ 2 := funext fun t => (h1 t).symm
  have hwm : Measurable (wS n₀ s₀ μ) := by rw [hwq]; exact (hq.norm.pow 2).measurable
  have hw0 : ∀ t, 0 ≤ wS n₀ s₀ μ t := fun t => by rw [← h1]; positivity
  have hw1 : ∃ C, ∀ t, wS n₀ s₀ μ t ≤ C :=
    ⟨C ^ 2, fun t => by rw [← h1]; exact pow_le_pow_left₀ (norm_nonneg _) (hC t (Set.mem_univ _)) 2⟩
  have D := pairData_lattice P hproj htr ψ hψ (wS n₀ s₀ μ) hwm hw0 hw1
  have hV : 0 ≤ ∑' x, (P x).trace.re := by
    rw [← D.plancherel.2]
    exact integral_nonneg fun k => by unfold pairZsq; positivity
  have hΦm : Measurable (mapPhi μ q j) := by
    have a1 : Measurable fun t => Real.sqrt theta0 • q t := hq.measurable.const_smul (Real.sqrt theta0)
    have a2 : Measurable fun t => j (rho (tx μ t)) :=
      j.continuous.measurable.comp (measurable_rho.comp (measurable_tx μ))
    exact a1.add a2
  have hΦb : ∃ C, ∀ t, ‖mapPhi μ q j t‖ ≤ C := by
    refine ⟨Real.sqrt theta0 * C + 1, fun t => (norm_add_le _ _).trans (add_le_add ?_ ?_)⟩
    · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hC t (Set.mem_univ _)) (Real.sqrt_nonneg _)
    · rw [j.norm_map]; exact norm_rho_le_one _
  have hdm : Measurable (dReg μ R δ) :=
    Measurable.ite (measurableSet_le (measurable_tx μ).norm measurable_const) measurable_const measurable_const
  have hdb : ∃ C, ∀ t, |dReg μ R δ t| ≤ C :=
    ⟨δ, fun t => abs_le.2 ⟨by linarith [(H.dReg_mem t).1, H.hδ], (H.dReg_mem t).2⟩⟩
  have key := pair_core_reg (θ := theta0) (μ := 1) (κ := μ ^ (3 / 2 : ℝ) * defect R δ ε) hwm hw0 hw1 D (mapPhi μ q j)
    hΦm hΦb (dReg μ R δ) hdm hdb
    ⟨min (δ / 2) 1, lt_min (by linarith [H.hδ]) one_pos, fun t t' => by rw [regU_eq h1]; exact H.tU_lower t t'⟩
    (fun k => by simp only [regB_eq h1 h2]; exact J_lower H k)
  have hneg := integral_negE_le H hwm h1 hε' hclose
  have hQ : pairQ volume theta0 (wS n₀ s₀ μ) (latHatMat P) (fun j => latHatVec (ψ j)) =
      pairQ volume theta0 (latW n₀ s₀) (latHatMat P) (fun j => latHatVec (ψ j)) / μ := pairQ_div _ _ _ _ _ _
  rw [hQ] at key
  set V := ∑' x, (P x).trace.re
  set Q := pairQ volume theta0 (latW n₀ s₀) (latHatMat P) (fun j => latHatVec (ψ j))
  have hpow : μ ^ (5 / 2 : ℝ) = μ * μ ^ (3 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hμ, Real.rpow_one]
  have h3 : n - V * (μ ^ (3 / 2 : ℝ) * (L13 + (ε' * ballVol R + defect R δ ε))) ≤ Q / μ := by
    have := mul_le_mul_of_nonneg_left (add_le_add_left hneg (μ ^ (3 / 2 : ℝ) * defect R δ ε)) hV
    have e : V * (μ ^ (3 / 2 : ℝ) * (L13 + ε' * ballVol R) + μ ^ (3 / 2 : ℝ) * defect R δ ε) =
        V * (μ ^ (3 / 2 : ℝ) * (L13 + (ε' * ballVol R + defect R δ ε))) := by ring
    linarith
  rw [le_div_iff₀ hμ] at h3
  rw [hpow]
  linarith

/-- The lower bound for the form of equation (5.2) with the weight `w` of the bounded form. -/
theorem pair_lower (n₀ : ℕ) (hn : 1 ≤ n₀) (ε₀ : ℝ) (hε₀ : 0 < ε₀) : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
      η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
      ∀ (n : ℕ) (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin n → Z3 → Fin 2 → ℂ), (∀ x, IsProj (P x)) →
        (Summable fun x => (P x).trace.re) → IsLatFrame P ψ →
        μ * n - (L13 + ε₀) * μ ^ (5 / 2 : ℝ) * ∑' x, (P x).trace.re ≤
          pairQ volume theta0 (latW n₀ s₀) (latHatMat P) (fun j => latHatVec (ψ j)) := by
  obtain ⟨Rc, hRc, ηc, hηc, Hc⟩ := wS_coercive n₀ hn 300
  obtain ⟨Rt, hRt, Ht⟩ := rhoTail_small (ε := ε₀ / 90) (by positivity)
  set R := max Rc Rt with hRdef
  have hR : 1 ≤ R := hRc.trans (le_max_left _ _)
  have htail : rhoTail R ≤ ε₀ / 90 := Ht R (le_max_right _ _)
  set v := ballVol R with hv
  have hv0 : 0 ≤ v := ballVol_nonneg R
  have hc1 : ∀ c : ℝ, 0 < c → ε₀ / (c * (v + 1)) * v ≤ ε₀ / c := by
    intro c hc
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hc]
    nlinarith [mul_pos hε₀ hc]
  set δ := min 1 (ε₀ / (3 * (v + 1))) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδv : δ * v ≤ ε₀ / 3 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hv0).trans (hc1 3 (by norm_num))
  set ε := min 1 (ε₀ / (66 * (v + 1))) with hεdef
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hεv : ε * v ≤ ε₀ / 66 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hv0).trans (hc1 66 (by norm_num))
  have hdef : defect R δ ε ≤ 2 * ε₀ / 3 := by
    unfold defect
    rw [← hv]
    nlinarith
  set ε' := ε₀ / (3 * (v + 1)) with hε'def
  have hε' : 0 < ε' := by positivity
  have hε'v : ε' * v ≤ ε₀ / 3 := hc1 3 (by norm_num)
  obtain ⟨M, hM1, HM⟩ := hB_large R ε hR hε (min_le_left _ _)
  obtain ⟨RM, hRM, ηM, hηM, HcM⟩ := wS_coercive n₀ hn M
  set S := 2 * R + RM + 1 / ε with hSdef
  have hε1 : 0 < 1 / ε := by positivity
  set A := R + S with hAdef
  have hA : 1 ≤ A := by linarith
  obtain ⟨ε₁, hε₁, HN⟩ := hB_near A δ ε hA hδ hε
  set c := min ε₁ (ε' / (2 * A)) with hcdef
  have hc : 0 < c := lt_min hε₁ (by positivity)
  refine ⟨min (min ηc ηM) (c / (2 * A ^ 2)), by positivity, fun η hη hηη => ?_⟩
  obtain ⟨μc, hμc, Hc⟩ := Hc η hη (hηη.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨μM, hμM, HcM⟩ := HcM η hη (hηη.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hηA : 2 * η * A ^ 2 ≤ c := by
    have := hηη.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨min (min μc μM) ((1 / A) ^ 2), by positivity, fun μ s₀ hμ hμμ hs l1 l2 n P ψ hproj htr hψ => ?_⟩
  have Hc := Hc μ s₀ hμ (hμμ.trans ((min_le_left _ _).trans (min_le_left _ _))) hs l1 l2
  have HcM := HcM μ s₀ hμ (hμμ.trans ((min_le_left _ _).trans (min_le_right _ _))) hs l1 l2
  have hsq : Real.sqrt μ ≤ 1 / A := by
    rw [Real.sqrt_le_left (by positivity)]
    exact hμμ.trans (min_le_right _ _)
  have hbox : A < Real.pi / Real.sqrt μ := by
    have h1 : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
    rw [lt_div_iff₀ h1]
    have : A * Real.sqrt μ ≤ A * (1 / A) := mul_le_mul_of_nonneg_left hsq (by linarith)
    rw [mul_one_div_cancel (by linarith)] at this
    linarith [Real.pi_gt_three]
  obtain ⟨ι, _, q, j, hq, h1, h2, h3⟩ := momentum_map hn hs hμ
  have hcl : ∀ t, ‖tx μ t‖ ≤ A → ‖q t - j (tx μ t)‖ ≤ c := by
    intro t ht
    refine (h3 t).trans (le_trans ?_ hηA)
    have a1 : ‖tx μ t‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
    calc 2 * (Real.sqrt μ * (2 ^ n₀ * s₀)) * ‖tx μ t‖ ^ 2 ≤ 2 * η * ‖tx μ t‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 2 * η * A ^ 2 := mul_le_mul_of_nonneg_left a1 (by linarith)
  have H : PairSetup μ R S δ ε q j := by
    refine ⟨hμ, hR, by linarith, hδ, min_le_left _ _, hε, hbox, fun t => ?_, fun t ht => ?_, ?_, ?_⟩
    · rw [h1]; exact wS_le hn hs hμ t
    · rw [h1]; exact Hc t ((le_max_left _ _).trans ht.le)
    · intro t t' D ht ht' hD hD'
      exact HN _ j D (q t) (q t') _ _ ht ht' ((hcl t ht).trans (min_le_left _ _)) ((hcl t' ht').trans (min_le_left _ _)) hD hD'
    · intro t t' D ht ht' hD hD'
      have a1 : ‖q t‖ ≤ R := by
        refine le_trans ?_ ht
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [h1]; exact wS_le hn hs hμ t
      have a2 : M ≤ ‖q t'‖ ^ 2 := by rw [h1]; exact HcM t' (by linarith)
      have := HM _ D (q t) (q t') (j (rho (tx μ t))) (j (rho (tx μ t'))) hD hD' a1 a2
        (by rw [j.norm_map]; exact norm_rho_le_one _)
        (by rw [j.norm_map]; exact norm_rho_small hε (min_le_left _ _) (by linarith))
      rwa [j.norm_map] at this
  have hclose : ∀ t, ‖tx μ t‖ ≤ R → ‖tx μ t‖ ^ 2 - ε' ≤ wS n₀ s₀ μ t := by
    intro t ht
    have ht' : ‖tx μ t‖ ≤ A := by linarith
    have a1 := sq_close (A := A) (y := j (tx μ t)) (by rw [j.norm_map]; exact ht') (hcl t ht')
    rw [j.norm_map, h1] at a1
    have a2 : 2 * A * c ≤ ε' := by
      have : c ≤ ε' / (2 * A) := min_le_right _ _
      rw [le_div_iff₀ (by linarith)] at this
      linarith
    linarith
  have key := pair_lower_of_setup H hq h1 h2 hε'.le hclose n P ψ hproj htr hψ
  have hV : 0 ≤ ∑' x, (P x).trace.re := by
    have D := pairData_lattice P hproj htr ψ hψ (fun _ => 0) measurable_const (fun _ => le_rfl) ⟨0, fun _ => le_rfl⟩
    rw [← D.plancherel.2]
    exact integral_nonneg fun k => by unfold pairZsq; positivity
  have hle : L13 + (ε' * v + defect R δ ε) ≤ L13 + ε₀ := by linarith
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ μ ^ (5 / 2 : ℝ))) hV
  linarith

end HubbardTexture
