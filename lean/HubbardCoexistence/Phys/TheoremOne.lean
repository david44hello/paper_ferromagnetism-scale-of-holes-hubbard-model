-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseSplit
public import HubbardCoexistence.Phys.PhaseLimit
public import HubbardCoexistence.Phys.HubLocal
public import HubbardCoexistence.Phys.MixedStates
import HubbardCoexistence.Phys.TheoremThree
import Mathlib

/-! # Local coexistence (Theorem 1.1) -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open Filter

/-! ### Ground states as ensembles -/

/-- Ground states of both models, pure or mixed, are represented by projected ensembles. -/
theorem ground_ensemble (d : Dim) (m : Model) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ) (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
      IsEvenTorusSize L → U₀ ≤ U → h ≤ torusSites d L → IsTorusGround d L m U h ρ →
      HasEnsemble d L U h C (torusFamily ρ) := by
  cases m with
  | hubbard =>
    obtain ⟨U₀, C, hU₀, hC, H⟩ := hub_ground_ensemble d
    refine ⟨U₀, C, hU₀, hC, fun L _ U h ρ hL hU hh hρ => ?_⟩
    obtain ⟨n, w, ψ, hw0, hw1, hψ, rfl⟩ := ground_state_mixture _ _ ρ hρ
    exact hasEnsemble_mixture w hw0 hw1 _ fun i => H L U h (ψ i) hL hU hh (hψ i)
  | tJ =>
    obtain ⟨U₀, C, hU₀, hC, H⟩ := tj_ground_ensemble d
    refine ⟨U₀, C, hU₀, hC, fun L _ U h ρ hL hU hh hρ => ?_⟩
    obtain ⟨n, w, ψ, hw0, hw1, hψ, rfl⟩ := ground_state_mixture _ _ ρ hρ
    exact hasEnsemble_mixture w hw0 hw1 _ fun i => H L U h (ψ i) hL hU hh (hψ i)

/-! ### Orders of magnitude -/

/-- `U = 4 R^{d+2}`. -/
lemma U_eq_polaronR (d : Dim) {U : ℝ} (hU : 0 < U) (hR : 0 < polaronR d U) :
    U = 4 * polaronR d U ^ (d.toNat + 2) := by
  have hinv := exchangeJ_eq_inv_pow d hU
  have hp : 0 < polaronR d U ^ (d.toNat + 2) := by positivity
  field_simp at hinv
  linarith

/-- At scaled density near `c` the ensemble error `C (N/U² + h/U)` is small against `J N` and `h`. -/
lemma ensemble_error_small (d : Dim) (C c ε : ℝ) (hC : 0 < C) (hc : 0 < c) (hε : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ (L h : ℕ) (U : ℝ), 0 < L → 0 < U → R₀ ≤ polaronR d U →
      |holeDensity d L h * polaronR d U ^ d.toReal - c| ≤ c / 2 →
      C * ((torusSites d L : ℝ) / U ^ 2 + h / U) ≤ ε * exchangeJ U * (L : ℝ) ^ d.toNat ∧
      C * ((torusSites d L : ℝ) / U ^ 2 + h / U) ≤ ε * h := by
  refine ⟨max 1 (max (C * (1 + 2 * c) / ε) (C * (2 / c + 1) / ε)), le_max_left _ _, ?_⟩
  intro L h U hL hU hR hd
  have hR1 : 1 ≤ polaronR d U := (le_max_left _ _).trans hR
  have hR2 : C * (1 + 2 * c) ≤ polaronR d U * ε :=
    (div_le_iff₀ hε).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hR))
  have hR3 : C * (2 / c + 1) ≤ polaronR d U * ε :=
    (div_le_iff₀ hε).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hR))
  have hUeq := U_eq_polaronR d hU (by linarith)
  set R := polaronR d U with hRdef
  have hRpos : 0 < R := by linarith
  have hN : (torusSites d L : ℝ) = (L : ℝ) ^ d.toNat := by simp [torusSites]
  rw [hN]
  have hNpos : 0 < (L : ℝ) ^ d.toNat := by positivity
  rw [holeDensity, hN, ← dim_cast, Real.rpow_natCast] at hd
  set N := (L : ℝ) ^ d.toNat with hNdef
  have hRd : 0 < R ^ d.toNat := by positivity
  have hRdU : R ^ d.toNat ≤ U := by
    rw [hUeq, pow_add]
    nlinarith [one_le_pow₀ hR1 (n := 2)]
  have hRU : R ≤ U := by
    have : R ≤ R ^ (d.toNat + 2) := le_self_pow₀ hR1 (by omega)
    nlinarith
  have hRRd : R ≤ R ^ d.toNat := le_self_pow₀ hR1 (by have := dim_two_le d; omega)
  have hx : (h : ℝ) / N * R ^ d.toNat = h * R ^ d.toNat / N := by ring
  rw [hx] at hd
  have hlo : c / 2 * N ≤ h * R ^ d.toNat := by
    rw [← le_div_iff₀ hNpos]; linarith [(abs_le.mp hd).1]
  have hhi : h * R ^ d.toNat ≤ 3 * c / 2 * N := by
    rw [← div_le_iff₀ hNpos]; linarith [(abs_le.mp hd).2]
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hhR : h * R ≤ 2 * c * N := by
    have : h * R ≤ h * R ^ d.toNat := by gcongr
    nlinarith
  constructor
  · have e1 : C * (N / U ^ 2 + h / U) = (C * (N / U + h)) / U := by field_simp
    have e2 : ε * exchangeJ U * N = (4 * ε * N) / U := by unfold exchangeJ; ring
    rw [e1, e2]
    refine div_le_div_of_nonneg_right (le_of_mul_le_mul_right ?_ hRpos) hU.le
    have h1 : N / U * R ≤ N := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hU]; gcongr
    calc C * (N / U + h) * R = C * (N / U * R + h * R) := by ring
      _ ≤ C * (N + 2 * c * N) := by gcongr
      _ = C * (1 + 2 * c) * N := by ring
      _ ≤ R * ε * N := by gcongr
      _ ≤ 4 * ε * N * R := by nlinarith [mul_pos (mul_pos hRpos hε) hNpos]
  · have h1 : N ≤ 2 / c * h * U := by
      have h2 : c / 2 * N ≤ h * U := hlo.trans (by gcongr)
      calc N = 2 / c * (c / 2 * N) := by field_simp
        _ ≤ 2 / c * (h * U) := by gcongr
        _ = 2 / c * h * U := by ring
    have h3 : N / U ^ 2 ≤ 2 / c * h / U := by
      rw [div_le_div_iff₀ (by positivity) hU]
      calc N * U ≤ 2 / c * h * U * U := by gcongr
        _ = 2 / c * h * U ^ 2 := by ring
    calc C * (N / U ^ 2 + h / U) ≤ C * (2 / c * h / U + h / U) := by gcongr
      _ = C * (2 / c + 1) * h / U := by ring
      _ ≤ R * ε * h / U := by gcongr
      _ = ε * h * (R / U) := by ring
      _ ≤ ε * h * 1 := by gcongr; exact (div_le_one hU).mpr hRU
      _ = ε * h := mul_one _

/-! ### Windows on large tori -/

/-- A fixed window embeds into every sufficiently large torus. -/
lemma window_injective {d : ℕ} (W : Window d) : ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    Function.Injective fun i : W => toTorus L i.1 := by
  refine ⟨(∑ x ∈ W, ∑ y ∈ W, ∑ j, (x j - y j).natAbs) + 1, fun L hL x y hxy => ?_⟩
  refine Subtype.ext (funext fun j => ?_)
  have h1 : ((x.1 j : ℤ) : ZMod L) = ((y.1 j : ℤ) : ZMod L) := congrFun hxy j
  have h2 : (L : ℤ) ∣ x.1 j - y.1 j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h1, sub_self]
  have h3 : (x.1 j - y.1 j).natAbs < L := by
    refine lt_of_le_of_lt ?_ (Nat.lt_of_succ_le hL)
    calc (x.1 j - y.1 j).natAbs ≤ ∑ j, (x.1 j - y.1 j).natAbs :=
          Finset.single_le_sum (f := fun j => (x.1 j - y.1 j).natAbs) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)
      _ ≤ ∑ y ∈ W, ∑ j, (x.1 j - y j).natAbs :=
          Finset.single_le_sum (f := fun y : Fin d → ℤ => ∑ j, (x.1 j - y j).natAbs)
            (fun _ _ => Nat.zero_le _) y.2
      _ ≤ _ :=
          Finset.single_le_sum (f := fun x : Fin d → ℤ => ∑ y ∈ W, ∑ j, (x j - y j).natAbs)
            (fun _ _ => Nat.zero_le _) x.2
  have h4 := Int.eq_zero_of_abs_lt_dvd h2 (by rw [Int.abs_eq_natAbs]; exact_mod_cast h3)
  omega

/-- The average over the torus is bounded by a uniform bound. -/
lemma norm_average_le {d L : ℕ} [NeZero L] (a : Site d L → ℂ) (B : ℝ) (ha : ∀ x, ‖a x‖ ≤ B) :
    ‖((L : ℂ) ^ d)⁻¹ * ∑ x, a x‖ ≤ B := by
  have hL : 0 < (L : ℝ) ^ d := by have := NeZero.pos L; positivity
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ hL]
  calc ‖∑ x, a x‖ ≤ ∑ x : Site d L, B := (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ha x)
    _ = (L : ℝ) ^ d * B := by
      rw [Finset.sum_const, Finset.card_univ, card_site, nsmul_eq_mul]; push_cast; rfl

/-- The two-phase conditions are monotone in the error. -/
lemma IsPhaseSplit.mono {d L l n : ℕ} [NeZero L] {η η' p : ℝ} {Ψ : Fin n → TJConf (Site d L) → ℂ}
    {low : Fin n → Finset (Fin d → Fin (L + 1))} (h : IsPhaseSplit d L l η p Ψ low) (hη : η ≤ η') :
    IsPhaseSplit d L l η' p Ψ low := by
  have hle : η * (L : ℝ) ^ d ≤ η' * (L : ℝ) ^ d := by gcongr
  exact ⟨h.norm, h.vac.trans hle, h.frac, h.low_singlets.trans hle, h.high_singlets.trans hle⟩

/-! ### The theorem -/

/-- Joint form of Theorem 1.1. -/
theorem local_coexistence_joint (d : Dim) : ∃ c₀ cl Ch : ℝ, 0 < c₀ ∧ 0 < cl ∧ 0 < Ch ∧
    ∀ (m : Model) (c : ℝ) (S : GroundSequence d m) (ω : LocalFamily d.toNat), 0 < c → c < c₀ →
      Tendsto (fun n => polaronR d (S.U n)) atTop atTop →
      Tendsto (fun n => (S.L n : ℝ) / polaronR d (S.U n)) atTop atTop →
      Tendsto (fun n => holeDensity d (S.L n) (S.h n) * polaronR d (S.U n) ^ d.toReal) atTop
        (nhds c) →
      LocalTendsto S.family ω →
      ∃ p : ℝ, cl * c ≤ p ∧ p ≤ Ch * c ∧ Ch * c < 1 ∧ IsCoexistenceMixture d p ω := by
  obtain ⟨c₀, cl, Ch, hc₀, hcl, hCh, hlt, hsplit⟩ := phase_split d
  refine ⟨c₀, cl, Ch, hc₀, hcl, hCh, fun m c S ω hc hcc hR hLR hdens hω => ?_⟩
  have hhi : Ch * c < 1 := lt_of_le_of_lt (by gcongr) hlt
  obtain ⟨U₀, C, hU₀, hC, hens⟩ := ground_ensemble d m
  suffices H : ∃ p : ℝ, cl * c ≤ p ∧ p ≤ Ch * c ∧ IsCoexistenceMixture d p ω by
    obtain ⟨p, h1, h2, h3⟩ := H
    exact ⟨p, h1, h2, hhi, h3⟩
  refine mixture_of_splits d (cl * c) (Ch * c) (by positivity) hhi ω fun η T hη => ?_
  -- the accuracy of the splitting
  obtain ⟨B, hB1, hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ W ∈ T, (W.card : ℝ) ≤ B := by
    refine ⟨∑ W ∈ T, (W.card : ℝ) + 1,
      le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _), fun W hW => ?_⟩
    have := Finset.single_le_sum (f := fun W : Window d.toNat => (W.card : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hW
    linarith
  have hB0 : 0 < B := by linarith
  set ε : ℝ := min (η / 3) (1 / B) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε3 : ε ≤ η / 3 := min_le_left _ _
  have hεB : B ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    calc B * ε ≤ B * (1 / B) := by gcongr; exact min_le_right _ _
      _ = 1 := by field_simp
  obtain ⟨R₀, M₀, δ₀, -, -, hδ₀, hmain⟩ := hsplit c ε hc hcc hε
  obtain ⟨R₁, -, hsmall⟩ := ensemble_error_small d C c δ₀ hC hc hδ₀
  obtain ⟨R₂, hR₂, hlarge⟩ := large_U_of_large_R d (max U₀ (3 * (C * B) / η))
  -- a large index
  have ev1 := hR.eventually_ge_atTop (max R₀ (max R₁ R₂))
  have ev2 := hLR.eventually_ge_atTop M₀
  have ev3 : ∀ᶠ n in atTop, |holeDensity d (S.L n) (S.h n) * polaronR d (S.U n) ^ d.toReal - c| <
      min δ₀ (c / 2) := by
    have := Metric.tendsto_nhds.mp hdens (min δ₀ (c / 2)) (lt_min hδ₀ (by positivity))
    simpa only [Real.dist_eq] using this
  have hLtop : Tendsto (fun n => (S.L n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hLR
    filter_upwards [hR.eventually_ge_atTop 1] with n hn
    exact div_le_self (Nat.cast_nonneg _) hn
  have ev4 : ∀ᶠ n in atTop, ∀ W ∈ T, Function.Injective fun i : W => toTorus (S.L n) i.1 := by
    rw [Filter.eventually_all_finset]
    intro W _
    obtain ⟨L₀, hL₀⟩ := window_injective W
    filter_upwards [hLtop.eventually_ge_atTop (L₀ : ℝ)] with n hn
    exact hL₀ _ (by exact_mod_cast hn)
  have ev5 : ∀ᶠ n in atTop, ∀ W ∈ T, ∀ σ τ : W → Fin 2,
      ‖ω W σ τ - S.family n W σ τ‖ ≤ η / 3 := by
    rw [Filter.eventually_all_finset]
    intro W _
    rw [Filter.eventually_all]
    intro σ
    rw [Filter.eventually_all]
    intro τ
    filter_upwards [Metric.tendsto_nhds.mp (hω W σ τ) (η / 3) (by positivity)] with n hn
    rw [dist_comm, dist_eq_norm] at hn
    exact hn.le
  obtain ⟨n, h1, h2, h3, h4, h5⟩ :=
    (ev1.and (ev2.and (ev3.and (ev4.and ev5)))).exists
  have : NeZero (S.L n) := S.ne n
  have hU := S.U_pos n
  have hRge0 : R₀ ≤ polaronR d (S.U n) := (le_max_left _ _).trans h1
  have hRge1 : R₁ ≤ polaronR d (S.U n) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans h1)
  have hRge2 : R₂ ≤ polaronR d (S.U n) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans h1)
  have hRpos : 0 < polaronR d (S.U n) := by linarith
  have hUl := hlarge (S.U n) hU hRge2
  have hUU : U₀ ≤ S.U n := (le_max_left _ _).trans hUl
  have hCB : C * B / S.U n ≤ η / 3 := by
    have := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hUl)
    rw [div_le_iff₀ hU]
    linarith
  have hML : M₀ * polaronR d (S.U n) ≤ S.L n := (le_div_iff₀ hRpos).mp h2
  obtain ⟨he1, he2⟩ := hsmall (S.L n) (S.h n) (S.U n) (NeZero.pos _) hU hRge1
    (h3.le.trans (min_le_right _ _))
  -- the ensemble and its splitting
  obtain ⟨N, Φ, k, hsupp, hnorm, hen1, hen2, hk, hwin⟩ :=
    hens (S.L n) (S.U n) (S.h n) (S.ρ n) (S.even_size n) hUU (S.h_le n) (S.ground n)
  obtain ⟨l, n', Ψ, low, p, hl1, hl2, hp1, hp2, hΨ, hcmp⟩ :=
    hmain (S.L n) (S.U n) (S.h n) N Φ k (S.even_size n) hU hRge0 hML (S.h_le n)
      (h3.le.trans (min_le_left _ _)) hsupp hnorm (hen1.trans (by gcongr))
      (hen2.trans (by gcongr)) (hk.trans he2)
  have hεη : ε ≤ η := by linarith
  refine ⟨S.L n, S.ne n, l, n', Ψ, low, p, (one_div_le_one_div_of_le hε hεη).trans hl1,
    hl2.trans (by gcongr), hp1, hp2, hΨ.mono hεη, fun W hW σ τ => ?_⟩
  have t1 := h5 W hW σ τ
  have t2 : ‖S.family n W σ τ - (((S.L n : ℕ) : ℂ) ^ d.toNat)⁻¹ *
      ∑ x, ∑ i, windowMat (Φ i) x W σ τ‖ ≤ η / 3 := by
    refine (hwin W σ τ (h4 W hW)).trans (le_trans ?_ hCB)
    gcongr
    exact hB W hW
  have t3 : ‖(((S.L n : ℕ) : ℂ) ^ d.toNat)⁻¹ * ∑ x, ∑ i, windowMat (Φ i) x W σ τ -
      (((S.L n : ℕ) : ℂ) ^ d.toNat)⁻¹ * ∑ x, ∑ i, windowMat (Ψ i) x W σ τ‖ ≤ η / 3 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine norm_average_le _ _ fun x => ?_
    rw [norm_sub_rev]
    exact (hcmp x W σ τ (h4 W hW) ((hB W hW).trans hεB)).trans hε3
  calc _ = ‖(ω W σ τ - S.family n W σ τ) + (S.family n W σ τ - (((S.L n : ℕ) : ℂ) ^ d.toNat)⁻¹ *
          ∑ x, ∑ i, windowMat (Φ i) x W σ τ) + ((((S.L n : ℕ) : ℂ) ^ d.toNat)⁻¹ *
          ∑ x, ∑ i, windowMat (Φ i) x W σ τ - (((S.L n : ℕ) : ℂ) ^ d.toNat)⁻¹ *
          ∑ x, ∑ i, windowMat (Ψ i) x W σ τ)‖ := by congr 1; ring
    _ ≤ η / 3 + η / 3 + η / 3 := norm_add₃_le.trans (add_le_add (add_le_add t1 t2) t3)
    _ = η := by ring

/-- Iterated form of Theorem 1.1. -/
theorem local_coexistence_iterated (d : Dim) : ∃ c₀ cl Ch : ℝ, 0 < c₀ ∧ 0 < cl ∧ 0 < Ch ∧
    ∀ (m : Model) (c : ℝ) (δ U : ℕ → ℝ) (ω : ℕ → LocalFamily d.toNat) (ω' : LocalFamily d.toNat),
      0 < c → c < c₀ → (∀ k, 0 < U k ∧ 0 < δ k ∧ IsThermoLimit d m (δ k) (U k) (ω k)) →
      Tendsto (fun k => polaronR d (U k)) atTop atTop →
      Tendsto (fun k => δ k * polaronR d (U k) ^ d.toReal) atTop (nhds c) →
      LocalTendsto ω ω' →
      ∃ p : ℝ, cl * c ≤ p ∧ p ≤ Ch * c ∧ Ch * c < 1 ∧ IsCoexistenceMixture d p ω' := by
  obtain ⟨c₀, cl, Ch, hc₀, hcl, hCh, hjoint⟩ := local_coexistence_joint d
  exact ⟨c₀, cl, Ch, hc₀, hcl, hCh, iterated_of_joint d c₀ cl Ch hjoint⟩

end HubbardCoexistence.Phys
