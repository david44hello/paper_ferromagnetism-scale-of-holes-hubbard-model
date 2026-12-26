-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Defs
public import HubbardFerro.Excess.LatticeJ
public import HubbardFerro.Total.Section3
public import HubbardFerro.Total.RetainedExcess
public import HubbardFerro.Holes.TraceNorm
public import HubbardFerro.Holes.CARAndDPP
public import HubbardFerro.Spins.Section43
public import HubbardFerro.Hubbard.Section44
public import HubbardFerro.Sec45.EveryDistance
public import HubbardCoexistence.Phys.LocalGauge
public import HubbardCoexistence.Phys.Bridge
public import HubbardCoexistence.Phys.PhaseMeasure
public import HubbardCoexistence.Phys.PhaseMeasure.Abstract
public import HubbardCoexistence.Phys.PhaseMeasure.Hopping
public import HubbardCoexistence.Phys.PhaseMeasure.Cells
public import HubbardCoexistence.Phys.PhaseMeasure.Window
public import HubbardCoexistence.Phys.PhaseCells
public import HubbardCoexistence.Phys.OpenPlaquette
public import HubbardCoexistence.Phys.DropletKinetic
public import HubbardPlane.Main.States
public import HubbardPlane.Limit.PairTerm
public import HubbardTexture.Main.States
public import HubbardDoping.Main.Bridge
public import HubbardDoping.Main.Infinite

import all HubbardFerro.Typical.Section41Front
import all HubbardFerro.Typical.Section41Mid
import all HubbardFerro.Typical.Section41Back
import all HubbardFerro.Typical.Section41Spin

/-!
# Section 4.1 Ensemble Helpers (Spin Lower Bound and Ensemble Assembly)
-/

@[expose] public section

noncomputable section

namespace HubbardFerro.Assembly

open Filter Topology MeasureTheory HubbardCoexistence HubbardDoping
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ENNReal

section TypicalWindowsEnsemble

open HubbardCoexistence.Phys HubbardCoexistence.Phys.Measurement HubbardDoping.Spin HubbardDoping.Body
  HubbardFerro.Excess HubbardTexture
open scoped Matrix ComplexConjugate

private lemma hhl_clean_alg
    {M_F A_outer t t₁ t₂ C_Kk C_Kmax C_vol C_21 c_lim fD mF_half mF_inv dR ℓ ζ sqζ N nsq W h ρ T_ε ε_tail Hk B_lin Xk D_μ D_F cW cN R_d R_d2 ε_tol S_τ lhs evA G_W G_N W_8 : ℝ}
    (hhl : lhs ≤ 2 * M_F * evA + 2 * M_F * ζ * N * nsq + M_F * ((8 * S_τ + (4 + C_Kk) * t) * N * nsq +
      (1 / t + C_Kk) * ((3 * t₁) * W * h * nsq + (3 * t₁ * W * ρ + W * T_ε + (1 / (2 * t₁)) * (8 * ρ * W * (dR * (ℓ / 2) * sqζ))) * N * nsq +
        (1 / (2 * t₁)) * W * Hk + (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) * W * B_lin + ρ * ((9 / (2 * t₁) + 1) * G_W + G_N) * (Xk / D_μ)) +
      C_Kk / (4 * t) * (12 * W * B_lin + W * Hk)))
    (hvol_scaled : 2 * M_F * evA ≤ 2 * M_F * (W * Hk + 5 * W * B_lin + W_8))
    (hstep1 : M_F * (1 / t + C_Kk) * ((3 * t₁) * W * h * nsq + (3 * t₁ * W * ρ + W * T_ε + (1 / (2 * t₁)) * (8 * ρ * W * (dR * (ℓ / 2) * sqζ))) * N * nsq +
        (1 / (2 * t₁)) * W * Hk + (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) * W * B_lin + ρ * ((9 / (2 * t₁) + 1) * G_W + G_N) * (Xk / D_μ)) ≤
      A_outer * ((3 * t₁) * W * h * nsq + (3 * t₁ * W * ρ + W * T_ε + (1 / (2 * t₁)) * (8 * ρ * W * (dR * (ℓ / 2) * sqζ))) * N * nsq +
        (1 / (2 * t₁)) * W * Hk + (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) * W * B_lin + ρ * ((9 / (2 * t₁) + 1) * G_W + G_N) * (Xk / D_μ)))
    (hstep2 : M_F * (C_Kk / (4 * t)) * (12 * W * B_lin + W * Hk) ≤ M_F * (C_Kmax / (4 * t)) * (12 * W * B_lin + W * Hk))
    (hB_total : (A_outer * (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t)) * 12 + 10 * M_F) * (W * B_lin) ≤
      (A_outer * (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t)) * 12 + 10 * M_F) *
        (C_vol * C_21 * (t₂ * (2 * mF_half) * N * nsq + (1 / (4 * t₂) + 1) * mF_inv * (Xk / R_d2))))
    (hWh_s : A_outer * (3 * t₁) * (W * h * nsq) ≤ A_outer * (3 * t₁) * (C_vol * (2 * c_lim) * N * nsq))
    (hWρ_s : A_outer * (3 * t₁) * (W * ρ * (N * nsq)) ≤ A_outer * (3 * t₁) * (C_vol * (2 * fD) * (N * nsq)))
    (hWtail_s : A_outer * ((W * T_ε) * (N * nsq)) ≤ A_outer * (C_vol * ε_tail * (N * nsq)))
    (hWζ_s : A_outer * (1 / (2 * t₁)) * 8 * (W * ρ * (dR * (ℓ / 2) * sqζ * N * nsq)) ≤
      A_outer * (1 / (2 * t₁)) * 8 * (C_vol * (2 * fD) * (dR * (ℓ / 2) * sqζ * N * nsq)))
    (hmagW_s1 : A_outer * (9 / (2 * t₁) + 1) * (ρ * G_W * (Xk / D_μ)) ≤ A_outer * (9 / (2 * t₁) + 1) * ((2 * fD) * cW / D_F * (Xk / R_d2)))
    (hmagN_s : A_outer * (ρ * G_N * (Xk / D_μ)) ≤ A_outer * ((2 * fD) * cN / D_F * (Xk / R_d2)))
    (hmagW_s2 : 2 * M_F * W_8 ≤ 16 * M_F * (2 * fD * cW / D_F * (Xk / R_d2)))
    (hHk_s : (2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t))) * (W * Hk) ≤
      (2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t))) * (C_vol * R_d * Hk))
    (hpiece_τ_s : 8 * M_F * S_τ * (N * nsq) ≤ ε_tol / 16 * (N * nsq))
    (hpiece_t_s : M_F * ((4 + C_Kk) * t) * (N * nsq) ≤ ε_tol / 16 * (N * nsq))
    (hpiece_t1_s : A_outer * (3 * t₁ * C_vol * (2 * c_lim + 2 * fD)) * (N * nsq) ≤ ε_tol / 16 * (N * nsq))
    (hpiece_t2_s : (A_outer * (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t)) * 12 + 10 * M_F) * C_vol *
      (C_21 * (t₂ * (2 * mF_half))) * (N * nsq) ≤ ε_tol / 16 * (N * nsq))
    (hpiece_tail_s : A_outer * (C_vol * ε_tail) * (N * nsq) ≤ ε_tol / 16 * (N * nsq))
    (hζ1_s : 2 * M_F * N * nsq * ζ ≤ 2 * M_F * N * nsq * (ζ + sqζ))
    (hζ2_s : A_outer * (1 / (2 * t₁)) * (8 * (2 * fD) * C_vol * (dR * (ℓ / 2))) * N * nsq * sqζ ≤
      A_outer * (1 / (2 * t₁)) * (8 * (2 * fD) * C_vol * (dR * (ℓ / 2))) * N * nsq * (ζ + sqζ)) :
    lhs ≤ (ε_tol / 16 + ε_tol / 16 + ε_tol / 16 + ε_tol / 16 + ε_tol / 16 +
      (2 * M_F + A_outer * (1 / (2 * t₁)) * (8 * (2 * fD) * C_vol * (dR * (ℓ / 2)))) * (ζ + sqζ)) * N * nsq +
      (2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t))) * C_vol * R_d * Hk +
      ((A_outer * (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t)) * 12 + 10 * M_F) * C_vol *
        (C_21 * (1 / (4 * t₂) + 1) * mF_inv) +
        (A_outer * (2 * fD) * ((9 / (2 * t₁) + 1) * cW + cN) + 16 * M_F * (2 * fD) * cW) / D_F) * (Xk / R_d2) := by
  have hr1 : 2 * M_F * evA + 2 * M_F * ζ * N * nsq + M_F * ((8 * S_τ + (4 + C_Kk) * t) * N * nsq +
      (1 / t + C_Kk) * ((3 * t₁) * W * h * nsq + (3 * t₁ * W * ρ + W * T_ε + (1 / (2 * t₁)) * (8 * ρ * W * (dR * (ℓ / 2) * sqζ))) * N * nsq +
        (1 / (2 * t₁)) * W * Hk + (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) * W * B_lin + ρ * ((9 / (2 * t₁) + 1) * G_W + G_N) * (Xk / D_μ)) +
      C_Kk / (4 * t) * (12 * W * B_lin + W * Hk)) =
      2 * M_F * evA + 2 * M_F * N * nsq * ζ + 8 * M_F * S_τ * (N * nsq) + M_F * ((4 + C_Kk) * t) * (N * nsq) +
      M_F * (1 / t + C_Kk) * ((3 * t₁) * W * h * nsq + (3 * t₁ * W * ρ + W * T_ε + (1 / (2 * t₁)) * (8 * ρ * W * (dR * (ℓ / 2) * sqζ))) * N * nsq +
        (1 / (2 * t₁)) * W * Hk + (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) * W * B_lin + ρ * ((9 / (2 * t₁) + 1) * G_W + G_N) * (Xk / D_μ)) +
      M_F * (C_Kk / (4 * t)) * (12 * W * B_lin + W * Hk) := by ring
  have hr2 : 2 * M_F * (W * Hk + 5 * W * B_lin + W_8) +
      A_outer * ((3 * t₁) * W * h * nsq + (3 * t₁ * W * ρ + W * T_ε + (1 / (2 * t₁)) * (8 * ρ * W * (dR * (ℓ / 2) * sqζ))) * N * nsq +
        (1 / (2 * t₁)) * W * Hk + (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) * W * B_lin + ρ * ((9 / (2 * t₁) + 1) * G_W + G_N) * (Xk / D_μ)) +
      M_F * (C_Kmax / (4 * t)) * (12 * W * B_lin + W * Hk) =
      A_outer * (3 * t₁) * (W * h * nsq) + A_outer * (3 * t₁) * (W * ρ * (N * nsq)) + A_outer * ((W * T_ε) * (N * nsq)) +
      A_outer * (1 / (2 * t₁)) * 8 * (W * ρ * (dR * (ℓ / 2) * sqζ * N * nsq)) +
      (2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t))) * (W * Hk) +
      (A_outer * (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t)) * 12 + 10 * M_F) * (W * B_lin) +
      A_outer * (9 / (2 * t₁) + 1) * (ρ * G_W * (Xk / D_μ)) + A_outer * (ρ * G_N * (Xk / D_μ)) + 2 * M_F * W_8 := by ring
  have hr3 : A_outer * (3 * t₁) * (C_vol * (2 * c_lim) * N * nsq) + A_outer * (3 * t₁) * (C_vol * (2 * fD) * (N * nsq)) =
      A_outer * (3 * t₁ * C_vol * (2 * c_lim + 2 * fD)) * (N * nsq) := by ring
  have hr4 : A_outer * (C_vol * ε_tail * (N * nsq)) = A_outer * (C_vol * ε_tail) * (N * nsq) := by ring
  have hr5 : A_outer * (1 / (2 * t₁)) * 8 * (C_vol * (2 * fD) * (dR * (ℓ / 2) * sqζ * N * nsq)) =
      A_outer * (1 / (2 * t₁)) * (8 * (2 * fD) * C_vol * (dR * (ℓ / 2))) * N * nsq * sqζ := by ring
  have hr6 : (A_outer * (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t)) * 12 + 10 * M_F) *
      (C_vol * C_21 * (t₂ * (2 * mF_half) * N * nsq + (1 / (4 * t₂) + 1) * mF_inv * (Xk / R_d2))) =
      (A_outer * (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t)) * 12 + 10 * M_F) * C_vol *
        (C_21 * (t₂ * (2 * mF_half))) * (N * nsq) +
      (A_outer * (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t)) * 12 + 10 * M_F) * C_vol *
        (C_21 * (1 / (4 * t₂) + 1) * mF_inv) * (Xk / R_d2) := by ring
  have hr7 : A_outer * (9 / (2 * t₁) + 1) * ((2 * fD) * cW / D_F * (Xk / R_d2)) +
      A_outer * ((2 * fD) * cN / D_F * (Xk / R_d2)) +
      16 * M_F * (2 * fD * cW / D_F * (Xk / R_d2)) =
      (A_outer * (2 * fD) * ((9 / (2 * t₁) + 1) * cW + cN) + 16 * M_F * (2 * fD) * cW) / D_F * (Xk / R_d2) := by ring
  have hr8 : (ε_tol / 16 + ε_tol / 16 + ε_tol / 16 + ε_tol / 16 + ε_tol / 16 +
      (2 * M_F + A_outer * (1 / (2 * t₁)) * (8 * (2 * fD) * C_vol * (dR * (ℓ / 2)))) * (ζ + sqζ)) * N * nsq +
      (2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t))) * C_vol * R_d * Hk +
      ((A_outer * (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t)) * 12 + 10 * M_F) * C_vol *
        (C_21 * (1 / (4 * t₂) + 1) * mF_inv) +
        (A_outer * (2 * fD) * ((9 / (2 * t₁) + 1) * cW + cN) + 16 * M_F * (2 * fD) * cW) / D_F) * (Xk / R_d2) =
      2 * M_F * N * nsq * (ζ + sqζ) + A_outer * (1 / (2 * t₁)) * (8 * (2 * fD) * C_vol * (dR * (ℓ / 2))) * N * nsq * (ζ + sqζ) +
      5 * (ε_tol / 16 * (N * nsq)) + (2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t))) * (C_vol * R_d * Hk) +
      (A_outer * (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t)) * 12 + 10 * M_F) * C_vol *
        (C_21 * (1 / (4 * t₂) + 1) * mF_inv) * (Xk / R_d2) +
      (A_outer * (2 * fD) * ((9 / (2 * t₁) + 1) * cW + cN) + 16 * M_F * (2 * fD) * cW) / D_F * (Xk / R_d2) := by ring
  linarith only [hhl, hvol_scaled, hstep1, hstep2, hB_total, hWh_s, hWρ_s, hWtail_s, hWζ_s,
    hmagW_s1, hmagN_s, hmagW_s2, hHk_s, hpiece_τ_s, hpiece_t_s, hpiece_t1_s, hpiece_t2_s, hpiece_tail_s, hζ1_s, hζ2_s,
    hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8]

set_option maxHeartbeats 2400000 in
/-- Part 1 of Theorem 1.2 ensemble assembly: weak convergence of `holeProcessLaw` to `mixEmpty p μ_dpp`. -/
private lemma assemble_hole_law_from_ensemble (d : Dim) (m_F c_lim p ℓ : ℝ)
    (hm_F : 0 < m_F) (hc_lim : 0 < c_lim) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hℓ : 0 < ℓ)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (R : ℕ → ℝ) (hRpos : ∀ n, 0 < R n)
    (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n) atTop atTop)
    (hc_tend : Tendsto (fun n => holeDensity d (L n) (h n) * (R n) ^ d.toReal) atTop (𝓝 c_lim))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (hpos : ∀ n, (ρ n).IsPositive) (htr : ∀ n, LinearMap.trace ℂ _ (ρ n) = 1)
    (μ_dpp : ProbabilityMeasure (PointConfig d.toNat ℓ))
    (hμ_dpp : IsDeterminantalProcess d m_F ℓ μ_dpp)
    (hens : ∃ (C_X C_p : ℝ), 0 < C_X ∧ 0 < C_p ∧
      ∀ (ζ : ℝ), 0 < ζ → ζ ≤ 1 →
      ∀ (η_bound : ℕ → ℝ), (∀ k, 0 < η_bound k) →
      ∀ (μ_bound : ℕ → ℝ → ℝ), (∀ k r, 0 < r → 0 < μ_bound k r) →
      ∃ (n₀ : ℕ) (η_scale : ℝ), 1 ≤ n₀ ∧ 0 < η_scale ∧ η_scale ≤ η_bound n₀ ∧
      ∀ (ε_err : ℝ), 0 < ε_err → ∀ᶠ n : ℕ in atTop,
        let μ := m_F * (R n) ^ (-2 : ℤ)
        let N := (torusSites d (L n) : ℝ)
        μ ≤ μ_bound n₀ η_scale ∧
        ∃ (K_ens : ℕ)
          (Φ : Fin K_ens → TJConf (Site d.toNat (L n)) → ℂ)
          (Ω : Fin K_ens → Finset (Site d.toNat (L n)))
          (s₀ l : Fin K_ens → ℕ) (v : Fin K_ens → Site d.toNat (L n))
          (nW M : Fin K_ens → ℕ)
          (c : ∀ k, Fin (nW k) → Site d.toNat (L n))
          (m : ∀ k, Fin (nW k) → Fin d.toNat → ℕ)
          (z : ∀ k, Fin (nW k) → Site d.toNat (L n) → ℝ),
          (∀ k, 1 ≤ s₀ k ∧ η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ k : ℝ)) ∧
            Real.sqrt μ * (2 ^ n₀ * (s₀ k : ℝ)) ≤ η_scale ∧
            1 ≤ l k ∧ 10 * l k ≤ L n ∧ (l k : ℝ) * (1 / R n) ≤ ζ) ∧
          (∀ k, SuppOn (fun η => (holes η).card = h n) (Φ k)) ∧
          (∑ k, nsq (Φ k)) = 1 ∧
          (∀ X, holeSetProb (ρ n) X = ∑ k, sqn (holeVec (Φ k) X)) ∧
          (∀ W : Finset (Site d.toNat (L n)),
            |stateExpect (boxSpinSq W) (ρ n) - ∑ k, tjBoxSpinSq W (Φ k)| ≤ ε_err * (W.card : ℝ) ^ 2) ∧
          (∀ W : Finset (Site d.toNat (L n)),
            |stateExpect (hasHoleOp W * boxSpinSq W) (ρ n) - ∑ k, tjEventASpinSq W (Φ k)| ≤ ε_err * (W.card : ℝ) ^ 2) ∧
          (∀ W : Finset (Site d.toNat (L n)),
            stateExpect (hasHoleOp W) (ρ n) = ∑ k, tjEventAProb W (Φ k)) ∧
          (∀ k, 2 * M k + 2 ≤ L n ∧ (∀ α j, m k α j ≤ M k) ∧
            (∀ α x, z k α x ≠ 0 → ∃ u : Fin d.toNat → ℕ, (∀ j, 1 ≤ u j ∧ u j + 1 < m k α j) ∧ x = torPt (c k α) u) ∧
            (∀ x, ∑ α, z k α x ^ 2 = 1) ∧
            (∀ x a, ∑ α, (z k α (x + Pi.single a 1) - z k α x) ^ 2 ≤ ζ * (1 / R n) ^ 2) ∧
            (∑ α, ((boxPts (m k α)).card : ℝ)) ≤ (1 + ζ) * N ∧
            (∑ α, (((boxPts (m k α)).filter fun u => torPt (c k α) u ∈ Ω k).card : ℝ)) ≤ (1 + ζ) * ((Ω k).card : ℝ) ∧
            Integrable (fun ω => labelWeight (l k) (v k) (holeVec (Φ k)) ω *
              ∑ α : Fin (nW k), excessX d n₀ (s₀ k) μ (winOmega (Ω k) (c k α) (m k α))
                (fun u => cbarD (l k) (v k) ω (torChD (c k α) u))
                (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ k)) (Ω k) (c k α) (m k α) (z k α) ω))
              (allMeasure (Site d.toNat (L n)) (Site d.toNat (L n)))) ∧
          (∑ k, ∑ x ∈ (Ω k)ᶜ, vacProb x (Φ k)) ≤ ε_err * (h n : ℝ) ∧
          (∑ k, ∫ ω, labelWeight (l k) (v k) (holeVec (Φ k)) ω *
            ∑ α : Fin (nW k), excessX d n₀ (s₀ k) μ (winOmega (Ω k) (c k α) (m k α))
              (fun u => cbarD (l k) (v k) ω (torChD (c k α) u))
              (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ k)) (Ω k) (c k α) (m k α) (z k α) ω)
            ∂allMeasure (Site d.toNat (L n)) (Site d.toNat (L n))) ≤
            C_X * (ζ + ε_err) * N * (R n) ^ (-(d.toReal + 2)) ∧
          |((∑ k, ((Ω k).card : ℝ) * nsq (Φ k)) / N) - p| ≤ C_p * (ζ + Real.sqrt ζ + ε_err)) :
    Tendsto (fun n => holeProcessLaw d (L n) (R n) ℓ (hRpos n) (ρ n) (hpos n) (htr n))
      atTop (𝓝 (mixEmpty p hp0 hp1 μ_dpp)) := by
  obtain ⟨C_X, C_p, hCX, hCp, hens⟩ := hens
  obtain ⟨c₁, C_21, hc₁, hC21, hL21_raw⟩ := Excess.lemma_2_1_proved d
  obtain ⟨C_22, hC22, hL22_raw⟩ := Excess.lemma_2_2_proved d
  have hd_pos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hd_eq : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
  have hρ_mF_pos : 0 < fermiDensity d m_F := by
    unfold fermiDensity unitBallVol; cases d <;> positivity
  have hR_pow_eq : ∀ r : ℝ, 0 < r → r ^ d.toReal = r ^ d.toNat := fun r hr => by
    rw [← hd_eq, Real.rpow_natCast]
  have hμ_half : ∀ r : ℝ, 0 < r → (m_F * r ^ (-2 : ℤ)) ^ (d.toReal / 2) =
      m_F ^ (d.toReal / 2) * (r ^ d.toNat)⁻¹ := fun r hr => by
    rw [Real.mul_rpow hm_F.le (by positivity), ← Real.rpow_intCast r (-2 : ℤ), ← Real.rpow_mul hr.le,
      show ((-2 : ℤ) : ℝ) * (d.toReal / 2) = -d.toReal by push_cast; ring,
      Real.rpow_neg hr.le, hR_pow_eq r hr]
  have hμ_pow : ∀ r : ℝ, 0 < r → (m_F * r ^ (-2 : ℤ)) ^ (1 + d.toReal / 2) =
      m_F ^ (1 + d.toReal / 2) * r ^ (-(d.toReal + 2)) := fun r hr => by
    rw [Real.mul_rpow hm_F.le (by positivity)]
    congr 1
    rw [← Real.rpow_intCast r (-2 : ℤ), ← Real.rpow_mul hr.le]
    congr 1; push_cast; ring
  have hR_d2_eq : ∀ r : ℝ, 0 < r → r ^ (-(d.toReal + 2)) = (r ^ d.toNat)⁻¹ * (r ^ 2)⁻¹ := fun r hr => by
    rw [Real.rpow_neg hr.le, Real.rpow_add hr, hR_pow_eq r hr, Real.rpow_two, mul_inv]
  have hW0_tend := windowBox_card_ratio_tendsto d ℓ hℓ L R hR hLR
  have hN_pos : ∀ n, (0 : ℝ) < (torusSites d (L n) : ℝ) := fun n => by
    unfold torusSites; exact_mod_cast pow_pos (NeZero.pos (L n)) d.toNat
  have hbounds_ex := ensemble_lemma2_bounds d m_F hm_F c₁ C_21 C_22 hc₁ hL21_raw hL22_raw
  refine ?_
  · -- Conclusion 1: Weak convergence to `mixEmpty p hp0 hp1 μ_dpp`
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro F
    rw [Metric.tendsto_atTop]
    intro ε_tol hε_tol
    let M_F : ℝ := max 1 ‖F‖
    have hMF_pos : 0 < M_F := lt_of_lt_of_le one_pos (le_max_left 1 ‖F‖)
    have hF_bd : ∀ ξ, |F ξ| ≤ M_F := fun ξ =>
      (show |F ξ| ≤ ‖F‖ by simpa [Real.norm_eq_abs] using F.norm_coe_le_norm ξ).trans (le_max_right 1 ‖F‖)
    obtain ⟨δ_ρ, R₀_dpp, M₀_dpp, hδ_ρ, hR₀_dpp, hM₀_dpp, hdpp_unif⟩ :=
      qfPointLaw_uniform_dpp d m_F ℓ hm_F hℓ μ_dpp hμ_dpp F (by positivity : 0 < ε_tol / 8)
    -- Step 1: Choose `δ_ρ'` and `M_sub` so `8 * M_F * √τ_K ≤ ε_tol / 16`
    let C_vol : ℝ := 2 * ℓ ^ d.toNat
    have hCvol_pos : 0 < C_vol := by dsimp only [C_vol]; positivity
    let τ_target : ℝ := (ε_tol / (128 * M_F)) ^ 2
    have hτ_pos : 0 < τ_target := by positivity
    let δ_ρ' : ℝ := min δ_ρ (min (fermiDensity d m_F / 2) (τ_target / (8 * C_vol)))
    have hδρ'_pos : 0 < δ_ρ' := lt_min hδ_ρ (lt_min (by positivity) (by positivity))
    let M_sub : ℕ := max 1 ⌈ℓ * Real.sqrt (4 * m_F * d.toReal * fermiDensity d m_F * C_vol / τ_target + 1)⌉₊
    have hMsub1 : 1 ≤ M_sub := le_max_left _ _
    let K_max : ℕ := M_sub ^ d.toNat
    let C_Kmax : ℝ := (8 : ℝ) ^ K_max * (2 * (Nat.factorial K_max : ℝ) * (K_max : ℝ) + 1)
    have hCKmax_pos : 0 < C_Kmax := by dsimp only [C_Kmax]; positivity
    -- Step 2: Choose `t`, `t₁`, `t₂` in strict hierarchy `K_max → t → t₁ → t₂ → (ℓ', ζ) → ε_err`!
    let t : ℝ := ε_tol / (16 * M_F * (4 + C_Kmax))
    have ht_pos : 0 < t := by positivity
    let A_outer : ℝ := M_F * (1 / t + C_Kmax)
    have hAout_pos : 0 < A_outer := by positivity
    let t₁ : ℝ := ε_tol / (16 * A_outer * (3 * C_vol * (2 * c_lim + 2 * fermiDensity d m_F)) + 1)
    have ht₁_pos : 0 < t₁ := by positivity
    let A_B : ℝ := A_outer * (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t)) * 12 + 10 * M_F
    have hAB_pos : 0 < A_B := by positivity
    let t₂ : ℝ := ε_tol / (16 * A_B * C_vol * (C_21 * (2 * m_F ^ (d.toReal / 2))) + 1)
    have ht₂_pos : 0 < t₂ := by positivity
    -- Step 3: Choose `ℓ'` via `fermi_kernel_tail_small`
    let ε_tail : ℝ := ε_tol / (16 * A_outer * C_vol + 1)
    have hεtail_pos : 0 < ε_tail := by positivity
    obtain ⟨ℓ'_act, _, hℓ'_pos, η_b, μ_b, hη_b, hμ_b, hspec_b⟩ :=
      hbounds_ex δ_ρ' hδρ'_pos 1 ε_tail hεtail_pos
    -- Step 4: Bound all `ζ` and `√ζ` coefficients and choose `ζ ∈ (0, 1]`!
    let cW_mag : ℝ := 4 * (2 * ℓ + 1) ^ d.toNat * (1 + m_F * d.toReal * (ℓ + 1) ^ 2)
    let cN_mag : ℝ := 4 * (2 * ℓ + ℓ'_act + 1) ^ d.toNat * (1 + m_F * d.toReal * (ℓ + ℓ'_act / 2 + 1) ^ 2)
    let A_X : ℝ :=
      A_B * C_vol * (C_21 * (1 / (4 * t₂) + 1) * m_F⁻¹) +
      (A_outer * (2 * fermiDensity d m_F) * ((9 / (2 * t₁) + 1) * cW_mag + cN_mag) +
        16 * M_F * (2 * fermiDensity d m_F) * cW_mag) / (c₁ * m_F ^ (1 + d.toReal / 2))
    have hAX_pos : 0 < A_X := by
      dsimp only [A_X, cW_mag, cN_mag]; positivity
    let A_ζ : ℝ :=
      2 * M_F + A_outer * (1 / (2 * t₁)) * (8 * (2 * fermiDensity d m_F) * C_vol * (d.toReal * (ℓ / 2))) +
      A_X * C_X + 2 * M_F * C_p + 1
    have hAζ_pos : 0 < A_ζ := by positivity
    let ζ : ℝ := min 1 (min ((1 / (2 * d.toReal * (ℓ / 2) + 1)) ^ 2) (min (ε_tol / (32 * A_ζ)) ((ε_tol / (32 * A_ζ)) ^ 2)))
    have hζ_pos : 0 < ζ := by dsimp only [ζ]; positivity
    have hζ1 : ζ ≤ 1 := min_le_left _ _
    have hζ_small : d.toReal * (ℓ / 2) * Real.sqrt ζ ≤ 1 / 2 := by
      have h1 : Real.sqrt ζ ≤ 1 / (2 * d.toReal * (ℓ / 2) + 1) := by
        rw [Real.sqrt_le_left (by positivity)]
        exact (min_le_right _ _).trans (min_le_left _ _)
      have h2 : d.toReal * (ℓ / 2) * (1 / (2 * d.toReal * (ℓ / 2) + 1)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
    have hζ_err : A_ζ * (ζ + Real.sqrt ζ) ≤ ε_tol / 16 := by
      have h1 : ζ ≤ ε_tol / (32 * A_ζ) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : Real.sqrt ζ ≤ ε_tol / (32 * A_ζ) := by
        rw [Real.sqrt_le_left (by positivity)]
        exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      calc A_ζ * (ζ + Real.sqrt ζ) ≤ A_ζ * (ε_tol / (32 * A_ζ) + ε_tol / (32 * A_ζ)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) hAζ_pos.le
        _ = ε_tol / 16 := by field_simp [hAζ_pos.ne']; ring
    -- Step 5: Invoke `hens` at `ζ`, `η_b`, `μ_b`, and pick `ε_err` tiny!
    obtain ⟨n₀, η_scale, hn₀, hη_pos, hη_le, hens_n⟩ := hens ζ hζ_pos hζ1 η_b hη_b μ_b hμ_b
    let A_H : ℝ := (2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t))) * C_vol * (2 * c_lim) +
      A_X * C_X + 2 * M_F * C_p + 1
    have hAH_pos : 0 < A_H := by positivity
    let ε_err : ℝ := ε_tol / (32 * A_H)
    have hεerr_pos : 0 < ε_err := by positivity
    -- Step 6: Combine all eventual conditions for `n` large enough!
    rw [← Filter.eventually_atTop]
    have hev_R := hR.eventually (eventually_ge_atTop (max R₀_dpp (max (Real.sqrt m_F / Real.pi + 1)
      (max (2 * (M_sub : ℝ) / ℓ + 1) (max (4 / ℓ + 1) 4)))))
    have hev_LR := hLR.eventually (eventually_ge_atTop M₀_dpp)
    have hev_W : ∀ᶠ n in atTop, ((windowBox d (L n) (R n) ℓ 0).card : ℝ) ≤ C_vol * (R n) ^ d.toNat :=
      ((tendsto_order.1 hW0_tend).2 2 (by norm_num)).mono fun n hn => by
        have h1 := (div_lt_iff₀ (pow_pos (mul_pos hℓ (hRpos n)) d.toNat)).mp hn
        rw [mul_pow] at h1; dsimp only [C_vol]; linarith
    have hev_c := ((tendsto_order.1 hc_tend).2 (2 * c_lim) (by linarith)).mono fun n hn => hn.le
    filter_upwards [hens_n ε_err hεerr_pos, hev_R, hev_LR, hev_W, hev_c] with n hE hRn hLRn hWle hcle
    have hRp := hRpos n
    have hR_ge4 : 4 ≤ R n := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRn)))
    have hμle : m_F * (R n) ^ (-2 : ℤ) ≤ μ_b n₀ η_scale := hE.1
    have hRdpp : R₀_dpp ≤ R n := (le_max_left _ _).trans hRn
    have hLdpp : M₀_dpp * R n ≤ (L n : ℝ) := (le_div_iff₀ hRp).mp hLRn
    have hmR : m_F < (Real.pi * R n) ^ 2 := by
      have h1 : Real.sqrt m_F / Real.pi + 1 ≤ R n :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hRn)
      have h2 : Real.sqrt m_F < Real.pi * R n := by
        have := mul_lt_mul_of_pos_left (show Real.sqrt m_F / Real.pi < R n by linarith) Real.pi_pos
        rwa [mul_div_cancel₀ _ Real.pi_ne_zero] at this
      have h3 := pow_lt_pow_left₀ h2 (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt hm_F.le] at h3
    have h2R : 2 / R n ≤ ℓ / (M_sub : ℝ) := by
      have h1 : 2 * (M_sub : ℝ) / ℓ ≤ R n := by
        have := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRn)); linarith
      rw [div_le_div_iff₀ hRp (by positivity)]
      have := (div_le_iff₀ hℓ).mp h1; linarith
    have hrW1 : 2 * (⌈ℓ * R n / 2⌉₊ : ℝ) + 1 ≤ (2 * ℓ + 1) * R n := by
      have hceil : (⌈ℓ * R n / 2⌉₊ : ℝ) ≤ ℓ * R n / 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      nlinarith only [hceil, hR_ge4, hℓ]
    have hrW2 : (⌈ℓ * R n / 2⌉₊ : ℝ) ≤ (ℓ + 1) * R n := by
      have hceil : (⌈ℓ * R n / 2⌉₊ : ℝ) ≤ ℓ * R n / 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      nlinarith only [hceil, hR_ge4, hℓ]
    have hrN1 : 2 * (⌈ℓ * R n / 2 + ℓ'_act * R n / 4⌉₊ : ℝ) + 1 ≤ (2 * ℓ + ℓ'_act + 1) * R n := by
      have hceil : (⌈ℓ * R n / 2 + ℓ'_act * R n / 4⌉₊ : ℝ) ≤ ℓ * R n / 2 + ℓ'_act * R n / 4 + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      nlinarith only [hceil, hR_ge4, hℓ, hℓ'_pos]
    have hrN2 : (⌈ℓ * R n / 2 + ℓ'_act * R n / 4⌉₊ : ℝ) ≤ (ℓ + ℓ'_act / 2 + 1) * R n := by
      have hceil : (⌈ℓ * R n / 2 + ℓ'_act * R n / 4⌉₊ : ℝ) ≤ ℓ * R n / 2 + ℓ'_act * R n / 4 + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      nlinarith only [hceil, hR_ge4, hℓ, hℓ'_pos]
    obtain ⟨K_ens, Φ, Ω, s₀, l, v, nW, M, c, m, z, hparam, hsuppΦ, hnsq1, hholeEq, _, _, _, hcov_k, hHout_bd, hX_bd, hp_bd⟩ := hE.2
    rw [Real.dist_eq]
    -- Apply `single_phi_volume_and_outside`, `single_phi_hole_law_bound`, `fermiMat_subcube_proj`, and `hdpp_unif` to each `k : Fin K_ens`!
    let N := (torusSites d (L n) : ℝ)
    let μ := m_F * (R n) ^ (-2 : ℤ)
    let W0 := windowBox d (L n) (R n) ℓ 0
    have hμpos : 0 < μ := by positivity
    have hNpos : 0 < N := hN_pos n
    have hRnp := hRpos n
    have hRnp_d : 0 < (R n) ^ d.toNat := pow_pos hRnp _
    have hspec_k : ∀ k : Fin K_ens, _ := fun k =>
      hspec_b n₀ η_scale hn₀ hη_pos hη_le (R n) (s₀ k) hRnp hμle (hparam k).1 (hparam k).2.1 (hparam k).2.2.1
    -- For each `k`, bound `|∑ x, ∑ X, sqn (holeVec (Φ k) X) * F (T_x X) - |Ω kᶜ| nsq(Φ k) F ∅ - |Ω k| nsq(Φ k) ∫ F dμ_dpp|`
    have hμ_inv_R : μ⁻¹ * (R n) ^ (-(d.toReal + 2)) = m_F⁻¹ * ((R n) ^ d.toNat)⁻¹ := by
      dsimp only [μ]; rw [hR_d2_eq (R n) hRnp, zpow_neg, zpow_two, mul_inv, inv_inv]
      field_simp [hm_F.ne', hRnp.ne', hRnp_d.ne']
    have hμ_pow_inv : (R n) ^ (-(d.toReal + 2)) / (c₁ * μ ^ (1 + d.toReal / 2)) = 1 / (c₁ * m_F ^ (1 + d.toReal / 2)) := by
      dsimp only [μ]; rw [hμ_pow (R n) hRnp]
      have hRp : (R n) ^ (-(d.toReal + 2)) ≠ 0 := (Real.rpow_pos_of_pos hRnp _).ne'
      field_simp [hc₁.ne', (Real.rpow_pos_of_pos hm_F _).ne', hRp]
    have hk_bd : ∀ k : Fin K_ens,
        let Xk := ∫ ω, labelWeight (l k) (v k) (holeVec (Φ k)) ω *
          ∑ α : Fin (nW k), excessX d n₀ (s₀ k) μ (winOmega (Ω k) (c k α) (m k α))
            (fun u => cbarD (l k) (v k) ω (torChD (c k α) u))
            (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ k)) (Ω k) (c k α) (m k α) (z k α) ω)
          ∂allMeasure (Site d.toNat (L n)) (Site d.toNat (L n))
        let Hk := ∑ x ∈ (Ω k)ᶜ, vacProb x (Φ k)
        |∑ x : Site d.toNat (L n), (∑ X : Finset (Site d.toNat (L n)), sqn (holeVec (Φ k) X) *
            F (qfConfig d (L n) (R n) ℓ hRnp (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X))) -
          ((Ω k)ᶜ.card : ℝ) * nsq (Φ k) * F (emptyConfig d.toNat ℓ) -
          ((Ω k).card : ℝ) * nsq (Φ k) * ∫ ξ, F ξ ∂(μ_dpp : Measure (PointConfig d.toNat ℓ))| ≤
        (ε_tol / 8 + ε_tol / 16 + ε_tol / 16 + ε_tol / 16 + ε_tol / 16 + ε_tol / 16 +
          (2 * M_F + A_outer * (1 / (2 * t₁)) * (8 * (2 * fermiDensity d m_F) * C_vol * (d.toReal * (ℓ / 2)))) * (ζ + Real.sqrt ζ)) *
            N * nsq (Φ k) +
        (2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t))) * C_vol * (R n) ^ d.toNat * Hk +
        A_X * (Xk / (R n) ^ (-(d.toReal + 2))) := fun k => by
      dsimp only
      have hsp := hspec_k k
      have hρ_k : |((R n) ^ d.toNat) * fermiRho d n₀ (s₀ k) μ - fermiDensity d m_F| ≤ δ_ρ' := hsp.1
      have hρ_k_le2 : fermiRho d n₀ (s₀ k) μ ≤ 2 * fermiDensity d m_F * ((R n) ^ d.toNat)⁻¹ := by
        have h1 : (R n) ^ d.toNat * fermiRho d n₀ (s₀ k) μ ≤ 2 * fermiDensity d m_F := by
          have h2 := (abs_le.mp hρ_k).2
          have h3 : δ_ρ' ≤ fermiDensity d m_F / 2 := (min_le_right _ _).trans (min_le_left _ _)
          linarith
        rw [mul_comm, ← div_eq_inv_mul, le_div_iff₀ hRnp_d]; linarith
      have htail_k : (R n) ^ d.toNat * (∑' z : Fin d.toNat → ℤ,
            if (ℓ'_act * R n / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((z j : ℤ) : ℝ) ^ 2 then ‖fermiHat d n₀ (s₀ k) μ z‖ ^ 2 else 0) ≤
          ε_tail := hsp.2.1
      -- Get `K_k ≤ K_max` modes from `fermiMat_subcube_proj`
      obtain ⟨K_k, u_k, hKk_le, hu_k, hτ_k⟩ := fermiMat_subcube_proj d (L n) (R n) ℓ hRnp hℓ
        hn₀ (hparam k).1 hm_F hmR M_sub hMsub1
      have hCK_le : (8 : ℝ) ^ K_k * (2 * (Nat.factorial K_k : ℝ) * (K_k : ℝ) + 1) ≤ C_Kmax := by
        dsimp only [C_Kmax]
        have h1 : (8 : ℝ) ^ K_k ≤ (8 : ℝ) ^ K_max := pow_le_pow_right₀ (by norm_num) hKk_le
        have h2 : (Nat.factorial K_k : ℝ) ≤ (Nat.factorial K_max : ℝ) := by exact_mod_cast Nat.factorial_le hKk_le
        have h3 : (K_k : ℝ) ≤ (K_max : ℝ) := by exact_mod_cast hKk_le
        have h23 : 2 * (Nat.factorial K_k : ℝ) * (K_k : ℝ) + 1 ≤ 2 * (Nat.factorial K_max : ℝ) * (K_max : ℝ) + 1 := by
          have hnn1 : (0 : ℝ) ≤ (Nat.factorial K_k : ℝ) := Nat.cast_nonneg _
          have hnn2 : (0 : ℝ) ≤ (K_k : ℝ) := Nat.cast_nonneg _
          nlinarith only [h2, h3, hnn1, hnn2]
        exact mul_le_mul h1 h23 (by positivity) (by positivity)
      have hτ_bd : max 0 (((1 - ∑ r : Fin K_k, Matrix.vecMulVec (u_k r) (star (u_k r))) *
            fermiMat d (L n) (R n) ℓ n₀ (s₀ k) μ).trace.re) ≤ τ_target := by
        refine max_le hτ_pos.le (hτ_k.trans ?_)
        have hWdiv : (W0.card : ℝ) / (R n) ^ d.toNat ≤ C_vol := (div_le_iff₀ hRnp_d).mpr hWle
        have hstep1 : ℓ / (M_sub : ℝ) + 2 / R n ≤ 2 * (ℓ / (M_sub : ℝ)) := by linarith
        have hMge : ℓ * Real.sqrt (4 * m_F * d.toReal * fermiDensity d m_F * C_vol / τ_target + 1) ≤ (M_sub : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
        have hMsq : 4 * m_F * d.toReal * (ℓ / (M_sub : ℝ)) ^ 2 * fermiDensity d m_F * C_vol ≤ τ_target := by
          have hMpos : (0 : ℝ) < (M_sub : ℝ) := Nat.cast_pos.mpr (by omega)
          have hsq := pow_le_pow_left₀ (by positivity) hMge 2
          rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
          have hdiv : ℓ ^ 2 / (M_sub : ℝ) ^ 2 ≤ τ_target / (4 * m_F * d.toReal * fermiDensity d m_F * C_vol) := by
            rw [div_le_div_iff₀ (pow_pos hMpos 2) (by positivity)]
            have h1 : ℓ ^ 2 * (4 * m_F * d.toReal * fermiDensity d m_F * C_vol / τ_target) ≤ (M_sub : ℝ) ^ 2 := by
              nlinarith only [hsq, sq_nonneg ℓ]
            have h2 := mul_le_mul_of_nonneg_right h1 hτ_pos.le
            field_simp [hτ_pos.ne'] at h2 ⊢; linarith only [h2]
          calc 4 * m_F * d.toReal * (ℓ / (M_sub : ℝ)) ^ 2 * fermiDensity d m_F * C_vol
              = (ℓ ^ 2 / (M_sub : ℝ) ^ 2) * (4 * m_F * d.toReal * fermiDensity d m_F * C_vol) := by rw [div_pow]; ring
            _ ≤ (τ_target / (4 * m_F * d.toReal * fermiDensity d m_F * C_vol)) * (4 * m_F * d.toReal * fermiDensity d m_F * C_vol) :=
                mul_le_mul_of_nonneg_right hdiv (by positivity)
            _ = τ_target := div_mul_cancel₀ _ (by positivity)
        have h2d : 2 * ((R n) ^ d.toNat * fermiRho d n₀ (s₀ k) μ - fermiDensity d m_F) ≤ τ_target / (4 * C_vol) := by
          have h1 := (abs_le.mp hρ_k).2
          have h2 : δ_ρ' ≤ τ_target / (8 * C_vol) := (min_le_right _ _).trans (min_le_right _ _)
          linarith only [h1, h2, show 2 * (τ_target / (8 * C_vol)) = τ_target / (4 * C_vol) by ring]
        have hinner : (1 / 2 : ℝ) * m_F * d.toReal * (ℓ / (M_sub : ℝ) + 2 / R n) ^ 2 * fermiDensity d m_F +
            2 * ((R n) ^ d.toNat * fermiRho d n₀ (s₀ k) μ - fermiDensity d m_F) ≤
            (1 / 2 : ℝ) * m_F * d.toReal * (2 * (ℓ / (M_sub : ℝ))) ^ 2 * fermiDensity d m_F + τ_target / (4 * C_vol) := by
          refine add_le_add ?_ h2d
          have hsq := pow_le_pow_left₀ (by positivity) hstep1 2
          have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (1 / 2 : ℝ) * m_F * d.toReal * fermiDensity d m_F)
          linarith only [hmul]
        have hcalc : C_vol * ((1 / 2 : ℝ) * m_F * d.toReal * (2 * (ℓ / (M_sub : ℝ))) ^ 2 * fermiDensity d m_F + τ_target / (4 * C_vol)) =
            (1 / 2 : ℝ) * (4 * m_F * d.toReal * (ℓ / (M_sub : ℝ)) ^ 2 * fermiDensity d m_F * C_vol) + τ_target / 4 := by
          field_simp [hCvol_pos.ne']; ring
        have hstep_fin : (W0.card : ℝ) / (R n) ^ d.toNat *
            ((1 / 2 : ℝ) * m_F * d.toReal * (ℓ / (M_sub : ℝ) + 2 / R n) ^ 2 * fermiDensity d m_F +
              2 * ((R n) ^ d.toNat * fermiRho d n₀ (s₀ k) μ - fermiDensity d m_F)) ≤ τ_target := by
          by_cases hneg : 0 ≤ (1 / 2 : ℝ) * m_F * d.toReal * (ℓ / (M_sub : ℝ) + 2 / R n) ^ 2 * fermiDensity d m_F +
              2 * ((R n) ^ d.toNat * fermiRho d n₀ (s₀ k) μ - fermiDensity d m_F)
          · have hmul := mul_le_mul hWdiv hinner hneg hCvol_pos.le
            linarith
          · push Not at hneg
            have hle0 : (W0.card : ℝ) / (R n) ^ d.toNat * _ ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
            linarith
        exact hstep_fin
      -- Now apply `single_phi_volume_and_outside`, `single_phi_hole_law_bound`, and `hdpp_unif`!
      have hvol := single_phi_volume_and_outside d (L n) (R n) ℓ hRnp hℓ (Φ k) (hsuppΦ k) (Ω k)
        n₀ (s₀ k) (l k) hn₀ (hparam k).1 μ hμpos (v k) (c k) (m k) (z k) hζ_pos hζ1
        (hcov_k k).1 (hcov_k k).2.1 (hcov_k k).2.2.1 (hcov_k k).2.2.2.1 (hcov_k k).2.2.2.2.2.2.1
        hc₁ hC21 (fun ω α => (hsp.2.2 _ _ _ (fun _ _ => cbarD_norm_sq _ _ ω _)
          (normGamma_admissible d (L n) (l k) (v k) orbSign (orbSign_isSignRule d (L n)) (holeVec (Φ k))
            (Ω k) (c k α) (m k α) (fun j => by have := (hcov_k k).2.1 α j; have := (hcov_k k).1; omega)
            (z k α) (fun y => by
              have h1 : z k α y ^ 2 ≤ 1 := by
                rw [← (hcov_k k).2.2.2.1 y]
                exact Finset.single_le_sum (f := fun β => z k β y ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ α)
              rw [← sq_abs] at h1; nlinarith only [h1, abs_nonneg (z k α y)]) ω)).1)
        (fun ω α y => (hsp.2.2 _ _ _ (fun _ _ => cbarD_norm_sq _ _ ω _)
          (normGamma_admissible d (L n) (l k) (v k) orbSign (orbSign_isSignRule d (L n)) (holeVec (Φ k))
            (Ω k) (c k α) (m k α) (fun j => by have := (hcov_k k).2.1 α j; have := (hcov_k k).1; omega)
            (z k α) (fun y' => by
              have h1 : z k α y' ^ 2 ≤ 1 := by
                rw [← (hcov_k k).2.2.2.1 y']
                exact Finset.single_le_sum (f := fun β => z k β y' ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ α)
              rw [← sq_abs] at h1; nlinarith only [h1, abs_nonneg (z k α y')]) ω)).2.1 y)
        (hcov_k k).2.2.2.2.2.2.2 ht₂_pos
      have hhl := single_phi_hole_law_bound d (L n) (R n) ℓ hRnp hℓ (Φ k) (hsuppΦ k) (Ω k)
        n₀ (s₀ k) (l k) hn₀ (hparam k).1 μ hμpos (v k) (c k) (m k) (z k) hζ_pos hζ1
        (hcov_k k).1 (hcov_k k).2.1 (hcov_k k).2.2.1 (hcov_k k).2.2.2.1 (hcov_k k).2.2.2.2.1
        (hcov_k k).2.2.2.2.2.1 (hcov_k k).2.2.2.2.2.2.1 hζ_small hc₁ hC21
        (fun ω α => (hsp.2.2 _ _ _ (fun _ _ => cbarD_norm_sq _ _ ω _)
          (normGamma_admissible d (L n) (l k) (v k) orbSign (orbSign_isSignRule d (L n)) (holeVec (Φ k))
            (Ω k) (c k α) (m k α) (fun j => by have := (hcov_k k).2.1 α j; have := (hcov_k k).1; omega)
            (z k α) (fun y => by
              have h1 : z k α y ^ 2 ≤ 1 := by
                rw [← (hcov_k k).2.2.2.1 y]
                exact Finset.single_le_sum (f := fun β => z k β y ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ α)
              rw [← sq_abs] at h1; nlinarith only [h1, abs_nonneg (z k α y)]) ω)).1)
        (fun ω α y => (hsp.2.2 _ _ _ (fun _ _ => cbarD_norm_sq _ _ ω _)
          (normGamma_admissible d (L n) (l k) (v k) orbSign (orbSign_isSignRule d (L n)) (holeVec (Φ k))
            (Ω k) (c k α) (m k α) (fun j => by have := (hcov_k k).2.1 α j; have := (hcov_k k).1; omega)
            (z k α) (fun y' => by
              have h1 : z k α y' ^ 2 ≤ 1 := by
                rw [← (hcov_k k).2.2.2.1 y']
                exact Finset.single_le_sum (f := fun β => z k β y' ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ α)
              rw [← sq_abs] at h1; nlinarith only [h1, abs_nonneg (z k α y')]) ω)).2.1 y)
        (hcov_k k).2.2.2.2.2.2.2 F hMF_pos.le hF_bd u_k hu_k (ℓ'_act * R n / 4) (by positivity) ht_pos ht₁_pos ht₂_pos
      have hdpp_k := hdpp_unif (L n) (R n) hRnp n₀ (s₀ k) hn₀ (hparam k).1 hRdpp hLdpp (hρ_k.trans (min_le_left _ _))
      -- Combine `hhl`, `hvol.2.2`, and `hdpp_k`!
      set Xk := ∫ ω, labelWeight (l k) (v k) (holeVec (Φ k)) ω *
        ∑ α : Fin (nW k), excessX d n₀ (s₀ k) μ (winOmega (Ω k) (c k α) (m k α))
          (fun u => cbarD (l k) (v k) ω (torChD (c k α) u))
          (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ k)) (Ω k) (c k α) (m k α) (z k α) ω)
        ∂allMeasure (Site d.toNat (L n)) (Site d.toNat (L n))
      set Hk := ∑ x ∈ (Ω k)ᶜ, vacProb x (Φ k)
      have hXk_nn : 0 ≤ Xk := hvol.1
      have hHk_nn : 0 ≤ Hk := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have hnsq_k_nn : 0 ≤ nsq (Φ k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hΩk_le_N : ((Ω k).card : ℝ) ≤ N := by
        have h1 : (Ω k).card ≤ Fintype.card (Site d.toNat (L n)) := Finset.card_le_univ _
        have h2 : Fintype.card (Site d.toNat (L n)) = torusSites d (L n) := by
          unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
        dsimp only [N]; exact_mod_cast (h2 ▸ h1)
      have hρk_nn : 0 ≤ fermiRho d n₀ (s₀ k) μ := integral_nonneg fun p => (fermiInd_bounds d n₀ (s₀ k) μ p).1
      -- Bound scaled geometric quantities
      have hW_h : (W0.card : ℝ) * (h n : ℝ) ≤ C_vol * (2 * c_lim) * N := by
        have hh_eq : (h n : ℝ) = holeDensity d (L n) (h n) * N := by
          have hNp' : (torusSites d (L n) : ℝ) ≠ 0 := hNpos.ne'
          unfold holeDensity; dsimp only [N]; field_simp [hNp']
        rw [hh_eq]; rw [hR_pow_eq (R n) hRnp] at hcle
        calc (W0.card : ℝ) * (holeDensity d (L n) (h n) * N)
            ≤ (C_vol * (R n) ^ d.toNat) * (holeDensity d (L n) (h n) * N) :=
              mul_le_mul_of_nonneg_right hWle (mul_nonneg (by unfold holeDensity; positivity) hNpos.le)
          _ = C_vol * (holeDensity d (L n) (h n) * (R n) ^ d.toNat) * N := by ring
          _ ≤ C_vol * (2 * c_lim) * N := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcle hCvol_pos.le) hNpos.le
      have hW_ρ : (W0.card : ℝ) * fermiRho d n₀ (s₀ k) μ ≤ C_vol * (2 * fermiDensity d m_F) := by
        calc (W0.card : ℝ) * fermiRho d n₀ (s₀ k) μ
            ≤ (C_vol * (R n) ^ d.toNat) * (2 * fermiDensity d m_F * ((R n) ^ d.toNat)⁻¹) :=
              mul_le_mul hWle hρ_k_le2 hρk_nn (by positivity)
          _ = C_vol * (2 * fermiDensity d m_F) := by field_simp [hRnp_d.ne']
      have hW_tail : (W0.card : ℝ) * (∑' z : Fin d.toNat → ℤ,
            if (ℓ'_act * R n / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((z j : ℤ) : ℝ) ^ 2 then ‖fermiHat d n₀ (s₀ k) μ z‖ ^ 2 else 0) ≤
          C_vol * ε_tail := by
        have htnn : 0 ≤ ∑' z : Fin d.toNat → ℤ,
            if (ℓ'_act * R n / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((z j : ℤ) : ℝ) ^ 2 then ‖fermiHat d n₀ (s₀ k) μ z‖ ^ 2 else 0 :=
          tsum_nonneg fun _ => by split_ifs <;> positivity
        calc _ ≤ (C_vol * (R n) ^ d.toNat) * _ := mul_le_mul_of_nonneg_right hWle htnn
          _ = C_vol * ((R n) ^ d.toNat * _) := by ring
          _ ≤ C_vol * ε_tail := mul_le_mul_of_nonneg_left htail_k hCvol_pos.le
      have hW_B : (W0.card : ℝ) * (C_21 * (t₂ * (2 * μ ^ (d.toReal / 2) * ((Ω k).card : ℝ) * nsq (Φ k)) +
            (1 / (4 * t₂) + 1) * (μ⁻¹ * Xk))) ≤
          C_vol * C_21 * (t₂ * (2 * m_F ^ (d.toReal / 2)) * N * nsq (Φ k) +
            (1 / (4 * t₂) + 1) * m_F⁻¹ * (Xk / (R n) ^ (-(d.toReal + 2)))) := by
        have h1 : (W0.card : ℝ) * (μ ^ (d.toReal / 2) * ((Ω k).card : ℝ)) ≤ C_vol * m_F ^ (d.toReal / 2) * N := by
          rw [hμ_half (R n) hRnp]
          calc (W0.card : ℝ) * (m_F ^ (d.toReal / 2) * ((R n) ^ d.toNat)⁻¹ * ((Ω k).card : ℝ))
              ≤ (C_vol * (R n) ^ d.toNat) * (m_F ^ (d.toReal / 2) * ((R n) ^ d.toNat)⁻¹ * N) :=
                mul_le_mul hWle (mul_le_mul_of_nonneg_left hΩk_le_N (by positivity)) (by positivity) (by positivity)
            _ = C_vol * m_F ^ (d.toReal / 2) * N := by field_simp [hRnp_d.ne']
        have h2 : (W0.card : ℝ) * (μ⁻¹ * Xk) ≤ C_vol * m_F⁻¹ * (Xk / (R n) ^ (-(d.toReal + 2))) := by
          have hμe : μ⁻¹ = m_F⁻¹ * (R n) ^ 2 := by dsimp only [μ]; rw [zpow_neg, zpow_two, mul_inv, inv_inv]; ring
          calc (W0.card : ℝ) * (μ⁻¹ * Xk)
              ≤ (C_vol * (R n) ^ d.toNat) * (m_F⁻¹ * (R n) ^ 2 * Xk) := by
                rw [hμe]; exact mul_le_mul_of_nonneg_right hWle (by positivity)
            _ = C_vol * m_F⁻¹ * (Xk / (R n) ^ (-(d.toReal + 2))) := by
                rw [hR_d2_eq (R n) hRnp]; field_simp [hm_F.ne', hRnp.ne', hRnp_d.ne']
        have h1' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hnsq_k_nn) (show 0 ≤ C_21 * t₂ * 2 by positivity)
        have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C_21 * (1 / (4 * t₂) + 1) by positivity)
        have hcomb := add_le_add h1' h2'
        have hlhs : (W0.card : ℝ) * (C_21 * (t₂ * (2 * μ ^ (d.toReal / 2) * ((Ω k).card : ℝ) * nsq (Φ k)) +
              (1 / (4 * t₂) + 1) * (μ⁻¹ * Xk))) =
            C_21 * t₂ * 2 * ((W0.card : ℝ) * (μ ^ (d.toReal / 2) * ((Ω k).card : ℝ)) * nsq (Φ k)) +
            C_21 * (1 / (4 * t₂) + 1) * ((W0.card : ℝ) * (μ⁻¹ * Xk)) := by ring
        have hrhs : C_21 * t₂ * 2 * (C_vol * m_F ^ (d.toReal / 2) * N * nsq (Φ k)) +
              C_21 * (1 / (4 * t₂) + 1) * (C_vol * m_F⁻¹ * (Xk / (R n) ^ (-(d.toReal + 2)))) =
            C_vol * C_21 * (t₂ * (2 * m_F ^ (d.toReal / 2)) * N * nsq (Φ k) +
              (1 / (4 * t₂) + 1) * m_F⁻¹ * (Xk / (R n) ^ (-(d.toReal + 2)))) := by ring
        linarith only [hcomb, hlhs, hrhs]
      have hmagW_k : fermiRho d n₀ (s₀ k) μ * (4 * ((2 * ⌈ℓ * R n / 2⌉₊ + 1 : ℕ) : ℝ) ^ d.toNat *
            (1 + μ * d.toReal * (⌈ℓ * R n / 2⌉₊ : ℝ) ^ 2)) * (Xk / (c₁ * μ ^ (1 + d.toReal / 2))) ≤
          (2 * fermiDensity d m_F) * cW_mag / (c₁ * m_F ^ (1 + d.toReal / 2)) * (Xk / (R n) ^ (-(d.toReal + 2))) := by
        have h1 : ((2 * ⌈ℓ * R n / 2⌉₊ + 1 : ℕ) : ℝ) ^ d.toNat ≤ (2 * ℓ + 1) ^ d.toNat * (R n) ^ d.toNat := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
        have h2 : μ * d.toReal * (⌈ℓ * R n / 2⌉₊ : ℝ) ^ 2 ≤ m_F * d.toReal * (ℓ + 1) ^ 2 := by
          have hsq : (⌈ℓ * R n / 2⌉₊ : ℝ) ^ 2 ≤ ((ℓ + 1) * R n) ^ 2 := pow_le_pow_left₀ (by positivity) hrW2 2
          calc μ * d.toReal * (⌈ℓ * R n / 2⌉₊ : ℝ) ^ 2
              ≤ (m_F * (R n) ^ (-2 : ℤ)) * d.toReal * ((ℓ + 1) * R n) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = m_F * d.toReal * (ℓ + 1) ^ 2 := by rw [zpow_neg, zpow_two, mul_pow]; field_simp [hRnp.ne']
        have h3 : fermiRho d n₀ (s₀ k) μ * (4 * ((2 * ⌈ℓ * R n / 2⌉₊ + 1 : ℕ) : ℝ) ^ d.toNat *
              (1 + μ * d.toReal * (⌈ℓ * R n / 2⌉₊ : ℝ) ^ 2)) ≤ (2 * fermiDensity d m_F) * cW_mag := by
          calc _ ≤ (2 * fermiDensity d m_F * ((R n) ^ d.toNat)⁻¹) *
                (4 * ((2 * ℓ + 1) ^ d.toNat * (R n) ^ d.toNat) * (1 + m_F * d.toReal * (ℓ + 1) ^ 2)) :=
                mul_le_mul hρ_k_le2 (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by linarith) (by positivity) (by positivity))
                  (by positivity) (by positivity)
            _ = (2 * fermiDensity d m_F) * cW_mag := by dsimp only [cW_mag]; field_simp [hRnp_d.ne']
        have h4 : Xk / (c₁ * μ ^ (1 + d.toReal / 2)) = (1 / (c₁ * m_F ^ (1 + d.toReal / 2))) * (Xk / (R n) ^ (-(d.toReal + 2))) := by
          dsimp only [μ]; rw [hμ_pow (R n) hRnp]; ring
        rw [h4]; have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 1 / (c₁ * m_F ^ (1 + d.toReal / 2)) * (Xk / (R n) ^ (-(d.toReal + 2))))
        linarith only [h5, show (2 * fermiDensity d m_F) * cW_mag * (1 / (c₁ * m_F ^ (1 + d.toReal / 2)) * (Xk / (R n) ^ (-(d.toReal + 2)))) =
          (2 * fermiDensity d m_F) * cW_mag / (c₁ * m_F ^ (1 + d.toReal / 2)) * (Xk / (R n) ^ (-(d.toReal + 2))) by ring]
      have hmagN_k : fermiRho d n₀ (s₀ k) μ * (4 * ((2 * ⌈ℓ * R n / 2 + ℓ'_act * R n / 4⌉₊ + 1 : ℕ) : ℝ) ^ d.toNat *
            (1 + μ * d.toReal * (⌈ℓ * R n / 2 + ℓ'_act * R n / 4⌉₊ : ℝ) ^ 2)) * (Xk / (c₁ * μ ^ (1 + d.toReal / 2))) ≤
          (2 * fermiDensity d m_F) * cN_mag / (c₁ * m_F ^ (1 + d.toReal / 2)) * (Xk / (R n) ^ (-(d.toReal + 2))) := by
        have h1 : ((2 * ⌈ℓ * R n / 2 + ℓ'_act * R n / 4⌉₊ + 1 : ℕ) : ℝ) ^ d.toNat ≤ (2 * ℓ + ℓ'_act + 1) ^ d.toNat * (R n) ^ d.toNat := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
        have h2 : μ * d.toReal * (⌈ℓ * R n / 2 + ℓ'_act * R n / 4⌉₊ : ℝ) ^ 2 ≤ m_F * d.toReal * (ℓ + ℓ'_act / 2 + 1) ^ 2 := by
          have hsq : (⌈ℓ * R n / 2 + ℓ'_act * R n / 4⌉₊ : ℝ) ^ 2 ≤ ((ℓ + ℓ'_act / 2 + 1) * R n) ^ 2 := pow_le_pow_left₀ (by positivity) hrN2 2
          calc μ * d.toReal * (⌈ℓ * R n / 2 + ℓ'_act * R n / 4⌉₊ : ℝ) ^ 2
              ≤ (m_F * (R n) ^ (-2 : ℤ)) * d.toReal * ((ℓ + ℓ'_act / 2 + 1) * R n) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = m_F * d.toReal * (ℓ + ℓ'_act / 2 + 1) ^ 2 := by rw [zpow_neg, zpow_two, mul_pow]; field_simp [hRnp.ne']
        have h3 : fermiRho d n₀ (s₀ k) μ * (4 * ((2 * ⌈ℓ * R n / 2 + ℓ'_act * R n / 4⌉₊ + 1 : ℕ) : ℝ) ^ d.toNat *
              (1 + μ * d.toReal * (⌈ℓ * R n / 2 + ℓ'_act * R n / 4⌉₊ : ℝ) ^ 2)) ≤ (2 * fermiDensity d m_F) * cN_mag := by
          calc _ ≤ (2 * fermiDensity d m_F * ((R n) ^ d.toNat)⁻¹) *
                (4 * ((2 * ℓ + ℓ'_act + 1) ^ d.toNat * (R n) ^ d.toNat) * (1 + m_F * d.toReal * (ℓ + ℓ'_act / 2 + 1) ^ 2)) :=
                mul_le_mul hρ_k_le2 (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by linarith) (by positivity) (by positivity))
                  (by positivity) (by positivity)
            _ = (2 * fermiDensity d m_F) * cN_mag := by dsimp only [cN_mag]; field_simp [hRnp_d.ne']
        have h4 : Xk / (c₁ * μ ^ (1 + d.toReal / 2)) = (1 / (c₁ * m_F ^ (1 + d.toReal / 2))) * (Xk / (R n) ^ (-(d.toReal + 2))) := by
          dsimp only [μ]; rw [hμ_pow (R n) hRnp]; ring
        rw [h4]; have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 1 / (c₁ * m_F ^ (1 + d.toReal / 2)) * (Xk / (R n) ^ (-(d.toReal + 2))))
        linarith only [h5, show (2 * fermiDensity d m_F) * cN_mag * (1 / (c₁ * m_F ^ (1 + d.toReal / 2)) * (Xk / (R n) ^ (-(d.toReal + 2)))) =
          (2 * fermiDensity d m_F) * cN_mag / (c₁ * m_F ^ (1 + d.toReal / 2)) * (Xk / (R n) ^ (-(d.toReal + 2))) by ring]
      -- Triangle inequality with `hdpp_k`
      have htri_dpp : |∑ x : Site d.toNat (L n), (∑ X : Finset (Site d.toNat (L n)), sqn (holeVec (Φ k) X) *
              F (qfConfig d (L n) (R n) ℓ hRnp (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X))) -
            ((Ω k)ᶜ.card : ℝ) * nsq (Φ k) * F (emptyConfig d.toNat ℓ) -
            ((Ω k).card : ℝ) * nsq (Φ k) * ∫ ξ, F ξ ∂(μ_dpp : Measure (PointConfig d.toNat ℓ))| ≤
          |∑ x : Site d.toNat (L n), (∑ X : Finset (Site d.toNat (L n)), sqn (holeVec (Φ k) X) *
              F (qfConfig d (L n) (R n) ℓ hRnp (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X))) -
            ((Ω k)ᶜ.card : ℝ) * nsq (Φ k) * F (emptyConfig d.toNat ℓ) -
            ((Ω k).card : ℝ) * nsq (Φ k) * ∫ ξ, F ξ ∂(qfPointLaw d (L n) (R n) ℓ hRnp
              (fermiMat d (L n) (R n) ℓ n₀ (s₀ k) μ)
              (fermiMat_posSemidef_and_le_one d (L n) (R n) ℓ n₀ (s₀ k) μ).1
              (fermiMat_posSemidef_and_le_one d (L n) (R n) ℓ n₀ (s₀ k) μ).2 : Measure _)| +
          (ε_tol / 8) * N * nsq (Φ k) := by
        set I_f := ∫ ξ, F ξ ∂(qfPointLaw d (L n) (R n) ℓ hRnp (fermiMat d (L n) (R n) ℓ n₀ (s₀ k) μ)
          (fermiMat_posSemidef_and_le_one d (L n) (R n) ℓ n₀ (s₀ k) μ).1
          (fermiMat_posSemidef_and_le_one d (L n) (R n) ℓ n₀ (s₀ k) μ).2 : Measure _)
        set I_d := ∫ ξ, F ξ ∂(μ_dpp : Measure (PointConfig d.toNat ℓ))
        set S_x := ∑ x : Site d.toNat (L n), ∑ X : Finset (Site d.toNat (L n)), sqn (holeVec (Φ k) X) *
          F (qfConfig d (L n) (R n) ℓ hRnp (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X))
        have h1 := abs_add_le
          (S_x - ((Ω k)ᶜ.card : ℝ) * nsq (Φ k) * F (emptyConfig d.toNat ℓ) - ((Ω k).card : ℝ) * nsq (Φ k) * I_f)
          (((Ω k).card : ℝ) * nsq (Φ k) * (I_f - I_d))
        have h2 : |((Ω k).card : ℝ) * nsq (Φ k) * (I_f - I_d)| ≤ (ε_tol / 8) * N * nsq (Φ k) := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hnsq_k_nn)]
          calc ((Ω k).card : ℝ) * nsq (Φ k) * |I_f - I_d| ≤ (N * nsq (Φ k)) * (ε_tol / 8) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hΩk_le_N hnsq_k_nn) hdpp_k (abs_nonneg _) (mul_nonneg hNpos.le hnsq_k_nn)
            _ = (ε_tol / 8) * N * nsq (Φ k) := by ring
        have heq : (S_x - ((Ω k)ᶜ.card : ℝ) * nsq (Φ k) * F (emptyConfig d.toNat ℓ) - ((Ω k).card : ℝ) * nsq (Φ k) * I_f) +
            ((Ω k).card : ℝ) * nsq (Φ k) * (I_f - I_d) =
            S_x - ((Ω k)ᶜ.card : ℝ) * nsq (Φ k) * F (emptyConfig d.toNat ℓ) - ((Ω k).card : ℝ) * nsq (Φ k) * I_d := by ring
        rw [heq] at h1
        linarith only [h1, h2]
      -- Bound each piece of `hhl` + `2 * M_F * hvol.2.2`!
      have hpiece_τ : 8 * M_F * Real.sqrt (max 0 (((1 - ∑ r : Fin K_k, Matrix.vecMulVec (u_k r) (star (u_k r))) *
            fermiMat d (L n) (R n) ℓ n₀ (s₀ k) μ).trace.re)) ≤ ε_tol / 16 := by
        have h1 : Real.sqrt (max 0 _) ≤ Real.sqrt τ_target := Real.sqrt_le_sqrt hτ_bd
        have h2 : Real.sqrt τ_target = ε_tol / (128 * M_F) := Real.sqrt_sq (by positivity)
        rw [h2] at h1
        calc 8 * M_F * Real.sqrt (max 0 _) ≤ 8 * M_F * (ε_tol / (128 * M_F)) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ε_tol / 16 := by field_simp [hMF_pos.ne']; ring
      have hpiece_t : M_F * ((4 + (8 : ℝ) ^ K_k * (2 * (Nat.factorial K_k : ℝ) * (K_k : ℝ) + 1)) * t) ≤ ε_tol / 16 := by
        calc M_F * ((4 + _) * t) ≤ M_F * ((4 + C_Kmax) * t) := by gcongr
          _ = ε_tol / 16 := by dsimp only [t]; field_simp [hMF_pos.ne', (show 4 + C_Kmax ≠ 0 by positivity)]
      have hpiece_t1 : A_outer * (3 * t₁ * C_vol * (2 * c_lim + 2 * fermiDensity d m_F)) ≤ ε_tol / 16 := by
        dsimp only [t₁]
        have hden : 0 < 16 * A_outer * (3 * C_vol * (2 * c_lim + 2 * fermiDensity d m_F)) + 1 := by positivity
        rw [show A_outer * (3 * (ε_tol / (16 * A_outer * (3 * C_vol * (2 * c_lim + 2 * fermiDensity d m_F)) + 1)) * C_vol *
            (2 * c_lim + 2 * fermiDensity d m_F)) =
          ε_tol * (A_outer * (3 * C_vol * (2 * c_lim + 2 * fermiDensity d m_F))) /
            (16 * A_outer * (3 * C_vol * (2 * c_lim + 2 * fermiDensity d m_F)) + 1) by ring]
        rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 16)]; nlinarith only [hε_tol]
      have hpiece_t2 : A_B * C_vol * (C_21 * (t₂ * (2 * m_F ^ (d.toReal / 2)))) ≤ ε_tol / 16 := by
        dsimp only [t₂]
        have hden : 0 < 16 * A_B * C_vol * (C_21 * (2 * m_F ^ (d.toReal / 2))) + 1 := by positivity
        rw [show A_B * C_vol * (C_21 * (ε_tol / (16 * A_B * C_vol * (C_21 * (2 * m_F ^ (d.toReal / 2))) + 1) *
            (2 * m_F ^ (d.toReal / 2)))) =
          ε_tol * (A_B * C_vol * (C_21 * (2 * m_F ^ (d.toReal / 2)))) /
            (16 * A_B * C_vol * (C_21 * (2 * m_F ^ (d.toReal / 2))) + 1) by ring]
        rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 16)]; nlinarith only [hε_tol]
      have hpiece_tail : A_outer * (C_vol * ε_tail) ≤ ε_tol / 16 := by
        dsimp only [ε_tail]
        have hden : 0 < 16 * A_outer * C_vol + 1 := by positivity
        rw [show A_outer * (C_vol * (ε_tol / (16 * A_outer * C_vol + 1))) =
          ε_tol * (A_outer * C_vol) / (16 * A_outer * C_vol + 1) by ring]
        rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 16)]; nlinarith only [hε_tol]
      -- Assemble all inequalities cleanly!
      have hM_CK_le : M_F * (1 / t + (8 : ℝ) ^ K_k * (2 * (Nat.factorial K_k : ℝ) * (K_k : ℝ) + 1)) ≤ A_outer := by
        dsimp only [A_outer]; gcongr
      have hM_CK4_le : M_F * ((8 : ℝ) ^ K_k * (2 * (Nat.factorial K_k : ℝ) * (K_k : ℝ) + 1) / (4 * t)) ≤ M_F * (C_Kmax / (4 * t)) := by gcongr
      have hζ_le_sum : ζ ≤ ζ + Real.sqrt ζ := by linarith only [Real.sqrt_nonneg ζ]
      have hsqζ_le_sum : Real.sqrt ζ ≤ ζ + Real.sqrt ζ := by linarith only [hζ_pos]
      have hW_Hk : (W0.card : ℝ) * Hk ≤ C_vol * (R n) ^ d.toNat * Hk := mul_le_mul_of_nonneg_right hWle hHk_nn
      -- Check nonnegativity of `E_tr_tot` and `E_imp_tot` in `hhl`
      have hhl_clean : |∑ x : Site d.toNat (L n), (∑ X : Finset (Site d.toNat (L n)), sqn (holeVec (Φ k) X) *
              F (qfConfig d (L n) (R n) ℓ hRnp (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X))) -
            ((Ω k)ᶜ.card : ℝ) * nsq (Φ k) * F (emptyConfig d.toNat ℓ) -
            ((Ω k).card : ℝ) * nsq (Φ k) * ∫ ξ, F ξ ∂(qfPointLaw d (L n) (R n) ℓ hRnp
              (fermiMat d (L n) (R n) ℓ n₀ (s₀ k) μ)
              (fermiMat_posSemidef_and_le_one d (L n) (R n) ℓ n₀ (s₀ k) μ).1
              (fermiMat_posSemidef_and_le_one d (L n) (R n) ℓ n₀ (s₀ k) μ).2 : Measure _)| ≤
          (ε_tol / 16 + ε_tol / 16 + ε_tol / 16 + ε_tol / 16 + ε_tol / 16 +
            (2 * M_F + A_outer * (1 / (2 * t₁)) * (8 * (2 * fermiDensity d m_F) * C_vol * (d.toReal * (ℓ / 2)))) * (ζ + Real.sqrt ζ)) *
              N * nsq (Φ k) +
          (2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t))) * C_vol * (R n) ^ d.toNat * Hk +
          A_X * (Xk / (R n) ^ (-(d.toReal + 2))) := by
        have hvol_scaled := mul_le_mul_of_nonneg_left hvol.2.2 (show 0 ≤ 2 * M_F by positivity)
        have hEtr_nn : 0 ≤ (3 * t₁) * (W0.card : ℝ) * (h n : ℝ) * nsq (Φ k) +
            (3 * t₁ * (W0.card : ℝ) * fermiRho d n₀ (s₀ k) μ + (W0.card : ℝ) * (∑' z : Fin d.toNat → ℤ,
              if (ℓ'_act * R n / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((z j : ℤ) : ℝ) ^ 2 then ‖fermiHat d n₀ (s₀ k) μ z‖ ^ 2 else 0) +
              (1 / (2 * t₁)) * (8 * fermiRho d n₀ (s₀ k) μ * (W0.card : ℝ) * (d.toReal * (ℓ / 2) * Real.sqrt ζ))) * N * nsq (Φ k) +
            (1 / (2 * t₁)) * (W0.card : ℝ) * Hk +
            (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) * (W0.card : ℝ) * (C_21 * (t₂ * (2 * μ ^ (d.toReal / 2) * ((Ω k).card : ℝ) * nsq (Φ k)) +
              (1 / (4 * t₂) + 1) * (μ⁻¹ * Xk))) +
            fermiRho d n₀ (s₀ k) μ * ((9 / (2 * t₁) + 1) * (4 * ((2 * ⌈ℓ * R n / 2⌉₊ + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (⌈ℓ * R n / 2⌉₊ : ℝ) ^ 2)) +
              4 * ((2 * ⌈ℓ * R n / 2 + ℓ'_act * R n / 4⌉₊ + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (⌈ℓ * R n / 2 + ℓ'_act * R n / 4⌉₊ : ℝ) ^ 2)) *
              (Xk / (c₁ * μ ^ (1 + d.toReal / 2))) := by
          have h1 : 0 ≤ ∑' z : Fin d.toNat → ℤ, if (ℓ'_act * R n / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((z j : ℤ) : ℝ) ^ 2 then ‖fermiHat d n₀ (s₀ k) μ z‖ ^ 2 else 0 :=
            tsum_nonneg fun _ => by split_ifs <;> positivity
          have h2 : 0 ≤ C_21 * (t₂ * (2 * μ ^ (d.toReal / 2) * ((Ω k).card : ℝ) * nsq (Φ k)) + (1 / (4 * t₂) + 1) * (μ⁻¹ * Xk)) :=
            mul_nonneg hC21.le (add_nonneg (mul_nonneg ht₂_pos.le (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hμpos.le _)) (Nat.cast_nonneg _)) hnsq_k_nn))
              (mul_nonneg (add_nonneg (div_nonneg zero_le_one (mul_nonneg (by norm_num) ht₂_pos.le)) zero_le_one) (mul_nonneg (inv_nonneg.mpr hμpos.le) hXk_nn)))
          have h3 : 0 ≤ Xk / (c₁ * μ ^ (1 + d.toReal / 2)) := div_nonneg hXk_nn (mul_nonneg hc₁.le (Real.rpow_nonneg hμpos.le _))
          have hd_nn : 0 ≤ d.toReal := by cases d <;> norm_num [Dim.toReal]
          have hW0_nn : 0 ≤ (W0.card : ℝ) := Nat.cast_nonneg _
          have ht1_nn : 0 ≤ t₁ := ht₁_pos.le
          have ht1_inv : 0 ≤ 1 / (2 * t₁) := div_nonneg zero_le_one (mul_nonneg zero_le_two ht1_nn)
          have hterm1 : 0 ≤ (3 * t₁) * (W0.card : ℝ) * (h n : ℝ) * nsq (Φ k) :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht1_nn) hW0_nn) (Nat.cast_nonneg _)) hnsq_k_nn
          have hterm2 : 0 ≤ (3 * t₁ * (W0.card : ℝ) * fermiRho d n₀ (s₀ k) μ + (W0.card : ℝ) * (∑' z : Fin d.toNat → ℤ,
              if (ℓ'_act * R n / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((z j : ℤ) : ℝ) ^ 2 then ‖fermiHat d n₀ (s₀ k) μ z‖ ^ 2 else 0) +
              (1 / (2 * t₁)) * (8 * fermiRho d n₀ (s₀ k) μ * (W0.card : ℝ) * (d.toReal * (ℓ / 2) * Real.sqrt ζ))) * N * nsq (Φ k) :=
            mul_nonneg (mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht1_nn) hW0_nn) hρk_nn)
              (mul_nonneg hW0_nn h1)) (mul_nonneg ht1_inv (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hρk_nn) hW0_nn)
                (mul_nonneg (mul_nonneg hd_nn (div_nonneg hℓ.le zero_le_two)) (Real.sqrt_nonneg _))))) hNpos.le) hnsq_k_nn
          have hterm3 : 0 ≤ (1 / (2 * t₁)) * (W0.card : ℝ) * Hk := mul_nonneg (mul_nonneg ht1_inv hW0_nn) hHk_nn
          have hterm4 : 0 ≤ (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) * (W0.card : ℝ) *
              (C_21 * (t₂ * (2 * μ ^ (d.toReal / 2) * ((Ω k).card : ℝ) * nsq (Φ k)) + (1 / (4 * t₂) + 1) * (μ⁻¹ * Xk))) :=
            mul_nonneg (mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (add_nonneg zero_le_one (div_nonneg zero_le_two ht1_nn)))
              (div_nonneg (by norm_num) ht1_nn)) ht1_inv) hW0_nn) h2
          have hterm5 : 0 ≤ fermiRho d n₀ (s₀ k) μ * ((9 / (2 * t₁) + 1) * (4 * ((2 * ⌈ℓ * R n / 2⌉₊ + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (⌈ℓ * R n / 2⌉₊ : ℝ) ^ 2)) +
              4 * ((2 * ⌈ℓ * R n / 2 + ℓ'_act * R n / 4⌉₊ + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (⌈ℓ * R n / 2 + ℓ'_act * R n / 4⌉₊ : ℝ) ^ 2)) *
              (Xk / (c₁ * μ ^ (1 + d.toReal / 2))) :=
            mul_nonneg (mul_nonneg hρk_nn (add_nonneg
              (mul_nonneg (add_nonneg (div_nonneg (by norm_num) (mul_nonneg zero_le_two ht1_nn)) zero_le_one)
                (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) (add_nonneg zero_le_one (mul_nonneg (mul_nonneg hμpos.le hd_nn) (sq_nonneg _)))))
              (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) (add_nonneg zero_le_one (mul_nonneg (mul_nonneg hμpos.le hd_nn) (sq_nonneg _)))))) h3
          exact add_nonneg (add_nonneg (add_nonneg (add_nonneg hterm1 hterm2) hterm3) hterm4) hterm5
        have hEimp_nn : 0 ≤ 12 * (W0.card : ℝ) * (C_21 * (t₂ * (2 * μ ^ (d.toReal / 2) * ((Ω k).card : ℝ) * nsq (Φ k)) +
            (1 / (4 * t₂) + 1) * (μ⁻¹ * Xk))) + (W0.card : ℝ) * Hk := by
          have h2 : 0 ≤ C_21 * (t₂ * (2 * μ ^ (d.toReal / 2) * ((Ω k).card : ℝ) * nsq (Φ k)) + (1 / (4 * t₂) + 1) * (μ⁻¹ * Xk)) :=
            mul_nonneg hC21.le (add_nonneg (mul_nonneg ht₂_pos.le (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hμpos.le _)) (Nat.cast_nonneg _)) hnsq_k_nn))
              (mul_nonneg (add_nonneg (div_nonneg zero_le_one (mul_nonneg (by norm_num) ht₂_pos.le)) zero_le_one) (mul_nonneg (inv_nonneg.mpr hμpos.le) hXk_nn)))
          exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) h2) (mul_nonneg (Nat.cast_nonneg _) hHk_nn)
        have hstep1 := mul_le_mul_of_nonneg_right hM_CK_le hEtr_nn
        have hstep2 := mul_le_mul_of_nonneg_right hM_CK4_le hEimp_nn
        have hB_total := mul_le_mul_of_nonneg_left hW_B hAB_pos.le
        have hWh_s := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW_h hnsq_k_nn) (show 0 ≤ A_outer * (3 * t₁) by positivity)
        have hWρ_s := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW_ρ (mul_nonneg hNpos.le hnsq_k_nn)) (show 0 ≤ A_outer * (3 * t₁) by positivity)
        have hWtail_s := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW_tail (mul_nonneg hNpos.le hnsq_k_nn)) hAout_pos.le
        have hWζ_s := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW_ρ (mul_nonneg (mul_nonneg (by positivity : 0 ≤ d.toReal * (ℓ / 2) * Real.sqrt ζ) hNpos.le) hnsq_k_nn))
          (show 0 ≤ A_outer * (1 / (2 * t₁)) * 8 by positivity)
        have hmagW_s1 := mul_le_mul_of_nonneg_left hmagW_k (show 0 ≤ A_outer * (9 / (2 * t₁) + 1) by positivity)
        have hmagN_s := mul_le_mul_of_nonneg_left hmagN_k hAout_pos.le
        have hmagW_s2 : 2 * M_F * (8 * fermiRho d n₀ (s₀ k) μ * ((2 * ⌈ℓ * R n / 2⌉₊ + 1 : ℕ) : ℝ) ^ d.toNat *
              (1 + μ * d.toReal * (⌈ℓ * R n / 2⌉₊ : ℝ) ^ 2) * (Xk / (c₁ * μ ^ (1 + d.toReal / 2)))) ≤
            16 * M_F * (2 * fermiDensity d m_F * cW_mag / (c₁ * m_F ^ (1 + d.toReal / 2)) * (Xk / (R n) ^ (-(d.toReal + 2)))) := by
          have h1 := mul_le_mul_of_nonneg_left hmagW_k (show 0 ≤ 4 * M_F by positivity)
          have h2 : 4 * M_F * (2 * fermiDensity d m_F * cW_mag / (c₁ * m_F ^ (1 + d.toReal / 2)) * (Xk / (R n) ^ (-(d.toReal + 2)))) ≤
              16 * M_F * (2 * fermiDensity d m_F * cW_mag / (c₁ * m_F ^ (1 + d.toReal / 2)) * (Xk / (R n) ^ (-(d.toReal + 2)))) :=
            mul_le_mul_of_nonneg_right (by linarith only [hMF_pos])
              (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two (by unfold fermiDensity unitBallVol; cases d <;> positivity)) (by dsimp only [cW_mag]; positivity))
                (mul_nonneg hc₁.le (Real.rpow_nonneg hm_F.le _))) (div_nonneg hXk_nn (Real.rpow_nonneg hRnp.le _)))
          linarith only [h1, h2]
        have hHk_s := mul_le_mul_of_nonneg_left hW_Hk (show 0 ≤ 2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t)) by positivity)
        have hpiece_τ_s := mul_le_mul_of_nonneg_right hpiece_τ (mul_nonneg hNpos.le hnsq_k_nn)
        have hpiece_t_s := mul_le_mul_of_nonneg_right hpiece_t (mul_nonneg hNpos.le hnsq_k_nn)
        have hpiece_t1_s := mul_le_mul_of_nonneg_right hpiece_t1 (mul_nonneg hNpos.le hnsq_k_nn)
        have hpiece_t2_s := mul_le_mul_of_nonneg_right hpiece_t2 (mul_nonneg hNpos.le hnsq_k_nn)
        have hpiece_tail_s := mul_le_mul_of_nonneg_right hpiece_tail (mul_nonneg hNpos.le hnsq_k_nn)
        have hζ1_s := mul_le_mul_of_nonneg_left hζ_le_sum (show 0 ≤ 2 * M_F * N * nsq (Φ k) by positivity)
        have hζ2_s := mul_le_mul_of_nonneg_left hsqζ_le_sum (show 0 ≤ A_outer * (1 / (2 * t₁)) * (8 * (2 * fermiDensity d m_F) * C_vol * (d.toReal * (ℓ / 2))) * N * nsq (Φ k) by positivity)
        dsimp only at hhl
        dsimp only [A_B, A_X, W0, N, Xk, Hk] at hhl hvol_scaled hstep1 hstep2 hB_total hWh_s hWρ_s hWtail_s hWζ_s hmagW_s1 hmagN_s hmagW_s2 hHk_s hpiece_τ_s hpiece_t_s hpiece_t1_s hpiece_t2_s hpiece_tail_s hζ1_s hζ2_s ⊢
        exact hhl_clean_alg hhl hvol_scaled hstep1 hstep2 hB_total hWh_s hWρ_s hWtail_s hWζ_s
          hmagW_s1 hmagN_s hmagW_s2 hHk_s hpiece_τ_s hpiece_t_s hpiece_t1_s hpiece_t2_s hpiece_tail_s hζ1_s hζ2_s
      linarith only [htri_dpp, hhl_clean]
    -- Sum `hk_bd` over `k : Fin K_ens`, divide by `N`, and combine with `hp_bd`, `hHout_bd`, `hX_bd`!
    rw [integral_holeProcessLaw_eq_sum_holeSetProb d (L n) (R n) ℓ hRnp (ρ n) (hpos n) (htr n) F,
      integral_mixEmpty_eq p hp0 hp1 μ_dpp F]
    have hsum_F' : (∑ x : Site d.toNat (L n), ∑ X : Finset (Site d.toNat (L n)), holeSetProb (ρ n) X *
          F (qfConfig d (L n) (R n) ℓ hRnp (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X))) =
        ∑ k : Fin K_ens, ∑ x : Site d.toNat (L n), ∑ X : Finset (Site d.toNat (L n)), sqn (holeVec (Φ k) X) *
          F (qfConfig d (L n) (R n) ℓ hRnp (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) := by
      trans ∑ x : Site d.toNat (L n), ∑ k : Fin K_ens, ∑ X : Finset (Site d.toNat (L n)), sqn (holeVec (Φ k) X) *
          F (qfConfig d (L n) (R n) ℓ hRnp (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X))
      · refine Finset.sum_congr rfl fun x _ => ?_
        simp_rw [hholeEq, Finset.sum_mul]; exact Finset.sum_comm
      · exact Finset.sum_comm
    let p_n : ℝ := (∑ k : Fin K_ens, ((Ω k).card : ℝ) * nsq (Φ k)) / N
    have hcompl_card : ∑ k : Fin K_ens, ((Ω k)ᶜ.card : ℝ) * nsq (Φ k) = (1 - p_n) * N := by
      have h1 : ∀ k : Fin K_ens, ((Ω k)ᶜ.card : ℝ) = N - ((Ω k).card : ℝ) := fun k => by
        have h2 : (Ω k)ᶜ.card + (Ω k).card = torusSites d (L n) := by
          have h3 := Finset.card_compl_add_card (Ω k)
          have h4 : Fintype.card (Site d.toNat (L n)) = torusSites d (L n) := by
            unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
          omega
        have h3 : ((Ω k)ᶜ.card : ℝ) + ((Ω k).card : ℝ) = N := by dsimp only [N]; exact_mod_cast h2
        linarith
      simp_rw [h1, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hnsq1, mul_one]
      dsimp only [p_n]; field_simp [hNpos.ne']
    have hdiff_split : N⁻¹ * (∑ x : Site d.toNat (L n), ∑ X : Finset (Site d.toNat (L n)), holeSetProb (ρ n) X *
            F (qfConfig d (L n) (R n) ℓ hRnp (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X))) -
          ((1 - p) * F (emptyConfig d.toNat ℓ) + p * ∫ ξ, F ξ ∂(μ_dpp : Measure (PointConfig d.toNat ℓ))) =
        N⁻¹ * (∑ k : Fin K_ens, (∑ x : Site d.toNat (L n), (∑ X : Finset (Site d.toNat (L n)), sqn (holeVec (Φ k) X) *
              F (qfConfig d (L n) (R n) ℓ hRnp (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X))) -
            ((Ω k)ᶜ.card : ℝ) * nsq (Φ k) * F (emptyConfig d.toNat ℓ) -
            ((Ω k).card : ℝ) * nsq (Φ k) * ∫ ξ, F ξ ∂(μ_dpp : Measure (PointConfig d.toNat ℓ)))) +
        (p_n - p) * ((∫ ξ, F ξ ∂(μ_dpp : Measure (PointConfig d.toNat ℓ))) - F (emptyConfig d.toNat ℓ)) := by
      rw [hsum_F', Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hcompl_card]
      dsimp only [p_n]; field_simp [hNpos.ne']; ring
    rw [hdiff_split]
    have hμ_int_bd : |∫ ξ, F ξ ∂(μ_dpp : Measure (PointConfig d.toNat ℓ))| ≤ M_F := by
      calc |∫ ξ, F ξ ∂(μ_dpp : Measure (PointConfig d.toNat ℓ))|
          ≤ ∫ ξ, |F ξ| ∂(μ_dpp : Measure (PointConfig d.toNat ℓ)) := abs_integral_le_integral_abs
        _ ≤ ∫ _ξ, M_F ∂(μ_dpp : Measure (PointConfig d.toNat ℓ)) :=
            integral_mono (F.integrable _).abs (integrable_const M_F) hF_bd
        _ = M_F := by simp
    have hpart_p : |(p_n - p) * ((∫ ξ, F ξ ∂(μ_dpp : Measure (PointConfig d.toNat ℓ))) - F (emptyConfig d.toNat ℓ))| ≤
        2 * M_F * C_p * (ζ + Real.sqrt ζ + ε_err) := by
      rw [abs_mul]
      have h1 : |(∫ ξ, F ξ ∂(μ_dpp : Measure (PointConfig d.toNat ℓ))) - F (emptyConfig d.toNat ℓ)| ≤ 2 * M_F := by
        linarith [abs_sub (∫ ξ, F ξ ∂(μ_dpp : Measure (PointConfig d.toNat ℓ))) (F (emptyConfig d.toNat ℓ)),
          hμ_int_bd, hF_bd (emptyConfig d.toNat ℓ)]
      calc |p_n - p| * _ ≤ (C_p * (ζ + Real.sqrt ζ + ε_err)) * (2 * M_F) :=
            mul_le_mul hp_bd h1 (abs_nonneg _) (by positivity)
        _ = 2 * M_F * C_p * (ζ + Real.sqrt ζ + ε_err) := by ring
    let S_k : Fin K_ens → ℝ := fun k =>
      (∑ x : Site d.toNat (L n), (∑ X : Finset (Site d.toNat (L n)), sqn (holeVec (Φ k) X) *
          F (qfConfig d (L n) (R n) ℓ hRnp (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X))) -
        ((Ω k)ᶜ.card : ℝ) * nsq (Φ k) * F (emptyConfig d.toNat ℓ) -
        ((Ω k).card : ℝ) * nsq (Φ k) * ∫ ξ, F ξ ∂(μ_dpp : Measure (PointConfig d.toNat ℓ)))
    have hpart_sum : |N⁻¹ * (∑ k : Fin K_ens, S_k k)| ≤
        (ε_tol / 8 + 5 * (ε_tol / 16) +
          (2 * M_F + A_outer * (1 / (2 * t₁)) * (8 * (2 * fermiDensity d m_F) * C_vol * (d.toReal * (ℓ / 2)))) * (ζ + Real.sqrt ζ)) +
        (2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t))) * C_vol * (2 * c_lim) * ε_err +
        A_X * C_X * (ζ + ε_err) := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
      have h1 := (Finset.abs_sum_le_sum_abs S_k (Finset.univ : Finset (Fin K_ens))).trans (Finset.sum_le_sum fun k _ => hk_bd k)
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at h1
      rw [hnsq1, mul_one] at h1
      have hH_s : (R n) ^ d.toNat * (∑ k : Fin K_ens, ∑ x ∈ (Ω k)ᶜ, vacProb x (Φ k)) ≤ (2 * c_lim) * N * ε_err := by
        have hh_eq : (h n : ℝ) = holeDensity d (L n) (h n) * N := by
          have hNp' : (torusSites d (L n) : ℝ) ≠ 0 := hNpos.ne'
          unfold holeDensity; dsimp only [N]; field_simp [hNp']
        rw [hR_pow_eq (R n) hRnp] at hcle
        calc (R n) ^ d.toNat * ∑ k, ∑ x ∈ (Ω k)ᶜ, vacProb x (Φ k)
            ≤ (R n) ^ d.toNat * (ε_err * (holeDensity d (L n) (h n) * N)) :=
              mul_le_mul_of_nonneg_left (hh_eq ▸ hHout_bd) hRnp_d.le
          _ = (holeDensity d (L n) (h n) * (R n) ^ d.toNat) * N * ε_err := by ring
          _ ≤ (2 * c_lim) * N * ε_err := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcle hNpos.le) hεerr_pos.le
      have hX_s : (∑ k : Fin K_ens, ∫ ω, labelWeight (l k) (v k) (holeVec (Φ k)) ω *
            ∑ α : Fin (nW k), excessX d n₀ (s₀ k) μ (winOmega (Ω k) (c k α) (m k α))
              (fun u => cbarD (l k) (v k) ω (torChD (c k α) u))
              (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ k)) (Ω k) (c k α) (m k α) (z k α) ω)
            ∂allMeasure (Site d.toNat (L n)) (Site d.toNat (L n))) / (R n) ^ (-(d.toReal + 2)) ≤
          C_X * (ζ + ε_err) * N := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hRnp _)]; exact hX_bd
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNpos.le)
      have hH_c := mul_le_mul_of_nonneg_left hH_s (show 0 ≤ N⁻¹ * ((2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t))) * C_vol) by positivity)
      have hX_c := mul_le_mul_of_nonneg_left hX_s (show 0 ≤ N⁻¹ * A_X by positivity)
      have hcancel : ∀ a : ℝ, N⁻¹ * (a * N) = a := fun a => by field_simp [hNpos.ne']
      rw [mul_add, mul_add, hcancel] at h2
      have hH_rew : N⁻¹ * ((2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t))) * C_vol * (R n) ^ d.toNat *
            ∑ k : Fin K_ens, ∑ x ∈ (Ω k)ᶜ, vacProb x (Φ k)) =
          N⁻¹ * ((2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t))) * C_vol) *
            ((R n) ^ d.toNat * ∑ k : Fin K_ens, ∑ x ∈ (Ω k)ᶜ, vacProb x (Φ k)) := by ring
      have hH_rhs : N⁻¹ * ((2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t))) * C_vol) * ((2 * c_lim) * N * ε_err) =
          (2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t))) * C_vol * (2 * c_lim) * ε_err := by
        have := hcancel ((2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t))) * C_vol * (2 * c_lim) * ε_err)
        linarith only [this, show N⁻¹ * ((2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t))) * C_vol) * ((2 * c_lim) * N * ε_err) =
          N⁻¹ * ((2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t))) * C_vol * (2 * c_lim) * ε_err * N) by ring]
      have hX_rew : N⁻¹ * (A_X * ((∑ k : Fin K_ens, ∫ ω, labelWeight (l k) (v k) (holeVec (Φ k)) ω *
            ∑ α : Fin (nW k), excessX d n₀ (s₀ k) μ (winOmega (Ω k) (c k α) (m k α))
              (fun u => cbarD (l k) (v k) ω (torChD (c k α) u))
              (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ k)) (Ω k) (c k α) (m k α) (z k α) ω)
            ∂allMeasure (Site d.toNat (L n)) (Site d.toNat (L n))) / (R n) ^ (-(d.toReal + 2)))) =
          N⁻¹ * A_X * ((∑ k : Fin K_ens, ∫ ω, labelWeight (l k) (v k) (holeVec (Φ k)) ω *
            ∑ α : Fin (nW k), excessX d n₀ (s₀ k) μ (winOmega (Ω k) (c k α) (m k α))
              (fun u => cbarD (l k) (v k) ω (torChD (c k α) u))
              (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ k)) (Ω k) (c k α) (m k α) (z k α) ω)
            ∂allMeasure (Site d.toNat (L n)) (Site d.toNat (L n))) / (R n) ^ (-(d.toReal + 2))) := by ring
      have hX_rhs : N⁻¹ * A_X * (C_X * (ζ + ε_err) * N) = A_X * C_X * (ζ + ε_err) := by
        have := hcancel (A_X * C_X * (ζ + ε_err))
        linarith only [this, show N⁻¹ * A_X * (C_X * (ζ + ε_err) * N) = N⁻¹ * (A_X * C_X * (ζ + ε_err) * N) by ring]
      linarith only [h2, hH_c, hX_c, hH_rew, hH_rhs, hX_rew, hX_rhs]
    have hεerr_bd : A_H * ε_err ≤ ε_tol / 32 :=
      le_of_eq (by dsimp only [ε_err]; field_simp [hAH_pos.ne'])
    have htri := abs_add_le (N⁻¹ * ∑ k : Fin K_ens, S_k k)
      ((p_n - p) * ((∫ ξ, F ξ ∂(μ_dpp : Measure (PointConfig d.toNat ℓ))) - F (emptyConfig d.toNat ℓ)))
    have hAζ_le : (2 * M_F + A_outer * (1 / (2 * t₁)) * (8 * (2 * fermiDensity d m_F) * C_vol * (d.toReal * (ℓ / 2))) +
        A_X * C_X + 2 * M_F * C_p) * (ζ + Real.sqrt ζ) ≤ A_ζ * (ζ + Real.sqrt ζ) := by
      dsimp only [A_ζ]; exact mul_le_mul_of_nonneg_right (by linarith only []) (add_nonneg hζ_pos.le (Real.sqrt_nonneg ζ))
    have hAH_le : ((2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t))) * C_vol * (2 * c_lim) +
        A_X * C_X + 2 * M_F * C_p) * ε_err ≤ A_H * ε_err := by
      dsimp only [A_H]; exact mul_le_mul_of_nonneg_right (by linarith only []) hεerr_pos.le
    have hζ_le_sum : ζ ≤ ζ + Real.sqrt ζ := by linarith only [Real.sqrt_nonneg ζ]
    have hAX_s : A_X * C_X * ζ ≤ A_X * C_X * (ζ + Real.sqrt ζ) :=
      mul_le_mul_of_nonneg_left hζ_le_sum (by positivity)
    have hsum_alg : ((ε_tol / 8 + 5 * (ε_tol / 16) +
          (2 * M_F + A_outer * (1 / (2 * t₁)) * (8 * (2 * fermiDensity d m_F) * C_vol * (d.toReal * (ℓ / 2)))) * (ζ + Real.sqrt ζ)) +
        (2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t))) * C_vol * (2 * c_lim) * ε_err +
        A_X * C_X * (ζ + ε_err)) + 2 * M_F * C_p * (ζ + Real.sqrt ζ + ε_err) =
        ε_tol / 8 + 5 * (ε_tol / 16) +
        ((2 * M_F + A_outer * (1 / (2 * t₁)) * (8 * (2 * fermiDensity d m_F) * C_vol * (d.toReal * (ℓ / 2))) +
          A_X * C_X + 2 * M_F * C_p) * (ζ + Real.sqrt ζ) - A_X * C_X * (ζ + Real.sqrt ζ) + A_X * C_X * ζ) +
        ((2 * M_F + A_outer * (1 / (2 * t₁)) + M_F * (C_Kmax / (4 * t))) * C_vol * (2 * c_lim) +
          A_X * C_X + 2 * M_F * C_p) * ε_err := by ring
    change |N⁻¹ * ∑ k : Fin K_ens, S_k k + (p_n - p) * ((∫ ξ, F ξ ∂(μ_dpp : Measure (PointConfig d.toNat ℓ))) - F (emptyConfig d.toNat ℓ))| < ε_tol
    linarith only [htri, hpart_sum, hpart_p, hAζ_le, hAH_le, hζ_err, hεerr_bd, hAX_s, hsum_alg, hε_tol]

set_option maxHeartbeats 2400000 in
/-- Part 2 of Theorem 1.2 ensemble assembly: `p ≤ liminf avgBoxSpinNorm` and `avgEventASpinNorm - avgEventAProb → 0`. -/
private lemma assemble_spin_from_ensemble (d : Dim) (m_F c_lim p ℓ : ℝ)
    (hm_F : 0 < m_F) (hc_lim : 0 < c_lim) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hℓ : 0 < ℓ)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (R : ℕ → ℝ) (hRpos : ∀ n, 0 < R n)
    (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n) atTop atTop)
    (hc_tend : Tendsto (fun n => holeDensity d (L n) (h n) * (R n) ^ d.toReal) atTop (𝓝 c_lim))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (hpos : ∀ n, (ρ n).IsPositive) (htr : ∀ n, LinearMap.trace ℂ _ (ρ n) = 1)
    (hens : ∃ (C_X C_p : ℝ), 0 < C_X ∧ 0 < C_p ∧
      ∀ (ζ : ℝ), 0 < ζ → ζ ≤ 1 →
      ∀ (η_bound : ℕ → ℝ), (∀ k, 0 < η_bound k) →
      ∀ (μ_bound : ℕ → ℝ → ℝ), (∀ k r, 0 < r → 0 < μ_bound k r) →
      ∃ (n₀ : ℕ) (η_scale : ℝ), 1 ≤ n₀ ∧ 0 < η_scale ∧ η_scale ≤ η_bound n₀ ∧
      ∀ (ε_err : ℝ), 0 < ε_err → ∀ᶠ n : ℕ in atTop,
        let μ := m_F * (R n) ^ (-2 : ℤ)
        let N := (torusSites d (L n) : ℝ)
        μ ≤ μ_bound n₀ η_scale ∧
        ∃ (K_ens : ℕ)
          (Φ : Fin K_ens → TJConf (Site d.toNat (L n)) → ℂ)
          (Ω : Fin K_ens → Finset (Site d.toNat (L n)))
          (s₀ l : Fin K_ens → ℕ) (v : Fin K_ens → Site d.toNat (L n))
          (nW M : Fin K_ens → ℕ)
          (c : ∀ k, Fin (nW k) → Site d.toNat (L n))
          (m : ∀ k, Fin (nW k) → Fin d.toNat → ℕ)
          (z : ∀ k, Fin (nW k) → Site d.toNat (L n) → ℝ),
          (∀ k, 1 ≤ s₀ k ∧ η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ k : ℝ)) ∧
            Real.sqrt μ * (2 ^ n₀ * (s₀ k : ℝ)) ≤ η_scale ∧
            1 ≤ l k ∧ 10 * l k ≤ L n ∧ (l k : ℝ) * (1 / R n) ≤ ζ) ∧
          (∀ k, SuppOn (fun η => (holes η).card = h n) (Φ k)) ∧
          (∑ k, nsq (Φ k)) = 1 ∧
          (∀ X, holeSetProb (ρ n) X = ∑ k, sqn (holeVec (Φ k) X)) ∧
          (∀ W : Finset (Site d.toNat (L n)),
            |stateExpect (boxSpinSq W) (ρ n) - ∑ k, tjBoxSpinSq W (Φ k)| ≤ ε_err * (W.card : ℝ) ^ 2) ∧
          (∀ W : Finset (Site d.toNat (L n)),
            |stateExpect (hasHoleOp W * boxSpinSq W) (ρ n) - ∑ k, tjEventASpinSq W (Φ k)| ≤ ε_err * (W.card : ℝ) ^ 2) ∧
          (∀ W : Finset (Site d.toNat (L n)),
            stateExpect (hasHoleOp W) (ρ n) = ∑ k, tjEventAProb W (Φ k)) ∧
          (∀ k, 2 * M k + 2 ≤ L n ∧ (∀ α j, m k α j ≤ M k) ∧
            (∀ α x, z k α x ≠ 0 → ∃ u : Fin d.toNat → ℕ, (∀ j, 1 ≤ u j ∧ u j + 1 < m k α j) ∧ x = torPt (c k α) u) ∧
            (∀ x, ∑ α, z k α x ^ 2 = 1) ∧
            (∀ x a, ∑ α, (z k α (x + Pi.single a 1) - z k α x) ^ 2 ≤ ζ * (1 / R n) ^ 2) ∧
            (∑ α, ((boxPts (m k α)).card : ℝ)) ≤ (1 + ζ) * N ∧
            (∑ α, (((boxPts (m k α)).filter fun u => torPt (c k α) u ∈ Ω k).card : ℝ)) ≤ (1 + ζ) * ((Ω k).card : ℝ) ∧
            Integrable (fun ω => labelWeight (l k) (v k) (holeVec (Φ k)) ω *
              ∑ α : Fin (nW k), excessX d n₀ (s₀ k) μ (winOmega (Ω k) (c k α) (m k α))
                (fun u => cbarD (l k) (v k) ω (torChD (c k α) u))
                (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ k)) (Ω k) (c k α) (m k α) (z k α) ω))
              (allMeasure (Site d.toNat (L n)) (Site d.toNat (L n)))) ∧
          (∑ k, ∑ x ∈ (Ω k)ᶜ, vacProb x (Φ k)) ≤ ε_err * (h n : ℝ) ∧
          (∑ k, ∫ ω, labelWeight (l k) (v k) (holeVec (Φ k)) ω *
            ∑ α : Fin (nW k), excessX d n₀ (s₀ k) μ (winOmega (Ω k) (c k α) (m k α))
              (fun u => cbarD (l k) (v k) ω (torChD (c k α) u))
              (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ k)) (Ω k) (c k α) (m k α) (z k α) ω)
            ∂allMeasure (Site d.toNat (L n)) (Site d.toNat (L n))) ≤
            C_X * (ζ + ε_err) * N * (R n) ^ (-(d.toReal + 2)) ∧
          |((∑ k, ((Ω k).card : ℝ) * nsq (Φ k)) / N) - p| ≤ C_p * (ζ + Real.sqrt ζ + ε_err)) :
    p ≤ Filter.liminf (fun n => avgBoxSpinNorm d (L n) (R n) ℓ (ρ n)) atTop ∧
    Tendsto (fun n => avgEventASpinNorm d (L n) (R n) ℓ (ρ n) -
      avgEventAProb d (L n) (R n) ℓ (ρ n)) atTop (𝓝 0) := by
  obtain ⟨C_X, C_p, hCX, hCp, hens⟩ := hens
  obtain ⟨c₁, C_21, hc₁, hC21, hL21_raw⟩ := Excess.lemma_2_1_proved d
  obtain ⟨C_22, hC22, hL22_raw⟩ := Excess.lemma_2_2_proved d
  have hd_pos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hd_eq : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
  have hρ_mF_pos : 0 < fermiDensity d m_F := by
    unfold fermiDensity unitBallVol; cases d <;> positivity
  have hR_pow_eq : ∀ r : ℝ, 0 < r → r ^ d.toReal = r ^ d.toNat := fun r hr => by
    rw [← hd_eq, Real.rpow_natCast]
  have hμ_half : ∀ r : ℝ, 0 < r → (m_F * r ^ (-2 : ℤ)) ^ (d.toReal / 2) =
      m_F ^ (d.toReal / 2) * (r ^ d.toNat)⁻¹ := fun r hr => by
    rw [Real.mul_rpow hm_F.le (by positivity), ← Real.rpow_intCast r (-2 : ℤ), ← Real.rpow_mul hr.le,
      show ((-2 : ℤ) : ℝ) * (d.toReal / 2) = -d.toReal by push_cast; ring,
      Real.rpow_neg hr.le, hR_pow_eq r hr]
  have hμ_pow : ∀ r : ℝ, 0 < r → (m_F * r ^ (-2 : ℤ)) ^ (1 + d.toReal / 2) =
      m_F ^ (1 + d.toReal / 2) * r ^ (-(d.toReal + 2)) := fun r hr => by
    rw [Real.mul_rpow hm_F.le (by positivity)]
    congr 1
    rw [← Real.rpow_intCast r (-2 : ℤ), ← Real.rpow_mul hr.le]
    congr 1; push_cast; ring
  have hR_d2_eq : ∀ r : ℝ, 0 < r → r ^ (-(d.toReal + 2)) = (r ^ d.toNat)⁻¹ * (r ^ 2)⁻¹ := fun r hr => by
    rw [Real.rpow_neg hr.le, Real.rpow_add hr, hR_pow_eq r hr, Real.rpow_two, mul_inv]
  have hW0_tend := windowBox_card_ratio_tendsto d ℓ hℓ L R hR hLR
  have hN_pos : ∀ n, (0 : ℝ) < (torusSites d (L n) : ℝ) := fun n => by
    unfold torusSites; exact_mod_cast pow_pos (NeZero.pos (L n)) d.toNat
  have hδ_zero : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (holeDensity d (L n) (h n) * (R n) ^ d.toReal) * ((R n) ^ d.toReal)⁻¹) atTop (𝓝 (c_lim * 0)) :=
      hc_tend.mul (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hd_pos).comp hR))
    rw [mul_zero] at h1
    refine h1.congr' (Eventually.of_forall fun n => ?_)
    have hRp : (R n) ^ d.toReal ≠ 0 := (Real.rpow_pos_of_pos (hRpos n) _).ne'
    field_simp [hRp]
  have hbounds_ex := ensemble_lemma2_bounds d m_F hm_F c₁ C_21 C_22 hc₁ hL21_raw hL22_raw
  -- Shared spin + event-A quantitative bound for Conclusions 2 and 3!
  have hspin_both : ∀ ε_tol : ℝ, 0 < ε_tol → ∀ᶠ n : ℕ in atTop,
      p - ε_tol ≤ avgBoxSpinNorm d (L n) (R n) ℓ (ρ n) ∧
      |avgEventASpinNorm d (L n) (R n) ℓ (ρ n) - avgEventAProb d (L n) (R n) ℓ (ρ n)| ≤ ε_tol := by
    intro ε_tol hε_tol
    let C_vol_lo : ℝ := (1 / 2 : ℝ) * ℓ ^ d.toNat
    let C_vol_hi : ℝ := 2 * ℓ ^ d.toNat
    have hClo_pos : 0 < C_vol_lo := by dsimp only [C_vol_lo]; positivity
    have hChi_pos : 0 < C_vol_hi := by dsimp only [C_vol_hi]; positivity
    let A_ts : ℝ := 4 * (C_vol_hi / C_vol_lo) ^ 2 * (C_21 * (2 * m_F ^ (d.toReal / 2)) / (fermiDensity d m_F / 2) + 2 * C_22) +
      5 * C_vol_hi * (C_21 * (2 * m_F ^ (d.toReal / 2))) + 1
    have hAts_pos : 0 < A_ts := by positivity
    let t_s : ℝ := ε_tol / (32 * A_ts)
    have hts_pos : 0 < t_s := by positivity
    let cW_mag : ℝ := 4 * (2 * ℓ + 1) ^ d.toNat * (1 + m_F * d.toReal * (ℓ + 1) ^ 2)
    let A_Xs : ℝ := 4 * (C_vol_hi / C_vol_lo) ^ 2 * (C_21 * (1 / (4 * t_s) + 1) * m_F⁻¹ / (fermiDensity d m_F / 2) +
        C_22 * (1 / (4 * t_s)) / (c₁ * m_F ^ (1 + d.toReal / 2))) +
      4 * (C_vol_hi / C_vol_lo ^ 2) * (5 * cW_mag / (c₁ * m_F ^ (1 + d.toReal / 2))) +
      5 * C_vol_hi * (C_21 * (1 / (4 * t_s) + 1) * m_F⁻¹) +
      2 * (2 * fermiDensity d m_F) * cW_mag / (c₁ * m_F ^ (1 + d.toReal / 2))
    have hAXs_pos : 0 < A_Xs := by dsimp only [A_Xs, cW_mag]; positivity
    have hcont_ζ : Tendsto (fun z : ℝ => (1 - 4 * z / ℓ) ^ (2 * d.toNat)) (𝓝 0) (𝓝 1) := by
      have hid : Tendsto (fun z : ℝ => z) (𝓝 (0 : ℝ)) (𝓝 0) := tendsto_id
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (((tendsto_const_nhds (x := (4 : ℝ))).mul hid).div_const ℓ)).pow (2 * d.toNat)
    obtain ⟨δ_win, hδwin_pos, hδwin⟩ := Metric.tendsto_nhds_nhds.mp hcont_ζ (ε_tol / 128) (by positivity)
    let A_ζs : ℝ := 1 + C_p + A_Xs * C_X + 8 * (2 ^ d.toNat) / C_vol_lo + 1
    have hAζs_pos : 0 < A_ζs := by positivity
    let ζ : ℝ := min 1 (min (ℓ / 8) (min (δ_win / 2) (min ((1 / (2 * d.toReal * (ℓ / 2) + 1)) ^ 2)
      (min (ε_tol / (32 * A_ζs)) ((ε_tol / (32 * A_ζs)) ^ 2)))))
    have hζ_pos : 0 < ζ := by dsimp only [ζ]; positivity
    have hζ1 : ζ ≤ 1 := min_le_left _ _
    have h4ζ : 4 * ζ < ℓ := by
      have h1 : ζ ≤ ℓ / 8 := (min_le_right _ _).trans (min_le_left _ _); linarith
    have hζ_small : d.toReal * (ℓ / 2) * Real.sqrt ζ ≤ 1 / 2 := by
      have h1 : Real.sqrt ζ ≤ 1 / (2 * d.toReal * (ℓ / 2) + 1) := by
        rw [Real.sqrt_le_left (by positivity)]
        exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 : d.toReal * (ℓ / 2) * (1 / (2 * d.toReal * (ℓ / 2) + 1)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
    have hζ_err : A_ζs * (ζ + Real.sqrt ζ) ≤ ε_tol / 16 := by
      have h1 : ζ ≤ ε_tol / (32 * A_ζs) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have h2 : Real.sqrt ζ ≤ ε_tol / (32 * A_ζs) := by
        rw [Real.sqrt_le_left (by positivity)]
        exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      calc A_ζs * (ζ + Real.sqrt ζ) ≤ A_ζs * (ε_tol / (32 * A_ζs) + ε_tol / (32 * A_ζs)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) hAζs_pos.le
        _ = ε_tol / 16 := by field_simp [hAζs_pos.ne']; ring
    have hwin_ratio : 1 - ε_tol / 128 ≤ ((ℓ - 4 * ζ) / ℓ) ^ (2 * d.toNat) := by
      have h1 : dist ζ 0 < δ_win := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hζ_pos]
        have : ζ ≤ δ_win / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        linarith
      have h2 := hδwin h1
      rw [Real.dist_eq] at h2
      have heq : 1 - 4 * ζ / ℓ = (ℓ - 4 * ζ) / ℓ := by field_simp [hℓ.ne']
      rw [heq] at h2; linarith [(abs_le.mp h2.le).1]
    have hwin_diff : 1 - ε_tol / 128 ≤ ((ℓ - 4 * ζ) / ℓ) ^ d.toNat := by
      have h0 : 0 ≤ (ℓ - 4 * ζ) / ℓ := div_nonneg (by linarith) hℓ.le
      have h1 : (ℓ - 4 * ζ) / ℓ ≤ 1 := by rw [div_le_one hℓ]; linarith
      have h2 : ((ℓ - 4 * ζ) / ℓ) ^ (2 * d.toNat) ≤ ((ℓ - 4 * ζ) / ℓ) ^ d.toNat := by
        rw [two_mul, pow_add]; exact mul_le_of_le_one_right (pow_nonneg h0 _) (pow_le_one₀ h0 h1)
      linarith
    obtain ⟨_, _, _, η_b, μ_b, hη_b, hμ_b, hspec_b⟩ :=
      hbounds_ex (fermiDensity d m_F / 2) (by positivity) 1 1 one_pos
    obtain ⟨n₀, η_scale, hn₀, hη_pos, hη_le, hens_n⟩ := hens ζ hζ_pos hζ1 η_b hη_b μ_b hμ_b
    let A_err_s : ℝ := 4 + C_p + A_Xs * C_X + C_vol_hi * (2 * c_lim) + 1
    have hAerrs_pos : 0 < A_err_s := by positivity
    let ε_err : ℝ := ε_tol / (32 * A_err_s)
    have hεerr_pos : 0 < ε_err := by positivity
    have hWin_tend := windowBox_card_ratio_tendsto d (ℓ - 4 * ζ) (by linarith) L R hR hLR
    have hrat_tend : Tendsto (fun n => ((windowBox d (L n) (R n) (ℓ - 4 * ζ) 0).card : ℝ) /
        ((windowBox d (L n) (R n) ℓ 0).card : ℝ)) atTop (𝓝 (((ℓ - 4 * ζ) / ℓ) ^ d.toNat)) := by
      have h1 : Tendsto (fun n => (((windowBox d (L n) (R n) (ℓ - 4 * ζ) 0).card : ℝ) / ((ℓ - 4 * ζ) * R n) ^ d.toNat) /
          (((windowBox d (L n) (R n) ℓ 0).card : ℝ) / (ℓ * R n) ^ d.toNat) * (((ℓ - 4 * ζ) / ℓ) ^ d.toNat))
          atTop (𝓝 (1 / 1 * (((ℓ - 4 * ζ) / ℓ) ^ d.toNat))) :=
        (hWin_tend.div hW0_tend one_ne_zero).mul tendsto_const_nhds
      rw [div_one, one_mul] at h1
      refine h1.congr' (Eventually.of_forall fun n => ?_)
      have hRp := (hRpos n).ne'; have hℓp := hℓ.ne'; have hℓζp : ℓ - 4 * ζ ≠ 0 := by linarith
      rw [mul_pow, mul_pow, div_pow]; field_simp [hRp, hℓp, hℓζp]
    have hrat2_tend : Tendsto (fun n => (((windowBox d (L n) (R n) (ℓ - 4 * ζ) 0).card : ℝ) /
        ((windowBox d (L n) (R n) ℓ 0).card : ℝ)) ^ 2) atTop (𝓝 (((ℓ - 4 * ζ) / ℓ) ^ (2 * d.toNat))) := by
      simpa [← pow_mul, mul_comm 2 d.toNat] using hrat_tend.pow 2
    have hR_pow_top : Tendsto (fun n => (R n) ^ d.toNat) atTop atTop :=
      (tendsto_pow_atTop (by cases d <;> decide : d.toNat ≠ 0)).comp hR
    filter_upwards [hens_n ε_err hεerr_pos,
      hR.eventually (eventually_ge_atTop (max 4 (4 / ℓ + 1))),
      hR_pow_top.eventually (eventually_ge_atTop (32 / (C_vol_lo * ε_tol) + 1)),
      hLR.eventually (eventually_gt_atTop ℓ),
      (tendsto_order.1 hW0_tend).1 (1 / 2) (by norm_num),
      (tendsto_order.1 hW0_tend).2 2 (by norm_num),
      (tendsto_order.1 hc_tend).2 (2 * c_lim) (by linarith),
      (tendsto_order.1 hrat2_tend).1 (1 - ε_tol / 64) (by linarith),
      (tendsto_order.1 hrat_tend).1 (1 - ε_tol / 64) (by linarith),
      (tendsto_order.1 hδ_zero).2 (ε_tol / 64) (by positivity)] with n hE hRn hRdn hLRn hWlo hWhi hcn hrat2 hrat1 hδsm
    obtain ⟨hμle, K_ens, Φ, Ω, s₀, l, v, nW, M, c, m, z, hparam, hsuppΦ, hnsq1, _, hbox_err, hevA_err, hprob_eq,
      hcov_k, hHout_bd, hX_bd, hp_bd⟩ := hE
    let N := (torusSites d (L n) : ℝ)
    let μ := m_F * (R n) ^ (-2 : ℤ)
    let W0 := windowBox d (L n) (R n) ℓ 0
    let Win := windowBox d (L n) (R n) (ℓ - 4 * ζ) 0
    have hNpos : 0 < N := hN_pos n
    have hRnp := hRpos n
    have hRnp_d : 0 < (R n) ^ d.toNat := pow_pos hRnp _
    have hμpos : 0 < μ := by positivity
    have hW0_lo : C_vol_lo * (R n) ^ d.toNat ≤ (W0.card : ℝ) := by
      have h1 := (lt_div_iff₀ (pow_pos (mul_pos hℓ hRnp) d.toNat)).mp hWlo
      rw [mul_pow] at h1; dsimp only [C_vol_lo]; linarith
    have hW0_hi : (W0.card : ℝ) ≤ C_vol_hi * (R n) ^ d.toNat := by
      have h1 := (div_lt_iff₀ (pow_pos (mul_pos hℓ hRnp) d.toNat)).mp hWhi
      rw [mul_pow] at h1; dsimp only [C_vol_hi]; linarith
    have hW0_pos : (0 : ℝ) < (W0.card : ℝ) := lt_of_lt_of_le (by positivity) hW0_lo
    have hW0_nat_pos : 0 < W0.card := by exact_mod_cast hW0_pos
    have h2_div_W0 : 2 / (W0.card : ℝ) ≤ ε_tol / 16 := by
      have h1 : 32 / (C_vol_lo * ε_tol) ≤ (R n) ^ d.toNat := by linarith
      have h2 : 32 / ε_tol ≤ (W0.card : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 hClo_pos.le
        rw [show C_vol_lo * (32 / (C_vol_lo * ε_tol)) = 32 / ε_tol by field_simp [hClo_pos.ne', hε_tol.ne']] at this
        linarith
      rw [div_le_div_iff₀ hW0_pos (by norm_num : (0 : ℝ) < 16)]
      have := (div_le_iff₀ hε_tol).mp h2; linarith
    have hℓRL : ℓ * R n < (L n : ℝ) := (lt_div_iff₀ hRnp).mp hLRn
    have hrW1 : 2 * (⌈ℓ * R n / 2⌉₊ : ℝ) + 1 ≤ (2 * ℓ + 1) * R n := by
      have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ ℓ * R n / 2)).le
      have hR4 : 4 ≤ R n := (le_max_left _ _).trans hRn; nlinarith only [hceil, hR4, hℓ]
    have hrW2 : (⌈ℓ * R n / 2⌉₊ : ℝ) ≤ (ℓ + 1) * R n := by
      have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ ℓ * R n / 2)).le
      have hR4 : 4 ≤ R n := (le_max_left _ _).trans hRn; nlinarith only [hceil, hR4, hℓ]
    let mW : ℝ := (1 / 2 : ℝ) * (W0.card : ℝ)
    have hmW_pos : 0 < mW := by dsimp only [mW]; positivity
    have hmW2_pos : 0 < mW ^ 2 := pow_pos hmW_pos 2
    -- Core per-`k` bound: BOTH `((Ω k).card * nsq(Φ k) - ∑ x ∈ Ω k, tjBoxSpinSq / mW^2)` AND `∑ x ∈ (Ω k)ᶜ, tjEventAProb`!
    have hk_core : ∀ k : Fin K_ens,
        let Xk := ∫ ω, labelWeight (l k) (v k) (holeVec (Φ k)) ω *
          ∑ α : Fin (nW k), excessX d n₀ (s₀ k) μ (winOmega (Ω k) (c k α) (m k α))
            (fun u => cbarD (l k) (v k) ω (torChD (c k α) u))
            (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ k)) (Ω k) (c k α) (m k α) (z k α) ω)
          ∂allMeasure (Site d.toNat (L n)) (Site d.toNat (L n))
        let Hk := ∑ x ∈ (Ω k)ᶜ, vacProb x (Φ k)
        (((Ω k).card : ℝ) * nsq (Φ k) - (∑ x ∈ Ω k, tjBoxSpinSq (windowBox d (L n) (R n) ℓ x) (Φ k)) / mW ^ 2) +
          ∑ x ∈ (Ω k)ᶜ, tjEventAProb (windowBox d (L n) (R n) ℓ x) (Φ k) ≤
        (ε_tol / 64 + ε_tol / 8 + ε_tol / 32 + ε_tol / 32 + (8 * (2 ^ d.toNat) / C_vol_lo + 1) * ζ) * N * nsq (Φ k) +
        C_vol_hi * (R n) ^ d.toNat * Hk +
        A_Xs * (Xk / (R n) ^ (-(d.toReal + 2))) := fun k => by
      dsimp only
      have hsp := hspec_b n₀ η_scale hn₀ hη_pos hη_le (R n) (s₀ k) hRnp hμle (hparam k).1 (hparam k).2.1 (hparam k).2.2.1
      have hρ_lo : fermiDensity d m_F / 2 * ((R n) ^ d.toNat)⁻¹ ≤ fermiRho d n₀ (s₀ k) μ := by
        have h1 := (abs_le.mp hsp.1).1
        rw [mul_comm, ← div_eq_inv_mul, div_le_iff₀ hRnp_d]; linarith
      have hρ_hi : fermiRho d n₀ (s₀ k) μ ≤ 2 * fermiDensity d m_F * ((R n) ^ d.toNat)⁻¹ := by
        have h1 := (abs_le.mp hsp.1).2
        rw [mul_comm, ← div_eq_inv_mul, le_div_iff₀ hRnp_d]; linarith
      have hρ_pos : 0 < fermiRho d n₀ (s₀ k) μ := lt_of_lt_of_le (by positivity) hρ_lo
      have hγ_adm_k : ∀ (ω : Site d.toNat (L n) → Label (Site d.toNat (L n))) (α : Fin (nW k)),
          IsAdmissibleGamma (winOmega (Ω k) (c k α) (m k α)) (fun u => cbarD (l k) (v k) ω (torChD (c k α) u))
            (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ k)) (Ω k) (c k α) (m k α) (z k α) ω) := fun ω α =>
        normGamma_admissible d (L n) (l k) (v k) orbSign (orbSign_isSignRule d (L n)) (holeVec (Φ k))
          (Ω k) (c k α) (m k α) (fun j => by have := (hcov_k k).2.1 α j; have := (hcov_k k).1; omega)
          (z k α) (fun y => by
            have h1 : z k α y ^ 2 ≤ 1 := by
              rw [← (hcov_k k).2.2.2.1 y]
              exact Finset.single_le_sum (fun β _ => sq_nonneg (z k β y)) (Finset.mem_univ α)
            rw [← sq_abs] at h1; nlinarith [abs_nonneg (z k α y)]) ω
      have hlb := single_phi_spin_lower_bound d (L n) (R n) ℓ hRnp hℓ hℓRL (Φ k) (hsuppΦ k) (Ω k)
        n₀ (s₀ k) (l k) hn₀ (hparam k).1 (hparam k).2.2.2.1 (by have := (hparam k).2.2.2.2.1; omega)
        μ hμpos (v k) (c k) (m k) (z k) hζ_pos hζ1 (hparam k).2.2.2.2.2 h4ζ
        (hcov_k k).1 (hcov_k k).2.1 (hcov_k k).2.2.1 (hcov_k k).2.2.2.1 (hcov_k k).2.2.2.2.1
        (hcov_k k).2.2.2.2.2.1 (hcov_k k).2.2.2.2.2.2.1 hζ_small hc₁ hC21 hC22 hρ_pos
        (fun ω α => let h1 := (hsp.2.2 _ _ _ (fun _ _ => cbarD_norm_sq _ _ ω _) (hγ_adm_k ω α)).1
          ⟨h1.1, h1.2.1, h1.2.2.2.2.2.2⟩)
        (fun ω α => (hsp.2.2 _ _ _ (fun _ _ => cbarD_norm_sq _ _ ω _) (hγ_adm_k ω α)).2)
        (hcov_k k).2.2.2.2.2.2.2 hts_pos
      have hvol := single_phi_volume_and_outside d (L n) (R n) ℓ hRnp hℓ (Φ k) (hsuppΦ k) (Ω k)
        n₀ (s₀ k) (l k) hn₀ (hparam k).1 μ hμpos (v k) (c k) (m k) (z k) hζ_pos hζ1
        (hcov_k k).1 (hcov_k k).2.1 (hcov_k k).2.2.1 (hcov_k k).2.2.2.1 (hcov_k k).2.2.2.2.2.2.1
        hc₁ hC21 (fun ω α => (hsp.2.2 _ _ _ (fun _ _ => cbarD_norm_sq _ _ ω _) (hγ_adm_k ω α)).1)
        (fun ω α y => (hsp.2.2 _ _ _ (fun _ _ => cbarD_norm_sq _ _ ω _) (hγ_adm_k ω α)).2.1 y)
        (hcov_k k).2.2.2.2.2.2.2 hts_pos
      set Xk := ∫ ω, labelWeight (l k) (v k) (holeVec (Φ k)) ω *
        ∑ α : Fin (nW k), excessX d n₀ (s₀ k) μ (winOmega (Ω k) (c k α) (m k α))
          (fun u => cbarD (l k) (v k) ω (torChD (c k α) u))
          (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ k)) (Ω k) (c k α) (m k α) (z k α) ω)
        ∂allMeasure (Site d.toNat (L n)) (Site d.toNat (L n))
      set Hk := ∑ x ∈ (Ω k)ᶜ, vacProb x (Φ k)
      have hXk_nn : 0 ≤ Xk := hvol.1
      have hHk_nn : 0 ≤ Hk := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have hnsq_k_nn : 0 ≤ nsq (Φ k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hΩk_le_N : ((Ω k).card : ℝ) ≤ N := by
        have h1 : (Ω k).card ≤ Fintype.card (Site d.toNat (L n)) := Finset.card_le_univ _
        have h2 : Fintype.card (Site d.toNat (L n)) = torusSites d (L n) := by
          unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
        dsimp only [N]; exact_mod_cast (h2 ▸ h1)
      have hWin_le_W0 : (Win.card : ℝ) ≤ (W0.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
          have := (Finset.mem_filter.mp hy).2 j; linarith [mul_pos hζ_pos hRnp]⟩)
      -- Divide `hlb` by `mW^2`!
      have hlb_div := div_le_div_of_nonneg_right hlb hmW2_pos.le
      -- Bound each term of `((Ω k).card * nsq(Φ k) - lhs / mW^2)`!
      have hT1 : ((Ω k).card : ℝ) * nsq (Φ k) - ((Win.card : ℝ) / 2) ^ 2 * (((Ω k).card : ℝ) - ζ * N) * nsq (Φ k) / mW ^ 2 ≤
          (ε_tol / 64 + ζ) * N * nsq (Φ k) := by
        have h1 : ((Win.card : ℝ) / 2) ^ 2 / mW ^ 2 = ((Win.card : ℝ) / (W0.card : ℝ)) ^ 2 := by
          set w0 : ℝ := (W0.card : ℝ); set wi : ℝ := (Win.card : ℝ)
          have hw0 : w0 ≠ 0 := hW0_pos.ne'
          have hm : mW = (1 / 2 : ℝ) * w0 := rfl
          rw [hm]; field_simp [hw0]
        have h2 : ((Win.card : ℝ) / (W0.card : ℝ)) ^ 2 ≤ 1 := by
          have hle1 : (Win.card : ℝ) / (W0.card : ℝ) ≤ 1 := (div_le_one hW0_pos).mpr hWin_le_W0
          have hnn : 0 ≤ (Win.card : ℝ) / (W0.card : ℝ) := div_nonneg (Nat.cast_nonneg _) hW0_pos.le
          have := mul_le_mul hle1 hle1 hnn zero_le_one
          simpa [sq] using this
        rw [show ((Win.card : ℝ) / 2) ^ 2 * (((Ω k).card : ℝ) - ζ * N) * nsq (Φ k) / mW ^ 2 =
          (((Win.card : ℝ) / 2) ^ 2 / mW ^ 2) * (((Ω k).card : ℝ) - ζ * N) * nsq (Φ k) by ring, h1]
        have hΩnn : (0 : ℝ) ≤ ((Ω k).card : ℝ) := Nat.cast_nonneg _
        have hrat2' : 1 - ((Win.card : ℝ) / (W0.card : ℝ)) ^ 2 ≤ ε_tol / 64 := by
          dsimp only [Win, W0]; linarith only [hrat2]
        have hcore : ((Ω k).card : ℝ) - ((Win.card : ℝ) / (W0.card : ℝ)) ^ 2 * (((Ω k).card : ℝ) - ζ * N) ≤
            (ε_tol / 64 + ζ) * N := by
          have ha : (1 - ((Win.card : ℝ) / (W0.card : ℝ)) ^ 2) * ((Ω k).card : ℝ) ≤ (ε_tol / 64) * N :=
            mul_le_mul hrat2' hΩk_le_N hΩnn (by positivity)
          have hb : ((Win.card : ℝ) / (W0.card : ℝ)) ^ 2 * (ζ * N) ≤ 1 * (ζ * N) :=
            mul_le_mul_of_nonneg_right h2 (mul_nonneg hζ_pos.le hNpos.le)
          linarith only [ha, hb]
        have hmul := mul_le_mul_of_nonneg_right hcore hnsq_k_nn
        linarith only [hmul]
      have hT2 : 2 * (W0.card : ℝ) * ((W0.card : ℝ) - (Win.card : ℝ)) * N * nsq (Φ k) / mW ^ 2 ≤
          (ε_tol / 8) * N * nsq (Φ k) := by
        have h1 : 2 * (W0.card : ℝ) * ((W0.card : ℝ) - (Win.card : ℝ)) / mW ^ 2 = 8 * (1 - (Win.card : ℝ) / (W0.card : ℝ)) := by
          set w0 : ℝ := (W0.card : ℝ); set wi : ℝ := (Win.card : ℝ)
          have hw0 : w0 ≠ 0 := hW0_pos.ne'
          have hm : mW = (1 / 2 : ℝ) * w0 := rfl
          rw [hm]; field_simp [hw0]; ring
        rw [show 2 * (W0.card : ℝ) * ((W0.card : ℝ) - (Win.card : ℝ)) * N * nsq (Φ k) / mW ^ 2 =
          (2 * (W0.card : ℝ) * ((W0.card : ℝ) - (Win.card : ℝ)) / mW ^ 2) * (N * nsq (Φ k)) by ring, h1]
        have h2 : 8 * (1 - (Win.card : ℝ) / (W0.card : ℝ)) ≤ ε_tol / 8 := by dsimp only [Win, W0]; linarith only [hrat1]
        linarith only [mul_le_mul_of_nonneg_right h2 (mul_nonneg hNpos.le hnsq_k_nn)]
      have hT3 : 2 * ((2 * l k : ℕ) : ℝ) ^ d.toNat * (W0.card : ℝ) * N * nsq (Φ k) / mW ^ 2 ≤
          (8 * (2 ^ d.toNat) / C_vol_lo * ζ) * N * nsq (Φ k) := by
        have hl_le : (l k : ℝ) ≤ ζ * R n := by
          have := mul_le_mul_of_nonneg_right (hparam k).2.2.2.2.2 hRnp.le
          rwa [mul_one_div, div_mul_cancel₀ _ hRnp.ne'] at this
        have hl_pow : ((2 * l k : ℕ) : ℝ) ^ d.toNat ≤ (2 : ℝ) ^ d.toNat * ζ * (R n) ^ d.toNat := by
          have h1 : ((2 * l k : ℕ) : ℝ) ^ d.toNat ≤ (2 * (ζ * R n)) ^ d.toNat :=
            pow_le_pow_left₀ (by positivity) (by push_cast; linarith only [hl_le]) _
          have hζp : ζ ^ d.toNat ≤ ζ := by
            cases d with
            | d2 => simp only [Dim.toNat]; nlinarith only [hζ_pos, hζ1]
            | d3 => simp only [Dim.toNat]; nlinarith only [hζ_pos, hζ1, sq_nonneg ζ]
          calc ((2 * l k : ℕ) : ℝ) ^ d.toNat ≤ (2 : ℝ) ^ d.toNat * ζ ^ d.toNat * (R n) ^ d.toNat := by
                rw [← mul_pow, ← mul_pow, mul_assoc]; exact h1
            _ ≤ (2 : ℝ) ^ d.toNat * ζ * (R n) ^ d.toNat := by
                have := mul_le_mul_of_nonneg_left hζp (pow_nonneg zero_le_two d.toNat)
                exact mul_le_mul_of_nonneg_right this hRnp_d.le
        have hdiv : 2 * ((2 * l k : ℕ) : ℝ) ^ d.toNat * (W0.card : ℝ) / mW ^ 2 ≤ 8 * (2 ^ d.toNat) / C_vol_lo * ζ := by
          have heq : 2 * ((2 * l k : ℕ) : ℝ) ^ d.toNat * (W0.card : ℝ) / mW ^ 2 = 8 * ((2 * l k : ℕ) : ℝ) ^ d.toNat / (W0.card : ℝ) := by
            set w0 : ℝ := (W0.card : ℝ); have hw0 : w0 ≠ 0 := hW0_pos.ne'
            have hm : mW = (1 / 2 : ℝ) * w0 := rfl
            rw [hm]; field_simp [hw0]; ring
          rw [heq, div_le_iff₀ hW0_pos]
          calc 8 * ((2 * l k : ℕ) : ℝ) ^ d.toNat ≤ 8 * ((2 : ℝ) ^ d.toNat * ζ * (R n) ^ d.toNat) :=
                mul_le_mul_of_nonneg_left hl_pow (by norm_num)
            _ = (8 * (2 ^ d.toNat) / C_vol_lo * ζ) * (C_vol_lo * (R n) ^ d.toNat) := by field_simp [hClo_pos.ne']
            _ ≤ (8 * (2 ^ d.toNat) / C_vol_lo * ζ) * (W0.card : ℝ) :=
                mul_le_mul_of_nonneg_left hW0_lo (by positivity)
        rw [show 2 * ((2 * l k : ℕ) : ℝ) ^ d.toNat * (W0.card : ℝ) * N * nsq (Φ k) / mW ^ 2 =
          (2 * ((2 * l k : ℕ) : ℝ) ^ d.toNat * (W0.card : ℝ) / mW ^ 2) * (N * nsq (Φ k)) by ring]
        linarith only [mul_le_mul_of_nonneg_right hdiv (mul_nonneg hNpos.le hnsq_k_nn)]
      have hT4_h : (W0.card : ℝ) * ((1 / 2 : ℝ) * (W0.card : ℝ) * (h n : ℝ) * nsq (Φ k)) / mW ^ 2 ≤
          (ε_tol / 32) * N * nsq (Φ k) := by
        have heq : (W0.card : ℝ) * ((1 / 2 : ℝ) * (W0.card : ℝ) * (h n : ℝ) * nsq (Φ k)) / mW ^ 2 = 2 * (h n : ℝ) * nsq (Φ k) := by
          set w0 : ℝ := (W0.card : ℝ); have hw0 : w0 ≠ 0 := hW0_pos.ne'
          have hm : mW = (1 / 2 : ℝ) * w0 := rfl
          rw [hm]; field_simp [hw0]
        have hh_eq : (h n : ℝ) = holeDensity d (L n) (h n) * N := by
          have hNp' : (torusSites d (L n) : ℝ) ≠ 0 := hNpos.ne'
          unfold holeDensity; dsimp only [N]; field_simp [hNp']
        rw [heq, hh_eq]
        linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδsm.le hNpos.le) hnsq_k_nn]
      -- Bound `B_lin` terms + flipped pairs + mag terms in BOTH `hlb_div` and `hvol.2.2`!
      have hB_scale : (fermiRho d n₀ (s₀ k) μ)⁻¹ * (C_21 * (t_s * (2 * μ ^ (d.toReal / 2) * ((Ω k).card : ℝ) * nsq (Φ k)) +
            (1 / (4 * t_s) + 1) * (μ⁻¹ * Xk))) ≤
          (C_21 * (2 * m_F ^ (d.toReal / 2)) / (fermiDensity d m_F / 2)) * t_s * N * nsq (Φ k) +
          (C_21 * (1 / (4 * t_s) + 1) * m_F⁻¹ / (fermiDensity d m_F / 2)) * (Xk / (R n) ^ (-(d.toReal + 2))) := by
        have hρinv : (fermiRho d n₀ (s₀ k) μ)⁻¹ ≤ (fermiDensity d m_F / 2)⁻¹ * (R n) ^ d.toNat := by
          have h1 := inv_anti₀ (by positivity : 0 < fermiDensity d m_F / 2 * ((R n) ^ d.toNat)⁻¹) hρ_lo
          rwa [mul_inv, inv_inv] at h1
        have h1 : (fermiRho d n₀ (s₀ k) μ)⁻¹ * (μ ^ (d.toReal / 2) * ((Ω k).card : ℝ)) ≤
            m_F ^ (d.toReal / 2) / (fermiDensity d m_F / 2) * N := by
          rw [hμ_half (R n) hRnp]
          calc _ ≤ ((fermiDensity d m_F / 2)⁻¹ * (R n) ^ d.toNat) * (m_F ^ (d.toReal / 2) * ((R n) ^ d.toNat)⁻¹ * N) :=
                mul_le_mul hρinv (mul_le_mul_of_nonneg_left hΩk_le_N (by positivity)) (by positivity) (by positivity)
            _ = m_F ^ (d.toReal / 2) / (fermiDensity d m_F / 2) * N := by field_simp [hRnp_d.ne', hρ_mF_pos.ne']
        have h2 : (fermiRho d n₀ (s₀ k) μ)⁻¹ * (μ⁻¹ * Xk) ≤ m_F⁻¹ / (fermiDensity d m_F / 2) * (Xk / (R n) ^ (-(d.toReal + 2))) := by
          have hμe : μ⁻¹ = m_F⁻¹ * (R n) ^ 2 := by dsimp only [μ]; rw [zpow_neg, zpow_two, mul_inv, inv_inv]; ring
          calc _ ≤ ((fermiDensity d m_F / 2)⁻¹ * (R n) ^ d.toNat) * (m_F⁻¹ * (R n) ^ 2 * Xk) := by
                rw [hμe]; exact mul_le_mul_of_nonneg_right hρinv (by positivity)
            _ = m_F⁻¹ / (fermiDensity d m_F / 2) * (Xk / (R n) ^ (-(d.toReal + 2))) := by
                rw [hR_d2_eq (R n) hRnp]; field_simp [hm_F.ne', hρ_mF_pos.ne', hRnp.ne', hRnp_d.ne']
        have h1' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hnsq_k_nn) (show 0 ≤ C_21 * t_s * 2 by positivity)
        have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C_21 * (1 / (4 * t_s) + 1) by positivity)
        have hcomb := add_le_add h1' h2'
        have hlhs : (fermiRho d n₀ (s₀ k) μ)⁻¹ * (C_21 * (t_s * (2 * μ ^ (d.toReal / 2) * ((Ω k).card : ℝ) * nsq (Φ k)) +
              (1 / (4 * t_s) + 1) * (μ⁻¹ * Xk))) =
            C_21 * t_s * 2 * ((fermiRho d n₀ (s₀ k) μ)⁻¹ * (μ ^ (d.toReal / 2) * ((Ω k).card : ℝ)) * nsq (Φ k)) +
            C_21 * (1 / (4 * t_s) + 1) * ((fermiRho d n₀ (s₀ k) μ)⁻¹ * (μ⁻¹ * Xk)) := by ring
        have hrhs : C_21 * t_s * 2 * (m_F ^ (d.toReal / 2) / (fermiDensity d m_F / 2) * N * nsq (Φ k)) +
              C_21 * (1 / (4 * t_s) + 1) * (m_F⁻¹ / (fermiDensity d m_F / 2) * (Xk / (R n) ^ (-(d.toReal + 2)))) =
            (C_21 * (2 * m_F ^ (d.toReal / 2)) / (fermiDensity d m_F / 2)) * t_s * N * nsq (Φ k) +
            (C_21 * (1 / (4 * t_s) + 1) * m_F⁻¹ / (fermiDensity d m_F / 2)) * (Xk / (R n) ^ (-(d.toReal + 2))) := by ring
        linarith only [hcomb, hlhs, hrhs]
      have hW0_ratio : (W0.card : ℝ) / (R n) ^ d.toNat ≤ C_vol_hi ∧ C_vol_lo ≤ (W0.card : ℝ) / (R n) ^ d.toNat :=
        ⟨(div_le_iff₀ hRnp_d).mpr hW0_hi, (le_div_iff₀ hRnp_d).mpr hW0_lo⟩
      have hW02_eq : (W0.card : ℝ) * (W0.card : ℝ) / mW ^ 2 = 4 := by
        set w0 : ℝ := (W0.card : ℝ); have hw0 : w0 ≠ 0 := hW0_pos.ne'
        have hm : mW = (1 / 2 : ℝ) * w0 := rfl
        rw [hm]; field_simp [hw0]; ring
      have h4_le : (4 : ℝ) ≤ 4 * (C_vol_hi / C_vol_lo) ^ 2 := by
        have h1 : 1 ≤ C_vol_hi / C_vol_lo := by rw [one_le_div hClo_pos]; dsimp only [C_vol_lo, C_vol_hi]; linarith only [pow_pos hℓ d.toNat]
        nlinarith only [h1]
      have hmag_spin : (W0.card : ℝ) * (5 * (4 * ((2 * ⌈ℓ * R n / 2⌉₊ + 1 : ℕ) : ℝ) ^ d.toNat *
            (1 + μ * d.toReal * (⌈ℓ * R n / 2⌉₊ : ℝ) ^ 2)) * (Xk / (c₁ * μ ^ (1 + d.toReal / 2)))) / mW ^ 2 ≤
          4 * (C_vol_hi / C_vol_lo ^ 2) * (5 * cW_mag / (c₁ * m_F ^ (1 + d.toReal / 2))) * (Xk / (R n) ^ (-(d.toReal + 2))) := by
        have h1 : ((2 * ⌈ℓ * R n / 2⌉₊ + 1 : ℕ) : ℝ) ^ d.toNat ≤ (2 * ℓ + 1) ^ d.toNat * (R n) ^ d.toNat := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
        have h2 : μ * d.toReal * (⌈ℓ * R n / 2⌉₊ : ℝ) ^ 2 ≤ m_F * d.toReal * (ℓ + 1) ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (⌈ℓ * R n / 2⌉₊ : ℝ)) hrW2 2
          calc μ * d.toReal * (⌈ℓ * R n / 2⌉₊ : ℝ) ^ 2
              ≤ (m_F * (R n) ^ (-2 : ℤ)) * d.toReal * ((ℓ + 1) * R n) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = m_F * d.toReal * (ℓ + 1) ^ 2 := by rw [zpow_neg, zpow_two, mul_pow]; field_simp [hRnp.ne']
        have h3 : 4 * ((2 * ⌈ℓ * R n / 2⌉₊ + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (⌈ℓ * R n / 2⌉₊ : ℝ) ^ 2) ≤
            cW_mag * (R n) ^ d.toNat := by
          dsimp only [cW_mag]
          calc _ ≤ 4 * ((2 * ℓ + 1) ^ d.toNat * (R n) ^ d.toNat) * (1 + m_F * d.toReal * (ℓ + 1) ^ 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by linarith) (by positivity) (by positivity)
            _ = _ := by ring
        have hWdiv : (W0.card : ℝ) * (R n) ^ d.toNat / mW ^ 2 ≤ 4 * (C_vol_hi / C_vol_lo ^ 2) := by
          have heq : (W0.card : ℝ) * (R n) ^ d.toNat / mW ^ 2 = 4 * (R n) ^ d.toNat / (W0.card : ℝ) := by
            set w0 : ℝ := (W0.card : ℝ); have hw0 : w0 ≠ 0 := hW0_pos.ne'
            have hm : mW = (1 / 2 : ℝ) * w0 := rfl
            rw [hm]; field_simp [hw0]; ring
          rw [heq, div_le_iff₀ hW0_pos]
          have hlo1 : 4 * (R n) ^ d.toNat ≤ 4 / C_vol_lo * (W0.card : ℝ) := by
            calc 4 * (R n) ^ d.toNat = (4 / C_vol_lo) * (C_vol_lo * (R n) ^ d.toNat) := by field_simp [hClo_pos.ne']
              _ ≤ (4 / C_vol_lo) * (W0.card : ℝ) := mul_le_mul_of_nonneg_left hW0_lo (by positivity)
          have h1 : 1 ≤ C_vol_hi / C_vol_lo := by rw [one_le_div hClo_pos]; dsimp only [C_vol_lo, C_vol_hi]; linarith only [pow_pos hℓ d.toNat]
          calc 4 * (R n) ^ d.toNat ≤ (4 / C_vol_lo) * (W0.card : ℝ) := hlo1
            _ ≤ (4 * (C_vol_hi / C_vol_lo ^ 2)) * (W0.card : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ hW0_pos.le
                rw [show 4 * (C_vol_hi / C_vol_lo ^ 2) = (4 / C_vol_lo) * (C_vol_hi / C_vol_lo) by ring]
                exact le_mul_of_one_le_right (by positivity) h1
        have h4 : Xk / (c₁ * μ ^ (1 + d.toReal / 2)) = (1 / (c₁ * m_F ^ (1 + d.toReal / 2))) * (Xk / (R n) ^ (-(d.toReal + 2))) := by
          dsimp only [μ]; rw [hμ_pow (R n) hRnp]; ring
        rw [h4]
        calc _ ≤ (W0.card : ℝ) * (5 * (cW_mag * (R n) ^ d.toNat) * ((1 / (c₁ * m_F ^ (1 + d.toReal / 2))) * (Xk / (R n) ^ (-(d.toReal + 2))))) / mW ^ 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num))
                  (mul_nonneg (div_nonneg zero_le_one (mul_nonneg hc₁.le (Real.rpow_nonneg hm_F.le _)))
                    (div_nonneg hXk_nn (Real.rpow_nonneg hRnp.le _)))) (Nat.cast_nonneg _)) hmW2_pos.le
          _ = ((W0.card : ℝ) * (R n) ^ d.toNat / mW ^ 2) * (5 * cW_mag / (c₁ * m_F ^ (1 + d.toReal / 2)) * (Xk / (R n) ^ (-(d.toReal + 2)))) := by ring
          _ ≤ (4 * (C_vol_hi / C_vol_lo ^ 2)) * (5 * cW_mag / (c₁ * m_F ^ (1 + d.toReal / 2)) * (Xk / (R n) ^ (-(d.toReal + 2)))) :=
              mul_le_mul_of_nonneg_right hWdiv (by positivity)
          _ = _ := by ring
      -- Bound `hvol.2.2` (Case 1 outside holes)
      have hvol_clean : ∑ x ∈ (Ω k)ᶜ, tjEventAProb (windowBox d (L n) (R n) ℓ x) (Φ k) ≤
          C_vol_hi * (R n) ^ d.toNat * Hk +
          5 * C_vol_hi * (C_21 * (2 * m_F ^ (d.toReal / 2))) * t_s * N * nsq (Φ k) +
          (5 * C_vol_hi * (C_21 * (1 / (4 * t_s) + 1) * m_F⁻¹) +
            2 * (2 * fermiDensity d m_F) * cW_mag / (c₁ * m_F ^ (1 + d.toReal / 2))) * (Xk / (R n) ^ (-(d.toReal + 2))) := by
        have hW_Hk : (W0.card : ℝ) * Hk ≤ C_vol_hi * (R n) ^ d.toNat * Hk := mul_le_mul_of_nonneg_right hW0_hi hHk_nn
        have hW_B : (W0.card : ℝ) * (C_21 * (t_s * (2 * μ ^ (d.toReal / 2) * ((Ω k).card : ℝ) * nsq (Φ k)) +
              (1 / (4 * t_s) + 1) * (μ⁻¹ * Xk))) ≤
            C_vol_hi * C_21 * (t_s * (2 * m_F ^ (d.toReal / 2)) * N * nsq (Φ k) +
              (1 / (4 * t_s) + 1) * m_F⁻¹ * (Xk / (R n) ^ (-(d.toReal + 2)))) := by
          have h1 : (W0.card : ℝ) * (μ ^ (d.toReal / 2) * ((Ω k).card : ℝ)) ≤ C_vol_hi * m_F ^ (d.toReal / 2) * N := by
            rw [hμ_half (R n) hRnp]
            calc _ ≤ (C_vol_hi * (R n) ^ d.toNat) * (m_F ^ (d.toReal / 2) * ((R n) ^ d.toNat)⁻¹ * N) :=
                  mul_le_mul hW0_hi (mul_le_mul_of_nonneg_left hΩk_le_N (by positivity)) (by positivity) (by positivity)
              _ = C_vol_hi * m_F ^ (d.toReal / 2) * N := by field_simp [hRnp_d.ne']
          have h2 : (W0.card : ℝ) * (μ⁻¹ * Xk) ≤ C_vol_hi * m_F⁻¹ * (Xk / (R n) ^ (-(d.toReal + 2))) := by
            have hμe : μ⁻¹ = m_F⁻¹ * (R n) ^ 2 := by dsimp only [μ]; rw [zpow_neg, zpow_two, mul_inv, inv_inv]; ring
            calc _ ≤ (C_vol_hi * (R n) ^ d.toNat) * (m_F⁻¹ * (R n) ^ 2 * Xk) := by
                  rw [hμe]; exact mul_le_mul_of_nonneg_right hW0_hi (by positivity)
              _ = C_vol_hi * m_F⁻¹ * (Xk / (R n) ^ (-(d.toReal + 2))) := by
                  rw [hR_d2_eq (R n) hRnp]; field_simp [hm_F.ne', hRnp.ne', hRnp_d.ne']
          have h1' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hnsq_k_nn) (show 0 ≤ C_21 * t_s * 2 by positivity)
          have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C_21 * (1 / (4 * t_s) + 1) by positivity)
          have hcomb := add_le_add h1' h2'
          have hlhs : (W0.card : ℝ) * (C_21 * (t_s * (2 * μ ^ (d.toReal / 2) * ((Ω k).card : ℝ) * nsq (Φ k)) +
                (1 / (4 * t_s) + 1) * (μ⁻¹ * Xk))) =
              C_21 * t_s * 2 * ((W0.card : ℝ) * (μ ^ (d.toReal / 2) * ((Ω k).card : ℝ)) * nsq (Φ k)) +
              C_21 * (1 / (4 * t_s) + 1) * ((W0.card : ℝ) * (μ⁻¹ * Xk)) := by ring
          have hrhs : C_21 * t_s * 2 * (C_vol_hi * m_F ^ (d.toReal / 2) * N * nsq (Φ k)) +
                C_21 * (1 / (4 * t_s) + 1) * (C_vol_hi * m_F⁻¹ * (Xk / (R n) ^ (-(d.toReal + 2)))) =
              C_vol_hi * C_21 * (t_s * (2 * m_F ^ (d.toReal / 2)) * N * nsq (Φ k) +
                (1 / (4 * t_s) + 1) * m_F⁻¹ * (Xk / (R n) ^ (-(d.toReal + 2)))) := by ring
          linarith only [hcomb, hlhs, hrhs]
        have hmag_out : 8 * fermiRho d n₀ (s₀ k) μ * ((2 * ⌈ℓ * R n / 2⌉₊ + 1 : ℕ) : ℝ) ^ d.toNat *
              (1 + μ * d.toReal * (⌈ℓ * R n / 2⌉₊ : ℝ) ^ 2) * (Xk / (c₁ * μ ^ (1 + d.toReal / 2))) ≤
            2 * (2 * fermiDensity d m_F) * cW_mag / (c₁ * m_F ^ (1 + d.toReal / 2)) * (Xk / (R n) ^ (-(d.toReal + 2))) := by
          have h1 : ((2 * ⌈ℓ * R n / 2⌉₊ + 1 : ℕ) : ℝ) ^ d.toNat ≤ (2 * ℓ + 1) ^ d.toNat * (R n) ^ d.toNat := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
          have h2 : μ * d.toReal * (⌈ℓ * R n / 2⌉₊ : ℝ) ^ 2 ≤ m_F * d.toReal * (ℓ + 1) ^ 2 := by
            have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (⌈ℓ * R n / 2⌉₊ : ℝ)) hrW2 2
            calc _ ≤ (m_F * (R n) ^ (-2 : ℤ)) * d.toReal * ((ℓ + 1) * R n) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
              _ = m_F * d.toReal * (ℓ + 1) ^ 2 := by rw [zpow_neg, zpow_two, mul_pow]; field_simp [hRnp.ne']
          have h3 : 8 * fermiRho d n₀ (s₀ k) μ * ((2 * ⌈ℓ * R n / 2⌉₊ + 1 : ℕ) : ℝ) ^ d.toNat *
                (1 + μ * d.toReal * (⌈ℓ * R n / 2⌉₊ : ℝ) ^ 2) ≤ 2 * (2 * fermiDensity d m_F) * cW_mag := by
            dsimp only [cW_mag]
            calc _ ≤ 8 * (2 * fermiDensity d m_F * ((R n) ^ d.toNat)⁻¹) * ((2 * ℓ + 1) ^ d.toNat * (R n) ^ d.toNat) *
                  (1 + m_F * d.toReal * (ℓ + 1) ^ 2) := by
                  have h4 := mul_le_mul_of_nonneg_left hρ_hi (by norm_num : (0 : ℝ) ≤ 8)
                  have h5 := mul_le_mul h4 h1 (by positivity) (by positivity)
                  exact mul_le_mul h5 (by linarith) (by positivity) (by positivity)
              _ = _ := by field_simp [hRnp_d.ne']; ring
          have h4 : Xk / (c₁ * μ ^ (1 + d.toReal / 2)) = (1 / (c₁ * m_F ^ (1 + d.toReal / 2))) * (Xk / (R n) ^ (-(d.toReal + 2))) := by
            dsimp only [μ]; rw [hμ_pow (R n) hRnp]; ring
          rw [h4]
          have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 1 / (c₁ * m_F ^ (1 + d.toReal / 2)) * (Xk / (R n) ^ (-(d.toReal + 2))))
          linarith only [h5, show 2 * (2 * fermiDensity d m_F) * cW_mag * (1 / (c₁ * m_F ^ (1 + d.toReal / 2)) * (Xk / (R n) ^ (-(d.toReal + 2)))) =
            2 * (2 * fermiDensity d m_F) * cW_mag / (c₁ * m_F ^ (1 + d.toReal / 2)) * (Xk / (R n) ^ (-(d.toReal + 2))) by ring]
        linarith [hvol.2.2, hW_Hk, mul_le_mul_of_nonneg_left hW_B (by norm_num : (0 : ℝ) ≤ 5), hmag_out]
      -- Combine `hT1, hT2, hT3, hT4_h, hB_scale, hmag_spin, hvol_clean`!
      have hts_err : A_ts * t_s = ε_tol / 32 := by dsimp only [t_s]; field_simp [hAts_pos.ne']
      have hC22_s : C_22 * (t_s * (2 * ((Ω k).card : ℝ) * nsq (Φ k)) + (1 / (4 * t_s)) * (Xk / (c₁ * μ ^ (1 + d.toReal / 2)))) ≤
          2 * C_22 * t_s * N * nsq (Φ k) + C_22 * (1 / (4 * t_s)) / (c₁ * m_F ^ (1 + d.toReal / 2)) * (Xk / (R n) ^ (-(d.toReal + 2))) := by
        have h4 : Xk / (c₁ * μ ^ (1 + d.toReal / 2)) = (1 / (c₁ * m_F ^ (1 + d.toReal / 2))) * (Xk / (R n) ^ (-(d.toReal + 2))) := by
          dsimp only [μ]; rw [hμ_pow (R n) hRnp]; ring
        rw [h4]
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΩk_le_N hnsq_k_nn) (show 0 ≤ C_22 * t_s * 2 by positivity)
        linarith [show C_22 * (t_s * (2 * ((Ω k).card : ℝ) * nsq (Φ k)) + (1 / (4 * t_s)) * (1 / (c₁ * m_F ^ (1 + d.toReal / 2)) * (Xk / (R n) ^ (-(d.toReal + 2))))) =
          C_22 * t_s * 2 * (((Ω k).card : ℝ) * nsq (Φ k)) + C_22 * (1 / (4 * t_s)) / (c₁ * m_F ^ (1 + d.toReal / 2)) * (Xk / (R n) ^ (-(d.toReal + 2))) by ring]
      have hflip_div : (W0.card : ℝ) * ((W0.card : ℝ) * ((fermiRho d n₀ (s₀ k) μ)⁻¹ *
            (C_21 * (t_s * (2 * μ ^ (d.toReal / 2) * ((Ω k).card : ℝ) * nsq (Φ k)) + (1 / (4 * t_s) + 1) * (μ⁻¹ * Xk))) +
            C_22 * (t_s * (2 * ((Ω k).card : ℝ) * nsq (Φ k)) + (1 / (4 * t_s)) * (Xk / (c₁ * μ ^ (1 + d.toReal / 2)))))) / mW ^ 2 ≤
          4 * (C_vol_hi / C_vol_lo) ^ 2 * ((C_21 * (2 * m_F ^ (d.toReal / 2)) / (fermiDensity d m_F / 2) + 2 * C_22) * t_s * N * nsq (Φ k) +
            (C_21 * (1 / (4 * t_s) + 1) * m_F⁻¹ / (fermiDensity d m_F / 2) + C_22 * (1 / (4 * t_s)) / (c₁ * m_F ^ (1 + d.toReal / 2))) *
              (Xk / (R n) ^ (-(d.toReal + 2)))) := by
        have hmul_assoc_div : ∀ a : ℝ, (W0.card : ℝ) * ((W0.card : ℝ) * a) / mW ^ 2 = ((W0.card : ℝ) * (W0.card : ℝ) / mW ^ 2) * a :=
          fun _ => by ring
        rw [hmul_assoc_div, hW02_eq]
        have hsum_nn : 0 ≤ (C_21 * (2 * m_F ^ (d.toReal / 2)) / (fermiDensity d m_F / 2) + 2 * C_22) * t_s * N * nsq (Φ k) +
            (C_21 * (1 / (4 * t_s) + 1) * m_F⁻¹ / (fermiDensity d m_F / 2) + C_22 * (1 / (4 * t_s)) / (c₁ * m_F ^ (1 + d.toReal / 2))) *
              (Xk / (R n) ^ (-(d.toReal + 2))) := by positivity
        have h1 : (fermiRho d n₀ (s₀ k) μ)⁻¹ * (C_21 * (t_s * (2 * μ ^ (d.toReal / 2) * ((Ω k).card : ℝ) * nsq (Φ k)) + (1 / (4 * t_s) + 1) * (μ⁻¹ * Xk))) +
            C_22 * (t_s * (2 * ((Ω k).card : ℝ) * nsq (Φ k)) + (1 / (4 * t_s)) * (Xk / (c₁ * μ ^ (1 + d.toReal / 2)))) ≤
            (C_21 * (2 * m_F ^ (d.toReal / 2)) / (fermiDensity d m_F / 2) + 2 * C_22) * t_s * N * nsq (Φ k) +
            (C_21 * (1 / (4 * t_s) + 1) * m_F⁻¹ / (fermiDensity d m_F / 2) + C_22 * (1 / (4 * t_s)) / (c₁ * m_F ^ (1 + d.toReal / 2))) *
              (Xk / (R n) ^ (-(d.toReal + 2))) := by
          linarith only [hB_scale, hC22_s]
        exact (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)).trans (mul_le_mul_of_nonneg_right h4_le hsum_nn)
      have hts_comb : (4 * (C_vol_hi / C_vol_lo) ^ 2 * (C_21 * (2 * m_F ^ (d.toReal / 2)) / (fermiDensity d m_F / 2) + 2 * C_22) +
            5 * C_vol_hi * (C_21 * (2 * m_F ^ (d.toReal / 2)))) * t_s ≤ ε_tol / 32 := by
        dsimp only [A_ts] at hts_err; linarith only [hts_err, hts_pos]
      have hts_comb_s := mul_le_mul_of_nonneg_right hts_comb (mul_nonneg hNpos.le hnsq_k_nn)
      have hlb_sub : ((Ω k).card : ℝ) * nsq (Φ k) - (∑ x ∈ Ω k, tjBoxSpinSq (windowBox d (L n) (R n) ℓ x) (Φ k)) / mW ^ 2 ≤
          (((Ω k).card : ℝ) * nsq (Φ k) - ((Win.card : ℝ) / 2) ^ 2 * (((Ω k).card : ℝ) - ζ * N) * nsq (Φ k) / mW ^ 2) +
          2 * (W0.card : ℝ) * ((W0.card : ℝ) - (Win.card : ℝ)) * N * nsq (Φ k) / mW ^ 2 +
          2 * ((2 * l k : ℕ) : ℝ) ^ d.toNat * (W0.card : ℝ) * N * nsq (Φ k) / mW ^ 2 +
          (W0.card : ℝ) * ((1 / 2 : ℝ) * (W0.card : ℝ) * (h n : ℝ) * nsq (Φ k)) / mW ^ 2 +
          (W0.card : ℝ) * ((W0.card : ℝ) * ((fermiRho d n₀ (s₀ k) μ)⁻¹ *
            (C_21 * (t_s * (2 * μ ^ (d.toReal / 2) * ((Ω k).card : ℝ) * nsq (Φ k)) + (1 / (4 * t_s) + 1) * (μ⁻¹ * Xk))) +
            C_22 * (t_s * (2 * ((Ω k).card : ℝ) * nsq (Φ k)) + (1 / (4 * t_s)) * (Xk / (c₁ * μ ^ (1 + d.toReal / 2)))))) / mW ^ 2 +
          (W0.card : ℝ) * (5 * (4 * ((2 * ⌈ℓ * R n / 2⌉₊ + 1 : ℕ) : ℝ) ^ d.toNat *
            (1 + μ * d.toReal * (⌈ℓ * R n / 2⌉₊ : ℝ) ^ 2)) * (Xk / (c₁ * μ ^ (1 + d.toReal / 2)))) / mW ^ 2 := by
        have hsplit : ∀ a b c : ℝ, (W0.card : ℝ) * (a + b + c) / mW ^ 2 =
            (W0.card : ℝ) * a / mW ^ 2 + (W0.card : ℝ) * b / mW ^ 2 + (W0.card : ℝ) * c / mW ^ 2 := fun _ _ _ => by ring
        have hlb_div' := hlb_div
        simp only [sub_div] at hlb_div'
        rw [hsplit] at hlb_div'
        dsimp only [W0, Win, N, Xk] at *
        linarith only [hlb_div']
      dsimp only [A_Xs]
      linarith [hlb_sub, hT1, hT2, hT3, hT4_h, hflip_div, hmag_spin, hvol_clean, hts_comb_s]
    -- Sum `hk_core` over `k : Fin K_ens` and divide by `N`!
    have hsum_core : (∑ k : Fin K_ens, (((Ω k).card : ℝ) * nsq (Φ k) -
          (∑ x ∈ Ω k, tjBoxSpinSq (windowBox d (L n) (R n) ℓ x) (Φ k)) / mW ^ 2)) +
        (∑ k : Fin K_ens, ∑ x ∈ (Ω k)ᶜ, tjEventAProb (windowBox d (L n) (R n) ℓ x) (Φ k)) ≤
        (ε_tol / 64 + ε_tol / 8 + ε_tol / 32 + ε_tol / 32 + (8 * (2 ^ d.toNat) / C_vol_lo + 1) * ζ +
          C_vol_hi * (2 * c_lim) * ε_err + A_Xs * C_X * (ζ + ε_err)) * N := by
      have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk_core k
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at h1
      rw [hnsq1, mul_one] at h1
      have hH_s : (R n) ^ d.toNat * ∑ k : Fin K_ens, ∑ x ∈ (Ω k)ᶜ, vacProb x (Φ k) ≤ (2 * c_lim) * N * ε_err := by
        have hh_eq : (h n : ℝ) = holeDensity d (L n) (h n) * N := by
          have hNp' : (torusSites d (L n) : ℝ) ≠ 0 := hNpos.ne'
          unfold holeDensity; dsimp only [N]; field_simp [hNp']
        rw [hR_pow_eq (R n) hRnp] at hcn
        calc _ ≤ (R n) ^ d.toNat * (ε_err * (holeDensity d (L n) (h n) * N)) :=
              mul_le_mul_of_nonneg_left (hh_eq ▸ hHout_bd) hRnp_d.le
          _ = (holeDensity d (L n) (h n) * (R n) ^ d.toNat) * N * ε_err := by ring
          _ ≤ (2 * c_lim) * N * ε_err := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcn.le hNpos.le) hεerr_pos.le
      have hX_s : (∑ k : Fin K_ens, ∫ ω, labelWeight (l k) (v k) (holeVec (Φ k)) ω *
            ∑ α : Fin (nW k), excessX d n₀ (s₀ k) μ (winOmega (Ω k) (c k α) (m k α))
              (fun u => cbarD (l k) (v k) ω (torChD (c k α) u))
              (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ k)) (Ω k) (c k α) (m k α) (z k α) ω)
            ∂allMeasure (Site d.toNat (L n)) (Site d.toNat (L n))) / (R n) ^ (-(d.toReal + 2)) ≤
          C_X * (ζ + ε_err) * N := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hRnp _)]; exact hX_bd
      linarith [h1, mul_le_mul_of_nonneg_left hH_s hChi_pos.le, mul_le_mul_of_nonneg_left hX_s hAXs_pos.le]
    have hcard_univ : (Fintype.card (Site d.toNat (L n)) : ℝ) = N := by
      unfold Site N torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hWx_card : ∀ x, (windowBox d (L n) (R n) ℓ x).card = W0.card := fun x => windowBox_card_eq_zero d (L n) (R n) ℓ x
    have hεerr_s : A_err_s * ε_err = ε_tol / 32 := by dsimp only [ε_err]; field_simp [hAerrs_pos.ne']
    have hζ_le_sum : ζ ≤ ζ + Real.sqrt ζ := by linarith only [Real.sqrt_nonneg ζ]
    have hcore_small : (ε_tol / 64 + ε_tol / 8 + ε_tol / 32 + ε_tol / 32 + (8 * (2 ^ d.toNat) / C_vol_lo + 1) * ζ +
          C_vol_hi * (2 * c_lim) * ε_err + A_Xs * C_X * (ζ + ε_err)) +
          C_p * (ζ + Real.sqrt ζ + ε_err) + 4 * ε_err + 2 / (W0.card : ℝ) ≤ ε_tol := by
      have h1 : (8 * (2 ^ d.toNat) / C_vol_lo + 1 + A_Xs * C_X + C_p) * (ζ + Real.sqrt ζ) ≤ A_ζs * (ζ + Real.sqrt ζ) := by
        dsimp only [A_ζs]; exact mul_le_mul_of_nonneg_right (by linarith only []) (add_nonneg hζ_pos.le (Real.sqrt_nonneg ζ))
      have h2 : (C_vol_hi * (2 * c_lim) + A_Xs * C_X + C_p + 4) * ε_err ≤ A_err_s * ε_err := by
        dsimp only [A_err_s]; exact mul_le_mul_of_nonneg_right (by linarith only []) hεerr_pos.le
      have h3 : (8 * (2 ^ d.toNat) / C_vol_lo + 1 + A_Xs * C_X) * ζ ≤ (8 * (2 ^ d.toNat) / C_vol_lo + 1 + A_Xs * C_X) * (ζ + Real.sqrt ζ) :=
        mul_le_mul_of_nonneg_left hζ_le_sum (by positivity)
      linarith only [h1, h2, h3, hζ_err, hεerr_s, h2_div_W0, hε_tol]
    -- Conclude BOTH `p - ε_tol ≤ avgBoxSpinNorm` AND `|avgEventASpinNorm - avgEventAProb| ≤ ε_tol`!
    refine ⟨?_, ?_⟩
    · -- `p - ε_tol ≤ avgBoxSpinNorm`
      unfold avgBoxSpinNorm
      simp_rw [hWx_card]
      have hclose_box : N⁻¹ * ∑ x : Site d.toNat (L n), (∑ k : Fin K_ens, tjBoxSpinSq (windowBox d (L n) (R n) ℓ x) (Φ k)) / mW ^ 2 -
            4 * ε_err ≤
          N⁻¹ * ∑ x : Site d.toNat (L n), stateExpect (boxSpinSq (windowBox d (L n) (R n) ℓ x)) (ρ n) / mW ^ 2 := by
        have h1 : ∀ x : Site d.toNat (L n), (∑ k : Fin K_ens, tjBoxSpinSq (windowBox d (L n) (R n) ℓ x) (Φ k)) / mW ^ 2 - 4 * ε_err ≤
            stateExpect (boxSpinSq (windowBox d (L n) (R n) ℓ x)) (ρ n) / mW ^ 2 := fun x => by
          have hb := (abs_le.mp (hbox_err (windowBox d (L n) (R n) ℓ x))).1
          rw [hWx_card x] at hb
          have hdiv : ε_err * (W0.card : ℝ) ^ 2 / mW ^ 2 = 4 * ε_err := by
            set w0 : ℝ := (W0.card : ℝ); have hw0 : w0 ≠ 0 := hW0_pos.ne'
            have hm : mW = (1 / 2 : ℝ) * w0 := rfl
            rw [hm]; field_simp [hw0]; norm_num
          have h2 := div_le_div_of_nonneg_right hb hmW2_pos.le
          rw [sub_div, neg_div, hdiv] at h2; linarith
        have h2 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h1 x
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_univ] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hNpos.le)
        rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul] at h3; exact h3
      have hge_Ω : ∑ k : Fin K_ens, (∑ x ∈ Ω k, tjBoxSpinSq (windowBox d (L n) (R n) ℓ x) (Φ k)) / mW ^ 2 ≤
          ∑ x : Site d.toNat (L n), (∑ k : Fin K_ens, tjBoxSpinSq (windowBox d (L n) (R n) ℓ x) (Φ k)) / mW ^ 2 := by
        simp_rw [Finset.sum_div]; rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
          div_nonneg (tjBoxSpinSq_bounds _ _).1 hmW2_pos.le
      have hevA_nn : 0 ≤ ∑ k : Fin K_ens, ∑ x ∈ (Ω k)ᶜ, tjEventAProb (windowBox d (L n) (R n) ℓ x) (Φ k) :=
        Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have hcancel_N : ∀ a : ℝ, N⁻¹ * (a * N) = a := fun a => by field_simp [hNpos.ne']
      have hdiv_core := mul_le_mul_of_nonneg_left hsum_core (inv_nonneg.mpr hNpos.le)
      rw [mul_add, Finset.sum_sub_distrib, mul_sub, hcancel_N] at hdiv_core
      have hp_lo : p - C_p * (ζ + Real.sqrt ζ + ε_err) ≤ N⁻¹ * ∑ k : Fin K_ens, ((Ω k).card : ℝ) * nsq (Φ k) := by
        have := (abs_le.mp hp_bd).1; rw [div_eq_inv_mul] at this; linarith
      have hge_Ω' := mul_le_mul_of_nonneg_left hge_Ω (inv_nonneg.mpr hNpos.le)
      have hevA_nn' := mul_nonneg (inv_nonneg.mpr hNpos.le) hevA_nn
      change p - ε_tol ≤ N⁻¹ * ∑ x : Site d.toNat (L n), stateExpect (boxSpinSq (windowBox d (L n) (R n) ℓ x)) (ρ n) / mW ^ 2
      linarith [hclose_box, hge_Ω', hdiv_core, hp_lo, hevA_nn', hcore_small, show 0 ≤ 2 / (W0.card : ℝ) by positivity]
    · -- `|avgEventASpinNorm - avgEventAProb| ≤ ε_tol`
      unfold avgEventASpinNorm avgEventAProb
      simp_rw [hWx_card, hprob_eq]
      change |N⁻¹ * ∑ x, stateExpect (hasHoleOp (windowBox d (L n) (R n) ℓ x) * boxSpinSq (windowBox d (L n) (R n) ℓ x)) (ρ n) / mW ^ 2 -
        N⁻¹ * ∑ x, ∑ k, tjEventAProb (windowBox d (L n) (R n) ℓ x) (Φ k)| ≤ ε_tol
      have hclose_evA : |N⁻¹ * ∑ x, stateExpect (hasHoleOp (windowBox d (L n) (R n) ℓ x) * boxSpinSq (windowBox d (L n) (R n) ℓ x)) (ρ n) / mW ^ 2 -
            N⁻¹ * ∑ x, (∑ k, tjEventASpinSq (windowBox d (L n) (R n) ℓ x) (Φ k)) / mW ^ 2| ≤ 4 * ε_err := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
        have h1 : ∀ x : Site d.toNat (L n), |stateExpect (hasHoleOp (windowBox d (L n) (R n) ℓ x) * boxSpinSq (windowBox d (L n) (R n) ℓ x)) (ρ n) / mW ^ 2 -
            (∑ k, tjEventASpinSq (windowBox d (L n) (R n) ℓ x) (Φ k)) / mW ^ 2| ≤ 4 * ε_err := fun x => by
          rw [← sub_div, abs_div, abs_of_pos hmW2_pos, div_le_iff₀ hmW2_pos]
          have h2 := hevA_err (windowBox d (L n) (R n) ℓ x); rw [hWx_card x] at h2
          have h3 : 4 * ε_err * mW ^ 2 = ε_err * (W0.card : ℝ) ^ 2 := by dsimp only [mW]; ring
          rwa [h3]
        have h2 := (Finset.abs_sum_le_sum_abs _ (Finset.univ : Finset (Site d.toNat (L n)))).trans (Finset.sum_le_sum fun x _ => h1 x)
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_univ] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hNpos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul] at h3
      -- Bound `|N⁻¹ * ∑ k, ∑ x, (tjEventASpinSq / mW^2 - tjEventAProb)|` via `single_phi_eventA_diff_bound`!
      have hevA_ens : |N⁻¹ * ∑ x, (∑ k, tjEventASpinSq (windowBox d (L n) (R n) ℓ x) (Φ k)) / mW ^ 2 -
            N⁻¹ * ∑ x, ∑ k, tjEventAProb (windowBox d (L n) (R n) ℓ x) (Φ k)| ≤ ε_tol - 4 * ε_err := by
        have hrew : N⁻¹ * ∑ x, (∑ k, tjEventASpinSq (windowBox d (L n) (R n) ℓ x) (Φ k)) / mW ^ 2 -
              N⁻¹ * ∑ x, ∑ k, tjEventAProb (windowBox d (L n) (R n) ℓ x) (Φ k) =
            N⁻¹ * ∑ k : Fin K_ens, ∑ x : Site d.toNat (L n),
              (tjEventASpinSq (windowBox d (L n) (R n) ℓ x) (Φ k) / mW ^ 2 - tjEventAProb (windowBox d (L n) (R n) ℓ x) (Φ k)) := by
          simp_rw [Finset.sum_div, Finset.sum_sub_distrib]
          rw [mul_sub, Finset.sum_comm (f := fun k x => tjEventASpinSq (windowBox d (L n) (R n) ℓ x) (Φ k) / mW ^ 2),
            Finset.sum_comm (f := fun k x => tjEventAProb (windowBox d (L n) (R n) ℓ x) (Φ k))]
        rw [hrew, abs_le]
        have hev_k := fun k => single_phi_eventA_diff_bound d (L n) (R n) ℓ hW0_nat_pos (Φ k) (Ω k)
        have hN_div_mW : N / mW = N * (2 / (W0.card : ℝ)) := by
          set w0 : ℝ := (W0.card : ℝ); have hw0 : w0 ≠ 0 := hW0_pos.ne'
          have hm : mW = (1 / 2 : ℝ) * w0 := rfl
          rw [hm]; field_simp [hw0]
        have hcancel_N : ∀ a : ℝ, N⁻¹ * (a * N) = a := fun a => by field_simp [hNpos.ne']
        constructor
        · -- Lower bound: `-RHS ≤ LHS`, i.e., `N⁻¹ * ∑ k, ∑ x, (prob - spin/mW^2) ≤ ε_tol - 4 * ε_err`
          have h1 : -(N⁻¹ * ∑ k : Fin K_ens, ∑ x : Site d.toNat (L n),
                (tjEventASpinSq (windowBox d (L n) (R n) ℓ x) (Φ k) / mW ^ 2 - tjEventAProb (windowBox d (L n) (R n) ℓ x) (Φ k))) =
              N⁻¹ * ∑ k : Fin K_ens, ∑ x : Site d.toNat (L n),
                (tjEventAProb (windowBox d (L n) (R n) ℓ x) (Φ k) - tjEventASpinSq (windowBox d (L n) (R n) ℓ x) (Φ k) / mW ^ 2) := by
            rw [← mul_neg, ← Finset.sum_neg_distrib]; congr 1
            refine Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
          have h2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (hev_k k).2
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hnsq1, mul_one, ← Finset.sum_div] at h2
          have h2' : (∑ k : Fin K_ens, ∑ x : Site d.toNat (L n),
                (tjEventAProb (windowBox d (L n) (R n) ℓ x) (Φ k) - tjEventASpinSq (windowBox d (L n) (R n) ℓ x) (Φ k) / mW ^ 2)) ≤
              (ε_tol / 64 + ε_tol / 8 + ε_tol / 32 + ε_tol / 32 + (8 * (2 ^ d.toNat) / C_vol_lo + 1) * ζ +
                C_vol_hi * (2 * c_lim) * ε_err + A_Xs * C_X * (ζ + ε_err)) * N + N / mW := by
            dsimp only [W0, N, mW] at h2 hsum_core ⊢; linarith only [h2, hsum_core]
          have h3 := mul_le_mul_of_nonneg_left h2' (inv_nonneg.mpr hNpos.le)
          rw [hN_div_mW, mul_add, hcancel_N,
            show N⁻¹ * (N * (2 / (W0.card : ℝ))) = 2 / (W0.card : ℝ) by field_simp [hNpos.ne']] at h3
          have hCp_nn : 0 ≤ C_p * (ζ + Real.sqrt ζ + ε_err) := by positivity
          linarith only [h1, h3, hcore_small, hCp_nn]
        · -- Upper bound: `≤ 2 / W0.card ≤ ε_tol / 16 ≤ ε_tol - 4 * ε_err`
          have h2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (hev_k k).1
          rw [← Finset.mul_sum, hnsq1, mul_one, hN_div_mW] at h2
          have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hNpos.le)
          rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul] at h3
          have h4 : 4 * ε_err ≤ ε_tol / 32 := by
            have h4A : 4 ≤ A_err_s := by
              dsimp only [A_err_s]
              linarith only [hCp, mul_nonneg hAXs_pos.le hCX.le, mul_nonneg hChi_pos.le (by linarith only [hc_lim] : 0 ≤ 2 * c_lim)]
            have : 4 * ε_err ≤ A_err_s * ε_err := mul_le_mul_of_nonneg_right h4A hεerr_pos.le
            linarith only [this, hεerr_s]
          linarith only [h3, h2_div_W0, h4, hε_tol]
      have htri := abs_add_le
        (N⁻¹ * ∑ x, stateExpect (hasHoleOp (windowBox d (L n) (R n) ℓ x) * boxSpinSq (windowBox d (L n) (R n) ℓ x)) (ρ n) / mW ^ 2 -
          N⁻¹ * ∑ x, (∑ k, tjEventASpinSq (windowBox d (L n) (R n) ℓ x) (Φ k)) / mW ^ 2)
        (N⁻¹ * ∑ x, (∑ k, tjEventASpinSq (windowBox d (L n) (R n) ℓ x) (Φ k)) / mW ^ 2 -
          N⁻¹ * ∑ x, ∑ k, tjEventAProb (windowBox d (L n) (R n) ℓ x) (Φ k))
      rw [sub_add_sub_cancel] at htri
      linarith only [htri, hclose_evA, hevA_ens]
  -- Deduce Conclusion 2 (`p ≤ liminf avgBoxSpinNorm`) and Conclusion 3 (`avgEventASpinNorm - avgEventAProb → 0`) from `hspin_both`!
  refine ⟨?_, ?_⟩
  · -- Conclusion 2: `p ≤ liminf avgBoxSpinNorm`
    have hbd_up : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n => avgBoxSpinNorm d (L n) (R n) ℓ (ρ n)) :=
      ⟨3, Filter.eventually_map.mpr (Eventually.of_forall fun n =>
        (abs_le.mp (avgBoxSpinNorm_abs_le_three d (L n) (hRpos n).le hℓ.le (ρ n) (hpos n) (htr n))).2)⟩
    have hbd_lo : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n => avgBoxSpinNorm d (L n) (R n) ℓ (ρ n)) :=
      Filter.isCoboundedUnder_le_of_le atTop (f := fun n => avgBoxSpinNorm d (L n) (R n) ℓ (ρ n)) (x := -3) fun n =>
        (abs_le.mp (avgBoxSpinNorm_abs_le_three d (L n) (hRpos n).le hℓ.le (ρ n) (hpos n) (htr n))).1
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 : p - ε ≤ Filter.liminf (fun n => avgBoxSpinNorm d (L n) (R n) ℓ (ρ n)) atTop :=
      Filter.le_liminf_of_le hbd_up.isCoboundedUnder_ge ((hspin_both ε hε).mono fun n hn => hn.1)
    linarith
  · -- Conclusion 3: `avgEventASpinNorm - avgEventAProb → 0`
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hspin_both (ε / 2) (by positivity))
    exact ⟨N₁, fun n hn => by rw [Real.dist_eq, sub_zero]; linarith [(hN₁ n hn).2]⟩

/-- **Master Theorem 1.2 Assembly (`assemble_theorem_1_2_from_ensemble`):** -/
private lemma assemble_theorem_1_2_from_ensemble (d : Dim) (m_F c_lim p ℓ : ℝ)
    (hm_F : 0 < m_F) (hc_lim : 0 < c_lim) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hℓ : 0 < ℓ)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (R : ℕ → ℝ) (hRpos : ∀ n, 0 < R n)
    (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n) atTop atTop)
    (hc_tend : Tendsto (fun n => holeDensity d (L n) (h n) * (R n) ^ d.toReal) atTop (𝓝 c_lim))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (hpos : ∀ n, (ρ n).IsPositive) (htr : ∀ n, LinearMap.trace ℂ _ (ρ n) = 1)
    (μ_dpp : ProbabilityMeasure (PointConfig d.toNat ℓ))
    (hμ_dpp : IsDeterminantalProcess d m_F ℓ μ_dpp)
    (hens : ∃ (C_X C_p : ℝ), 0 < C_X ∧ 0 < C_p ∧
      ∀ (ζ : ℝ), 0 < ζ → ζ ≤ 1 →
      ∀ (η_bound : ℕ → ℝ), (∀ k, 0 < η_bound k) →
      ∀ (μ_bound : ℕ → ℝ → ℝ), (∀ k r, 0 < r → 0 < μ_bound k r) →
      ∃ (n₀ : ℕ) (η_scale : ℝ), 1 ≤ n₀ ∧ 0 < η_scale ∧ η_scale ≤ η_bound n₀ ∧
      ∀ (ε_err : ℝ), 0 < ε_err → ∀ᶠ n : ℕ in atTop,
        let μ := m_F * (R n) ^ (-2 : ℤ)
        let N := (torusSites d (L n) : ℝ)
        μ ≤ μ_bound n₀ η_scale ∧
        ∃ (K_ens : ℕ)
          (Φ : Fin K_ens → TJConf (Site d.toNat (L n)) → ℂ)
          (Ω : Fin K_ens → Finset (Site d.toNat (L n)))
          (s₀ l : Fin K_ens → ℕ) (v : Fin K_ens → Site d.toNat (L n))
          (nW M : Fin K_ens → ℕ)
          (c : ∀ k, Fin (nW k) → Site d.toNat (L n))
          (m : ∀ k, Fin (nW k) → Fin d.toNat → ℕ)
          (z : ∀ k, Fin (nW k) → Site d.toNat (L n) → ℝ),
          (∀ k, 1 ≤ s₀ k ∧ η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ k : ℝ)) ∧
            Real.sqrt μ * (2 ^ n₀ * (s₀ k : ℝ)) ≤ η_scale ∧
            1 ≤ l k ∧ 10 * l k ≤ L n ∧ (l k : ℝ) * (1 / R n) ≤ ζ) ∧
          (∀ k, SuppOn (fun η => (holes η).card = h n) (Φ k)) ∧
          (∑ k, nsq (Φ k)) = 1 ∧
          (∀ X, holeSetProb (ρ n) X = ∑ k, sqn (holeVec (Φ k) X)) ∧
          (∀ W : Finset (Site d.toNat (L n)),
            |stateExpect (boxSpinSq W) (ρ n) - ∑ k, tjBoxSpinSq W (Φ k)| ≤ ε_err * (W.card : ℝ) ^ 2) ∧
          (∀ W : Finset (Site d.toNat (L n)),
            |stateExpect (hasHoleOp W * boxSpinSq W) (ρ n) - ∑ k, tjEventASpinSq W (Φ k)| ≤ ε_err * (W.card : ℝ) ^ 2) ∧
          (∀ W : Finset (Site d.toNat (L n)),
            stateExpect (hasHoleOp W) (ρ n) = ∑ k, tjEventAProb W (Φ k)) ∧
          (∀ k, 2 * M k + 2 ≤ L n ∧ (∀ α j, m k α j ≤ M k) ∧
            (∀ α x, z k α x ≠ 0 → ∃ u : Fin d.toNat → ℕ, (∀ j, 1 ≤ u j ∧ u j + 1 < m k α j) ∧ x = torPt (c k α) u) ∧
            (∀ x, ∑ α, z k α x ^ 2 = 1) ∧
            (∀ x a, ∑ α, (z k α (x + Pi.single a 1) - z k α x) ^ 2 ≤ ζ * (1 / R n) ^ 2) ∧
            (∑ α, ((boxPts (m k α)).card : ℝ)) ≤ (1 + ζ) * N ∧
            (∑ α, (((boxPts (m k α)).filter fun u => torPt (c k α) u ∈ Ω k).card : ℝ)) ≤ (1 + ζ) * ((Ω k).card : ℝ) ∧
            Integrable (fun ω => labelWeight (l k) (v k) (holeVec (Φ k)) ω *
              ∑ α : Fin (nW k), excessX d n₀ (s₀ k) μ (winOmega (Ω k) (c k α) (m k α))
                (fun u => cbarD (l k) (v k) ω (torChD (c k α) u))
                (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ k)) (Ω k) (c k α) (m k α) (z k α) ω))
              (allMeasure (Site d.toNat (L n)) (Site d.toNat (L n)))) ∧
          (∑ k, ∑ x ∈ (Ω k)ᶜ, vacProb x (Φ k)) ≤ ε_err * (h n : ℝ) ∧
          (∑ k, ∫ ω, labelWeight (l k) (v k) (holeVec (Φ k)) ω *
            ∑ α : Fin (nW k), excessX d n₀ (s₀ k) μ (winOmega (Ω k) (c k α) (m k α))
              (fun u => cbarD (l k) (v k) ω (torChD (c k α) u))
              (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ k)) (Ω k) (c k α) (m k α) (z k α) ω)
            ∂allMeasure (Site d.toNat (L n)) (Site d.toNat (L n))) ≤
            C_X * (ζ + ε_err) * N * (R n) ^ (-(d.toReal + 2)) ∧
          |((∑ k, ((Ω k).card : ℝ) * nsq (Φ k)) / N) - p| ≤ C_p * (ζ + Real.sqrt ζ + ε_err)) :
    Tendsto (fun n => holeProcessLaw d (L n) (R n) ℓ (hRpos n) (ρ n) (hpos n) (htr n))
      atTop (𝓝 (mixEmpty p hp0 hp1 μ_dpp)) ∧
    p ≤ Filter.liminf (fun n => avgBoxSpinNorm d (L n) (R n) ℓ (ρ n)) atTop ∧
    Tendsto (fun n => avgEventASpinNorm d (L n) (R n) ℓ (ρ n) -
      avgEventAProb d (L n) (R n) ℓ (ρ n)) atTop (𝓝 0) :=
  let h23 := assemble_spin_from_ensemble d m_F c_lim p ℓ hm_F hc_lim hp0 hp1 hℓ L h hh R hRpos hR hLR hc_tend ρ hpos htr hens
  ⟨assemble_hole_law_from_ensemble d m_F c_lim p ℓ hm_F hc_lim hp0 hp1 hℓ L h hh R hRpos hR hLR hc_tend ρ hpos htr μ_dpp hμ_dpp hens,
    h23.1, h23.2⟩

end TypicalWindowsEnsemble

end HubbardFerro.Assembly
