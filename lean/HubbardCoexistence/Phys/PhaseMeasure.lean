-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseDefs
public import HubbardCoexistence.Phys.Measurement
import HubbardCoexistence.Phys.PhaseMeasure.Abstract
import HubbardCoexistence.Phys.PhaseMeasure.Hopping
import HubbardCoexistence.Phys.PhaseMeasure.Cells
import HubbardCoexistence.Phys.PhaseMeasure.Window
import Mathlib

/-! # Measuring the local exchange on the torus with many vacancies (Lemma 6.1) -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace
open Measurement PhaseMeasure

/-- Lemma 6.1 on the torus for any number of vacancies, with finitely many outcomes `ω`, each with a vector
`Ψ ω` and a reading `r ω i` of the singlet density in every cell. -/
theorem torus_measurement (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (l q h : ℕ) (s : SignRule (Site d L)) (φ : TJConf (Site d L) → ℂ),
      1 ≤ l → 100 * l ≤ L → 1 ≤ q → SuppOn (fun η => (holes η).card = h) φ →
      ∃ (n : ℕ) (Ψ : Fin n → TJConf (Site d L) → ℂ) (r : Fin n → (Fin d → Fin (L + 1)) → ℝ),
        (∀ ω, SuppOn (fun η => (holes η).card = h) (Ψ ω)) ∧ (∀ ω i, 0 ≤ r ω i) ∧
        (∑ ω, nsq (Ψ ω)) = nsq φ ∧
        (∑ ω, kin s (torusGraph d L) (Ψ ω)) ≤
          (Real.sqrt (kin s (torusGraph d L) φ) + C * q / (l : ℝ) ^ d * Real.sqrt (h * nsq φ)) ^ 2 ∧
        (∀ i, ∑ ω, cellSinglets l i (Ψ ω) = cellSinglets l i φ) ∧
        (∀ i, ∑ ω, |cellSinglets l i (Ψ ω) - r ω i * cellCard d L l i * nsq (Ψ ω)| ≤
          C / q * cellCard d L l i * nsq φ) ∧
        (∑ ω, ∑ x, vacProb x (Ψ ω) * r ω (torCell l x)) ≤
          C * (l : ℝ) ^ 2 * kin s (torusGraph d L) φ + C / q * (h * nsq φ) ∧
        ∀ (x : Site d L) (W : Window d) (σ τ : W → Fin 2),
          (Function.Injective fun i : W => toTorus L i.1) →
          ‖∑ ω, windowMat (Ψ ω) x W σ τ - windowMat φ x W σ τ‖ ≤
            C * W.card * q / (l : ℝ) ^ d * nsq φ := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  obtain ⟨C₁, hC₁, hleak⟩ := sum_vac_torOp_le d hd
  refine ⟨16 * d + C₁, by positivity, fun L _ l q h s φ hl hlL hq hφ => ?_⟩
  set C : ℝ := 16 * d + C₁ with hC
  have hlL' : l ≤ L := by omega
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hN : 2 ≤ q + 1 := by omega
  have hNq : ((q + 1 : ℕ) : ℝ) ≤ 2 * q := by push_cast; linarith
  set A := torOp d L l with hA
  set Φ : Amp (Site d L) := WithLp.toLp 2 φ with hΦ
  have hnsq : nsq φ = ‖Φ‖ ^ 2 := (norm_sq_eq Φ).symm
  have hΦs : SuppOn (fun η => (holes η).card = h) fun η => Φ η := hφ
  have hsa : ∀ i, IsSelfAdjoint (A i) := torOp_selfAdjoint
  have hcm : ∀ i j, Commute (A i) (A j) := torOp_comm
  have hvA : ∀ (x : Site d L) i, Commute (vac x) (A i) := fun x i => vac_comm_exOp x _
  have h13 : (d : ℝ) * (13 / ((q + 1 : ℕ) : ℝ)) ≤ C / q := by
    have h1 : 13 / ((q + 1 : ℕ) : ℝ) ≤ 13 / q := by
      push_cast
      exact div_le_div_of_nonneg_left (by norm_num) hq0 (by linarith)
    calc (d : ℝ) * (13 / ((q + 1 : ℕ) : ℝ)) ≤ d * (13 / q) := mul_le_mul_of_nonneg_left h1 hd0.le
      _ = 13 * d / q := by ring
      _ ≤ C / q := by gcongr; linarith
  -- outcomes are numbered
  let ε := (Fintype.equivFin ((Fin d → Fin (L + 1)) → ZMod (q + 1))).symm
  have hre : ∀ {M : Type} [AddCommMonoid M] (F : ((Fin d → Fin (L + 1)) → ZMod (q + 1)) → M),
      ∑ ω, F (ε ω) = ∑ ω, F ω := fun F => ε.sum_comp F
  have hcell : ∀ (i : Fin d → Fin (L + 1)) (χ : Amp (Site d L)),
      cellSinglets l i (fun η => χ η) = d * cellCard d L l i * (⟪χ, A i χ⟫_ℂ).re :=
    fun i χ => cellSinglets_eq hd1 i χ
  refine ⟨_, fun ω η => meas A (ε ω) Φ η, fun ω i => d * readAngle (ε ω i),
    fun ω => suppOn_meas (torWt d L l) (ε ω) hΦs, fun ω i => mul_nonneg hd0.le (readAngle_nonneg _),
    ?_, ?_, fun i => ?_, fun i => ?_, ?_, fun x W σ τ hW => ?_⟩
  · rw [hre fun ω => nsq fun η => meas A ω Φ η, hnsq, ← sum_norm_meas (N := q + 1) hN hsa Φ]
    exact Finset.sum_congr rfl fun ω _ => (norm_sq_eq _).symm
  · rw [hre fun ω => kin s (torusGraph d L) fun η => meas A ω Φ η]
    refine (sum_kin_meas (s := s) (torus_degLe d L) hN (torWt d L l)
      (δ := 8 * ((q + 1 : ℕ) : ℝ) / (l : ℝ) ^ d) (by positivity)
      (fun a x y => gen_transport_le hd1 hl hlL' a x y) hΦs).trans ?_
    refine pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ?_) 2
    have e : (((2 * d : ℕ) : ℝ) / 2 * (h * ‖Φ‖ ^ 2)) = d * (h * nsq φ) := by
      rw [hnsq]; push_cast; ring
    have hsq : Real.sqrt d ≤ d := by
      rw [Real.sqrt_le_left hd0.le]; nlinarith
    rw [e, Real.sqrt_mul hd0.le]
    calc 8 * ((q + 1 : ℕ) : ℝ) / (l : ℝ) ^ d * (Real.sqrt d * Real.sqrt (h * nsq φ))
        ≤ 8 * (2 * q) / (l : ℝ) ^ d * (d * Real.sqrt (h * nsq φ)) := by gcongr
      _ = 16 * d * q / (l : ℝ) ^ d * Real.sqrt (h * nsq φ) := by ring
      _ ≤ C * q / (l : ℝ) ^ d * Real.sqrt (h * nsq φ) := by gcongr; linarith
  · rw [hre fun ω => cellSinglets l i fun η => meas A ω Φ η]
    have h1 := congrArg Complex.re (sum_inner_meas_comm (N := q + 1) hN hsa (hcm i) Φ)
    rw [Complex.re_sum] at h1
    have h2 : ∀ χ : Amp (Site d L), (⟪A i χ, χ⟫_ℂ).re = (⟪χ, A i χ⟫_ℂ).re := fun χ => by
      rw [← inner_conj_symm, Complex.conj_re]
    simp_rw [h2] at h1
    change _ = cellSinglets l i fun η => Φ η
    simp_rw [hcell]
    rw [← Finset.mul_sum, h1]
  · rw [hre fun ω => |cellSinglets l i (fun η => meas A ω Φ η) -
      d * readAngle (ω i) * cellCard d L l i * nsq (fun η => meas A ω Φ η)|]
    have h1 := sum_expect_err (N := q + 1) hN hsa hcm i (torOp_nonneg i) (torOp_le_one i) Φ
    have h2 : ∀ ω : (Fin d → Fin (L + 1)) → ZMod (q + 1),
        |cellSinglets l i (fun η => meas A ω Φ η) -
          d * readAngle (ω i) * cellCard d L l i * nsq (fun η => meas A ω Φ η)| =
        d * cellCard d L l i *
          |(⟪meas A ω Φ, A i (meas A ω Φ)⟫_ℂ).re - readAngle (ω i) * ‖meas A ω Φ‖ ^ 2| := by
      intro ω
      have h3 : nsq (fun η => meas A ω Φ η) = ‖meas A ω Φ‖ ^ 2 := (norm_sq_eq _).symm
      rw [hcell, h3, ← abs_of_nonneg (by positivity : (0 : ℝ) ≤ d * cellCard d L l i), ← abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ d * cellCard d L l i)]
      congr 1; ring
    simp_rw [h2]
    rw [← Finset.mul_sum, hnsq]
    calc _ ≤ d * cellCard d L l i * (13 / ((q + 1 : ℕ) : ℝ) * ‖Φ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (d * (13 / ((q + 1 : ℕ) : ℝ))) * (cellCard d L l i * ‖Φ‖ ^ 2) := by ring
      _ ≤ C / q * (cellCard d L l i * ‖Φ‖ ^ 2) := mul_le_mul_of_nonneg_right h13 (by positivity)
      _ = _ := by ring
  · rw [hre fun ω => ∑ x, vacProb x (fun η => meas A ω Φ η) * (d * readAngle (ω (torCell l x))),
      Finset.sum_comm]
    have h1 : ∀ x : Site d L, ∑ ω : (Fin d → Fin (L + 1)) → ZMod (q + 1),
        vacProb x (fun η => meas A ω Φ η) * (d * readAngle (ω (torCell l x))) ≤
        d * (⟪vac x Φ, A (torCell l x) (vac x Φ)⟫_ℂ).re + C / q * ‖vac x Φ‖ ^ 2 := by
      intro x
      have e : ∀ ω : (Fin d → Fin (L + 1)) → ZMod (q + 1),
          vacProb x (fun η => meas A ω Φ η) * (d * readAngle (ω (torCell l x))) =
            d * (readAngle (ω (torCell l x)) * ‖meas A ω (vac x Φ)‖ ^ 2) := by
        intro ω
        rw [vacProb_eq, commute_meas (hvA x)]; ring
      simp_rw [e]
      rw [← Finset.mul_sum]
      have h2 := (abs_le.mp (reading_mean (N := q + 1) hN hsa hcm (torCell l x)
        (torOp_nonneg _) (torOp_le_one _) (vac x Φ))).2
      have h3 := mul_le_mul_of_nonneg_left h2 hd0.le
      have h4 := mul_le_mul_of_nonneg_right h13 (sq_nonneg ‖vac x Φ‖)
      linarith
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum (s := Finset.univ) (a := C / (q : ℝ)),
      sum_vac_card hΦs, hnsq]
    refine add_le_add ((hleak L l s Φ hl hlL).trans ?_) le_rfl
    have hk : 0 ≤ kin s (torusGraph d L) φ := Plaquette.kin_nonneg s φ
    change C₁ * (l : ℝ) ^ 2 * kin s (torusGraph d L) φ ≤ _
    gcongr
    linarith
  · rw [hre fun ω => windowMat (fun η => meas A ω Φ η) x W σ τ]
    change ‖_ - windowMat (fun η => Φ η) x W σ τ‖ ≤ _
    simp_rw [windowMat_eq]
    have hcard : ((winSites x W).card : ℝ) ≤ W.card := by exact_mod_cast Finset.card_image_le
    have hK : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (1 / (2 * d * (l : ℝ) ^ d)) := by positivity
    refine (norm_sum_inner_meas_sub_le (N := q + 1) hN hsa (norm_flipOp_le x W σ τ)
      (ε := 2 * (winSites x W).card *
        (((2 * d : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) * (1 / (2 * d * (l : ℝ) ^ d))))) (fun a => ?_)
      Φ).trans ?_
    · refine ⟨_, exOp_selfAdjoint _, flipOp_comm_away x W σ τ (genWt l a), ?_⟩
      rw [hA, gen_eq]
      exact norm_sub_away_le (torusGraph d L) (torus_degLe d L) hK (genWt_nonneg a)
        (genWt_le hd1 hl hlL' a) (genWt_zero a) _
    · rw [hnsq]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc 2 * (2 * ((winSites x W).card : ℝ) *
            (((2 * d : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) * (1 / (2 * d * (l : ℝ) ^ d)))))
          = 4 * (winSites x W).card * ((q + 1 : ℕ) : ℝ) / (l : ℝ) ^ d := by
            push_cast; field_simp; ring
        _ ≤ 4 * W.card * (2 * q) / (l : ℝ) ^ d := by gcongr
        _ = 8 * W.card * q / (l : ℝ) ^ d := by ring
        _ ≤ C * W.card * q / (l : ℝ) ^ d := by gcongr; linarith

end HubbardCoexistence.Phys
