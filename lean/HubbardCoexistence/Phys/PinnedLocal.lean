-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Droplet
public import HubbardCoexistence.Phys.TheoremThree
public import HubbardCoexistence.Phys.PinnedLocal.Energy
public import HubbardCoexistence.Phys.PinnedLocal.State
public import HubbardCoexistence.Phys.PinnedLocal.Scale
import HubbardCoexistence.Phys.Scales
import Mathlib

/-! # From pinned ground vectors on the torus to droplet ensembles (Sections 7.1 and 7.2) -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators

/-- What a pinned ground vector `ψ` on the torus gives on the centred cube of half-side `k`: a droplet
ensemble `u` with almost optimal energy whose vacancy probabilities, net deficits and squared total spin
in the ball are close to those of `ψ`. -/
def HasDroplet (d : Dim) (L : ℕ) [NeZero L] (U r δ : ℝ) (k : ℕ)
    (ψ : Fock (Site d.toNat L × Fin 2)) : Prop :=
  let R := polaronR d U
  ∃ (n : ℕ) (u : TJConf {x // x ∈ ctrCube d.toNat k} → EuclideanSpace ℝ (Fin n))
    (s : SignRule {x // x ∈ ctrCube d.toNat k}),
    IsDropletState R r δ u ∧
    R ^ 2 * (qf (tjMat s (regionGraph (ctrCube d.toNat k)) (R ^ (d.toNat + 2))⁻¹) u -
        eTJ (regionGraph (ctrCube d.toNat k)) (R ^ (d.toNat + 2))⁻¹ 0 + 2 * d.toNat) ≤
      oneHoleConst d.toNat + δ ∧
    (∑ x ∈ ctrCube d.toNat k, |expect (vacancyOp (toTorus L x)) ψ - cubeProb u x|) ≤ δ ∧
    (∑ x ∈ ctrCube d.toNat k, |expect (deficitOp {toTorus L x}) ψ - cubeProb u x|) ≤ δ ∧
    |expect (totalSpinSq (pinRegion d L U r)) ψ / ((pinRegion d L U r).card : ℝ) ^ 2 -
        (1 / 4 - pairSinglets (R * r) u / ((latticeBall d.toNat (R * r)).card : ℝ) ^ 2)| ≤ δ

open Pinned Proofs in
/-- Projected `t-J` model. -/
theorem pinned_local_tj (d : Dim) (hFK : FaberKrahn d.toNat) (r : ℝ) (hr : 0 < r)
    (hopt : dropletEnergy d.toNat r = oneHoleConst d.toNat) (lam : ℝ) (hlam : 0 < lam) (M : ℕ)
    (hM : r + 3 ≤ M) (δ : ℝ) (hδ : 0 < δ) :
    ∃ R₀ M₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧
      ∀ (L : ℕ) [NeZero L] (U : ℝ) (ψ : Fock (Site d.toNat L × Fin 2)) (k : ℕ),
        IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ L →
        (r + 2) * polaronR d U ≤ k → (k : ℝ) ≤ M * polaronR d U →
        IsPinnedGround d L U .tJ r lam ψ → HasDroplet d L U r δ k ψ := by
  have hd1 : 1 ≤ d.toNat := by have := dim_two_le d; omega
  have hd3 : (d.toNat : ℝ) ≤ 3 := by cases d <;> norm_num [Dim.toNat]
  have hd0 : (0 : ℝ) < d.toNat := by exact_mod_cast hd1
  obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ 4 * ε ≤ lam ∧ 400 * ε ≤ lam * δ ∧ 10 * ε ≤ δ := by
    refine ⟨min (lam / 4) (min (lam * δ / 400) (δ / 10)), by positivity, ?_, ?_, ?_⟩
    · linarith [min_le_left (lam / 4) (min (lam * δ / 400) (δ / 10))]
    · linarith [(min_le_right (lam / 4) (min (lam * δ / 400) (δ / 10))).trans (min_le_left _ _)]
    · linarith [(min_le_right (lam / 4) (min (lam * δ / 400) (δ / 10))).trans (min_le_right _ _)]
  obtain ⟨R₁, M₁, hR₁, hM₁, hdata⟩ := pinned_data d hFK r hr hopt lam ε hε
  obtain ⟨R₂, hR₂, hcard⟩ := card_ball_large d.toNat hd1 r hr (2 / δ)
  refine ⟨max (max R₁ R₂) (max 2 (4 * d.toNat * (2 * M + 1) ^ d.toNat / ε)), max M₁ (2 * M + 3),
    lt_max_of_lt_left (lt_max_of_lt_left (by linarith)), lt_max_of_lt_left hM₁, ?_⟩
  intro L _ U ψ k hL hU hR hLR hk1 hk2 hψ
  set R := polaronR d U with hRdef
  have hRa : R₁ ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hRb : R₂ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hRc : 2 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hRd : 4 * d.toNat * (2 * M + 1) ^ d.toNat / ε ≤ R :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hRpos : 0 < R := by linarith
  have hkL : 2 * k + 1 + 2 ≤ L := by
    have h1 := (mul_le_mul_of_nonneg_right (le_max_right M₁ (2 * (M : ℝ) + 3)) hRpos.le).trans hLR
    have h2 : (2 * M + 3) * R = 2 * (M * R) + 3 * R := by ring
    have : (2 * k + 1 + 2 : ℝ) ≤ L := by rw [h2] at h1; linarith
    exact_mod_cast this
  obtain ⟨hproj, g, hg, hsupp, hn, hlow, hup⟩ := hdata L U ψ hL hU hRa
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hRpos.le).trans hLR) hψ
  set φ := gst g ψ with hφ
  set G := torusGraph d.toNat L with hG
  set E := qf (tjMat (stdSign _) G (4 / U)) φ with hE
  set F := eTJ G (4 / U) 0 with hF
  set e₁ := eTJ G (4 / U) 1 with he₁
  set C₁ := oneHoleConst d.toNat with hC₁
  have hJ0 : 0 ≤ 4 / U := by positivity
  have hJ := exchangeJ_eq_inv_pow d hU
  rw [← hRdef] at hJ
  have hR2 : 0 < R ^ 2 := by positivity
  -- the vacancy is in the ball
  have hD : pinRegion d L U r = (latticeBall d.toNat (R * r)).image (toTorus L) := rfl
  set D := pinRegion d L U r with hDdef
  set Q := ∑ x ∈ D, vacProb x φ with hQ
  have hvac0 : ∀ x, 0 ≤ vacProb x φ := fun x =>
    Finset.sum_nonneg fun η _ => by split_ifs <;> positivity
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun x _ => hvac0 x
  have hQ1 : Q ≤ 1 := by
    rw [← hn, ← sum_vacProb φ hsupp]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hvac0 x
  have hEe : e₁ ≤ E := by
    have := bot_mul_nsq_le (tjMat (stdSign _) G (4 / U)) (fun η => (holes η).card = 1) hsupp
    rwa [hn, mul_one] at this
  have hEe' : R ^ 2 * (e₁ - F + 2 * d.toNat) ≤ R ^ 2 * (E - F + 2 * d.toNat) :=
    mul_le_mul_of_nonneg_left (by linarith) hR2.le
  have hγ1 : lam * (1 - Q) ≤ 2 * ε := by linarith
  have hγ0 : 0 ≤ 1 - Q := by linarith
  have hγ2 : 1 - Q ≤ 1 / 2 := by
    by_contra h
    push Not at h
    nlinarith
  have hγ3 : 200 * (1 - Q) ≤ δ := by
    by_contra h
    push Not at h
    have : lam * δ < lam * (200 * (1 - Q)) := mul_lt_mul_of_pos_left h hlam
    linarith
  have hEup : R ^ 2 * (E - F + 2 * d.toNat) ≤ C₁ + ε := by
    have := mul_nonneg hlam.le hγ0
    linarith
  -- the ensemble on the cube
  obtain ⟨n, u, β, hu1, hu2, hβ0, hβ1, hout, hvac, hpair, hen⟩ := cube_state (d := d.toNat) (k := k)
    hkL (J := 4 / U) (ρ := R * r) (w := R / 2) hJ0 (by positivity) (by positivity)
    (by linarith [mul_comm R r, add_mul r 2 R]) φ hsupp hn hγ2
  change ∑ x ∈ ctrCube d.toNat k \ latticeBall d.toNat (R * r), cubeProb u x ≤ 1 - Q at hout
  change ∑ x ∈ ctrCube d.toNat k, |vacProb (toTorus L x) φ - cubeProb u x| ≤ 2 * (1 - Q) at hvac
  change |pairSum D φ - pairSinglets (R * r) u| ≤ (D.card : ℝ) ^ 2 * (2 * (1 - Q)) at hpair
  set F' := eTJ (regionGraph (ctrCube d.toNat k)) (4 / U) 0 with hF'
  set E' := qf (tjMat (stdSign _) (regionGraph (ctrCube d.toNat k)) (4 / U)) u with hE'
  set K : ℝ := (cutSize G (BallTrial.InRegion L (ctrCube d.toNat k)) : ℝ) with hK
  change (1 - β) * (E' - F' - 4 / U * K) ≤
    E + d.toNat * (4 / (R / 2) ^ 2) * (1 - Q) - e₁ * β - F * (1 - β) at hen
  have hcut : R ^ 2 * (4 / U * K) ≤ ε :=
    cut_small hRc hJ hk1 hk2 hr hε hRd (cutSize_cube d.toNat L k)
  have henergy : R ^ 2 * (E' - F' + 2 * d.toNat) ≤ C₁ + δ := by
    have e1 : R ^ 2 * (d.toNat * (4 / (R / 2) ^ 2) * (1 - Q)) = 16 * d.toNat * (1 - Q) := by
      field_simp; ring
    have := energy_scalar (γ := 1 - Q) hR2.le hε.le hβ0 hβ1 hγ2 hd3 hen e1 hEup hlow hcut
    linarith
  -- the squared spin
  have hinj := (toTorus_injOn_cube (d := d.toNat) (L := L) hkL).mono
    (Finset.coe_subset.mpr (ball_subset_cube (ρ := R * r) (by positivity)
      (by linarith [mul_comm R r, add_mul r 2 R] : R * r ≤ k)))
  have hDc : D.card = (latticeBall d.toNat (R * r)).card := by
    rw [hD]; exact Finset.card_image_of_injOn hinj
  have hNbig : 2 / δ ≤ (D.card : ℝ) ∧ 1 ≤ (D.card : ℝ) := by rw [hDc]; exact hcard R hRb
  refine ⟨n, u, stdSign _, ⟨hu1, hu2, hout.trans (by linarith)⟩, ?_, ?_, ?_, ?_⟩
  · rw [← hJ]; exact henergy
  · simp_rw [expect_vacancy hg.sq_one hproj]
    exact hvac.trans (by linarith)
  · simp_rw [expect_deficit hg.sq_one hproj, Finset.sum_singleton]
    exact hvac.trans (by linarith)
  · rw [← hDc]
    have h1 := spin_ratio hNbig.2 hQ0 hQ1 (expect_totalSpinSq hg hproj hsupp hn D)
    have hN0 : (0 : ℝ) < D.card := by linarith [hNbig.2]
    have h2 : |pairSum D φ / (D.card : ℝ) ^ 2 - pairSinglets (R * r) u / (D.card : ℝ) ^ 2| ≤
        2 * (1 - Q) := by
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (D.card : ℝ) ^ 2),
        div_le_iff₀ (by positivity)]
      linarith
    have h3 : 1 / (D.card : ℝ) ≤ δ / 2 := by
      rw [div_le_iff₀ hN0]
      have := (div_le_iff₀ hδ).mp hNbig.1
      linarith
    have h4 := abs_le.mp h1
    have h5 := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

end HubbardCoexistence.Phys
