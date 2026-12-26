-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.OneHoleBox.State
public import HubbardCoexistence.Phys.OneHoleBox.Outcome
import Mathlib

/-! # The energy bound in the cube at fixed lengths -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.OneHole

open scoped BigOperators

variable {d : ℕ}

/-- Bound on the kinetic cost at scale `R` when the excess is at most `K / R^2`. -/
def kinConst (d : ℕ) (K P Cb : ℝ) : ℝ := K + P * (2 * d + Cb)

/-- Constant in front of `δ` in the final error. -/
def errConst (d : ℕ) (K P Cb Cm ε τ : ℝ) : ℝ :=
  (2 * (kinConst d K P Cb + 1) * Cm + Cm ^ 2) + K / ε * (Cm * (kinConst d K P Cb + 1) / τ) +
    P * (Cb + 3 * Cm + d * (12 * d * 5 ^ (d - 1)))

lemma scale_J {R : ℝ} (hR : 0 < R) (y : ℝ) : R ^ 2 * ((R ^ (d + 2))⁻¹ * y) = y / R ^ d := by
  rw [pow_add]
  field_simp

/-- Kinetic cost after the measurement. -/
lemma kinetic_after {R k E C₁ Cm δ u : ℝ} (hR : 0 < R) (hk : 0 ≤ k) (hC₁ : 0 ≤ C₁) (hCm : 0 < Cm)
    (hδ1 : δ ≤ 1) (hx : R ^ 2 * k ≤ C₁) (hu : 0 ≤ u) (huδ : R * u ≤ δ)
    (hE : E ≤ (Real.sqrt k + Cm * u) ^ 2) :
    R ^ 2 * E ≤ R ^ 2 * k + (2 * (C₁ + 1) * Cm + Cm ^ 2) * δ := by
  have hs := Real.sqrt_nonneg k
  have hs2 := Real.sq_sqrt hk
  set t := R * Real.sqrt k with ht
  set w := R * u with hw
  have ht0 : 0 ≤ t := by positivity
  have hw0 : 0 ≤ w := by positivity
  have ht2 : t ^ 2 = R ^ 2 * k := by rw [ht, mul_pow, hs2]
  have ht1 : t ≤ C₁ + 1 := by nlinarith [sq_nonneg (t - 1)]
  have h1 : R ^ 2 * E ≤ (t + Cm * w) ^ 2 := by
    calc R ^ 2 * E ≤ R ^ 2 * (Real.sqrt k + Cm * u) ^ 2 := by gcongr
      _ = _ := by rw [ht, hw]; ring
  have h2 : t * (Cm * w) ≤ (C₁ + 1) * (Cm * δ) := by gcongr
  have h3 : (Cm * w) ^ 2 ≤ Cm ^ 2 * δ := by
    rw [mul_pow]
    have : w ^ 2 ≤ δ := by nlinarith
    gcongr
  nlinarith

/-- The bound with explicit errors. -/
theorem cube_bound (hd : 2 ≤ d) {K Cb Cm ε τ δ P R η : ℝ} {l m n : ℕ} (ha : 0 < exchangeDensity d)
    (hK : 0 < K) (hCb : 0 < Cb) (hCm : 0 < Cm) (hε : 0 < ε) (hτ : 0 < τ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hR : 0 < R) (hP : 0 ≤ P) (hη : 0 ≤ η)
    (hbox : |exMax (regionGraph (cube d m)) - exchangeDensity d * (cube d m).card| ≤
      Cb / m * (cube d m).card)
    (hmeas : ∀ (s : SignRule {x // x ∈ cube d m}) (ψ : TJConf {x // x ∈ cube d m} → ℝ) (k : ℝ),
      SuppOn (fun η => (holes η).card = 1) ψ → nsq ψ = 1 →
      k = qf (tjHopMat s (regionGraph (cube d m))) ψ + 2 * d →
      ∃ (N : ℕ) (v : Fin N → (Fin d → ℤ) →₀ ℝ) (r : Fin N → (Fin d → Fin (m + 1)) → ℝ),
        (∀ ω x, 0 ≤ v ω x) ∧ (∀ ω, (v ω).support ⊆ cube d m) ∧ (∀ ω i, 0 ≤ r ω i) ∧
        (∑ ω, ∑ x ∈ cube d m, v ω x ^ 2) = 1 ∧
        (∑ ω, latEnergy (v ω)) ≤ (Real.sqrt k + Cm * n / (l : ℝ) ^ d) ^ 2 ∧
        (∑ ω, ∑ x ∈ cube d m, v ω x ^ 2 * r ω (cellOf l m x)) ≤
          Cm * (l : ℝ) ^ 2 * k + Cm / n ∧
        ∀ i, (cellSites d l m i).Nonempty →
          |(∑ ω, (∑ x ∈ cube d m, v ω x ^ 2) * r ω i) - cellExchange d l m i ψ| ≤ Cm / n ∧
          (∑ ω, (∑ x ∈ cube d m, v ω x ^ 2) * max 0 (r ω i - exchangeDensity d)) ≤
            Cm / n + Cm / l)
    (hfree : ∀ (w : (Fin d → ℤ) →₀ ℝ) (B : Finset (Fin d → ℤ)), (∑ x ∈ w.support, w x ^ 2) = 1 →
      (∑ x ∈ w.support \ B, w x ^ 2) ≤ ε → ((thicken B).card : ℝ) ≤ B.card + ε * R ^ d →
      K - η ≤ R ^ 2 * latEnergy w + exchangeDensity d * B.card / R ^ d)
    (hl : 1 ≤ l) (hlm : l ≤ m) (hRm : R ≤ m) (hmP : (m : ℝ) ^ d ≤ P * R ^ d)
    (hRδ : 1 / R ≤ δ) (hlR : (l : ℝ) ≤ δ * R) (hlδ : 1 / (l : ℝ) ≤ δ) (hnδ : 1 / (n : ℝ) ≤ δ)
    (hRn : R * (n / (l : ℝ) ^ d) ≤ δ) (hseam : 12 * d * 5 ^ (d - 1) * P * δ ≤ ε)
    (hsmall : R ^ 2 * openExcess (cube d m) (R ^ (d + 2))⁻¹ ≤ K) :
    K - η - errConst d K P Cb Cm ε τ * δ - P * τ ≤
      R ^ 2 * openExcess (cube d m) (R ^ (d + 2))⁻¹ := by
  classical
  set a := exchangeDensity d with hadef
  set Cs : ℝ := 12 * d * 5 ^ (d - 1) with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  set C₁ := kinConst d K P Cb with hC₁
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁, kinConst]; positivity
  have hRd : 0 < R ^ d := pow_pos hR d
  have hm1 : 1 ≤ m := hl.trans hlm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hcard : ((cube d m).card : ℝ) = (m : ℝ) ^ d := by rw [card_cube]; push_cast; rfl
  have hmd : 0 < (m : ℝ) ^ d := pow_pos hm0 d
  set ρ : ℝ := (m : ℝ) ^ d / R ^ d with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρP : ρ ≤ P := by rwa [hρ, div_le_iff₀ hRd]
  have hmδ : 1 / (m : ℝ) ≤ δ := (one_div_le_one_div_of_le hR hRm).trans hRδ
  obtain ⟨ψ, h1, h2, h3⟩ := exists_state (d := d) m hm1 (R ^ (d + 2))⁻¹
  set O := openExcess (cube d m) (R ^ (d + 2))⁻¹ with hO
  set k := qf (tjHopMat (stdSign {x // x ∈ cube d m}) (regionGraph (cube d m))) ψ + 2 * d with hk
  set X := qf (exchangeMat (regionGraph (cube d m))) ψ with hX
  set Ex := exMax (regionGraph (cube d m)) with hEx
  have hk0 : 0 ≤ k := kinetic_nonneg (cube d m) _ h1 h2
  -- the exchange maximum of the cube
  have hEx1 : (a - Cb * δ) * (m : ℝ) ^ d ≤ Ex := by
    rw [hcard] at hbox
    have h4 := (abs_le.mp hbox).1
    have h5 : Cb / m * (m : ℝ) ^ d ≤ Cb * δ * (m : ℝ) ^ d := by
      have : Cb / m ≤ Cb * δ := by
        calc Cb / m = Cb * (1 / m) := by ring
          _ ≤ Cb * δ := by gcongr
      gcongr
    linarith
  -- crude bound of the exchange
  have hX1 : X ≤ 2 * d * (m : ℝ) ^ d := by
    have h4 := CubeTrial.qf_exchangeMat_le (regionGraph (cube d m)) (regionGraph_degLe (cube d m)) ψ
    rw [h2, mul_one, Fintype.card_coe, hcard] at h4
    push_cast at h4
    exact h4
  -- the excess at scale R
  have h3' : R ^ 2 * k + (Ex - X) / R ^ d ≤ R ^ 2 * O := by
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg R)
    rw [mul_add, scale_J hR] at h4
    exact h4
  have hx : R ^ 2 * k ≤ C₁ := by
    have h4 : (X - Ex) / R ^ d ≤ (2 * d + Cb) * P := by
      calc (X - Ex) / R ^ d ≤ ((2 * d + Cb) * (m : ℝ) ^ d) / R ^ d := by
            refine div_le_div_of_nonneg_right ?_ hRd.le
            have h5 := mul_pos ha hmd
            have h6 := mul_le_mul_of_nonneg_left hδ1 (mul_nonneg hCb.le hmd.le)
            linarith
        _ = (2 * d + Cb) * ρ := by rw [hρ]; ring
        _ ≤ _ := by gcongr
    have h5 : (X - Ex) / R ^ d = -((Ex - X) / R ^ d) := by ring
    rw [hC₁, kinConst]
    linarith
  obtain ⟨N, v, r, -, hsupp, hr, hmass, hEn, hlk, hcells⟩ := hmeas (stdSign _) ψ k h1 h2 hk
  set p : Fin N → ℝ := fun ω => ∑ x ∈ cube d m, v ω x ^ 2 with hp
  have hp0 : ∀ ω, 0 ≤ p ω := fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set B : Fin N → Finset (Fin d → ℤ) := fun ω => lowSites d l m (r ω) τ with hB
  set E := ∑ ω, latEnergy (v ω) with hE
  set W := ∑ ω, p ω * ((B ω).card : ℝ) with hW
  set Λ := ∑ ω, ∑ x ∈ cube d m \ B ω, v ω x ^ 2 with hΛ
  -- kinetic part
  have hkin : R ^ 2 * E ≤ R ^ 2 * k + (2 * (C₁ + 1) * Cm + Cm ^ 2) * δ := by
    refine kinetic_after hR hk0 hC₁0 hCm hδ1 hx (u := n / (l : ℝ) ^ d) (by positivity) hRn ?_
    rwa [← mul_div_assoc]
  -- leakage
  have hleak : Λ ≤ Cm * (C₁ + 1) / τ * δ := by
    have h4 : τ * Λ ≤ Cm * (l : ℝ) ^ 2 * k + Cm / n := by
      refine le_trans ?_ hlk
      rw [hΛ, Finset.mul_sum]
      exact Finset.sum_le_sum fun ω _ => leak_le l m (r ω) (hr ω) (v ω)
    have h5 : Cm * (l : ℝ) ^ 2 * k ≤ Cm * δ * C₁ := by
      calc Cm * (l : ℝ) ^ 2 * k ≤ Cm * (δ * R) ^ 2 * k := by gcongr
        _ = Cm * (δ * δ) * (R ^ 2 * k) := by ring
        _ ≤ Cm * (δ * 1) * C₁ := by gcongr
        _ = _ := by ring
    have h6 : Cm / n ≤ Cm * δ := by
      calc Cm / n = Cm * (1 / n) := by ring
        _ ≤ Cm * δ := by gcongr
    rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
    linarith
  -- the free-domain inequality for every outcome
  have hseam' : ((seam d l m).card : ℝ) ≤ Cs * ((m : ℝ) ^ d * δ) := by
    refine (card_seam_le_real d l m hl hlm).trans ?_
    have : (m : ℝ) ^ d / l ≤ (m : ℝ) ^ d * δ := by
      calc (m : ℝ) ^ d / l = (m : ℝ) ^ d * (1 / l) := by ring
        _ ≤ _ := by gcongr
    gcongr
  have hthick : ∀ ω, ((thicken (B ω)).card : ℝ) ≤ (B ω).card + ε * R ^ d := by
    intro ω
    have h4 : ((thicken (B ω)).card : ℝ) ≤ (B ω).card + (seam d l m).card := by
      exact_mod_cast card_thicken_le hl fun i => r ω i ≤ τ
    have h5 : Cs * ((m : ℝ) ^ d * δ) ≤ ε * R ^ d := by
      calc Cs * ((m : ℝ) ^ d * δ) ≤ Cs * (P * R ^ d * δ) := by gcongr
        _ = Cs * P * δ * R ^ d := by ring
        _ ≤ ε * R ^ d := by gcongr
    linarith
  have hout : ∀ ω, (K - η) * p ω ≤ R ^ 2 * latEnergy (v ω) + a * (B ω).card / R ^ d * p ω +
      K / ε * ∑ x ∈ cube d m \ B ω, v ω x ^ 2 := fun ω =>
    outcome_bound (hsupp ω) ha.le hR hK.le hε hη fun w hw1 hw2 => hfree w (B ω) hw1 hw2 (hthick ω)
  have hsum : K - η ≤ R ^ 2 * E + a * W / R ^ d + K / ε * Λ := by
    have h4 := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hout ω
    rw [← Finset.mul_sum, hmass, mul_one, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at h4
    refine h4.trans (le_of_eq ?_)
    congr 2
    rw [hW, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun ω _ => by ring
  -- the exchange of the state
  have hX2 : X ≤ (a + τ + (3 * Cm + d * Cs) * δ) * (m : ℝ) ^ d - a * W := by
    have h4 := exchange_le_cells l m hl h2
    have h5 := mean_exchange_le l m p r (fun i => cellExchange d l m i ψ) (a := a) hτ.le hp0 hmass hcells
    rw [hcard] at h5
    have h6 : Cm / n ≤ Cm * δ := by
      calc Cm / n = Cm * (1 / n) := by ring
        _ ≤ Cm * δ := by gcongr
    have h7 : Cm / l ≤ Cm * δ := by
      calc Cm / l = Cm * (1 / l) := by ring
        _ ≤ Cm * δ := by gcongr
    have h8 : (a + τ + Cm / n + (Cm / n + Cm / l)) * (m : ℝ) ^ d ≤
        (a + τ + 3 * Cm * δ) * (m : ℝ) ^ d := mul_le_mul_of_nonneg_right (by linarith) hmd.le
    have h9 : (d : ℝ) * (seam d l m).card ≤ d * (Cs * ((m : ℝ) ^ d * δ)) := by gcongr
    have h10 : (a + τ + (3 * Cm + d * Cs) * δ) * (m : ℝ) ^ d =
        (a + τ + 3 * Cm * δ) * (m : ℝ) ^ d + d * (Cs * ((m : ℝ) ^ d * δ)) := by ring
    rw [h10]
    linarith
  have hfin : a * W / R ^ d - P * τ - P * (Cb + 3 * Cm + d * Cs) * δ ≤ (Ex - X) / R ^ d := by
    have h4 : (a * W - (m : ℝ) ^ d * (τ + (Cb + 3 * Cm + d * Cs) * δ)) / R ^ d ≤ (Ex - X) / R ^ d := by
      refine div_le_div_of_nonneg_right ?_ hRd.le
      linarith
    have h5 : (a * W - (m : ℝ) ^ d * (τ + (Cb + 3 * Cm + d * Cs) * δ)) / R ^ d =
        a * W / R ^ d - ρ * (τ + (Cb + 3 * Cm + d * Cs) * δ) := by rw [hρ]; ring
    have h6 : ρ * (τ + (Cb + 3 * Cm + d * Cs) * δ) ≤ P * (τ + (Cb + 3 * Cm + d * Cs) * δ) := by
      gcongr
    rw [h5] at h4
    linarith
  have hlast : K / ε * Λ ≤ K / ε * (Cm * (C₁ + 1) / τ) * δ := by
    calc K / ε * Λ ≤ K / ε * (Cm * (C₁ + 1) / τ * δ) := by gcongr
      _ = _ := by ring
  have herr : errConst d K P Cb Cm ε τ * δ = (2 * (C₁ + 1) * Cm + Cm ^ 2) * δ +
      K / ε * (Cm * (C₁ + 1) / τ) * δ + P * (Cb + 3 * Cm + d * Cs) * δ := by
    rw [errConst, ← hC₁, ← hCs]
    ring
  rw [herr]
  linarith

end HubbardCoexistence.Phys.OneHole
