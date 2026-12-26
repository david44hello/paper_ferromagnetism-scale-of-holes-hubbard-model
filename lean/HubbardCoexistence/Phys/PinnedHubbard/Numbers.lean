-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PinnedHubbard.Geometry
public import HubbardCoexistence.Phys.PinnedHubbard.Trial
public import HubbardCoexistence.Phys.TheoremThree
import Mathlib

/-!
# The energy of the pinned ball on the scale `R`
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace HubbardCoexistence.Phys.Pin

open scoped BigOperators
open MeasureTheory

lemma U_eq (d : Dim) {U : ℝ} (hU : 0 < U) : U = 4 * polaronR d U ^ (d.toNat + 2) := by
  have hinv := exchangeJ_eq_inv_pow d hU
  have hR : 0 < polaronR d U := by
    unfold polaronR exchangeJ
    exact Real.rpow_pos_of_pos (by positivity) _
  have hp : 0 < polaronR d U ^ (d.toNat + 2) := by positivity
  field_simp at hinv
  linarith

set_option maxHeartbeats 1000000 in
/-- Kinetic and exchange energy of the ball, with the errors of the trial state. -/
lemma ball_numbers (d : Dim) (r ε C : ℝ) (hr : 0 < r) (hε : 0 < ε) (hC : 0 < C) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ U : ℝ, 0 < U → R₀ ≤ polaronR d U →
      ∃ v : (Fin d.toNat → ℤ) →₀ ℝ, v.support ⊆ ballSites d.toNat (polaronR d U) r ∧
        (∑ x ∈ ballSites d.toNat (polaronR d U) r, v x ^ 2) = 1 ∧
        polaronR d U ^ 2 * (latEnergy v +
          4 / U * exMax (regionGraph (ballSites d.toNat (polaronR d U) r)) +
          C * (2 * latBoundary (ballSites d.toNat (polaronR d U) r) / U +
            (ballSites d.toNat (polaronR d U) r).card / U ^ 2)) ≤
          dropletEnergy d.toNat r + ε ∧
        1 / R₀ * polaronR d U ≤ (ballSites d.toNat (polaronR d U) r).card := by
  have hd1 : 1 ≤ d.toNat := by have := dim_two_le d; omega
  obtain ⟨-, ha⟩ := exchange_density_tendsto d.toNat hd1
  set a := exchangeDensity d.toNat with haDef
  set C₁ : ℝ := C / 2 with hC₁def
  have hC₁ : 0 < C₁ := by positivity
  obtain ⟨C₂, hC₂, hreg⟩ := exchange_region d.toNat hd1
  obtain ⟨R₁, hR₁, hmodes⟩ := ball_modes d.toNat hd1 r (ε / 4) hr (by positivity)
  obtain ⟨hvol, C₃, R₃, hC₃, hR₃, hsurf⟩ := ball_count d.toNat hd1 r hr
  set vol := (volume (Metric.ball (0 : Space d.toNat) r)).toReal with hvolDef
  have hvolpos : 0 < vol :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hr).ne' (measure_ball_lt_top).ne
  obtain ⟨R₂, hR₂, hcount⟩ := hvol (min (ε / (4 * a)) (vol / 2)) (by positivity)
  set K : ℝ := C₂ * (2 * r + 3) ^ d.toNat + C₂ * 2 * C₃ + C₁ * C₃ with hK
  have hKpos : 0 < K := by positivity
  set B : ℝ := max (max (max 1 (R₁)) (max R₂ R₃)) (max (4 * K / ε) 1 ^ 2 + (1 / r) ^ 2 + 1) with hB
  refine ⟨max B (max (C * (2 * r + 3) ^ d.toNat / ε) (2 / vol)), ?_, fun U hU hR => ?_⟩
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hRB : B ≤ polaronR d U := (le_max_left _ _).trans hR
  have hRC : C * (2 * r + 3) ^ d.toNat / ε ≤ polaronR d U :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  set R := polaronR d U with hRdef
  have hR1 : 1 ≤ R := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hRB
  have hRa : R₁ ≤ R := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hRB
  have hRb : R₂ ≤ R := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hRB
  have hRc : R₃ ≤ R := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hRB
  have hRd : max (4 * K / ε) 1 ^ 2 + (1 / r) ^ 2 + 1 ≤ R := (le_max_right _ _).trans hRB
  have hRpos : 0 < R := by linarith
  set q := Real.sqrt R with hq
  have hqpos : 0 < q := Real.sqrt_pos.mpr hRpos
  have hqq : q * q = R := Real.mul_self_sqrt hRpos.le
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_sqrt.mpr hR1
  have hqK : 4 * K / ε ≤ q := by
    refine (le_max_left _ 1).trans (Real.le_sqrt_of_sq_le ?_)
    linarith [sq_nonneg (1 / r)]
  have hqr : 1 / r ≤ q := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith [sq_nonneg (max (4 * K / ε) 1)]
  obtain ⟨v₁, v₂, hs1, -, hn1, -, -, he1, -⟩ := hmodes R hRa
  set S := ballSites d.toNat R r with hS
  set n : ℕ := (2 * ⌈R * r⌉ + 1).toNat with hn
  have hRr : 0 < R * r := by positivity
  have hc0 : 0 ≤ ⌈R * r⌉ := Int.ceil_nonneg hRr.le
  have hncast : (n : ℝ) = 2 * (⌈R * r⌉ : ℝ) + 1 := by
    have : ((n : ℕ) : ℤ) = 2 * ⌈R * r⌉ + 1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hnle : (n : ℝ) ≤ (2 * r + 3) * R := by
    have := (Int.ceil_lt_add_one (R * r)).le
    rw [hncast]
    have e : (2 * r + 3) * R = 2 * (R * r) + 3 * R := by ring
    rw [e]; linarith
  have hsub : S ⊆ latBox (fun _ => -⌈R * r⌉) fun _ => n := ballSites_subset _ _ _
  set l : ℕ := ⌈q⌉₊ with hl
  have hl1 : q ≤ l := Nat.le_ceil _
  have hl2 : (l : ℝ) ≤ 2 * q := by
    have := (Nat.ceil_lt_add_one hqpos.le).le
    linarith
  have hlpos : (0 : ℝ) < l := by linarith
  have hl1' : 1 ≤ l := by exact_mod_cast hq1.trans hl1
  have hln : l ≤ n := by
    have h1 : q ≤ R * r := by
      have h3 : 1 ≤ q * r := by rw [div_le_iff₀ hr] at hqr; linarith
      calc q = q * 1 := (mul_one q).symm
        _ ≤ q * (q * r) := by gcongr
        _ = R * r := by rw [← hqq]; ring
    have h2 : (l : ℝ) ≤ n := by
      have := Int.le_ceil (R * r)
      rw [hncast]
      have := (Nat.ceil_lt_add_one hqpos.le).le
      linarith
    exact_mod_cast h2
  have hbd := hsurf R hRc
  have hcnt := abs_le.mp ((hcount R hRb).trans (min_le_left _ _))
  have hcnt2 := abs_le.mp ((hcount R hRb).trans (min_le_right _ _))
  have hexc := hreg n l _ S hl1' hln hsub
  have hJ := exchangeJ_eq_inv_pow d hU
  rw [← hRdef] at hJ
  have hRd0 : 0 < R ^ d.toNat := by positivity
  have hscale : R ^ 2 * (4 / U) = (R ^ d.toNat)⁻¹ := by
    rw [hJ, pow_add]; field_simp
  have hpred : R ^ (d.toNat - 1) * R = R ^ d.toNat := by
    rw [← pow_succ]; congr 1; omega
  -- the exchange contribution
  have hexch : R ^ 2 * (4 / U * (exMax (regionGraph S) + C₁ * latBoundary S)) ≤ a * vol + ε / 2 := by
    have hb0 : (0 : ℝ) ≤ latBoundary S := Nat.cast_nonneg _
    have hbR : (latBoundary S : ℝ) / R ^ d.toNat ≤ C₃ / R := by
      rw [div_le_div_iff₀ hRd0 hRpos, ← hpred, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hbd hRpos.le
    have hnR : (n : ℝ) ^ d.toNat / R ^ d.toNat ≤ (2 * r + 3) ^ d.toNat := by
      rw [div_le_iff₀ hRd0, ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hnle _
    have k1 : C₂ * ((n : ℝ) ^ d.toNat / l) / R ^ d.toNat ≤ C₂ * (2 * r + 3) ^ d.toNat / q := by
      calc C₂ * ((n : ℝ) ^ d.toNat / l) / R ^ d.toNat
          = C₂ * ((n : ℝ) ^ d.toNat / R ^ d.toNat) / l := by field_simp
        _ ≤ C₂ * (2 * r + 3) ^ d.toNat / q := by gcongr
    have k2 : C₂ * (l * latBoundary S) / R ^ d.toNat ≤ C₂ * 2 * C₃ / q := by
      calc C₂ * (l * latBoundary S) / R ^ d.toNat
          = C₂ * l * (latBoundary S / R ^ d.toNat) := by ring
        _ ≤ C₂ * (2 * q) * (C₃ / R) := by gcongr
        _ = C₂ * 2 * C₃ / q := by rw [← hqq]; field_simp
    have k3 : C₁ * latBoundary S / R ^ d.toNat ≤ C₁ * C₃ / q := by
      calc C₁ * latBoundary S / R ^ d.toNat = C₁ * (latBoundary S / R ^ d.toNat) := by ring
        _ ≤ C₁ * (C₃ / R) := by gcongr
        _ ≤ C₁ * C₃ / q := by
          rw [mul_div_assoc']
          refine div_le_div_of_nonneg_left (by positivity) hqpos ?_
          calc q = q * 1 := (mul_one q).symm
            _ ≤ q * q := by gcongr
            _ = R := hqq
    have k4 : K / q ≤ ε / 4 := by
      rw [div_le_iff₀ hqpos]; rw [div_le_iff₀ hε] at hqK; linarith
    have k5 : a * (S.card / R ^ d.toNat) ≤ a * vol + ε / 4 := by
      have : a * (S.card / R ^ d.toNat - vol) ≤ a * (ε / (4 * a)) :=
        mul_le_mul_of_nonneg_left hcnt.2 ha.le
      have e : a * (ε / (4 * a)) = ε / 4 := by field_simp
      rw [e] at this; linarith
    calc R ^ 2 * (4 / U * (exMax (regionGraph S) + C₁ * latBoundary S))
        = (exMax (regionGraph S) + C₁ * latBoundary S) / R ^ d.toNat := by
          rw [← mul_assoc, hscale]; ring
      _ ≤ (a * S.card + C₂ * ((n : ℝ) ^ d.toNat / l + l * latBoundary S) + C₁ * latBoundary S) /
            R ^ d.toNat := by gcongr
      _ = a * (S.card / R ^ d.toNat) + (C₂ * ((n : ℝ) ^ d.toNat / l) / R ^ d.toNat +
            C₂ * (l * latBoundary S) / R ^ d.toNat + C₁ * latBoundary S / R ^ d.toNat) := by ring
      _ ≤ (a * vol + ε / 4) +
            (C₂ * (2 * r + 3) ^ d.toNat / q + C₂ * 2 * C₃ / q + C₁ * C₃ / q) := by gcongr
      _ = a * vol + ε / 4 + K / q := by rw [hK]; ring
      _ ≤ _ := by linarith
  -- the volume error
  have hcardS : (S.card : ℝ) ≤ (2 * r + 3) ^ d.toNat * R ^ d.toNat := by
    have h1 := Finset.card_le_card hsub
    rw [ExDensity.card_latBox] at h1
    have h2 : (S.card : ℝ) ≤ (n : ℝ) ^ d.toNat := by
      have : S.card ≤ n ^ d.toNat := by simpa using h1
      exact_mod_cast this
    refine h2.trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hnle _
  have hvolerr : R ^ 2 * (C * (S.card / U ^ 2)) ≤ ε / 4 := by
    have hUe := U_eq d hU
    rw [← hRdef] at hUe
    have h2 : R ^ 2 * (C * (S.card / U ^ 2)) ≤
        R ^ 2 * (C * ((2 * r + 3) ^ d.toNat * R ^ d.toNat / U ^ 2)) := by gcongr
    refine h2.trans ?_
    have h3 : R ^ 2 * (C * ((2 * r + 3) ^ d.toNat * R ^ d.toNat / U ^ 2)) =
        C * (2 * r + 3) ^ d.toNat / 4 / U := by
      have : U ^ 2 = 4 * (R ^ d.toNat * R ^ 2) * U := by
        rw [sq]; nth_rewrite 1 [hUe]; rw [pow_add]
      rw [this]; field_simp
    rw [h3, div_le_iff₀ hU]
    have h4 : R ≤ U := by
      rw [hUe]
      have : R ≤ R ^ (d.toNat + 2) := le_self_pow₀ hR1 (by omega)
      linarith [pow_pos hRpos (d.toNat + 2)]
    rw [div_le_iff₀ hε] at hRC
    have h5 := mul_le_mul_of_nonneg_right h4 hε.le
    linarith
  refine ⟨v₁, hs1, hn1, ?_, ?_⟩
  · have e : R ^ 2 * (latEnergy v₁ + 4 / U * exMax (regionGraph S) +
        C * (2 * latBoundary S / U + S.card / U ^ 2)) =
        R ^ 2 * latEnergy v₁ + R ^ 2 * (4 / U * (exMax (regionGraph S) + C₁ * latBoundary S)) +
          R ^ 2 * (C * (S.card / U ^ 2)) := by
      rw [hC₁def]; ring
    rw [e]
    unfold dropletEnergy
    linarith
  · have h1 : vol / 2 * R ^ d.toNat ≤ S.card := by
      have h2 : vol / 2 ≤ S.card / R ^ d.toNat := by linarith [hcnt2.1]
      rwa [le_div_iff₀ hRd0] at h2
    refine le_trans ?_ h1
    have h2 : R ≤ R ^ d.toNat := le_self_pow₀ hR1 (by omega)
    have h3 : 1 / max B (max (C * (2 * r + 3) ^ d.toNat / ε) (2 / vol)) ≤ vol / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h4 : 2 / vol ≤ max B (max (C * (2 * r + 3) ^ d.toNat / ε) (2 / vol)) :=
        (le_max_right _ _).trans (le_max_right _ _)
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ vol / 2)
      have e : vol / 2 * (2 / vol) = 1 := by field_simp
      linarith
    exact mul_le_mul h3 h2 hRpos.le (by positivity)

end HubbardCoexistence.Phys.Pin
