-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Measurement
public import HubbardCoexistence.Phys.FreeDomain
public import HubbardCoexistence.Phys.OneHoleBox.Bound
import Mathlib

/-! # Proposition 6.2, the energy bound in an open cube -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open OneHole

/-- One vacancy in an open cube whose side is at most a fixed multiple of `R`. -/
theorem one_hole_box (d : ℕ) (hd : 2 ≤ d) (hFK : FaberKrahn d) (M : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (R : ℝ) (m : ℕ), R₀ ≤ R → R ≤ m → (m : ℝ) ≤ M * R →
      ballConst d (exchangeDensity d) - η ≤
        R ^ 2 * openExcess (latBox (0 : Fin d → ℤ) fun _ => m) (R ^ (d + 2))⁻¹ := by
  have hd1 : 1 ≤ d := by omega
  have ha := (exchange_density_tendsto d hd1).2
  have hK := (ballConst_attained d hd1 _ ha).1
  obtain ⟨Cb, hCb, hbox⟩ := exchange_box d hd1
  obtain ⟨Cm, hCm, hmeas⟩ := exchange_measurement d hd
  obtain ⟨ε, R₁, hε, hR₁, hfree⟩ :=
    lattice_free_domain d hd1 hFK _ ha (η / 4) (by positivity)
  set K := ballConst d (exchangeDensity d) with hKdef
  set P : ℝ := (M : ℝ) ^ d with hP
  have hP0 : 0 ≤ P := by positivity
  set τ : ℝ := η / (4 * (P + 1)) with hτ
  have hτ0 : 0 < τ := by positivity
  set C₂ := errConst d K P Cb Cm ε τ with hC₂
  have hC₂0 : 0 ≤ C₂ := by
    rw [hC₂, errConst, kinConst]
    positivity
  set Cs : ℝ := 12 * d * 5 ^ (d - 1) with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  set δ : ℝ := min 1 (min (η / (4 * (C₂ + 1))) (ε / (Cs * P + 1))) with hδdef
  have hδ : 0 < δ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : C₂ * δ ≤ η / 4 := by
    have h1 : δ ≤ η / (4 * (C₂ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hδ3 : Cs * P * δ ≤ ε := by
    have h1 : δ ≤ ε / (Cs * P + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hPτ : P * τ ≤ η / 4 := by
    have h1 : τ * (4 * (P + 1)) = η := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨R₂, hR₂, hscales⟩ := exists_scales d hd hδ hδ1
  refine ⟨max R₁ R₂, lt_max_of_lt_left hR₁, fun R m hR hRm hmM => ?_⟩
  have hR1 : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := hR₁.trans_le hR1
  obtain ⟨hRδ, l, n, hl2, hn1, hlR, hlδ, hnδ, hRn⟩ := hscales R ((le_max_right _ _).trans hR)
  have hlm : l ≤ m := by
    have : (l : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  have hm1 : 1 ≤ m := by omega
  by_cases hsmall : R ^ 2 * openExcess (cube d m) (R ^ (d + 2))⁻¹ ≤ K
  · have h1 := cube_bound hd (η := η / 4) (l := l) (m := m) (n := n) ha hK hCb hCm hε hτ0 hδ hδ1 hR0 hP0
      (by positivity) (hbox m 0 (fun _ => m) hm1 fun _ => ⟨le_rfl, by omega⟩)
      (fun s ψ k => hmeas l m n s ψ k hl2 hlm hn1) (fun w B => hfree R w B hR1) (by omega) hlm hRm
      (by rw [hP, ← mul_pow]; gcongr) hRδ hlR hlδ hnδ hRn hδ3 hsmall
    change K - η ≤ R ^ 2 * openExcess (cube d m) (R ^ (d + 2))⁻¹
    linarith
  · change K - η ≤ R ^ 2 * openExcess (cube d m) (R ^ (d + 2))⁻¹
    linarith [not_le.mp hsmall]

end HubbardCoexistence.Phys
