-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Body.General
public import HubbardDoping.Main.Infinite

/-! # The sharp kinetic lower bound for the states of the projected model -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardCoexistence HubbardCoexistence.Phys HubbardDoping HubbardDoping.Body HubbardDoping.Spin

/-- **Theorem 2.1** for pure states, in the language of the library `HubbardCoexistence`: `kin` is the kinetic energy `⟨K⟩`,
`vacProb x` the probability of a hole at `x`, `nsq` the squared norm. -/
theorem kinetic_sharp (M₀ ζ : ℝ) (hM : 1 ≤ M₀) (hζ : 0 < ζ) (hζ' : ζ < 1) :
    ∃ ε₀ C₁ Q₀ : ℝ, 0 < ε₀ ∧ 0 < C₁ ∧ 0 < Q₀ ∧ ∀ (ε : ℝ) (L : ℕ) [NeZero L] (μ : ℝ) (Ω : Finset (Site 3 L))
      (ψ : TJConf (Site 3 L) → ℂ), 0 < ε → ε ≤ ε₀ → C₁ / ε ≤ L → 0 < μ → μ ≤ M₀ * ε ^ 2 →
      (μ - ζ * ε ^ 2) * ∑ x, vacProb x ψ - (1 + ζ) * L13 * μ ^ (5 / 2 : ℝ) * Ω.card * nsq ψ ≤
        kin (stdSign _) (torusGraph 3 L) ψ + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, vacProb x ψ := by
  obtain ⟨ε₀, C₁, Q₀, hε₀, hC₁, hQ₀, H⟩ :=
    general_bound (loopBound 3 (by norm_num)) (twoHoleBound 3 (by norm_num)) M₀ ζ hM hζ hζ'
  refine ⟨min ε₀ 1, max C₁ 3, Q₀, lt_min hε₀ one_pos, lt_max_of_lt_left hC₁, hQ₀, ?_⟩
  intro ε L _ μ Ω ψ hε hεle hL hμ hμM
  have h1 : C₁ / ε ≤ L := (div_le_div_of_nonneg_right (le_max_left _ _) hε.le).trans hL
  have h3 : 3 ≤ L := by
    have a1 : (3 : ℝ) ≤ L := by
      refine le_trans ?_ hL
      rw [le_div_iff₀ hε]
      have a2 := hεle.trans (min_le_right _ _)
      have a3 := le_max_right C₁ (3 : ℝ)
      linarith
    exact_mod_cast a1
  have h := H ε L μ Ω (stdSign _).sgn (holeVec ψ) hε (hεle.trans (min_le_left _ _)) h1 hμ hμM
    (signRule_isSignRule _) (holeVec_dummy ψ)
  -- the number of holes
  have h0 : holeSum (stdSign _).sgn (holeVec ψ) = ∑ x, vacProb x ψ := by
    have h5 := sum_vacProb_eq (stdSign _) ψ fun _ => 1
    simpa only [holeSum, one_mul] using h5
  -- the holes outside `Ω`
  have h4 : ∑ Y : Finset (Site 3 L), ∑ x ∈ Ωᶜ, sqn (amp (stdSign _).sgn (holeVec ψ) Y x) =
      ∑ x ∈ Ωᶜ, vacProb x ψ := by
    have h5 := sum_vacProb_eq (stdSign _) ψ fun x => if x ∈ Ωᶜ then 1 else 0
    simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] using h5
  rw [← kin_eq_kinSum h3, h4, sum_sqn_holeVec, h0] at h
  exact h

end HubbardTexture
