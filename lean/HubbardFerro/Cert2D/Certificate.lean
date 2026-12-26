-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.Ends
public import HubbardFerro.Cert2D.MiddleRange

/-! # Proposition 5.6: the pair function is positive

The range `|K| ≤ 1/10` is in `Small`, `|K| ≥ 10` in `Large`, and the middle in `MiddleRange`. Lemma 5.5 is `lemma_5_5` in the file
`Integrand`. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

open MeasureTheory

/-- **Proposition 5.6.** `Ξ̄(K) ≥ 0.020 min(1, 4 |K|⁻²)` for all `K ≠ 0` in `ℝ²`, where `Ξ̄(K) = 8 Ξ₀(K) / (ρ₀ |K|²)`
and `Ξ₀` is the pair function for `θ = 0.535`, `w(p) = |p|²`, `μ = 1` and the map `Φ₀` of equation (5.6). The first
part says that the integral over `p` that defines `Ξ₀(K)` converges absolutely. -/
theorem prop_5_6 : ∀ K : Mom 2, K ≠ 0 → Integrable (beta0 theta1 K) (momMeasure 2) ∧ 0.020 * min 1 (4 / ‖K‖ ^ 2) ≤ Hfun theta1 K := by
  intro K hK
  have h0 : 0 < ‖K‖ := norm_pos_iff.mpr hK
  have key : Integrable (beta0 theta1 K) ∧ 0.020 * min 1 (4 / ‖K‖ ^ 2) ≤ Hfun theta1 K := by
    rcases le_total ‖K‖ (1 / 10) with h1 | h1
    · obtain ⟨hi, hb⟩ := H_small_tenth K h0 h1
      refine ⟨hi, le_trans ?_ hb⟩
      have := min_le_left (1 : ℝ) (4 / ‖K‖ ^ 2)
      linarith
    rcases le_total ‖K‖ 10 with h2 | h2
    · exact H_middle K h1 h2
    · obtain ⟨hi, hb⟩ := H_large_ten K h2
      refine ⟨hi, le_trans ?_ hb⟩
      have := min_le_right (1 : ℝ) (4 / ‖K‖ ^ 2)
      linarith
  exact ⟨key.1.smul_measure ENNReal.ofReal_ne_top, key.2⟩

end HubbardFerro.Cert2D
