-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.SoundEnd
public import HubbardFerro.Cert2D.Data.All

/-! # Proposition 5.6 in two dimensions for `1/10 ≤ |K| ≤ 10`

The kernel evaluates the checker on the data of the certificate (`Cert.chain_all`), and `chain_spec` says what an accepted
certificate proves. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

/-- Proposition 5.6 in the middle range of `|K|`. -/
theorem H_middle : ∀ K : Mom 2, 1 / 10 ≤ ‖K‖ → ‖K‖ ≤ 10 →
    MeasureTheory.Integrable (beta0 theta1 K) ∧ 0.020 * min 1 (4 / ‖K‖ ^ 2) ≤ Hfun theta1 K := by
  intro K h0 h1
  have h2 : (1 / 10 : ℝ) ^ 2 ≤ ‖K‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h0 2
  have h3 : ‖K‖ ^ 2 ≤ (10 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg K) h1 2
  refine chain_spec (by norm_num [theta1]) Cert.chain_all K (by linarith) ?_ ?_
  · refine le_trans ?_ h2; norm_num [oR]
  · refine lt_of_le_of_lt h3 ?_; norm_num [oR]

end HubbardFerro.Cert2D
