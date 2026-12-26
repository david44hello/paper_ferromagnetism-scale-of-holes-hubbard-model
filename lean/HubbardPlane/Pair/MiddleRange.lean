-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Pair.SoundEnd
public import HubbardPlane.Pair.Data.All

/-! # Proposition 5.6 in two dimensions for `1/10 ≤ |K| ≤ 10`

The kernel evaluates the checker on the data of the certificate (`Cert.chain_all`), and `chain_spec` says what an accepted
certificate proves. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

/-- Proposition 5.6 in the middle range of `|K|`. -/
theorem H_middle : ∀ K : Mom 2, 1 / 10 ≤ ‖K‖ → ‖K‖ ≤ 10 →
    MeasureTheory.Integrable (beta0 theta0 K) ∧ 0.025 * min 1 (4 / ‖K‖ ^ 2) ≤ Hfun theta0 K := by
  intro K h0 h1
  have h2 : (1 / 10 : ℝ) ^ 2 ≤ ‖K‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h0 2
  have h3 : ‖K‖ ^ 2 ≤ (10 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg K) h1 2
  refine chain_spec (by norm_num [theta0]) Cert.chain_all K (by linarith) ?_ ?_
  · refine le_trans ?_ h2; norm_num [oR]
  · refine lt_of_le_of_lt h3 ?_; norm_num [oR]

end HubbardPlane
