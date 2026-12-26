-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.Large
public import HubbardFerro.Cert2D.Small

/-! # Proposition 5.6 in two dimensions at the two ends of the range of `|K|`

`H_small_tenth` and `H_large_ten` hold for `|K| ≤ 1/10` and for `|K| ≥ 10`. Lemma 5.5 is `lemma_5_5`, and `lemma_5_5_general`
for every `θ ≥ 0`. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

theorem H_small : ∀ K : Mom 2, 0 < ‖K‖ → ‖K‖ ≤ 1 / 100 →
    MeasureTheory.Integrable (beta0 theta1 K) ∧ 0.020 ≤ Hfun theta1 K :=
  fun K h0 h => H_small_tenth K h0 (h.trans (by norm_num))

theorem H_large : ∀ K : Mom 2, 20 ≤ ‖K‖ →
    MeasureTheory.Integrable (beta0 theta1 K) ∧ 0.020 * (4 / ‖K‖ ^ 2) ≤ Hfun theta1 K :=
  fun K h => H_large_ten K (le_trans (by norm_num) h)

end HubbardFerro.Cert2D
