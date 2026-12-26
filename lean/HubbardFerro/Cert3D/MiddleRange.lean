-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.SoundEnd
public import HubbardFerro.Cert3D.Data.All

/-! # The middle range of `|K|` -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

/-- The middle range, by the certificate. -/
theorem gInt_middle (κ : ℝ) (h0 : 1 / 100 ≤ κ) (h1 : κ < 100) :
    gInt κ ≤ ENNReal.ofReal ((1 - 1 / 2000) * pInt κ) := by
  refine chain_spec Cert.chain_all κ ?_ ?_
  · push_cast
    linarith
  · push_cast
    linarith

end HubbardFerro.Cert3D
