-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.Large
public import HubbardFerro.Cert3D.Small

/-! # The exact part from below, and the two ends of the range of `|K|` -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

/-- A lower bound for the exact part. -/
theorem pInt_lower (κ : ℝ) (h0 : 0 < κ) : 1 / 3 * κ ^ 3 * min 1 (κ⁻¹ ^ 2) ≤ pInt κ := by
  have h3 : 0 < κ ^ 3 := by positivity
  unfold pInt
  split_ifs with h
  · have h1 : 1 / 3 ≤ 652 / 375 - 956 / 1500 * κ + 52 / 6000 * κ ^ 3 := by linarith
    calc 1 / 3 * κ ^ 3 * min 1 (κ⁻¹ ^ 2) ≤ 1 / 3 * κ ^ 3 * 1 := by gcongr; exact min_le_left _ _
      _ = κ ^ 3 * (1 / 3) := by ring
      _ ≤ _ := by gcongr
  · calc 1 / 3 * κ ^ 3 * min 1 (κ⁻¹ ^ 2) ≤ 1 / 3 * κ ^ 3 * κ⁻¹ ^ 2 := by gcongr; exact min_le_right _ _
      _ = 1 / 3 * κ := by field_simp
      _ ≤ _ := by linarith

end HubbardFerro.Cert3D
