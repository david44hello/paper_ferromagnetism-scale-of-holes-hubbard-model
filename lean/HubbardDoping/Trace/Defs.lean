-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Defs
public import Mathlib

/-! # Definitions for the trace inequality of Section 6 -/

@[expose] public section

noncomputable section

namespace HubbardDoping

open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory

/-! ### The Hilbert space `ℓ²(ℤ^d)` and its operators -/

@[simp] lemma covDiff_apply {d : ℕ} (π : Fin d → (Fin d → ℤ) → Circle) (a : Fin d) (g : LatSpace d)
    (x : Fin d → ℤ) : covDiff π a g x = g (x + Pi.single a 1) - (π a x : ℂ) * g x := by
  rfl

section Calculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

end Calculus

@[simp] lemma potential_apply {d : ℕ} (V : (Fin d → ℤ) → ℝ) (hV : ∃ B, ∀ x, |V x| ≤ B) (g : LatSpace d)
    (x : Fin d → ℤ) : potential V hV g x = (V x : ℂ) * g x := by
  rfl

end HubbardDoping
