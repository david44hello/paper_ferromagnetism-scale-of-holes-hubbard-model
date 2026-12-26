-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Defs
public import HubbardTexture.Pair.Defs

/-! # Textures: the objects of Theorem 1.3 -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff

variable {d m : ℕ}

open Classical in
/-- `P(x) = |χ(x)⟩⟨χ(x)|` on `Ω`, and zero outside. -/
def texP (Ω : Set (Mom d)) (χ : Mom d → EuclideanSpace ℂ (Fin m)) (x : Mom d) : Matrix (Fin m) (Fin m) ℂ :=
  if x ∈ Ω then Matrix.of fun a b => χ x a * star (χ x b) else 0

/-- `ψ = χ f`. -/
def texPsi (χ : Mom d → EuclideanSpace ℂ (Fin m)) (f : Mom d → ℂ) (x : Mom d) (a : Fin m) : ℂ := f x * χ x a

end HubbardTexture
