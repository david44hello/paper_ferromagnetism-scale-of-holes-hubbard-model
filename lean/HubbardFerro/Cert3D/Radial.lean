-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.Defs

/-! # The integrand in the two squared radii

For `A = |p|²`, `B = |p + K|²` and `k = |K|²` the integrand of `Ξ₀` is a function of `(A, B, k)` alone. We write it as
`pPart - phi`, where the integral of `pPart` is known exactly and `phi = b² / (4 𝒰)` is not negative.

A *side* is `true` for a point inside the unit ball and `false` for a point outside. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set
open scoped ENNReal

/-- `|ξ(r)| / r` as a function of `A = r²`, inside the ball. -/
def yIn (A : ℝ) : ℝ := 0.195 * √(1 - A)

/-- `ξ(r) / r` as a function of `A = r²`, outside the ball. -/
def yOut (A : ℝ) : ℝ := √(theta0 * (1 - 1 / A)) * (1 + 1 / (2 * A) - 0.5355 / A ^ 2)

/-- `|ξ(r)| / r` on the given side. -/
def ySide (i : Bool) (A : ℝ) : ℝ := bif i then yIn A else yOut A

/-- The sign of `ξ(r) ξ(r')`. -/
def sgn2 (i j : Bool) : ℝ := bif i == j then 1 else -1

/-- `|A - 1|` on the given side. -/
def eSide (i : Bool) (A : ℝ) : ℝ := bif i then 1 - A else A - 1

/-- `(1 - A)₊` on the given side. -/
def mSide (i : Bool) (A : ℝ) : ℝ := bif i then 1 - A else 0

/-- `|Φ₀(p) - Φ₀(p')|²`. -/
def nSide (i j : Bool) (A B k : ℝ) : ℝ :=
  A * ySide i A ^ 2 + B * ySide j B ^ 2 - sgn2 i j * (ySide i A * ySide j B * (A + B - k))

/-- `U₀(p, p')`. -/
def uSide (i j : Bool) (A B k : ℝ) : ℝ := eSide i A + eSide j B - nSide i j A B k

/-- The numerator `b`: it is `𝒰 - 𝒱`, but `𝒰 - 𝒱 - 2 (e_- + e'_-)` up to the sign if both points are inside. -/
def bSide (i j : Bool) (A B k : ℝ) : ℝ :=
  bif i && j then nSide i j A B k + theta0 * k
  else 2 * (mSide i A + mSide j B) + theta0 * k - nSide i j A B k

/-- `b² / (4 𝒰)` on the given sides. -/
def phiSide (i j : Bool) (A B k : ℝ) : ℝ := bSide i j A B k ^ 2 / (4 * uSide i j A B k)

/-- `b² / (4 𝒰)`. -/
def phi (A B k : ℝ) : ℝ := phiSide (decide (A < 1)) (decide (B < 1)) A B k

/-- The part of the integrand whose integral is known: `-θ k` if both points are inside, and `e_- + e'_-` otherwise. -/
def pPart (A B k : ℝ) : ℝ := if A < 1 ∧ B < 1 then -(theta0 * k) else max 0 (1 - A) + max 0 (1 - B)

/-- The pairs `(|p|², |p + K|²)` for `|K| = κ` (without the boundary). It is `|√A - √B| < κ < √A + √B`. -/
def dSet (κ : ℝ) : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ (z.2 - z.1 - κ ^ 2) ^ 2 < 4 * κ ^ 2 * z.1}

/-- The integral of `phi` over the pairs of squared radii. -/
def gInt (κ : ℝ) : ℝ≥0∞ := ∫⁻ z in dSet κ, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2))

/-- The integral of `pPart` over the pairs of squared radii. -/
def pInt (κ : ℝ) : ℝ :=
  if κ ≤ 2 then κ ^ 3 * (652 / 375 - 956 / 1500 * κ + 52 / 6000 * κ ^ 3) else 32 * κ / 15

end HubbardFerro.Cert3D
