-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Defs
public import Mathlib

/-! # Pairs of momenta: the functions `𝒰`, `𝒱`, `β` and `Ξ` of Section 5, and the choice of Section 5.3

`w` is the weight `‖q(p)‖²`, `μ > 0` the level, `Φ` the free map, and `θ ∈ [0, 1)`. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory
open scoped ENNReal

section General

variable {M : Type*} [AddCommGroup M] {F : Type*} [NormedAddCommGroup F]

end General

/-! ### The choice in three dimensions -/

/-- `θ = 0.348`. -/
def theta0 : ℝ := 0.348

/-- The radial function `ξ` of equation (5.6). -/
def xi (r : ℝ) : ℝ :=
  if 1 ≤ r then Real.sqrt (theta0 * (r ^ 2 - 1)) * (1 + 1 / (2 * r ^ 2) - 0.5355 / r ^ 4)
  else -0.195 * r * Real.sqrt (1 - r ^ 2)

/-- `Φ₀(p) = ξ(|p|) p / |p|`, and `Φ₀(0) = 0`. -/
def Phi0 (p : Mom 3) : Mom 3 := (xi ‖p‖ / ‖p‖) • p

/-- The weight `|p|²`. -/
def wSq {d : ℕ} (p : Mom d) : ℝ := ‖p‖ ^ 2

/-- The integrand of `Ξ₀(K)`. -/
def beta0 (K p : Mom 3) : ℝ := pairBeta theta0 wSq 1 Phi0 p (p + K)

/-- `Ξ₀(K) = ½ ∫ β₀(p, p + K) dp`. The integral converges for `K ≠ 0` (Proposition 5.5). -/
def J0 (K : Mom 3) : ℝ := 1 / 2 * ∫ p, beta0 K p ∂momMeasure 3

/-- `Ξ̄(K) = Ξ₀(K) / (½ ρ₀ K²)` with the density `ρ₀ = 1 / (6 π²)` of the filled ball. -/
def Hfun (K : Mom 3) : ℝ := J0 K / (1 / 2 * (1 / (6 * Real.pi ^ 2)) * ‖K‖ ^ 2)

end HubbardFerro.Cert3D
