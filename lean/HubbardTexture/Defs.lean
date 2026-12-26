-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Definitions that only the library `HubbardTexture` uses -/

@[expose] public section

noncomputable section

namespace HubbardTexture

/-! ## Pairs of momenta (Section 5) -/

section PairPart

open MeasureTheory
open scoped ENNReal Matrix InnerProductSpace

section General

variable {M : Type*} [AddCommGroup M] {F : Type*} [NormedAddCommGroup F]

/-- The negative part `e_-(p) = (w(p) - μ)_-`. -/
def negE (w : M → ℝ) (μ : ℝ) (p : M) : ℝ := max 0 (μ - w p)

/-- `𝒰 = |e| + |e'| - ‖Φ(p) - Φ(p')‖²` of equation (5.3), where `e = w(p) - μ` and `e' = w(p') - μ`. -/
def pairU (w : M → ℝ) (μ : ℝ) (Φ : M → F) (p p' : M) : ℝ := |w p - μ| + |w p' - μ| - ‖Φ p - Φ p'‖ ^ 2

/-- `𝒱 = e + e' - θ w(p - p')` of equation (5.3). -/
def pairE (θ : ℝ) (w : M → ℝ) (μ : ℝ) (p p' : M) : ℝ := (w p - μ) + (w p' - μ) - θ * w (p - p')

/-- `β = e_- + e'_- - (𝒰 - 𝒱)² / (4 𝒰)` of equation (5.4) as a real number, for `𝒰 ≠ 0`. (For `𝒰 = 0` Lean's division by
zero drops the last term.) -/
def pairBeta (θ : ℝ) (w : M → ℝ) (μ : ℝ) (Φ : M → F) (p p' : M) : ℝ :=
  negE w μ p + negE w μ p' - (pairU w μ Φ p p' - pairE θ w μ p p') ^ 2 / (4 * pairU w μ Φ p p')

open Classical in
/-- `β` of equation (5.4) with values in `[-∞, ∞)`: the last term is zero if `𝒰 = 𝒱 = 0`, and `β = -∞` if `𝒰 = 0` and
`𝒱 ≠ 0`. -/
def pairBetaE (θ : ℝ) (w : M → ℝ) (μ : ℝ) (Φ : M → F) (p p' : M) : EReal :=
  if pairU w μ Φ p p' = 0 ∧ pairE θ w μ p p' ≠ 0 then ⊥ else (pairBeta θ w μ Φ p p' : EReal)

/-- The integral of a measurable function with values in `[-∞, ∞]`: the integral of its positive part minus that of its
negative part. In Theorem 5.3 the first one is finite, so that no difference `∞ - ∞` occurs. -/
def eintegral {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : α → EReal) : EReal :=
  ((∫⁻ a, (f a).toENNReal ∂ν : ℝ≥0∞) : EReal) - ((∫⁻ a, (-f a).toENNReal ∂ν : ℝ≥0∞) : EReal)

/-- `Ξ(K) = ½ ∫ β(p, p + K) dp` of equation (5.4). Under the hypotheses of Theorem 5.3 (`𝒰 ≥ 0` and `e_-` integrable) its
values lie in `[-∞, ∞)`. -/
def pairJ [MeasurableSpace M] (ν : Measure M) (θ : ℝ) (w : M → ℝ) (μ : ℝ) (Φ : M → F) (K : M) : EReal :=
  eintegral ν fun p => ((1 / 2 : ℝ) : EReal) * pairBetaE θ w μ Φ p (p + K)

/-- The identities of equation (5.1) for a map `q` on a momentum space `M`: `q(0) = 0` and `‖q(p) - q(p')‖² = w(p -
p')`. -/
def IsMomentumMap {M : Type*} [AddCommGroup M] {F : Type*} [NormedAddCommGroup F] (q : M → F) (w : M → ℝ) : Prop :=
  q 0 = 0 ∧ ∀ p p', ‖q p - q p'‖ ^ 2 = w (p - p')

end General

section Kernels

variable {M : Type*} [AddCommGroup M] [MeasurableSpace M]

/-- The form of equation (5.2): `𝒬_θ(Γ) = ½ ∬ [w(p) + w(p') - θ w(p - p')] x(p, p') dp dp'`, for an integrable
integrand. In Theorem 5.3 it is integrable. -/
def pairQ {m n : ℕ} (ν : Measure M) (θ : ℝ) (w : M → ℝ) (Ph : M → Matrix (Fin m) (Fin m) ℂ)
    (ψ : Fin n → M → Fin m → ℂ) : ℝ :=
  1 / 2 * ∫ z : M × M, (w z.1 + w z.2 - θ * w (z.1 - z.2)) * pairX Ph ψ z.1 z.2 ∂ν.prod ν

end Kernels

/-- The measure `dp / (2π)^d`. -/
def momMeasure (d : ℕ) : Measure (Mom d) := ENNReal.ofReal ((2 * Real.pi) ^ d)⁻¹ • volume

/-- `L_{1,3} = 1 / (15 π²)`. -/
def L13 : ℝ := 1 / (15 * Real.pi ^ 2)

end PairPart

section StatesPart

open Filter HubbardCoexistence HubbardDoping
open scoped InnerProductSpace

/-- For `0 < ρ < 1`: the upper limit, as `L → ∞` along the even tori `L ≥ 4` and `h / N → ρ`, of the smallest value of
`⟨K⟩ / N` over all states with `h` holes. -/
def eInftySup (d : Dim) (ρ : ℝ) : ℝ :=
  limsup (fun p : ℕ × ℕ => kineticMin d (2 * p.1 + 4) p.2 / torusSites d (2 * p.1 + 4)) (densityLimit d ρ)

/-- The constant `K_3 = (3/5) (6π²)^{2/3}`. -/
def K3 : ℝ := 3 / 5 * (6 * Real.pi ^ 2) ^ (2 / 3 : ℝ)

/-- The kinetic energy of `h` holes, `K = Π V_hop Π + 6 h`, on the torus `(ℤ/Lℤ)³`. -/
def kineticOp (L : ℕ) [NeZero L] (h : ℕ) : Module.End ℂ (Fock (Site 3 L × Fin 2)) :=
  projectionOp (Site 3 L) * hoppingOp (torusGraph 3 L) * projectionOp (Site 3 L) + ((6 * h : ℝ) : ℂ) • 1

/-- The projection `p_x` onto the event that there is a hole at `x`: no electron with either spin. -/
def holeOp {L : ℕ} [NeZero L] (x : Site 3 L) : Module.End ℂ (Fock (Site 3 L × Fin 2)) :=
  (1 - create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2))) * (1 - create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2)))

/-- States, pure or mixed, with `h` holes and no doubly occupied site, for `h ≤ N`: positive operators of trace one that are
carried by this subspace. -/
def IsHoleState (L : ℕ) [NeZero L] (h : ℕ) (ρ : Module.End ℂ (Fock (Site 3 L × Fin 2))) : Prop :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Fock (Site 3 L × Fin 2)) ρ = 1 ∧
    LinearMap.range ρ ≤ projectedSpace (Site 3 L) ⊓ electronSector (Site 3 L × Fin 2) (torusSites .d3 L - h)

end StatesPart

end HubbardTexture
