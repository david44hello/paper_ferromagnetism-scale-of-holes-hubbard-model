-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Defs
public import HubbardTexture.Defs
public import HubbardDoping.Spin.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Definitions for the excess estimates -/

@[expose] public section

noncomputable section

namespace HubbardFerro

open Filter Topology MeasureTheory HubbardCoexistence HubbardDoping
open HubbardTexture (TorMom Mom IsProj)
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal

/-! ## Section 2: Multiscale dispersion, Fermi projection, turning form, and excess `𝒳(Γ)` -/

section ExcessDefs

/-- Multiscale average over `n₀` dyadic blocks `[2^i s₀, 2^{i+1} s₀)` of scales. -/
def scaleAvg (n₀ s₀ : ℕ) (φ : ℕ → ℝ) : ℝ :=
  1 / (n₀ : ℝ) * ∑ i ∈ Finset.range n₀,
    1 / ((2 : ℝ) ^ i * s₀) * ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), φ s

/-- Multiscale dispersion `w(p)` on `TorMom d` (`d = 2` or `d = 3`). -/
def multiW (d : Dim) (n₀ s₀ : ℕ) (t : TorMom d.toNat) : ℝ :=
  ∑ a : Fin d.toNat, scaleAvg n₀ s₀ fun s =>
    ‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2

/-- Value of `θ` in Section 2: `0.534` for `d = 2` and `0.347` for `d = 3`. -/
def thetaVal : Dim → ℝ
  | .d2 => 0.534
  | .d3 => 0.347

/-- Indicator `F(p) = 1(w(p) < μ)` of the Fermi sea on `TorMom d`. -/
def fermiInd (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) (t : TorMom d.toNat) : ℝ :=
  if multiW d n₀ s₀ t < μ then 1 else 0

/-- Fermi density `ρ_F = ∫ F(p) dp`. -/
def fermiRho (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) : ℝ :=
  ∫ t : TorMom d.toNat, fermiInd d n₀ s₀ μ t

/-- Positive part `e_+(p) = (w(p) - μ)_+`. -/
def posPartE (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) (t : TorMom d.toNat) : ℝ :=
  max 0 (multiW d n₀ s₀ t - μ)

/-- Negative part `e_-(p) = (w(p) - μ)_-`. -/
def negPartE (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) (t : TorMom d.toNat) : ℝ :=
  max 0 (μ - multiW d n₀ s₀ t)

/-- Rank-one projection `|χ⟩⟨χ|` on `ℂ²`. -/
def rankOneProj (χ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => χ i * star (χ j)

/-- Bloch direction `n(x) = (⟨χ(x), σ_a χ(x)⟩)_{a=1}^3 ∈ ℝ³`. -/
def blochVec (χ : Fin 2 → ℂ) (a : Fin 3) : ℝ :=
  (star χ ⬝ᵥ pauli a *ᵥ χ).re

/-- Magnetization field `m(x) = 1_Ω(x) n(x)` on `ℤ^d`. -/
def magField {d : ℕ} (Ω : Finset (Fin d → ℤ)) (χ : (Fin d → ℤ) → Fin 2 → ℂ)
    (x : Fin d → ℤ) (a : Fin 3) : ℝ :=
  if x ∈ Ω then blochVec (χ x) a else 0

/-- Fourier transform `m̂(K)` of `m` on `TorMom d`. -/
def magHat {d : ℕ} (Ω : Finset (Fin d → ℤ)) (χ : (Fin d → ℤ) → Fin 2 → ℂ)
    (K : TorMom d) (a : Fin 3) : ℂ :=
  ∑ x ∈ Ω, UnitAddTorus.mFourier (-x) K * ((blochVec (χ x) a : ℝ) : ℂ)

/-- Squared Euclidean norm `|K|^2` of the shortest representative of `K ∈ TorMom d` in `(-π, π]^d`. -/
def torMomNormSq {d : ℕ} (K : TorMom d) : ℝ :=
  ∑ j : Fin d, (2 * Real.pi * dist (K j) (0 : UnitAddCircle)) ^ 2

/-- Boundary/turning quadratic form `ℬ(m) = ∫ min(|K|^2 / μ, 1) |m̂(K)|^2 dK`. -/
def boundaryB (d : Dim) (μ : ℝ) (Ω : Finset (Fin d.toNat → ℤ))
    (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ) : ℝ :=
  ∫ K : TorMom d.toNat,
    min (torMomNormSq K / μ) 1 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2

/-- Projection field `P` as a matrix on `Ω × Fin 2`: block-diagonal with blocks `|χ(x)⟩⟨χ(x)|`. -/
def projMat {d : ℕ} (Ω : Finset (Fin d → ℤ)) (χ : (Fin d → ℤ) → Fin 2 → ℂ) :
    Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ :=
  Matrix.of fun ⟨x, i⟩ ⟨y, j⟩ => if x = y then rankOneProj (χ x.1) i j else 0

/-- Admissible one-particle density matrix `0 ≤ Γ ≤ P` supported on `Ω`. -/
def IsAdmissibleGamma {d : ℕ} (Ω : Finset (Fin d → ℤ)) (χ : (Fin d → ℤ) → Fin 2 → ℂ)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) : Prop :=
  Γ.PosSemidef ∧ (projMat Ω χ - Γ).PosSemidef

/-- Momentum-space trace `Tr(f(p) Γ)` for a scalar function `f : TorMom d → ℝ` and matrix `Γ` on `Ω × Fin 2`. -/
def momTrace {d : ℕ} (f : TorMom d → ℝ) (Ω : Finset (Fin d → ℤ))
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) : ℝ :=
  ∫ p : TorMom d, f p *
    (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
      UnitAddTorus.mFourier (y.1 - x.1) p * Γ (x, i) (y, i)).re

/-- Turning-energy linear functional `𝒲(Γ) ≥ 0` on `Ω × Fin 2`:
in 3D, `½ ∑_a scaleAvg(s ↦ s⁻² ∑_{x ∈ Ω} tr((2 - P(x+s e_a) - P(x-s e_a)) Γ(x,x)))`;
in 2D, `¼ ∑_a scaleAvg(s ↦ s⁻² ∑_{x ∈ Ω} tr((2 - 𝔫(x+s e_a) - 𝔫(x-s e_a)) Γ(x,x)))`. -/
def turnW (d : Dim) (n₀ s₀ : ℕ) (Ω : Finset (Fin d.toNat → ℤ))
    (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) : ℝ :=
  let Psite (z : Fin d.toNat → ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
    if z ∈ Ω then rankOneProj (χ z) else 0
  let Msite (z : Fin d.toNat → ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
    if d = .d3 then Psite z else HubbardPlane.signN (Psite z)
  let coeff : ℝ := if d = .d3 then 1 / 2 else 1 / 4
  let diagBlock (x : ↥Ω) : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j => Γ (x, i) (x, j)
  coeff * ∑ a : Fin d.toNat, scaleAvg n₀ s₀ fun s =>
    (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ω,
      (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Msite (x.1 + Pi.single a (s : ℤ)) - Msite (x.1 - Pi.single a (s : ℤ))) *
        diagBlock x).trace.re

/-- The quadratic form `𝒬_θ(Γ) = Tr(w Γ) - θ 𝒲(Γ)`. -/
def formQ (d : Dim) (θ : ℝ) (n₀ s₀ : ℕ) (Ω : Finset (Fin d.toNat → ℤ))
    (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) : ℝ :=
  momTrace (multiW d n₀ s₀) Ω Γ - θ * turnW d n₀ s₀ Ω χ Γ

/-- The energy excess `𝒳(Γ) = 𝒬_θ(Γ) - μ Tr(Γ) + |Ω| ∫ e_- dp` (equation (2.1)). -/
def excessX (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) (Ω : Finset (Fin d.toNat → ℤ))
    (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) : ℝ :=
  formQ d (thetaVal d) n₀ s₀ Ω χ Γ - μ * Γ.trace.re +
    (Ω.card : ℝ) * ∫ p : TorMom d.toNat, negPartE d n₀ s₀ μ p

/-- Squared Hilbert-Schmidt distance `‖Γ - F P‖_2^2` on `ℓ^2(ℤ^d; ℂ²)`. -/
def hsDistSq (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) (Ω : Finset (Fin d.toNat → ℤ))
    (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) : ℝ :=
  momTrace (fun p => 1 - fermiInd d n₀ s₀ μ p) Ω (Γ * Γ) +
    momTrace (fermiInd d n₀ s₀ μ) Ω ((projMat Ω χ - Γ) * (projMat Ω χ - Γ))

/-- `Tr(Γ (1 - Γ)) = Tr(Γ) - Tr(Γ^2)` for `Γ` supported on `Ω`. -/
def impurityTrace {d : ℕ} {Ω : Finset (Fin d → ℤ)}
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) : ℝ :=
  (Γ - Γ * Γ).trace.re

/-- Vanishing of `Γ` on a subset `B ⊆ Ω`: `1_B Γ = 0`. -/
def VanishesOn {d : ℕ} {Ω : Finset (Fin d → ℤ)} (B : Finset (Fin d → ℤ))
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) : Prop :=
  ∀ x : ↥Ω, x.1 ∈ B → ∀ y : ↥Ω, ∀ i j : Fin 2, Γ (x, i) (y, j) = 0

end ExcessDefs

end HubbardFerro
