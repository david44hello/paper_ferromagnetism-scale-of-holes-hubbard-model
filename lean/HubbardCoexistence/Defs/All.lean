-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The definitions, with the same text as in `RegistryChallenge.lean` -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence

/-! ## The model -/

section ModelPart

end ModelPart

/-! ## Fermionic Fock space and the Hubbard and projected `t-J` Hamiltonians (Section 1.1) -/

section FockPart

open scoped BigOperators InnerProductSpace

section Fermions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end Fermions

section Lattice

variable {V : Type*} [Fintype V] [DecidableEq V]

end Lattice

section Torus

variable (d : Dim) (L : ℕ) [NeZero L] (U : ℝ)

/-- Hubbard ground energy `E_{-1}` at `N + 1` electrons on `(ℤ / Lℤ)^d`. -/
def torusEPlus : ℝ := hubbardEnergy (torusGraph d.toNat L) U (torusSites d L + 1)

end Torus

end FockPart

/-! ## Exchange density, Dirichlet eigenvalues and the one-hole constant (Sections 1.1 and 1.4) -/

section ContinuumPart

open scoped BigOperators ContDiff
open MeasureTheory

/-! ### The undoped exchange density -/

section Exchange

variable {V : Type*} [Fintype V] [DecidableEq V]

end Exchange

/-! ### Dirichlet eigenvalues -/

/-- Euclidean space of dimension `d`. -/
abbrev Space (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- Smooth functions with compact support inside `Ω`. -/
def IsTest (Ω : Set (Space d)) (u : Space d → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω

/-- Dirichlet energy `∫ |∇u|^2`. -/
def dirichletEnergy (u : Space d → ℝ) : ℝ := ∫ x, ‖fderiv ℝ u x‖ ^ 2

/-- `∫ u^2`. -/
def l2Mass (u : Space d → ℝ) : ℝ := ∫ x, u x ^ 2

/-- The min-max value of `-Δ` over `k`-dimensional spaces of test functions on `Ω`. For `k ≥ 1`, `d ≥ 1` and a
bounded nonempty open set `Ω`, such as a ball of positive radius, it is the `k`-th Dirichlet eigenvalue of `-Δ`
on `Ω`, counted with multiplicity. -/
def dirichletEig (k : ℕ) (Ω : Set (Space d)) : ℝ :=
  sInf {μ : ℝ | ∃ W : Submodule ℝ (Space d → ℝ), Module.finrank ℝ W = k ∧
    (∀ u ∈ W, IsTest Ω u) ∧ ∀ u ∈ W, dirichletEnergy u ≤ μ * l2Mass u}

/-- `λ_1(B_r) + a |B_r|`, for `r > 0`. -/
def dropletEnergy (d : ℕ) (r : ℝ) : ℝ :=
  dirichletEig 1 (Metric.ball (0 : Space d) r) +
    exchangeDensity d * (volume (Metric.ball (0 : Space d) r)).toReal

/-- The one-hole constant `C_1 = min_{r > 0} (λ_1(B_r) + a |B_r|)`, written as an infimum. -/
def oneHoleConst (d : ℕ) : ℝ := sInf (dropletEnergy d '' Set.Ioi 0)

end ContinuumPart

/-! ## Ground vectors, the pinned models and rescaled densities (Section 1.4) -/

section PinnedPart

open scoped BigOperators InnerProductSpace ContDiff Laplacian
open MeasureTheory

section Vectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end Vectors

section Sites

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Projection onto an empty site, `(1 - n_{x↑})(1 - n_{x↓})`. -/
def vacancyOp (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  (1 - create (x, 0) * annihilate (x, 0)) * (1 - create (x, 1) * annihilate (x, 1))

/-- The net deficit `∑_{x ∈ D} (1 - n_x)`. -/
def deficitOp (D : Finset V) : Module.End ℂ (Fock (V × Fin 2)) := ∑ x ∈ D, (1 - siteNumber x)

/-- The squared total spin `(∑_{x ∈ D} S_x)^2`. -/
def totalSpinSq (D : Finset V) : Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ a : Fin 3, (∑ x ∈ D, spinOp a x) ^ 2

end Sites

/-- Lattice points of the open ball of radius `ρ ≥ 0` about zero. -/
def latticeBall (d : ℕ) (ρ : ℝ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-⌈ρ⌉) ⌈ρ⌉).filter fun x =>
    ∑ j, (x j : ℝ) ^ 2 < ρ ^ 2

section Pin

variable (d : Dim) (L : ℕ) [NeZero L] (U : ℝ)

/-- The lattice ball `D = R 𝒟 ∩ ℤ^d`, `𝒟` of radius `r ≥ 0`, placed at the centre of a periodic chart. -/
def pinRegion (r : ℝ) : Finset (Site d.toNat L) :=
  (latticeBall d.toNat (polaronR d U * r)).image (toTorus L)

/-- The pin `-λ R^{-2} ∑_{x ∈ D} (1 - n_x)`. -/
def pinOp (r lam : ℝ) : Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
  ((-(lam / polaronR d U ^ 2) : ℝ) : ℂ) • deficitOp (pinRegion d L U r)

/-- Ground states, pure or mixed, of the pinned one-hole problem, for the Hubbard or the projected `t-J`
model. -/
def IsPinnedGroundState (m : Model) (r lam : ℝ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  match m with
  | .hubbard => IsGroundState (hubbardOp (torusGraph d.toNat L) U + pinOp d L U r lam)
      (electronSector _ (torusSites d L - 1)) ρ
  | .tJ => IsGroundState (tJOp (torusGraph d.toNat L) (exchangeJ U) + pinOp d L U r lam)
      (projectedSpace _ ⊓ electronSector _ (torusSites d L - 1)) ρ

end Pin

/-- A function on the torus as a density on the scale `R`: multiplied by `R^d`, constant on the mesh cells
of side `1/R`. -/
def rescaled {d L : ℕ} (R : ℝ) (f : Site d L → ℝ) (y : Space d) : ℝ :=
  R ^ d * f (toTorus L fun j => ⌊R * y j⌋)

/-- The cube `[-M, M]^d`. -/
def spaceCube (d : ℕ) (M : ℝ) : Set (Space d) := {y | ∀ j, |y j| ≤ M}

/-- The positive normalized first Dirichlet eigenfunction of the ball of radius `r`, extended by zero. -/
def IsGroundMode {d : ℕ} (r : ℝ) (φ : Space d → ℝ) : Prop :=
  Continuous φ ∧ (∀ x ∈ Metric.ball (0 : Space d) r, 0 < φ x) ∧
    (∀ x ∉ Metric.ball (0 : Space d) r, φ x = 0) ∧
    ContDiffOn ℝ 2 φ (Metric.ball (0 : Space d) r) ∧
    (∀ x ∈ Metric.ball (0 : Space d) r,
      (Δ φ) x = -dirichletEig 1 (Metric.ball (0 : Space d) r) * φ x) ∧
    ∫ x, φ x ^ 2 = 1

end PinnedPart

/-! ## Local spin states on `ℤ^d` and translation-averaged limits (Section 1.2) -/

section SpinStatesPart

open scoped BigOperators InnerProductSpace ComplexOrder
open Filter

variable {d : ℕ}

end SpinStatesPart

end HubbardCoexistence
