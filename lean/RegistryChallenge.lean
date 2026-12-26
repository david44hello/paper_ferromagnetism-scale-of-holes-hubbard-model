-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Light doping makes the strongly repulsive Hubbard model ferromagnetic on the scale of the holes

The compared statements of *Light Doping Makes the Strongly Repulsive Hubbard Model Ferromagnetic on the Scale of the Holes*
by Dave Goel (version 1). Theorems 1.1 and 1.2 concern exact ground states at infinite repulsion.
For finite `U` the statements also cover the iterated limit in Theorem 1.1 and near-ground
states of `H_{tJ}` in Theorem 1.2. The limiting point process is part of the conclusion.
The library proves Lemmas 2.1 and 2.2, Lemma 3.1(a)–(b), a finite-weight form of (c),
mean window hole counts, and existence of examples of scaling sequences.

This file imports Mathlib only. Nothing outside Lean's library is assumed.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence

/-! ## The model -/

section ModelPart

/-- Spatial dimension of the hypercubic lattice `Λ = (ℤ / Lℤ)^d`: `d = 2` (square) or `d = 3` (simple cubic). -/
inductive Dim where
  | d2
  | d3
  deriving DecidableEq, Repr

/-- Natural-number dimension `2` or `3`. -/
def Dim.toNat : Dim → ℕ
  | .d2 => 2
  | .d3 => 3

/-- Real-number dimension `2` or `3`. -/
def Dim.toReal : Dim → ℝ
  | .d2 => 2
  | .d3 => 3

/-- Which of the two Hamiltonians is considered: centered repulsive Hubbard or projected `t-J`. -/
inductive Model where
  | hubbard
  | tJ
  deriving DecidableEq, Repr

/-- Admissible even torus side length `L ≥ 4` (Section 1.1). -/
def IsEvenTorusSize (L : ℕ) : Prop :=
  4 ≤ L ∧ Even L

/-- Number of lattice sites `N = L^d` on the torus `Λ = (ℤ / Lℤ)^d`, for `L ≥ 1`. -/
def torusSites (d : Dim) (L : ℕ) : ℕ :=
  L ^ d.toNat

/-- Effective antiferromagnetic exchange coupling `J = 4 / U` in unit-hopping convention `t = 1`, for `U > 0`. -/
def exchangeJ (U : ℝ) : ℝ :=
  4 / U

/-- The length scale `R = J^{-1 / (d + 2)} = (4 / U)^{-1 / (d + 2)}`, for `U > 0`. -/
def polaronR (d : Dim) (U : ℝ) : ℝ :=
  (exchangeJ U) ^ (-(1 : ℝ) / (d.toReal + 2))

/-- Hole density `δ = h / N` on `Λ = (ℤ / Lℤ)^d`, for `L ≥ 1` and `h ≤ N`. -/
def holeDensity (d : Dim) (L h : ℕ) : ℝ :=
  (h : ℝ) / (torusSites d L : ℝ)

/-- Hubbard excess energy `X_h = E_h - E_0 - h (U / 2 - 2 d)`. -/
def excessX (d : Dim) (E_h E_0 U : ℝ) (h : ℕ) : ℝ :=
  E_h - E_0 - (h : ℝ) * (U / 2 - 2 * d.toReal)

/-- Projected `t-J` excess energy `Y_h = F_h - F_0 + 2 d h`. -/
def excessY (d : Dim) (F_h F_0 : ℝ) (h : ℕ) : ℝ :=
  F_h - F_0 + 2 * d.toReal * (h : ℝ)

end ModelPart

/-! ## Fermionic Fock space and the Hubbard and projected `t-J` Hamiltonians (Section 1.1) -/

section FockPart

open scoped BigOperators InnerProductSpace

section Fermions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fermionic Fock space over the orbitals `ι`, in the occupation-number basis: the basis vector
of `S : Finset ι` has exactly the orbitals in `S` occupied. -/
abbrev Fock (ι : Type*) [Fintype ι] : Type _ := EuclideanSpace ℂ (Finset ι)

/-- Exchange sign of two orbitals in a fixed enumeration of `ι`. -/
def orbSign (k i : ι) : ℝ :=
  if Fintype.equivFin ι k < Fintype.equivFin ι i then -1 else 1

/-- Jordan--Wigner sign `(-1)^{number of occupied orbitals of S before i}`. -/
def jwSign (i : ι) (S : Finset ι) : ℝ := ∏ k ∈ S, orbSign k i

/-- Annihilation operator `c_i`. -/
def annihilate (i : ι) : Module.End ℂ (Fock ι) where
  toFun ψ := WithLp.toLp 2 fun S => if i ∈ S then 0 else (jwSign i S : ℂ) * ψ (insert i S)
  map_add' ψ χ := by
    ext S
    by_cases h : i ∈ S <;> simp [h, mul_add]
  map_smul' z ψ := by
    ext S
    by_cases h : i ∈ S <;> simp [h, mul_left_comm]

/-- Creation operator `c_i†`, the adjoint of `c_i`. -/
def create (i : ι) : Module.End ℂ (Fock ι) := LinearMap.adjoint (annihilate i)

/-- Vectors with exactly `n` electrons. -/
def electronSector (ι : Type*) [Fintype ι] (n : ℕ) : Submodule ℂ (Fock ι) where
  carrier := {ψ | ∀ S : Finset ι, S.card ≠ n → ψ S = 0}
  add_mem' hψ hχ S hS := by simp [hψ S hS, hχ S hS]
  zero_mem' S _ := by simp
  smul_mem' z ψ hψ S hS := by simp [hψ S hS]

/-- The infimum of the real part of `⟨ψ, A ψ⟩` over unit vectors of `K`. For a self-adjoint `A`, like the
Hamiltonians below, `⟨ψ, A ψ⟩` is real, and this is the ground energy of `A` on the subspace `K`. By the
convention for `sInf ∅` the value is `0` when `K` is the zero space, which does not occur
in the theorems. -/
def groundEnergy (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι)) : ℝ :=
  sInf {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, A ψ⟫_ℂ).re}

end Fermions

section Lattice

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Electron number `n_x = ∑_σ c†_{xσ} c_{xσ}`. -/
def siteNumber (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ σ : Fin 2, create (x, σ) * annihilate (x, σ)

/-- Nearest-neighbour hopping with unit amplitude,
`V_hop = -∑_{⟨xy⟩,σ} (c†_{xσ} c_{yσ} + c†_{yσ} c_{xσ})`, written as a sum over ordered pairs. -/
def hoppingOp (G : SimpleGraph V) [DecidableRel G.Adj] : Module.End ℂ (Fock (V × Fin 2)) :=
  -∑ x : V, ∑ y : V, if G.Adj x y then
      ∑ σ : Fin 2, create (x, σ) * annihilate (y, σ) else 0

/-- Centered Hubbard Hamiltonian `H = V_hop + (U/2) ∑_x (n_x - 1)^2`, repulsive for `U > 0`. -/
def hubbardOp (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  hoppingOp G + ((U / 2 : ℝ) : ℂ) • ∑ x : V, (siteNumber x - 1) ^ 2

/-- The three Pauli matrices. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- Local spin component `S^a_x = ∑_{σ,τ} c†_{xσ} (σ^a_{στ} / 2) c_{xτ}`. It vanishes on empty and on
doubly occupied sites. -/
def spinOp (a : Fin 3) (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ σ : Fin 2, ∑ τ : Fin 2, (pauli a σ τ / 2) • (create (x, σ) * annihilate (x, τ))

/-- Projection onto single occupation of `x`, as the polynomial `n_x (2 - n_x)`. -/
def singleOp (x : V) : Module.End ℂ (Fock (V × Fin 2)) := siteNumber x * (2 - siteNumber x)

/-- Singlet projection `P_{xy}` of two distinct sites: zero unless both are singly occupied, and
`1/4 - S_x · S_y` there. -/
def singletOp (x y : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  (1 / 4 : ℂ) • (singleOp x * singleOp y) - ∑ a : Fin 3, spinOp a x * spinOp a y

/-- An occupation set without doubly occupied sites. -/
def NoDouble (S : Finset (V × Fin 2)) : Prop := ∀ x : V, ¬((x, 0) ∈ S ∧ (x, 1) ∈ S)

instance : DecidablePred (NoDouble (V := V)) := fun S => by unfold NoDouble; infer_instance

/-- The projected space without double occupation. -/
def projectedSpace (V : Type*) [Fintype V] [DecidableEq V] :
    Submodule ℂ (Fock (V × Fin 2)) where
  carrier := {ψ | ∀ S : Finset (V × Fin 2), ¬NoDouble S → ψ S = 0}
  add_mem' hψ hχ S hS := by simp [hψ S hS, hχ S hS]
  zero_mem' S _ := by simp
  smul_mem' z ψ hψ S hS := by simp [hψ S hS]

/-- The projection `Π` onto `projectedSpace`. -/
def projectionOp (V : Type*) [Fintype V] [DecidableEq V] :
    Module.End ℂ (Fock (V × Fin 2)) where
  toFun ψ := WithLp.toLp 2 fun S => if NoDouble S then ψ S else 0
  map_add' ψ χ := by
    ext S
    by_cases h : NoDouble S <;> simp [h]
  map_smul' z ψ := by
    ext S
    by_cases h : NoDouble S <;> simp [h]

/-- Projected `t-J` Hamiltonian `H_{tJ} = Π V_hop Π - J ∑_{⟨xy⟩} P_{xy}`. The sum over unoriented
bonds is written as half the sum over ordered pairs. -/
def tJOp (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) : Module.End ℂ (Fock (V × Fin 2)) :=
  projectionOp V * hoppingOp G * projectionOp V -
    ((J / 2 : ℝ) : ℂ) • ∑ x : V, ∑ y : V, if G.Adj x y then singletOp x y else 0

/-- Hubbard ground energy with `n` electrons on the finite graph `G`, for `n ≤ 2 |V|`. -/
def hubbardEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (n : ℕ) : ℝ :=
  groundEnergy (hubbardOp G U) (electronSector (V × Fin 2) n)

/-- Projected `t-J` ground energy with `n` electrons on the finite graph `G`, for `n ≤ |V|`. -/
def tJEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) (n : ℕ) : ℝ :=
  groundEnergy (tJOp G J) (projectedSpace V ⊓ electronSector (V × Fin 2) n)

end Lattice

section Torus

/-- Sites of the periodic lattice `(ℤ / Lℤ)^d`, for `L ≥ 1`. -/
abbrev Site (d L : ℕ) : Type := Fin d → ZMod L

/-- Nearest-neighbour graph of `(ℤ / Lℤ)^d`. -/
def torusGraph (d L : ℕ) : SimpleGraph (Site d L) where
  Adj x y := x ≠ y ∧ ∃ j : Fin d, y = x + Pi.single j 1 ∨ x = y + Pi.single j 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hj => hj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (d L : ℕ) : DecidableRel (torusGraph d L).Adj := fun x y => by
  unfold torusGraph; infer_instance

variable (d : Dim) (L : ℕ) [NeZero L] (U : ℝ)

/-- Hubbard ground energy `E_h` at `N - h` electrons on `(ℤ / Lℤ)^d`, for `h ≤ N`. (For `h > N` the
truncated subtraction gives zero electrons.) -/
def torusE (h : ℕ) : ℝ := hubbardEnergy (torusGraph d.toNat L) U (torusSites d L - h)

/-- Projected `t-J` ground energy `F_h` at `h` holes and `J = 4 / U` on `(ℤ / Lℤ)^d`, for `U > 0` and `h ≤ N`. -/
def torusF (h : ℕ) : ℝ := tJEnergy (torusGraph d.toNat L) (exchangeJ U) (torusSites d L - h)

/-- `X_h = E_h - E_0 - h (U/2 - 2d)`. -/
def torusX (h : ℕ) : ℝ := excessX d (torusE d L U h) (torusE d L U 0) U h

/-- `Y_h = F_h - F_0 + 2 d h`. -/
def torusY (h : ℕ) : ℝ := excessY d (torusF d L U h) (torusF d L U 0) h

end Torus

end FockPart

/-! ## The exchange density (Section 1.1) -/

section ExchangePart

open scoped BigOperators

section Exchange

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sum of the singlet projections over the unoriented bonds of `G`. -/
def exchangeOp (G : SimpleGraph V) [DecidableRel G.Adj] : Module.End ℂ (Fock (V × Fin 2)) :=
  ((1 / 2 : ℝ) : ℂ) • ∑ x : V, ∑ y : V, if G.Adj x y then singletOp x y else 0

/-- `A(G)`: the maximum of the exchange sum over unit vectors with one electron on every site, written
as minus the ground energy of its negative. -/
def undopedMax (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  -groundEnergy (-exchangeOp G)
    (projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V))

end Exchange

/-- The exchange density on even tori. The library proves that this limit superior is a positive limit for both dimensions. -/
def exchangeDensity (d : ℕ) : ℝ :=
  Filter.limsup (fun n : ℕ => undopedMax (torusGraph d (2 * n + 4)) / ((2 * n + 4 : ℕ) : ℝ) ^ d)
    Filter.atTop

end ExchangePart

/-! ## Ground states -/

section StatesPart

open scoped BigOperators InnerProductSpace

section Vectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expectation `tr (A ρ)` of a self-adjoint operator in the state with density operator `ρ`. -/
def stateExpect (A ρ : Module.End ℂ (Fock ι)) : ℝ := (LinearMap.trace ℂ (Fock ι) (A * ρ)).re

/-- Ground states of a self-adjoint operator `A` on `K`, pure or mixed: positive operators `ρ` of trace one that are carried by
`K` and have the lowest expectation of `A`. -/
def IsGroundState (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι))
    (ρ : Module.End ℂ (Fock ι)) : Prop :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Fock ι) ρ = 1 ∧ LinearMap.range ρ ≤ K ∧
    stateExpect A ρ = groundEnergy A K

end Vectors

end StatesPart
end HubbardCoexistence

namespace HubbardDoping

/-- The volume of the unit ball in dimension `d`. -/
def Weyl.ballVol (d : ℕ) : ℝ := (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

end HubbardDoping

namespace HubbardTexture

/-- Momentum space `ℝ^d`. -/
abbrev Mom (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

end HubbardTexture

namespace HubbardPlane

open MeasureTheory
open HubbardTexture (Mom)

/-- The measure `dp / (2π)^d` on `ℝ^d`. -/
def momMeasure (d : ℕ) : Measure (Mom d) := ENNReal.ofReal ((2 * Real.pi) ^ d)⁻¹ • volume

end HubbardPlane

namespace HubbardFerro

open Filter Topology MeasureTheory HubbardCoexistence HubbardDoping
open HubbardTexture (Mom)
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal

/-! ## The Hubbard and projected `t-J` models (Section 1.1) -/

section Models

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Double-occupancy projection `n_{x↑} n_{x↓}` at site `x`. -/
def doubleOp (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  (create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2))) *
    (create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2)))

/-- The Hubbard Hamiltonian `H = -∑_{⟨x,y⟩,σ} (c*_{xσ} c_{yσ} + c*_{yσ} c_{xσ}) + U ∑_x n_{x↑} n_{x↓}`
of Section 1.1. On a fixed electron-number sector it differs from the centered Hamiltonian
`HubbardCoexistence.hubbardOp` by an additive constant, so both have the exact same ground states. -/
def hubbardModelOp (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  hoppingOp G + (U : ℂ) • ∑ x : V, doubleOp x

/-- Ground states, pure or mixed, of the Hubbard Hamiltonian `H` on `(ℤ / Lℤ)^d` with `N - h` electrons. -/
def IsHubbardGround (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  IsGroundState (hubbardModelOp (torusGraph d.toNat L) U)
    (electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ρ

/-- Ground states, pure or mixed, of the projected `t-J` Hamiltonian `H_{tJ}` (`J = 4/U`) with `N - h` electrons. -/
def IsTJGround (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  IsGroundState (tJOp (torusGraph d.toNat L) (exchangeJ U))
    (projectedSpace (Site d.toNat L) ⊓ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ρ

/-- Ground states, pure or mixed, of the infinite-repulsion projected model (`U = ∞`, `J = 0`) with `N - h` electrons. -/
def IsInfUGround (d : Dim) (L : ℕ) [NeZero L] (h : ℕ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  IsGroundState (tJOp (torusGraph d.toNat L) 0)
    (projectedSpace (Site d.toNat L) ⊓ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ρ

/-- States, pure or mixed, of the projected model with `h` holes (`N - h` electrons) whose `H_{tJ}` energy
exceeds the ground energy `F_h` by at most `η`. -/
def IsNearTJGround (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ) (η : ℝ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Fock (Site d.toNat L × Fin 2)) ρ = 1 ∧
    LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) ∧
    stateExpect (tJOp (torusGraph d.toNat L) (exchangeJ U)) ρ ≤ torusF d L U h + η

/-- States, pure or mixed, of the projected model with `h` holes whose `U = ∞` kinetic energy
exceeds the ground energy at `J = 0` by at most `η`. -/
def IsNearInfUGround (d : Dim) (L : ℕ) [NeZero L] (h : ℕ) (η : ℝ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Fock (Site d.toNat L × Fin 2)) ρ = 1 ∧
    LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) ∧
    stateExpect (tJOp (torusGraph d.toNat L) 0) ρ ≤
      tJEnergy (torusGraph d.toNat L) 0 (torusSites d L - h) + η

end Models

/-! ## Continuum Fermi constants (Sections 1.1 and 1.3) -/

section Constants

/-- Volume `τ_d` of the unit ball in `ℝ^d`: `τ_2 = π`, `τ_3 = 4π / 3`. -/
def unitBallVol : Dim → ℝ
  | .d2 => Real.pi
  | .d3 => 4 * Real.pi / 3

/-- The semiclassical constant `L_{1,d} = (1 / (1 + d/2)) * τ_d / (2π)^d`. -/
def fermiL1 (d : Dim) : ℝ :=
  (1 + d.toReal / 2)⁻¹ * (unitBallVol d / (2 * Real.pi) ^ d.toNat)

/-- Density `ϱ(m) = (τ_d / (2π)^d) m^{d/2}` of spinless fermions with Fermi energy `m ≥ 0` in `ℝ^d`. -/
def fermiDensity (d : Dim) (m : ℝ) : ℝ :=
  (unitBallVol d / (2 * Real.pi) ^ d.toNat) * m ^ (d.toReal / 2)

/-- The constant `κ_d > 0` satisfying `L_{1,d} κ_d^{1 + d/2} = a`. -/
def kappaConst (d : Dim) : ℝ :=
  (exchangeDensity d.toNat / fermiL1 d) ^ (2 / (d.toReal + 2))

/-- The critical scaled hole density `ρ_* = ϱ(κ_d)`. -/
def rhoStarConst (d : Dim) : ℝ :=
  fermiDensity d (kappaConst d)

/-- Ferromagnetic volume fraction `p = min(1, c / ρ_*)` for `c > 0`. -/
def ferroFrac (d : Dim) (c : ℝ) : ℝ :=
  min 1 (c / rhoStarConst d)

/-- Scaled Fermi energy `m_c` for `c > 0`: `κ_d` if `c ≤ ρ_*`, and the solution of `ϱ(m_c) = c` if `c ≥ ρ_*`. -/
def fermiEnergy (d : Dim) (c : ℝ) : ℝ :=
  if c ≤ rhoStarConst d then kappaConst d
  else (c * (2 * Real.pi) ^ d.toNat / unitBallVol d) ^ (2 / d.toReal)

/-- Scaled Fermi energy `m_∞` for `c = ∞` or `U = ∞`, satisfying `ϱ(m_∞) = 1`. -/
def fermiEnergyInf (d : Dim) : ℝ :=
  ((2 * Real.pi) ^ d.toNat / unitBallVol d) ^ (2 / d.toReal)

end Constants

/-! ## Torus geometry, spin correlations, boxes, and empty-site operators (Sections 1.1–1.3) -/

section GeometryAndOps

/-- Symmetric integer representative of `a : ZMod L` in `(-L/2, L/2]`. -/
def torusCoord {L : ℕ} (a : ZMod L) : ℤ :=
  if 2 * a.val ≤ L then (a.val : ℤ) else (a.val : ℤ) - (L : ℤ)

/-- Euclidean distance `|y|` of `y` from `0` on the torus `(ℤ / Lℤ)^d`. -/
def torusDist {d L : ℕ} (y : Site d L) : ℝ :=
  Real.sqrt (∑ j : Fin d, ((min (y j).val (L - (y j).val) : ℕ) : ℝ) ^ 2)

/-- Spin inner product operator `S_x · S_y = ∑_{a=1}^3 S^a_x S^a_y`. -/
def spinDotOp {V : Type*} [Fintype V] [DecidableEq V] (x y : V) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ a : Fin 3, spinOp a x * spinOp a y

/-- Translation-averaged spin correlation `(1 / N) ∑_{x ∈ Λ} ⟨S_x · S_{x + y}⟩`. -/
def avgSpinDot {d : Dim} {L : ℕ} [NeZero L]
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) (y : Site d.toNat L) : ℝ :=
  ((torusSites d L : ℝ))⁻¹ * ∑ x : Site d.toNat L, stateExpect (spinDotOp x (x + y)) ρ

/-- The window box `W_ℓ(x)` of side `ℓ R` around `x` on `(ℤ / Lℤ)^d`. -/
def windowBox (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (x : Site d.toNat L) :
    Finset (Site d.toNat L) :=
  Finset.univ.filter fun y => ∀ j : Fin d.toNat, |(torusCoord (y j - x j) : ℝ)| ≤ ℓ * R / 2

/-- Coordinatewise lift of a torus subset `S ⊆ (ℤ / Lℤ)^d` around `center` into `ℤ^d`
using shortest representatives `torusCoord (y j - center j) ∈ (-L/2, L/2]`. -/
def liftTorusBox (d : Dim) (L : ℕ) [NeZero L] (center : Site d.toNat L)
    (S : Finset (Site d.toNat L)) : Finset (Fin d.toNat → ℤ) :=
  S.image fun y j => torusCoord (y j - center j)

/-- Component `a` of the total spin `S_W = ∑_{x ∈ W} S_x` of a box `W`. -/
def boxSpinComp {V : Type*} [Fintype V] [DecidableEq V] (W : Finset V) (a : Fin 3) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ x ∈ W, spinOp a x

/-- Squared total spin `S_W^2 = ∑_{a=1}^3 (S_W^a)^2` of a box `W`. -/
def boxSpinSq {V : Type*} [Fintype V] [DecidableEq V] (W : Finset V) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ a : Fin 3, boxSpinComp W a * boxSpinComp W a

/-- Projection `p_x` onto the event that site `x` is empty (no electron of either spin). -/
def emptyOp {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  (1 - create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2))) *
    (1 - create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2)))

/-- Projection `1_A` onto the event `A` that there is at least one empty site in `W`. -/
def hasHoleOp {V : Type*} [Fintype V] [DecidableEq V] (W : Finset V) :
    Module.End ℂ (Fock (V × Fin 2)) where
  toFun ψ := WithLp.toLp 2 fun S =>
    if ∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then ψ S else 0
  map_add' ψ χ := by
    ext S
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' z ψ := by
    ext S
    simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

/-- Number of empty sites `∑_{x ∈ W} p_x` in a box `W`. -/
def windowEmptyCount {V : Type*} [Fintype V] [DecidableEq V] (W : Finset V) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ x ∈ W, emptyOp x

/-- Translation-averaged normalized squared spin `E[⟨S_W^2⟩ / ((1/2)|W|)^2]` over uniform `x ∈ Λ`. -/
def avgBoxSpinNorm (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : ℝ :=
  ((torusSites d L : ℝ))⁻¹ * ∑ x : Site d.toNat L,
    stateExpect (boxSpinSq (windowBox d L R ℓ x)) ρ /
      ((1 / 2 : ℝ) * ((windowBox d L R ℓ x).card : ℝ)) ^ 2

/-- Translation-averaged `E[⟨1_A S_W^2⟩ / ((1/2)|W|)^2]` over uniform `x ∈ Λ`. -/
def avgEventASpinNorm (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : ℝ :=
  ((torusSites d L : ℝ))⁻¹ * ∑ x : Site d.toNat L,
    stateExpect (hasHoleOp (windowBox d L R ℓ x) * boxSpinSq (windowBox d L R ℓ x)) ρ /
      ((1 / 2 : ℝ) * ((windowBox d L R ℓ x).card : ℝ)) ^ 2

/-- Translation-averaged probability `E[⟨1_A⟩]` that `W_ℓ(x)` contains at least one empty site. -/
def avgEventAProb (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : ℝ :=
  ((torusSites d L : ℝ))⁻¹ * ∑ x : Site d.toNat L,
    stateExpect (hasHoleOp (windowBox d L R ℓ x)) ρ

/-- Translation-averaged mean number of empty sites in `W_ℓ(x)`. -/
def avgWindowEmptyCount (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : ℝ :=
  ((torusSites d L : ℝ))⁻¹ * ∑ x : Site d.toNat L,
    stateExpect (windowEmptyCount (windowBox d L R ℓ x)) ρ

end GeometryAndOps

/-! ## Finite point configurations and the determinantal point process of `1(-Δ < m)` (Section 1.3) -/

section PointProcess

/-- The closed cube `[-ℓ/2, ℓ/2]^d` in `ℝ^d`. -/
def Cube (d : ℕ) (ℓ : ℝ) : Type :=
  {y : Fin d → ℝ // ∀ j : Fin d, |y j| ≤ ℓ / 2}

instance (d : ℕ) (ℓ : ℝ) : TopologicalSpace (Cube d ℓ) :=
  inferInstanceAs (TopologicalSpace {y : Fin d → ℝ // ∀ j : Fin d, |y j| ≤ ℓ / 2})

instance (d : ℕ) (ℓ : ℝ) : MeasurableSpace (Cube d ℓ) :=
  Subtype.instMeasurableSpace

/-- Equivalence of `k`-tuples up to permutation of coordinates. -/
def symSetoid (X : Type*) (k : ℕ) : Setoid (Fin k → X) where
  r f g := ∃ σ : Equiv.Perm (Fin k), f ∘ σ = g
  iseqv :=
    { refl := fun f => ⟨Equiv.refl _, rfl⟩
      symm := fun ⟨σ, h⟩ => ⟨σ.symm, by rw [← h, Function.comp_assoc, Equiv.self_comp_symm]; rfl⟩
      trans := fun ⟨σ, h₁⟩ ⟨τ, h₂⟩ => ⟨τ.trans σ, by rw [← h₂, ← h₁]; rfl⟩ }

/-- Space of finite point configurations (finite counting measures) in `[-ℓ/2, ℓ/2]^d`,
equipped with the disjoint-union quotient topology (homeomorphic to the weak/vague topology
on finite counting measures on the compact cube). -/
abbrev PointConfig (d : ℕ) (ℓ : ℝ) : Type :=
  (k : ℕ) × Quotient (symSetoid (Cube d ℓ) k)

instance (d : ℕ) (ℓ : ℝ) : MeasurableSpace (PointConfig d ℓ) :=
  borel (PointConfig d ℓ)

instance (d : ℕ) (ℓ : ℝ) : BorelSpace (PointConfig d ℓ) := ⟨rfl⟩

/-- The empty point configuration in `[-ℓ/2, ℓ/2]^d`. -/
def emptyConfig (d : ℕ) (ℓ : ℝ) : PointConfig d ℓ :=
  ⟨0, Quotient.mk (symSetoid (Cube d ℓ) 0) Fin.elim0⟩

/-- The `n`-point factorial sum `∑_{i_1, ..., i_n distinct} φ(y_{i_1}, ..., y_{i_n})` on a point configuration. -/
def factorialSum {d n : ℕ} {ℓ : ℝ} (φ : (Fin n → Cube d ℓ) → ℂ) (ξ : PointConfig d ℓ) : ℂ :=
  Quotient.liftOn ξ.2 (fun x : Fin ξ.1 → Cube d ℓ => ∑ f : Fin n ↪ Fin ξ.1, φ (x ∘ f)) (by
    intro x y hxy
    rcases hxy with ⟨σ, hσ⟩
    let e : (Fin n ↪ Fin ξ.1) ≃ (Fin n ↪ Fin ξ.1) :=
      { toFun := fun f => f.trans σ.toEmbedding
        invFun := fun f => f.trans σ.symm.toEmbedding
        left_inv := fun f => by ext i; simp
        right_inv := fun f => by ext i; simp }
    refine (Equiv.sum_comp e (fun f => φ (x ∘ f))).symm.trans ?_
    refine Finset.sum_congr rfl fun f _ => ?_
    have hcomp : x ∘ ⇑(e f) = y ∘ ⇑f := by
      funext i
      exact congrFun hσ (f i)
    rw [hcomp])

/-- The integral kernel `F_∞(z) = ∫_{|p|^2 < m} e^{i p·z} dp / (2π)^d` of the Fermi projection
`1(-Δ < m)` in `L^2(ℝ^d)`. -/
def fermiKernel (d : Dim) (m : ℝ) (z : Fin d.toNat → ℝ) : ℂ :=
  ∫ p : Mom d.toNat,
    (if ‖p‖ ^ 2 < m then Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * z j : ℝ) : ℂ)) else 0)
    ∂(HubbardPlane.momMeasure d.toNat)

/-- The Lebesgue measure restricted to the cube `[-ℓ/2, ℓ/2]^d`, pulled back to `Cube d ℓ`. -/
def cubeMeasure (d : ℕ) (ℓ : ℝ) : Measure (Cube d ℓ) :=
  Measure.comap Subtype.val (volume : Measure (Fin d → ℝ))

/-- A probability measure `μ` on `PointConfig d ℓ` is the determinantal point process of the
projection `1(-Δ < m)` in `L^2(ℝ^d)` if for every `n ≥ 1` and every continuous
`φ : (Fin n → Cube d ℓ) → ℂ`, its `n`-point factorial moment equals
`∫ φ(y_1, ..., y_n) det(F_∞(y_a - y_b))_{a,b} dy_1 ⋯ dy_n`. -/
def IsDeterminantalProcess (d : Dim) (m ℓ : ℝ)
    (μ : ProbabilityMeasure (PointConfig d.toNat ℓ)) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (φ : (Fin n → Cube d.toNat ℓ) → ℂ), Continuous φ →
    Integrable (factorialSum φ) (μ : Measure (PointConfig d.toNat ℓ)) ∧
    ∫ ξ, factorialSum φ ξ ∂(μ : Measure (PointConfig d.toNat ℓ)) =
      ∫ y : Fin n → Cube d.toNat ℓ,
        φ y * (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)).det
        ∂(Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ)

/-- Mixture `(1 - p) δ_∅ + p μ` of the empty configuration and a point process `μ` for `0 ≤ p ≤ 1`. -/
def mixEmpty {d : ℕ} {ℓ : ℝ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : ProbabilityMeasure (PointConfig d ℓ)) : ProbabilityMeasure (PointConfig d ℓ) :=
  ⟨ENNReal.ofReal (1 - p) • Measure.dirac (emptyConfig d ℓ) +
      ENNReal.ofReal p • (μ : Measure (PointConfig d ℓ)), by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hp0]
    norm_num⟩

/-- Probability of occupation basis configuration `S` in a density operator `ρ`. -/
def basisProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Module.End ℂ (Fock ι)) (S : Finset ι) : ℝ :=
  (⟪EuclideanSpace.single S (1 : ℂ), ρ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ).re

/-- Probability that the exact set of empty sites (hole positions) equals `X` in state `ρ`. -/
def holeSetProb {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : Module.End ℂ (Fock (V × Fin 2))) (X : Finset V) : ℝ :=
  ∑ S : Finset (V × Fin 2),
    if (Finset.univ.filter fun y : V => (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S) = X
    then basisProb ρ S else 0

lemma basisProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Module.End ℂ (Fock ι)} (hpos : ρ.IsPositive) (S : Finset ι) :
    0 ≤ basisProb ρ S := by
  unfold basisProb
  exact hpos.re_inner_nonneg_right (EuclideanSpace.single S (1 : ℂ))

lemma sum_basisProb_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Module.End ℂ (Fock ι)} (htr : LinearMap.trace ℂ (Fock ι) ρ = 1) :
    ∑ S : Finset ι, basisProb ρ S = 1 := by
  let b := (EuclideanSpace.basisFun (Finset ι) ℂ).toBasis
  have htr' := LinearMap.trace_eq_matrix_trace ℂ b ρ
  rw [htr, Matrix.trace] at htr'
  have hdiag : ∀ S : Finset ι, Matrix.diag (LinearMap.toMatrix b b ρ) S =
      ⟪EuclideanSpace.single S (1 : ℂ), ρ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ := fun S => by
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
  simp_rw [hdiag] at htr'
  have hre := congrArg Complex.re htr'.symm
  rw [Complex.re_sum, Complex.one_re] at hre
  exact hre

/-- Empty sites in `W_ℓ(x)` for an occupation set `S`. -/
def windowEmptySites (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (x : Site d.toNat L)
    (S : Finset (Site d.toNat L × Fin 2)) : Finset (Site d.toNat L) :=
  (windowBox d L R ℓ x).filter fun y => (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S

/-- Rescaled point configuration of the empty sites in `W_ℓ(x)`, relative to `x` and divided by `R`. -/
def windowHoleConfig (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (hR : 0 < R) (x : Site d.toNat L)
    (S : Finset (Site d.toNat L × Fin 2)) : PointConfig d.toNat ℓ :=
  let H := windowEmptySites d L R ℓ x S
  let e := H.equivFin.symm
  ⟨H.card, Quotient.mk (symSetoid (Cube d.toNat ℓ) H.card) fun i =>
    ⟨fun j => (torusCoord ((e i).1 j - x j) : ℝ) / R, fun j => by
      have hy : (e i).1 ∈ windowBox d L R ℓ x := (Finset.mem_filter.mp (e i).2).1
      have hbd := (Finset.mem_filter.mp hy).2 j
      rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
      linarith⟩⟩

lemma finset_sum_measure_univ {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) : (∑ i ∈ s, μ i) Set.univ = ∑ i ∈ s, μ i Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Measure.add_apply, ih]

/-- Law of the rescaled hole positions in `W_ℓ(x)` (relative to `x` and divided by `R`)
for a uniformly distributed center `x ∈ Λ` and quantum state `ρ`. -/
def holeProcessLaw (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (hR : 0 < R)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1) :
    ProbabilityMeasure (PointConfig d.toNat ℓ) :=
  ⟨∑ x : Site d.toNat L, ∑ S : Finset (Site d.toNat L × Fin 2),
      ENNReal.ofReal (basisProb ρ S / (torusSites d L : ℝ)) •
        Measure.dirac (windowHoleConfig d L R ℓ hR x S), by
    constructor
    rw [finset_sum_measure_univ]
    simp_rw [finset_sum_measure_univ, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
    have hN : (0 : ℝ) < (torusSites d L : ℝ) := by
      unfold torusSites; push_cast; exact pow_pos hLpos _
    have hinner :
        ∑ S : Finset (Site d.toNat L × Fin 2),
          ENNReal.ofReal (basisProb ρ S / (torusSites d L : ℝ)) =
        ENNReal.ofReal (((torusSites d L : ℝ))⁻¹) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => div_nonneg (basisProb_nonneg hpos S) hN.le)]
      rw [← Finset.sum_div, sum_basisProb_eq_one htr, one_div]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hinner]
    have hcard : (Fintype.card (Site d.toNat L) : ℝ) = (torusSites d L : ℝ) := by
      have hnat : Fintype.card (Site d.toNat L) = torusSites d L := by
        unfold Site torusSites
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      exact_mod_cast hnat
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hcard,
      mul_inv_cancel₀ hN.ne', ENNReal.ofReal_one]⟩

end PointProcess

/-! ## The compared theorems -/

section Theorems

/-- **Theorem 1.1 (finite `U > 0`, `c ∈ [ρ_*, ∞]`).** Along even tori `L ≥ 4` with `1 ≤ h ≤ N`, `δ = h / N → 0`,
`L δ^{1/d} → ∞`, and `(U / 4)^{d/(d+2)} δ = δ R^d → c ∈ [ρ_*, ∞]`, for ground states of the Hubbard
model `H` with `N - h` electrons and every `ℓ > 0`, the translation-averaged spin correlation
`(1/N) ∑_x ⟨S_x · S_{x+y}⟩` converges to `1/4` uniformly for all `0 < |y| ≤ ℓ δ^{-1/d}`. -/
theorem theorem_1_1_finiteU (d : Dim)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (U : ℕ → ℝ) (hU : ∀ n, 0 < U n) (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (hground : ∀ n, IsHubbardGround d (L n) (U n) (h n) (ρ n))
    (hδ : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 0))
    (hLδ : Tendsto (fun n => (L n : ℝ) * (holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal)) atTop atTop)
    (hc_lim : (∃ c : ℝ, rhoStarConst d ≤ c ∧
      Tendsto (fun n => holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) atTop (𝓝 c)) ∨
      Tendsto (fun n => holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) atTop atTop)
    (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ y : Site d.toNat (L n), 0 < torusDist y →
        torusDist y ≤ ℓ * (holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal) →
        |(1 / 4 : ℝ) - avgSpinDot (ρ n) y| ≤ ε := by
  sorry

/-- **Theorem 1.1 (`U = ∞`).** Along even tori `L ≥ 4` with `1 ≤ h ≤ N`, `δ = h / N → 0` and
`L δ^{1/d} → ∞`, ground states of the projected model at `J = 0` satisfy the same uniform
spin correlation limit for every `ℓ > 0`. -/
theorem theorem_1_1_infU (d : Dim)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (hground : ∀ n, IsInfUGround d (L n) (h n) (ρ n))
    (hδ : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 0))
    (hLδ : Tendsto (fun n => (L n : ℝ) * (holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal)) atTop atTop)
    (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ y : Site d.toNat (L n), 0 < torusDist y →
        torusDist y ≤ ℓ * (holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal) →
        |(1 / 4 : ℝ) - avgSpinDot (ρ n) y| ≤ ε := by
  sorry

/-- **Remark after Theorem 1.1 (thermodynamic limit first).** For every `ℓ > 0` and `ζ > 0` there is
`δ₀ > 0` such that at every hole density `0 < δ ≤ δ₀` and every finite `U ≥ 4 (1 + ζ) (ρ_* / δ)^{(d+2)/d}`,
there exist a density-tolerance radius `r > 0` and `L₀` such that on all even tori `L ≥ 4`, `L ≥ L₀` with `h ≤ N` and
`|h / N - δ| ≤ r δ`, every Hubbard ground state has `(1/N) ∑_x ⟨S_x · S_{x+y}⟩ ≥ 1/4 - ζ` for all
`0 < |y| ≤ ℓ δ^{-1/d}`. -/
theorem theorem_1_1_iterated (d : Dim) (ℓ ζ : ℝ) (hℓ : 0 < ℓ) (hζ : 0 < ζ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ U : ℝ, 0 < δ → δ ≤ δ₀ →
      4 * (1 + ζ) * (rhoStarConst d / δ) ^ ((d.toReal + 2) / d.toReal) ≤ U →
      ∃ (r : ℝ) (L₀ : ℕ), 0 < r ∧ ∀ (L : ℕ) [NeZero L] (h : ℕ)
        (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
        IsEvenTorusSize L → L₀ ≤ L → h ≤ torusSites d L →
        |holeDensity d L h - δ| ≤ r * δ →
        IsHubbardGround d L U h ρ →
        ∀ y : Site d.toNat L, 0 < torusDist y →
          torusDist y ≤ ℓ * δ ^ (-(1 : ℝ) / d.toReal) →
          (1 / 4 : ℝ) - ζ ≤ avgSpinDot ρ y := by
  sorry

/-- **Theorem 1.2 (`0 < c < ∞`, parts (i) and (ii) for `H` and for `H_{tJ}` / near-ground states of `H_{tJ}`).**
For every `ℓ > 0`, along even tori `L ≥ 4` with `1 ≤ h ≤ N`, `U > 0`, `R → ∞`, `L / R → ∞`,
`h R^d / N → c`, take ground states of `H` or projected states with `h` holes and energy at most
`F_h + η`, `η / (NJ) → 0`. For exact projected ground states one can take `η = 0`. The probability laws
use positivity and trace one of the states, positive `R` and `0 ≤ p ≤ 1`.
Exactly one law `μ_dpp` is determinantal for `1(-Δ < m_c)` on `[-ℓ/2, ℓ/2]^d` and satisfies
(i) the rescaled hole positions in `W_ℓ(x)` converge in law to `(1 - p) δ_∅ + p μ_dpp`;
(ii) `liminf E⟨S_W^2⟩ (|W|/2)^{-2} ≥ p` and `E⟨1_A S_W^2⟩ (|W|/2)^{-2} - E⟨1_A⟩ → 0`. -/
theorem theorem_1_2 (d : Dim) (c : ℝ) (hc : 0 < c)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (U : ℕ → ℝ) (hU : ∀ n, 0 < U n) (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (η : ℕ → ℝ) (hη : Tendsto (fun n => η n / ((torusSites d (L n) : ℝ) * exchangeJ (U n))) atTop (𝓝 0))
    (hstate : (∀ n, IsHubbardGround d (L n) (U n) (h n) (ρ n)) ∨
      (∀ n, IsNearTJGround d (L n) (U n) (h n) (η n) (ρ n)))
    (hR : Tendsto (fun n => polaronR d (U n)) atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / polaronR d (U n)) atTop atTop)
    (hc_lim : Tendsto (fun n => holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) atTop (𝓝 c))
    (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hp0 : 0 ≤ ferroFrac d c) (hp1 : ferroFrac d c ≤ 1)
    (hpos : ∀ n, (ρ n).IsPositive) (htr : ∀ n, LinearMap.trace ℂ _ (ρ n) = 1)
    (hRpos : ∀ n, 0 < polaronR d (U n)) :
    ∃! μ_dpp : ProbabilityMeasure (PointConfig d.toNat ℓ),
      IsDeterminantalProcess d (fermiEnergy d c) ℓ μ_dpp ∧
      Tendsto (fun n => holeProcessLaw d (L n) (polaronR d (U n)) ℓ (hRpos n) (ρ n) (hpos n) (htr n))
        atTop (𝓝 (mixEmpty (ferroFrac d c) hp0 hp1 μ_dpp)) ∧
      ferroFrac d c ≤ Filter.liminf (fun n => avgBoxSpinNorm d (L n) (polaronR d (U n)) ℓ (ρ n)) atTop ∧
      Tendsto (fun n => avgEventASpinNorm d (L n) (polaronR d (U n)) ℓ (ρ n) -
        avgEventAProb d (L n) (polaronR d (U n)) ℓ (ρ n)) atTop (𝓝 0) := by
  sorry

/-- **Theorem 1.2 (infinite scaled density).** For every `ℓ > 0`, along even tori `L ≥ 4` with
`1 ≤ h ≤ N`, `δ → 0` and `L δ^{1/d} → ∞`, take exact ground states at `U = ∞` or, for finite
`U > 0` with `δ R^d → ∞`, ground states of `H` or projected states of energy at most
`F_h + o(δ^{1+2/d} N)`. The law uses positive trace-one states and positive `R' = δ^{-1/d}`.
The same conclusions hold with this `R'` in place of `R`, `p = 1`, and `ϱ(m_∞) = 1`. -/
theorem theorem_1_2_inf (d : Dim)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (hregime : (∀ n, IsInfUGround d (L n) (h n) (ρ n)) ∨
      ∃ (U : ℕ → ℝ) (η : ℕ → ℝ), (∀ n, 0 < U n) ∧
        Tendsto (fun n => holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) atTop atTop ∧
        Tendsto (fun n => η n / ((holeDensity d (L n) (h n)) ^ (1 + 2 / d.toReal) * (torusSites d (L n) : ℝ))) atTop (𝓝 0) ∧
        ((∀ n, IsHubbardGround d (L n) (U n) (h n) (ρ n)) ∨
          (∀ n, IsNearTJGround d (L n) (U n) (h n) (η n) (ρ n))))
    (hδ : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 0))
    (hLδ : Tendsto (fun n => (L n : ℝ) * (holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal)) atTop atTop)
    (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hpos : ∀ n, (ρ n).IsPositive) (htr : ∀ n, LinearMap.trace ℂ _ (ρ n) = 1)
    (hR'pos : ∀ n, 0 < (holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) :
    ∃! μ_dpp : ProbabilityMeasure (PointConfig d.toNat ℓ),
      IsDeterminantalProcess d (fermiEnergyInf d) ℓ μ_dpp ∧
      Tendsto (fun n => holeProcessLaw d (L n) ((holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) ℓ
          (hR'pos n) (ρ n) (hpos n) (htr n)) atTop (𝓝 μ_dpp) ∧
      (1 : ℝ) ≤ Filter.liminf (fun n => avgBoxSpinNorm d (L n)
          ((holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) ℓ (ρ n)) atTop ∧
      Tendsto (fun n => avgEventASpinNorm d (L n) ((holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) ℓ (ρ n) -
        avgEventAProb d (L n) ((holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) ℓ (ρ n)) atTop (𝓝 0) := by
  sorry

end Theorems

end HubbardFerro
