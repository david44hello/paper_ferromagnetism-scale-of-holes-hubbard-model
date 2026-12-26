-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! # Spins, directions and labels

All spin states live in the space of functions on `V → Fin 2`, for a finite set `V` of sites. The site of a hole carries
a dummy spin `0`. A spin number `j` is given by the natural number `k = 2 j`. -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Spin

open scoped BigOperators ComplexConjugate Matrix
open MeasureTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Spin configurations of the sites `V`. -/
abbrev Cfg (V : Type*) : Type _ := V → Fin 2

/-- Operators on the spin space. -/
abbrev Op (V : Type*) : Type _ := Matrix (Cfg V) (Cfg V) ℂ

/-- The Pauli matrices. -/
def sigma : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The matrix `m` acting on the spin at the site `x`. -/
def siteOp (x : V) (m : Matrix (Fin 2) (Fin 2) ℂ) : Op V :=
  Matrix.of fun σ τ => if ∀ y, y ≠ x → σ y = τ y then m (σ x) (τ x) else 0

/-- The component `a` of the total spin of the sites in `A`. -/
def spinA (A : Finset V) (a : Fin 3) : Op V := ∑ x ∈ A, siteOp x ((1 / 2 : ℂ) • sigma a)

/-- The square of the total spin of the sites in `A`. -/
def totSq (A : Finset V) : Op V := ∑ a, spinA A a * spinA A a

/-- The spectral projection of a Hermitian matrix for one eigenvalue. -/
def specProj {N : Type*} [Fintype N] [DecidableEq N] (M : Matrix N N ℂ) (lam : ℝ) : Matrix N N ℂ :=
  cfc (fun t : ℝ => if t = lam then (1 : ℝ) else 0) M

/-- The projection onto total spin `k / 2` of the sites in `A`. -/
def spinProj (A : Finset V) (k : ℕ) : Op V := specProj (totSq A) ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1))

/-- The exchange of two sites. -/
def swapCfg (p q : V) (τ : Cfg V) : Cfg V := τ ∘ Equiv.swap p q

/-- The expectation of the singlet projection of the sites `p ≠ q` in the vector `Ψ`. -/
def pairE (p q : V) (Ψ : Cfg V → ℂ) : ℝ := ∑ τ, ‖Ψ τ - Ψ (swapCfg p q τ)‖ ^ 2 / 4

/-- The singlet projection of the sites `p ≠ q`. -/
def pairOp (p q : V) : Op V :=
  Matrix.of fun σ τ => ((if σ = τ then 1 else 0) - (if σ = swapCfg p q τ then 1 else 0)) / 2

/-- The quadratic form of an operator. -/
def quad (M : Op V) (Ψ : Cfg V → ℂ) : ℝ := (star Ψ ⬝ᵥ M *ᵥ Ψ).re

/-- The squared norm. -/
def sqn (Ψ : Cfg V → ℂ) : ℝ := ∑ τ, ‖Ψ τ‖ ^ 2

/-! ### Directions -/

/-- Labels for directions: points of `ℂ²`. -/
abbrev Dir : Type := EuclideanSpace ℂ (Fin 2)

/-- The unit vector `z / ‖z‖` of a label, and `(1, 0)` for `z = 0`. -/
def dirVec (z : Dir) : Fin 2 → ℂ := if z = 0 then ![1, 0] else fun i => (‖z‖⁻¹ : ℝ) * z i

/-- The unit vector orthogonal to `χ`. -/
def perp (χ : Fin 2 → ℂ) : Fin 2 → ℂ := ![-conj (χ 1), conj (χ 0)]

/-- The point `n_χ` of the sphere. -/
def nvec (χ : Fin 2 → ℂ) (a : Fin 3) : ℝ := (star χ ⬝ᵥ sigma a *ᵥ χ).re

/-- The inner product, linear in the second variable. -/
def ip (χ χ' : Fin 2 → ℂ) : ℂ := star χ ⬝ᵥ χ'

/-- `t(χ, χ') = 1 - |⟨χ, χ'⟩|²`. -/
def angle (χ χ' : Fin 2 → ℂ) : ℝ := 1 - ‖ip χ χ'‖ ^ 2

/-- The uniform probability measure on the unit ball of `ℂ²`. Its image under `dirVec` is the invariant probability
measure on the unit vectors. -/
def dirMeasure : Measure Dir := (volume (Metric.ball (0 : Dir) 1))⁻¹ • volume.restrict (Metric.ball (0 : Dir) 1)

/-! ### Labels of a set of sites -/

/-- A label: a direction and a set of flipped sites. -/
abbrev Label (V : Type*) : Type _ := Dir × Finset V

instance : MeasurableSpace (Finset V) := ⊤

/-- The invariant measure for the direction, and the counting measure for the set of flipped sites. -/
def labelMeasure (V : Type*) [Fintype V] [DecidableEq V] : Measure (Label V) := dirMeasure.prod Measure.count

/-- The spin at the site `y` in the product vector with direction `χ` and flipped sites `B`. -/
def flipVec (χ : Fin 2 → ℂ) (B : Finset V) (y : V) : Fin 2 → ℂ := if y ∈ B then perp χ else χ

/-- The product vector `χ_B` on the sites `A`. It does not depend on the other spins. -/
def prodVec (A : Finset V) (χ : Fin 2 → ℂ) (B : Finset V) (τ : Cfg V) : ℂ := ∏ y ∈ A, flipVec χ B y (τ y)

/-- `b_{χ,B} = (2j+1)^{1/2} P_j χ_B` on the sites `A`, with `2 j = |A| - 2 |B|`. It is zero unless `B ⊆ A` and
`2 |B| ≤ |A|`. It does not depend on the spins outside of `A`. -/
def cellVec (A : Finset V) (p : Label V) : Cfg V → ℂ :=
  if p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card then
    ((Real.sqrt ((A.card - 2 * p.2.card : ℕ) + 1) : ℝ) : ℂ) •
      (spinProj A (A.card - 2 * p.2.card) *ᵥ prodVec A (dirVec p.1) p.2)
  else 0

/-- `∑ |⟨ρ, Ψ⟩|²`, where `ρ` is a vector on the sites `T` and the sum runs over the configurations of the other sites. -/
def partNorm (T : Finset V) (ρ Ψ : Cfg V → ℂ) : ℝ :=
  ∑ τ : Cfg V, if ∀ y ∈ T, τ y = 0 then
    ‖∑ σ : Cfg V, if ∀ y, y ∉ T → σ y = τ y then conj (ρ σ) * Ψ σ else 0‖ ^ 2 else 0

end HubbardDoping.Spin
