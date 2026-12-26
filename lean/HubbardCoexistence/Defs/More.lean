-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.All

/-! # Definitions that the compared statements do not use -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence

section Vectors

open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expectation `⟨ψ, A ψ⟩` of a self-adjoint operator. -/
def expect (A : Module.End ℂ (Fock ι)) (ψ : Fock ι) : ℝ := (⟪ψ, A ψ⟫_ℂ).re

/-- Unit vectors of `K` with the lowest expectation of `A`. -/
def IsGroundVector (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι)) (ψ : Fock ι) : Prop :=
  ψ ∈ K ∧ ‖ψ‖ = 1 ∧ expect A ψ = groundEnergy A K

end Vectors

section Pin

variable (d : Dim) (L : ℕ) [NeZero L] (U : ℝ)

/-- Ground vectors of the pinned one-hole problem, for the Hubbard or the projected `t-J` model. -/
def IsPinnedGround (m : Model) (r lam : ℝ) (ψ : Fock (Site d.toNat L × Fin 2)) : Prop :=
  match m with
  | .hubbard => IsGroundVector (hubbardOp (torusGraph d.toNat L) U + pinOp d L U r lam)
      (electronSector _ (torusSites d L - 1)) ψ
  | .tJ => IsGroundVector (tJOp (torusGraph d.toNat L) (exchangeJ U) + pinOp d L U r lam)
      (projectedSpace _ ⊓ electronSector _ (torusSites d L - 1)) ψ

end Pin

section Domains

open MeasureTheory

/-- The Faber--Krahn inequality: among bounded open sets of given volume the ball has the smallest
first Dirichlet eigenvalue. This is a classical theorem (G. Faber 1923, E. Krahn 1925 and 1926). It is proved in
`Phys/FaberKrahn.lean` and is not a hypothesis of any theorem in `Paper/`. -/
def FaberKrahn (d : ℕ) : Prop :=
  ∀ (Ω : Set (Space d)) (r : ℝ), IsOpen Ω → Bornology.IsBounded Ω → 0 < r →
    volume (Metric.ball (0 : Space d) r) = volume Ω →
    dirichletEig 1 (Metric.ball (0 : Space d) r) ≤ dirichletEig 1 Ω

end Domains

end HubbardCoexistence
