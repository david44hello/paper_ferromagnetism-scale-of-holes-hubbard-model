-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.Pinned
public import HubbardCoexistence.Phys.Boxes
public import HubbardCoexistence.Phys.Exclusion

/-! # One vacancy in an open cube: definitions for Section 7 -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace

/-- The centred cube `{x | |x_j| ≤ k}`. -/
def ctrCube (d k : ℕ) : Finset (Fin d → ℤ) := latBox (fun _ => -(k : ℤ)) fun _ => 2 * k + 1

/-- Vacancy probability at a site. -/
def vacProb {V : Type*} [Fintype V] [DecidableEq V] {H : Type*} [NormedAddCommGroup H]
    (x : V) (ψ : TJConf V → H) : ℝ := ∑ η, if η x = none then ‖ψ η‖ ^ 2 else 0

/-- Vacancy probability at a lattice point, zero outside the cube. -/
def cubeProb {d k : ℕ} {H : Type*} [NormedAddCommGroup H]
    (ψ : TJConf {x // x ∈ ctrCube d k} → H) (x : Fin d → ℤ) : ℝ :=
  if hx : x ∈ ctrCube d k then vacProb ⟨x, hx⟩ ψ else 0

/-- Singlet expectations summed over ordered pairs of distinct sites of the lattice ball of radius `ρ`. -/
def pairSinglets {d k : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ρ : ℝ)
    (ψ : TJConf {x // x ∈ ctrCube d k} → H) : ℝ :=
  ∑ p : {x // x ∈ ctrCube d k}, ∑ q : {x // x ∈ ctrCube d k},
    if p ≠ q ∧ p.1 ∈ latticeBall d ρ ∧ q.1 ∈ latticeBall d ρ then
      singletIn p q (fun _ => True) ψ else 0

/-- A normalized one-vacancy ensemble on the cube whose vacancy lies in the ball of radius `R r` up to
probability `δ`. -/
def IsDropletState {d k : ℕ} {H : Type*} [NormedAddCommGroup H] (R r δ : ℝ)
    (ψ : TJConf {x // x ∈ ctrCube d k} → H) : Prop :=
  SuppOn (fun η => (holes η).card = 1) ψ ∧ nsq ψ = 1 ∧
    ∑ x ∈ ctrCube d k \ latticeBall d (R * r), cubeProb ψ x ≤ δ

end HubbardCoexistence.Phys
