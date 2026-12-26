-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Droplet
public import HubbardCoexistence.Phys.FreeDomain
public import HubbardCoexistence.Phys.Plaquette
public import HubbardCoexistence.Phys.DropletState.Density
public import HubbardCoexistence.Phys.DropletState.Align

/-!
# Vacancy profile and spin alignment of a droplet (Section 7.3)

`DropletState/Mode` gives a positive comparison function that equals the mode on a slightly smaller ball.
Dividing the amplitude by it (`Jacobi`, `Divide`) leaves a transport cost `o(R⁻²)`. Moving the vacancy along
fixed translated walks through a small central cube (`Track`, `Loops`, `Transfer`, `Offsets`) then shows that
the quotient is nearly constant (`Density`) and nearly symmetric in the spins (`Align`). `Shell` bounds the
mass near the boundary.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators

/-- A one-vacancy ensemble with its vacancy in the ball and almost the kinetic energy of the ground mode has
the profile of the ground mode, and almost no singlets between sites of the ball. -/
theorem droplet_state (d : ℕ) (hd : 2 ≤ d) (r : ℝ) (hr : 0 < r) (φ : Space d → ℝ)
    (hφ : IsGroundMode r φ) (M : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧
      ∀ (n k : ℕ) (R : ℝ) (s : SignRule {x // x ∈ ctrCube d k})
        (ψ : TJConf {x // x ∈ ctrCube d k} → EuclideanSpace ℝ (Fin n)),
        R₀ ≤ R → (r + 1) * R ≤ k → (k : ℝ) ≤ M * R → IsDropletState R r δ ψ →
        R ^ 2 * (qf (tjHopMat s (regionGraph (ctrCube d k))) ψ + 2 * d) ≤
          dirichletEig 1 (Metric.ball (0 : Space d) r) + δ →
        ∑ x ∈ ctrCube d k, |cubeProb ψ x -
            φ (WithLp.toLp 2 fun j => (x j : ℝ) / R) ^ 2 / R ^ d| ≤ η ∧
          pairSinglets (R * r) ψ ≤ η * ((latticeBall d (R * r)).card : ℝ) ^ 2 := by
  obtain ⟨δ, R₀, h1, h2, h3⟩ := (Droplet.density_close (by omega) hr hφ hη).and
    (Droplet.align_small hd hr hφ hη)
  exact ⟨δ, R₀, h1, h2, fun n k R s ψ a b _ c e => h3 n k R s ψ a b c e⟩

end HubbardCoexistence.Phys
