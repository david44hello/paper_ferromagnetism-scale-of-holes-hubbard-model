-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Line.Defs
public import HubbardDoping.Spin.Defs
public import HubbardTexture.Pair.Defs

/-! # The bounded form of Appendix A.4: scales, and the form on a line

`α = 0.653` and `θ = 0.347` with `α + θ = 1`. Vectors of `ℂ²` are functions `Fin 2 → ℂ`. -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open scoped ComplexConjugate
open HubbardDoping.Spin (ip)

/-- `α = 1 - θ = 0.653`. -/
def alpha0 : ℝ := 0.653

/-- The squared norm of a vector of `ℂ²`. -/
def sq2 (v : Fin 2 → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

/-- `⟨v, (α + θ P) v⟩` for the projection `P = |χ⟩⟨χ|` of a unit vector `χ`. -/
def formA (χ v : Fin 2 → ℂ) : ℝ := alpha0 * sq2 v + theta0 * ‖ip χ v‖ ^ 2

/-- The mean over the scales of Appendix A.4: `n₀` blocks `[2^i s₀, 2^{i+1} s₀)` with equal weights, and the uniform
distribution in every block. -/
def scaleAvg (n₀ s₀ : ℕ) (φ : ℕ → ℝ) : ℝ :=
  1 / (n₀ : ℝ) * ∑ i ∈ Finset.range n₀, 1 / ((2 : ℝ) ^ i * s₀) * ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), φ s

variable {L : ℕ} [NeZero L]

/-- `F = χ h` on a cycle. -/
def lineF (χ : ZMod L → Fin 2 → ℂ) (h : ZMod L → ℂ) (n : ZMod L) (i : Fin 2) : ℂ := χ n i * h n

/-- `𝒬_s[F] = (1 / 2 s²) ∑_n ⟨Δ_s F(n), (A(n) + A(n+s)) Δ_s F(n)⟩` on a cycle, with `A = α + θ |χ⟩⟨χ|`. -/
def lineQ (χ : ZMod L → Fin 2 → ℂ) (F : ZMod L → Fin 2 → ℂ) (s : ℕ) : ℝ :=
  1 / (2 * (s : ℝ) ^ 2) * ∑ n : ZMod L, (formA (χ n) (F (n + s) - F n) + formA (χ (n + s)) (F (n + s) - F n))

/-- `X[h] = ∑_n ⟨v(n), A(n) v(n)⟩` with `v(n) = F(n+1) - F(n)` and `F = χ h`. -/
def lineX (χ : ZMod L → Fin 2 → ℂ) (h : ZMod L → ℂ) : ℝ :=
  ∑ n : ZMod L, formA (χ n) (lineF χ h (n + 1) - lineF χ h n)

end HubbardTexture
