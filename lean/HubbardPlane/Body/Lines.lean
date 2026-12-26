-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Body.LinesBound

/-! # Pairs of points on a line (Appendix F) -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body

/-- **Proposition A.3**, summed over all lines in both directions, for one label `ω`. The functions `g` and `N` are arbitrary, but at the ends of
a dropped bond that is not in `free*` the function `g` vanishes or the end is marked. The leading constant is one. -/
theorem prop_A_3 : ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C →
    ∀ (L : ℕ) [NeZero L] (n₀ s₀ b l : ℕ) (κ w β₁ : ℝ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (g : T2 L → ℂ)
      (N : T2 L → T2 L → ℂ),
      1 ≤ b → 1 / δ ^ 3 ≤ n₀ → 5 ≤ l → 0 < κ → κ ≤ δ ^ 2 → (l : ℝ) / δ ^ 4 ≤ s₀ → 2 ^ (n₀ + 3) * s₀ ≤ L → 1 / δ ^ 3 ≤ w * l → 0 < w → 0 < β₁ →
      1 ≤ δ * β₁ * s₀ →
      (∀ a x, DropB κ l v Y ω a x → ¬StarB b l v Y ω a x →
        (g x = 0 ∨ Marked b κ l v Y ω x) ∧ (g (x + ee a) = 0 ∨ Marked b κ l v Y ω (x + ee a))) →
      torQbar δ n₀ s₀ (cbar l v ω) (fun x i => cbar l v ω x i * g x) ≤
        (1 + C * δ) * (freeStarE b l v Y ω g + alpha0 * jumpSum κ l v Y ω g N) +
          C * δ * (w * weakSum κ l v Y ω g + β₁ * markSum b κ l v Y ω g) + C / δ ^ 2 * noiseSum b κ l s₀ v Y ω N :=
  lines_bound

end HubbardPlane
