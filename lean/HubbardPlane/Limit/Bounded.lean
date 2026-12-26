-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Limit.Defs
public import HubbardPlane.Limit.Identity
public import HubbardPlane.Limit.PairBound

/-! # Proposition A.5 -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardTexture (IsProj)
open scoped Matrix ComplexConjugate

/-- **Proposition A.5**, together with Lemma A.4. The operator `0 ≤ Γ ≤ 1_Ω P` is given as `Γ = ∑_i |F_i⟩⟨F_i|` with finitely many
functions `F_i` that vanish outside of the finite set `Ω` and are carried by the projections `P(x)` of rank one, and
`∑_i |⟨φ, F_i⟩|² ≤ ‖φ‖²` for all `φ`. -/
theorem prop_A_5 : ∀ n₀ : ℕ, 1 ≤ n₀ → ∀ ζ : ℝ, 0 < ζ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
      η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
      ∀ (δ : ℝ) (Ω : Finset Z2) (P : Z2 → Matrix (Fin 2) (Fin 2) ℂ) (N : ℕ) (F : Fin N → Z2 → Fin 2 → ℂ), 0 < δ → δ < 1 / 8 →
        (∀ x, IsProj (P x) ∧ (P x).trace = 1) → (∀ i x, x ∉ Ω → F i x = 0) → (∀ i x, P x *ᵥ F i x = F i x) →
        (∀ φ : Z2 → Fin 2 → ℂ, ∑ i, ‖∑ x ∈ Ω, star (φ x) ⬝ᵥ F i x‖ ^ 2 ≤ ∑ x ∈ Ω, sq2 (φ x)) →
        μ * ∑ i, ∑ x ∈ Ω, sq2 (F i x) - (1 + ζ) * L12 * μ ^ 2 * Ω.card ≤ ∑ i, latQbar δ n₀ s₀ P (F i) := by
  intro n₀ hn ζ hζ
  have hL : 0 < L12 := by unfold L12; positivity
  obtain ⟨η₀, hη₀, H⟩ := pair_lower n₀ hn (ζ * L12) (by positivity)
  refine ⟨η₀, hη₀, fun η hη hηη => ?_⟩
  obtain ⟨μ₀, hμ₀, H⟩ := H η hη hηη
  refine ⟨μ₀, hμ₀, fun μ s₀ hμ hμμ hs h1 h2 δ Ω P N F hδ hδ1 hP hF0 hF hΓ => ?_⟩
  obtain ⟨n, ψ, hψ, hψ0, hle⟩ := exists_frame δ n₀ s₀ μ Ω P F hF0 hF hΓ
  have hproj : ∀ x, IsProj (cutP Ω P x) ∧ (cutP Ω P x).trace.re ≤ 1 := by
    intro x
    by_cases hx : x ∈ Ω
    · rw [cutP_in P hx, (hP x).2]; exact ⟨(hP x).1, by simp⟩
    · rw [cutP_out P hx]; exact ⟨⟨by simp, by simp⟩, by simp⟩
  have hz : ∀ x ∉ Ω, (cutP Ω P x).trace.re = 0 := fun x hx => by simp [cutP_out P hx]
  have hV : ∑' x, (cutP Ω P x).trace.re = Ω.card := by
    rw [tsum_eq_sum hz, Finset.sum_congr rfl fun x hx => by rw [cutP_in P hx, (hP x).2, Complex.one_re]]
    simp
  have key := H μ s₀ hμ hμμ hs h1 h2 n (cutP Ω P) ψ hproj (summable_of_ne_finset_zero hz) hψ
  rw [hV] at key
  have h41 := lemma_A_4 hδ hδ1 n₀ s₀ Ω P hP ψ hψ0 hψ
  linarith

end HubbardPlane
