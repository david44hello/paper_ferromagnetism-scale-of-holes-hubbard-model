-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Limit.Defs
public import HubbardTexture.Texture.Defs
public import HubbardTexture.Limit.PairBound
public import HubbardTexture.Limit.Identity
public import HubbardTexture.Limit.Frames

/-! # Proposition A.4 -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open scoped Matrix ComplexConjugate

/-- **Proposition A.4.** The operator `0 ≤ Γ ≤ P` is given as `Γ = ∑_i |F_i⟩⟨F_i|` with finitely many functions `F_i` that are
carried by the projections `P(x)`, and `∑_i |⟨φ, F_i⟩|² ≤ ‖φ‖²` for all `φ`. The projections are arbitrary, and zero
outside of the finite set `Ω`. -/
theorem prop_A_4 : ∀ n₀ : ℕ, 1 ≤ n₀ → ∀ ζ : ℝ, 0 < ζ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
      η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
      ∀ (Ω : Finset Z3) (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ) (N : ℕ) (F : Fin N → Z3 → Fin 2 → ℂ),
        (∀ x, IsProj (P x) ∧ (P x).trace.re ≤ 1) → (∀ x, x ∉ Ω → P x = 0) → (∀ i x, P x *ᵥ F i x = F i x) →
        (∀ φ : Z3 → Fin 2 → ℂ, ∑ i, ‖∑ x ∈ Ω, star (φ x) ⬝ᵥ F i x‖ ^ 2 ≤ ∑ x ∈ Ω, sq2 (φ x)) →
        μ * ∑ i, ∑ x ∈ Ω, sq2 (F i x) - (1 + ζ) * L13 * μ ^ (5 / 2 : ℝ) * Ω.card ≤ ∑ i, latQbar n₀ s₀ P (F i) := by
  intro n₀ hn ζ hζ
  have hL : 0 < L13 := by unfold L13; positivity
  obtain ⟨η₀, hη₀, H⟩ := pair_lower n₀ hn (ζ * L13) (by positivity)
  refine ⟨η₀, hη₀, fun η hη hηη => ?_⟩
  obtain ⟨μ₀, hμ₀, H⟩ := H η hη hηη
  refine ⟨μ₀, hμ₀, fun μ s₀ hμ hμμ hs h1 h2 Ω P N F hproj hP hF hΓ => ?_⟩
  obtain ⟨n, ψ, hψ, hle⟩ := exists_frame n₀ s₀ μ Ω P F hP hF hΓ
  have hz : ∀ x ∉ Ω, (P x).trace.re = 0 := fun x hx => by simp [hP x hx]
  have hsum : Summable fun x => (P x).trace.re := summable_of_ne_finset_zero hz
  have hV : ∑' x, (P x).trace.re ≤ Ω.card := by
    rw [tsum_eq_sum hz]
    calc ∑ x ∈ Ω, (P x).trace.re ≤ ∑ x ∈ Ω, (1 : ℝ) := Finset.sum_le_sum fun x _ => (hproj x).2
      _ = Ω.card := by simp
  have key := H μ s₀ hμ hμμ hs h1 h2 n P ψ (fun x => (hproj x).1) hsum hψ
  rw [← lemma_A_3 n₀ s₀ hs Ω P (fun x => (hproj x).1) hP ψ hψ] at key
  have hpow : 0 ≤ (L13 + ζ * L13) * μ ^ (5 / 2 : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left hV hpow
  linarith [this]

end HubbardTexture
