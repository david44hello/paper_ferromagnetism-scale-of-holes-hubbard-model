-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Defs
public import HubbardFerro.Holes.TraceNorm
public import HubbardFerro.Holes.CARAndDPP
public import HubbardFerro.Excess.FermiShell
public import HubbardFerro.Excess.LatticeJ
public import HubbardFerro.Total.RetainedExcess
public import HubbardFerro.Spins.Section43
public import HubbardFerro.Typical.Section41
public import HubbardDoping.Spin.Defs

/-!
# Modular Intermediate Interfaces (`HubbardFerro.Hooks`)

These declarations expose the intermediate results of the paper (Lemmas 2.1, 2.2, eq. (3.1)/(3.3),
Section 4.2 trace-norm and CAR/Wick/moment bounds, and DPP existence and correlation uniqueness)
in reusable unnormalized / single-triple / retained-excess / abstract-window / pointwise-in-`X` forms.
-/

@[expose] public section

noncomputable section

namespace HubbardFerro.Hooks

open Filter Topology MeasureTheory HubbardCoexistence HubbardDoping HubbardDoping.Spin
open HubbardTexture (TorMom Mom)
open HubbardFerro.Holes (matTraceNorm matHS)
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal

/-- **Hook D-2 (Unnormalized single-triple Lemma 2.1, equations (2.2)–(2.5)).**
Exposes ALL four inequalities (2.2)–(2.5) of Lemma 2.1 for a single triple `(Ω, χ, Γ)` on `ℤ^d`,
with constants `c₁, C > 0` depending only on `d` (independent of `n₀`) before taking any expectation
or dividing by `N`. -/
theorem hook_D2_single_triple (d : Dim) :
    ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧
      ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
          η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
          ∀ (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
            (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
            (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) →
            IsAdmissibleGamma Ω χ Γ →
            let X := excessX d n₀ s₀ μ Ω χ Γ
            let B := C * (μ ^ (d.toReal / 2) * (Ω.card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X) ^ (1 / 2 : ℝ) +
              C * (μ⁻¹ * X)
            c₁ * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ + c₁ * turnW d n₀ s₀ Ω χ Γ ≤ X ∧
            momTrace (posPartE d n₀ s₀ μ) Ω Γ + momTrace (negPartE d n₀ s₀ μ) Ω (projMat Ω χ - Γ) ≤ C * X ∧
            hsDistSq d n₀ s₀ μ Ω χ Γ ≤ B ∧
            0 ≤ fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ω Γ ∧
            fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ω Γ ≤ 3 * B ∧
            momTrace (fun p => 1 - fermiInd d n₀ s₀ μ p) Ω Γ ≤ 3 * B ∧
            impurityTrace Γ ≤ 3 * B :=
  HubbardFerro.Excess.lemma_2_1_proved d

/-- **Hook D-3 (Unnormalized, `N`-free form of Lemma 2.2).**
For any single triple `(Ω, χ, Γ)` on `ℤ^d` (no division by `N`):
(a) `∑_x |m(x+y) - m(x)|^2 ≤ 4 (1 + μ |y|^2) ℬ(m)`;
(b) if `1_B Γ = 0`, `ρ_F |B| ≤ ‖Γ - F P‖_2^2 + C ρ_F (|Ω| ℬ(m))^{1/2}`. -/
theorem hook_D3_unnormalized_lem22 (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
          η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
          ∀ (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
            (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
            (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) →
            IsAdmissibleGamma Ω χ Γ →
            (∀ y : Fin d.toNat → ℤ,
              ∑' x : Fin d.toNat → ℤ, ∑ a : Fin 3, (magField Ω χ (x + y) a - magField Ω χ x a) ^ 2 ≤
                4 * (1 + μ * ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2) * boundaryB d μ Ω χ) ∧
            (∀ B : Finset (Fin d.toNat → ℤ), B ⊆ Ω → VanishesOn B Γ →
              fermiRho d n₀ s₀ μ * (B.card : ℝ) ≤
                hsDistSq d n₀ s₀ μ Ω χ Γ +
                  C * fermiRho d n₀ s₀ μ * ((Ω.card : ℝ) * boundaryB d μ Ω χ) ^ (1 / 2 : ℝ)) :=
  HubbardFerro.Excess.lemma_2_2_proved d

/-- **Hook D-4 (Box/cutoff geometry lemmas).**
(1) Pairwise disjointness of the plateau sets `{x | η_ι(x) = 1}` when `∑_ι η_ι(x)^2 = 1` for all `x`;
(2) Existence of a genuine periodic-cube cover `{Q_i}` of side scale `≤ C_box / ε` with cutoffs
    `0 ≤ η_i ≤ 1`, `∑_i η_i^2 = 1`, `∑_i |Q_i| / N ≤ 1 + ζ`, and whole-window plateau containment
    for any fixed window radius `ℓ' > 0` (`|{x : ¬∃ i, ∀ y ∈ W_{ℓ'}(x), η_i(y) = 1}| / N ≤ ζ`). -/
theorem hook_D4_pairwise_disjoint_eta_eq_one {V ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : ι → V → ℝ) (hsum : ∀ x, ∑ i : ι, (η i x) ^ 2 = 1) :
    Pairwise fun i j => Disjoint {x : V | η i x = 1} {x : V | η j x = 1} := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  have h1 : (η i x) ^ 2 + (η j x) ^ 2 ≤ ∑ k : ι, (η k x) ^ 2 := by
    have hsub : ({i, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => sq_nonneg (η k x))
    rw [Finset.sum_pair hij] at hle
    exact hle
  rw [hsum x, hxi, hxj] at h1
  norm_num at h1

theorem hook_D4_cutoff_boundary_fraction (d : Dim) (ζ ℓ' : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hℓ' : 0 < ℓ') :
    ∃ C₁ C_box : ℝ, 0 < C₁ ∧ 0 < C_box ∧
      ∀ (ε : ℝ) (L : ℕ) [NeZero L], 0 < ε → ε ≤ 1 → C₁ / ε ≤ (L : ℝ) →
        ∃ (n : ℕ) (center : Fin n → Site d.toNat L) (side : Fin n → ℝ)
          (η : Fin n → Site d.toNat L → ℝ),
          (∀ i, 0 < side i ∧ side i ≤ C_box / ε ∧ side i < (L : ℝ) / 2) ∧
          (∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) ∧
          (∀ x, ∑ i, (η i x) ^ 2 = 1) ∧
          (∀ i x, η i x ≠ 0 → x ∈ windowBox d L (1 / ε) (side i * ε) (center i)) ∧
          (∀ x y, (torusGraph d.toNat L).Adj x y →
            ∑ i, (η i x - η i y) ^ 2 ≤ ζ * ε ^ 2) ∧
          (∑ i, ((windowBox d L (1 / ε) (side i * ε) (center i)).card : ℝ)) /
            (torusSites d L : ℝ) ≤ 1 + ζ ∧
          ((Finset.univ.filter fun x : Site d.toNat L =>
              ¬∃ i, ∀ y ∈ windowBox d L (1 / ε) ℓ' x, η i y = 1).card : ℝ) /
            (torusSites d L : ℝ) ≤ ζ :=
  HubbardFerro.Total.cutoff_boundary_fraction_window d ζ ℓ' hζ hζ1 hℓ'

/-- **Hook D-1 (Eq. (3.3) with genuine retained `excessX`, box-lift coupling, trace coupling,
IMS gradient, whole-window plateau containment, and composable Lemma 2.1 scaling).**
Exposes `n₀ ≥ 1` first, then accepts caller-supplied `(η_max, μ_max)` (e.g. `η₀(n₀)` and `μ₀(n₀, η)`
from Hook D-2 / Hook D-3) so Hooks D-1, D-2, D-3, and D-4 compose directly with zero degeneracy:
`Ωz i` is definitionally `liftTorusBox d L (center i) (Ω ∩ Q i)` and `∑ ω, pw ω * ∑ i, Tr(Γ ω i) = ∑_{x ∈ Ω} ⟨p_x⟩_ρ`. -/
theorem hook_D1_eq33_retained_excess (d : Dim) (ζ c_min c_max ℓ' : ℝ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hcmin : 0 < c_min) (hcmax : c_min ≤ c_max) (hℓ' : 0 < ℓ') :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (η_max μ_max : ℝ), 0 < η_max → 0 < μ_max →
        ∃ η_scale ε₀ C₁ C_box Q₀ : ℝ,
          0 < η_scale ∧ η_scale ≤ η_max ∧
          0 < ε₀ ∧ c_max * ε₀ ^ 2 ≤ μ_max ∧
          0 < C₁ ∧ 0 < C_box ∧ 0 < Q₀ ∧
          ∀ (ε μ : ℝ) (L h : ℕ) [NeZero L]
            (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
            (Ω : Finset (Site d.toNat L)),
            0 < ε → ε ≤ ε₀ → C₁ / ε ≤ (L : ℝ) →
            c_min * ε ^ 2 ≤ μ → μ ≤ c_max * ε ^ 2 →
            1 ≤ h → h ≤ torusSites d L →
            ρ.IsPositive → LinearMap.trace ℂ _ ρ = 1 →
            LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
              electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
            ∃ (s₀ nW : ℕ)
              (center : Fin nW → Site d.toNat L)
              (side : Fin nW → ℝ)
              (η : Fin nW → Site d.toNat L → ℝ)
              (mL : ℕ) (pw : Fin mL → ℝ)
              (χ : Fin mL → Fin nW → (Fin d.toNat → ℤ) → Fin 2 → ℂ)
              (Γ : Fin mL → (i : Fin nW) →
                let Qi := windowBox d L (1 / ε) (side i * ε) (center i)
                let Ωzi := liftTorusBox d L (center i) (Ω ∩ Qi)
                Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ),
              let Qi := fun i => windowBox d L (1 / ε) (side i * ε) (center i)
              let Ωzi := fun i => liftTorusBox d L (center i) (Ω ∩ Qi i)
              1 ≤ s₀ ∧
              η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ∧
              Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η_scale ∧
              (∀ i, 0 < side i ∧ side i ≤ C_box / ε ∧ side i < (L : ℝ) / 2) ∧
              (∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) ∧
              (∀ x, ∑ i, (η i x) ^ 2 = 1) ∧
              (∀ i x, η i x ≠ 0 → x ∈ Qi i) ∧
              (∀ x y, (torusGraph d.toNat L).Adj x y →
                ∑ i, (η i x - η i y) ^ 2 ≤ ζ * ε ^ 2) ∧
              (∑ i, ((Qi i).card : ℝ)) / (torusSites d L : ℝ) ≤ 1 + ζ ∧
              ((Finset.univ.filter fun x : Site d.toNat L =>
                  ¬∃ i, ∀ y ∈ windowBox d L (1 / ε) ℓ' x, η i y = 1).card : ℝ) /
                (torusSites d L : ℝ) ≤ ζ ∧
              (∀ ω, 0 ≤ pw ω) ∧ (∑ ω, pw ω = 1) ∧
              (∀ ω i, (∀ x ∈ Ωzi i, ∑ a : Fin 2, ‖χ ω i x a‖ ^ 2 = 1) ∧
                IsAdmissibleGamma (Ωzi i) (χ ω i) (Γ ω i)) ∧
              (∀ ω, ∑ i, (Γ ω i).trace.re ≤ (h : ℝ)) ∧
              (∑ ω, pw ω * ∑ i, (Γ ω i).trace.re =
                ∑ x ∈ Ω, stateExpect (emptyOp x) ρ) ∧
              let K_op := projectionOp (Site d.toNat L) * hoppingOp (torusGraph d.toNat L) *
                projectionOp (Site d.toNat L) + ((2 * d.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
              μ * (h : ℝ) - (1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω.card : ℝ) -
                ζ * ε ^ 2 * (h : ℝ) +
                ∑ ω, pw ω * ∑ i, excessX d n₀ s₀ μ (Ωzi i) (χ ω i) (Γ ω i) ≤
              (1 + ζ) * stateExpect K_op ρ + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, stateExpect (emptyOp x) ρ :=
  HubbardFerro.Total.kinetic_lower_with_excess d ζ c_min c_max ℓ' hζ hζ1 hcmin hcmax hℓ'

/-- **Hook D-1(b) (Composable `μ_max : ℝ → ℝ` companion to `hook_D1_eq33_retained_excess`).**
Accepts a caller-supplied function `μ_max : ℝ → ℝ` (e.g. `μ₀(n₀, ·)` from `hook_D2_single_triple`
or `hook_D3_unnormalized_lem22`) so `c_max * ε₀ ^ 2 ≤ μ_max η_scale` holds for the returned `η_scale`. -/
theorem hook_D1_eq33_retained_excess_fn (d : Dim) (ζ c_min c_max ℓ' : ℝ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hcmin : 0 < c_min) (hcmax : c_min ≤ c_max) (hℓ' : 0 < ℓ') :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (η_max : ℝ), 0 < η_max →
        ∀ (μ_max : ℝ → ℝ), (∀ r : ℝ, 0 < r → 0 < μ_max r) →
          ∃ η_scale ε₀ C₁ C_box Q₀ : ℝ,
            0 < η_scale ∧ η_scale ≤ η_max ∧
            0 < ε₀ ∧ c_max * ε₀ ^ 2 ≤ μ_max η_scale ∧
            0 < C₁ ∧ 0 < C_box ∧ 0 < Q₀ ∧
            ∀ (ε μ : ℝ) (L h : ℕ) [NeZero L]
              (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
              (Ω : Finset (Site d.toNat L)),
              0 < ε → ε ≤ ε₀ → C₁ / ε ≤ (L : ℝ) →
              c_min * ε ^ 2 ≤ μ → μ ≤ c_max * ε ^ 2 →
              1 ≤ h → h ≤ torusSites d L →
              ρ.IsPositive → LinearMap.trace ℂ _ ρ = 1 →
              LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
                electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
              ∃ (s₀ nW : ℕ)
                (center : Fin nW → Site d.toNat L)
                (side : Fin nW → ℝ)
                (η : Fin nW → Site d.toNat L → ℝ)
                (mL : ℕ) (pw : Fin mL → ℝ)
                (χ : Fin mL → Fin nW → (Fin d.toNat → ℤ) → Fin 2 → ℂ)
                (Γ : Fin mL → (i : Fin nW) →
                  let Qi := windowBox d L (1 / ε) (side i * ε) (center i)
                  let Ωzi := liftTorusBox d L (center i) (Ω ∩ Qi)
                  Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ),
                let Qi := fun i => windowBox d L (1 / ε) (side i * ε) (center i)
                let Ωzi := fun i => liftTorusBox d L (center i) (Ω ∩ Qi i)
                1 ≤ s₀ ∧
                η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ∧
                Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η_scale ∧
                (∀ i, 0 < side i ∧ side i ≤ C_box / ε ∧ side i < (L : ℝ) / 2) ∧
                (∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) ∧
                (∀ x, ∑ i, (η i x) ^ 2 = 1) ∧
                (∀ i x, η i x ≠ 0 → x ∈ Qi i) ∧
                (∀ x y, (torusGraph d.toNat L).Adj x y →
                  ∑ i, (η i x - η i y) ^ 2 ≤ ζ * ε ^ 2) ∧
                (∑ i, ((Qi i).card : ℝ)) / (torusSites d L : ℝ) ≤ 1 + ζ ∧
                ((Finset.univ.filter fun x : Site d.toNat L =>
                    ¬∃ i, ∀ y ∈ windowBox d L (1 / ε) ℓ' x, η i y = 1).card : ℝ) /
                  (torusSites d L : ℝ) ≤ ζ ∧
                (∀ ω, 0 ≤ pw ω) ∧ (∑ ω, pw ω = 1) ∧
                (∀ ω i, (∀ x ∈ Ωzi i, ∑ a : Fin 2, ‖χ ω i x a‖ ^ 2 = 1) ∧
                  IsAdmissibleGamma (Ωzi i) (χ ω i) (Γ ω i)) ∧
                (∀ ω, ∑ i, (Γ ω i).trace.re ≤ (h : ℝ)) ∧
                (∑ ω, pw ω * ∑ i, (Γ ω i).trace.re =
                  ∑ x ∈ Ω, stateExpect (emptyOp x) ρ) ∧
                let K_op := projectionOp (Site d.toNat L) * hoppingOp (torusGraph d.toNat L) *
                  projectionOp (Site d.toNat L) + ((2 * d.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
                μ * (h : ℝ) - (1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω.card : ℝ) -
                  ζ * ε ^ 2 * (h : ℝ) +
                  ∑ ω, pw ω * ∑ i, excessX d n₀ s₀ μ (Ωzi i) (χ ω i) (Γ ω i) ≤
                (1 + ζ) * stateExpect K_op ρ + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, stateExpect (emptyOp x) ρ := by
  have hcmax0 : 0 < c_max := lt_of_lt_of_le hcmin hcmax
  obtain ⟨n₀, hn₀, hK⟩ := hook_D1_eq33_retained_excess d ζ c_min c_max ℓ' hζ hζ1 hcmin hcmax hℓ'
  refine ⟨n₀, hn₀, fun η_max hηmax μ_max hμmax => ?_⟩
  obtain ⟨η_scale, ε₀₁, C₁, C_box, Q₀, hηs, hηs_le, hε₀₁, _, hC₁, hC_box, hQ₀, hmain⟩ :=
    hK η_max 1 hηmax one_pos
  have hμs : 0 < μ_max η_scale := hμmax η_scale hηs
  let ε₀ : ℝ := min ε₀₁ (Real.sqrt (μ_max η_scale / c_max))
  have hε₀ : 0 < ε₀ := lt_min hε₀₁ (Real.sqrt_pos.mpr (div_pos hμs hcmax0))
  have hε₀_sq : c_max * ε₀ ^ 2 ≤ μ_max η_scale := by
    have h1 : ε₀ ^ 2 ≤ (Real.sqrt (μ_max η_scale / c_max)) ^ 2 :=
      pow_le_pow_left₀ hε₀.le (min_le_right _ _) 2
    rw [Real.sq_sqrt (div_nonneg hμs.le hcmax0.le)] at h1
    calc c_max * ε₀ ^ 2 ≤ c_max * (μ_max η_scale / c_max) :=
          mul_le_mul_of_nonneg_left h1 hcmax0.le
      _ = μ_max η_scale := mul_div_cancel₀ _ hcmax0.ne'
  refine ⟨η_scale, ε₀, C₁, C_box, Q₀, hηs, hηs_le, hε₀, hε₀_sq, hC₁, hC_box, hQ₀, ?_⟩
  intro ε μ L h _ ρ Ω hε hεle
  exact hmain ε μ L h ρ Ω hε (hεle.trans (min_le_left _ _))

/-- **Hook D-5(a) (Exact rescaling identity for continuum Fermi density).**
`ϱ(m R^{-2}) (ℓ R)^d = ϱ(m) ℓ^d` for all `R > 0`, hence tends to `ϱ(m) ℓ^d` as `R → ∞`
(specializing to `ρ_* ℓ^d` at `m = κ_d`). -/
theorem hook_D5_fermi_density_rescale (d : Dim) (m ℓ : ℝ) (hm : 0 < m) (hℓ : 0 < ℓ) :
    Tendsto (fun R : ℝ =>
      fermiDensity d (m * R ^ (-2 : ℤ)) * (ℓ * R) ^ d.toNat)
      atTop (𝓝 (fermiDensity d m * ℓ ^ d.toNat)) :=
  HubbardFerro.Assembly.fermi_window_hs_tendsto d m ℓ hm hℓ

/-- **Hook D-5(b) (Abstract Section 4.2 trace-norm compression bound).**
For any window compression `P_W : Matrix n m ℂ` (arbitrary, not requiring `W ⊆ Ω_s`), any admissible
`0 ≤ Γ ≤ 1` on `m`, and any target operator `Y : Matrix n m ℂ` (e.g. `1_W F P_0`),
`‖P_W Γ P_Wᴴ - Y Yᴴ‖₁ ≤ Tr(P_W (Γ - Γ^2) P_Wᴴ) + (‖P_W Γ‖₂ + ‖Y‖₂) ‖P_W Γ - Y‖₂`,
and dropping any subset `Sᶜ` from a PSD matrix `γ` on `W` changes `γ` in trace norm by at most
`2 √(Tr γ) √(Tr(1_{Sᶜ} γ)) + Tr(1_{Sᶜ} γ)`. -/
theorem hook_D5_abstract_sec42_traceNorm {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (Γ : Matrix m m ℂ) (hΓ0 : Γ.PosSemidef) (hΓ1 : (1 - Γ).PosSemidef)
    (P_W : Matrix n m ℂ) (Y : Matrix n m ℂ)
    (γ : Matrix n n ℂ) (hγ : γ.PosSemidef) (S : Finset n) :
    let γS : Matrix n n ℂ := Matrix.of fun i j => if i ∈ S ∧ j ∈ S then γ i j else 0
    let trOut : ℝ := ∑ i ∈ Sᶜ, (γ i i).re
    matTraceNorm (P_W * Γ * P_Wᴴ - Y * Yᴴ) ≤
      (P_W * (Γ - Γ * Γ) * P_Wᴴ).trace.re +
        (matHS (P_W * Γ) + matHS Y) * matHS (P_W * Γ - Y) ∧
    matTraceNorm (γ - γS) ≤ 2 * Real.sqrt γ.trace.re * Real.sqrt trOut + trOut :=
  ⟨HubbardFerro.Holes.traceNorm_window_gamma_sub_le Γ hΓ0 hΓ1 P_W Y,
   HubbardFerro.Holes.traceNorm_sub_restrict_le γ hγ S⟩

/-- **Hook D-5(c) (Gauge-phase bound `1 - v ≤ (1/4) |n - n₀|^2`, Section 4.2).** -/
theorem hook_D5_gauge_phase_bound (χ₀ χ : Fin 2 → ℂ)
    (h₀ : ∑ i : Fin 2, ‖χ₀ i‖ ^ 2 = 1) (hχ : ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) :
    ∃ (u : ℂ) (v : ℝ), ‖u‖ = 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
      u * (star χ₀ ⬝ᵥ χ) = (v : ℂ) ∧
      1 - v ≤ (1 / 4 : ℝ) * ∑ a : Fin 3, (blochVec χ a - blochVec χ₀ a) ^ 2 :=
  HubbardFerro.Holes.gauge_phase_bound χ₀ χ h₀ hχ

/-- **Hook D-5(d) (Gram trace-norm difference bound `‖X Xᴴ - Y Yᴴ‖₁ ≤ (‖X‖₂ + ‖Y‖₂) ‖X - Y‖₂`, eq. (4.4)).** -/
theorem hook_D5_gram_sub_le {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (X Y : Matrix n m ℂ) :
    matTraceNorm (X * Xᴴ - Y * Yᴴ) ≤ (matHS X + matHS Y) * matHS (X - Y) :=
  HubbardFerro.Holes.traceNorm_gram_sub_le X Y

/-- **Hook D-5(e) (Fermi kernel tail bound, eq. (4.3)).** -/
theorem hook_D5_fermi_kernel_tail_small (d : Dim) (m ε : ℝ) (hm : 0 < m) (hε : 0 < ε) :
    ∃ ℓ'₀ : ℝ, 0 < ℓ'₀ ∧ ∀ ℓ' : ℝ, ℓ'₀ ≤ ℓ' →
      ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (R : ℝ) (s₀ : ℕ), R₀ ≤ R → 1 ≤ s₀ →
          let μ := m * R ^ (-2 : ℤ)
          η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
          R ^ d.toNat * ∑' y : Fin d.toNat → ℤ,
            (if (ℓ' * R / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2 then
              ‖∫ p : TorMom d.toNat, (UnitAddTorus.mFourier y p : ℂ) *
                ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)‖ ^ 2
            else 0) ≤ ε :=
  HubbardFerro.Excess.fermi_kernel_tail_small d m ε hm hε

/-- **Hook D-5(f) (CAR-to-Slater TV stability from 1-RDM trace-norm proximity, Section 4.2).** -/
theorem hook_D5_slater_tv_stability {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Module.End ℂ (Fock ι)) (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    (γ P : Matrix ι ι ℂ)
    (hγ : ∀ i j : ι, γ i j = LinearMap.trace ℂ (Fock ι) (create j * annihilate i * ρ))
    (hPh : Pᴴ = P) (hPp : P * P = P) :
    ∃ ρ_P : Module.End ℂ (Fock ι),
      ρ_P.IsPositive ∧
      LinearMap.trace ℂ (Fock ι) ρ_P = 1 ∧
      (∀ i j : ι, P i j = LinearMap.trace ℂ (Fock ι) (create j * annihilate i * ρ_P)) ∧
      (∀ A : Module.End ℂ (Fock ι),
        ‖LinearMap.trace ℂ (Fock ι) (A * ρ) - LinearMap.trace ℂ (Fock ι) (A * ρ_P)‖ ≤
          2 * ‖LinearMap.toContinuousLinearMap A‖ * Real.sqrt (matTraceNorm (γ - P))) ∧
      (∑ S : Finset ι, |basisProb ρ S - basisProb ρ_P S| ≤
        2 * Real.sqrt (matTraceNorm (γ - P))) :=
  HubbardFerro.Holes.slater_tv_stability ρ hpos htr γ P hγ hPh hPp

/-- **Hook D-5(g) (Weak convergence to DPP from factorial-moment convergence, Section 4.2).** -/
theorem hook_D5_tendsto_pointConfig_of_factorialMoments (d : Dim) (m ℓ : ℝ) (hm : 0 < m) (hℓ : 0 < ℓ)
    (μs : ℕ → ProbabilityMeasure (PointConfig d.toNat ℓ))
    (μ : ProbabilityMeasure (PointConfig d.toNat ℓ))
    (hμ : IsDeterminantalProcess d m ℓ μ)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k n : ℕ), 1 ≤ n →
      ∫ ξ, (Nat.descFactorial ξ.1 n : ℝ) ∂(μs k : Measure (PointConfig d.toNat ℓ)) ≤ C ^ n)
    (hmom : ∀ (n : ℕ), 1 ≤ n → ∀ (φ : (Fin n → Cube d.toNat ℓ) → ℂ), Continuous φ →
      Tendsto (fun k => ∫ ξ, factorialSum φ ξ ∂(μs k : Measure (PointConfig d.toNat ℓ)))
        atTop (𝓝 (∫ ξ, factorialSum φ ξ ∂(μ : Measure (PointConfig d.toNat ℓ))))) :
    Tendsto μs atTop (𝓝 μ) :=
  HubbardFerro.Holes.tendsto_pointConfig_of_factorialMoments d m ℓ hm hℓ μs μ hμ hbound hmom

/-- **Hook D-6 (Pointwise-in-`X` cell spin identity (L3) / eq. (3.1)).**
For any finite set of sites `V`, any spin state `f : Cfg V → ℂ` on a fixed hole configuration `X`,
and two disjoint cells `D, D' ⊆ V`, the coherent-state integral recovers `⟨S_D · S_{D'}⟩` verbatim
(extends immediately componentwise to finite-dimensional purified states). -/
theorem hook_D6_cell_spin_pointwise {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (cell : V → ι) (X : Finset V) (i j : ι) (hij : i ≠ j)
    (f : Cfg V → ℂ) (hf : ∀ σ, (∃ x ∈ X, σ x ≠ 0) → f σ = 0) :
    let D := Finset.univ.filter fun x : V => cell x = i ∧ x ∉ X
    let D' := Finset.univ.filter fun x : V => cell x = j ∧ x ∉ X
    (∑ a : Fin 3, quad (spinA D a * spinA D' a) f) =
      ∫ ω : ι → Label V,
        ‖∑ σ : Cfg V, (∏ k : ι, conj (cellVec (Finset.univ.filter fun x => cell x = k ∧ x ∉ X) (ω k) σ)) * f σ‖ ^ 2 *
        ((D.card : ℝ) / 2 - ((ω i).2.card : ℝ) + 1) *
        ((D'.card : ℝ) / 2 - ((ω j).2.card : ℝ) + 1) *
        (∑ a : Fin 3, nvec (dirVec (ω i).1) a * nvec (dirVec (ω j).1) a)
      ∂(Measure.pi fun _ : ι => labelMeasure V) := by
  intro D D'
  rw [HubbardFerro.Spins.cell_spin_dot_integral cell X i j hij f hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  by_cases hi : 2 * (ω i).2.card ≤ D.card
  · by_cases hj : 2 * (ω j).2.card ≤ D'.card
    · have h1 : (((D.card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) =
          (D.card : ℝ) / 2 - ((ω i).2.card : ℝ) + 1 := by
        rw [Nat.cast_sub hi]; push_cast; ring
      have h2 : (((D'.card - 2 * (ω j).2.card : ℕ) : ℝ) / 2 + 1) =
          (D'.card : ℝ) / 2 - ((ω j).2.card : ℝ) + 1 := by
        rw [Nat.cast_sub hj]; push_cast; ring
      change _ * (((D.card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) *
        (((D'.card - 2 * (ω j).2.card : ℕ) : ℝ) / 2 + 1) * _ = _
      rw [h1, h2]
    · have hzero : ∀ σ : Cfg V, cellVec D' (ω j) σ = 0 := fun σ => by
        simp [cellVec, hj]
      have hprod : ∀ σ : Cfg V,
          (∏ k : ι, conj (cellVec (Finset.univ.filter fun x => cell x = k ∧ x ∉ X) (ω k) σ)) = 0 :=
        fun σ => Finset.prod_eq_zero (Finset.mem_univ j) (by simp [D', hzero σ])
      simp [hprod]
  · have hzero : ∀ σ : Cfg V, cellVec D (ω i) σ = 0 := fun σ => by
      simp [cellVec, hi]
    have hprod : ∀ σ : Cfg V,
        (∏ k : ι, conj (cellVec (Finset.univ.filter fun x => cell x = k ∧ x ∉ X) (ω k) σ)) = 0 :=
      fun σ => Finset.prod_eq_zero (Finset.mem_univ i) (by simp [D, hzero σ])
    simp [hprod]

/-- **Hook D-7 (Correlation-function existence and uniqueness on `[-ℓ/2, ℓ/2]^d`).**
For any `m > 0` and `ℓ > 0`, there exists a unique probability measure on `PointConfig d ℓ`
satisfying `IsDeterminantalProcess d m ℓ` (same determinantal `k`-point correlation functions
`det[F_∞(y_a - y_b)]`). -/
theorem hook_D7_dpp_exists_unique (d : Dim) (m ℓ : ℝ) (hm : 0 < m) (hℓ : 0 < ℓ) :
    ∃! μ : ProbabilityMeasure (PointConfig d.toNat ℓ), IsDeterminantalProcess d m ℓ μ :=
  HubbardFerro.Holes.dpp_exists_unique_proved d m ℓ hm hℓ

theorem hook_D7_dpp_correlation_uniqueness (d : Dim) (m ℓ : ℝ) (hm : 0 < m) (hℓ : 0 < ℓ)
    (μ₁ μ₂ : ProbabilityMeasure (PointConfig d.toNat ℓ))
    (h₁ : IsDeterminantalProcess d m ℓ μ₁) (h₂ : IsDeterminantalProcess d m ℓ μ₂) :
    μ₁ = μ₂ :=
  HubbardFerro.Holes.dpp_unique d m ℓ hm hℓ μ₁ μ₂ h₁ h₂

end HubbardFerro.Hooks
