-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.SpinStates
import HubbardCoexistence.Phys.TheoremThree
import HubbardCoexistence.Phys.OptimalRadius
import HubbardCoexistence.Phys.DropletFinal
import HubbardCoexistence.Phys.TheoremOne
import HubbardCoexistence.Phys.FaberKrahn

/-!
# The main theorems for the Hubbard and projected `t-J` Hamiltonians

No statement in this file assumes an outside result.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence

open Filter MeasureTheory

private lemma faberKrahn (d : Dim) : FaberKrahn d.toNat :=
  Phys.FaberKrahn.faber_krahn (by cases d <;> simp [Dim.toNat])

/-- **Theorem 1.1 (local coexistence)**, thermodynamic limit first, then `R → ∞` with hole densities `δ > 0` and
`δ R^d → c`, for `0 < c < c₀`. Every such limit of translation-averaged local spin states of ground states, pure or
mixed, of either Hamiltonian is a coexistence mixture with weight `p`, where `cl c ≤ p ≤ Ch c < 1`. The constants
`c₀`, `cl`, `Ch` depend on the dimension only. -/
theorem theorem_1_1_local_coexistence_iterated (d : Dim) : ∃ c₀ cl Ch : ℝ, 0 < c₀ ∧ 0 < cl ∧ 0 < Ch ∧
    ∀ (m : Model) (c : ℝ) (δ U : ℕ → ℝ) (ω : ℕ → LocalFamily d.toNat) (ω' : LocalFamily d.toNat),
      0 < c → c < c₀ → (∀ k, 0 < U k ∧ 0 < δ k ∧ IsThermoLimit d m (δ k) (U k) (ω k)) →
      Tendsto (fun k => polaronR d (U k)) atTop atTop →
      Tendsto (fun k => δ k * polaronR d (U k) ^ d.toReal) atTop (nhds c) →
      LocalTendsto ω ω' →
      ∃ p : ℝ, cl * c ≤ p ∧ p ≤ Ch * c ∧ Ch * c < 1 ∧ IsCoexistenceMixture d p ω' :=
  Phys.local_coexistence_iterated d

/-- **Theorem 1.1 (local coexistence)**, joint limits `R → ∞`, `L / R → ∞`, `δ R^d → c`, for `0 < c < c₀`. Every
limit of translation-averaged local spin states along such a sequence of ground states, pure or mixed, of either
Hamiltonian is a coexistence mixture with weight `p`, where `cl c ≤ p ≤ Ch c < 1`. The constants depend on the
dimension only. -/
theorem theorem_1_1_local_coexistence_joint (d : Dim) : ∃ c₀ cl Ch : ℝ, 0 < c₀ ∧ 0 < cl ∧ 0 < Ch ∧
    ∀ (m : Model) (c : ℝ) (S : GroundSequence d m) (ω : LocalFamily d.toNat), 0 < c → c < c₀ →
      Tendsto (fun n => polaronR d (S.U n)) atTop atTop →
      Tendsto (fun n => (S.L n : ℝ) / polaronR d (S.U n)) atTop atTop →
      Tendsto (fun n => holeDensity d (S.L n) (S.h n) * polaronR d (S.U n) ^ d.toReal) atTop
        (nhds c) →
      LocalTendsto S.family ω →
      ∃ p : ℝ, cl * c ≤ p ∧ p ≤ Ch * c ∧ Ch * c < 1 ∧ IsCoexistenceMixture d p ω :=
  Phys.local_coexistence_joint d

/-- **Theorem 1.2 (uniform comparison).** The constants depend only on the dimension; the bound holds for every
even `L ≥ 4`, `U ≥ U₀` and `1 ≤ h ≤ N`. -/
theorem theorem_1_2_uniform_comparison (d : Dim) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ), IsEvenTorusSize L → U₀ ≤ U → 1 ≤ h → h ≤ torusSites d L →
      |torusX d L U h - torusY d L U h| ≤ C * h * U ^ (-(2 : ℝ) / (d.toReal + 1)) :=
  Phys.uniform_comparison d

/-- **Theorem 1.2 (crossover bounds)**, for `Z = X_h` and `Z = Y_h`, for every even `L ≥ 4` with `L ≥ C' R`,
`U ≥ U₀` and `1 ≤ h ≤ N`. The constants depend only on the dimension. -/
theorem theorem_1_2_crossover_bounds (d : Dim) : ∃ U₀ C' c C : ℝ, 0 < U₀ ∧ 0 < C' ∧ 0 < c ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ), IsEvenTorusSize L → U₀ ≤ U →
      C' * polaronR d U ≤ L → 1 ≤ h → h ≤ torusSites d L →
      ∀ Z, Z = torusX d L U h ∨ Z = torusY d L U h →
        c * max (polaronR d U ^ (-(2 : ℝ))) (holeDensity d L h ^ ((2 : ℝ) / d.toReal)) ≤ Z / h ∧
        Z / h ≤ C * max (polaronR d U ^ (-(2 : ℝ))) (holeDensity d L h ^ ((2 : ℝ) / d.toReal)) :=
  Phys.crossover_bounds d

/-- **Theorem 1.3 (one-hole asymptotics)**, as `R → ∞` with `L / R → ∞`, on even tori with `L ≥ 4` and for `U > 0`,
uniformly in `L` and `U`. -/
theorem theorem_1_3_one_hole_asymptotic (d : Dim) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ M₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U →
      M₀ * polaronR d U ≤ L →
      |polaronR d U ^ 2 * torusX d L U 1 - oneHoleConst d.toNat| < ε ∧
      |polaronR d U ^ 2 * torusY d L U 1 - oneHoleConst d.toNat| < ε :=
  Phys.one_hole_asymptotic d (faberKrahn d) ε hε

/-- **Theorem 1.3 (two-hole binding)**, as `R → ∞` with `L / R → ∞`, on even tori with `L ≥ 4` and for `U > 0`,
uniformly in `L` and `U`. -/
theorem theorem_1_3_two_hole_binding (d : Dim) :
    ∃ c C R₀ M₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < R₀ ∧ 0 < M₀ ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U →
      M₀ * polaronR d U ≤ L →
      c * polaronR d U ^ (-(2 : ℝ)) ≤ 2 * torusE d L U 1 - torusE d L U 2 - torusE d L U 0 ∧
      2 * torusE d L U 1 - torusE d L U 2 - torusE d L U 0 ≤ C * polaronR d U ^ (-(2 : ℝ)) ∧
      c * polaronR d U ^ (-(2 : ℝ)) ≤ 2 * torusF d L U 1 - torusF d L U 2 - torusF d L U 0 ∧
      2 * torusF d L U 1 - torusF d L U 2 - torusF d L U 0 ≤ C * polaronR d U ^ (-(2 : ℝ)) :=
  Phys.two_hole_binding d (faberKrahn d)

/-- **Theorem 1.3 (charge gap)**, as `R → ∞` with `L / R → ∞`, on even tori with `L ≥ 4` and for `U > 0`, uniformly
in `L` and `U`. -/
theorem theorem_1_3_charge_gap (d : Dim) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ M₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U →
      M₀ * polaronR d U ≤ L →
      |polaronR d U ^ 2 * (torusE d L U 1 + torusEPlus d L U - 2 * torusE d L U 0 -
          (U - 4 * d.toReal)) - 2 * oneHoleConst d.toNat| < ε :=
  Phys.charge_gap d (faberKrahn d) ε hε

/-- Theorem 1.3 with the thermodynamic limit taken first: for every `ε > 0`, at every fixed `U` that is large
enough for this `ε`, and for all sufficiently large even tori, `R² X_1` and `R² Y_1` are within `ε` of `C_1`,
and `R²` times the difference of the charge gap and
`U - 4d` is within `ε` of `2 C_1`. -/
theorem theorem_1_3_thermodynamic_first (d : Dim) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ U : ℝ, 0 < U → R₀ ≤ polaronR d U →
      ∀ᶠ L in atTop, ∀ [NeZero L], IsEvenTorusSize L →
        |polaronR d U ^ 2 * torusX d L U 1 - oneHoleConst d.toNat| < ε ∧
        |polaronR d U ^ 2 * torusY d L U 1 - oneHoleConst d.toNat| < ε ∧
        |polaronR d U ^ 2 * (torusE d L U 1 + torusEPlus d L U - 2 * torusE d L U 0 -
            (U - 4 * d.toReal)) - 2 * oneHoleConst d.toNat| < ε := by
  obtain ⟨R₁, M₁, hR₁, -, h₁⟩ := theorem_1_3_one_hole_asymptotic d ε hε
  obtain ⟨R₂, M₂, -, -, h₂⟩ := theorem_1_3_charge_gap d ε hε
  refine ⟨max R₁ R₂, lt_max_of_lt_left hR₁, fun U hU hR => ?_⟩
  filter_upwards [eventually_ge_atTop ⌈M₁ * polaronR d U⌉₊,
    eventually_ge_atTop ⌈M₂ * polaronR d U⌉₊] with L hL₁ hL₂ _ hL
  have h := h₁ L U hL hU ((le_max_left _ _).trans hR) (Nat.ceil_le.mp hL₁)
  exact ⟨h.1, h.2, h₂ L U hL hU ((le_max_right _ _).trans hR) (Nat.ceil_le.mp hL₂)⟩

/-- Two-hole binding at fixed coupling, the remark after Theorem 1.3: for every
`U ≥ U₀` the bounds hold on all sufficiently large even tori. The constants `c` and `C` do not
depend on `U`. The size from which the bounds hold may. -/
theorem theorem_1_3_binding_fixed_coupling (d : Dim) :
    ∃ c C U₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      ∀ᶠ L in atTop, ∀ [NeZero L], IsEvenTorusSize L →
        c * polaronR d U ^ (-(2 : ℝ)) ≤ 2 * torusE d L U 1 - torusE d L U 2 - torusE d L U 0 ∧
        2 * torusE d L U 1 - torusE d L U 2 - torusE d L U 0 ≤ C * polaronR d U ^ (-(2 : ℝ)) ∧
        c * polaronR d U ^ (-(2 : ℝ)) ≤ 2 * torusF d L U 1 - torusF d L U 2 - torusF d L U 0 ∧
        2 * torusF d L U 1 - torusF d L U 2 - torusF d L U 0 ≤ C * polaronR d U ^ (-(2 : ℝ)) := by
  obtain ⟨c, C, R₀, M₀, hc, hC, hR₀, -, h⟩ := theorem_1_3_two_hole_binding d
  refine ⟨c, C, 4 * R₀ ^ (d.toReal + 2), hc, hC, by positivity, fun U hU => ?_⟩
  have hUpos : 0 < U := lt_of_lt_of_le (by positivity) hU
  filter_upwards [eventually_ge_atTop ⌈M₀ * polaronR d U⌉₊] with L hL₁ _ hL
  exact h L U hL hUpos (Phys.polaronR_large d hR₀ hU) (Nat.ceil_le.mp hL₁)

/-- The optimal radius `r_*` of Section 1.4 exists and is unique. -/
theorem section_1_4_optimal_radius (d : Dim) :
    ∃! r : ℝ, 0 < r ∧ dropletEnergy d.toNat r = oneHoleConst d.toNat :=
  Phys.optimal_radius d.toNat (by cases d <;> simp [Dim.toNat])

/-- **Theorem 1.3 (pinned droplet)**. Let `r` be the optimal radius, which
exists and is unique by `section_1_4_optimal_radius`, and let the pin strength `lam > 0` be fixed. As `R → ∞` with
`L / R → ∞`, the vacancy probability and the expected net deficit of every ground state, pure or mixed, of
either pinned model, multiplied by `R^d` as densities on mesh cells of side `1 / R`, converge to `φ²` in
`L¹_loc`, uniformly in the state. The integrands are bounded and measurable on the cube, so these are finite
integrals (`pinned_integrand_integrable` in `Paper/Satisfiable.lean`). The expectation of the squared total spin of the lattice
ball, divided by the square of its number of sites, converges to `1 / 4`. -/
theorem theorem_1_3_pinned_droplet (d : Dim) (r : ℝ) (hr : 0 < r)
    (hopt : dropletEnergy d.toNat r = oneHoleConst d.toNat) (lam : ℝ) (hlam : 0 < lam) :
    ∃ φ : Space d.toNat → ℝ, IsGroundMode r φ ∧
      ∀ M ε : ℝ, 0 < M → 0 < ε → ∃ R₀ M₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧
        ∀ (m : Model) (L : ℕ) [NeZero L] (U : ℝ) (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
          IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ L →
          IsPinnedGroundState d L U m r lam ρ →
          (∫ y in spaceCube d.toNat M,
            |rescaled (polaronR d U) (fun x => stateExpect (vacancyOp x) ρ) y - φ y ^ 2|) < ε ∧
          (∫ y in spaceCube d.toNat M,
            |rescaled (polaronR d U) (fun x => stateExpect (deficitOp {x}) ρ) y - φ y ^ 2|) < ε ∧
          |stateExpect (totalSpinSq (pinRegion d L U r)) ρ / (pinRegion d L U r).card ^ 2 - 1 / 4| < ε :=
  Phys.pinned_droplet d (faberKrahn d) r hr hopt lam hlam

end HubbardCoexistence
