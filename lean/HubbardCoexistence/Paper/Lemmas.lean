-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.TheoremTwo
public import HubbardCoexistence.Phys.DropletState
public import HubbardCoexistence.Phys.DropletKinetic
public import HubbardCoexistence.Phys.PhaseMeasure
public import HubbardCoexistence.Phys.PhaseCells
public import HubbardCoexistence.Phys.HubLocal
public import HubbardCoexistence.Phys.MixedStates
public import HubbardCoexistence.Phys.SparseBound
public import HubbardCoexistence.Phys.OneHoleStability
public import HubbardCoexistence.Phys.CubeExtension
public import HubbardCoexistence.Phys.ExactEnsemble
public import HubbardCoexistence.Phys.OpenPlaquette
public import HubbardCoexistence.Phys.MeasureWidth
import HubbardCoexistence.Phys.FaberKrahn
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# The numbered lemmas and propositions of Sections 2 to 6

Real matrices on occupation configurations stand for the operators of `Defs.Fock` (`Phys.Bridge` proves the
identification for the Hubbard operator on every finite graph, and for the projected operator on finite bipartite
graphs with at most `|V|` holes; the tagged matrix is defined directly): `eHub G U n`, `eTag G U m`, `eTJ G J h`
are the bottoms `E`, `T_m`, `F_h` on a finite graph
`G`, `eFree G U` is the unrestricted bottom `G`, `kin` is the kinetic form `K` on the torus, `singletIn x y Q ψ` is the
singlet expectation on the pair `x, y` in the event `Q`. States are families of vectors in a real inner
product space, so mixed states are included.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence

open scoped BigOperators
open Phys

/-- **Lemma 2.1 (exclusion).** In a box with sides at most `m` and bounded aspect ratio, `r ≥ 2` vacancies cost
kinetic energy at least `c r / m^2`. The constant depends on `d` and the aspect ratio only. -/
theorem lemma_2_1_exclusion.{u} (d κ : ℕ) (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : ℕ) [NeZero L]
      (s : SignRule (Site d L)) (c₀ : Site d L) (ℓ : Fin d → ℕ) (m : ℕ) (ψ : TJConf (Site d L) → H),
      (∀ j, 1 ≤ ℓ j ∧ ℓ j ≤ L ∧ ℓ j ≤ m) → (∀ i j, ℓ i ≤ κ * ℓ j) →
      c / (m : ℝ) ^ 2 *
          ∑ η, (if 2 ≤ boxHoles c₀ ℓ η then (boxHoles c₀ ℓ η : ℝ) else 0) * ‖ψ η‖ ^ 2 ≤
        kinBox s c₀ ℓ ψ := by
  have hK := Phys.Exclusion.walkConst_pos d κ
  exact ⟨(2 * Phys.Exclusion.walkConst d κ)⁻¹, by positivity, fun H _ _ L _ s c₀ ℓ m ψ hℓ hκ =>
    Exclusion.box_exclusion_const hd s c₀ ℓ m ψ hℓ hκ⟩

open Classical in
/-- **Lemma 3.1 (exchange near a vacancy)**, on the torus, for `b ≥ 1` and `L ≥ 20 (b + 2)`. The constant depends
on `d` only. -/
theorem lemma_3_1_plaquette.{u} (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : ℕ) [NeZero L]
      (s : SignRule (Site d L)) (b : ℕ) (ψ : TJConf (Site d L) → H), 1 ≤ b → 20 * (b + 2) ≤ L →
      ∑ x : Site d L, ∑ i : Site d L, ∑ j : Site d L,
          (if (torusGraph d L).Adj i j ∧ Near b x i ∧ Near b x j then
            singletIn i j (fun η => η x = none) ψ else 0) ≤
        C * (b : ℝ) ^ (d + 2) * kin s (torusGraph d L) ψ :=
  ⟨OpenPlaquette.plaqConst d, OpenPlaquette.plaqConst_pos hd, fun _ _ _ _ _ s _ ψ hb hL =>
    OpenPlaquette.torus_transport hd s ψ hb hL⟩

/-- **Lemma 3.1**, on an open set: every finite set `S` of lattice sites, any number `h` of vacancies, and no
condition on the size. Every missing neighbour of a vacancy costs one unit, so the kinetic form is the hopping
form plus `2 d h` times the squared norm of `ψ`. -/
theorem lemma_3_1_open_set.{u} (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (S : Finset (Fin d → ℤ))
      (s : SignRule {x // x ∈ S}) (b h : ℕ) (ψ : TJConf {x // x ∈ S} → H), 1 ≤ b →
      SuppOn (fun η => (holes η).card = h) ψ →
      ∑ x : {x // x ∈ S}, ∑ i : {x // x ∈ S}, ∑ j : {x // x ∈ S},
          (if (regionGraph S).Adj i j ∧ (∀ k, |i.1 k - x.1 k| ≤ b) ∧ (∀ k, |j.1 k - x.1 k| ≤ b) then
            singletIn i j (fun η => η x = none) ψ else 0) ≤
        C * (b : ℝ) ^ (d + 2) * (qf (tjHopMat s (regionGraph S)) ψ + 2 * d * h * nsq ψ) :=
  ⟨OpenPlaquette.plaqConst d, OpenPlaquette.plaqConst_pos hd, fun _ _ _ S s _ _ ψ hb hψ =>
    OpenPlaquette.region_transport hd S s ψ hb hψ⟩

/-- **Proposition 3.2 (crossover)** for the projected model. -/
theorem prop_3_2_crossover (d : Dim) : ∃ R₀ C₁ c C : ℝ, 0 < R₀ ∧ 0 < C₁ ∧ 0 < c ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ), IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U →
      C₁ * polaronR d U ≤ L → 1 ≤ h → h ≤ torusSites d L →
      c * h * max (polaronR d U ^ (-(2 : ℝ))) (holeDensity d L h ^ ((2 : ℝ) / d.toReal)) ≤
        torusF d L U h - torusF d L U 0 + 2 * d.toReal * h ∧
      torusF d L U h - torusF d L U 0 + 2 * d.toReal * h ≤
        C * h * max (polaronR d U ^ (-(2 : ℝ))) (holeDensity d L h ^ ((2 : ℝ) / d.toReal)) :=
  tj_crossover d

/-- **Lemma 4.1**, equations (4.1) and (4.2), on every finite bipartite graph of bounded degree, for `U ≥ U₀` and
`h ≤ |V|`. -/
theorem lemma_4_1_density (Δ : ℕ) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (h : ℕ),
      DegLe G Δ → Bipartite G → U₀ ≤ U → h ≤ Fintype.card V →
      |eHub G U (Fintype.card V - h) - U * h / 2 - eTJ G (4 / U) h| ≤
          C * (Fintype.card V / U ^ 2 + h / U) ∧
        |eTag G U h - U * h / 2 - eTJ G (4 / U) h| ≤ C * Fintype.card V / U ^ 2 := by
  obtain ⟨U₁, C₁, hU₁, hC₁, h₁⟩ := density_hub Δ
  obtain ⟨U₂, C₂, -, hC₂, h₂⟩ := density_tag Δ
  refine ⟨max U₁ U₂, max C₁ C₂, lt_max_of_lt_left hU₁, lt_max_of_lt_left hC₁, ?_⟩
  intro V _ _ G _ U h hG hb hU hh
  have hU0 : 0 < U := hU₁.trans_le ((le_max_left _ _).trans hU)
  refine ⟨(h₁ V G U h hG hb ((le_max_left _ _).trans hU) hh).trans ?_,
    (h₂ V G U h hG hb ((le_max_right _ _).trans hU) hh).trans ?_⟩
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

/-- **Lemma 4.2 (adjacent tag numbers).** -/
theorem lemma_4_2_adjacent (Δ : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (j : ℕ),
      DegLe G Δ → 0 ≤ U → j < Fintype.card V →
      |eTag G U (j + 1) - eTag G U j - U / 2| ≤ C :=
  tag_adjacent Δ

/-- **Proposition 4.3 (a bound per hole).** -/
theorem prop_4_3_sparse (d : Dim) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ), IsEvenTorusSize L → U₀ ≤ U → 1 ≤ h → h ≤ torusSites d L →
      U * h / 2 + torusF d L U h - torusF d L U 0 - C * h * U ^ (-(2 : ℝ) / (d.toReal + 1)) ≤
          eTag (torusGraph d.toNat L) U h - eFree (torusGraph d.toNat L) U ∧
        torusE d L U h - torusE d L U 0 ≤
          U * h / 2 + torusF d L U h - torusF d L U 0 + C * h * U ^ (-(2 : ℝ) / (d.toReal + 1)) :=
  sparse_bound d

/-- **Proposition 5.1 (charge sectors)**, on every finite graph of bounded degree, for `U ≥ U₀` and `h ≤ |V|`. -/
theorem prop_5_1_charge_sector (Δ : ℕ) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (h : ℕ),
      DegLe G Δ → U₀ ≤ U → h ≤ Fintype.card V →
      eTag G U h - C * h / U ≤ eHub G U (Fintype.card V - h) :=
  charge_sector_bound Δ

/-- **Lemma 6.1 (measuring the local exchange)** on the torus, for any width `0 < w ≤ 1` of the measurement and
finitely many outcomes `ω`. In this order: the vacancy number is kept; the readings `r ω i` are nonnegative; the
total weight is one; the first and the second inequality of (6.1); the exchange in every cell is kept on average;
the reading error is at most `C w`, on average over the outcomes; inequality (6.2); and the entries of the spin matrices of a
window `W` that embeds into the torus change by at most `C |W| / (w l^d)`. -/
theorem lemma_6_1_measurement (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (l h : ℕ) (w : ℝ) (s : SignRule (Site d L)) (φ : TJConf (Site d L) → ℂ),
      1 ≤ l → 100 * l ≤ L → 0 < w → w ≤ 1 → SuppOn (fun η => (holes η).card = h) φ → nsq φ = 1 →
      ∃ (n : ℕ) (Ψ : Fin n → TJConf (Site d L) → ℂ) (r : Fin n → (Fin d → Fin (L + 1)) → ℝ),
        (∀ ω, SuppOn (fun η => (holes η).card = h) (Ψ ω)) ∧ (∀ ω i, 0 ≤ r ω i) ∧
        (∑ ω, nsq (Ψ ω)) = 1 ∧
        (∀ ω, torEnergy (vacAmp (Ψ ω)) ≤ kin s (torusGraph d L) (Ψ ω)) ∧
        (∑ ω, kin s (torusGraph d L) (Ψ ω)) ≤
          (Real.sqrt (kin s (torusGraph d L) φ) + C * Real.sqrt h / (w * (l : ℝ) ^ d)) ^ 2 ∧
        (∀ i, ∑ ω, cellSinglets l i (Ψ ω) = cellSinglets l i φ) ∧
        (∀ i, ∑ ω, |cellSinglets l i (Ψ ω) - r ω i * cellCard d L l i * nsq (Ψ ω)| ≤
          C * w * cellCard d L l i) ∧
        (∑ ω, ∑ x, vacProb x (Ψ ω) * r ω (torCell l x)) ≤
          C * (l : ℝ) ^ 2 * kin s (torusGraph d L) φ + C * w * h ∧
        ∀ (x : Site d L) (W : Window d) (σ τ : W → Fin 2),
          (Function.Injective fun i : W => toTorus L i.1) →
          ‖∑ ω, windowMat (Ψ ω) x W σ τ - windowMat φ x W σ τ‖ ≤ C * W.card / (w * (l : ℝ) ^ d) :=
  torus_measurement_width d hd

/-- **Lemma 6.1** in an open cube with one vacancy, with readings of width `1 / n`. In every cell the weighted mean
of the readings is close to the exchange of `ψ`, and the readings exceed the exchange density only a little on
average. This is weaker than the bound on the mean absolute error in `lemma_6_1_measurement`. -/
theorem lemma_6_1_open_cube (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (l m n : ℕ) (s : SignRule {x // x ∈ latBox (0 : Fin d → ℤ) fun _ => m})
      (ψ : TJConf {x // x ∈ latBox (0 : Fin d → ℤ) fun _ => m} → ℝ) (k : ℝ),
      2 ≤ l → l ≤ m → 1 ≤ n → SuppOn (fun η => (holes η).card = 1) ψ → nsq ψ = 1 →
      k = qf (tjHopMat s (regionGraph (latBox (0 : Fin d → ℤ) fun _ => m))) ψ + 2 * d →
      ∃ (N : ℕ) (v : Fin N → (Fin d → ℤ) →₀ ℝ) (r : Fin N → (Fin d → Fin (m + 1)) → ℝ),
        (∀ ω x, 0 ≤ v ω x) ∧ (∀ ω, (v ω).support ⊆ latBox 0 fun _ => m) ∧ (∀ ω i, 0 ≤ r ω i) ∧
        (∑ ω, ∑ x ∈ latBox (0 : Fin d → ℤ) (fun _ => m), v ω x ^ 2) = 1 ∧
        (∑ ω, latEnergy (v ω)) ≤ (Real.sqrt k + C * n / (l : ℝ) ^ d) ^ 2 ∧
        (∑ ω, ∑ x ∈ latBox (0 : Fin d → ℤ) (fun _ => m), v ω x ^ 2 * r ω (cellOf l m x)) ≤
          C * (l : ℝ) ^ 2 * k + C / n ∧
        ∀ i, (cellSites d l m i).Nonempty →
          |(∑ ω, (∑ x ∈ latBox (0 : Fin d → ℤ) (fun _ => m), v ω x ^ 2) * r ω i) -
              cellExchange d l m i ψ| ≤ C / n ∧
          (∑ ω, (∑ x ∈ latBox (0 : Fin d → ℤ) (fun _ => m), v ω x ^ 2) *
              max 0 (r ω i - exchangeDensity d)) ≤ C / n + C / l :=
  exchange_measurement d hd

/-- **Lemma 4.1**, ground states: every ground state of the Hubbard model with `h` holes is close to a projected
ensemble with exactly `h` vacancies and almost minimal energy, for `U ≥ U₀`; the entries of the translation averages of the
spin matrices of a window `W` that embeds into the torus differ by at most `C |W| / U`. -/
theorem lemma_4_1_ground_states (d : Dim) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ) (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
      IsEvenTorusSize L → U₀ ≤ U → h ≤ torusSites d L → IsTorusGround d L .hubbard U h ρ →
      ∃ (n : ℕ) (Φ : Fin n → TJConf (Site d.toNat L) → ℂ),
        (∀ ω, SuppOn (fun η => (holes η).card = h) (Φ ω)) ∧ ∑ ω, nsq (Φ ω) = 1 ∧
        (∑ ω, qf (tjMat (stdSign _) (torusGraph d.toNat L) (exchangeJ U)) (Φ ω)) ≤
          torusF d L U h + C * ((torusSites d L : ℝ) / U ^ 2 + h / U) ∧
        ∀ (W : Window d.toNat) (σ τ : W → Fin 2), (Function.Injective fun x : W => toTorus L x.1) →
          ‖torusFamily ρ W σ τ -
              ((L : ℂ) ^ d.toNat)⁻¹ * ∑ x, ∑ ω, windowMat (Φ ω) x W σ τ‖ ≤ C * W.card / U :=
  ground_exact_ensemble d

/-- The Faber--Krahn inequality, which gives the variational principle (6.3): among bounded open sets of given
volume the ball has the smallest first Dirichlet eigenvalue. -/
theorem section_6_2_faber_krahn (d : ℕ) (hd : 1 ≤ d) : FaberKrahn d :=
  Phys.FaberKrahn.faber_krahn hd

/-- **Proposition 6.2**, lower bound, for large `R` and cubes with side between `M₀ R` and `M R`, any fixed `0 < M₀`. -/
theorem prop_6_2_lower (d : ℕ) (hd : 2 ≤ d) (M₀ : ℝ) (hM₀ : 0 < M₀) (M : ℕ) (η : ℝ)
    (hη : 0 < η) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (R : ℝ) (m : ℕ), R₀ ≤ R → M₀ * R ≤ m → (m : ℝ) ≤ M * R →
      oneHoleConst d - η ≤ R ^ 2 * openExcess (latBox (0 : Fin d → ℤ) fun _ => m) (R ^ (d + 2))⁻¹ :=
  one_hole_box_small d hd (section_6_2_faber_krahn d (by omega)) M₀ hM₀ M η hη

/-- **Proposition 6.2**, stability, for large `R` and cubes centred at zero with `k ≤ M R`. Let a normalized one-vacancy
ensemble have its vacancy in the optimal ball up to probability `δ`, and let its scaled excess energy be at most `C_1 + δ`.
Then its vacancy density is close to the density of the ground mode, and its scaled kinetic and exchange costs are close to
`λ_1(B_r)` and `a |B_r|`. The sum over lattice points is a discrete form of the `L¹` distance of the rescaled densities. No
clearance between the ball and the boundary of the cube is needed. -/
theorem prop_6_2_stability (d : ℕ) (hd : 2 ≤ d) (r : ℝ) (hr : 0 < r)
    (hopt : dropletEnergy d r = oneHoleConst d) (φ : Space d → ℝ) (hφ : IsGroundMode r φ) (M : ℕ)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧
      ∀ (n k : ℕ) (R : ℝ) (s : SignRule {x // x ∈ ctrCube d k})
        (ψ : TJConf {x // x ∈ ctrCube d k} → EuclideanSpace ℝ (Fin n)),
        R₀ ≤ R → (k : ℝ) ≤ M * R → IsDropletState R r δ ψ →
        R ^ 2 * (qf (tjMat s (regionGraph (ctrCube d k)) (R ^ (d + 2))⁻¹) ψ -
            eTJ (regionGraph (ctrCube d k)) (R ^ (d + 2))⁻¹ 0 + 2 * d) ≤ oneHoleConst d + δ →
        ∑ x ∈ ctrCube d k, |cubeProb ψ x -
            φ (WithLp.toLp 2 fun j => (x j : ℝ) / R) ^ 2 / R ^ d| ≤ η ∧
          |R ^ 2 * (qf (tjHopMat s (regionGraph (ctrCube d k))) ψ + 2 * d) -
              dirichletEig 1 (Metric.ball (0 : Space d) r)| ≤ η ∧
          |(exMax (regionGraph (ctrCube d k)) - qf (exchangeMat (regionGraph (ctrCube d k))) ψ) / R ^ d -
              exchangeDensity d * (MeasureTheory.volume (Metric.ball (0 : Space d) r)).toReal| ≤ η :=
  one_hole_stability_any d hd (section_6_2_faber_krahn d (by omega)) r hr hopt φ hφ M η hη

end HubbardCoexistence
