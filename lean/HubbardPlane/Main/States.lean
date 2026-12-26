-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Defs
public import HubbardPlane.Main.Kinetic
public import HubbardDoping.Defs
public import HubbardCoexistence.Phys.Bridge
public import HubbardCoexistence.Phys.MixedStates
import HubbardCoexistence.Phys.Compare.Transfer
import HubbardCoexistence.Phys.DropletFinal
import HubbardCoexistence.Phys.PhaseSplit.Energy

/-! # Theorem 2.1 on Fock space -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardCoexistence HubbardCoexistence.Phys HubbardDoping
open scoped BigOperators InnerProductSpace

/-! ### The amplitudes of a vector without double occupation -/

section Amplitudes

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The amplitudes of a vector on the configurations of holes and spins, with the signs `g`. -/
def holeAmp (g : TJConf V → ℝ) (ψ : Fock (V × Fin 2)) (η : TJConf V) : ℂ := (g η : ℂ) * ψ (emb η)

/-- A sum over occupation sets, if the terms with a doubly occupied site vanish. -/
lemma sum_emb {β : Type*} [AddCommMonoid β] (F : Finset (V × Fin 2) → β) (hF : ∀ S, ¬NoDouble S → F S = 0) :
    ∑ S, F S = ∑ η : TJConf V, F (emb η) :=
  (Fintype.sum_of_injective emb emb_injective _ _
    (fun S hS => hF S fun hd => hS (exists_emb_of_noDouble hd)) fun _ => rfl).symm

omit [DecidableEq V] in
lemma norm_holeAmp {g : TJConf V → ℝ} (hg : ∀ η, g η * g η = 1) (ψ : Fock (V × Fin 2)) (η : TJConf V) :
    ‖holeAmp g ψ η‖ ^ 2 = ‖ψ (emb η)‖ ^ 2 := norm_sign_mul (hg η) _

lemma nsq_holeAmp {g : TJConf V → ℝ} (hg : ∀ η, g η * g η = 1) {ψ : Fock (V × Fin 2)}
    (hψ : ψ ∈ projectedSpace V) : nsq (holeAmp g ψ) = ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Eq.trans ?_ (sum_emb (fun S => ‖ψ S‖ ^ 2) fun S hS => by simp [hψ S hS]).symm
  exact Finset.sum_congr rfl fun η _ => norm_holeAmp hg ψ η

/-- The hopping energy of a vector is the quadratic form of the hopping matrix of the holes. -/
lemma inner_hopping {G : SimpleGraph V} {g : TJConf V → ℝ} (hg : IsVacancyGauge G g) [DecidableRel G.Adj]
    {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ projectedSpace V) :
    (⟪ψ, (projectionOp V * hoppingOp G * projectionOp V) ψ⟫_ℂ).re = qf (tjMat (stdSign V) G 0) (holeAmp g ψ) := by
  have h0 : tJOp G 0 = projectionOp V * hoppingOp G * projectionOp V := by simp [tJOp]
  rw [← h0, PiLp.inner_apply, Complex.re_sum]
  refine (sum_emb (fun S => (⟪ψ S, tJOp G 0 ψ S⟫_ℂ).re) fun S hS => by simp [hψ S hS]).trans ?_
  unfold qf
  refine Finset.sum_congr rfl fun η' _ => ?_
  rw [tJOp_apply hg 0 hψ η', inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [holeAmp, Complex.inner, RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The projection onto the event that both spin states at `x` are empty. -/
lemma empty_apply (x : V) (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    ((1 - create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2))) *
      (1 - create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2)))) ψ S =
      if (x, (0 : Fin 2)) ∈ S ∨ (x, (1 : Fin 2)) ∈ S then 0 else ψ S := by
  rw [Module.End.mul_apply, LinearMap.sub_apply, PiLp.sub_apply, Module.End.one_apply, create_annihilate_self_apply,
    LinearMap.sub_apply, PiLp.sub_apply, Module.End.one_apply, create_annihilate_self_apply]
  by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S <;> simp [h0, h1]

end Amplitudes

section Vectors

variable {L : ℕ} [NeZero L]

/-- The expectation of `p_x` is the probability of a hole at `x`. -/
lemma expect_holeOp {g : TJConf (Site 2 L) → ℝ} (hg : ∀ η, g η * g η = 1) {ψ : Fock (Site 2 L × Fin 2)}
    (hψ : ψ ∈ projectedSpace (Site 2 L)) (x : Site 2 L) : expect (holeOp x) ψ = vacProb x (holeAmp g ψ) := by
  unfold expect vacProb holeOp
  rw [PiLp.inner_apply, Complex.re_sum]
  refine (sum_emb (fun S => (⟪ψ S, ((1 - create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2))) *
    (1 - create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2)))) ψ S⟫_ℂ).re) fun S hS => by simp [hψ S hS]).trans ?_
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [empty_apply, norm_holeAmp hg]
  by_cases h : η x = none
  · rw [ite_eq_right (by simp [h]), ite_eq_left h]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (ψ (emb η))
  · obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.mp h
    have h1 : (x, (0 : Fin 2)) ∈ emb η ∨ (x, (1 : Fin 2)) ∈ emb η := by
      rcases (by decide : ∀ τ : Fin 2, τ = 0 ∨ τ = 1) σ with rfl | rfl <;> simp [hσ]
    rw [ite_eq_left h1, ite_eq_right h, inner_zero_right, Complex.zero_re]

/-- The amplitudes of a vector with `h` holes. -/
lemma suppOn_holeAmp (g : TJConf (Site 2 L) → ℝ) {h : ℕ} (hh : h ≤ torusSites .d2 L) {ψ : Fock (Site 2 L × Fin 2)}
    (hψ : ψ ∈ electronSector (Site 2 L × Fin 2) (torusSites .d2 L - h)) :
    SuppOn (fun η => (holes η).card = h) (holeAmp g ψ) := by
  intro η hη
  have h1 : (emb η).card + (holes η).card = Fintype.card (Site 2 L) := Compare.card_emb η
  have h2 : Fintype.card (Site 2 L) = torusSites .d2 L := card_site_dim .d2 L
  have h3 : ¬(holes η).card = h := hη
  have h4 : ψ (emb η) = 0 := hψ _ (by omega)
  rw [holeAmp, h4, mul_zero]

/-- The expectation of `K` in a unit vector with `h` holes. -/
lemma expect_kineticOp (hL : 3 ≤ L) {g : TJConf (Site 2 L) → ℝ} (hg : IsVacancyGauge (torusGraph 2 L) g) {h : ℕ}
    (hh : h ≤ torusSites .d2 L) {ψ : Fock (Site 2 L × Fin 2)} (hψ : ψ ∈ projectedSpace (Site 2 L))
    (hψ' : ψ ∈ electronSector (Site 2 L × Fin 2) (torusSites .d2 L - h)) (h1 : ‖ψ‖ = 1) :
    expect (kineticOp L h) ψ = kin (stdSign (Site 2 L)) (torusGraph 2 L) (holeAmp g ψ) := by
  have h2 := Split.qf_tj hL (stdSign (Site 2 L)) 0 h (suppOn_holeAmp g hh hψ')
  rw [nsq_holeAmp hg.sq_one hψ, h1] at h2
  have h3 : (⟪ψ, ((4 * h : ℝ) : ℂ) • ψ⟫_ℂ).re = 4 * h := by
    rw [inner_smul_right, Complex.re_ofReal_mul]
    have h4 : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) ψ
    rw [h4, h1]
    ring
  unfold expect kineticOp
  rw [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, inner_add_right, Complex.add_re,
    inner_hopping hg hψ, h2, h3]
  push_cast
  ring

end Vectors

/-! ### States as mixtures of vectors -/

/-- The ground energy of the zero operator is zero. -/
lemma groundEnergy_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Submodule ℂ (Fock ι)) :
    groundEnergy (0 : Module.End ℂ (Fock ι)) K = 0 := by
  unfold groundEnergy
  have h : {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, (0 : Module.End ℂ (Fock ι)) ψ⟫_ℂ).re} ⊆ {0} := by
    rintro r ⟨ψ, -, -, rfl⟩
    simp
  rcases Set.subset_singleton_iff_eq.1 h with h1 | h1
  · rw [h1, Real.sInf_empty]
  · rw [h1, csInf_singleton]

/-- Every state that is carried by a subspace is a mixture of unit vectors of the subspace. -/
lemma state_mixture {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Submodule ℂ (Fock ι)) (ρ : Module.End ℂ (Fock ι))
    (h1 : ρ.IsPositive) (h2 : LinearMap.trace ℂ (Fock ι) ρ = 1) (h3 : LinearMap.range ρ ≤ K) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (ψ : Fin n → Fock ι), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, ψ i ∈ K ∧ ‖ψ i‖ = 1) ∧
      ρ = ∑ i, (w i : ℂ) • pureOp (ψ i) := by
  obtain ⟨n, w, ψ, hw, hsum, hψ, hρ⟩ := ground_state_mixture 0 K ρ
    ⟨h1, h2, h3, by rw [groundEnergy_zero, stateExpect, zero_mul, map_zero, Complex.zero_re]⟩
  exact ⟨n, w, ψ, hw, hsum, fun i => ⟨(hψ i).1, (hψ i).2.1⟩, hρ⟩

/-- **Theorem 2.1.** For all `M₀ ≥ 1` and `0 < ζ < 1` there are `ε₀, C₁, Q₀ > 0` such that for all `0 < ε ≤ ε₀`, even
`L ≥ 4` with `L ≥ C₁ / ε`, `0 < μ ≤ M₀ ε²` and every set `Ω` of sites, every state, pure or mixed, with `1 ≤ h ≤ N`
holes and no doubly occupied site satisfies `⟨K⟩ + Q₀ ε² ∑_{x ∉ Ω} ⟨p_x⟩ ≥ (μ - ζ ε²) h - (1 + ζ) L_{1,2} μ² |Ω|`.
Here `K = Π V_hop Π + 4 h`, so that 4 is added to the hopping energy for each hole, and `L_{1,2} = 1 / (8π)`. -/
theorem theorem_2_1 (M₀ ζ : ℝ) (hM : 1 ≤ M₀) (hζ : 0 < ζ) (hζ' : ζ < 1) :
    ∃ ε₀ C₁ Q₀ : ℝ, 0 < ε₀ ∧ 0 < C₁ ∧ 0 < Q₀ ∧ ∀ (ε : ℝ) (L : ℕ) [NeZero L] (μ : ℝ) (Ω : Finset (Site 2 L)) (h : ℕ)
      (ρ : Module.End ℂ (Fock (Site 2 L × Fin 2))), 0 < ε → ε ≤ ε₀ → C₁ / ε ≤ L → 0 < μ → μ ≤ M₀ * ε ^ 2 →
      IsEvenTorusSize L → 1 ≤ h → h ≤ torusSites .d2 L → IsHoleState L h ρ →
      (μ - ζ * ε ^ 2) * h - (1 + ζ) * L12 * μ ^ 2 * Ω.card ≤
        stateExpect (kineticOp L h) ρ + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, stateExpect (holeOp x) ρ := by
  obtain ⟨ε₀, C₁, Q₀, hε₀, hC₁, hQ₀, H⟩ := kinetic_sharp M₀ ζ hM hζ hζ'
  refine ⟨ε₀, C₁, Q₀, hε₀, hC₁, hQ₀, ?_⟩
  intro ε L _ μ Ω h ρ hε hεle hL hμ hμM hev _ hh hρ
  have hL3 : 3 ≤ L := by have := hev.1; omega
  obtain ⟨g, hg1, hg2, hg3⟩ := vacancy_gauge (torusGraph 2 L) (torus_bipartite 2 L hev.2)
    (stdSign (Site 2 L × Fin 2)) (stdSign (Site 2 L))
  have hg : IsVacancyGauge (torusGraph 2 L) g := ⟨hg1, hg2, hg3⟩
  obtain ⟨n, w, ψ, hw, hsum, hψ, hdec⟩ := state_mixture _ ρ hρ.1 hρ.2.1 hρ.2.2
  -- the bound for every vector of the mixture
  have key : ∀ i, (μ - ζ * ε ^ 2) * h - (1 + ζ) * L12 * μ ^ 2 * Ω.card ≤
      expect (kineticOp L h) (ψ i) + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, expect (holeOp x) (ψ i) := by
    intro i
    obtain ⟨hK, h1⟩ := hψ i
    obtain ⟨hP, hE⟩ := Submodule.mem_inf.1 hK
    have hk := H ε L μ Ω (holeAmp g (ψ i)) hε hεle hL hμ hμM
    rw [Split.sum_vacProb h (suppOn_holeAmp g hh hE), nsq_holeAmp hg1 hP, h1, one_pow, mul_one, mul_one] at hk
    rw [expect_kineticOp hL3 hg hh hP hE h1, Finset.sum_congr rfl fun x _ => expect_holeOp hg1 hP x]
    exact hk
  -- the mean over the mixture
  have h2 : stateExpect (kineticOp L h) ρ + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, stateExpect (holeOp x) ρ =
      ∑ i, w i * (expect (kineticOp L h) (ψ i) + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, expect (holeOp x) (ψ i)) := by
    rw [hdec]
    simp only [DropletFinal.stateExpect_mixture, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    ring
  rw [h2]
  calc (μ - ζ * ε ^ 2) * h - (1 + ζ) * L12 * μ ^ 2 * Ω.card
      = ∑ i, w i * ((μ - ζ * ε ^ 2) * h - (1 + ζ) * L12 * μ ^ 2 * Ω.card) := by
        rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (key i) (hw i)

end HubbardPlane
