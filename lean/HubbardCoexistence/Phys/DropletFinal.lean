-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.GroundMode
public import HubbardCoexistence.Phys.DropletKinetic
public import HubbardCoexistence.Phys.DropletState
public import HubbardCoexistence.Phys.PinnedLocal
public import HubbardCoexistence.Phys.PinnedHubbard
public import HubbardCoexistence.Phys.MixedStates
public import HubbardCoexistence.Phys.BallModes.Riemann
import Mathlib

/-! # The pinned droplet (Theorem 1.3, last part)

A ground vector of the pinned problem gives a droplet ensemble on a centred cube (`PinnedLocal`,
`PinnedHubbard`), whose kinetic energy is almost the first eigenvalue (`DropletKinetic`) and whose profile
and spins are therefore those of the ground mode (`DropletState`). The estimates are convex in the state,
so they pass to mixtures. A sum over lattice points becomes an integral over mesh cells of side `1/R`. -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace DropletFinal

open Modes

/-! ### From lattice sums to integrals -/

section Integral

variable {d : ℕ}

lemma integrable_step {R : ℝ} (hR : 0 < R) (g : (Fin d → ℤ) → ℝ) (S : Finset (Fin d → ℤ))
    (hS : ∀ x, g x ≠ 0 → x ∈ S) : Integrable fun y : Space d => g (latFloor R y) := by
  have hfin : ∀ x, volume {y : Space d | latFloor R y = x} ≠ ⊤ := by
    intro x h
    have := volume_cell hR x
    rw [measureReal_def, h] at this
    simp only [ENNReal.toReal_top] at this
    exact (inv_pos.2 (pow_pos hR d)).ne this
  have h1 : (fun y : Space d => g (latFloor R y)) =
      fun y => ∑ x ∈ S, {y : Space d | latFloor R y = x}.indicator (fun _ => g x) y := by
    funext y
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra h2
      exact h (hS _ h2)
  rw [h1]
  exact integrable_finsetSum _ fun x _ =>
    (integrable_indicator_iff (measurableSet_cell R x)).2 (integrableOn_const (hfin x))

lemma mem_ctrCube {k : ℕ} {x : Fin d → ℤ} (h : ∀ j, |x j| ≤ k) : x ∈ ctrCube d k := by
  unfold ctrCube latBox
  simp only [Fintype.mem_piFinset, Finset.mem_Ico]
  intro j
  have := abs_le.1 (h j)
  push_cast
  constructor <;> linarith [this.1, this.2]

/-- The cells that meet the cube `[-M, M]^d` have their lattice points in the centred lattice cube. -/
lemma latFloor_mem {R M : ℝ} {k : ℕ} (hR : 1 ≤ R) (hk : (M + 1) * R ≤ k) {y : Space d}
    (hy : y ∈ spaceCube d M) : latFloor R y ∈ ctrCube d k := by
  refine mem_ctrCube fun j => ?_
  have h1 := Int.floor_le (R * y j)
  have h2 := Int.lt_floor_add_one (R * y j)
  have h3 := abs_le.1 (hy j)
  have h4 : R * y j ≤ R * M := mul_le_mul_of_nonneg_left h3.2 (by linarith)
  have h5 : R * -M ≤ R * y j := mul_le_mul_of_nonneg_left h3.1 (by linarith)
  have h6 : |((⌊R * y j⌋ : ℤ) : ℝ)| ≤ (k : ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith
  change |⌊R * y j⌋| ≤ (k : ℤ)
  exact_mod_cast h6

lemma dist_latPt_floor {R : ℝ} (hR : 0 < R) (y : Space d) :
    dist (latPt R (latFloor R y)) y ≤ d / R := by
  have h : ∀ j, |latPt R (latFloor R y) j - y j| ≤ 1 / R := by
    intro j
    have h1 := Int.floor_le (R * y j)
    have h2 := Int.lt_floor_add_one (R * y j)
    have h3 : latPt R (latFloor R y) j - y j = ((⌊R * y j⌋ : ℤ) - R * y j) / R := by
      simp only [latPt_apply, latFloor]; field_simp
    rw [h3, abs_div, abs_of_pos hR]
    refine div_le_div_of_nonneg_right ?_ hR.le
    rw [abs_le]
    constructor <;> linarith
  rw [dist_eq_norm]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ j, ‖(latPt R (latFloor R y) - y) j‖ ^ 2 ≤ ∑ _j : Fin d, (1 / R) ^ 2 :=
        Finset.sum_le_sum fun j _ => by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
    _ = d * (1 / R) ^ 2 := by simp
    _ ≤ (d : ℝ) ^ 2 * (1 / R) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · simp [h0]
        · have : (1 : ℝ) ≤ d := by exact_mod_cast h0
          nlinarith
    _ = (d / R) ^ 2 := by ring

lemma volume_spaceCube_lt (M : ℝ) : volume (spaceCube d M) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono fun y hy => ?_)
    (measure_closedBall_lt_top (x := (0 : Space d)) (r := √(d * M ^ 2)))
  rw [mem_closedBall_zero_iff]
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ j, ‖y j‖ ^ 2 ≤ ∑ _j : Fin d, M ^ 2 := Finset.sum_le_sum fun j _ => by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy j) 2
    _ = d * M ^ 2 := by simp

/-- A lattice density that is close to the samples of `g` in `ℓ¹` is close to `g` in `L¹` on the cube. -/
lemma integral_rescaled_le {L k : ℕ} {R M A ω : ℝ} (hR : 1 ≤ R) (hk : (M + 1) * R ≤ k)
    (f : Site d L → ℝ) (g : Space d → ℝ)
    (hω : ∀ y, |g (latPt R (latFloor R y)) - g y| ≤ ω)
    (hA : ∑ x ∈ ctrCube d k, |f (toTorus L x) - g (latPt R x) / R ^ d| ≤ A) :
    ∫ y in spaceCube d M, |rescaled R f y - g y| ≤ A + ω * volume.real (spaceCube d M) := by
  have hR0 : 0 < R := by linarith
  have hRd : 0 < R ^ d := by positivity
  set e : (Fin d → ℤ) → ℝ := fun x =>
    if x ∈ ctrCube d k then R ^ d * |f (toTorus L x) - g (latPt R x) / R ^ d| else 0 with he
  have he0 : ∀ x, 0 ≤ e x := fun x => by
    simp only [he]; split_ifs <;> positivity
  have hsupp : ∀ x, e x ≠ 0 → x ∈ ctrCube d k := fun x hx => by
    by_contra h
    exact hx (by simp only [he, h, ite_false])
  have hint : Integrable fun y : Space d => e (latFloor R y) := integrable_step hR0 e _ hsupp
  have hval : ∫ y : Space d, e (latFloor R y) ≤ A := by
    rw [integral_step hR0 e _ hsupp,
      tsum_eq_sum (s := ctrCube d k) fun x hx => by_contra fun h => hx (hsupp x h),
      div_le_iff₀ hRd]
    calc ∑ x ∈ ctrCube d k, e x
        = ∑ x ∈ ctrCube d k, R ^ d * |f (toTorus L x) - g (latPt R x) / R ^ d| :=
          Finset.sum_congr rfl fun x hx => by simp only [he, hx, ite_true]
      _ = (∑ x ∈ ctrCube d k, |f (toTorus L x) - g (latPt R x) / R ^ d|) * R ^ d := by
          rw [← Finset.mul_sum, mul_comm]
      _ ≤ A * R ^ d := mul_le_mul_of_nonneg_right hA hRd.le
  have hconst : IntegrableOn (fun _ : Space d => ω) (spaceCube d M) :=
    integrableOn_const (volume_spaceCube_lt M).ne
  have hmeas : MeasurableSet (spaceCube d M) := by
    have : spaceCube d M = ⋂ j, {y : Space d | |y j| ≤ M} := by ext y; simp [spaceCube]
    rw [this]
    refine MeasurableSet.iInter fun j => (isClosed_le ?_ continuous_const).measurableSet
    fun_prop
  calc ∫ y in spaceCube d M, |rescaled R f y - g y|
      ≤ ∫ y in spaceCube d M, (e (latFloor R y) + ω) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => abs_nonneg _)
          (hint.integrableOn.add hconst) ?_
        filter_upwards [ae_restrict_mem hmeas] with y hy
        have hmem := latFloor_mem hR hk hy
        have h1 : e (latFloor R y) = |rescaled R f y - g (latPt R (latFloor R y))| := by
          simp only [he, hmem, ite_true]
          rw [← abs_of_pos hRd, ← abs_mul, abs_of_pos hRd, mul_sub, mul_div_cancel₀ _ hRd.ne']
          rfl
        rw [h1]
        exact (abs_sub_le _ (g (latPt R (latFloor R y))) _).trans (by linarith [hω y])
    _ = (∫ y in spaceCube d M, e (latFloor R y)) + ω * volume.real (spaceCube d M) := by
        rw [integral_add hint.integrableOn hconst, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ A + ω * volume.real (spaceCube d M) := by
        have := setIntegral_le_integral (s := spaceCube d M) hint
          (Filter.Eventually.of_forall fun y => he0 _)
        linarith

/-- The squared ground mode is uniformly continuous. -/
lemma mode_sq_close {r : ℝ} {φ : Space d → ℝ} (hφ : IsGroundMode r φ) {ω : ℝ} (hω : 0 < ω) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ y : Space d,
      |φ (latPt R (latFloor R y)) ^ 2 - φ y ^ 2| ≤ ω := by
  obtain ⟨hc, -, h0, -⟩ := hφ
  have hsupp : HasCompactSupport fun y => φ y ^ 2 :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Space d) r) fun x hx => by
      rw [h0 x fun h => hx (Metric.ball_subset_closedBall h), zero_pow two_ne_zero]
  have hu : UniformContinuous fun y => φ y ^ 2 :=
    hsupp.uniformContinuous_of_continuous (hc.pow 2)
  obtain ⟨t, ht, hclose⟩ := Metric.uniformContinuous_iff.1 hu ω hω
  refine ⟨max 1 ((d + 1) / t), le_max_left _ _, fun R hR y => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have h2 := (div_le_iff₀ ht).1 ((le_max_right _ _).trans hR)
  have h3 : dist (latPt R (latFloor R y)) y < t :=
    (dist_latPt_floor hR0 y).trans_lt (by rw [div_lt_iff₀ hR0]; linarith)
  exact (hclose h3).le

end Integral

/-! ### Ground vectors and mixtures -/

/-- Monotonicity in the allowed mass outside the ball. -/
lemma isDropletState_mono {d k : ℕ} {H : Type*} [NormedAddCommGroup H] {R r δ δ' : ℝ}
    {ψ : TJConf {x // x ∈ ctrCube d k} → H} (h : IsDropletState R r δ ψ) (hδ : δ ≤ δ') :
    IsDropletState R r δ' ψ := ⟨h.1, h.2.1, h.2.2.trans hδ⟩

lemma pairSinglets_nonneg {d k : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ρ : ℝ)
    (ψ : TJConf {x // x ∈ ctrCube d k} → H) : 0 ≤ pairSinglets ρ ψ := by
  unfold pairSinglets singletIn
  refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => ?_
  split_ifs
  · exact Finset.sum_nonneg fun η _ => by split_ifs <;> positivity
  · exact le_rfl

/-- The vacancy profile, the deficit profile and the squared spin of a pinned state are within `η` of those
of the ground mode. -/
def IsClose (d : Dim) (L : ℕ) [NeZero L] (U r : ℝ) (φ : Space d.toNat → ℝ) (k : ℕ) (η : ℝ)
    (E : Module.End ℂ (Fock (Site d.toNat L × Fin 2)) → ℝ) : Prop :=
  let R := polaronR d U
  (∑ x ∈ ctrCube d.toNat k, |E (vacancyOp (toTorus L x)) - φ (latPt R x) ^ 2 / R ^ d.toNat|) ≤ η ∧
  (∑ x ∈ ctrCube d.toNat k, |E (deficitOp {toTorus L x}) - φ (latPt R x) ^ 2 / R ^ d.toNat|) ≤ η ∧
  |E (totalSpinSq (pinRegion d L U r)) / ((pinRegion d L U r).card : ℝ) ^ 2 - 1 / 4| ≤ η

/-- What a droplet ensemble gives for the ground vector. -/
lemma isClose_of_hasDroplet (d : Dim) (hFK : FaberKrahn d.toNat) (r : ℝ) (hr : 0 < r)
    (hopt : dropletEnergy d.toNat r = oneHoleConst d.toNat) (φ : Space d.toNat → ℝ)
    (hφ : IsGroundMode r φ) (M : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧
      ∀ (L : ℕ) [NeZero L] (U : ℝ) (ψ : Fock (Site d.toNat L × Fin 2)) (k : ℕ),
        R₀ ≤ polaronR d U → (r + 2) * polaronR d U ≤ k → (k : ℝ) ≤ M * polaronR d U →
        HasDroplet d L U r δ k ψ → IsClose d L U r φ k (2 * η) fun A => expect A ψ := by
  have hd := Crossover.dim_two_le d
  obtain ⟨δ₁, R₁, hδ₁, hR₁, hstate⟩ := droplet_state d.toNat hd r hr φ hφ M η hη
  obtain ⟨δ₂, R₂, hδ₂, hR₂, hkin⟩ := droplet_kinetic d.toNat hd hFK r hr hopt M δ₁ hδ₁
  refine ⟨min (min δ₁ δ₂) η, max R₁ R₂, by positivity, by positivity, ?_⟩
  intro L _ U ψ k hR hk hkM hdrop
  obtain ⟨n, u, s, hu, hen, hvac, hdef, hspin⟩ := hdrop
  set R := polaronR d U with hRdef
  set δ := min (min δ₁ δ₂) η with hδ
  have hδa : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδb : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδc : δ ≤ η := min_le_right _ _
  have hRa : R₁ ≤ R := (le_max_left _ _).trans hR
  have hRb : R₂ ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 < R := hR₁.trans_le hRa
  have hk1 : (r + 1) * R ≤ k := by nlinarith
  have hK := hkin n k R s u hRb hk1 hkM (isDropletState_mono hu hδb) (by linarith)
  obtain ⟨hprof, hpair⟩ := hstate n k R s u hRa hk1 hkM (isDropletState_mono hu hδa) hK
  have htri : ∀ F : (Fin d.toNat → ℤ) → ℝ, ∑ x ∈ ctrCube d.toNat k, |F x - cubeProb u x| ≤ δ →
      ∑ x ∈ ctrCube d.toNat k, |F x - φ (latPt R x) ^ 2 / R ^ d.toNat| ≤ 2 * η := by
    intro F hF
    calc ∑ x ∈ ctrCube d.toNat k, |F x - φ (latPt R x) ^ 2 / R ^ d.toNat|
        ≤ ∑ x ∈ ctrCube d.toNat k, (|F x - cubeProb u x| +
            |cubeProb u x - φ (latPt R x) ^ 2 / R ^ d.toNat|) :=
          Finset.sum_le_sum fun x _ => abs_sub_le _ _ _
      _ ≤ δ + η := by
          rw [Finset.sum_add_distrib]
          exact add_le_add hF hprof
      _ ≤ 2 * η := by linarith
  refine ⟨htri _ hvac, htri _ hdef, ?_⟩
  set c := ((latticeBall d.toNat (R * r)).card : ℝ)
  have hq0 : 0 ≤ pairSinglets (R * r) u / c ^ 2 := div_nonneg (pairSinglets_nonneg _ _) (sq_nonneg _)
  have hq1 : pairSinglets (R * r) u / c ^ 2 ≤ η := div_le_of_le_mul₀ (sq_nonneg _) hη.le hpair
  have h := abs_le.1 hspin
  exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩

lemma stateExpect_mixture {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (A : Module.End ℂ (Fock ι))
    (w : Fin n → ℝ) (ψ : Fin n → Fock ι) :
    stateExpect A (∑ i, (w i : ℂ) • pureOp (ψ i)) = ∑ i, w i * expect A (ψ i) := by
  unfold stateExpect expect
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, trace_mul_pureOp, Complex.re_sum,
    smul_eq_mul, Complex.re_ofReal_mul]

/-- An estimate for the mean of numbers from estimates for each of them. -/
lemma abs_mean_sub_le {n : ℕ} {w : Fin n → ℝ} (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (a : Fin n → ℝ) (c : ℝ) : |∑ i, w i * a i - c| ≤ ∑ i, w i * |a i - c| := by
  have e : ∑ i, w i * a i - c = ∑ i, w i * (a i - c) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (h0 i)]

lemma sum_mean_le {n : ℕ} {w : Fin n → ℝ} (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) {α : Type*}
    (S : Finset α) (a : Fin n → α → ℝ) (c : α → ℝ) {B : ℝ}
    (h : ∀ i, ∑ x ∈ S, |a i x - c x| ≤ B) : ∑ x ∈ S, |∑ i, w i * a i x - c x| ≤ B := by
  calc ∑ x ∈ S, |∑ i, w i * a i x - c x| ≤ ∑ x ∈ S, ∑ i, w i * |a i x - c x| :=
        Finset.sum_le_sum fun x _ => abs_mean_sub_le h0 h1 _ _
    _ = ∑ i, w i * ∑ x ∈ S, |a i x - c x| := by
        rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ i, w i * B := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (h0 i)
    _ = B := by rw [← Finset.sum_mul, h1, one_mul]

/-- The estimates pass to mixtures. -/
lemma isClose_mixture {d : Dim} {L : ℕ} [NeZero L] {U r : ℝ} {φ : Space d.toNat → ℝ} {k : ℕ} {η : ℝ}
    {n : ℕ} {w : Fin n → ℝ} (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {ψ : Fin n → Fock (Site d.toNat L × Fin 2)}
    (h : ∀ i, IsClose d L U r φ k η fun A => expect A (ψ i)) :
    IsClose d L U r φ k η fun A => stateExpect A (∑ i, (w i : ℂ) • pureOp (ψ i)) := by
  unfold IsClose
  simp only [stateExpect_mixture]
  refine ⟨sum_mean_le h0 h1 _ _ _ fun i => (h i).1, sum_mean_le h0 h1 _ _ _ fun i => (h i).2.1, ?_⟩
  simp only [Finset.sum_div, mul_div_assoc]
  refine (abs_mean_sub_le h0 h1 _ _).trans ?_
  calc _ ≤ ∑ i, w i * η := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).2.2 (h0 i)
    _ = η := by rw [← Finset.sum_mul, h1, one_mul]

/-- All pinned ground states, pure or mixed, of both models are close to the droplet. -/
lemma ground_isClose (d : Dim) (hFK : FaberKrahn d.toNat) (r : ℝ) (hr : 0 < r)
    (hopt : dropletEnergy d.toNat r = oneHoleConst d.toNat) (lam : ℝ) (hlam : 0 < lam)
    (φ : Space d.toNat → ℝ) (hφ : IsGroundMode r φ) (M : ℕ) (hM : r + 3 ≤ M) (η : ℝ) (hη : 0 < η) :
    ∃ R₀ M₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧
      ∀ (m : Model) (L : ℕ) [NeZero L] (U : ℝ) (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
        (k : ℕ), IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ L →
        (r + 2) * polaronR d U ≤ k → (k : ℝ) ≤ M * polaronR d U →
        IsPinnedGroundState d L U m r lam ρ →
        IsClose d L U r φ k (2 * η) fun A => stateExpect A ρ := by
  obtain ⟨δ, R₁, hδ, hR₁, hclose⟩ := isClose_of_hasDroplet d hFK r hr hopt φ hφ M η hη
  obtain ⟨R₂, M₂, hR₂, hM₂, htj⟩ := pinned_local_tj d hFK r hr hopt lam hlam M hM δ hδ
  obtain ⟨R₃, M₃, hR₃, hM₃, hhub⟩ := pinned_local_hubbard d hFK r hr hopt lam hlam M hM δ hδ
  refine ⟨max R₁ (max R₂ R₃), max M₂ M₃, by positivity, by positivity, ?_⟩
  intro m L _ U ρ k hL hU hR hLR hk hkM hρ
  have hRa : R₁ ≤ polaronR d U := (le_max_left _ _).trans hR
  have hRb : R₂ ≤ polaronR d U := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hRc : R₃ ≤ polaronR d U := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hR0 : 0 ≤ polaronR d U := (hR₁.trans_le hRa).le
  have hLa : M₂ * polaronR d U ≤ L :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hR0).trans hLR
  have hLb : M₃ * polaronR d U ≤ L :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hR0).trans hLR
  cases m with
  | hubbard =>
    obtain ⟨n, w, ψ, h0, h1, hψ, rfl⟩ := ground_state_mixture _ _ ρ hρ
    exact isClose_mixture h0 h1 fun i =>
      hclose L U (ψ i) k hRa hk hkM (hhub L U (ψ i) k hL hU hRc hLb hk hkM (hψ i))
  | tJ =>
    obtain ⟨n, w, ψ, h0, h1, hψ, rfl⟩ := ground_state_mixture _ _ ρ hρ
    exact isClose_mixture h0 h1 fun i =>
      hclose L U (ψ i) k hRa hk hkM (htj L U (ψ i) k hL hU hRb hLa hk hkM (hψ i))

end DropletFinal

open DropletFinal in
/-- Pinned droplet for all ground states, pure or mixed, of both models. -/
theorem pinned_droplet (d : Dim) (hFK : FaberKrahn d.toNat) (r : ℝ) (hr : 0 < r)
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
          |stateExpect (totalSpinSq (pinRegion d L U r)) ρ / (pinRegion d L U r).card ^ 2 - 1 / 4| < ε := by
  have hd : d.toNat = 2 ∨ d.toNat = 3 := by cases d <;> simp [Dim.toNat]
  obtain ⟨φ, hφ⟩ := ground_mode_exists d.toNat hd r hr
  refine ⟨φ, hφ, fun M ε hM hε => ?_⟩
  obtain ⟨M', hM'⟩ := exists_nat_ge (max (M + 2) (r + 3))
  have hMa : M + 2 ≤ M' := (le_max_left _ _).trans hM'
  have hMb : r + 3 ≤ M' := (le_max_right _ _).trans hM'
  set v := volume.real (spaceCube d.toNat M) with hv
  have hv0 : 0 ≤ v := measureReal_nonneg
  obtain ⟨R₁, hR₁, hmode⟩ := mode_sq_close hφ (ω := ε / (4 * (v + 1))) (by positivity)
  obtain ⟨R₂, M₂, hR₂, hM₂, hground⟩ :=
    ground_isClose d hFK r hr hopt lam hlam φ hφ M' hMb (ε / 4) (by positivity)
  refine ⟨max R₁ R₂, M₂, by positivity, hM₂, ?_⟩
  intro m L _ U ρ hL hU hR hLR hρ
  set R := polaronR d U with hRdef
  have hRa : R₁ ≤ R := (le_max_left _ _).trans hR
  have hRb : R₂ ≤ R := (le_max_right _ _).trans hR
  have hR1 : 1 ≤ R := hR₁.trans hRa
  have hfl : (⌊M' * R⌋₊ : ℝ) ≤ M' * R := Nat.floor_le (by positivity)
  have hfl2 : M' * R < ⌊M' * R⌋₊ + 1 := Nat.lt_floor_add_one _
  have hka : (r + 2) * R ≤ ⌊M' * R⌋₊ := by nlinarith
  have hkb : (M + 1) * R ≤ ⌊M' * R⌋₊ := by nlinarith
  obtain ⟨hvac, hdef, hspin⟩ := hground m L U ρ _ hL hU hRb hLR hka hfl hρ
  have hsmall : 2 * (ε / 4) + ε / (4 * (v + 1)) * v < ε := by
    have : ε / (4 * (v + 1)) * v ≤ ε / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · exact (integral_rescaled_le hR1 hkb (fun x => stateExpect (vacancyOp x) ρ) (fun y => φ y ^ 2)
      (hmode R hRa) hvac).trans_lt hsmall
  · exact (integral_rescaled_le hR1 hkb (fun x => stateExpect (deficitOp {x}) ρ) (fun y => φ y ^ 2)
      (hmode R hRa) hdef).trans_lt hsmall
  · exact hspin.trans_lt (by linarith)

end HubbardCoexistence.Phys
