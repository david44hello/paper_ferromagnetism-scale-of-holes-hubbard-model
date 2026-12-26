-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Defs
public import HubbardCoexistence.Phys.Compare
public import HubbardCoexistence.Phys.Rotation
public import HubbardCoexistence.Phys.HubLocal
public import HubbardCoexistence.Paper.Statements
import HubbardCoexistence.Phys.HubLocal.Energy

/-!
# Section 4.4: From the Projected Model to the Hubbard Model (plus Non-Vacuousness)

Establishes:
1. Exact equivalence `IsHubbardGround ↔ IsTorusGround .hubbard` (`hubbardModelOp` differs from
   `HubbardCoexistence.hubbardOp` by a constant on `electronSector _ (N - h)`).
2. Double-occupancy ground-state bound `⟨N_2⟩ ≤ 2 d N / U` and `theorem_1_2_mean_holes_proved`.
3. Opening `[G]` Lemma 4.1 (`HubbardCoexistence.Phys.Rotation` + `Compare` + `HubLocal`):
   for every Hubbard ground state `ρ` with `N - h` electrons, there exists a projected `h`-hole
   state `ρ_tJ` with `H_{tJ}` energy `≤ F_h + C (N / U^2 + h / U)` such that:
   - `|avgSpinDot ρ y - avgSpinDot ρ_tJ y| ≤ C / U` uniformly in `y ∈ Λ`,
   - `|avgBoxSpinNorm d L R ℓ ρ - avgBoxSpinNorm d L R ℓ ρ_tJ| ≤ C * (|W| / U + |W| * (U^{-3} + δ U^{-2}))`,
   - `|avgEventASpinNorm ... ρ - avgEventASpinNorm ... ρ_tJ| ≤ C * (|W| / U + |W| * (U^{-3} + δ U^{-2}))`,
   - `|avgEventAProb ... ρ - avgEventAProb ... ρ_tJ| ≤ C * (|W| / U + |W| * (U^{-3} + δ U^{-2}))`,
   - for every bounded continuous `F` on `PointConfig d ℓ`, `|∫ F d(holeProcessLaw ρ) - ∫ F d(holeProcessLaw ρ_tJ)| ≤ C * ‖F‖_∞ * (|W| / U + |W| * (U^{-3} + δ U^{-2}))`.
4. `consistency_sequences_exist_proved`: genuine existence of sequences satisfying all hypotheses of
   Theorems 1.1 and 1.2!
-/

@[expose] public section

noncomputable section

namespace HubbardFerro.Hubbard

open Filter Topology MeasureTheory HubbardCoexistence HubbardDoping
open scoped BigOperators InnerProductSpace Matrix ComplexOrder

/-! ### Helper lemmas on dimensions, Fock space, and density operators -/

private lemma dim_toReal_eq (d : Dim) : d.toReal = (d.toNat : ℝ) := by
  cases d <;> simp [Dim.toReal, Dim.toNat]

private lemma dim_two_le (d : Dim) : 2 ≤ d.toNat := by
  cases d <;> simp [Dim.toNat]

private lemma dim_pos (d : Dim) : 0 < d.toReal := by
  cases d <;> norm_num [Dim.toReal]

private lemma card_site (d : Dim) (L : ℕ) [NeZero L] :
    Fintype.card (Site d.toNat L) = torusSites d L := by
  unfold Site torusSites
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma torusSites_pos (d : Dim) (L : ℕ) [NeZero L] :
    0 < (torusSites d L : ℝ) := by
  unfold torusSites
  push_cast
  exact pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) _

private lemma complex_inner_self (z : ℂ) : ⟪z, z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  simp [RCLike.inner_apply]

private lemma inner_self_fock {ι : Type*} [Fintype ι] (v : Fock ι) :
    ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun S _ => complex_inner_self (v S)

private lemma fock_single_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : Finset ι) (z : ℂ) :
    (EuclideanSpace.single S z) T = if T = S then z else 0 := by
  first | simp [Pi.single_apply] | simp [EuclideanSpace.single, Pi.single_apply]

private lemma fock_apply_eq_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Fock ι) (S : Finset ι) :
    v S = ⟪EuclideanSpace.single S (1 : ℂ), v⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single S]
  · simp [fock_single_apply, RCLike.inner_apply]
  · intro T _ hTS
    simp [fock_single_apply, hTS]
  · intro h; exact absurd (Finset.mem_univ S) h

private lemma norm_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    ‖EuclideanSpace.single S (1 : ℂ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single S (1 : ℂ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single S]
    · simp [fock_single_apply]
    · intro T _ hTS
      simp [fock_single_apply, hTS]
    · intro h; exact absurd (Finset.mem_univ S) h
  nlinarith [norm_nonneg (EuclideanSpace.single S (1 : ℂ))]

private lemma exists_noDouble_card {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (hn : n ≤ Fintype.card V) :
    ∃ S : Finset (V × Fin 2), NoDouble S ∧ S.card = n := by
  obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa using hn)
  let f : V ↪ V × Fin 2 := ⟨fun x => (x, (0 : Fin 2)), fun _ _ h => (Prod.mk.inj h).1⟩
  refine ⟨A.map f, ?_, by simpa [Finset.card_map] using hAcard⟩
  intro x ⟨_, h1⟩
  rcases Finset.mem_map.mp h1 with ⟨y, -, hy⟩
  exact absurd (Prod.mk.inj hy).2 (by decide)

private lemma exists_unit_projected_sector {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (hn : n ≤ Fintype.card V) :
    ∃ ψ : Fock (V × Fin 2),
      ψ ∈ projectedSpace V ⊓ electronSector (V × Fin 2) n ∧ ‖ψ‖ = 1 := by
  obtain ⟨S, hnd, hcard⟩ := exists_noDouble_card hn
  refine ⟨EuclideanSpace.single S (1 : ℂ), ⟨?_, ?_⟩, norm_single_one S⟩
  · intro T hT
    have hne : T ≠ S := fun h => hT (h ▸ hnd)
    simp [fock_single_apply, hne]
  · intro T hT
    have hne : T ≠ S := fun h => hT (h ▸ hcard)
    simp [fock_single_apply, hne]

/-! ### Fermionic creation, annihilation, and occupation operators -/

private lemma jwSign_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (S : Finset ι) :
    jwSign i S * jwSign i S = 1 := by
  unfold jwSign orbSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro k _
  split_ifs <;> norm_num

private lemma create_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (ψ : Fock ι) (S : Finset ι) :
    create i ψ S = if i ∈ S then (jwSign i (S.erase i) : ℂ) * ψ (S.erase i) else 0 := by
  rw [fock_apply_eq_inner]
  change ⟪EuclideanSpace.single S (1 : ℂ), LinearMap.adjoint (annihilate i) ψ⟫_ℂ = _
  rw [LinearMap.adjoint_inner_right, PiLp.inner_apply]
  by_cases hi : i ∈ S
  · rw [if_pos hi, Finset.sum_eq_single (S.erase i)]
    · have hnot : i ∉ S.erase i := by simp
      have hins : insert i (S.erase i) = S := Finset.insert_erase hi
      simp [annihilate, hnot, hins, fock_single_apply, RCLike.inner_apply, mul_comm]
    · intro T _ hT
      by_cases hiT : i ∈ T
      · simp [annihilate, hiT]
      · have hne : insert i T ≠ S := fun heq => hT (by rw [← heq, Finset.erase_insert hiT])
        simp [annihilate, hiT, fock_single_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro T _
    by_cases hiT : i ∈ T
    · simp [annihilate, hiT]
    · have hne : insert i T ≠ S := fun heq => hi (heq ▸ Finset.mem_insert_self i T)
      simp [annihilate, hiT, fock_single_apply, hne]

private lemma numberOp_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (ψ : Fock ι) (S : Finset ι) :
    ((create i * annihilate i) ψ) S = if i ∈ S then ψ S else 0 := by
  change create i (annihilate i ψ) S = _
  rw [create_apply]
  by_cases hi : i ∈ S
  · rw [if_pos hi, if_pos hi]
    have hnot : i ∉ S.erase i := by simp
    have hins : insert i (S.erase i) = S := Finset.insert_erase hi
    have hann : (annihilate i ψ) (S.erase i) = (jwSign i (S.erase i) : ℂ) * ψ S := by
      simp [annihilate, hnot, hins]
    rw [hann, ← mul_assoc]
    have hsq : (jwSign i (S.erase i) : ℂ) * (jwSign i (S.erase i) : ℂ) = 1 := by
      exact_mod_cast jwSign_sq i (S.erase i)
    rw [hsq, one_mul]
  · simp [hi]

private lemma doubleOp_apply {V : Type*} [Fintype V] [DecidableEq V] (x : V)
    (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    doubleOp x ψ S = if (x, (0 : Fin 2)) ∈ S ∧ (x, (1 : Fin 2)) ∈ S then ψ S else 0 := by
  unfold doubleOp
  change (create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2)))
    ((create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2))) ψ) S = _
  rw [numberOp_apply, numberOp_apply]
  by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S <;> simp [h0, h1]

private lemma emptyOp_apply {V : Type*} [Fintype V] [DecidableEq V] (x : V)
    (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    emptyOp x ψ S = if (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then ψ S else 0 := by
  unfold emptyOp
  change ((1 - create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2)))
    ((1 - create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2))) ψ)) S = _
  have h1 : ∀ (i : V × Fin 2) (φ : Fock (V × Fin 2)),
      ((1 - create i * annihilate i) φ) S = if i ∈ S then 0 else φ S := by
    intro i φ
    change (φ - (create i * annihilate i) φ) S = _
    have hsub : (φ - (create i * annihilate i) φ) S = φ S - ((create i * annihilate i) φ) S := rfl
    rw [hsub, numberOp_apply]
    by_cases hi : i ∈ S <;> simp [hi]
  rw [h1, h1]
  by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1' : (x, (1 : Fin 2)) ∈ S <;> simp [h0, h1']

private lemma siteNumber_apply {V : Type*} [Fintype V] [DecidableEq V] (x : V)
    (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    siteNumber x ψ S =
      ((if (x, (0 : Fin 2)) ∈ S then (1 : ℂ) else 0) +
        (if (x, (1 : Fin 2)) ∈ S then (1 : ℂ) else 0)) * ψ S := by
  unfold siteNumber
  rw [Fin.sum_univ_two, LinearMap.add_apply]
  have hadd : ∀ (u v : Fock (V × Fin 2)), (u + v) S = u S + v S := fun _ _ => rfl
  rw [hadd, numberOp_apply, numberOp_apply]
  by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S <;>
    simp [h0, h1] <;> ring

private lemma siteNumber_sub_one_sq_apply {V : Type*} [Fintype V] [DecidableEq V] (x : V)
    (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    (((siteNumber x - 1 : Module.End ℂ (Fock (V × Fin 2))) ^ 2) ψ) S =
      ((2 : ℂ) * (if (x, (0 : Fin 2)) ∈ S ∧ (x, (1 : Fin 2)) ∈ S then 1 else 0) -
        ((if (x, (0 : Fin 2)) ∈ S then 1 else 0) + (if (x, (1 : Fin 2)) ∈ S then 1 else 0)) + 1) *
        ψ S := by
  rw [pow_two]
  change (siteNumber x - 1) ((siteNumber x - 1) ψ) S = _
  have hstep : ∀ φ : Fock (V × Fin 2), ((siteNumber x - 1) φ) S =
      (((if (x, (0 : Fin 2)) ∈ S then (1 : ℂ) else 0) +
        (if (x, (1 : Fin 2)) ∈ S then (1 : ℂ) else 0)) - 1) * φ S := by
    intro φ
    change (siteNumber x φ - φ) S = _
    have hsub : (siteNumber x φ - φ) S = siteNumber x φ S - φ S := rfl
    rw [hsub, siteNumber_apply]
    ring
  rw [hstep, hstep]
  by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S <;>
    simp [h0, h1] <;> ring

private lemma fock_sum_apply {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (f : κ → Fock ι) (S : Finset ι) :
    (∑ k ∈ s, f k) S = ∑ k ∈ s, f k S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (f a S + ·) ih

private lemma sum_site_occ_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (V × Fin 2)) :
    ∑ x : V, ((if (x, (0 : Fin 2)) ∈ S then (1 : ℂ) else 0) +
      (if (x, (1 : Fin 2)) ∈ S then (1 : ℂ) else 0)) = (S.card : ℂ) := by
  have h1 : (S.card : ℂ) = ∑ p : V × Fin 2, if p ∈ S then (1 : ℂ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Finset.univ.filter fun p : V × Fin 2 => p ∈ S) = S := by ext p; simp
    rw [hfilt]
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_two]

/-! ### Spectral decomposition, trace, and pure states -/

private def pureState {ι : Type*} [Fintype ι] (ψ : Fock ι) : Module.End ℂ (Fock ι) where
  toFun v := ⟪ψ, v⟫_ℂ • ψ
  map_add' u v := by rw [inner_add_right, add_smul]
  map_smul' z v := by simp [inner_smul_right, smul_smul]

private lemma pureState_isSymmetric {ι : Type*} [Fintype ι] (ψ : Fock ι) :
    (pureState ψ).IsSymmetric := by
  intro u v
  simp only [pureState, LinearMap.coe_mk, AddHom.coe_mk, inner_smul_left, inner_smul_right]
  rw [inner_conj_symm, mul_comm]

private lemma pureState_isPositive {ι : Type*} [Fintype ι] (ψ : Fock ι) :
    (pureState ψ).IsPositive := by
  refine ⟨pureState_isSymmetric ψ, fun x => ?_⟩
  change 0 ≤ (⟪⟪ψ, x⟫_ℂ • ψ, x⟫_ℂ).re
  rw [inner_smul_left]
  set z : ℂ := ⟪ψ, x⟫_ℂ
  have hre : (starRingEnd ℂ z * z).re = z.re ^ 2 + z.im ^ 2 := by
    simp [Complex.mul_re]; ring
  rw [hre]
  positivity

private lemma orthonormalBasis_repr_eq_inner {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι'] (b : OrthonormalBasis ι' ℂ (Fock ι)) (x : Fock ι) (i : ι') :
    b.toBasis.repr x i = ⟪b i, x⟫_ℂ := by
  have hsum := (b.toBasis.sum_repr x).symm
  conv_rhs => rw [hsum]
  simp only [OrthonormalBasis.coe_toBasis, inner_sum, inner_smul_right]
  rw [Finset.sum_eq_single i]
  · rw [inner_self_fock, b.orthonormal.1 i]; simp
  · intro j _ hji
    rw [b.orthonormal.2 (Ne.symm hji), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma orthonormalBasis_sum_inner {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι'] (b : OrthonormalBasis ι' ℂ (Fock ι)) (x : Fock ι) :
    ∑ i, ⟪b i, x⟫_ℂ • b i = x := by
  have hsum := b.toBasis.sum_repr x
  simpa only [OrthonormalBasis.coe_toBasis, orthonormalBasis_repr_eq_inner] using hsum

private lemma trace_eq_sum_inner {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι']
    (b : OrthonormalBasis ι' ℂ (Fock ι)) (M : Module.End ℂ (Fock ι)) :
    LinearMap.trace ℂ (Fock ι) M = ∑ i, ⟪b i, M (b i)⟫_ℂ := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis M]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
  exact Finset.sum_congr rfl fun i _ => orthonormalBasis_repr_eq_inner b (M (b i)) i

private lemma trace_mul_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Module.End ℂ (Fock ι)) (ψ : Fock ι) :
    LinearMap.trace ℂ (Fock ι) (A * pureState ψ) = ⟪ψ, A ψ⟫_ℂ := by
  let b := EuclideanSpace.basisFun (Finset ι) ℂ
  rw [trace_eq_sum_inner b]
  have hterm : ∀ S : Finset ι,
      ⟪b S, (A * pureState ψ) (b S)⟫_ℂ = ⟪⟪b S, ψ⟫_ℂ • b S, A ψ⟫_ℂ := by
    intro S
    change ⟪b S, A (⟪ψ, b S⟫_ℂ • ψ)⟫_ℂ = _
    rw [map_smul, inner_smul_right, inner_smul_left, inner_conj_symm]
  simp_rw [hterm, ← sum_inner, orthonormalBasis_sum_inner]

private lemma trace_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : Fock ι} (hψ : ‖ψ‖ = 1) :
    LinearMap.trace ℂ (Fock ι) (pureState ψ) = 1 := by
  have h := trace_mul_pureState (1 : Module.End ℂ (Fock ι)) ψ
  rw [one_mul] at h
  change LinearMap.trace ℂ (Fock ι) (pureState ψ) = ⟪ψ, ψ⟫_ℂ at h
  rw [h, inner_self_fock, hψ]
  simp

private lemma stateExpect_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Module.End ℂ (Fock ι)) (ψ : Fock ι) :
    stateExpect A (pureState ψ) = (⟪ψ, A ψ⟫_ℂ).re := by
  unfold stateExpect
  rw [trace_mul_pureState]

private lemma isPositive_inner_nonneg {ι : Type*} [Fintype ι]
    {T : Module.End ℂ (Fock ι)} (hT : T.IsPositive) (x : Fock ι) :
    0 ≤ (⟪T x, x⟫_ℂ).re :=
  hT.2 x

private lemma isPositive_zero {ι : Type*} [Fintype ι] :
    (0 : Module.End ℂ (Fock ι)).IsPositive := by
  refine ⟨fun u v => by simp, fun x => by simp⟩

private lemma isPositive_sum_smul {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (c : κ → ℝ) (T : κ → Module.End ℂ (Fock ι))
    (hc : ∀ i ∈ s, 0 ≤ c i) (hT : ∀ i ∈ s, (T i).IsPositive) :
    (∑ i ∈ s, (c i : ℂ) • T i).IsPositive := by
  have hSymm : (∑ i ∈ s, (c i : ℂ) • T i).IsSymmetric := by
    intro u v
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun i hi => by rw [(hT i hi).1 u v]
  refine ⟨hSymm, fun x => ?_⟩
  change 0 ≤ (⟪(∑ i ∈ s, (c i : ℂ) • T i) x, x⟫_ℂ).re
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_smul_left,
    Complex.conj_ofReal, Complex.re_sum, Complex.re_ofReal_mul]
  exact Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (isPositive_inner_nonneg (hT i hi) x)

private lemma apply_eigenvectorBasis_complex {ι : Type*} [Fintype ι]
    {ρ : Module.End ℂ (Fock ι)} (hS : ρ.IsSymmetric)
    (hn : Module.finrank ℂ (Fock ι) = Module.finrank ℂ (Fock ι))
    (i : Fin (Module.finrank ℂ (Fock ι))) :
    ρ (hS.eigenvectorBasis hn i) = (hS.eigenvalues hn i : ℂ) • hS.eigenvectorBasis hn i := by
  have h := hS.apply_eigenvectorBasis hn i
  first
  | exact h
  | (rw [← algebraMap_smul ℂ (hS.eigenvalues hn i), Complex.coe_algebraMap] at h; exact h)
  | (rw [Complex.coe_algebraMap] at h; exact h)

private lemma spectral_decomp {ι : Type*} [Fintype ι]
    (ρ : Module.End ℂ (Fock ι)) (hS : ρ.IsSymmetric) :
    let hn : Module.finrank ℂ (Fock ι) = Module.finrank ℂ (Fock ι) := rfl
    let b := hS.eigenvectorBasis hn
    let μ := hS.eigenvalues hn
    ρ = ∑ i, (μ i : ℂ) • pureState (b i) := by
  intro hn b μ
  ext1 v
  have hv := (orthonormalBasis_sum_inner b v).symm
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, pureState, LinearMap.coe_mk,
    AddHom.coe_mk, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [apply_eigenvectorBasis_complex hS hn i, smul_comm]

private lemma eigenvalues_nonneg {ι : Type*} [Fintype ι]
    (ρ : Module.End ℂ (Fock ι)) (hpos : ρ.IsPositive) (hS : ρ.IsSymmetric) :
    let hn : Module.finrank ℂ (Fock ι) = Module.finrank ℂ (Fock ι) := rfl
    ∀ i, 0 ≤ hS.eigenvalues hn i := by
  intro hn i
  have hnn := isPositive_inner_nonneg hpos (hS.eigenvectorBasis hn i)
  rw [apply_eigenvectorBasis_complex hS hn i, inner_smul_left, inner_self_fock,
    (hS.eigenvectorBasis hn).orthonormal.1 i] at hnn
  simpa using hnn

private lemma sum_eigenvalues_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Module.End ℂ (Fock ι)) (hS : ρ.IsSymmetric) (htr : LinearMap.trace ℂ (Fock ι) ρ = 1) :
    let hn : Module.finrank ℂ (Fock ι) = Module.finrank ℂ (Fock ι) := rfl
    ∑ i, hS.eigenvalues hn i = 1 := by
  intro hn
  have htr' := htr
  rw [spectral_decomp ρ hS, map_sum] at htr'
  simp only [map_smul, smul_eq_mul] at htr'
  have h1 : ∀ i, LinearMap.trace ℂ (Fock ι) (pureState (hS.eigenvectorBasis hn i)) = 1 := fun i =>
    trace_pureState ((hS.eigenvectorBasis hn).orthonormal.1 i)
  simp_rw [h1, mul_one] at htr'
  have hre := congrArg Complex.re htr'
  simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using hre

private lemma stateExpect_add_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B ρ : Module.End ℂ (Fock ι)) :
    stateExpect (A + B) ρ = stateExpect A ρ + stateExpect B ρ := by
  unfold stateExpect
  rw [add_mul, map_add, Complex.add_re]

private lemma stateExpect_smul_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (A ρ : Module.End ℂ (Fock ι)) :
    stateExpect ((c : ℂ) • A) ρ = c * stateExpect A ρ := by
  unfold stateExpect
  rw [smul_mul_assoc, map_smul, smul_eq_mul, Complex.re_ofReal_mul]

private lemma stateExpect_sum_left {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (f : κ → Module.End ℂ (Fock ι)) (ρ : Module.End ℂ (Fock ι)) :
    stateExpect (∑ k ∈ s, f k) ρ = ∑ k ∈ s, stateExpect (f k) ρ := by
  unfold stateExpect
  rw [Finset.sum_mul, map_sum, Complex.re_sum]

private lemma stateExpect_sum_right {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Module.End ℂ (Fock ι)) (s : Finset κ) (c : κ → ℝ) (T : κ → Module.End ℂ (Fock ι)) :
    stateExpect A (∑ k ∈ s, (c k : ℂ) • T k) = ∑ k ∈ s, c k * stateExpect A (T k) := by
  unfold stateExpect
  rw [Finset.mul_sum, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul, Complex.re_ofReal_mul]

private lemma groundEnergy_bddBelow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι)) :
    BddBelow {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, A ψ⟫_ℂ).re} := by
  let Ac : Fock ι →L[ℂ] Fock ι := LinearMap.toContinuousLinearMap A
  refine ⟨-‖Ac‖, ?_⟩
  rintro r ⟨ψ, -, hnorm, rfl⟩
  have h1 : |(⟪ψ, A ψ⟫_ℂ).re| ≤ ‖⟪ψ, A ψ⟫_ℂ‖ := Complex.abs_re_le_norm _
  have h2 : ‖⟪ψ, A ψ⟫_ℂ‖ ≤ ‖ψ‖ * ‖A ψ‖ := norm_inner_le_norm ψ (A ψ)
  have h3 : ‖A ψ‖ ≤ ‖Ac‖ * ‖ψ‖ := Ac.le_opNorm ψ
  have h4 : |(⟪ψ, A ψ⟫_ℂ).re| ≤ ‖Ac‖ := by
    calc |(⟪ψ, A ψ⟫_ℂ).re| ≤ ‖ψ‖ * ‖A ψ‖ := h1.trans h2
      _ ≤ ‖ψ‖ * (‖Ac‖ * ‖ψ‖) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = ‖Ac‖ := by rw [hnorm]; ring
  exact neg_le_of_abs_le h4

private lemma exists_groundState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι))
    (hne : ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1) :
    ∃ ρ : Module.End ℂ (Fock ι), IsGroundState A K ρ := by
  let S : Set (Fock ι) := (K : Set (Fock ι)) ∩ Metric.sphere (0 : Fock ι) 1
  have hcomp : IsCompact S :=
    (isCompact_sphere (0 : Fock ι) 1).inter_left K.closed_of_finiteDimensional
  have hSne : S.Nonempty := by
    rcases hne with ⟨ψ, hψK, hψ1⟩
    exact ⟨ψ, hψK, by simpa [Metric.mem_sphere] using hψ1⟩
  let Ac : Fock ι →L[ℂ] Fock ι := LinearMap.toContinuousLinearMap A
  let f : Fock ι → ℝ := fun ψ => (⟪ψ, A ψ⟫_ℂ).re
  have hf : Continuous f :=
    Complex.continuous_re.comp (continuous_id.inner Ac.continuous)
  obtain ⟨ψ₀, hψ₀S, hmin⟩ := hcomp.exists_isMinOn hSne hf.continuousOn
  have hψ₀K : ψ₀ ∈ K := hψ₀S.1
  have hψ₀1 : ‖ψ₀‖ = 1 := by simpa [Metric.mem_sphere] using hψ₀S.2
  refine ⟨pureState ψ₀, pureState_isPositive ψ₀, trace_pureState hψ₀1, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact K.smul_mem _ hψ₀K
  · rw [stateExpect_pureState]
    apply le_antisymm
    · apply le_csInf
      · exact ⟨f ψ₀, ψ₀, hψ₀K, hψ₀1, rfl⟩
      · rintro r ⟨ψ, hψK, hψ1, rfl⟩
        exact hmin ⟨hψK, by simpa [Metric.mem_sphere] using hψ1⟩
    · exact csInf_le (groundEnergy_bddBelow A K) ⟨ψ₀, hψ₀K, hψ₀1, rfl⟩

/-! ### Part 1: Equivalence of `hubbardModelOp` and `hubbardOp` on fixed electron sectors -/

private lemma hubbardOp_eq_hubbardModelOp_add_smul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (n : ℕ)
    {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ electronSector (V × Fin 2) n) :
    hubbardOp G U ψ =
      hubbardModelOp G U ψ +
        (((U / 2 : ℝ) * ((Fintype.card V : ℝ) - (n : ℝ)) : ℝ) : ℂ) • ψ := by
  ext S
  have hadd : ∀ (u v : Fock (V × Fin 2)), (u + v) S = u S + v S := fun _ _ => rfl
  have hsmul : ∀ (z : ℂ) (u : Fock (V × Fin 2)), (z • u) S = z * u S := fun _ _ => rfl
  unfold hubbardOp hubbardModelOp
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, hadd, hsmul,
    fock_sum_apply]
  by_cases hcard : S.card = n
  · simp_rw [siteNumber_sub_one_sq_apply, doubleOp_apply]
    have hsum1 :
        ∑ x : V, ((2 : ℂ) * (if (x, (0 : Fin 2)) ∈ S ∧ (x, (1 : Fin 2)) ∈ S then 1 else 0) -
          ((if (x, (0 : Fin 2)) ∈ S then 1 else 0) + (if (x, (1 : Fin 2)) ∈ S then 1 else 0)) + 1) *
          ψ S =
        ((2 : ℂ) * (∑ x : V, if (x, (0 : Fin 2)) ∈ S ∧ (x, (1 : Fin 2)) ∈ S then (1 : ℂ) else 0) -
          (S.card : ℂ) + (Fintype.card V : ℂ)) * ψ S := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_site_occ_eq_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hsum2 :
        ∑ x : V, (if (x, (0 : Fin 2)) ∈ S ∧ (x, (1 : Fin 2)) ∈ S then ψ S else 0) =
        (∑ x : V, if (x, (0 : Fin 2)) ∈ S ∧ (x, (1 : Fin 2)) ∈ S then (1 : ℂ) else 0) * ψ S := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    rw [hsum1, hsum2, hcard]
    push_cast
    ring
  · have h0 : ψ S = 0 := hψ S hcard
    simp [siteNumber_sub_one_sq_apply, doubleOp_apply, h0]

private lemma groundEnergy_add_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι)) (c : ℝ)
    (hne : ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1)
    (hAB : ∀ ψ ∈ K, A ψ = B ψ + (c : ℂ) • ψ) :
    groundEnergy A K = groundEnergy B K + c := by
  have hinner : ∀ ψ ∈ K, ‖ψ‖ = 1 → (⟪ψ, A ψ⟫_ℂ).re = (⟪ψ, B ψ⟫_ℂ).re + c := by
    intro ψ hψ h1
    rw [hAB ψ hψ, inner_add_right, inner_smul_right, inner_self_fock, h1]
    simp
  rcases hne with ⟨ψ₀, hψ₀K, hψ₀1⟩
  have hneB : {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, B ψ⟫_ℂ).re}.Nonempty :=
    ⟨(⟪ψ₀, B ψ₀⟫_ℂ).re, ψ₀, hψ₀K, hψ₀1, rfl⟩
  have hneA : {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, A ψ⟫_ℂ).re}.Nonempty :=
    ⟨(⟪ψ₀, A ψ₀⟫_ℂ).re, ψ₀, hψ₀K, hψ₀1, rfl⟩
  apply le_antisymm
  · have hle : groundEnergy A K - c ≤ groundEnergy B K := by
      apply le_csInf hneB
      rintro r ⟨ψ, hψK, hψ1, rfl⟩
      have hmem : (⟪ψ, B ψ⟫_ℂ).re + c ∈
          {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, A ψ⟫_ℂ).re} :=
        ⟨ψ, hψK, hψ1, (hinner ψ hψK hψ1).symm⟩
      have hcs : groundEnergy A K ≤ (⟪ψ, B ψ⟫_ℂ).re + c :=
        csInf_le (groundEnergy_bddBelow A K) hmem
      linarith
    linarith
  · apply le_csInf hneA
    rintro r ⟨ψ, hψK, hψ1, rfl⟩
    rw [hinner ψ hψK hψ1]
    have hmem : (⟪ψ, B ψ⟫_ℂ).re ∈
        {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, B ψ⟫_ℂ).re} :=
      ⟨ψ, hψK, hψ1, rfl⟩
    have hcs : groundEnergy B K ≤ (⟪ψ, B ψ⟫_ℂ).re :=
      csInf_le (groundEnergy_bddBelow B K) hmem
    linarith

/-- On `electronSector (V × Fin 2) n`, `hubbardOp G U` equals `hubbardModelOp G U + ((U/2)(|V| - n)) • 1`. -/
theorem isHubbardGround_iff_isTorusGround (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ)
    (hh : h ≤ torusSites d L) (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) :
    IsHubbardGround d L U h ρ ↔ IsTorusGround d L .hubbard U h ρ := by
  unfold IsHubbardGround IsTorusGround IsGroundState
  set G := torusGraph d.toNat L
  set K := electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)
  set c : ℝ := U / 2 * (h : ℝ)
  have hAB : ∀ ψ ∈ K, hubbardOp G U ψ = hubbardModelOp G U ψ + (c : ℂ) • ψ := by
    intro ψ hψ
    have h1 := hubbardOp_eq_hubbardModelOp_add_smul G U (torusSites d L - h) hψ
    have hdiff : ((Fintype.card (Site d.toNat L) : ℝ) - ((torusSites d L - h : ℕ) : ℝ)) = (h : ℝ) := by
      rw [card_site, Nat.cast_sub hh]; ring
    rw [hdiff] at h1
    exact h1
  have hne : ∃ ψ : Fock (Site d.toNat L × Fin 2), ψ ∈ K ∧ ‖ψ‖ = 1 := by
    obtain ⟨ψ, hψ, h1⟩ := exists_unit_projected_sector (V := Site d.toNat L)
      (n := torusSites d L - h) (by rw [card_site]; exact Nat.sub_le _ _)
    exact ⟨ψ, hψ.2, h1⟩
  have hge : groundEnergy (hubbardOp G U) K = groundEnergy (hubbardModelOp G U) K + c :=
    groundEnergy_add_const _ _ K c hne hAB
  have hexp : LinearMap.trace ℂ _ ρ = 1 → LinearMap.range ρ ≤ K →
      stateExpect (hubbardOp G U) ρ = stateExpect (hubbardModelOp G U) ρ + c := by
    intro htr hrange
    have hmul : hubbardOp G U * ρ = hubbardModelOp G U * ρ + (c : ℂ) • ρ := by
      ext1 v
      exact hAB (ρ v) (hrange ⟨v, rfl⟩)
    unfold stateExpect
    rw [hmul, map_add, map_smul, htr, smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re]
  constructor
  · rintro ⟨hpos, htr, hrange, heq⟩
    refine ⟨hpos, htr, hrange, ?_⟩
    rw [hexp htr hrange, heq, hge]
  · rintro ⟨hpos, htr, hrange, heq⟩
    refine ⟨hpos, htr, hrange, ?_⟩
    linarith [hexp htr hrange, hge]

/-! ### Part 2: Double-occupancy ground-state bound -/

private lemma norm_annihilate_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (ψ : Fock ι) :
    ‖annihilate i ψ‖ ^ 2 = ∑ S : Finset ι, if i ∈ S then ‖ψ S‖ ^ 2 else 0 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hlhs : ∑ T : Finset ι, ‖(annihilate i ψ) T‖ ^ 2 =
      ∑ T ∈ Finset.univ.filter (fun T : Finset ι => i ∉ T), ‖ψ (insert i T)‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hi : i ∈ T
    · simp [annihilate, hi]
    · have hval : (annihilate i ψ) T = (jwSign i T : ℂ) * ψ (insert i T) := by
        simp [annihilate, hi]
      rw [if_pos hi, hval, norm_mul, mul_pow]
      have hsq : ‖(jwSign i T : ℂ)‖ ^ 2 = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
        exact jwSign_sq i T
      rw [hsq, one_mul]
  rw [hlhs, ← Finset.sum_filter]
  refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    exact Finset.mem_insert_self i T
  · intro T₁ hT₁ T₂ hT₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
    have := congrArg (fun S => S.erase i) heq
    simpa [Finset.erase_insert hT₁, Finset.erase_insert hT₂] using this
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact ⟨S.erase i, by simp, Finset.insert_erase hS⟩
  · intro _ _; rfl

private lemma sum_norm_annihilate_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {ψ : Fock ι} (hψ : ψ ∈ electronSector ι n) :
    ∑ i : ι, ‖annihilate i ψ‖ ^ 2 = (n : ℝ) * ‖ψ‖ ^ 2 := by
  simp_rw [norm_annihilate_sq]
  rw [Finset.sum_comm, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S.card = n
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter fun i : ι => i ∈ S) = S := by ext i; simp
    rw [hfilt, hS]
  · simp [hψ S hS]

private lemma torusGraph_adj_card_le (d L : ℕ) [NeZero L] (x : Site d L) :
    (Finset.univ.filter fun y : Site d L => (torusGraph d L).Adj x y).card ≤ 2 * d := by
  let s : Finset (Site d L) :=
    Finset.univ.biUnion fun j : Fin d => {x + Pi.single j 1, x - Pi.single j 1}
  have hsub : (Finset.univ.filter fun y : Site d L => (torusGraph d L).Adj x y) ⊆ s := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    change x ≠ y ∧ ∃ j : Fin d, y = x + Pi.single j 1 ∨ x = y + Pi.single j 1 at hy
    rcases hy.2 with ⟨j, rfl | hx⟩
    · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp⟩
    · refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
      have hy' : y = x - Pi.single j 1 := eq_sub_of_add_eq hx.symm
      simp [hy']
  calc (Finset.univ.filter fun y : Site d L => (torusGraph d L).Adj x y).card
      ≤ s.card := Finset.card_le_card hsub
    _ ≤ ∑ j : Fin d, ({x + Pi.single j 1, x - Pi.single j 1} : Finset (Site d L)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin d, 2 := Finset.sum_le_sum fun j _ => (Finset.card_insert_le _ _).trans (by simp)
    _ = 2 * d := by simp [mul_comm]

private lemma hoppingOp_re_inner_ge (d : Dim) (L : ℕ) [NeZero L] {n : ℕ}
    (hn : n ≤ torusSites d L) {ψ : Fock (Site d.toNat L × Fin 2)}
    (hψ : ψ ∈ electronSector (Site d.toNat L × Fin 2) n) (hnorm : ‖ψ‖ = 1) :
    -(2 * d.toReal * (torusSites d L : ℝ)) ≤
      (⟪ψ, hoppingOp (torusGraph d.toNat L) ψ⟫_ℂ).re := by
  set G := torusGraph d.toNat L
  have hneg : -(⟪ψ, hoppingOp G ψ⟫_ℂ).re =
      ∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
        if G.Adj x y then
          ∑ σ : Fin 2, (⟪annihilate (x, σ) ψ, annihilate (y, σ) ψ⟫_ℂ).re
        else 0 := by
    unfold hoppingOp
    simp only [LinearMap.neg_apply, inner_neg_right, Complex.neg_re, neg_neg,
      LinearMap.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · simp only [LinearMap.sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change (⟪ψ, LinearMap.adjoint (annihilate (x, σ)) (annihilate (y, σ) ψ)⟫_ℂ).re = _
      rw [LinearMap.adjoint_inner_right]
    · simp
  have hterm : ∀ x y : Site d.toNat L, ∀ σ : Fin 2,
      (⟪annihilate (x, σ) ψ, annihilate (y, σ) ψ⟫_ℂ).re ≤
        (‖annihilate (x, σ) ψ‖ ^ 2 + ‖annihilate (y, σ) ψ‖ ^ 2) / 2 := by
    intro x y σ
    have h1 := Complex.re_le_norm ⟪annihilate (x, σ) ψ, annihilate (y, σ) ψ⟫_ℂ
    have h2 : ‖⟪annihilate (x, σ) ψ, annihilate (y, σ) ψ⟫_ℂ‖ ≤
        ‖annihilate (x, σ) ψ‖ * ‖annihilate (y, σ) ψ‖ :=
      norm_inner_le_norm (annihilate (x, σ) ψ) (annihilate (y, σ) ψ)
    nlinarith [sq_nonneg (‖annihilate (x, σ) ψ‖ - ‖annihilate (y, σ) ψ‖)]
  have hle1 : -(⟪ψ, hoppingOp G ψ⟫_ℂ).re ≤
      ∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
        if G.Adj x y then
          ∑ σ : Fin 2, (‖annihilate (x, σ) ψ‖ ^ 2 + ‖annihilate (y, σ) ψ‖ ^ 2) / 2
        else 0 := by
    rw [hneg]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    split_ifs
    · exact Finset.sum_le_sum fun σ _ => hterm x y σ
    · exact le_rfl
  have hsplit :
      (∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
        if G.Adj x y then
          ∑ σ : Fin 2, (‖annihilate (x, σ) ψ‖ ^ 2 + ‖annihilate (y, σ) ψ‖ ^ 2) / 2
        else 0) =
      ∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
        if G.Adj x y then ∑ σ : Fin 2, ‖annihilate (x, σ) ψ‖ ^ 2 else 0 := by
    have hhalf : ∀ x y : Site d.toNat L,
        (if G.Adj x y then
          ∑ σ : Fin 2, (‖annihilate (x, σ) ψ‖ ^ 2 + ‖annihilate (y, σ) ψ‖ ^ 2) / 2
        else 0) =
        (if G.Adj x y then (∑ σ : Fin 2, ‖annihilate (x, σ) ψ‖ ^ 2) / 2 else 0) +
        (if G.Adj x y then (∑ σ : Fin 2, ‖annihilate (y, σ) ψ‖ ^ 2) / 2 else 0) := by
      intro x y
      split_ifs
      · simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_div]
      · simp
    simp_rw [hhalf, Finset.sum_add_distrib]
    have hswap :
        (∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
          if G.Adj x y then (∑ σ : Fin 2, ‖annihilate (y, σ) ψ‖ ^ 2) / 2 else 0) =
        ∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
          if G.Adj x y then (∑ σ : Fin 2, ‖annihilate (x, σ) ψ‖ ^ 2) / 2 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      exact if_congr (G.adj_comm x y) rfl rfl
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  have hle2 :
      (∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
        if G.Adj x y then ∑ σ : Fin 2, ‖annihilate (x, σ) ψ‖ ^ 2 else 0) ≤
      2 * d.toReal * (torusSites d L : ℝ) := by
    calc (∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
            if G.Adj x y then ∑ σ : Fin 2, ‖annihilate (x, σ) ψ‖ ^ 2 else 0)
        = ∑ x : Site d.toNat L,
            ((Finset.univ.filter fun y => G.Adj x y).card : ℝ) *
              ∑ σ : Fin 2, ‖annihilate (x, σ) ψ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x : Site d.toNat L,
            (2 * d.toReal) * ∑ σ : Fin 2, ‖annihilate (x, σ) ψ‖ ^ 2 := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_
            (Finset.sum_nonneg fun σ _ => sq_nonneg _)
          have hdeg : ((Finset.univ.filter fun y => G.Adj x y).card : ℝ) ≤ (2 * d.toNat : ℝ) := by
            exact_mod_cast torusGraph_adj_card_le d.toNat L x
          simpa [dim_toReal_eq] using hdeg
      _ = 2 * d.toReal * ∑ p : Site d.toNat L × Fin 2, ‖annihilate p ψ‖ ^ 2 := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type]
      _ = 2 * d.toReal * ((n : ℝ) * ‖ψ‖ ^ 2) := by
          rw [sum_norm_annihilate_sq hψ]
      _ = 2 * d.toReal * (n : ℝ) := by rw [hnorm]; ring
      _ ≤ 2 * d.toReal * (torusSites d L : ℝ) := by
          have hnn : 0 ≤ 2 * d.toReal := by linarith [dim_pos d]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hnn
  linarith

private lemma hubbardModelOp_groundEnergy_le_zero (d : Dim) (L : ℕ) [NeZero L] (U : ℝ)
    (h : ℕ) (hh : h ≤ torusSites d L) :
    groundEnergy (hubbardModelOp (torusGraph d.toNat L) U)
      (electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ≤ 0 := by
  set G := torusGraph d.toNat L
  obtain ⟨S, hnd, hcard⟩ := exists_noDouble_card (V := Site d.toNat L)
    (n := torusSites d L - h) (by rw [card_site]; exact Nat.sub_le _ _)
  let ψ : Fock (Site d.toNat L × Fin 2) := EuclideanSpace.single S (1 : ℂ)
  have hψ_sec : ψ ∈ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) := by
    intro T hT
    have hne : T ≠ S := fun heq => hT (heq ▸ hcard)
    simp [ψ, fock_single_apply, hne]
  have hψ_norm : ‖ψ‖ = 1 := norm_single_one S
  have hhop : (hoppingOp G ψ) S = 0 := by
    unfold hoppingOp
    simp only [LinearMap.neg_apply, LinearMap.sum_apply]
    change (-(∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
      (if G.Adj x y then ∑ σ : Fin 2, create (x, σ) * annihilate (y, σ) else 0) ψ)) S = 0
    have h1 : ∀ u : Fock (Site d.toNat L × Fin 2), (-u) S = -(u S) := fun _ => rfl
    rw [h1, neg_eq_zero, fock_sum_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [fock_sum_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hadj
    · rw [LinearMap.sum_apply, fock_sum_apply]
      refine Finset.sum_eq_zero fun σ _ => ?_
      change create (x, σ) (annihilate (y, σ) ψ) S = 0
      rw [create_apply]
      split_ifs with hxS
      · have hne_xy : x ≠ y := G.ne_of_adj hadj
        have hann : (annihilate (y, σ) ψ) (S.erase (x, σ)) = 0 := by
          by_cases hy : (y, σ) ∈ S.erase (x, σ)
          · simp [annihilate, hy]
          · have hneS : insert (y, σ) (S.erase (x, σ)) ≠ S := by
              intro heq
              have hmem : (x, σ) ∈ insert (y, σ) (S.erase (x, σ)) := heq.symm ▸ hxS
              rcases Finset.mem_insert.mp hmem with hxy | hmem'
              · exact hne_xy (Prod.mk.inj hxy).1
              · exact (Finset.notMem_erase (x, σ) S) hmem'
            simp [annihilate, hy, ψ, fock_single_apply, hneS]
        rw [hann, mul_zero]
      · rfl
    · simp
  have hdbl : ∀ x : Site d.toNat L, (doubleOp x ψ) S = 0 := by
    intro x
    rw [doubleOp_apply, if_neg (hnd x)]
  have hexp0 : (⟪ψ, hubbardModelOp G U ψ⟫_ℂ).re = 0 := by
    have hinner : ⟪ψ, hubbardModelOp G U ψ⟫_ℂ = (hubbardModelOp G U ψ) S :=
      (fock_apply_eq_inner (hubbardModelOp G U ψ) S).symm
    rw [hinner]
    unfold hubbardModelOp
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply]
    have h1 : (hoppingOp G ψ + (U : ℂ) • ∑ x : Site d.toNat L, doubleOp x ψ) S =
        (hoppingOp G ψ) S + (U : ℂ) * ∑ x : Site d.toNat L, (doubleOp x ψ) S := by
      change (hoppingOp G ψ) S + (U : ℂ) * (∑ x : Site d.toNat L, doubleOp x ψ) S = _
      rw [fock_sum_apply]
    rw [h1, hhop]
    simp [hdbl]
  exact (csInf_le (groundEnergy_bddBelow _ _) ⟨ψ, hψ_sec, hψ_norm, hexp0.symm⟩)

/-- **Ground-state double-occupancy bound (Section 4.4):**
In any ground state `ρ` of `H` with `N - h` electrons (`U > 0`), `⟨N_2⟩ = ∑_x ⟨n_{x↑} n_{x↓}⟩ ≤ 2 d N / U`. -/
theorem hubbard_ground_double_le (d : Dim) (L : ℕ) [NeZero L] {U : ℝ} (hU : 0 < U)
    (h : ℕ) (hh : h ≤ torusSites d L) (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hground : IsHubbardGround d L U h ρ) :
    ∑ x : Site d.toNat L, stateExpect (doubleOp x) ρ ≤
      2 * d.toReal * (torusSites d L : ℝ) / U := by
  rcases hground with ⟨hpos, htr, hrange, hge⟩
  set G := torusGraph d.toNat L
  have hle0 : stateExpect (hubbardModelOp G U) ρ ≤ 0 := by
    rw [hge]
    exact hubbardModelOp_groundEnergy_le_zero d L U h hh
  have hexpand : stateExpect (hubbardModelOp G U) ρ =
      stateExpect (hoppingOp G) ρ + U * ∑ x : Site d.toNat L, stateExpect (doubleOp x) ρ := by
    unfold hubbardModelOp
    rw [stateExpect_add_left, stateExpect_smul_left, stateExpect_sum_left]
  have hhop_ge : -(2 * d.toReal * (torusSites d L : ℝ)) ≤ stateExpect (hoppingOp G) ρ := by
    have hS : ρ.IsSymmetric := hpos.1
    let hn : Module.finrank ℂ (Fock (Site d.toNat L × Fin 2)) =
        Module.finrank ℂ (Fock (Site d.toNat L × Fin 2)) := rfl
    let b := hS.eigenvectorBasis hn
    let μ := hS.eigenvalues hn
    have hdecomp := spectral_decomp ρ hS
    have hμnn := eigenvalues_nonneg ρ hpos hS
    have hμsum := sum_eigenvalues_eq_one ρ hS htr
    rw [hdecomp, stateExpect_sum_right]
    have hbound : ∑ i, μ i * -(2 * d.toReal * (torusSites d L : ℝ)) ≤
        ∑ i, μ i * stateExpect (hoppingOp G) (pureState (b i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : μ i = 0
      · simp [hi]
      · have hmem : b i ∈ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) := by
          have heig : ρ (b i) = (μ i : ℂ) • b i := apply_eigenvectorBasis_complex hS hn i
          have hμc : (μ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
          have hbi : b i = ρ ((μ i : ℂ)⁻¹ • b i) := by
            rw [map_smul, heig, smul_smul, inv_mul_cancel₀ hμc, one_smul]
          exact hrange ⟨(μ i : ℂ)⁻¹ • b i, hbi.symm⟩
        rw [stateExpect_pureState]
        exact mul_le_mul_of_nonneg_left
          (hoppingOp_re_inner_ge d L (Nat.sub_le _ _) hmem (b.orthonormal.1 i)) (hμnn i)
    rw [← Finset.sum_mul, hμsum, one_mul] at hbound
    exact hbound
  rw [le_div_iff₀ hU]
  linarith

/-! ### Part 3: Mean empty-site count identity -/

private lemma card_windowBox_containing (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ)
    (y : Site d.toNat L) :
    (Finset.univ.filter fun x : Site d.toNat L => y ∈ windowBox d L R ℓ x).card =
      (windowBox d L R ℓ 0).card := by
  refine Finset.card_bij (fun x _ => y - x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, windowBox] at hx ⊢
    intro j
    simpa using hx j
  · intro x₁ _ x₂ _ h
    have h' := congrArg (y - ·) h
    simpa only [sub_sub_cancel] using h'
  · intro z hz
    refine ⟨y - z, ?_, sub_sub_cancel y z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, windowBox] at hz ⊢
    intro j
    simpa [sub_sub_cancel] using hz j

private lemma sum_emptyOp_eq_smul_add_sum_doubleOp (d : Dim) (L : ℕ) [NeZero L]
    (h : ℕ) (hh : h ≤ torusSites d L)
    {ψ : Fock (Site d.toNat L × Fin 2)}
    (hψ : ψ ∈ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) :
    (∑ y : Site d.toNat L, emptyOp y) ψ =
      (h : ℂ) • ψ + (∑ y : Site d.toNat L, doubleOp y) ψ := by
  ext S
  have hadd : ∀ (u v : Fock (Site d.toNat L × Fin 2)), (u + v) S = u S + v S := fun _ _ => rfl
  have hsmul : ∀ (z : ℂ) (u : Fock (Site d.toNat L × Fin 2)), (z • u) S = z * u S := fun _ _ => rfl
  simp only [LinearMap.sum_apply, hadd, hsmul, fock_sum_apply, emptyOp_apply, doubleOp_apply]
  by_cases hcard : S.card = torusSites d L - h
  · have hpt : ∀ y : Site d.toNat L,
        (if (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S then ψ S else 0) =
        (1 - ((if (y, (0 : Fin 2)) ∈ S then (1 : ℂ) else 0) +
              (if (y, (1 : Fin 2)) ∈ S then (1 : ℂ) else 0))) * ψ S +
        (if (y, (0 : Fin 2)) ∈ S ∧ (y, (1 : Fin 2)) ∈ S then ψ S else 0) := by
      intro y
      by_cases h0 : (y, (0 : Fin 2)) ∈ S <;> by_cases h1 : (y, (1 : Fin 2)) ∈ S <;>
        simp [h0, h1] <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sum_site_occ_eq_card,
      card_site, hcard]
    have hsub : (torusSites d L : ℂ) - ((torusSites d L - h : ℕ) : ℂ) = (h : ℂ) := by
      rw [Nat.cast_sub hh]; ring
    rw [hsub]
  · simp [hψ S hcard]

/-- **Mean empty-site count (Section 4.4 remark):**
For any state `ρ` in `electronSector _ (N - h)`, the average number of empty sites in `W_ℓ(x)` is
`|W| * (h / N + ⟨N_2⟩ / N)`. -/
theorem avgWindowEmptyCount_eq (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (h : ℕ)
    (hh : h ≤ torusSites d L) (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    (hrange : LinearMap.range ρ ≤ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) :
    avgWindowEmptyCount d L R ℓ ρ =
      ((windowBox d L R ℓ 0).card : ℝ) *
        (holeDensity d L h + (∑ x : Site d.toNat L, stateExpect (doubleOp x) ρ) / (torusSites d L : ℝ)) := by
  have _ := hpos
  unfold avgWindowEmptyCount windowEmptyCount holeDensity
  have hsum_swap :
      ∑ x : Site d.toNat L, stateExpect (∑ y ∈ windowBox d L R ℓ x, emptyOp y) ρ =
      ((windowBox d L R ℓ 0).card : ℝ) * ∑ y : Site d.toNat L, stateExpect (emptyOp y) ρ := by
    simp_rw [stateExpect_sum_left]
    calc ∑ x : Site d.toNat L, ∑ y ∈ windowBox d L R ℓ x, stateExpect (emptyOp y) ρ
        = ∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
            if y ∈ windowBox d L R ℓ x then stateExpect (emptyOp y) ρ else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter]
          congr 1; ext y; simp
      _ = ∑ y : Site d.toNat L, ∑ x : Site d.toNat L,
            if y ∈ windowBox d L R ℓ x then stateExpect (emptyOp y) ρ else 0 := Finset.sum_comm
      _ = ∑ y : Site d.toNat L,
            ((Finset.univ.filter fun x => y ∈ windowBox d L R ℓ x).card : ℝ) *
              stateExpect (emptyOp y) ρ := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ y : Site d.toNat L, ((windowBox d L R ℓ 0).card : ℝ) * stateExpect (emptyOp y) ρ := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [card_windowBox_containing]
      _ = ((windowBox d L R ℓ 0).card : ℝ) * ∑ y : Site d.toNat L, stateExpect (emptyOp y) ρ := by
          rw [← Finset.mul_sum]
  have hempty_sum :
      ∑ y : Site d.toNat L, stateExpect (emptyOp y) ρ =
      (h : ℝ) + ∑ y : Site d.toNat L, stateExpect (doubleOp y) ρ := by
    rw [← stateExpect_sum_left, ← stateExpect_sum_left]
    have hmul : (∑ y : Site d.toNat L, emptyOp y) * ρ =
        (h : ℂ) • ρ + (∑ y : Site d.toNat L, doubleOp y) * ρ := by
      ext1 v
      exact sum_emptyOp_eq_smul_add_sum_doubleOp d L h hh (hrange ⟨v, rfl⟩)
    unfold stateExpect
    rw [hmul, map_add, map_smul, htr, smul_eq_mul, mul_one, Complex.add_re, Complex.natCast_re]
  rw [hsum_swap, hempty_sum]
  ring

/-! ### Part 4: Hole-process integral formula and mixed-to-pure transfer reduction -/

private lemma integrable_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ)
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ)
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integral_zero_measure]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, integral_add_measure (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_measure s μ f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma integral_holeProcessLaw (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (hR : 0 < R)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    (F : BoundedContinuousFunction (PointConfig d.toNat ℓ) ℝ) :
    ∫ ξ, F ξ ∂(holeProcessLaw d L R ℓ hR ρ hpos htr : Measure _) =
      ((torusSites d L : ℝ))⁻¹ * ∑ x : Site d.toNat L,
        ∑ S : Finset (Site d.toNat L × Fin 2),
          basisProb ρ S * F (windowHoleConfig d L R ℓ hR x S) := by
  have hNpos : 0 < (torusSites d L : ℝ) := torusSites_pos d L
  have hint_pt : ∀ (x : Site d.toNat L) (S : Finset (Site d.toNat L × Fin 2)),
      Integrable F (ENNReal.ofReal (basisProb ρ S / (torusSites d L : ℝ)) •
        Measure.dirac (windowHoleConfig d L R ℓ hR x S)) := by
    intro x S
    haveI : IsFiniteMeasure (ENNReal.ofReal (basisProb ρ S / (torusSites d L : ℝ)) •
        Measure.dirac (windowHoleConfig d L R ℓ hR x S)) :=
      ⟨by simp [Measure.smul_apply]⟩
    exact Integrable.of_bound F.continuous.aestronglyMeasurable ‖F‖
      (Filter.Eventually.of_forall fun ξ => F.norm_coe_le_norm ξ)
  change ∫ ξ, F ξ ∂(∑ x : Site d.toNat L, ∑ S : Finset (Site d.toNat L × Fin 2),
      ENNReal.ofReal (basisProb ρ S / (torusSites d L : ℝ)) •
        Measure.dirac (windowHoleConfig d L R ℓ hR x S)) = _
  rw [integral_finset_sum_measure _ _ _ (fun x _ =>
    integrable_finset_sum_measure _ _ _ fun S _ => hint_pt x S)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finset_sum_measure _ _ _ (fun S _ => hint_pt x S), Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [integral_smul_measure, integral_dirac' F _ F.continuous.stronglyMeasurable, smul_eq_mul,
    ENNReal.toReal_ofReal (div_nonneg (basisProb_nonneg hpos S) hNpos.le)]
  ring

private lemma basisProb_sum_smul {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (c : κ → ℝ) (T : κ → Module.End ℂ (Fock ι)) (S : Finset ι) :
    basisProb (∑ i ∈ s, (c i : ℂ) • T i) S = ∑ i ∈ s, c i * basisProb (T i) S := by
  unfold basisProb
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right,
    Complex.re_sum, Complex.re_ofReal_mul]

private lemma avgSpinDot_sum_smul {d : Dim} {L : ℕ} [NeZero L] {κ : Type*}
    (s : Finset κ) (c : κ → ℝ) (T : κ → Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (y : Site d.toNat L) :
    avgSpinDot (∑ i ∈ s, (c i : ℂ) • T i) y = ∑ i ∈ s, c i * avgSpinDot (T i) y := by
  unfold avgSpinDot
  simp_rw [stateExpect_sum_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

private lemma avgBoxSpinNorm_sum_smul {d : Dim} {L : ℕ} [NeZero L] (R ℓ : ℝ) {κ : Type*}
    (s : Finset κ) (c : κ → ℝ) (T : κ → Module.End ℂ (Fock (Site d.toNat L × Fin 2))) :
    avgBoxSpinNorm d L R ℓ (∑ i ∈ s, (c i : ℂ) • T i) =
      ∑ i ∈ s, c i * avgBoxSpinNorm d L R ℓ (T i) := by
  unfold avgBoxSpinNorm
  simp_rw [stateExpect_sum_right, Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  have hmul : ∀ x : Site d.toNat L,
      c i * stateExpect (boxSpinSq (windowBox d L R ℓ x)) (T i) /
        ((1 / 2 : ℝ) * ((windowBox d L R ℓ x).card : ℝ)) ^ 2 =
      c i * (stateExpect (boxSpinSq (windowBox d L R ℓ x)) (T i) /
        ((1 / 2 : ℝ) * ((windowBox d L R ℓ x).card : ℝ)) ^ 2) := fun _ => mul_div_assoc _ _ _
  simp_rw [hmul, ← Finset.mul_sum]
  ring

private lemma avgEventASpinNorm_sum_smul {d : Dim} {L : ℕ} [NeZero L] (R ℓ : ℝ) {κ : Type*}
    (s : Finset κ) (c : κ → ℝ) (T : κ → Module.End ℂ (Fock (Site d.toNat L × Fin 2))) :
    avgEventASpinNorm d L R ℓ (∑ i ∈ s, (c i : ℂ) • T i) =
      ∑ i ∈ s, c i * avgEventASpinNorm d L R ℓ (T i) := by
  unfold avgEventASpinNorm
  simp_rw [stateExpect_sum_right, Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  have hmul : ∀ x : Site d.toNat L,
      c i * stateExpect (hasHoleOp (windowBox d L R ℓ x) * boxSpinSq (windowBox d L R ℓ x)) (T i) /
        ((1 / 2 : ℝ) * ((windowBox d L R ℓ x).card : ℝ)) ^ 2 =
      c i * (stateExpect (hasHoleOp (windowBox d L R ℓ x) * boxSpinSq (windowBox d L R ℓ x)) (T i) /
        ((1 / 2 : ℝ) * ((windowBox d L R ℓ x).card : ℝ)) ^ 2) := fun _ => mul_div_assoc _ _ _
  simp_rw [hmul, ← Finset.mul_sum]
  ring

private lemma avgEventAProb_sum_smul {d : Dim} {L : ℕ} [NeZero L] (R ℓ : ℝ) {κ : Type*}
    (s : Finset κ) (c : κ → ℝ) (T : κ → Module.End ℂ (Fock (Site d.toNat L × Fin 2))) :
    avgEventAProb d L R ℓ (∑ i ∈ s, (c i : ℂ) • T i) =
      ∑ i ∈ s, c i * avgEventAProb d L R ℓ (T i) := by
  unfold avgEventAProb
  simp_rw [stateExpect_sum_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

private lemma convex_abs_sub_le {κ : Type*} (s : Finset κ) (μ a b : κ → ℝ) (B : ℝ)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hsum : ∑ i ∈ s, μ i = 1)
    (hbd : ∀ i ∈ s, 0 < μ i → |a i - b i| ≤ B) :
    |(∑ i ∈ s, μ i * a i) - (∑ i ∈ s, μ i * b i)| ≤ B := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ i ∈ s, (μ i * a i - μ i * b i)|
      ≤ ∑ i ∈ s, |μ i * a i - μ i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, μ i * B := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hμ i hi)]
        rcases eq_or_lt_of_le (hμ i hi) with h0 | hpos
        · simp [← h0]
        · exact mul_le_mul_of_nonneg_left (hbd i hi hpos) (hμ i hi)
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

private lemma windowBox_card_eq (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (x : Site d.toNat L) :
    (windowBox d L R ℓ x).card = (windowBox d L R ℓ 0).card := by
  refine Finset.card_bij (fun y _ => y - x) ?_ ?_ ?_
  · intro y hy
    simp only [windowBox, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    intro j
    simpa using hy j
  · intro y₁ _ y₂ _ h
    have h' := congrArg (· + x) h
    simpa only [sub_add_cancel] using h'
  · intro z hz
    refine ⟨z + x, ?_, add_sub_cancel_right z x⟩
    simp only [windowBox, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    intro j
    simpa [add_sub_cancel_right] using hz j

private lemma zero_mem_windowBox (d : Dim) (L : ℕ) [NeZero L] {R ℓ : ℝ}
    (hR : 0 < R) (hℓ : 0 < ℓ) :
    (0 : Site d.toNat L) ∈ windowBox d L R ℓ 0 := by
  simp only [windowBox, Finset.mem_filter, Finset.mem_univ, true_and, sub_self]
  intro _
  have ht : torusCoord (0 : ZMod L) = 0 := by
    unfold torusCoord
    simp
  rw [ht]
  simp only [Int.cast_zero, abs_zero]
  positivity

private lemma one_le_windowBox_card (d : Dim) (L : ℕ) [NeZero L] {R ℓ : ℝ}
    (hR : 0 < R) (hℓ : 0 < ℓ) :
    (1 : ℝ) ≤ ((windowBox d L R ℓ 0).card : ℝ) := by
  have h1 : 1 ≤ (windowBox d L R ℓ 0).card :=
    Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨0, zero_mem_windowBox d L hR hℓ⟩)
  exact_mod_cast h1

private lemma singleOp_apply {V : Type*} [Fintype V] [DecidableEq V] (x : V)
    (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    singleOp x ψ S =
      if ((x, (0 : Fin 2)) ∈ S ∧ (x, (1 : Fin 2)) ∉ S) ∨
         ((x, (1 : Fin 2)) ∈ S ∧ (x, (0 : Fin 2)) ∉ S)
      then ψ S else 0 := by
  unfold singleOp
  change siteNumber x ((2 - siteNumber x) ψ) S = _
  rw [siteNumber_apply]
  have hsub : ((2 - siteNumber x) ψ) S =
      (2 - ((if (x, (0 : Fin 2)) ∈ S then (1 : ℂ) else 0) +
        (if (x, (1 : Fin 2)) ∈ S then (1 : ℂ) else 0))) * ψ S := by
    have h2 : ((2 : Module.End ℂ (Fock (V × Fin 2))) ψ) S = (2 : ℂ) * ψ S := by
      have h2eq : (2 : Module.End ℂ (Fock (V × Fin 2))) = 1 + 1 := one_add_one_eq_two.symm
      have hone : (1 : Module.End ℂ (Fock (V × Fin 2))) ψ = ψ := rfl
      rw [h2eq, LinearMap.add_apply, hone]
      have hadd : (ψ + ψ) S = ψ S + ψ S := rfl
      rw [hadd]; ring
    have h1 : ((2 - siteNumber x) ψ) S =
        ((2 : Module.End ℂ (Fock (V × Fin 2))) ψ) S - siteNumber x ψ S := rfl
    rw [h1, h2, siteNumber_apply]
    ring
  rw [hsub]
  by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S <;>
    simp only [h0, h1, not_true_eq_false, not_false_eq_true, and_self, and_false, false_and,
      and_true, true_and, or_self, true_or, or_true, ↓reduceIte] <;> ring

private lemma spinOp_eq_sum_spinUnit {V : Type*} [Fintype V] [DecidableEq V]
    (a : Fin 3) (x : V) :
    spinOp a x = ∑ σ : Fin 2, ∑ τ : Fin 2, (pauli a σ τ / 2) • spinUnit x σ τ := by
  ext1 ψ
  ext S
  unfold spinOp spinUnit
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, fock_sum_apply]
  have hsmul : ∀ (z : ℂ) (u : Fock (V × Fin 2)), (z • u) S = z * u S := fun _ _ => rfl
  simp_rw [hsmul]
  have hsu : ∀ σ τ : Fin 2,
      ((singleOp x * (create (x, σ) * annihilate (x, τ))) ψ) S =
      if ((x, (0 : Fin 2)) ∈ S ∧ (x, (1 : Fin 2)) ∉ S) ∨
         ((x, (1 : Fin 2)) ∈ S ∧ (x, (0 : Fin 2)) ∉ S)
      then ((create (x, σ) * annihilate (x, τ)) ψ) S else 0 := fun σ τ =>
    singleOp_apply x ((create (x, σ) * annihilate (x, τ)) ψ) S
  simp_rw [hsu]
  by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S
  · simp only [h0, h1, not_true_eq_false, and_false, or_self, ↓reduceIte, mul_zero,
      Finset.sum_const_zero]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : ((create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2))) ψ) S = ψ S := by
      rw [numberOp_apply, if_pos h0]
    have h11 : ((create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2))) ψ) S = ψ S := by
      rw [numberOp_apply, if_pos h1]
    have h01 : ((create (x, (0 : Fin 2)) * annihilate (x, (1 : Fin 2))) ψ) S = 0 := by
      change create (x, (0 : Fin 2)) (annihilate (x, (1 : Fin 2)) ψ) S = 0
      rw [create_apply, if_pos h0]
      have hmem : (x, (1 : Fin 2)) ∈ S.erase (x, (0 : Fin 2)) :=
        Finset.mem_erase.mpr ⟨fun heq => absurd (Prod.mk.inj heq).2 (by decide), h1⟩
      simp [annihilate, hmem]
    have h10 : ((create (x, (1 : Fin 2)) * annihilate (x, (0 : Fin 2))) ψ) S = 0 := by
      change create (x, (1 : Fin 2)) (annihilate (x, (0 : Fin 2)) ψ) S = 0
      rw [create_apply, if_pos h1]
      have hmem : (x, (0 : Fin 2)) ∈ S.erase (x, (1 : Fin 2)) :=
        Finset.mem_erase.mpr ⟨fun heq => absurd (Prod.mk.inj heq).2 (by decide), h0⟩
      simp [annihilate, hmem]
    rw [h00, h11, h01, h10]
    fin_cases a <;> simp [pauli] <;> ring
  · simp [h0, h1]
  · simp [h0, h1]
  · simp only [h0, h1, false_and, or_self, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ => ?_
    have hnot : (x, σ) ∉ S := by fin_cases σ <;> assumption
    change (pauli a σ τ / 2) * create (x, σ) (annihilate (x, τ) ψ) S = 0
    rw [create_apply, if_neg hnot, mul_zero]

private lemma spinOp_zero {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    spinOp 0 x = (1 / 2 : ℂ) • (spinUnit x 0 1 + spinUnit x 1 0) := by
  rw [spinOp_eq_sum_spinUnit, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [pauli]

private lemma spinOp_one {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    spinOp 1 x = (1 / 2 : ℂ) • ((-Complex.I) • spinUnit x 0 1 + Complex.I • spinUnit x 1 0) := by
  rw [spinOp_eq_sum_spinUnit, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [pauli]
  module

private lemma spinOp_two {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    spinOp 2 x = (1 / 2 : ℂ) • (spinUnit x 0 0 - spinUnit x 1 1) := by
  rw [spinOp_eq_sum_spinUnit, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [pauli]
  module

private lemma spinDotOp_eq_spinUnits {V : Type*} [Fintype V] [DecidableEq V] (x y : V) :
    spinDotOp x y =
      (1 / 4 : ℂ) • ((spinUnit x 0 0 - spinUnit x 1 1) * (spinUnit y 0 0 - spinUnit y 1 1)) +
      (1 / 2 : ℂ) • (spinUnit x 0 1 * spinUnit y 1 0 + spinUnit x 1 0 * spinUnit y 0 1) := by
  unfold spinDotOp
  rw [Fin.sum_univ_three, spinOp_zero x, spinOp_zero y, spinOp_one x, spinOp_one y,
    spinOp_two x, spinOp_two y]
  set u01 := spinUnit x 0 1
  set u10 := spinUnit x 1 0
  set v01 := spinUnit y 0 1
  set v10 := spinUnit y 1 0
  have hI1 : (-Complex.I) • u01 * ((-Complex.I) • v01) = (-1 : ℂ) • (u01 * v01) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul_neg, Complex.I_mul_I]
  have hI2 : (-Complex.I) • u01 * (Complex.I • v10) = u01 * v10 := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hI3 : Complex.I • u10 * ((-Complex.I) • v01) = u10 * v01 := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hI4 : Complex.I • u10 * (Complex.I • v10) = (-1 : ℂ) • (u10 * v10) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I]
  have h1 : ((-Complex.I) • u01 + Complex.I • u10) * ((-Complex.I) • v01 + Complex.I • v10) =
      (-1 : ℂ) • (u01 * v01) + u01 * v10 + u10 * v01 + (-1 : ℂ) • (u10 * v10) := by
    rw [add_mul, mul_add, mul_add, hI1, hI2, hI3, hI4]
    abel
  have h0 : (u01 + u10) * (v01 + v10) =
      u01 * v01 + u01 * v10 + u10 * v01 + u10 * v10 := by
    rw [add_mul, mul_add, mul_add]
    abel
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, h0,
      smul_mul_assoc, mul_smul_comm, smul_smul, h1,
      smul_mul_assoc, mul_smul_comm, smul_smul]
  module

private lemma boxSpinSq_eq_sum_spinDotOp {V : Type*} [Fintype V] [DecidableEq V] (W : Finset V) :
    boxSpinSq W = ∑ u ∈ W, ∑ v ∈ W, spinDotOp u v := by
  unfold boxSpinSq boxSpinComp spinDotOp
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_comm

private lemma basisProb_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : Fock ι) (S : Finset ι) :
    basisProb (pureState ψ) S = ‖ψ S‖ ^ 2 := by
  unfold basisProb pureState
  simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_smul_right]
  rw [← fock_apply_eq_inner ψ S, ← inner_conj_symm, ← fock_apply_eq_inner ψ S]
  have h1 : starRingEnd ℂ (ψ S) * ψ S = ⟪ψ S, ψ S⟫_ℂ := by
    rw [RCLike.inner_apply]
    first | ring | (simp only [Complex.star_def]; ring)
  rw [h1, complex_inner_self, Complex.ofReal_re]

private lemma hasHoleOp_apply {V : Type*} [Fintype V] [DecidableEq V]
    (W : Finset V) (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    hasHoleOp W ψ S =
      if ∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then ψ S else 0 := rfl

private lemma stateExpect_hasHoleOp_pureState {V : Type*} [Fintype V] [DecidableEq V]
    (W : Finset V) (ψ : Fock (V × Fin 2)) :
    stateExpect (hasHoleOp W) (pureState ψ) =
      ∑ S : Finset (V × Fin 2),
        if ∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then ‖ψ S‖ ^ 2 else 0 := by
  rw [stateExpect_pureState, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  change (⟪ψ S, if ∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then ψ S else 0⟫_ℂ).re = _
  split_ifs
  · rw [complex_inner_self, Complex.ofReal_re]
  · simp

private lemma avgBoxSpinNorm_eq (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) :
    avgBoxSpinNorm d L R ℓ ρ =
      (((1 / 2 : ℝ) * ((windowBox d L R ℓ 0).card : ℝ)) ^ 2)⁻¹ *
        (((torusSites d L : ℝ))⁻¹ * ∑ x : Site d.toNat L,
          stateExpect (boxSpinSq (windowBox d L R ℓ x)) ρ) := by
  unfold avgBoxSpinNorm
  have hsum :
      (∑ x : Site d.toNat L,
        stateExpect (boxSpinSq (windowBox d L R ℓ x)) ρ /
          ((1 / 2 : ℝ) * ((windowBox d L R ℓ x).card : ℝ)) ^ 2) =
      (∑ x : Site d.toNat L, stateExpect (boxSpinSq (windowBox d L R ℓ x)) ρ) *
        (((1 / 2 : ℝ) * ((windowBox d L R ℓ 0).card : ℝ)) ^ 2)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [windowBox_card_eq d L R ℓ x, div_eq_mul_inv]
  rw [hsum]
  ring

private lemma avgEventASpinNorm_eq (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) :
    avgEventASpinNorm d L R ℓ ρ =
      (((1 / 2 : ℝ) * ((windowBox d L R ℓ 0).card : ℝ)) ^ 2)⁻¹ *
        (((torusSites d L : ℝ))⁻¹ * ∑ x : Site d.toNat L,
          stateExpect (hasHoleOp (windowBox d L R ℓ x) * boxSpinSq (windowBox d L R ℓ x)) ρ) := by
  unfold avgEventASpinNorm
  have hsum :
      (∑ x : Site d.toNat L,
        stateExpect (hasHoleOp (windowBox d L R ℓ x) * boxSpinSq (windowBox d L R ℓ x)) ρ /
          ((1 / 2 : ℝ) * ((windowBox d L R ℓ x).card : ℝ)) ^ 2) =
      (∑ x : Site d.toNat L,
        stateExpect (hasHoleOp (windowBox d L R ℓ x) * boxSpinSq (windowBox d L R ℓ x)) ρ) *
        (((1 / 2 : ℝ) * ((windowBox d L R ℓ 0).card : ℝ)) ^ 2)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [windowBox_card_eq d L R ℓ x, div_eq_mul_inv]
  rw [hsum]
  ring

private lemma hasHoleOp_mul_boxSpinSq_eq {V : Type*} [Fintype V] [DecidableEq V] (W : Finset V) :
    hasHoleOp W * boxSpinSq W = ∑ u ∈ W, ∑ v ∈ W, hasHoleOp W * spinDotOp u v := by
  rw [boxSpinSq_eq_sum_spinDotOp]
  simp_rw [Finset.mul_sum]

private lemma avgBoxSpinNorm_eq_sum_avgSpinDot (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) :
    avgBoxSpinNorm d L R ℓ ρ =
      (((1 / 2 : ℝ) * ((windowBox d L R ℓ 0).card : ℝ)) ^ 2)⁻¹ *
        ∑ u₀ ∈ windowBox d L R ℓ 0, ∑ v₀ ∈ windowBox d L R ℓ 0, avgSpinDot ρ (v₀ - u₀) := by
  rw [avgBoxSpinNorm_eq]
  congr 1
  have hshift : ∀ (x : Site d.toNat L) (f : Site d.toNat L → ℝ),
      ∑ u ∈ windowBox d L R ℓ x, f u = ∑ u₀ ∈ windowBox d L R ℓ 0, f (x + u₀) := by
    intro x f
    refine (Finset.sum_bij (fun u₀ _ => x + u₀) ?_ ?_ ?_ ?_).symm
    · intro u₀ hu₀
      simp only [windowBox, Finset.mem_filter, Finset.mem_univ, true_and] at hu₀ ⊢
      intro j
      have hcoord : (x + u₀) j - x j = u₀ j - (0 : Site d.toNat L) j := by
        change x j + u₀ j - x j = u₀ j - 0
        abel
      rw [hcoord]
      exact hu₀ j
    · intro u₁ _ u₂ _ h
      exact add_left_cancel h
    · intro u hu
      refine ⟨u - x, ?_, by abel⟩
      simp only [windowBox, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      intro j
      have hcoord : (u - x) j - (0 : Site d.toNat L) j = u j - x j := by
        change u j - x j - 0 = u j - x j
        abel
      rw [hcoord]
      exact hu j
    · intro _ _; rfl
  have hbox : ∀ x : Site d.toNat L,
      stateExpect (boxSpinSq (windowBox d L R ℓ x)) ρ =
        ∑ u₀ ∈ windowBox d L R ℓ 0, ∑ v₀ ∈ windowBox d L R ℓ 0,
          stateExpect (spinDotOp (x + u₀) (x + v₀)) ρ := by
    intro x
    rw [boxSpinSq_eq_sum_spinDotOp, stateExpect_sum_left, hshift]
    refine Finset.sum_congr rfl fun u₀ _ => ?_
    rw [stateExpect_sum_left, hshift]
  simp_rw [hbox]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₀ _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v₀ _ => ?_
  unfold avgSpinDot
  congr 1
  refine Finset.sum_bij (fun x _ => x + u₀) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => add_right_cancel h)
    (fun x' _ => ⟨x' - u₀, Finset.mem_univ _, by abel⟩) ?_
  intro x _
  have hv : x + v₀ = (x + u₀) + (v₀ - u₀) := by abel
  rw [hv]

private lemma abs_avgBoxSpinNorm_sub_le (d : Dim) (L : ℕ) [NeZero L] {R ℓ B : ℝ}
    (hR : 0 < R) (hℓ : 0 < ℓ)
    (ρ ρ' : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hspin : ∀ y : Site d.toNat L, |avgSpinDot ρ y - avgSpinDot ρ' y| ≤ B) :
    |avgBoxSpinNorm d L R ℓ ρ - avgBoxSpinNorm d L R ℓ ρ'| ≤ 4 * B := by
  rw [avgBoxSpinNorm_eq_sum_avgSpinDot, avgBoxSpinNorm_eq_sum_avgSpinDot, ← mul_sub, abs_mul]
  have hW1 : (1 : ℝ) ≤ ((windowBox d L R ℓ 0).card : ℝ) := one_le_windowBox_card d L hR hℓ
  have hWpos : (0 : ℝ) < ((windowBox d L R ℓ 0).card : ℝ) := by linarith
  have hden_pos : 0 < ((1 / 2 : ℝ) * ((windowBox d L R ℓ 0).card : ℝ)) ^ 2 := by positivity
  rw [abs_of_pos (inv_pos.mpr hden_pos)]
  have hsum :
      |(∑ u₀ ∈ windowBox d L R ℓ 0, ∑ v₀ ∈ windowBox d L R ℓ 0, avgSpinDot ρ (v₀ - u₀)) -
        (∑ u₀ ∈ windowBox d L R ℓ 0, ∑ v₀ ∈ windowBox d L R ℓ 0, avgSpinDot ρ' (v₀ - u₀))| ≤
      ((windowBox d L R ℓ 0).card : ℝ) ^ 2 * B := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ u₀ ∈ windowBox d L R ℓ 0,
            ((∑ v₀ ∈ windowBox d L R ℓ 0, avgSpinDot ρ (v₀ - u₀)) -
             (∑ v₀ ∈ windowBox d L R ℓ 0, avgSpinDot ρ' (v₀ - u₀)))|
        ≤ ∑ u₀ ∈ windowBox d L R ℓ 0,
            |(∑ v₀ ∈ windowBox d L R ℓ 0, avgSpinDot ρ (v₀ - u₀)) -
             (∑ v₀ ∈ windowBox d L R ℓ 0, avgSpinDot ρ' (v₀ - u₀))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u₀ ∈ windowBox d L R ℓ 0, ((windowBox d L R ℓ 0).card : ℝ) * B := by
          refine Finset.sum_le_sum fun u₀ _ => ?_
          rw [← Finset.sum_sub_distrib]
          calc |∑ v₀ ∈ windowBox d L R ℓ 0, (avgSpinDot ρ (v₀ - u₀) - avgSpinDot ρ' (v₀ - u₀))|
              ≤ ∑ v₀ ∈ windowBox d L R ℓ 0, |avgSpinDot ρ (v₀ - u₀) - avgSpinDot ρ' (v₀ - u₀)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _v₀ ∈ windowBox d L R ℓ 0, B := Finset.sum_le_sum fun v₀ _ => hspin (v₀ - u₀)
            _ = ((windowBox d L R ℓ 0).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((windowBox d L R ℓ 0).card : ℝ) ^ 2 * B := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hden_pos).le
  have hsimp : (((1 / 2 : ℝ) * ((windowBox d L R ℓ 0).card : ℝ)) ^ 2)⁻¹ *
      (((windowBox d L R ℓ 0).card : ℝ) ^ 2 * B) = 4 * B := by
    field_simp [hWpos.ne']
    ring
  linarith

private def avgHoleInt (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (hR : 0 < R)
    (F : BoundedContinuousFunction (PointConfig d.toNat ℓ) ℝ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : ℝ :=
  ((torusSites d L : ℝ))⁻¹ * ∑ x : Site d.toNat L,
    ∑ S : Finset (Site d.toNat L × Fin 2),
      basisProb ρ S * F (windowHoleConfig d L R ℓ hR x S)

section Transfer

open HubbardCoexistence.Phys HubbardCoexistence.Phys.Compare HubbardCoexistence.Phys.HubLocal

private def ungauge {V : Type*} [Fintype V] [DecidableEq V]
    (g : TJConf V → ℝ) (φ : TJConf V → ℂ) : Fock (V × Fin 2) :=
  ∑ η : TJConf V, ((g η : ℂ) * φ η) • EuclideanSpace.single (emb η) (1 : ℂ)

private lemma exists_pull_sharp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {g : TJConf V → ℝ}
    (hg : IsLocalGauge G g) {Δ : ℕ} (hG : DegLe G Δ) {U : ℝ} (hU : 2 ≤ U)
    (hUC : 3 * (Δ : ℝ) + U / 2 + 2 * (Rot.rotC Δ / U) ≤ 7 * U / 8)
    {h : ℕ} (hh : h ≤ Fintype.card V) {B : ℝ}
    {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ electronSector (V × Fin 2) (Fintype.card V - h))
    (hn : ‖ψ‖ = 1)
    (hE : expect (hubbardOp G U) ψ ≤ U * h / 2 + eTJ G (4 / U) h + B) :
    ∃ X, IsPull g G Δ U h
        (Rot.rotC Δ / U * h + Rot.rotC Δ * Fintype.card V / U ^ 2 + B) ψ X ∧
      ∑ c, (doublons c.2 : ℝ) * ‖X c‖ ^ 2 ≤
        2 * (Rot.rotC Δ / U * h + Rot.rotC Δ * Fintype.card V / U ^ 2 + B) / U ∧
      ∑ T, qf (tjMat (stdSign V) G (4 / U)) (ens g X T) +
        (Δ : ℝ) * ∑ c, (doublons c.2 : ℝ) * ‖X c‖ ^ 2 ≤
        eTJ G (4 / U) h + (Rot.rotC Δ / U * h + Rot.rotC Δ * Fintype.card V / U ^ 2 + B) := by
  have hU1 : 1 ≤ U := by linarith
  have hU0 : 0 < U := by linarith
  have hUC1 : 3 * (Δ : ℝ) + 1 + 2 * (Rot.rotC Δ / U) ≤ 7 * U / 8 := by linarith
  obtain ⟨X, hX⟩ := exists_pull hg hG hU1 hUC1 hh hψ hn hE
  refine ⟨X, hX, ?_⟩
  set s := stdSign (V × Fin 2)
  set C := Rot.rotC Δ
  set W := Rot.rotE s G U
  have hW : RotData s G U C W := rotData_rotE s hG hU1
  set P : TagConf V → Prop := fun c => TagValid 0 c ∧ c.2.card = Fintype.card V - h
  have hlift : SuppOn P (lift ψ) := by
    intro c hc
    unfold lift
    split_ifs with h0
    · refine hψ c.2 fun h1 => hc ⟨⟨by rw [h0]; rfl, by simp [h0]⟩, h1⟩
    · rfl
  have hsr : SuppOn P (reV X) :=
    (hW.supp 0 _ _).mpr (by rw [← hX.re_eq]; exact fun c hc => by simp [reV, hlift c hc])
  have hsi : SuppOn P (imV X) :=
    (hW.supp 0 _ _).mpr (by rw [← hX.im_eq]; exact fun c hc => by simp [imV, hlift c hc])
  set M := ∑ c, (doublons c.2 : ℝ) * ‖X c‖ ^ 2 with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun c _ => by positivity
  have h1 := state_lower hg hG hU0 hW hh hsr
  have h2 := state_lower hg hG hU0 hW hh hsi
  rw [← hX.re_eq] at h1
  rw [← hX.im_eq] at h2
  have hMsplit : M = ∑ c, (doublons c.2 : ℝ) * reV X c ^ 2 + ∑ c, (doublons c.2 : ℝ) * imV X c ^ 2 :=
    sum_weight_reim _ _
  have hEsplit : expect (hubbardOp G U) ψ = qf (tagMat s G U) (reV (lift ψ)) +
      qf (tagMat s G U) (imV (lift ψ)) := by rw [← qf_tagMat_lift, qf_reim]
  have hnsplit : nsq (reV X) + nsq (imV X) = 1 := by rw [← nsq_reim, hX.norm]
  set κ : ℝ := 7 * U / 8 - 2 * Δ - 2 * (C / U) with hκ
  set A : ℝ := C / U * h + C * Fintype.card V / U ^ 2 with hA
  have hmain : ∑ T, qf (tjMat (stdSign V) G (4 / U)) (ens g X T) + κ * M ≤
      eTJ G (4 / U) h + (A + B) := by
    rw [sum_qf_ens, hMsplit]
    have e1 : U * h / 2 * nsq (reV X) + U * h / 2 * nsq (imV X) = U * h / 2 := by
      rw [← mul_add, hnsplit, mul_one]
    have e2 : A * nsq (reV X) + A * nsq (imV X) = A := by rw [← mul_add, hnsplit, mul_one]
    rw [mul_add]
    linarith
  have hfill : eTJ G (4 / U) h ≤
      ∑ T : Conf V, eTJ G (4 / U) (h + T.card) * nsq (ens g X T) + Δ * M := by
    rw [hM, ← hX.dbl, Finset.mul_sum, ← Finset.sum_add_distrib]
    calc eTJ G (4 / U) h = ∑ T, eTJ G (4 / U) h * nsq (ens g X T) := by
          rw [← Finset.mul_sum, hX.total, mul_one]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun T _ => ?_
          by_cases h0 : ens g X T = 0
          · simp [h0, nsq]
          · obtain ⟨η, hη⟩ := Function.ne_iff.mp h0
            have hTcard : h + T.card ≤ Fintype.card V := by
              have hEq : (holes η).card = h + T.card := by
                by_contra hne; exact hη (hX.supp T η hne)
              rw [← hEq]
              exact Finset.card_le_univ _
            have h3 := tj_fill_many (G := G) (stdSign V) hG (J := 4 / U) (by positivity) h T.card hTcard
            have h4 := mul_le_mul_of_nonneg_right h3 (nsq_nonneg (ens g X T))
            rw [add_mul, mul_assoc] at h4
            exact h4
  have hbot : ∑ T : Conf V, eTJ G (4 / U) (h + T.card) * nsq (ens g X T) ≤
      ∑ T, qf (tjMat (stdSign V) G (4 / U)) (ens g X T) :=
    Finset.sum_le_sum fun T _ => bot_mul_nsq_le _ _ (hX.supp T)
  have hκ_ge : (Δ : ℝ) + U / 2 ≤ κ := by rw [hκ]; linarith
  have hκM : ((Δ : ℝ) + U / 2) * M ≤ κ * M := mul_le_mul_of_nonneg_right hκ_ge hM0
  have hmul : (Δ : ℝ) * M + U / 2 * M ≤ κ * M := by
    simpa only [add_mul] using hκM
  have hcomm : M * U = 2 * (U / 2 * M) := by ring
  constructor
  · rw [le_div_iff₀ hU0, hcomm]
    linarith
  · have hU2M : 0 ≤ U / 2 * M := mul_nonneg (by positivity) hM0
    linarith

private lemma torus_energy_bridge (d : Dim) (L : ℕ) [NeZero L] (hL : IsEvenTorusSize L)
    (U : ℝ) (h : ℕ) (hh : h ≤ torusSites d L) :
    eTJ (torusGraph d.toNat L) (4 / U) h = torusF d L U h ∧
    (∀ ψ : Fock (Site d.toNat L × Fin 2),
      ψ ∈ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) → ‖ψ‖ = 1 →
      (⟪ψ, hubbardModelOp (torusGraph d.toNat L) U ψ⟫_ℂ).re =
        groundEnergy (hubbardModelOp (torusGraph d.toNat L) U)
          (electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) →
      expect (hubbardOp (torusGraph d.toNat L) U) ψ =
        eHub (torusGraph d.toNat L) U (Fintype.card (Site d.toNat L) - h)) := by
  constructor
  · have h1 := tJEnergy_eq (torusGraph d.toNat L) (torus_bipartite d.toNat L hL.2) (4 / U) h
      (by rw [card_site]; exact hh)
    rw [card_site] at h1
    simpa only [torusF, exchangeJ] using h1.symm
  · intro ψ hψ hnorm hge
    set G := torusGraph d.toNat L
    set K := electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)
    have hAB : ∀ φ ∈ K, hubbardOp G U φ = hubbardModelOp G U φ + ((U / 2 * (h : ℝ) : ℝ) : ℂ) • φ := by
      intro φ hφ
      have h1 := hubbardOp_eq_hubbardModelOp_add_smul G U (torusSites d L - h) hφ
      have hdiff : ((Fintype.card (Site d.toNat L) : ℝ) - ((torusSites d L - h : ℕ) : ℝ)) = (h : ℝ) := by
        rw [card_site, Nat.cast_sub hh]; ring
      rwa [hdiff] at h1
    have hne : ∃ φ : Fock (Site d.toNat L × Fin 2), φ ∈ K ∧ ‖φ‖ = 1 := by
      obtain ⟨φ, hφ, h1⟩ := exists_unit_projected_sector (V := Site d.toNat L)
        (n := torusSites d L - h) (by rw [card_site]; exact Nat.sub_le _ _)
      exact ⟨φ, hφ.2, h1⟩
    have hge_shift : groundEnergy (hubbardOp G U) K =
        groundEnergy (hubbardModelOp G U) K + U / 2 * (h : ℝ) :=
      groundEnergy_add_const _ _ K (U / 2 * (h : ℝ)) hne hAB
    have hexp_def : expect (hubbardOp G U) ψ = (⟪ψ, hubbardOp G U ψ⟫_ℂ).re := by
      first
      | rfl
      | (unfold expect; rw [← inner_conj_symm, Complex.conj_re])
      | (unfold expect stateExpect; rw [LocalGauge.trace_pureOp])
      | (unfold expect; rw [LocalGauge.trace_pureOp])
    rw [hexp_def, hAB ψ hψ, inner_add_right, inner_smul_right, inner_self_fock, hnorm]
    simp only [one_pow, Complex.ofReal_one, mul_one, Complex.add_re, Complex.ofReal_re]
    rw [hge, ← hge_shift, card_site]
    exact hubbardEnergy_eq G U (torusSites d L - h)

private lemma torus_bridge_data (d : Dim) (L : ℕ) [NeZero L] (hL : IsEvenTorusSize L)
    (U : ℝ) (h : ℕ) (hh : h ≤ torusSites d L) :
    DegLe (torusGraph d.toNat L) (2 * d.toNat) ∧
    Bipartite (torusGraph d.toNat L) ∧
    eTJ (torusGraph d.toNat L) (4 / U) h = torusF d L U h ∧
    (∀ ψ : Fock (Site d.toNat L × Fin 2),
      ψ ∈ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) → ‖ψ‖ = 1 →
      (⟪ψ, hubbardModelOp (torusGraph d.toNat L) U ψ⟫_ℂ).re =
        groundEnergy (hubbardModelOp (torusGraph d.toNat L) U)
          (electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) →
      expect (hubbardOp (torusGraph d.toNat L) U) ψ =
        eHub (torusGraph d.toNat L) U (Fintype.card (Site d.toNat L) - h)) := by
  refine ⟨fun x => torusGraph_adj_card_le d.toNat L x, ?_, torus_energy_bridge d L hL U h hh⟩
  let f : ZMod L →+* ZMod 2 := ZMod.castHom hL.2.two_dvd (ZMod 2)
  let p : Site d.toNat L → ZMod 2 := fun x => ∑ j, f (x j)
  have hstep : ∀ (x : Site d.toNat L) (j : Fin d.toNat), p (x + Pi.single j 1) = p x + 1 := by
    intro x j
    simp only [p, Pi.add_apply, map_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hflip : ∀ a : ZMod 2, decide (a = 0) ≠ decide (a + 1 = 0) := by decide
  refine ⟨fun x => decide (p x = 0), ?_⟩
  rintro x y ⟨_, j, rfl | rfl⟩
  · simpa only [hstep] using hflip (p x)
  · simpa only [hstep] using (hflip (p y)).symm

/-! #### Ungauge properties (needed by SW/dephasing bounds and Kraus channel) -/

private lemma ungauge_apply {V : Type*} [Fintype V] [DecidableEq V]
    (g : TJConf V → ℝ) (φ : TJConf V → ℂ) (S : Finset (V × Fin 2)) :
    ungauge g φ S = ∑ η : TJConf V, if S = emb η then (g η : ℂ) * φ η else 0 := by
  unfold ungauge
  rw [fock_sum_apply]
  refine Finset.sum_congr rfl fun η _ => ?_
  change ((g η : ℂ) * φ η) * (EuclideanSpace.single (emb η) (1 : ℂ)) S = _
  rw [fock_single_apply]
  split_ifs <;> simp

private lemma ungauge_emb {V : Type*} [Fintype V] [DecidableEq V]
    (g : TJConf V → ℝ) (φ : TJConf V → ℂ) (η : TJConf V) :
    ungauge g φ (emb η) = (g η : ℂ) * φ η := by
  rw [ungauge_apply, Finset.sum_eq_single η]
  · simp
  · intro η' _ hne
    rw [ite_eq_right fun h => hne (emb_injective h).symm]
  · intro h; exact absurd (Finset.mem_univ η) h

private lemma gauged_ungauge {V : Type*} [Fintype V] [DecidableEq V]
    {g : TJConf V → ℝ} (hg : ∀ η, g η * g η = 1) (φ : TJConf V → ℂ) :
    LocalGauge.gauged g (ungauge g φ) = φ := by
  funext η
  unfold LocalGauge.gauged
  rw [ungauge_emb, ← mul_assoc]
  have h1 : (g η : ℂ) * (g η : ℂ) = 1 := by exact_mod_cast hg η
  rw [h1, one_mul]

private lemma ungauge_mem_projected {V : Type*} [Fintype V] [DecidableEq V]
    (g : TJConf V → ℝ) (φ : TJConf V → ℂ) :
    ungauge g φ ∈ projectedSpace V := by
  intro S hnd
  rw [ungauge_apply]
  refine Finset.sum_eq_zero fun η _ => ?_
  split_ifs with h
  · exact absurd (h ▸ noDouble_emb η) hnd
  · rfl

section SWDephaseHelpers

open scoped Matrix.Norms.L2Operator

private def swDiagOp {V : Type*} [Fintype V] [DecidableEq V] (f : Conf V → ℝ) :
    Module.End ℂ (Fock (V × Fin 2)) where
  toFun ψ := WithLp.toLp 2 fun S => (f S : ℂ) * ψ S
  map_add' ψ χ := by ext S; simp [mul_add]
  map_smul' z ψ := by ext S; simp [mul_left_comm]

private def swDiagM {V : Type*} [Fintype V] [DecidableEq V] (f : Conf V → ℝ) :
    Matrix (TagConf V) (TagConf V) ℝ :=
  Matrix.diagonal fun c => f c.2

private def swDiagTJ {V : Type*} [Fintype V] [DecidableEq V] (fH : Finset V → ℝ) :
    Matrix (TJConf V) (TJConf V) ℝ :=
  Matrix.diagonal fun η => fH (holes η)

private def swSpinDotM {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule (V × Fin 2)) (u v : V) : Matrix (TagConf V) (TagConf V) ℝ :=
  (1 / 4 : ℝ) • ((siteM s u 0 0 - siteM s u 1 1) * (siteM s v 0 0 - siteM s v 1 1)) +
  (1 / 2 : ℝ) • (siteM s u 0 1 * siteM s v 1 0 + siteM s u 1 0 * siteM s v 0 1)

private lemma sw_cexp_local_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ)
    (s : SignRule (V × Fin 2)) (A : Finset V) (M : Matrix (TagConf V) (TagConf V) ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hM : ‖M‖ ≤ B)
    (hcomm : ∀ ε (b : Rot.Bond V), b.1 ∉ A → b.2.1 ∉ A → Commute (Rot.hopM s ε b) M)
    {U : ℝ} (hU : 0 < U) :
    ‖Rot.cexp (U⁻¹ • Rot.genM s G) M 1 - M‖ ≤ 16 * (Δ : ℝ) * (A.card : ℝ) * B / U := by
  let t : Rot.Bond V → Matrix (TagConf V) (TagConf V) ℝ :=
    fun b => Rot.hopM s (-1) b - Rot.hopM s 1 b
  have ht : Rot.genM s G = ∑ b ∈ Rot.bonds G, t b := by
    simp only [Rot.genM, Rot.Vop, t, Finset.sum_sub_distrib]; abel
  have ht2 : ∀ b, ‖t b‖ ≤ 2 := fun b =>
    (norm_sub_le _ _).trans (by linarith [Rot.hopM_norm_le s (-1) b, Rot.hopM_norm_le s 1 b])
  have h0 : ∀ b, ¬(b.1 ∈ A ∨ b.2.1 ∈ A) → Rot.cm (t b) M = 0 := by
    intro b hb
    rw [not_or] at hb
    have hcm1 : Rot.cm (Rot.hopM s (-1) b) M = 0 := sub_eq_zero.mpr (hcomm (-1) b hb.1 hb.2).eq
    have hcm2 : Rot.cm (Rot.hopM s 1 b) M = 0 := sub_eq_zero.mpr (hcomm 1 b hb.1 hb.2).eq
    have : Rot.cm (t b) M = Rot.cm (Rot.hopM s (-1) b) M - Rot.cm (Rot.hopM s 1 b) M := by
      simp only [t, Rot.cm]; noncomm_ring
    rw [this, hcm1, hcm2, sub_zero]
  have h4 : ∀ b, ‖Rot.cm (t b) M‖ ≤ 4 * B := by
    intro b
    refine (Rot.norm_cm_le _ _).trans ?_
    have := mul_le_mul (ht2 b) hM (norm_nonneg _) zero_le_two
    linarith
  have hcm_le : ‖Rot.cm (Rot.genM s G) M‖ ≤ 16 * (Δ : ℝ) * (A.card : ℝ) * B := by
    rw [ht, Rot.cm_sum_left]
    have h5 : ∑ b ∈ Rot.bonds G, Rot.cm (t b) M =
        ∑ b ∈ (Rot.bonds G).filter (fun b => b.1 ∈ A ∨ b.2.1 ∈ A), Rot.cm (t b) M := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs with hb
      · rfl
      · exact h0 b hb
    rw [h5]
    have h6 : (((Rot.bonds G).filter fun b => b.1 ∈ A ∨ b.2.1 ∈ A).card : ℝ) ≤
        4 * (Δ : ℝ) * (A.card : ℝ) := by
      exact_mod_cast card_touch_sites_le hG A
    calc ‖∑ b ∈ (Rot.bonds G).filter (fun b => b.1 ∈ A ∨ b.2.1 ∈ A), Rot.cm (t b) M‖
        ≤ ∑ b ∈ (Rot.bonds G).filter (fun b => b.1 ∈ A ∨ b.2.1 ∈ A), ‖Rot.cm (t b) M‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _b ∈ (Rot.bonds G).filter (fun b => b.1 ∈ A ∨ b.2.1 ∈ A), (4 * B) :=
          Finset.sum_le_sum fun b _ => h4 b
      _ = (((Rot.bonds G).filter fun b => b.1 ∈ A ∨ b.2.1 ∈ A).card : ℝ) * (4 * B) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (Δ : ℝ) * (A.card : ℝ) * (4 * B) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = 16 * (Δ : ℝ) * (A.card : ℝ) * B := by ring
  refine (Rot.cexp_taylor_one (Rot.star_gen s G U) M ⟨zero_le_one, le_rfl⟩).trans ?_
  rw [Rot.cm_smul_left, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hU, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hcm_le (by positivity)

private lemma sw_abs_qf_rot_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ)
    {U : ℝ} (hU : 0 < U)
    {ψ : Fock (V × Fin 2)} {X : TagConf V → ℂ}
    (hre : reV (lift ψ) = Rot.rotE (stdSign (V × Fin 2)) G U (reV X))
    (him : imV (lift ψ) = Rot.rotE (stdSign (V × Fin 2)) G U (imV X))
    (hnorm : nsq X = 1)
    (A : Finset V) (M : Matrix (TagConf V) (TagConf V) ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hM : ‖M‖ ≤ B)
    (hcomm : ∀ ε (b : Rot.Bond V), b.1 ∉ A → b.2.1 ∉ A →
      Commute (Rot.hopM (stdSign (V × Fin 2)) ε b) M) :
    |qf M (lift ψ) - qf M X| ≤ 16 * (Δ : ℝ) * (A.card : ℝ) * B / U := by
  have hrot : qf M (lift ψ) - qf M X =
      Rot.bf (Rot.cexp (U⁻¹ • Rot.genM (stdSign (V × Fin 2)) G) M 1 - M) (reV X) (reV X) +
      Rot.bf (Rot.cexp (U⁻¹ • Rot.genM (stdSign (V × Fin 2)) G) M 1 - M) (imV X) (imV X) := by
    rw [← cf_re, ← cf_re, cf_rot _ G U M hre him, ← Complex.sub_re, ← cf_sub, cf_re']
  rw [hrot]
  have h1 := Rot.abs_bf_le (Rot.cexp (U⁻¹ • Rot.genM (stdSign (V × Fin 2)) G) M 1 - M)
    (reV X) (reV X) one_pos
  have h2 := Rot.abs_bf_le (Rot.cexp (U⁻¹ • Rot.genM (stdSign (V × Fin 2)) G) M 1 - M)
    (imV X) (imV X) one_pos
  have h3 := sw_cexp_local_le hG (stdSign (V × Fin 2)) A M hB hM hcomm hU
  have hn : nsq (reV X) + nsq (imV X) = 1 := by rw [← nsq_reim, hnorm]
  calc |Rot.bf _ (reV X) (reV X) + Rot.bf _ (imV X) (imV X)|
      ≤ |Rot.bf _ (reV X) (reV X)| + |Rot.bf _ (imV X) (imV X)| := abs_add_le _ _
    _ ≤ ‖Rot.cexp (U⁻¹ • Rot.genM (stdSign (V × Fin 2)) G) M 1 - M‖ *
          (nsq (reV X) + nsq (imV X)) := by linarith
    _ = ‖Rot.cexp (U⁻¹ • Rot.genM (stdSign (V × Fin 2)) G) M 1 - M‖ := by rw [hn, mul_one]
    _ ≤ 16 * (Δ : ℝ) * (A.card : ℝ) * B / U := h3

private lemma swDiagM_norm_le {V : Type*} [Fintype V] [DecidableEq V]
    (f : Conf V → ℝ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ S, |f S| ≤ B) :
    ‖swDiagM f‖ ≤ B := by
  unfold swDiagM
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hB]
  intro c
  rw [Real.norm_eq_abs]
  exact hf c.2

private lemma sw_mem_empties_hopTo_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {z x y : V} (hx : z ≠ x) (hy : z ≠ y) (σ : Fin 2) (S : Conf V) :
    z ∈ empties (hopTo (x, σ) (y, σ) S) ↔ z ∈ empties S := by
  by_cases h0 : (z, (0 : Fin 2)) ∈ S <;> by_cases h1 : (z, (1 : Fin 2)) ∈ S <;>
    simp [mem_empties (0 : Fin 2), Rot.mem_hopTo, hx, hy, h0, h1]

private lemma swDiagM_comm_hopM {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule (V × Fin 2)) (W : Finset V) (fH : Finset V → ℝ)
    (hfH : ∀ H₁ H₂ : Finset V, (∀ z ∈ W, z ∈ H₁ ↔ z ∈ H₂) → fH H₁ = fH H₂)
    (ε : SignType) {b : Rot.Bond V} (hb1 : b.1 ∉ W) (hb2 : b.2.1 ∉ W) :
    Commute (Rot.hopM s ε b) (swDiagM (fun S => fH (empties S))) := by
  change Rot.hopM s ε b * swDiagM _ = swDiagM _ * Rot.hopM s ε b
  ext c' c
  unfold swDiagM
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : Rot.hopM s ε b c' c = 0
  · simp [h]
  · obtain ⟨_, rfl⟩ := Rot.hopM_ne_zero h
    have heq : fH (empties (Rot.hopMap b c).2) = fH (empties c.2) := by
      refine hfH _ _ fun z hz => ?_
      exact sw_mem_empties_hopTo_of_ne (fun h : z = b.1 => hb1 (h ▸ hz))
        (fun h : z = b.2.1 => hb2 (h ▸ hz)) b.2.2 c.2
    change Rot.hopM s ε b (Rot.hopMap b c) c * fH (empties c.2) =
      fH (empties (Rot.hopMap b c).2) * Rot.hopM s ε b (Rot.hopMap b c) c
    rw [heq, mul_comm]

private lemma swSpinDotM_norm_le {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule (V × Fin 2)) (u v : V) : ‖swSpinDotM s u v‖ ≤ 2 := by
  unfold swSpinDotM
  have h1 : ∀ z σ τ, ‖siteM s z σ τ‖ ≤ 1 := siteM_norm_le s
  have hA : ‖(1 / 4 : ℝ) • ((siteM s u 0 0 - siteM s u 1 1) * (siteM s v 0 0 - siteM s v 1 1))‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have hu : ‖siteM s u 0 0 - siteM s u 1 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [h1 u 0 0, h1 u 1 1])
    have hv : ‖siteM s v 0 0 - siteM s v 1 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [h1 v 0 0, h1 v 1 1])
    have hmul : ‖(siteM s u 0 0 - siteM s u 1 1) * (siteM s v 0 0 - siteM s v 1 1)‖ ≤ 4 := by
      refine (norm_mul_le _ _).trans ?_
      nlinarith [norm_nonneg (siteM s u 0 0 - siteM s u 1 1), norm_nonneg (siteM s v 0 0 - siteM s v 1 1)]
    linarith
  have hB : ‖(1 / 2 : ℝ) • (siteM s u 0 1 * siteM s v 1 0 + siteM s u 1 0 * siteM s v 0 1)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have h01 : ‖siteM s u 0 1 * siteM s v 1 0‖ ≤ 1 := by
      refine (norm_mul_le _ _).trans ?_
      nlinarith [h1 u 0 1, h1 v 1 0, norm_nonneg (siteM s u 0 1), norm_nonneg (siteM s v 1 0)]
    have h10 : ‖siteM s u 1 0 * siteM s v 0 1‖ ≤ 1 := by
      refine (norm_mul_le _ _).trans ?_
      nlinarith [h1 u 1 0, h1 v 0 1, norm_nonneg (siteM s u 1 0), norm_nonneg (siteM s v 0 1)]
    linarith [norm_add_le (siteM s u 0 1 * siteM s v 1 0) (siteM s u 1 0 * siteM s v 0 1)]
  linarith [norm_add_le
    ((1 / 4 : ℝ) • ((siteM s u 0 0 - siteM s u 1 1) * (siteM s v 0 0 - siteM s v 1 1)))
    ((1 / 2 : ℝ) • (siteM s u 0 1 * siteM s v 1 0 + siteM s u 1 0 * siteM s v 0 1))]

private lemma swSpinDotM_comm_hopM {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule (V × Fin 2)) (u v : V) (ε : SignType) {b : Rot.Bond V}
    (hu1 : u ≠ b.1) (hu2 : u ≠ b.2.1) (hv1 : v ≠ b.1) (hv2 : v ≠ b.2.1) :
    Commute (Rot.hopM s ε b) (swSpinDotM s u v) := by
  have hcu : ∀ σ τ, Commute (Rot.hopM s ε b) (siteM s u σ τ) :=
    fun σ τ => siteM_comm s σ τ ε hu1 hu2
  have hcv : ∀ σ τ, Commute (Rot.hopM s ε b) (siteM s v σ τ) :=
    fun σ τ => siteM_comm s σ τ ε hv1 hv2
  unfold swSpinDotM
  refine Commute.add_right ?_ ?_
  · exact (((hcu 0 0).sub_right (hcu 1 1)).mul_right ((hcv 0 0).sub_right (hcv 1 1))).smul_right _
  · exact (((hcu 0 1).mul_right (hcv 1 0)).add_right ((hcu 1 0).mul_right (hcv 0 1))).smul_right _

private lemma sw_lift_spinDotOp {V : Type*} [Fintype V] [DecidableEq V]
    (u v : V) (ψ : Fock (V × Fin 2)) (c' : TagConf V) :
    lift (spinDotOp u v ψ) c' =
      ∑ c, (swSpinDotM (stdSign (V × Fin 2)) u v c' c : ℂ) * lift ψ c := by
  have hmul : ∀ z₁ z₂ σ₁ τ₁ σ₂ τ₂,
      lift ((spinUnit z₁ σ₁ τ₁ * spinUnit z₂ σ₂ τ₂) ψ) c' =
        ∑ c, ((siteM (stdSign (V × Fin 2)) z₁ σ₁ τ₁ *
          siteM (stdSign (V × Fin 2)) z₂ σ₂ τ₂) c' c : ℂ) * lift ψ c := by
    intro z₁ z₂ σ₁ τ₁ σ₂ τ₂
    rw [Module.End.mul_apply, lift_spinUnit]
    simp_rw [lift_spinUnit, Finset.mul_sum, Matrix.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    push_cast; ring
  have hlift_add : ∀ (χ₁ χ₂ : Fock (V × Fin 2)), lift (χ₁ + χ₂) c' = lift χ₁ c' + lift χ₂ c' := by
    intro χ₁ χ₂; unfold lift; split_ifs <;> simp
  have hlift_sub : ∀ (χ₁ χ₂ : Fock (V × Fin 2)), lift (χ₁ - χ₂) c' = lift χ₁ c' - lift χ₂ c' := by
    intro χ₁ χ₂; unfold lift; split_ifs <;> simp
  have hlift_smul : ∀ (a : ℂ) (χ : Fock (V × Fin 2)), lift (a • χ) c' = a * lift χ c' := by
    intro a χ; unfold lift; split_ifs <;> simp
  rw [spinDotOp_eq_spinUnits, sub_mul, mul_sub, mul_sub]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    hlift_add, hlift_sub, hlift_smul, hmul]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold swSpinDotM
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast; ring

private lemma sw_stateExpect_diag_spinDot_pureState {V : Type*} [Fintype V] [DecidableEq V]
    (f : Conf V → ℝ) (u v : V) (ψ : Fock (V × Fin 2)) :
    stateExpect (swDiagOp f * spinDotOp u v) (pureState ψ) =
      qf (swDiagM f * swSpinDotM (stdSign (V × Fin 2)) u v) (lift ψ) := by
  rw [stateExpect_pureState, ← cf_re]
  congr 1
  have h1 : cf (swDiagM f * swSpinDotM (stdSign (V × Fin 2)) u v) (lift ψ) =
      ∑ c', starRingEnd ℂ (lift ψ c') * ((f c'.2 : ℂ) * lift (spinDotOp u v ψ) c') := by
    unfold cf swDiagM
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [sw_lift_spinDotOp, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.diagonal_mul]
    push_cast; ring
  rw [h1, sum_lift (fun c a => starRingEnd ℂ a * ((f c.2 : ℂ) * lift (spinDotOp u v ψ) c))
    (fun _ => by simp), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [RCLike.inner_apply, Module.End.mul_apply]
  change ((f S : ℂ) * spinDotOp u v ψ S) * starRingEnd ℂ (ψ S) =
    starRingEnd ℂ (ψ S) * ((f S : ℂ) * lift (spinDotOp u v ψ) (∅, S))
  simp only [lift, ite_true]
  ring

private lemma sw_qf_diagM {V : Type*} [Fintype V] [DecidableEq V]
    (f : Conf V → ℝ) (X : TagConf V → ℂ) :
    qf (swDiagM f) X = ∑ c : TagConf V, f c.2 * ‖X c‖ ^ 2 := by
  have heq : (swDiagM f : TagConf V → TagConf V → ℝ) = fun s t => if s = t then f t.2 else 0 := by
    funext s t
    unfold swDiagM
    by_cases h : s = t
    · subst h; simp [Matrix.diagonal_apply]
    · simp [Matrix.diagonal_apply, h]
  rw [heq, qf_diag (fun c : TagConf V => f c.2)]

private lemma sw_stateExpect_diag_pureState {V : Type*} [Fintype V] [DecidableEq V]
    (f : Conf V → ℝ) (ψ : Fock (V × Fin 2)) :
    stateExpect (swDiagOp f) (pureState ψ) = qf (swDiagM f) (lift ψ) := by
  rw [stateExpect_pureState, PiLp.inner_apply, Complex.re_sum, sw_qf_diagM]
  have hlift : ∑ c : TagConf V, f c.2 * ‖lift ψ c‖ ^ 2 = ∑ S : Conf V, f S * ‖ψ S‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single ∅]
    · exact Finset.sum_congr rfl fun S _ => by simp [lift]
    · intro Y _ hY; exact Finset.sum_eq_zero fun S _ => by simp [lift, hY]
    · simp
  rw [hlift]
  refine Finset.sum_congr rfl fun S _ => ?_
  change (⟪ψ S, (f S : ℂ) • ψ S⟫_ℂ).re = f S * ‖ψ S‖ ^ 2
  rw [inner_smul_right, complex_inner_self, Complex.re_ofReal_mul, Complex.ofReal_re]

private lemma sw_stateExpect_diag_ens {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : TJConf V → ℝ} (hg : IsLocalGauge G g)
    (fH : Finset V → ℝ) {X : TagConf V → ℂ} (hX : SuppOn (fun c => c.1 = ∅) X) :
    stateExpect (swDiagOp (fun S => fH (empties S)))
      (∑ T : Conf V, pureState (ungauge g (ens g X T))) =
      qf (swDiagM (fun S => fH (empties S))) X := by
  have hsum_st : stateExpect (swDiagOp (fun S => fH (empties S)))
      (∑ T : Conf V, pureState (ungauge g (ens g X T))) =
      ∑ T : Conf V, stateExpect (swDiagOp (fun S => fH (empties S))) (pureState (ungauge g (ens g X T))) := by
    unfold stateExpect; rw [Finset.mul_sum, map_sum, Complex.re_sum]
  rw [hsum_st]
  have hterm : ∀ T : Conf V,
      stateExpect (swDiagOp (fun S => fH (empties S))) (pureState (ungauge g (ens g X T))) =
        ∑ η : TJConf V, fH (holes η) * ‖ens g X T η‖ ^ 2 := by
    intro T
    rw [stateExpect_pureState, LocalGauge.inner_eq_gauged hg.sq_one (ungauge_mem_projected g _),
      gauged_ungauge hg.sq_one, Complex.re_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    have hg1 : LocalGauge.gauged g (swDiagOp (fun S => fH (empties S)) (ungauge g (ens g X T))) η =
        (fH (holes η) : ℂ) * ens g X T η := by
      unfold LocalGauge.gauged
      change (g η : ℂ) * ((fH (empties (emb η)) : ℂ) * ungauge g (ens g X T) (emb η)) = _
      rw [empties_emb, ungauge_emb]
      have hsq : (g η : ℂ) * (g η : ℂ) = 1 := by exact_mod_cast hg.sq_one η
      linear_combination ((fH (holes η) : ℂ) * ens g X T η) * hsq
    rw [hg1, mul_left_comm, Complex.re_ofReal_mul]
    have hcm : starRingEnd ℂ (ens g X T η) * ens g X T η = ((‖ens g X T η‖ ^ 2 : ℝ) : ℂ) := by
      rw [← complex_inner_self, RCLike.inner_apply]; ring
    rw [hcm, Complex.ofReal_re]
  simp_rw [hterm]
  rw [sum_weight_ens hg (fun η => fH (holes η)) hX, sw_qf_diagM]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [holes_fillC]

private lemma sw_pair_step2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : TJConf V → ℝ} (hg : IsLocalGauge G g)
    (fH : Finset V → ℝ) (hfH : ∀ H, |fH H| ≤ 1)
    {X : TagConf V → ℂ} (hX : SuppOn (fun c => c.1 = ∅) X)
    (u v : V) (a b c d : Fin 2) (hdiag : b = c → a = d) :
    ‖cf (swDiagM (fun S => fH (empties S)) *
        (siteM (stdSign (V × Fin 2)) u a b * siteM (stdSign (V × Fin 2)) v c d)) X -
      ∑ T : Conf V, ⟪ungauge g (ens g X T),
        (swDiagOp (fun S => fH (empties S)) * (spinUnit u a b * spinUnit v c d))
          (ungauge g (ens g X T))⟫_ℂ‖ ≤
      ∑ x, if u ∈ doubSet x.2 ∨ v ∈ doubSet x.2 then ‖X x‖ ^ 2 else 0 := by
  have hgauged_diag : ∀ (χ : Fock (V × Fin 2)) (η : TJConf V),
      LocalGauge.gauged g (swDiagOp (fun S => fH (empties S)) χ) η =
        (fH (holes η) : ℂ) * LocalGauge.gauged g χ η := by
    intro χ η
    unfold LocalGauge.gauged
    change (g η : ℂ) * ((fH (empties (emb η)) : ℂ) * χ (emb η)) = _
    rw [empties_emb]; ring
  by_cases huv : u = v
  · subst huv
    by_cases hbc : b = c
    · subst hbc
      have had : a = d := hdiag rfl
      subst had
      -- Both siteM u a b * siteM u b a and spinUnit u a b * spinUnit u b a equal diagonal |a⟩⟨a|
      have hM_eq : siteM (stdSign (V × Fin 2)) u a b * siteM (stdSign (V × Fin 2)) u b a =
          siteM (stdSign (V × Fin 2)) u a a := by
        unfold siteM
        rw [Rot.pm_mul]
        refine Rot.pm_congr (fun x => ?_) (fun x hx => ?_) (fun x hx => ?_)
        · constructor
          · rintro ⟨h1, _⟩; exact h1
          · intro h1; exact ⟨h1, single_flip (τ := b) h1⟩
        · exact Prod.ext rfl ((HubLocal.flip_flip hx.1).trans (hopTo_self hx.1.1).symm)
        · change hopAmp (stdSign (V × Fin 2)) (u, a) (u, b) (hopTo (u, b) (u, a) x.2) *
            hopAmp (stdSign (V × Fin 2)) (u, b) (u, a) x.2 =
            hopAmp (stdSign (V × Fin 2)) (u, a) (u, a) x.2
          rw [amp_flip _ hx.1, Rot.hopAmp_sq, hopAmp_self]
      have hL : cf (swDiagM (fun S => fH (empties S)) * siteM (stdSign (V × Fin 2)) u a a) X =
          ∑ x, if Single u a x.2 then ((fH (empties x.2) : ℂ) * ((‖X x‖ ^ 2 : ℝ) : ℂ)) else 0 := by
        unfold cf swDiagM
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.sum_eq_single x']
        · rw [Matrix.diagonal_mul, siteM_apply]
          by_cases hs : Single u a x'.2
          · have hfl : flipMap u a a x' = x' := Prod.ext rfl (hopTo_self hs.1)
            rw [ite_eq_left ⟨hs, hfl.symm⟩, ite_eq_left hs, hopAmp_self, mul_one]
            have hcm : starRingEnd ℂ (X x') * X x' = ((‖X x'‖ ^ 2 : ℝ) : ℂ) := by
              rw [← complex_inner_self, RCLike.inner_apply]; ring
            rw [hcm]
          · simp [hs]
        · intro x _ hne
          rw [Matrix.diagonal_mul, siteM_apply]
          have hnot : ¬(Single u a x.2 ∧ x' = flipMap u a a x) := by
            rintro ⟨hs, rfl⟩; exact hne (Prod.ext rfl (hopTo_self hs.1).symm)
          rw [ite_eq_right hnot, mul_zero, Complex.ofReal_zero, zero_mul]
        · simp
      have hR_term : ∀ φ : TJConf V → ℂ,
          ⟪ungauge g φ, (swDiagOp (fun S => fH (empties S)) *
            (spinUnit u a b * spinUnit u b a)) (ungauge g φ)⟫_ℂ =
          ∑ η, if η u = some a then (fH (holes η) : ℂ) * ((‖φ η‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro φ
        rw [LocalGauge.inner_eq_gauged hg.sq_one (ungauge_mem_projected g φ), gauged_ungauge hg.sq_one]
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [Module.End.mul_apply, hgauged_diag, Module.End.mul_apply,
          LocalGauge.gauged_spinUnit hg]
        by_cases hu : η u = some a
        · rw [ite_eq_left hu, ite_eq_left hu, LocalGauge.gauged_spinUnit hg,
            Function.update_self, ite_eq_left rfl, gauged_ungauge hg.sq_one]
          have hupd : Function.update (Function.update η u (some b)) u (some a) = η := by
            funext w
            by_cases hw : w = u
            · subst hw; simp [hu]
            · simp [Function.update_of_ne hw]
          rw [hupd]
          have hcm : starRingEnd ℂ (φ η) * φ η = ((‖φ η‖ ^ 2 : ℝ) : ℂ) := by
            rw [← complex_inner_self, RCLike.inner_apply]; ring
          rw [mul_left_comm, hcm]
        · simp [hu]
      have hR : ∑ T : Conf V, ⟪ungauge g (ens g X T),
            (swDiagOp (fun S => fH (empties S)) * (spinUnit u a b * spinUnit u b a))
              (ungauge g (ens g X T))⟫_ℂ =
          ∑ x, if fillC x u = some a then ((fH (empties x.2) : ℂ) * ((‖X x‖ ^ 2 : ℝ) : ℂ)) else 0 := by
        simp_rw [hR_term]
        have hre : (∑ T : Conf V, ∑ η, if η u = some a then (fH (holes η) : ℂ) * ((‖ens g X T η‖ ^ 2 : ℝ) : ℂ) else 0) =
            ((∑ T : Conf V, ∑ η, (if η u = some a then fH (holes η) else 0) * ‖ens g X T η‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun η _ => ?_
          split_ifs <;> simp
        rw [hre, sum_weight_ens hg (fun η => if η u = some a then fH (holes η) else 0) hX]
        push_cast
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [holes_fillC]
        split_ifs <;> simp
      rw [hM_eq, hL, hR, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      by_cases hD : u ∈ doubSet x.2
      · rw [ite_eq_left (Or.inl hD)]
        have hns : ¬Single u a x.2 := fun hs => hs.2 ((mem_doubSet a).mp hD).2
        rw [ite_eq_right hns, zero_sub, norm_neg]
        split_ifs
        · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖X x‖)]
          nlinarith [hfH (empties x.2), sq_nonneg ‖X x‖]
        · rw [norm_zero]; positivity
      · rw [ite_eq_right (not_or.mpr ⟨hD, hD⟩)]
        have hiff : Single u a x.2 ↔ fillC x u = some a := by
          rw [single_iff]
          constructor
          · exact And.left
          · intro hfa
            refine ⟨hfa, fun ρ hmem => hD (mem_regC.mp hmem).2⟩
        by_cases hfa : fillC x u = some a
        · rw [ite_eq_left (hiff.mpr hfa), ite_eq_left hfa, sub_self, norm_zero]
        · rw [ite_eq_right (fun hs => hfa (hiff.mp hs)), ite_eq_right hfa, sub_self, norm_zero]
    · -- Subcase b ≠ c: both terms are identically zero!
      have hM0 : siteM (stdSign (V × Fin 2)) u a b * siteM (stdSign (V × Fin 2)) u c d = 0 := by
        unfold siteM
        rw [Rot.pm_mul]
        ext x' x
        rw [Rot.pm_apply, Matrix.zero_apply]
        refine ite_eq_right ?_
        rintro ⟨⟨h1, h2⟩, _⟩
        have hfl := single_flip (τ := c) h1
        exact hfl.notMem hbc h2.1
      have hR0 : ∀ φ : TJConf V → ℂ,
          ⟪ungauge g φ, (swDiagOp (fun S => fH (empties S)) *
            (spinUnit u a b * spinUnit u c d)) (ungauge g φ)⟫_ℂ = 0 := by
        intro φ
        rw [LocalGauge.inner_eq_gauged hg.sq_one (ungauge_mem_projected g φ)]
        refine Finset.sum_eq_zero fun η _ => ?_
        rw [Module.End.mul_apply, hgauged_diag, Module.End.mul_apply,
          LocalGauge.gauged_spinUnit hg]
        split_ifs with hu
        · rw [LocalGauge.gauged_spinUnit hg, Function.update_self,
            ite_eq_right (fun h => hbc (Option.some.inj h)), mul_zero, mul_zero]
        · simp
      simp_rw [hM0, mul_zero, hR0, Finset.sum_const_zero, sub_zero]
      have hcf0 : cf (0 : Matrix (TagConf V) (TagConf V) ℝ) X = 0 := by
        unfold cf; simp
      rw [hcf0, norm_zero]
      exact Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
  · -- Case u ≠ v: use pullM_place + norm_cf_le_of_injective
    let z : Fin 2 → V := ![u, v]
    have hz : Function.Injective z := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [z, huv, Ne.symm huv] at hij ⊢
    let τ' : Fin 2 → Fin 2 := ![a, c]
    let σ' : Fin 2 → Fin 2 := ![b, d]
    let l : List (Fin 2) := [0, 1]
    have hl : l.Nodup := by decide
    have hall : ∀ i : Fin 2, i ∈ l := fun i => by fin_cases i <;> simp [l]
    let pl : TJConf V → TJConf V := fun η =>
      Function.update (Function.update η u (some a)) v (some c)
    have hwin : siteM (stdSign (V × Fin 2)) u a b * siteM (stdSign (V × Fin 2)) v c d =
        winM (stdSign (V × Fin 2)) z τ' σ' l := by
      simp [winM, l, z, τ', σ']
    have hpl1 : ∀ η (i : Fin 2), pl η (z i) = some (τ' i) := by
      intro η i
      fin_cases i
      · simp [pl, z, τ', Function.update_of_ne huv]
      · simp [pl, z, τ']
    have hpl2 : ∀ η w, (∀ i : Fin 2, w ≠ z i) → pl η w = η w := by
      intro η w hw
      have hwu : w ≠ u := hw 0
      have hwv : w ≠ v := hw 1
      simp [pl, Function.update_of_ne hwv, Function.update_of_ne hwu]
    have hinner_eq : ∀ φ : TJConf V → ℂ,
        ⟪ungauge g φ, (swDiagOp (fun S => fH (empties S)) *
          (spinUnit u a b * spinUnit v c d)) (ungauge g φ)⟫_ℂ =
        cf (swDiagTJ fH * placeM z σ' pl) φ := by
      intro φ
      rw [LocalGauge.inner_eq_gauged hg.sq_one (ungauge_mem_projected g φ), gauged_ungauge hg.sq_one]
      let plInv : TJConf V → TJConf V := fun η' =>
        Function.update (Function.update η' u (some b)) v (some d)
      have hLHS : ∀ η' : TJConf V,
          starRingEnd ℂ (φ η') * LocalGauge.gauged g
            ((swDiagOp (fun S => fH (empties S)) * (spinUnit u a b * spinUnit v c d)) (ungauge g φ)) η' =
          if η' u = some a ∧ η' v = some c then
            (fH (holes η') : ℂ) * (starRingEnd ℂ (φ η') * φ (plInv η')) else 0 := by
        intro η'
        rw [Module.End.mul_apply, hgauged_diag, Module.End.mul_apply, LocalGauge.gauged_spinUnit hg]
        by_cases hu : η' u = some a
        · rw [ite_eq_left hu, LocalGauge.gauged_spinUnit hg, Function.update_of_ne (Ne.symm huv)]
          by_cases hv : η' v = some c
          · rw [ite_eq_left hv, ite_eq_left ⟨hu, hv⟩, gauged_ungauge hg.sq_one]; ring
          · simp [hu, hv]
        · simp [hu]
      simp_rw [hLHS]
      unfold cf
      refine Finset.sum_congr rfl fun η' _ => ?_
      have hiff : ∀ η : TJConf V,
          ((∀ i : Fin 2, η (z i) = some (σ' i)) ∧ η' = pl η) ↔
            (η' u = some a ∧ η' v = some c ∧ η = plInv η') := by
        intro η
        simp only [Fin.forall_fin_two, z, σ', Matrix.cons_val_zero, Matrix.cons_val_one]
        constructor
        · rintro ⟨⟨hb, hd⟩, rfl⟩
          refine ⟨by simp [pl, Function.update_of_ne huv], by simp [pl], ?_⟩
          funext w
          dsimp only [pl, plInv]
          by_cases hwv : w = v
          · subst hwv; simp [hd]
          · rw [Function.update_of_ne hwv]
            by_cases hwu : w = u
            · subst hwu; simp [hb]
            · simp [Function.update_of_ne hwu, Function.update_of_ne hwv]
        · rintro ⟨ha, hc, rfl⟩
          refine ⟨⟨by simp [plInv, Function.update_of_ne huv], by simp [plInv]⟩, ?_⟩
          funext w
          dsimp only [pl, plInv]
          by_cases hwv : w = v
          · subst hwv; simp [hc]
          · rw [Function.update_of_ne hwv]
            by_cases hwu : w = u
            · subst hwu; simp [ha]
            · simp [Function.update_of_ne hwu, Function.update_of_ne hwv]
      have hmat_entry : ∀ η : TJConf V,
          (swDiagTJ fH * placeM z σ' pl) η' η =
            if (∀ i : Fin 2, η (z i) = some (σ' i)) ∧ η' = pl η then fH (holes η') else 0 := by
        intro η
        unfold swDiagTJ
        rw [Matrix.diagonal_mul]
        unfold placeM
        split_ifs <;> simp
      by_cases hcond : η' u = some a ∧ η' v = some c
      · rw [ite_eq_left hcond, Finset.sum_eq_single (plInv η')]
        · rw [hmat_entry, ite_eq_left ((hiff _).mpr ⟨hcond.1, hcond.2, rfl⟩)]
        · intro η _ hne
          rw [hmat_entry, ite_eq_right (fun h => hne ((hiff η).mp h).2.2), Complex.ofReal_zero, zero_mul]
        · simp
      · rw [ite_eq_right hcond]
        symm
        refine Finset.sum_eq_zero fun η _ => ?_
        rw [hmat_entry, ite_eq_right (fun h => hcond ⟨((hiff η).mp h).1, ((hiff η).mp h).2.1⟩),
          Complex.ofReal_zero, zero_mul]
    simp_rw [hinner_eq]
    have hcf_eq : cf (swDiagM (fun S => fH (empties S)) * winM (stdSign (V × Fin 2)) z τ' σ' l) X =
        cf (pullM g (swDiagTJ fH * placeM z σ' pl) -
          swDiagM (fun S => fH (empties S)) * errM z σ' g pl) X := by
      refine cf_congr_supp hX fun c' c hc' hc => ?_
      unfold swDiagM swDiagTJ
      rw [Matrix.diagonal_mul, Matrix.sub_apply, Matrix.diagonal_mul,
        pullM_place hg hz hl hall hpl1 hpl2 hc' hc]
      unfold pullM
      rw [Matrix.diagonal_mul, holes_fillC]
      split_ifs <;> ring
    rw [hwin, hcf_eq, cf_sub, sum_cf_ens, sub_sub_cancel_left, norm_neg]
    have hD : ∀ {c' c : TagConf V}, regC c' = regC c → doubSet c'.2 = doubSet c.2 := by
      intro c' c h
      ext w
      have h1 := mem_regC (c := c') (z := w) (ρ := 1)
      have h2 := mem_regC (c := c) (z := w) (ρ := 1)
      rw [h] at h1
      simpa using h1.symm.trans h2
    have hT_eq : ∀ c : TagConf V,
        (∃ i : Fin 2, z i ∈ doubSet c.2) ↔ u ∈ doubSet c.2 ∨ v ∈ doubSet c.2 := by
      intro c; simp [Fin.exists_fin_two, z]
    have hbd := norm_cf_le_of_injective
      (swDiagM (fun S => fH (empties S)) * errM z σ' g pl)
      (fun c => ∃ i : Fin 2, z i ∈ doubSet c.2)
      (fun c' c => by
        unfold swDiagM
        rw [Matrix.diagonal_mul, abs_mul]
        dsimp only
        have h1 := hfH (empties c'.2)
        have h2 : |errM z σ' g pl c' c| ≤ 1 := abs_errM_le hg c' c
        exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
      (fun c' c hne => by
        unfold swDiagM at hne
        rw [Matrix.diagonal_mul] at hne
        obtain ⟨⟨_, _, h1⟩, h2, _⟩ := errM_ne_zero (right_ne_zero_of_mul hne)
        exact ⟨by rw [hD h2]; exact h1, h1⟩)
      (fun c' c d hc hd => by
        unfold swDiagM at hc hd
        rw [Matrix.diagonal_mul] at hc hd
        obtain ⟨⟨_, h1, _⟩, h2, h3, h4⟩ := errM_ne_zero (right_ne_zero_of_mul hc)
        obtain ⟨⟨_, h1', _⟩, h2', h3', h4'⟩ := errM_ne_zero (right_ne_zero_of_mul hd)
        refine conf_ext (h1.trans h1'.symm) ?_ (h2.symm.trans h2')
        funext w
        by_cases hw : ∃ i : Fin 2, w = z i
        · obtain ⟨i, rfl⟩ := hw; rw [h3, h3']
        · push Not at hw
          rw [← hpl2 (fillC c) w hw, ← hpl2 (fillC d) w hw, ← h4, ← h4'])
      (fun c' d c hc hd => by
        unfold swDiagM at hc hd
        rw [Matrix.diagonal_mul] at hc hd
        obtain ⟨⟨h1, _, _⟩, h2, _, h4⟩ := errM_ne_zero (right_ne_zero_of_mul hc)
        obtain ⟨⟨h1', _, _⟩, h2', _, h4'⟩ := errM_ne_zero (right_ne_zero_of_mul hd)
        exact conf_ext (h1.trans h1'.symm) (h4.trans h4'.symm) (h2.trans h2'.symm)) X
    refine hbd.trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
    simp only [hT_eq]

private lemma sw_spinDot_step2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : TJConf V → ℝ} (hg : IsLocalGauge G g)
    (fH : Finset V → ℝ) (hfH : ∀ H, |fH H| ≤ 1)
    {X : TagConf V → ℂ} (hX : SuppOn (fun c => c.1 = ∅) X) (u v : V) :
    |qf (swDiagM (fun S => fH (empties S)) * swSpinDotM (stdSign (V × Fin 2)) u v) X -
      stateExpect (swDiagOp (fun S => fH (empties S)) * spinDotOp u v)
        (∑ T : Conf V, pureState (ungauge g (ens g X T)))| ≤
      2 * ∑ c, if u ∈ doubSet c.2 ∨ v ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0 := by
  let s := stdSign (V × Fin 2)
  let df := swDiagM (fun S => fH (empties S))
  let dOp := swDiagOp (fun S => fH (empties S))
  set D := ∑ c, if u ∈ doubSet c.2 ∨ v ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0
  have hcf_add : ∀ (A B : Matrix (TagConf V) (TagConf V) ℝ),
      cf (A + B) X = cf A X + cf B X := by
    intro A B; unfold cf
    simp_rw [Matrix.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  have hcf_smul : ∀ (r : ℝ) (A : Matrix (TagConf V) (TagConf V) ℝ),
      cf (r • A) X = (r : ℂ) * cf A X := by
    intro r A; unfold cf
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  let diff : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ := fun a b c d =>
    cf (df * (siteM s u a b * siteM s v c d)) X -
      ∑ T : Conf V, ⟪ungauge g (ens g X T), (dOp * (spinUnit u a b * spinUnit v c d)) (ungauge g (ens g X T))⟫_ℂ
  have hL_cf : cf (df * swSpinDotM s u v) X =
      ((1 / 4 : ℝ) : ℂ) * (cf (df * (siteM s u 0 0 * siteM s v 0 0)) X -
        cf (df * (siteM s u 0 0 * siteM s v 1 1)) X -
        cf (df * (siteM s u 1 1 * siteM s v 0 0)) X +
        cf (df * (siteM s u 1 1 * siteM s v 1 1)) X) +
      ((1 / 2 : ℝ) : ℂ) * (cf (df * (siteM s u 0 1 * siteM s v 1 0)) X +
        cf (df * (siteM s u 1 0 * siteM s v 0 1)) X) := by
    have hM : df * swSpinDotM s u v =
        (1 / 4 : ℝ) • ((df * (siteM s u 0 0 * siteM s v 0 0) - df * (siteM s u 0 0 * siteM s v 1 1)) -
          (df * (siteM s u 1 1 * siteM s v 0 0) - df * (siteM s u 1 1 * siteM s v 1 1))) +
        (1 / 2 : ℝ) • (df * (siteM s u 0 1 * siteM s v 1 0) + df * (siteM s u 1 0 * siteM s v 0 1)) := by
      unfold swSpinDotM
      rw [mul_add, mul_smul_comm, mul_smul_comm, sub_mul, mul_sub, mul_sub, mul_sub, mul_sub,
        mul_sub, mul_add]
    rw [hM, hcf_add, hcf_smul, hcf_smul, cf_sub, cf_sub, cf_sub, hcf_add]
    ring
  have hR_sum : (∑ T : Conf V, ⟪ungauge g (ens g X T), (dOp * spinDotOp u v) (ungauge g (ens g X T))⟫_ℂ) =
      ((1 / 4 : ℝ) : ℂ) * ((∑ T : Conf V, ⟪ungauge g (ens g X T), (dOp * (spinUnit u 0 0 * spinUnit v 0 0)) (ungauge g (ens g X T))⟫_ℂ) -
        (∑ T : Conf V, ⟪ungauge g (ens g X T), (dOp * (spinUnit u 0 0 * spinUnit v 1 1)) (ungauge g (ens g X T))⟫_ℂ) -
        (∑ T : Conf V, ⟪ungauge g (ens g X T), (dOp * (spinUnit u 1 1 * spinUnit v 0 0)) (ungauge g (ens g X T))⟫_ℂ) +
        (∑ T : Conf V, ⟪ungauge g (ens g X T), (dOp * (spinUnit u 1 1 * spinUnit v 1 1)) (ungauge g (ens g X T))⟫_ℂ)) +
      ((1 / 2 : ℝ) : ℂ) * ((∑ T : Conf V, ⟪ungauge g (ens g X T), (dOp * (spinUnit u 0 1 * spinUnit v 1 0)) (ungauge g (ens g X T))⟫_ℂ) +
        (∑ T : Conf V, ⟪ungauge g (ens g X T), (dOp * (spinUnit u 1 0 * spinUnit v 0 1)) (ungauge g (ens g X T))⟫_ℂ)) := by
    have hO : dOp * spinDotOp u v =
        (1 / 4 : ℂ) • ((dOp * (spinUnit u 0 0 * spinUnit v 0 0) - dOp * (spinUnit u 0 0 * spinUnit v 1 1)) -
          (dOp * (spinUnit u 1 1 * spinUnit v 0 0) - dOp * (spinUnit u 1 1 * spinUnit v 1 1))) +
        (1 / 2 : ℂ) • (dOp * (spinUnit u 0 1 * spinUnit v 1 0) + dOp * (spinUnit u 1 0 * spinUnit v 0 1)) := by
      rw [spinDotOp_eq_spinUnits, mul_add, mul_smul_comm, mul_smul_comm, sub_mul, mul_sub, mul_sub,
        mul_sub, mul_sub, mul_sub, mul_add]
    simp only [hO, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      inner_add_right, inner_smul_right, inner_sub_right,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    push_cast; ring
  have hre_eq : qf (df * swSpinDotM s u v) X -
      stateExpect (dOp * spinDotOp u v) (∑ T : Conf V, pureState (ungauge g (ens g X T))) =
      (cf (df * swSpinDotM s u v) X -
        ∑ T : Conf V, ⟪ungauge g (ens g X T), (dOp * spinDotOp u v) (ungauge g (ens g X T))⟫_ℂ).re := by
    have hsum_st : stateExpect (dOp * spinDotOp u v) (∑ T : Conf V, pureState (ungauge g (ens g X T))) =
        ∑ T : Conf V, stateExpect (dOp * spinDotOp u v) (pureState (ungauge g (ens g X T))) := by
      unfold stateExpect; rw [Finset.mul_sum, map_sum, Complex.re_sum]
    rw [hsum_st, ← cf_re, Complex.sub_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun T _ => stateExpect_pureState _ _
  rw [hre_eq]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hcomb : cf (df * swSpinDotM s u v) X -
      ∑ T : Conf V, ⟪ungauge g (ens g X T), (dOp * spinDotOp u v) (ungauge g (ens g X T))⟫_ℂ =
      ((1 / 4 : ℝ) : ℂ) * (diff 0 0 0 0 - diff 0 0 1 1 - diff 1 1 0 0 + diff 1 1 1 1) +
      ((1 / 2 : ℝ) : ℂ) * (diff 0 1 1 0 + diff 1 0 0 1) := by
    rw [hL_cf, hR_sum]; dsimp [diff]; ring
  rw [hcomb]
  have hd0000 : ‖diff 0 0 0 0‖ ≤ D := sw_pair_step2 hg fH hfH hX u v 0 0 0 0 (fun _ => rfl)
  have hd0011 : ‖diff 0 0 1 1‖ ≤ D := sw_pair_step2 hg fH hfH hX u v 0 0 1 1 (by decide)
  have hd1100 : ‖diff 1 1 0 0‖ ≤ D := sw_pair_step2 hg fH hfH hX u v 1 1 0 0 (by decide)
  have hd1111 : ‖diff 1 1 1 1‖ ≤ D := sw_pair_step2 hg fH hfH hX u v 1 1 1 1 (fun _ => rfl)
  have hd0110 : ‖diff 0 1 1 0‖ ≤ D := sw_pair_step2 hg fH hfH hX u v 0 1 1 0 (fun _ => rfl)
  have hd1001 : ‖diff 1 0 0 1‖ ≤ D := sw_pair_step2 hg fH hfH hX u v 1 0 0 1 (fun _ => rfl)
  have h1 : ‖((1 / 4 : ℝ) : ℂ) * (diff 0 0 0 0 - diff 0 0 1 1 - diff 1 1 0 0 + diff 1 1 1 1)‖ ≤ D := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have ha := norm_add_le (diff 0 0 0 0 - diff 0 0 1 1 - diff 1 1 0 0) (diff 1 1 1 1)
    have hb := norm_sub_le (diff 0 0 0 0 - diff 0 0 1 1) (diff 1 1 0 0)
    have hc := norm_sub_le (diff 0 0 0 0) (diff 0 0 1 1)
    linarith
  have h2 : ‖((1 / 2 : ℝ) : ℂ) * (diff 0 1 1 0 + diff 1 0 0 1)‖ ≤ D := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have ha := norm_add_le (diff 0 1 1 0) (diff 1 0 0 1)
    linarith
  linarith [norm_add_le
    (((1 / 4 : ℝ) : ℂ) * (diff 0 0 0 0 - diff 0 0 1 1 - diff 1 1 0 0 + diff 1 1 1 1))
    (((1 / 2 : ℝ) : ℂ) * (diff 0 1 1 0 + diff 1 0 0 1))]

private lemma sw_windowHoleConfig_eq_of_empties (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (hR : 0 < R)
    (x : Site d.toNat L) {S₁ S₂ : Conf (Site d.toNat L)}
    (h : ∀ z ∈ windowBox d L R ℓ x, z ∈ empties S₁ ↔ z ∈ empties S₂) :
    windowHoleConfig d L R ℓ hR x S₁ = windowHoleConfig d L R ℓ hR x S₂ := by
  have heq : windowEmptySites d L R ℓ x S₁ = windowEmptySites d L R ℓ x S₂ := by
    ext z
    simp only [windowEmptySites, Finset.mem_filter]
    constructor
    · rintro ⟨hz, h0, h1⟩
      have hm : z ∈ empties S₁ := (mem_empties (0 : Fin 2)).mpr ⟨h0, h1⟩
      have hm2 := (mem_empties (0 : Fin 2)).mp ((h z hz).mp hm)
      exact ⟨hz, hm2.1, hm2.2⟩
    · rintro ⟨hz, h0, h1⟩
      have hm : z ∈ empties S₂ := (mem_empties (0 : Fin 2)).mpr ⟨h0, h1⟩
      have hm1 := (mem_empties (0 : Fin 2)).mp ((h z hz).mpr hm)
      exact ⟨hz, hm1.1, hm1.2⟩
  have haux : ∀ (H₁ H₂ : Finset (Site d.toNat L))
      (h1 : H₁ ⊆ windowBox d L R ℓ x) (h2 : H₂ ⊆ windowBox d L R ℓ x), H₁ = H₂ →
      (⟨H₁.card, Quotient.mk (symSetoid (Cube d.toNat ℓ) H₁.card) fun i =>
        ⟨fun j => (torusCoord ((H₁.equivFin.symm i).1 j - x j) : ℝ) / R, fun j => by
          have hy := h1 (H₁.equivFin.symm i).2
          have hbd := (Finset.mem_filter.mp hy).2 j
          rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]; linarith⟩⟩ : PointConfig d.toNat ℓ) =
      ⟨H₂.card, Quotient.mk (symSetoid (Cube d.toNat ℓ) H₂.card) fun i =>
        ⟨fun j => (torusCoord ((H₂.equivFin.symm i).1 j - x j) : ℝ) / R, fun j => by
          have hy := h2 (H₂.equivFin.symm i).2
          have hbd := (Finset.mem_filter.mp hy).2 j
          rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]; linarith⟩⟩ := by
    rintro H _ h1 h2 rfl; rfl
  exact haux _ _ (Finset.filter_subset _ _) (Finset.filter_subset _ _) heq

private lemma sw_hasHoleOp_eq_swDiagOp {V : Type*} [Fintype V] [DecidableEq V] (W : Finset V) :
    hasHoleOp W = swDiagOp (fun S => if ∃ z ∈ W, z ∈ empties S then 1 else 0) := by
  ext ψ S
  change (if ∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then ψ S else 0) =
    ((if ∃ z ∈ W, z ∈ empties S then (1 : ℝ) else 0 : ℝ) : ℂ) * ψ S
  have hiff : (∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S) ↔ ∃ z ∈ W, z ∈ empties S := by
    simp [mem_empties (0 : Fin 2)]
  by_cases h : ∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h), Complex.ofReal_one, one_mul]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h')), Complex.ofReal_zero, zero_mul]

private lemma sw_avgHoleInt_eq_stateExpect (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (hR : 0 < R)
    (F : BoundedContinuousFunction (PointConfig d.toNat ℓ) ℝ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) :
    avgHoleInt d L R ℓ hR F ρ =
      ((torusSites d L : ℝ))⁻¹ * ∑ x : Site d.toNat L,
        stateExpect (swDiagOp (fun S => F (windowHoleConfig d L R ℓ hR x S))) ρ := by
  unfold avgHoleInt
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold stateExpect
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Finset (Site d.toNat L × Fin 2)) ℂ),
    Complex.re_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Module.End.mul_apply]
  have h1 : ⟪EuclideanSpace.basisFun (Finset (Site d.toNat L × Fin 2)) ℂ S,
      swDiagOp (fun S => F (windowHoleConfig d L R ℓ hR x S))
        (ρ (EuclideanSpace.basisFun (Finset (Site d.toNat L × Fin 2)) ℂ S))⟫_ℂ =
      (F (windowHoleConfig d L R ℓ hR x S) : ℂ) *
        ⟪EuclideanSpace.single S (1 : ℂ), ρ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ := by
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left]
    simp [swDiagOp]
  rw [h1, Complex.re_ofReal_mul, mul_comm]
  rfl

private lemma sw_diag_avg_bound (d : Dim) (L : ℕ) [NeZero L]
    {g : TJConf (Site d.toNat L) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hG : DegLe (torusGraph d.toNat L) (2 * d.toNat))
    {U : ℝ} (hU : 0 < U) {h : ℕ} {err : ℝ}
    {ψ : Fock (Site d.toNat L × Fin 2)} {X : TagConf (Site d.toNat L) → ℂ}
    (hX : IsPull g (torusGraph d.toNat L) (2 * d.toNat) U h err ψ X)
    (R ℓ : ℝ) (fH : Site d.toNat L → Finset (Site d.toNat L) → ℝ)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hfH_bd : ∀ x H, |fH x H| ≤ B)
    (hfH_loc : ∀ x H₁ H₂, (∀ z ∈ windowBox d L R ℓ x, z ∈ H₁ ↔ z ∈ H₂) → fH x H₁ = fH x H₂) :
    let ρens : Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
      ∑ T : Conf (Site d.toNat L), pureState (ungauge g (ens g X T))
    let O := fun x => swDiagOp (fun S => fH x (empties S))
    |((torusSites d L : ℝ))⁻¹ * ∑ x, stateExpect (O x) (pureState ψ) -
      ((torusSites d L : ℝ))⁻¹ * ∑ x, stateExpect (O x) ρens| ≤
      16 * ((2 * d.toNat : ℕ) : ℝ) * ((windowBox d L R ℓ 0).card : ℝ) * B / U := by
  intro ρens O
  have hNpos := torusSites_pos d L
  have hcard : (Fintype.card (Site d.toNat L) : ℝ) = (torusSites d L : ℝ) := by
    exact_mod_cast card_site d L
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
  calc ((torusSites d L : ℝ))⁻¹ * |∑ x, (stateExpect (O x) (pureState ψ) - stateExpect (O x) ρens)|
      ≤ ((torusSites d L : ℝ))⁻¹ * ∑ x, |stateExpect (O x) (pureState ψ) - stateExpect (O x) ρens| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ((torusSites d L : ℝ))⁻¹ * ∑ _x : Site d.toNat L,
          (16 * ((2 * d.toNat : ℕ) : ℝ) * ((windowBox d L R ℓ 0).card : ℝ) * B / U) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
        rw [sw_stateExpect_diag_pureState, sw_stateExpect_diag_ens hg (fH x) hX.marks]
        have hrot := sw_abs_qf_rot_sub_le hG hU hX.re_eq hX.im_eq hX.norm
          (windowBox d L R ℓ x) _ hB0 (swDiagM_norm_le _ hB0 (fun S => hfH_bd x _))
          (fun ε b hb1 hb2 => swDiagM_comm_hopM _ (windowBox d L R ℓ x) (fH x) (hfH_loc x) ε hb1 hb2)
        rwa [windowBox_card_eq d L R ℓ x] at hrot
    _ = 16 * ((2 * d.toNat : ℕ) : ℝ) * ((windowBox d L R ℓ 0).card : ℝ) * B / U := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, inv_mul_cancel_left₀ hNpos.ne']

private lemma sw_qf_smul {κ : Type*} [Fintype κ] (r : ℝ) (A : Matrix κ κ ℝ) (Y : κ → ℂ) :
    qf (r • A : Matrix κ κ ℝ) Y = r * qf A Y := by
  rw [← cf_re, ← cf_re]
  have hcf : cf (r • A) Y = (r : ℂ) * cf A Y := by
    unfold cf
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  rw [hcf, Complex.re_ofReal_mul]

private lemma sw_qf_sum {κ ι : Type*} [Fintype κ] (s : Finset ι)
    (A : ι → Matrix κ κ ℝ) (Y : κ → ℂ) :
    qf (∑ i ∈ s, A i : Matrix κ κ ℝ) Y = ∑ i ∈ s, qf (A i) Y := by
  rw [← cf_re]
  have hcf : cf (∑ i ∈ s, A i) Y = ∑ i ∈ s, cf (A i) Y := by
    have hsum_apply : ∀ c' c, (∑ i ∈ s, A i) c' c = ∑ i ∈ s, A i c' c :=
      fun c' c => Matrix.sum_apply c' c s A
    unfold cf
    simp_rw [hsum_apply, Complex.ofReal_sum, Finset.sum_mul]
    have hswap : ∀ c' : κ,
        ∑ c : κ, ∑ i ∈ s, (A i c' c : ℂ) * (starRingEnd ℂ (Y c') * Y c) =
        ∑ i ∈ s, ∑ c : κ, (A i c' c : ℂ) * (starRingEnd ℂ (Y c') * Y c) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    exact Finset.sum_comm
  rw [hcf, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => cf_re (A i) Y

private lemma sw_dephase_spin_bound (d : Dim) (L : ℕ) [NeZero L]
    {g : TJConf (Site d.toNat L) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hG : DegLe (torusGraph d.toNat L) (2 * d.toNat))
    {U : ℝ} (hU : 1 ≤ U) {h : ℕ} {err : ℝ}
    {ψ : Fock (Site d.toNat L × Fin 2)} {X : TagConf (Site d.toNat L) → ℂ}
    (hX : IsPull g (torusGraph d.toNat L) (2 * d.toNat) U h err ψ X)
    (y : Site d.toNat L) :
    |avgSpinDot (pureState ψ) y -
      avgSpinDot (∑ T : Conf (Site d.toNat L), pureState (ungauge g (ens g X T))) y| ≤
      256 * ((2 * d.toNat : ℕ) : ℝ) / U +
        16 * (∑ c, (doublons c.2 : ℝ) * ‖X c‖ ^ 2) / (torusSites d L : ℝ) := by
  set ρens : Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
    ∑ T : Conf (Site d.toNat L), pureState (ungauge g (ens g X T))
  set M : ℝ := ∑ c, (doublons c.2 : ℝ) * ‖X c‖ ^ 2
  set Δ : ℝ := ((2 * d.toNat : ℕ) : ℝ)
  set N : ℝ := (torusSites d L : ℝ)
  have hU0 : 0 < U := by linarith
  have hNpos : 0 < N := torusSites_pos d L
  have hcard : (Fintype.card (Site d.toNat L) : ℝ) = N := by
    dsimp only [N]; exact_mod_cast card_site d L
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun c _ => by positivity
  have hΔ0 : 0 ≤ Δ := Nat.cast_nonneg _
  let fOne : Finset (Site d.toNat L) → ℝ := fun _ => 1
  have hdiag1 : swDiagOp (fun _ : Conf (Site d.toNat L) => (1 : ℝ)) = 1 := by
    ext χ S; simp [swDiagOp]
  have hdiagM1 : swDiagM (fun _ : Conf (Site d.toNat L) => (1 : ℝ)) = 1 := by
    ext c' c; simp [swDiagM, Matrix.diagonal_apply, Matrix.one_apply]
  have hS1 : |avgSpinDot (pureState ψ) y -
      N⁻¹ * ∑ x, qf (swSpinDotM (stdSign _) x (x + y)) X| ≤ 64 * Δ / U := by
    unfold avgSpinDot
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    calc N⁻¹ * |∑ x, _|
        ≤ N⁻¹ * ∑ x, |stateExpect (spinDotOp x (x + y)) (pureState ψ) -
            qf (swSpinDotM (stdSign _) x (x + y)) X| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ N⁻¹ * ∑ _x : Site d.toNat L, (64 * Δ / U) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
          have he := sw_stateExpect_diag_spinDot_pureState (fun _ => (1 : ℝ)) x (x + y) ψ
          rw [hdiag1, one_mul, hdiagM1, one_mul] at he
          rw [he]
          let Wx : Finset (Site d.toNat L) := {x, x + y}
          have hWcard : (Wx.card : ℝ) ≤ 2 := by
            have h1 : Wx.card ≤ 2 := (Finset.card_union_le {x} {x + y}).trans (by simp)
            exact_mod_cast h1
          have hrot := sw_abs_qf_rot_sub_le hG hU0 hX.re_eq hX.im_eq hX.norm Wx
            (swSpinDotM (stdSign _) x (x + y)) (by norm_num : (0 : ℝ) ≤ 2)
            (swSpinDotM_norm_le _ x (x + y))
            (fun ε b hb1 hb2 => swSpinDotM_comm_hopM _ x (x + y) ε
              (fun h => hb1 (by simp [Wx, h])) (fun h => hb2 (by simp [Wx, h]))
              (fun h => hb1 (by simp [Wx, h])) (fun h => hb2 (by simp [Wx, h])))
          calc _ ≤ 16 * Δ * (Wx.card : ℝ) * 2 / U := hrot
            _ ≤ 16 * Δ * 2 * 2 / U := by gcongr
            _ = 64 * Δ / U := by ring
      _ = 64 * Δ / U := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, inv_mul_cancel_left₀ hNpos.ne']
  have hS2 : |N⁻¹ * ∑ x, qf (swSpinDotM (stdSign _) x (x + y)) X - avgSpinDot ρens y| ≤
      4 * M / N := by
    unfold avgSpinDot
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    have hsum : ∑ x : Site d.toNat L,
        |qf (swSpinDotM (stdSign _) x (x + y)) X - stateExpect (spinDotOp x (x + y)) ρens| ≤ 4 * M := by
      calc ∑ x : Site d.toNat L, |qf (swSpinDotM (stdSign _) x (x + y)) X -
              stateExpect (spinDotOp x (x + y)) ρens|
          ≤ ∑ x : Site d.toNat L, (2 * ∑ c, if x ∈ doubSet c.2 ∨ x + y ∈ doubSet c.2 then
              ‖X c‖ ^ 2 else 0) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have h2 := sw_spinDot_step2 hg fOne (fun _ => by simp [fOne]) hX.marks x (x + y)
            simpa only [fOne, hdiag1, hdiagM1, one_mul] using h2
        _ ≤ 2 * ∑ c, ∑ x : Site d.toNat L,
              ((if x ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0) +
               (if x + y ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0)) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun x _ => ?_) (by norm_num)
            by_cases h1 : x ∈ doubSet c.2 <;> by_cases h2 : x + y ∈ doubSet c.2 <;>
              simp [h1, h2] <;> positivity
        _ = 4 * M := by
            have hinner : ∀ c : TagConf (Site d.toNat L),
                ∑ x : Site d.toNat L,
                  ((if x ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0) +
                   (if x + y ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0)) =
                  2 * (doublons c.2 : ℝ) * ‖X c‖ ^ 2 := by
              intro c
              rw [Finset.sum_add_distrib]
              have h1 : (∑ x : Site d.toNat L, if x ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0) =
                  (doublons c.2 : ℝ) * ‖X c‖ ^ 2 := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                  Finset.sum_const, nsmul_eq_mul]; rfl
              have h2 : (∑ x : Site d.toNat L, if x + y ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0) =
                  (doublons c.2 : ℝ) * ‖X c‖ ^ 2 :=
                (Equiv.sum_comp (Equiv.addRight y)
                  (fun z => if z ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0)).trans h1
              rw [h1, h2]; ring
            simp_rw [hinner]
            dsimp [M]
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by ring
    calc N⁻¹ * |∑ x, _|
        ≤ N⁻¹ * ∑ x, |qf (swSpinDotM (stdSign _) x (x + y)) X - stateExpect (spinDotOp x (x + y)) ρens| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ N⁻¹ * (4 * M) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 4 * M / N := by ring
  have htri := abs_sub_le (avgSpinDot (pureState ψ) y)
    (N⁻¹ * ∑ x, qf (swSpinDotM (stdSign _) x (x + y)) X) (avgSpinDot ρens y)
  have hUpos : 0 ≤ Δ / U := by positivity
  have hMNpos : 0 ≤ M / N := by positivity
  have h64 : 64 * Δ / U ≤ 256 * Δ / U := by rw [mul_div_assoc, mul_div_assoc]; linarith
  have h4 : 4 * M / N ≤ 16 * M / N := by rw [mul_div_assoc, mul_div_assoc]; linarith
  linarith

private lemma sw_dephase_eventASpin_bound (d : Dim) (L : ℕ) [NeZero L]
    {g : TJConf (Site d.toNat L) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hG : DegLe (torusGraph d.toNat L) (2 * d.toNat))
    {U : ℝ} (hU : 1 ≤ U) {h : ℕ} {err : ℝ}
    {ψ : Fock (Site d.toNat L × Fin 2)} {X : TagConf (Site d.toNat L) → ℂ}
    (hX : IsPull g (torusGraph d.toNat L) (2 * d.toNat) U h err ψ X)
    {R ℓ : ℝ} (hR : 0 < R) (hℓ : 0 < ℓ) :
    |avgEventASpinNorm d L R ℓ (pureState ψ) -
      avgEventASpinNorm d L R ℓ (∑ T : Conf (Site d.toNat L), pureState (ungauge g (ens g X T)))| ≤
      512 * ((2 * d.toNat : ℕ) : ℝ) * ((windowBox d L R ℓ 0).card : ℝ) / U +
        32 * ((windowBox d L R ℓ 0).card : ℝ) *
          (∑ c, (doublons c.2 : ℝ) * ‖X c‖ ^ 2) / (torusSites d L : ℝ) := by
  set ρens : Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
    ∑ T : Conf (Site d.toNat L), pureState (ungauge g (ens g X T))
  set M : ℝ := ∑ c, (doublons c.2 : ℝ) * ‖X c‖ ^ 2
  set Δ : ℝ := ((2 * d.toNat : ℕ) : ℝ)
  set N : ℝ := (torusSites d L : ℝ)
  set W := windowBox d L R ℓ
  set Wcard := ((W 0).card : ℝ)
  have hU0 : 0 < U := by linarith
  have hNpos : 0 < N := torusSites_pos d L
  have hcard : (Fintype.card (Site d.toNat L) : ℝ) = N := by
    dsimp only [N]; exact_mod_cast card_site d L
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun c _ => by positivity
  have hΔ0 : 0 ≤ Δ := Nat.cast_nonneg _
  have hW1 : (1 : ℝ) ≤ Wcard := one_le_windowBox_card d L hR hℓ
  have hWpos : 0 < Wcard := by linarith
  have hWcard_eq : ∀ x : Site d.toNat L, ((W x).card : ℝ) = Wcard := fun x => by
    dsimp only [W, Wcard]; exact_mod_cast windowBox_card_eq d L R ℓ x
  let fA : Site d.toNat L → Finset (Site d.toNat L) → ℝ :=
    fun x H => if ∃ z ∈ W x, z ∈ H then 1 else 0
  have hfA_bd : ∀ x H, |fA x H| ≤ 1 := fun x H => by dsimp [fA]; split_ifs <;> norm_num
  have hfA_loc : ∀ x H₁ H₂, (∀ z ∈ W x, z ∈ H₁ ↔ z ∈ H₂) → fA x H₁ = fA x H₂ := by
    intro x H₁ H₂ hloc
    dsimp [fA]
    have hiff : (∃ z ∈ W x, z ∈ H₁) ↔ (∃ z ∈ W x, z ∈ H₂) :=
      exists_congr fun z => and_congr_right fun hz => hloc z hz
    simp only [hiff]
  set α : ℝ := (((1 / 2 : ℝ) * Wcard) ^ 2)⁻¹ with hαdef
  have hα_pos : 0 < α := by positivity
  have hα_mul : α * Wcard ^ 2 = 4 := by rw [hαdef]; field_simp [hWpos.ne']; ring
  let Mnorm : Site d.toNat L → Matrix (TagConf (Site d.toNat L)) (TagConf (Site d.toNat L)) ℝ :=
    fun x => α • (swDiagM (fun S => fA x (empties S)) *
      ∑ u ∈ W x, ∑ v ∈ W x, swSpinDotM (stdSign _) u v)
  have hMnorm_eq : ∀ x, Mnorm x =
      α • ∑ u ∈ W x, ∑ v ∈ W x,
        swDiagM (fun S => fA x (empties S)) * swSpinDotM (stdSign _) u v := by
    intro x
    unfold Mnorm
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
  have hS1 : |avgEventASpinNorm d L R ℓ (pureState ψ) - N⁻¹ * ∑ x, qf (Mnorm x) X| ≤
      128 * Δ * Wcard / U := by
    rw [avgEventASpinNorm_eq]
    have hrew : α * (N⁻¹ * ∑ x, stateExpect (hasHoleOp (W x) * boxSpinSq (W x)) (pureState ψ)) =
        N⁻¹ * ∑ x, qf (Mnorm x) (lift ψ) := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hMnorm_eq x, sw_qf_smul, sw_qf_sum, hasHoleOp_mul_boxSpinSq_eq, stateExpect_sum_left,
        sw_hasHoleOp_eq_swDiagOp]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [stateExpect_sum_left, sw_qf_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      exact sw_stateExpect_diag_spinDot_pureState _ u v ψ
    rw [show (((1 / 2 : ℝ) * Wcard) ^ 2)⁻¹ = α from rfl, hrew, ← mul_sub,
      ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    calc N⁻¹ * |∑ x, _|
        ≤ N⁻¹ * ∑ x, |qf (Mnorm x) (lift ψ) - qf (Mnorm x) X| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ N⁻¹ * ∑ _x : Site d.toNat L, (128 * Δ * Wcard / U) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
          have hnorm_M : ‖Mnorm x‖ ≤ 8 := by
            unfold Mnorm
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
            have hD : ‖swDiagM (fun S => fA x (empties S))‖ ≤ 1 :=
              swDiagM_norm_le _ zero_le_one (fun S => hfA_bd x _)
            have hS : ‖∑ u ∈ W x, ∑ v ∈ W x, swSpinDotM (stdSign _) u v‖ ≤ 2 * Wcard ^ 2 := by
              refine (norm_sum_le _ _).trans ?_
              calc ∑ u ∈ W x, ‖∑ v ∈ W x, swSpinDotM (stdSign _) u v‖
                  ≤ ∑ u ∈ W x, ∑ v ∈ W x, ‖swSpinDotM (stdSign _) u v‖ :=
                    Finset.sum_le_sum fun u _ => norm_sum_le _ _
                _ ≤ ∑ _u ∈ W x, ∑ _v ∈ W x, (2 : ℝ) :=
                    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => swSpinDotM_norm_le _ u v
                _ = 2 * Wcard ^ 2 := by
                    simp [Finset.sum_const, nsmul_eq_mul, hWcard_eq x]; ring
            have hmul := (norm_mul_le _ _).trans (mul_le_mul hD hS (norm_nonneg _) zero_le_one)
            calc α * ‖swDiagM _ * _‖ ≤ α * (1 * (2 * Wcard ^ 2)) :=
                  mul_le_mul_of_nonneg_left hmul hα_pos.le
              _ = 2 * (α * Wcard ^ 2) := by ring
              _ = 8 := by rw [hα_mul]; norm_num
          have hcomm : ∀ ε (b : Rot.Bond (Site d.toNat L)),
              b.1 ∉ W x → b.2.1 ∉ W x → Commute (Rot.hopM (stdSign _) ε b) (Mnorm x) := by
            intro ε b hb1 hb2
            unfold Mnorm
            refine Commute.smul_right ?_ _
            refine Commute.mul_right (swDiagM_comm_hopM _ (W x) (fA x) (hfA_loc x) ε hb1 hb2) ?_
            exact Commute.sum_right _ _ _ fun u hu => Commute.sum_right _ _ _ fun v hv =>
              swSpinDotM_comm_hopM _ u v ε (fun h => hb1 (h ▸ hu)) (fun h => hb2 (h ▸ hu))
                (fun h => hb1 (h ▸ hv)) (fun h => hb2 (h ▸ hv))
          have hrot := sw_abs_qf_rot_sub_le hG hU0 hX.re_eq hX.im_eq hX.norm
            (W x) (Mnorm x) (by norm_num : (0 : ℝ) ≤ 8) hnorm_M hcomm
          rw [hWcard_eq x] at hrot
          calc _ ≤ 16 * Δ * Wcard * 8 / U := hrot
            _ = 128 * Δ * Wcard / U := by ring
      _ = 128 * Δ * Wcard / U := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, inv_mul_cancel_left₀ hNpos.ne']
  have hS2 : |N⁻¹ * ∑ x, qf (Mnorm x) X - avgEventASpinNorm d L R ℓ ρens| ≤ 16 * M / N := by
    have hrew2 : avgEventASpinNorm d L R ℓ ρens =
        N⁻¹ * ∑ x, α * stateExpect (hasHoleOp (W x) * boxSpinSq (W x)) ρens := by
      rw [avgEventASpinNorm_eq, show (((1 / 2 : ℝ) * Wcard) ^ 2)⁻¹ = α from rfl,
        ← Finset.mul_sum]
      dsimp only [N]; ring
    rw [hrew2, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    have hsum : ∑ x : Site d.toNat L,
        |qf (Mnorm x) X - α * stateExpect (hasHoleOp (W x) * boxSpinSq (W x)) ρens| ≤ 16 * M := by
      have hterm : ∀ x : Site d.toNat L,
          |qf (Mnorm x) X - α * stateExpect (hasHoleOp (W x) * boxSpinSq (W x)) ρens| ≤
            2 * α * ∑ u ∈ W x, ∑ v ∈ W x, ∑ c,
              ((if u ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0) +
               (if v ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0)) := by
        intro x
        rw [hMnorm_eq x, sw_qf_smul, ← mul_sub, abs_mul, abs_of_pos hα_pos, sw_qf_sum,
          hasHoleOp_mul_boxSpinSq_eq, stateExpect_sum_left, ← Finset.sum_sub_distrib]
        calc α * |∑ u ∈ W x, _|
            ≤ α * ∑ u ∈ W x, |qf (∑ v ∈ W x, swDiagM (fun S => fA x (empties S)) *
                swSpinDotM (stdSign _) u v : Matrix _ _ ℝ) X -
                stateExpect (∑ v ∈ W x, hasHoleOp (W x) * spinDotOp u v) ρens| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hα_pos.le
          _ ≤ α * ∑ u ∈ W x, ∑ v ∈ W x, (2 * ∑ c,
                ((if u ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0) +
                 (if v ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0))) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) hα_pos.le
              rw [sw_qf_sum, stateExpect_sum_left, ← Finset.sum_sub_distrib]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
              rw [sw_hasHoleOp_eq_swDiagOp]
              refine (sw_spinDot_step2 hg (fA x) (hfA_bd x) hX.marks u v).trans ?_
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (by norm_num)
              by_cases h1 : u ∈ doubSet c.2 <;> by_cases h2 : v ∈ doubSet c.2 <;>
                simp [h1, h2] <;> positivity
          _ = _ := by simp_rw [← Finset.mul_sum]; ring
      refine (Finset.sum_le_sum fun x _ => hterm x).trans ?_
      rw [← Finset.mul_sum]
      have hWsum : ∑ x : Site d.toNat L, ∑ u ∈ W x, ∑ v ∈ W x, ∑ c,
          ((if u ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0) +
           (if v ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0)) =
          2 * Wcard ^ 2 * M := by
        have h1 : ∀ x, ∑ u ∈ W x, ∑ v ∈ W x, ∑ c,
            ((if u ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0) +
             (if v ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0)) =
            2 * Wcard * ∑ u ∈ W x, ∑ c, if u ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0 := by
          intro x
          simp_rw [Finset.sum_add_distrib]
          have hA : ∑ u ∈ W x, ∑ _v ∈ W x, ∑ c, (if u ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0) =
              Wcard * ∑ u ∈ W x, ∑ c, if u ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0 := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, hWcard_eq x, ← Finset.mul_sum]
          have hB : ∑ _u ∈ W x, ∑ v ∈ W x, ∑ c, (if v ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0) =
              Wcard * ∑ v ∈ W x, ∑ c, if v ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0 := by
            rw [Finset.sum_const, nsmul_eq_mul, hWcard_eq x]
          rw [hA, hB]; ring
        simp_rw [h1, ← Finset.mul_sum]
        have h2 : ∑ x : Site d.toNat L, ∑ u ∈ W x, ∑ c,
            (if u ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0) = Wcard * M := by
          have hrw' : ∀ x, ∑ u ∈ W x, ∑ c, (if u ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0) =
              ∑ u : Site d.toNat L, if u ∈ W x then
                (∑ c, if u ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0) else 0 := by
            intro x; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          simp_rw [hrw']
          rw [Finset.sum_comm]
          have hcov : ∀ u : Site d.toNat L,
              ∑ x : Site d.toNat L, (if u ∈ W x then
                (∑ c, if u ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0) else 0) =
              Wcard * ∑ c, if u ∈ doubSet c.2 then ‖X c‖ ^ 2 else 0 := by
            intro u
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 1
            dsimp only [W, Wcard]
            exact_mod_cast card_windowBox_containing d L R ℓ u
          simp_rw [hcov, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]; rfl
        rw [h2]; ring
      rw [hWsum]
      exact le_of_eq (by calc 2 * α * (2 * Wcard ^ 2 * M) = 4 * (α * Wcard ^ 2) * M := by ring
        _ = 16 * M := by rw [hα_mul]; ring)
    calc N⁻¹ * |∑ x, _|
        ≤ N⁻¹ * ∑ x, |qf (Mnorm x) X - α * stateExpect (hasHoleOp (W x) * boxSpinSq (W x)) ρens| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ N⁻¹ * (16 * M) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 16 * M / N := by ring
  have htri := abs_sub_le (avgEventASpinNorm d L R ℓ (pureState ψ))
    (N⁻¹ * ∑ x, qf (Mnorm x) X) (avgEventASpinNorm d L R ℓ ρens)
  have h1 : 128 * Δ * Wcard / U ≤ 512 * Δ * Wcard / U := by
    have hpos : 0 ≤ Δ * Wcard / U := by positivity
    have e1 : 128 * Δ * Wcard / U = 128 * (Δ * Wcard / U) := by ring
    have e2 : 512 * Δ * Wcard / U = 512 * (Δ * Wcard / U) := by ring
    rw [e1, e2]; linarith
  have h2 : 16 * M / N ≤ 32 * Wcard * M / N := by
    have hMN : 0 ≤ M / N := by positivity
    have heq1 : 16 * M / N = 16 * (M / N) := by ring
    have heq2 : 32 * Wcard * M / N = (32 * Wcard) * (M / N) := by ring
    rw [heq1, heq2]; nlinarith
  linarith

private def swHoleFun (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (hR : 0 < R)
    (F : BoundedContinuousFunction (PointConfig d.toNat ℓ) ℝ)
    (x : Site d.toNat L) (H : Finset (Site d.toNat L)) : ℝ :=
  F (windowHoleConfig d L R ℓ hR x
    (Finset.univ.filter fun p : Site d.toNat L × Fin 2 => p.1 ∉ H))

private lemma sw_dephase_holeInt_bound (d : Dim) (L : ℕ) [NeZero L]
    {g : TJConf (Site d.toNat L) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hG : DegLe (torusGraph d.toNat L) (2 * d.toNat))
    {U : ℝ} (hU : 1 ≤ U) {h : ℕ} {err : ℝ}
    {ψ : Fock (Site d.toNat L × Fin 2)} {X : TagConf (Site d.toNat L) → ℂ}
    (hX : IsPull g (torusGraph d.toNat L) (2 * d.toNat) U h err ψ X)
    {R ℓ : ℝ} (hR : 0 < R) (F : BoundedContinuousFunction (PointConfig d.toNat ℓ) ℝ) :
    |avgHoleInt d L R ℓ hR F (pureState ψ) -
      avgHoleInt d L R ℓ hR F (∑ T : Conf (Site d.toNat L), pureState (ungauge g (ens g X T)))| ≤
      64 * ((2 * d.toNat : ℕ) : ℝ) * ((windowBox d L R ℓ 0).card : ℝ) * ‖F‖ / U +
        4 * ‖F‖ * ((windowBox d L R ℓ 0).card : ℝ) *
          (∑ c, (doublons c.2 : ℝ) * ‖X c‖ ^ 2) / (torusSites d L : ℝ) := by
  set ρens : Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
    ∑ T : Conf (Site d.toNat L), pureState (ungauge g (ens g X T))
  set M : ℝ := ∑ c, (doublons c.2 : ℝ) * ‖X c‖ ^ 2
  set Δ : ℝ := ((2 * d.toNat : ℕ) : ℝ)
  set N : ℝ := (torusSites d L : ℝ)
  set Wcard := ((windowBox d L R ℓ 0).card : ℝ)
  have hU0 : 0 < U := by linarith
  have hNpos : 0 < N := torusSites_pos d L
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun c _ => by positivity
  have hΔ0 : 0 ≤ Δ := Nat.cast_nonneg _
  rw [sw_avgHoleInt_eq_stateExpect d L R ℓ hR F (pureState ψ),
    sw_avgHoleInt_eq_stateExpect d L R ℓ hR F ρens]
  have hfF_eq : ∀ x (S : Conf (Site d.toNat L)),
      F (windowHoleConfig d L R ℓ hR x S) = swHoleFun d L R ℓ hR F x (empties S) := by
    intro x S
    unfold swHoleFun
    congr 1
    refine sw_windowHoleConfig_eq_of_empties d L R ℓ hR x fun z _ => ?_
    simp [mem_empties (0 : Fin 2)]
  have hOp_eq : ∀ x, swDiagOp (fun S => F (windowHoleConfig d L R ℓ hR x S)) =
      swDiagOp (fun S => swHoleFun d L R ℓ hR F x (empties S)) := fun x =>
    congrArg swDiagOp (funext fun S => hfF_eq x S)
  have hbd : |((torusSites d L : ℝ))⁻¹ * ∑ x,
        stateExpect (swDiagOp fun S => swHoleFun d L R ℓ hR F x (empties S)) (pureState ψ) -
      ((torusSites d L : ℝ))⁻¹ * ∑ x,
        stateExpect (swDiagOp fun S => swHoleFun d L R ℓ hR F x (empties S)) ρens| ≤
      16 * Δ * Wcard * ‖F‖ / U :=
    sw_diag_avg_bound d L hg hG hU0 hX R ℓ (swHoleFun d L R ℓ hR F) (norm_nonneg F)
      (fun x H => by unfold swHoleFun; rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _)
      (fun x H₁ H₂ hloc => by
        unfold swHoleFun
        congr 1
        refine sw_windowHoleConfig_eq_of_empties d L R ℓ hR x fun z hz => ?_
        simp only [mem_empties (0 : Fin 2), Finset.mem_filter, Finset.mem_univ,
          true_and, not_not, and_self]
        exact hloc z hz)
  have hL_eq : ((torusSites d L : ℝ))⁻¹ * ∑ x,
        stateExpect (swDiagOp fun S => F (windowHoleConfig d L R ℓ hR x S)) (pureState ψ) =
      ((torusSites d L : ℝ))⁻¹ * ∑ x,
        stateExpect (swDiagOp fun S => swHoleFun d L R ℓ hR F x (empties S)) (pureState ψ) :=
    congrArg (((torusSites d L : ℝ))⁻¹ * ·)
      (Finset.sum_congr rfl fun x _ => congrArg (fun op => stateExpect op (pureState ψ)) (hOp_eq x))
  have hR_eq : ((torusSites d L : ℝ))⁻¹ * ∑ x,
        stateExpect (swDiagOp fun S => F (windowHoleConfig d L R ℓ hR x S)) ρens =
      ((torusSites d L : ℝ))⁻¹ * ∑ x,
        stateExpect (swDiagOp fun S => swHoleFun d L R ℓ hR F x (empties S)) ρens :=
    congrArg (((torusSites d L : ℝ))⁻¹ * ·)
      (Finset.sum_congr rfl fun x _ => congrArg (fun op => stateExpect op ρens) (hOp_eq x))
  rw [hL_eq, hR_eq]
  have h1 : 16 * Δ * Wcard * ‖F‖ / U ≤ 64 * Δ * Wcard * ‖F‖ / U := by
    have hpos : 0 ≤ Δ * Wcard * ‖F‖ / U := by positivity
    have e1 : 16 * Δ * Wcard * ‖F‖ / U = 16 * (Δ * Wcard * ‖F‖ / U) := by ring
    have e2 : 64 * Δ * Wcard * ‖F‖ / U = 64 * (Δ * Wcard * ‖F‖ / U) := by ring
    rw [e1, e2]; linarith
  have h2 : 0 ≤ 4 * ‖F‖ * Wcard * M / N := by positivity
  exact hbd.trans (by linarith)

end SWDephaseHelpers

private lemma sw_dephase_obs_bounds (d : Dim) (L : ℕ) [NeZero L]
    {g : TJConf (Site d.toNat L) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hG : DegLe (torusGraph d.toNat L) (2 * d.toNat))
    {U : ℝ} (hU : 1 ≤ U) {h : ℕ} {err : ℝ}
    {ψ : Fock (Site d.toNat L × Fin 2)} {X : TagConf (Site d.toNat L) → ℂ}
    (hX : IsPull g (torusGraph d.toNat L) (2 * d.toNat) U h err ψ X) :
    let ρens : Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
      ∑ T : Conf (Site d.toNat L), pureState (ungauge g (ens g X T))
    let M : ℝ := ∑ c, (doublons c.2 : ℝ) * ‖X c‖ ^ 2
    let Δ : ℝ := (2 * d.toNat : ℕ)
    let N : ℝ := (torusSites d L : ℝ)
    (∀ y : Site d.toNat L,
      |avgSpinDot (pureState ψ) y - avgSpinDot ρens y| ≤ 256 * Δ / U + 16 * M / N) ∧
    (∀ (R ℓ : ℝ) (hR : 0 < R) (hℓ : 0 < ℓ),
      let Wcard := ((windowBox d L R ℓ 0).card : ℝ)
      |avgEventASpinNorm d L R ℓ (pureState ψ) - avgEventASpinNorm d L R ℓ ρens| ≤
        512 * Δ * Wcard / U + 32 * Wcard * M / N ∧
      |avgEventAProb d L R ℓ (pureState ψ) - avgEventAProb d L R ℓ ρens| ≤
        64 * Δ * Wcard / U + 4 * Wcard * M / N ∧
      ∀ (F : BoundedContinuousFunction (PointConfig d.toNat ℓ) ℝ),
        |avgHoleInt d L R ℓ hR F (pureState ψ) - avgHoleInt d L R ℓ hR F ρens| ≤
          64 * Δ * Wcard * ‖F‖ / U + 4 * ‖F‖ * Wcard * M / N) := by
  intro ρens M Δ N
  refine ⟨fun y => sw_dephase_spin_bound d L hg hG hU hX y, fun R ℓ hR hℓ => ?_⟩
  refine ⟨sw_dephase_eventASpin_bound d L hg hG hU hX hR hℓ, ?_,
    fun F => sw_dephase_holeInt_bound d L hg hG hU hX hR F⟩
  have hU0 : 0 < U := by linarith
  have hNpos : 0 < N := torusSites_pos d L
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun c _ => by positivity
  have hΔ0 : 0 ≤ Δ := Nat.cast_nonneg _
  set Wcard := ((windowBox d L R ℓ 0).card : ℝ)
  let fA : Site d.toNat L → Finset (Site d.toNat L) → ℝ :=
    fun x H => if ∃ z ∈ windowBox d L R ℓ x, z ∈ H then 1 else 0
  have hbd := sw_diag_avg_bound d L hg hG hU0 hX R ℓ fA zero_le_one
    (fun x H => by dsimp [fA]; split_ifs <;> norm_num)
    (fun x H₁ H₂ hloc => by
      dsimp [fA]
      have hiff : (∃ z ∈ windowBox d L R ℓ x, z ∈ H₁) ↔ (∃ z ∈ windowBox d L R ℓ x, z ∈ H₂) :=
        exists_congr fun z => and_congr_right fun hz => hloc z hz
      simp only [hiff])
  dsimp only at hbd
  have hL_eq : avgEventAProb d L R ℓ (pureState ψ) =
      ((torusSites d L : ℝ))⁻¹ * ∑ x, stateExpect (swDiagOp fun S => fA x (empties S)) (pureState ψ) := by
    unfold avgEventAProb; congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [sw_hasHoleOp_eq_swDiagOp]
  have hR_eq : avgEventAProb d L R ℓ ρens =
      ((torusSites d L : ℝ))⁻¹ * ∑ x, stateExpect (swDiagOp fun S => fA x (empties S)) ρens := by
    unfold avgEventAProb; congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [sw_hasHoleOp_eq_swDiagOp]
  rw [hL_eq, hR_eq]
  have h1 : 16 * Δ * Wcard * 1 / U ≤ 64 * Δ * Wcard / U := by
    have hpos : 0 ≤ Δ * Wcard / U := by positivity
    have e1 : 16 * Δ * Wcard * 1 / U = 16 * (Δ * Wcard / U) := by ring
    have e2 : 64 * Δ * Wcard / U = 64 * (Δ * Wcard / U) := by ring
    rw [e1, e2]; linarith
  have h2 : 0 ≤ 4 * Wcard * M / N := by positivity
  exact hbd.trans (by linarith)

/-! #### Remaining ungauge properties and Fock-space Kraus hole-filling channel -/

private lemma ungauge_mem_sector {V : Type*} [Fintype V] [DecidableEq V]
    (g : TJConf V → ℝ) {r : ℕ} (hr : r ≤ Fintype.card V) {φ : TJConf V → ℂ}
    (hφ : SuppOn (fun η => (holes η).card = r) φ) :
    ungauge g φ ∈ electronSector (V × Fin 2) (Fintype.card V - r) := by
  intro S hcard
  rw [ungauge_apply]
  refine Finset.sum_eq_zero fun η _ => ?_
  split_ifs with hS
  · have hne : (holes η).card ≠ r := by
      have := Compare.card_emb η
      rw [hS] at hcard
      omega
    rw [hφ η hne, mul_zero]
  · rfl

private lemma norm_sq_ungauge {V : Type*} [Fintype V] [DecidableEq V]
    {g : TJConf V → ℝ} (hg : ∀ η, g η * g η = 1) (φ : TJConf V → ℂ) :
    ‖ungauge g φ‖ ^ 2 = nsq φ := by
  rw [← LocalGauge.nsq_gauged hg (ungauge_mem_projected g φ), gauged_ungauge hg φ]

private lemma stateExpect_tJOp_ungauge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {g : TJConf V → ℝ}
    (hg : IsLocalGauge G g) (J : ℝ) (φ : TJConf V → ℂ) :
    stateExpect (tJOp G J) (pureState (ungauge g φ)) =
      qf (tjMat (stdSign V) G J) φ := by
  have hsq : ∀ η, g η * g η = 1 := hg.toIsVacancyGauge.1
  rw [stateExpect_pureState]
  have hexp : (⟪ungauge g φ, tJOp G J (ungauge g φ)⟫_ℂ).re = expect (tJOp G J) (ungauge g φ) := by
    symm
    first
    | rfl
    | (unfold expect; rw [← inner_conj_symm, Complex.conj_re])
    | (unfold expect stateExpect; rw [LocalGauge.trace_pureOp])
    | (unfold expect; rw [LocalGauge.trace_pureOp])
  rw [hexp, LocalGauge.expect_tJOp hg.toIsVacancyGauge J (ungauge_mem_projected g φ),
    gauged_ungauge hsq φ]

private lemma orbSign_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    orbSign a b * orbSign a b = 1 := by
  unfold orbSign
  split_ifs <;> norm_num

private lemma orbSign_mul_comm {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι} (h : a ≠ b) :
    orbSign a b * orbSign b a = -1 := by
  unfold orbSign
  have hne : Fintype.equivFin ι a ≠ Fintype.equivFin ι b :=
    fun heq => h ((Fintype.equivFin ι).injective heq)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [if_pos hlt, if_neg (not_lt.mpr hlt.le)]; norm_num
  · rw [if_neg (not_lt.mpr hgt.le), if_pos hgt]; norm_num

private lemma orbSign_swap {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι} (h : a ≠ b) :
    orbSign a b = -orbSign b a := by
  have h1 := orbSign_mul_comm h
  have h2 := orbSign_sq b a
  have h3 : (orbSign a b + orbSign b a) * orbSign b a = 0 := by linear_combination h1 + h2
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · rw [h4, mul_zero] at h2; norm_num at h2

private lemma jwSign_erase {ι : Type*} [Fintype ι] [DecidableEq ι] {a c : ι} {S : Finset ι}
    (ha : a ∈ S) :
    jwSign c (S.erase a) = orbSign a c * jwSign c S := by
  unfold jwSign
  have h := Finset.mul_prod_erase S (fun k => orbSign k c) ha
  calc ∏ k ∈ S.erase a, orbSign k c
      = (orbSign a c * orbSign a c) * ∏ k ∈ S.erase a, orbSign k c := by rw [orbSign_sq, one_mul]
    _ = orbSign a c * (orbSign a c * ∏ k ∈ S.erase a, orbSign k c) := by ring
    _ = orbSign a c * ∏ k ∈ S, orbSign k c := by rw [h]

private lemma jwSign_insert {ι : Type*} [Fintype ι] [DecidableEq ι] {b c : ι} {S : Finset ι}
    (hb : b ∉ S) :
    jwSign c (insert b S) = orbSign b c * jwSign c S := by
  unfold jwSign
  exact Finset.prod_insert hb

private lemma adjoint_eq_of_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Module.End ℂ (Fock ι)) (h : ∀ u v, ⟪A u, v⟫_ℂ = ⟪u, B v⟫_ℂ) :
    LinearMap.adjoint A = B := by
  ext1 u; ext S
  rw [fock_apply_eq_inner, fock_apply_eq_inner]
  change ⟪EuclideanSpace.single S (1 : ℂ), LinearMap.adjoint A u⟫_ℂ = _
  rw [LinearMap.adjoint_inner_right, h]

private lemma mul_pureState_mul_adjoint {ι : Type*} [Fintype ι]
    (K : Module.End ℂ (Fock ι)) (ψ : Fock ι) :
    K * pureState ψ * LinearMap.adjoint K = pureState (K ψ) := by
  ext1 v
  change K (⟪ψ, LinearMap.adjoint K v⟫_ℂ • ψ) = ⟪K ψ, v⟫_ℂ • K ψ
  rw [map_smul, LinearMap.adjoint_inner_right]

private lemma conj_isPositive {ι : Type*} [Fintype ι]
    (K : Module.End ℂ (Fock ι)) {ρ : Module.End ℂ (Fock ι)} (hρ : ρ.IsPositive) :
    (K * ρ * LinearMap.adjoint K).IsPositive := by
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · change ⟪K (ρ (LinearMap.adjoint K u)), v⟫_ℂ = ⟪u, K (ρ (LinearMap.adjoint K v))⟫_ℂ
    rw [← LinearMap.adjoint_inner_right, hρ.1, LinearMap.adjoint_inner_left]
  · change 0 ≤ (⟪K (ρ (LinearMap.adjoint K u)), u⟫_ℂ).re
    rw [← LinearMap.adjoint_inner_right]
    exact hρ.2 (LinearMap.adjoint K u)

private lemma spinUnit_apply_fock {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (s t : Fin 2) (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    spinUnit x s t ψ S =
      if (x, s) ∈ S ∧ (x, 1 - s) ∉ S then
        (jwSign (x, s) (S.erase (x, s)) : ℂ) * (jwSign (x, t) (S.erase (x, s)) : ℂ) *
          ψ (insert (x, t) (S.erase (x, s)))
      else 0 := by
  unfold spinUnit
  change singleOp x (create (x, s) (annihilate (x, t) ψ)) S = _
  rw [singleOp_apply, create_apply]
  by_cases hs : (x, s) ∈ S <;> by_cases h1s : (x, 1 - s) ∈ S
  · have hcond : ¬(((x, (0 : Fin 2)) ∈ S ∧ (x, (1 : Fin 2)) ∉ S) ∨
        ((x, (1 : Fin 2)) ∈ S ∧ (x, (0 : Fin 2)) ∉ S)) := by
      fin_cases s <;> simp_all
    simp [hs, h1s, hcond]
  · have hcond : ((x, (0 : Fin 2)) ∈ S ∧ (x, (1 : Fin 2)) ∉ S) ∨
        ((x, (1 : Fin 2)) ∈ S ∧ (x, (0 : Fin 2)) ∉ S) := by
      fin_cases s <;> simp_all
    rw [if_pos hcond, if_pos hs, if_pos ⟨hs, h1s⟩]
    have ht_not : (x, t) ∉ S.erase (x, s) := by
      fin_cases s <;> fin_cases t <;> simp_all [Finset.mem_erase]
    have hann : (annihilate (x, t) ψ) (S.erase (x, s)) =
        (jwSign (x, t) (S.erase (x, s)) : ℂ) * ψ (insert (x, t) (S.erase (x, s))) := by
      simp [annihilate, ht_not]
    rw [hann, ← mul_assoc]
  · simp [hs]
  · simp [hs]

private lemma norm_spinUnit_le {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (s t : Fin 2) (ψ : Fock (V × Fin 2)) :
    ‖spinUnit x s t ψ‖ ≤ ‖ψ‖ := by
  have hsq : ‖spinUnit x s t ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let A : Finset (Finset (V × Fin 2)) :=
      Finset.univ.filter fun S => (x, s) ∈ S ∧ (x, 1 - s) ∉ S
    let f : Finset (V × Fin 2) → Finset (V × Fin 2) := fun S => insert (x, t) (S.erase (x, s))
    have hlhs : ∑ S : Finset (V × Fin 2), ‖spinUnit x s t ψ S‖ ^ 2 =
        ∑ S ∈ A, ‖ψ (f S)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [spinUnit_apply_fock]
      split_ifs with h
      · have hj1 : ‖(jwSign (x, s) (S.erase (x, s)) : ℂ)‖ ^ 2 = 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]; exact jwSign_sq _ _
        have hj2 : ‖(jwSign (x, t) (S.erase (x, s)) : ℂ)‖ ^ 2 = 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]; exact jwSign_sq _ _
        rw [norm_mul, norm_mul, mul_pow, mul_pow, hj1, hj2, one_mul, one_mul]
      · simp
    have hinj : ∀ S₁ ∈ A, ∀ S₂ ∈ A, f S₁ = f S₂ → S₁ = S₂ := by
      intro S₁ hS₁ S₂ hS₂ heq
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      have hnot1 : (x, t) ∉ S₁.erase (x, s) := by
        fin_cases s <;> fin_cases t <;> simp_all [Finset.mem_erase]
      have hnot2 : (x, t) ∉ S₂.erase (x, s) := by
        fin_cases s <;> fin_cases t <;> simp_all [Finset.mem_erase]
      have herase : S₁.erase (x, s) = S₂.erase (x, s) := by
        have := congrArg (fun T => T.erase (x, t)) heq
        simpa [f, Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
      have := congrArg (insert (x, s)) herase
      rwa [Finset.insert_erase hS₁.1, Finset.insert_erase hS₂.1] at this
    have himg : ∑ T ∈ A.image f, ‖ψ T‖ ^ 2 = ∑ S ∈ A, ‖ψ (f S)‖ ^ 2 :=
      Finset.sum_image fun _ h₁ _ h₂ heq => hinj _ (Finset.mem_coe.mp h₁) _ (Finset.mem_coe.mp h₂) heq
    rw [hlhs, ← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  nlinarith [norm_nonneg (spinUnit x s t ψ), norm_nonneg ψ]

private lemma norm_spinOp_le {V : Type*} [Fintype V] [DecidableEq V]
    (a : Fin 3) (x : V) (ψ : Fock (V × Fin 2)) :
    ‖spinOp a x ψ‖ ≤ ‖ψ‖ := by
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  fin_cases a
  · change ‖spinOp 0 x ψ‖ ≤ ‖ψ‖
    rw [spinOp_zero]
    change ‖(1 / 2 : ℂ) • (spinUnit x 0 1 ψ + spinUnit x 1 0 ψ)‖ ≤ ‖ψ‖
    rw [norm_smul, hhalf]
    have htri := norm_add_le (spinUnit x 0 1 ψ) (spinUnit x 1 0 ψ)
    linarith [norm_spinUnit_le x 0 1 ψ, norm_spinUnit_le x 1 0 ψ]
  · change ‖spinOp 1 x ψ‖ ≤ ‖ψ‖
    rw [spinOp_one]
    change ‖(1 / 2 : ℂ) • ((-Complex.I) • spinUnit x 0 1 ψ + Complex.I • spinUnit x 1 0 ψ)‖ ≤ ‖ψ‖
    rw [norm_smul, hhalf]
    have htri := norm_add_le ((-Complex.I) • spinUnit x 0 1 ψ) (Complex.I • spinUnit x 1 0 ψ)
    rw [norm_smul, norm_smul, norm_neg, Complex.norm_I, one_mul, one_mul] at htri
    linarith [norm_spinUnit_le x 0 1 ψ, norm_spinUnit_le x 1 0 ψ]
  · change ‖spinOp 2 x ψ‖ ≤ ‖ψ‖
    rw [spinOp_two]
    change ‖(1 / 2 : ℂ) • (spinUnit x 0 0 ψ - spinUnit x 1 1 ψ)‖ ≤ ‖ψ‖
    rw [norm_smul, hhalf]
    have htri := norm_sub_le (spinUnit x 0 0 ψ) (spinUnit x 1 1 ψ)
    linarith [norm_spinUnit_le x 0 0 ψ, norm_spinUnit_le x 1 1 ψ]

private lemma spinUnit_adjoint {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (s t : Fin 2) :
    LinearMap.adjoint (spinUnit x s t) = spinUnit x t s := by
  apply adjoint_eq_of_inner
  intro u v
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp_rw [spinUnit_apply_fock]
  let A : Finset (Finset (V × Fin 2)) :=
    Finset.univ.filter fun S => (x, s) ∈ S ∧ (x, 1 - s) ∉ S
  let B : Finset (Finset (V × Fin 2)) :=
    Finset.univ.filter fun T => (x, t) ∈ T ∧ (x, 1 - t) ∉ T
  have hlhs :
      (∑ S : Finset (V × Fin 2),
        ⟪if (x, s) ∈ S ∧ (x, 1 - s) ∉ S then
            (jwSign (x, s) (S.erase (x, s)) : ℂ) * (jwSign (x, t) (S.erase (x, s)) : ℂ) *
              u (insert (x, t) (S.erase (x, s)))
          else 0, v S⟫_ℂ) =
      ∑ S ∈ A,
        (jwSign (x, s) (S.erase (x, s)) : ℂ) * (jwSign (x, t) (S.erase (x, s)) : ℂ) *
          ⟪u (insert (x, t) (S.erase (x, s))), v S⟫_ℂ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs
    · simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
    · simp
  have hrhs :
      (∑ T : Finset (V × Fin 2),
        ⟪u T, if (x, t) ∈ T ∧ (x, 1 - t) ∉ T then
            (jwSign (x, t) (T.erase (x, t)) : ℂ) * (jwSign (x, s) (T.erase (x, t)) : ℂ) *
              v (insert (x, s) (T.erase (x, t)))
          else 0⟫_ℂ) =
      ∑ T ∈ B,
        (jwSign (x, t) (T.erase (x, t)) : ℂ) * (jwSign (x, s) (T.erase (x, t)) : ℂ) *
          ⟪u T, v (insert (x, s) (T.erase (x, t)))⟫_ℂ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs
    · simp only [RCLike.inner_apply]; ring
    · simp
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun S _ => insert (x, t) (S.erase (x, s))) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    refine ⟨Finset.mem_insert_self _ _, ?_⟩
    fin_cases s <;> fin_cases t <;> simp_all [Finset.mem_insert, Finset.mem_erase]
  · intro S₁ hS₁ S₂ hS₂ heq
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
    have hnot1 : (x, t) ∉ S₁.erase (x, s) := by
      fin_cases s <;> fin_cases t <;> simp_all [Finset.mem_erase]
    have hnot2 : (x, t) ∉ S₂.erase (x, s) := by
      fin_cases s <;> fin_cases t <;> simp_all [Finset.mem_erase]
    have herase : S₁.erase (x, s) = S₂.erase (x, s) := by
      have := congrArg (fun T => T.erase (x, t)) heq
      simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
    have := congrArg (insert (x, s)) herase
    rwa [Finset.insert_erase hS₁.1, Finset.insert_erase hS₂.1] at this
  · intro T hT
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    refine ⟨insert (x, s) (T.erase (x, t)), ⟨Finset.mem_insert_self _ _, ?_⟩, ?_⟩
    · fin_cases s <;> fin_cases t <;> simp_all [Finset.mem_insert, Finset.mem_erase]
    · have hnot : (x, s) ∉ T.erase (x, t) := by
        fin_cases s <;> fin_cases t <;> simp_all [Finset.mem_erase]
      rw [Finset.erase_insert hnot, Finset.insert_erase hT.1]
  · intro S hS
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hnot : (x, t) ∉ S.erase (x, s) := by
      fin_cases s <;> fin_cases t <;> simp_all [Finset.mem_erase]
    rw [Finset.erase_insert hnot, Finset.insert_erase hS.1]
    ring

private lemma spinUnit_mul_same {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (a b c d : Fin 2) :
    spinUnit x a b * spinUnit x c d = if b = c then spinUnit x a d else 0 := by
  ext1 ψ; ext S
  change spinUnit x a b (spinUnit x c d ψ) S = _
  rw [spinUnit_apply_fock]
  by_cases ha : (x, a) ∈ S ∧ (x, 1 - a) ∉ S
  · rw [if_pos ha, spinUnit_apply_fock]
    have hnot : (x, b) ∉ S.erase (x, a) := by
      fin_cases a <;> fin_cases b <;> simp_all [Finset.mem_erase]
    have hcond : ((x, c) ∈ insert (x, b) (S.erase (x, a)) ∧
        (x, 1 - c) ∉ insert (x, b) (S.erase (x, a))) ↔ b = c := by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [Finset.mem_insert, Finset.mem_erase]
    by_cases hbc : b = c
    · subst hbc
      rw [if_pos (hcond.mpr rfl), if_pos rfl, spinUnit_apply_fock, if_pos ha,
        Finset.erase_insert hnot]
      have hsq : (jwSign (x, b) (S.erase (x, a)) : ℂ) * (jwSign (x, b) (S.erase (x, a)) : ℂ) = 1 := by
        exact_mod_cast jwSign_sq (x, b) (S.erase (x, a))
      calc (jwSign (x, a) (S.erase (x, a)) : ℂ) * (jwSign (x, b) (S.erase (x, a)) : ℂ) *
            ((jwSign (x, b) (S.erase (x, a)) : ℂ) * (jwSign (x, d) (S.erase (x, a)) : ℂ) *
              ψ (insert (x, d) (S.erase (x, a))))
          = ((jwSign (x, b) (S.erase (x, a)) : ℂ) * (jwSign (x, b) (S.erase (x, a)) : ℂ)) *
              ((jwSign (x, a) (S.erase (x, a)) : ℂ) * (jwSign (x, d) (S.erase (x, a)) : ℂ) *
                ψ (insert (x, d) (S.erase (x, a)))) := by ring
        _ = _ := by rw [hsq, one_mul]
    · rw [if_neg (mt hcond.mp hbc), if_neg hbc]
      simp
  · rw [if_neg ha]
    split_ifs
    · rw [spinUnit_apply_fock, if_neg ha]
    · simp

private lemma spinUnit_comm {V : Type*} [Fintype V] [DecidableEq V]
    {x y : V} (hxy : x ≠ y) (a b c d : Fin 2) :
    spinUnit x a b * spinUnit y c d = spinUnit y c d * spinUnit x a b := by
  ext1 ψ; ext S
  change spinUnit x a b (spinUnit y c d ψ) S = spinUnit y c d (spinUnit x a b ψ) S
  conv_lhs => rw [spinUnit_apply_fock]
  conv_rhs => rw [spinUnit_apply_fock]
  by_cases hx : (x, a) ∈ S ∧ (x, 1 - a) ∉ S <;> by_cases hy : (y, c) ∈ S ∧ (y, 1 - c) ∉ S
  · rw [if_pos hx, if_pos hy]
    conv_lhs => rw [spinUnit_apply_fock]
    conv_rhs => rw [spinUnit_apply_fock]
    have hy1 : (y, c) ∈ insert (x, b) (S.erase (x, a)) ∧
        (y, 1 - c) ∉ insert (x, b) (S.erase (x, a)) := by
      simp [Finset.mem_insert, Finset.mem_erase, hxy.symm, hy.1, hy.2]
    have hx1 : (x, a) ∈ insert (y, d) (S.erase (y, c)) ∧
        (x, 1 - a) ∉ insert (y, d) (S.erase (y, c)) := by
      simp [Finset.mem_insert, Finset.mem_erase, hxy, hx.1, hx.2]
    rw [if_pos hy1, if_pos hx1]
    have hset : insert (y, d) ((insert (x, b) (S.erase (x, a))).erase (y, c)) =
        insert (x, b) ((insert (y, d) (S.erase (y, c))).erase (x, a)) := by
      ext ⟨w, ρ⟩
      simp only [Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq]
      by_cases hwx : w = x <;> by_cases hwy : w = y
      · exact absurd (hwx.symm.trans hwy) hxy
      · subst hwx; simp [hxy]
      · subst hwy; simp [hxy.symm]
      · simp [hwx, hwy]
    have he1 : (insert (x, b) (S.erase (x, a))).erase (y, c) =
        insert (x, b) ((S.erase (y, c)).erase (x, a)) := by
      ext ⟨w, ρ⟩
      simp only [Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq]
      by_cases hwx : w = x <;> by_cases hwy : w = y
      · exact absurd (hwx.symm.trans hwy) hxy
      · subst hwx; simp [hxy]
      · subst hwy; simp [hxy.symm]
      · simp [hwx, hwy]
    have he2 : (insert (y, d) (S.erase (y, c))).erase (x, a) =
        insert (y, d) ((S.erase (x, a)).erase (y, c)) := by
      ext ⟨w, ρ⟩
      simp only [Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq]
      by_cases hwx : w = x <;> by_cases hwy : w = y
      · exact absurd (hwx.symm.trans hwy) hxy
      · subst hwx; simp [hxy]
      · subst hwy; simp [hxy.symm]
      · simp [hwx, hwy]
    have hxa_mem : (x, a) ∈ S.erase (y, c) :=
      Finset.mem_erase.mpr ⟨fun h => hxy (Prod.mk.inj h).1, hx.1⟩
    have hxb_not : (x, b) ∉ (S.erase (y, c)).erase (x, a) := by
      fin_cases a <;> fin_cases b <;> simp_all [Finset.mem_erase]
    have hyc_mem : (y, c) ∈ S.erase (x, a) :=
      Finset.mem_erase.mpr ⟨fun h => hxy.symm (Prod.mk.inj h).1, hy.1⟩
    have hyd_not : (y, d) ∉ (S.erase (x, a)).erase (y, c) := by
      fin_cases c <;> fin_cases d <;> simp_all [Finset.mem_erase]
    rw [hset, he1, he2,
      jwSign_insert hxb_not, jwSign_erase hxa_mem,
      jwSign_insert hxb_not, jwSign_erase hxa_mem,
      jwSign_insert hyd_not, jwSign_erase hyc_mem,
      jwSign_insert hyd_not, jwSign_erase hyc_mem]
    have hs1 : orbSign (x, b) (y, c) = -orbSign (y, c) (x, b) :=
      orbSign_swap fun h => hxy (Prod.mk.inj h).1
    have hs2 : orbSign (x, a) (y, c) = -orbSign (y, c) (x, a) :=
      orbSign_swap fun h => hxy (Prod.mk.inj h).1
    have hs3 : orbSign (x, b) (y, d) = -orbSign (y, d) (x, b) :=
      orbSign_swap fun h => hxy (Prod.mk.inj h).1
    have hs4 : orbSign (x, a) (y, d) = -orbSign (y, d) (x, a) :=
      orbSign_swap fun h => hxy (Prod.mk.inj h).1
    rw [hs1, hs2, hs3, hs4]
    push_cast
    ring
  · rw [if_pos hx, if_neg hy, spinUnit_apply_fock]
    have hy1 : ¬((y, c) ∈ insert (x, b) (S.erase (x, a)) ∧
        (y, 1 - c) ∉ insert (x, b) (S.erase (x, a))) := by
      simp [Finset.mem_insert, Finset.mem_erase, hxy.symm, hy]
    rw [if_neg hy1, mul_zero]
  · rw [if_neg hx, if_pos hy, spinUnit_apply_fock]
    have hx1 : ¬((x, a) ∈ insert (y, d) (S.erase (y, c)) ∧
        (x, 1 - a) ∉ insert (y, d) (S.erase (y, c))) := by
      simp [Finset.mem_insert, Finset.mem_erase, hxy, hx]
    rw [if_neg hx1, mul_zero]
  · rw [if_neg hx, if_neg hy]

private lemma singleOp_eq_spinUnit_add {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    singleOp x = spinUnit x 0 0 + spinUnit x 1 1 := by
  ext1 ψ; ext S
  have hadd : (spinUnit x 0 0 ψ + spinUnit x 1 1 ψ) S =
      spinUnit x 0 0 ψ S + spinUnit x 1 1 ψ S := rfl
  rw [LinearMap.add_apply, hadd, singleOp_apply, spinUnit_apply_fock, spinUnit_apply_fock]
  have hsq0 : (jwSign (x, (0 : Fin 2)) (S.erase (x, (0 : Fin 2))) : ℂ) *
      (jwSign (x, (0 : Fin 2)) (S.erase (x, (0 : Fin 2))) : ℂ) = 1 := by
    exact_mod_cast jwSign_sq (x, (0 : Fin 2)) (S.erase (x, (0 : Fin 2)))
  have hsq1 : (jwSign (x, (1 : Fin 2)) (S.erase (x, (1 : Fin 2))) : ℂ) *
      (jwSign (x, (1 : Fin 2)) (S.erase (x, (1 : Fin 2))) : ℂ) = 1 := by
    exact_mod_cast jwSign_sq (x, (1 : Fin 2)) (S.erase (x, (1 : Fin 2)))
  by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S
  · simp [h0, h1]
  · simp [h0, h1, hsq0, Finset.insert_erase h0]
  · simp [h0, h1, hsq1, Finset.insert_erase h1]
  · simp [h0, h1]

private lemma singletOp_re_inner_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {x y : V} (hxy : x ≠ y) (ψ : Fock (V × Fin 2)) :
    0 ≤ (⟪ψ, singletOp x y ψ⟫_ℂ).re := by
  let T : Module.End ℂ (Fock (V × Fin 2)) :=
    spinUnit x 0 0 * spinUnit y 1 1 - spinUnit x 0 1 * spinUnit y 1 0
  have hadj_mul : ∀ a b c d : Fin 2,
      LinearMap.adjoint (spinUnit x a b * spinUnit y c d) =
        spinUnit x b a * spinUnit y d c := by
    intro a b c d
    apply adjoint_eq_of_inner
    intro u v
    change ⟪spinUnit x a b (spinUnit y c d u), v⟫_ℂ = ⟪u, spinUnit x b a (spinUnit y d c v)⟫_ℂ
    rw [← LinearMap.adjoint_inner_right, spinUnit_adjoint, ← LinearMap.adjoint_inner_right,
      spinUnit_adjoint]
    change ⟪u, (spinUnit y d c * spinUnit x b a) v⟫_ℂ = ⟪u, (spinUnit x b a * spinUnit y d c) v⟫_ℂ
    rw [spinUnit_comm hxy.symm]
  have hadjT : LinearMap.adjoint T =
      spinUnit x 0 0 * spinUnit y 1 1 - spinUnit x 1 0 * spinUnit y 0 1 := by
    apply adjoint_eq_of_inner
    intro u v
    dsimp only [T]
    simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right]
    congr 1
    · rw [← LinearMap.adjoint_inner_right, hadj_mul 0 0 1 1]
    · rw [← LinearMap.adjoint_inner_right, hadj_mul 0 1 1 0]
  have hTT : LinearMap.adjoint T * T = (2 : ℂ) • singletOp x y := by
    rw [hadjT]
    dsimp only [T]
    have hmul : ∀ a b c d e f g h : Fin 2,
        (spinUnit x a b * spinUnit y c d) * (spinUnit x e f * spinUnit y g h) =
        (spinUnit x a b * spinUnit x e f) * (spinUnit y c d * spinUnit y g h) := by
      intro a b c d e f g h
      calc (spinUnit x a b * spinUnit y c d) * (spinUnit x e f * spinUnit y g h)
          = spinUnit x a b * (spinUnit y c d * spinUnit x e f) * spinUnit y g h := by simp [mul_assoc]
        _ = spinUnit x a b * (spinUnit x e f * spinUnit y c d) * spinUnit y g h := by
            rw [spinUnit_comm hxy.symm]
        _ = (spinUnit x a b * spinUnit x e f) * (spinUnit y c d * spinUnit y g h) := by simp [mul_assoc]
    rw [sub_mul, mul_sub, mul_sub, hmul, hmul, hmul, hmul]
    simp only [spinUnit_mul_same, ↓reduceIte]
    unfold singletOp
    change _ = (2 : ℂ) • ((1 / 4 : ℂ) • (singleOp x * singleOp y) - spinDotOp x y)
    rw [singleOp_eq_spinUnit_add x, singleOp_eq_spinUnit_add y, spinDotOp_eq_spinUnits x y]
    rw [add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub]
    module
  have hnorm : ((‖T ψ‖ ^ 2 : ℝ) : ℂ) = (2 : ℂ) * ⟪ψ, singletOp x y ψ⟫_ℂ := by
    rw [← inner_self_fock, ← LinearMap.adjoint_inner_right]
    change ⟪ψ, (LinearMap.adjoint T * T) ψ⟫_ℂ = _
    rw [hTT, LinearMap.smul_apply, inner_smul_right]
  have hre := congrArg Complex.re hnorm
  rw [Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hre
  nlinarith [sq_nonneg ‖T ψ‖]

private def diagOp {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Finset ι → ℝ) :
    Module.End ℂ (Fock ι) where
  toFun ψ := WithLp.toLp 2 fun S => (f S : ℂ) * ψ S
  map_add' ψ χ := by ext S; simp [mul_add]
  map_smul' z ψ := by ext S; simp [mul_left_comm]

private lemma stateExpect_diagOp_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → ℝ) (ψ : Fock ι) :
    stateExpect (diagOp f) (pureState ψ) = ∑ S : Finset ι, basisProb (pureState ψ) S * f S := by
  rw [stateExpect_pureState, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [basisProb_pureState]
  change (⟪ψ S, (f S : ℂ) * ψ S⟫_ℂ).re = ‖ψ S‖ ^ 2 * f S
  have h1 : ⟪ψ S, (f S : ℂ) * ψ S⟫_ℂ = (f S : ℂ) * ⟪ψ S, ψ S⟫_ℂ := by
    rw [RCLike.inner_apply, RCLike.inner_apply]; ring
  rw [h1, complex_inner_self, Complex.re_ofReal_mul, Complex.ofReal_re, mul_comm]

private lemma stateExpect_diagOp_of_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → ℝ) {ρ : Module.End ℂ (Fock ι)} (hS : ρ.IsSymmetric) :
    stateExpect (diagOp f) ρ = ∑ S : Finset ι, basisProb ρ S * f S := by
  rw [spectral_decomp ρ hS, stateExpect_sum_right]
  simp_rw [stateExpect_diagOp_pureState, basisProb_sum_smul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun S _ => by ring

private lemma diagOp_re_inner_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → ℝ) (B : ℝ) (hf : ∀ S, |f S| ≤ B) (v : Fock ι) :
    |(⟪v, diagOp f v⟫_ℂ).re| ≤ B * ‖v‖ ^ 2 := by
  rw [PiLp.inner_apply, Complex.re_sum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  have hpt : ∀ S : Finset ι, (⟪v S, diagOp f v S⟫_ℂ).re = f S * ‖v S‖ ^ 2 := by
    intro S
    change (⟪v S, (f S : ℂ) * v S⟫_ℂ).re = _
    have h1 : ⟪v S, (f S : ℂ) * v S⟫_ℂ = (f S : ℂ) * ⟪v S, v S⟫_ℂ := by
      rw [RCLike.inner_apply, RCLike.inner_apply]; ring
    rw [h1, complex_inner_self, Complex.re_ofReal_mul, Complex.ofReal_re]
  simp_rw [hpt]
  calc |∑ S : Finset ι, f S * ‖v S‖ ^ 2|
      ≤ ∑ S : Finset ι, |f S * ‖v S‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S : Finset ι, B * ‖v S‖ ^ 2 := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v S‖)]
        exact mul_le_mul_of_nonneg_right (hf S) (sq_nonneg _)

private lemma emptyOp_isSymmetric {V : Type*} [Fintype V] [DecidableEq V] (z : V) :
    (emptyOp z).IsSymmetric := by
  intro u v
  simp only [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [emptyOp_apply, emptyOp_apply]
  split_ifs <;> simp

private lemma emptyOp_mul_self {V : Type*} [Fintype V] [DecidableEq V] (z : V) :
    emptyOp z * emptyOp z = emptyOp z := by
  ext1 ψ; ext S
  change emptyOp z (emptyOp z ψ) S = _
  rw [emptyOp_apply, emptyOp_apply]
  split_ifs <;> simp

private lemma sum_emptyOp_eq_of_projected {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : r ≤ Fintype.card V) {v : Fock (V × Fin 2)}
    (hv : v ∈ projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - r)) :
    (∑ z : V, emptyOp z) v = ((r : ℕ) : ℂ) • v := by
  ext S
  have hsmul : ∀ (z : ℂ) (u : Fock (V × Fin 2)), (z • u) S = z * u S := fun _ _ => rfl
  simp only [LinearMap.sum_apply, hsmul, fock_sum_apply, emptyOp_apply]
  by_cases hnd : NoDouble S
  · by_cases hcard : S.card = Fintype.card V - r
    · have hpt : ∀ z : V,
          (if (z, (0 : Fin 2)) ∉ S ∧ (z, (1 : Fin 2)) ∉ S then v S else 0) =
          (1 - ((if (z, (0 : Fin 2)) ∈ S then (1 : ℂ) else 0) +
                (if (z, (1 : Fin 2)) ∈ S then (1 : ℂ) else 0))) * v S := by
        intro z
        have hnz := hnd z
        by_cases h0 : (z, (0 : Fin 2)) ∈ S <;> by_cases h1 : (z, (1 : Fin 2)) ∈ S
        · exact absurd ⟨h0, h1⟩ hnz
        · simp [h0, h1]
        · simp [h0, h1]
        · simp [h0, h1]
      simp_rw [hpt, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, sum_site_occ_eq_card, hcard]
      have hsub : (Fintype.card V : ℂ) - ((Fintype.card V - r : ℕ) : ℂ) = (r : ℂ) := by
        rw [Nat.cast_sub hr]; ring
      rw [hsub]
    · simp [hv.2 S hcard]
  · simp [hv.1 S hnd]

private def fillOp {V : Type*} [Fintype V] [DecidableEq V] (z : V) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  create (z, (0 : Fin 2)) * emptyOp z

private lemma fillOp_apply {V : Type*} [Fintype V] [DecidableEq V] (z : V)
    (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    fillOp z ψ S =
      if (z, (0 : Fin 2)) ∈ S ∧ (z, (1 : Fin 2)) ∉ S then
        (jwSign (z, (0 : Fin 2)) (S.erase (z, (0 : Fin 2))) : ℂ) * ψ (S.erase (z, (0 : Fin 2)))
      else 0 := by
  unfold fillOp
  change create (z, (0 : Fin 2)) (emptyOp z ψ) S = _
  rw [create_apply]
  by_cases h0 : (z, (0 : Fin 2)) ∈ S
  · rw [if_pos h0, emptyOp_apply]
    have h0e : (z, (0 : Fin 2)) ∉ S.erase (z, (0 : Fin 2)) := Finset.notMem_erase _ _
    have h1e : (z, (1 : Fin 2)) ∈ S.erase (z, (0 : Fin 2)) ↔ (z, (1 : Fin 2)) ∈ S := by
      simp [Finset.mem_erase]
    by_cases h1 : (z, (1 : Fin 2)) ∈ S <;> simp [h0, h1, h0e, h1e]
  · simp [h0]

private lemma fillOp_adj_mul_self {V : Type*} [Fintype V] [DecidableEq V] (z : V) :
    LinearMap.adjoint (fillOp z) * fillOp z = emptyOp z := by
  ext1 ψ; ext T
  rw [fock_apply_eq_inner]
  change ⟪EuclideanSpace.single T (1 : ℂ), LinearMap.adjoint (fillOp z) (fillOp z ψ)⟫_ℂ = _
  rw [LinearMap.adjoint_inner_right, PiLp.inner_apply, emptyOp_apply]
  by_cases hT : (z, (0 : Fin 2)) ∉ T ∧ (z, (1 : Fin 2)) ∉ T
  · rw [if_pos hT, Finset.sum_eq_single (insert (z, (0 : Fin 2)) T)]
    · have hmem0 : (z, (0 : Fin 2)) ∈ insert (z, (0 : Fin 2)) T := Finset.mem_insert_self _ _
      have hmem1 : (z, (1 : Fin 2)) ∉ insert (z, (0 : Fin 2)) T := by
        simp [Finset.mem_insert, hT.2]
      have herase : (insert (z, (0 : Fin 2)) T).erase (z, (0 : Fin 2)) = T :=
        Finset.erase_insert hT.1
      rw [fillOp_apply, fillOp_apply, if_pos ⟨hmem0, hmem1⟩, if_pos ⟨hmem0, hmem1⟩,
        herase, fock_single_apply, if_pos rfl, mul_one]
      have hsq : (jwSign (z, (0 : Fin 2)) T : ℂ) * (jwSign (z, (0 : Fin 2)) T : ℂ) = 1 := by
        exact_mod_cast jwSign_sq (z, (0 : Fin 2)) T
      simp only [RCLike.inner_apply, Complex.conj_ofReal]
      calc (jwSign (z, (0 : Fin 2)) T : ℂ) * ψ T * (jwSign (z, (0 : Fin 2)) T : ℂ)
          = ((jwSign (z, (0 : Fin 2)) T : ℂ) * (jwSign (z, (0 : Fin 2)) T : ℂ)) * ψ T := by ring
        _ = ψ T := by rw [hsq, one_mul]
    · intro S _ hSne
      rw [fillOp_apply]
      split_ifs with hS
      · have hne : S.erase (z, (0 : Fin 2)) ≠ T := fun h => hSne (by rw [← h, Finset.insert_erase hS.1])
        simp [fock_single_apply, hne]
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hT]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [fillOp_apply]
    split_ifs with hS
    · have hne : S.erase (z, (0 : Fin 2)) ≠ T := by
        intro heq
        apply hT
        rw [← heq]
        exact ⟨Finset.notMem_erase _ _, fun h => hS.2 (Finset.mem_of_mem_erase h)⟩
      simp [fock_single_apply, hne]
    · simp

private lemma norm_fillOp_sq {V : Type*} [Fintype V] [DecidableEq V] (z : V)
    (v : Fock (V × Fin 2)) :
    ‖fillOp z v‖ ^ 2 = ‖emptyOp z v‖ ^ 2 := by
  have h : ((‖fillOp z v‖ ^ 2 : ℝ) : ℂ) = ((‖emptyOp z v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_self_fock, ← inner_self_fock, ← LinearMap.adjoint_inner_right]
    change ⟪v, (LinearMap.adjoint (fillOp z) * fillOp z) v⟫_ℂ = ⟪emptyOp z v, emptyOp z v⟫_ℂ
    rw [fillOp_adj_mul_self, emptyOp_isSymmetric z v (emptyOp z v)]
    change ⟪v, emptyOp z v⟫_ℂ = ⟪v, (emptyOp z * emptyOp z) v⟫_ℂ
    rw [emptyOp_mul_self]
  exact_mod_cast h

private lemma fillOp_mem_projected {V : Type*} [Fintype V] [DecidableEq V] (z : V)
    {v : Fock (V × Fin 2)} (hv : v ∈ projectedSpace V) :
    fillOp z v ∈ projectedSpace V := by
  intro S hnd
  rw [fillOp_apply]
  split_ifs with hz
  · have hnd' : ¬NoDouble (S.erase (z, (0 : Fin 2))) := by
      intro hno
      apply hnd
      intro w ⟨h0, h1⟩
      have hwz : w ≠ z := fun h => hz.2 (h ▸ h1)
      exact hno w ⟨Finset.mem_erase.mpr ⟨fun h => hwz (Prod.mk.inj h).1, h0⟩,
        Finset.mem_erase.mpr ⟨fun h => hwz (Prod.mk.inj h).1, h1⟩⟩
    rw [hv _ hnd', mul_zero]
  · rfl

private lemma fillOp_mem_sector {V : Type*} [Fintype V] [DecidableEq V] (z : V)
    {r : ℕ} (hr : r + 1 ≤ Fintype.card V) {v : Fock (V × Fin 2)}
    (hv : v ∈ electronSector (V × Fin 2) (Fintype.card V - (r + 1))) :
    fillOp z v ∈ electronSector (V × Fin 2) (Fintype.card V - r) := by
  intro S hcard
  rw [fillOp_apply]
  split_ifs with hz
  · have hcard' : (S.erase (z, (0 : Fin 2))).card ≠ Fintype.card V - (r + 1) := by
      rw [Finset.card_erase_of_mem hz.1]
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨(z, (0 : Fin 2)), hz.1⟩
      omega
    rw [hv _ hcard', mul_zero]
  · rfl

private lemma emptyOp_comm_spinUnit {V : Type*} [Fintype V] [DecidableEq V]
    (z x : V) (s t : Fin 2) :
    emptyOp z * spinUnit x s t = spinUnit x s t * emptyOp z := by
  ext1 ψ; ext S
  change emptyOp z (spinUnit x s t ψ) S = spinUnit x s t (emptyOp z ψ) S
  rw [emptyOp_apply, spinUnit_apply_fock, spinUnit_apply_fock]
  by_cases hzx : z = x
  · subst hzx
    by_cases hs : (z, s) ∈ S ∧ (z, 1 - s) ∉ S
    · have hne1 : ¬((z, (0 : Fin 2)) ∉ S ∧ (z, (1 : Fin 2)) ∉ S) := by
        fin_cases s <;> simp_all
      have hne2 : ¬((z, (0 : Fin 2)) ∉ insert (z, t) (S.erase (z, s)) ∧
          (z, (1 : Fin 2)) ∉ insert (z, t) (S.erase (z, s))) := by
        fin_cases t <;> simp
      rw [if_neg hne1, if_pos hs, emptyOp_apply, if_neg hne2, mul_zero]
    · simp [hs]
  · by_cases hs : (x, s) ∈ S ∧ (x, 1 - s) ∉ S
    · rw [if_pos hs, if_pos hs, emptyOp_apply]
      have hiff : ((z, (0 : Fin 2)) ∉ insert (x, t) (S.erase (x, s)) ∧
          (z, (1 : Fin 2)) ∉ insert (x, t) (S.erase (x, s))) ↔
          ((z, (0 : Fin 2)) ∉ S ∧ (z, (1 : Fin 2)) ∉ S) := by
        simp [Finset.mem_insert, Finset.mem_erase, hzx]
      by_cases hz : (z, (0 : Fin 2)) ∉ S ∧ (z, (1 : Fin 2)) ∉ S
      · rw [if_pos hz, if_pos (hiff.mpr hz)]
      · rw [if_neg hz, if_neg (mt hiff.mp hz), mul_zero]
    · simp [hs]

private lemma spinUnit_comm_fillOp {V : Type*} [Fintype V] [DecidableEq V]
    {z x : V} (hzx : z ≠ x) (s t : Fin 2) :
    spinUnit x s t * fillOp z = fillOp z * spinUnit x s t := by
  ext1 ψ; ext S
  change spinUnit x s t (fillOp z ψ) S = fillOp z (spinUnit x s t ψ) S
  conv_lhs => rw [spinUnit_apply_fock]
  conv_rhs => rw [fillOp_apply]
  by_cases hx : (x, s) ∈ S ∧ (x, 1 - s) ∉ S <;> by_cases hz : (z, (0 : Fin 2)) ∈ S ∧ (z, (1 : Fin 2)) ∉ S
  · rw [if_pos hx, if_pos hz]
    conv_lhs => rw [fillOp_apply]
    conv_rhs => rw [spinUnit_apply_fock]
    have hz1 : (z, (0 : Fin 2)) ∈ insert (x, t) (S.erase (x, s)) ∧
        (z, (1 : Fin 2)) ∉ insert (x, t) (S.erase (x, s)) := by
      simp [Finset.mem_insert, Finset.mem_erase, hzx, hz.1, hz.2]
    have hx1 : (x, s) ∈ S.erase (z, (0 : Fin 2)) ∧ (x, 1 - s) ∉ S.erase (z, (0 : Fin 2)) := by
      simp [Finset.mem_erase, hzx.symm, hx.1, hx.2]
    rw [if_pos hz1, if_pos hx1]
    have hset : (insert (x, t) (S.erase (x, s))).erase (z, (0 : Fin 2)) =
        insert (x, t) ((S.erase (z, (0 : Fin 2))).erase (x, s)) := by
      ext ⟨w, ρ⟩
      simp only [Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq]
      by_cases hwx : w = x <;> by_cases hwz : w = z
      · exact absurd (hwz.symm.trans hwx) hzx
      · subst hwx; simp [hzx.symm]
      · subst hwz; simp [hzx]
      · simp [hwx, hwz]
    have herase : (S.erase (z, (0 : Fin 2))).erase (x, s) =
        (S.erase (x, s)).erase (z, (0 : Fin 2)) := Finset.erase_right_comm
    have hxs_mem : (x, s) ∈ S.erase (z, (0 : Fin 2)) := hx1.1
    have hxt_not : (x, t) ∉ (S.erase (z, (0 : Fin 2))).erase (x, s) := by
      fin_cases s <;> fin_cases t <;> simp_all [Finset.mem_erase]
    have hz0_mem : (z, (0 : Fin 2)) ∈ S.erase (x, s) :=
      Finset.mem_erase.mpr ⟨fun h => hzx (Prod.mk.inj h).1, hz.1⟩
    rw [hset, jwSign_insert hxt_not, jwSign_erase hxs_mem, herase,
      jwSign_erase hz0_mem, jwSign_erase hz0_mem]
    have hs1 : orbSign (x, t) (z, (0 : Fin 2)) = -orbSign (z, (0 : Fin 2)) (x, t) :=
      orbSign_swap fun h => hzx.symm (Prod.mk.inj h).1
    have hs2 : orbSign (x, s) (z, (0 : Fin 2)) = -orbSign (z, (0 : Fin 2)) (x, s) :=
      orbSign_swap fun h => hzx.symm (Prod.mk.inj h).1
    rw [hs1, hs2]
    push_cast
    ring
  · rw [if_pos hx, if_neg hz, fillOp_apply]
    have hz1 : ¬((z, (0 : Fin 2)) ∈ insert (x, t) (S.erase (x, s)) ∧
        (z, (1 : Fin 2)) ∉ insert (x, t) (S.erase (x, s))) := by
      simp [Finset.mem_insert, Finset.mem_erase, hzx, hz]
    rw [if_neg hz1, mul_zero]
  · rw [if_neg hx, if_pos hz, spinUnit_apply_fock]
    have hx1 : ¬((x, s) ∈ S.erase (z, (0 : Fin 2)) ∧ (x, 1 - s) ∉ S.erase (z, (0 : Fin 2))) := by
      simp [Finset.mem_erase, hzx.symm, hx]
    rw [if_neg hx1, mul_zero]
  · rw [if_neg hx, if_neg hz]

private lemma emptyOp_comm_spinOp {V : Type*} [Fintype V] [DecidableEq V]
    (z x : V) (a : Fin 3) :
    emptyOp z * spinOp a x = spinOp a x * emptyOp z := by
  rw [spinOp_eq_sum_spinUnit]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [emptyOp_comm_spinUnit]

private lemma spinOp_comm_fillOp {V : Type*} [Fintype V] [DecidableEq V]
    {z x : V} (hzx : z ≠ x) (a : Fin 3) :
    spinOp a x * fillOp z = fillOp z * spinOp a x := by
  rw [spinOp_eq_sum_spinUnit]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [spinUnit_comm_fillOp hzx]

private lemma emptyOp_comm_spinDotOp {V : Type*} [Fintype V] [DecidableEq V]
    (z u v : V) :
    emptyOp z * spinDotOp u v = spinDotOp u v * emptyOp z := by
  unfold spinDotOp
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, emptyOp_comm_spinOp, mul_assoc, emptyOp_comm_spinOp, ← mul_assoc]

private lemma spinDotOp_comm_fillOp {V : Type*} [Fintype V] [DecidableEq V]
    {z u v : V} (hzu : z ≠ u) (hzv : z ≠ v) :
    spinDotOp u v * fillOp z = fillOp z * spinDotOp u v := by
  unfold spinDotOp
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc, spinOp_comm_fillOp hzv, ← mul_assoc, spinOp_comm_fillOp hzu, mul_assoc]

private lemma singletOp_comm_fillOp {V : Type*} [Fintype V] [DecidableEq V]
    {z x y : V} (hzx : z ≠ x) (hzy : z ≠ y) :
    singletOp x y * fillOp z = fillOp z * singletOp x y := by
  unfold singletOp
  change ((1 / 4 : ℂ) • (singleOp x * singleOp y) - spinDotOp x y) * fillOp z =
    fillOp z * ((1 / 4 : ℂ) • (singleOp x * singleOp y) - spinDotOp x y)
  have hsingle : ∀ w : V, z ≠ w → singleOp w * fillOp z = fillOp z * singleOp w := by
    intro w hzw
    rw [singleOp_eq_spinUnit_add, add_mul, mul_add, spinUnit_comm_fillOp hzw, spinUnit_comm_fillOp hzw]
  rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, spinDotOp_comm_fillOp hzx hzy]
  congr 2
  rw [mul_assoc, hsingle y hzy, ← mul_assoc, hsingle x hzx, mul_assoc]

private lemma emptyOp_mul_singletOp_left {V : Type*} [Fintype V] [DecidableEq V] (x y : V) :
    emptyOp x * singletOp x y = 0 := by
  have hsu : ∀ σ τ : Fin 2, emptyOp x * spinUnit x σ τ = 0 := by
    intro σ τ; ext1 ψ; ext S
    change emptyOp x (spinUnit x σ τ ψ) S = 0
    rw [emptyOp_apply, spinUnit_apply_fock]
    by_cases h : (x, σ) ∈ S ∧ (x, 1 - σ) ∉ S
    · have hne : ¬((x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S) := by
        fin_cases σ <;> simp_all
      simp [hne]
    · simp [h]
  have hsp : ∀ a : Fin 3, emptyOp x * spinOp a x = 0 := by
    intro a
    rw [spinOp_eq_sum_spinUnit]
    simp only [Finset.mul_sum, mul_smul_comm, hsu, smul_zero, Finset.sum_const_zero]
  have hs1 : emptyOp x * singleOp x = 0 := by
    rw [singleOp_eq_spinUnit_add, mul_add, hsu, hsu, add_zero]
  unfold singletOp
  rw [mul_sub, mul_smul_comm, ← mul_assoc, hs1, zero_mul, smul_zero, zero_sub, neg_eq_zero,
    Finset.mul_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← mul_assoc, hsp a, zero_mul]

private lemma emptyOp_mul_singletOp_right {V : Type*} [Fintype V] [DecidableEq V]
    {x y : V} (hxy : x ≠ y) :
    emptyOp y * singletOp x y = 0 := by
  have hcomm : singletOp x y = singletOp y x := by
    unfold singletOp
    have hs : singleOp x * singleOp y = singleOp y * singleOp x := by
      rw [singleOp_eq_spinUnit_add x, singleOp_eq_spinUnit_add y, add_mul, mul_add, mul_add,
        add_mul, mul_add, mul_add]
      rw [spinUnit_comm hxy 0 0 0 0, spinUnit_comm hxy 0 0 1 1,
        spinUnit_comm hxy 1 1 0 0, spinUnit_comm hxy 1 1 1 1]
      abel
    have hd : ∑ a : Fin 3, spinOp a x * spinOp a y = ∑ a : Fin 3, spinOp a y * spinOp a x := by
      change spinDotOp x y = spinDotOp y x
      rw [spinDotOp_eq_spinUnits x y, spinDotOp_eq_spinUnits y x,
        sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub,
        spinUnit_comm hxy 0 0 0 0, spinUnit_comm hxy 0 0 1 1,
        spinUnit_comm hxy 1 1 0 0, spinUnit_comm hxy 1 1 1 1,
        spinUnit_comm hxy 0 1 1 0, spinUnit_comm hxy 1 0 0 1]
      module
    rw [hs, hd]
  rw [hcomm, emptyOp_mul_singletOp_left]

private lemma emptyOp_comm_boxSpinSq {V : Type*} [Fintype V] [DecidableEq V]
    (z : V) (W : Finset V) :
    emptyOp z * boxSpinSq W = boxSpinSq W * emptyOp z := by
  rw [boxSpinSq_eq_sum_spinDotOp]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => emptyOp_comm_spinDotOp z u v

private lemma boxSpinSq_comm_fillOp {V : Type*} [Fintype V] [DecidableEq V]
    {z : V} {W : Finset V} (hz : z ∉ W) :
    boxSpinSq W * fillOp z = fillOp z * boxSpinSq W := by
  rw [boxSpinSq_eq_sum_spinDotOp]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv =>
    spinDotOp_comm_fillOp (fun h => hz (h ▸ hu)) (fun h => hz (h ▸ hv))

private lemma emptyOp_comm_hasHoleOp {V : Type*} [Fintype V] [DecidableEq V]
    (z : V) (W : Finset V) :
    emptyOp z * hasHoleOp W = hasHoleOp W * emptyOp z := by
  ext1 ψ; ext S
  change emptyOp z (hasHoleOp W ψ) S = hasHoleOp W (emptyOp z ψ) S
  rw [emptyOp_apply, hasHoleOp_apply, hasHoleOp_apply, emptyOp_apply]
  split_ifs <;> rfl

private lemma hasHoleOp_comm_fillOp {V : Type*} [Fintype V] [DecidableEq V]
    {z : V} {W : Finset V} (hz : z ∉ W) :
    hasHoleOp W * fillOp z = fillOp z * hasHoleOp W := by
  ext1 ψ; ext S
  change hasHoleOp W (fillOp z ψ) S = fillOp z (hasHoleOp W ψ) S
  rw [hasHoleOp_apply, fillOp_apply, fillOp_apply]
  by_cases hzs : (z, (0 : Fin 2)) ∈ S ∧ (z, (1 : Fin 2)) ∉ S
  · rw [if_pos hzs, if_pos hzs, hasHoleOp_apply]
    have hiff : (∃ x ∈ W, (x, (0 : Fin 2)) ∉ S.erase (z, (0 : Fin 2)) ∧
        (x, (1 : Fin 2)) ∉ S.erase (z, (0 : Fin 2))) ↔
        (∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S) := by
      refine exists_congr fun x => and_congr_right fun hx => ?_
      have hxz : x ≠ z := fun h => hz (h ▸ hx)
      simp [Finset.mem_erase, hxz]
    by_cases hA : ∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S
    · rw [if_pos hA, if_pos (hiff.mpr hA)]
    · rw [if_neg hA, if_neg (mt hiff.mp hA), mul_zero]
  · simp [hzs]

private lemma emptyOp_comm_diagOp {V : Type*} [Fintype V] [DecidableEq V]
    (z : V) (f : Finset (V × Fin 2) → ℝ) :
    emptyOp z * diagOp f = diagOp f * emptyOp z := by
  ext1 ψ; ext S
  change emptyOp z (diagOp f ψ) S = (f S : ℂ) * emptyOp z ψ S
  rw [emptyOp_apply, emptyOp_apply]
  change (if (z, (0 : Fin 2)) ∉ S ∧ (z, (1 : Fin 2)) ∉ S then (f S : ℂ) * ψ S else 0) =
    (f S : ℂ) * (if (z, (0 : Fin 2)) ∉ S ∧ (z, (1 : Fin 2)) ∉ S then ψ S else 0)
  split_ifs <;> simp

private lemma diagOp_comm_fillOp {V : Type*} [Fintype V] [DecidableEq V]
    (z : V) (f : Finset (V × Fin 2) → ℝ)
    (hf : ∀ S, (z, (0 : Fin 2)) ∈ S → (z, (1 : Fin 2)) ∉ S → f S = f (S.erase (z, (0 : Fin 2)))) :
    diagOp f * fillOp z = fillOp z * diagOp f := by
  ext1 ψ; ext S
  change (f S : ℂ) * fillOp z ψ S = fillOp z (diagOp f ψ) S
  rw [fillOp_apply, fillOp_apply]
  split_ifs with hz
  · change (f S : ℂ) * ((jwSign (z, (0 : Fin 2)) (S.erase (z, (0 : Fin 2))) : ℂ) *
      ψ (S.erase (z, (0 : Fin 2)))) =
      (jwSign (z, (0 : Fin 2)) (S.erase (z, (0 : Fin 2))) : ℂ) *
        ((f (S.erase (z, (0 : Fin 2))) : ℂ) * ψ (S.erase (z, (0 : Fin 2))))
    rw [hf S hz.1 hz.2]; ring
  · simp

private lemma hopPair_apply {V : Type*} [Fintype V] [DecidableEq V]
    {x y : V} (hxy : x ≠ y) (σ : Fin 2) (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    ((create (x, σ) * annihilate (y, σ)) ψ) S =
      if (x, σ) ∈ S ∧ (y, σ) ∉ S then
        (jwSign (x, σ) (S.erase (x, σ)) : ℂ) * (jwSign (y, σ) (S.erase (x, σ)) : ℂ) *
          ψ (insert (y, σ) (S.erase (x, σ)))
      else 0 := by
  change create (x, σ) (annihilate (y, σ) ψ) S = _
  rw [create_apply]
  by_cases hx : (x, σ) ∈ S
  · rw [if_pos hx]
    have hmem : (y, σ) ∈ S.erase (x, σ) ↔ (y, σ) ∈ S := by
      simp [Finset.mem_erase, hxy.symm]
    by_cases hy : (y, σ) ∈ S
    · have hy' : (y, σ) ∈ S.erase (x, σ) := hmem.mpr hy
      simp [annihilate, hy, hy']
    · have hy' : (y, σ) ∉ S.erase (x, σ) := mt hmem.mp hy
      have hann : (annihilate (y, σ) ψ) (S.erase (x, σ)) =
          (jwSign (y, σ) (S.erase (x, σ)) : ℂ) * ψ (insert (y, σ) (S.erase (x, σ))) := by
        simp [annihilate, hy']
      rw [if_pos ⟨hx, hy⟩, hann, ← mul_assoc]
  · simp [hx]

private lemma hopPair_comm_fillOp {V : Type*} [Fintype V] [DecidableEq V]
    {x y z : V} (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) (σ : Fin 2) :
    (create (x, σ) * annihilate (y, σ)) * fillOp z =
      fillOp z * (create (x, σ) * annihilate (y, σ)) := by
  ext1 ψ; ext S
  change ((create (x, σ) * annihilate (y, σ)) (fillOp z ψ)) S =
    fillOp z ((create (x, σ) * annihilate (y, σ)) ψ) S
  conv_lhs => rw [hopPair_apply hxy]
  conv_rhs => rw [fillOp_apply]
  by_cases hxyS : (x, σ) ∈ S ∧ (y, σ) ∉ S <;> by_cases hzS : (z, (0 : Fin 2)) ∈ S ∧ (z, (1 : Fin 2)) ∉ S
  · rw [if_pos hxyS, if_pos hzS]
    conv_lhs => rw [fillOp_apply]
    conv_rhs => rw [hopPair_apply hxy]
    have hz1 : (z, (0 : Fin 2)) ∈ insert (y, σ) (S.erase (x, σ)) ∧
        (z, (1 : Fin 2)) ∉ insert (y, σ) (S.erase (x, σ)) := by
      simp [Finset.mem_insert, Finset.mem_erase, hzx, hzy, hzS.1, hzS.2]
    have hxy1 : (x, σ) ∈ S.erase (z, (0 : Fin 2)) ∧ (y, σ) ∉ S.erase (z, (0 : Fin 2)) := by
      simp [Finset.mem_erase, hzx.symm, hzy.symm, hxyS.1, hxyS.2]
    rw [if_pos hz1, if_pos hxy1]
    have hset : (insert (y, σ) (S.erase (x, σ))).erase (z, (0 : Fin 2)) =
        insert (y, σ) ((S.erase (z, (0 : Fin 2))).erase (x, σ)) := by
      ext ⟨w, ρ⟩
      simp only [Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq]
      by_cases hwx : w = x <;> by_cases hwy : w = y <;> by_cases hwz : w = z
      · exact absurd (hwx.symm.trans hwy) hxy
      · exact absurd (hwx.symm.trans hwy) hxy
      · exact absurd (hwz.symm.trans hwx) hzx
      · subst hwx; simp [hxy, hzx.symm]
      · exact absurd (hwz.symm.trans hwy) hzy
      · subst hwy; simp [hxy.symm, hzy.symm]
      · subst hwz; simp [hzx, hzy]
      · simp [hwx, hwy, hwz]
    have herase : (S.erase (z, (0 : Fin 2))).erase (x, σ) =
        (S.erase (x, σ)).erase (z, (0 : Fin 2)) := Finset.erase_right_comm
    have hxs_mem : (x, σ) ∈ S.erase (z, (0 : Fin 2)) := hxy1.1
    have hys_not : (y, σ) ∉ (S.erase (z, (0 : Fin 2))).erase (x, σ) :=
      fun h => hxy1.2 (Finset.mem_of_mem_erase h)
    have hz0_mem : (z, (0 : Fin 2)) ∈ S.erase (x, σ) :=
      Finset.mem_erase.mpr ⟨fun h => hzx (Prod.mk.inj h).1, hzS.1⟩
    rw [hset, jwSign_insert hys_not, jwSign_erase hxs_mem, herase,
      jwSign_erase hz0_mem, jwSign_erase hz0_mem]
    have hs1 : orbSign (y, σ) (z, (0 : Fin 2)) = -orbSign (z, (0 : Fin 2)) (y, σ) :=
      orbSign_swap fun h => hzy.symm (Prod.mk.inj h).1
    have hs2 : orbSign (x, σ) (z, (0 : Fin 2)) = -orbSign (z, (0 : Fin 2)) (x, σ) :=
      orbSign_swap fun h => hzx.symm (Prod.mk.inj h).1
    rw [hs1, hs2]
    push_cast
    ring
  · rw [if_pos hxyS, if_neg hzS, fillOp_apply]
    have hz1 : ¬((z, (0 : Fin 2)) ∈ insert (y, σ) (S.erase (x, σ)) ∧
        (z, (1 : Fin 2)) ∉ insert (y, σ) (S.erase (x, σ))) := by
      simp [Finset.mem_insert, Finset.mem_erase, hzx, hzy, hzS]
    rw [if_neg hz1, mul_zero]
  · rw [if_neg hxyS, if_pos hzS, hopPair_apply hxy]
    have hxy1 : ¬((x, σ) ∈ S.erase (z, (0 : Fin 2)) ∧ (y, σ) ∉ S.erase (z, (0 : Fin 2))) := by
      simp [Finset.mem_erase, hzx.symm, hzy.symm, hxyS]
    rw [if_neg hxy1, mul_zero]
  · rw [if_neg hxyS, if_neg hzS]

private lemma sum_fillOp_hopPair {V : Type*} [Fintype V] [DecidableEq V]
    {x y : V} (hxy : x ≠ y) (σ : Fin 2) {r : ℕ} (hr : r + 1 ≤ Fintype.card V)
    {v : Fock (V × Fin 2)}
    (hv : v ∈ projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - (r + 1))) :
    ∑ z : V, ⟪fillOp z v, (create (x, σ) * annihilate (y, σ)) (fillOp z v)⟫_ℂ =
      (r : ℂ) * ⟪v, (create (x, σ) * annihilate (y, σ)) v⟫_ℂ := by
  set H := create (x, σ) * annihilate (y, σ)
  have hx0 : ⟪fillOp x v, H (fillOp x v)⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun S _ => ?_
    dsimp only [H]
    rw [fillOp_apply, hopPair_apply hxy]
    split_ifs with h1 h2
    · have hσ : σ = 0 := by fin_cases σ <;> simp_all
      rw [fillOp_apply]
      have hnot : (x, (0 : Fin 2)) ∉ insert (y, σ) (S.erase (x, σ)) := by
        rw [hσ]; simp [Finset.mem_insert, Finset.mem_erase, hxy]
      simp [hnot]
    · simp
    · simp
    · simp
  have hy0 : ⟪fillOp y v, H (fillOp y v)⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun S _ => ?_
    dsimp only [H]
    rw [fillOp_apply, hopPair_apply hxy]
    split_ifs with h1 h2
    · have hσ : σ = 1 := by fin_cases σ <;> simp_all
      rw [fillOp_apply]
      have hmem : (y, (1 : Fin 2)) ∈ insert (y, σ) (S.erase (x, σ)) := by
        rw [hσ]; exact Finset.mem_insert_self _ _
      simp [hmem]
    · simp
    · simp
    · simp
  have hempty_x : emptyOp x (H v) = 0 := by
    ext S
    dsimp only [H]
    rw [emptyOp_apply, hopPair_apply hxy]
    split_ifs with h1 h2
    · exfalso; fin_cases σ <;> simp_all
    · rfl
    · rfl
  have hempty_y : emptyOp y (H v) = H v := by
    ext S
    dsimp only [H]
    rw [emptyOp_apply, hopPair_apply hxy]
    split_ifs with h1 h2
    · rfl
    · rfl
    · by_cases hv0 : v (insert (y, σ) (S.erase (x, σ))) = 0
      · simp [hv0]
      · exfalso
        have hnd : NoDouble (insert (y, σ) (S.erase (x, σ))) := by
          by_contra h
          exact hv0 (hv.1 _ h)
        have hnot1 : (y, 1 - σ) ∉ insert (y, σ) (S.erase (x, σ)) := fun hmem =>
          hnd y (by fin_cases σ <;> simp_all [Finset.mem_insert])
        have hnot1S : (y, 1 - σ) ∉ S := fun hmem =>
          hnot1 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun h => hxy.symm (Prod.mk.inj h).1, hmem⟩))
        apply h1
        fin_cases σ <;> simp_all
    · rfl
  have hsum_all : ∑ z : V, ⟪v, emptyOp z (H v)⟫_ℂ = ((r + 1 : ℕ) : ℂ) * ⟪v, H v⟫_ℂ := by
    have h1 : ∀ z : V, ⟪v, emptyOp z (H v)⟫_ℂ = ⟪emptyOp z v, H v⟫_ℂ := fun z =>
      (emptyOp_isSymmetric z v (H v)).symm
    simp_rw [h1, ← sum_inner]
    rw [← LinearMap.sum_apply, sum_emptyOp_eq_of_projected hr hv, inner_smul_left, map_natCast]
  have hdiff : ∀ z : V,
      ⟪fillOp z v, H (fillOp z v)⟫_ℂ + (if z = y then ⟪v, H v⟫_ℂ else 0) =
      ⟪v, emptyOp z (H v)⟫_ℂ := by
    intro z
    by_cases hzx : z = x
    · subst hzx
      rw [hx0, if_neg hxy, hempty_x, inner_zero_right, add_zero]
    · by_cases hzy : z = y
      · subst hzy
        rw [hy0, if_pos rfl, zero_add, hempty_y]
      · rw [if_neg hzy, add_zero]
        have hc : H (fillOp z v) = fillOp z (H v) :=
          congrArg (fun f => f v) (hopPair_comm_fillOp hxy hzx hzy σ)
        rw [hc, ← LinearMap.adjoint_inner_right]
        change ⟪v, (LinearMap.adjoint (fillOp z) * fillOp z) (H v)⟫_ℂ = _
        rw [fillOp_adj_mul_self]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun z _ => hdiff z
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ y), hsum_all] at hsum
  push_cast at hsum
  change ∑ z : V, ⟪fillOp z v, H (fillOp z v)⟫_ℂ = (r : ℂ) * ⟪v, H v⟫_ℂ
  linear_combination hsum

private lemma hoppingOp_proj_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ)
    {r : ℕ} (hr : r ≤ Fintype.card V)
    {v : Fock (V × Fin 2)}
    (hv : v ∈ projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - r)) :
    -((Δ : ℝ) * (r : ℝ) * ‖v‖ ^ 2) ≤ (⟪v, hoppingOp G v⟫_ℂ).re := by
  have hneg : -(⟪v, hoppingOp G v⟫_ℂ).re =
      ∑ x : V, ∑ y : V,
        if G.Adj x y then
          ∑ σ : Fin 2, (⟪annihilate (x, σ) v, annihilate (y, σ) v⟫_ℂ).re
        else 0 := by
    unfold hoppingOp
    simp only [LinearMap.neg_apply, inner_neg_right, Complex.neg_re, neg_neg,
      LinearMap.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · simp only [LinearMap.sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change (⟪v, LinearMap.adjoint (annihilate (x, σ)) (annihilate (y, σ) v)⟫_ℂ).re = _
      rw [LinearMap.adjoint_inner_right]
    · simp
  have hpair : ∀ x y : V, G.Adj x y → ∀ σ : Fin 2,
      ⟪annihilate (x, σ) v, annihilate (y, σ) v⟫_ℂ =
      ⟪annihilate (x, σ) (emptyOp y v), annihilate (y, σ) (emptyOp x v)⟫_ℂ := by
    intro x y hadj σ
    have hxy : x ≠ y := G.ne_of_adj hadj
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hx : (x, σ) ∈ T
    · simp [annihilate, hx]
    · by_cases hy : (y, σ) ∈ T
      · simp [annihilate, hy]
      · by_cases hvx : v (insert (x, σ) T) = 0
        · have he : emptyOp y v (insert (x, σ) T) = 0 := by rw [emptyOp_apply, hvx]; split_ifs <;> rfl
          simp [annihilate, hx, hvx, he]
        · by_cases hvy : v (insert (y, σ) T) = 0
          · have he : emptyOp x v (insert (y, σ) T) = 0 := by rw [emptyOp_apply, hvy]; split_ifs <;> rfl
            simp [annihilate, hy, hvy, he]
          · have hndx : NoDouble (insert (x, σ) T) := by by_contra h; exact hvx (hv.1 _ h)
            have hndy : NoDouble (insert (y, σ) T) := by by_contra h; exact hvy (hv.1 _ h)
            have hx1 : (x, 1 - σ) ∉ T := fun h =>
              hndx x (by fin_cases σ <;> simp_all [Finset.mem_insert])
            have hy1 : (y, 1 - σ) ∉ T := fun h =>
              hndy y (by fin_cases σ <;> simp_all [Finset.mem_insert])
            have hex : emptyOp x v (insert (y, σ) T) = v (insert (y, σ) T) := by
              rw [emptyOp_apply, if_pos]
              fin_cases σ <;> simp_all [Finset.mem_insert, hxy]
            have hey : emptyOp y v (insert (x, σ) T) = v (insert (x, σ) T) := by
              rw [emptyOp_apply, if_pos]
              fin_cases σ <;> simp_all [Finset.mem_insert, hxy.symm]
            simp [annihilate, hx, hy, hex, hey]
  have hsum_spin_le : ∀ (x : V) (u : Fock (V × Fin 2)), u ∈ projectedSpace V →
      ∑ σ : Fin 2, ‖annihilate (x, σ) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    intro x u hu
    rw [Fin.sum_univ_two, norm_annihilate_sq, norm_annihilate_sq, ← Finset.sum_add_distrib,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S
    · have hu0 : u S = 0 := hu S fun hnd => hnd x ⟨h0, h1⟩
      simp [h0, h1, hu0]
    · simp [h0, h1]
    · simp [h0, h1]
    · simp [h0, h1, sq_nonneg]
  have hempty_proj : ∀ y : V, emptyOp y v ∈ projectedSpace V := by
    intro y S hnd
    rw [emptyOp_apply, hv.1 S hnd]
    split_ifs <;> rfl
  have hle1 : -(⟪v, hoppingOp G v⟫_ℂ).re ≤
      ∑ x : V, ∑ y : V, if G.Adj x y then (‖emptyOp y v‖ ^ 2 + ‖emptyOp x v‖ ^ 2) / 2 else 0 := by
    rw [hneg]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    split_ifs with hadj
    · have h1 : ∑ σ : Fin 2, (⟪annihilate (x, σ) v, annihilate (y, σ) v⟫_ℂ).re ≤
          ∑ σ : Fin 2, (‖annihilate (x, σ) (emptyOp y v)‖ ^ 2 +
            ‖annihilate (y, σ) (emptyOp x v)‖ ^ 2) / 2 := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [hpair x y hadj σ]
        have ha := Complex.re_le_norm ⟪annihilate (x, σ) (emptyOp y v), annihilate (y, σ) (emptyOp x v)⟫_ℂ
        have hb : ‖⟪annihilate (x, σ) (emptyOp y v), annihilate (y, σ) (emptyOp x v)⟫_ℂ‖ ≤
            ‖annihilate (x, σ) (emptyOp y v)‖ * ‖annihilate (y, σ) (emptyOp x v)‖ :=
          norm_inner_le_norm _ _
        nlinarith [sq_nonneg (‖annihilate (x, σ) (emptyOp y v)‖ - ‖annihilate (y, σ) (emptyOp x v)‖)]
      have h2 : ∑ σ : Fin 2, (‖annihilate (x, σ) (emptyOp y v)‖ ^ 2 +
            ‖annihilate (y, σ) (emptyOp x v)‖ ^ 2) / 2 =
          ((∑ σ : Fin 2, ‖annihilate (x, σ) (emptyOp y v)‖ ^ 2) +
            (∑ σ : Fin 2, ‖annihilate (y, σ) (emptyOp x v)‖ ^ 2)) / 2 := by
        simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_div]
      linarith [hsum_spin_le x (emptyOp y v) (hempty_proj y),
        hsum_spin_le y (emptyOp x v) (hempty_proj x)]
    · exact le_rfl
  have hsplit :
      (∑ x : V, ∑ y : V, if G.Adj x y then (‖emptyOp y v‖ ^ 2 + ‖emptyOp x v‖ ^ 2) / 2 else 0) =
      ∑ x : V, ∑ y : V, if G.Adj x y then ‖emptyOp x v‖ ^ 2 else 0 := by
    have hhalf : ∀ x y : V,
        (if G.Adj x y then (‖emptyOp y v‖ ^ 2 + ‖emptyOp x v‖ ^ 2) / 2 else 0) =
        (if G.Adj x y then ‖emptyOp y v‖ ^ 2 / 2 else 0) +
        (if G.Adj x y then ‖emptyOp x v‖ ^ 2 / 2 else 0) := by
      intro x y; split_ifs <;> ring
    simp_rw [hhalf, Finset.sum_add_distrib]
    have hswap :
        (∑ x : V, ∑ y : V, if G.Adj x y then ‖emptyOp y v‖ ^ 2 / 2 else 0) =
        ∑ x : V, ∑ y : V, if G.Adj x y then ‖emptyOp x v‖ ^ 2 / 2 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
        if_congr (G.adj_comm x y) rfl rfl
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  have hsum_empty : ∑ x : V, ‖emptyOp x v‖ ^ 2 = (r : ℝ) * ‖v‖ ^ 2 := by
    have hpt : ∀ x : V, ‖emptyOp x v‖ ^ 2 = (⟪v, emptyOp x v⟫_ℂ).re := by
      intro x
      have h : ((‖emptyOp x v‖ ^ 2 : ℝ) : ℂ) = ⟪v, emptyOp x v⟫_ℂ := by
        rw [← inner_self_fock, emptyOp_isSymmetric x v (emptyOp x v)]
        change ⟪v, (emptyOp x * emptyOp x) v⟫_ℂ = _
        rw [emptyOp_mul_self]
      exact congrArg Complex.re h
    simp_rw [hpt, ← Complex.re_sum, ← inner_sum]
    rw [← LinearMap.sum_apply, sum_emptyOp_eq_of_projected hr hv, inner_smul_right,
      inner_self_fock, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hle2 : (∑ x : V, ∑ y : V, if G.Adj x y then ‖emptyOp x v‖ ^ 2 else 0) ≤
      (Δ : ℝ) * (r : ℝ) * ‖v‖ ^ 2 := by
    calc (∑ x : V, ∑ y : V, if G.Adj x y then ‖emptyOp x v‖ ^ 2 else 0)
        = ∑ x : V, ((Finset.univ.filter fun y => G.Adj x y).card : ℝ) * ‖emptyOp x v‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x : V, (Δ : ℝ) * ‖emptyOp x v‖ ^ 2 := by
          refine Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hG x)) (sq_nonneg _)
      _ = (Δ : ℝ) * ∑ x : V, ‖emptyOp x v‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = (Δ : ℝ) * (r : ℝ) * ‖v‖ ^ 2 := by rw [hsum_empty]; ring
  linarith

private def fillStep {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ)
    (ρ : Module.End ℂ (Fock (V × Fin 2))) : Module.End ℂ (Fock (V × Fin 2)) :=
  ((((r + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
    ∑ z : V, fillOp z * ρ * LinearMap.adjoint (fillOp z)

private def fillIter {V : Type*} [Fintype V] [DecidableEq V] (h : ℕ) :
    ℕ → Module.End ℂ (Fock (V × Fin 2)) → Module.End ℂ (Fock (V × Fin 2))
  | 0, ρ => ρ
  | k + 1, ρ => fillIter h k (fillStep (h + k) ρ)

private lemma fillStep_zero {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) :
    fillStep r (0 : Module.End ℂ (Fock (V × Fin 2))) = 0 := by
  unfold fillStep; simp

private lemma fillIter_zero {V : Type*} [Fintype V] [DecidableEq V] (h k : ℕ) :
    fillIter h k (0 : Module.End ℂ (Fock (V × Fin 2))) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [fillIter, fillStep_zero, ih]

private lemma fillStep_sum_smul {V : Type*} [Fintype V] [DecidableEq V] {κ : Type*}
    (r : ℕ) (s : Finset κ) (c : κ → ℝ) (T : κ → Module.End ℂ (Fock (V × Fin 2))) :
    fillStep r (∑ i ∈ s, (c i : ℂ) • T i) = ∑ i ∈ s, (c i : ℂ) • fillStep r (T i) := by
  unfold fillStep
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => smul_comm _ _ _

private lemma fillStep_pureState {V : Type*} [Fintype V] [DecidableEq V]
    (r : ℕ) (v : Fock (V × Fin 2)) :
    fillStep r (pureState v) =
      ((((r + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ z : V, pureState (fillOp z v) := by
  unfold fillStep
  congr 1
  exact Finset.sum_congr rfl fun z _ => mul_pureState_mul_adjoint (fillOp z) v

private lemma fillStep_isPositive {V : Type*} [Fintype V] [DecidableEq V]
    (r : ℕ) {ρ : Module.End ℂ (Fock (V × Fin 2))} (hpos : ρ.IsPositive) :
    (fillStep r ρ).IsPositive := by
  have hc : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hterm : ∀ z : V, (fillOp z * ρ * LinearMap.adjoint (fillOp z)).IsPositive :=
    fun z => conj_isPositive (fillOp z) hpos
  have hSymm : (fillStep r ρ).IsSymmetric := by
    intro u v
    unfold fillStep
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, sum_inner, inner_sum]
    congr 1
    exact Finset.sum_congr rfl fun z _ => (hterm z).1 u v
  refine ⟨hSymm, fun x => ?_⟩
  change 0 ≤ (⟪fillStep r ρ x, x⟫_ℂ).re
  unfold fillStep
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_left, Complex.conj_ofReal,
    sum_inner, Complex.re_ofReal_mul, Complex.re_sum]
  exact mul_nonneg hc (Finset.sum_nonneg fun z _ => isPositive_inner_nonneg (hterm z) x)

private lemma fillStep_range {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : r + 1 ≤ Fintype.card V) {ρ : Module.End ℂ (Fock (V × Fin 2))}
    (hrange : LinearMap.range ρ ≤
      projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - (r + 1))) :
    LinearMap.range (fillStep r ρ) ≤
      projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - r) := by
  rintro _ ⟨w, rfl⟩
  unfold fillStep
  rw [LinearMap.smul_apply, LinearMap.sum_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun z _ => ?_)
  have hmem := hrange ⟨LinearMap.adjoint (fillOp z) w, rfl⟩
  exact ⟨fillOp_mem_projected z hmem.1, fillOp_mem_sector z hr hmem.2⟩

private lemma fillStep_trace {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : r + 1 ≤ Fintype.card V) {ρ : Module.End ℂ (Fock (V × Fin 2))}
    (hpos : ρ.IsPositive)
    (hrange : LinearMap.range ρ ≤
      projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - (r + 1))) :
    LinearMap.trace ℂ (Fock (V × Fin 2)) (fillStep r ρ) =
      LinearMap.trace ℂ (Fock (V × Fin 2)) ρ := by
  have hS := hpos.1
  let hn : Module.finrank ℂ (Fock (V × Fin 2)) = Module.finrank ℂ (Fock (V × Fin 2)) := rfl
  let b := hS.eigenvectorBasis hn
  let μ := hS.eigenvalues hn
  rw [spectral_decomp ρ hS, fillStep_sum_smul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_smul, smul_eq_mul]
  change (μ i : ℂ) * LinearMap.trace ℂ (Fock (V × Fin 2)) (fillStep r (pureState (b i))) =
    (μ i : ℂ) * LinearMap.trace ℂ (Fock (V × Fin 2)) (pureState (b i))
  by_cases hi : μ i = 0
  · simp [hi]
  · have hmem : b i ∈ projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - (r + 1)) := by
      have heig : ρ (b i) = (μ i : ℂ) • b i := apply_eigenvectorBasis_complex hS hn i
      have hμc : (μ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
      have hbi : b i = ρ ((μ i : ℂ)⁻¹ • b i) := by
        rw [map_smul, heig, smul_smul, inv_mul_cancel₀ hμc, one_smul]
      exact hrange ⟨(μ i : ℂ)⁻¹ • b i, hbi.symm⟩
    congr 1
    rw [fillStep_pureState, map_smul, map_sum, smul_eq_mul]
    have htr_z : ∀ z : V, LinearMap.trace ℂ (Fock (V × Fin 2)) (pureState (fillOp z (b i))) =
        ((‖emptyOp z (b i)‖ ^ 2 : ℝ) : ℂ) := by
      intro z
      have h := trace_mul_pureState (1 : Module.End ℂ (Fock (V × Fin 2))) (fillOp z (b i))
      rw [one_mul] at h
      change LinearMap.trace ℂ _ (pureState (fillOp z (b i))) = ⟪fillOp z (b i), fillOp z (b i)⟫_ℂ at h
      rw [h, inner_self_fock, norm_fillOp_sq]
    simp_rw [htr_z]
    have hsum : ∑ z : V, ((‖emptyOp z (b i)‖ ^ 2 : ℝ) : ℂ) = (((r + 1 : ℕ) : ℝ) : ℂ) := by
      have hpt : ∀ z : V, ((‖emptyOp z (b i)‖ ^ 2 : ℝ) : ℂ) = ⟪b i, emptyOp z (b i)⟫_ℂ := by
        intro z
        rw [← inner_self_fock, emptyOp_isSymmetric z (b i) (emptyOp z (b i))]
        change ⟪b i, (emptyOp z * emptyOp z) (b i)⟫_ℂ = _
        rw [emptyOp_mul_self]
      simp_rw [hpt, ← inner_sum]
      rw [← LinearMap.sum_apply, sum_emptyOp_eq_of_projected hr hmem, inner_smul_right,
        inner_self_fock, b.orthonormal.1 i]
      simp
    rw [hsum, ← Complex.ofReal_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)),
      Complex.ofReal_one, trace_pureState (b.orthonormal.1 i)]

private lemma fillStep_tJOp_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ)
    {J : ℝ} (hJ : 0 ≤ J) {r : ℕ} (hr : r + 1 ≤ Fintype.card V)
    {ρ : Module.End ℂ (Fock (V × Fin 2))} (hpos : ρ.IsPositive)
    (hrange : LinearMap.range ρ ≤
      projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - (r + 1))) :
    stateExpect (tJOp G J) (fillStep r ρ) ≤
      stateExpect (tJOp G J) ρ + (Δ : ℝ) * (LinearMap.trace ℂ (Fock (V × Fin 2)) ρ).re := by
  have hpure : ∀ v : Fock (V × Fin 2),
      v ∈ projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - (r + 1)) →
      stateExpect (tJOp G J) (fillStep r (pureState v)) ≤
        stateExpect (tJOp G J) (pureState v) + (Δ : ℝ) * ‖v‖ ^ 2 := by
    intro v hv
    have hproj_id : ∀ u : Fock (V × Fin 2), u ∈ projectedSpace V → projectionOp V u = u := by
      intro u hu; ext S
      change (if NoDouble S then u S else 0) = u S
      by_cases hnd : NoDouble S
      · simp [hnd]
      · simp [hnd, hu S hnd]
    have hproj_symm : (projectionOp V).IsSymmetric := by
      intro u w
      simp only [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun S _ => ?_
      change ⟪if NoDouble S then u S else 0, w S⟫_ℂ = ⟪u S, if NoDouble S then w S else 0⟫_ℂ
      split_ifs <;> simp
    have htJ_pure : ∀ u : Fock (V × Fin 2), u ∈ projectedSpace V →
        stateExpect (tJOp G J) (pureState u) =
          (⟪u, hoppingOp G u⟫_ℂ).re -
            (J / 2) * ∑ x : V, ∑ y : V, if G.Adj x y then (⟪u, singletOp x y u⟫_ℂ).re else 0 := by
      intro u hu
      rw [stateExpect_pureState]
      unfold tJOp
      rw [LinearMap.sub_apply, inner_sub_right, Complex.sub_re]
      congr 1
      · change (⟪u, projectionOp V (hoppingOp G (projectionOp V u))⟫_ℂ).re = _
        rw [← hproj_symm, hproj_id u hu]
      · simp only [LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum,
          Complex.re_ofReal_mul, Complex.re_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
    have hstep_exp : stateExpect (tJOp G J) (fillStep r (pureState v)) =
        ((r + 1 : ℕ) : ℝ)⁻¹ * ∑ z : V, stateExpect (tJOp G J) (pureState (fillOp z v)) := by
      rw [fillStep_pureState]
      unfold stateExpect
      rw [mul_smul_comm, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
      congr 1
      rw [Finset.mul_sum, map_sum, Complex.re_sum]
    have hhop_sum : ∑ z : V, (⟪fillOp z v, hoppingOp G (fillOp z v)⟫_ℂ).re =
        (r : ℝ) * (⟪v, hoppingOp G v⟫_ℂ).re := by
      have h1 : ∀ u : Fock (V × Fin 2), (⟪u, hoppingOp G u⟫_ℂ).re =
          -∑ x : V, ∑ y : V, if G.Adj x y then
            ∑ σ : Fin 2, (⟪u, (create (x, σ) * annihilate (y, σ)) u⟫_ℂ).re else 0 := by
        intro u
        unfold hoppingOp
        simp only [LinearMap.neg_apply, LinearMap.sum_apply, inner_neg_right, Complex.neg_re,
          inner_sum, Complex.re_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        split_ifs
        · simp only [LinearMap.sum_apply, inner_sum, Complex.re_sum]
        · simp
      simp_rw [h1, Finset.sum_neg_distrib]
      rw [mul_neg]
      congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with hadj
      · rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hs := congrArg Complex.re (sum_fillOp_hopPair (G.ne_of_adj hadj) σ hr hv)
        rw [Complex.re_sum, ← Complex.ofReal_natCast, Complex.re_ofReal_mul] at hs
        exact hs
      · simp
    have hexch_sum : ((r + 1 : ℕ) : ℝ) *
        (∑ x : V, ∑ y : V, if G.Adj x y then (⟪v, singletOp x y v⟫_ℂ).re else 0) ≤
        ∑ z : V, ∑ x : V, ∑ y : V,
          if G.Adj x y then (⟪fillOp z v, singletOp x y (fillOp z v)⟫_ℂ).re else 0 := by
      conv_rhs => rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs with hadj
      · have hxy : x ≠ y := G.ne_of_adj hadj
        have hterm : ∀ z : V, (⟪v, emptyOp z (singletOp x y v)⟫_ℂ).re ≤
            (⟪fillOp z v, singletOp x y (fillOp z v)⟫_ℂ).re := by
          intro z
          by_cases hzx : z = x
          · subst hzx
            have h0 : emptyOp z (singletOp z y v) = 0 :=
              congrArg (fun f => f v) (emptyOp_mul_singletOp_left z y)
            rw [h0, inner_zero_right, Complex.zero_re]
            exact singletOp_re_inner_nonneg hxy _
          · by_cases hzy : z = y
            · subst hzy
              have h0 : emptyOp z (singletOp x z v) = 0 :=
                congrArg (fun f => f v) (emptyOp_mul_singletOp_right hxy)
              rw [h0, inner_zero_right, Complex.zero_re]
              exact singletOp_re_inner_nonneg hxy _
            · have hc : singletOp x y (fillOp z v) = fillOp z (singletOp x y v) :=
                congrArg (fun f => f v) (singletOp_comm_fillOp hzx hzy)
              rw [hc, ← LinearMap.adjoint_inner_right]
              change _ ≤ (⟪v, (LinearMap.adjoint (fillOp z) * fillOp z) (singletOp x y v)⟫_ℂ).re
              rw [fillOp_adj_mul_self]
        have hsum_e : ∑ z : V, (⟪v, emptyOp z (singletOp x y v)⟫_ℂ).re =
            ((r + 1 : ℕ) : ℝ) * (⟪v, singletOp x y v⟫_ℂ).re := by
          have h1 : ∀ z : V, (⟪v, emptyOp z (singletOp x y v)⟫_ℂ).re =
              (⟪emptyOp z v, singletOp x y v⟫_ℂ).re := fun z =>
            congrArg Complex.re (emptyOp_isSymmetric z v _).symm
          simp_rw [h1, ← Complex.re_sum, ← sum_inner]
          rw [← LinearMap.sum_apply, sum_emptyOp_eq_of_projected hr hv, inner_smul_left,
            ← Complex.ofReal_natCast, Complex.conj_ofReal, Complex.re_ofReal_mul]
        rw [← hsum_e]
        exact Finset.sum_le_sum fun z _ => hterm z
      · simp
    rw [hstep_exp, htJ_pure v hv.1]
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
    have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := hr1_pos.ne'
    have hsplit_z :
        ∑ z : V, stateExpect (tJOp G J) (pureState (fillOp z v)) =
          (∑ z : V, (⟪fillOp z v, hoppingOp G (fillOp z v)⟫_ℂ).re) -
          (J / 2) * ∑ z : V, ∑ x : V, ∑ y : V,
            if G.Adj x y then (⟪fillOp z v, singletOp x y (fillOp z v)⟫_ℂ).re else 0 := by
      have hpt : ∀ z : V, stateExpect (tJOp G J) (pureState (fillOp z v)) =
          (⟪fillOp z v, hoppingOp G (fillOp z v)⟫_ℂ).re -
          (J / 2) * ∑ x : V, ∑ y : V,
            if G.Adj x y then (⟪fillOp z v, singletOp x y (fillOp z v)⟫_ℂ).re else 0 :=
        fun z => htJ_pure (fillOp z v) (fillOp_mem_projected z hv.1)
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit_z, hhop_sum]
    have hhop_ge := hoppingOp_proj_ge hG hr hv
    have hhop_bound : ((r + 1 : ℕ) : ℝ)⁻¹ * ((r : ℝ) * (⟪v, hoppingOp G v⟫_ℂ).re) ≤
        (⟪v, hoppingOp G v⟫_ℂ).re + (Δ : ℝ) * ‖v‖ ^ 2 := by
      have h1 : ((r + 1 : ℕ) : ℝ)⁻¹ * ((r : ℝ) * (⟪v, hoppingOp G v⟫_ℂ).re) =
          (⟪v, hoppingOp G v⟫_ℂ).re - ((r + 1 : ℕ) : ℝ)⁻¹ * (⟪v, hoppingOp G v⟫_ℂ).re := by
        have hr1_cast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
        calc ((r + 1 : ℕ) : ℝ)⁻¹ * ((r : ℝ) * (⟪v, hoppingOp G v⟫_ℂ).re)
            = (((r + 1 : ℕ) : ℝ)⁻¹ * ((r + 1 : ℕ) : ℝ)) * (⟪v, hoppingOp G v⟫_ℂ).re -
                ((r + 1 : ℕ) : ℝ)⁻¹ * (⟪v, hoppingOp G v⟫_ℂ).re := by rw [hr1_cast]; ring
          _ = (⟪v, hoppingOp G v⟫_ℂ).re - ((r + 1 : ℕ) : ℝ)⁻¹ * (⟪v, hoppingOp G v⟫_ℂ).re := by
              rw [inv_mul_cancel₀ hr1_ne, one_mul]
      have h2 : -((Δ : ℝ) * ‖v‖ ^ 2) ≤ ((r + 1 : ℕ) : ℝ)⁻¹ * (⟪v, hoppingOp G v⟫_ℂ).re := by
        have hm := mul_le_mul_of_nonneg_left hhop_ge (inv_pos.mpr hr1_pos).le
        have hrew : ((r + 1 : ℕ) : ℝ)⁻¹ * -((Δ : ℝ) * ((r + 1 : ℕ) : ℝ) * ‖v‖ ^ 2) =
            -((Δ : ℝ) * ‖v‖ ^ 2) := by
          calc ((r + 1 : ℕ) : ℝ)⁻¹ * -((Δ : ℝ) * ((r + 1 : ℕ) : ℝ) * ‖v‖ ^ 2)
              = -((((r + 1 : ℕ) : ℝ)⁻¹ * ((r + 1 : ℕ) : ℝ)) * ((Δ : ℝ) * ‖v‖ ^ 2)) := by ring
            _ = -((Δ : ℝ) * ‖v‖ ^ 2) := by rw [inv_mul_cancel₀ hr1_ne, one_mul]
        linarith
      linarith
    have hexch_bound : (J / 2) * (∑ x : V, ∑ y : V,
          if G.Adj x y then (⟪v, singletOp x y v⟫_ℂ).re else 0) ≤
        ((r + 1 : ℕ) : ℝ)⁻¹ * ((J / 2) * ∑ z : V, ∑ x : V, ∑ y : V,
          if G.Adj x y then (⟪fillOp z v, singletOp x y (fillOp z v)⟫_ℂ).re else 0) := by
      have h1 := mul_le_mul_of_nonneg_left hexch_sum (by positivity : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ)⁻¹ * (J / 2))
      have hrew : ((r + 1 : ℕ) : ℝ)⁻¹ * (J / 2) *
          (((r + 1 : ℕ) : ℝ) * ∑ x : V, ∑ y : V,
            if G.Adj x y then (⟪v, singletOp x y v⟫_ℂ).re else 0) =
          (J / 2) * ∑ x : V, ∑ y : V,
            if G.Adj x y then (⟪v, singletOp x y v⟫_ℂ).re else 0 := by
        calc ((r + 1 : ℕ) : ℝ)⁻¹ * (J / 2) *
              (((r + 1 : ℕ) : ℝ) * ∑ x : V, ∑ y : V,
                if G.Adj x y then (⟪v, singletOp x y v⟫_ℂ).re else 0)
            = (((r + 1 : ℕ) : ℝ)⁻¹ * ((r + 1 : ℕ) : ℝ)) *
                ((J / 2) * ∑ x : V, ∑ y : V,
                  if G.Adj x y then (⟪v, singletOp x y v⟫_ℂ).re else 0) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hr1_ne, one_mul]
      linarith [show ((r + 1 : ℕ) : ℝ)⁻¹ * (J / 2) *
          (∑ z : V, ∑ x : V, ∑ y : V,
            if G.Adj x y then (⟪fillOp z v, singletOp x y (fillOp z v)⟫_ℂ).re else 0) =
          ((r + 1 : ℕ) : ℝ)⁻¹ * ((J / 2) * ∑ z : V, ∑ x : V, ∑ y : V,
            if G.Adj x y then (⟪fillOp z v, singletOp x y (fillOp z v)⟫_ℂ).re else 0) by ring]
    rw [mul_sub]
    linarith
  have hS := hpos.1
  let hn : Module.finrank ℂ (Fock (V × Fin 2)) = Module.finrank ℂ (Fock (V × Fin 2)) := rfl
  let b := hS.eigenvectorBasis hn
  let μ := hS.eigenvalues hn
  have hμnn : ∀ i, 0 ≤ μ i := eigenvalues_nonneg ρ hpos hS
  have htr_re : (LinearMap.trace ℂ (Fock (V × Fin 2)) ρ).re = ∑ i, μ i := by
    rw [spectral_decomp ρ hS, map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    change ((μ i : ℂ) * LinearMap.trace ℂ (Fock (V × Fin 2)) (pureState (b i))).re = μ i
    rw [trace_pureState (b.orthonormal.1 i), mul_one, Complex.ofReal_re]
  rw [htr_re, spectral_decomp ρ hS, fillStep_sum_smul, stateExpect_sum_right, stateExpect_sum_right,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  change μ i * stateExpect (tJOp G J) (fillStep r (pureState (b i))) ≤
    μ i * stateExpect (tJOp G J) (pureState (b i)) + (Δ : ℝ) * μ i
  rcases eq_or_lt_of_le (hμnn i) with h0 | hi
  · have hμ0 : μ i = 0 := h0.symm
    simp [hμ0]
  · have hmem : b i ∈ projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - (r + 1)) := by
      have heig : ρ (b i) = (μ i : ℂ) • b i := apply_eigenvectorBasis_complex hS hn i
      have hμc : (μ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi.ne'
      have hbi : b i = ρ ((μ i : ℂ)⁻¹ • b i) := by
        rw [map_smul, heig, smul_smul, inv_mul_cancel₀ hμc, one_smul]
      exact hrange ⟨(μ i : ℂ)⁻¹ • b i, hbi.symm⟩
    have hbd := hpure (b i) hmem
    rw [b.orthonormal.1 i, one_pow, mul_one] at hbd
    have hm := mul_le_mul_of_nonneg_left hbd (hμnn i)
    rw [mul_add, mul_comm (μ i) (Δ : ℝ)] at hm
    exact hm

private lemma fillStep_avg_obs_diff {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : r + 1 ≤ Fintype.card V)
    {ρ : Module.End ℂ (Fock (V × Fin 2))} (hpos : ρ.IsPositive)
    (hrange : LinearMap.range ρ ≤
      projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - (r + 1)))
    {κ : Type*} [Fintype κ] (A : κ → Finset V) (a : ℕ)
    (hcover : ∀ z : V, (Finset.univ.filter fun k : κ => z ∈ A k).card ≤ a)
    (O : κ → Module.End ℂ (Fock (V × Fin 2))) (B : ℝ) (hB : 0 ≤ B)
    (hO_bd : ∀ k (v : Fock (V × Fin 2)), |(⟪v, O k v⟫_ℂ).re| ≤ B * ‖v‖ ^ 2)
    (hO_empty : ∀ k (z : V), emptyOp z * O k = O k * emptyOp z)
    (hO_fill : ∀ k (z : V), z ∉ A k → O k * fillOp z = fillOp z * O k) :
    |∑ k : κ, (stateExpect (O k) (fillStep r ρ) - stateExpect (O k) ρ)| ≤
      2 * B * (a : ℝ) * (LinearMap.trace ℂ (Fock (V × Fin 2)) ρ).re := by
  have hpure : ∀ v : Fock (V × Fin 2),
      v ∈ projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - (r + 1)) →
      |∑ k : κ, (stateExpect (O k) (fillStep r (pureState v)) -
          stateExpect (O k) (pureState v))| ≤ 2 * B * (a : ℝ) * ‖v‖ ^ 2 := by
    intro v hv
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
    have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := hr1_pos.ne'
    have hdiff_k : ∀ k : κ,
        stateExpect (O k) (fillStep r (pureState v)) - stateExpect (O k) (pureState v) =
        ((r + 1 : ℕ) : ℝ)⁻¹ * ∑ z ∈ A k,
          ((⟪fillOp z v, O k (fillOp z v)⟫_ℂ).re - (⟪emptyOp z v, O k (emptyOp z v)⟫_ℂ).re) := by
      intro k
      have h1 : stateExpect (O k) (fillStep r (pureState v)) =
          ((r + 1 : ℕ) : ℝ)⁻¹ * ∑ z : V, (⟪fillOp z v, O k (fillOp z v)⟫_ℂ).re := by
        rw [fillStep_pureState]
        unfold stateExpect
        rw [mul_smul_comm, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
        congr 1
        rw [Finset.mul_sum, map_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun z _ => by rw [trace_mul_pureState]
      have he_eq : ∀ z : V, ⟪emptyOp z v, O k (emptyOp z v)⟫_ℂ = ⟪v, emptyOp z (O k v)⟫_ℂ := by
        intro z
        rw [emptyOp_isSymmetric z v _]
        have hc : emptyOp z (O k (emptyOp z v)) = (emptyOp z * emptyOp z) (O k v) := by
          have h : emptyOp z (O k v) = O k (emptyOp z v) :=
            congrArg (fun f => f v) (hO_empty k z)
          change emptyOp z (O k (emptyOp z v)) = emptyOp z (emptyOp z (O k v))
          rw [← h]
        rw [hc, emptyOp_mul_self]
      have h2 : stateExpect (O k) (pureState v) =
          ((r + 1 : ℕ) : ℝ)⁻¹ * ∑ z : V, (⟪emptyOp z v, O k (emptyOp z v)⟫_ℂ).re := by
        have hsum : ∑ z : V, (⟪emptyOp z v, O k (emptyOp z v)⟫_ℂ).re =
            ((r + 1 : ℕ) : ℝ) * (⟪v, O k v⟫_ℂ).re := by
          have hpt : ∀ z : V, (⟪emptyOp z v, O k (emptyOp z v)⟫_ℂ).re =
              (⟪emptyOp z v, O k v⟫_ℂ).re := fun z => by
            rw [he_eq z, emptyOp_isSymmetric z v (O k v)]
          simp_rw [hpt, ← Complex.re_sum, ← sum_inner]
          rw [← LinearMap.sum_apply, sum_emptyOp_eq_of_projected hr hv, inner_smul_left,
            ← Complex.ofReal_natCast, Complex.conj_ofReal, Complex.re_ofReal_mul]
        rw [hsum, stateExpect_pureState, ← mul_assoc, inv_mul_cancel₀ hr1_ne, one_mul]
      rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine (Finset.sum_subset (Finset.subset_univ (A k)) fun z _ hz => ?_).symm
      have hc : O k (fillOp z v) = fillOp z (O k v) :=
        congrArg (fun f => f v) (hO_fill k z hz)
      have hcan : ⟪fillOp z v, O k (fillOp z v)⟫_ℂ = ⟪emptyOp z v, O k (emptyOp z v)⟫_ℂ := by
        rw [hc, ← LinearMap.adjoint_inner_right, he_eq z]
        change ⟪v, (LinearMap.adjoint (fillOp z) * fillOp z) (O k v)⟫_ℂ = _
        rw [fillOp_adj_mul_self]
      rw [hcan, sub_self]
    have hsum_empty : ∑ z : V, ‖emptyOp z v‖ ^ 2 = ((r + 1 : ℕ) : ℝ) * ‖v‖ ^ 2 := by
      have hpt : ∀ z : V, ‖emptyOp z v‖ ^ 2 = (⟪v, emptyOp z v⟫_ℂ).re := by
        intro z
        have h : ((‖emptyOp z v‖ ^ 2 : ℝ) : ℂ) = ⟪v, emptyOp z v⟫_ℂ := by
          rw [← inner_self_fock, emptyOp_isSymmetric z v (emptyOp z v)]
          change ⟪v, (emptyOp z * emptyOp z) v⟫_ℂ = _
          rw [emptyOp_mul_self]
        exact congrArg Complex.re h
      simp_rw [hpt, ← Complex.re_sum, ← inner_sum]
      rw [← LinearMap.sum_apply, sum_emptyOp_eq_of_projected hr hv, inner_smul_right,
        inner_self_fock, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [hdiff_k]
    rw [← Finset.mul_sum, abs_mul, abs_of_pos (inv_pos.mpr hr1_pos)]
    have hbd : |∑ k : κ, ∑ z ∈ A k,
          ((⟪fillOp z v, O k (fillOp z v)⟫_ℂ).re - (⟪emptyOp z v, O k (emptyOp z v)⟫_ℂ).re)| ≤
        2 * B * (a : ℝ) * (((r + 1 : ℕ) : ℝ) * ‖v‖ ^ 2) := by
      calc |∑ k : κ, ∑ z ∈ A k,
              ((⟪fillOp z v, O k (fillOp z v)⟫_ℂ).re - (⟪emptyOp z v, O k (emptyOp z v)⟫_ℂ).re)|
          ≤ ∑ k : κ, ∑ z ∈ A k,
              |(⟪fillOp z v, O k (fillOp z v)⟫_ℂ).re - (⟪emptyOp z v, O k (emptyOp z v)⟫_ℂ).re| := by
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ k : κ, ∑ z ∈ A k, (2 * B * ‖emptyOp z v‖ ^ 2) := by
            refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun z _ => ?_
            have h1 := hO_bd k (fillOp z v)
            have h2 := hO_bd k (emptyOp z v)
            rw [norm_fillOp_sq] at h1
            have htri := abs_sub (⟪fillOp z v, O k (fillOp z v)⟫_ℂ).re
              (⟪emptyOp z v, O k (emptyOp z v)⟫_ℂ).re
            linarith [show 2 * B * ‖emptyOp z v‖ ^ 2 =
              B * ‖emptyOp z v‖ ^ 2 + B * ‖emptyOp z v‖ ^ 2 by ring]
        _ = ∑ k : κ, ∑ z : V, if z ∈ A k then 2 * B * ‖emptyOp z v‖ ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_filter]
            congr 1; ext z; simp
        _ = ∑ z : V, ∑ k : κ, if z ∈ A k then 2 * B * ‖emptyOp z v‖ ^ 2 else 0 := Finset.sum_comm
        _ = ∑ z : V, ((Finset.univ.filter fun k : κ => z ∈ A k).card : ℝ) *
              (2 * B * ‖emptyOp z v‖ ^ 2) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z : V, (a : ℝ) * (2 * B * ‖emptyOp z v‖ ^ 2) := by
            refine Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcover z)) (by positivity)
        _ = 2 * B * (a : ℝ) * ∑ z : V, ‖emptyOp z v‖ ^ 2 := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            ring
        _ = 2 * B * (a : ℝ) * (((r + 1 : ℕ) : ℝ) * ‖v‖ ^ 2) := by rw [hsum_empty]
    have hmul := mul_le_mul_of_nonneg_left hbd (inv_pos.mpr hr1_pos).le
    have hrew : ((r + 1 : ℕ) : ℝ)⁻¹ * (2 * B * (a : ℝ) * (((r + 1 : ℕ) : ℝ) * ‖v‖ ^ 2)) =
        2 * B * (a : ℝ) * ‖v‖ ^ 2 := by
      calc ((r + 1 : ℕ) : ℝ)⁻¹ * (2 * B * (a : ℝ) * (((r + 1 : ℕ) : ℝ) * ‖v‖ ^ 2))
          = (((r + 1 : ℕ) : ℝ)⁻¹ * ((r + 1 : ℕ) : ℝ)) * (2 * B * (a : ℝ) * ‖v‖ ^ 2) := by ring
        _ = 2 * B * (a : ℝ) * ‖v‖ ^ 2 := by rw [inv_mul_cancel₀ hr1_ne, one_mul]
    linarith
  have hS := hpos.1
  let hn : Module.finrank ℂ (Fock (V × Fin 2)) = Module.finrank ℂ (Fock (V × Fin 2)) := rfl
  let b := hS.eigenvectorBasis hn
  let μ := hS.eigenvalues hn
  have hμnn : ∀ i, 0 ≤ μ i := eigenvalues_nonneg ρ hpos hS
  have htr_re : (LinearMap.trace ℂ (Fock (V × Fin 2)) ρ).re = ∑ i, μ i := by
    rw [spectral_decomp ρ hS, map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    change ((μ i : ℂ) * LinearMap.trace ℂ (Fock (V × Fin 2)) (pureState (b i))).re = μ i
    rw [trace_pureState (b.orthonormal.1 i), mul_one, Complex.ofReal_re]
  rw [htr_re, spectral_decomp ρ hS, fillStep_sum_smul, Finset.mul_sum]
  have hrew : ∑ k : κ, (stateExpect (O k) (∑ i, (μ i : ℂ) • fillStep r (pureState (b i))) -
      stateExpect (O k) (∑ i, (μ i : ℂ) • pureState (b i))) =
      ∑ i, μ i * ∑ k : κ, (stateExpect (O k) (fillStep r (pureState (b i))) -
        stateExpect (O k) (pureState (b i))) := by
    simp_rw [stateExpect_sum_right, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
  change |∑ k : κ, (stateExpect (O k) (∑ i, (μ i : ℂ) • fillStep r (pureState (b i))) -
      stateExpect (O k) (∑ i, (μ i : ℂ) • pureState (b i)))| ≤ ∑ i, 2 * B * (a : ℝ) * μ i
  rw [hrew]
  calc |∑ i, μ i * ∑ k : κ, (stateExpect (O k) (fillStep r (pureState (b i))) -
            stateExpect (O k) (pureState (b i)))|
      ≤ ∑ i, |μ i * ∑ k : κ, (stateExpect (O k) (fillStep r (pureState (b i))) -
            stateExpect (O k) (pureState (b i)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 2 * B * (a : ℝ) * μ i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hμnn i)]
        rcases eq_or_lt_of_le (hμnn i) with h0 | hi
        · have hμ0 : μ i = 0 := h0.symm
          simp [hμ0]
        · have hmem : b i ∈ projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - (r + 1)) := by
            have heig : ρ (b i) = (μ i : ℂ) • b i := apply_eigenvectorBasis_complex hS hn i
            have hμc : (μ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi.ne'
            have hbi : b i = ρ ((μ i : ℂ)⁻¹ • b i) := by
              rw [map_smul, heig, smul_smul, inv_mul_cancel₀ hμc, one_smul]
            exact hrange ⟨(μ i : ℂ)⁻¹ • b i, hbi.symm⟩
          have hbd := hpure (b i) hmem
          rw [b.orthonormal.1 i, one_pow, mul_one] at hbd
          exact (mul_le_mul_of_nonneg_left hbd (hμnn i)).trans
            (mul_comm (μ i) (2 * B * (a : ℝ))).le

private lemma fillIter_props {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ)
    {J : ℝ} (hJ : 0 ≤ J) (h : ℕ) :
    ∀ (k : ℕ), h + k ≤ Fintype.card V →
    ∀ {ρ : Module.End ℂ (Fock (V × Fin 2))}, ρ.IsPositive →
      LinearMap.range ρ ≤ projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - (h + k)) →
      (fillIter h k ρ).IsPositive ∧
      LinearMap.trace ℂ (Fock (V × Fin 2)) (fillIter h k ρ) =
        LinearMap.trace ℂ (Fock (V × Fin 2)) ρ ∧
      LinearMap.range (fillIter h k ρ) ≤
        projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - h) ∧
      stateExpect (tJOp G J) (fillIter h k ρ) ≤
        stateExpect (tJOp G J) ρ + (Δ : ℝ) * (k : ℝ) * (LinearMap.trace ℂ (Fock (V × Fin 2)) ρ).re ∧
      (∀ {κ : Type} [Fintype κ] (A : κ → Finset V) (a : ℕ)
          (_hcover : ∀ z : V, (Finset.univ.filter fun i : κ => z ∈ A i).card ≤ a)
          (O : κ → Module.End ℂ (Fock (V × Fin 2))) (B : ℝ) (_hB : 0 ≤ B)
          (_hO_bd : ∀ i (v : Fock (V × Fin 2)), |(⟪v, O i v⟫_ℂ).re| ≤ B * ‖v‖ ^ 2)
          (_hO_empty : ∀ i (z : V), emptyOp z * O i = O i * emptyOp z)
          (_hO_fill : ∀ i (z : V), z ∉ A i → O i * fillOp z = fillOp z * O i),
          |∑ i : κ, (stateExpect (O i) (fillIter h k ρ) - stateExpect (O i) ρ)| ≤
            2 * B * (a : ℝ) * (k : ℝ) * (LinearMap.trace ℂ (Fock (V × Fin 2)) ρ).re) := by
  intro k
  induction k with
  | zero =>
    intro _ ρ hpos hrange
    dsimp only [fillIter]
    refine ⟨hpos, rfl, by simpa using hrange, by simp, ?_⟩
    intro κ _ A a _ O B _ _ _ _
    simp
  | succ k ih =>
    intro hle ρ hpos hrange
    have hr : h + k + 1 ≤ Fintype.card V := by omega
    have hle' : h + k ≤ Fintype.card V := by omega
    have hrange' : LinearMap.range ρ ≤
        projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - (h + k + 1)) := hrange
    have hstep_pos := fillStep_isPositive (h + k) hpos
    have hstep_tr := fillStep_trace hr hpos hrange'
    have hstep_rng := fillStep_range hr hrange'
    have hstep_en := fillStep_tJOp_le hG hJ hr hpos hrange'
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih hle' hstep_pos hstep_rng
    refine ⟨h1, h2.trans hstep_tr, h3, ?_, ?_⟩
    · rw [hstep_tr] at h4
      have hexp : (Δ : ℝ) * ((k + 1 : ℕ) : ℝ) * (LinearMap.trace ℂ (Fock (V × Fin 2)) ρ).re =
          (Δ : ℝ) * (k : ℝ) * (LinearMap.trace ℂ (Fock (V × Fin 2)) ρ).re +
          (Δ : ℝ) * (LinearMap.trace ℂ (Fock (V × Fin 2)) ρ).re := by push_cast; ring
      change stateExpect (tJOp G J) (fillIter h k (fillStep (h + k) ρ)) ≤ _
      linarith
    · intro κ _ A a hcover O B hB hO_bd hO_empty hO_fill
      have h5' := h5 A a hcover O B hB hO_bd hO_empty hO_fill
      rw [hstep_tr] at h5'
      have hstep_obs := fillStep_avg_obs_diff hr hpos hrange' A a hcover O B hB hO_bd hO_empty hO_fill
      have hsplit : ∑ i : κ, (stateExpect (O i) (fillIter h (k + 1) ρ) - stateExpect (O i) ρ) =
          (∑ i : κ, (stateExpect (O i) (fillIter h k (fillStep (h + k) ρ)) -
            stateExpect (O i) (fillStep (h + k) ρ))) +
          (∑ i : κ, (stateExpect (O i) (fillStep (h + k) ρ) - stateExpect (O i) ρ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by dsimp only [fillIter]; ring
      rw [hsplit]
      have htri := abs_add_le
        (∑ i : κ, (stateExpect (O i) (fillIter h k (fillStep (h + k) ρ)) -
          stateExpect (O i) (fillStep (h + k) ρ)))
        (∑ i : κ, (stateExpect (O i) (fillStep (h + k) ρ) - stateExpect (O i) ρ))
      have hexp : 2 * B * (a : ℝ) * ((k + 1 : ℕ) : ℝ) * (LinearMap.trace ℂ (Fock (V × Fin 2)) ρ).re =
          2 * B * (a : ℝ) * (k : ℝ) * (LinearMap.trace ℂ (Fock (V × Fin 2)) ρ).re +
          2 * B * (a : ℝ) * (LinearMap.trace ℂ (Fock (V × Fin 2)) ρ).re := by push_cast; ring
      linarith

private lemma spinDotOp_re_inner_le {V : Type*} [Fintype V] [DecidableEq V]
    (u v : V) (ψ : Fock (V × Fin 2)) :
    |(⟪ψ, spinDotOp u v ψ⟫_ℂ).re| ≤ 3 * ‖ψ‖ ^ 2 := by
  unfold spinDotOp
  simp only [LinearMap.sum_apply, inner_sum, Complex.re_sum]
  calc |∑ a : Fin 3, (⟪ψ, (spinOp a u * spinOp a v) ψ⟫_ℂ).re|
      ≤ ∑ a : Fin 3, |(⟪ψ, (spinOp a u * spinOp a v) ψ⟫_ℂ).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin 3, ‖ψ‖ ^ 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        have h1 := Complex.abs_re_le_norm ⟪ψ, spinOp a u (spinOp a v ψ)⟫_ℂ
        have h2 : ‖⟪ψ, spinOp a u (spinOp a v ψ)⟫_ℂ‖ ≤ ‖ψ‖ * ‖spinOp a u (spinOp a v ψ)‖ :=
          norm_inner_le_norm _ _
        have h3 := (norm_spinOp_le a u (spinOp a v ψ)).trans (norm_spinOp_le a v ψ)
        have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg ψ)
        rw [Module.End.mul_apply]
        nlinarith [sq ‖ψ‖]
    _ = 3 * ‖ψ‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

private lemma hasHoleOp_re_inner_le {V : Type*} [Fintype V] [DecidableEq V]
    (W : Finset V) (ψ : Fock (V × Fin 2)) :
    |(⟪ψ, hasHoleOp W ψ⟫_ℂ).re| ≤ 1 * ‖ψ‖ ^ 2 := by
  rw [PiLp.inner_apply, Complex.re_sum, EuclideanSpace.norm_sq_eq, one_mul]
  have hpt : ∀ S : Finset (V × Fin 2),
      (⟪ψ S, hasHoleOp W ψ S⟫_ℂ).re =
        if ∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then ‖ψ S‖ ^ 2 else 0 := by
    intro S
    rw [hasHoleOp_apply]
    split_ifs
    · rw [complex_inner_self, Complex.ofReal_re]
    · simp
  simp_rw [hpt]
  have hnn : 0 ≤ ∑ S : Finset (V × Fin 2),
      if ∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then ‖ψ S‖ ^ 2 else 0 :=
    Finset.sum_nonneg fun S _ => by split_ifs <;> positivity
  rw [abs_of_nonneg hnn]
  refine Finset.sum_le_sum fun S _ => by split_ifs <;> simp [sq_nonneg]

private lemma hasHoleOp_mul_boxSpinSq_re_inner_le {V : Type*} [Fintype V] [DecidableEq V]
    (W : Finset V) (ψ : Fock (V × Fin 2)) :
    |(⟪ψ, (hasHoleOp W * boxSpinSq W) ψ⟫_ℂ).re| ≤ 3 * (W.card : ℝ) ^ 2 * ‖ψ‖ ^ 2 := by
  have hnorm_hole : ∀ φ : Fock (V × Fin 2), ‖hasHoleOp W φ‖ ≤ ‖φ‖ := by
    intro φ
    have hsq : ‖hasHoleOp W φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun S _ => ?_
      rw [hasHoleOp_apply]
      split_ifs <;> simp [sq_nonneg]
    nlinarith [norm_nonneg (hasHoleOp W φ), norm_nonneg φ]
  have hnorm_comp : ∀ (a : Fin 3) (φ : Fock (V × Fin 2)),
      ‖boxSpinComp W a φ‖ ≤ (W.card : ℝ) * ‖φ‖ := by
    intro a φ
    unfold boxSpinComp
    rw [LinearMap.sum_apply]
    calc ‖∑ x ∈ W, spinOp a x φ‖
        ≤ ∑ x ∈ W, ‖spinOp a x φ‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ W, ‖φ‖ := Finset.sum_le_sum fun x _ => norm_spinOp_le a x φ
      _ = (W.card : ℝ) * ‖φ‖ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hnorm_sq : ‖boxSpinSq W ψ‖ ≤ 3 * (W.card : ℝ) ^ 2 * ‖ψ‖ := by
    unfold boxSpinSq
    rw [LinearMap.sum_apply]
    calc ‖∑ a : Fin 3, boxSpinComp W a (boxSpinComp W a ψ)‖
        ≤ ∑ a : Fin 3, ‖boxSpinComp W a (boxSpinComp W a ψ)‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin 3, (W.card : ℝ) ^ 2 * ‖ψ‖ := by
          refine Finset.sum_le_sum fun a _ => ?_
          have h1 := hnorm_comp a (boxSpinComp W a ψ)
          have h2 := mul_le_mul_of_nonneg_left (hnorm_comp a ψ) (Nat.cast_nonneg W.card)
          nlinarith [sq (W.card : ℝ)]
      _ = 3 * (W.card : ℝ) ^ 2 * ‖ψ‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h1 := Complex.abs_re_le_norm ⟪ψ, hasHoleOp W (boxSpinSq W ψ)⟫_ℂ
  have h2 : ‖⟪ψ, hasHoleOp W (boxSpinSq W ψ)⟫_ℂ‖ ≤ ‖ψ‖ * ‖hasHoleOp W (boxSpinSq W ψ)‖ :=
    norm_inner_le_norm _ _
  have h3 := (hnorm_hole (boxSpinSq W ψ)).trans hnorm_sq
  have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg ψ)
  rw [Module.End.mul_apply]
  nlinarith [sq ‖ψ‖]

private lemma fill_ensemble_to_tJ (d : Dim) (L : ℕ) [NeZero L]
    {g : TJConf (Site d.toNat L) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hG : DegLe (torusGraph d.toNat L) (2 * d.toNat))
    {U : ℝ} (hU : 0 < U) {h : ℕ} (hh : h ≤ torusSites d L) {err : ℝ}
    {ψ : Fock (Site d.toNat L × Fin 2)} {X : TagConf (Site d.toNat L) → ℂ}
    (hX : IsPull g (torusGraph d.toNat L) (2 * d.toNat) U h err ψ X)
    (hEn : ∑ T, qf (tjMat (stdSign (Site d.toNat L)) (torusGraph d.toNat L) (4 / U)) (ens g X T) +
        ((2 * d.toNat : ℕ) : ℝ) * ∑ c, (doublons c.2 : ℝ) * ‖X c‖ ^ 2 ≤
        eTJ (torusGraph d.toNat L) (4 / U) h + err) :
    let ρens : Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
      ∑ T : Conf (Site d.toNat L), pureState (ungauge g (ens g X T))
    let M : ℝ := ∑ c, (doublons c.2 : ℝ) * ‖X c‖ ^ 2
    let N : ℝ := (torusSites d L : ℝ)
    ∃ (ρ' : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
      ρ'.IsPositive ∧
      LinearMap.trace ℂ (Fock (Site d.toNat L × Fin 2)) ρ' = 1 ∧
      LinearMap.range ρ' ≤ projectedSpace (Site d.toNat L) ⊓
        electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) ∧
      stateExpect (tJOp (torusGraph d.toNat L) (exchangeJ U)) ρ' ≤
        eTJ (torusGraph d.toNat L) (4 / U) h + err ∧
      (∀ y : Site d.toNat L, |avgSpinDot ρens y - avgSpinDot ρ' y| ≤ 16 * M / N) ∧
      (∀ (R ℓ : ℝ) (hR : 0 < R) (hℓ : 0 < ℓ),
        let Wcard := ((windowBox d L R ℓ 0).card : ℝ)
        |avgEventASpinNorm d L R ℓ ρens - avgEventASpinNorm d L R ℓ ρ'| ≤
          32 * Wcard * M / N ∧
        |avgEventAProb d L R ℓ ρens - avgEventAProb d L R ℓ ρ'| ≤
          4 * Wcard * M / N ∧
        ∀ (F : BoundedContinuousFunction (PointConfig d.toNat ℓ) ℝ),
          |avgHoleInt d L R ℓ hR F ρens - avgHoleInt d L R ℓ hR F ρ'| ≤
            4 * ‖F‖ * Wcard * M / N) := by
  have _ := hh
  intro ρens M N
  set G := torusGraph d.toNat L
  have hJ : 0 ≤ exchangeJ U := by unfold exchangeJ; positivity
  have hgsq : ∀ η, g η * g η = 1 := hg.toIsVacancyGauge.1
  have hcardV : Fintype.card (Site d.toNat L) = torusSites d L := card_site d L
  have hNpos : 0 < N := torusSites_pos d L
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun c _ => by positivity
  let ρT : Conf (Site d.toNat L) → Module.End ℂ (Fock (Site d.toNat L × Fin 2)) := fun T =>
    pureState (ungauge g (ens g X T))
  let ρT' : Conf (Site d.toNat L) → Module.End ℂ (Fock (Site d.toNat L × Fin 2)) := fun T =>
    fillIter h T.card (ρT T)
  let ρ' : Module.End ℂ (Fock (Site d.toNat L × Fin 2)) := ∑ T, ρT' T
  have htrT : ∀ T, LinearMap.trace ℂ (Fock (Site d.toNat L × Fin 2)) (ρT T) =
      ((nsq (ens g X T) : ℝ) : ℂ) := by
    intro T
    have h1 := trace_mul_pureState (1 : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
      (ungauge g (ens g X T))
    rw [one_mul] at h1
    change LinearMap.trace ℂ _ (ρT T) = ⟪ungauge g (ens g X T), ungauge g (ens g X T)⟫_ℂ at h1
    rw [h1, inner_self_fock, norm_sq_ungauge hgsq]
  have hT_props : ∀ T : Conf (Site d.toNat L),
      (ρT' T).IsPositive ∧
      LinearMap.trace ℂ (Fock (Site d.toNat L × Fin 2)) (ρT' T) = ((nsq (ens g X T) : ℝ) : ℂ) ∧
      LinearMap.range (ρT' T) ≤
        projectedSpace (Site d.toNat L) ⊓
          electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) ∧
      stateExpect (tJOp G (exchangeJ U)) (ρT' T) ≤
        qf (tjMat (stdSign (Site d.toNat L)) G (4 / U)) (ens g X T) +
          ((2 * d.toNat : ℕ) : ℝ) * (T.card : ℝ) * nsq (ens g X T) ∧
      (∀ (A : Site d.toNat L → Finset (Site d.toNat L)) (a : ℕ),
          (∀ z : Site d.toNat L, (Finset.univ.filter fun x => z ∈ A x).card ≤ a) →
          ∀ (O : Site d.toNat L → Module.End ℂ (Fock (Site d.toNat L × Fin 2))) (B : ℝ),
          0 ≤ B →
          (∀ x v, |(⟪v, O x v⟫_ℂ).re| ≤ B * ‖v‖ ^ 2) →
          (∀ x z, emptyOp z * O x = O x * emptyOp z) →
          (∀ x z, z ∉ A x → O x * fillOp z = fillOp z * O x) →
          |∑ x : Site d.toNat L, (stateExpect (O x) (ρT' T) - stateExpect (O x) (ρT T))| ≤
            2 * B * (a : ℝ) * (T.card : ℝ) * nsq (ens g X T)) := by
    intro T
    by_cases h0 : ens g X T = 0
    · have hu0 : ungauge g (ens g X T) = 0 := by unfold ungauge; simp [h0]
      have hp0 : ρT T = 0 := by
        ext1 v; change ⟪ungauge g (ens g X T), v⟫_ℂ • ungauge g (ens g X T) = 0; simp [hu0]
      have hf0 : ρT' T = 0 := by dsimp only [ρT']; rw [hp0, fillIter_zero]
      have hnsq0 : nsq (ens g X T) = 0 := by simp [h0, nsq]
      have hqf0 : qf (tjMat (stdSign (Site d.toNat L)) G (4 / U)) (ens g X T) = 0 := by
        have hst := stateExpect_tJOp_ungauge hg (4 / U) (ens g X T)
        change stateExpect (tJOp G (4 / U)) (ρT T) = _ at hst
        rw [← hst, hp0]; unfold stateExpect; simp
      refine ⟨by rw [hf0]; exact isPositive_zero, by simp [hf0, hnsq0],
        by rw [hf0, LinearMap.range_zero]; exact bot_le, ?_, ?_⟩
      · simp [hf0, hqf0, hnsq0, stateExpect]
      · intro A a _ O B _ _ _ _
        simp [hf0, hp0, hnsq0, stateExpect]
    · obtain ⟨η, hη⟩ := Function.ne_iff.mp h0
      have hTcard : h + T.card ≤ Fintype.card (Site d.toNat L) := by
        have hEq : (holes η).card = h + T.card := by
          by_contra hne; exact hη (hX.supp T η hne)
        rw [← hEq]
        exact Finset.card_le_univ _
      have hrng : LinearMap.range (ρT T) ≤
          projectedSpace (Site d.toNat L) ⊓
            electronSector (Site d.toNat L × Fin 2) (Fintype.card (Site d.toNat L) - (h + T.card)) := by
        rintro _ ⟨v, rfl⟩
        exact Submodule.smul_mem _ _ ⟨ungauge_mem_projected g _,
          ungauge_mem_sector g hTcard (hX.supp T)⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := fillIter_props hG hJ h T.card hTcard
        (pureState_isPositive _) hrng
      rw [htrT T] at h2 h4
      rw [Complex.ofReal_re] at h4
      refine ⟨h1, h2, by rwa [← hcardV], ?_, ?_⟩
      · have hst := stateExpect_tJOp_ungauge hg (exchangeJ U) (ens g X T)
        change stateExpect (tJOp G (exchangeJ U)) (ρT T) =
          qf (tjMat (stdSign (Site d.toNat L)) G (4 / U)) (ens g X T) at hst
        linarith
      · intro A a hcov O B hB hObd hOemp hOfill
        have h5' := h5 A a hcov O B hB hObd hOemp hOfill
        rw [htrT T, Complex.ofReal_re] at h5'
        exact h5'
  have hobs_sum : ∀ (A : Site d.toNat L → Finset (Site d.toNat L)) (a : ℕ),
      (∀ z : Site d.toNat L, (Finset.univ.filter fun x => z ∈ A x).card ≤ a) →
      ∀ (O : Site d.toNat L → Module.End ℂ (Fock (Site d.toNat L × Fin 2))) (B : ℝ),
      0 ≤ B →
      (∀ x v, |(⟪v, O x v⟫_ℂ).re| ≤ B * ‖v‖ ^ 2) →
      (∀ x z, emptyOp z * O x = O x * emptyOp z) →
      (∀ x z, z ∉ A x → O x * fillOp z = fillOp z * O x) →
      |(∑ x : Site d.toNat L, stateExpect (O x) ρens) -
        (∑ x : Site d.toNat L, stateExpect (O x) ρ')| ≤ 2 * B * (a : ℝ) * M := by
    intro A a hcov O B hB hObd hOemp hOfill
    have hlin : ∀ (S_op : Conf (Site d.toNat L) → Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
        (x : Site d.toNat L),
        stateExpect (O x) (∑ T, S_op T) = ∑ T, stateExpect (O x) (S_op T) := by
      intro S_op x
      have h := stateExpect_sum_right (O x) Finset.univ (fun _ => (1 : ℝ)) S_op
      simpa using h
    have hrew : (∑ x : Site d.toNat L, stateExpect (O x) ρens) -
        (∑ x : Site d.toNat L, stateExpect (O x) ρ') =
        -∑ T, ∑ x : Site d.toNat L, (stateExpect (O x) (ρT' T) - stateExpect (O x) (ρT T)) := by
      dsimp only [ρens, ρ']
      simp_rw [hlin, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hrew, abs_neg]
    calc |∑ T, ∑ x : Site d.toNat L, (stateExpect (O x) (ρT' T) - stateExpect (O x) (ρT T))|
        ≤ ∑ T, |∑ x : Site d.toNat L, (stateExpect (O x) (ρT' T) - stateExpect (O x) (ρT T))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ T, 2 * B * (a : ℝ) * (T.card : ℝ) * nsq (ens g X T) :=
          Finset.sum_le_sum fun T _ => (hT_props T).2.2.2.2 A a hcov O B hB hObd hOemp hOfill
      _ = 2 * B * (a : ℝ) * ∑ T, (T.card : ℝ) * nsq (ens g X T) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => by ring
      _ = 2 * B * (a : ℝ) * M := by rw [hX.dbl]
  have hρ'_pos : ρ'.IsPositive := by
    have h := isPositive_sum_smul Finset.univ (fun _ => (1 : ℝ)) ρT'
      (fun _ _ => by norm_num) (fun T _ => (hT_props T).1)
    simpa [ρ'] using h
  have hρ'_tr : LinearMap.trace ℂ (Fock (Site d.toNat L × Fin 2)) ρ' = 1 := by
    dsimp only [ρ']
    rw [map_sum]
    simp_rw [fun T => (hT_props T).2.1, ← Complex.ofReal_sum, hX.total, Complex.ofReal_one]
  have hρ'_rng : LinearMap.range ρ' ≤
      projectedSpace (Site d.toNat L) ⊓
        electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) := by
    rintro _ ⟨v, rfl⟩
    dsimp only [ρ']
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun T _ => (hT_props T).2.2.1 ⟨v, rfl⟩
  have hρ'_en : stateExpect (tJOp G (exchangeJ U)) ρ' ≤ eTJ G (4 / U) h + err := by
    have hlin := stateExpect_sum_right (tJOp G (exchangeJ U)) Finset.univ (fun _ => (1 : ℝ)) ρT'
    simp only [Complex.ofReal_one, one_smul, one_mul] at hlin
    dsimp only [ρ']
    rw [hlin]
    calc ∑ T, stateExpect (tJOp G (exchangeJ U)) (ρT' T)
        ≤ ∑ T, (qf (tjMat (stdSign (Site d.toNat L)) G (4 / U)) (ens g X T) +
            ((2 * d.toNat : ℕ) : ℝ) * (T.card : ℝ) * nsq (ens g X T)) :=
          Finset.sum_le_sum fun T _ => (hT_props T).2.2.2.1
      _ = (∑ T, qf (tjMat (stdSign (Site d.toNat L)) G (4 / U)) (ens g X T)) +
          ((2 * d.toNat : ℕ) : ℝ) * ∑ T, (T.card : ℝ) * nsq (ens g X T) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun T _ => by ring
      _ = (∑ T, qf (tjMat (stdSign (Site d.toNat L)) G (4 / U)) (ens g X T)) +
          ((2 * d.toNat : ℕ) : ℝ) * M := by rw [hX.dbl]
      _ ≤ eTJ G (4 / U) h + err := hEn
  refine ⟨ρ', hρ'_pos, hρ'_tr, hρ'_rng, hρ'_en, ?_, ?_⟩
  · intro y
    unfold avgSpinDot
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    have hcov : ∀ z : Site d.toNat L,
        (Finset.univ.filter fun x : Site d.toNat L => z ∈ ({x, x + y} : Finset (Site d.toNat L))).card ≤ 2 := by
      intro z
      have hsub : (Finset.univ.filter fun x : Site d.toNat L =>
          z ∈ ({x, x + y} : Finset (Site d.toNat L))) ⊆ {z, z - y} := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | h
        · left; rfl
        · right; exact eq_sub_of_add_eq h.symm
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    have hbd := hobs_sum (fun x => {x, x + y}) 2 hcov (fun x => spinDotOp x (x + y)) 3 (by norm_num)
      (fun x v => spinDotOp_re_inner_le x (x + y) v)
      (fun x z => emptyOp_comm_spinDotOp z x (x + y))
      (fun x z hz => spinDotOp_comm_fillOp
        (fun h => hz (by simp [h])) (fun h => hz (by simp [h])))
    have hm := mul_le_mul_of_nonneg_left hbd (inv_pos.mpr hNpos).le
    have h12 : N⁻¹ * (2 * 3 * (2 : ℕ) * M) ≤ 16 * M / N := by
      push_cast
      rw [div_eq_inv_mul]
      have : 12 * M ≤ 16 * M := by linarith
      have hm2 := mul_le_mul_of_nonneg_left this (inv_pos.mpr hNpos).le
      linarith [show N⁻¹ * (2 * 3 * 2 * M) = N⁻¹ * (12 * M) by ring]
    exact hm.trans h12
  · intro R ℓ hR hℓ
    dsimp only
    set Wcard := ((windowBox d L R ℓ 0).card : ℝ)
    have hW1 : 1 ≤ Wcard := one_le_windowBox_card d L hR hℓ
    have hWpos : 0 < Wcard := by linarith
    have hcov : ∀ z : Site d.toNat L,
        (Finset.univ.filter fun x : Site d.toNat L => z ∈ windowBox d L R ℓ x).card ≤
          (windowBox d L R ℓ 0).card :=
      fun z => (card_windowBox_containing d L R ℓ z).le
    refine ⟨?_, ?_, ?_⟩
    · rw [avgEventASpinNorm_eq, avgEventASpinNorm_eq, ← mul_sub, abs_mul]
      have hden_pos : 0 < ((1 / 2 : ℝ) * Wcard) ^ 2 := by positivity
      rw [abs_of_pos (inv_pos.mpr hden_pos), ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
      have hbd := hobs_sum (fun x => windowBox d L R ℓ x) (windowBox d L R ℓ 0).card hcov
        (fun x => hasHoleOp (windowBox d L R ℓ x) * boxSpinSq (windowBox d L R ℓ x))
        (3 * Wcard ^ 2) (by positivity)
        (fun x v => by
          have hc := hasHoleOp_mul_boxSpinSq_re_inner_le (windowBox d L R ℓ x) v
          rwa [windowBox_card_eq d L R ℓ x] at hc)
        (fun x z => by
          rw [← mul_assoc, emptyOp_comm_hasHoleOp, mul_assoc, emptyOp_comm_boxSpinSq, ← mul_assoc])
        (fun x z hz => by
          rw [mul_assoc, boxSpinSq_comm_fillOp hz, ← mul_assoc, hasHoleOp_comm_fillOp hz, mul_assoc])
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hbd (inv_pos.mpr hNpos).le) (inv_pos.mpr hden_pos).le
      have hsimp : (((1 / 2 : ℝ) * Wcard) ^ 2)⁻¹ * (N⁻¹ * (2 * (3 * Wcard ^ 2) * Wcard * M)) =
          24 * Wcard * M / N := by
        field_simp [hWpos.ne', hNpos.ne']
        ring
      have hWM : 0 ≤ Wcard * M := mul_nonneg hWpos.le hM0
      have h24 : 24 * Wcard * M / N ≤ 32 * Wcard * M / N :=
        div_le_div_of_nonneg_right (by linarith [show 24 * Wcard * M = 24 * (Wcard * M) by ring,
          show 32 * Wcard * M = 32 * (Wcard * M) by ring]) hNpos.le
      linarith
    · unfold avgEventAProb
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
      have hbd := hobs_sum (fun x => windowBox d L R ℓ x) (windowBox d L R ℓ 0).card hcov
        (fun x => hasHoleOp (windowBox d L R ℓ x)) 1 (by norm_num)
        (fun x v => hasHoleOp_re_inner_le (windowBox d L R ℓ x) v)
        (fun x z => emptyOp_comm_hasHoleOp z (windowBox d L R ℓ x))
        (fun x z hz => hasHoleOp_comm_fillOp hz)
      have hm := mul_le_mul_of_nonneg_left hbd (inv_pos.mpr hNpos).le
      have h2 : N⁻¹ * (2 * 1 * Wcard * M) ≤ 4 * Wcard * M / N := by
        rw [div_eq_inv_mul]
        have hWM : 0 ≤ Wcard * M := mul_nonneg hWpos.le hM0
        have := mul_le_mul_of_nonneg_left
          (show 2 * Wcard * M ≤ 4 * Wcard * M by
            linarith [show 2 * Wcard * M = 2 * (Wcard * M) by ring,
              show 4 * Wcard * M = 4 * (Wcard * M) by ring])
          (inv_pos.mpr hNpos).le
        linarith [show N⁻¹ * (2 * 1 * Wcard * M) = N⁻¹ * (2 * Wcard * M) by ring]
      exact hm.trans h2
    · intro F
      have hρens_pos : ρens.IsPositive := by
        have h := isPositive_sum_smul Finset.univ (fun _ => (1 : ℝ)) ρT
          (fun _ _ => by norm_num) (fun T _ => pureState_isPositive _)
        simpa [ρens, ρT] using h
      let fF : Site d.toNat L → Finset (Site d.toNat L × Fin 2) → ℝ := fun x S =>
        F (windowHoleConfig d L R ℓ hR x S)
      have hrew_ens : avgHoleInt d L R ℓ hR F ρens =
          N⁻¹ * ∑ x : Site d.toNat L, stateExpect (diagOp (fF x)) ρens := by
        unfold avgHoleInt
        congr 1
        refine Finset.sum_congr rfl fun x _ => (stateExpect_diagOp_of_symm (fF x) hρens_pos.1).symm
      have hrew_ρ' : avgHoleInt d L R ℓ hR F ρ' =
          N⁻¹ * ∑ x : Site d.toNat L, stateExpect (diagOp (fF x)) ρ' := by
        unfold avgHoleInt
        congr 1
        refine Finset.sum_congr rfl fun x _ => (stateExpect_diagOp_of_symm (fF x) hρ'_pos.1).symm
      rw [hrew_ens, hrew_ρ', ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
      have hbd := hobs_sum (fun x => windowBox d L R ℓ x) (windowBox d L R ℓ 0).card hcov
        (fun x => diagOp (fF x)) ‖F‖ (norm_nonneg F)
        (fun x v => diagOp_re_inner_le (fF x) ‖F‖ (fun S => by
          have := F.norm_coe_le_norm (windowHoleConfig d L R ℓ hR x S)
          rwa [Real.norm_eq_abs] at this) v)
        (fun x z => emptyOp_comm_diagOp z (fF x))
        (fun x z hz => diagOp_comm_fillOp z (fF x) fun S _ _ => by
          dsimp only [fF]
          congr 1
          have hemp : windowEmptySites d L R ℓ x S =
              windowEmptySites d L R ℓ x (S.erase (z, (0 : Fin 2))) := by
            ext w
            simp only [windowEmptySites, Finset.mem_filter, Finset.mem_erase]
            refine and_congr_right fun hw => ?_
            have hwz : w ≠ z := fun h => hz (h ▸ hw)
            simp [hwz]
          have hcfg : ∀ (H₁ H₂ : Finset (Site d.toNat L))
              (h₁ : ∀ w ∈ H₁, w ∈ windowBox d L R ℓ x)
              (h₂ : ∀ w ∈ H₂, w ∈ windowBox d L R ℓ x),
              H₁ = H₂ →
              (⟨H₁.card, Quotient.mk (symSetoid (Cube d.toNat ℓ) H₁.card) fun i =>
                ⟨fun j => (torusCoord ((H₁.equivFin.symm i).1 j - x j) : ℝ) / R, fun j => by
                  have hbd := (Finset.mem_filter.mp (h₁ _ (H₁.equivFin.symm i).2)).2 j
                  rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]; linarith⟩⟩ : PointConfig d.toNat ℓ) =
              ⟨H₂.card, Quotient.mk (symSetoid (Cube d.toNat ℓ) H₂.card) fun i =>
                ⟨fun j => (torusCoord ((H₂.equivFin.symm i).1 j - x j) : ℝ) / R, fun j => by
                  have hbd := (Finset.mem_filter.mp (h₂ _ (H₂.equivFin.symm i).2)).2 j
                  rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]; linarith⟩⟩ := by
            rintro H₁ _ _ _ rfl; rfl
          exact hcfg _ _ (fun w hw => (Finset.mem_filter.mp hw).1)
            (fun w hw => (Finset.mem_filter.mp hw).1) hemp)
      have hm := mul_le_mul_of_nonneg_left hbd (inv_pos.mpr hNpos).le
      have h2 : N⁻¹ * (2 * ‖F‖ * Wcard * M) ≤ 4 * ‖F‖ * Wcard * M / N := by
        rw [div_eq_inv_mul]
        have hFnn : 0 ≤ ‖F‖ := norm_nonneg F
        have hnn : 0 ≤ ‖F‖ * Wcard * M := by positivity
        have hle : 2 * ‖F‖ * Wcard * M ≤ 4 * ‖F‖ * Wcard * M := by
          linarith [show 2 * ‖F‖ * Wcard * M = 2 * (‖F‖ * Wcard * M) by ring,
            show 4 * ‖F‖ * Wcard * M = 4 * (‖F‖ * Wcard * M) by ring]
        exact mul_le_mul_of_nonneg_left hle (inv_pos.mpr hNpos).le
      exact hm.trans h2

private lemma transfer_arith_bounds {Δ C_err U N δ M : ℝ}
    (hΔ : 0 ≤ Δ) (hCerr : 0 < C_err) (hU2 : 2 ≤ U) (hN : 0 < N)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hM0 : 0 ≤ M)
    (hMN : M / N ≤ 2 * C_err * (1 / U ^ 3 + δ / U ^ 2)) :
    let C : ℝ := 4 * (256 * Δ + 128 * C_err) + 1
    ((256 * Δ / U + 16 * M / N) + 16 * M / N ≤ (256 * Δ + 128 * C_err) / U) ∧
    (∀ Wcard : ℝ, 1 ≤ Wcard →
      let err := C * Wcard * (1 / U + 1 / U ^ 3 + δ / U ^ 2)
      4 * ((256 * Δ + 128 * C_err) / U) ≤ err ∧
      (512 * Δ * Wcard / U + 32 * Wcard * M / N) + 32 * Wcard * M / N ≤ err ∧
      (64 * Δ * Wcard / U + 4 * Wcard * M / N) + 4 * Wcard * M / N ≤ err ∧
      ∀ nF : ℝ, 0 ≤ nF →
        (64 * Δ * Wcard * nF / U + 4 * nF * Wcard * M / N) + 4 * nF * Wcard * M / N ≤ nF * err) := by
  intro C
  have hUpos : 0 < U := by linarith
  have hMN0 : 0 ≤ M / N := div_nonneg hM0 hN.le
  have hrate0 : 0 ≤ 1 / U ^ 3 + δ / U ^ 2 := by positivity
  have hM_U : M / N ≤ 4 * C_err / U := by
    have h1 : 1 / U ^ 3 ≤ 1 / U := by
      rw [div_le_div_iff₀ (by positivity) hUpos]
      have hU2sq : 1 ≤ U ^ 2 := by nlinarith
      nlinarith [show U ^ 3 = U * U ^ 2 by ring]
    have h2 : δ / U ^ 2 ≤ 1 / U := by
      rw [div_le_div_iff₀ (by positivity) hUpos]; nlinarith
    have h3 : 1 / U ^ 3 + δ / U ^ 2 ≤ 2 / U := by
      linarith [show 1 / U + 1 / U = 2 / U by ring]
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 2 * C_err)
    linarith [show 2 * C_err * (2 / U) = 4 * C_err / U by ring]
  refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hM_U (by norm_num : (0 : ℝ) ≤ 32)
    have h2 : (256 * Δ / U + 16 * M / N) + 16 * M / N = 256 * Δ / U + 32 * (M / N) := by ring
    have h3 : 256 * Δ / U + 32 * (4 * C_err / U) = (256 * Δ + 128 * C_err) / U := by ring
    linarith
  · intro Wcard hW1 err
    have hWpos : 0 < Wcard := by linarith
    have hCpos : 0 < C := by dsimp only [C]; linarith
    have hC4 : 4 * (256 * Δ + 128 * C_err) ≤ C := by dsimp only [C]; linarith
    have hC512 : 512 * Δ ≤ C := by dsimp only [C]; linarith
    have hC128 : 128 * C_err ≤ C := by dsimp only [C]; linarith
    have hbox : 4 * ((256 * Δ + 128 * C_err) / U) ≤ err := by
      have ha : 4 * ((256 * Δ + 128 * C_err) / U) ≤ C * (1 / U) := by
        have := mul_le_mul_of_nonneg_right hC4 (by positivity : (0 : ℝ) ≤ 1 / U)
        linarith [show 4 * ((256 * Δ + 128 * C_err) / U) = 4 * (256 * Δ + 128 * C_err) * (1 / U) by ring]
      have hb : C * (1 / U) ≤ C * Wcard * (1 / U) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW1 hCpos.le)
          (by positivity : (0 : ℝ) ≤ 1 / U)
        linarith [show C * 1 * (1 / U) = C * (1 / U) by ring]
      have hc : C * Wcard * (1 / U) ≤ err := by
        dsimp only [err]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact ha.trans (hb.trans hc)
    have hes : (512 * Δ * Wcard / U + 32 * Wcard * M / N) + 32 * Wcard * M / N ≤ err := by
      have h1 : 512 * Δ * (Wcard / U) ≤ C * (Wcard / U) :=
        mul_le_mul_of_nonneg_right hC512 (by positivity)
      have h2 : 64 * Wcard * (M / N) ≤ 128 * C_err * (Wcard * (1 / U ^ 3 + δ / U ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hMN (by positivity : (0 : ℝ) ≤ 64 * Wcard)
        linarith [show 64 * Wcard * (2 * C_err * (1 / U ^ 3 + δ / U ^ 2)) =
          128 * C_err * (Wcard * (1 / U ^ 3 + δ / U ^ 2)) by ring]
      have h3 : 128 * C_err * (Wcard * (1 / U ^ 3 + δ / U ^ 2)) ≤
          C * (Wcard * (1 / U ^ 3 + δ / U ^ 2)) :=
        mul_le_mul_of_nonneg_right hC128 (mul_nonneg hWpos.le hrate0)
      have h4 : (512 * Δ * Wcard / U + 32 * Wcard * M / N) + 32 * Wcard * M / N =
          512 * Δ * (Wcard / U) + 64 * Wcard * (M / N) := by ring
      have h5 : C * (Wcard / U) + C * (Wcard * (1 / U ^ 3 + δ / U ^ 2)) = err := by
        dsimp only [err]; ring
      linarith
    have hea : (64 * Δ * Wcard / U + 4 * Wcard * M / N) + 4 * Wcard * M / N ≤ err := by
      have h1 : 64 * Δ * (Wcard / U) ≤ 512 * Δ * (Wcard / U) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : 8 * Wcard * (M / N) ≤ 64 * Wcard * (M / N) :=
        mul_le_mul_of_nonneg_right (by linarith) hMN0
      have h3 : (64 * Δ * Wcard / U + 4 * Wcard * M / N) + 4 * Wcard * M / N =
          64 * Δ * (Wcard / U) + 8 * Wcard * (M / N) := by ring
      have h4 : (512 * Δ * Wcard / U + 32 * Wcard * M / N) + 32 * Wcard * M / N =
          512 * Δ * (Wcard / U) + 64 * Wcard * (M / N) := by ring
      linarith
    refine ⟨hbox, hes, hea, fun nF hnF => ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hea hnF
    have heq : (64 * Δ * Wcard * nF / U + 4 * nF * Wcard * M / N) + 4 * nF * Wcard * M / N =
        nF * ((64 * Δ * Wcard / U + 4 * Wcard * M / N) + 4 * Wcard * M / N) := by ring
    linarith

/-- Pure-state version of the Section 4.4 transfer theorem. -/
private lemma hubbard_to_tJ_transfer_pure (d : Dim) :
    ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
      ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ)
        (ψ : Fock (Site d.toNat L × Fin 2)),
        IsEvenTorusSize L → U₀ ≤ U → 1 ≤ h → h ≤ torusSites d L →
        ψ ∈ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
        ∀ (hψ_norm : ‖ψ‖ = 1),
        (⟪ψ, hubbardModelOp (torusGraph d.toNat L) U ψ⟫_ℂ).re =
          groundEnergy (hubbardModelOp (torusGraph d.toNat L) U)
            (electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) →
        ∃ (ρ' : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
          (hρ' : IsNearTJGround d L U h (C * ((torusSites d L : ℝ) / U ^ 2 + (h : ℝ) / U)) ρ'),
          (∀ y : Site d.toNat L, |avgSpinDot (pureState ψ) y - avgSpinDot ρ' y| ≤ C / U) ∧
          (∀ (R ℓ : ℝ) (hR : 0 < R) (hℓ : 0 < ℓ),
            let Wcard := ((windowBox d L R ℓ 0).card : ℝ)
            let err := C * Wcard * (1 / U + 1 / U ^ 3 + holeDensity d L h / U ^ 2)
            |avgBoxSpinNorm d L R ℓ (pureState ψ) - avgBoxSpinNorm d L R ℓ ρ'| ≤ err ∧
            |avgEventASpinNorm d L R ℓ (pureState ψ) - avgEventASpinNorm d L R ℓ ρ'| ≤ err ∧
            |avgEventAProb d L R ℓ (pureState ψ) - avgEventAProb d L R ℓ ρ'| ≤ err ∧
            ∀ (F : BoundedContinuousFunction (PointConfig d.toNat ℓ) ℝ),
              |∫ ξ, F ξ ∂(holeProcessLaw d L R ℓ hR (pureState ψ)
                    (pureState_isPositive ψ) (trace_pureState hψ_norm) : Measure _) -
                ∫ ξ, F ξ ∂(holeProcessLaw d L R ℓ hR ρ' hρ'.1 hρ'.2.1 : Measure _)| ≤
                ‖F‖ * err) := by
  set Δ : ℕ := 2 * d.toNat
  obtain ⟨U_hub, C_hub, hU_hub, hC_hub, hdens⟩ := density_hub Δ
  set C_rot : ℝ := Rot.rotC Δ
  have hC_rot_pos : 0 < C_rot := by
    dsimp only [C_rot, Rot.rotC]
    positivity
  set C_err : ℝ := C_rot + C_hub
  have hC_err_pos : 0 < C_err := by positivity
  set U₀ : ℝ := max U_hub (max 2 (8 * (3 * (Δ : ℝ) + 2 * C_rot) + 1))
  have hU₀_pos : 0 < U₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
    ((le_max_left _ _).trans (le_max_right _ _))
  set C : ℝ := 4 * (256 * (Δ : ℝ) + 128 * C_err) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨U₀, C, hU₀_pos, hC_pos, ?_⟩
  intro L _ U h ψ hL hU hh1 hhN hψ_sec hψ_norm hψ_ge
  have _ := hh1
  have hU_hub_le : U_hub ≤ U := (le_max_left _ _).trans hU
  have hU2 : 2 ≤ U := ((le_max_left _ _).trans (le_max_right _ _)).trans hU
  have hU1 : 1 ≤ U := by linarith
  have hUpos : 0 < U := by linarith
  have hU_big : 8 * (3 * (Δ : ℝ) + 2 * C_rot) + 1 ≤ U :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hU
  have hUC : 3 * (Δ : ℝ) + U / 2 + 2 * (C_rot / U) ≤ 7 * U / 8 := by
    have hdiv : C_rot / U ≤ C_rot := by
      rw [div_le_iff₀ hUpos]
      nlinarith
    linarith
  obtain ⟨hG, hBip, heTJ_eq, hexp_eq⟩ := torus_bridge_data d L hL U h hhN
  obtain ⟨g, hg⟩ := exists_localGauge (torusGraph d.toNat L) hBip
  have hcardV : Fintype.card (Site d.toNat L) = torusSites d L := card_site d L
  have hdens_bd := hdens (Site d.toNat L) (torusGraph d.toNat L) U h hG hBip hU_hub_le
    (by rwa [hcardV])
  have hE : expect (hubbardOp (torusGraph d.toNat L) U) ψ ≤
      U * h / 2 + eTJ (torusGraph d.toNat L) (4 / U) h +
        C_hub * ((Fintype.card (Site d.toNat L) : ℝ) / U ^ 2 + (h : ℝ) / U) := by
    rw [hexp_eq ψ hψ_sec hψ_norm hψ_ge]
    linarith [(abs_le.mp hdens_bd).2]
  obtain ⟨X, hX, hM_bd, hEn⟩ := exists_pull_sharp hg hG hU2 hUC (by rwa [hcardV])
    (by rwa [hcardV]) hψ_norm hE
  set err : ℝ := C_rot / U * h + C_rot * Fintype.card (Site d.toNat L) / U ^ 2 +
    C_hub * ((Fintype.card (Site d.toNat L) : ℝ) / U ^ 2 + (h : ℝ) / U)
  have herr_eq : err = C_err * ((torusSites d L : ℝ) / U ^ 2 + (h : ℝ) / U) := by
    dsimp only [err, C_err]
    rw [hcardV]
    ring
  have herr_le : err ≤ C * ((torusSites d L : ℝ) / U ^ 2 + (h : ℝ) / U) := by
    rw [herr_eq]
    have hnn : 0 ≤ (torusSites d L : ℝ) / U ^ 2 + (h : ℝ) / U := by positivity
    have hCge : C_err ≤ C := by dsimp only [C]; linarith
    exact mul_le_mul_of_nonneg_right hCge hnn
  obtain ⟨hsw_spin, hsw_win⟩ := sw_dephase_obs_bounds d L hg hG hU1 hX
  obtain ⟨ρ', hρ'_pos, hρ'_tr, hρ'_range, hρ'_en, hfill_spin, hfill_win⟩ :=
    fill_ensemble_to_tJ d L hg hG hUpos hhN hX hEn
  have hρ'_near : IsNearTJGround d L U h (C * ((torusSites d L : ℝ) / U ^ 2 + (h : ℝ) / U)) ρ' := by
    refine ⟨hρ'_pos, hρ'_tr, hρ'_range, ?_⟩
    rw [heTJ_eq] at hρ'_en
    linarith
  set M : ℝ := ∑ c, (doublons c.2 : ℝ) * ‖X c‖ ^ 2
  set N : ℝ := (torusSites d L : ℝ)
  have hNpos : 0 < N := torusSites_pos d L
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun c _ => by positivity
  have hM_div_N : M / N ≤ 2 * C_err * (1 / U ^ 3 + holeDensity d L h / U ^ 2) := by
    have h1 : M ≤ 2 * C_err * (N / U ^ 3 + (h : ℝ) / U ^ 2) := by
      have hrew : 2 * err / U = 2 * C_err * (N / U ^ 3 + (h : ℝ) / U ^ 2) := by
        rw [herr_eq]
        field_simp [hUpos.ne']
      rwa [hrew] at hM_bd
    have h2 : M / N ≤ 2 * C_err * (N / U ^ 3 + (h : ℝ) / U ^ 2) / N :=
      div_le_div_of_nonneg_right h1 hNpos.le
    have h3 : 2 * C_err * (N / U ^ 3 + (h : ℝ) / U ^ 2) / N =
        2 * C_err * (1 / U ^ 3 + holeDensity d L h / U ^ 2) := by
      unfold holeDensity
      have hNne : (torusSites d L : ℝ) ≠ 0 := hNpos.ne'
      dsimp only [N]
      field_simp [hNne, hUpos.ne']
    linarith
  have hδ0 : 0 ≤ holeDensity d L h := by unfold holeDensity; positivity
  have hδ1 : holeDensity d L h ≤ 1 := by
    unfold holeDensity
    rw [div_le_iff₀ (torusSites_pos d L), one_mul]
    exact_mod_cast hhN
  obtain ⟨hspin_arith, hwin_arith⟩ := transfer_arith_bounds (Nat.cast_nonneg Δ) hC_err_pos hU2 hNpos
    hδ0 hδ1 hM0 hM_div_N
  have hspin_all : ∀ y : Site d.toNat L,
      |avgSpinDot (pureState ψ) y - avgSpinDot ρ' y| ≤ (256 * (Δ : ℝ) + 128 * C_err) / U := by
    intro y
    have htri := abs_sub_le (avgSpinDot (pureState ψ) y)
      (avgSpinDot (∑ T : Conf (Site d.toNat L), pureState (ungauge g (ens g X T))) y)
      (avgSpinDot ρ' y)
    have h1 : |avgSpinDot (pureState ψ) y -
        avgSpinDot (∑ T : Conf (Site d.toNat L), pureState (ungauge g (ens g X T))) y| ≤
        256 * (Δ : ℝ) / U + 16 * M / N := hsw_spin y
    have h2 : |avgSpinDot (∑ T : Conf (Site d.toNat L), pureState (ungauge g (ens g X T))) y -
        avgSpinDot ρ' y| ≤ 16 * M / N := hfill_spin y
    linarith [htri, h1, h2, hspin_arith]
  refine ⟨ρ', hρ'_near, ?_, ?_⟩
  · intro y
    have hle : (256 * (Δ : ℝ) + 128 * C_err) / U ≤ C / U := by
      refine div_le_div_of_nonneg_right ?_ hUpos.le
      dsimp only [C]; linarith
    exact (hspin_all y).trans hle
  · intro R ℓ hR hℓ
    dsimp only
    set Wcard := ((windowBox d L R ℓ 0).card : ℝ)
    set err_win : ℝ := C * Wcard * (1 / U + 1 / U ^ 3 + holeDensity d L h / U ^ 2)
    have hW1 : 1 ≤ Wcard := one_le_windowBox_card d L hR hℓ
    obtain ⟨hsw_es, hsw_ea, hsw_hole⟩ := hsw_win R ℓ hR hℓ
    obtain ⟨hfill_es, hfill_ea, hfill_hole⟩ := hfill_win R ℓ hR hℓ
    obtain ⟨har_box, har_es, har_ea, har_hole⟩ := hwin_arith Wcard hW1
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (abs_avgBoxSpinNorm_sub_le d L hR hℓ (pureState ψ) ρ' hspin_all).trans har_box
    · change |avgEventASpinNorm d L R ℓ (pureState ψ) - avgEventASpinNorm d L R ℓ ρ'| ≤ err_win
      have htri := abs_sub_le (avgEventASpinNorm d L R ℓ (pureState ψ))
        (avgEventASpinNorm d L R ℓ (∑ T : Conf (Site d.toNat L), pureState (ungauge g (ens g X T))))
        (avgEventASpinNorm d L R ℓ ρ')
      have h1 : |avgEventASpinNorm d L R ℓ (pureState ψ) -
          avgEventASpinNorm d L R ℓ (∑ T : Conf (Site d.toNat L), pureState (ungauge g (ens g X T)))| ≤
          512 * (Δ : ℝ) * Wcard / U + 32 * Wcard * M / N := hsw_es
      have h2 : |avgEventASpinNorm d L R ℓ (∑ T : Conf (Site d.toNat L), pureState (ungauge g (ens g X T))) -
          avgEventASpinNorm d L R ℓ ρ'| ≤ 32 * Wcard * M / N := hfill_es
      have h3 : (512 * (Δ : ℝ) * Wcard / U + 32 * Wcard * M / N) + 32 * Wcard * M / N ≤ err_win := har_es
      linarith [htri, h1, h2, h3]
    · change |avgEventAProb d L R ℓ (pureState ψ) - avgEventAProb d L R ℓ ρ'| ≤ err_win
      have htri := abs_sub_le (avgEventAProb d L R ℓ (pureState ψ))
        (avgEventAProb d L R ℓ (∑ T : Conf (Site d.toNat L), pureState (ungauge g (ens g X T))))
        (avgEventAProb d L R ℓ ρ')
      have h1 : |avgEventAProb d L R ℓ (pureState ψ) -
          avgEventAProb d L R ℓ (∑ T : Conf (Site d.toNat L), pureState (ungauge g (ens g X T)))| ≤
          64 * (Δ : ℝ) * Wcard / U + 4 * Wcard * M / N := hsw_ea
      have h2 : |avgEventAProb d L R ℓ (∑ T : Conf (Site d.toNat L), pureState (ungauge g (ens g X T))) -
          avgEventAProb d L R ℓ ρ'| ≤ 4 * Wcard * M / N := hfill_ea
      have h3 : (64 * (Δ : ℝ) * Wcard / U + 4 * Wcard * M / N) + 4 * Wcard * M / N ≤ err_win := har_ea
      linarith [htri, h1, h2, h3]
    · intro F
      rw [integral_holeProcessLaw, integral_holeProcessLaw]
      change |avgHoleInt d L R ℓ hR F (pureState ψ) - avgHoleInt d L R ℓ hR F ρ'| ≤ ‖F‖ * err_win
      have htri := abs_sub_le (avgHoleInt d L R ℓ hR F (pureState ψ))
        (avgHoleInt d L R ℓ hR F (∑ T : Conf (Site d.toNat L), pureState (ungauge g (ens g X T))))
        (avgHoleInt d L R ℓ hR F ρ')
      have hswF : |avgHoleInt d L R ℓ hR F (pureState ψ) -
          avgHoleInt d L R ℓ hR F (∑ T : Conf (Site d.toNat L), pureState (ungauge g (ens g X T)))| ≤
          64 * (Δ : ℝ) * Wcard * ‖F‖ / U + 4 * ‖F‖ * Wcard * M / N := hsw_hole F
      have hfillF : |avgHoleInt d L R ℓ hR F (∑ T : Conf (Site d.toNat L), pureState (ungauge g (ens g X T))) -
          avgHoleInt d L R ℓ hR F ρ'| ≤ 4 * ‖F‖ * Wcard * M / N := hfill_hole F
      have harF : (64 * (Δ : ℝ) * Wcard * ‖F‖ / U + 4 * ‖F‖ * Wcard * M / N) +
          4 * ‖F‖ * Wcard * M / N ≤ ‖F‖ * err_win := har_hole ‖F‖ (norm_nonneg F)
      linarith [htri, hswF, hfillF, harF]

end Transfer

/-- **Main Section 4.4 transfer theorem (opening `[G]` Lemma 4.1):**
There exist constants `U₀, C > 0` (depending only on `d`) such that for every even torus `L ≥ 4`,
`U ≥ U₀`, `1 ≤ h ≤ N`, and every Hubbard ground state `ρ`, there exists a projected `h`-hole state
`ρ_tJ` with `H_{tJ}` energy `≤ F_h + C (N / U^2 + h / U)` whose translation-averaged spin
correlations, box-spin expectations, event-`A` expectations, and window hole process law agree with
those of `ρ` up to `C / U` (for `S_x · S_{x+y}`) and `C |W| (U^{-1} + U^{-3} + δ U^{-2})` (for `W`). -/
theorem hubbard_to_tJ_transfer (d : Dim) :
    ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
      ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ)
        (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
        IsEvenTorusSize L → U₀ ≤ U → 1 ≤ h → h ≤ torusSites d L →
        ∀ (hground : IsHubbardGround d L U h ρ),
        ∃ (ρ' : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
          (hρ' : IsNearTJGround d L U h (C * ((torusSites d L : ℝ) / U ^ 2 + (h : ℝ) / U)) ρ'),
          (∀ y : Site d.toNat L, |avgSpinDot ρ y - avgSpinDot ρ' y| ≤ C / U) ∧
          (∀ (R ℓ : ℝ) (hR : 0 < R) (hℓ : 0 < ℓ),
            let Wcard := ((windowBox d L R ℓ 0).card : ℝ)
            let err := C * Wcard * (1 / U + 1 / U ^ 3 + holeDensity d L h / U ^ 2)
            |avgBoxSpinNorm d L R ℓ ρ - avgBoxSpinNorm d L R ℓ ρ'| ≤ err ∧
            |avgEventASpinNorm d L R ℓ ρ - avgEventASpinNorm d L R ℓ ρ'| ≤ err ∧
            |avgEventAProb d L R ℓ ρ - avgEventAProb d L R ℓ ρ'| ≤ err ∧
            ∀ (F : BoundedContinuousFunction (PointConfig d.toNat ℓ) ℝ),
              |∫ ξ, F ξ ∂(holeProcessLaw d L R ℓ hR ρ hground.1 hground.2.1 : Measure _) -
                ∫ ξ, F ξ ∂(holeProcessLaw d L R ℓ hR ρ' hρ'.1 hρ'.2.1 : Measure _)| ≤
                ‖F‖ * err) := by
  classical
  obtain ⟨U₀, C, hU₀, hC, hpure⟩ := hubbard_to_tJ_transfer_pure d
  refine ⟨U₀, C, hU₀, hC, ?_⟩
  intro L _ U h ρ hL hU hh1 hhN hground
  rcases hground with ⟨hpos, htr, hrange, hge⟩
  set G := torusGraph d.toNat L
  set H := hubbardModelOp G U
  set K := electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)
  set E₀ := groundEnergy H K
  have hS : ρ.IsSymmetric := hpos.1
  let hn : Module.finrank ℂ (Fock (Site d.toNat L × Fin 2)) =
      Module.finrank ℂ (Fock (Site d.toNat L × Fin 2)) := rfl
  let b := hS.eigenvectorBasis hn
  let μ := hS.eigenvalues hn
  have hdecomp := spectral_decomp ρ hS
  have hμnn : ∀ i, 0 ≤ μ i := eigenvalues_nonneg ρ hpos hS
  have hμsum : ∑ i, μ i = 1 := sum_eigenvalues_eq_one ρ hS htr
  have hmemK : ∀ i, 0 < μ i → b i ∈ K := by
    intro i hi
    have heig : ρ (b i) = (μ i : ℂ) • b i := apply_eigenvectorBasis_complex hS hn i
    have hμc : (μ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi.ne'
    have hbi : b i = ρ ((μ i : ℂ)⁻¹ • b i) := by
      rw [map_smul, heig, smul_smul, inv_mul_cancel₀ hμc, one_smul]
    exact hrange ⟨(μ i : ℂ)⁻¹ • b i, hbi.symm⟩
  have hge_bi : ∀ i, 0 < μ i → (⟪b i, H (b i)⟫_ℂ).re = E₀ := by
    have hterm_nn : ∀ j, 0 ≤ μ j * ((⟪b j, H (b j)⟫_ℂ).re - E₀) := by
      intro j
      rcases eq_or_lt_of_le (hμnn j) with h0 | hgt
      · simp [← h0]
      · have hle : E₀ ≤ (⟪b j, H (b j)⟫_ℂ).re :=
          csInf_le (groundEnergy_bddBelow H K) ⟨b j, hmemK j hgt, b.orthonormal.1 j, rfl⟩
        exact mul_nonneg (hμnn j) (sub_nonneg.mpr hle)
    have hsum0 : ∑ j, μ j * ((⟪b j, H (b j)⟫_ℂ).re - E₀) = 0 := by
      have hexp : ∑ j, μ j * (⟪b j, H (b j)⟫_ℂ).re = E₀ := by
        have h1 := hge
        rw [hdecomp, stateExpect_sum_right] at h1
        simpa only [stateExpect_pureState] using h1
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμsum, one_mul, hexp, sub_self]
    intro i hi
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_nn j).mp hsum0 i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hzero with hμ0 | hdiff0
    · exact absurd hμ0 hi.ne'
    · linarith
  let ρi : Fin (Module.finrank ℂ (Fock (Site d.toNat L × Fin 2))) →
      Module.End ℂ (Fock (Site d.toNat L × Fin 2)) := fun i =>
    if hi : 0 < μ i then
      (hpure L U h (b i) hL hU hh1 hhN (hmemK i hi) (b.orthonormal.1 i) (hge_bi i hi)).choose
    else 0
  have hρi_spec : ∀ i (hi : 0 < μ i),
      ∃ (hρi : IsNearTJGround d L U h (C * ((torusSites d L : ℝ) / U ^ 2 + (h : ℝ) / U)) (ρi i)),
        (∀ y : Site d.toNat L, |avgSpinDot (pureState (b i)) y - avgSpinDot (ρi i) y| ≤ C / U) ∧
        (∀ (R ℓ : ℝ) (hR : 0 < R) (hℓ : 0 < ℓ),
          let Wcard := ((windowBox d L R ℓ 0).card : ℝ)
          let err := C * Wcard * (1 / U + 1 / U ^ 3 + holeDensity d L h / U ^ 2)
          |avgBoxSpinNorm d L R ℓ (pureState (b i)) - avgBoxSpinNorm d L R ℓ (ρi i)| ≤ err ∧
          |avgEventASpinNorm d L R ℓ (pureState (b i)) - avgEventASpinNorm d L R ℓ (ρi i)| ≤ err ∧
          |avgEventAProb d L R ℓ (pureState (b i)) - avgEventAProb d L R ℓ (ρi i)| ≤ err ∧
          ∀ (F : BoundedContinuousFunction (PointConfig d.toNat ℓ) ℝ),
            |∫ ξ, F ξ ∂(holeProcessLaw d L R ℓ hR (pureState (b i))
                  (pureState_isPositive (b i)) (trace_pureState (b.orthonormal.1 i)) : Measure _) -
              ∫ ξ, F ξ ∂(holeProcessLaw d L R ℓ hR (ρi i) hρi.1 hρi.2.1 : Measure _)| ≤
              ‖F‖ * err) := by
    intro i hi
    simpa only [ρi, dif_pos hi] using
      (hpure L U h (b i) hL hU hh1 hhN (hmemK i hi) (b.orthonormal.1 i) (hge_bi i hi)).choose_spec
  let ρ' : Module.End ℂ (Fock (Site d.toNat L × Fin 2)) := ∑ i, (μ i : ℂ) • ρi i
  have hρ'_pos : ρ'.IsPositive := by
    refine isPositive_sum_smul Finset.univ μ ρi (fun i _ => hμnn i) fun i _ => ?_
    by_cases hi : 0 < μ i
    · rcases hρi_spec i hi with ⟨hρi, -, -⟩; exact hρi.1
    · simpa only [ρi, dif_neg hi] using isPositive_zero
  have hρ'_tr : LinearMap.trace ℂ _ ρ' = 1 := by
    dsimp only [ρ']
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    have hterm : ∀ i, (μ i : ℂ) * LinearMap.trace ℂ _ (ρi i) = (μ i : ℂ) := by
      intro i
      by_cases hi : 0 < μ i
      · rcases hρi_spec i hi with ⟨hρi, -, -⟩
        rw [hρi.2.1, mul_one]
      · have h0 : μ i = 0 := le_antisymm (not_lt.mp hi) (hμnn i)
        simp [h0]
    simp_rw [hterm, ← Complex.ofReal_sum, hμsum, Complex.ofReal_one]
  have hρ'_range : LinearMap.range ρ' ≤
      projectedSpace (Site d.toNat L) ⊓ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) := by
    rintro _ ⟨v, rfl⟩
    dsimp only [ρ']
    rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    by_cases hi : 0 < μ i
    · rcases hρi_spec i hi with ⟨hρi, -, -⟩
      exact hρi.2.2.1 ⟨v, rfl⟩
    · simp [ρi, dif_neg hi]
  have hρ'_energy : stateExpect (tJOp G (exchangeJ U)) ρ' ≤
      torusF d L U h + C * ((torusSites d L : ℝ) / U ^ 2 + (h : ℝ) / U) := by
    dsimp only [ρ']
    rw [stateExpect_sum_right]
    calc ∑ i, μ i * stateExpect (tJOp G (exchangeJ U)) (ρi i)
        ≤ ∑ i, μ i * (torusF d L U h + C * ((torusSites d L : ℝ) / U ^ 2 + (h : ℝ) / U)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rcases eq_or_lt_of_le (hμnn i) with h0 | hi
          · simp [← h0]
          · rcases hρi_spec i hi with ⟨hρi, -, -⟩
            exact mul_le_mul_of_nonneg_left hρi.2.2.2 (hμnn i)
      _ = torusF d L U h + C * ((torusSites d L : ℝ) / U ^ 2 + (h : ℝ) / U) := by
          rw [← Finset.sum_mul, hμsum, one_mul]
  have hρ' : IsNearTJGround d L U h (C * ((torusSites d L : ℝ) / U ^ 2 + (h : ℝ) / U)) ρ' :=
    ⟨hρ'_pos, hρ'_tr, hρ'_range, hρ'_energy⟩
  refine ⟨ρ', hρ', ?_, ?_⟩
  · intro y
    dsimp only [ρ']
    rw [hdecomp, avgSpinDot_sum_smul, avgSpinDot_sum_smul]
    exact convex_abs_sub_le Finset.univ μ _ _ (C / U) (fun i _ => hμnn i) hμsum
      fun i _ hi => by rcases hρi_spec i hi with ⟨-, hspin, -⟩; exact hspin y
  · intro R ℓ hR hℓ
    dsimp only
    set Wcard := ((windowBox d L R ℓ 0).card : ℝ)
    set err := C * Wcard * (1 / U + 1 / U ^ 3 + holeDensity d L h / U ^ 2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [ρ']
      rw [hdecomp, avgBoxSpinNorm_sum_smul, avgBoxSpinNorm_sum_smul]
      exact convex_abs_sub_le Finset.univ μ _ _ err (fun i _ => hμnn i) hμsum
        fun i _ hi => by rcases hρi_spec i hi with ⟨_, _, hwin⟩; exact (hwin R ℓ hR hℓ).1
    · dsimp only [ρ']
      rw [hdecomp, avgEventASpinNorm_sum_smul, avgEventASpinNorm_sum_smul]
      exact convex_abs_sub_le Finset.univ μ _ _ err (fun i _ => hμnn i) hμsum
        fun i _ hi => by rcases hρi_spec i hi with ⟨_, _, hwin⟩; exact (hwin R ℓ hR hℓ).2.1
    · dsimp only [ρ']
      rw [hdecomp, avgEventAProb_sum_smul, avgEventAProb_sum_smul]
      exact convex_abs_sub_le Finset.univ μ _ _ err (fun i _ => hμnn i) hμsum
        fun i _ hi => by rcases hρi_spec i hi with ⟨_, _, hwin⟩; exact (hwin R ℓ hR hℓ).2.2.1
    · intro F
      rw [integral_holeProcessLaw, integral_holeProcessLaw]
      have hlin : ∀ (T : Fin (Module.finrank ℂ (Fock (Site d.toNat L × Fin 2))) →
            Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
          ((torusSites d L : ℝ))⁻¹ * ∑ x : Site d.toNat L,
            ∑ S : Finset (Site d.toNat L × Fin 2),
              basisProb (∑ i, (μ i : ℂ) • T i) S * F (windowHoleConfig d L R ℓ hR x S) =
          ∑ i, μ i * (((torusSites d L : ℝ))⁻¹ * ∑ x : Site d.toNat L,
            ∑ S : Finset (Site d.toNat L × Fin 2),
              basisProb (T i) S * F (windowHoleConfig d L R ℓ hR x S)) := by
        intro T
        simp_rw [basisProb_sum_smul, Finset.sum_mul, Finset.mul_sum]
        have hswap2 :
            (∑ x : Site d.toNat L, ∑ i, ∑ S : Finset (Site d.toNat L × Fin 2),
              ((torusSites d L : ℝ))⁻¹ * (μ i * basisProb (T i) S * F (windowHoleConfig d L R ℓ hR x S))) =
            ∑ i, ∑ x : Site d.toNat L, ∑ S : Finset (Site d.toNat L × Fin 2),
              ((torusSites d L : ℝ))⁻¹ * (μ i * basisProb (T i) S * F (windowHoleConfig d L R ℓ hR x S)) :=
          Finset.sum_comm
        calc (∑ x : Site d.toNat L, ∑ S : Finset (Site d.toNat L × Fin 2), ∑ i,
                ((torusSites d L : ℝ))⁻¹ *
                  (μ i * basisProb (T i) S * F (windowHoleConfig d L R ℓ hR x S)))
            = ∑ x : Site d.toNat L, ∑ i, ∑ S : Finset (Site d.toNat L × Fin 2),
                ((torusSites d L : ℝ))⁻¹ *
                  (μ i * basisProb (T i) S * F (windowHoleConfig d L R ℓ hR x S)) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ i, ∑ x : Site d.toNat L, ∑ S : Finset (Site d.toNat L × Fin 2),
                ((torusSites d L : ℝ))⁻¹ *
                  (μ i * basisProb (T i) S * F (windowHoleConfig d L R ℓ hR x S)) := hswap2
          _ = ∑ i, ∑ x : Site d.toNat L, ∑ S : Finset (Site d.toNat L × Fin 2),
                μ i * (((torusSites d L : ℝ))⁻¹ *
                  (basisProb (T i) S * F (windowHoleConfig d L R ℓ hR x S))) := by
              refine Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun S _ => by ring
      dsimp only [ρ']
      rw [hdecomp, hlin (fun i => pureState (b i)), hlin ρi]
      refine convex_abs_sub_le Finset.univ μ _ _ (‖F‖ * err) (fun i _ => hμnn i) hμsum ?_
      intro i _ hi
      rcases hρi_spec i hi with ⟨_, _, hwin⟩
      have hspec := (hwin R ℓ hR hℓ).2.2.2 F
      rw [integral_holeProcessLaw, integral_holeProcessLaw] at hspec
      exact hspec

/-! ### Part 5: `theorem_1_2_mean_holes_proved` -/

private lemma polaronR_pos (d : Dim) {U : ℝ} (hU : 0 < U) : 0 < polaronR d U := by
  unfold polaronR exchangeJ
  exact Real.rpow_pos_of_pos (div_pos (by norm_num) hU) _

private lemma polaronR_pow_add_two (d : Dim) {U : ℝ} (hU : 0 < U) :
    polaronR d U ^ (d.toReal + 2) = U / 4 := by
  unfold polaronR exchangeJ
  rw [← Real.rpow_mul (div_nonneg (by norm_num) hU.le)]
  have hd : d.toReal + 2 ≠ 0 := by cases d <;> norm_num [Dim.toReal]
  rw [div_mul_cancel₀ _ hd, Real.rpow_neg_one, inv_div]

private lemma polaronR_rpow_div_U (d : Dim) {U : ℝ} (hU : 0 < U) :
    polaronR d U ^ d.toReal / U = (4 * polaronR d U ^ 2)⁻¹ := by
  have hR := polaronR_pos d hU
  have hpow := polaronR_pow_add_two d hU
  set R := polaronR d U
  have hUeq : U = 4 * (R ^ d.toReal * R ^ 2) := by
    have hadd : R ^ (d.toReal + 2) = R ^ d.toReal * R ^ (2 : ℝ) := Real.rpow_add hR d.toReal 2
    rw [Real.rpow_two] at hadd
    linarith
  have hRd : R ^ d.toReal ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  rw [hUeq, ← mul_assoc, mul_comm (4 : ℝ) (R ^ d.toReal), mul_assoc,
    div_mul_eq_div_div, div_self hRd, one_div]

private lemma int_cast_natAbs_eq_abs (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  cases z with
  | ofNat n => simp
  | negSucc n =>
    simp only [Int.natAbs_negSucc, Int.cast_negSucc, Nat.cast_succ]
    rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) n]), neg_neg]

private lemma card_windowBox_zero (d : Dim) (L : ℕ) [NeZero L] {R ℓ : ℝ}
    (h0 : 0 ≤ ℓ * R) (hlt : ℓ * R < (L : ℝ)) :
    (windowBox d L R ℓ 0).card = (2 * ⌊ℓ * R / 2⌋₊ + 1) ^ d.toNat := by
  set M : ℝ := ℓ * R / 2
  have hM0 : 0 ≤ M := by dsimp [M]; linarith
  set K : ℕ := ⌊M⌋₊
  have hKM : (K : ℝ) ≤ M := Nat.floor_le hM0
  have h2K : 2 * K < L := by
    have hreal : ((2 * K : ℕ) : ℝ) < (L : ℝ) := by
      push_cast; dsimp [M] at hKM; linarith
    exact Nat.cast_lt.mp hreal
  let I : Finset (ZMod L) := Finset.univ.filter fun a : ZMod L => |(torusCoord a : ℝ)| ≤ M
  have hbox : windowBox d L R ℓ 0 = Fintype.piFinset fun _ : Fin d.toNat => I := by
    ext y
    simp [windowBox, I, Fintype.mem_piFinset, M]
  rw [hbox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  let S : Finset ℕ := Finset.range (K + 1) ∪ Finset.Ico (L - K) L
  have hdisj : Disjoint (Finset.range (K + 1)) (Finset.Ico (L - K) L) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_range] at hv1
    simp only [Finset.mem_Ico] at hv2
    omega
  have hScard : S.card = 2 * K + 1 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range, Nat.card_Ico]
    omega
  rw [← hScard]
  refine (Finset.card_bij (fun (v : ℕ) _ => (v : ZMod L)) ?_ ?_ ?_).symm
  · intro v hv
    simp only [S, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hv
    have hvL : v < L := by omega
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← int_cast_natAbs_eq_abs, ← Nat.le_floor_iff hM0]
    unfold torusCoord
    rw [ZMod.val_natCast_of_lt hvL]
    rcases hv with hv1 | ⟨hv2, _⟩
    · have hle : 2 * v ≤ L := by omega
      rw [if_pos hle]
      simp only [Int.natAbs_natCast]
      omega
    · have hgt : ¬(2 * v ≤ L) := by omega
      rw [if_neg hgt]
      have hsub : ((v : ℤ) - (L : ℤ)).natAbs = L - v := by omega
      omega
  · intro v₁ hv₁ v₂ hv₂ heq
    simp only [S, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hv₁ hv₂
    have h1 : v₁ < L := by omega
    have h2 : v₂ < L := by omega
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
  · intro a ha
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [← int_cast_natAbs_eq_abs, ← Nat.le_floor_iff hM0] at ha
    refine ⟨a.val, ?_, ZMod.natCast_zmod_val a⟩
    have haL : a.val < L := ZMod.val_lt a
    simp only [S, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    unfold torusCoord at ha
    split_ifs at ha with hle
    · left
      simp only [Int.natAbs_natCast] at ha
      omega
    · right
      have hsub : ((a.val : ℤ) - (L : ℤ)).natAbs = L - a.val := by omega
      omega

private lemma stateExpect_doubleOp_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) {ρ : Module.End ℂ (Fock (V × Fin 2))} (hpos : ρ.IsPositive) :
    0 ≤ stateExpect (doubleOp x) ρ := by
  have hS : ρ.IsSymmetric := hpos.1
  let hn : Module.finrank ℂ (Fock (V × Fin 2)) = Module.finrank ℂ (Fock (V × Fin 2)) := rfl
  rw [spectral_decomp ρ hS, stateExpect_sum_right]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (eigenvalues_nonneg ρ hpos hS i) ?_
  rw [stateExpect_pureState, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun S _ => ?_
  rw [doubleOp_apply]
  split_ifs
  · rw [complex_inner_self, Complex.ofReal_re]
    exact sq_nonneg _
  · simp

private lemma stateExpect_doubleOp_eq_zero_of_projected {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) {ρ : Module.End ℂ (Fock (V × Fin 2))}
    (hrange : LinearMap.range ρ ≤ projectedSpace V) :
    stateExpect (doubleOp x) ρ = 0 := by
  have hmul : doubleOp x * ρ = 0 := by
    ext1 v
    ext S
    change doubleOp x (ρ v) S = 0
    rw [doubleOp_apply]
    split_ifs with hboth
    · exact hrange ⟨v, rfl⟩ S fun hnd => hnd x hboth
    · rfl
  unfold stateExpect
  rw [hmul, map_zero, Complex.zero_re]

/-- Mean window count for Hubbard ground states and all projected states in
the indicated electron sector. Double occupation vanishes on the projected sector. -/
theorem theorem_1_2_mean_holes_proved (d : Dim) (c : ℝ) (hc : 0 < c)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (U : ℕ → ℝ) (hU : ∀ n, 0 < U n) (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (hstate : (∀ n, IsHubbardGround d (L n) (U n) (h n) (ρ n)) ∨
      (∀ n, (ρ n).IsPositive ∧ LinearMap.trace ℂ _ (ρ n) = 1 ∧
        LinearMap.range (ρ n) ≤ projectedSpace (Site d.toNat (L n)) ⊓
          electronSector (Site d.toNat (L n) × Fin 2) (torusSites d (L n) - h n)))
    (hR : Tendsto (fun n => polaronR d (U n)) atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / polaronR d (U n)) atTop atTop)
    (hc_lim : Tendsto (fun n => holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) atTop (𝓝 c))
    (ℓ : ℝ) (hℓ : 0 < ℓ) :
    Tendsto (fun n => avgWindowEmptyCount d (L n) (polaronR d (U n)) ℓ (ρ n))
      atTop (𝓝 (c * ℓ ^ d.toNat)) := by
  have _ := hc
  have _ := hL
  let R : ℕ → ℝ := fun n => polaronR d (U n)
  have hRpos : ∀ n, 0 < R n := fun n => polaronR_pos d (hU n)
  have hW_lim : Tendsto (fun n => ((windowBox d (L n) (R n) ℓ 0).card : ℝ) / R n ^ d.toReal)
      atTop (𝓝 (ℓ ^ d.toNat)) := by
    let f : ℕ → ℝ := fun n => ((2 * ⌊ℓ * R n / 2⌋₊ + 1 : ℕ) : ℝ) / R n
    have hf_lim : Tendsto f atTop (𝓝 ℓ) := by
      have hinv : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR
      have hlo : Tendsto (fun n => ℓ - (R n)⁻¹) atTop (𝓝 ℓ) := by
        simpa using tendsto_const_nhds.sub hinv
      have hhi : Tendsto (fun n => ℓ + (R n)⁻¹) atTop (𝓝 ℓ) := by
        simpa using tendsto_const_nhds.add hinv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
      · intro n
        dsimp only [f]
        have hfl := Nat.lt_floor_add_one (ℓ * R n / 2)
        have hpos := hRpos n
        have h1 : ℓ * R n - 1 ≤ ((2 * ⌊ℓ * R n / 2⌋₊ + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        have hdiv : (ℓ * R n - 1) / R n ≤ ((2 * ⌊ℓ * R n / 2⌋₊ + 1 : ℕ) : ℝ) / R n :=
          div_le_div_of_nonneg_right h1 hpos.le
        have hrew : (ℓ * R n - 1) / R n = ℓ - (R n)⁻¹ := by
          field_simp [hpos.ne']
        rwa [hrew] at hdiv
      · intro n
        dsimp only [f]
        have hfl := Nat.floor_le (div_nonneg (mul_nonneg hℓ.le (hRpos n).le) (by norm_num : (0 : ℝ) ≤ 2))
        have hpos := hRpos n
        have : ((2 * ⌊ℓ * R n / 2⌋₊ + 1 : ℕ) : ℝ) ≤ ℓ * R n + 1 := by
          push_cast; linarith
        have hdiv : ((2 * ⌊ℓ * R n / 2⌋₊ + 1 : ℕ) : ℝ) / R n ≤ (ℓ * R n + 1) / R n :=
          div_le_div_of_nonneg_right this hpos.le
        have hrew : (ℓ * R n + 1) / R n = ℓ + (R n)⁻¹ := by
          field_simp [hpos.ne']
        rwa [hrew] at hdiv
    have hfpow : Tendsto (fun n => f n ^ d.toNat) atTop (𝓝 (ℓ ^ d.toNat)) := hf_lim.pow d.toNat
    refine hfpow.congr' ?_
    filter_upwards [hLR.eventually_gt_atTop ℓ] with n hn
    have hlt : ℓ * R n < (L n : ℝ) := (lt_div_iff₀ (hRpos n)).mp hn
    rw [card_windowBox_zero d (L n) (mul_nonneg hℓ.le (hRpos n).le) hlt]
    rw [dim_toReal_eq, Real.rpow_natCast]
    dsimp only [f]
    rw [Nat.cast_pow, div_pow]
  let D : ℕ → ℝ := fun n =>
    R n ^ d.toReal * (∑ x : Site d.toNat (L n), stateExpect (doubleOp x) (ρ n)) /
      (torusSites d (L n) : ℝ)
  have hD_lim : Tendsto D atTop (𝓝 0) := by
    rcases hstate with hHub | hTJ
    · have hupper : Tendsto (fun n => 2 * d.toReal * (4 * R n ^ 2)⁻¹) atTop (𝓝 0) := by
        have hsq : Tendsto (fun n => R n ^ 2) atTop atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro b
          obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp hR) (max 1 b)
          exact ⟨N, fun n hn => by
            have h1 := hN n hn
            have hle1 : 1 ≤ R n := (le_max_left 1 b).trans h1
            have hleb : b ≤ R n := (le_max_right 1 b).trans h1
            nlinarith⟩
        have h4 : Tendsto (fun n => 4 * R n ^ 2) atTop atTop :=
          Tendsto.const_mul_atTop (by norm_num) hsq
        have hinv : Tendsto (fun n => (4 * R n ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp h4
        simpa using hinv.const_mul (2 * d.toReal)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
      · intro n
        dsimp only [D]
        exact div_nonneg (mul_nonneg (Real.rpow_nonneg (hRpos n).le _)
          (Finset.sum_nonneg fun x _ => stateExpect_doubleOp_nonneg x (hHub n).1))
          (torusSites_pos d (L n)).le
      · intro n
        dsimp only [D]
        have hbd := hubbard_ground_double_le d (L n) (hU n) (h n) (hh n).2 (ρ n) (hHub n)
        have hNpos := torusSites_pos d (L n)
        calc R n ^ d.toReal * (∑ x, stateExpect (doubleOp x) (ρ n)) / (torusSites d (L n) : ℝ)
            ≤ R n ^ d.toReal * (2 * d.toReal * (torusSites d (L n) : ℝ) / U n) /
                (torusSites d (L n) : ℝ) := by
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg (hRpos n).le _)) hNpos.le
          _ = 2 * d.toReal * (R n ^ d.toReal / U n) := by
              field_simp [hNpos.ne']
          _ = 2 * d.toReal * (4 * R n ^ 2)⁻¹ := by
              rw [polaronR_rpow_div_U d (hU n)]
    · have hD0 : D = fun _ => 0 := by
        ext n
        dsimp only [D]
        have hsum0 : ∑ x : Site d.toNat (L n), stateExpect (doubleOp x) (ρ n) = 0 :=
          Finset.sum_eq_zero fun x _ =>
            stateExpect_doubleOp_eq_zero_of_projected x ((hTJ n).2.2.trans inf_le_left)
        simp [hsum0]
      rw [hD0]
      exact tendsto_const_nhds
  have heq : ∀ n, avgWindowEmptyCount d (L n) (R n) ℓ (ρ n) =
      (((windowBox d (L n) (R n) ℓ 0).card : ℝ) / R n ^ d.toReal) *
        (holeDensity d (L n) (h n) * R n ^ d.toReal + D n) := by
    intro n
    have hpos : (ρ n).IsPositive := hstate.elim (fun hH => (hH n).1) (fun hT => (hT n).1)
    have htr : LinearMap.trace ℂ _ (ρ n) = 1 :=
      hstate.elim (fun hH => (hH n).2.1) (fun hT => (hT n).2.1)
    have hrange : LinearMap.range (ρ n) ≤
        electronSector (Site d.toNat (L n) × Fin 2) (torusSites d (L n) - h n) :=
      hstate.elim (fun hH => (hH n).2.2.1) (fun hT => (hT n).2.2.trans inf_le_right)
    rw [avgWindowEmptyCount_eq d (L n) (R n) ℓ (h n) (hh n).2 (ρ n) hpos htr hrange]
    have hRd : R n ^ d.toReal ≠ 0 := (Real.rpow_pos_of_pos (hRpos n) _).ne'
    have hNne : (torusSites d (L n) : ℝ) ≠ 0 := (torusSites_pos d (L n)).ne'
    dsimp only [D]
    field_simp [hRd, hNne]
  have hprod : Tendsto
      (fun n => (((windowBox d (L n) (R n) ℓ 0).card : ℝ) / R n ^ d.toReal) *
        (holeDensity d (L n) (h n) * R n ^ d.toReal + D n))
      atTop (𝓝 (ℓ ^ d.toNat * (c + 0))) :=
    hW_lim.mul (hc_lim.add hD_lim)
  have hgoal : ℓ ^ d.toNat * (c + 0) = c * ℓ ^ d.toNat := by ring
  rw [hgoal] at hprod
  exact hprod.congr fun n => (heq n).symm

/-! ### Part 6: `consistency_sequences_exist_proved` -/

private lemma polaronR_of_four_mul_rpow (d : Dim) {R : ℝ} (hR : 0 < R) :
    polaronR d (4 * R ^ (d.toReal + 2)) = R := by
  unfold polaronR exchangeJ
  have h1 : 4 / (4 * R ^ (d.toReal + 2)) = (R ^ (d.toReal + 2))⁻¹ := by
    rw [div_mul_eq_div_div, div_self (by norm_num), one_div]
  rw [h1, ← Real.rpow_neg hR.le, ← Real.rpow_mul hR.le]
  have hd : d.toReal + 2 ≠ 0 := by cases d <;> norm_num [Dim.toReal]
  have hexp : -(d.toReal + 2) * (-(1 : ℝ) / (d.toReal + 2)) = 1 := by
    field_simp [hd]
  rw [hexp, Real.rpow_one]

/-- **`consistency_sequences_exist_proved` (non-vacuousness of Theorems 1.1 and 1.2).** -/
theorem consistency_sequences_exist_proved (d : Dim) (c : ℝ) (hc : 0 < c) :
    (∃ (L : ℕ → ℕ) (_ : ∀ n, NeZero (L n)) (U : ℕ → ℝ) (h : ℕ → ℕ)
      (ρH ρTJ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2))),
      (∀ n, IsEvenTorusSize (L n)) ∧ (∀ n, 0 < U n) ∧ (∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n)) ∧
      (∀ n, IsHubbardGround d (L n) (U n) (h n) (ρH n)) ∧
      (∀ n, IsTJGround d (L n) (U n) (h n) (ρTJ n)) ∧
      Tendsto (fun n => polaronR d (U n)) atTop atTop ∧
      Tendsto (fun n => (L n : ℝ) / polaronR d (U n)) atTop atTop ∧
      Tendsto (fun n => holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) atTop (𝓝 c)) ∧
    (∃ (L : ℕ → ℕ) (_ : ∀ n, NeZero (L n)) (h : ℕ → ℕ)
      (ρInf : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2))),
      (∀ n, IsEvenTorusSize (L n)) ∧ (∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n)) ∧
      (∀ n, IsInfUGround d (L n) (h n) (ρInf n)) ∧
      Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (L n : ℝ) * (holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal)) atTop atTop) := by
  constructor
  · -- Part 1: finite c > 0
    let M : ℝ := max 10 (c + 1)
    have hM10 : 10 ≤ M := le_max_left _ _
    have hMc : c + 1 ≤ M := le_max_right _ _
    let R : ℕ → ℝ := fun n => (n : ℝ) + M
    have hRpos : ∀ n, 0 < R n := fun n => by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hRge1 : ∀ n, 1 ≤ R n := fun n => by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hc_lt_Rd : ∀ n, c < R n ^ d.toNat := by
      intro n
      have h1 : c < R n := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : R n ≤ R n ^ d.toNat := by
        calc R n = R n ^ 1 := (pow_one _).symm
          _ ≤ R n ^ d.toNat := pow_le_pow_right₀ (hRge1 n) (by linarith [dim_two_le d])
      exact h1.trans_le h2
    let U : ℕ → ℝ := fun n => 4 * R n ^ (d.toReal + 2)
    have hUpos : ∀ n, 0 < U n := fun n =>
      mul_pos (by norm_num) (Real.rpow_pos_of_pos (hRpos n) _)
    have hpolR : ∀ n, polaronR d (U n) = R n := fun n => polaronR_of_four_mul_rpow d (hRpos n)
    let L : ℕ → ℕ := fun n => 2 * (⌈((n : ℝ) + 1) * R n⌉₊ + 2)
    have hL_even : ∀ n, IsEvenTorusSize (L n) := fun n =>
      ⟨by dsimp [L]; omega, ⟨⌈((n : ℝ) + 1) * R n⌉₊ + 2, by dsimp [L]; ring⟩⟩
    haveI hL_ne : ∀ n, NeZero (L n) := fun n => ⟨by have := (hL_even n).1; omega⟩
    let h : ℕ → ℕ := fun n => max 1 ⌊c * (torusSites d (L n) : ℝ) / R n ^ d.toNat⌋₊
    have hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n) := by
      intro n
      refine ⟨le_max_left _ _, max_le ?_ ?_⟩
      · unfold torusSites
        exact Nat.one_le_pow _ _ (NeZero.pos (L n))
      · have hle_real : c * (torusSites d (L n) : ℝ) / R n ^ d.toNat ≤ (torusSites d (L n) : ℝ) := by
          rw [div_le_iff₀ (pow_pos (hRpos n) _), mul_comm (torusSites d (L n) : ℝ) (R n ^ d.toNat)]
          exact mul_le_mul_of_nonneg_right (hc_lt_Rd n).le (torusSites_pos d (L n)).le
        exact Nat.floor_le_of_le hle_real
    have hexH : ∀ n, ∃ ρ, IsHubbardGround d (L n) (U n) (h n) ρ := by
      intro n
      obtain ⟨ψ, hψ, h1⟩ := exists_unit_projected_sector (V := Site d.toNat (L n))
        (n := torusSites d (L n) - h n) (by rw [card_site]; exact Nat.sub_le _ _)
      exact exists_groundState _ _ ⟨ψ, hψ.2, h1⟩
    have hexTJ : ∀ n, ∃ ρ, IsTJGround d (L n) (U n) (h n) ρ := by
      intro n
      exact exists_groundState _ _ (exists_unit_projected_sector (V := Site d.toNat (L n))
        (n := torusSites d (L n) - h n) (by rw [card_site]; exact Nat.sub_le _ _))
    refine ⟨L, hL_ne, U, h, fun n => (hexH n).choose, fun n => (hexTJ n).choose,
      hL_even, hUpos, hh, fun n => (hexH n).choose_spec, fun n => (hexTJ n).choose_spec,
      ?_, ?_, ?_⟩
    · simp_rw [hpolR]
      exact tendsto_atTop_mono (fun n : ℕ => by dsimp [R]; linarith [hM10]) tendsto_natCast_atTop_atTop
    · simp_rw [hpolR]
      have hge : ∀ n : ℕ, (n : ℝ) ≤ (L n : ℝ) / R n := by
        intro n
        rw [le_div_iff₀ (hRpos n)]
        have hceil := Nat.le_ceil (((n : ℝ) + 1) * R n)
        have hLcast : 2 * (((n : ℝ) + 1) * R n) ≤ (L n : ℝ) := by
          dsimp [L]; push_cast; linarith
        nlinarith [hRpos n]
      exact tendsto_atTop_mono hge tendsto_natCast_atTop_atTop
    · simp_rw [hpolR]
      have hLR_top : Tendsto (fun n => (L n : ℝ) / R n) atTop atTop := by
        have hge : ∀ n : ℕ, (n : ℝ) ≤ (L n : ℝ) / R n := by
          intro n
          rw [le_div_iff₀ (hRpos n)]
          have hceil := Nat.le_ceil (((n : ℝ) + 1) * R n)
          have hLcast : 2 * (((n : ℝ) + 1) * R n) ≤ (L n : ℝ) := by
            dsimp [L]; push_cast; linarith
          nlinarith [hRpos n]
        exact tendsto_atTop_mono hge tendsto_natCast_atTop_atTop
      have hRL_zero : Tendsto (fun n => (R n / (L n : ℝ)) ^ d.toNat) atTop (𝓝 0) := by
        have hinv : Tendsto (fun n => ((L n : ℝ) / R n)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hLR_top
        have hpow : Tendsto (fun n => (((L n : ℝ) / R n)⁻¹) ^ d.toNat) atTop (𝓝 (0 ^ d.toNat)) :=
          hinv.pow d.toNat
        have h0 : (0 : ℝ) ^ d.toNat = 0 := zero_pow (by have := dim_two_le d; omega)
        rw [h0] at hpow
        exact hpow.congr fun n => by rw [inv_div]
      have hev_h : ∀ᶠ n in atTop,
          h n = ⌊c * (torusSites d (L n) : ℝ) / R n ^ d.toNat⌋₊ := by
        filter_upwards [hLR_top.eventually_ge_atTop (max 1 (c⁻¹ + 1))] with n hn
        have h1 : 1 ≤ (L n : ℝ) / R n := (le_max_left _ _).trans hn
        have h2 : c⁻¹ + 1 ≤ (L n : ℝ) / R n := (le_max_right _ _).trans hn
        have hpow_ge : (L n : ℝ) / R n ≤ ((L n : ℝ) / R n) ^ d.toNat := by
          calc (L n : ℝ) / R n = ((L n : ℝ) / R n) ^ 1 := (pow_one _).symm
            _ ≤ ((L n : ℝ) / R n) ^ d.toNat :=
                pow_le_pow_right₀ h1 (by have := dim_two_le d; omega)
        have hge1 : 1 ≤ c * (torusSites d (L n) : ℝ) / R n ^ d.toNat := by
          have heq : c * (torusSites d (L n) : ℝ) / R n ^ d.toNat =
              c * ((L n : ℝ) / R n) ^ d.toNat := by
            unfold torusSites; push_cast; rw [div_pow, mul_div_assoc]
          rw [heq]
          have hcinv : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
          nlinarith [hpow_ge]
        exact max_eq_right (Nat.le_floor (by simpa using hge1))
      have hlo : Tendsto (fun n => c - (R n / (L n : ℝ)) ^ d.toNat) atTop (𝓝 c) := by
        simpa using tendsto_const_nhds.sub hRL_zero
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [hev_h] with n hn
        rw [hn]
        unfold holeDensity
        rw [dim_toReal_eq, Real.rpow_natCast]
        have hfl := Nat.lt_floor_add_one (c * (torusSites d (L n) : ℝ) / R n ^ d.toNat)
        have hNpos := torusSites_pos d (L n)
        have hRdpos := pow_pos (hRpos n) d.toNat
        have hrew : (R n / (L n : ℝ)) ^ d.toNat = R n ^ d.toNat / (torusSites d (L n) : ℝ) := by
          unfold torusSites; push_cast; rw [div_pow]
        rw [hrew]
        have hmul : (c * (torusSites d (L n) : ℝ) / R n ^ d.toNat - 1) *
            (R n ^ d.toNat / (torusSites d (L n) : ℝ)) ≤
            ((⌊c * (torusSites d (L n) : ℝ) / R n ^ d.toNat⌋₊ : ℕ) : ℝ) *
              (R n ^ d.toNat / (torusSites d (L n) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hRdpos.le hNpos.le)
        have hlhs : (c * (torusSites d (L n) : ℝ) / R n ^ d.toNat - 1) *
            (R n ^ d.toNat / (torusSites d (L n) : ℝ)) =
            c - R n ^ d.toNat / (torusSites d (L n) : ℝ) := by
          field_simp [hNpos.ne', hRdpos.ne']
        have hrhs : ((⌊c * (torusSites d (L n) : ℝ) / R n ^ d.toNat⌋₊ : ℕ) : ℝ) *
            (R n ^ d.toNat / (torusSites d (L n) : ℝ)) =
            ((⌊c * (torusSites d (L n) : ℝ) / R n ^ d.toNat⌋₊ : ℕ) : ℝ) /
              (torusSites d (L n) : ℝ) * R n ^ d.toNat := by ring
        linarith
      · filter_upwards [hev_h] with n hn
        rw [hn]
        unfold holeDensity
        rw [dim_toReal_eq, Real.rpow_natCast]
        have hNpos := torusSites_pos d (L n)
        have hRdpos := pow_pos (hRpos n) d.toNat
        have hfl := Nat.floor_le (div_nonneg (mul_nonneg hc.le hNpos.le) hRdpos.le)
        have hmul := mul_le_mul_of_nonneg_right hfl (div_nonneg hRdpos.le hNpos.le)
        have hsimp : c * (torusSites d (L n) : ℝ) / R n ^ d.toNat *
            (R n ^ d.toNat / (torusSites d (L n) : ℝ)) = c := by
          field_simp [hNpos.ne', hRdpos.ne']
        linarith [show ((⌊c * (torusSites d (L n) : ℝ) / R n ^ d.toNat⌋₊ : ℕ) : ℝ) /
            (torusSites d (L n) : ℝ) * R n ^ d.toNat =
            ((⌊c * (torusSites d (L n) : ℝ) / R n ^ d.toNat⌋₊ : ℕ) : ℝ) *
              (R n ^ d.toNat / (torusSites d (L n) : ℝ)) by ring]
  · -- Part 2: U = ∞
    let L : ℕ → ℕ := fun n => 2 * (n + 10) ^ 2 + 4
    have hL_even : ∀ n, IsEvenTorusSize (L n) := fun n =>
      ⟨by dsimp [L]; omega, ⟨(n + 10) ^ 2 + 2, by dsimp [L]; ring⟩⟩
    haveI hL_ne : ∀ n, NeZero (L n) := fun n => ⟨by have := (hL_even n).1; omega⟩
    let h : ℕ → ℕ := fun n => (n + 10) ^ d.toNat
    have hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n) := by
      intro n
      refine ⟨Nat.one_le_pow _ _ (by omega), ?_⟩
      unfold torusSites
      apply Nat.pow_le_pow_left
      dsimp [L]
      nlinarith
    have hexInf : ∀ n, ∃ ρ, IsInfUGround d (L n) (h n) ρ := by
      intro n
      exact exists_groundState _ _ (exists_unit_projected_sector (V := Site d.toNat (L n))
        (n := torusSites d (L n) - h n) (by rw [card_site]; exact Nat.sub_le _ _))
    refine ⟨L, hL_ne, h, fun n => (hexInf n).choose, hL_even, hh,
      fun n => (hexInf n).choose_spec, ?_, ?_⟩
    · have hinv : Tendsto (fun n : ℕ => (((n : ℝ) + 10)⁻¹) ^ d.toNat) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 10) atTop atTop :=
          tendsto_atTop_mono (fun n : ℕ => by linarith) tendsto_natCast_atTop_atTop
        have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 10)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp h1
        have h3 := h2.pow d.toNat
        have h0 : (0 : ℝ) ^ d.toNat = 0 := zero_pow (by have := dim_two_le d; omega)
        rwa [h0] at h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv ?_ ?_
      · intro n
        unfold holeDensity
        exact div_nonneg (Nat.cast_nonneg _) (torusSites_pos d (L n)).le
      · intro n
        unfold holeDensity torusSites
        dsimp only [h]
        push_cast
        rw [← div_pow]
        apply pow_le_pow_left₀ (div_nonneg (by positivity) (Nat.cast_nonneg _))
        have hLge : ((n : ℝ) + 10) ^ 2 ≤ (L n : ℝ) := by
          dsimp [L]; push_cast; nlinarith
        have hpos : (0 : ℝ) < (n : ℝ) + 10 := by positivity
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (L n : ℝ)), inv_mul_eq_div,
          le_div_iff₀ hpos]
        nlinarith
    · have hsim : ∀ n, (L n : ℝ) * (holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal) =
          (n : ℝ) + 10 := by
        intro n
        unfold holeDensity torusSites
        dsimp only [h]
        push_cast
        rw [← div_pow, ← Real.rpow_natCast, ← dim_toReal_eq,
          ← Real.rpow_mul (div_nonneg (by positivity) (Nat.cast_nonneg _)),
          mul_one_div_cancel (dim_pos d).ne', Real.rpow_one]
        have hLpos : (0 : ℝ) < (L n : ℝ) := Nat.cast_pos.mpr (NeZero.pos (L n))
        exact mul_div_cancel₀ _ hLpos.ne'
      simp_rw [hsim]
      exact tendsto_atTop_mono (fun n : ℕ => by linarith) tendsto_natCast_atTop_atTop

/-- **`theorem_1_2_mean_holes_inf_proved` proved directly from `hubbard_ground_double_le` + `avgWindowEmptyCount_eq`.** -/
theorem theorem_1_2_mean_holes_inf_proved (d : Dim)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (hstate : (∃ (U : ℕ → ℝ), (∀ n, 0 < U n) ∧
        Tendsto (fun n => holeDensity d (L n) (h n) * U n) atTop atTop ∧
        (∀ n, IsHubbardGround d (L n) (U n) (h n) (ρ n))) ∨
      (∀ n, (ρ n).IsPositive ∧ LinearMap.trace ℂ _ (ρ n) = 1 ∧
        LinearMap.range (ρ n) ≤ projectedSpace (Site d.toNat (L n)) ⊓
          electronSector (Site d.toNat (L n) × Fin 2) (torusSites d (L n) - h n)))
    (hδ : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 0))
    (hLδ : Tendsto (fun n => (L n : ℝ) * (holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal)) atTop atTop)
    (ℓ : ℝ) (hℓ : 0 < ℓ) :
    Tendsto (fun n => avgWindowEmptyCount d (L n)
        ((holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) ℓ (ρ n))
      atTop (𝓝 (ℓ ^ d.toNat)) := by
  have _ := hL
  let δ : ℕ → ℝ := fun n => holeDensity d (L n) (h n)
  have hδpos : ∀ n, 0 < δ n := fun n => by
    dsimp [δ]; unfold holeDensity
    exact div_pos (Nat.cast_pos.mpr (by have := (hh n).1; omega)) (torusSites_pos d (L n))
  let R : ℕ → ℝ := fun n => (δ n) ^ (-(1 : ℝ) / d.toReal)
  have hRpos : ∀ n, 0 < R n := fun n => Real.rpow_pos_of_pos (hδpos n) _
  have hδRd : ∀ n, δ n * R n ^ d.toReal = 1 := fun n => by
    dsimp [R]
    rw [← Real.rpow_mul (hδpos n).le]
    have hdne : d.toReal ≠ 0 := (dim_pos d).ne'
    have hexp : -(1 : ℝ) / d.toReal * d.toReal = -1 := by field_simp
    rw [hexp, Real.rpow_neg_one, mul_inv_cancel₀ (hδpos n).ne']
  have hR_top : Tendsto R atTop atTop := by
    have hpow0 : Tendsto (fun n => (δ n) ^ ((1 : ℝ) / d.toReal)) atTop (𝓝 0) := by
      have h1 := (Real.continuousAt_rpow_const (0 : ℝ) ((1 : ℝ) / d.toReal)
        (Or.inr (div_nonneg zero_le_one (dim_pos d).le))).tendsto.comp hδ
      rwa [Real.zero_rpow (div_ne_zero one_ne_zero (dim_pos d).ne')] at h1
    have hpos_ev : ∀ᶠ n in atTop, 0 < (δ n) ^ ((1 : ℝ) / d.toReal) :=
      Eventually.of_forall fun n => Real.rpow_pos_of_pos (hδpos n) _
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow0 hpos_ev)
    refine hinv.congr fun n => ?_
    dsimp [R]
    rw [neg_div, Real.rpow_neg (hδpos n).le]
  have hLR : Tendsto (fun n => (L n : ℝ) / R n) atTop atTop := by
    refine hLδ.congr fun n => ?_
    dsimp [R, δ]
    rw [neg_div, Real.rpow_neg (hδpos n).le, div_inv_eq_mul]
  have hW_lim : Tendsto (fun n => ((windowBox d (L n) (R n) ℓ 0).card : ℝ) / R n ^ d.toReal)
      atTop (𝓝 (ℓ ^ d.toNat)) := by
    let f : ℕ → ℝ := fun n => ((2 * ⌊ℓ * R n / 2⌋₊ + 1 : ℕ) : ℝ) / R n
    have hf_lim : Tendsto f atTop (𝓝 ℓ) := by
      have hinv : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR_top
      have hlo : Tendsto (fun n => ℓ - (R n)⁻¹) atTop (𝓝 ℓ) := by
        simpa using tendsto_const_nhds.sub hinv
      have hhi : Tendsto (fun n => ℓ + (R n)⁻¹) atTop (𝓝 ℓ) := by
        simpa using tendsto_const_nhds.add hinv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
      · intro n
        dsimp only [f]
        have hfl := Nat.lt_floor_add_one (ℓ * R n / 2)
        have hpos := hRpos n
        have h1 : ℓ * R n - 1 ≤ ((2 * ⌊ℓ * R n / 2⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hdiv := div_le_div_of_nonneg_right h1 hpos.le
        have hrew : (ℓ * R n - 1) / R n = ℓ - (R n)⁻¹ := by field_simp [hpos.ne']
        rwa [hrew] at hdiv
      · intro n
        dsimp only [f]
        have hfl := Nat.floor_le (div_nonneg (mul_nonneg hℓ.le (hRpos n).le) (by norm_num : (0 : ℝ) ≤ 2))
        have hpos := hRpos n
        have h1 : ((2 * ⌊ℓ * R n / 2⌋₊ + 1 : ℕ) : ℝ) ≤ ℓ * R n + 1 := by push_cast; linarith
        have hdiv := div_le_div_of_nonneg_right h1 hpos.le
        have hrew : (ℓ * R n + 1) / R n = ℓ + (R n)⁻¹ := by field_simp [hpos.ne']
        rwa [hrew] at hdiv
    have hfpow : Tendsto (fun n => f n ^ d.toNat) atTop (𝓝 (ℓ ^ d.toNat)) := hf_lim.pow d.toNat
    refine hfpow.congr' ?_
    filter_upwards [hLR.eventually_gt_atTop ℓ] with n hn
    have hlt : ℓ * R n < (L n : ℝ) := (lt_div_iff₀ (hRpos n)).mp hn
    rw [card_windowBox_zero d (L n) (mul_nonneg hℓ.le (hRpos n).le) hlt,
      dim_toReal_eq, Real.rpow_natCast]
    dsimp only [f]
    rw [Nat.cast_pow, div_pow]
  let D : ℕ → ℝ := fun n =>
    R n ^ d.toReal * (∑ x : Site d.toNat (L n), stateExpect (doubleOp x) (ρ n)) /
      (torusSites d (L n) : ℝ)
  have hD_lim : Tendsto D atTop (𝓝 0) := by
    rcases hstate with ⟨U, hU, hδU, hHub⟩ | hProj
    · have hupper : Tendsto (fun n => 2 * d.toReal * (δ n * U n)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hδU).const_mul (2 * d.toReal)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
      · intro n
        dsimp only [D]
        exact div_nonneg (mul_nonneg (Real.rpow_nonneg (hRpos n).le _)
          (Finset.sum_nonneg fun x _ => stateExpect_doubleOp_nonneg x (hHub n).1))
          (torusSites_pos d (L n)).le
      · intro n
        dsimp only [D]
        have hbd := hubbard_ground_double_le d (L n) (hU n) (h n) (hh n).2 (ρ n) (hHub n)
        have hNpos := torusSites_pos d (L n)
        have hRd_eq : R n ^ d.toReal = (δ n)⁻¹ := by
          have := hδRd n
          exact eq_inv_of_mul_eq_one_right this
        calc R n ^ d.toReal * (∑ x, stateExpect (doubleOp x) (ρ n)) / (torusSites d (L n) : ℝ)
            ≤ R n ^ d.toReal * (2 * d.toReal * (torusSites d (L n) : ℝ) / U n) /
                (torusSites d (L n) : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg (hRpos n).le _)) hNpos.le
          _ = 2 * d.toReal * (δ n * U n)⁻¹ := by
              rw [hRd_eq]
              have hδne := (hδpos n).ne'
              have hUne := (hU n).ne'
              field_simp [hNpos.ne']
    · have hD0 : D = fun _ => 0 := by
        ext n
        dsimp only [D]
        have hsum0 : ∑ x : Site d.toNat (L n), stateExpect (doubleOp x) (ρ n) = 0 :=
          Finset.sum_eq_zero fun x _ =>
            stateExpect_doubleOp_eq_zero_of_projected x ((hProj n).2.2.trans inf_le_left)
        simp [hsum0]
      rw [hD0]
      exact tendsto_const_nhds
  have hprod : Tendsto (fun n => (((windowBox d (L n) (R n) ℓ 0).card : ℝ) / R n ^ d.toReal) *
      (1 + D n)) atTop (𝓝 (ℓ ^ d.toNat * (1 + 0))) :=
    hW_lim.mul (tendsto_const_nhds.add hD_lim)
  rw [add_zero, mul_one] at hprod
  refine hprod.congr fun n => ?_
  have hpos : (ρ n).IsPositive := by
    rcases hstate with ⟨U, _, _, hHub⟩ | hProj
    · exact (hHub n).1
    · exact (hProj n).1
  have htr : LinearMap.trace ℂ _ (ρ n) = 1 := by
    rcases hstate with ⟨U, _, _, hHub⟩ | hProj
    · exact (hHub n).2.1
    · exact (hProj n).2.1
  have hrange : LinearMap.range (ρ n) ≤
      electronSector (Site d.toNat (L n) × Fin 2) (torusSites d (L n) - h n) := by
    rcases hstate with ⟨U, _, _, hHub⟩ | hProj
    · exact (hHub n).2.2.1
    · exact (hProj n).2.2.trans inf_le_right
  rw [avgWindowEmptyCount_eq d (L n) (R n) ℓ (h n) (hh n).2 (ρ n) hpos htr hrange]
  have hRdpos : 0 < R n ^ d.toReal := Real.rpow_pos_of_pos (hRpos n) _
  have h1 : δ n * R n ^ d.toReal = 1 := hδRd n
  dsimp only [D, δ] at h1 ⊢
  rw [← h1]
  field_simp [hRdpos.ne']

end HubbardFerro.Hubbard
