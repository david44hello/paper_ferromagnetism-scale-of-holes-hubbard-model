-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Defs
public import HubbardFerro.Holes.TraceNorm
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.Prokhorov

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Section 4.2. Finite fermion states and the determinantal point process

Establishes:
- `dpp_exists_unique_proved` (and `hook_D7_dpp_correlation_uniqueness`): existence and uniqueness of the
  determinantal point process of `1(-Δ < m)` on `[-ℓ/2, ℓ/2]^d`
- Finite-dimensional Slater / Wick determinant identity on `Fock ι` for quasi-free states
- Finite Slater approximations and compactness on `PointConfig d ℓ`
- Convergence in law from convergence of factorial moments with a uniform growth bound
-/

@[expose] public section

noncomputable section

namespace HubbardFerro.Holes

open Filter Topology MeasureTheory HubbardCoexistence
open HubbardTexture (Mom)
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal NNReal BoundedContinuousFunction

/-! ### CAR algebra and Wick's determinant identity on `Fock ι` -/

private lemma orbSign_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (k i : ι) :
    orbSign k i * orbSign k i = 1 := by
  unfold orbSign
  split_ifs <;> norm_num

private lemma orbSign_mul_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    orbSign i j * orbSign j i = -1 := by
  unfold orbSign
  have hne : Fintype.equivFin ι i ≠ Fintype.equivFin ι j :=
    fun h => hij ((Fintype.equivFin ι).injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h, if_neg (not_lt.mpr h.le)]; norm_num
  · rw [if_neg (not_lt.mpr h.le), if_pos h]; norm_num

private lemma orbSign_add_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    orbSign i j + orbSign j i = 0 := by
  unfold orbSign
  have hne : Fintype.equivFin ι i ≠ Fintype.equivFin ι j :=
    fun h => hij ((Fintype.equivFin ι).injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h, if_neg (not_lt.mpr h.le)]; norm_num
  · rw [if_neg (not_lt.mpr h.le), if_pos h]; norm_num

private lemma jwSign_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (S : Finset ι) :
    jwSign i S * jwSign i S = 1 := by
  unfold jwSign
  rw [← Finset.prod_mul_distrib]
  simp [orbSign_sq]

private lemma jwSign_insert {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι} {S : Finset ι}
    (hk : k ∉ S) (i : ι) :
    jwSign i (insert k S) = orbSign k i * jwSign i S := by
  unfold jwSign
  exact Finset.prod_insert hk

private def createExplicit {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Module.End ℂ (Fock ι) where
  toFun ψ := WithLp.toLp 2 fun S =>
    if i ∈ S then (jwSign i (S.erase i) : ℂ) * ψ (S.erase i) else 0
  map_add' ψ χ := by
    ext S
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> simp [mul_add]
  map_smul' z ψ := by
    ext S
    simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

private lemma inner_annihilate_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (ψ χ : Fock ι) :
    ⟪annihilate i ψ, χ⟫_ℂ = ⟪ψ, createExplicit i χ⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hL : ∑ S : Finset ι, ⟪annihilate i ψ S, χ S⟫_ℂ =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∉ S),
        (jwSign i S : ℂ) * ⟪ψ (insert i S), χ S⟫_ℂ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    change ⟪if i ∈ S then 0 else (jwSign i S : ℂ) * ψ (insert i S), χ S⟫_ℂ = _
    by_cases h : i ∈ S
    · simp [h]
    · simp only [h, ↓reduceIte, not_false_eq_true]
      rw [← smul_eq_mul, inner_smul_left]
      simp
  have hR : ∑ T : Finset ι, ⟪ψ T, createExplicit i χ T⟫_ℂ =
      ∑ T ∈ Finset.univ.filter (fun T : Finset ι => i ∈ T),
        (jwSign i (T.erase i) : ℂ) * ⟪ψ T, χ (T.erase i)⟫_ℂ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    change ⟪ψ T, if i ∈ T then (jwSign i (T.erase i) : ℂ) * χ (T.erase i) else 0⟫_ℂ = _
    by_cases h : i ∈ T
    · simp only [h, ↓reduceIte]
      rw [← smul_eq_mul, inner_smul_right]
    · simp [h]
  rw [hL, hR]
  refine Finset.sum_bij (fun S _ => insert i S) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact Finset.mem_insert_self i S
  · intro S₁ hS₁ S₂ hS₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
    have h1 := congrArg (fun T => T.erase i) heq
    simpa [Finset.erase_insert hS₁, Finset.erase_insert hS₂] using h1
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact ⟨T.erase i, by simp, Finset.insert_erase hT⟩
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [Finset.erase_insert hS]

private lemma create_eq_explicit {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    create i = createExplicit i := by
  refine LinearMap.ext fun χ => ext_inner_left ℂ fun ψ => ?_
  rw [create, LinearMap.adjoint_inner_right, inner_annihilate_eq]

private lemma annihilate_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (ψ : Fock ι) (S : Finset ι) :
    annihilate i ψ S = if i ∈ S then 0 else (jwSign i S : ℂ) * ψ (insert i S) :=
  rfl

private lemma create_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (ψ : Fock ι) (S : Finset ι) :
    create i ψ S = if i ∈ S then (jwSign i (S.erase i) : ℂ) * ψ (S.erase i) else 0 := by
  rw [create_eq_explicit]
  rfl

private lemma annihilate_anticomm {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    annihilate i * annihilate j + annihilate j * annihilate i = 0 := by
  refine LinearMap.ext fun ψ => ?_
  ext S
  simp only [LinearMap.add_apply, LinearMap.zero_apply, Module.End.mul_apply,
    WithLp.ofLp_add, WithLp.ofLp_zero, Pi.add_apply, Pi.zero_apply]
  rw [annihilate_apply, annihilate_apply, annihilate_apply, annihilate_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ S <;> simp [hi]
  · by_cases hi : i ∈ S
    · simp [hi, Finset.mem_insert_of_mem hi]
    · by_cases hj : j ∈ S
      · simp [hi, hj, Finset.mem_insert_of_mem hj]
      · have hj' : j ∉ insert i S := by simp [Ne.symm hij, hj]
        have hi' : i ∉ insert j S := by simp [hij, hi]
        simp only [hi, hj, hj', hi', ↓reduceIte]
        rw [Finset.insert_comm j i S, jwSign_insert hi j, jwSign_insert hj i]
        push_cast
        have hadd : (orbSign i j : ℂ) + (orbSign j i : ℂ) = 0 := by
          exact_mod_cast orbSign_add_symm hij
        calc (jwSign i S : ℂ) * (((orbSign i j : ℂ) * (jwSign j S : ℂ)) * ψ (insert i (insert j S))) +
              (jwSign j S : ℂ) * (((orbSign j i : ℂ) * (jwSign i S : ℂ)) * ψ (insert i (insert j S)))
            = ((orbSign i j : ℂ) + (orbSign j i : ℂ)) *
                ((jwSign i S : ℂ) * (jwSign j S : ℂ) * ψ (insert i (insert j S))) := by ring
          _ = 0 := by rw [hadd, zero_mul]

private lemma create_anticomm {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    create i * create j + create j * create i = 0 := by
  have h := congrArg LinearMap.adjoint (annihilate_anticomm j i)
  rw [map_add, map_zero] at h
  change LinearMap.adjoint (annihilate j ∘ₗ annihilate i) +
      LinearMap.adjoint (annihilate i ∘ₗ annihilate j) = 0 at h
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp] at h
  exact h

private lemma annihilate_create_anticomm {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    annihilate i * create j + create j * annihilate i =
      if i = j then (1 : Module.End ℂ (Fock ι)) else 0 := by
  refine LinearMap.ext fun ψ => ?_
  ext S
  simp only [LinearMap.add_apply, Module.End.mul_apply, WithLp.ofLp_add, Pi.add_apply]
  rw [annihilate_apply, create_apply, create_apply, annihilate_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    by_cases hi : i ∈ S
    · have hi' : i ∉ S.erase i := by simp
      simp only [hi, hi', ↓reduceIte, zero_add, Finset.insert_erase hi]
      have hsq : (jwSign i (S.erase i) : ℂ) * (jwSign i (S.erase i) : ℂ) = 1 := by
        exact_mod_cast jwSign_sq i (S.erase i)
      rw [← mul_assoc, hsq, one_mul]
      simp
    · have hi' : i ∈ insert i S := Finset.mem_insert_self i S
      simp only [hi, hi', ↓reduceIte, add_zero, Finset.erase_insert hi]
      have hsq : (jwSign i S : ℂ) * (jwSign i S : ℂ) = 1 := by
        exact_mod_cast jwSign_sq i S
      rw [← mul_assoc, hsq, one_mul]
      simp
  · simp only [hij, ↓reduceIte, LinearMap.zero_apply, WithLp.ofLp_zero, Pi.zero_apply]
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · have hi' : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
        simp [hi, hj, hi']
      · simp [hi, hj]
    · by_cases hj : j ∈ S
      · have hj' : j ∈ insert i S := Finset.mem_insert_of_mem hj
        have hi' : i ∉ S.erase j := fun h => hi (Finset.mem_of_mem_erase h)
        have heq : (insert i S).erase j = insert i (S.erase j) := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxj, rfl | hxS⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxj, hxS⟩
          · rintro (rfl | ⟨hxj, hxS⟩)
            · exact ⟨hij, Or.inl rfl⟩
            · exact ⟨hxj, Or.inr hxS⟩
        have hS : S = insert j (S.erase j) := (Finset.insert_erase hj).symm
        have hjw1 : jwSign i S = orbSign j i * jwSign i (S.erase j) := by
          conv_lhs => rw [hS]
          exact jwSign_insert (by simp) i
        have hjw2 : jwSign j (insert i (S.erase j)) = orbSign i j * jwSign j (S.erase j) :=
          jwSign_insert hi' j
        simp only [hi, hj, hj', hi', ↓reduceIte, heq, hjw1, hjw2]
        push_cast
        have hmul : (orbSign i j : ℂ) * (orbSign j i : ℂ) = -1 := by
          exact_mod_cast orbSign_mul_symm hij
        calc ((orbSign j i : ℂ) * (jwSign i (S.erase j) : ℂ)) *
                (((orbSign i j : ℂ) * (jwSign j (S.erase j) : ℂ)) * ψ (insert i (S.erase j))) +
              (jwSign j (S.erase j) : ℂ) *
                ((jwSign i (S.erase j) : ℂ) * ψ (insert i (S.erase j)))
            = ((orbSign i j : ℂ) * (orbSign j i : ℂ) + 1) *
                ((jwSign i (S.erase j) : ℂ) * (jwSign j (S.erase j) : ℂ) *
                  ψ (insert i (S.erase j))) := by ring
          _ = 0 := by rw [hmul]; ring
      · have hj' : j ∉ insert i S := by simp [Ne.symm hij, hj]
        simp [hi, hj, hj']

/-- Rotated annihilation operator `a(g) = ∑_i conj(g_i) c_i`. -/
def rotAnn {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℂ) :
    Module.End ℂ (Fock ι) :=
  ∑ i : ι, star (g i) • annihilate i

/-- Rotated creation operator `a†(g) = ∑_i g_i c_i†`. -/
def rotCre {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℂ) :
    Module.End ℂ (Fock ι) :=
  ∑ i : ι, g i • create i

private lemma rotCre_add {ι : Type*} [Fintype ι] [DecidableEq ι] (g h : ι → ℂ) :
    rotCre (g + h) = rotCre g + rotCre h := by
  unfold rotCre
  simp [add_smul, Finset.sum_add_distrib]

private lemma rotCre_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    rotCre (Pi.single i (1 : ℂ)) = create i := by
  unfold rotCre
  simp [Pi.single_apply]

private lemma rotAnn_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    rotAnn (Pi.single i (1 : ℂ)) = annihilate i := by
  unfold rotAnn
  simp [Pi.single_apply]

private lemma adjoint_rotAnn {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℂ) :
    LinearMap.adjoint (rotAnn g) = rotCre g := by
  unfold rotAnn rotCre
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smulₛₗ]
  simp [create]

private lemma adjoint_rotCre {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℂ) :
    LinearMap.adjoint (rotCre g) = rotAnn g := by
  rw [← adjoint_rotAnn, LinearMap.adjoint_adjoint]

private lemma rotAnn_anticomm {ι : Type*} [Fintype ι] [DecidableEq ι] (g h : ι → ℂ) :
    rotAnn g * rotAnn h + rotAnn h * rotAnn g = 0 := by
  unfold rotAnn
  calc (∑ i : ι, star (g i) • annihilate i) * (∑ j : ι, star (h j) • annihilate j) +
        (∑ j : ι, star (h j) • annihilate j) * (∑ i : ι, star (g i) • annihilate i)
      = (∑ i : ι, ∑ j : ι, (star (g i) * star (h j)) • (annihilate i * annihilate j)) +
        (∑ i : ι, ∑ j : ι, (star (g i) * star (h j)) • (annihilate j * annihilate i)) := by
          congr 1
          · rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
          · rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
              mul_comm (star (h _)) (star (g _))]
            exact Finset.sum_comm
    _ = ∑ i : ι, ∑ j : ι,
          (star (g i) * star (h j)) • (annihilate i * annihilate j + annihilate j * annihilate i) := by
          simp_rw [← Finset.sum_add_distrib, ← smul_add]
    _ = 0 := by simp [annihilate_anticomm]

private lemma rotCre_anticomm {ι : Type*} [Fintype ι] [DecidableEq ι] (g h : ι → ℂ) :
    rotCre g * rotCre h + rotCre h * rotCre g = 0 := by
  have h0 := congrArg LinearMap.adjoint (rotAnn_anticomm h g)
  rw [map_add, map_zero] at h0
  change LinearMap.adjoint (rotAnn h ∘ₗ rotAnn g) +
      LinearMap.adjoint (rotAnn g ∘ₗ rotAnn h) = 0 at h0
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, adjoint_rotAnn, adjoint_rotAnn] at h0
  exact h0

private lemma rotAnn_rotCre_anticomm {ι : Type*} [Fintype ι] [DecidableEq ι] (g h : ι → ℂ) :
    rotAnn g * rotCre h + rotCre h * rotAnn g =
      (star g ⬝ᵥ h) • (1 : Module.End ℂ (Fock ι)) := by
  unfold rotAnn rotCre
  calc (∑ i : ι, star (g i) • annihilate i) * (∑ j : ι, h j • create j) +
        (∑ j : ι, h j • create j) * (∑ i : ι, star (g i) • annihilate i)
      = (∑ i : ι, ∑ j : ι, (star (g i) * h j) • (annihilate i * create j)) +
        (∑ i : ι, ∑ j : ι, (star (g i) * h j) • (create j * annihilate i)) := by
          congr 1
          · rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
          · rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
              mul_comm (h _) (star (g _))]
            exact Finset.sum_comm
    _ = ∑ i : ι, ∑ j : ι,
          (star (g i) * h j) • (annihilate i * create j + create j * annihilate i) := by
          simp_rw [← Finset.sum_add_distrib, ← smul_add]
    _ = ∑ i : ι, (star (g i) * h i) • (1 : Module.End ℂ (Fock ι)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [annihilate_create_anticomm]
          simp
    _ = (star g ⬝ᵥ h) • (1 : Module.End ℂ (Fock ι)) := by
          rw [← Finset.sum_smul]
          rfl

private lemma rotCre_rotAnn_anticomm {ι : Type*} [Fintype ι] [DecidableEq ι] (g h : ι → ℂ) :
    rotCre h * rotAnn g + rotAnn g * rotCre h =
      (star g ⬝ᵥ h) • (1 : Module.End ℂ (Fock ι)) := by
  rw [add_comm, rotAnn_rotCre_anticomm]

private lemma trace_rotCre_mul_rotAnn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Module.End ℂ (Fock ι)) (γ : Matrix ι ι ℂ)
    (hγ : ∀ i j : ι, γ i j = LinearMap.trace ℂ (Fock ι) (create j * annihilate i * ρ))
    (g h : ι → ℂ) :
    LinearMap.trace ℂ (Fock ι) (rotCre h * rotAnn g * ρ) = star g ⬝ᵥ (γ *ᵥ h) := by
  unfold rotCre rotAnn
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hγ i j]
  ring

private lemma isPositive_apply_eq_zero_of_re_inner_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Module.End ℂ (Fock ι)} (hpos : ρ.IsPositive) (v : Fock ι)
    (hv : (⟪v, ρ v⟫_ℂ).re = 0) :
    ρ v = 0 := by
  by_contra hne
  set w : Fock ι := ρ v
  have ha : 0 < (⟪w, w⟫_ℂ).re := by
    have hge : 0 ≤ (⟪w, w⟫_ℂ).re := by
      simpa using (LinearMap.isPositive_one (𝕜 := ℂ) (E := Fock ι)).re_inner_nonneg_right w
    have hne0 : (⟪w, w⟫_ℂ).re ≠ 0 := by
      intro h0
      have him : (⟪w, w⟫_ℂ).im = 0 := by
        simpa using inner_self_im (𝕜 := ℂ) w
      exact hne (inner_self_eq_zero.mp (Complex.ext h0 him))
    exact lt_of_le_of_ne hge hne0.symm
  have hb : 0 ≤ (⟪w, ρ w⟫_ℂ).re := hpos.re_inner_nonneg_right w
  set a : ℝ := (⟪w, w⟫_ℂ).re
  set b : ℝ := (⟪w, ρ w⟫_ℂ).re
  set t : ℝ := -a / (b + 1)
  have hnonneg : 0 ≤ (⟪v + (t : ℂ) • w, ρ (v + (t : ℂ) • w)⟫_ℂ).re :=
    hpos.re_inner_nonneg_right (v + (t : ℂ) • w)
  have hsymm : ⟪v, ρ w⟫_ℂ = starRingEnd ℂ ⟪w, ρ v⟫_ℂ := by
    rw [← hpos.isSymmetric v w, inner_conj_symm]
  have hv_eq : (⟪v, ρ v⟫_ℂ).re = 0 := hv
  have ha_eq : (⟪w, ρ v⟫_ℂ).re = a := rfl
  have hb_eq : (⟪w, ρ w⟫_ℂ).re = b := rfl
  have hexpand :
      (⟪v + (t : ℂ) • w, ρ (v + (t : ℂ) • w)⟫_ℂ).re = 2 * t * a + t ^ 2 * b := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, hsymm, Complex.add_re, Complex.mul_re, Complex.conj_ofReal,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, hv_eq, ha_eq, hb_eq]
    ring
  rw [hexpand] at hnonneg
  have hden : 0 < b + 1 := by linarith
  have hneg : 2 * t * a + t ^ 2 * b < 0 := by
    have hcalc : 2 * t * a + t ^ 2 * b = -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by
      dsimp only [t]
      field_simp [hden.ne']
      ring
    rw [hcalc]
    have hnum : 0 < a ^ 2 * (b + 2) := by positivity
    have hden2 : 0 < (b + 1) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden2
  linarith

private lemma mul_eq_zero_of_trace_adjoint_mul_self_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Module.End ℂ (Fock ι)} (hpos : ρ.IsPositive) (A : Module.End ℂ (Fock ι))
    (h0 : LinearMap.trace ℂ (Fock ι) (LinearMap.adjoint A * A * ρ) = 0) :
    A * ρ = 0 ∧ ρ * LinearMap.adjoint A = 0 := by
  let e : Fock ι ≃ₗ[ℂ] (Finset ι → ℂ) :=
    { toFun := fun ψ S => ψ S
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => WithLp.toLp 2 f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let b : Module.Basis (Finset ι) ℂ (Fock ι) := (Pi.basisFun ℂ (Finset ι)).map e.symm
  have htr_comm : LinearMap.trace ℂ (Fock ι) (A * ρ * LinearMap.adjoint A) = 0 := by
    rw [mul_assoc (LinearMap.adjoint A) A ρ, LinearMap.trace_mul_comm] at h0
    exact h0
  have htr_sum : LinearMap.trace ℂ (Fock ι) (A * ρ * LinearMap.adjoint A) =
      ∑ S : Finset ι, ⟪b S, (A * ρ * LinearMap.adjoint A) (b S)⟫_ℂ := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b]
    change ∑ S : Finset ι, LinearMap.toMatrix b b (A * ρ * LinearMap.adjoint A) S S = _
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [LinearMap.toMatrix_apply]
    have hrepr : b.repr ((A * ρ * LinearMap.adjoint A) (b S)) S =
        ((A * ρ * LinearMap.adjoint A) (b S)) S := by
      simp [b, e, Pi.basisFun_repr]
      rfl
    rw [hrepr, PiLp.inner_apply]
    symm
    rw [Finset.sum_eq_single S]
    · simp [b, e, Pi.basisFun_apply, RCLike.inner_apply]
    · intro T' _ hne
      simp [b, e, Pi.basisFun_apply, RCLike.inner_apply, hne]
    · intro h
      exact absurd (Finset.mem_univ S) h
  have hsum_re : ∑ S : Finset ι,
      (⟪LinearMap.adjoint A (b S), ρ (LinearMap.adjoint A (b S))⟫_ℂ).re = 0 := by
    have hre : (∑ S : Finset ι, ⟪b S, (A * ρ * LinearMap.adjoint A) (b S)⟫_ℂ).re = 0 := by
      rw [← htr_sum, htr_comm, Complex.zero_re]
    have hre_sum : ∀ (s : Finset (Finset ι)) (f : Finset ι → ℂ),
        (∑ S ∈ s, f S).re = ∑ S ∈ s, (f S).re := fun s f => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp [ih]
    rw [hre_sum] at hre
    refine Eq.trans ?_ hre
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    simp only [Module.End.mul_apply]
    exact LinearMap.adjoint_inner_left A (ρ (LinearMap.adjoint A (b S))) (b S)
  have hzero_b : ∀ S : Finset ι,
      (⟪LinearMap.adjoint A (b S), ρ (LinearMap.adjoint A (b S))⟫_ℂ).re = 0 := by
    intro S
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun T _ =>
      hpos.re_inner_nonneg_right (LinearMap.adjoint A (b T)))).mp hsum_re S (Finset.mem_univ S)
  have hR : ρ * LinearMap.adjoint A = 0 := by
    refine b.ext fun S => ?_
    simp only [Module.End.mul_apply, LinearMap.zero_apply]
    exact isPositive_apply_eq_zero_of_re_inner_eq_zero hpos (LinearMap.adjoint A (b S)) (hzero_b S)
  have hL : A * ρ = 0 := by
    have hadj := congrArg LinearMap.adjoint hR
    rw [map_zero] at hadj
    change LinearMap.adjoint (ρ ∘ₗ LinearMap.adjoint A) = 0 at hadj
    rw [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, hpos.adjoint_eq] at hadj
    exact hadj
  exact ⟨hL, hR⟩

private def creProd {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {n : ℕ}, (Fin n → (ι → ℂ)) → Module.End ℂ (Fock ι)
  | 0, _ => 1
  | _ + 1, u => rotCre (u 0) * creProd (u ∘ Fin.succ)

private def annRev {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {n : ℕ}, (Fin n → (ι → ℂ)) → Module.End ℂ (Fock ι)
  | 0, _ => 1
  | _ + 1, v => annRev (v ∘ Fin.succ) * rotAnn (v 0)

private lemma rotCre_mul_creProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℂ) :
    ∀ {n : ℕ} (u : Fin n → (ι → ℂ)),
      rotCre w * creProd u = ((-1 : ℂ) ^ n) • (creProd u * rotCre w)
  | 0, _ => by simp [creProd]
  | n + 1, u => by
    change rotCre w * (rotCre (u 0) * creProd (u ∘ Fin.succ)) =
      ((-1 : ℂ) ^ (n + 1)) • ((rotCre (u 0) * creProd (u ∘ Fin.succ)) * rotCre w)
    have hac : rotCre w * rotCre (u 0) = -(rotCre (u 0) * rotCre w) :=
      eq_neg_of_add_eq_zero_left (rotCre_anticomm w (u 0))
    rw [← mul_assoc, hac, neg_mul, mul_assoc, rotCre_mul_creProd w (u ∘ Fin.succ),
      Algebra.mul_smul_comm, ← neg_smul, ← mul_assoc, pow_succ', neg_one_mul]

private lemma annRev_comp_succ_succAbove {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (v : Fin (n + 2) → (ι → ℂ)) (c : Fin (n + 1)) :
    annRev (v ∘ c.succ.succAbove) =
      annRev ((v ∘ Fin.succ) ∘ c.succAbove) * rotAnn (v 0) := by
  change annRev ((v ∘ c.succ.succAbove) ∘ Fin.succ) * rotAnn (v (c.succ.succAbove 0)) = _
  have h0 : c.succ.succAbove 0 = 0 := by
    rw [Fin.succAbove, if_pos (by simp [Fin.lt_def])]
    exact Fin.ext rfl
  have hs : (v ∘ c.succ.succAbove) ∘ Fin.succ = (v ∘ Fin.succ) ∘ c.succAbove := by
    funext a
    simp only [Function.comp_apply, Fin.succAbove]
    have hlt : a.succ.castSucc < c.succ ↔ a.castSucc < c := by simp [Fin.lt_def]
    by_cases h : a.castSucc < c
    · rw [if_pos (hlt.mpr h), if_pos h]
      exact congrArg v (Fin.ext (by simp))
    · rw [if_neg (fun h' => h (hlt.mp h')), if_neg h]
  rw [h0, hs]

private lemma rotCre_mul_annRev {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℂ) :
    ∀ {n : ℕ} (v : Fin (n + 1) → (ι → ℂ)),
      rotCre w * annRev v =
        ((-1 : ℂ) ^ (n + 1)) • (annRev v * rotCre w) +
          ∑ b : Fin (n + 1), ((-1 : ℂ) ^ (n - (b : ℕ))) •
            ((star (v b) ⬝ᵥ w) • annRev (v ∘ b.succAbove))
  | 0, v => by
      change rotCre w * (1 * rotAnn (v 0)) =
        ((-1 : ℂ) ^ 1) • ((1 * rotAnn (v 0)) * rotCre w) +
          ∑ b : Fin 1, ((-1 : ℂ) ^ (0 - (b : ℕ))) •
            ((star (v b) ⬝ᵥ w) • annRev (v ∘ b.succAbove))
      have hac : rotCre w * rotAnn (v 0) =
          (star (v 0) ⬝ᵥ w) • (1 : Module.End ℂ (Fock ι)) - rotAnn (v 0) * rotCre w :=
        eq_sub_of_add_eq (rotCre_rotAnn_anticomm (v 0) w)
      rw [one_mul, hac, Fin.sum_univ_one]
      simp [annRev]
      abel
  | n + 1, v => by
      change rotCre w * (annRev (v ∘ Fin.succ) * rotAnn (v 0)) = _
      rw [← mul_assoc, rotCre_mul_annRev w (v ∘ Fin.succ), add_mul]
      have h1 : ((-1 : ℂ) ^ (n + 1) • (annRev (v ∘ Fin.succ) * rotCre w)) * rotAnn (v 0) =
          ((-1 : ℂ) ^ (n + 2)) • (annRev v * rotCre w) +
            ((-1 : ℂ) ^ (n + 1)) • ((star (v 0) ⬝ᵥ w) • annRev (v ∘ (0 : Fin (n + 2)).succAbove)) := by
        have hac : rotCre w * rotAnn (v 0) =
            (star (v 0) ⬝ᵥ w) • (1 : Module.End ℂ (Fock ι)) - rotAnn (v 0) * rotCre w :=
          eq_sub_of_add_eq (rotCre_rotAnn_anticomm (v 0) w)
        rw [Algebra.smul_mul_assoc, mul_assoc, hac, mul_sub, Algebra.mul_smul_comm, mul_one,
          smul_sub, sub_eq_add_neg, add_comm, ← neg_smul, ← mul_assoc]
        have hpow : -((-1 : ℂ) ^ (n + 1)) = (-1 : ℂ) ^ (n + 2) := by rw [pow_succ']; ring
        rw [hpow, Fin.succAbove_zero]
        rfl
      have h2 : (∑ c : Fin (n + 1), ((-1 : ℂ) ^ (n - (c : ℕ))) •
            ((star ((v ∘ Fin.succ) c) ⬝ᵥ w) • annRev ((v ∘ Fin.succ) ∘ c.succAbove))) * rotAnn (v 0) =
          ∑ c : Fin (n + 1), ((-1 : ℂ) ^ ((n + 1) - (c.succ : ℕ))) •
            ((star (v c.succ) ⬝ᵥ w) • annRev (v ∘ c.succ.succAbove)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, ← annRev_comp_succ_succAbove v c]
        have hexp : n - (c : ℕ) = (n + 1) - (c.succ : ℕ) := by simp
        rw [hexp]
        rfl
      rw [h1, h2, add_assoc]
      congr 1
      symm
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero]

private lemma rotAnn_mul_creProd_of_orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℂ) :
    ∀ {n : ℕ} (u : Fin n → (ι → ℂ)), (∀ a, star g ⬝ᵥ u a = 0) →
      rotAnn g * creProd u = ((-1 : ℂ) ^ n) • (creProd u * rotAnn g)
  | 0, _, _ => by simp [creProd]
  | n + 1, u, horth => by
    change rotAnn g * (rotCre (u 0) * creProd (u ∘ Fin.succ)) =
      ((-1 : ℂ) ^ (n + 1)) • ((rotCre (u 0) * creProd (u ∘ Fin.succ)) * rotAnn g)
    have hac0 : rotAnn g * rotCre (u 0) + rotCre (u 0) * rotAnn g = 0 := by
      rw [rotAnn_rotCre_anticomm, horth 0, zero_smul]
    have hac : rotAnn g * rotCre (u 0) = -(rotCre (u 0) * rotAnn g) :=
      eq_neg_of_add_eq_zero_left hac0
    rw [← mul_assoc, hac, neg_mul, mul_assoc,
      rotAnn_mul_creProd_of_orth g (u ∘ Fin.succ) (fun a => horth a.succ),
      Algebra.mul_smul_comm, ← neg_smul, ← mul_assoc, pow_succ', neg_one_mul]

private lemma rotAnn_mul_annRev {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℂ) :
    ∀ {n : ℕ} (v : Fin n → (ι → ℂ)),
      rotAnn g * annRev v = ((-1 : ℂ) ^ n) • (annRev v * rotAnn g)
  | 0, _ => by simp [annRev]
  | n + 1, v => by
    change rotAnn g * (annRev (v ∘ Fin.succ) * rotAnn (v 0)) =
      ((-1 : ℂ) ^ (n + 1)) • ((annRev (v ∘ Fin.succ) * rotAnn (v 0)) * rotAnn g)
    have hac : rotAnn g * rotAnn (v 0) = -(rotAnn (v 0) * rotAnn g) :=
      eq_neg_of_add_eq_zero_left (rotAnn_anticomm g (v 0))
    rw [← mul_assoc, rotAnn_mul_annRev g (v ∘ Fin.succ), Algebra.smul_mul_assoc,
      mul_assoc, hac, mul_neg, smul_neg, ← neg_smul, ← mul_assoc, pow_succ', neg_one_mul]

private lemma prod_numOp_eq_creProd_annRev {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {n : ℕ} (x : Fin n → ι), Function.Injective x →
      ((List.finRange n).map fun a => create (x a) * annihilate (x a)).prod =
        creProd (fun a => Pi.single (x a) (1 : ℂ)) *
          annRev (fun a => Pi.single (x a) (1 : ℂ))
  | 0, _, _ => by simp [creProd, annRev]
  | n + 1, x, hx => by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    have hx' : Function.Injective (x ∘ Fin.succ) := hx.comp (Fin.succ_injective n)
    have ih := prod_numOp_eq_creProd_annRev (x ∘ Fin.succ) hx'
    rw [show ((fun a => create (x a) * annihilate (x a)) ∘ Fin.succ) =
        (fun a => create ((x ∘ Fin.succ) a) * annihilate ((x ∘ Fin.succ) a)) from rfl, ih]
    set u' : Fin n → (ι → ℂ) := fun a => Pi.single (x a.succ) (1 : ℂ)
    have horth : ∀ a : Fin n, star (Pi.single (x 0) (1 : ℂ)) ⬝ᵥ u' a = 0 := by
      intro a
      simp only [dotProduct, Pi.star_apply, u']
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = x 0
      · subst hi
        have hne : x 0 ≠ x a.succ := fun h => Fin.succ_ne_zero a (hx h).symm
        simp [Pi.single_eq_of_ne hne]
      · simp [Pi.single_eq_of_ne hi]
    have h1 := rotAnn_mul_creProd_of_orth (Pi.single (x 0) (1 : ℂ)) u' horth
    have h2 := rotAnn_mul_annRev (Pi.single (x 0) (1 : ℂ)) u'
    rw [rotAnn_single] at h1 h2
    change (create (x 0) * annihilate (x 0)) * (creProd u' * annRev u') =
      (rotCre (Pi.single (x 0) (1 : ℂ)) * creProd u') *
        (annRev u' * rotAnn (Pi.single (x 0) (1 : ℂ)))
    rw [rotCre_single, rotAnn_single]
    calc (create (x 0) * annihilate (x 0)) * (creProd u' * annRev u')
        = create (x 0) * ((annihilate (x 0) * creProd u') * annRev u') := by simp [mul_assoc]
      _ = create (x 0) * ((((-1 : ℂ) ^ n) • (creProd u' * annihilate (x 0))) * annRev u') := by
          rw [h1]
      _ = ((-1 : ℂ) ^ n) • (create (x 0) * (creProd u' * (annihilate (x 0) * annRev u'))) := by
          simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_assoc]
      _ = (((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n)) •
            ((create (x 0) * creProd u') * (annRev u' * annihilate (x 0))) := by
          rw [h2]
          simp [Algebra.mul_smul_comm, smul_smul, mul_assoc]
      _ = (create (x 0) * creProd u') * (annRev u' * annihilate (x 0)) := by
          rw [← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_smul]

private lemma wick_det_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Module.End ℂ (Fock ι)) (htr : LinearMap.trace ℂ _ ρ = 1)
    (γ : Matrix ι ι ℂ)
    (hAnnPerp : ∀ g : ι → ℂ, ρ * rotCre ((1 - γ) *ᵥ g) = 0)
    (hCrePar : ∀ g : ι → ℂ, rotCre (γ *ᵥ g) * ρ = 0) :
    ∀ {n : ℕ} (u v : Fin n → (ι → ℂ)),
      LinearMap.trace ℂ (Fock ι) (creProd u * annRev v * ρ) =
        (Matrix.of fun a b : Fin n => star (v a) ⬝ᵥ (γ *ᵥ u b)).det
  | 0, _, _ => by simp [creProd, annRev, htr]
  | n + 1, u, v => by
    set w : ι → ℂ := γ *ᵥ u 0
    set wPerp : ι → ℂ := (1 - γ) *ᵥ u 0
    have hsplit : u 0 = w + wPerp := by
      simp [w, wPerp, Matrix.sub_mulVec, Matrix.one_mulVec]
    set u' : Fin n → (ι → ℂ) := u ∘ Fin.succ
    change LinearMap.trace ℂ (Fock ι) ((rotCre (u 0) * creProd u') * annRev v * ρ) = _
    rw [hsplit, rotCre_add, add_mul, add_mul, add_mul, map_add]
    have hzeroPerp :
        LinearMap.trace ℂ (Fock ι) (rotCre wPerp * creProd u' * annRev v * ρ) = 0 := by
      rw [mul_assoc (rotCre wPerp), mul_assoc (rotCre wPerp), LinearMap.trace_mul_comm,
        mul_assoc (creProd u' * annRev v), hAnnPerp (u 0), mul_zero, map_zero]
    rw [hzeroPerp, add_zero]
    have hterm :
        rotCre w * creProd u' * annRev v * ρ =
          ∑ b : Fin (n + 1),
            ((-1 : ℂ) ^ (b : ℕ) * (star (v b) ⬝ᵥ w)) •
              (creProd u' * annRev (v ∘ b.succAbove) * ρ) := by
      calc rotCre w * creProd u' * annRev v * ρ
          = (((-1 : ℂ) ^ n) • (creProd u' * rotCre w)) * annRev v * ρ := by
              rw [rotCre_mul_creProd]
        _ = ((-1 : ℂ) ^ n) • (creProd u' * (rotCre w * annRev v) * ρ) := by
              simp [Algebra.smul_mul_assoc, mul_assoc]
        _ = ((-1 : ℂ) ^ n) •
              (creProd u' * (((-1 : ℂ) ^ (n + 1)) • (annRev v * rotCre w) +
                ∑ b : Fin (n + 1), ((-1 : ℂ) ^ (n - (b : ℕ))) •
                  ((star (v b) ⬝ᵥ w) • annRev (v ∘ b.succAbove))) * ρ) := by
              rw [rotCre_mul_annRev w v]
        _ = ((-1 : ℂ) ^ n) •
              (creProd u' * (∑ b : Fin (n + 1), ((-1 : ℂ) ^ (n - (b : ℕ))) •
                ((star (v b) ⬝ᵥ w) • annRev (v ∘ b.succAbove))) * ρ) := by
              have hkill : creProd u' * (((-1 : ℂ) ^ (n + 1)) • (annRev v * rotCre w)) * ρ = 0 := by
                simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
                rw [hCrePar (u 0), mul_zero, mul_zero, smul_zero]
              rw [mul_add, add_mul, hkill, zero_add]
        _ = ∑ b : Fin (n + 1),
              ((-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - (b : ℕ)) * (star (v b) ⬝ᵥ w)) •
                (creProd u' * annRev (v ∘ b.succAbove) * ρ) := by
              rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_assoc]
        _ = ∑ b : Fin (n + 1),
              ((-1 : ℂ) ^ (b : ℕ) * (star (v b) ⬝ᵥ w)) •
                (creProd u' * annRev (v ∘ b.succAbove) * ρ) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - (b : ℕ)) = (-1 : ℂ) ^ (b : ℕ) := by
                have hb : (b : ℕ) ≤ n := Nat.le_of_lt_succ b.2
                calc (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - (b : ℕ))
                    = (-1 : ℂ) ^ ((b : ℕ) + (n - (b : ℕ))) * (-1 : ℂ) ^ (n - (b : ℕ)) := by
                        rw [Nat.add_sub_of_le hb]
                  _ = (-1 : ℂ) ^ (b : ℕ) * ((-1 : ℂ) * (-1 : ℂ)) ^ (n - (b : ℕ)) := by
                        rw [pow_add, mul_assoc, ← mul_pow]
                  _ = (-1 : ℂ) ^ (b : ℕ) := by norm_num
              rw [hsign]
    rw [hterm, map_sum]
    rw [Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_eq_mul, wick_det_general ρ htr γ hAnnPerp hCrePar u' (v ∘ b.succAbove)]
    rfl

/-- **Wick's determinant identity for a pure Slater/quasi-free state on finite `Fock ι`:**
If `ρ` is a state on `Fock ι` (with `ρ.IsPositive`, `trace ρ = 1`) whose one-particle density
matrix `γ_{ij} = ⟨c_j† c_i⟩_ρ` is a projection (`γ^2 = γ`), then for every `n ≥ 1` and
`x : Fin n → ι`,
`stateExpect (∏_{a : Fin n} (create (x a) * annihilate (x a))) ρ = det(γ (x a) (x b))_{a,b}`. -/
theorem wick_det_of_projection_oneRDM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Module.End ℂ (Fock ι)) (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    (γ : Matrix ι ι ℂ)
    (hγ : ∀ i j : ι, γ i j = LinearMap.trace ℂ (Fock ι) (create j * annihilate i * ρ))
    (hproj : γ * γ = γ)
    {n : ℕ} (x : Fin n → ι) (hx : Function.Injective x) :
    LinearMap.trace ℂ (Fock ι)
      (((List.finRange n).map fun a => create (x a) * annihilate (x a)).prod * ρ) =
      (Matrix.of fun a b : Fin n => γ (x a) (x b)).det := by
  have hAnnPerp : ∀ g : ι → ℂ, ρ * rotCre ((1 - γ) *ᵥ g) = 0 := by
    intro g
    set gPerp : ι → ℂ := (1 - γ) *ᵥ g
    have h0 : LinearMap.trace ℂ (Fock ι)
        (LinearMap.adjoint (rotAnn gPerp) * rotAnn gPerp * ρ) = 0 := by
      rw [adjoint_rotAnn, trace_rotCre_mul_rotAnn ρ γ hγ gPerp gPerp]
      have hmul : γ *ᵥ gPerp = 0 := by
        simp [gPerp, Matrix.mulVec_mulVec, mul_sub, mul_one, hproj]
      simp [hmul]
    have hres := mul_eq_zero_of_trace_adjoint_mul_self_eq_zero hpos (rotAnn gPerp) h0
    rw [adjoint_rotAnn] at hres
    exact hres.2
  have hCrePar : ∀ g : ι → ℂ, rotCre (γ *ᵥ g) * ρ = 0 := by
    intro g
    set gPar : ι → ℂ := γ *ᵥ g
    have h0 : LinearMap.trace ℂ (Fock ι)
        (LinearMap.adjoint (rotCre gPar) * rotCre gPar * ρ) = 0 := by
      rw [adjoint_rotCre]
      have hac : rotAnn gPar * rotCre gPar =
          (star gPar ⬝ᵥ gPar) • (1 : Module.End ℂ (Fock ι)) - rotCre gPar * rotAnn gPar :=
        eq_sub_of_add_eq (rotAnn_rotCre_anticomm gPar gPar)
      rw [hac, sub_mul, Algebra.smul_mul_assoc, one_mul, map_sub, map_smul, smul_eq_mul, htr,
        mul_one, trace_rotCre_mul_rotAnn ρ γ hγ gPar gPar]
      have hfix : γ *ᵥ gPar = gPar := by
        simp [gPar, Matrix.mulVec_mulVec, hproj]
      rw [hfix, sub_self]
    exact (mul_eq_zero_of_trace_adjoint_mul_self_eq_zero hpos (rotCre gPar) h0).1
  rw [prod_numOp_eq_creProd_annRev x hx,
    wick_det_general ρ htr γ hAnnPerp hCrePar
      (fun a => Pi.single (x a) (1 : ℂ)) (fun a => Pi.single (x a) (1 : ℂ))]
  congr 1
  ext a b
  simp only [Matrix.of_apply, dotProduct, Matrix.mulVec, Pi.star_apply]
  have hrow : ∀ i : ι, (∑ j : ι, γ i j * (Pi.single (x b) (1 : ℂ) : ι → ℂ) j) = γ i (x b) := by
    intro i
    simp [Pi.single_apply]
  simp_rw [hrow]
  simp [Pi.single_apply]

/-! ### Quantitative CAR stability: `approx_wick_modes` and `slater_tv_stability` -/

section CARStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Euclidean `ℓ²`-norm `√(∑_i ‖g i‖²)` of a single-particle orbital `g : ι → ℂ`. -/
def vecNorm (g : ι → ℂ) : ℝ :=
  Real.sqrt (∑ i : ι, ‖g i‖ ^ 2)

omit [DecidableEq ι] in
private lemma vecNorm_nonneg (g : ι → ℂ) : 0 ≤ vecNorm g := Real.sqrt_nonneg _

omit [DecidableEq ι] in
private lemma vecNorm_sq (g : ι → ℂ) : vecNorm g ^ 2 = ∑ i : ι, ‖g i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq ι] in
private lemma star_dotProduct_self_eq_vecNorm_sq (g : ι → ℂ) :
    star g ⬝ᵥ g = ((vecNorm g ^ 2 : ℝ) : ℂ) := by
  rw [vecNorm_sq]
  unfold dotProduct
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply, RCLike.star_def]
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

omit [DecidableEq ι] in
private lemma norm_star_dotProduct_le (g h : ι → ℂ) :
    ‖star g ⬝ᵥ h‖ ≤ vecNorm g * vecNorm h := by
  have h1 : ‖star g ⬝ᵥ h‖ ≤ ∑ i : ι, ‖g i‖ * ‖h i‖ := by
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    simp [norm_mul]
  exact h1.trans (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖g i‖) (fun i => ‖h i‖))

private lemma rotAnn_add_aux (g h : ι → ℂ) : rotAnn (g + h) = rotAnn g + rotAnn h := by
  unfold rotAnn
  simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]

private lemma rotCre_mul_self_aux (g : ι → ℂ) : rotCre g * rotCre g = 0 := by
  have h := rotCre_anticomm g g
  have h2 : (2 : ℂ) • (rotCre g * rotCre g) = 0 := by
    rw [two_smul]; exact h
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) :
    ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simpa [RCLike.re_eq_complex_re] using inner_self_eq_norm_sq (𝕜 := ℂ) x
  · simpa using inner_self_im (𝕜 := ℂ) x

private lemma rotCre_add_rotAnn_norm_sq (g : ι → ℂ) (ψ : Fock ι) :
    ‖rotCre g ψ‖ ^ 2 + ‖rotAnn g ψ‖ ^ 2 = vecNorm g ^ 2 * ‖ψ‖ ^ 2 := by
  have h1 : (⟪ψ, (rotAnn g * rotCre g + rotCre g * rotAnn g) ψ⟫_ℂ).re =
      vecNorm g ^ 2 * ‖ψ‖ ^ 2 := by
    rw [rotAnn_rotCre_anticomm, star_dotProduct_self_eq_vecNorm_sq, LinearMap.smul_apply,
      Module.End.one_apply, inner_smul_right, inner_self_eq_ofReal_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have h2 : (⟪ψ, (rotAnn g * rotCre g + rotCre g * rotAnn g) ψ⟫_ℂ).re =
      ‖rotCre g ψ‖ ^ 2 + ‖rotAnn g ψ‖ ^ 2 := by
    rw [LinearMap.add_apply, inner_add_right, Complex.add_re]
    have ha : ⟪ψ, (rotAnn g * rotCre g) ψ⟫_ℂ = ⟪rotCre g ψ, rotCre g ψ⟫_ℂ := by
      rw [Module.End.mul_apply, ← adjoint_rotCre, LinearMap.adjoint_inner_right]
    have hb : ⟪ψ, (rotCre g * rotAnn g) ψ⟫_ℂ = ⟪rotAnn g ψ, rotAnn g ψ⟫_ℂ := by
      rw [Module.End.mul_apply, ← adjoint_rotAnn, LinearMap.adjoint_inner_right]
    rw [ha, hb, inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq,
      Complex.ofReal_re, Complex.ofReal_re]
  linarith

private lemma opNorm_rotCre_le (g : ι → ℂ) :
    ‖LinearMap.toContinuousLinearMap (rotCre g)‖ ≤ vecNorm g :=
  ContinuousLinearMap.opNorm_le_bound _ (vecNorm_nonneg g) fun ψ => by
    change ‖rotCre g ψ‖ ≤ vecNorm g * ‖ψ‖
    have hsq := rotCre_add_rotAnn_norm_sq g ψ
    have hle : ‖rotCre g ψ‖ ^ 2 ≤ (vecNorm g * ‖ψ‖) ^ 2 := by
      rw [mul_pow]; linarith [sq_nonneg ‖rotAnn g ψ‖]
    nlinarith [norm_nonneg (rotCre g ψ), mul_nonneg (vecNorm_nonneg g) (norm_nonneg ψ)]

private lemma opNorm_rotAnn_le (g : ι → ℂ) :
    ‖LinearMap.toContinuousLinearMap (rotAnn g)‖ ≤ vecNorm g :=
  ContinuousLinearMap.opNorm_le_bound _ (vecNorm_nonneg g) fun ψ => by
    change ‖rotAnn g ψ‖ ≤ vecNorm g * ‖ψ‖
    have hsq := rotCre_add_rotAnn_norm_sq g ψ
    have hle : ‖rotAnn g ψ‖ ^ 2 ≤ (vecNorm g * ‖ψ‖) ^ 2 := by
      rw [mul_pow]; linarith [sq_nonneg ‖rotCre g ψ‖]
    nlinarith [norm_nonneg (rotAnn g ψ), mul_nonneg (vecNorm_nonneg g) (norm_nonneg ψ)]

/-- Product of rotated creation operators `a†(f 0) * ⋯ * a†(f (m - 1))`. -/
def rotCreProd {m : ℕ} (f : Fin m → (ι → ℂ)) : Module.End ℂ (Fock ι) :=
  ((List.finRange m).map fun a => rotCre (f a)).prod

/-- Product of rotated annihilation operators `a(g (m - 1)) * ⋯ * a(g 0)`. -/
def rotAnnProd {m : ℕ} (g : Fin m → (ι → ℂ)) : Module.End ℂ (Fock ι) :=
  ((List.finRange m).reverse.map fun a => rotAnn (g a)).prod

private lemma rotCreProd_zero (f : Fin 0 → (ι → ℂ)) : rotCreProd f = 1 := rfl
private lemma rotAnnProd_zero (g : Fin 0 → (ι → ℂ)) : rotAnnProd g = 1 := rfl

private lemma rotCreProd_succ {m : ℕ} (f : Fin (m + 1) → (ι → ℂ)) :
    rotCreProd f = rotCre (f 0) * rotCreProd (f ∘ Fin.succ) := by
  unfold rotCreProd
  rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
  rfl

private lemma rotAnnProd_succ {m : ℕ} (g : Fin (m + 1) → (ι → ℂ)) :
    rotAnnProd g = rotAnnProd (g ∘ Fin.succ) * rotAnn (g 0) := by
  unfold rotAnnProd
  rw [List.finRange_succ, List.reverse_cons, List.map_append, List.prod_append,
    List.map_singleton, List.prod_singleton, ← List.map_reverse, List.map_map]
  rfl

omit [DecidableEq ι] in
private lemma opNorm_mul_le (A B : Module.End ℂ (Fock ι)) :
    ‖LinearMap.toContinuousLinearMap (A * B)‖ ≤
      ‖LinearMap.toContinuousLinearMap A‖ * ‖LinearMap.toContinuousLinearMap B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun ψ => ?_
  calc ‖(LinearMap.toContinuousLinearMap (A * B)) ψ‖
      = ‖(LinearMap.toContinuousLinearMap A) ((LinearMap.toContinuousLinearMap B) ψ)‖ := rfl
    _ ≤ ‖LinearMap.toContinuousLinearMap A‖ * ‖(LinearMap.toContinuousLinearMap B) ψ‖ :=
        (LinearMap.toContinuousLinearMap A).le_opNorm _
    _ ≤ ‖LinearMap.toContinuousLinearMap A‖ * (‖LinearMap.toContinuousLinearMap B‖ * ‖ψ‖) := by
        gcongr; exact (LinearMap.toContinuousLinearMap B).le_opNorm ψ
    _ = (‖LinearMap.toContinuousLinearMap A‖ * ‖LinearMap.toContinuousLinearMap B‖) * ‖ψ‖ := by
        ring

omit [DecidableEq ι] in
private lemma opNorm_one_le :
    ‖LinearMap.toContinuousLinearMap (1 : Module.End ℂ (Fock ι))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by
    simp [LinearMap.coe_toContinuousLinearMap']

private lemma opNorm_rotCreProd_le {m : ℕ} (f : Fin m → (ι → ℂ)) (B : ℝ)
    (hB : 0 ≤ B) (hf : ∀ a, vecNorm (f a) ≤ B) :
    ‖LinearMap.toContinuousLinearMap (rotCreProd f)‖ ≤ B ^ m := by
  induction m with
  | zero => rw [rotCreProd_zero, pow_zero]; exact opNorm_one_le
  | succ m ih =>
    rw [rotCreProd_succ, pow_succ']
    refine (opNorm_mul_le _ _).trans ?_
    exact mul_le_mul ((opNorm_rotCre_le _).trans (hf 0))
      (ih (f ∘ Fin.succ) fun a => hf a.succ) (norm_nonneg _) hB

private lemma opNorm_rotAnnProd_le {m : ℕ} (g : Fin m → (ι → ℂ)) (B : ℝ)
    (hB : 0 ≤ B) (hg : ∀ a, vecNorm (g a) ≤ B) :
    ‖LinearMap.toContinuousLinearMap (rotAnnProd g)‖ ≤ B ^ m := by
  induction m with
  | zero => rw [rotAnnProd_zero, pow_zero]; exact opNorm_one_le
  | succ m ih =>
    rw [rotAnnProd_succ, pow_succ]
    refine (opNorm_mul_le _ _).trans ?_
    exact mul_le_mul (ih (g ∘ Fin.succ) fun a => hg a.succ)
      ((opNorm_rotAnn_le _).trans (hg 0)) (norm_nonneg _) (pow_nonneg hB m)

private lemma rotAnnProd_mul_rotAnn {m : ℕ} (g : Fin m → (ι → ℂ)) (u : ι → ℂ) :
    rotAnnProd g * rotAnn u = (-1 : ℂ) ^ m • (rotAnn u * rotAnnProd g) := by
  induction m with
  | zero => simp [rotAnnProd_zero]
  | succ m ih =>
    rw [rotAnnProd_succ, mul_assoc]
    have hswap : rotAnn (g 0) * rotAnn u = -(rotAnn u * rotAnn (g 0)) :=
      eq_neg_of_add_eq_zero_left (rotAnn_anticomm (g 0) u)
    rw [hswap, mul_neg, ← mul_assoc, ih, Algebra.smul_mul_assoc, ← neg_smul,
      ← mul_assoc, pow_succ, mul_neg_one]

private lemma rotCre_mul_rotAnn_eq (v u : ι → ℂ) :
    rotCre v * rotAnn u = -(rotAnn u * rotCre v) + (star u ⬝ᵥ v) • (1 : Module.End ℂ (Fock ι)) := by
  have h := eq_sub_of_add_eq' (rotAnn_rotCre_anticomm u v)
  rw [h, sub_eq_neg_add]

private lemma rotCreProd_mul_rotAnn {m : ℕ} (f : Fin (m + 1) → (ι → ℂ)) (u : ι → ℂ) :
    rotCreProd f * rotAnn u =
      (-1 : ℂ) ^ (m + 1) • (rotAnn u * rotCreProd f) +
      (-1 : ℂ) ^ m • ∑ j : Fin (m + 1),
        ((-1 : ℂ) ^ (j : ℕ) * (star u ⬝ᵥ f j)) • rotCreProd (f ∘ j.succAbove) := by
  induction m with
  | zero =>
    rw [rotCreProd_succ, rotCreProd_zero, mul_one, Fin.sum_univ_one]
    simp only [zero_add, pow_one, pow_zero, neg_smul, one_smul, Fin.val_zero, one_mul, rotCreProd_zero]
    exact rotCre_mul_rotAnn_eq (f 0) u
  | succ m ih =>
    rw [rotCreProd_succ, mul_assoc, ih (f ∘ Fin.succ)]
    rw [mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm, ← mul_assoc]
    rw [rotCre_mul_rotAnn_eq (f 0) u, add_mul, neg_mul, Algebra.smul_mul_assoc, one_mul, smul_add,
      smul_neg, mul_assoc (rotAnn u), ← rotCreProd_succ, ← neg_smul, Finset.mul_sum]
    have hterm : ∀ k : Fin (m + 1),
        rotCre (f 0) *
          (((-1 : ℂ) ^ (k : ℕ) * (star u ⬝ᵥ (f ∘ Fin.succ) k)) •
            rotCreProd ((f ∘ Fin.succ) ∘ k.succAbove)) =
        ((-1 : ℂ) ^ (k : ℕ) * (star u ⬝ᵥ f k.succ)) •
          rotCreProd (f ∘ k.succ.succAbove) := by
      intro k
      rw [Algebra.mul_smul_comm]
      congr 1
      have hcomp : rotCreProd (f ∘ k.succ.succAbove) =
          rotCre (f 0) * rotCreProd ((f ∘ Fin.succ) ∘ k.succAbove) := by
        rw [rotCreProd_succ]
        have h0k : k.succ.succAbove 0 = 0 := Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero k)
        have hsk : (f ∘ k.succ.succAbove) ∘ Fin.succ = (f ∘ Fin.succ) ∘ k.succAbove := by
          funext a
          simp [Function.comp, Fin.succ_succAbove_succ]
        simp only [Function.comp_apply, h0k, hsk]
      exact hcomp.symm
    simp_rw [hterm]
    conv_rhs => rw [Fin.sum_univ_succ]
    have h0 : f ∘ (0 : Fin (m + 2)).succAbove = f ∘ Fin.succ := by
      funext a; simp [Fin.succAbove_zero]
    rw [h0, smul_add, Finset.smul_sum, Finset.smul_sum, add_assoc]
    congr 1
    · rw [show -((-1 : ℂ) ^ (m + 1)) = (-1 : ℂ) ^ (m + 1 + 1) by rw [pow_succ]; ring]
    · congr 1
      · simp [pow_zero, one_mul]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul, smul_smul]
        congr 1
        simp only [Fin.val_succ, pow_succ]
        ring

private lemma rotCreProd_mul_rotAnnProd_mul_rotAnn {m : ℕ}
    (f : Fin (m + 1) → (ι → ℂ)) (g' : Fin m → (ι → ℂ)) (u : ι → ℂ) :
    rotCreProd f * rotAnnProd g' * rotAnn u =
      -(rotAnn u * rotCreProd f * rotAnnProd g') +
      ∑ j : Fin (m + 1),
        ((-1 : ℂ) ^ (j : ℕ) * (star u ⬝ᵥ f j)) •
          (rotCreProd (f ∘ j.succAbove) * rotAnnProd g') := by
  rw [mul_assoc, rotAnnProd_mul_rotAnn, Algebra.mul_smul_comm, ← mul_assoc,
    rotCreProd_mul_rotAnn, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, smul_add,
    smul_smul, smul_smul, Finset.sum_mul, Finset.smul_sum]
  have h1 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m + 1) = -1 := by
    rw [← pow_add, show m + (m + 1) = 2 * m + 1 by omega, pow_succ, pow_mul]
    norm_num
  have h2 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← pow_add, show m + m = 2 * m by omega, pow_mul]
    norm_num
  rw [h1, h2, neg_smul, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_smul, Algebra.smul_mul_assoc]

private def slaterRankOne (ψ : Fock ι) : Module.End ℂ (Fock ι) :=
  (innerₛₗ ℂ ψ).smulRight ψ

omit [DecidableEq ι] in
private lemma trace_mul_slaterRankOne (B : Module.End ℂ (Fock ι)) (ψ : Fock ι) :
    LinearMap.trace ℂ (Fock ι) (B * slaterRankOne ψ) = ⟪ψ, B ψ⟫_ℂ := by
  have h : B * slaterRankOne ψ = (innerₛₗ ℂ ψ).smulRight (B ψ) := by
    ext1 χ
    simp [slaterRankOne]
  rw [h, LinearMap.trace_smulRight]
  simp

omit [DecidableEq ι] in
private lemma state_spectral_decomp (ρ : Module.End ℂ (Fock ι)) (hpos : ρ.IsPositive)
    (htr : LinearMap.trace ℂ (Fock ι) ρ = 1) :
    ∃ (N : ℕ) (w : Fin N → ℝ) (b : OrthonormalBasis (Fin N) ℂ (Fock ι)),
      (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      ρ = ∑ k, (w k : ℂ) • slaterRankOne (b k) ∧
      ∀ B : Module.End ℂ (Fock ι),
        LinearMap.trace ℂ (Fock ι) (B * ρ) = ∑ k, (w k : ℂ) * ⟪b k, B (b k)⟫_ℂ := by
  have hsym : ρ.IsSymmetric := hpos.isSymmetric
  set N := Module.finrank ℂ (Fock ι) with hN
  set b : OrthonormalBasis (Fin N) ℂ (Fock ι) := hsym.eigenvectorBasis hN.symm
  set w : Fin N → ℝ := hsym.eigenvalues hN.symm
  have hb : ∀ i, ρ (b i) = (w i : ℂ) • b i := fun i => hsym.apply_eigenvectorBasis hN.symm i
  have hb1 : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have hw : ∀ i, 0 ≤ w i := fun i => hpos.nonneg_eigenvalues hN.symm i
  have hdec : ρ = ∑ i, (w i : ℂ) • slaterRankOne (b i) := by
    refine b.toBasis.ext fun j => ?_
    rw [OrthonormalBasis.coe_toBasis, hb, LinearMap.sum_apply, Finset.sum_eq_single j]
    · rw [LinearMap.smul_apply]
      change (w j : ℂ) • b j = (w j : ℂ) • (⟪b j, b j⟫_ℂ • b j)
      rw [inner_self_eq_norm_sq_to_K, hb1]; simp
    · intro i _ hij
      rw [LinearMap.smul_apply]
      change (w i : ℂ) • (⟪b i, b j⟫_ℂ • b i) = 0
      rw [b.orthonormal.2 hij, zero_smul, smul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have htrB : ∀ B : Module.End ℂ (Fock ι),
      LinearMap.trace ℂ (Fock ι) (B * ρ) = ∑ i, (w i : ℂ) * ⟪b i, B (b i)⟫_ℂ := by
    intro B
    conv_lhs => rw [hdec]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.mul_smul_comm, map_smul, trace_mul_slaterRankOne, smul_eq_mul]
  have hsum : ∑ i, w i = 1 := by
    have h1 := htrB 1
    rw [one_mul, htr] at h1
    have h2 : ∀ i, ⟪b i, (1 : Module.End ℂ (Fock ι)) (b i)⟫_ℂ = 1 := fun i => by
      rw [Module.End.one_apply, inner_self_eq_norm_sq_to_K, hb1]; simp
    simp only [h2, mul_one] at h1
    exact_mod_cast h1.symm
  exact ⟨N, w, b, hw, hsum, hdec, htrB⟩

private lemma trace_rotAnn_rotCre_aux (ρ : Module.End ℂ (Fock ι))
    (htr : LinearMap.trace ℂ (Fock ι) ρ = 1)
    (γ : Matrix ι ι ℂ)
    (hγ : ∀ i j : ι, γ i j = LinearMap.trace ℂ (Fock ι) (create j * annihilate i * ρ))
    (g h : ι → ℂ) :
    LinearMap.trace ℂ (Fock ι) (rotAnn h * rotCre g * ρ) =
      star h ⬝ᵥ ((1 - γ) *ᵥ g) := by
  have hcar : rotAnn h * rotCre g =
      (star h ⬝ᵥ g) • (1 : Module.End ℂ (Fock ι)) - rotCre g * rotAnn h :=
    eq_sub_of_add_eq (rotAnn_rotCre_anticomm h g)
  rw [hcar, sub_mul, map_sub, Algebra.smul_mul_assoc, one_mul, map_smul, htr, smul_eq_mul, mul_one,
    trace_rotCre_mul_rotAnn ρ γ hγ h g, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]

private lemma oneRDM_isHermitian (ρ : Module.End ℂ (Fock ι)) (hpos : ρ.IsPositive)
    (htr : LinearMap.trace ℂ (Fock ι) ρ = 1)
    (γ : Matrix ι ι ℂ)
    (hγ : ∀ i j : ι, γ i j = LinearMap.trace ℂ (Fock ι) (create j * annihilate i * ρ)) :
    γ.IsHermitian := by
  obtain ⟨N, w, b, _, _, _, htrB⟩ := state_spectral_decomp ρ hpos htr
  ext i j
  rw [Matrix.conjTranspose_apply, hγ j i, hγ i j, htrB, htrB, star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm (w k : ℂ)]
  congr 1
  simp only [Module.End.mul_apply, create, LinearMap.adjoint_inner_right, inner_conj_symm]

private lemma trace_norm_mul_right_le (ρ : Module.End ℂ (Fock ι)) (hpos : ρ.IsPositive)
    (htr : LinearMap.trace ℂ (Fock ι) ρ = 1) (A B : Module.End ℂ (Fock ι)) :
    ‖LinearMap.trace ℂ (Fock ι) (A * B * ρ)‖ ≤
      ‖LinearMap.toContinuousLinearMap A‖ *
        Real.sqrt (LinearMap.trace ℂ (Fock ι) (LinearMap.adjoint B * B * ρ)).re := by
  obtain ⟨N, w, b, hw, hsum, _, htrB⟩ := state_spectral_decomp ρ hpos htr
  rw [htrB (A * B), htrB (LinearMap.adjoint B * B)]
  have hre : (∑ k, (w k : ℂ) * ⟪b k, (LinearMap.adjoint B * B) (b k)⟫_ℂ).re =
      ∑ k, w k * ‖B (b k)‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Module.End.mul_apply, LinearMap.adjoint_inner_right, inner_self_eq_ofReal_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]
  have h1 : ‖∑ k, (w k : ℂ) * ⟪b k, (A * B) (b k)⟫_ℂ‖ ≤
      ∑ k, w k * (‖LinearMap.toContinuousLinearMap A‖ * ‖B (b k)‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw k)]
    refine mul_le_mul_of_nonneg_left ?_ (hw k)
    calc ‖⟪b k, (A * B) (b k)⟫_ℂ‖
        ≤ ‖b k‖ * ‖(LinearMap.toContinuousLinearMap A) (B (b k))‖ := norm_inner_le_norm _ _
      _ = ‖(LinearMap.toContinuousLinearMap A) (B (b k))‖ := by rw [b.orthonormal.1 k, one_mul]
      _ ≤ ‖LinearMap.toContinuousLinearMap A‖ * ‖B (b k)‖ :=
          (LinearMap.toContinuousLinearMap A).le_opNorm _
  have h2 : ∑ k, w k * (‖LinearMap.toContinuousLinearMap A‖ * ‖B (b k)‖) =
      ‖LinearMap.toContinuousLinearMap A‖ *
        ∑ k, Real.sqrt (w k) * (Real.sqrt (w k) * ‖B (b k)‖) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsq : Real.sqrt (w k) * Real.sqrt (w k) = w k := Real.mul_self_sqrt (hw k)
    calc w k * (‖LinearMap.toContinuousLinearMap A‖ * ‖B (b k)‖)
        = ‖LinearMap.toContinuousLinearMap A‖ *
            ((Real.sqrt (w k) * Real.sqrt (w k)) * ‖B (b k)‖) := by rw [hsq]; ring
      _ = ‖LinearMap.toContinuousLinearMap A‖ *
            (Real.sqrt (w k) * (Real.sqrt (w k) * ‖B (b k)‖)) := by ring
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun k => Real.sqrt (w k)) (fun k => Real.sqrt (w k) * ‖B (b k)‖)
  have hsq1 : ∑ k, Real.sqrt (w k) ^ 2 = 1 := by simpa [Real.sq_sqrt (hw _)] using hsum
  have hsq2 : ∑ k, (Real.sqrt (w k) * ‖B (b k)‖) ^ 2 = ∑ k, w k * ‖B (b k)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw k)]
  rw [hsq1, Real.sqrt_one, one_mul, hsq2] at hcs
  calc ‖∑ k, (w k : ℂ) * ⟪b k, (A * B) (b k)⟫_ℂ‖
      ≤ ∑ k, w k * (‖LinearMap.toContinuousLinearMap A‖ * ‖B (b k)‖) := h1
    _ = ‖LinearMap.toContinuousLinearMap A‖ *
          ∑ k, Real.sqrt (w k) * (Real.sqrt (w k) * ‖B (b k)‖) := h2
    _ ≤ ‖LinearMap.toContinuousLinearMap A‖ * Real.sqrt (∑ k, w k * ‖B (b k)‖ ^ 2) := by gcongr

private lemma trace_norm_mul_left_le (ρ : Module.End ℂ (Fock ι)) (hpos : ρ.IsPositive)
    (htr : LinearMap.trace ℂ (Fock ι) ρ = 1) (A B : Module.End ℂ (Fock ι)) :
    ‖LinearMap.trace ℂ (Fock ι) (A * B * ρ)‖ ≤
      ‖LinearMap.toContinuousLinearMap B‖ *
        Real.sqrt (LinearMap.trace ℂ (Fock ι) (A * LinearMap.adjoint A * ρ)).re := by
  obtain ⟨N, w, b, hw, hsum, _, htrB⟩ := state_spectral_decomp ρ hpos htr
  rw [htrB (A * B), htrB (A * LinearMap.adjoint A)]
  have hre : (∑ k, (w k : ℂ) * ⟪b k, (A * LinearMap.adjoint A) (b k)⟫_ℂ).re =
      ∑ k, w k * ‖LinearMap.adjoint A (b k)‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Module.End.mul_apply, ← LinearMap.adjoint_inner_left, inner_self_eq_ofReal_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]
  have h1 : ‖∑ k, (w k : ℂ) * ⟪b k, (A * B) (b k)⟫_ℂ‖ ≤
      ∑ k, w k * (‖LinearMap.toContinuousLinearMap B‖ * ‖LinearMap.adjoint A (b k)‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw k)]
    refine mul_le_mul_of_nonneg_left ?_ (hw k)
    calc ‖⟪b k, (A * B) (b k)⟫_ℂ‖
        = ‖⟪LinearMap.adjoint A (b k), B (b k)⟫_ℂ‖ := by
          rw [Module.End.mul_apply, ← LinearMap.adjoint_inner_left]
      _ ≤ ‖LinearMap.adjoint A (b k)‖ * ‖(LinearMap.toContinuousLinearMap B) (b k)‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖LinearMap.adjoint A (b k)‖ * (‖LinearMap.toContinuousLinearMap B‖ * ‖b k‖) := by
          gcongr; exact (LinearMap.toContinuousLinearMap B).le_opNorm _
      _ = ‖LinearMap.toContinuousLinearMap B‖ * ‖LinearMap.adjoint A (b k)‖ := by
          rw [b.orthonormal.1 k, mul_one, mul_comm]
  have h2 : ∑ k, w k * (‖LinearMap.toContinuousLinearMap B‖ * ‖LinearMap.adjoint A (b k)‖) =
      ‖LinearMap.toContinuousLinearMap B‖ *
        ∑ k, Real.sqrt (w k) * (Real.sqrt (w k) * ‖LinearMap.adjoint A (b k)‖) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsq : Real.sqrt (w k) * Real.sqrt (w k) = w k := Real.mul_self_sqrt (hw k)
    calc w k * (‖LinearMap.toContinuousLinearMap B‖ * ‖LinearMap.adjoint A (b k)‖)
        = ‖LinearMap.toContinuousLinearMap B‖ *
            ((Real.sqrt (w k) * Real.sqrt (w k)) * ‖LinearMap.adjoint A (b k)‖) := by
          rw [hsq]; ring
      _ = ‖LinearMap.toContinuousLinearMap B‖ *
            (Real.sqrt (w k) * (Real.sqrt (w k) * ‖LinearMap.adjoint A (b k)‖)) := by ring
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun k => Real.sqrt (w k)) (fun k => Real.sqrt (w k) * ‖LinearMap.adjoint A (b k)‖)
  have hsq1 : ∑ k, Real.sqrt (w k) ^ 2 = 1 := by simpa [Real.sq_sqrt (hw _)] using hsum
  have hsq2 : ∑ k, (Real.sqrt (w k) * ‖LinearMap.adjoint A (b k)‖) ^ 2 =
      ∑ k, w k * ‖LinearMap.adjoint A (b k)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw k)]
  rw [hsq1, Real.sqrt_one, one_mul, hsq2] at hcs
  calc ‖∑ k, (w k : ℂ) * ⟪b k, (A * B) (b k)⟫_ℂ‖
      ≤ ∑ k, w k * (‖LinearMap.toContinuousLinearMap B‖ * ‖LinearMap.adjoint A (b k)‖) := h1
    _ = ‖LinearMap.toContinuousLinearMap B‖ *
          ∑ k, Real.sqrt (w k) * (Real.sqrt (w k) * ‖LinearMap.adjoint A (b k)‖) := h2
    _ ≤ ‖LinearMap.toContinuousLinearMap B‖ *
          Real.sqrt (∑ k, w k * ‖LinearMap.adjoint A (b k)‖ ^ 2) := by gcongr

private lemma approx_wick_step2
    (ρ : Module.End ℂ (Fock ι)) (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    (γ : Matrix ι ι ℂ)
    (hγ : ∀ i j : ι, γ i j = LinearMap.trace ℂ (Fock ι) (create j * annihilate i * ρ))
    (B ε : ℝ) (hB : 0 ≤ B) (hε : 0 ≤ ε) :
    ∀ {m : ℕ} (f_p g g_p g_m : Fin m → (ι → ℂ)),
      (∀ a, g a = g_p a + g_m a) →
      (∀ a, vecNorm (f_p a) ≤ B) →
      (∀ a, vecNorm (g a) ≤ B) →
      (∀ a, vecNorm (g_p a) ≤ B) →
      (∀ a, Real.sqrt ((star (g_m a) ⬝ᵥ (γ *ᵥ g_m a)).re) ≤ ε) →
      (∀ a, Real.sqrt ((star (g_p a) ⬝ᵥ ((1 - γ) *ᵥ g_p a)).re) ≤ ε) →
      ‖LinearMap.trace ℂ (Fock ι) (rotCreProd f_p * rotAnnProd g * ρ) -
        (Matrix.of fun a b : Fin m => star (g_p a) ⬝ᵥ f_p b).det‖ ≤
      (2 * (m : ℝ) * (m.factorial : ℝ)) * B ^ (2 * m - 1) * ε := by
  intro m
  induction m with
  | zero =>
    intro f_p g g_p g_m _ _ _ _ _ _
    simp [rotCreProd_zero, rotAnnProd_zero, htr]
  | succ m ih =>
    intro f_p g g_p g_m hg hfp hgn hgp hgm_err hgp_err
    rw [rotAnnProd_succ, hg 0, rotAnn_add_aux, mul_add, mul_add, add_mul, map_add]
    rw [← mul_assoc (rotCreProd f_p), ← mul_assoc (rotCreProd f_p),
      rotCreProd_mul_rotAnnProd_mul_rotAnn, add_mul, neg_mul, map_add, map_neg, Finset.sum_mul,
      map_sum]
    rw [Matrix.det_succ_row_zero]
    simp only [Matrix.of_apply]
    have hsplit :
        (-LinearMap.trace ℂ (Fock ι) (rotAnn (g_p 0) * rotCreProd f_p * rotAnnProd (g ∘ Fin.succ) * ρ) +
          ∑ j : Fin (m + 1),
            LinearMap.trace ℂ (Fock ι)
              (((-1 : ℂ) ^ (j : ℕ) * (star (g_p 0) ⬝ᵥ f_p j)) •
                (rotCreProd (f_p ∘ j.succAbove) * rotAnnProd (g ∘ Fin.succ)) * ρ) +
          LinearMap.trace ℂ (Fock ι)
            (rotCreProd f_p * rotAnnProd (g ∘ Fin.succ) * rotAnn (g_m 0) * ρ)) -
        ∑ j : Fin (m + 1),
          (-1 : ℂ) ^ (j : ℕ) * (star (g_p 0) ⬝ᵥ f_p j) *
            ((Matrix.of fun a b : Fin (m + 1) => star (g_p a) ⬝ᵥ f_p b).submatrix
              Fin.succ j.succAbove).det =
        (-LinearMap.trace ℂ (Fock ι) (rotAnn (g_p 0) * rotCreProd f_p * rotAnnProd (g ∘ Fin.succ) * ρ)) +
        LinearMap.trace ℂ (Fock ι)
          (rotCreProd f_p * rotAnnProd (g ∘ Fin.succ) * rotAnn (g_m 0) * ρ) +
        ∑ j : Fin (m + 1),
          ((-1 : ℂ) ^ (j : ℕ) * (star (g_p 0) ⬝ᵥ f_p j)) *
            (LinearMap.trace ℂ (Fock ι)
                (rotCreProd (f_p ∘ j.succAbove) * rotAnnProd (g ∘ Fin.succ) * ρ) -
              (Matrix.of fun a b : Fin m =>
                star (g_p a.succ) ⬝ᵥ f_p (j.succAbove b)).det) := by
      have hsum_eq :
          ∑ j : Fin (m + 1),
            LinearMap.trace ℂ (Fock ι)
              (((-1 : ℂ) ^ (j : ℕ) * (star (g_p 0) ⬝ᵥ f_p j)) •
                (rotCreProd (f_p ∘ j.succAbove) * rotAnnProd (g ∘ Fin.succ)) * ρ) =
          ∑ j : Fin (m + 1),
            ((-1 : ℂ) ^ (j : ℕ) * (star (g_p 0) ⬝ᵥ f_p j)) *
              LinearMap.trace ℂ (Fock ι)
                (rotCreProd (f_p ∘ j.succAbove) * rotAnnProd (g ∘ Fin.succ) * ρ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
      rw [hsum_eq]
      have hsub_eq :
          ∑ j : Fin (m + 1),
            (-1 : ℂ) ^ (j : ℕ) * (star (g_p 0) ⬝ᵥ f_p j) *
              ((Matrix.of fun a b : Fin (m + 1) => star (g_p a) ⬝ᵥ f_p b).submatrix
                Fin.succ j.succAbove).det =
          ∑ j : Fin (m + 1),
            ((-1 : ℂ) ^ (j : ℕ) * (star (g_p 0) ⬝ᵥ f_p j)) *
              (Matrix.of fun a b : Fin m =>
                star (g_p a.succ) ⬝ᵥ f_p (j.succAbove b)).det := rfl
      rw [hsub_eq]
      have hdiff_sum :
          (∑ j : Fin (m + 1),
            ((-1 : ℂ) ^ (j : ℕ) * (star (g_p 0) ⬝ᵥ f_p j)) *
              LinearMap.trace ℂ (Fock ι)
                (rotCreProd (f_p ∘ j.succAbove) * rotAnnProd (g ∘ Fin.succ) * ρ)) -
          (∑ j : Fin (m + 1),
            ((-1 : ℂ) ^ (j : ℕ) * (star (g_p 0) ⬝ᵥ f_p j)) *
              (Matrix.of fun a b : Fin m =>
                star (g_p a.succ) ⬝ᵥ f_p (j.succAbove b)).det) =
          ∑ j : Fin (m + 1),
            ((-1 : ℂ) ^ (j : ℕ) * (star (g_p 0) ⬝ᵥ f_p j)) *
              (LinearMap.trace ℂ (Fock ι)
                  (rotCreProd (f_p ∘ j.succAbove) * rotAnnProd (g ∘ Fin.succ) * ρ) -
                (Matrix.of fun a b : Fin m =>
                  star (g_p a.succ) ⬝ᵥ f_p (j.succAbove b)).det) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => (mul_sub _ _ _).symm
      rw [← hdiff_sum]
      ring
    rw [hsplit]
    have hop : ‖LinearMap.toContinuousLinearMap (rotCreProd f_p * rotAnnProd (g ∘ Fin.succ))‖ ≤
        B ^ (2 * m + 1) := by
      refine (opNorm_mul_le _ _).trans ?_
      calc ‖LinearMap.toContinuousLinearMap (rotCreProd f_p)‖ *
              ‖LinearMap.toContinuousLinearMap (rotAnnProd (g ∘ Fin.succ))‖
          ≤ B ^ (m + 1) * B ^ m :=
            mul_le_mul (opNorm_rotCreProd_le f_p B hB hfp)
              (opNorm_rotAnnProd_le (g ∘ Fin.succ) B hB fun a => hgn a.succ)
              (norm_nonneg _) (pow_nonneg hB _)
        _ = B ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega
    have hE1 : ‖-LinearMap.trace ℂ (Fock ι)
        (rotAnn (g_p 0) * rotCreProd f_p * rotAnnProd (g ∘ Fin.succ) * ρ)‖ ≤
        B ^ (2 * m + 1) * ε := by
      rw [norm_neg, mul_assoc (rotAnn (g_p 0))]
      refine (trace_norm_mul_left_le ρ hpos htr (rotAnn (g_p 0))
        (rotCreProd f_p * rotAnnProd (g ∘ Fin.succ))).trans ?_
      rw [adjoint_rotAnn, trace_rotAnn_rotCre_aux ρ htr γ hγ (g_p 0) (g_p 0)]
      exact mul_le_mul hop (hgp_err 0) (Real.sqrt_nonneg _) (pow_nonneg hB _)
    have hE2 : ‖LinearMap.trace ℂ (Fock ι)
        (rotCreProd f_p * rotAnnProd (g ∘ Fin.succ) * rotAnn (g_m 0) * ρ)‖ ≤
        B ^ (2 * m + 1) * ε := by
      refine (trace_norm_mul_right_le ρ hpos htr
        (rotCreProd f_p * rotAnnProd (g ∘ Fin.succ)) (rotAnn (g_m 0))).trans ?_
      rw [adjoint_rotAnn, trace_rotCre_mul_rotAnn ρ γ hγ (g_m 0) (g_m 0)]
      exact mul_le_mul hop (hgm_err 0) (Real.sqrt_nonneg _) (pow_nonneg hB _)
    have hE3 : ‖∑ j : Fin (m + 1),
        ((-1 : ℂ) ^ (j : ℕ) * (star (g_p 0) ⬝ᵥ f_p j)) *
          (LinearMap.trace ℂ (Fock ι)
              (rotCreProd (f_p ∘ j.succAbove) * rotAnnProd (g ∘ Fin.succ) * ρ) -
            (Matrix.of fun a b : Fin m =>
              star (g_p a.succ) ⬝ᵥ f_p (j.succAbove b)).det)‖ ≤
        ((m + 1 : ℝ) * (2 * (m : ℝ) * (m.factorial : ℝ))) * B ^ (2 * m + 1) * ε := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j : Fin (m + 1),
          ‖((-1 : ℂ) ^ (j : ℕ) * (star (g_p 0) ⬝ᵥ f_p j)) *
            (LinearMap.trace ℂ (Fock ι)
                (rotCreProd (f_p ∘ j.succAbove) * rotAnnProd (g ∘ Fin.succ) * ρ) -
              (Matrix.of fun a b : Fin m =>
                star (g_p a.succ) ⬝ᵥ f_p (j.succAbove b)).det)‖ ≤
          (2 * (m : ℝ) * (m.factorial : ℝ)) * B ^ (2 * m + 1) * ε := by
        intro j
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have hdot : ‖star (g_p 0) ⬝ᵥ f_p j‖ ≤ B ^ 2 :=
          (norm_star_dotProduct_le _ _).trans
            (by rw [sq]; exact mul_le_mul (hgp 0) (hfp j) (vecNorm_nonneg _) hB)
        have hih := ih (f_p ∘ j.succAbove) (g ∘ Fin.succ) (g_p ∘ Fin.succ) (g_m ∘ Fin.succ)
          (fun a => hg a.succ) (fun a => hfp (j.succAbove a))
          (fun a => hgn a.succ) (fun a => hgp a.succ)
          (fun a => hgm_err a.succ) (fun a => hgp_err a.succ)
        cases m with
        | zero =>
          simp only [Nat.cast_zero, mul_zero, zero_mul] at hih ⊢
          have h0 : ‖LinearMap.trace ℂ (Fock ι)
                (rotCreProd (f_p ∘ j.succAbove) * rotAnnProd (g ∘ Fin.succ) * ρ) -
              (Matrix.of fun a b : Fin 0 =>
                star (g_p a.succ) ⬝ᵥ f_p (j.succAbove b)).det‖ = 0 :=
            le_antisymm hih (norm_nonneg _)
          rw [h0, mul_zero]
        | succ m' =>
          have hpow : B ^ 2 * B ^ (2 * (m' + 1) - 1) = B ^ (2 * (m' + 1) + 1) := by
            rw [← pow_add]; congr 1; omega
          calc ‖star (g_p 0) ⬝ᵥ f_p j‖ * _
              ≤ B ^ 2 * ((2 * ((m' + 1 : ℕ) : ℝ) * ((m' + 1).factorial : ℝ)) *
                  B ^ (2 * (m' + 1) - 1) * ε) :=
                mul_le_mul hdot hih (norm_nonneg _) (sq_nonneg B)
            _ = (2 * ((m' + 1 : ℕ) : ℝ) * ((m' + 1).factorial : ℝ)) *
                  (B ^ 2 * B ^ (2 * (m' + 1) - 1)) * ε := by ring
            _ = (2 * ((m' + 1 : ℕ) : ℝ) * ((m' + 1).factorial : ℝ)) *
                  B ^ (2 * (m' + 1) + 1) * ε := by rw [hpow]
      calc ∑ j : Fin (m + 1), _
          ≤ ∑ _j : Fin (m + 1), (2 * (m : ℝ) * (m.factorial : ℝ)) * B ^ (2 * m + 1) * ε :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = ((m + 1 : ℝ) * (2 * (m : ℝ) * (m.factorial : ℝ))) * B ^ (2 * m + 1) * ε := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    have hsum_le := add_le_add (add_le_add hE1 hE2) hE3
    refine hsum_le.trans ?_
    have hexp : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hexp]
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℝ)) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac1 : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (m + 1)
    have hcoeff : 2 + (m + 1 : ℝ) * (2 * (m : ℝ) * (m.factorial : ℝ)) ≤
        2 * ((m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
      rw [hfac]; push_cast
      nlinarith [hfac1, hfac]
    have hnonneg : 0 ≤ B ^ (2 * m + 1) * ε := mul_nonneg (pow_nonneg hB _) hε
    calc B ^ (2 * m + 1) * ε + B ^ (2 * m + 1) * ε +
            ((m + 1 : ℝ) * (2 * (m : ℝ) * (m.factorial : ℝ))) * B ^ (2 * m + 1) * ε
        = (2 + (m + 1 : ℝ) * (2 * (m : ℝ) * (m.factorial : ℝ))) * (B ^ (2 * m + 1) * ε) := by ring
      _ ≤ (2 * ((m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)) * (B ^ (2 * m + 1) * ε) :=
          mul_le_mul_of_nonneg_right hcoeff hnonneg
      _ = 2 * ((m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) * B ^ (2 * m + 1) * ε := by ring

private lemma rotCreProd_sub_eq_sum {m : ℕ} (f f_p f_m : Fin m → (ι → ℂ))
    (hf : ∀ a, f a = f_p a + f_m a) :
    ∃ R : Fin m → Module.End ℂ (Fock ι),
      (∀ B, 0 ≤ B → (∀ a, vecNorm (f a) ≤ B) → (∀ a, vecNorm (f_p a) ≤ B) →
        ∀ k, ‖LinearMap.toContinuousLinearMap (R k)‖ ≤ B ^ (m - 1)) ∧
      rotCreProd f - rotCreProd f_p = ∑ k : Fin m, rotCre (f_m k) * R k := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun _ _ _ _ k => Fin.elim0 k, by simp [rotCreProd_zero]⟩
  | succ m ih =>
    obtain ⟨R', hR'norm, hR'eq⟩ := ih (f ∘ Fin.succ) (f_p ∘ Fin.succ) (f_m ∘ Fin.succ)
      (fun a => hf a.succ)
    refine ⟨Fin.cons (rotCreProd (f ∘ Fin.succ))
        (fun k => -(rotCre (f_p 0) * R' k)), ?_, ?_⟩
    · intro B hB hfn hfp k
      refine Fin.cases ?_ ?_ k
      · simp only [Fin.cons_zero, Nat.add_sub_cancel]
        exact opNorm_rotCreProd_le (f ∘ Fin.succ) B hB fun a => hfn a.succ
      · intro k'
        simp only [Fin.cons_succ, Nat.add_sub_cancel]
        rw [map_neg, norm_neg]
        cases m with
        | zero => exact Fin.elim0 k'
        | succ m' =>
          have hpow : B * B ^ (m' + 1 - 1) = B ^ (m' + 1) := by
            rw [← pow_succ']; congr 1
          refine (opNorm_mul_le _ _).trans ?_
          rw [← hpow]
          exact mul_le_mul ((opNorm_rotCre_le _).trans (hfp 0))
            (hR'norm B hB (fun a => hfn a.succ) (fun a => hfp a.succ) k')
            (norm_nonneg _) hB
    · rw [Fin.sum_univ_succ, Fin.cons_zero, rotCreProd_succ f, rotCreProd_succ f_p,
        hf 0, rotCre_add, add_mul]
      have h1 : rotCre (f_p 0) * rotCreProd (f ∘ Fin.succ) +
          rotCre (f_m 0) * rotCreProd (f ∘ Fin.succ) -
          rotCre (f_p 0) * rotCreProd (f_p ∘ Fin.succ) =
        rotCre (f_m 0) * rotCreProd (f ∘ Fin.succ) +
          rotCre (f_p 0) * (rotCreProd (f ∘ Fin.succ) - rotCreProd (f_p ∘ Fin.succ)) := by
        rw [mul_sub]; abel
      rw [h1, hR'eq, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Fin.cons_succ, Function.comp_apply, mul_neg, ← mul_assoc]
      have hswap : rotCre (f_p 0) * rotCre (f_m k.succ) =
          -(rotCre (f_m k.succ) * rotCre (f_p 0)) :=
        eq_neg_of_add_eq_zero_left (rotCre_anticomm (f_p 0) (f_m k.succ))
      rw [hswap, neg_mul]

/-- **Quantitative CAR mode-by-mode Wick stability:**
For any state `ρ` on `Fock ι` with one-particle density matrix `γ` and any `m` creation/annihilation
modes decomposed as `f a = f_p a + f_m a` and `g a = g_p a + g_m a`, if the norms of `f a, g a,
f_p a, g_p a` are bounded by `B` and the occupancy errors `√⟨f_m a, γ f_m a⟩`, `√⟨g_m a, γ g_m a⟩`,
and `√⟨g_p a, (1 - γ) g_p a⟩` are bounded by `ε`, then the normal-ordered expectation
`Tr(a†(f 0) ⋯ a†(f (m-1)) a(g (m-1)) ⋯ a(g 0) * ρ)` differs from `det(⟨g_p a, f_p b⟩)` by at most
`3 * m * m! * B^(2m - 1) * ε`. -/
theorem approx_wick_modes
    (ρ : Module.End ℂ (Fock ι)) (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    (γ : Matrix ι ι ℂ)
    (hγ : ∀ i j : ι, γ i j = LinearMap.trace ℂ (Fock ι) (create j * annihilate i * ρ))
    {m : ℕ} (f g f_p f_m g_p g_m : Fin m → (ι → ℂ))
    (B ε : ℝ) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hf : ∀ a, f a = f_p a + f_m a) (hg : ∀ a, g a = g_p a + g_m a)
    (hfn : ∀ a, vecNorm (f a) ≤ B) (hgn : ∀ a, vecNorm (g a) ≤ B)
    (hfp : ∀ a, vecNorm (f_p a) ≤ B) (hgp : ∀ a, vecNorm (g_p a) ≤ B)
    (hfm_err : ∀ a, Real.sqrt ((star (f_m a) ⬝ᵥ (γ *ᵥ f_m a)).re) ≤ ε)
    (hgm_err : ∀ a, Real.sqrt ((star (g_m a) ⬝ᵥ (γ *ᵥ g_m a)).re) ≤ ε)
    (hgp_err : ∀ a, Real.sqrt ((star (g_p a) ⬝ᵥ ((1 - γ) *ᵥ g_p a)).re) ≤ ε) :
    ‖LinearMap.trace ℂ (Fock ι) (rotCreProd f * rotAnnProd g * ρ) -
      (Matrix.of fun a b : Fin m => star (g_p a) ⬝ᵥ f_p b).det‖ ≤
    (3 * (m : ℝ) * (m.factorial : ℝ)) * B ^ (2 * m - 1) * ε := by
  have hsplit :
      LinearMap.trace ℂ (Fock ι) (rotCreProd f * rotAnnProd g * ρ) -
        (Matrix.of fun a b : Fin m => star (g_p a) ⬝ᵥ f_p b).det =
      LinearMap.trace ℂ (Fock ι) ((rotCreProd f - rotCreProd f_p) * rotAnnProd g * ρ) +
      (LinearMap.trace ℂ (Fock ι) (rotCreProd f_p * rotAnnProd g * ρ) -
        (Matrix.of fun a b : Fin m => star (g_p a) ⬝ᵥ f_p b).det) := by
    rw [sub_mul, sub_mul, map_sub]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h2 := approx_wick_step2 ρ hpos htr γ hγ B ε hB hε f_p g g_p g_m
    hg hfp hgn hgp hgm_err hgp_err
  obtain ⟨R, hRnorm, hReq⟩ := rotCreProd_sub_eq_sum f f_p f_m hf
  have h1 : ‖LinearMap.trace ℂ (Fock ι) ((rotCreProd f - rotCreProd f_p) * rotAnnProd g * ρ)‖ ≤
      ((m : ℝ) * (m.factorial : ℝ)) * B ^ (2 * m - 1) * ε := by
    rw [hReq, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine (norm_sum_le _ _).trans ?_
    cases m with
    | zero => simp
    | succ m' =>
      have hterm : ∀ k : Fin (m' + 1),
          ‖LinearMap.trace ℂ (Fock ι) (rotCre (f_m k) * R k * rotAnnProd g * ρ)‖ ≤
            B ^ (2 * (m' + 1) - 1) * ε := by
        intro k
        rw [mul_assoc (rotCre (f_m k))]
        refine (trace_norm_mul_left_le ρ hpos htr (rotCre (f_m k)) (R k * rotAnnProd g)).trans ?_
        rw [adjoint_rotCre, trace_rotCre_mul_rotAnn ρ γ hγ (f_m k) (f_m k)]
        have hop : ‖LinearMap.toContinuousLinearMap (R k * rotAnnProd g)‖ ≤
            B ^ (2 * (m' + 1) - 1) := by
          refine (opNorm_mul_le _ _).trans ?_
          have hpow : B ^ (m' + 1 - 1) * B ^ (m' + 1) = B ^ (2 * (m' + 1) - 1) := by
            rw [← pow_add]; congr 1; omega
          rw [← hpow]
          exact mul_le_mul (hRnorm B hB hfn hfp k) (opNorm_rotAnnProd_le g B hB hgn)
            (norm_nonneg _) (pow_nonneg hB _)
        exact mul_le_mul hop (hfm_err k) (Real.sqrt_nonneg _) (pow_nonneg hB _)
      calc ∑ k : Fin (m' + 1), _
          ≤ ∑ _k : Fin (m' + 1), B ^ (2 * (m' + 1) - 1) * ε :=
            Finset.sum_le_sum fun k _ => hterm k
        _ = ((m' + 1 : ℕ) : ℝ) * B ^ (2 * (m' + 1) - 1) * ε := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ (((m' + 1 : ℕ) : ℝ) * ((m' + 1).factorial : ℝ)) * B ^ (2 * (m' + 1) - 1) * ε := by
            have hfac : (1 : ℝ) ≤ ((m' + 1).factorial : ℝ) := by
              exact_mod_cast Nat.factorial_pos (m' + 1)
            have hnn : 0 ≤ B ^ (2 * (m' + 1) - 1) * ε := mul_nonneg (pow_nonneg hB _) hε
            have hnn2 : (0 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith [mul_nonneg hnn2 hnn]
  linarith

private def vacVec : Fock ι := EuclideanSpace.single (∅ : Finset ι) (1 : ℂ)

private lemma annihilate_vacVec (i : ι) : annihilate i (vacVec (ι := ι)) = 0 := by
  ext S
  rw [annihilate_apply]
  by_cases hi : i ∈ S
  · simp [hi]
  · simp only [hi, ↓reduceIte, vacVec, PiLp.zero_apply]
    have hne : insert i S ≠ (∅ : Finset ι) := Finset.insert_ne_empty i S
    have h0 : (EuclideanSpace.single (∅ : Finset ι) (1 : ℂ)).ofLp (insert i S) = 0 := by
      change (Pi.single (∅ : Finset ι) (1 : ℂ) : Finset ι → ℂ) (insert i S) = 0
      simp [Pi.single_apply, hne]
    rw [h0, mul_zero]

private lemma rotAnn_vacVec (g : ι → ℂ) : rotAnn g (vacVec (ι := ι)) = 0 := by
  unfold rotAnn
  simp [LinearMap.sum_apply, annihilate_vacVec]

private lemma norm_vacVec : ‖vacVec (ι := ι)‖ = 1 := by
  unfold vacVec; simp

private def rotBasisVec (e : ι → (ι → ℂ)) (T : Finset ι) : Fock ι :=
  let enum := (Fintype.equivFin ι).symm
  (List.finRange (Fintype.card ι)).foldr
    (fun a acc => if enum a ∈ T then rotCre (e (enum a)) acc else acc) vacVec

private lemma rotAnn_foldr_eq_zero (e : ι → (ι → ℂ))
    (horth : ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0)
    (T : Finset ι) (k : ι) :
    ∀ (L : List (Fin (Fintype.card ι))),
      (∀ b ∈ L, (Fintype.equivFin ι).symm b ≠ k) →
      rotAnn (e k) (L.foldr (fun b acc =>
          if (Fintype.equivFin ι).symm b ∈ T then rotCre (e ((Fintype.equivFin ι).symm b)) acc
          else acc) vacVec) = 0 := by
  intro L hL
  induction L with
  | nil => exact rotAnn_vacVec (e k)
  | cons b L' ih =>
    simp only [List.foldr_cons]
    have hb : (Fintype.equivFin ι).symm b ≠ k := hL b (by simp)
    have hL' : ∀ c ∈ L', (Fintype.equivFin ι).symm c ≠ k := fun c hc => hL c (by simp [hc])
    by_cases hmb : (Fintype.equivFin ι).symm b ∈ T
    · rw [ite_eq_left hmb]
      have hswap : rotAnn (e k) * rotCre (e ((Fintype.equivFin ι).symm b)) =
          -(rotCre (e ((Fintype.equivFin ι).symm b)) * rotAnn (e k)) := by
        have h := rotAnn_rotCre_anticomm (e k) (e ((Fintype.equivFin ι).symm b))
        rw [horth, ite_eq_right (Ne.symm hb), zero_smul] at h
        exact eq_neg_of_add_eq_zero_left h
      have hact := LinearMap.congr_fun hswap
        (L'.foldr (fun c acc =>
          if (Fintype.equivFin ι).symm c ∈ T then rotCre (e ((Fintype.equivFin ι).symm c)) acc
          else acc) vacVec)
      simp only [Module.End.mul_apply, LinearMap.neg_apply] at hact
      rw [hact, ih hL', map_zero, neg_zero]
    · rw [ite_eq_right hmb]
      exact ih hL'

private lemma rotNumber_foldr (e : ι → (ι → ℂ))
    (horth : ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0)
    (T : Finset ι) (k : ι) :
    ∀ (L : List (Fin (Fintype.card ι))), L.Nodup →
      (rotCre (e k) * rotAnn (e k))
        (L.foldr (fun a acc =>
          if (Fintype.equivFin ι).symm a ∈ T then rotCre (e ((Fintype.equivFin ι).symm a)) acc
          else acc) vacVec) =
      if Fintype.equivFin ι k ∈ L ∧ k ∈ T then
        L.foldr (fun a acc =>
          if (Fintype.equivFin ι).symm a ∈ T then rotCre (e ((Fintype.equivFin ι).symm a)) acc
          else acc) vacVec
      else 0 := by
  intro L hnd
  induction L with
  | nil => simp [Module.End.mul_apply, rotAnn_vacVec]
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldr_cons, List.mem_cons]
    by_cases hak : Fintype.equivFin ι k = a
    · have hsymm : (Fintype.equivFin ι).symm a = k := by rw [← hak]; simp
      have hLnot : ∀ b ∈ L, (Fintype.equivFin ι).symm b ≠ k := by
        intro b hb hbk
        apply hnd.1
        rw [← hak, ← hbk]
        simp [hb]
      have hzero := rotAnn_foldr_eq_zero e horth T k L hLnot
      by_cases hmem : k ∈ T
      · simp only [hsymm, hmem, hak, true_or, and_self, ↓reduceIte]
        rw [Module.End.mul_apply]
        have hcar : rotAnn (e k) * rotCre (e k) =
            (1 : Module.End ℂ (Fock ι)) - rotCre (e k) * rotAnn (e k) := by
          have h := rotAnn_rotCre_anticomm (e k) (e k)
          rw [horth, ite_eq_left rfl, one_smul] at h
          exact eq_sub_of_add_eq h
        have hact := LinearMap.congr_fun hcar
          (L.foldr (fun b acc =>
            if (Fintype.equivFin ι).symm b ∈ T then rotCre (e ((Fintype.equivFin ι).symm b)) acc
            else acc) vacVec)
        simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply] at hact
        rw [hact, hzero, map_zero, sub_zero]
      · simp only [hsymm, hmem, and_false, ↓reduceIte]
        rw [Module.End.mul_apply, hzero, map_zero]
    · have hne : (Fintype.equivFin ι).symm a ≠ k := fun h => hak (by rw [← h]; simp)
      simp only [hak, false_or]
      by_cases hma : (Fintype.equivFin ι).symm a ∈ T
      · rw [ite_eq_left hma]
        have hcomm : (rotCre (e k) * rotAnn (e k)) * rotCre (e ((Fintype.equivFin ι).symm a)) =
            rotCre (e ((Fintype.equivFin ι).symm a)) * (rotCre (e k) * rotAnn (e k)) := by
          have h1 : rotAnn (e k) * rotCre (e ((Fintype.equivFin ι).symm a)) =
              -(rotCre (e ((Fintype.equivFin ι).symm a)) * rotAnn (e k)) := by
            have h := rotAnn_rotCre_anticomm (e k) (e ((Fintype.equivFin ι).symm a))
            rw [horth, ite_eq_right (Ne.symm hne), zero_smul] at h
            exact eq_neg_of_add_eq_zero_left h
          have h2 : rotCre (e k) * rotCre (e ((Fintype.equivFin ι).symm a)) =
              -(rotCre (e ((Fintype.equivFin ι).symm a)) * rotCre (e k)) :=
            eq_neg_of_add_eq_zero_left (rotCre_anticomm _ _)
          rw [mul_assoc, h1, mul_neg, ← mul_assoc, h2, neg_mul, neg_neg, mul_assoc]
        have hact := LinearMap.congr_fun hcomm
          (L.foldr (fun b acc =>
            if (Fintype.equivFin ι).symm b ∈ T then rotCre (e ((Fintype.equivFin ι).symm b)) acc
            else acc) vacVec)
        change (rotCre (e k) * rotAnn (e k)) (rotCre (e ((Fintype.equivFin ι).symm a)) _) =
          rotCre (e ((Fintype.equivFin ι).symm a)) ((rotCre (e k) * rotAnn (e k)) _) at hact
        rw [hact, ih hnd.2]
        split_ifs <;> simp
      · rw [ite_eq_right hma]
        exact ih hnd.2

private lemma rotNumber_rotBasisVec (e : ι → (ι → ℂ))
    (horth : ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0)
    (T : Finset ι) (k : ι) :
    (rotCre (e k) * rotAnn (e k)) (rotBasisVec e T) =
      if k ∈ T then rotBasisVec e T else 0 := by
  unfold rotBasisVec
  rw [rotNumber_foldr e horth T k (List.finRange (Fintype.card ι)) (List.nodup_finRange _)]
  simp [List.mem_finRange]

private lemma norm_foldr_eq_one (e : ι → (ι → ℂ))
    (horth : ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0)
    (T : Finset ι) :
    ∀ (L : List (Fin (Fintype.card ι))), L.Nodup →
      ‖L.foldr (fun a acc =>
          if (Fintype.equivFin ι).symm a ∈ T then rotCre (e ((Fintype.equivFin ι).symm a)) acc
          else acc) vacVec‖ = 1 := by
  intro L hnd
  induction L with
  | nil => exact norm_vacVec
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldr_cons]
    set χ := L.foldr (fun b acc =>
      if (Fintype.equivFin ι).symm b ∈ T then rotCre (e ((Fintype.equivFin ι).symm b)) acc
      else acc) vacVec
    by_cases hma : (Fintype.equivFin ι).symm a ∈ T
    · rw [ite_eq_left hma]
      set k := (Fintype.equivFin ι).symm a
      have hnum := rotNumber_foldr e horth T k L hnd.2
      have hnot : Fintype.equivFin ι k ∉ L := by simpa [k] using hnd.1
      rw [ite_eq_right (by simp [hnot])] at hnum
      have hsq : ‖rotCre (e k) χ‖ ^ 2 = ‖χ‖ ^ 2 := by
        have h1 : (⟪rotCre (e k) χ, rotCre (e k) χ⟫_ℂ).re = ‖rotCre (e k) χ‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        have h2 : ⟪rotCre (e k) χ, rotCre (e k) χ⟫_ℂ = ⟪χ, (rotAnn (e k) * rotCre (e k)) χ⟫_ℂ := by
          rw [Module.End.mul_apply, ← adjoint_rotCre, LinearMap.adjoint_inner_right]
        have hcar : rotAnn (e k) * rotCre (e k) =
            (1 : Module.End ℂ (Fock ι)) - rotCre (e k) * rotAnn (e k) := by
          have h := rotAnn_rotCre_anticomm (e k) (e k)
          rw [horth, ite_eq_left rfl, one_smul] at h
          exact eq_sub_of_add_eq h
        rw [← h1, h2, hcar, LinearMap.sub_apply, Module.End.one_apply, hnum, sub_zero,
          inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [ih hnd.2, one_pow] at hsq
      nlinarith [norm_nonneg (rotCre (e k) χ)]
    · rw [ite_eq_right hma]
      exact ih hnd.2

private lemma rotBasisVec_orthonormal (e : ι → (ι → ℂ))
    (horth : ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0) :
    Orthonormal ℂ (rotBasisVec e) := by
  rw [orthonormal_iff_ite]
  intro S T
  by_cases hST : S = T
  · subst hST
    rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K]
    unfold rotBasisVec
    rw [norm_foldr_eq_one e horth S (List.finRange (Fintype.card ι)) (List.nodup_finRange _)]
    simp
  · rw [ite_eq_right hST]
    have hex : ∃ k : ι, (k ∈ S ∧ k ∉ T) ∨ (k ∉ S ∧ k ∈ T) := by
      by_contra h
      push_neg at h
      exact hST (Finset.ext fun k => ⟨(h k).1, fun hkT => by_contra fun hkS => (h k).2 hkS hkT⟩)
    obtain ⟨k, ⟨hkS, hkT⟩ | ⟨hkS, hkT⟩⟩ := hex
    · have hself : LinearMap.adjoint (rotCre (e k) * rotAnn (e k)) =
          rotCre (e k) * rotAnn (e k) := by
        rw [Module.End.mul_eq_comp, LinearMap.adjoint_comp, adjoint_rotCre, adjoint_rotAnn]
      have h1 : ⟪(rotCre (e k) * rotAnn (e k)) (rotBasisVec e S), rotBasisVec e T⟫_ℂ =
          ⟪rotBasisVec e S, (rotCre (e k) * rotAnn (e k)) (rotBasisVec e T)⟫_ℂ := by
        conv_rhs => rw [← hself, LinearMap.adjoint_inner_right]
      rw [rotNumber_rotBasisVec e horth S k, ite_eq_left hkS,
        rotNumber_rotBasisVec e horth T k, ite_eq_right hkT, inner_zero_right] at h1
      exact h1
    · have hself : LinearMap.adjoint (rotCre (e k) * rotAnn (e k)) =
          rotCre (e k) * rotAnn (e k) := by
        rw [Module.End.mul_eq_comp, LinearMap.adjoint_comp, adjoint_rotCre, adjoint_rotAnn]
      have h1 : ⟪(rotCre (e k) * rotAnn (e k)) (rotBasisVec e S), rotBasisVec e T⟫_ℂ =
          ⟪rotBasisVec e S, (rotCre (e k) * rotAnn (e k)) (rotBasisVec e T)⟫_ℂ := by
        conv_rhs => rw [← hself, LinearMap.adjoint_inner_right]
      rw [rotNumber_rotBasisVec e horth S k, ite_eq_right hkS,
        rotNumber_rotBasisVec e horth T k, ite_eq_left hkT, inner_zero_left] at h1
      exact h1.symm

private noncomputable def orthonormalBasisOfCard {κ : Type*} [Fintype κ] [Nonempty κ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (v : κ → E) (hv : Orthonormal ℂ v) (hcard : Fintype.card κ = Module.finrank ℂ E) :
    OrthonormalBasis κ ℂ E :=
  OrthonormalBasis.mk hv (by
    have hsp : Submodule.span ℂ (Set.range v) = ⊤ := by
      have hb := (basisOfLinearIndependentOfCardEqFinrank hv.linearIndependent hcard).span_eq
      simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hb
    exact hsp.ge)

private noncomputable def rotFockBasis (e : ι → (ι → ℂ))
    (horth : ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0) :
    OrthonormalBasis (Finset ι) ℂ (Fock ι) :=
  orthonormalBasisOfCard (rotBasisVec e) (rotBasisVec_orthonormal e horth)
    (by rw [finrank_euclideanSpace])

private lemma matTraceNorm_eq_sum_abs_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    matTraceNorm H = ∑ i : n, |hH.eigenvalues i| := by
  unfold matTraceNorm
  have hsqH : (Hᴴ * H).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self H).isHermitian
  have hchar : (Hᴴ * H).charpoly =
      ∏ i : n, (Polynomial.X - Polynomial.C ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) := by
    have hspec := hH.spectral_theorem
    set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
    have hU : Uᴴ * U = 1 := by
      have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose] using this
    have hHU : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec
    have hHH : Hᴴ * H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      rw [hH.eq]
      conv_lhs => rw [hHU]
      calc (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ) *
              (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ)
          = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Uᴴ * U) *
              Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
              Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) * Uᴴ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i; simp [sq]
    rw [hHH, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  have hroots1 : (Hᴴ * H).charpoly.roots =
      Finset.univ.val.map (fun i => (hsqH.eigenvalues i : ℂ)) :=
    hsqH.roots_charpoly_eq_eigenvalues
  have hroots2 : (Hᴴ * H).charpoly.roots =
      Finset.univ.val.map (fun i => ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) := by
    rw [hchar, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ =>
      Polynomial.X_sub_C_ne_zero _)]
    have hbind : (Finset.univ.val.bind fun a : n =>
        (Polynomial.X - Polynomial.C ((hH.eigenvalues a ^ 2 : ℝ) : ℂ)).roots) =
        Finset.univ.val.map (fun a : n => ((hH.eigenvalues a ^ 2 : ℝ) : ℂ)) := by
      simp_rw [Polynomial.roots_X_sub_C]
      exact Multiset.bind_singleton _ _
    exact hbind
  have hmeq : Finset.univ.val.map (fun i => (hsqH.eigenvalues i : ℂ)) =
      Finset.univ.val.map (fun i => ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) :=
    hroots1.symm.trans hroots2
  have hsum := congrArg (fun s : Multiset ℂ => (s.map fun z => Real.sqrt z.re).sum) hmeq
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re, Real.sqrt_sq_eq_abs] at hsum
  exact hsum

private lemma sum_abs_diag_le_matTraceNorm {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (hH : H.IsHermitian) (e : n → (n → ℂ))
    (horth : ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0) :
    ∑ k : n, |(star (e k) ⬝ᵥ (H *ᵥ e k)).re| ≤ matTraceNorm H := by
  rw [matTraceNorm_eq_sum_abs_eigenvalues H hH]
  set w : n → (n → ℂ) := fun j => (hH.eigenvectorBasis j).ofLp
  have hHmul : ∀ j, H *ᵥ w j = (hH.eigenvalues j : ℂ) • w j := fun j => by
    simpa [w] using hH.mulVec_eigenvectorBasis j
  have hspec_vec : ∀ v : n → ℂ,
      star v ⬝ᵥ (H *ᵥ v) = ∑ j : n, (hH.eigenvalues j : ℂ) * ((‖star (w j) ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    set ev : EuclideanSpace ℂ n := WithLp.toLp 2 v
    have hexp := hH.eigenvectorBasis.sum_repr' ev
    have hv : v = ∑ j : n, (star (w j) ⬝ᵥ v) • w j := by
      funext i
      have hi : v i = ∑ j : n, (⟪hH.eigenvectorBasis j, ev⟫_ℂ • hH.eigenvectorBasis j).ofLp i := by
        have := congrArg (fun x : EuclideanSpace ℂ n => x.ofLp i) hexp.symm
        rw [WithLp.ofLp_sum, Finset.sum_apply] at this
        exact this
      rw [hi, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, w, ev]
      congr 1
      rw [PiLp.inner_apply]
      unfold dotProduct
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [mul_comm]
    have hHv : H *ᵥ v = ∑ j : n, ((hH.eigenvalues j : ℂ) * (star (w j) ⬝ᵥ v)) • w j := by
      conv_lhs => rw [hv]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul, hHmul j, smul_smul, mul_comm]
    rw [hHv, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    have hconj : star v ⬝ᵥ w j = star (star (w j) ⬝ᵥ v) := by
      simp [dotProduct, mul_comm]
    rw [hconj]
    have hsq : star (star (w j) ⬝ᵥ v) * (star (w j) ⬝ᵥ v) = ((‖star (w j) ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    calc (hH.eigenvalues j : ℂ) * (star (w j) ⬝ᵥ v) * star (star (w j) ⬝ᵥ v)
        = (hH.eigenvalues j : ℂ) * (star (star (w j) ⬝ᵥ v) * (star (w j) ⬝ᵥ v)) := by ring
      _ = (hH.eigenvalues j : ℂ) * ((‖star (w j) ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]
  have hparseval : ∀ j : n, ∑ k : n, ‖star (w j) ⬝ᵥ e k‖ ^ 2 = 1 := by
    intro j
    haveI : Nonempty n := ⟨j⟩
    have horth' : Orthonormal ℂ (fun k => WithLp.toLp 2 (e k) : n → EuclideanSpace ℂ n) := by
      rw [orthonormal_iff_ite]
      intro a b
      rw [PiLp.inner_apply]
      have : ∑ l : n, ⟪(WithLp.toLp 2 (e a)).ofLp l, (WithLp.toLp 2 (e b)).ofLp l⟫_ℂ =
          star (e a) ⬝ᵥ e b := by
        unfold dotProduct
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [mul_comm]
      rw [this, horth a b]
    let be : OrthonormalBasis n ℂ (EuclideanSpace ℂ n) :=
      orthonormalBasisOfCard (fun k => WithLp.toLp 2 (e k)) horth'
        (by rw [finrank_euclideanSpace])
    have hps := be.sum_sq_norm_inner_right (hH.eigenvectorBasis j)
    rw [hH.eigenvectorBasis.orthonormal.1 j, one_pow] at hps
    rw [← hps]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ⟪be k, hH.eigenvectorBasis j⟫_ℂ = star (star (w j) ⬝ᵥ e k) := by
      simp only [be, orthonormalBasisOfCard, OrthonormalBasis.coe_mk, PiLp.inner_apply, w]
      unfold dotProduct
      simp only [star_sum, star_mul, Pi.star_apply, star_star]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [mul_comm]
    rw [h1, norm_star]
  calc ∑ k : n, |(star (e k) ⬝ᵥ (H *ᵥ e k)).re|
      = ∑ k : n, |∑ j : n, hH.eigenvalues j * ‖star (w j) ⬝ᵥ e k‖ ^ 2| := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hspec_vec (e k), Complex.re_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        norm_cast
    _ ≤ ∑ k : n, ∑ j : n, |hH.eigenvalues j| * ‖star (w j) ⬝ᵥ e k‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖star (w j) ⬝ᵥ e k‖)]
    _ = ∑ j : n, |hH.eigenvalues j| * ∑ k : n, ‖star (w j) ⬝ᵥ e k‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ j : n, |hH.eigenvalues j| := by
        simp_rw [hparseval, mul_one]

private lemma exists_slater_state_of_proj (P : Matrix ι ι ℂ) (hPh : Pᴴ = P) (hPp : P * P = P) :
    ∃ ψ_P : Fock ι, ‖ψ_P‖ = 1 ∧
      (slaterRankOne ψ_P).IsPositive ∧
      LinearMap.trace ℂ (Fock ι) (slaterRankOne ψ_P) = 1 ∧
      (∀ i j : ι, P i j = LinearMap.trace ℂ (Fock ι) (create j * annihilate i * slaterRankOne ψ_P)) ∧
      (∀ (ρ : Module.End ℂ (Fock ι)) (γ : Matrix ι ι ℂ),
        ρ.IsPositive → LinearMap.trace ℂ (Fock ι) ρ = 1 →
        (∀ i j : ι, γ i j = LinearMap.trace ℂ (Fock ι) (create j * annihilate i * ρ)) →
        1 - (⟪ψ_P, ρ ψ_P⟫_ℂ).re ≤ matTraceNorm (γ - P)) := by
  have hH : P.IsHermitian := hPh
  set e : ι → (ι → ℂ) := fun k => (hH.eigenvectorBasis k).ofLp
  have horth : ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0 := fun i j => by
    have h1 := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i j
    rw [PiLp.inner_apply] at h1
    rw [← h1]
    unfold dotProduct
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [e, mul_comm]
  have heig01 : ∀ k : ι, hH.eigenvalues k = 0 ∨ hH.eigenvalues k = 1 := by
    intro k
    have h1 : P *ᵥ e k = (hH.eigenvalues k : ℂ) • e k := hH.mulVec_eigenvectorBasis k
    have h2 : (P * P) *ᵥ e k = ((hH.eigenvalues k ^ 2 : ℝ) : ℂ) • e k := by
      rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h1, smul_smul]
      push_cast; rw [sq]
    rw [hPp, h1] at h2
    have hne : e k ≠ 0 := by
      intro hz
      have := horth k k
      simp [hz] at this
    have hsub : (((hH.eigenvalues k : ℂ) - ((hH.eigenvalues k ^ 2 : ℝ) : ℂ)) • e k) = 0 := by
      rw [sub_smul, h2, sub_self]
    have hsc : (hH.eigenvalues k : ℂ) = ((hH.eigenvalues k ^ 2 : ℝ) : ℂ) :=
      sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)
    have hr : hH.eigenvalues k = hH.eigenvalues k ^ 2 := by exact_mod_cast hsc
    rcases mul_eq_zero.mp (show hH.eigenvalues k * (hH.eigenvalues k - 1) = 0 by linarith) with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1')
  set S1 : Finset ι := Finset.univ.filter fun k => hH.eigenvalues k = 1
  set ψ_P : Fock ι := rotBasisVec e S1
  let bF := rotFockBasis e horth
  have hψ1 : ‖ψ_P‖ = 1 := (rotBasisVec_orthonormal e horth).1 S1
  have hpure_pos : (slaterRankOne ψ_P).IsPositive := by
    refine ⟨?_, ?_⟩
    · intro x y
      change ⟪⟪ψ_P, x⟫_ℂ • ψ_P, y⟫_ℂ = ⟪x, ⟪ψ_P, y⟫_ℂ • ψ_P⟫_ℂ
      rw [inner_smul_left, inner_smul_right, inner_conj_symm]
      ring
    · intro x
      change 0 ≤ (⟪⟪ψ_P, x⟫_ℂ • ψ_P, x⟫_ℂ).re
      rw [inner_smul_left]
      have hsq : star ⟪ψ_P, x⟫_ℂ * ⟪ψ_P, x⟫_ℂ = ((‖⟪ψ_P, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [show (starRingEnd ℂ) ⟪ψ_P, x⟫_ℂ = star ⟪ψ_P, x⟫_ℂ from rfl, hsq, Complex.ofReal_re]
      exact sq_nonneg _
  have hpure_tr : LinearMap.trace ℂ (Fock ι) (slaterRankOne ψ_P) = 1 := by
    have := trace_mul_slaterRankOne (1 : Module.End ℂ (Fock ι)) ψ_P
    rw [one_mul, Module.End.one_apply, inner_self_eq_norm_sq_to_K, hψ1] at this
    simpa using this
  have h1rdm : ∀ i j : ι, P i j =
      LinearMap.trace ℂ (Fock ι) (create j * annihilate i * slaterRankOne ψ_P) := by
    intro i j
    rw [trace_mul_slaterRankOne, ← rotCre_single j, ← rotAnn_single i]
    have hPi : Pi.single i (1 : ℂ) = ∑ k : ι, star (e k i) • e k := by
      have hexp := hH.eigenvectorBasis.sum_repr' (WithLp.toLp 2 (Pi.single i (1 : ℂ)))
      funext l
      have hl : (Pi.single i (1 : ℂ) : ι → ℂ) l =
          ∑ k : ι, (⟪hH.eigenvectorBasis k, WithLp.toLp 2 (Pi.single i (1 : ℂ))⟫_ℂ •
            hH.eigenvectorBasis k).ofLp l := by
        have := congrArg (fun x : EuclideanSpace ℂ ι => x.ofLp l) hexp.symm
        rw [WithLp.ofLp_sum, Finset.sum_apply] at this
        exact this
      rw [hl, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, e]
      congr 1
      rw [PiLp.inner_apply, Finset.sum_eq_single i]
      · simp
      · intro m _ hmi; simp [Pi.single_eq_of_ne hmi]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hPj : Pi.single j (1 : ℂ) = ∑ k : ι, star (e k j) • e k := by
      have hexp := hH.eigenvectorBasis.sum_repr' (WithLp.toLp 2 (Pi.single j (1 : ℂ)))
      funext l
      have hl : (Pi.single j (1 : ℂ) : ι → ℂ) l =
          ∑ k : ι, (⟪hH.eigenvectorBasis k, WithLp.toLp 2 (Pi.single j (1 : ℂ))⟫_ℂ •
            hH.eigenvectorBasis k).ofLp l := by
        have := congrArg (fun x : EuclideanSpace ℂ ι => x.ofLp l) hexp.symm
        rw [WithLp.ofLp_sum, Finset.sum_apply] at this
        exact this
      rw [hl, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, e]
      congr 1
      rw [PiLp.inner_apply, Finset.sum_eq_single j]
      · simp
      · intro m _ hmj; simp [Pi.single_eq_of_ne hmj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hrotAnn_sum : rotAnn (Pi.single i (1 : ℂ)) = ∑ k : ι, (e k i) • rotAnn (e k) := by
      rw [hPi]
      unfold rotAnn
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul, star_star,
        Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_smul, mul_comm]
    have hrotCre_sum : rotCre (Pi.single j (1 : ℂ)) = ∑ k : ι, star (e k j) • rotCre (e k) := by
      rw [hPj]
      unfold rotCre
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_smul]
    rw [hrotCre_sum, hrotAnn_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right]
    have hpair : ∀ k l : ι,
        ⟪ψ_P, (rotCre (e k) * rotAnn (e l)) ψ_P⟫_ℂ = if k = l ∧ k ∈ S1 then 1 else 0 := by
      intro k l
      by_cases hkl : k = l
      · subst hkl
        rw [rotNumber_rotBasisVec e horth S1 k]
        by_cases hk : k ∈ S1
        · rw [ite_eq_left hk, ite_eq_left ⟨rfl, hk⟩, inner_self_eq_norm_sq_to_K, hψ1]; simp
        · rw [ite_eq_right hk, ite_eq_right (by simp [hk]), inner_zero_right]
      · rw [ite_eq_right (by simp [hkl])]
        by_cases hk : k ∈ S1
        · by_cases hl : l ∈ S1
          · have hck0 : rotCre (e k) ψ_P = 0 := by
              have h1 := rotNumber_rotBasisVec e horth S1 k
              rw [ite_eq_left hk] at h1
              calc rotCre (e k) ψ_P
                  = rotCre (e k) ((rotCre (e k) * rotAnn (e k)) ψ_P) := by rw [h1]
                _ = ((rotCre (e k) * rotCre (e k)) * rotAnn (e k)) ψ_P := by
                    simp [Module.End.mul_apply]
                _ = 0 := by rw [rotCre_mul_self_aux, zero_mul, LinearMap.zero_apply]
            have hswap : rotCre (e k) * rotAnn (e l) = -(rotAnn (e l) * rotCre (e k)) := by
              have h := rotAnn_rotCre_anticomm (e l) (e k)
              rw [horth, ite_eq_right (Ne.symm hkl), zero_smul] at h
              exact eq_neg_of_add_eq_zero_right h
            rw [hswap, LinearMap.neg_apply, Module.End.mul_apply, hck0, map_zero, neg_zero,
              inner_zero_right]
          · have hal0 : rotAnn (e l) ψ_P = 0 := by
              have h1 := rotNumber_rotBasisVec e horth S1 l
              rw [ite_eq_right hl] at h1
              have hsq : ‖rotAnn (e l) ψ_P‖ ^ 2 = 0 := by
                have := congrArg (fun v => (⟪ψ_P, v⟫_ℂ).re) h1
                rw [Module.End.mul_apply, ← adjoint_rotAnn, LinearMap.adjoint_inner_right,
                  inner_self_eq_ofReal_norm_sq, inner_zero_right,
                  Complex.ofReal_re, Complex.zero_re] at this
                exact this
              exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
            rw [Module.End.mul_apply, hal0, map_zero, inner_zero_right]
        · have hak0 : rotAnn (e k) ψ_P = 0 := by
            have h1 := rotNumber_rotBasisVec e horth S1 k
            rw [ite_eq_right hk] at h1
            have hsq : ‖rotAnn (e k) ψ_P‖ ^ 2 = 0 := by
              have := congrArg (fun v => (⟪ψ_P, v⟫_ℂ).re) h1
              rw [Module.End.mul_apply, ← adjoint_rotAnn, LinearMap.adjoint_inner_right,
                inner_self_eq_ofReal_norm_sq, inner_zero_right,
                Complex.ofReal_re, Complex.zero_re] at this
              exact this
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
          rw [Module.End.mul_apply, ← adjoint_rotAnn (e k), LinearMap.adjoint_inner_right,
            hak0, inner_zero_left]
    simp_rw [hpair]
    have hsum_eq : ∑ k : ι, ∑ l : ι, star (e k j) * e l i * (if k = l ∧ k ∈ S1 then 1 else 0) =
        ∑ k : ι, (hH.eigenvalues k : ℂ) * e k i * star (e k j) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · by_cases hk : k ∈ S1
        · have h1 : hH.eigenvalues k = 1 := (Finset.mem_filter.mp hk).2
          simp [hk, h1, mul_comm]
        · have h0 : hH.eigenvalues k = 0 := by
            rcases heig01 k with h0 | h1
            · exact h0
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩) hk
          simp [hk, h0]
      · intro l _ hlk; simp [Ne.symm hlk]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hsum_eq]
    have hPij : P i j = (P *ᵥ Pi.single j (1 : ℂ)) i := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hPij, hPj, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis k]
    simp only [Pi.smul_apply, smul_eq_mul, e, Complex.real_smul]
    ring
  refine ⟨ψ_P, hψ1, hpure_pos, hpure_tr, h1rdm, ?_⟩
  intro ρ γ hpos htr hγ
  let N_exc : Module.End ℂ (Fock ι) :=
    ∑ k : ι, if k ∈ S1 then rotAnn (e k) * rotCre (e k) else rotCre (e k) * rotAnn (e k)
  have hN_basis : ∀ T : Finset ι,
      N_exc (bF T) = (((S1 \ T).card + (T \ S1).card : ℕ) : ℂ) • bF T := by
    intro T
    simp only [N_exc, LinearMap.sum_apply, bF, rotFockBasis, orthonormalBasisOfCard,
      OrthonormalBasis.coe_mk]
    have hterm : ∀ k : ι,
        (if k ∈ S1 then rotAnn (e k) * rotCre (e k) else rotCre (e k) * rotAnn (e k))
          (rotBasisVec e T) =
        (if (k ∈ S1 ∧ k ∉ T) ∨ (k ∉ S1 ∧ k ∈ T) then (1 : ℂ) else 0) • rotBasisVec e T := by
      intro k
      by_cases hk1 : k ∈ S1
      · rw [ite_eq_left hk1]
        have hcar : rotAnn (e k) * rotCre (e k) =
            (1 : Module.End ℂ (Fock ι)) - rotCre (e k) * rotAnn (e k) := by
          have h := rotAnn_rotCre_anticomm (e k) (e k)
          rw [horth, ite_eq_left rfl, one_smul] at h
          exact eq_sub_of_add_eq h
        rw [hcar, LinearMap.sub_apply, Module.End.one_apply, rotNumber_rotBasisVec e horth T k]
        by_cases hkT : k ∈ T <;> simp [hk1, hkT]
      · rw [ite_eq_right hk1, rotNumber_rotBasisVec e horth T k]
        by_cases hkT : k ∈ T <;> simp [hk1, hkT]
    simp_rw [hterm, ← Finset.sum_smul]
    congr 1
    have hcard :
        ∑ k : ι, (if (k ∈ S1 ∧ k ∉ T) ∨ (k ∉ S1 ∧ k ∈ T) then (1 : ℂ) else 0) =
        ∑ k : ι, (if k ∈ S1 \ T then (1 : ℂ) else 0) +
        ∑ k : ι, (if k ∈ T \ S1 then (1 : ℂ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : k ∈ S1 <;> by_cases h2 : k ∈ T <;> simp [h1, h2]
    rw [hcard]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    push_cast; rfl
  have hN_ge : ∀ χ : Fock ι, ‖χ‖ ^ 2 - ‖⟪ψ_P, χ⟫_ℂ‖ ^ 2 ≤ (⟪χ, N_exc χ⟫_ℂ).re := by
    intro χ
    have hexp := bF.sum_repr' χ
    have hNχ : N_exc χ = ∑ T : Finset ι,
        (⟪bF T, χ⟫_ℂ * (((S1 \ T).card + (T \ S1).card : ℕ) : ℂ)) • bF T := by
      conv_lhs => rw [← hexp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [map_smul, hN_basis T, smul_smul]
    have hinner : (⟪χ, N_exc χ⟫_ℂ).re =
        ∑ T : Finset ι, (((S1 \ T).card + (T \ S1).card : ℕ) : ℝ) * ‖⟪bF T, χ⟫_ℂ‖ ^ 2 := by
      rw [hNχ, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [inner_smul_right, ← inner_conj_symm χ (bF T)]
      have hsq : ⟪bF T, χ⟫_ℂ * star ⟪bF T, χ⟫_ℂ = ((‖⟪bF T, χ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hmul : (⟪bF T, χ⟫_ℂ * (((S1 \ T).card + (T \ S1).card : ℕ) : ℂ)) *
            (starRingEnd ℂ) ⟪bF T, χ⟫_ℂ =
          (((((S1 \ T).card + (T \ S1).card : ℕ) : ℝ) * ‖⟪bF T, χ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_natCast, ← hsq]
        change (⟪bF T, χ⟫_ℂ * _) * star ⟪bF T, χ⟫_ℂ = _
        ring
      rw [hmul, Complex.ofReal_re]
    have hps := bF.sum_sq_norm_inner_right χ
    have hψ_eq : bF S1 = ψ_P := by simp [bF, rotFockBasis, orthonormalBasisOfCard, ψ_P]
    rw [hinner, ← hps, ← hψ_eq]
    have hge : ∑ T : Finset ι, (if T = S1 then (0 : ℝ) else 1) * ‖⟪bF T, χ⟫_ℂ‖ ^ 2 ≤
        ∑ T : Finset ι, (((S1 \ T).card + (T \ S1).card : ℕ) : ℝ) * ‖⟪bF T, χ⟫_ℂ‖ ^ 2 := by
      refine Finset.sum_le_sum fun T _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      by_cases hT : T = S1
      · simp [hT]
      · rw [ite_eq_right hT]
        have hpos_card : 1 ≤ (S1 \ T).card + (T \ S1).card := by
          by_contra h0
          push_neg at h0
          have hs1 : S1 \ T = ∅ := Finset.card_eq_zero.mp (by omega)
          have hs2 : T \ S1 = ∅ := Finset.card_eq_zero.mp (by omega)
          exact hT (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hs2)
            (Finset.sdiff_eq_empty_iff_subset.mp hs1))
        exact_mod_cast hpos_card
    refine le_trans ?_ hge
    have hsplit : ∑ T : Finset ι, ‖⟪bF T, χ⟫_ℂ‖ ^ 2 =
        ‖⟪bF S1, χ⟫_ℂ‖ ^ 2 +
        ∑ T : Finset ι, (if T = S1 then (0 : ℝ) else 1) * ‖⟪bF T, χ⟫_ℂ‖ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S1)]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S1)]
      simp only [↓reduceIte, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [ite_eq_right (Finset.mem_erase.mp hT).1, one_mul]
    linarith
  obtain ⟨N, w, b, hw, hsum, hdec, htrB⟩ := state_spectral_decomp ρ hpos htr
  have hfid : 1 - (⟪ψ_P, ρ ψ_P⟫_ℂ).re ≤ (LinearMap.trace ℂ (Fock ι) (N_exc * ρ)).re := by
    have hρψ : (⟪ψ_P, ρ ψ_P⟫_ℂ).re = ∑ j, w j * ‖⟪ψ_P, b j⟫_ℂ‖ ^ 2 := by
      conv_lhs => rw [hdec]
      rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.smul_apply, inner_smul_right]
      change ((w j : ℂ) * ⟪ψ_P, ⟪b j, ψ_P⟫_ℂ • b j⟫_ℂ).re = _
      rw [inner_smul_right, ← inner_conj_symm (b j) ψ_P]
      have hsq : star ⟪ψ_P, b j⟫_ℂ * ⟪ψ_P, b j⟫_ℂ = ((‖⟪ψ_P, b j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [show (starRingEnd ℂ) ⟪ψ_P, b j⟫_ℂ = star ⟪ψ_P, b j⟫_ℂ from rfl, hsq,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [htrB N_exc, Complex.re_sum, hρψ, ← hsum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hre : ((w j : ℂ) * ⟪b j, N_exc (b j)⟫_ℂ).re = w j * (⟪b j, N_exc (b j)⟫_ℂ).re := by simp
    rw [hre, ← mul_one_sub]
    refine mul_le_mul_of_nonneg_left ?_ (hw j)
    have h := hN_ge (b j)
    rw [b.orthonormal.1 j, one_pow] at h
    exact h
  refine hfid.trans ?_
  have htrN : (LinearMap.trace ℂ (Fock ι) (N_exc * ρ)).re ≤
      ∑ k : ι, |(star (e k) ⬝ᵥ ((γ - P) *ᵥ e k)).re| := by
    simp only [N_exc, Finset.sum_mul, map_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k ∈ S1
    · rw [ite_eq_left hk, trace_rotAnn_rotCre_aux ρ htr γ hγ (e k) (e k)]
      have h1 : hH.eigenvalues k = 1 := (Finset.mem_filter.mp hk).2
      have hPe : P *ᵥ e k = e k := by
        have := hH.mulVec_eigenvectorBasis k
        rw [h1] at this; simpa [e] using this
      have heq : star (e k) ⬝ᵥ ((1 - γ) *ᵥ e k) = -(star (e k) ⬝ᵥ ((γ - P) *ᵥ e k)) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, hPe, dotProduct_sub,
          dotProduct_sub]
        ring
      rw [heq, Complex.neg_re]
      exact neg_le_abs _
    · rw [ite_eq_right hk, trace_rotCre_mul_rotAnn ρ γ hγ (e k) (e k)]
      have h0 : hH.eigenvalues k = 0 := by
        rcases heig01 k with h0 | h1
        · exact h0
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩) hk
      have hPe : P *ᵥ e k = 0 := by
        have := hH.mulVec_eigenvectorBasis k
        rw [h0] at this; simpa [e] using this
      have heq : star (e k) ⬝ᵥ (γ *ᵥ e k) = star (e k) ⬝ᵥ ((γ - P) *ᵥ e k) := by
        rw [Matrix.sub_mulVec, hPe, sub_zero]
      rw [heq]
      exact le_abs_self _
  have hγH : γ.IsHermitian := oneRDM_isHermitian ρ hpos htr γ hγ
  exact htrN.trans (sum_abs_diag_le_matTraceNorm (γ - P) (hγH.sub hH) e horth)

/-- **Fock-state and total-variation stability around a Slater projection state:**
If `ρ` is a state on `Fock ι` with one-particle density matrix `γ` and `P : Matrix ι ι ℂ` is an
orthogonal projection (`Pᴴ = P`, `P * P = P`), then there exists a pure Slater state `ρ_P` with
one-particle density matrix `P` such that for every operator `A` on `Fock ι`,
`‖Tr(A ρ) - Tr(A ρ_P)‖ ≤ 2 ‖A‖ √‖γ - P‖₁`,
and in particular the occupation-basis distributions satisfy the total-variation bound
`∑ S : Finset ι, |basisProb ρ S - basisProb ρ_P S| ≤ 2 √‖γ - P‖₁`. -/
theorem slater_tv_stability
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
        2 * Real.sqrt (matTraceNorm (γ - P))) := by
  obtain ⟨ψ_P, hψ1, hpure_pos, hpure_tr, h1rdm, hfid⟩ := exists_slater_state_of_proj P hPh hPp
  have hA_bound : ∀ A : Module.End ℂ (Fock ι),
      ‖LinearMap.trace ℂ (Fock ι) (A * ρ) - LinearMap.trace ℂ (Fock ι) (A * slaterRankOne ψ_P)‖ ≤
        2 * ‖LinearMap.toContinuousLinearMap A‖ * Real.sqrt (matTraceNorm (γ - P)) := by
    intro A
    obtain ⟨N, w, b, hw, hsum, hdec, htrB⟩ := state_spectral_decomp ρ hpos htr
    rw [htrB A, trace_mul_slaterRankOne]
    have hdiff :
        (∑ k, (w k : ℂ) * ⟪b k, A (b k)⟫_ℂ) - ⟪ψ_P, A ψ_P⟫_ℂ =
          ∑ k, (w k : ℂ) * (⟪b k, A (b k)⟫_ℂ - ⟪ψ_P, A ψ_P⟫_ℂ) := by
      have h1 : (∑ k, (w k : ℂ)) = 1 := by exact_mod_cast hsum
      rw [Finset.sum_congr rfl fun k _ => mul_sub _ _ _, Finset.sum_sub_distrib,
        ← Finset.sum_mul, h1, one_mul]
    rw [hdiff]
    have hterm : ∀ k : Fin N,
        ‖⟪b k, A (b k)⟫_ℂ - ⟪ψ_P, A ψ_P⟫_ℂ‖ ≤
          2 * ‖LinearMap.toContinuousLinearMap A‖ * Real.sqrt (1 - ‖⟪ψ_P, b k⟫_ℂ‖ ^ 2) := by
      intro k
      set c : ℂ := ⟪ψ_P, b k⟫_ℂ
      set α : ℂ := if c = 0 then 1 else star c / (‖c‖ : ℂ)
      have hα_norm : ‖α‖ = 1 := by
        by_cases hc : c = 0
        · simp [α, hc]
        · simp only [α, ite_eq_right hc, norm_div, norm_star, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg c)]
          exact div_self (norm_ne_zero_iff.mpr hc)
      have hαc : α * c = (‖c‖ : ℂ) := by
        by_cases hc : c = 0
        · simp [α, hc]
        · simp only [α, ite_eq_right hc]
          have hsq : star c * c = (‖c‖ : ℂ) ^ 2 := by
            rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              Complex.ofReal_pow]
          field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)]
          exact hsq
      set u : Fock ι := α • b k
      have hu1 : ‖u‖ = 1 := by rw [norm_smul, hα_norm, b.orthonormal.1 k, mul_one]
      have huA : ⟪u, A u⟫_ℂ = ⟪b k, A (b k)⟫_ℂ := by
        simp only [u, map_smul, inner_smul_left, inner_smul_right]
        have hαsq : α * star α = 1 := by
          rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα_norm]
          simp
        rw [show (starRingEnd ℂ) α = star α from rfl, ← mul_assoc, hαsq, one_mul]
      have hψu : ⟪ψ_P, u⟫_ℂ = (‖c‖ : ℂ) := by
        simp only [u, inner_smul_right]
        exact hαc
      have hpol : ⟪u, A u⟫_ℂ - ⟪ψ_P, A ψ_P⟫_ℂ =
          (1 / 2 : ℂ) * (⟪u - ψ_P, A (u + ψ_P)⟫_ℂ + ⟪u + ψ_P, A (u - ψ_P)⟫_ℂ) := by
        simp only [map_add, map_sub, inner_add_left, inner_sub_left, inner_add_right,
          inner_sub_right]
        ring
      rw [← huA, hpol, norm_mul]
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hhalf]
      have hre_u : RCLike.re ⟪u, ψ_P⟫_ℂ = ‖c‖ := by
        rw [← inner_conj_symm u ψ_P, RCLike.re_eq_complex_re, Complex.conj_re, hψu, Complex.ofReal_re]
      have hsub_sq : ‖u - ψ_P‖ ^ 2 = 2 - 2 * ‖c‖ := by
        rw [norm_sub_sq (𝕜 := ℂ), hu1, hψ1, hre_u]; ring
      have hadd_sq : ‖u + ψ_P‖ ^ 2 = 2 + 2 * ‖c‖ := by
        rw [norm_add_sq (𝕜 := ℂ), hu1, hψ1, hre_u]; ring
      have hprod : ‖u - ψ_P‖ * ‖u + ψ_P‖ = 2 * Real.sqrt (1 - ‖c‖ ^ 2) := by
        have h1 : (‖u - ψ_P‖ * ‖u + ψ_P‖) ^ 2 = (2 * Real.sqrt (1 - ‖c‖ ^ 2)) ^ 2 := by
          rw [mul_pow, hsub_sq, hadd_sq, mul_pow]
          have hle1 : ‖c‖ ^ 2 ≤ 1 := by
            have hc1 : ‖c‖ ≤ 1 := by
              calc ‖⟪ψ_P, b k⟫_ℂ‖ ≤ ‖ψ_P‖ * ‖b k‖ := norm_inner_le_norm _ _
                _ = 1 := by rw [hψ1, b.orthonormal.1 k, mul_one]
            nlinarith [norm_nonneg c]
          rw [Real.sq_sqrt (by linarith)]
          ring
        nlinarith [mul_nonneg (norm_nonneg (u - ψ_P)) (norm_nonneg (u + ψ_P)),
          Real.sqrt_nonneg (1 - ‖c‖ ^ 2)]
      have hb1 : ‖⟪u - ψ_P, A (u + ψ_P)⟫_ℂ‖ ≤
          ‖u - ψ_P‖ * (‖LinearMap.toContinuousLinearMap A‖ * ‖u + ψ_P‖) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((LinearMap.toContinuousLinearMap A).le_opNorm _) (norm_nonneg _))
      have hb2 : ‖⟪u + ψ_P, A (u - ψ_P)⟫_ℂ‖ ≤
          ‖u + ψ_P‖ * (‖LinearMap.toContinuousLinearMap A‖ * ‖u - ψ_P‖) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((LinearMap.toContinuousLinearMap A).le_opNorm _) (norm_nonneg _))
      calc (1 / 2 : ℝ) * ‖⟪u - ψ_P, A (u + ψ_P)⟫_ℂ + ⟪u + ψ_P, A (u - ψ_P)⟫_ℂ‖
          ≤ (1 / 2 : ℝ) * (‖⟪u - ψ_P, A (u + ψ_P)⟫_ℂ‖ + ‖⟪u + ψ_P, A (u - ψ_P)⟫_ℂ‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (‖u - ψ_P‖ * (‖LinearMap.toContinuousLinearMap A‖ * ‖u + ψ_P‖) +
              ‖u + ψ_P‖ * (‖LinearMap.toContinuousLinearMap A‖ * ‖u - ψ_P‖)) :=
            mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (by norm_num)
        _ = ‖LinearMap.toContinuousLinearMap A‖ * (‖u - ψ_P‖ * ‖u + ψ_P‖) := by ring
        _ = 2 * ‖LinearMap.toContinuousLinearMap A‖ * Real.sqrt (1 - ‖c‖ ^ 2) := by
            rw [hprod]; ring
    have h1 : ‖∑ k, (w k : ℂ) * (⟪b k, A (b k)⟫_ℂ - ⟪ψ_P, A ψ_P⟫_ℂ)‖ ≤
        2 * ‖LinearMap.toContinuousLinearMap A‖ *
          ∑ k, Real.sqrt (w k) * (Real.sqrt (w k) * Real.sqrt (1 - ‖⟪ψ_P, b k⟫_ℂ‖ ^ 2)) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k, ‖(w k : ℂ) * (⟪b k, A (b k)⟫_ℂ - ⟪ψ_P, A ψ_P⟫_ℂ)‖
          ≤ ∑ k, w k * (2 * ‖LinearMap.toContinuousLinearMap A‖ *
                Real.sqrt (1 - ‖⟪ψ_P, b k⟫_ℂ‖ ^ 2)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw k)]
            exact mul_le_mul_of_nonneg_left (hterm k) (hw k)
        _ = 2 * ‖LinearMap.toContinuousLinearMap A‖ *
              ∑ k, Real.sqrt (w k) * (Real.sqrt (w k) * Real.sqrt (1 - ‖⟪ψ_P, b k⟫_ℂ‖ ^ 2)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hsq : Real.sqrt (w k) * Real.sqrt (w k) = w k := Real.mul_self_sqrt (hw k)
            calc w k * (2 * ‖LinearMap.toContinuousLinearMap A‖ *
                    Real.sqrt (1 - ‖⟪ψ_P, b k⟫_ℂ‖ ^ 2))
                = 2 * ‖LinearMap.toContinuousLinearMap A‖ *
                    ((Real.sqrt (w k) * Real.sqrt (w k)) *
                      Real.sqrt (1 - ‖⟪ψ_P, b k⟫_ℂ‖ ^ 2)) := by
                  rw [hsq]; ring
              _ = 2 * ‖LinearMap.toContinuousLinearMap A‖ *
                    (Real.sqrt (w k) * (Real.sqrt (w k) *
                      Real.sqrt (1 - ‖⟪ψ_P, b k⟫_ℂ‖ ^ 2))) := by
                  ring
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun k => Real.sqrt (w k))
      (fun k => Real.sqrt (w k) * Real.sqrt (1 - ‖⟪ψ_P, b k⟫_ℂ‖ ^ 2))
    have hsq1 : ∑ k, Real.sqrt (w k) ^ 2 = 1 := by
      simpa [Real.sq_sqrt (hw _)] using hsum
    have hsq2 : ∑ k, (Real.sqrt (w k) * Real.sqrt (1 - ‖⟪ψ_P, b k⟫_ℂ‖ ^ 2)) ^ 2 =
        1 - (⟪ψ_P, ρ ψ_P⟫_ℂ).re := by
      have hρψ : (⟪ψ_P, ρ ψ_P⟫_ℂ).re = ∑ k, w k * ‖⟪ψ_P, b k⟫_ℂ‖ ^ 2 := by
        conv_lhs => rw [hdec]
        rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [LinearMap.smul_apply, inner_smul_right]
        change ((w j : ℂ) * ⟪ψ_P, ⟪b j, ψ_P⟫_ℂ • b j⟫_ℂ).re = _
        rw [inner_smul_right, ← inner_conj_symm (b j) ψ_P]
        have hsq : star ⟪ψ_P, b j⟫_ℂ * ⟪ψ_P, b j⟫_ℂ = ((‖⟪ψ_P, b j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [show (starRingEnd ℂ) ⟪ψ_P, b j⟫_ℂ = star ⟪ψ_P, b j⟫_ℂ from rfl, hsq,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hρψ]
      conv_rhs => rw [← hsum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hle1 : ‖⟪ψ_P, b k⟫_ℂ‖ ^ 2 ≤ 1 := by
        have hc1 : ‖⟪ψ_P, b k⟫_ℂ‖ ≤ 1 := by
          calc ‖⟪ψ_P, b k⟫_ℂ‖ ≤ ‖ψ_P‖ * ‖b k‖ := norm_inner_le_norm _ _
            _ = 1 := by rw [hψ1, b.orthonormal.1 k, mul_one]
        nlinarith [norm_nonneg ⟪ψ_P, b k⟫_ℂ]
      rw [mul_pow, Real.sq_sqrt (hw k), Real.sq_sqrt (by linarith)]
      ring
    rw [hsq1, Real.sqrt_one, one_mul, hsq2] at hcs
    calc ‖∑ k, (w k : ℂ) * (⟪b k, A (b k)⟫_ℂ - ⟪ψ_P, A ψ_P⟫_ℂ)‖
        ≤ 2 * ‖LinearMap.toContinuousLinearMap A‖ * Real.sqrt (1 - (⟪ψ_P, ρ ψ_P⟫_ℂ).re) :=
          h1.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
      _ ≤ 2 * ‖LinearMap.toContinuousLinearMap A‖ * Real.sqrt (matTraceNorm (γ - P)) := by
          gcongr; exact hfid ρ γ hpos htr hγ
  refine ⟨slaterRankOne ψ_P, hpure_pos, hpure_tr, h1rdm, hA_bound, ?_⟩
  · let sgn : Finset ι → ℝ := fun S =>
      if basisProb (slaterRankOne ψ_P) S ≤ basisProb ρ S then 1 else -1
    let A : Module.End ℂ (Fock ι) :=
      { toFun := fun ψ => WithLp.toLp 2 fun S => (sgn S : ℂ) * ψ S
        map_add' := fun ψ χ => by ext S; simp [mul_add]
        map_smul' := fun c ψ => by ext S; simp [mul_left_comm] }
    have hAnorm : ‖LinearMap.toContinuousLinearMap A‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => ?_
      change ‖A ψ‖ ≤ 1 * ‖ψ‖
      rw [one_mul]
      have hsq : ‖A ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hs : ‖(sgn S : ℂ)‖ = 1 := by
          dsimp only [sgn]; split_ifs <;> simp
        change ‖(sgn S : ℂ) * ψ S‖ ^ 2 = ‖ψ S‖ ^ 2
        rw [norm_mul, hs, one_mul]
      nlinarith [norm_nonneg (A ψ), norm_nonneg ψ]
    have hAtr : ∀ σ : Module.End ℂ (Fock ι),
        (LinearMap.trace ℂ (Fock ι) (A * σ)).re = ∑ S : Finset ι, sgn S * basisProb σ S := by
      intro σ
      let b0 := (EuclideanSpace.basisFun (Finset ι) ℂ).toBasis
      rw [LinearMap.trace_eq_matrix_trace ℂ b0 (A * σ), Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hdiag : Matrix.diag (LinearMap.toMatrix b0 b0 (A * σ)) S =
          ⟪EuclideanSpace.single S (1 : ℂ), (A * σ) (EuclideanSpace.single S (1 : ℂ))⟫_ℂ := by
        simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b0, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
          EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
      rw [hdiag, Module.End.mul_apply, EuclideanSpace.inner_single_left]
      simp only [map_one, one_mul, basisProb]
      change ((sgn S : ℂ) * σ (EuclideanSpace.single S (1 : ℂ)) S).re = _
      rw [EuclideanSpace.inner_single_left]
      simp
    have htv : ∑ S : Finset ι, |basisProb ρ S - basisProb (slaterRankOne ψ_P) S| =
        (LinearMap.trace ℂ (Fock ι) (A * ρ) - LinearMap.trace ℂ (Fock ι) (A * slaterRankOne ψ_P)).re := by
      rw [Complex.sub_re, hAtr ρ, hAtr (slaterRankOne ψ_P), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [sgn]
      split_ifs with h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
      · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; ring
    rw [htv]
    calc (LinearMap.trace ℂ (Fock ι) (A * ρ) - LinearMap.trace ℂ (Fock ι) (A * slaterRankOne ψ_P)).re
        ≤ ‖LinearMap.trace ℂ (Fock ι) (A * ρ) - LinearMap.trace ℂ (Fock ι) (A * slaterRankOne ψ_P)‖ :=
          Complex.re_le_norm _
      _ ≤ 2 * ‖LinearMap.toContinuousLinearMap A‖ * Real.sqrt (matTraceNorm (γ - P)) := hA_bound A
      _ ≤ 2 * 1 * Real.sqrt (matTraceNorm (γ - P)) := by gcongr
      _ = 2 * Real.sqrt (matTraceNorm (γ - P)) := by ring

end CARStability

/-! ### Topology, combinatorics, and Laplace functional on `PointConfig d ℓ` -/

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsg hs0 (le_trans ha0 hag)

private lemma finset_prod_le_one_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ} (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using finset_prod_le_prod_of_nonneg s hf0 hf1

private lemma compactSpace_cube (d : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : CompactSpace (Cube d ℓ) := by
  have hset : {y : Fin d → ℝ | ∀ j : Fin d, |y j| ≤ ℓ / 2} =
      Set.pi Set.univ fun _ : Fin d => Set.Icc (-(ℓ / 2)) (ℓ / 2) := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, abs_le]
  have hc : IsCompact {y : Fin d → ℝ | ∀ j : Fin d, |y j| ≤ ℓ / 2} := by
    rw [hset]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  exact isCompact_iff_compactSpace.mp hc

private lemma compactSpace_symCube (d k : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    CompactSpace (Quotient (symSetoid (Cube d ℓ) k)) := by
  haveI : CompactSpace (Cube d ℓ) := compactSpace_cube d hℓ
  rw [← isCompact_univ_iff]
  have hsurj : Set.range (Quotient.mk (symSetoid (Cube d ℓ) k)) = Set.univ :=
    Set.range_eq_univ.mpr Quotient.exists_rep
  rw [← hsurj]
  exact isCompact_range continuous_quotient_mk'

private lemma isClopen_le_slice (d M : ℕ) (ℓ : ℝ) :
    IsClopen {ξ : PointConfig d ℓ | ξ.1 ≤ M} := by
  have hcont : Continuous (Sigma.fst : PointConfig d ℓ → ℕ) :=
    continuous_sigma_iff.mpr fun _ => continuous_const
  exact (isClopen_discrete {k : ℕ | k ≤ M}).preimage hcont

private lemma isCompact_le_slice (d M : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    IsCompact {ξ : PointConfig d ℓ | ξ.1 ≤ M} := by
  have hunion : {ξ : PointConfig d ℓ | ξ.1 ≤ M} =
      ⋃ k ∈ Finset.range (M + 1), Set.range (Sigma.mk k) := by
    ext ⟨k, q⟩
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_range]
    constructor
    · intro hk
      exact ⟨k, Nat.lt_succ_of_le hk, q, rfl⟩
    · rintro ⟨k', hk', q', h⟩
      cases h
      exact Nat.lt_succ_iff.mp hk'
  rw [hunion]
  refine (Finset.range (M + 1)).isCompact_biUnion fun k _ => ?_
  haveI : CompactSpace (Quotient (symSetoid (Cube d ℓ) k)) := compactSpace_symCube d k hℓ
  exact isCompact_range continuous_sigmaMk

private lemma factorialSum_continuous {d n : ℕ} {ℓ : ℝ}
    (φ : (Fin n → Cube d ℓ) → ℂ) (hφ : Continuous φ) :
    Continuous (factorialSum φ) := by
  rw [continuous_sigma_iff]
  intro k
  unfold factorialSum
  refine continuous_coinduced_dom.mpr ?_
  change Continuous (fun x : Fin k → Cube d ℓ => ∑ f : Fin n ↪ Fin k, φ (x ∘ f))
  exact continuous_finset_sum (Finset.univ : Finset (Fin n ↪ Fin k)) fun f _ =>
    hφ.comp (continuous_pi fun a => continuous_apply (f a))

private lemma card_embedding_image_eq {n k : ℕ} (S : Finset (Fin k)) (hS : S.card = n) :
    (Finset.univ.filter (fun f : Fin n ↪ Fin k => Finset.univ.image f = S)).card =
      n.factorial := by
  rw [← Fintype.card_subtype]
  let e1 : {f : Fin n ↪ Fin k // Finset.univ.image f = S} ≃ (Fin n ≃ ↥S) :=
    { toFun := fun ⟨f, hf⟩ =>
        Equiv.ofBijective (fun a => ⟨f a, hf ▸ Finset.mem_image_of_mem f (Finset.mem_univ a)⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun a b hab => f.injective (congrArg Subtype.val hab), by simp [hS]⟩)
      invFun := fun e =>
        ⟨⟨fun a => (e a).1, fun a b hab => e.injective (Subtype.ext hab)⟩, by
          ext y
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, rfl⟩; exact (e a).2
          · intro hy
            refine ⟨e.symm ⟨y, hy⟩, ?_⟩
            change (e (e.symm ⟨y, hy⟩)).1 = y
            rw [e.apply_symm_apply]⟩
      left_inv := fun ⟨f, hf⟩ => by
        ext a
        rfl
      right_inv := fun e => by
        ext a
        rfl }
  have e2 : (Fin n ≃ ↥S) ≃ Equiv.Perm (Fin n) :=
    Equiv.equivCongr (Equiv.refl (Fin n)) (Fintype.equivFinOfCardEq (by simp [hS]))
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_perm, Fintype.card_fin]

private lemma prod_one_add_eq_sum_factorialSum {d : ℕ} {ℓ : ℝ}
    (h : Cube d ℓ → ℂ) (ξ : PointConfig d ℓ) :
    Quotient.liftOn ξ.2 (fun x : Fin ξ.1 → Cube d ℓ => ∏ i : Fin ξ.1, (1 + h (x i)))
      (by
        intro x y ⟨σ, hσ⟩
        refine (Equiv.prod_comp σ (fun i => 1 + h (x i))).symm.trans ?_
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← hσ]; rfl) =
      ∑ n ∈ Finset.range (ξ.1 + 1),
        ((n.factorial : ℂ)⁻¹) *
          factorialSum (fun y : Fin n → Cube d ℓ => ∏ a : Fin n, h (y a)) ξ := by
  rcases ξ with ⟨k, q⟩
  refine Quotient.inductionOn q fun x => ?_
  change ∏ i : Fin k, (1 + h (x i)) =
    ∑ n ∈ Finset.range (k + 1),
      ((n.factorial : ℂ)⁻¹) * ∑ f : Fin n ↪ Fin k, ∏ a : Fin n, h (x (f a))
  rw [Finset.prod_one_add, Finset.powerset_univ]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (k + 1))
    (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hfib : ∑ f : Fin n ↪ Fin k, ∏ a : Fin n, h (x (f a)) =
      (n.factorial : ℂ) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = n), ∏ i ∈ S, h (x i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin n ↪ Fin k => Finset.univ.image f)
      (t := Finset.univ.filter (fun S : Finset (Fin k) => S.card = n))
      (fun f _ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hinner : ∀ f ∈ Finset.univ.filter (fun f : Fin n ↪ Fin k => Finset.univ.image f = S),
        (∏ a : Fin n, h (x (f a))) = ∏ i ∈ S, h (x i) := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rw [← hf, Finset.prod_image (fun a _ b _ hab => f.injective hab)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, card_embedding_image_eq S hS]
  rw [hfib, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

private lemma power_series_eq_zero {c : ℕ → ℝ} (hsum : Summable (fun k => |c k|))
    (hzero : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∑' k : ℕ, z ^ k * c k = 0) :
    ∀ k : ℕ, c k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hle : ∀ z : ℝ, 0 < z → z ≤ 1 → |c k| ≤ z * ∑' m : ℕ, |c m| := by
      intro z hz0 hz1
      have hzs : Summable (fun n => z ^ n * c n) := by
        refine Summable.of_norm_bounded (g := fun n => |c n|) hsum fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0.le hz1)
      have hz_zero : ∑' n : ℕ, z ^ n * c n = 0 := hzero z hz0.le hz1
      rw [← hzs.sum_add_tsum_nat_add k] at hz_zero
      have hhead : ∑ j ∈ Finset.range k, z ^ j * c j = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [ih j (Finset.mem_range.mp hj), mul_zero]
      rw [hhead, zero_add] at hz_zero
      have htail : ∑' m : ℕ, z ^ (m + k) * c (m + k) =
          z ^ k * ∑' m : ℕ, z ^ m * c (m + k) := by
        rw [← tsum_mul_left]
        congr 1
        funext m
        rw [pow_add]
        ring
      rw [htail] at hz_zero
      have hshift : ∑' m : ℕ, z ^ m * c (m + k) = 0 :=
        (mul_eq_zero.mp hz_zero).resolve_left (pow_ne_zero k hz0.ne')
      have hshiftsum : Summable (fun m => z ^ m * c (m + k)) := by
        refine Summable.of_norm_bounded (g := fun m => |c (m + k)|)
          ((summable_nat_add_iff k).mpr hsum) fun m => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0.le hz1)
      rw [hshiftsum.tsum_eq_zero_add] at hshift
      simp only [pow_zero, one_mul, zero_add] at hshift
      have hck : c k = -∑' m : ℕ, z ^ (m + 1) * c (m + 1 + k) := eq_neg_of_add_eq_zero_left hshift
      have htailSumNorm : Summable (fun m => ‖z ^ (m + 1) * c (m + 1 + k)‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
          ((summable_nat_add_iff (k + 1)).mpr hsum)
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
        have hidx : m + 1 + k = m + (k + 1) := by omega
        rw [hidx]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0.le hz1)
      have hbound1 : |c k| ≤ ∑' m : ℕ, ‖z ^ (m + 1) * c (m + 1 + k)‖ := by
        rw [hck, abs_neg, ← Real.norm_eq_abs]
        exact norm_tsum_le_tsum_norm htailSumNorm
      have hbound2 : ∑' m : ℕ, ‖z ^ (m + 1) * c (m + 1 + k)‖ ≤
          ∑' m : ℕ, z * |c (m + (k + 1))| := by
        refine Summable.tsum_le_tsum (fun m => ?_) htailSumNorm
          (((summable_nat_add_iff (k + 1)).mpr hsum).mul_left z)
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0, pow_succ']
        have hidx : m + 1 + k = m + (k + 1) := by omega
        rw [hidx, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0.le hz1)) hz0.le
      have hbound3 : ∑' m : ℕ, |c (m + (k + 1))| ≤ ∑' m : ℕ, |c m| := by
        rw [← hsum.sum_add_tsum_nat_add (k + 1)]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => abs_nonneg _)
      calc |c k| ≤ ∑' m : ℕ, ‖z ^ (m + 1) * c (m + 1 + k)‖ := hbound1
        _ ≤ ∑' m : ℕ, z * |c (m + (k + 1))| := hbound2
        _ = z * ∑' m : ℕ, |c (m + (k + 1))| := tsum_mul_left
        _ ≤ z * ∑' m : ℕ, |c m| := mul_le_mul_of_nonneg_left hbound3 hz0.le
    by_contra hne
    have hpos : 0 < |c k| := abs_pos.mpr hne
    set S : ℝ := ∑' m : ℕ, |c m|
    have hS0 : 0 ≤ S := tsum_nonneg fun _ => abs_nonneg _
    have hSpos : 0 < S := by
      have h1 := hle 1 zero_lt_one le_rfl
      linarith
    set z : ℝ := min 1 (|c k| / (2 * S))
    have hz0 : 0 < z := lt_min zero_lt_one (div_pos hpos (by linarith))
    have hz1 : z ≤ 1 := min_le_left _ _
    have hstep := hle z hz0 hz1
    have hz2 : z * S ≤ |c k| / 2 := by
      have hzle : z ≤ |c k| / (2 * S) := min_le_right _ _
      calc z * S ≤ (|c k| / (2 * S)) * S := mul_le_mul_of_nonneg_right hzle hS0
        _ = |c k| / 2 := by field_simp [hSpos.ne']
    linarith

private lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X] [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x => s.inf' hs (fun i => f i x) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    by_cases hse : s = ∅
    · subst hse
      exact (hf a (Finset.mem_insert_self a ∅)).congr fun x => by simp
    · have hs' : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hse
      have hcont : Continuous fun x => min (f a x) (s.inf' hs' (fun i => f i x)) :=
        (hf a (Finset.mem_insert_self a s)).min
          (ih hs' fun i hi => hf i (Finset.mem_insert_of_mem hi))
      refine hcont.congr fun x => le_antisymm ?_ ?_
      · rw [Finset.le_inf'_iff]
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact min_le_left _ _
        · refine le_trans (min_le_right _ _) ?_
          rw [Finset.inf'_le_iff]
          exact ⟨i, hi', le_rfl⟩
      · refine le_min ?_ ?_
        · rw [Finset.inf'_le_iff]
          exact ⟨a, Finset.mem_insert_self a s, le_rfl⟩
        · rw [Finset.le_inf'_iff]
          intro i hi
          rw [Finset.inf'_le_iff]
          exact ⟨i, Finset.mem_insert_of_mem hi, le_rfl⟩

private def rawSymDist {d k : ℕ} {ℓ : ℝ} (x y : Fin k → Cube d ℓ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin k) =>
    ∑ i : Fin k, dist (x (σ i)).1 (y i).1

private lemma rawSymDist_nonneg {d k : ℕ} {ℓ : ℝ} (x y : Fin k → Cube d ℓ) :
    0 ≤ rawSymDist x y := by
  unfold rawSymDist
  rw [Finset.le_inf'_iff]
  intro _ _
  exact Finset.sum_nonneg fun _ _ => dist_nonneg

private lemma rawSymDist_eq_zero_iff {d k : ℕ} {ℓ : ℝ} (x y : Fin k → Cube d ℓ) :
    rawSymDist x y = 0 ↔ ∃ σ : Equiv.Perm (Fin k), x ∘ σ = y := by
  constructor
  · intro h0
    have hle : rawSymDist x y ≤ 0 := h0.le
    rw [rawSymDist, Finset.inf'_le_iff] at hle
    rcases hle with ⟨σ, _, hσ⟩
    have hsum : ∑ i : Fin k, dist (x (σ i)).1 (y i).1 = 0 :=
      le_antisymm hσ (Finset.sum_nonneg fun _ _ => dist_nonneg)
    refine ⟨σ, funext fun i => Subtype.ext ?_⟩
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => dist_nonneg)).mp
      hsum i (Finset.mem_univ i)
    exact dist_eq_zero.mp hi
  · rintro ⟨σ, hσ⟩
    refine le_antisymm ?_ (rawSymDist_nonneg x y)
    rw [rawSymDist, Finset.inf'_le_iff]
    refine ⟨σ, Finset.mem_univ σ, ?_⟩
    have hzero : ∑ i : Fin k, dist (x (σ i)).1 (y i).1 = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [show x (σ i) = y i from congrFun hσ i, dist_self]
    exact hzero.le

private lemma rawSymDist_comp_left {d k : ℕ} {ℓ : ℝ} (x y : Fin k → Cube d ℓ)
    (τ : Equiv.Perm (Fin k)) :
    rawSymDist (x ∘ τ) y = rawSymDist x y := by
  refine le_antisymm ?_ ?_
  · conv_rhs => unfold rawSymDist
    rw [Finset.le_inf'_iff]
    intro σ _
    rw [rawSymDist, Finset.inf'_le_iff]
    refine ⟨τ.symm * σ, Finset.mem_univ _, ?_⟩
    simp [Equiv.Perm.mul_apply, Function.comp_apply]
  · conv_rhs => unfold rawSymDist
    rw [Finset.le_inf'_iff]
    intro σ _
    rw [rawSymDist, Finset.inf'_le_iff]
    refine ⟨τ * σ, Finset.mem_univ _, ?_⟩
    simp [Equiv.Perm.mul_apply, Function.comp_apply]

private lemma rawSymDist_comp_right {d k : ℕ} {ℓ : ℝ} (x y : Fin k → Cube d ℓ)
    (τ : Equiv.Perm (Fin k)) :
    rawSymDist x (y ∘ τ) = rawSymDist x y := by
  have hle : ∀ (u v : Fin k → Cube d ℓ) (ρ : Equiv.Perm (Fin k)),
      rawSymDist u (v ∘ ρ) ≤ rawSymDist u v := by
    intro u v ρ
    conv_rhs => unfold rawSymDist
    rw [Finset.le_inf'_iff]
    intro σ _
    rw [rawSymDist, Finset.inf'_le_iff]
    refine ⟨σ * ρ, Finset.mem_univ _, ?_⟩
    have hsum : ∑ i : Fin k, dist (u ((σ * ρ) i)).1 ((v ∘ ρ) i).1 =
        ∑ i : Fin k, dist (u (σ i)).1 (v i).1 := by
      simpa [Equiv.Perm.mul_apply, Function.comp_apply] using
        Equiv.sum_comp ρ (fun i => dist (u (σ i)).1 (v i).1)
    exact hsum.le
  refine le_antisymm (hle x y τ) ?_
  have h := hle x (y ∘ τ) τ.symm
  have hy : (y ∘ τ) ∘ τ.symm = y := by funext i; simp
  rwa [hy] at h

private def symDist {d k : ℕ} {ℓ : ℝ}
    (q₁ q₂ : Quotient (symSetoid (Cube d ℓ) k)) : ℝ :=
  Quotient.liftOn₂ q₁ q₂ rawSymDist (by
    intro x₁ y₁ x₂ y₂ ⟨σ, hσ⟩ ⟨τ, hτ⟩
    rw [← hσ, ← hτ, rawSymDist_comp_left, rawSymDist_comp_right])

private lemma symDist_nonneg {d k : ℕ} {ℓ : ℝ}
    (q₁ q₂ : Quotient (symSetoid (Cube d ℓ) k)) :
    0 ≤ symDist q₁ q₂ := by
  rcases Quotient.exists_rep q₁ with ⟨x, rfl⟩
  rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
  exact rawSymDist_nonneg x y

private lemma symDist_eq_zero_iff {d k : ℕ} {ℓ : ℝ}
    (q₁ q₂ : Quotient (symSetoid (Cube d ℓ) k)) :
    symDist q₁ q₂ = 0 ↔ q₁ = q₂ := by
  rcases Quotient.exists_rep q₁ with ⟨x, rfl⟩
  rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
  change rawSymDist x y = 0 ↔ _
  rw [rawSymDist_eq_zero_iff]
  exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

private lemma symDist_continuous_left {d k : ℕ} {ℓ : ℝ}
    (q₂ : Quotient (symSetoid (Cube d ℓ) k)) :
    Continuous fun q₁ : Quotient (symSetoid (Cube d ℓ) k) => symDist q₁ q₂ := by
  rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
  refine continuous_coinduced_dom.mpr ?_
  change Continuous fun x : Fin k → Cube d ℓ => rawSymDist x y
  unfold rawSymDist
  refine continuous_finset_inf' Finset.univ Finset.univ_nonempty _ fun σ _ => ?_
  exact continuous_finset_sum Finset.univ fun i _ =>
    (continuous_subtype_val.comp (continuous_apply (σ i))).dist continuous_const

private lemma t2Space_symCube (d k : ℕ) (ℓ : ℝ) :
    T2Space (Quotient (symSetoid (Cube d ℓ) k)) := by
  refine ⟨fun q₁ q₂ hne => ?_⟩
  have hpos : 0 < symDist q₁ q₂ := by
    refine lt_of_le_of_ne (symDist_nonneg q₁ q₂) ?_
    intro h0
    exact hne ((symDist_eq_zero_iff q₁ q₂).mp h0.symm)
  set r : ℝ := symDist q₁ q₂ / 2
  have hcont : Continuous fun q => symDist q q₂ := symDist_continuous_left q₂
  refine ⟨(fun q => symDist q q₂) ⁻¹' Set.Ioi r, (fun q => symDist q q₂) ⁻¹' Set.Iio r,
    isOpen_Ioi.preimage hcont, isOpen_Iio.preimage hcont, ?_, ?_, ?_⟩
  · show r < symDist q₁ q₂
    dsimp only [r]; linarith
  · show symDist q₂ q₂ < r
    rw [(symDist_eq_zero_iff q₂ q₂).mpr rfl]
    dsimp only [r]; linarith
  · rw [Set.disjoint_left]
    intro q h1 h2
    have h1' : r < symDist q q₂ := h1
    have h2' : symDist q q₂ < r := h2
    linarith

private def prodSym {d k : ℕ} {ℓ : ℝ} (f : Cube d ℓ → ℝ)
    (q : Quotient (symSetoid (Cube d ℓ) k)) : ℝ :=
  Quotient.liftOn q (fun x : Fin k → Cube d ℓ => ∏ i : Fin k, f (x i)) (by
    intro x y ⟨σ, hσ⟩
    refine (Equiv.prod_comp σ (fun i => f (x i))).symm.trans ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hσ]; rfl)

private lemma prodSym_continuous {d k : ℕ} {ℓ : ℝ} {f : Cube d ℓ → ℝ} (hf : Continuous f) :
    Continuous (prodSym (k := k) f) := by
  unfold prodSym
  refine continuous_coinduced_dom.mpr ?_
  change Continuous (fun x : Fin k → Cube d ℓ => ∏ i : Fin k, f (x i))
  exact continuous_finset_prod Finset.univ fun i _ => hf.comp (continuous_apply i)

private lemma prodSym_mul {d k : ℕ} {ℓ : ℝ} (f g : Cube d ℓ → ℝ)
    (q : Quotient (symSetoid (Cube d ℓ) k)) :
    prodSym (fun y => f y * g y) q = prodSym f q * prodSym g q := by
  rcases Quotient.exists_rep q with ⟨x, rfl⟩
  exact Finset.prod_mul_distrib

private lemma prodSym_one {d k : ℕ} {ℓ : ℝ}
    (q : Quotient (symSetoid (Cube d ℓ) k)) :
    prodSym (fun _ => (1 : ℝ)) q = 1 := by
  rcases Quotient.exists_rep q with ⟨x, rfl⟩
  exact Finset.prod_const_one

private lemma prodSym_separatesPoints {d k : ℕ} {ℓ : ℝ}
    {q₁ q₂ : Quotient (symSetoid (Cube d ℓ) k)} (hne : q₁ ≠ q₂) :
    ∃ f : Cube d ℓ → ℝ, Continuous f ∧ (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧
      prodSym f q₁ ≠ prodSym f q₂ := by
  classical
  rcases Quotient.exists_rep q₁ with ⟨x, rfl⟩
  rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
  have hex : ∃ p : Cube d ℓ,
      (Finset.univ.filter fun i : Fin k => x i = p).card ≠
        (Finset.univ.filter fun i : Fin k => y i = p).card := by
    by_contra hall
    push_neg at hall
    let e : ∀ p : Cube d ℓ, {i : Fin k // x i = p} ≃ {j : Fin k // y j = p} := fun p =>
      Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype, Fintype.card_subtype]
        exact hall p)
    have he_val : ∀ (p₁ p₂ : Cube d ℓ) (hp : p₁ = p₂) (a : {i : Fin k // x i = p₁}),
        (e p₁ a).1 = (e p₂ ⟨a.1, hp ▸ a.2⟩).1 := by
      intro p₁ p₂ hp a
      subst hp
      rfl
    have he_symm_val : ∀ (p₁ p₂ : Cube d ℓ) (hp : p₁ = p₂) (b : {j : Fin k // y j = p₁}),
        ((e p₁).symm b).1 = ((e p₂).symm ⟨b.1, hp ▸ b.2⟩).1 := by
      intro p₁ p₂ hp b
      subst hp
      rfl
    let σ : Equiv.Perm (Fin k) :=
      { toFun := fun j => ((e (y j)).symm ⟨j, rfl⟩).1
        invFun := fun i => (e (x i) ⟨i, rfl⟩).1
        left_inv := fun j => by
          dsimp only
          set a := (e (y j)).symm ⟨j, rfl⟩
          have h := he_val (x a.1) (y j) a.2 ⟨a.1, rfl⟩
          rw [h]
          change (e (y j) a).1 = j
          simp [a]
        right_inv := fun i => by
          dsimp only
          set b := e (x i) ⟨i, rfl⟩
          have h := he_symm_val (y b.1) (x i) b.2 ⟨b.1, rfl⟩
          rw [h]
          change ((e (x i)).symm b).1 = i
          simp [b] }
    exact hne (Quotient.sound ⟨σ, funext fun j => ((e (y j)).symm ⟨j, rfl⟩).2⟩)
  rcases hex with ⟨p, hp⟩
  let S : Finset (Cube d ℓ) := (Finset.univ.image x ∪ Finset.univ.image y).erase p
  let r : ℝ := if hS : S.Nonempty then S.inf' hS (fun q => dist q.1 p.1) else 1
  have hr_pos : 0 < r := by
    dsimp only [r]
    split_ifs with hS
    · rw [Finset.lt_inf'_iff]
      intro q hq
      have hne' : q ≠ p := (Finset.mem_erase.mp hq).1
      exact dist_pos.mpr (fun h => hne' (Subtype.ext h))
    · exact zero_lt_one
  have hr_le : ∀ q ∈ S, r ≤ dist q.1 p.1 := by
    intro q hq
    have hS : S.Nonempty := ⟨q, hq⟩
    dsimp only [r]
    rw [dif_pos hS, Finset.inf'_le_iff]
    exact ⟨q, hq, le_rfl⟩
  let f : Cube d ℓ → ℝ := fun q => max (1 / 2 : ℝ) (1 - dist q.1 p.1 / (2 * r))
  have hf_cont : Continuous f :=
    continuous_const.max
      (continuous_const.sub ((continuous_subtype_val.dist continuous_const).div_const (2 * r)))
  have hf_bounds : ∀ q : Cube d ℓ, 0 ≤ f q ∧ f q ≤ 1 := by
    intro q
    dsimp only [f]
    constructor
    · exact le_trans (by norm_num) (le_max_left _ _)
    · refine max_le (by norm_num) ?_
      have hdiv : 0 ≤ dist q.1 p.1 / (2 * r) := div_nonneg dist_nonneg (by positivity)
      linarith
  have hfp : f p = 1 := by
    dsimp only [f]
    rw [dist_self, zero_div, sub_zero]
    norm_num
  have hfS : ∀ q ∈ S, f q = 1 / 2 := by
    intro q hq
    dsimp only [f]
    refine max_eq_left ?_
    have hle : r ≤ dist q.1 p.1 := hr_le q hq
    have hdiv : (1 / 2 : ℝ) ≤ dist q.1 p.1 / (2 * r) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    linarith
  have hprod : ∀ z : Fin k → Cube d ℓ, (∀ i : Fin k, z i ≠ p → z i ∈ S) →
      ∏ i : Fin k, f (z i) =
        (1 / 2 : ℝ) ^ (k - (Finset.univ.filter fun i : Fin k => z i = p).card) := by
    intro z hz
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k => z i = p)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin k => z i = p), f (z i) = 1 :=
      Finset.prod_eq_one fun i hi => by rw [(Finset.mem_filter.mp hi).2]; exact hfp
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin k => ¬ z i = p), f (z i) =
        (1 / 2 : ℝ) ^ (Finset.univ.filter (fun i : Fin k => ¬ z i = p)).card := by
      rw [Finset.prod_congr rfl fun i hi => hfS (z i) (hz i (Finset.mem_filter.mp hi).2),
        Finset.prod_const]
    have hcard : (Finset.univ.filter (fun i : Fin k => ¬ z i = p)).card =
        k - (Finset.univ.filter (fun i : Fin k => z i = p)).card := by
      have hadd : (Finset.univ.filter (fun i : Fin k => z i = p)).card +
          (Finset.univ.filter (fun i : Fin k => ¬ z i = p)).card = k := by
        rw [← Finset.card_union_of_disjoint]
        · have hunion : Finset.univ.filter (fun i : Fin k => z i = p) ∪
              Finset.univ.filter (fun i : Fin k => ¬ z i = p) = Finset.univ := by
            ext i
            simp [em]
          rw [hunion, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.disjoint_left]
          intro i h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      omega
    rw [h1, one_mul, h2, hcard]
  have hxS : ∀ i : Fin k, x i ≠ p → x i ∈ S := fun i hi =>
    Finset.mem_erase.mpr ⟨hi, Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i))⟩
  have hyS : ∀ i : Fin k, y i ≠ p → y i ∈ S := fun i hi =>
    Finset.mem_erase.mpr ⟨hi, Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ i))⟩
  refine ⟨f, hf_cont, hf_bounds, ?_⟩
  change (∏ i : Fin k, f (x i)) ≠ (∏ i : Fin k, f (y i))
  rw [hprod x hxS, hprod y hyS]
  intro heq
  have h2 : (2 : ℝ) ^ (k - (Finset.univ.filter fun i : Fin k => x i = p).card) =
      (2 : ℝ) ^ (k - (Finset.univ.filter fun i : Fin k => y i = p).card) := by
    have h1 : ((2 : ℝ) ^ (k - (Finset.univ.filter fun i : Fin k => x i = p).card))⁻¹ =
        ((2 : ℝ) ^ (k - (Finset.univ.filter fun i : Fin k => y i = p).card))⁻¹ := by
      simpa [one_div, inv_pow] using heq
    exact inv_injective h1
  have hnat : (2 : ℕ) ^ (k - (Finset.univ.filter fun i : Fin k => x i = p).card) =
      (2 : ℕ) ^ (k - (Finset.univ.filter fun i : Fin k => y i = p).card) := by
    exact_mod_cast h2
  have hpow_mono : ∀ {a b : ℕ}, a < b → (2 : ℕ) ^ a < (2 : ℕ) ^ b := by
    intro a b h
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases hab : a = b
      · subst hab
        rw [pow_succ]
        have : 0 < 2 ^ a := Nat.pos_of_ne_zero (by positivity)
        omega
      · have := ih (by omega)
        rw [pow_succ]
        omega
  have hsub : k - (Finset.univ.filter fun i : Fin k => x i = p).card =
      k - (Finset.univ.filter fun i : Fin k => y i = p).card := by
    by_contra hne_sub
    rcases lt_or_gt_of_ne hne_sub with hlt | hgt
    · exact (hpow_mono hlt).ne hnat
    · exact (hpow_mono hgt).ne hnat.symm
  have hcx : (Finset.univ.filter fun i : Fin k => x i = p).card ≤ k :=
    le_trans (Finset.card_filter_le _ _) (by simp)
  have hcy : (Finset.univ.filter fun i : Fin k => y i = p).card ≤ k :=
    le_trans (Finset.card_filter_le _ _) (by simp)
  exact hp (by omega)

private lemma rawSymDist_symm {d k : ℕ} {ℓ : ℝ} (x y : Fin k → Cube d ℓ) :
    rawSymDist x y = rawSymDist y x := by
  have hle : ∀ u v : Fin k → Cube d ℓ, rawSymDist u v ≤ rawSymDist v u := by
    intro u v
    conv_rhs => unfold rawSymDist
    rw [Finset.le_inf'_iff]
    intro σ _
    rw [rawSymDist, Finset.inf'_le_iff]
    refine ⟨σ.symm, Finset.mem_univ _, ?_⟩
    have hsum : ∑ i : Fin k, dist (u (σ.symm i)).1 (v i).1 =
        ∑ j : Fin k, dist (v (σ j)).1 (u j).1 := by
      refine (Equiv.sum_comp σ (fun i => dist (u (σ.symm i)).1 (v i).1)).symm.trans ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Equiv.symm_apply_apply, dist_comm]
    exact hsum.le
  exact le_antisymm (hle x y) (hle y x)

private lemma rawSymDist_triangle {d k : ℕ} {ℓ : ℝ} (x y z : Fin k → Cube d ℓ) :
    rawSymDist x z ≤ rawSymDist x y + rawSymDist y z := by
  rw [← sub_le_iff_le_add']
  conv_rhs => unfold rawSymDist
  rw [Finset.le_inf'_iff]
  intro τ _
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
  conv_rhs => unfold rawSymDist
  rw [Finset.le_inf'_iff]
  intro σ _
  rw [sub_le_iff_le_add, rawSymDist, Finset.inf'_le_iff]
  refine ⟨σ * τ, Finset.mem_univ _, ?_⟩
  calc ∑ i : Fin k, dist (x ((σ * τ) i)).1 (z i).1
      ≤ ∑ i : Fin k, (dist (x (σ (τ i))).1 (y (τ i)).1 + dist (y (τ i)).1 (z i).1) :=
        Finset.sum_le_sum fun i _ => by rw [Equiv.Perm.mul_apply]; exact dist_triangle _ _ _
    _ = (∑ i : Fin k, dist (x (σ (τ i))).1 (y (τ i)).1) +
        (∑ i : Fin k, dist (y (τ i)).1 (z i).1) := Finset.sum_add_distrib
    _ = (∑ j : Fin k, dist (x (σ j)).1 (y j).1) +
        (∑ i : Fin k, dist (y (τ i)).1 (z i).1) := by
        congr 1
        exact Equiv.sum_comp τ (fun j => dist (x (σ j)).1 (y j).1)

private lemma symDist_symm {d k : ℕ} {ℓ : ℝ}
    (q₁ q₂ : Quotient (symSetoid (Cube d ℓ) k)) :
    symDist q₁ q₂ = symDist q₂ q₁ := by
  rcases Quotient.exists_rep q₁ with ⟨x, rfl⟩
  rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
  exact rawSymDist_symm x y

private lemma symDist_triangle {d k : ℕ} {ℓ : ℝ}
    (q₁ q₂ q₃ : Quotient (symSetoid (Cube d ℓ) k)) :
    symDist q₁ q₃ ≤ symDist q₁ q₂ + symDist q₂ q₃ := by
  rcases Quotient.exists_rep q₁ with ⟨x, rfl⟩
  rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
  rcases Quotient.exists_rep q₃ with ⟨z, rfl⟩
  exact rawSymDist_triangle x y z

private lemma pointConfig_measure_eq_of_forall_integral_eq {d : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {μ₁ μ₂ : Measure (PointConfig d ℓ)} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ F : PointConfig d ℓ →ᵇ ℝ, ∫ ξ, F ξ ∂μ₁ = ∫ ξ, F ξ ∂μ₂) :
    μ₁ = μ₂ := by
  classical
  have hclosed : ∀ F : Set (PointConfig d ℓ), IsClosed F → μ₁ F = μ₂ F := by
    intro F hF
    let Fk : ∀ k : ℕ, Set (Quotient (symSetoid (Cube d ℓ) k)) :=
      fun k => (fun q : Quotient (symSetoid (Cube d ℓ) k) => (⟨k, q⟩ : PointConfig d ℓ)) ⁻¹' F
    have hFk : ∀ k : ℕ, IsClosed (Fk k) := fun k => hF.preimage continuous_sigmaMk
    let distToFk : ∀ k : ℕ, Quotient (symSetoid (Cube d ℓ) k) → ℝ :=
      fun k q => sInf ((fun q' => symDist q q') '' Fk k)
    have hbdd : ∀ (k : ℕ) (q : Quotient (symSetoid (Cube d ℓ) k)),
        BddBelow ((fun q' => symDist q q') '' Fk k) := fun k q =>
      ⟨0, by rintro _ ⟨q', _, rfl⟩; exact symDist_nonneg q q'⟩
    have hnonneg : ∀ (k : ℕ), (Fk k).Nonempty →
        ∀ q, 0 ≤ distToFk k q := fun k hne q =>
      le_csInf (hne.image _) (by rintro _ ⟨q', _, rfl⟩; exact symDist_nonneg q q')
    have hLip : ∀ (k : ℕ), (Fk k).Nonempty →
        ∀ q₁ q₂, |distToFk k q₁ - distToFk k q₂| ≤ symDist q₁ q₂ := by
      intro k hne q₁ q₂
      have hsub : ∀ a b, distToFk k a - distToFk k b ≤ symDist a b := by
        intro a b
        rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
        refine le_csInf (hne.image _) ?_
        rintro _ ⟨q', hq', rfl⟩
        have h1 : distToFk k a ≤ symDist a q' := csInf_le (hbdd k a) ⟨q', hq', rfl⟩
        have h2 : symDist a q' ≤ symDist a b + symDist b q' := symDist_triangle a b q'
        linarith
      refine abs_le.mpr ⟨?_, hsub q₁ q₂⟩
      have h2 := hsub q₂ q₁
      rw [symDist_symm] at h2
      linarith
    have hcont_dist : ∀ (k : ℕ), (Fk k).Nonempty → Continuous (distToFk k) := by
      intro k hne
      rw [continuous_iff_continuousAt]
      intro q₀
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hopen : IsOpen {q | symDist q q₀ < ε} := isOpen_Iio.preimage (symDist_continuous_left q₀)
      have hmem : q₀ ∈ {q | symDist q q₀ < ε} := by
        change symDist q₀ q₀ < ε
        rwa [(symDist_eq_zero_iff q₀ q₀).mpr rfl]
      refine Filter.mem_of_superset (hopen.mem_nhds hmem) fun q hq => ?_
      change dist (distToFk k q) (distToFk k q₀) < ε
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hLip k hne q q₀) (show symDist q q₀ < ε from hq)
    have hzero_iff : ∀ (k : ℕ), (Fk k).Nonempty →
        ∀ q, distToFk k q = 0 ↔ q ∈ Fk k := by
      intro k hne q
      constructor
      · intro h0
        haveI : CompactSpace (Quotient (symSetoid (Cube d ℓ) k)) := compactSpace_symCube d k hℓ
        have hcont_q : Continuous fun q' => symDist q q' :=
          (symDist_continuous_left q).congr fun r => symDist_symm r q
        obtain ⟨q', hq', hmin⟩ := (hFk k).isCompact.exists_isMinOn hne hcont_q.continuousOn
        have hle : symDist q q' ≤ distToFk k q :=
          le_csInf (hne.image _) (by rintro _ ⟨r, hr, rfl⟩; exact hmin hr)
        have h0' : symDist q q' = 0 := le_antisymm (by linarith) (symDist_nonneg q q')
        rwa [(symDist_eq_zero_iff q q').mp h0']
      · intro hq
        refine le_antisymm ?_ (hnonneg k hne q)
        exact le_trans (csInf_le (hbdd k q) ⟨q, hq, rfl⟩) ((symDist_eq_zero_iff q q).mpr rfl).le
    let φFun : ℕ → PointConfig d ℓ → ℝ := fun n ξ =>
      if (Fk ξ.1).Nonempty then max 0 (1 - ((n + 1 : ℕ) : ℝ) * distToFk ξ.1 ξ.2) else 0
    have hφ_cont : ∀ n, Continuous (φFun n) := by
      intro n
      rw [continuous_sigma_iff]
      intro k
      by_cases hne : (Fk k).Nonempty
      · have heq : (fun q => φFun n ⟨k, q⟩) =
            fun q => max 0 (1 - ((n + 1 : ℕ) : ℝ) * distToFk k q) := by
          funext q; simp [φFun, hne]
        rw [heq]
        exact continuous_const.max
          (continuous_const.sub (continuous_const.mul (hcont_dist k hne)))
      · have heq : (fun q => φFun n ⟨k, q⟩) = fun _ => (0 : ℝ) := by
          funext q; simp [φFun, hne]
        rw [heq]
        exact continuous_const
    have hφ_bd : ∀ n ξ, 0 ≤ φFun n ξ ∧ φFun n ξ ≤ 1 := by
      intro n ξ
      dsimp only [φFun]
      split_ifs with hne
      · constructor
        · exact le_max_left _ _
        · refine max_le zero_le_one ?_
          have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * distToFk ξ.1 ξ.2 :=
            mul_nonneg (Nat.cast_nonneg _) (hnonneg ξ.1 hne ξ.2)
          linarith
      · exact ⟨le_rfl, zero_le_one⟩
    let φ : ℕ → PointConfig d ℓ →ᵇ ℝ := fun n =>
      ⟨⟨φFun n, hφ_cont n⟩, 1, fun ξ₁ ξ₂ => by
        rw [Real.dist_eq, abs_le]
        have h1 := hφ_bd n ξ₁
        have h2 := hφ_bd n ξ₂
        constructor <;> linarith⟩
    have hlim : ∀ ξ : PointConfig d ℓ,
        Tendsto (fun n => φ n ξ) atTop (𝓝 (F.indicator (fun _ => (1 : ℝ)) ξ)) := by
      intro ξ
      by_cases hξ : ξ ∈ F
      · have hne : (Fk ξ.1).Nonempty := ⟨ξ.2, hξ⟩
        have h0 : distToFk ξ.1 ξ.2 = 0 := (hzero_iff ξ.1 hne ξ.2).mpr hξ
        have hconst : ∀ n, φ n ξ = 1 := fun n => by
          change φFun n ξ = 1
          simp [φFun, hne, h0]
        simp_rw [hconst, Set.indicator_of_mem hξ]
        exact tendsto_const_nhds
      · rw [Set.indicator_of_notMem hξ]
        by_cases hne : (Fk ξ.1).Nonempty
        · have hdpos : 0 < distToFk ξ.1 ξ.2 :=
            lt_of_le_of_ne (hnonneg ξ.1 hne ξ.2)
              (fun heq => hξ ((hzero_iff ξ.1 hne ξ.2).mp heq.symm))
          refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (1 / distToFk ξ.1 ξ.2)) ?_
          intro n hn
          change φFun n ξ = 0
          simp only [φFun, hne, ↓reduceIte]
          refine max_eq_left ?_
          have hge : 1 / distToFk ξ.1 ξ.2 ≤ ((n + 1 : ℕ) : ℝ) := by
            have h1 : 1 / distToFk ξ.1 ξ.2 ≤ (Nat.ceil (1 / distToFk ξ.1 ξ.2) : ℝ) := Nat.le_ceil _
            have h2 : (Nat.ceil (1 / distToFk ξ.1 ξ.2) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            push_cast
            linarith
          have hmul : 1 ≤ ((n + 1 : ℕ) : ℝ) * distToFk ξ.1 ξ.2 :=
            (div_le_iff₀ hdpos).mp hge
          linarith
        · have hconst : ∀ n, φ n ξ = 0 := fun n => by
            change φFun n ξ = 0
            simp [φFun, hne]
          simp_rw [hconst]
          exact tendsto_const_nhds
    have hT₁ : Tendsto (fun n => ∫ ξ, φ n ξ ∂μ₁) atTop (𝓝 (μ₁ F).toReal) := by
      have hind : ∫ ξ, F.indicator (fun _ => (1 : ℝ)) ξ ∂μ₁ = (μ₁ F).toReal := by
        rw [integral_indicator hF.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
        rfl
      rw [← hind]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (φ n).continuous.aestronglyMeasurable) (integrable_const (1 : ℝ))
        (fun n => Filter.Eventually.of_forall fun ξ => by
          change ‖φFun n ξ‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ_bd n ξ).1]
          exact (hφ_bd n ξ).2)
        (Filter.Eventually.of_forall hlim)
    have hT₂ : Tendsto (fun n => ∫ ξ, φ n ξ ∂μ₂) atTop (𝓝 (μ₂ F).toReal) := by
      have hind : ∫ ξ, F.indicator (fun _ => (1 : ℝ)) ξ ∂μ₂ = (μ₂ F).toReal := by
        rw [integral_indicator hF.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
        rfl
      rw [← hind]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (φ n).continuous.aestronglyMeasurable) (integrable_const (1 : ℝ))
        (fun n => Filter.Eventually.of_forall fun ξ => by
          change ‖φFun n ξ‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ_bd n ξ).1]
          exact (hφ_bd n ξ).2)
        (Filter.Eventually.of_forall hlim)
    simp_rw [h] at hT₁
    have htoReal : (μ₁ F).toReal = (μ₂ F).toReal := tendsto_nhds_unique hT₁ hT₂
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ F) (measure_ne_top μ₂ F)).mp htoReal
  refine Measure.ext fun s hs => ?_
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ => μ₁ t = μ₂ t)
    (s := {F : Set (PointConfig d ℓ) | IsClosed F})
    (by rw [BorelSpace.measurable_eq (α := PointConfig d ℓ), borel_eq_generateFrom_isClosed])
    isPiSystem_isClosed ?_ ?_ ?_ ?_ s hs
  · simp
  · exact fun F hF => hclosed F hF
  · intro t ht hteq
    rw [measure_compl ht (measure_ne_top μ₁ t), measure_compl ht (measure_ne_top μ₂ t),
      hclosed Set.univ isClosed_univ, hteq]
  · intro f hdisj hf hfeq
    rw [measure_iUnion hdisj hf, measure_iUnion hdisj hf]
    exact tsum_congr hfeq

private def sliceSet (d : ℕ) (ℓ : ℝ) (k : ℕ) : Set (PointConfig d ℓ) :=
  {ξ | ξ.1 = k}

private lemma isClopen_sliceSet (d : ℕ) (ℓ : ℝ) (k : ℕ) : IsClopen (sliceSet d ℓ k) := by
  have hcont : Continuous (Sigma.fst : PointConfig d ℓ → ℕ) :=
    continuous_sigma_iff.mpr fun _ => continuous_const
  exact (isClopen_discrete {k}).preimage hcont

private lemma integral_eq_tsum_sliceSet {d : ℕ} {ℓ : ℝ}
    (μ : Measure (PointConfig d ℓ)) [IsFiniteMeasure μ]
    (F : PointConfig d ℓ → ℝ) (hF_meas : AEStronglyMeasurable F μ)
    {M : ℝ} (hM : 0 ≤ M) (hF_bound : ∀ ξ, |F ξ| ≤ M) :
    Summable (fun k : ℕ => |∫ ξ in sliceSet d ℓ k, F ξ ∂μ|) ∧
    (∑' k : ℕ, |∫ ξ in sliceSet d ℓ k, F ξ ∂μ|) ≤ M * (μ Set.univ).toReal ∧
    ∫ ξ, F ξ ∂μ = ∑' k : ℕ, ∫ ξ in sliceSet d ℓ k, F ξ ∂μ := by
  have hF_int : Integrable F μ :=
    (integrable_const M).mono' hF_meas (Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs]; exact hF_bound ξ)
  have hrange : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (μ (sliceSet d ℓ k)).toReal ≤ (μ Set.univ).toReal := by
    intro N
    rw [← ENNReal.toReal_sum (fun k _ => measure_ne_top μ _)]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) (sliceSet d ℓ) := by
      intro i _ j _ hij
      exact Set.disjoint_left.mpr fun ξ h1 h2 => hij (h1.symm.trans h2)
    rw [← measure_biUnion_finset hdisj (fun k _ => (isClopen_sliceSet d ℓ k).1.measurableSet)]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.subset_univ _))
  have hmeas_sum : Summable (fun k : ℕ => (μ (sliceSet d ℓ k)).toReal) :=
    summable_of_sum_range_le (fun _ => ENNReal.toReal_nonneg) hrange
  have hmeas_le : ∑' k : ℕ, (μ (sliceSet d ℓ k)).toReal ≤ (μ Set.univ).toReal :=
    le_of_tendsto hmeas_sum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hrange)
  have hterm_le : ∀ k : ℕ, |∫ ξ in sliceSet d ℓ k, F ξ ∂μ| ≤ M * (μ (sliceSet d ℓ k)).toReal := by
    intro k
    rw [← Real.norm_eq_abs]
    calc ‖∫ ξ in sliceSet d ℓ k, F ξ ∂μ‖
        ≤ ∫ ξ in sliceSet d ℓ k, ‖F ξ‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in sliceSet d ℓ k, M ∂μ :=
          integral_mono hF_int.integrableOn.norm (integrable_const M) fun ξ => by
            rw [Real.norm_eq_abs]; exact hF_bound ξ
      _ = M * (μ (sliceSet d ℓ k)).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
          rfl
  have hsum_abs : Summable (fun k : ℕ => |∫ ξ in sliceSet d ℓ k, F ξ ∂μ|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le (hmeas_sum.mul_left M)
  have hle_total : (∑' k : ℕ, |∫ ξ in sliceSet d ℓ k, F ξ ∂μ|) ≤ M * (μ Set.univ).toReal := by
    calc ∑' k : ℕ, |∫ ξ in sliceSet d ℓ k, F ξ ∂μ|
        ≤ ∑' k : ℕ, M * (μ (sliceSet d ℓ k)).toReal :=
          Summable.tsum_le_tsum hterm_le hsum_abs (hmeas_sum.mul_left M)
      _ = M * ∑' k : ℕ, (μ (sliceSet d ℓ k)).toReal := tsum_mul_left
      _ ≤ M * (μ Set.univ).toReal := mul_le_mul_of_nonneg_left hmeas_le hM
  have hsum_raw : Summable (fun k : ℕ => ∫ ξ in sliceSet d ℓ k, F ξ ∂μ) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hsum_abs)
  let G : ℕ → PointConfig d ℓ → ℝ := fun N ξ =>
    ∑ k ∈ Finset.range N, (sliceSet d ℓ k).indicator F ξ
  have hG_int : ∀ N, ∫ ξ, G N ξ ∂μ = ∑ k ∈ Finset.range N, ∫ ξ in sliceSet d ℓ k, F ξ ∂μ := by
    intro N
    change ∫ ξ, ∑ k ∈ Finset.range N, (sliceSet d ℓ k).indicator F ξ ∂μ = _
    rw [integral_finset_sum _ fun k _ => hF_int.indicator (isClopen_sliceSet d ℓ k).1.measurableSet]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact integral_indicator (isClopen_sliceSet d ℓ k).1.measurableSet
  have hG_val : ∀ N ξ, G N ξ = if ξ.1 < N then F ξ else 0 := by
    intro N ξ
    by_cases hlt : ξ.1 < N
    · rw [if_pos hlt]
      dsimp only [G]
      rw [Finset.sum_eq_single ξ.1]
      · exact Set.indicator_of_mem (show ξ ∈ sliceSet d ℓ ξ.1 from rfl) F
      · intro k _ hne
        exact Set.indicator_of_notMem (show ξ ∉ sliceSet d ℓ k from fun h => hne h.symm) F
      · intro h
        exact absurd (Finset.mem_range.mpr hlt) h
    · rw [if_neg hlt]
      dsimp only [G]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : ξ.1 ≠ k := by
        have hklt := Finset.mem_range.mp hk
        omega
      exact Set.indicator_of_notMem (show ξ ∉ sliceSet d ℓ k from hne) F
  have hT_dom : Tendsto (fun N => ∫ ξ, G N ξ ∂μ) atTop (𝓝 (∫ ξ, F ξ ∂μ)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => M) ?_
      (integrable_const M) ?_ ?_
    · intro N
      exact (integrable_finset_sum (Finset.range N) fun k _ =>
        hF_int.indicator (isClopen_sliceSet d ℓ k).1.measurableSet).aestronglyMeasurable
    · intro N
      refine Filter.Eventually.of_forall fun ξ => ?_
      rw [hG_val N ξ]
      split_ifs
      · rw [Real.norm_eq_abs]; exact hF_bound ξ
      · simp [hM]
    · refine Filter.Eventually.of_forall fun ξ => ?_
      refine tendsto_atTop_of_eventually_const (i₀ := ξ.1 + 1) fun N hN => ?_
      rw [hG_val N ξ, if_pos (by omega)]
  simp_rw [hG_int] at hT_dom
  exact ⟨hsum_abs, hle_total, tendsto_nhds_unique hT_dom hsum_raw.hasSum.tendsto_sum_nat⟩

private lemma exists_prodSym_lincomb_approx {d k : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (g : C(Quotient (symSetoid (Cube d ℓ) k), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (f : Fin m → Cube d ℓ → ℝ),
      (∀ i, Continuous (f i)) ∧ (∀ i y, 0 ≤ f i y ∧ f i y ≤ 1) ∧
      ∀ q, |g q - ∑ i : Fin m, c i * prodSym (f i) q| < ε := by
  haveI : CompactSpace (Quotient (symSetoid (Cube d ℓ) k)) := compactSpace_symCube d k hℓ
  let A : Subalgebra ℝ C(Quotient (symSetoid (Cube d ℓ) k), ℝ) :=
    { carrier := {h | ∃ (m : ℕ) (c : Fin m → ℝ) (f : Fin m → Cube d ℓ → ℝ),
        (∀ i, Continuous (f i)) ∧ (∀ i y, 0 ≤ f i y ∧ f i y ≤ 1) ∧
        ∀ q, h q = ∑ i : Fin m, c i * prodSym (f i) q}
      one_mem' := ⟨1, fun _ => 1, fun _ _ => 1, fun _ => continuous_const,
        fun _ _ => ⟨zero_le_one, le_rfl⟩, fun q => by simp [prodSym_one]⟩
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun q => by simp⟩
      algebraMap_mem' := fun r => ⟨1, fun _ => r, fun _ _ => 1, fun _ => continuous_const,
        fun _ _ => ⟨zero_le_one, le_rfl⟩, fun q => by simp [prodSym_one]⟩
      add_mem' := by
        rintro h₁ h₂ ⟨m₁, c₁, f₁, hf₁, hbd₁, hh₁⟩ ⟨m₂, c₂, f₂, hf₂, hbd₂, hh₂⟩
        refine ⟨m₁ + m₂, Fin.addCases c₁ c₂, Fin.addCases f₁ f₂, ?_, ?_, ?_⟩
        · intro i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simpa using hf₁ a
          · simpa using hf₂ b
        · intro i y
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simpa using hbd₁ a y
          · simpa using hbd₂ b y
        · intro q
          change h₁ q + h₂ q = _
          rw [Fin.sum_univ_add, hh₁ q, hh₂ q]
          simp
      mul_mem' := by
        rintro h₁ h₂ ⟨m₁, c₁, f₁, hf₁, hbd₁, hh₁⟩ ⟨m₂, c₂, f₂, hf₂, hbd₂, hh₂⟩
        let e : Fin m₁ × Fin m₂ ≃ Fin (m₁ * m₂) := finProdFinEquiv
        refine ⟨m₁ * m₂,
          fun p => c₁ (e.symm p).1 * c₂ (e.symm p).2,
          fun p y => f₁ (e.symm p).1 y * f₂ (e.symm p).2 y, ?_, ?_, ?_⟩
        · intro p
          exact (hf₁ (e.symm p).1).mul (hf₂ (e.symm p).2)
        · intro p y
          have h1 := hbd₁ (e.symm p).1 y
          have h2 := hbd₂ (e.symm p).2 y
          constructor <;> nlinarith
        · intro q
          change h₁ q * h₂ q = _
          rw [hh₁ q, hh₂ q, Finset.sum_mul_sum]
          symm
          refine (Equiv.sum_comp e (fun p =>
            (c₁ (e.symm p).1 * c₂ (e.symm p).2) *
              prodSym (fun y => f₁ (e.symm p).1 y * f₂ (e.symm p).2 y) q)).symm.trans ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [Equiv.symm_apply_apply, prodSym_mul]
          ring }
  have hsep : A.SeparatesPoints := by
    intro q₁ q₂ hne
    obtain ⟨f, hf, hbd, hneq⟩ := prodSym_separatesPoints hne
    refine ⟨prodSym f, ⟨⟨prodSym f, prodSym_continuous hf⟩, ?_, rfl⟩, hneq⟩
    exact ⟨1, fun _ => 1, fun _ => f, fun _ => hf, fun _ => hbd, fun q => by simp⟩
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hmem : g ∈ closure (A : Set C(Quotient (symSetoid (Cube d ℓ) k), ℝ)) := by
    change g ∈ A.topologicalClosure
    rw [htop]
    trivial
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨h, ⟨m, c, f, hf, hbd, hh⟩, hdist⟩ := hmem ε hε
  refine ⟨m, c, f, hf, hbd, fun q => ?_⟩
  calc |g q - ∑ i : Fin m, c i * prodSym (f i) q|
      = |g q - h q| := by rw [hh q]
    _ = ‖(g - h) q‖ := by rw [Real.norm_eq_abs]; rfl
    _ ≤ ‖g - h‖ := ContinuousMap.norm_coe_le_norm (g - h) q
    _ = dist g h := (dist_eq_norm g h).symm
    _ < ε := hdist

private def elemSym {k : ℕ} (u : Fin k → ℝ) (n : ℕ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = n), ∏ i ∈ S, u i

private lemma elemSym_zero {k : ℕ} (u : Fin k → ℝ) : elemSym u 0 = 1 := by
  unfold elemSym
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S hS hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero] at hS
    exact absurd hS hne
  · intro h
    exact absurd (by simp) h

private lemma elemSym_fin_zero (u : Fin 0 → ℝ) {n : ℕ} (hn : 1 ≤ n) : elemSym u n = 0 := by
  unfold elemSym
  refine Finset.sum_eq_zero fun S hS => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  have h0 : S.card = 0 := by
    have hle := S.card_le_univ
    simp at hle
    simp [hle]
  omega

private lemma elemSym_succ {k : ℕ} (u : Fin (k + 1) → ℝ) (n : ℕ) :
    elemSym u (n + 1) = elemSym (u ∘ Fin.succ) (n + 1) + u 0 * elemSym (u ∘ Fin.succ) n := by
  unfold elemSym
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun S : Finset (Fin (k + 1)) => (0 : Fin (k + 1)) ∉ S)]
  congr 1
  · symm
    refine Finset.sum_bij (fun T _ => T.map ⟨Fin.succ, Fin.succ_injective k⟩) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_map, Finset.mem_map,
        Function.Embedding.coeFn_mk, not_exists, not_and] at hT ⊢
      exact ⟨hT, fun i _ => Fin.succ_ne_zero i⟩
    · intro T₁ _ T₂ _ heq
      ext i
      have := Finset.ext_iff.mp heq i.succ
      simpa using this
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      let T : Finset (Fin k) := Finset.univ.filter fun i : Fin k => i.succ ∈ S
      have hmap : T.map ⟨Fin.succ, Fin.succ_injective k⟩ = S := by
        ext x
        refine Fin.cases ?_ ?_ x
        · simp [hS.2]
        · intro i
          simp [T]
      refine ⟨T, ?_, hmap⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← Finset.card_map ⟨Fin.succ, Fin.succ_injective k⟩, hmap, hS.1]
    · intro T _
      rw [Finset.prod_map]
      rfl
  · symm
    rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun T _ => insert (0 : Fin (k + 1)) (T.map ⟨Fin.succ, Fin.succ_injective k⟩)) ?_ ?_ ?_ ?_
    · intro T hT
      have h0 : (0 : Fin (k + 1)) ∉ T.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
        simp [Fin.succ_ne_zero]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hT ⊢
      exact ⟨by simp [h0, hT], Finset.mem_insert_self _ _⟩
    · intro T₁ _ T₂ _ heq
      ext i
      have := Finset.ext_iff.mp heq i.succ
      simpa [Fin.succ_ne_zero] using this
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hS
      let T : Finset (Fin k) := Finset.univ.filter fun i : Fin k => i.succ ∈ S
      have h0 : (0 : Fin (k + 1)) ∉ T.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
        simp [Fin.succ_ne_zero]
      have hmap : insert (0 : Fin (k + 1)) (T.map ⟨Fin.succ, Fin.succ_injective k⟩) = S := by
        ext x
        refine Fin.cases ?_ ?_ x
        · simp [hS.2]
        · intro i
          simp [T, Fin.succ_ne_zero]
      refine ⟨T, ?_, hmap⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hc : (insert (0 : Fin (k + 1)) (T.map ⟨Fin.succ, Fin.succ_injective k⟩)).card = n + 1 := by
        rw [hmap, hS.1]
      simp only [h0, not_false_eq_true, Finset.card_insert_of_notMem, Finset.card_map] at hc
      omega
    · intro T _
      have h0 : (0 : Fin (k + 1)) ∉ T.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
        simp [Fin.succ_ne_zero]
      rw [Finset.prod_insert h0, Finset.prod_map]
      rfl

private def bonfRem (N : ℕ) {k : ℕ} (u : Fin k → ℝ) : ℝ :=
  (-1 : ℝ) ^ N * (∏ i : Fin k, (1 - u i) - ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * elemSym u n)

private lemma bonfRem_bounds : ∀ {k : ℕ} (u : Fin k → ℝ),
    (∀ i, 0 ≤ u i ∧ u i ≤ 1) → ∀ N : ℕ, 0 ≤ bonfRem N u ∧ bonfRem N u ≤ elemSym u N
  | 0, u, _, 0 => by
      simp [bonfRem, elemSym_zero]
  | 0, u, _, N + 1 => by
      have hsum : ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ n * elemSym u n = 1 := by
        rw [Finset.sum_range_succ']
        have htail : ∑ m ∈ Finset.range N, (-1 : ℝ) ^ (m + 1) * elemSym u (m + 1) = 0 :=
          Finset.sum_eq_zero fun m _ => by rw [elemSym_fin_zero u (Nat.succ_pos m), mul_zero]
        rw [htail, zero_add, pow_zero, one_mul, elemSym_zero]
      simp [bonfRem, hsum, elemSym_fin_zero u (Nat.succ_pos N)]
  | k + 1, u, hu, 0 => by
      simp only [bonfRem, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, sub_zero,
        elemSym_zero]
      exact ⟨Finset.prod_nonneg fun i _ => by linarith [(hu i).2],
        finset_prod_le_one_of_nonneg _ (fun i _ => by linarith [(hu i).2])
          (fun i _ => by linarith [(hu i).1])⟩
  | k + 1, u, hu, N + 1 => by
      set u' : Fin k → ℝ := u ∘ Fin.succ
      have hu' : ∀ i : Fin k, 0 ≤ u' i ∧ u' i ≤ 1 := fun i => hu i.succ
      have hrec : bonfRem (N + 1) u = bonfRem (N + 1) u' + u 0 * bonfRem N u' := by
        have hprod : ∏ i : Fin (k + 1), (1 - u i) = (1 - u 0) * ∏ j : Fin k, (1 - u' j) :=
          Fin.prod_univ_succ (fun i => 1 - u i)
        have hsum : ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ n * elemSym u n =
            (∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ n * elemSym u' n) -
              u 0 * (∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * elemSym u' m) := by
          rw [Finset.sum_range_succ' (fun n => (-1 : ℝ) ^ n * elemSym u n),
            Finset.sum_range_succ' (fun n => (-1 : ℝ) ^ n * elemSym u' n)]
          simp only [pow_zero, one_mul, elemSym_zero, elemSym_succ]
          have hsplit : ∑ m ∈ Finset.range N,
                (-1 : ℝ) ^ (m + 1) * (elemSym u' (m + 1) + u 0 * elemSym u' m) =
              (∑ m ∈ Finset.range N, (-1 : ℝ) ^ (m + 1) * elemSym u' (m + 1)) -
                u 0 * ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * elemSym u' m := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [pow_succ']
            ring
          rw [hsplit]
          ring
        unfold bonfRem
        rw [hprod, hsum, pow_succ']
        ring
      have ih1 := bonfRem_bounds u' hu' (N + 1)
      have ih2 := bonfRem_bounds u' hu' N
      rw [hrec, elemSym_succ]
      constructor
      · nlinarith [(hu 0).1, ih1.1, ih2.1]
      · nlinarith [(hu 0).1, ih1.2, ih2.2]

private lemma factorialSum_one_eq_descFactorial {d n : ℕ} {ℓ : ℝ} (ξ : PointConfig d ℓ) :
    factorialSum (fun _ : Fin n → Cube d ℓ => (1 : ℂ)) ξ =
      ((Nat.descFactorial ξ.1 n : ℝ) : ℂ) := by
  rcases ξ with ⟨k, q⟩
  refine Quotient.inductionOn q fun x => ?_
  change (∑ _f : Fin n ↪ Fin k, (1 : ℂ)) = ((Nat.descFactorial k n : ℝ) : ℂ)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin]
  norm_cast

private lemma abs_prod_sub_factorialSum_le {d : ℕ} {ℓ : ℝ}
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (f : Cube d ℓ → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (N : ℕ) (ξ : PointConfig d ℓ) :
    |z ^ ξ.1 * prodSym f ξ.2 -
      ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
        (factorialSum (fun y : Fin n → Cube d ℓ =>
          ∏ a : Fin n, ((z * f (y a) - 1 : ℝ) : ℂ)) ξ).re| ≤
      (N.factorial : ℝ)⁻¹ * (Nat.descFactorial ξ.1 N : ℝ) := by
  rcases ξ with ⟨k, q⟩
  refine Quotient.inductionOn q fun x => ?_
  let u : Fin k → ℝ := fun i => 1 - z * f (x i)
  have hu : ∀ i : Fin k, 0 ≤ u i ∧ u i ≤ 1 := fun i => by
    have h1 := hf (x i)
    dsimp only [u]
    constructor <;> nlinarith
  have hprod : z ^ k * prodSym f ⟦x⟧ = ∏ i : Fin k, (1 - u i) := by
    change z ^ k * (∏ i : Fin k, f (x i)) = ∏ i : Fin k, (1 - (1 - z * f (x i)))
    have hconst : z ^ k = ∏ _i : Fin k, z := by simp
    rw [hconst, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  have hterm : ∀ n : ℕ,
      (n.factorial : ℝ)⁻¹ *
        (factorialSum (fun y : Fin n → Cube d ℓ =>
          ∏ a : Fin n, ((z * f (y a) - 1 : ℝ) : ℂ)) ⟨k, ⟦x⟧⟩).re =
      (-1 : ℝ) ^ n * elemSym u n := by
    intro n
    have hre : (factorialSum (fun y : Fin n → Cube d ℓ =>
        ∏ a : Fin n, ((z * f (y a) - 1 : ℝ) : ℂ)) ⟨k, ⟦x⟧⟩).re =
        ∑ g : Fin n ↪ Fin k, ∏ a : Fin n, (-u (g a)) := by
      change (∑ g : Fin n ↪ Fin k, ∏ a : Fin n, ((z * f (x (g a)) - 1 : ℝ) : ℂ)).re = _
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Complex.ofReal_prod, Complex.ofReal_re]
      refine Finset.prod_congr rfl fun a _ => by dsimp only [u]; ring
    rw [hre]
    have hfib : ∑ g : Fin n ↪ Fin k, ∏ a : Fin n, (-u (g a)) =
        (n.factorial : ℝ) * ((-1 : ℝ) ^ n * elemSym u n) := by
      have hneg : ∀ g : Fin n ↪ Fin k,
          (∏ a : Fin n, (-u (g a))) = (-1 : ℝ) ^ n * ∏ a : Fin n, u (g a) := fun g => by
        rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      simp_rw [hneg, ← Finset.mul_sum]
      rw [mul_left_comm]
      congr 1
      unfold elemSym
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : Fin n ↪ Fin k => Finset.univ.image g)
        (t := Finset.univ.filter (fun S : Finset (Fin k) => S.card = n))
        (fun g _ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Finset.card_image_of_injective _ g.injective, Finset.card_fin])]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      have hinner : ∀ g ∈ Finset.univ.filter (fun g : Fin n ↪ Fin k => Finset.univ.image g = S),
          (∏ a : Fin n, u (g a)) = ∏ i ∈ S, u i := by
        intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        rw [← hg, Finset.prod_image (fun a _ b _ hab => g.injective hab)]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, card_embedding_image_eq S hS]
    rw [hfib, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
  simp_rw [hterm]
  rw [hprod]
  have hbd := bonfRem_bounds u hu N
  have habs : |∏ i : Fin k, (1 - u i) - ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * elemSym u n| =
      bonfRem N u := by
    have h1 : |bonfRem N u| =
        |∏ i : Fin k, (1 - u i) - ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * elemSym u n| := by
      unfold bonfRem
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← h1, abs_of_nonneg hbd.1]
  rw [habs]
  refine le_trans hbd.2 ?_
  have helem_le : elemSym u N ≤ elemSym (fun _ => (1 : ℝ)) N :=
    Finset.sum_le_sum fun S _ =>
      finset_prod_le_prod_of_nonneg S (fun i _ => (hu i).1) (fun i _ => (hu i).2)
  refine le_trans helem_le ?_
  have hcard_eq : (N.factorial : ℝ) * elemSym (fun _ : Fin k => (1 : ℝ)) N =
      (Nat.descFactorial k N : ℝ) := by
    unfold elemSym
    have hfib : (∑ _g : Fin N ↪ Fin k, (1 : ℝ)) =
        (N.factorial : ℝ) *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = N), ∏ _i ∈ S, (1 : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : Fin N ↪ Fin k => Finset.univ.image g)
        (t := Finset.univ.filter (fun S : Finset (Fin k) => S.card = N))
        (fun g _ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Finset.card_image_of_injective _ g.injective, Finset.card_fin])]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [Finset.sum_const, nsmul_eq_mul, card_embedding_image_eq S hS, Finset.prod_const_one,
        mul_one]
    rw [← hfib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [← hcard_eq, ← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]

private lemma tendsto_pow_div_factorial_zero (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun n : ℕ => C ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
  set N₀ : ℕ := Nat.ceil (2 * C) + 1
  have hN₀_pos : 0 < (N₀ : ℝ) := by positivity
  have hratio : ∀ m : ℕ, C / ((N₀ + m + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    intro m
    have hceil : 2 * C ≤ (N₀ : ℝ) := by
      have := Nat.le_ceil (2 * C)
      dsimp only [N₀]; push_cast; linarith
    have hge : 2 * C ≤ ((N₀ + m + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have htail : ∀ m : ℕ,
      C ^ (N₀ + m) / ((N₀ + m).factorial : ℝ) ≤
        (C ^ N₀ / (N₀.factorial : ℝ)) * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hfac : ((N₀ + (m + 1)).factorial : ℝ) =
          ((N₀ + m + 1 : ℕ) : ℝ) * ((N₀ + m).factorial : ℝ) := by
        have : N₀ + (m + 1) = (N₀ + m) + 1 := by omega
        rw [this, Nat.factorial_succ]
        push_cast
        ring
      have hpow : C ^ (N₀ + (m + 1)) = C * C ^ (N₀ + m) := by
        have : N₀ + (m + 1) = (N₀ + m) + 1 := by omega
        rw [this, pow_succ']
      rw [hfac, hpow, mul_div_mul_comm, pow_succ]
      calc (C / ((N₀ + m + 1 : ℕ) : ℝ)) * (C ^ (N₀ + m) / ((N₀ + m).factorial : ℝ))
          ≤ (1 / 2 : ℝ) * ((C ^ N₀ / (N₀.factorial : ℝ)) * (1 / 2 : ℝ) ^ m) :=
            mul_le_mul (hratio m) ih (by positivity) (by norm_num)
        _ = (C ^ N₀ / (N₀.factorial : ℝ)) * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ)) := by ring
  have hshift : Tendsto (fun m : ℕ => C ^ (N₀ + m) / ((N₀ + m).factorial : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => by positivity) htail ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (C ^ N₀ / (N₀.factorial : ℝ))
  exact (tendsto_add_atTop_iff_nat N₀).mp (by simpa [Nat.add_comm] using hshift)

private lemma momMeasure_indicator_ball_integrable (d : Dim) (m : ℝ) :
    Integrable (Set.indicator (Metric.closedBall (0 : Mom d.toNat) (Real.sqrt m)) (fun _ => (1 : ℝ)))
      (HubbardPlane.momMeasure d.toNat) := by
  have h1 : IntegrableOn (fun _ : Mom d.toNat => (1 : ℝ))
      (Metric.closedBall (0 : Mom d.toNat) (Real.sqrt m)) volume :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
  exact (h1.integrable_indicator measurableSet_closedBall).smul_measure ENNReal.ofReal_ne_top

private lemma complex_integral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := by
  by_cases hf : Integrable f μ
  · exact Complex.ofRealCLM.integral_comp_comm hf
  · have hfc : ¬ Integrable (fun x => (f x : ℂ)) μ := by
      intro h
      exact hf ((Complex.reCLM.integrable_comp h).congr
        (Filter.Eventually.of_forall fun x => Complex.ofReal_re (f x)))
    rw [integral_undef hf, integral_undef hfc, Complex.ofReal_zero]

private lemma cube_val_continuous (d : ℕ) (ℓ : ℝ) :
    Continuous (Subtype.val : Cube d ℓ → (Fin d → ℝ)) :=
  continuous_subtype_val

private lemma borelSpace_cube (d : ℕ) (ℓ : ℝ) : BorelSpace (Cube d ℓ) :=
  inferInstanceAs (BorelSpace {y : Fin d → ℝ // ∀ j : Fin d, |y j| ≤ ℓ / 2})

private lemma secondCountableTopology_cube (d : ℕ) (ℓ : ℝ) :
    SecondCountableTopology (Cube d ℓ) :=
  inferInstanceAs (SecondCountableTopology {y : Fin d → ℝ // ∀ j : Fin d, |y j| ≤ ℓ / 2})

private lemma mom_coord_continuous (d : ℕ) (j : Fin d) :
    Continuous fun p : Mom d => p j := by
  have heq : (fun p : Mom d => p j) =
      fun p : Mom d => ⟪WithLp.toLp 2 (Pi.single j (1 : ℝ)), p⟫_ℝ := by
    funext p
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    · change p j = ⟪(Pi.single j (1 : ℝ) : Fin d → ℝ) j, p j⟫_ℝ
      simp [Pi.single_apply, RCLike.inner_apply]
    · intro i _ hne
      change ⟪(Pi.single j (1 : ℝ) : Fin d → ℝ) i, p i⟫_ℝ = 0
      simp [Pi.single_apply, RCLike.inner_apply, hne]
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [heq]
  exact continuous_const.inner continuous_id

private lemma fermiIntegrand_integrable (d : Dim) (m : ℝ) (z : Fin d.toNat → ℝ) :
    Integrable (fun p : Mom d.toNat =>
      if ‖p‖ ^ 2 < m then Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * z j : ℝ) : ℂ)) else 0)
      (HubbardPlane.momMeasure d.toNat) := by
  have hs : MeasurableSet {p : Mom d.toNat | ‖p‖ ^ 2 < m} :=
    (isOpen_Iio.preimage (continuous_norm.pow 2)).measurableSet
  have hcont : Continuous fun p : Mom d.toNat =>
      Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * z j : ℝ) : ℂ)) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_finset_sum Finset.univ fun j _ =>
          (mom_coord_continuous d.toNat j).mul continuous_const)))
  have hmeas : AEStronglyMeasurable (fun p : Mom d.toNat =>
      if ‖p‖ ^ 2 < m then Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * z j : ℝ) : ℂ)) else 0)
      (HubbardPlane.momMeasure d.toNat) := by
    change AEStronglyMeasurable (Set.indicator {p : Mom d.toNat | ‖p‖ ^ 2 < m} _) _
    exact (hcont.measurable.indicator hs).aestronglyMeasurable
  refine (momMeasure_indicator_ball_integrable d m).mono' hmeas (Filter.Eventually.of_forall fun p => ?_)
  by_cases hp : ‖p‖ ^ 2 < m
  · simp only [hp, ↓reduceIte]
    have hmem : p ∈ Metric.closedBall (0 : Mom d.toNat) (Real.sqrt m) := by
      rw [mem_closedBall_zero_iff]
      rw [← Real.sqrt_sq (norm_nonneg p)]
      exact Real.sqrt_le_sqrt hp.le
    rw [Set.indicator_of_mem hmem, Complex.norm_exp]
    simp
  · simp only [hp, ↓reduceIte, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) p

private lemma fermiKernel_continuous (d : Dim) (m : ℝ) :
    Continuous (fermiKernel d m) := by
  refine MeasureTheory.continuous_of_dominated
    (bound := Set.indicator (Metric.closedBall (0 : Mom d.toNat) (Real.sqrt m)) (fun _ => (1 : ℝ)))
    ?_ ?_ (momMeasure_indicator_ball_integrable d m) ?_
  · intro z
    exact (fermiIntegrand_integrable d m z).aestronglyMeasurable
  · intro z
    refine Filter.Eventually.of_forall fun p => ?_
    by_cases hp : ‖p‖ ^ 2 < m
    · simp only [hp, ↓reduceIte]
      have hmem : p ∈ Metric.closedBall (0 : Mom d.toNat) (Real.sqrt m) := by
        rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg p)]
        exact Real.sqrt_le_sqrt hp.le
      rw [Set.indicator_of_mem hmem, Complex.norm_exp]
      simp
    · simp only [hp, ↓reduceIte, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) p
  · refine Filter.Eventually.of_forall fun p => ?_
    by_cases hp : ‖p‖ ^ 2 < m
    · simp only [hp, ↓reduceIte]
      exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_finset_sum Finset.univ fun j _ =>
            continuous_const.mul (continuous_apply j))))
    · simp only [hp, ↓reduceIte]
      exact continuous_const

private lemma fermiKernel_det_continuous (d : Dim) (m ℓ : ℝ) (n : ℕ) :
    Continuous fun y : Fin n → Cube d.toNat ℓ =>
      (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)).det := by
  simp_rw [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  refine continuous_finset_sum Finset.univ fun σ _ => continuous_const.mul ?_
  refine continuous_finset_prod Finset.univ fun a _ => ?_
  refine (fermiKernel_continuous d m).comp (continuous_pi fun j => ?_)
  have h1 : Continuous fun y : Fin n → Cube d.toNat ℓ => (y (σ a)).1 j :=
    (continuous_apply j).comp ((cube_val_continuous d.toNat ℓ).comp (continuous_apply (σ a)))
  have h2 : Continuous fun y : Fin n → Cube d.toNat ℓ => (y a).1 j :=
    (continuous_apply j).comp ((cube_val_continuous d.toNat ℓ).comp (continuous_apply a))
  exact h1.sub h2

private lemma fermiKernel_quad_eq (d : Dim) (m ℓ : ℝ) {n : ℕ}
    (y : Fin n → Cube d.toNat ℓ) (c : Fin n → ℂ) :
    star c ⬝ᵥ
      ((Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)) *ᵥ c) =
    ((∫ p : Mom d.toNat,
      (if ‖p‖ ^ 2 < m then
        ‖∑ b : Fin n, c b * Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, p j * (y b).1 j : ℝ) : ℂ)))‖ ^ 2
      else 0) ∂(HubbardPlane.momMeasure d.toNat) : ℝ) : ℂ) := by
  let F : Fin n → Fin n → Mom d.toNat → ℂ := fun a b p =>
    if ‖p‖ ^ 2 < m then
      Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * ((y a).1 j - (y b).1 j) : ℝ) : ℂ))
    else 0
  have hF_int : ∀ a b, Integrable (fun p => star (c a) * F a b p * c b)
      (HubbardPlane.momMeasure d.toNat) := fun a b =>
    ((fermiIntegrand_integrable d m (fun j => (y a).1 j - (y b).1 j)).const_mul (star (c a))).mul_const (c b)
  have hstep : star c ⬝ᵥ
      ((Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)) *ᵥ c) =
      ∫ p : Mom d.toNat, (∑ a : Fin n, ∑ b : Fin n, star (c a) * F a b p * c b)
        ∂(HubbardPlane.momMeasure d.toNat) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
    rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => hF_int a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finset_sum _ fun b _ => hF_int a b]
    refine Finset.sum_congr rfl fun b _ => ?_
    calc star (c a) * (fermiKernel d m (fun j => (y a).1 j - (y b).1 j) * c b)
        = (star (c a) * ∫ p : Mom d.toNat, F a b p ∂(HubbardPlane.momMeasure d.toNat)) * c b := by
            rw [← mul_assoc]; rfl
      _ = (∫ p : Mom d.toNat, star (c a) * F a b p ∂(HubbardPlane.momMeasure d.toNat)) * c b := by
            rw [integral_const_mul]
      _ = ∫ p : Mom d.toNat, star (c a) * F a b p * c b ∂(HubbardPlane.momMeasure d.toNat) :=
            (integral_mul_const (c b) (fun p => star (c a) * F a b p)).symm
  rw [hstep]
  refine Eq.trans ?_ (complex_integral_ofReal _)
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  by_cases hp : ‖p‖ ^ 2 < m
  · simp only [F, hp, ↓reduceIte]
    set S : ℂ := ∑ b : Fin n, c b *
      Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, p j * (y b).1 j : ℝ) : ℂ)))
    have hprod : ∑ a : Fin n, ∑ b : Fin n,
        star (c a) * Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * ((y a).1 j - (y b).1 j) : ℝ) : ℂ)) * c b =
        star S * S := by
      have hexp : ∀ a b : Fin n,
          Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * ((y a).1 j - (y b).1 j) : ℝ) : ℂ)) =
          star (Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, p j * (y a).1 j : ℝ) : ℂ)))) *
            Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, p j * (y b).1 j : ℝ) : ℂ))) := by
        intro a b
        have hconj : star (Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, p j * (y a).1 j : ℝ) : ℂ)))) =
            Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * (y a).1 j : ℝ) : ℂ)) := by
          change starRingEnd ℂ (Complex.exp _) = _
          rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
          ring_nf
        rw [hconj, ← Complex.exp_add]
        congr 1
        have hsub : ∑ j : Fin d.toNat, p j * ((y a).1 j - (y b).1 j) =
            (∑ j : Fin d.toNat, p j * (y a).1 j) - ∑ j : Fin d.toNat, p j * (y b).1 j := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsub]
        push_cast
        ring
      simp_rw [hexp]
      have hSstar : star S = ∑ a : Fin n, star (c a) *
          star (Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, p j * (y a).1 j : ℝ) : ℂ)))) := by
        change starRingEnd ℂ S = ∑ a : Fin n, starRingEnd ℂ (c a) *
          starRingEnd ℂ (Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, p j * (y a).1 j : ℝ) : ℂ))))
        simp only [S, map_sum, map_mul]
      rw [hSstar, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hprod]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.sq_norm, Complex.normSq_apply]
      change (starRingEnd ℂ S).re * S.re - (starRingEnd ℂ S).im * S.im = S.re * S.re + S.im * S.im
      simp only [Complex.conj_re, Complex.conj_im]
      ring
    · simp only [Complex.mul_im, Complex.ofReal_im]
      change (starRingEnd ℂ S).re * S.im + (starRingEnd ℂ S).im * S.re = 0
      simp only [Complex.conj_re, Complex.conj_im]
      ring
  · simp [F, hp]

private lemma fermiKernel_matrix_posSemidef (d : Dim) (m ℓ : ℝ) {n : ℕ}
    (y : Fin n → Cube d.toNat ℓ) :
    (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    change starRingEnd ℂ (fermiKernel d m (fun j => (y b).1 j - (y a).1 j)) = _
    unfold fermiKernel
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : ‖p‖ ^ 2 < m
    · simp only [hp, ↓reduceIte]
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 1
      have hneg : ∑ j : Fin d.toNat, p j * ((y a).1 j - (y b).1 j) =
          -(∑ j : Fin d.toNat, p j * ((y b).1 j - (y a).1 j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hneg]
      push_cast
      ring
    · simp [hp]
  · intro c
    rw [fermiKernel_quad_eq]
    have hnn : 0 ≤ ∫ p : Mom d.toNat,
        (if ‖p‖ ^ 2 < m then
          ‖∑ b : Fin n, c b * Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, p j * (y b).1 j : ℝ) : ℂ)))‖ ^ 2
        else 0) ∂(HubbardPlane.momMeasure d.toNat) :=
      integral_nonneg fun p => by split_ifs <;> positivity
    exact Complex.le_def.mpr ⟨by simpa using hnn, by simp⟩

private lemma fermiKernel_zero_nonneg (d : Dim) (m : ℝ) :
    0 ≤ (fermiKernel d m 0).re := by
  have heq : fermiKernel d m 0 =
      ((∫ p : Mom d.toNat, (if ‖p‖ ^ 2 < m then (1 : ℝ) else 0)
        ∂(HubbardPlane.momMeasure d.toNat) : ℝ) : ℂ) := by
    unfold fermiKernel
    refine Eq.trans ?_ (complex_integral_ofReal _)
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : ‖p‖ ^ 2 < m <;> simp [hp]
  rw [heq, Complex.ofReal_re]
  exact integral_nonneg fun p => by split_ifs <;> norm_num

private lemma posSemidef_eigenvalues_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℂ} (hK : K.PosSemidef) (i : n) :
    0 ≤ hK.isHermitian.eigenvalues i := by
  let hH := hK.isHermitian
  have hnorm : star (⇑(hH.eigenvectorBasis i)) ⬝ᵥ ⇑(hH.eigenvectorBasis i) = 1 := by
    have h1 : ⟪hH.eigenvectorBasis i, hH.eigenvectorBasis i⟫_ℂ = 1 := by
      rw [orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i i]
      simp
    rw [← h1, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [RCLike.inner_apply]
    simp [mul_comm]
  have hv0 := hK.dotProduct_mulVec_nonneg (⇑(hH.eigenvectorBasis i))
  rw [hH.mulVec_eigenvectorBasis i, dotProduct_smul, hnorm, Complex.real_smul, mul_one] at hv0
  simpa using (Complex.le_def.mp hv0).1

private lemma fermiKernel_det_bounds (d : Dim) (m ℓ : ℝ) {n : ℕ}
    (y : Fin n → Cube d.toNat ℓ) :
    let K := Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)
    0 ≤ K.det.re ∧ K.det.im = 0 ∧ ‖K.det‖ ≤ ((fermiKernel d m 0).re) ^ n := by
  intro K
  have hK : K.PosSemidef := fermiKernel_matrix_posSemidef d m ℓ y
  have hH : K.IsHermitian := hK.isHermitian
  have hlam : ∀ i : Fin n, 0 ≤ hH.eigenvalues i := posSemidef_eigenvalues_nonneg hK
  have hdet : K.det = ((∏ i : Fin n, hH.eigenvalues i : ℝ) : ℂ) := by
    rw [hH.det_eq_prod_eigenvalues, Complex.ofReal_prod]
    rfl
  have hdet_nn : 0 ≤ ∏ i : Fin n, hH.eigenvalues i := Finset.prod_nonneg fun i _ => hlam i
  have hre : K.det.re = ∏ i : Fin n, hH.eigenvalues i := by rw [hdet, Complex.ofReal_re]
  have him : K.det.im = 0 := by rw [hdet, Complex.ofReal_im]
  have hnorm : ‖K.det‖ = ∏ i : Fin n, hH.eigenvalues i := by
    rw [hdet, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdet_nn]
  refine ⟨hre ▸ hdet_nn, him, ?_⟩
  rw [hnorm]
  set ρ₀ : ℝ := (fermiKernel d m 0).re
  have hρ₀_nn : 0 ≤ ρ₀ := fermiKernel_zero_nonneg d m
  have hsum_eig : ∑ i : Fin n, hH.eigenvalues i = (n : ℝ) * ρ₀ := by
    have htr : K.trace = ∑ i : Fin n, (hH.eigenvalues i : ℂ) := hH.trace_eq_sum_eigenvalues
    have htr2 : K.trace = (n : ℂ) * fermiKernel d m 0 := by
      simp only [Matrix.trace, Matrix.diag, K, Matrix.of_apply]
      have hdiag : ∀ a : Fin n,
          fermiKernel d m (fun j => (y a).1 j - (y a).1 j) = fermiKernel d m 0 := fun a => by
        congr 1; funext j; simp
      simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hre_tr := congrArg Complex.re (htr.symm.trans htr2)
    rw [← Complex.ofReal_sum, Complex.ofReal_re] at hre_tr
    simpa [ρ₀] using hre_tr
  by_cases hρ₀ : ρ₀ = 0
  · rw [hρ₀] at hsum_eig ⊢
    rw [mul_zero] at hsum_eig
    cases n with
    | zero => simp
    | succ n' =>
      have h0 : hH.eigenvalues 0 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hlam i).mp hsum_eig 0 (Finset.mem_univ 0)
      rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n' + 1))) h0]
      positivity
  · have hρ₀_pos : 0 < ρ₀ := lt_of_le_of_ne hρ₀_nn (Ne.symm hρ₀)
    have hprod_le : ∏ i : Fin n, (hH.eigenvalues i / ρ₀) ≤ 1 := by
      calc ∏ i : Fin n, (hH.eigenvalues i / ρ₀)
          ≤ ∏ i : Fin n, Real.exp (hH.eigenvalues i / ρ₀ - 1) := by
            refine finset_prod_le_prod_of_nonneg _ (fun i _ => div_nonneg (hlam i) hρ₀_pos.le)
              fun i _ => ?_
            linarith [Real.add_one_le_exp (hH.eigenvalues i / ρ₀ - 1)]
        _ = Real.exp (∑ i : Fin n, (hH.eigenvalues i / ρ₀ - 1)) := (Real.exp_sum _ _).symm
        _ = Real.exp 0 := by
            congr 1
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum_eig, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            field_simp [hρ₀_pos.ne']
            ring
        _ = 1 := Real.exp_zero
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      div_le_one (pow_pos hρ₀_pos n)] at hprod_le
    exact hprod_le

private lemma cubeMeasure_apply {d : ℕ} {ℓ : ℝ} (s : Set (Cube d ℓ)) (hs : MeasurableSet s) :
    cubeMeasure d ℓ s = volume (Subtype.val '' s) := by
  have hS_meas : MeasurableSet {y : Fin d → ℝ | ∀ j : Fin d, |y j| ≤ ℓ / 2} := by
    have hset : {y : Fin d → ℝ | ∀ j : Fin d, |y j| ≤ ℓ / 2} =
        Set.pi Set.univ fun _ : Fin d => Set.Icc (-(ℓ / 2)) (ℓ / 2) := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, abs_le]
    rw [hset]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
  exact Measure.comap_apply Subtype.val Subtype.val_injective
    (fun t ht => (MeasurableEmbedding.subtype_coe hS_meas).measurableSet_image.mpr ht) _ hs

private lemma cubeMeasure_univ (d : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    cubeMeasure d ℓ Set.univ = ENNReal.ofReal (ℓ ^ d) := by
  rw [cubeMeasure_apply Set.univ MeasurableSet.univ]
  have himg : Subtype.val '' (Set.univ : Set (Cube d ℓ)) =
      Set.pi Set.univ fun _ : Fin d => Set.Icc (-(ℓ / 2)) (ℓ / 2) := by
    ext y
    simp only [Set.mem_image, Set.mem_pi, Set.mem_Icc, abs_le]
    constructor
    · rintro ⟨⟨y', hy'⟩, _, rfl⟩ j _
      exact abs_le.mp (hy' j)
    · intro hy
      exact ⟨⟨y, fun j => abs_le.mpr (hy j (Set.mem_univ j))⟩, Set.mem_univ _, rfl⟩
  rw [himg, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, add_halves, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact (ENNReal.ofReal_pow hℓ d).symm

private lemma isFiniteMeasure_cubeMeasure (d : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    IsFiniteMeasure (cubeMeasure d ℓ) :=
  ⟨by rw [cubeMeasure_univ d hℓ]; exact ENNReal.ofReal_lt_top⟩

private lemma dpp_descFactorial_bound (d : Dim) (m ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (μ : ProbabilityMeasure (PointConfig d.toNat ℓ))
    (hμ : IsDeterminantalProcess d m ℓ μ) (n : ℕ) (hn : 1 ≤ n) :
    Integrable (fun ξ => (Nat.descFactorial ξ.1 n : ℝ)) (μ : Measure (PointConfig d.toNat ℓ)) ∧
    ∫ ξ, (Nat.descFactorial ξ.1 n : ℝ) ∂(μ : Measure (PointConfig d.toNat ℓ)) ≤
      ((fermiKernel d m 0).re * ℓ ^ d.toNat) ^ n := by
  haveI : IsFiniteMeasure (cubeMeasure d.toNat ℓ) := isFiniteMeasure_cubeMeasure d.toNat hℓ
  haveI : BorelSpace (Cube d.toNat ℓ) := borelSpace_cube d.toNat ℓ
  haveI : SecondCountableTopology (Cube d.toNat ℓ) := secondCountableTopology_cube d.toNat ℓ
  obtain ⟨hintC, heqC⟩ := hμ n hn (fun _ => (1 : ℂ)) continuous_const
  have hint : Integrable (fun ξ => (Nat.descFactorial ξ.1 n : ℝ))
      (μ : Measure (PointConfig d.toNat ℓ)) := by
    have hre := Complex.reCLM.integrable_comp hintC
    refine hre.congr (Filter.Eventually.of_forall fun ξ => ?_)
    change (factorialSum (fun _ : Fin n → Cube d.toNat ℓ => (1 : ℂ)) ξ).re = _
    rw [factorialSum_one_eq_descFactorial, Complex.ofReal_re]
  refine ⟨hint, ?_⟩
  have h1 : ∫ ξ, (Nat.descFactorial ξ.1 n : ℝ) ∂(μ : Measure (PointConfig d.toNat ℓ)) =
      (∫ ξ, factorialSum (fun _ : Fin n → Cube d.toNat ℓ => (1 : ℂ)) ξ
        ∂(μ : Measure (PointConfig d.toNat ℓ))).re := by
    rw [show (fun ξ => factorialSum (fun _ : Fin n → Cube d.toNat ℓ => (1 : ℂ)) ξ) =
        (fun ξ => ((Nat.descFactorial ξ.1 n : ℝ) : ℂ)) from
        funext fun ξ => factorialSum_one_eq_descFactorial ξ,
      complex_integral_ofReal, Complex.ofReal_re]
  rw [h1, heqC]
  set ν := Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ
  set ρ₀ := (fermiKernel d m 0).re
  have hρ₀ : 0 ≤ ρ₀ := fermiKernel_zero_nonneg d m
  have hcont_det : Continuous fun y : Fin n → Cube d.toNat ℓ =>
      (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)).det :=
    fermiKernel_det_continuous d m ℓ n
  have hint_det : Integrable (fun y : Fin n → Cube d.toNat ℓ =>
      (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)).det) ν :=
    (integrable_const (ρ₀ ^ n)).mono' hcont_det.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => (fermiKernel_det_bounds d m ℓ y).2.2)
  have hν_univ : (ν Set.univ).toReal = (ℓ ^ d.toNat) ^ n := by
    have hu : ν Set.univ = ENNReal.ofReal ((ℓ ^ d.toNat) ^ n) := by
      have hpi : (Set.univ : Set (Fin n → Cube d.toNat ℓ)) = Set.univ.pi (fun _ => Set.univ) := by
        ext; simp
      rw [hpi, Measure.pi_pi]
      simp only [cubeMeasure_univ d.toNat hℓ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (ENNReal.ofReal_pow (pow_nonneg hℓ d.toNat) n).symm
    rw [hu, ENNReal.toReal_ofReal (pow_nonneg (pow_nonneg hℓ d.toNat) n)]
  calc (∫ y : Fin n → Cube d.toNat ℓ,
          (1 : ℂ) * (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)).det ∂ν).re
      ≤ ‖∫ y : Fin n → Cube d.toNat ℓ,
          (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)).det ∂ν‖ := by
        simp only [one_mul]
        exact Complex.re_le_norm _
    _ ≤ ∫ y : Fin n → Cube d.toNat ℓ,
          ‖(Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)).det‖ ∂ν :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _y : Fin n → Cube d.toNat ℓ, ρ₀ ^ n ∂ν :=
        integral_mono hint_det.norm (integrable_const (ρ₀ ^ n)) fun y =>
          (fermiKernel_det_bounds d m ℓ y).2.2
    _ = (ρ₀ * ℓ ^ d.toNat) ^ n := by
        rw [integral_const, smul_eq_mul, show ν.real Set.univ = (ν Set.univ).toReal from rfl,
          hν_univ, mul_pow, mul_comm]

/-- **Hook D-7: Correlation-function uniqueness on `PointConfig d ℓ`.**
Any two probability measures on `PointConfig d ℓ` satisfying `IsDeterminantalProcess d m ℓ`
are equal (via the exponential generating function / inclusion-exclusion recovery of Janossy
densities on every `k`-slice, which converges absolutely since `∑_n (ρ_0 ℓ^d)^n / n! < ∞`!). -/
theorem dpp_unique (d : Dim) (m ℓ : ℝ) (hm : 0 < m) (hℓ : 0 < ℓ)
    (μ₁ μ₂ : ProbabilityMeasure (PointConfig d.toNat ℓ))
    (h₁ : IsDeterminantalProcess d m ℓ μ₁) (h₂ : IsDeterminantalProcess d m ℓ μ₂) :
    μ₁ = μ₂ := by
  set C : ℝ := (fermiKernel d m 0).re * ℓ ^ d.toNat
  have hC : 0 ≤ C := mul_nonneg (fermiKernel_zero_nonneg d m) (pow_nonneg hℓ.le d.toNat)
  have hgen : ∀ (z : ℝ), 0 ≤ z → z ≤ 1 →
      ∀ (f : Cube d.toNat ℓ → ℝ), Continuous f → (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
      ∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) =
      ∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ₂ : Measure (PointConfig d.toNat ℓ)) := by
    intro z hz0 hz1 f hf hbd
    have hcont_lhs : Continuous fun ξ : PointConfig d.toNat ℓ => z ^ ξ.1 * prodSym f ξ.2 := by
      rw [continuous_sigma_iff]
      intro k
      dsimp only
      exact continuous_const.mul (prodSym_continuous hf)
    have hbd_lhs : ∀ ξ : PointConfig d.toNat ℓ, |z ^ ξ.1 * prodSym f ξ.2| ≤ 1 := by
      intro ⟨k, q⟩
      refine Quotient.inductionOn q fun x => ?_
      change |z ^ k * ∏ i : Fin k, f (x i)| ≤ 1
      rw [abs_mul, abs_pow, abs_of_nonneg hz0,
        abs_of_nonneg (Finset.prod_nonneg fun i _ => (hbd (x i)).1)]
      exact mul_le_one₀ (pow_le_one₀ hz0 hz1)
        (Finset.prod_nonneg fun i _ => (hbd (x i)).1)
        (finset_prod_le_one_of_nonneg _ (fun i _ => (hbd (x i)).1) (fun i _ => (hbd (x i)).2))
    have hint_lhs : ∀ μ : ProbabilityMeasure (PointConfig d.toNat ℓ),
        Integrable (fun ξ => z ^ ξ.1 * prodSym f ξ.2)
          (μ : Measure (PointConfig d.toNat ℓ)) := fun μ =>
      (integrable_const (1 : ℝ)).mono' hcont_lhs.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hbd_lhs ξ)
    let φ : ∀ n : ℕ, (Fin n → Cube d.toNat ℓ) → ℂ :=
      fun n y => ∏ a : Fin n, ((z * f (y a) - 1 : ℝ) : ℂ)
    have hφ_cont : ∀ n : ℕ, Continuous (φ n) := fun n =>
      continuous_finset_prod Finset.univ fun a _ =>
        Complex.continuous_ofReal.comp
          ((continuous_const.mul (hf.comp (continuous_apply a))).sub continuous_const)
    have hterm_eq : ∀ n : ℕ,
        ∫ ξ, (factorialSum (φ n) ξ).re ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) =
        ∫ ξ, (factorialSum (φ n) ξ).re ∂(μ₂ : Measure (PointConfig d.toNat ℓ)) := by
      intro n
      cases n with
      | zero =>
        have h1 : ∀ ξ : PointConfig d.toNat ℓ, (factorialSum (φ 0) ξ).re = 1 := fun ⟨k, q⟩ =>
          Quotient.inductionOn q fun x => by
            change (∑ _g : Fin 0 ↪ Fin k, (1 : ℂ)).re = 1
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
            simp
        simp_rw [h1]
        simp [integral_const]
      | succ n' =>
        have hn : 1 ≤ n' + 1 := Nat.succ_pos n'
        obtain ⟨hi1, he1⟩ := h₁ (n' + 1) hn (φ (n' + 1)) (hφ_cont (n' + 1))
        obtain ⟨hi2, he2⟩ := h₂ (n' + 1) hn (φ (n' + 1)) (hφ_cont (n' + 1))
        have hr1 : ∫ ξ, (factorialSum (φ (n' + 1)) ξ).re ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) =
            (∫ ξ, factorialSum (φ (n' + 1)) ξ ∂(μ₁ : Measure (PointConfig d.toNat ℓ))).re :=
          Complex.reCLM.integral_comp_comm hi1
        have hr2 : ∫ ξ, (factorialSum (φ (n' + 1)) ξ).re ∂(μ₂ : Measure (PointConfig d.toNat ℓ)) =
            (∫ ξ, factorialSum (φ (n' + 1)) ξ ∂(μ₂ : Measure (PointConfig d.toNat ℓ))).re :=
          Complex.reCLM.integral_comp_comm hi2
        rw [hr1, hr2, he1, he2]
    have happrox : ∀ (μ : ProbabilityMeasure (PointConfig d.toNat ℓ)),
        IsDeterminantalProcess d m ℓ μ → ∀ N : ℕ, 1 ≤ N →
        |∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ : Measure (PointConfig d.toNat ℓ)) -
          ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
            ∫ ξ, (factorialSum (φ n) ξ).re ∂(μ : Measure (PointConfig d.toNat ℓ))| ≤
          C ^ N / (N.factorial : ℝ) := by
      intro μ hμ N hN
      have hint_term : ∀ n : ℕ,
          Integrable (fun ξ => (n.factorial : ℝ)⁻¹ * (factorialSum (φ n) ξ).re)
            (μ : Measure (PointConfig d.toNat ℓ)) := by
        intro n
        cases n with
        | zero =>
          have h0 : (fun ξ : PointConfig d.toNat ℓ =>
              ((0 : ℕ).factorial : ℝ)⁻¹ * (factorialSum (φ 0) ξ).re) = fun _ => (1 : ℝ) := by
            funext ⟨k, q⟩
            refine Quotient.inductionOn q fun x => ?_
            change ((0 : ℕ).factorial : ℝ)⁻¹ * (∑ _g : Fin 0 ↪ Fin k, (1 : ℂ)).re = 1
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
            simp
          rw [h0]
          exact integrable_const 1
        | succ n' =>
          have hi := (hμ (n' + 1) (Nat.succ_pos n') (φ (n' + 1)) (hφ_cont (n' + 1))).1
          exact (Complex.reCLM.integrable_comp hi).const_mul _
      have hint_sum : Integrable (fun ξ => ∑ n ∈ Finset.range N,
          (n.factorial : ℝ)⁻¹ * (factorialSum (φ n) ξ).re)
            (μ : Measure (PointConfig d.toNat ℓ)) :=
        integrable_finset_sum _ fun n _ => hint_term n
      have hsub_int : ∫ ξ, (z ^ ξ.1 * prodSym f ξ.2 -
          ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ * (factorialSum (φ n) ξ).re)
            ∂(μ : Measure (PointConfig d.toNat ℓ)) =
          ∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ : Measure (PointConfig d.toNat ℓ)) -
            ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
              ∫ ξ, (factorialSum (φ n) ξ).re ∂(μ : Measure (PointConfig d.toNat ℓ)) := by
        rw [integral_sub (hint_lhs μ) hint_sum,
          integral_finset_sum _ fun n _ => hint_term n]
        congr 1
        refine Finset.sum_congr rfl fun n _ => integral_const_mul _ _
      obtain ⟨hintN, hbdN⟩ := dpp_descFactorial_bound d m ℓ hℓ.le μ hμ N hN
      rw [← hsub_int, ← Real.norm_eq_abs]
      calc ‖∫ ξ, (z ^ ξ.1 * prodSym f ξ.2 -
              ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ * (factorialSum (φ n) ξ).re)
                ∂(μ : Measure (PointConfig d.toNat ℓ))‖
          ≤ ∫ ξ, ‖z ^ ξ.1 * prodSym f ξ.2 -
              ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ * (factorialSum (φ n) ξ).re‖
                ∂(μ : Measure (PointConfig d.toNat ℓ)) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ξ, (N.factorial : ℝ)⁻¹ * (Nat.descFactorial ξ.1 N : ℝ)
              ∂(μ : Measure (PointConfig d.toNat ℓ)) :=
            integral_mono ((hint_lhs μ).sub hint_sum).norm (hintN.const_mul _) fun ξ => by
              rw [Real.norm_eq_abs]
              exact abs_prod_sub_factorialSum_le z hz0 hz1 f hbd N ξ
        _ = (N.factorial : ℝ)⁻¹ * ∫ ξ, (Nat.descFactorial ξ.1 N : ℝ)
              ∂(μ : Measure (PointConfig d.toNat ℓ)) :=
            integral_const_mul _ _
        _ ≤ (N.factorial : ℝ)⁻¹ * C ^ N :=
            mul_le_mul_of_nonneg_left hbdN (by positivity)
        _ = C ^ N / (N.factorial : ℝ) := by rw [div_eq_inv_mul]
    have hdiff_le : ∀ N : ℕ, 1 ≤ N →
        |∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) -
          ∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ₂ : Measure (PointConfig d.toNat ℓ))| ≤
          2 * (C ^ N / (N.factorial : ℝ)) := by
      intro N hN
      have h1N := happrox μ₁ h₁ N hN
      have h2N := happrox μ₂ h₂ N hN
      have hsum_eq : ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
            ∫ ξ, (factorialSum (φ n) ξ).re ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) =
          ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
            ∫ ξ, (factorialSum (φ n) ξ).re ∂(μ₂ : Measure (PointConfig d.toNat ℓ)) :=
        Finset.sum_congr rfl fun n _ => by rw [hterm_eq n]
      rw [hsum_eq] at h1N
      have htri := abs_sub_le
        (∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ₁ : Measure (PointConfig d.toNat ℓ)))
        (∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
          ∫ ξ, (factorialSum (φ n) ξ).re ∂(μ₂ : Measure (PointConfig d.toNat ℓ)))
        (∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ₂ : Measure (PointConfig d.toNat ℓ)))
      rw [abs_sub_comm (∑ n ∈ Finset.range N, _)] at htri
      linarith
    have hdiff_le0 : |∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) -
        ∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ₂ : Measure (PointConfig d.toNat ℓ))| ≤ 0 := by
      have hT : Tendsto (fun N : ℕ => 2 * (C ^ N / (N.factorial : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_pow_div_factorial_zero C hC).const_mul 2
      exact ge_of_tendsto hT (Filter.eventually_atTop.mpr ⟨1, hdiff_le⟩)
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hdiff_le0 (abs_nonneg _)))
  have hslice_prod : ∀ (k : ℕ) (f : Cube d.toNat ℓ → ℝ), Continuous f → (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
      ∫ ξ in sliceSet d.toNat ℓ k, prodSym f ξ.2 ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) =
      ∫ ξ in sliceSet d.toNat ℓ k, prodSym f ξ.2 ∂(μ₂ : Measure (PointConfig d.toNat ℓ)) := by
    intro k f hf hbd
    have hbd_prod : ∀ ξ : PointConfig d.toNat ℓ, |prodSym f ξ.2| ≤ 1 := by
      intro ⟨j, q⟩
      refine Quotient.inductionOn q fun x => ?_
      change |∏ i : Fin j, f (x i)| ≤ 1
      rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (hbd (x i)).1)]
      exact finset_prod_le_one_of_nonneg _ (fun i _ => (hbd (x i)).1) (fun i _ => (hbd (x i)).2)
    have hcont_prod : Continuous fun ξ : PointConfig d.toNat ℓ => prodSym f ξ.2 := by
      rw [continuous_sigma_iff]
      intro j
      dsimp only
      exact prodSym_continuous hf
    have hs1 := integral_eq_tsum_sliceSet (μ₁ : Measure (PointConfig d.toNat ℓ))
      (fun ξ => prodSym f ξ.2) hcont_prod.aestronglyMeasurable zero_le_one hbd_prod
    have hs2 := integral_eq_tsum_sliceSet (μ₂ : Measure (PointConfig d.toNat ℓ))
      (fun ξ => prodSym f ξ.2) hcont_prod.aestronglyMeasurable zero_le_one hbd_prod
    let c : ℕ → ℝ := fun j =>
      ∫ ξ in sliceSet d.toNat ℓ j, prodSym f ξ.2 ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) -
      ∫ ξ in sliceSet d.toNat ℓ j, prodSym f ξ.2 ∂(μ₂ : Measure (PointConfig d.toNat ℓ))
    have hcsum : Summable (fun j => |c j|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
        (fun j => abs_sub _ _) (hs1.1.add hs2.1)
    have hczero : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∑' j : ℕ, z ^ j * c j = 0 := by
      intro z hz0 hz1
      have hcont_z : Continuous fun ξ : PointConfig d.toNat ℓ => z ^ ξ.1 * prodSym f ξ.2 := by
        rw [continuous_sigma_iff]
        intro j
        dsimp only
        exact continuous_const.mul (prodSym_continuous hf)
      have hbd_z : ∀ ξ : PointConfig d.toNat ℓ, |z ^ ξ.1 * prodSym f ξ.2| ≤ 1 := fun ξ => by
        rw [abs_mul, abs_pow, abs_of_nonneg hz0]
        exact mul_le_one₀ (pow_le_one₀ hz0 hz1) (abs_nonneg _) (hbd_prod ξ)
      have hz1_tsum := (integral_eq_tsum_sliceSet (μ₁ : Measure (PointConfig d.toNat ℓ))
        (fun ξ => z ^ ξ.1 * prodSym f ξ.2) hcont_z.aestronglyMeasurable zero_le_one hbd_z).2.2
      have hz2_tsum := (integral_eq_tsum_sliceSet (μ₂ : Measure (PointConfig d.toNat ℓ))
        (fun ξ => z ^ ξ.1 * prodSym f ξ.2) hcont_z.aestronglyMeasurable zero_le_one hbd_z).2.2
      have hpull : ∀ (μ : Measure (PointConfig d.toNat ℓ)) (j : ℕ),
          ∫ ξ in sliceSet d.toNat ℓ j, z ^ ξ.1 * prodSym f ξ.2 ∂μ =
          z ^ j * ∫ ξ in sliceSet d.toNat ℓ j, prodSym f ξ.2 ∂μ := by
        intro μ j
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (isClopen_sliceSet d.toNat ℓ j).1.measurableSet fun ξ hξ => ?_
        congr 1
        exact congrArg (z ^ ·) hξ
      simp_rw [hpull] at hz1_tsum hz2_tsum
      have hsum1 : Summable (fun j : ℕ =>
          z ^ j * ∫ ξ in sliceSet d.toNat ℓ j, prodSym f ξ.2 ∂(μ₁ : Measure (PointConfig d.toNat ℓ))) :=
        Summable.of_norm_bounded hs1.1 fun j => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hz0]
          exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0 hz1)
      have hsum2 : Summable (fun j : ℕ =>
          z ^ j * ∫ ξ in sliceSet d.toNat ℓ j, prodSym f ξ.2 ∂(μ₂ : Measure (PointConfig d.toNat ℓ))) :=
        Summable.of_norm_bounded hs2.1 fun j => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hz0]
          exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0 hz1)
      have heq_sub : (fun j : ℕ => z ^ j * c j) =
          fun j : ℕ =>
            (z ^ j * ∫ ξ in sliceSet d.toNat ℓ j, prodSym f ξ.2 ∂(μ₁ : Measure (PointConfig d.toNat ℓ))) -
            (z ^ j * ∫ ξ in sliceSet d.toNat ℓ j, prodSym f ξ.2 ∂(μ₂ : Measure (PointConfig d.toNat ℓ))) := by
        funext j; dsimp only [c]; ring
      rw [heq_sub, hsum1.tsum_sub hsum2, ← hz1_tsum, ← hz2_tsum, hgen z hz0 hz1 f hf hbd, sub_self]
    exact sub_eq_zero.mp (power_series_eq_zero hcsum hczero k)
  have hslice_all : ∀ (k : ℕ) (F : PointConfig d.toNat ℓ →ᵇ ℝ),
      ∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) =
      ∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ₂ : Measure (PointConfig d.toNat ℓ)) := by
    intro k F
    let g : C(Quotient (symSetoid (Cube d.toNat ℓ) k), ℝ) :=
      ⟨fun q => F ⟨k, q⟩, F.continuous.comp continuous_sigmaMk⟩
    have hdiff_lt : ∀ ε : ℝ, 0 < ε →
        |∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) -
          ∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ₂ : Measure (PointConfig d.toNat ℓ))| ≤ 2 * ε := by
      intro ε hε
      obtain ⟨r, c, f, hf, hbd, happrox⟩ := exists_prodSym_lincomb_approx hℓ.le g hε
      let P : PointConfig d.toNat ℓ → ℝ := fun ξ => ∑ i : Fin r, c i * prodSym (f i) ξ.2
      have hP_int : ∀ μ : ProbabilityMeasure (PointConfig d.toNat ℓ),
          Integrable P ((μ : Measure (PointConfig d.toNat ℓ)).restrict (sliceSet d.toNat ℓ k)) := by
        intro μ
        refine integrable_finset_sum Finset.univ fun i _ => ?_
        have hcont_i : Continuous fun ξ : PointConfig d.toNat ℓ => prodSym (f i) ξ.2 := by
          rw [continuous_sigma_iff]; intro j; dsimp only; exact prodSym_continuous (hf i)
        have hbd_i : ∀ ξ : PointConfig d.toNat ℓ, |prodSym (f i) ξ.2| ≤ 1 := by
          intro ⟨j, q⟩
          refine Quotient.inductionOn q fun x => ?_
          change |∏ a : Fin j, f i (x a)| ≤ 1
          rw [abs_of_nonneg (Finset.prod_nonneg fun a _ => (hbd i (x a)).1)]
          exact finset_prod_le_one_of_nonneg _
            (fun a _ => (hbd i (x a)).1) (fun a _ => (hbd i (x a)).2)
        exact (((integrable_const (1 : ℝ)).mono' hcont_i.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hbd_i ξ)).const_mul
          (c i)).integrableOn
      have hP_eq : ∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) =
          ∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μ₂ : Measure (PointConfig d.toNat ℓ)) := by
        have hlin : ∀ μ : ProbabilityMeasure (PointConfig d.toNat ℓ),
            ∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μ : Measure (PointConfig d.toNat ℓ)) =
            ∑ i : Fin r, c i *
              ∫ ξ in sliceSet d.toNat ℓ k, prodSym (f i) ξ.2 ∂(μ : Measure (PointConfig d.toNat ℓ)) := by
          intro μ
          dsimp only [P]
          rw [integral_finset_sum Finset.univ fun i _ => ?_]
          · refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
          · have hcont_i : Continuous fun ξ : PointConfig d.toNat ℓ => prodSym (f i) ξ.2 := by
              rw [continuous_sigma_iff]; intro j; dsimp only; exact prodSym_continuous (hf i)
            have hbd_i : ∀ ξ : PointConfig d.toNat ℓ, |prodSym (f i) ξ.2| ≤ 1 := by
              intro ⟨j, q⟩
              refine Quotient.inductionOn q fun x => ?_
              change |∏ a : Fin j, f i (x a)| ≤ 1
              rw [abs_of_nonneg (Finset.prod_nonneg fun a _ => (hbd i (x a)).1)]
              exact finset_prod_le_one_of_nonneg _
                (fun a _ => (hbd i (x a)).1) (fun a _ => (hbd i (x a)).2)
            exact (((integrable_const (1 : ℝ)).mono' hcont_i.aestronglyMeasurable
              (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hbd_i ξ)).const_mul
              (c i)).integrableOn
        rw [hlin μ₁, hlin μ₂]
        refine Finset.sum_congr rfl fun i _ => by rw [hslice_prod k (f i) (hf i) (hbd i)]
      have herr : ∀ μ : ProbabilityMeasure (PointConfig d.toNat ℓ),
          |∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ : Measure (PointConfig d.toNat ℓ)) -
            ∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μ : Measure (PointConfig d.toNat ℓ))| ≤ ε := by
        intro μ
        have hF_int : Integrable (fun ξ => F ξ)
            ((μ : Measure (PointConfig d.toNat ℓ)).restrict (sliceSet d.toNat ℓ k)) :=
          ((integrable_const ‖F‖).mono' F.continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ξ => F.norm_coe_le_norm ξ)).integrableOn
        rw [← integral_sub hF_int (hP_int μ), ← Real.norm_eq_abs]
        have hle_ep : ∀ ξ ∈ sliceSet d.toNat ℓ k, ‖F ξ - P ξ‖ ≤ ε := by
          rintro ⟨j, q⟩ hj
          have hjk : j = k := hj
          subst hjk
          rw [Real.norm_eq_abs]
          exact (happrox q).le
        calc ‖∫ ξ in sliceSet d.toNat ℓ k, (F ξ - P ξ) ∂(μ : Measure (PointConfig d.toNat ℓ))‖
            ≤ ∫ ξ in sliceSet d.toNat ℓ k, ‖F ξ - P ξ‖ ∂(μ : Measure (PointConfig d.toNat ℓ)) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ξ in sliceSet d.toNat ℓ k, ε ∂(μ : Measure (PointConfig d.toNat ℓ)) :=
              integral_mono_ae (hF_int.sub (hP_int μ)).norm (integrable_const ε)
                ((ae_restrict_iff' (isClopen_sliceSet d.toNat ℓ k).1.measurableSet).mpr
                  (Filter.Eventually.of_forall hle_ep))
          _ = ((μ : Measure (PointConfig d.toNat ℓ)) (sliceSet d.toNat ℓ k)).toReal * ε := by
              rw [setIntegral_const, smul_eq_mul]; rfl
          _ ≤ 1 * ε := by
              refine mul_le_mul_of_nonneg_right ?_ hε.le
              have hle1 : ((μ : Measure (PointConfig d.toNat ℓ)) (sliceSet d.toNat ℓ k)).toReal ≤
                  ((μ : Measure (PointConfig d.toNat ℓ)) Set.univ).toReal :=
                ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
              simpa [measure_univ] using hle1
          _ = ε := one_mul ε
      have h1e := herr μ₁
      have h2e := herr μ₂
      rw [hP_eq] at h1e
      have htri := abs_sub_le
        (∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ₁ : Measure (PointConfig d.toNat ℓ)))
        (∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μ₂ : Measure (PointConfig d.toNat ℓ)))
        (∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ₂ : Measure (PointConfig d.toNat ℓ)))
      rw [abs_sub_comm (∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μ₂ : Measure (PointConfig d.toNat ℓ)))] at htri
      linarith [h1e, h2e, htri, hε]
    by_contra hne
    have hpos : 0 < |∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) -
        ∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ₂ : Measure (PointConfig d.toNat ℓ))| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    have hlt := hdiff_lt
      (|∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) -
        ∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ₂ : Measure (PointConfig d.toNat ℓ))| / 3) (by linarith)
    linarith
  have hall : ∀ F : PointConfig d.toNat ℓ →ᵇ ℝ,
      ∫ ξ, F ξ ∂(μ₁ : Measure (PointConfig d.toNat ℓ)) =
      ∫ ξ, F ξ ∂(μ₂ : Measure (PointConfig d.toNat ℓ)) := by
    intro F
    have ht1 := (integral_eq_tsum_sliceSet (μ₁ : Measure (PointConfig d.toNat ℓ)) (fun ξ => F ξ)
      F.continuous.aestronglyMeasurable (norm_nonneg F)
      (fun ξ => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm ξ)).2.2
    have ht2 := (integral_eq_tsum_sliceSet (μ₂ : Measure (PointConfig d.toNat ℓ)) (fun ξ => F ξ)
      F.continuous.aestronglyMeasurable (norm_nonneg F)
      (fun ξ => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm ξ)).2.2
    rw [ht1, ht2]
    congr 1
    funext k
    exact hslice_all k F
  exact ProbabilityMeasure.toMeasure_injective
    (pointConfig_measure_eq_of_forall_integral_eq hℓ.le hall)

/-! ### Existence of the determinantal point process via Slater states and Prokhorov compactness -/

private lemma t2Space_pointConfig (d : ℕ) (ℓ : ℝ) : T2Space (PointConfig d ℓ) := by
  refine ⟨fun ξ₁ ξ₂ hne => ?_⟩
  rcases ξ₁ with ⟨k₁, q₁⟩
  rcases ξ₂ with ⟨k₂, q₂⟩
  by_cases hk : k₁ = k₂
  · subst hk
    haveI : T2Space (Quotient (symSetoid (Cube d ℓ) k₁)) := t2Space_symCube d k₁ ℓ
    have hqne : q₁ ≠ q₂ := fun h => hne (by rw [h])
    obtain ⟨U, V, hUo, hVo, hq₁U, hq₂V, hdisj⟩ := t2_separation hqne
    let mkSlice : (k : ℕ) → Quotient (symSetoid (Cube d ℓ) k) → PointConfig d ℓ :=
      fun k q => ⟨k, q⟩
    refine ⟨mkSlice k₁ '' U, mkSlice k₁ '' V, ?_, ?_, ⟨q₁, hq₁U, rfl⟩, ⟨q₂, hq₂V, rfl⟩, ?_⟩
    · rw [isOpen_sigma_iff]
      intro k
      change IsOpen (mkSlice k ⁻¹' (mkSlice k₁ '' U))
      by_cases hkk : k = k₁
      · subst hkk
        have hpre : mkSlice k ⁻¹' (mkSlice k '' U) = U :=
          Set.preimage_image_eq U (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
        rw [hpre]
        exact hUo
      · have hpre : mkSlice k ⁻¹' (mkSlice k₁ '' U) = ∅ := by
          ext q
          simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
          rintro ⟨q', _, h⟩
          exact hkk (congrArg Sigma.fst h).symm
        rw [hpre]
        exact isOpen_empty
    · rw [isOpen_sigma_iff]
      intro k
      change IsOpen (mkSlice k ⁻¹' (mkSlice k₁ '' V))
      by_cases hkk : k = k₁
      · subst hkk
        have hpre : mkSlice k ⁻¹' (mkSlice k '' V) = V :=
          Set.preimage_image_eq V (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
        rw [hpre]
        exact hVo
      · have hpre : mkSlice k ⁻¹' (mkSlice k₁ '' V) = ∅ := by
          ext q
          simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
          rintro ⟨q', _, h⟩
          exact hkk (congrArg Sigma.fst h).symm
        rw [hpre]
        exact isOpen_empty
    · rw [Set.disjoint_left]
      rintro _ ⟨q, hqU, rfl⟩ ⟨q', hq'V, heq⟩
      have hqq' : q' = q := eq_of_heq (Sigma.mk.inj heq).2
      subst hqq'
      exact Set.disjoint_left.mp hdisj hqU hq'V
  · refine ⟨sliceSet d ℓ k₁, sliceSet d ℓ k₂,
      (isClopen_sliceSet d ℓ k₁).2, (isClopen_sliceSet d ℓ k₂).2, rfl, rfl, ?_⟩
    rw [Set.disjoint_left]
    intro ξ h1 h2
    exact hk (h1.symm.trans h2)

private lemma rotCre_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) (g : ι → ℂ) :
    rotCre (c • g) = c • rotCre g := by
  unfold rotCre
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.smul_apply, smul_eq_mul, smul_smul]

private lemma rotCre_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (g : α → ι → ℂ) :
    rotCre (∑ a ∈ s, g a) = ∑ a ∈ s, rotCre (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold rotCre
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, rotCre_add, ih]

private lemma rotAnn_add {ι : Type*} [Fintype ι] [DecidableEq ι] (g h : ι → ℂ) :
    rotAnn (g + h) = rotAnn g + rotAnn h := by
  unfold rotAnn
  simp [star_add, add_smul, Finset.sum_add_distrib]

private lemma euc_single_apply {α : Type*} [Fintype α] [DecidableEq α]
    (i j : α) (c : ℂ) :
    (EuclideanSpace.single i c : EuclideanSpace ℂ α) j = if j = i then c else 0 := by
  change (Pi.single i c : α → ℂ) j = if j = i then c else 0
  simp [Pi.single_apply]

private lemma rotCre_sq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℂ) :
    rotCre g * rotCre g = 0 :=
  rotCre_mul_self_aux g

private lemma rotCre_mul_creProd_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {r : ℕ} (e : Fin r → (ι → ℂ)) (a : Fin r), rotCre (e a) * creProd e = 0
  | 0, _, a => Fin.elim0 a
  | _ + 1, e, a => by
    refine Fin.cases ?_ ?_ a
    · change rotCre (e 0) * (rotCre (e 0) * creProd (e ∘ Fin.succ)) = 0
      rw [← mul_assoc, rotCre_sq_zero, zero_mul]
    · intro b
      change rotCre (e b.succ) * (rotCre (e 0) * creProd (e ∘ Fin.succ)) = 0
      have hac : rotCre (e b.succ) * rotCre (e 0) = -(rotCre (e 0) * rotCre (e b.succ)) :=
        eq_neg_of_add_eq_zero_left (rotCre_anticomm (e b.succ) (e 0))
      rw [← mul_assoc, hac, neg_mul, mul_assoc]
      change -(rotCre (e 0) * (rotCre ((e ∘ Fin.succ) b) * creProd (e ∘ Fin.succ))) = 0
      rw [rotCre_mul_creProd_eq_zero (e ∘ Fin.succ) b, mul_zero, neg_zero]

private def fockVac (ι : Type*) [Fintype ι] [DecidableEq ι] : Fock ι :=
  EuclideanSpace.single (∅ : Finset ι) (1 : ℂ)

private lemma annihilate_fockVac {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    annihilate i (fockVac ι) = 0 := by
  ext S
  rw [annihilate_apply]
  by_cases h : i ∈ S
  · simp [h]
  · simp only [h, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
    have hne : insert i S ≠ (∅ : Finset ι) := Finset.insert_ne_empty i S
    have hv : fockVac ι (insert i S) = 0 := by
      change (EuclideanSpace.single (∅ : Finset ι) (1 : ℂ) : Fock ι) (insert i S) = 0
      simp [euc_single_apply, hne]
    rw [hv, mul_zero]

private lemma rotAnn_fockVac {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℂ) :
    rotAnn g (fockVac ι) = 0 := by
  unfold rotAnn
  simp [annihilate_fockVac]

private lemma inner_fockVac_self {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ⟪fockVac ι, fockVac ι⟫_ℂ = 1 := by
  rw [PiLp.inner_apply, Finset.sum_eq_single (∅ : Finset ι)]
  · simp [fockVac, euc_single_apply]
  · intro S _ hne
    simp [fockVac, euc_single_apply, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma inner_creProd_fockVac_self {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {r : ℕ} (e : Fin r → (ι → ℂ)),
      (∀ a b, star (e a) ⬝ᵥ e b = if a = b then 1 else 0) →
      ⟪creProd e (fockVac ι), creProd e (fockVac ι)⟫_ℂ = 1
  | 0, _, _ => by simpa [creProd] using (inner_fockVac_self (ι := ι))
  | r + 1, e, horth => by
    set e' : Fin r → (ι → ℂ) := e ∘ Fin.succ
    set χ : Fock ι := creProd e' (fockVac ι)
    change ⟪rotCre (e 0) χ, rotCre (e 0) χ⟫_ℂ = 1
    rw [← LinearMap.adjoint_inner_right, adjoint_rotCre]
    have hprod : rotAnn (e 0) (rotCre (e 0) χ) = (rotAnn (e 0) * rotCre (e 0)) χ := rfl
    rw [hprod]
    have hac : rotAnn (e 0) * rotCre (e 0) =
        (1 : Module.End ℂ (Fock ι)) - rotCre (e 0) * rotAnn (e 0) := by
      have h1 := eq_sub_of_add_eq (rotAnn_rotCre_anticomm (e 0) (e 0))
      simpa [horth 0 0] using h1
    rw [hac, LinearMap.sub_apply, Module.End.one_apply]
    have hkill : (rotCre (e 0) * rotAnn (e 0)) χ = 0 := by
      change rotCre (e 0) ((rotAnn (e 0) * creProd e') (fockVac ι)) = 0
      rw [rotAnn_mul_creProd_of_orth (e 0) e' (fun a => by
        simpa [e', (Fin.succ_ne_zero a).symm] using horth 0 a.succ)]
      simp [Module.End.mul_apply, rotAnn_fockVac]
    rw [hkill, sub_zero]
    exact inner_creProd_fockVac_self e' (fun a b => by
      simpa [e', Fin.succ_inj] using horth a.succ b.succ)

private def rankOneOp {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : Fock ι) :
    Module.End ℂ (Fock ι) where
  toFun v := ⟪ψ, v⟫_ℂ • ψ
  map_add' v w := by simp [inner_add_right, add_smul]
  map_smul' c v := by simp [inner_smul_right, smul_smul]

private lemma rankOneOp_isPositive {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : Fock ι) :
    (rankOneOp ψ).IsPositive := by
  refine ⟨?_, ?_⟩
  · intro v w
    change ⟪⟪ψ, v⟫_ℂ • ψ, w⟫_ℂ = ⟪v, ⟪ψ, w⟫_ℂ • ψ⟫_ℂ
    rw [inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  · intro v
    change 0 ≤ (⟪⟪ψ, v⟫_ℂ • ψ, v⟫_ℂ).re
    rw [inner_smul_left]
    have hsq : star ⟪ψ, v⟫_ℂ * ⟪ψ, v⟫_ℂ = ((‖⟪ψ, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [show (starRingEnd ℂ) ⟪ψ, v⟫_ℂ = star ⟪ψ, v⟫_ℂ from rfl, hsq, Complex.ofReal_re]
    exact sq_nonneg _

private lemma trace_mul_rankOneOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Module.End ℂ (Fock ι)) (ψ : Fock ι) :
    LinearMap.trace ℂ (Fock ι) (A * rankOneOp ψ) = ⟪ψ, A ψ⟫_ℂ := by
  let e : Fock ι ≃ₗ[ℂ] (Finset ι → ℂ) :=
    { toFun := fun χ S => χ S
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => WithLp.toLp 2 f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let b : Module.Basis (Finset ι) ℂ (Fock ι) := (Pi.basisFun ℂ (Finset ι)).map e.symm
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  change ∑ S : Finset ι, LinearMap.toMatrix b b (A * rankOneOp ψ) S S = ⟪ψ, A ψ⟫_ℂ
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [LinearMap.toMatrix_apply]
  have hrepr : b.repr ((A * rankOneOp ψ) (b S)) S = ((A * rankOneOp ψ) (b S)) S := by
    simp [b, e, Pi.basisFun_repr]
    rfl
  rw [hrepr]
  have happ : (A * rankOneOp ψ) (b S) = ⟪ψ, b S⟫_ℂ • A ψ := by
    change A (⟪ψ, b S⟫_ℂ • ψ) = _
    rw [map_smul]
  rw [happ, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hin : ⟪ψ, b S⟫_ℂ = starRingEnd ℂ (ψ S) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single S]
    · simp [b, e, Pi.basisFun_apply, RCLike.inner_apply]
    · intro T _ hne
      simp [b, e, Pi.basisFun_apply, RCLike.inner_apply, hne]
    · intro h
      exact absurd (Finset.mem_univ S) h
  rw [hin, RCLike.inner_apply, mul_comm]

private lemma slater_state_exists {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (e : Fin r → (ι → ℂ))
    (horth : ∀ a b, star (e a) ⬝ᵥ e b = if a = b then 1 else 0) :
    let P : Matrix ι ι ℂ := Matrix.of fun x y => ∑ a : Fin r, e a x * star (e a y)
    ∃ ρ : Module.End ℂ (Fock ι),
      ρ.IsPositive ∧ LinearMap.trace ℂ (Fock ι) ρ = 1 ∧
      (∀ i j : ι, P i j = LinearMap.trace ℂ (Fock ι) (create j * annihilate i * ρ)) ∧
      P * P = P := by
  intro P
  set ψ : Fock ι := creProd e (fockVac ι)
  set ρ : Module.End ℂ (Fock ι) := rankOneOp ψ
  have hψ1 : ⟪ψ, ψ⟫_ℂ = 1 := inner_creProd_fockVac_self e horth
  have hPh : Pᴴ = P := by
    ext x y
    simp only [Matrix.conjTranspose_apply, P, Matrix.of_apply, star_sum, star_mul, star_star]
  have hPp : P * P = P := by
    ext x z
    simp only [Matrix.mul_apply, P, Matrix.of_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinner : ∑ y : ι, ∑ b : Fin r, e a x * star (e a y) * (e b y * star (e b z)) =
        ∑ b : Fin r, (e a x * star (e b z)) * (star (e a) ⬝ᵥ e b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hinner]
    simp_rw [horth]
    simp
  have hP_mulVec : ∀ g : ι → ℂ, P *ᵥ g = ∑ a : Fin r, (star (e a) ⬝ᵥ g) • e a := by
    intro g
    ext x
    simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      Pi.star_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun y _ => by ring
  have hP_eig : ∀ b : Fin r, P *ᵥ e b = e b := by
    intro b
    rw [hP_mulVec, Finset.sum_eq_single b]
    · rw [horth b b, ite_eq_left rfl, one_smul]
    · intro a _ hab
      rw [horth a b, ite_eq_right hab, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ b) h
  have hCreP : ∀ g : ι → ℂ, rotCre (P *ᵥ g) ψ = 0 := by
    intro g
    change (rotCre (P *ᵥ g) * creProd e) (fockVac ι) = 0
    rw [hP_mulVec g, rotCre_sum, Finset.sum_mul]
    have h0 : ∑ a : Fin r, rotCre ((star (e a) ⬝ᵥ g) • e a) * creProd e = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [rotCre_smul, Algebra.smul_mul_assoc, rotCre_mul_creProd_eq_zero e a, smul_zero]
    rw [h0, LinearMap.zero_apply]
  have hAnnPerp : ∀ g : ι → ℂ, rotAnn ((1 - P) *ᵥ g) ψ = 0 := by
    intro g
    set v : ι → ℂ := (1 - P) *ᵥ g
    have horth' : ∀ a : Fin r, star v ⬝ᵥ e a = 0 := by
      intro a
      have h1 : star v ⬝ᵥ e a = star g ⬝ᵥ ((1 - P)ᴴ *ᵥ e a) := by
        simp only [v, dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
          star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
      rw [h1, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh, Matrix.sub_mulVec,
        Matrix.one_mulVec, hP_eig a, sub_self, dotProduct_zero]
    have hact : rotAnn v (creProd e (fockVac ι)) = (rotAnn v * creProd e) (fockVac ι) := rfl
    change rotAnn v (creProd e (fockVac ι)) = 0
    rw [hact, rotAnn_mul_creProd_of_orth v e horth']
    simp [Module.End.mul_apply, rotAnn_fockVac]
  refine ⟨ρ, rankOneOp_isPositive ψ, ?_, ?_, hPp⟩
  · have htr1 : LinearMap.trace ℂ (Fock ι) ρ = LinearMap.trace ℂ (Fock ι) (1 * rankOneOp ψ) := by
      rw [one_mul]
    rw [htr1, trace_mul_rankOneOp, Module.End.one_apply, hψ1]
  · intro i j
    rw [trace_mul_rankOneOp]
    have hi_split : Pi.single i (1 : ℂ) = P *ᵥ Pi.single i (1 : ℂ) + (1 - P) *ᵥ Pi.single i (1 : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]
    have hj_split : Pi.single j (1 : ℂ) = P *ᵥ Pi.single j (1 : ℂ) + (1 - P) *ᵥ Pi.single j (1 : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]
    set ui : ι → ℂ := P *ᵥ Pi.single i (1 : ℂ)
    set uj : ι → ℂ := P *ᵥ Pi.single j (1 : ℂ)
    have hanni : annihilate i ψ = rotAnn ui ψ := by
      rw [← rotAnn_single, hi_split, rotAnn_add, LinearMap.add_apply, hAnnPerp, add_zero]
    have hannj : annihilate j ψ = rotAnn uj ψ := by
      rw [← rotAnn_single, hj_split, rotAnn_add, LinearMap.add_apply, hAnnPerp, add_zero]
    have hstep : ⟪ψ, (create j * annihilate i) ψ⟫_ℂ = star ui ⬝ᵥ uj := by
      change ⟪ψ, create j (annihilate i ψ)⟫_ℂ = _
      rw [create, LinearMap.adjoint_inner_right, hanni, hannj, ← adjoint_rotCre uj,
        LinearMap.adjoint_inner_left]
      have hprod : rotCre uj (rotAnn ui ψ) = (rotCre uj * rotAnn ui) ψ := rfl
      rw [hprod]
      have hac : rotCre uj * rotAnn ui =
          (star ui ⬝ᵥ uj) • (1 : Module.End ℂ (Fock ι)) - rotAnn ui * rotCre uj :=
        eq_sub_of_add_eq (rotCre_rotAnn_anticomm ui uj)
      rw [hac, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        Module.End.mul_apply, hCreP, map_zero, sub_zero, inner_smul_right, hψ1, mul_one]
    rw [hstep]
    have hPi : ∀ k : ι, P *ᵥ Pi.single k (1 : ℂ) = fun x => P x k := fun k => by
      ext x
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    change P i j = star (P *ᵥ Pi.single i (1 : ℂ)) ⬝ᵥ (P *ᵥ Pi.single j (1 : ℂ))
    rw [hPi i, hPi j]
    change P i j = ∑ x : ι, star (P x i) * P x j
    have hconj : ∀ x : ι, star (P x i) = P i x := fun x => by
      have := congrFun (congrFun hPh i) x
      simpa [Matrix.conjTranspose_apply] using this
    simp_rw [hconj]
    have hmul := congrFun (congrFun hPp i) j
    simpa [Matrix.mul_apply] using hmul.symm

private lemma numOp_apply_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (S : Finset ι) :
    (create i * annihilate i) (EuclideanSpace.single S (1 : ℂ)) =
      if i ∈ S then EuclideanSpace.single S (1 : ℂ) else 0 := by
  ext T
  change create i (annihilate i (EuclideanSpace.single S (1 : ℂ))) T = _
  rw [create_apply]
  by_cases hT : i ∈ T
  · simp only [hT, ↓reduceIte]
    rw [annihilate_apply]
    have hne : i ∉ T.erase i := by simp
    simp only [hne, ↓reduceIte, Finset.insert_erase hT]
    rw [← mul_assoc]
    have hsq : (jwSign i (T.erase i) : ℂ) * (jwSign i (T.erase i) : ℂ) = 1 := by
      exact_mod_cast jwSign_sq i (T.erase i)
    rw [hsq, one_mul]
    by_cases hS : i ∈ S
    · simp [hS]
    · have hTS : T ≠ S := fun h => hS (h ▸ hT)
      simp [hS, euc_single_apply, hTS]
  · simp only [hT, ↓reduceIte]
    by_cases hS : i ∈ S
    · have hTS : T ≠ S := fun h => hT (h.symm ▸ hS)
      simp [hS, euc_single_apply, hTS]
    · simp [hS]

private lemma prod_numOp_apply_single {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {n : ℕ} (x : Fin n → ι) (S : Finset ι),
      (((List.finRange n).map fun a => create (x a) * annihilate (x a)).prod)
        (EuclideanSpace.single S (1 : ℂ)) =
        if (∀ a : Fin n, x a ∈ S) then EuclideanSpace.single S (1 : ℂ) else 0
  | 0, _, S => by simp
  | n + 1, x, S => by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, Module.End.mul_apply]
    have ih := prod_numOp_apply_single (x ∘ Fin.succ) S
    rw [show ((fun a => create (x a) * annihilate (x a)) ∘ Fin.succ) =
        (fun a => create ((x ∘ Fin.succ) a) * annihilate ((x ∘ Fin.succ) a)) from rfl, ih]
    by_cases htail : ∀ a : Fin n, (x ∘ Fin.succ) a ∈ S
    · rw [ite_eq_left htail, numOp_apply_single]
      by_cases h0 : x 0 ∈ S
      · rw [ite_eq_left h0, ite_eq_left (Fin.forall_fin_succ.mpr ⟨h0, htail⟩)]
      · rw [ite_eq_right h0, ite_eq_right (fun hall => h0 (hall 0))]
    · rw [ite_eq_right htail, map_zero, ite_eq_right (fun hall => htail fun a => hall a.succ)]

private lemma trace_prod_numOp_eq_sum_basisProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Module.End ℂ (Fock ι)} (hpos : ρ.IsPositive)
    {n : ℕ} (x : Fin n → ι) :
    LinearMap.trace ℂ (Fock ι)
        (((List.finRange n).map fun a => create (x a) * annihilate (x a)).prod * ρ) =
      ∑ S : Finset ι, if (∀ a : Fin n, x a ∈ S) then (basisProb ρ S : ℂ) else 0 := by
  let A : Module.End ℂ (Fock ι) :=
    ((List.finRange n).map fun a => create (x a) * annihilate (x a)).prod
  change LinearMap.trace ℂ (Fock ι) (A * ρ) = _
  rw [LinearMap.trace_mul_comm]
  let e : Fock ι ≃ₗ[ℂ] (Finset ι → ℂ) :=
    { toFun := fun ψ S => ψ S
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => WithLp.toLp 2 f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let b : Module.Basis (Finset ι) ℂ (Fock ι) := (Pi.basisFun ℂ (Finset ι)).map e.symm
  have hb_eq : ∀ S : Finset ι, b S = EuclideanSpace.single S (1 : ℂ) := fun S => by
    ext T
    simp [b, e, Pi.basisFun_apply, euc_single_apply]
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  change ∑ S : Finset ι, LinearMap.toMatrix b b (ρ * A) S S = _
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [LinearMap.toMatrix_apply]
  have hrepr : b.repr ((ρ * A) (b S)) S = ((ρ * A) (b S)) S := by
    simp [b, e, Pi.basisFun_repr]
    rfl
  rw [hrepr, Module.End.mul_apply, hb_eq S, prod_numOp_apply_single x S]
  by_cases hS : ∀ a : Fin n, x a ∈ S
  · rw [ite_eq_left hS, ite_eq_left hS]
    have hdiag : (ρ (EuclideanSpace.single S (1 : ℂ))) S =
        ⟪EuclideanSpace.single S (1 : ℂ), ρ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single S]
      · simp [euc_single_apply]
      · intro T _ hne
        simp [euc_single_apply, hne]
      · intro h
        exact absurd (Finset.mem_univ S) h
    rw [hdiag]
    apply Complex.ext
    · rfl
    · simp only [Complex.ofReal_im]
      set v : Fock ι := EuclideanSpace.single S (1 : ℂ)
      have hs : starRingEnd ℂ ⟪v, ρ v⟫_ℂ = ⟪v, ρ v⟫_ℂ := by
        rw [inner_conj_symm, hpos.isSymmetric v v]
      have him := congrArg Complex.im hs
      simp only [Complex.conj_im] at him
      linarith
  · rw [if_neg hS, if_neg hS, map_zero]
    rfl

private lemma finset_sum_measure_univ' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) : (∑ i ∈ s, μ i) Set.univ = ∑ i ∈ s, μ i Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.add_apply, ih, Finset.sum_insert ha]

private lemma integral_finset_sum_dirac {α ι : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [T2Space α] [BorelSpace α] [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (c : ι → α)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : α → E) :
    Integrable f (∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (c i)) ∧
    ∫ x, f x ∂(∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (c i)) =
      ∑ i : ι, w i • f (c i) := by
  have hsingle : ∀ a : α, Integrable f (Measure.dirac a) ∧ ∫ x, f x ∂(Measure.dirac a) = f a := by
    intro a
    have hae : f =ᵐ[Measure.dirac a] fun _ => f a := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (t := ({a} : Set α)ᶜ) (fun x hx => ?_) ?_
      · intro hxa
        exact hx (congrArg f hxa)
      · rw [Measure.dirac_apply' a (isClosed_singleton.measurableSet.compl)]
        simp
    have hint : Integrable f (Measure.dirac a) := (integrable_const (f a)).congr hae.symm
    have hval : ∫ x, f x ∂(Measure.dirac a) = f a := by
      rw [integral_congr_ae hae, integral_const]
      simp
    exact ⟨hint, hval⟩
  have hrec : ∀ s : Finset ι,
      Integrable f (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (c i)) ∧
      ∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (c i)) =
        ∑ i ∈ s, w i • f (c i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hterm_int : Integrable f (ENNReal.ofReal (w a) • Measure.dirac (c a)) :=
        (hsingle (c a)).1.smul_measure ENNReal.ofReal_ne_top
      have hterm_val : ∫ x, f x ∂(ENNReal.ofReal (w a) • Measure.dirac (c a)) = w a • f (c a) := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal (hw a), (hsingle (c a)).2]
      exact ⟨hterm_int.add_measure ih.1, by rw [integral_add_measure hterm_int ih.1, hterm_val, ih.2]⟩
  exact hrec Finset.univ

private def gridM (N : ℕ) : ℕ := N + 1

private def gridK (N : ℕ) : ℕ := (N + 1) * (N + 1)

private def gridL (N : ℕ) : ℕ := 2 * gridK N + 1

private def gridStep (ℓ : ℝ) (N : ℕ) : ℝ := ℓ / (gridM N : ℝ)

private def momStep (ℓ : ℝ) (N : ℕ) : ℝ :=
  2 * Real.pi / ((gridL N : ℝ) * gridStep ℓ N)

private def shiftIdx (N : ℕ) (k : Fin (gridL N)) : ℤ := (k : ℤ) - (gridK N : ℤ)

private lemma gridM_le_gridL (N : ℕ) : gridM N ≤ gridL N := by
  unfold gridM gridL gridK
  have h : N + 1 ≤ (N + 1) * (N + 1) := Nat.le_mul_self (N + 1)
  omega

private def gridEmb (d : Dim) (N : ℕ) :
    (Fin d.toNat → Fin (gridM N)) ↪ (Fin d.toNat → Fin (gridL N)) where
  toFun u j := ⟨(u j).1, lt_of_lt_of_le (u j).2 (gridM_le_gridL N)⟩
  inj' u v huv := funext fun j => Fin.ext (by simpa using congrArg Fin.val (congrFun huv j))

private def gridPos (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ) (N : ℕ)
    (u : Fin d.toNat → Fin (gridM N)) : Cube d.toNat ℓ :=
  ⟨fun j => -(ℓ / 2) + (((u j : ℕ) : ℝ) + 1 / 2) * gridStep ℓ N, fun j => by
    have hM_pos : (0 : ℝ) < (gridM N : ℝ) := by unfold gridM; positivity
    have hu0 : (0 : ℝ) ≤ ((u j : ℕ) : ℝ) := Nat.cast_nonneg _
    have hu1 : ((u j : ℕ) : ℝ) + 1 ≤ (gridM N : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (u j).2
    have hh_pos : 0 < gridStep ℓ N := div_pos hℓ hM_pos
    have hmul : (gridM N : ℝ) * gridStep ℓ N = ℓ := by
      unfold gridStep; field_simp [hM_pos.ne']
    rw [abs_le]
    constructor <;> nlinarith⟩

private def modeMom (d : Dim) (ℓ : ℝ) (N : ℕ)
    (k : Fin d.toNat → Fin (gridL N)) : Mom d.toNat :=
  WithLp.toLp 2 fun j => (shiftIdx N (k j) : ℝ) * momStep ℓ N

private def fermiModes (d : Dim) (m ℓ : ℝ) (N : ℕ) :
    Finset (Fin d.toNat → Fin (gridL N)) :=
  Finset.univ.filter fun k => ‖modeMom d ℓ N k‖ ^ 2 < m

private def fourierVec (d : Dim) (N : ℕ) (k : Fin d.toNat → Fin (gridL N)) :
    (Fin d.toNat → Fin (gridL N)) → ℂ :=
  fun x =>
    ((Real.sqrt (((gridL N : ℝ) ^ d.toNat)⁻¹) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((2 * Real.pi / (gridL N : ℝ)) *
        ∑ j : Fin d.toNat, (shiftIdx N (k j) : ℝ) * ((x j : ℕ) : ℝ) : ℝ) : ℂ))

private lemma fourierVec_orthonormal (d : Dim) (N : ℕ)
    (k₁ k₂ : Fin d.toNat → Fin (gridL N)) :
    star (fourierVec d N k₁) ⬝ᵥ fourierVec d N k₂ = if k₁ = k₂ then 1 else 0 := by
  have hL_pos : (0 : ℝ) < (gridL N : ℝ) := by unfold gridL; positivity
  have hLd_pos : (0 : ℝ) < (gridL N : ℝ) ^ d.toNat := pow_pos hL_pos _
  have hsq : ((Real.sqrt (((gridL N : ℝ) ^ d.toNat)⁻¹) : ℝ) : ℂ) *
      ((Real.sqrt (((gridL N : ℝ) ^ d.toNat)⁻¹) : ℝ) : ℂ) =
      ((((gridL N : ℝ) ^ d.toNat)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  have hdot : star (fourierVec d N k₁) ⬝ᵥ fourierVec d N k₂ =
      ((((gridL N : ℝ) ^ d.toNat)⁻¹ : ℝ) : ℂ) *
        ∏ j : Fin d.toNat, ∑ x : Fin (gridL N),
          (Complex.exp (Complex.I * (((2 * Real.pi / (gridL N : ℝ)) *
            (((k₂ j : ℤ) - (k₁ j : ℤ) : ℤ) : ℝ) : ℝ) : ℂ))) ^ (x : ℕ) := by
    rw [Fintype.prod_sum]
    simp only [dotProduct, Pi.star_apply, fourierVec, star_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm (star (Complex.exp _))]
    change starRingEnd ℂ (((Real.sqrt (((gridL N : ℝ) ^ d.toNat)⁻¹) : ℝ) : ℂ)) *
        starRingEnd ℂ (Complex.exp _) *
        (((Real.sqrt (((gridL N : ℝ) ^ d.toNat)⁻¹) : ℝ) : ℂ) * Complex.exp _) = _
    rw [Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [mul_mul_mul_comm, hsq, ← Complex.exp_add]
    congr 1
    have hdiff : ∀ j : Fin d.toNat,
        (shiftIdx N (k₂ j) : ℝ) - (shiftIdx N (k₁ j) : ℝ) = (((k₂ j : ℤ) - (k₁ j : ℤ) : ℤ) : ℝ) := by
      intro j
      unfold shiftIdx
      push_cast
      ring
    have hpow : ∀ j : Fin d.toNat,
        (Complex.exp (Complex.I * (((2 * Real.pi / (gridL N : ℝ)) *
          (((k₂ j : ℤ) - (k₁ j : ℤ) : ℤ) : ℝ) : ℝ) : ℂ))) ^ (x j : ℕ) =
        Complex.exp (Complex.I * (((2 * Real.pi / (gridL N : ℝ)) *
          ((((k₂ j : ℤ) - (k₁ j : ℤ) : ℤ) : ℝ) * ((x j : ℕ) : ℝ)) : ℝ) : ℂ)) := by
      intro j
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [hpow, ← Complex.exp_sum]
    congr 1
    have harg : -Complex.I * (((∑ i : Fin d.toNat, 2 * Real.pi / (gridL N : ℝ) *
          ((shiftIdx N (k₁ i) : ℝ) * ((x i : ℕ) : ℝ)) : ℝ) : ℂ)) +
        Complex.I * (((∑ i : Fin d.toNat, 2 * Real.pi / (gridL N : ℝ) *
          ((shiftIdx N (k₂ i) : ℝ) * ((x i : ℕ) : ℝ)) : ℝ) : ℂ)) =
        ∑ i : Fin d.toNat, Complex.I * (((2 * Real.pi / (gridL N : ℝ)) *
          ((((k₂ i : ℤ) - (k₁ i : ℤ) : ℤ) : ℝ) * ((x i : ℕ) : ℝ)) : ℝ) : ℂ) := by
      have hreal : (∑ i : Fin d.toNat, 2 * Real.pi / (gridL N : ℝ) *
            ((shiftIdx N (k₂ i) : ℝ) * ((x i : ℕ) : ℝ))) -
          (∑ i : Fin d.toNat, 2 * Real.pi / (gridL N : ℝ) *
            ((shiftIdx N (k₁ i) : ℝ) * ((x i : ℕ) : ℝ))) =
          ∑ i : Fin d.toNat, (2 * Real.pi / (gridL N : ℝ)) *
            ((((k₂ i : ℤ) - (k₁ i : ℤ) : ℤ) : ℝ) * ((x i : ℕ) : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_sub, ← sub_mul, hdiff j]
      conv_rhs => rw [← Finset.mul_sum, ← Complex.ofReal_sum]
      rw [← hreal, Complex.ofReal_sub]
      ring
    exact harg
  rw [hdot]
  have h1d : ∀ j : Fin d.toNat,
      (∑ x : Fin (gridL N),
        (Complex.exp (Complex.I * (((2 * Real.pi / (gridL N : ℝ)) *
          (((k₂ j : ℤ) - (k₁ j : ℤ) : ℤ) : ℝ) : ℝ) : ℂ))) ^ (x : ℕ)) =
      if k₁ j = k₂ j then (gridL N : ℂ) else 0 := by
    intro j
    set r : ℤ := (k₂ j : ℤ) - (k₁ j : ℤ)
    set ζ : ℂ := Complex.exp (Complex.I * (((2 * Real.pi / (gridL N : ℝ)) * (r : ℝ) : ℝ) : ℂ))
    by_cases hkj : k₁ j = k₂ j
    · rw [if_pos hkj]
      have hr0 : r = 0 := by simp [r, hkj]
      have hζ1 : ζ = 1 := by simp [ζ, hr0]
      simp [hζ1]
    · rw [if_neg hkj]
      have hr_ne : r ≠ 0 := by
        intro h0
        have hval : (k₁ j : ℕ) = (k₂ j : ℕ) := by omega
        exact hkj (Fin.ext hval)
      have hr_lt : |r| < (gridL N : ℤ) := by
        have h1 := (k₁ j).2
        have h2 := (k₂ j).2
        rw [abs_lt]
        dsimp only [r]
        omega
      have hζ_ne : ζ ≠ 1 := by
        intro h1
        rw [← Complex.exp_zero] at h1
        obtain ⟨z, hz⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
        have him := congrArg Complex.im hz
        simp [Complex.mul_im] at him
        have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have hreq : (r : ℝ) = (z : ℝ) * (gridL N : ℝ) := by
          have h2 : (2 * Real.pi) * ((r : ℝ) / (gridL N : ℝ)) = (2 * Real.pi) * (z : ℝ) := by
            have hmul : 2 * Real.pi / (gridL N : ℝ) * (r : ℝ) = (2 * Real.pi) * ((r : ℝ) / (gridL N : ℝ)) := by
              ring
            linarith
          have h3 : (r : ℝ) / (gridL N : ℝ) = (z : ℝ) := mul_left_cancel₀ hpi_ne h2
          exact (div_eq_iff hL_pos.ne').mp h3
        have hrz : r = z * (gridL N : ℤ) := by exact_mod_cast hreq
        by_cases hz0 : z = 0
        · subst hz0; simp at hrz; exact hr_ne hrz
        · have habs : (gridL N : ℤ) ≤ |r| := by
            rw [hrz, abs_mul, abs_of_nonneg (Nat.cast_nonneg (gridL N) : (0 : ℤ) ≤ (gridL N : ℤ))]
            have h1z : (1 : ℤ) ≤ |z| := Int.one_le_abs hz0
            nlinarith
          omega
      have hζL : ζ ^ (gridL N) = 1 := by
        dsimp only [ζ]
        rw [← Complex.exp_nat_mul, ← Complex.exp_zero, Complex.exp_eq_exp_iff_exists_int]
        refine ⟨r, ?_⟩
        have hL_ne : ((gridL N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hL_pos.ne'
        push_cast
        field_simp [hL_ne]
        ring
      rw [Fin.sum_univ_eq_sum_range (fun n => ζ ^ n) (gridL N), geom_sum_eq hζ_ne, hζL,
        sub_self, zero_div]
  simp_rw [h1d]
  by_cases heq : k₁ = k₂
  · subst heq
    simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcast : ((gridL N : ℂ) ^ d.toNat) = (((gridL N : ℝ) ^ d.toNat : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, ← Complex.ofReal_mul, inv_mul_cancel₀ hLd_pos.ne', Complex.ofReal_one]
  · rw [if_neg heq]
    have hex : ∃ j : Fin d.toNat, k₁ j ≠ k₂ j := by
      by_contra hall
      push_neg at hall
      exact heq (funext hall)
    rcases hex with ⟨j, hj⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), mul_zero]

private def discreteKernel (d : Dim) (m ℓ : ℝ) (N : ℕ) (z : Fin d.toNat → ℝ) : ℂ :=
  (((momStep ℓ N / (2 * Real.pi)) ^ d.toNat : ℝ) : ℂ) *
    ∑ k ∈ fermiModes d m ℓ N,
      Complex.exp (Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * z j : ℝ) : ℂ))

private lemma discreteProj_eq_discreteKernel (d : Dim) (m ℓ : ℝ) (hℓ : 0 < ℓ) (N : ℕ)
    (u v : Fin d.toNat → Fin (gridM N)) :
    (∑ k ∈ fermiModes d m ℓ N,
      fourierVec d N k (gridEmb d N u) * star (fourierVec d N k (gridEmb d N v))) =
    (((gridStep ℓ N) ^ d.toNat : ℝ) : ℂ) *
      discreteKernel d m ℓ N (fun j => (gridPos d ℓ hℓ N u).1 j - (gridPos d ℓ hℓ N v).1 j) := by
  have hM_pos : (0 : ℝ) < (gridM N : ℝ) := by unfold gridM; positivity
  have hL_pos : (0 : ℝ) < (gridL N : ℝ) := by unfold gridL; positivity
  have hh_pos : 0 < gridStep ℓ N := div_pos hℓ hM_pos
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hamp : ((gridL N : ℝ) ^ d.toNat)⁻¹ =
      (gridStep ℓ N) ^ d.toNat * (momStep ℓ N / (2 * Real.pi)) ^ d.toNat := by
    rw [← mul_pow, ← inv_pow]
    congr 1
    unfold momStep
    field_simp [hL_pos.ne', hh_pos.ne', hpi_ne]
  have hsq : ((Real.sqrt (((gridL N : ℝ) ^ d.toNat)⁻¹) : ℝ) : ℂ) *
      ((Real.sqrt (((gridL N : ℝ) ^ d.toNat)⁻¹) : ℝ) : ℂ) =
      ((((gridL N : ℝ) ^ d.toNat)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  unfold discreteKernel
  rw [← mul_assoc, ← Complex.ofReal_mul, ← hamp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold fourierVec
  change (((Real.sqrt (((gridL N : ℝ) ^ d.toNat)⁻¹) : ℝ) : ℂ) * Complex.exp _) *
      starRingEnd ℂ (((Real.sqrt (((gridL N : ℝ) ^ d.toNat)⁻¹) : ℝ) : ℂ) * Complex.exp _) = _
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hphase : (2 * Real.pi / (gridL N : ℝ)) *
      (∑ j : Fin d.toNat, (shiftIdx N (k j) : ℝ) * ((gridEmb d N u j : ℕ) : ℝ)) -
      (2 * Real.pi / (gridL N : ℝ)) *
      (∑ j : Fin d.toNat, (shiftIdx N (k j) : ℝ) * ((gridEmb d N v j : ℕ) : ℝ)) =
      ∑ j : Fin d.toNat, modeMom d ℓ N k j * ((gridPos d ℓ hℓ N u).1 j - (gridPos d ℓ hℓ N v).1 j) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (2 * Real.pi / (gridL N : ℝ)) *
        ((shiftIdx N (k j) : ℝ) * ((u j : ℕ) : ℝ) - (shiftIdx N (k j) : ℝ) * ((v j : ℕ) : ℝ)) =
      ((shiftIdx N (k j) : ℝ) * momStep ℓ N) *
        ((-(ℓ / 2) + (((u j : ℕ) : ℝ) + 1 / 2) * gridStep ℓ N) -
          (-(ℓ / 2) + (((v j : ℕ) : ℝ) + 1 / 2) * gridStep ℓ N))
    unfold momStep
    field_simp [hL_pos.ne', hh_pos.ne']
    ring
  rw [mul_mul_mul_comm, hsq, ← Complex.exp_add]
  congr 2
  rw [← hphase, Complex.ofReal_sub]
  ring

private lemma volume_momBox (d : Dim) (Δp : ℝ) (hΔp : 0 < Δp) (a : Fin d.toNat → ℤ) :
    volume {p : Mom d.toNat | ∀ j : Fin d.toNat,
      (a j : ℝ) * Δp ≤ p j ∧ p j < ((a j : ℝ) + 1) * Δp} =
    ENNReal.ofReal (Δp ^ d.toNat) := by
  have hpre :
      {p : Mom d.toNat | ∀ j : Fin d.toNat,
        (a j : ℝ) * Δp ≤ p j ∧ p j < ((a j : ℝ) + 1) * Δp} =
      (MeasurableEquiv.toLp 2 (Fin d.toNat → ℝ)).symm ⁻¹'
        Set.univ.pi (fun j : Fin d.toNat => Set.Ico ((a j : ℝ) * Δp) (((a j : ℝ) + 1) * Δp)) := by
    ext p
    simp [Set.mem_pi, Set.mem_Ico]
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d.toNat)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet]
  rw [MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Ico]
  have hsub : ∀ j : Fin d.toNat, ((a j : ℝ) + 1) * Δp - (a j : ℝ) * Δp = Δp := fun j => by ring
  simp_rw [hsub]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hΔp.le]

private def momFloor {d : ℕ} (Δp : ℝ) (p : Mom d) : Fin d → ℤ :=
  fun j => Int.floor (p j / Δp)

private def momSnap {d : ℕ} (Δp : ℝ) (p : Mom d) : Mom d :=
  WithLp.toLp 2 fun j => (momFloor Δp p j : ℝ) * Δp

private def discreteFermiIntegrand (d : Dim) (m ℓ : ℝ) (N : ℕ)
    (z : Fin d.toNat → ℝ) (p : Mom d.toNat) : ℂ :=
  if (∀ j : Fin d.toNat, |momFloor (momStep ℓ N) p j| ≤ (gridK N : ℤ)) ∧
      ‖momSnap (momStep ℓ N) p‖ ^ 2 < m then
    Complex.exp (Complex.I * ((∑ j : Fin d.toNat, momSnap (momStep ℓ N) p j * z j : ℝ) : ℂ))
  else 0

private lemma momStep_pos (ℓ : ℝ) (hℓ : 0 < ℓ) (N : ℕ) : 0 < momStep ℓ N := by
  unfold momStep gridStep gridM gridL
  positivity

private lemma momStep_le (ℓ : ℝ) (hℓ : 0 < ℓ) (N : ℕ) :
    momStep ℓ N ≤ 2 * Real.pi / ℓ := by
  unfold momStep gridStep
  have hM_pos : (0 : ℝ) < (gridM N : ℝ) := by unfold gridM; positivity
  have hL_pos : (0 : ℝ) < (gridL N : ℝ) := by unfold gridL; positivity
  have hML : (gridM N : ℝ) ≤ (gridL N : ℝ) := by exact_mod_cast gridM_le_gridL N
  have heq : 2 * Real.pi / ((gridL N : ℝ) * (ℓ / (gridM N : ℝ))) =
      (2 * Real.pi / ℓ) * ((gridM N : ℝ) / (gridL N : ℝ)) := by
    field_simp [hM_pos.ne', hL_pos.ne', hℓ.ne']
  rw [heq]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one hL_pos).mpr hML)

private lemma mom_norm_sq {d : ℕ} (p : Mom d) : ‖p‖ ^ 2 = ∑ j : Fin d, (p j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [RCLike.inner_apply, sq]

private lemma discreteKernel_eq_integral (d : Dim) (m ℓ : ℝ) (hℓ : 0 < ℓ) (N : ℕ)
    (z : Fin d.toNat → ℝ) :
    Integrable (discreteFermiIntegrand d m ℓ N z) (HubbardPlane.momMeasure d.toNat) ∧
    ∫ p : Mom d.toNat, discreteFermiIntegrand d m ℓ N z p ∂(HubbardPlane.momMeasure d.toNat) =
      discreteKernel d m ℓ N z := by
  set Δp : ℝ := momStep ℓ N
  have hΔp : 0 < Δp := momStep_pos ℓ hℓ N
  let Q : (Fin d.toNat → Fin (gridL N)) → Set (Mom d.toNat) := fun k =>
    {p : Mom d.toNat | ∀ j : Fin d.toNat,
      (shiftIdx N (k j) : ℝ) * Δp ≤ p j ∧ p j < ((shiftIdx N (k j) : ℝ) + 1) * Δp}
  have hQ_iff : ∀ (k : Fin d.toNat → Fin (gridL N)) (p : Mom d.toNat),
      p ∈ Q k ↔ ∀ j : Fin d.toNat, momFloor Δp p j = shiftIdx N (k j) := by
    intro k p
    constructor
    · intro hp j
      have h1 := hp j
      unfold momFloor
      rw [Int.floor_eq_iff]
      exact ⟨(le_div_iff₀ hΔp).mpr h1.1, (div_lt_iff₀ hΔp).mpr h1.2⟩
    · intro hp j
      have h1 := Int.floor_eq_iff.mp (hp j)
      exact ⟨(le_div_iff₀ hΔp).mp h1.1, (div_lt_iff₀ hΔp).mp h1.2⟩
  have hQ_meas : ∀ k, MeasurableSet (Q k) := by
    intro k
    have heq : Q k = ⋂ j : Fin d.toNat, (fun p : Mom d.toNat => p j) ⁻¹'
        Set.Ico ((shiftIdx N (k j) : ℝ) * Δp) (((shiftIdx N (k j) : ℝ) + 1) * Δp) := by
      ext p
      simp [Q]
    rw [heq]
    exact MeasurableSet.iInter fun j =>
      measurableSet_Ico.preimage (mom_coord_continuous d.toNat j).measurable
  have hQ_vol : ∀ k, HubbardPlane.momMeasure d.toNat (Q k) =
      ENNReal.ofReal ((Δp / (2 * Real.pi)) ^ d.toNat) := by
    intro k
    unfold HubbardPlane.momMeasure
    rw [Measure.smul_apply, smul_eq_mul, volume_momBox d Δp hΔp (fun j => shiftIdx N (k j)),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_pow, inv_mul_eq_div]
  have hdecomp : ∀ p : Mom d.toNat,
      discreteFermiIntegrand d m ℓ N z p =
      ∑ k ∈ fermiModes d m ℓ N,
        (Q k).indicator (fun _ =>
          Complex.exp (Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * z j : ℝ) : ℂ))) p := by
    intro p
    by_cases hex : ∃ k ∈ fermiModes d m ℓ N, p ∈ Q k
    · rcases hex with ⟨k, hk, hp⟩
      have hfl : ∀ j, momFloor Δp p j = shiftIdx N (k j) := (hQ_iff k p).mp hp
      have hsnap : momSnap Δp p = modeMom d ℓ N k := by
        ext j
        change (momFloor Δp p j : ℝ) * Δp = (shiftIdx N (k j) : ℝ) * Δp
        rw [hfl j]
      have hbd : ∀ j, |momFloor Δp p j| ≤ (gridK N : ℤ) := by
        intro j
        rw [hfl j]
        unfold shiftIdx
        have hlt : (k j : ℕ) < 2 * gridK N + 1 := (k j).2
        rw [abs_le]
        omega
      have hlt : ‖momSnap Δp p‖ ^ 2 < m := by
        rw [hsnap]
        exact (Finset.mem_filter.mp hk).2
      have hlhs : discreteFermiIntegrand d m ℓ N z p =
          Complex.exp (Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * z j : ℝ) : ℂ)) := by
        unfold discreteFermiIntegrand
        rw [if_pos ⟨hbd, hlt⟩, hsnap]
      rw [hlhs, Finset.sum_eq_single k]
      · rw [Set.indicator_of_mem hp]
      · intro k' _ hne
        have hnot : p ∉ Q k' := by
          intro hp'
          apply hne
          funext j
          have h1 := (hQ_iff k p).mp hp j
          have h2 := (hQ_iff k' p).mp hp' j
          have h3 : shiftIdx N (k' j) = shiftIdx N (k j) := h2.symm.trans h1
          unfold shiftIdx at h3
          exact Fin.ext (by omega)
        rw [Set.indicator_of_notMem hnot]
      · intro h
        exact absurd hk h
    · push_neg at hex
      have hrhs : ∑ k ∈ fermiModes d m ℓ N,
          (Q k).indicator (fun _ =>
            Complex.exp (Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * z j : ℝ) : ℂ))) p = 0 :=
        Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem (hex k hk) _
      rw [hrhs]
      unfold discreteFermiIntegrand
      rw [if_neg]
      rintro ⟨hbd, hlt⟩
      let k : Fin d.toNat → Fin (gridL N) := fun j =>
        ⟨(momFloor Δp p j + (gridK N : ℤ)).toNat, by
          have h1 := abs_le.mp (hbd j)
          have hnn : 0 ≤ momFloor Δp p j + (gridK N : ℤ) := by linarith
          have hltL : ((momFloor Δp p j + (gridK N : ℤ)).toNat : ℤ) < (gridL N : ℤ) := by
            rw [Int.toNat_of_nonneg hnn]
            unfold gridL
            push_cast
            linarith
          exact_mod_cast hltL⟩
      have hk_shift : ∀ j, shiftIdx N (k j) = momFloor Δp p j := by
        intro j
        have h1 := abs_le.mp (hbd j)
        have hnn : 0 ≤ momFloor Δp p j + (gridK N : ℤ) := by linarith
        unfold shiftIdx
        dsimp only [k]
        rw [Int.toNat_of_nonneg hnn]
        ring
      have hpQ : p ∈ Q k := (hQ_iff k p).mpr fun j => (hk_shift j).symm
      have hsnap : modeMom d ℓ N k = momSnap Δp p := by
        ext j
        change (shiftIdx N (k j) : ℝ) * Δp = (momFloor Δp p j : ℝ) * Δp
        rw [hk_shift j]
      have hk_mem : k ∈ fermiModes d m ℓ N := by
        simp only [fermiModes, Finset.mem_filter, Finset.mem_univ, true_and, hsnap]
        exact hlt
      exact hex k hk_mem hpQ
  have hterm_int : ∀ k ∈ fermiModes d m ℓ N,
      Integrable ((Q k).indicator (fun _ =>
        Complex.exp (Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * z j : ℝ) : ℂ))))
        (HubbardPlane.momMeasure d.toNat) := by
    intro k _
    refine (integrableOn_const (hs := by rw [hQ_vol k]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
      (hQ_meas k)
  have hint : Integrable (discreteFermiIntegrand d m ℓ N z) (HubbardPlane.momMeasure d.toNat) := by
    rw [show discreteFermiIntegrand d m ℓ N z = _ from funext hdecomp]
    exact integrable_finset_sum _ hterm_int
  refine ⟨hint, ?_⟩
  rw [show discreteFermiIntegrand d m ℓ N z = _ from funext hdecomp,
    integral_finset_sum _ hterm_int]
  unfold discreteKernel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_indicator (hQ_meas k), setIntegral_const, Complex.real_smul]
  change ((HubbardPlane.momMeasure d.toNat (Q k)).toReal : ℂ) * _ = _
  rw [hQ_vol k, ENNReal.toReal_ofReal (by positivity)]

private lemma momMeasure_indicator_closedBall_integrable (d : Dim) (R : ℝ) :
    Integrable (Set.indicator (Metric.closedBall (0 : Mom d.toNat) R) (fun _ => (1 : ℝ)))
      (HubbardPlane.momMeasure d.toNat) := by
  have h1 : IntegrableOn (fun _ : Mom d.toNat => (1 : ℝ))
      (Metric.closedBall (0 : Mom d.toNat) R) volume :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
  exact (h1.integrable_indicator measurableSet_closedBall).smul_measure ENNReal.ofReal_ne_top

private def domRadius (d : Dim) (m ℓ : ℝ) : ℝ :=
  Real.sqrt m + Real.sqrt (d.toNat : ℝ) * (2 * Real.pi / ℓ)

private lemma discreteFermiIntegrand_norm_le (d : Dim) (m ℓ : ℝ) (hℓ : 0 < ℓ) (N : ℕ)
    (z : Fin d.toNat → ℝ) (p : Mom d.toNat) :
    ‖discreteFermiIntegrand d m ℓ N z p‖ ≤
      Set.indicator (Metric.closedBall (0 : Mom d.toNat) (domRadius d m ℓ)) (fun _ => (1 : ℝ)) p := by
  unfold discreteFermiIntegrand
  split_ifs with h
  · have hΔp : 0 < momStep ℓ N := momStep_pos ℓ hℓ N
    have hΔp_le : momStep ℓ N ≤ 2 * Real.pi / ℓ := momStep_le ℓ hℓ N
    have hdiff_sq : ‖p - momSnap (momStep ℓ N) p‖ ^ 2 ≤ (d.toNat : ℝ) * (momStep ℓ N) ^ 2 := by
      rw [mom_norm_sq]
      calc ∑ j : Fin d.toNat, ((p - momSnap (momStep ℓ N) p) j) ^ 2
          ≤ ∑ _j : Fin d.toNat, (momStep ℓ N) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hfl1 : (momFloor (momStep ℓ N) p j : ℝ) ≤ p j / momStep ℓ N := Int.floor_le _
            have hfl2 : p j / momStep ℓ N < (momFloor (momStep ℓ N) p j : ℝ) + 1 := Int.lt_floor_add_one _
            have hlo : 0 ≤ p j - (momFloor (momStep ℓ N) p j : ℝ) * momStep ℓ N := by
              have := (le_div_iff₀ hΔp).mp hfl1
              linarith
            have hhi : p j - (momFloor (momStep ℓ N) p j : ℝ) * momStep ℓ N < momStep ℓ N := by
              have := (div_lt_iff₀ hΔp).mp hfl2
              linarith
            change (p j - (momFloor (momStep ℓ N) p j : ℝ) * momStep ℓ N) ^ 2 ≤ (momStep ℓ N) ^ 2
            nlinarith
        _ = (d.toNat : ℝ) * (momStep ℓ N) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdiff_le : ‖p - momSnap (momStep ℓ N) p‖ ≤ Real.sqrt (d.toNat : ℝ) * momStep ℓ N := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      calc Real.sqrt (‖p - momSnap (momStep ℓ N) p‖ ^ 2)
          ≤ Real.sqrt ((d.toNat : ℝ) * (momStep ℓ N) ^ 2) := Real.sqrt_le_sqrt hdiff_sq
        _ = Real.sqrt (d.toNat : ℝ) * Real.sqrt ((momStep ℓ N) ^ 2) :=
            Real.sqrt_mul (Nat.cast_nonneg _) _
        _ = Real.sqrt (d.toNat : ℝ) * momStep ℓ N := by rw [Real.sqrt_sq hΔp.le]
    have hsnap_le : ‖momSnap (momStep ℓ N) p‖ ≤ Real.sqrt m := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt h.2.le
    have hp_le : ‖p‖ ≤ domRadius d m ℓ := by
      have htri : ‖p‖ ≤ ‖p - momSnap (momStep ℓ N) p‖ + ‖momSnap (momStep ℓ N) p‖ := by
        simpa [sub_add_cancel] using norm_add_le (p - momSnap (momStep ℓ N) p) (momSnap (momStep ℓ N) p)
      unfold domRadius
      have hmul : Real.sqrt (d.toNat : ℝ) * momStep ℓ N ≤
          Real.sqrt (d.toNat : ℝ) * (2 * Real.pi / ℓ) :=
        mul_le_mul_of_nonneg_left hΔp_le (Real.sqrt_nonneg _)
      linarith
    have hmem : p ∈ Metric.closedBall (0 : Mom d.toNat) (domRadius d m ℓ) := by
      rwa [mem_closedBall_zero_iff]
    rw [Set.indicator_of_mem hmem, Complex.norm_exp]
    simp
  · rw [norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) p

private lemma discreteKernel_zero_bounds (d : Dim) (m ℓ : ℝ) (hℓ : 0 < ℓ) (N : ℕ) :
    0 ≤ (discreteKernel d m ℓ N 0).re ∧
    (discreteKernel d m ℓ N 0).im = 0 ∧
    (discreteKernel d m ℓ N 0).re ≤
      (HubbardPlane.momMeasure d.toNat (Metric.closedBall (0 : Mom d.toNat) (domRadius d m ℓ))).toReal := by
  have hΔp : 0 < momStep ℓ N := momStep_pos ℓ hℓ N
  have h0_eq : discreteKernel d m ℓ N 0 =
      (((momStep ℓ N / (2 * Real.pi)) ^ d.toNat * ((fermiModes d m ℓ N).card : ℝ) : ℝ) : ℂ) := by
    unfold discreteKernel
    simp [Complex.ofReal_mul]
  refine ⟨by rw [h0_eq, Complex.ofReal_re]; positivity,
    by rw [h0_eq, Complex.ofReal_im], ?_⟩
  obtain ⟨hint, heq⟩ := discreteKernel_eq_integral d m ℓ hℓ N 0
  have hre : (discreteKernel d m ℓ N 0).re =
      ∫ p : Mom d.toNat, (discreteFermiIntegrand d m ℓ N 0 p).re ∂(HubbardPlane.momMeasure d.toNat) := by
    rw [← heq]
    exact (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre]
  calc ∫ p : Mom d.toNat, (discreteFermiIntegrand d m ℓ N 0 p).re ∂(HubbardPlane.momMeasure d.toNat)
      ≤ ∫ p : Mom d.toNat,
          Set.indicator (Metric.closedBall (0 : Mom d.toNat) (domRadius d m ℓ)) (fun _ => (1 : ℝ)) p
          ∂(HubbardPlane.momMeasure d.toNat) := by
        refine integral_mono (Complex.reCLM.integrable_comp hint)
          (momMeasure_indicator_closedBall_integrable d (domRadius d m ℓ)) fun p => ?_
        exact le_trans (Complex.re_le_norm _) (discreteFermiIntegrand_norm_le d m ℓ hℓ N 0 p)
    _ = (HubbardPlane.momMeasure d.toNat (Metric.closedBall (0 : Mom d.toNat) (domRadius d m ℓ))).toReal := by
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]
        rfl

private lemma norm_exp_I_mul_sub_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ≤ |θ₁ - θ₂| := by
  have hfac : Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ)) =
      Complex.exp (Complex.I * (θ₂ : ℂ)) * (Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfac, norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, Real.exp_zero, one_mul]
  set t : ℝ := θ₁ - θ₂
  have hsq : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (Complex.exp (Complex.I * (t : ℂ)) - 1).re = Real.cos t - 1 := by
      rw [Complex.sub_re, Complex.one_re, mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_re]
    have him : (Complex.exp (Complex.I * (t : ℂ)) - 1).im = Real.sin t := by
      rw [Complex.sub_im, Complex.one_im, sub_zero, mul_comm Complex.I (t : ℂ),
        Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have htrig : (Real.cos t - 1) * (Real.cos t - 1) + Real.sin t * Real.sin t =
        4 * (Real.sin (t / 2)) ^ 2 := by
      have h1 : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
      have h2 : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        have ht : t = 2 * (t / 2) := by ring
        conv_lhs => rw [ht, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (t / 2)]
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs]
    linarith
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (t : ℂ)) - 1), abs_nonneg t]

private lemma discreteKernel_lipschitz (d : Dim) (m ℓ : ℝ) (hm : 0 < m) (hℓ : 0 < ℓ) (N : ℕ)
    (z₁ z₂ : Fin d.toNat → ℝ) :
    ‖discreteKernel d m ℓ N z₁ - discreteKernel d m ℓ N z₂‖ ≤
      (HubbardPlane.momMeasure d.toNat (Metric.closedBall (0 : Mom d.toNat) (domRadius d m ℓ))).toReal *
        ((d.toNat : ℝ) * Real.sqrt m) * dist z₁ z₂ := by
  have hΔp : 0 < momStep ℓ N := momStep_pos ℓ hℓ N
  have hbd0 := discreteKernel_zero_bounds d m ℓ hℓ N
  have h0_val : (discreteKernel d m ℓ N 0).re =
      (momStep ℓ N / (2 * Real.pi)) ^ d.toNat * ((fermiModes d m ℓ N).card : ℝ) := by
    have h0_eq : discreteKernel d m ℓ N 0 =
        (((momStep ℓ N / (2 * Real.pi)) ^ d.toNat * ((fermiModes d m ℓ N).card : ℝ) : ℝ) : ℂ) := by
      unfold discreteKernel
      simp [Complex.ofReal_mul]
    rw [h0_eq, Complex.ofReal_re]
  unfold discreteKernel
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have hsum_le :
      ‖∑ k ∈ fermiModes d m ℓ N,
        (Complex.exp (Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * z₁ j : ℝ) : ℂ)) -
         Complex.exp (Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * z₂ j : ℝ) : ℂ)))‖ ≤
      ((fermiModes d m ℓ N).card : ℝ) * ((d.toNat : ℝ) * Real.sqrt m * dist z₁ z₂) := by
    refine le_trans (norm_sum_le _ _) ?_
    calc ∑ k ∈ fermiModes d m ℓ N,
            ‖Complex.exp (Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * z₁ j : ℝ) : ℂ)) -
             Complex.exp (Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * z₂ j : ℝ) : ℂ))‖
        ≤ ∑ _k ∈ fermiModes d m ℓ N, ((d.toNat : ℝ) * Real.sqrt m * dist z₁ z₂) := by
          refine Finset.sum_le_sum fun k hk => ?_
          refine le_trans (norm_exp_I_mul_sub_le _ _) ?_
          have hsub : (∑ j : Fin d.toNat, modeMom d ℓ N k j * z₁ j) -
              (∑ j : Fin d.toNat, modeMom d ℓ N k j * z₂ j) =
              ∑ j : Fin d.toNat, modeMom d ℓ N k j * (z₁ j - z₂ j) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hsub]
          calc |∑ j : Fin d.toNat, modeMom d ℓ N k j * (z₁ j - z₂ j)|
              ≤ ∑ j : Fin d.toNat, |modeMom d ℓ N k j * (z₁ j - z₂ j)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin d.toNat, (Real.sqrt m * dist z₁ z₂) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul]
                have hkj_le : |modeMom d ℓ N k j| ≤ Real.sqrt m := by
                  have hsq : (modeMom d ℓ N k j) ^ 2 ≤ ‖modeMom d ℓ N k‖ ^ 2 := by
                    rw [mom_norm_sq]
                    exact Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ j)
                  have hlt := (Finset.mem_filter.mp hk).2
                  rw [← Real.sqrt_sq_eq_abs]
                  exact Real.sqrt_le_sqrt (le_trans hsq hlt.le)
                have hdz : |z₁ j - z₂ j| ≤ dist z₁ z₂ := by
                  rw [← Real.dist_eq]
                  exact dist_le_pi_dist z₁ z₂ j
                exact mul_le_mul hkj_le hdz (abs_nonneg _) (Real.sqrt_nonneg m)
            _ = (d.toNat : ℝ) * Real.sqrt m * dist z₁ z₂ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      _ = ((fermiModes d m ℓ N).card : ℝ) * ((d.toNat : ℝ) * Real.sqrt m * dist z₁ z₂) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc (momStep ℓ N / (2 * Real.pi)) ^ d.toNat *
          ‖∑ k ∈ fermiModes d m ℓ N,
            (Complex.exp (Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * z₁ j : ℝ) : ℂ)) -
             Complex.exp (Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * z₂ j : ℝ) : ℂ)))‖
      ≤ (momStep ℓ N / (2 * Real.pi)) ^ d.toNat *
          (((fermiModes d m ℓ N).card : ℝ) * ((d.toNat : ℝ) * Real.sqrt m * dist z₁ z₂)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (discreteKernel d m ℓ N 0).re * ((d.toNat : ℝ) * Real.sqrt m * dist z₁ z₂) := by
        rw [h0_val]; ring
    _ ≤ (HubbardPlane.momMeasure d.toNat (Metric.closedBall (0 : Mom d.toNat) (domRadius d m ℓ))).toReal *
          ((d.toNat : ℝ) * Real.sqrt m * dist z₁ z₂) :=
        mul_le_mul_of_nonneg_right hbd0.2.2 (by positivity)
    _ = _ := by ring

private lemma discreteKernel_tendsto_fermiKernel (d : Dim) (m ℓ : ℝ) (hm : 0 < m) (hℓ : 0 < ℓ)
    (z : Fin d.toNat → ℝ) :
    Tendsto (fun N => discreteKernel d m ℓ N z) atTop (𝓝 (fermiKernel d m z)) := by
  have heq : ∀ N, discreteKernel d m ℓ N z =
      ∫ p : Mom d.toNat, discreteFermiIntegrand d m ℓ N z p ∂(HubbardPlane.momMeasure d.toNat) :=
    fun N => (discreteKernel_eq_integral d m ℓ hℓ N z).2.symm
  simp_rw [heq]
  unfold fermiKernel
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (bound := Set.indicator (Metric.closedBall (0 : Mom d.toNat) (domRadius d m ℓ)) (fun _ => (1 : ℝ)))
    (fun N => (discreteKernel_eq_integral d m ℓ hℓ N z).1.aestronglyMeasurable)
    (momMeasure_indicator_closedBall_integrable d (domRadius d m ℓ))
    (fun N => Filter.Eventually.of_forall fun p => discreteFermiIntegrand_norm_le d m ℓ hℓ N z p) ?_
  haveI : Nontrivial (Mom d.toNat) := by
    refine ⟨⟨0, WithLp.toLp 2 (fun _ => (1 : ℝ)), fun h => ?_⟩⟩
    have hd : 0 < d.toNat := by cases d <;> simp [Dim.toNat]
    have h0 := congrFun (congrArg WithLp.ofLp h) ⟨0, hd⟩
    norm_num at h0
  have hsphere_zero : HubbardPlane.momMeasure d.toNat (Metric.sphere (0 : Mom d.toNat) (Real.sqrt m)) = 0 := by
    unfold HubbardPlane.momMeasure
    rw [Measure.smul_apply, smul_eq_mul, MeasureTheory.Measure.addHaar_sphere, mul_zero]
  have hae : ∀ᵐ p : Mom d.toNat ∂(HubbardPlane.momMeasure d.toNat),
      p ∉ Metric.sphere (0 : Mom d.toNat) (Real.sqrt m) := by
    rw [ae_iff]
    have hsph : {p : Mom d.toNat | ¬p ∉ Metric.sphere (0 : Mom d.toNat) (Real.sqrt m)} =
        Metric.sphere (0 : Mom d.toNat) (Real.sqrt m) := by ext p; simp
    rw [hsph]
    exact hsphere_zero
  have hΔp_tend : Tendsto (momStep ℓ) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => (momStep_pos ℓ hℓ N).le) (g := fun N : ℕ => (2 * Real.pi / ℓ) / ((N + 1 : ℕ) : ℝ))
      (fun N => ?_) ?_
    · unfold momStep gridStep gridL gridK gridM
      have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hden : ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ≤ (2 * ((N + 1) * (N + 1)) + 1 : ℕ) := by
        push_cast; nlinarith
      have hden_pos : (0 : ℝ) < (2 * ((N + 1) * (N + 1)) + 1 : ℕ) := by positivity
      have heq1 : 2 * Real.pi / (((2 * ((N + 1) * (N + 1)) + 1 : ℕ) : ℝ) * (ℓ / ((N + 1 : ℕ) : ℝ))) =
          (2 * Real.pi / ℓ) * (((N + 1 : ℕ) : ℝ) / ((2 * ((N + 1) * (N + 1)) + 1 : ℕ) : ℝ)) := by
        field_simp [hN1.ne', hden_pos.ne', hℓ.ne']
      rw [heq1, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_iff₀ hden_pos, mul_comm, ← div_eq_mul_inv, le_div_iff₀ hN1]
      nlinarith
    · rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨Nat.ceil ((2 * Real.pi / ℓ) / ε) + 1, fun N hN => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      have h1 : (2 * Real.pi / ℓ) / ε < ((N + 1 : ℕ) : ℝ) := by
        have hc := Nat.le_ceil ((2 * Real.pi / ℓ) / ε)
        have hN' : (Nat.ceil ((2 * Real.pi / ℓ) / ε) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        push_cast; linarith
      exact (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hε).mp h1 |>.trans_eq (mul_comm _ _))
  have hKΔ_tend : Tendsto (fun N : ℕ => (gridK N : ℝ) * momStep ℓ N) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨Nat.ceil (max 0 B * (3 * ℓ / (2 * Real.pi))) + 1, fun N hN => ?_⟩
    have hM_pos : (0 : ℝ) < (gridM N : ℝ) := by unfold gridM; positivity
    have hL_pos : (0 : ℝ) < (gridL N : ℝ) := by unfold gridL; positivity
    have hL_le : (gridL N : ℝ) ≤ 3 * (gridK N : ℝ) := by
      unfold gridL gridK
      have h1 : 1 ≤ (N + 1) * (N + 1) := Nat.succ_le_of_lt (by positivity)
      exact_mod_cast (show 2 * ((N + 1) * (N + 1)) + 1 ≤ 3 * ((N + 1) * (N + 1)) by omega)
    have hge : (2 * Real.pi / (3 * ℓ)) * ((N + 1 : ℕ) : ℝ) ≤ (gridK N : ℝ) * momStep ℓ N := by
      have heq1 : (gridK N : ℝ) * momStep ℓ N =
          (2 * Real.pi / ℓ) * ((gridK N : ℝ) / (gridL N : ℝ)) * ((N + 1 : ℕ) : ℝ) := by
        unfold momStep gridStep gridM
        field_simp [hM_pos.ne', hL_pos.ne', hℓ.ne']
      rw [heq1]
      have hrat : (1 / 3 : ℝ) ≤ (gridK N : ℝ) / (gridL N : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hL_pos]
        linarith
      have hpi : 0 ≤ (2 * Real.pi / ℓ) * ((N + 1 : ℕ) : ℝ) := by positivity
      calc (2 * Real.pi / (3 * ℓ)) * ((N + 1 : ℕ) : ℝ)
          = (1 / 3 : ℝ) * ((2 * Real.pi / ℓ) * ((N + 1 : ℕ) : ℝ)) := by ring
        _ ≤ ((gridK N : ℝ) / (gridL N : ℝ)) * ((2 * Real.pi / ℓ) * ((N + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hrat hpi
        _ = (2 * Real.pi / ℓ) * ((gridK N : ℝ) / (gridL N : ℝ)) * ((N + 1 : ℕ) : ℝ) := by ring
    have hN_ge : max 0 B * (3 * ℓ / (2 * Real.pi)) ≤ ((N + 1 : ℕ) : ℝ) := by
      have hc := Nat.le_ceil (max 0 B * (3 * ℓ / (2 * Real.pi)))
      have hN' : (Nat.ceil (max 0 B * (3 * ℓ / (2 * Real.pi))) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      push_cast; linarith
    have hB : B ≤ (2 * Real.pi / (3 * ℓ)) * ((N + 1 : ℕ) : ℝ) := by
      calc B ≤ max 0 B := le_max_right 0 B
        _ = (2 * Real.pi / (3 * ℓ)) * (max 0 B * (3 * ℓ / (2 * Real.pi))) := by
            field_simp [hℓ.ne', (show (2 * Real.pi : ℝ) ≠ 0 by positivity)]
        _ ≤ (2 * Real.pi / (3 * ℓ)) * ((N + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hN_ge (by positivity)
    linarith
  filter_upwards [hae] with p hp
  have hp_ne : ‖p‖ ^ 2 ≠ m := by
    intro hsq
    apply hp
    rw [Metric.mem_sphere, dist_zero_right]
    rw [← Real.sqrt_sq (norm_nonneg p), hsq]
  have hsnap_tend : Tendsto (fun N => momSnap (momStep ℓ N) p) atTop (𝓝 p) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hmul : Tendsto (fun N => Real.sqrt (d.toNat : ℝ) * momStep ℓ N) atTop (𝓝 0) := by
      simpa using hΔp_tend.const_mul (Real.sqrt (d.toNat : ℝ))
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hmul) ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hΔp : 0 < momStep ℓ N := momStep_pos ℓ hℓ N
    have hdiff_sq : ‖p - momSnap (momStep ℓ N) p‖ ^ 2 ≤ (d.toNat : ℝ) * (momStep ℓ N) ^ 2 := by
      rw [mom_norm_sq]
      calc ∑ j : Fin d.toNat, ((p - momSnap (momStep ℓ N) p) j) ^ 2
          ≤ ∑ _j : Fin d.toNat, (momStep ℓ N) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hfl1 : (momFloor (momStep ℓ N) p j : ℝ) ≤ p j / momStep ℓ N := Int.floor_le _
            have hfl2 : p j / momStep ℓ N < (momFloor (momStep ℓ N) p j : ℝ) + 1 := Int.lt_floor_add_one _
            have hlo : 0 ≤ p j - (momFloor (momStep ℓ N) p j : ℝ) * momStep ℓ N := by
              linarith [(le_div_iff₀ hΔp).mp hfl1]
            have hhi : p j - (momFloor (momStep ℓ N) p j : ℝ) * momStep ℓ N < momStep ℓ N := by
              linarith [(div_lt_iff₀ hΔp).mp hfl2]
            change (p j - (momFloor (momStep ℓ N) p j : ℝ) * momStep ℓ N) ^ 2 ≤ (momStep ℓ N) ^ 2
            nlinarith
        _ = (d.toNat : ℝ) * (momStep ℓ N) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdiff_le : ‖p - momSnap (momStep ℓ N) p‖ ≤ Real.sqrt (d.toNat : ℝ) * momStep ℓ N := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      calc Real.sqrt (‖p - momSnap (momStep ℓ N) p‖ ^ 2)
          ≤ Real.sqrt ((d.toNat : ℝ) * (momStep ℓ N) ^ 2) := Real.sqrt_le_sqrt hdiff_sq
        _ = Real.sqrt (d.toNat : ℝ) * Real.sqrt ((momStep ℓ N) ^ 2) :=
            Real.sqrt_mul (Nat.cast_nonneg _) _
        _ = Real.sqrt (d.toNat : ℝ) * momStep ℓ N := by rw [Real.sqrt_sq hΔp.le]
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact lt_of_le_of_lt hdiff_le hlt
  have hnorm_tend : Tendsto (fun N => ‖momSnap (momStep ℓ N) p‖ ^ 2) atTop (𝓝 (‖p‖ ^ 2)) :=
    (continuous_norm.pow 2).continuousAt.tendsto.comp hsnap_tend
  have hbd_ev : ∀ᶠ N in atTop,
      ∀ j : Fin d.toNat, |momFloor (momStep ℓ N) p j| ≤ (gridK N : ℤ) := by
    set B : ℝ := (∑ j : Fin d.toNat, |p j|) + 2 * Real.pi / ℓ + 1
    filter_upwards [hKΔ_tend.eventually (Filter.eventually_ge_atTop B)] with N hN j
    have hΔp : 0 < momStep ℓ N := momStep_pos ℓ hℓ N
    have hΔp_le : momStep ℓ N ≤ 2 * Real.pi / ℓ := momStep_le ℓ hℓ N
    have hfl1 : (momFloor (momStep ℓ N) p j : ℝ) ≤ p j / momStep ℓ N := Int.floor_le _
    have hfl2 : p j / momStep ℓ N < (momFloor (momStep ℓ N) p j : ℝ) + 1 := Int.lt_floor_add_one _
    have hpj : |p j| ≤ ∑ i : Fin d.toNat, |p i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (p i)) (Finset.mem_univ j)
    have habs_real : |(momFloor (momStep ℓ N) p j : ℝ)| ≤ (gridK N : ℝ) := by
      rw [abs_le]
      have h1 : (momFloor (momStep ℓ N) p j : ℝ) * momStep ℓ N ≤ p j := (le_div_iff₀ hΔp).mp hfl1
      have h2 : p j < ((momFloor (momStep ℓ N) p j : ℝ) + 1) * momStep ℓ N := (div_lt_iff₀ hΔp).mp hfl2
      have h3 : -(gridK N : ℝ) * momStep ℓ N ≤ (momFloor (momStep ℓ N) p j : ℝ) * momStep ℓ N := by
        have := (abs_le.mp hpj).1
        dsimp only [B] at hN
        nlinarith [abs_le.mp (le_refl |p j|)]
      have h4 : (momFloor (momStep ℓ N) p j : ℝ) * momStep ℓ N ≤ (gridK N : ℝ) * momStep ℓ N := by
        have := (abs_le.mp hpj).2
        dsimp only [B] at hN
        nlinarith [abs_le.mp (le_refl |p j|)]
      exact ⟨le_of_mul_le_mul_right (by linarith) hΔp, le_of_mul_le_mul_right h4 hΔp⟩
    exact_mod_cast habs_real
  rcases lt_or_gt_of_ne hp_ne with hlt | hgt
  · rw [if_pos hlt]
    have hcont_exp : Continuous fun q : Mom d.toNat =>
        Complex.exp (Complex.I * ((∑ j : Fin d.toNat, q j * z j : ℝ) : ℂ)) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_finset_sum Finset.univ fun j _ =>
            (mom_coord_continuous d.toNat j).mul continuous_const)))
    have hexp_tend := hcont_exp.continuousAt.tendsto.comp hsnap_tend
    refine hexp_tend.congr' ?_
    filter_upwards [hbd_ev, hnorm_tend.eventually (Iio_mem_nhds hlt)] with N hbdN hltN
    unfold discreteFermiIntegrand
    rw [ite_eq_left ⟨hbdN, hltN⟩]
    rfl
  · rw [if_neg (not_lt.mpr hgt.le)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hnorm_tend.eventually (Ioi_mem_nhds hgt)] with N hgtN
    unfold discreteFermiIntegrand
    rw [if_neg (fun h => not_lt.mpr hgtN.le h.2)]

private lemma posSemidef_det_bounds_of_diag_const {n : ℕ} {K : Matrix (Fin n) (Fin n) ℂ}
    (hK : K.PosSemidef) {ρ₀ : ℝ} (hρ₀_nn : 0 ≤ ρ₀) (hdiag : ∀ a : Fin n, K a a = (ρ₀ : ℂ)) :
    0 ≤ K.det.re ∧ K.det.im = 0 ∧ ‖K.det‖ ≤ ρ₀ ^ n := by
  have hH : K.IsHermitian := hK.isHermitian
  have hlam : ∀ i : Fin n, 0 ≤ hH.eigenvalues i := posSemidef_eigenvalues_nonneg hK
  have hdet : K.det = ((∏ i : Fin n, hH.eigenvalues i : ℝ) : ℂ) := by
    rw [hH.det_eq_prod_eigenvalues, Complex.ofReal_prod]
    rfl
  have hdet_nn : 0 ≤ ∏ i : Fin n, hH.eigenvalues i := Finset.prod_nonneg fun i _ => hlam i
  have hre : K.det.re = ∏ i : Fin n, hH.eigenvalues i := by rw [hdet, Complex.ofReal_re]
  have him : K.det.im = 0 := by rw [hdet, Complex.ofReal_im]
  have hnorm : ‖K.det‖ = ∏ i : Fin n, hH.eigenvalues i := by
    rw [hdet, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdet_nn]
  refine ⟨hre ▸ hdet_nn, him, ?_⟩
  rw [hnorm]
  have hsum_eig : ∑ i : Fin n, hH.eigenvalues i = (n : ℝ) * ρ₀ := by
    have htr : K.trace = ∑ i : Fin n, (hH.eigenvalues i : ℂ) := hH.trace_eq_sum_eigenvalues
    have htr2 : K.trace = (n : ℂ) * (ρ₀ : ℂ) := by
      simp only [Matrix.trace, Matrix.diag]
      simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hre_tr := congrArg Complex.re (htr.symm.trans htr2)
    rw [← Complex.ofReal_sum, Complex.ofReal_re] at hre_tr
    simpa using hre_tr
  by_cases hρ₀ : ρ₀ = 0
  · rw [hρ₀] at hsum_eig ⊢
    rw [mul_zero] at hsum_eig
    cases n with
    | zero => simp
    | succ n' =>
      have h0 : hH.eigenvalues 0 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hlam i).mp hsum_eig 0 (Finset.mem_univ 0)
      rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n' + 1))) h0]
      positivity
  · have hρ₀_pos : 0 < ρ₀ := lt_of_le_of_ne hρ₀_nn (Ne.symm hρ₀)
    have hprod_le : ∏ i : Fin n, (hH.eigenvalues i / ρ₀) ≤ 1 := by
      calc ∏ i : Fin n, (hH.eigenvalues i / ρ₀)
          ≤ ∏ i : Fin n, Real.exp (hH.eigenvalues i / ρ₀ - 1) := by
            refine finset_prod_le_prod_of_nonneg _ (fun i _ => div_nonneg (hlam i) hρ₀_pos.le)
              fun i _ => ?_
            linarith [Real.add_one_le_exp (hH.eigenvalues i / ρ₀ - 1)]
        _ = Real.exp (∑ i : Fin n, (hH.eigenvalues i / ρ₀ - 1)) := (Real.exp_sum _ _).symm
        _ = Real.exp 0 := by
            congr 1
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum_eig, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            field_simp [hρ₀_pos.ne']
            ring
        _ = 1 := Real.exp_zero
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      div_le_one (pow_pos hρ₀_pos n)] at hprod_le
    exact hprod_le

private lemma discreteKernel_det_bounds (d : Dim) (m ℓ : ℝ) (hℓ : 0 < ℓ) (N : ℕ) {n : ℕ}
    (y : Fin n → Cube d.toNat ℓ) :
    let K := Matrix.of fun a b : Fin n => discreteKernel d m ℓ N (fun j => (y a).1 j - (y b).1 j)
    0 ≤ K.det.re ∧ K.det.im = 0 ∧
    ‖K.det‖ ≤
      ((HubbardPlane.momMeasure d.toNat (Metric.closedBall (0 : Mom d.toNat) (domRadius d m ℓ))).toReal) ^ n := by
  intro K
  have hΔp : 0 < momStep ℓ N := momStep_pos ℓ hℓ N
  have hK : K.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · ext a b
      simp only [Matrix.conjTranspose_apply, K, Matrix.of_apply, discreteKernel]
      change starRingEnd ℂ _ = _
      rw [map_mul, Complex.conj_ofReal, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 1
      have hneg : ∑ j : Fin d.toNat, modeMom d ℓ N k j * ((y a).1 j - (y b).1 j) =
          -(∑ j : Fin d.toNat, modeMom d ℓ N k j * ((y b).1 j - (y a).1 j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hneg]
      push_cast
      ring
    · intro c
      have hquad : star c ⬝ᵥ (K *ᵥ c) =
          (((momStep ℓ N / (2 * Real.pi)) ^ d.toNat *
            ∑ k ∈ fermiModes d m ℓ N,
              ‖∑ b : Fin n, c b *
                Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * (y b).1 j : ℝ) : ℂ)))‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, K, Matrix.of_apply, Pi.star_apply, discreteKernel,
          Finset.mul_sum]
        conv_rhs =>
          rw [Complex.ofReal_sum]
          arg 2; ext k
          rw [Complex.ofReal_mul]
        have hswap : ∑ a : Fin n, ∑ b : Fin n,
            star (c a) * ((∑ k ∈ fermiModes d m ℓ N,
              (((momStep ℓ N / (2 * Real.pi)) ^ d.toNat : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * ((y a).1 j - (y b).1 j) : ℝ) : ℂ))) * c b) =
            ∑ k ∈ fermiModes d m ℓ N,
              (((momStep ℓ N / (2 * Real.pi)) ^ d.toNat : ℝ) : ℂ) *
                (∑ a : Fin n, ∑ b : Fin n,
                  star (c a) * Complex.exp (Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * ((y a).1 j - (y b).1 j) : ℝ) : ℂ)) * c b) := by
          have h1 : ∀ a b : Fin n,
              star (c a) * ((∑ k ∈ fermiModes d m ℓ N,
                (((momStep ℓ N / (2 * Real.pi)) ^ d.toNat : ℝ) : ℂ) *
                  Complex.exp (Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * ((y a).1 j - (y b).1 j) : ℝ) : ℂ))) * c b) =
              ∑ k ∈ fermiModes d m ℓ N,
                (((momStep ℓ N / (2 * Real.pi)) ^ d.toNat : ℝ) : ℂ) *
                  (star (c a) * Complex.exp (Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * ((y a).1 j - (y b).1 j) : ℝ) : ℂ)) * c b) := by
            intro a b
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext b
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
        rw [hswap]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        set S : ℂ := ∑ b : Fin n, c b *
          Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * (y b).1 j : ℝ) : ℂ)))
        have hprod : ∑ a : Fin n, ∑ b : Fin n,
            star (c a) * Complex.exp (Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * ((y a).1 j - (y b).1 j) : ℝ) : ℂ)) * c b =
            star S * S := by
          have hexp : ∀ a b : Fin n,
              Complex.exp (Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * ((y a).1 j - (y b).1 j) : ℝ) : ℂ)) =
              star (Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * (y a).1 j : ℝ) : ℂ)))) *
                Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * (y b).1 j : ℝ) : ℂ))) := by
            intro a b
            have hconj : star (Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * (y a).1 j : ℝ) : ℂ)))) =
                Complex.exp (Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * (y a).1 j : ℝ) : ℂ)) := by
              change starRingEnd ℂ (Complex.exp _) = _
              rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
              ring_nf
            rw [hconj, ← Complex.exp_add]
            congr 1
            have hsub : ∑ j : Fin d.toNat, modeMom d ℓ N k j * ((y a).1 j - (y b).1 j) =
                (∑ j : Fin d.toNat, modeMom d ℓ N k j * (y a).1 j) -
                ∑ j : Fin d.toNat, modeMom d ℓ N k j * (y b).1 j := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [hsub]
            push_cast
            ring
          simp_rw [hexp]
          have hSstar : star S = ∑ a : Fin n, star (c a) *
              star (Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * (y a).1 j : ℝ) : ℂ)))) := by
            change starRingEnd ℂ S = ∑ a : Fin n, starRingEnd ℂ (c a) *
              starRingEnd ℂ (Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, modeMom d ℓ N k j * (y a).1 j : ℝ) : ℂ))))
            simp only [S, map_sum, map_mul]
          rw [hSstar, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [hprod]
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.ofReal_re, Complex.sq_norm, Complex.normSq_apply]
          change (starRingEnd ℂ S).re * S.re - (starRingEnd ℂ S).im * S.im = S.re * S.re + S.im * S.im
          simp only [Complex.conj_re, Complex.conj_im]
          ring
        · simp only [Complex.mul_im, Complex.ofReal_im]
          change (starRingEnd ℂ S).re * S.im + (starRingEnd ℂ S).im * S.re = 0
          simp only [Complex.conj_re, Complex.conj_im]
          ring
      rw [hquad]
      exact Complex.le_def.mpr ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; positivity,
        by simp only [Complex.zero_im, Complex.ofReal_im]⟩
  have hbd0 := discreteKernel_zero_bounds d m ℓ hℓ N
  have hdiag : ∀ a : Fin n, K a a = ((discreteKernel d m ℓ N 0).re : ℂ) := by
    intro a
    simp only [K, Matrix.of_apply]
    have h0 : (fun j : Fin d.toNat => (y a).1 j - (y a).1 j) = 0 := funext fun j => sub_self _
    rw [h0]
    exact Complex.ext rfl (by simp [hbd0.2.1])
  have hres := posSemidef_det_bounds_of_diag_const hK hbd0.1 hdiag
  exact ⟨hres.1, hres.2.1, le_trans hres.2.2 (pow_le_pow_left₀ hbd0.1 hbd0.2.2 n)⟩

private def cubeSnap (d : Dim) (ℓ : ℝ) (N : ℕ) (y : Cube d.toNat ℓ) :
    Fin d.toNat → Fin (gridM N) :=
  fun j => ⟨min N (Nat.floor ((y.1 j + ℓ / 2) / gridStep ℓ N)), by unfold gridM; omega⟩

private lemma cubeSnap_fiber_mem_iff (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ) (N : ℕ)
    (u : Fin d.toNat → Fin (gridM N)) (y : Cube d.toNat ℓ) :
    cubeSnap d ℓ N y = u ↔
      ∀ j : Fin d.toNat,
        y.1 j ∈ (if (u j : ℕ) < N then
          Set.Ico (-(ℓ / 2) + ((u j : ℕ) : ℝ) * gridStep ℓ N)
            (-(ℓ / 2) + (((u j : ℕ) : ℝ) + 1) * gridStep ℓ N)
        else
          Set.Icc (-(ℓ / 2) + ((u j : ℕ) : ℝ) * gridStep ℓ N)
            (-(ℓ / 2) + (((u j : ℕ) : ℝ) + 1) * gridStep ℓ N)) := by
  have hM_pos : (0 : ℝ) < (gridM N : ℝ) := by unfold gridM; positivity
  have hh_pos : 0 < gridStep ℓ N := div_pos hℓ hM_pos
  have hmul : (gridM N : ℝ) * gridStep ℓ N = ℓ := by
    unfold gridStep; field_simp [hM_pos.ne']
  constructor
  · intro heq j
    have hj : min N (Nat.floor ((y.1 j + ℓ / 2) / gridStep ℓ N)) = (u j : ℕ) :=
      congrArg Fin.val (congrFun heq j)
    have hyj := abs_le.mp (y.2 j)
    have ht0 : 0 ≤ (y.1 j + ℓ / 2) / gridStep ℓ N := div_nonneg (by linarith) hh_pos.le
    split_ifs with hlt
    · have hfl : Nat.floor ((y.1 j + ℓ / 2) / gridStep ℓ N) = (u j : ℕ) := by omega
      have ⟨h1, h2⟩ := (Nat.floor_eq_iff ht0).mp hfl
      have h1' := (le_div_iff₀ hh_pos).mp h1
      have h2' := (div_lt_iff₀ hh_pos).mp h2
      exact ⟨by linarith, by linarith⟩
    · have huN : (u j : ℕ) = N := by
        have := (u j).2
        unfold gridM at this
        omega
      have hfl : N ≤ Nat.floor ((y.1 j + ℓ / 2) / gridStep ℓ N) := by omega
      have h1 := (Nat.le_floor_iff ht0).mp hfl
      have h1' := (le_div_iff₀ hh_pos).mp h1
      have htop : -(ℓ / 2) + (((u j : ℕ) : ℝ) + 1) * gridStep ℓ N = ℓ / 2 := by
        rw [huN]
        have hMN : ((N : ℝ) + 1) = (gridM N : ℝ) := by unfold gridM; push_cast; ring
        rw [hMN, hmul]
        ring
      have hlo : -(ℓ / 2) + ((u j : ℕ) : ℝ) * gridStep ℓ N ≤ y.1 j := by
        rw [huN]; linarith
      exact ⟨hlo, by rw [htop]; exact hyj.2⟩
  · intro hmem
    funext j
    apply Fin.ext
    change min N (Nat.floor ((y.1 j + ℓ / 2) / gridStep ℓ N)) = (u j : ℕ)
    have hmj := hmem j
    have hyj := abs_le.mp (y.2 j)
    have ht0 : 0 ≤ (y.1 j + ℓ / 2) / gridStep ℓ N := div_nonneg (by linarith) hh_pos.le
    split_ifs at hmj with hlt
    · have h1 : ((u j : ℕ) : ℝ) ≤ (y.1 j + ℓ / 2) / gridStep ℓ N :=
        (le_div_iff₀ hh_pos).mpr (by linarith [hmj.1])
      have h2 : (y.1 j + ℓ / 2) / gridStep ℓ N < ((u j : ℕ) : ℝ) + 1 :=
        (div_lt_iff₀ hh_pos).mpr (by linarith [hmj.2])
      have hfl : Nat.floor ((y.1 j + ℓ / 2) / gridStep ℓ N) = (u j : ℕ) :=
        (Nat.floor_eq_iff ht0).mpr ⟨h1, h2⟩
      omega
    · have huN : (u j : ℕ) = N := by
        have := (u j).2
        unfold gridM at this
        omega
      have h1 : (N : ℝ) ≤ (y.1 j + ℓ / 2) / gridStep ℓ N :=
        (le_div_iff₀ hh_pos).mpr (by have := hmj.1; rw [huN] at this; linarith)
      have hfl : N ≤ Nat.floor ((y.1 j + ℓ / 2) / gridStep ℓ N) := (Nat.le_floor_iff ht0).mpr h1
      omega

private lemma cubeSnap_fiber_measure (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ) (N : ℕ)
    (u : Fin d.toNat → Fin (gridM N)) :
    MeasurableSet {y : Cube d.toNat ℓ | cubeSnap d ℓ N y = u} ∧
    cubeMeasure d.toNat ℓ {y : Cube d.toNat ℓ | cubeSnap d ℓ N y = u} =
      ENNReal.ofReal ((gridStep ℓ N) ^ d.toNat) := by
  have hM_pos : (0 : ℝ) < (gridM N : ℝ) := by unfold gridM; positivity
  have hh_pos : 0 < gridStep ℓ N := div_pos hℓ hM_pos
  have hmul : (gridM N : ℝ) * gridStep ℓ N = ℓ := by
    unfold gridStep; field_simp [hM_pos.ne']
  let I : Fin d.toNat → Set ℝ := fun j =>
    if (u j : ℕ) < N then
      Set.Ico (-(ℓ / 2) + ((u j : ℕ) : ℝ) * gridStep ℓ N)
        (-(ℓ / 2) + (((u j : ℕ) : ℝ) + 1) * gridStep ℓ N)
    else
      Set.Icc (-(ℓ / 2) + ((u j : ℕ) : ℝ) * gridStep ℓ N)
        (-(ℓ / 2) + (((u j : ℕ) : ℝ) + 1) * gridStep ℓ N)
  have hpre : {y : Cube d.toNat ℓ | cubeSnap d ℓ N y = u} =
      Subtype.val ⁻¹' (Set.univ.pi I) := by
    ext y
    change cubeSnap d ℓ N y = u ↔ ∀ j ∈ Set.univ, y.1 j ∈ I j
    simp only [Set.mem_univ, forall_true_left, I]
    exact cubeSnap_fiber_mem_iff d ℓ hℓ N u y
  have hI_meas : ∀ j, MeasurableSet (I j) := fun j => by
    dsimp only [I]
    split_ifs
    · exact measurableSet_Ico
    · exact measurableSet_Icc
  have hmeas : MeasurableSet {y : Cube d.toNat ℓ | cubeSnap d ℓ N y = u} := by
    rw [hpre]
    exact (MeasurableSet.univ_pi hI_meas).preimage (cube_val_continuous d.toNat ℓ).measurable
  refine ⟨hmeas, ?_⟩
  rw [cubeMeasure_apply _ hmeas, hpre]
  have hsub : Set.univ.pi I ⊆ {x : Fin d.toNat → ℝ | ∀ j, |x j| ≤ ℓ / 2} := by
    intro x hx j
    have hxj := hx j (Set.mem_univ j)
    have hu0 : (0 : ℝ) ≤ ((u j : ℕ) : ℝ) := Nat.cast_nonneg _
    have hu1 : ((u j : ℕ) : ℝ) + 1 ≤ (gridM N : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (u j).2
    dsimp only [I] at hxj
    rw [abs_le]
    split_ifs at hxj
    · constructor <;> nlinarith [hxj.1, hxj.2]
    · constructor <;> nlinarith [hxj.1, hxj.2]
  have himg : Subtype.val '' (Subtype.val ⁻¹' (Set.univ.pi I) : Set (Cube d.toNat ℓ)) =
      Set.univ.pi I := by
    ext x
    constructor
    · rintro ⟨⟨x', _⟩, hx', rfl⟩; exact hx'
    · intro hx; exact ⟨⟨x, hsub hx⟩, hx, rfl⟩
  change volume (Subtype.val '' (Subtype.val ⁻¹' (Set.univ.pi I) : Set (Cube d.toNat ℓ))) = _
  rw [himg, MeasureTheory.volume_pi_pi]
  have hvol_j : ∀ j : Fin d.toNat, volume (I j) = ENNReal.ofReal (gridStep ℓ N) := by
    intro j
    dsimp only [I]
    split_ifs
    · rw [Real.volume_Ico]
      congr 1; ring
    · rw [Real.volume_Icc]
      congr 1; ring
  simp_rw [hvol_j]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hh_pos.le]

private lemma dist_gridPos_cubeSnap_le (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ) (N : ℕ)
    (y : Cube d.toNat ℓ) :
    dist (gridPos d ℓ hℓ N (cubeSnap d ℓ N y)).1 y.1 ≤ gridStep ℓ N := by
  have hM_pos : (0 : ℝ) < (gridM N : ℝ) := by unfold gridM; positivity
  have hh_pos : 0 < gridStep ℓ N := div_pos hℓ hM_pos
  rw [dist_pi_le_iff hh_pos.le]
  intro j
  have hmem := (cubeSnap_fiber_mem_iff d ℓ hℓ N (cubeSnap d ℓ N y) y).mp rfl j
  rw [Real.dist_eq, abs_le]
  change -(gridStep ℓ N) ≤ (-(ℓ / 2) + (((cubeSnap d ℓ N y j : ℕ) : ℝ) + 1 / 2) * gridStep ℓ N) - y.1 j ∧
    (-(ℓ / 2) + (((cubeSnap d ℓ N y j : ℕ) : ℝ) + 1 / 2) * gridStep ℓ N) - y.1 j ≤ gridStep ℓ N
  split_ifs at hmem
  · constructor <;> linarith [hmem.1, hmem.2]
  · constructor <;> linarith [hmem.1, hmem.2]

private lemma integral_cubeSnap_eq_sum (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ) (N n : ℕ)
    (F : (Fin n → Fin d.toNat → Fin (gridM N)) → ℂ) :
    let ν := Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ
    Integrable (fun y : Fin n → Cube d.toNat ℓ => F (fun a => cubeSnap d ℓ N (y a))) ν ∧
    ∫ y : Fin n → Cube d.toNat ℓ, F (fun a => cubeSnap d ℓ N (y a)) ∂ν =
      ((((gridStep ℓ N) ^ d.toNat) ^ n : ℝ) : ℂ) *
        ∑ f : Fin n → Fin d.toNat → Fin (gridM N), F f := by
  intro ν
  haveI : IsFiniteMeasure (cubeMeasure d.toNat ℓ) := isFiniteMeasure_cubeMeasure d.toNat hℓ.le
  have hM_pos : (0 : ℝ) < (gridM N : ℝ) := by unfold gridM; positivity
  have hh_pos : 0 < gridStep ℓ N := div_pos hℓ hM_pos
  let cell : (Fin n → Fin d.toNat → Fin (gridM N)) → Set (Fin n → Cube d.toNat ℓ) := fun f =>
    Set.univ.pi fun a => {y : Cube d.toNat ℓ | cubeSnap d ℓ N y = f a}
  have hcell_meas : ∀ f, MeasurableSet (cell f) := fun f =>
    MeasurableSet.univ_pi fun a => (cubeSnap_fiber_measure d ℓ hℓ N (f a)).1
  have hcell_vol : ∀ f, ν (cell f) = ENNReal.ofReal (((gridStep ℓ N) ^ d.toNat) ^ n) := by
    intro f
    dsimp only [ν, cell]
    rw [Measure.pi_pi]
    simp_rw [(cubeSnap_fiber_measure d ℓ hℓ N _).2]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (pow_nonneg hh_pos.le _)]
  have hdecomp : ∀ y : Fin n → Cube d.toNat ℓ,
      F (fun a => cubeSnap d ℓ N (y a)) =
      ∑ f : Fin n → Fin d.toNat → Fin (gridM N), (cell f).indicator (fun _ => F f) y := by
    intro y
    rw [Finset.sum_eq_single (fun a => cubeSnap d ℓ N (y a))]
    · rw [Set.indicator_of_mem (by intro a _; rfl)]
    · intro f _ hne
      have hnot : y ∉ cell f := by
        intro hy
        exact hne (funext fun a => (hy a (Set.mem_univ a)).symm)
      rw [Set.indicator_of_notMem hnot]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hterm_int : ∀ f : Fin n → Fin d.toNat → Fin (gridM N),
      Integrable ((cell f).indicator (fun _ => F f)) ν := fun f =>
    (integrable_const (F f)).indicator (hcell_meas f)
  have hint : Integrable (fun y : Fin n → Cube d.toNat ℓ => F (fun a => cubeSnap d ℓ N (y a))) ν := by
    rw [show (fun y : Fin n → Cube d.toNat ℓ => F (fun a => cubeSnap d ℓ N (y a))) = _ from
      funext hdecomp]
    exact integrable_finset_sum Finset.univ fun f _ => hterm_int f
  refine ⟨hint, ?_⟩
  rw [show (fun y : Fin n → Cube d.toNat ℓ => F (fun a => cubeSnap d ℓ N (y a))) = _ from
    funext hdecomp, integral_finset_sum Finset.univ fun f _ => hterm_int f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [integral_indicator (hcell_meas f), setIntegral_const, Complex.real_smul]
  change ((ν (cell f)).toReal : ℂ) * F f = _
  rw [hcell_vol f, ENNReal.toReal_ofReal (by positivity)]

private lemma nat_descFactorial_le_pow_self (k r : ℕ) : Nat.descFactorial k r ≤ k ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le k r) ih

/-- **Existence of the determinantal point process of `1(-Δ < m)` on `[-ℓ/2, ℓ/2]^d`.**
Constructed from discrete Fermi modes by compactness and passage to the limit in the
factorial moment identities. -/
theorem dpp_exists (d : Dim) (m ℓ : ℝ) (hm : 0 < m) (hℓ : 0 < ℓ) :
    ∃ μ : ProbabilityMeasure (PointConfig d.toNat ℓ), IsDeterminantalProcess d m ℓ μ := by
  classical
  haveI : T2Space (PointConfig d.toNat ℓ) := t2Space_pointConfig d.toNat ℓ
  haveI : IsFiniteMeasure (cubeMeasure d.toNat ℓ) := isFiniteMeasure_cubeMeasure d.toNat hℓ.le
  haveI : BorelSpace (Cube d.toNat ℓ) := borelSpace_cube d.toNat ℓ
  haveI : SecondCountableTopology (Cube d.toNat ℓ) := secondCountableTopology_cube d.toNat ℓ
  haveI : CompactSpace (Cube d.toNat ℓ) := compactSpace_cube d.toNat hℓ.le
  set C₀ : ℝ :=
    (HubbardPlane.momMeasure d.toNat (Metric.closedBall (0 : Mom d.toNat) (domRadius d m ℓ))).toReal
  have hC₀_nn : 0 ≤ C₀ := ENNReal.toReal_nonneg
  set C₁ : ℝ := C₀ * ℓ ^ d.toNat
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg hC₀_nn (pow_nonneg hℓ.le _)
  have hex_state : ∀ N : ℕ,
      ∃ μN : ProbabilityMeasure (PointConfig d.toNat ℓ),
        ∀ (n : ℕ) (φ : (Fin n → Cube d.toNat ℓ) → ℂ),
          Integrable (factorialSum φ) (μN : Measure (PointConfig d.toNat ℓ)) ∧
          ∫ ξ, factorialSum φ ξ ∂(μN : Measure (PointConfig d.toNat ℓ)) =
            ∫ y : Fin n → Cube d.toNat ℓ,
              φ (fun a => gridPos d ℓ hℓ N (cubeSnap d ℓ N (y a))) *
                (Matrix.of fun a b : Fin n =>
                  discreteKernel d m ℓ N (fun j =>
                    (gridPos d ℓ hℓ N (cubeSnap d ℓ N (y a))).1 j -
                    (gridPos d ℓ hℓ N (cubeSnap d ℓ N (y b))).1 j)).det
              ∂(Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ) := by
    intro N
    let S_modes := fermiModes d m ℓ N
    let em := S_modes.equivFin.symm
    let e : Fin S_modes.card → ((Fin d.toNat → Fin (gridL N)) → ℂ) :=
      fun a => fourierVec d N (em a).1
    have horth : ∀ a b : Fin S_modes.card, star (e a) ⬝ᵥ e b = if a = b then 1 else 0 := by
      intro a b
      dsimp only [e]
      rw [fourierVec_orthonormal]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : (em a).1 ≠ (em b).1 := fun h => hab (em.injective (Subtype.ext h))
        simp [hab, hne]
    obtain ⟨ρ, hpos, htr, hγ, hPp⟩ := slater_state_exists e horth
    let P : Matrix (Fin d.toNat → Fin (gridL N)) (Fin d.toNat → Fin (gridL N)) ℂ :=
      Matrix.of fun x y => ∑ a : Fin S_modes.card, e a x * star (e a y)
    have hP_sum : ∀ x y, P x y =
        ∑ k ∈ S_modes, fourierVec d N k x * star (fourierVec d N k y) := by
      intro x y
      simp only [P, Matrix.of_apply, e]
      refine (Equiv.sum_comp em (fun k : ↥S_modes =>
        fourierVec d N k.1 x * star (fourierVec d N k.1 y))).trans ?_
      exact Finset.sum_coe_sort S_modes (fun k => fourierVec d N k x * star (fourierVec d N k y))
    let cfg : Finset (Fin d.toNat → Fin (gridL N)) → PointConfig d.toNat ℓ := fun S =>
      let H := Finset.univ.filter fun u : Fin d.toNat → Fin (gridM N) => gridEmb d N u ∈ S
      let eH := H.equivFin.symm
      ⟨H.card, Quotient.mk (symSetoid (Cube d.toNat ℓ) H.card) fun i =>
        gridPos d ℓ hℓ N (eH i).1⟩
    let μN : ProbabilityMeasure (PointConfig d.toNat ℓ) :=
      ⟨∑ S : Finset (Fin d.toNat → Fin (gridL N)),
          ENNReal.ofReal (basisProb ρ S) • Measure.dirac (cfg S), by
        constructor
        rw [finset_sum_measure_univ']
        simp_rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => basisProb_nonneg hpos S),
          sum_basisProb_eq_one htr, ENNReal.ofReal_one]⟩
    refine ⟨μN, fun n φ => ?_⟩
    have hdir := integral_finset_sum_dirac (fun S => basisProb ρ S)
      (fun S => basisProb_nonneg hpos S) cfg (factorialSum φ)
    refine ⟨hdir.1, ?_⟩
    rw [show (μN : Measure (PointConfig d.toNat ℓ)) =
        ∑ S : Finset (Fin d.toNat → Fin (gridL N)),
          ENNReal.ofReal (basisProb ρ S) • Measure.dirac (cfg S) from rfl, hdir.2]
    have hcfg_fac : ∀ S : Finset (Fin d.toNat → Fin (gridL N)),
        factorialSum φ (cfg S) =
          ∑ f : Fin n ↪ (Fin d.toNat → Fin (gridM N)),
            if (∀ a : Fin n, gridEmb d N (f a) ∈ S) then φ (gridPos d ℓ hℓ N ∘ f) else 0 := by
      intro S
      dsimp only [cfg]
      set H := Finset.univ.filter fun u : Fin d.toNat → Fin (gridM N) => gridEmb d N u ∈ S
      set eH := H.equivFin.symm
      change (∑ g : Fin n ↪ Fin H.card, φ (fun a => gridPos d ℓ hℓ N (eH (g a)).1)) = _
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun g _ => g.trans (eH.toEmbedding.trans (Function.Embedding.subtype _)))
        ?_ ?_ ?_ ?_
      · intro g _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
          Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
        intro a
        exact (Finset.mem_filter.mp (eH (g a)).2).2
      · intro g₁ _ g₂ _ heq
        ext a
        have ha := congrFun (congrArg DFunLike.coe heq) a
        simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          Function.Embedding.coe_subtype] at ha
        exact congrArg Fin.val (eH.injective (Subtype.ext ha))
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        let g : Fin n ↪ Fin H.card :=
          ⟨fun a => eH.symm ⟨f a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf a⟩⟩,
            fun a b hab => f.injective (congrArg Subtype.val (eH.symm.injective hab))⟩
        refine ⟨g, Finset.mem_univ g, ?_⟩
        ext a j
        have h1 : (eH (g a)).1 = f a := by
          change (eH (eH.symm ⟨f a, _⟩)).1 = f a
          rw [eH.apply_symm_apply]
        exact congrArg Fin.val (congrFun h1 j)
      · intro g _
        rfl
    have hsum_emb :
        ∑ S : Finset (Fin d.toNat → Fin (gridL N)), basisProb ρ S • factorialSum φ (cfg S) =
        ∑ f : Fin n ↪ (Fin d.toNat → Fin (gridM N)),
          φ (gridPos d ℓ hℓ N ∘ f) *
            (Matrix.of fun a b : Fin n => P (gridEmb d N (f a)) (gridEmb d N (f b))).det := by
      simp_rw [Complex.real_smul, hcfg_fac, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hpull : (∑ S : Finset (Fin d.toNat → Fin (gridL N)),
          (basisProb ρ S : ℂ) *
            if (∀ a : Fin n, gridEmb d N (f a) ∈ S) then φ (gridPos d ℓ hℓ N ∘ f) else 0) =
          φ (gridPos d ℓ hℓ N ∘ f) *
            ∑ S : Finset (Fin d.toNat → Fin (gridL N)),
              if (∀ a : Fin n, gridEmb d N (f a) ∈ S) then (basisProb ρ S : ℂ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
      rw [hpull, ← trace_prod_numOp_eq_sum_basisProb hpos (fun a => gridEmb d N (f a)),
        wick_det_of_projection_oneRDM ρ hpos htr P hγ hPp (fun a => gridEmb d N (f a))
          ((gridEmb d N).injective.comp f.injective)]
    rw [hsum_emb]
    have hdet_scale : ∀ f : Fin n → (Fin d.toNat → Fin (gridM N)),
        (Matrix.of fun a b : Fin n => P (gridEmb d N (f a)) (gridEmb d N (f b))).det =
        ((((gridStep ℓ N) ^ d.toNat) ^ n : ℝ) : ℂ) *
          (Matrix.of fun a b : Fin n =>
            discreteKernel d m ℓ N (fun j =>
              (gridPos d ℓ hℓ N (f a)).1 j - (gridPos d ℓ hℓ N (f b)).1 j)).det := by
      intro f
      have hmat : (Matrix.of fun a b : Fin n => P (gridEmb d N (f a)) (gridEmb d N (f b))) =
          (((gridStep ℓ N) ^ d.toNat : ℝ) : ℂ) •
            Matrix.of fun a b : Fin n =>
              discreteKernel d m ℓ N (fun j =>
                (gridPos d ℓ hℓ N (f a)).1 j - (gridPos d ℓ hℓ N (f b)).1 j) := by
        ext a b
        simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        rw [hP_sum, discreteProj_eq_discreteKernel]
      rw [hmat, Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow]
    have hsum_all :
        ∑ f : Fin n ↪ (Fin d.toNat → Fin (gridM N)),
          φ (gridPos d ℓ hℓ N ∘ f) *
            (Matrix.of fun a b : Fin n => P (gridEmb d N (f a)) (gridEmb d N (f b))).det =
        ((((gridStep ℓ N) ^ d.toNat) ^ n : ℝ) : ℂ) *
          ∑ f : Fin n → (Fin d.toNat → Fin (gridM N)),
            φ (gridPos d ℓ hℓ N ∘ f) *
              (Matrix.of fun a b : Fin n =>
                discreteKernel d m ℓ N (fun j =>
                  (gridPos d ℓ hℓ N (f a)).1 j - (gridPos d ℓ hℓ N (f b)).1 j)).det := by
      rw [Finset.mul_sum]
      have hfilt : ∑ f : Fin n → (Fin d.toNat → Fin (gridM N)),
            ((((gridStep ℓ N) ^ d.toNat) ^ n : ℝ) : ℂ) *
              (φ (gridPos d ℓ hℓ N ∘ f) *
                (Matrix.of fun a b : Fin n =>
                  discreteKernel d m ℓ N (fun j =>
                    (gridPos d ℓ hℓ N (f a)).1 j - (gridPos d ℓ hℓ N (f b)).1 j)).det) =
          ∑ f ∈ Finset.univ.filter (fun f : Fin n → (Fin d.toNat → Fin (gridM N)) => Function.Injective f),
            ((((gridStep ℓ N) ^ d.toNat) ^ n : ℝ) : ℂ) *
              (φ (gridPos d ℓ hℓ N ∘ f) *
                (Matrix.of fun a b : Fin n =>
                  discreteKernel d m ℓ N (fun j =>
                    (gridPos d ℓ hℓ N (f a)).1 j - (gridPos d ℓ hℓ N (f b)).1 j)).det) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        have hnot : ∃ a b : Fin n, f a = f b ∧ a ≠ b := by
          unfold Function.Injective at hf
          push_neg at hf
          exact hf
        rcases hnot with ⟨a, b, hab, hne⟩
        have hdet0 : (Matrix.of fun r c : Fin n =>
            discreteKernel d m ℓ N (fun j =>
              (gridPos d ℓ hℓ N (f r)).1 j - (gridPos d ℓ hℓ N (f c)).1 j)).det = 0 :=
          Matrix.det_zero_of_row_eq hne (funext fun c => by simp [hab])
        rw [hdet0, mul_zero, mul_zero]
      rw [hfilt]
      refine Finset.sum_bij (fun f _ => (f : Fin n → (Fin d.toNat → Fin (gridM N)))) ?_ ?_ ?_ ?_
      · intro f _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.injective⟩
      · intro f₁ _ f₂ _ heq
        exact Function.Embedding.ext fun a => congrFun heq a
      · intro f hf
        exact ⟨⟨f, (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _, rfl⟩
      · intro f _
        rw [hdet_scale f]
        ring
    rw [hsum_all]
    exact (integral_cubeSnap_eq_sum d ℓ hℓ N n (fun f =>
      φ (gridPos d ℓ hℓ N ∘ f) *
        (Matrix.of fun a b : Fin n =>
          discreteKernel d m ℓ N (fun j =>
            (gridPos d ℓ hℓ N (f a)).1 j - (gridPos d ℓ hℓ N (f b)).1 j)).det)).2.symm
  choose μs hμs using hex_state
  have hμs_desc : ∀ (N n : ℕ),
      Integrable (fun ξ => (Nat.descFactorial ξ.1 n : ℝ)) (μs N : Measure (PointConfig d.toNat ℓ)) ∧
      ∫ ξ, (Nat.descFactorial ξ.1 n : ℝ) ∂(μs N : Measure (PointConfig d.toNat ℓ)) ≤ C₁ ^ n := by
    intro N n
    obtain ⟨hintC, heqC⟩ := hμs N n (fun _ => (1 : ℂ))
    have hint : Integrable (fun ξ => (Nat.descFactorial ξ.1 n : ℝ))
        (μs N : Measure (PointConfig d.toNat ℓ)) := by
      refine (Complex.reCLM.integrable_comp hintC).congr (Filter.Eventually.of_forall fun ξ => ?_)
      change (factorialSum (fun _ : Fin n → Cube d.toNat ℓ => (1 : ℂ)) ξ).re = _
      rw [factorialSum_one_eq_descFactorial, Complex.ofReal_re]
    refine ⟨hint, ?_⟩
    have hre : ∫ ξ, (Nat.descFactorial ξ.1 n : ℝ) ∂(μs N : Measure (PointConfig d.toNat ℓ)) =
        (∫ ξ, factorialSum (fun _ : Fin n → Cube d.toNat ℓ => (1 : ℂ)) ξ
          ∂(μs N : Measure (PointConfig d.toNat ℓ))).re := by
      rw [show (fun ξ => factorialSum (fun _ : Fin n → Cube d.toNat ℓ => (1 : ℂ)) ξ) =
          (fun ξ => ((Nat.descFactorial ξ.1 n : ℝ) : ℂ)) from
          funext fun ξ => factorialSum_one_eq_descFactorial ξ,
        complex_integral_ofReal, Complex.ofReal_re]
    rw [hre, heqC]
    set ν := Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ
    have hν_univ : (ν Set.univ).toReal = (ℓ ^ d.toNat) ^ n := by
      have hu : ν Set.univ = ENNReal.ofReal ((ℓ ^ d.toNat) ^ n) := by
        have hpi : (Set.univ : Set (Fin n → Cube d.toNat ℓ)) = Set.univ.pi (fun _ => Set.univ) := by
          ext; simp
        rw [hpi, Measure.pi_pi]
        simp only [cubeMeasure_univ d.toNat hℓ.le, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact (ENNReal.ofReal_pow (pow_nonneg hℓ.le d.toNat) n).symm
      rw [hu, ENNReal.toReal_ofReal (pow_nonneg (pow_nonneg hℓ.le d.toNat) n)]
    have hint_rhs := (integral_cubeSnap_eq_sum d ℓ hℓ N n (fun f =>
      (1 : ℂ) * (Matrix.of fun a b : Fin n =>
        discreteKernel d m ℓ N (fun j =>
          (gridPos d ℓ hℓ N (f a)).1 j - (gridPos d ℓ hℓ N (f b)).1 j)).det)).1
    calc (∫ y : Fin n → Cube d.toNat ℓ,
            (1 : ℂ) * (Matrix.of fun a b : Fin n =>
              discreteKernel d m ℓ N (fun j =>
                (gridPos d ℓ hℓ N (cubeSnap d ℓ N (y a))).1 j -
                (gridPos d ℓ hℓ N (cubeSnap d ℓ N (y b))).1 j)).det ∂ν).re
        ≤ ‖∫ y : Fin n → Cube d.toNat ℓ,
            (1 : ℂ) * (Matrix.of fun a b : Fin n =>
              discreteKernel d m ℓ N (fun j =>
                (gridPos d ℓ hℓ N (cubeSnap d ℓ N (y a))).1 j -
                (gridPos d ℓ hℓ N (cubeSnap d ℓ N (y b))).1 j)).det ∂ν‖ := Complex.re_le_norm _
      _ ≤ ∫ y : Fin n → Cube d.toNat ℓ,
            ‖(1 : ℂ) * (Matrix.of fun a b : Fin n =>
              discreteKernel d m ℓ N (fun j =>
                (gridPos d ℓ hℓ N (cubeSnap d ℓ N (y a))).1 j -
                (gridPos d ℓ hℓ N (cubeSnap d ℓ N (y b))).1 j)).det‖ ∂ν :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _y : Fin n → Cube d.toNat ℓ, C₀ ^ n ∂ν :=
          integral_mono hint_rhs.norm (integrable_const (C₀ ^ n)) fun y => by
            rw [one_mul]
            exact (discreteKernel_det_bounds d m ℓ hℓ N
              (fun a => gridPos d ℓ hℓ N (cubeSnap d ℓ N (y a)))).2.2
      _ = C₁ ^ n := by
          rw [integral_const, smul_eq_mul, show ν.real Set.univ = (ν Set.univ).toReal from rfl,
            hν_univ, mul_pow, mul_comm]
  have hμs_mom_tend : ∀ (n : ℕ) (φ : (Fin n → Cube d.toNat ℓ) → ℂ), Continuous φ →
      Tendsto (fun N => ∫ ξ, factorialSum φ ξ ∂(μs N : Measure (PointConfig d.toNat ℓ)))
        atTop
        (𝓝 (∫ y : Fin n → Cube d.toNat ℓ,
          φ y * (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)).det
          ∂(Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ))) := by
    intro n φ hφ
    simp_rw [fun N => (hμs N n φ).2]
    set ν := Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ
    obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
    set M_φ : ℝ := max 0 M₀
    have hM_φ_nn : 0 ≤ M_φ := le_max_left 0 M₀
    have hφ_bd : ∀ y : Fin n → Cube d.toNat ℓ, ‖φ y‖ ≤ M_φ := fun y =>
      le_trans (hM₀ y (Set.mem_univ y)) (le_max_right 0 M₀)
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun _ => M_φ * C₀ ^ n)
      (fun N => (integral_cubeSnap_eq_sum d ℓ hℓ N n (fun f =>
        φ (gridPos d ℓ hℓ N ∘ f) *
          (Matrix.of fun a b : Fin n =>
            discreteKernel d m ℓ N (fun j =>
              (gridPos d ℓ hℓ N (f a)).1 j - (gridPos d ℓ hℓ N (f b)).1 j)).det)).1.aestronglyMeasurable)
      (integrable_const (M_φ * C₀ ^ n))
      (fun N => Filter.Eventually.of_forall fun y => by
        rw [norm_mul]
        exact mul_le_mul (hφ_bd _)
          (discreteKernel_det_bounds d m ℓ hℓ N (fun a => gridPos d ℓ hℓ N (cubeSnap d ℓ N (y a)))).2.2
          (norm_nonneg _) hM_φ_nn) ?_
    refine Filter.Eventually.of_forall fun y => ?_
    have hstep_tend : Tendsto (gridStep ℓ) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨Nat.ceil (ℓ / ε) + 1, fun N hN => ?_⟩
      unfold gridStep gridM
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      have h1 : ℓ / ε < ((N + 1 : ℕ) : ℝ) := by
        have hc := Nat.le_ceil (ℓ / ε)
        have hN' : (Nat.ceil (ℓ / ε) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        push_cast; linarith
      exact (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hε).mp h1 |>.trans_eq (mul_comm _ _))
    have hsnap_y : Tendsto (fun N => fun a : Fin n => gridPos d ℓ hℓ N (cubeSnap d ℓ N (y a)))
        atTop (𝓝 y) := by
      rw [tendsto_pi_nhds]
      intro a
      have hval : Tendsto (fun N => (gridPos d ℓ hℓ N (cubeSnap d ℓ N (y a))).1) atTop (𝓝 (y a).1) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hstep_tend) ε hε
        refine ⟨N₀, fun N hN => ?_⟩
        have hlt := hN₀ N hN
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold gridStep gridM; positivity)] at hlt
        exact lt_of_le_of_lt (dist_gridPos_cubeSnap_le d ℓ hℓ N (y a)) hlt
      have hind : Topology.IsInducing (Subtype.val : Cube d.toNat ℓ → Fin d.toNat → ℝ) :=
        Topology.IsInducing.subtypeVal
      exact hind.tendsto_nhds_iff.mpr hval
    have hφ_tend : Tendsto (fun N => φ (fun a => gridPos d ℓ hℓ N (cubeSnap d ℓ N (y a))))
        atTop (𝓝 (φ y)) :=
      hφ.continuousAt.tendsto.comp hsnap_y
    have hentry_tend : ∀ a b : Fin n,
        Tendsto (fun N => discreteKernel d m ℓ N (fun j =>
          (gridPos d ℓ hℓ N (cubeSnap d ℓ N (y a))).1 j -
          (gridPos d ℓ hℓ N (cubeSnap d ℓ N (y b))).1 j))
          atTop (𝓝 (fermiKernel d m (fun j => (y a).1 j - (y b).1 j))) := by
      intro a b
      set z : Fin d.toNat → ℝ := fun j => (y a).1 j - (y b).1 j
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp
        (discreteKernel_tendsto_fermiKernel d m ℓ hm hℓ z)) (ε / 2) (by linarith)
      set L_lip : ℝ := C₀ * ((d.toNat : ℝ) * Real.sqrt m)
      have hL_nn : 0 ≤ L_lip := by positivity
      have h2step : Tendsto (fun N => L_lip * (2 * gridStep ℓ N)) atTop (𝓝 0) := by
        simpa using (hstep_tend.const_mul 2).const_mul L_lip
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp h2step) (ε / 2) (by linarith)
      refine ⟨max N₁ N₂, fun N hN => ?_⟩
      set zN : Fin d.toNat → ℝ := fun j =>
        (gridPos d ℓ hℓ N (cubeSnap d ℓ N (y a))).1 j -
        (gridPos d ℓ hℓ N (cubeSnap d ℓ N (y b))).1 j
      have hdist_z : dist zN z ≤ 2 * gridStep ℓ N := by
        have hstep_nn : 0 ≤ gridStep ℓ N := by unfold gridStep gridM; positivity
        rw [dist_pi_le_iff (by linarith)]
        intro j
        rw [Real.dist_eq]
        have ha : |(gridPos d ℓ hℓ N (cubeSnap d ℓ N (y a))).1 j - (y a).1 j| ≤ gridStep ℓ N := by
          rw [← Real.dist_eq]
          exact le_trans (dist_le_pi_dist _ _ j) (dist_gridPos_cubeSnap_le d ℓ hℓ N (y a))
        have hb : |(gridPos d ℓ hℓ N (cubeSnap d ℓ N (y b))).1 j - (y b).1 j| ≤ gridStep ℓ N := by
          rw [← Real.dist_eq]
          exact le_trans (dist_le_pi_dist _ _ j) (dist_gridPos_cubeSnap_le d ℓ hℓ N (y b))
        have hsub : zN j - z j =
            ((gridPos d ℓ hℓ N (cubeSnap d ℓ N (y a))).1 j - (y a).1 j) -
            ((gridPos d ℓ hℓ N (cubeSnap d ℓ N (y b))).1 j - (y b).1 j) := by
          dsimp only [zN, z]; ring
        rw [hsub]
        have htri := abs_sub ((gridPos d ℓ hℓ N (cubeSnap d ℓ N (y a))).1 j - (y a).1 j)
          ((gridPos d ℓ hℓ N (cubeSnap d ℓ N (y b))).1 j - (y b).1 j)
        linarith
      have hlip : dist (discreteKernel d m ℓ N zN) (discreteKernel d m ℓ N z) ≤
          L_lip * (2 * gridStep ℓ N) := by
        rw [dist_eq_norm]
        exact le_trans (discreteKernel_lipschitz d m ℓ hm hℓ N zN z)
          (mul_le_mul_of_nonneg_left hdist_z hL_nn)
      have h2 := hN₂ N (le_trans (le_max_right _ _) hN)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold gridStep gridM; positivity)] at h2
      have h1 := hN₁ N (le_trans (le_max_left _ _) hN)
      exact lt_of_le_of_lt (dist_triangle _ (discreteKernel d m ℓ N z) _) (by linarith)
    have hdet_tend : Tendsto (fun N =>
        (Matrix.of fun a b : Fin n => discreteKernel d m ℓ N (fun j =>
          (gridPos d ℓ hℓ N (cubeSnap d ℓ N (y a))).1 j -
          (gridPos d ℓ hℓ N (cubeSnap d ℓ N (y b))).1 j)).det)
        atTop
        (𝓝 (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)).det) := by
      simp_rw [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
      refine tendsto_finset_sum Finset.univ fun σ _ => Tendsto.const_mul _ ?_
      exact tendsto_finset_prod Finset.univ fun a _ => hentry_tend (σ a) a
    exact hφ_tend.mul hdet_tend
  -- Prokhorov compactness on PointConfig d.toNat ℓ via monotone compact slices {ξ | ξ.1 ≤ M}
  let K : ℕ → Set (PointConfig d.toNat ℓ) := fun M => {ξ | ξ.1 ≤ M}
  have hK_comp : ∀ M, IsCompact (K M) := fun M => isCompact_le_slice d.toNat M hℓ.le
  have hK_mono : Monotone K := fun _ _ h _ hξ => le_trans hξ h
  let u : ℕ → ℝ≥0 := fun M => ⟨C₁ / ((M + 1 : ℕ) : ℝ), by positivity⟩
  have hu : Tendsto u atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    change Tendsto (fun M : ℕ => C₁ / ((M + 1 : ℕ) : ℝ)) atTop (𝓝 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨Nat.ceil (C₁ / ε) + 1, fun M hM => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have h1 : C₁ / ε < ((M + 1 : ℕ) : ℝ) := by
      have hc := Nat.le_ceil (C₁ / ε)
      have hM' : (Nat.ceil (C₁ / ε) + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      push_cast; linarith
    exact (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hε).mp h1 |>.trans_eq (mul_comm _ _))
  let S_tight : Set (FiniteMeasure (PointConfig d.toNat ℓ)) :=
    {ν | ν.mass ≤ 1 ∧ ∀ M, ν (K M)ᶜ ≤ u M}
  let S_prob : Set (FiniteMeasure (PointConfig d.toNat ℓ)) :=
    S_tight ∩ {ν | ν.mass = 1}
  have hS_comp : IsCompact S_prob :=
    (isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le (1 : ℝ≥0) hu hK_comp (Or.inr hK_mono)).inter_right
      (isClosed_eq (by fun_prop) (by fun_prop))
  have hmem_S : ∀ N : ℕ, (μs N).toFiniteMeasure ∈ S_prob := by
    intro N
    have hmass : (μs N).toFiniteMeasure.mass = 1 := by
      ext
      change ((μs N : Measure (PointConfig d.toNat ℓ)) Set.univ).toReal = 1
      simp [measure_univ]
    refine ⟨⟨hmass.le, fun M => ?_⟩, hmass⟩
    rw [← NNReal.coe_le_coe]
    change ((μs N : Measure (PointConfig d.toNat ℓ)) (K M)ᶜ).toReal ≤ C₁ / ((M + 1 : ℕ) : ℝ)
    have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hM1]
    have hmeas_c : MeasurableSet (K M)ᶜ := (isClopen_le_slice d.toNat M ℓ).1.measurableSet.compl
    have hind_int : Integrable ((K M)ᶜ.indicator (fun _ => ((M + 1 : ℕ) : ℝ)))
        (μs N : Measure (PointConfig d.toNat ℓ)) :=
      (integrable_const _).indicator hmeas_c
    have hmarkov : ∫ ξ, (K M)ᶜ.indicator (fun _ => ((M + 1 : ℕ) : ℝ)) ξ
        ∂(μs N : Measure (PointConfig d.toNat ℓ)) ≤
        ∫ ξ, (Nat.descFactorial ξ.1 1 : ℝ) ∂(μs N : Measure (PointConfig d.toNat ℓ)) := by
      refine integral_mono hind_int (hμs_desc N 1).1 fun ξ => ?_
      rw [Nat.descFactorial_one]
      by_cases hξ : ξ ∈ (K M)ᶜ
      · rw [Set.indicator_of_mem hξ]
        have hgt : M + 1 ≤ ξ.1 := by
          have : ¬ ξ.1 ≤ M := hξ
          omega
        exact Nat.cast_le.mpr hgt
      · rw [Set.indicator_of_notMem hξ]
        exact Nat.cast_nonneg _
    have hlhs : ∫ ξ, (K M)ᶜ.indicator (fun _ => ((M + 1 : ℕ) : ℝ)) ξ
        ∂(μs N : Measure (PointConfig d.toNat ℓ)) =
        ((μs N : Measure (PointConfig d.toNat ℓ)) (K M)ᶜ).toReal * ((M + 1 : ℕ) : ℝ) := by
      rw [integral_indicator hmeas_c, setIntegral_const, smul_eq_mul]
      rfl
    rw [hlhs] at hmarkov
    have h1 := (hμs_desc N 1).2
    rw [pow_one] at h1
    linarith
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hmem_map : S_prob ∈ (𝒰.map fun N => (μs N).toFiniteMeasure) := by
    rw [Ultrafilter.mem_map]
    exact Filter.univ_mem' hmem_S
  obtain ⟨νlim, hνlim_mem, hνlim_le⟩ :=
    isCompact_iff_ultrafilter_le_nhds'.mp hS_comp (𝒰.map fun N => (μs N).toFiniteMeasure) hmem_map
  have huniv : (νlim : Measure (PointConfig d.toNat ℓ)) Set.univ = 1 := by
    have h1 : νlim.mass = 1 := hνlim_mem.2
    have h2 := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h1
    change (((νlim : Measure (PointConfig d.toNat ℓ)) Set.univ).toNNReal : ℝ≥0∞) = (1 : ℝ≥0∞) at h2
    rwa [ENNReal.coe_toNNReal (measure_ne_top _ _)] at h2
  let μ : ProbabilityMeasure (PointConfig d.toNat ℓ) :=
    ⟨(νlim : Measure (PointConfig d.toNat ℓ)), ⟨huniv⟩⟩
  have hμ_fin : μ.toFiniteMeasure = νlim := FiniteMeasure.toMeasure_injective rfl
  have hconv_fin : Tendsto (fun N => (μs N).toFiniteMeasure) (𝒰 : Filter ℕ) (𝓝 μ.toFiniteMeasure) := by
    rw [hμ_fin, Tendsto, ← Ultrafilter.coe_map]
    exact hνlim_le
  have hconv_prob : Tendsto μs (𝒰 : Filter ℕ) (𝓝 μ) :=
    (ProbabilityMeasure.toFiniteMeasure_isEmbedding (PointConfig d.toNat ℓ)).tendsto_nhds_iff.mpr hconv_fin
  have hconv_bcf : ∀ F : PointConfig d.toNat ℓ →ᵇ ℝ,
      Tendsto (fun N => ∫ ξ, F ξ ∂(μs N : Measure (PointConfig d.toNat ℓ)))
        (𝒰 : Filter ℕ) (𝓝 (∫ ξ, F ξ ∂(μ : Measure (PointConfig d.toNat ℓ)))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv_prob
  -- Pass factorial-moment bounds to the ultrafilter limit μ via monotone truncation
  have hμ_desc : ∀ r : ℕ,
      Integrable (fun ξ => (Nat.descFactorial ξ.1 r : ℝ)) (μ : Measure (PointConfig d.toNat ℓ)) ∧
      ∫ ξ, (Nat.descFactorial ξ.1 r : ℝ) ∂(μ : Measure (PointConfig d.toNat ℓ)) ≤ C₁ ^ r := by
    intro r
    let gTrunc : ℕ → PointConfig d.toNat ℓ →ᵇ ℝ := fun M =>
      ⟨⟨fun ξ => if ξ.1 ≤ M then (Nat.descFactorial ξ.1 r : ℝ) else 0, by
        rw [continuous_sigma_iff]
        intro k
        exact continuous_const (y := if k ≤ M then (Nat.descFactorial k r : ℝ) else 0)⟩, (M : ℝ) ^ r, fun ξ₁ ξ₂ => by
        rw [Real.dist_eq, abs_le]
        have hbd : ∀ ξ : PointConfig d.toNat ℓ,
            0 ≤ (if ξ.1 ≤ M then (Nat.descFactorial ξ.1 r : ℝ) else 0) ∧
            (if ξ.1 ≤ M then (Nat.descFactorial ξ.1 r : ℝ) else 0) ≤ (M : ℝ) ^ r := fun ξ => by
          split_ifs with hξ
          · refine ⟨Nat.cast_nonneg _, ?_⟩
            have h1 : Nat.descFactorial ξ.1 r ≤ M ^ r :=
              le_trans (nat_descFactorial_le_pow_self ξ.1 r) (Nat.pow_le_pow_left hξ r)
            exact_mod_cast h1
          · exact ⟨le_rfl, pow_nonneg (Nat.cast_nonneg _) r⟩
        have h1 := hbd ξ₁
        have h2 := hbd ξ₂
        constructor <;> linarith⟩
    have htrunc_le : ∀ M : ℕ,
        ∫ ξ, gTrunc M ξ ∂(μ : Measure (PointConfig d.toNat ℓ)) ≤ C₁ ^ r := by
      intro M
      refine le_of_tendsto (hconv_bcf (gTrunc M)) (Filter.Eventually.of_forall fun N => ?_)
      have hgt_int : Integrable (fun ξ => gTrunc M ξ) (μs N : Measure (PointConfig d.toNat ℓ)) :=
        (integrable_const ‖gTrunc M‖).mono' (gTrunc M).continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ => (gTrunc M).norm_coe_le_norm ξ)
      calc ∫ ξ, gTrunc M ξ ∂(μs N : Measure (PointConfig d.toNat ℓ))
          ≤ ∫ ξ, (Nat.descFactorial ξ.1 r : ℝ) ∂(μs N : Measure (PointConfig d.toNat ℓ)) :=
            integral_mono hgt_int (hμs_desc N r).1 fun ξ => by
              change (if ξ.1 ≤ M then (Nat.descFactorial ξ.1 r : ℝ) else 0) ≤ _
              split_ifs
              · exact le_rfl
              · exact Nat.cast_nonneg _
        _ ≤ C₁ ^ r := (hμs_desc N r).2
    have hg_cont : Continuous fun ξ : PointConfig d.toNat ℓ => (Nat.descFactorial ξ.1 r : ℝ) := by
      rw [continuous_sigma_iff]
      intro k
      dsimp only
      exact continuous_const
    have hmono : Monotone fun M ξ => ENNReal.ofReal (gTrunc M ξ) := by
      intro M₁ M₂ hM ξ
      refine ENNReal.ofReal_le_ofReal ?_
      change (if ξ.1 ≤ M₁ then (Nat.descFactorial ξ.1 r : ℝ) else 0) ≤
        if ξ.1 ≤ M₂ then (Nat.descFactorial ξ.1 r : ℝ) else 0
      split_ifs with h1 h2
      · exact le_rfl
      · omega
      · exact Nat.cast_nonneg _
      · exact le_rfl
    have hsup : (fun ξ : PointConfig d.toNat ℓ => ‖(Nat.descFactorial ξ.1 r : ℝ)‖ₑ) =
        fun ξ => ⨆ M : ℕ, ENNReal.ofReal (gTrunc M ξ) := by
      funext ξ
      have hen : ‖(Nat.descFactorial ξ.1 r : ℝ)‖ₑ = ENNReal.ofReal (Nat.descFactorial ξ.1 r : ℝ) :=
        Real.enorm_eq_ofReal (Nat.cast_nonneg _)
      rw [hen]
      refine le_antisymm ?_ (iSup_le fun M => ENNReal.ofReal_le_ofReal ?_)
      · refine le_iSup_of_le ξ.1 ?_
        change ENNReal.ofReal (Nat.descFactorial ξ.1 r : ℝ) ≤
          ENNReal.ofReal (if ξ.1 ≤ ξ.1 then (Nat.descFactorial ξ.1 r : ℝ) else 0)
        simp
      · change (if ξ.1 ≤ M then (Nat.descFactorial ξ.1 r : ℝ) else 0) ≤ _
        split_ifs
        · exact le_rfl
        · exact Nat.cast_nonneg _
    have hfin : HasFiniteIntegral (fun ξ : PointConfig d.toNat ℓ => (Nat.descFactorial ξ.1 r : ℝ))
        (μ : Measure (PointConfig d.toNat ℓ)) := by
      change (∫⁻ ξ, ‖(Nat.descFactorial ξ.1 r : ℝ)‖ₑ ∂(μ : Measure (PointConfig d.toNat ℓ))) < ⊤
      rw [hsup, MeasureTheory.lintegral_iSup (f := fun M ξ => ENNReal.ofReal (gTrunc M ξ))
        (fun M => ENNReal.measurable_ofReal.comp (gTrunc M).continuous.measurable) hmono]
      refine lt_of_le_of_lt (iSup_le (a := ENNReal.ofReal (C₁ ^ r)) fun M => ?_) ENNReal.ofReal_lt_top
      have hgt_int : Integrable (fun ξ => gTrunc M ξ) (μ : Measure (PointConfig d.toNat ℓ)) :=
        (integrable_const ‖gTrunc M‖).mono' (gTrunc M).continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ => (gTrunc M).norm_coe_le_norm ξ)
      have hgt_nn : 0 ≤ᵐ[(μ : Measure (PointConfig d.toNat ℓ))] fun ξ => gTrunc M ξ :=
        Filter.Eventually.of_forall fun ξ => by
          change 0 ≤ if ξ.1 ≤ M then (Nat.descFactorial ξ.1 r : ℝ) else 0
          split_ifs
          · exact Nat.cast_nonneg _
          · exact le_rfl
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hgt_int hgt_nn]
      exact ENNReal.ofReal_le_ofReal (htrunc_le M)
    have hint : Integrable (fun ξ => (Nat.descFactorial ξ.1 r : ℝ))
        (μ : Measure (PointConfig d.toNat ℓ)) :=
      ⟨hg_cont.aestronglyMeasurable, hfin⟩
    have hlim_g : Tendsto (fun M => ∫ ξ, gTrunc M ξ ∂(μ : Measure (PointConfig d.toNat ℓ)))
        atTop (𝓝 (∫ ξ, (Nat.descFactorial ξ.1 r : ℝ) ∂(μ : Measure (PointConfig d.toNat ℓ)))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun ξ => (Nat.descFactorial ξ.1 r : ℝ))
        (fun M => (gTrunc M).continuous.aestronglyMeasurable) hint
        (fun M => Filter.Eventually.of_forall fun ξ => by
          change ‖if ξ.1 ≤ M then (Nat.descFactorial ξ.1 r : ℝ) else 0‖ ≤ _
          split_ifs
          · rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          · rw [norm_zero]; exact Nat.cast_nonneg _)
        (Filter.Eventually.of_forall fun ξ =>
          tendsto_atTop_of_eventually_const (i₀ := ξ.1) fun M hM => by
            change (if ξ.1 ≤ M then (Nat.descFactorial ξ.1 r : ℝ) else 0) = _
            rw [if_pos hM])
    exact ⟨hint, le_of_tendsto hlim_g (Filter.Eventually.of_forall htrunc_le)⟩
  -- Verify IsDeterminantalProcess d m ℓ μ
  refine ⟨μ, fun n hn φ hφ => ?_⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  set M_φ : ℝ := max 0 M₀
  have hM_φ_nn : 0 ≤ M_φ := le_max_left 0 M₀
  have hφ_bd : ∀ y : Fin n → Cube d.toNat ℓ, ‖φ y‖ ≤ M_φ := fun y =>
    le_trans (hM₀ y (Set.mem_univ y)) (le_max_right 0 M₀)
  have hfac_bd : ∀ ξ : PointConfig d.toNat ℓ,
      ‖factorialSum φ ξ‖ ≤ M_φ * (Nat.descFactorial ξ.1 n : ℝ) := fun ⟨k, q⟩ =>
    Quotient.inductionOn q fun x => by
      change ‖∑ g : Fin n ↪ Fin k, φ (x ∘ g)‖ ≤ M_φ * (Nat.descFactorial k n : ℝ)
      calc ‖∑ g : Fin n ↪ Fin k, φ (x ∘ g)‖
          ≤ ∑ g : Fin n ↪ Fin k, ‖φ (x ∘ g)‖ := norm_sum_le _ _
        _ ≤ ∑ _g : Fin n ↪ Fin k, M_φ := Finset.sum_le_sum fun g _ => hφ_bd (x ∘ g)
        _ = M_φ * (Nat.descFactorial k n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
              Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hint_μ : Integrable (factorialSum φ) (μ : Measure (PointConfig d.toNat ℓ)) :=
    ((hμ_desc n).1.const_mul M_φ).mono' (factorialSum_continuous φ hφ).aestronglyMeasurable
      (Filter.Eventually.of_forall hfac_bd)
  refine ⟨hint_μ, ?_⟩
  set L_target : ℂ :=
    ∫ y : Fin n → Cube d.toNat ℓ,
      φ y * (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)).det
      ∂(Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ)
  have hreal_pass : ∀ (F : PointConfig d.toNat ℓ → ℝ) (L : ℝ),
      Continuous F →
      (∀ ξ, |F ξ| ≤ M_φ * (Nat.descFactorial ξ.1 n : ℝ)) →
      Tendsto (fun N => ∫ ξ, F ξ ∂(μs N : Measure (PointConfig d.toNat ℓ))) atTop (𝓝 L) →
      ∫ ξ, F ξ ∂(μ : Measure (PointConfig d.toNat ℓ)) = L := by
    intro F L hF_cont hF_bd hF_tend
    have hdiff_le : ∀ ε : ℝ, 0 < ε → |∫ ξ, F ξ ∂(μ : Measure (PointConfig d.toNat ℓ)) - L| ≤ ε := by
      intro ε hε
      set M : ℕ := n + Nat.ceil (3 * (M_φ * C₁ ^ (n + 1) + 1) / ε) + 1
      have hM_ge : n ≤ M := by omega
      have hM_den_pos : (0 : ℝ) < ((M + 1 - n : ℕ) : ℝ) := by
        have : 0 < M + 1 - n := by omega
        exact Nat.cast_pos.mpr this
      have htail_eps : M_φ * C₁ ^ (n + 1) / ((M + 1 - n : ℕ) : ℝ) < ε / 3 := by
        have h1 : 3 * (M_φ * C₁ ^ (n + 1) + 1) / ε < ((M + 1 - n : ℕ) : ℝ) := by
          have hc := Nat.le_ceil (3 * (M_φ * C₁ ^ (n + 1) + 1) / ε)
          have hnat : Nat.ceil (3 * (M_φ * C₁ ^ (n + 1) + 1) / ε) + 1 < M + 1 - n := by omega
          have hcast : (Nat.ceil (3 * (M_φ * C₁ ^ (n + 1) + 1) / ε) + 1 : ℝ) < ((M + 1 - n : ℕ) : ℝ) := by
            exact_mod_cast hnat
          linarith
        have h2 : 3 * (M_φ * C₁ ^ (n + 1) + 1) < ((M + 1 - n : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp h1
        rw [div_lt_iff₀ hM_den_pos]
        linarith
      let F_M : PointConfig d.toNat ℓ →ᵇ ℝ :=
        ⟨⟨fun ξ => if ξ.1 ≤ M then F ξ else 0, by
          rw [continuous_sigma_iff]
          intro k
          by_cases hk : k ≤ M
          · have heq : (fun q => if k ≤ M then F ⟨k, q⟩ else 0) = fun q => F ⟨k, q⟩ := by
              funext q; simp [hk]
            rw [heq]
            exact hF_cont.comp continuous_sigmaMk
          · have heq : (fun q => if k ≤ M then F ⟨k, q⟩ else 0) = fun _ => (0 : ℝ) := by
              funext q; simp [hk]
            rw [heq]
            exact continuous_const⟩, 2 * (M_φ * (M : ℝ) ^ n), fun ξ₁ ξ₂ => by
          have hbd1 : ∀ ξ : PointConfig d.toNat ℓ,
              |if ξ.1 ≤ M then F ξ else 0| ≤ M_φ * (M : ℝ) ^ n := fun ξ => by
            split_ifs with hξ
            · refine le_trans (hF_bd ξ) (mul_le_mul_of_nonneg_left ?_ hM_φ_nn)
              have h1 : Nat.descFactorial ξ.1 n ≤ M ^ n :=
                le_trans (nat_descFactorial_le_pow_self ξ.1 n) (Nat.pow_le_pow_left hξ n)
              exact_mod_cast h1
            · rw [abs_zero]; positivity
          rw [Real.dist_eq]
          have htri := abs_sub (if ξ₁.1 ≤ M then F ξ₁ else 0) (if ξ₂.1 ≤ M then F ξ₂ else 0)
          linarith [hbd1 ξ₁, hbd1 ξ₂]⟩
      have htail_any : ∀ (ν : ProbabilityMeasure (PointConfig d.toNat ℓ)),
          Integrable (fun ξ => (Nat.descFactorial ξ.1 n : ℝ)) (ν : Measure (PointConfig d.toNat ℓ)) →
          Integrable (fun ξ => (Nat.descFactorial ξ.1 (n + 1) : ℝ)) (ν : Measure (PointConfig d.toNat ℓ)) →
          ∫ ξ, (Nat.descFactorial ξ.1 (n + 1) : ℝ) ∂(ν : Measure (PointConfig d.toNat ℓ)) ≤ C₁ ^ (n + 1) →
          |∫ ξ, F ξ ∂(ν : Measure (PointConfig d.toNat ℓ)) -
            ∫ ξ, F_M ξ ∂(ν : Measure (PointConfig d.toNat ℓ))| ≤
            M_φ * C₁ ^ (n + 1) / ((M + 1 - n : ℕ) : ℝ) := by
        intro ν hνn hνn1 hν_bd
        have hF_int : Integrable F (ν : Measure (PointConfig d.toNat ℓ)) :=
          (hνn.const_mul M_φ).mono' hF_cont.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hF_bd ξ)
        have hFM_int : Integrable (fun ξ => F_M ξ) (ν : Measure (PointConfig d.toNat ℓ)) :=
          (integrable_const ‖F_M‖).mono' F_M.continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ξ => F_M.norm_coe_le_norm ξ)
        rw [← integral_sub hF_int hFM_int, ← Real.norm_eq_abs]
        calc ‖∫ ξ, (F ξ - F_M ξ) ∂(ν : Measure (PointConfig d.toNat ℓ))‖
            ≤ ∫ ξ, ‖F ξ - F_M ξ‖ ∂(ν : Measure (PointConfig d.toNat ℓ)) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ ξ, (M_φ / ((M + 1 - n : ℕ) : ℝ)) * (Nat.descFactorial ξ.1 (n + 1) : ℝ)
                ∂(ν : Measure (PointConfig d.toNat ℓ)) := by
              refine integral_mono (hF_int.sub hFM_int).norm (hνn1.const_mul _) fun ξ => ?_
              change ‖F ξ - if ξ.1 ≤ M then F ξ else 0‖ ≤ _
              by_cases hξ : ξ.1 ≤ M
              · rw [if_pos hξ, sub_self, norm_zero]
                positivity
              · rw [if_neg hξ, sub_zero, Real.norm_eq_abs]
                have hgt : M + 1 ≤ ξ.1 := by omega
                have hdesc : (M + 1 - n) * Nat.descFactorial ξ.1 n ≤ Nat.descFactorial ξ.1 (n + 1) := by
                  rw [Nat.descFactorial_succ]
                  exact Nat.mul_le_mul_right _ (by omega)
                have hdescR : ((M + 1 - n : ℕ) : ℝ) * (Nat.descFactorial ξ.1 n : ℝ) ≤
                    (Nat.descFactorial ξ.1 (n + 1) : ℝ) := by exact_mod_cast hdesc
                have hdiv : (Nat.descFactorial ξ.1 n : ℝ) ≤
                    (Nat.descFactorial ξ.1 (n + 1) : ℝ) / ((M + 1 - n : ℕ) : ℝ) :=
                  (le_div_iff₀ hM_den_pos).mpr (by linarith)
                calc |F ξ| ≤ M_φ * (Nat.descFactorial ξ.1 n : ℝ) := hF_bd ξ
                  _ ≤ M_φ * ((Nat.descFactorial ξ.1 (n + 1) : ℝ) / ((M + 1 - n : ℕ) : ℝ)) :=
                      mul_le_mul_of_nonneg_left hdiv hM_φ_nn
                  _ = (M_φ / ((M + 1 - n : ℕ) : ℝ)) * (Nat.descFactorial ξ.1 (n + 1) : ℝ) := by ring
          _ = (M_φ / ((M + 1 - n : ℕ) : ℝ)) *
                ∫ ξ, (Nat.descFactorial ξ.1 (n + 1) : ℝ) ∂(ν : Measure (PointConfig d.toNat ℓ)) :=
              integral_const_mul _ _
          _ ≤ (M_φ / ((M + 1 - n : ℕ) : ℝ)) * C₁ ^ (n + 1) :=
              mul_le_mul_of_nonneg_left hν_bd (by positivity)
          _ = M_φ * C₁ ^ (n + 1) / ((M + 1 - n : ℕ) : ℝ) := by ring
      have hU_ev1 : ∀ᶠ N in (𝒰 : Filter ℕ),
          |∫ ξ, F_M ξ ∂(μs N : Measure (PointConfig d.toNat ℓ)) -
            ∫ ξ, F_M ξ ∂(μ : Measure (PointConfig d.toNat ℓ))| < ε / 6 := by
        have h1 := (hconv_bcf F_M).eventually (Metric.ball_mem_nhds _ (show (0 : ℝ) < ε / 6 by linarith))
        filter_upwards [h1] with N hN
        simpa [Metric.mem_ball, Real.dist_eq] using hN
      have hU_ev2 : ∀ᶠ N in (𝒰 : Filter ℕ),
          |∫ ξ, F ξ ∂(μs N : Measure (PointConfig d.toNat ℓ)) - L| < ε / 6 := by
        have h1 := (hF_tend.mono_left h𝒰_le).eventually
          (Metric.ball_mem_nhds L (show (0 : ℝ) < ε / 6 by linarith))
        filter_upwards [h1] with N hN
        simpa [Metric.mem_ball, Real.dist_eq] using hN
      obtain ⟨N, hN1, hN2⟩ := (hU_ev1.and hU_ev2).exists
      have htμ := htail_any μ (hμ_desc n).1 (hμ_desc (n + 1)).1 (hμ_desc (n + 1)).2
      have htN := htail_any (μs N) (hμs_desc N n).1 (hμs_desc N (n + 1)).1 (hμs_desc N (n + 1)).2
      have htri1 := abs_sub_le
        (∫ ξ, F ξ ∂(μ : Measure (PointConfig d.toNat ℓ)))
        (∫ ξ, F_M ξ ∂(μ : Measure (PointConfig d.toNat ℓ))) L
      have htri2 := abs_sub_le
        (∫ ξ, F_M ξ ∂(μ : Measure (PointConfig d.toNat ℓ)))
        (∫ ξ, F_M ξ ∂(μs N : Measure (PointConfig d.toNat ℓ))) L
      have htri3 := abs_sub_le
        (∫ ξ, F_M ξ ∂(μs N : Measure (PointConfig d.toNat ℓ)))
        (∫ ξ, F ξ ∂(μs N : Measure (PointConfig d.toNat ℓ))) L
      have hN1' : |∫ ξ, F_M ξ ∂(μ : Measure (PointConfig d.toNat ℓ)) -
          ∫ ξ, F_M ξ ∂(μs N : Measure (PointConfig d.toNat ℓ))| < ε / 6 := by
        rwa [abs_sub_comm]
      have htN' : |∫ ξ, F_M ξ ∂(μs N : Measure (PointConfig d.toNat ℓ)) -
          ∫ ξ, F ξ ∂(μs N : Measure (PointConfig d.toNat ℓ))| ≤
          M_φ * C₁ ^ (n + 1) / ((M + 1 - n : ℕ) : ℝ) := by
        rwa [abs_sub_comm]
      linarith
    by_contra hne
    have hpos : 0 < |∫ ξ, F ξ ∂(μ : Measure (PointConfig d.toNat ℓ)) - L| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    have hlt := hdiff_le (|∫ ξ, F ξ ∂(μ : Measure (PointConfig d.toNat ℓ)) - L| / 2) (by linarith)
    linarith
  apply Complex.ext
  · change Complex.reCLM (∫ ξ, factorialSum φ ξ ∂(μ : Measure (PointConfig d.toNat ℓ))) = L_target.re
    rw [← Complex.reCLM.integral_comp_comm hint_μ]
    refine hreal_pass (fun ξ => (factorialSum φ ξ).re) L_target.re
      (Complex.continuous_re.comp (factorialSum_continuous φ hφ))
      (fun ξ => le_trans (Complex.abs_re_le_norm _) (hfac_bd ξ)) ?_
    have hre_tend := (Complex.continuous_re.tendsto L_target).comp (hμs_mom_tend n φ hφ)
    refine hre_tend.congr fun N => ?_
    exact (Complex.reCLM.integral_comp_comm (hμs N n φ).1).symm
  · change Complex.imCLM (∫ ξ, factorialSum φ ξ ∂(μ : Measure (PointConfig d.toNat ℓ))) = L_target.im
    rw [← Complex.imCLM.integral_comp_comm hint_μ]
    refine hreal_pass (fun ξ => (factorialSum φ ξ).im) L_target.im
      (Complex.continuous_im.comp (factorialSum_continuous φ hφ))
      (fun ξ => le_trans (Complex.abs_im_le_norm _) (hfac_bd ξ)) ?_
    have him_tend := (Complex.continuous_im.tendsto L_target).comp (hμs_mom_tend n φ hφ)
    refine him_tend.congr fun N => ?_
    exact (Complex.imCLM.integral_comp_comm (hμs N n φ).1).symm

/-- Existence and uniqueness of the determinantal process for positive energy and window size. -/
theorem dpp_exists_unique_proved (d : Dim) (m ℓ : ℝ) (hm : 0 < m) (hℓ : 0 < ℓ) :
    ∃! μ : ProbabilityMeasure (PointConfig d.toNat ℓ), IsDeterminantalProcess d m ℓ μ := by
  obtain ⟨μ, hμ⟩ := dpp_exists d m ℓ hm hℓ
  exact ⟨μ, hμ, fun ν hν => dpp_unique d m ℓ hm hℓ ν μ hν hμ⟩

private lemma fermiKernel_det_integral_pos (d : Dim) (m ℓ : ℝ) (hm : 0 < m) (hℓ : 0 < ℓ)
    (n : ℕ) (hn : 1 ≤ n) :
    0 < ∫ y : Fin n → Cube d.toNat ℓ,
      (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)).det.re
      ∂(Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ) := by
  haveI : IsFiniteMeasure (cubeMeasure d.toNat ℓ) := isFiniteMeasure_cubeMeasure d.toNat hℓ.le
  haveI : BorelSpace (Cube d.toNat ℓ) := borelSpace_cube d.toNat ℓ
  haveI : SecondCountableTopology (Cube d.toNat ℓ) := secondCountableTopology_cube d.toNat ℓ
  have hd_pos : 0 < d.toNat := by cases d <;> simp [Dim.toNat]
  let j₀ : Fin d.toNat := ⟨0, hd_pos⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let t : Fin n → ℝ := fun a => (a : ℝ) * (ℓ / (4 * (n : ℝ)))
  have ht_bd : ∀ a : Fin n, 0 ≤ t a ∧ t a ≤ ℓ / 4 := by
    intro a
    dsimp only [t]
    constructor
    · positivity
    · have ha : (a : ℝ) ≤ (n : ℝ) := le_of_lt (Nat.cast_lt.mpr a.2)
      calc (a : ℝ) * (ℓ / (4 * (n : ℝ)))
          ≤ (n : ℝ) * (ℓ / (4 * (n : ℝ))) := mul_le_mul_of_nonneg_right ha (by positivity)
        _ = ℓ / 4 := by field_simp [hn_pos.ne']
  let y₀ : Fin n → Cube d.toNat ℓ := fun a =>
    ⟨fun j => if j = j₀ then t a else 0, fun j => by
      dsimp only
      split_ifs
      · rw [abs_of_nonneg (ht_bd a).1]; linarith [(ht_bd a).2]
      · rw [abs_zero]; linarith⟩
  let K : (Fin n → Cube d.toNat ℓ) → Matrix (Fin n) (Fin n) ℂ := fun y =>
    Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)
  have hKy₀_pos : 0 < (K y₀).det.re := by
    have hK : (K y₀).PosSemidef := fermiKernel_matrix_posSemidef d m ℓ y₀
    have hH : (K y₀).IsHermitian := hK.isHermitian
    have hdet : (K y₀).det.re = ∏ i : Fin n, hH.eigenvalues i := by
      have hd : (K y₀).det = ((∏ i : Fin n, hH.eigenvalues i : ℝ) : ℂ) := by
        rw [hH.det_eq_prod_eigenvalues, Complex.ofReal_prod]
        rfl
      rw [hd, Complex.ofReal_re]
    rw [hdet]
    refine Finset.prod_pos fun i _ => ?_
    have hnn := posSemidef_eigenvalues_nonneg hK i
    refine lt_of_le_of_ne hnn ?_
    intro h0
    set c : Fin n → ℂ := ⇑(hH.eigenvectorBasis i)
    have hnorm : star c ⬝ᵥ c = 1 := by
      have h1 : ⟪hH.eigenvectorBasis i, hH.eigenvectorBasis i⟫_ℂ = 1 := by
        rw [orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i i]
        simp
      rw [← h1, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [RCLike.inner_apply]
      simp [c, mul_comm]
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, dotProduct_zero] at hnorm
      exact zero_ne_one hnorm
    have hquad0 : star c ⬝ᵥ (K y₀ *ᵥ c) = 0 := by
      dsimp only [c]
      rw [hH.mulVec_eigenvectorBasis i, ← h0, zero_smul, dotProduct_zero]
    dsimp only [K] at hquad0
    rw [fermiKernel_quad_eq] at hquad0
    have hint0 : ∫ p : Mom d.toNat,
        (if ‖p‖ ^ 2 < m then
          ‖∑ b : Fin n, c b * Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, p j * (y₀ b).1 j : ℝ) : ℂ)))‖ ^ 2
        else 0) ∂(HubbardPlane.momMeasure d.toNat) = 0 := by
      have := congrArg Complex.re hquad0
      simpa using this
    let S : Mom d.toNat → ℂ := fun p =>
      ∑ b : Fin n, c b * Complex.exp (-(Complex.I * ((∑ j : Fin d.toNat, p j * (y₀ b).1 j : ℝ) : ℂ)))
    have hS_cont : Continuous S :=
      continuous_finset_sum Finset.univ fun b _ =>
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_finset_sum Finset.univ fun j _ =>
              (mom_coord_continuous d.toNat j).mul continuous_const))).neg)
    have hS_int : Integrable (fun p : Mom d.toNat => if ‖p‖ ^ 2 < m then ‖S p‖ ^ 2 else 0)
        (HubbardPlane.momMeasure d.toNat) := by
      have hs : MeasurableSet {p : Mom d.toNat | ‖p‖ ^ 2 < m} :=
        (isOpen_Iio.preimage (continuous_norm.pow 2)).measurableSet
      have hmeas : AEStronglyMeasurable (fun p : Mom d.toNat => if ‖p‖ ^ 2 < m then ‖S p‖ ^ 2 else 0)
          (HubbardPlane.momMeasure d.toNat) := by
        change AEStronglyMeasurable (Set.indicator {p : Mom d.toNat | ‖p‖ ^ 2 < m} _) _
        exact ((hS_cont.norm.pow 2).measurable.indicator hs).aestronglyMeasurable
      set M_c : ℝ := ∑ b : Fin n, ‖c b‖
      have hS_bd : ∀ p : Mom d.toNat, ‖S p‖ ≤ M_c := fun p => by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => ?_)
        rw [norm_mul, Complex.norm_exp]
        simp
      refine ((momMeasure_indicator_ball_integrable d m).const_mul (M_c ^ 2)).mono' hmeas
        (Filter.Eventually.of_forall fun p => ?_)
      by_cases hp : ‖p‖ ^ 2 < m
      · simp only [hp, ↓reduceIte, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖S p‖)]
        have hmem : p ∈ Metric.closedBall (0 : Mom d.toNat) (Real.sqrt m) := by
          rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg p)]
          exact Real.sqrt_le_sqrt hp.le
        rw [Set.indicator_of_mem hmem, mul_one]
        exact pow_le_pow_left₀ (norm_nonneg _) (hS_bd p) 2
      · simp only [hp, ↓reduceIte, norm_zero]
        exact mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) p)
    have hS_zero : ∀ p : Mom d.toNat, ‖p‖ ^ 2 < m → S p = 0 := by
      intro p₀ hp₀
      by_contra hne
      have hpos : 0 < ‖S p₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      set η : ℝ := ‖S p₀‖ ^ 2 / 2
      have hη : 0 < η := by positivity
      let W : Set (Mom d.toNat) := {p | ‖p‖ ^ 2 < m ∧ η < ‖S p‖ ^ 2}
      have hW_open : IsOpen W :=
        (isOpen_Iio.preimage (continuous_norm.pow 2)).inter
          (isOpen_Ioi.preimage (hS_cont.norm.pow 2))
      have hp₀W : p₀ ∈ W := ⟨hp₀, by dsimp only [η]; linarith⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW_open p₀ hp₀W
      have hvol_pos : 0 < volume (Metric.ball p₀ r) :=
        Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)
      have hvol_lt : volume (Metric.ball p₀ r) < ⊤ :=
        lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall p₀ r).measure_lt_top
      have hmom_pos : 0 < HubbardPlane.momMeasure d.toNat (Metric.ball p₀ r) := by
        unfold HubbardPlane.momMeasure
        rw [Measure.smul_apply, smul_eq_mul]
        refine ENNReal.mul_pos ?_ hvol_pos.ne'
        exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos (by positivity) _))).ne'
      have hmom_lt : HubbardPlane.momMeasure d.toNat (Metric.ball p₀ r) < ⊤ := by
        unfold HubbardPlane.momMeasure
        rw [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_lt
      have htoReal_pos : 0 < (HubbardPlane.momMeasure d.toNat (Metric.ball p₀ r)).toReal :=
        ENNReal.toReal_pos hmom_pos.ne' hmom_lt.ne
      have hind_int : Integrable ((Metric.ball p₀ r).indicator (fun _ => η))
          (HubbardPlane.momMeasure d.toNat) := by
        have h1 : IntegrableOn (fun _ : Mom d.toNat => η) (Metric.ball p₀ r) volume :=
          (continuousOn_const.integrableOn_compact (isCompact_closedBall p₀ r)).mono_set
            Metric.ball_subset_closedBall
        exact (h1.integrable_indicator Metric.isOpen_ball.measurableSet).smul_measure
          ENNReal.ofReal_ne_top
      have hle_int : ∫ p : Mom d.toNat, (Metric.ball p₀ r).indicator (fun _ => η) p
          ∂(HubbardPlane.momMeasure d.toNat) ≤
          ∫ p : Mom d.toNat, (if ‖p‖ ^ 2 < m then ‖S p‖ ^ 2 else 0)
          ∂(HubbardPlane.momMeasure d.toNat) := by
        refine integral_mono hind_int hS_int fun p => ?_
        by_cases hpb : p ∈ Metric.ball p₀ r
        · have hpW := hball hpb
          rw [Set.indicator_of_mem hpb, if_pos hpW.1]
          exact hpW.2.le
        · rw [Set.indicator_of_notMem hpb]
          split_ifs <;> positivity
      have hlhs : ∫ p : Mom d.toNat, (Metric.ball p₀ r).indicator (fun _ => η) p
          ∂(HubbardPlane.momMeasure d.toNat) =
          (HubbardPlane.momMeasure d.toNat (Metric.ball p₀ r)).toReal * η := by
        rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul]
        rfl
      rw [hlhs, hint0] at hle_int
      linarith [mul_pos htoReal_pos hη]
    set δ : ℝ := min (Real.sqrt m / (2 * (n : ℝ))) (1 / (ℓ + 1))
    have hδ_pos : 0 < δ := lt_min (div_pos (Real.sqrt_pos.mpr hm) (by positivity)) (by positivity)
    let ω : Fin n → ℂ := fun a => Complex.exp (-(Complex.I * ((δ * t a : ℝ) : ℂ)))
    have hω_inj : Function.Injective ω := by
      intro a b hab
      dsimp only [ω] at hab
      obtain ⟨z, hz⟩ := Complex.exp_eq_exp_iff_exists_int.mp hab
      have him := congrArg Complex.im hz
      simp at him
      have hdiff : (z : ℝ) * (2 * Real.pi) = δ * (t b - t a) := by
        ring_nf at him ⊢
        linarith
      have hδℓ : δ * (ℓ / 4) < 1 / 4 := by
        have h1 : δ ≤ 1 / (ℓ + 1) := min_le_right _ _
        have h2 : (1 / (ℓ + 1)) * (ℓ / 4) < 1 / 4 := by
          rw [div_mul_div_comm, one_mul, div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
      have hbd_diff : |δ * (t b - t a)| < 1 / 2 := by
        rw [abs_lt]
        have ha := ht_bd a
        have hb := ht_bd b
        constructor <;> nlinarith
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hz_abs : |(z : ℝ)| < 1 := by
        have h1 : |(z : ℝ)| * (2 * Real.pi) < 1 / 2 := by
          rw [← abs_of_pos (show (0 : ℝ) < 2 * Real.pi by linarith), ← abs_mul, hdiff]
          exact hbd_diff
        nlinarith [abs_nonneg (z : ℝ)]
      have hz0 : z = 0 := by
        rw [← Int.cast_abs] at hz_abs
        have h1 : |z| < 1 := by exact_mod_cast hz_abs
        have h2 := abs_lt.mp h1
        omega
      rw [hz0, Int.cast_zero, zero_mul] at hdiff
      have ht_eq : t a = t b := by
        have := (mul_eq_zero.mp hdiff.symm).resolve_left hδ_pos.ne'
        linarith
      have hcoef : 0 < ℓ / (4 * (n : ℝ)) := by positivity
      have ha_eq : (a : ℝ) = (b : ℝ) := mul_right_cancel₀ hcoef.ne' ht_eq
      exact Fin.ext (by exact_mod_cast ha_eq)
    have hVm_mul : (Matrix.vandermonde ω)ᵀ *ᵥ c = 0 := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
        Pi.zero_apply]
      let pk : Mom d.toNat := WithLp.toLp 2 fun j => if j = j₀ then (k : ℝ) * δ else 0
      have hpk_norm : ‖pk‖ ^ 2 < m := by
        have hsq : ‖pk‖ ^ 2 = ((k : ℝ) * δ) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.sum_eq_single j₀]
          · change ⟪(if j₀ = j₀ then (k : ℝ) * δ else 0),
                (if j₀ = j₀ then (k : ℝ) * δ else 0)⟫_ℝ = ((k : ℝ) * δ) ^ 2
            simp [RCLike.inner_apply, sq, abs_of_pos hδ_pos]
          · intro j _ hne
            change ⟪(if j = j₀ then (k : ℝ) * δ else 0),
                (if j = j₀ then (k : ℝ) * δ else 0)⟫_ℝ = 0
            simp [RCLike.inner_apply, hne]
          · intro h
            exact absurd (Finset.mem_univ j₀) h
        rw [hsq]
        have hklt : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k.2
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg (k : ℕ)
        have hδm : δ ≤ Real.sqrt m / (2 * (n : ℝ)) := min_le_left _ _
        have hlt1 : (k : ℝ) * δ < Real.sqrt m / 2 := by
          calc (k : ℝ) * δ < (n : ℝ) * δ := mul_lt_mul_of_pos_right hklt hδ_pos
            _ ≤ (n : ℝ) * (Real.sqrt m / (2 * (n : ℝ))) :=
                mul_le_mul_of_nonneg_left hδm hn_pos.le
            _ = Real.sqrt m / 2 := by field_simp [hn_pos.ne']
        have hlt2 : ((k : ℝ) * δ) ^ 2 < (Real.sqrt m / 2) ^ 2 := by
          nlinarith [mul_nonneg hk0 hδ_pos.le, Real.sqrt_nonneg m]
        have hsq_m : (Real.sqrt m / 2) ^ 2 = m / 4 := by
          rw [div_pow, Real.sq_sqrt hm.le]; norm_num
        linarith
      have hSpk := hS_zero pk hpk_norm
      have hsum_eq : ∑ a : Fin n, ω a ^ (k : ℕ) * c a = S pk := by
        dsimp only [S]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_comm]
        congr 1
        have hdot : ∑ j : Fin d.toNat, pk j * (y₀ a).1 j = (k : ℝ) * (δ * t a) := by
          rw [Finset.sum_eq_single j₀]
          · change (if j₀ = j₀ then (k : ℝ) * δ else 0) * (if j₀ = j₀ then t a else 0) = _
            simp [mul_assoc]
          · intro j _ hne
            change (if j = j₀ then (k : ℝ) * δ else 0) * (if j = j₀ then t a else 0) = 0
            simp [hne]
          · intro h
            exact absurd (Finset.mem_univ j₀) h
        rw [hdot]
        dsimp only [ω]
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hsum_eq, hSpk]
    have hdet_ne : ((Matrix.vandermonde ω)ᵀ).det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun b hb => ?_
      have hne : b ≠ a := ne_of_gt (Finset.mem_Ioi.mp hb)
      exact sub_ne_zero.mpr (fun heq => hne (hω_inj heq))
    have hc0 : c = 0 := by
      have hinv := Matrix.nonsing_inv_mul (Matrix.vandermonde ω)ᵀ (isUnit_iff_ne_zero.mpr hdet_ne)
      calc c = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ c := (Matrix.one_mulVec c).symm
        _ = (((Matrix.vandermonde ω)ᵀ)⁻¹ * (Matrix.vandermonde ω)ᵀ) *ᵥ c := by rw [hinv]
        _ = ((Matrix.vandermonde ω)ᵀ)⁻¹ *ᵥ ((Matrix.vandermonde ω)ᵀ *ᵥ c) := by
            simp [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hVm_mul, Matrix.mulVec_zero]
    exact hc_ne hc0
  set ν := Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ
  set c₀ : ℝ := (K y₀).det.re / 2
  have hc₀ : 0 < c₀ := by positivity
  have hcont_re : Continuous fun y : Fin n → Cube d.toNat ℓ => (K y).det.re :=
    Complex.continuous_re.comp (fermiKernel_det_continuous d m ℓ n)
  have hU_open : IsOpen {y : Fin n → Cube d.toNat ℓ | c₀ < (K y).det.re} :=
    isOpen_Ioi.preimage hcont_re
  have hy₀_U : y₀ ∈ {y : Fin n → Cube d.toNat ℓ | c₀ < (K y).det.re} := by
    change c₀ < (K y₀).det.re
    dsimp only [c₀]; linarith
  have hmem_pi : {y : Fin n → Cube d.toNat ℓ | c₀ < (K y).det.re} ∈ Filter.pi fun a => 𝓝 (y₀ a) := by
    rw [← nhds_pi]
    exact hU_open.mem_nhds hy₀_U
  obtain ⟨I, _, U, hU_nhds, hU_sub⟩ := Filter.mem_pi.mp hmem_pi
  have hbox : ∀ a : Fin n, ∃ r : ℝ, 0 < r ∧ r ≤ ℓ / 8 ∧
      (Subtype.val ⁻¹' (Set.univ.pi fun j : Fin d.toNat =>
        Set.Icc ((y₀ a).1 j - r / 2) ((y₀ a).1 j + r / 2)) : Set (Cube d.toNat ℓ)) ⊆ U a := by
    intro a
    have hUa : U a ∈ Filter.comap (Subtype.val : Cube d.toNat ℓ → Fin d.toNat → ℝ) (𝓝 (y₀ a).1) := by
      have hnh : 𝓝 (y₀ a) =
          Filter.comap (Subtype.val : Cube d.toNat ℓ → Fin d.toNat → ℝ) (𝓝 (y₀ a).1) :=
        nhds_induced (Subtype.val : Cube d.toNat ℓ → Fin d.toNat → ℝ) (y₀ a)
      rw [← hnh]
      exact hU_nhds a
    obtain ⟨V, hV_nhds, hV_sub⟩ := Filter.mem_comap.mp hUa
    obtain ⟨r₀, hr₀, hball_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
    set r : ℝ := min r₀ (ℓ / 8)
    have hr_pos : 0 < r := lt_min hr₀ (by positivity)
    refine ⟨r, hr_pos, min_le_right _ _, fun x hx => hV_sub (hball_sub ?_)⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hr₀]
    intro j
    have hxj := hx j (Set.mem_univ j)
    rw [Real.dist_eq, abs_lt]
    have hr_le : r ≤ r₀ := min_le_left _ _
    constructor <;> linarith [hxj.1, hxj.2]
  choose r hr_pos hr_le hB_sub using hbox
  let B : Fin n → Set (Fin d.toNat → ℝ) := fun a =>
    Set.univ.pi fun j : Fin d.toNat => Set.Icc ((y₀ a).1 j - r a / 2) ((y₀ a).1 j + r a / 2)
  let E : Set (Fin n → Cube d.toNat ℓ) := Set.univ.pi fun a => Subtype.val ⁻¹' (B a)
  have hE_meas : MeasurableSet E :=
    MeasurableSet.univ_pi fun a =>
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage
        (cube_val_continuous d.toNat ℓ).measurable
  have hE_sub : E ⊆ {y : Fin n → Cube d.toNat ℓ | c₀ < (K y).det.re} := by
    intro y hy
    refine hU_sub fun a _ => hB_sub a (hy a (Set.mem_univ a))
  have hB_cube : ∀ a : Fin n, B a ⊆ {x : Fin d.toNat → ℝ | ∀ j, |x j| ≤ ℓ / 2} := by
    intro a x hx j
    have hxj := hx j (Set.mem_univ j)
    have hy₀_bd : |(y₀ a).1 j| ≤ ℓ / 4 := by
      dsimp only [y₀]
      split_ifs
      · rw [abs_of_nonneg (ht_bd a).1]; exact (ht_bd a).2
      · simp; linarith
    have hyj := abs_le.mp hy₀_bd
    rw [abs_le]
    constructor <;> linarith [hxj.1, hxj.2, hr_le a]
  have hE_pos : 0 < ν E := by
    dsimp only [ν, E]
    rw [Measure.pi_pi]
    refine lt_of_le_of_ne zero_le (Ne.symm (Finset.prod_ne_zero_iff.mpr fun a _ => ?_))
    have hmeas_a : MeasurableSet (Subtype.val ⁻¹' B a : Set (Cube d.toNat ℓ)) :=
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage
        (cube_val_continuous d.toNat ℓ).measurable
    rw [cubeMeasure_apply _ hmeas_a]
    have himg : Subtype.val '' (Subtype.val ⁻¹' B a : Set (Cube d.toNat ℓ)) = B a := by
      ext x
      constructor
      · rintro ⟨⟨x', _⟩, hx', rfl⟩; exact hx'
      · intro hx; exact ⟨⟨x, hB_cube a hx⟩, hx, rfl⟩
    rw [himg]
    dsimp only [B]
    rw [MeasureTheory.volume_pi_pi]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    rw [Real.volume_Icc]
    have hlen : (y₀ a).1 j + r a / 2 - ((y₀ a).1 j - r a / 2) = r a := by ring
    rw [hlen]
    exact (ENNReal.ofReal_pos.mpr (hr_pos a)).ne'
  have hE_toReal_pos : 0 < (ν E).toReal := ENNReal.toReal_pos hE_pos.ne' (measure_ne_top ν E)
  set ρ₀ : ℝ := (fermiKernel d m 0).re
  have hint_re : Integrable (fun y : Fin n → Cube d.toNat ℓ => (K y).det.re) ν :=
    (integrable_const (ρ₀ ^ n)).mono' hcont_re.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        have hbd := fermiKernel_det_bounds d m ℓ y
        rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]
        exact le_trans (Complex.re_le_norm _) hbd.2.2)
  have hind_int : Integrable (E.indicator (fun _ => c₀)) ν :=
    (integrable_const c₀).indicator hE_meas
  have hle : ∫ y, E.indicator (fun _ => c₀) y ∂ν ≤ ∫ y, (K y).det.re ∂ν := by
    refine integral_mono hind_int hint_re fun y => ?_
    by_cases hy : y ∈ E
    · rw [Set.indicator_of_mem hy]
      exact (hE_sub hy).le
    · rw [Set.indicator_of_notMem hy]
      exact (fermiKernel_det_bounds d m ℓ y).1
  have hlhs : ∫ y, E.indicator (fun _ => c₀) y ∂ν = (ν E).toReal * c₀ := by
    rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul]
    rfl
  rw [hlhs] at hle
  linarith [mul_pos hE_toReal_pos hc₀]

private lemma power_series_tendsto_coeff
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (ha_sum : ∀ j, Summable (fun k => |a j k|))
    (ha_bound : ∀ j, ∑' k, |a j k| ≤ 1)
    (hb_sum : Summable (fun k => |b k|))
    (hb_bound : ∑' k, |b k| ≤ 1)
    (htend : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      Tendsto (fun j => ∑' k, z ^ k * a j k) atTop (𝓝 (∑' k, z ^ k * b k))) :
    ∀ k : ℕ, Tendsto (fun j => a j k) atTop (𝓝 (b k)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [Metric.tendsto_atTop]
    intro ε hε
    set z : ℝ := min 1 (ε / 6)
    have hz0 : 0 < z := lt_min zero_lt_one (by linarith)
    have hz1 : z ≤ 1 := min_le_left _ _
    have hz_eps : 2 * z ≤ ε / 3 := by
      have : z ≤ ε / 6 := min_le_right _ _
      linarith
    have hzk_pos : 0 < z ^ k := pow_pos hz0 k
    have h1 : ∀ᶠ j in atTop,
        |(∑' m : ℕ, z ^ m * a j m) - (∑' m : ℕ, z ^ m * b m)| < z ^ k * (ε / 3) := by
      have ht := (Metric.tendsto_atTop.mp (htend z hz0.le hz1)) (z ^ k * (ε / 3)) (by positivity)
      refine Filter.eventually_atTop.mpr ?_
      obtain ⟨J, hJ⟩ := ht
      exact ⟨J, fun j hj => by simpa [Real.dist_eq] using hJ j hj⟩
    have h2 : ∀ᶠ j in atTop,
        |∑ m ∈ Finset.range k, z ^ m * (a j m - b m)| < z ^ k * (ε / 3) := by
      have ht_sum : Tendsto (fun j => ∑ m ∈ Finset.range k, z ^ m * (a j m - b m)) atTop (𝓝 0) := by
        have hzero : (0 : ℝ) = ∑ m ∈ Finset.range k, z ^ m * (b m - b m) := by simp
        rw [hzero]
        refine tendsto_finset_sum (Finset.range k) fun m hm => ?_
        exact ((ih m (Finset.mem_range.mp hm)).sub tendsto_const_nhds).const_mul (z ^ m)
      have ht := (Metric.tendsto_atTop.mp ht_sum) (z ^ k * (ε / 3)) (by positivity)
      refine Filter.eventually_atTop.mpr ?_
      obtain ⟨J, hJ⟩ := ht
      exact ⟨J, fun j hj => by simpa [Real.dist_eq] using hJ j hj⟩
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (h1.and h2)
    refine ⟨J, fun j hj => ?_⟩
    rw [Real.dist_eq]
    have ⟨hj1, hj2⟩ := hJ j hj
    let d : ℕ → ℝ := fun m => a j m - b m
    have hd_abs : Summable (fun m => |d m|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
        (fun m => abs_sub _ _) ((ha_sum j).add hb_sum)
    have hd_sum_le : ∑' m, |d m| ≤ 2 := by
      calc ∑' m, |d m| ≤ ∑' m, (|a j m| + |b m|) :=
            Summable.tsum_le_tsum (fun m => abs_sub _ _) hd_abs ((ha_sum j).add hb_sum)
        _ = (∑' m, |a j m|) + ∑' m, |b m| := (ha_sum j).tsum_add hb_sum
        _ ≤ 1 + 1 := add_le_add (ha_bound j) hb_bound
        _ = 2 := by norm_num
    have hza : Summable (fun m => z ^ m * a j m) :=
      Summable.of_norm_bounded (ha_sum j) fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0.le hz1)
    have hzb : Summable (fun m => z ^ m * b m) :=
      Summable.of_norm_bounded hb_sum fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0.le hz1)
    have hzd : Summable (fun m => z ^ m * d m) :=
      Summable.of_norm_bounded hd_abs fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0.le hz1)
    have hdiff_tsum : ∑' m, z ^ m * d m = (∑' m, z ^ m * a j m) - ∑' m, z ^ m * b m := by
      have heq : (fun m => z ^ m * d m) = fun m => z ^ m * a j m - z ^ m * b m := by
        funext m; dsimp only [d]; ring
      rw [heq, hza.tsum_sub hzb]
    have hsplit1 : ∑' m, z ^ m * d m =
        (∑ m ∈ Finset.range k, z ^ m * d m) + ∑' m, z ^ (m + k) * d (m + k) :=
      (hzd.sum_add_tsum_nat_add k).symm
    have hshift : Summable (fun m => z ^ (m + k) * d (m + k)) :=
      (summable_nat_add_iff k).mpr hzd
    have hsplit2 : ∑' m, z ^ (m + k) * d (m + k) =
        z ^ k * d k + ∑' m, z ^ (m + 1 + k) * d (m + 1 + k) := by
      simpa [zero_add] using hshift.tsum_eq_zero_add
    have hdk_eq : z ^ k * d k =
        ((∑' m, z ^ m * a j m) - ∑' m, z ^ m * b m) -
          (∑ m ∈ Finset.range k, z ^ m * d m) -
          ∑' m, z ^ (m + 1 + k) * d (m + 1 + k) := by
      linarith [hdiff_tsum, hsplit1, hsplit2]
    have htail_norm : Summable (fun m => ‖z ^ (m + 1 + k) * d (m + 1 + k)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
        (((summable_nat_add_iff (k + 1)).mpr hd_abs).mul_left (z ^ k * z))
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
      have hidx : m + 1 + k = m + (k + 1) := by omega
      have hpow : z ^ (m + 1 + k) = (z ^ k * z) * z ^ m := by
        rw [pow_add, pow_add, pow_one]; ring
      rw [hpow, hidx, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0.le hz1)) (by positivity)
    have htail_le : |∑' m, z ^ (m + 1 + k) * d (m + 1 + k)| ≤ z ^ k * z * 2 := by
      calc |∑' m, z ^ (m + 1 + k) * d (m + 1 + k)|
          = ‖∑' m, z ^ (m + 1 + k) * d (m + 1 + k)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' m, ‖z ^ (m + 1 + k) * d (m + 1 + k)‖ := norm_tsum_le_tsum_norm htail_norm
        _ ≤ ∑' m, (z ^ k * z) * |d (m + (k + 1))| := by
            refine Summable.tsum_le_tsum (fun m => ?_) htail_norm
              (((summable_nat_add_iff (k + 1)).mpr hd_abs).mul_left (z ^ k * z))
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
            have hidx : m + 1 + k = m + (k + 1) := by omega
            have hpow : z ^ (m + 1 + k) = (z ^ k * z) * z ^ m := by
              rw [pow_add, pow_add, pow_one]; ring
            rw [hpow, hidx, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz0.le hz1)) (by positivity)
        _ = (z ^ k * z) * ∑' m, |d (m + (k + 1))| := tsum_mul_left
        _ ≤ (z ^ k * z) * ∑' m, |d m| := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← hd_abs.sum_add_tsum_nat_add (k + 1)]
            exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        _ ≤ (z ^ k * z) * 2 := mul_le_mul_of_nonneg_left hd_sum_le (by positivity)
    have hzk_dk : z ^ k * |d k| < z ^ k * ε := by
      have h1' : z ^ k * |d k| = |z ^ k * d k| := by rw [abs_mul, abs_of_pos hzk_pos]
      rw [h1', hdk_eq]
      have hj2' : |∑ m ∈ Finset.range k, z ^ m * d m| < z ^ k * (ε / 3) := hj2
      have htri1 := abs_sub ((∑' m, z ^ m * a j m) - ∑' m, z ^ m * b m -
        ∑ m ∈ Finset.range k, z ^ m * d m) (∑' m, z ^ (m + 1 + k) * d (m + 1 + k))
      have htri2 := abs_sub ((∑' m, z ^ m * a j m) - ∑' m, z ^ m * b m)
        (∑ m ∈ Finset.range k, z ^ m * d m)
      have h3' : z ^ k * z * 2 ≤ z ^ k * (ε / 3) := by
        calc z ^ k * z * 2 = z ^ k * (2 * z) := by ring
          _ ≤ z ^ k * (ε / 3) := mul_le_mul_of_nonneg_left hz_eps hzk_pos.le
      linarith
    exact lt_of_mul_lt_mul_left hzk_dk hzk_pos.le

/-- **Convergence in law on `PointConfig d ℓ` from convergence of all `n`-point factorial moments
with uniform factorial-moment growth bound.** -/
theorem tendsto_pointConfig_of_factorialMoments (d : Dim) (m ℓ : ℝ) (hm : 0 < m) (hℓ : 0 < ℓ)
    (μs : ℕ → ProbabilityMeasure (PointConfig d.toNat ℓ))
    (μ : ProbabilityMeasure (PointConfig d.toNat ℓ))
    (hμ : IsDeterminantalProcess d m ℓ μ)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k n : ℕ), 1 ≤ n →
      ∫ ξ, (Nat.descFactorial ξ.1 n : ℝ) ∂(μs k : Measure (PointConfig d.toNat ℓ)) ≤ C ^ n)
    (hmom : ∀ (n : ℕ), 1 ≤ n → ∀ (φ : (Fin n → Cube d.toNat ℓ) → ℂ), Continuous φ →
      Tendsto (fun k => ∫ ξ, factorialSum φ ξ ∂(μs k : Measure (PointConfig d.toNat ℓ)))
        atTop (𝓝 (∫ ξ, factorialSum φ ξ ∂(μ : Measure (PointConfig d.toNat ℓ))))) :
    Tendsto μs atTop (𝓝 μ) := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := hbound
  set C_μ : ℝ := (fermiKernel d m 0).re * ℓ ^ d.toNat
  set C : ℝ := max C₀ C_μ
  have hC_nn : 0 ≤ C := le_trans hC₀_nn (le_max_left _ _)
  have hC_ge0 : C₀ ≤ C := le_max_left _ _
  have hC_geμ : C_μ ≤ C := le_max_right _ _
  have hevent_int : ∀ n : ℕ, 1 ≤ n →
      ∃ K : ℕ, ∀ j ≥ K, Integrable (fun ξ => (Nat.descFactorial ξ.1 n : ℝ))
        (μs j : Measure (PointConfig d.toNat ℓ)) := by
    intro n hn
    have hpos_lim : 0 < (∫ ξ, factorialSum (fun _ : Fin n → Cube d.toNat ℓ => (1 : ℂ)) ξ
        ∂(μ : Measure (PointConfig d.toNat ℓ))).re := by
      haveI : IsFiniteMeasure (cubeMeasure d.toNat ℓ) := isFiniteMeasure_cubeMeasure d.toNat hℓ.le
      haveI : BorelSpace (Cube d.toNat ℓ) := borelSpace_cube d.toNat ℓ
      haveI : SecondCountableTopology (Cube d.toNat ℓ) := secondCountableTopology_cube d.toNat ℓ
      rw [(hμ n hn (fun _ => (1 : ℂ)) continuous_const).2]
      have hcont_det : Continuous fun y : Fin n → Cube d.toNat ℓ =>
          (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)).det :=
        fermiKernel_det_continuous d m ℓ n
      have hint_det : Integrable (fun y : Fin n → Cube d.toNat ℓ =>
          (1 : ℂ) * (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)).det)
          (Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ) := by
        simp only [one_mul]
        exact (integrable_const (((fermiKernel d m 0).re) ^ n)).mono'
          hcont_det.aestronglyMeasurable
          (Filter.Eventually.of_forall fun y => (fermiKernel_det_bounds d m ℓ y).2.2)
      have hre_det : (∫ y : Fin n → Cube d.toNat ℓ,
          (1 : ℂ) * (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)).det
          ∂(Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ)).re =
          ∫ y : Fin n → Cube d.toNat ℓ,
            ((1 : ℂ) * (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)).det).re
          ∂(Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ) :=
        (Complex.reCLM.integral_comp_comm hint_det).symm
      rw [hre_det]
      simpa using fermiKernel_det_integral_pos d m ℓ hm hℓ n hn
    have hre_tend : Tendsto (fun j => ∫ ξ, (Nat.descFactorial ξ.1 n : ℝ)
          ∂(μs j : Measure (PointConfig d.toNat ℓ)))
        atTop (𝓝 (∫ ξ, factorialSum (fun _ : Fin n → Cube d.toNat ℓ => (1 : ℂ)) ξ
          ∂(μ : Measure (PointConfig d.toNat ℓ))).re) := by
      have h1 := (Complex.continuous_re.tendsto _).comp (hmom n hn (fun _ => (1 : ℂ)) continuous_const)
      refine h1.congr fun j => ?_
      change (∫ ξ, factorialSum (fun _ : Fin n → Cube d.toNat ℓ => (1 : ℂ)) ξ
        ∂(μs j : Measure (PointConfig d.toNat ℓ))).re = _
      simp_rw [factorialSum_one_eq_descFactorial, complex_integral_ofReal, Complex.ofReal_re]
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      (hre_tend.eventually (Ioi_mem_nhds hpos_lim))
    refine ⟨K, fun j hj => ?_⟩
    by_contra hnot
    have h0 : ∫ ξ, (Nat.descFactorial ξ.1 n : ℝ) ∂(μs j : Measure (PointConfig d.toNat ℓ)) = 0 :=
      integral_undef hnot
    linarith [hK j hj]
  have hevent_int_upto : ∀ N : ℕ, ∃ K : ℕ, ∀ j ≥ K, ∀ n : ℕ, 1 ≤ n → n ≤ N →
      Integrable (fun ξ => (Nat.descFactorial ξ.1 n : ℝ))
        (μs j : Measure (PointConfig d.toNat ℓ)) := by
    intro N
    induction N with
    | zero => exact ⟨0, fun _ _ n hn1 hn0 => by omega⟩
    | succ N ih =>
      obtain ⟨K1, hK1⟩ := ih
      obtain ⟨K2, hK2⟩ := hevent_int (N + 1) (Nat.succ_pos N)
      refine ⟨max K1 K2, fun j hj n hn1 hnle => ?_⟩
      by_cases hne : n = N + 1
      · subst hne; exact hK2 j (le_trans (le_max_right _ _) hj)
      · exact hK1 j (le_trans (le_max_left _ _) hj) n hn1 (by omega)
  have hgen_tend : ∀ (z : ℝ), 0 ≤ z → z ≤ 1 →
      ∀ (f : Cube d.toNat ℓ → ℝ), Continuous f → (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
      Tendsto (fun j => ∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μs j : Measure (PointConfig d.toNat ℓ)))
        atTop (𝓝 (∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ : Measure (PointConfig d.toNat ℓ)))) := by
    intro z hz0 hz1 f hf hbd
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont_lhs : Continuous fun ξ : PointConfig d.toNat ℓ => z ^ ξ.1 * prodSym f ξ.2 := by
      rw [continuous_sigma_iff]; intro k; dsimp only; exact continuous_const.mul (prodSym_continuous hf)
    have hbd_lhs : ∀ ξ : PointConfig d.toNat ℓ, |z ^ ξ.1 * prodSym f ξ.2| ≤ 1 := by
      intro ⟨k, q⟩
      refine Quotient.inductionOn q fun x => ?_
      change |z ^ k * ∏ i : Fin k, f (x i)| ≤ 1
      rw [abs_mul, abs_pow, abs_of_nonneg hz0,
        abs_of_nonneg (Finset.prod_nonneg fun i _ => (hbd (x i)).1)]
      exact mul_le_one₀ (pow_le_one₀ hz0 hz1)
        (Finset.prod_nonneg fun i _ => (hbd (x i)).1)
        (finset_prod_le_one_of_nonneg _ (fun i _ => (hbd (x i)).1) (fun i _ => (hbd (x i)).2))
    have hint_lhs : ∀ ν : ProbabilityMeasure (PointConfig d.toNat ℓ),
        Integrable (fun ξ => z ^ ξ.1 * prodSym f ξ.2)
          (ν : Measure (PointConfig d.toNat ℓ)) := fun ν =>
      (integrable_const (1 : ℝ)).mono' hcont_lhs.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hbd_lhs ξ)
    let φ : ∀ n : ℕ, (Fin n → Cube d.toNat ℓ) → ℂ :=
      fun n y => ∏ a : Fin n, ((z * f (y a) - 1 : ℝ) : ℂ)
    have hφ_cont : ∀ n : ℕ, Continuous (φ n) := fun n =>
      continuous_finset_prod Finset.univ fun a _ =>
        Complex.continuous_ofReal.comp
          ((continuous_const.mul (hf.comp (continuous_apply a))).sub continuous_const)
    have hφ_bd : ∀ (n : ℕ) (y : Fin n → Cube d.toNat ℓ), ‖φ n y‖ ≤ 1 := fun n y => by
      dsimp only [φ]
      rw [norm_prod]
      refine finset_prod_le_one_of_nonneg _ (fun a _ => norm_nonneg _) fun a _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      have h1 := hbd (y a)
      constructor <;> nlinarith
    have hfac_bd : ∀ (n : ℕ) (ξ : PointConfig d.toNat ℓ),
        ‖factorialSum (φ n) ξ‖ ≤ (Nat.descFactorial ξ.1 n : ℝ) := fun n ⟨k, q⟩ =>
      Quotient.inductionOn q fun x => by
        change ‖∑ g : Fin n ↪ Fin k, φ n (x ∘ g)‖ ≤ (Nat.descFactorial k n : ℝ)
        calc ‖∑ g : Fin n ↪ Fin k, φ n (x ∘ g)‖
            ≤ ∑ g : Fin n ↪ Fin k, ‖φ n (x ∘ g)‖ := norm_sum_le _ _
          _ ≤ ∑ _g : Fin n ↪ Fin k, (1 : ℝ) := Finset.sum_le_sum fun g _ => hφ_bd n (x ∘ g)
          _ = (Nat.descFactorial k n : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_pow_div_factorial_zero C hC_nn).eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 3 by linarith)))
    set N : ℕ := max 1 N₀
    have hN1 : 1 ≤ N := le_max_left _ _
    have hN_eps : C ^ N / (N.factorial : ℝ) < ε / 3 := hN₀ N (le_max_right _ _)
    obtain ⟨K₁, hK₁⟩ := hevent_int_upto N
    have happrox_gen : ∀ (ν : ProbabilityMeasure (PointConfig d.toNat ℓ)),
        (∀ n : ℕ, 1 ≤ n → n ≤ N → Integrable (fun ξ => (Nat.descFactorial ξ.1 n : ℝ))
          (ν : Measure (PointConfig d.toNat ℓ))) →
        ∫ ξ, (Nat.descFactorial ξ.1 N : ℝ) ∂(ν : Measure (PointConfig d.toNat ℓ)) ≤ C ^ N →
        |∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(ν : Measure (PointConfig d.toNat ℓ)) -
          ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
            (∫ ξ, factorialSum (φ n) ξ ∂(ν : Measure (PointConfig d.toNat ℓ))).re| ≤
          C ^ N / (N.factorial : ℝ) := by
      intro ν hν_int hν_bd
      have hint_phi : ∀ n ∈ Finset.range N,
          Integrable (factorialSum (φ n)) (ν : Measure (PointConfig d.toNat ℓ)) := by
        intro n hn
        cases n with
        | zero =>
          have h0 : factorialSum (φ 0) = fun _ => (1 : ℂ) := by
            funext ⟨k, q⟩
            refine Quotient.inductionOn q fun x => ?_
            change (∑ _g : Fin 0 ↪ Fin k, (1 : ℂ)) = 1
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
            simp
          rw [h0]
          exact integrable_const 1
        | succ n' =>
          have hle : n' + 1 ≤ N := le_of_lt (Finset.mem_range.mp hn)
          exact (hν_int (n' + 1) (Nat.succ_pos n') hle).mono'
            (factorialSum_continuous (φ (n' + 1)) (hφ_cont (n' + 1))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun ξ => hfac_bd (n' + 1) ξ)
      have hint_term : ∀ n ∈ Finset.range N,
          Integrable (fun ξ => (n.factorial : ℝ)⁻¹ * (factorialSum (φ n) ξ).re)
            (ν : Measure (PointConfig d.toNat ℓ)) :=
        fun n hn => (Complex.reCLM.integrable_comp (hint_phi n hn)).const_mul _
      have hint_sum : Integrable (fun ξ => ∑ n ∈ Finset.range N,
          (n.factorial : ℝ)⁻¹ * (factorialSum (φ n) ξ).re)
            (ν : Measure (PointConfig d.toNat ℓ)) :=
        integrable_finset_sum _ hint_term
      have hsub_int : ∫ ξ, (z ^ ξ.1 * prodSym f ξ.2 -
          ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ * (factorialSum (φ n) ξ).re)
            ∂(ν : Measure (PointConfig d.toNat ℓ)) =
          ∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(ν : Measure (PointConfig d.toNat ℓ)) -
            ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
              (∫ ξ, factorialSum (φ n) ξ ∂(ν : Measure (PointConfig d.toNat ℓ))).re := by
        rw [integral_sub (hint_lhs ν) hint_sum, integral_finset_sum _ hint_term]
        congr 1
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [integral_const_mul]
        congr 1
        exact Complex.reCLM.integral_comp_comm (hint_phi n hn)
      rw [← hsub_int, ← Real.norm_eq_abs]
      calc ‖∫ ξ, (z ^ ξ.1 * prodSym f ξ.2 -
              ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ * (factorialSum (φ n) ξ).re)
                ∂(ν : Measure (PointConfig d.toNat ℓ))‖
          ≤ ∫ ξ, ‖z ^ ξ.1 * prodSym f ξ.2 -
              ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ * (factorialSum (φ n) ξ).re‖
                ∂(ν : Measure (PointConfig d.toNat ℓ)) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ξ, (N.factorial : ℝ)⁻¹ * (Nat.descFactorial ξ.1 N : ℝ)
              ∂(ν : Measure (PointConfig d.toNat ℓ)) :=
            integral_mono ((hint_lhs ν).sub hint_sum).norm
              ((hν_int N hN1 le_rfl).const_mul _) fun ξ => by
                rw [Real.norm_eq_abs]
                exact abs_prod_sub_factorialSum_le z hz0 hz1 f hbd N ξ
        _ = (N.factorial : ℝ)⁻¹ * ∫ ξ, (Nat.descFactorial ξ.1 N : ℝ)
              ∂(ν : Measure (PointConfig d.toNat ℓ)) :=
            integral_const_mul _ _
        _ ≤ (N.factorial : ℝ)⁻¹ * C ^ N := mul_le_mul_of_nonneg_left hν_bd (by positivity)
        _ = C ^ N / (N.factorial : ℝ) := by rw [div_eq_inv_mul]
    have hsum_tend : Tendsto (fun j => ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
          (∫ ξ, factorialSum (φ n) ξ ∂(μs j : Measure (PointConfig d.toNat ℓ))).re)
        atTop (𝓝 (∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
          (∫ ξ, factorialSum (φ n) ξ ∂(μ : Measure (PointConfig d.toNat ℓ))).re)) := by
      refine tendsto_finset_sum (Finset.range N) fun n _ => ?_
      refine Tendsto.const_mul _ ?_
      cases n with
      | zero =>
        have h0 : ∀ ν : ProbabilityMeasure (PointConfig d.toNat ℓ),
            (∫ ξ, factorialSum (φ 0) ξ ∂(ν : Measure (PointConfig d.toNat ℓ))).re = 1 := fun ν => by
          have hc : factorialSum (φ 0) = fun _ => (1 : ℂ) := by
            funext ⟨k, q⟩
            refine Quotient.inductionOn q fun x => ?_
            change (∑ _g : Fin 0 ↪ Fin k, (1 : ℂ)) = 1
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
            simp
          rw [hc, integral_const,
            show ((ν : Measure (PointConfig d.toNat ℓ)).real Set.univ) =
              ((ν : Measure (PointConfig d.toNat ℓ)) Set.univ).toReal from rfl,
            measure_univ]
          simp
        simp_rw [h0]
        exact tendsto_const_nhds
      | succ n' =>
        exact (Complex.continuous_re.tendsto _).comp
          (hmom (n' + 1) (Nat.succ_pos n') (φ (n' + 1)) (hφ_cont (n' + 1)))
    obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hsum_tend) (ε / 3) (by linarith)
    refine ⟨max K₁ K₂, fun j hj => ?_⟩
    rw [Real.dist_eq]
    have hj1 : |∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μs j : Measure (PointConfig d.toNat ℓ)) -
        ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
          (∫ ξ, factorialSum (φ n) ξ ∂(μs j : Measure (PointConfig d.toNat ℓ))).re| ≤
        C ^ N / (N.factorial : ℝ) :=
      happrox_gen (μs j) (hK₁ j (le_trans (le_max_left _ _) hj))
        (le_trans (hC₀ j N hN1) (pow_le_pow_left₀ hC₀_nn hC_ge0 N))
    have hjμ : |∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ : Measure (PointConfig d.toNat ℓ)) -
        ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
          (∫ ξ, factorialSum (φ n) ξ ∂(μ : Measure (PointConfig d.toNat ℓ))).re| ≤
        C ^ N / (N.factorial : ℝ) :=
      happrox_gen μ (fun n hn _ => (dpp_descFactorial_bound d m ℓ hℓ.le μ hμ n hn).1)
        (le_trans (dpp_descFactorial_bound d m ℓ hℓ.le μ hμ N hN1).2
          (pow_le_pow_left₀ (mul_nonneg (fermiKernel_zero_nonneg d m) (pow_nonneg hℓ.le d.toNat))
            hC_geμ N))
    have hjs := hK₂ j (le_trans (le_max_right _ _) hj)
    rw [Real.dist_eq] at hjs
    have htri1 := abs_sub_le
      (∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μs j : Measure (PointConfig d.toNat ℓ)))
      (∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
        (∫ ξ, factorialSum (φ n) ξ ∂(μs j : Measure (PointConfig d.toNat ℓ))).re)
      (∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ : Measure (PointConfig d.toNat ℓ)))
    have htri2 := abs_sub_le
      (∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
        (∫ ξ, factorialSum (φ n) ξ ∂(μs j : Measure (PointConfig d.toNat ℓ))).re)
      (∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
        (∫ ξ, factorialSum (φ n) ξ ∂(μ : Measure (PointConfig d.toNat ℓ))).re)
      (∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(μ : Measure (PointConfig d.toNat ℓ)))
    rw [abs_sub_comm (∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
      (∫ ξ, factorialSum (φ n) ξ ∂(μ : Measure (PointConfig d.toNat ℓ))).re)] at htri2
    linarith
  have hslice_prod_tend : ∀ (k : ℕ) (f : Cube d.toNat ℓ → ℝ), Continuous f → (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
      Tendsto (fun j => ∫ ξ in sliceSet d.toNat ℓ k, prodSym f ξ.2
          ∂(μs j : Measure (PointConfig d.toNat ℓ)))
        atTop (𝓝 (∫ ξ in sliceSet d.toNat ℓ k, prodSym f ξ.2
          ∂(μ : Measure (PointConfig d.toNat ℓ)))) := by
    intro k f hf hbd
    have hcont_prod : Continuous fun ξ : PointConfig d.toNat ℓ => prodSym f ξ.2 := by
      rw [continuous_sigma_iff]; intro n; dsimp only; exact prodSym_continuous hf
    have hbd_prod : ∀ ξ : PointConfig d.toNat ℓ, |prodSym f ξ.2| ≤ 1 := fun ⟨n, q⟩ =>
      Quotient.inductionOn q fun x => by
        change |∏ i : Fin n, f (x i)| ≤ 1
        rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (hbd (x i)).1)]
        exact finset_prod_le_one_of_nonneg _ (fun i _ => (hbd (x i)).1) (fun i _ => (hbd (x i)).2)
    let a : ℕ → ℕ → ℝ := fun j n =>
      ∫ ξ in sliceSet d.toNat ℓ n, prodSym f ξ.2 ∂(μs j : Measure (PointConfig d.toNat ℓ))
    let b : ℕ → ℝ := fun n =>
      ∫ ξ in sliceSet d.toNat ℓ n, prodSym f ξ.2 ∂(μ : Measure (PointConfig d.toNat ℓ))
    have ha_props : ∀ j, Summable (fun n => |a j n|) ∧ (∑' n, |a j n|) ≤ 1 := fun j => by
      have hs := integral_eq_tsum_sliceSet (μs j : Measure (PointConfig d.toNat ℓ))
        (fun ξ => prodSym f ξ.2) hcont_prod.aestronglyMeasurable zero_le_one hbd_prod
      exact ⟨hs.1, by simpa [measure_univ] using hs.2.1⟩
    have hb_props : Summable (fun n => |b n|) ∧ (∑' n, |b n|) ≤ 1 := by
      have hs := integral_eq_tsum_sliceSet (μ : Measure (PointConfig d.toNat ℓ))
        (fun ξ => prodSym f ξ.2) hcont_prod.aestronglyMeasurable zero_le_one hbd_prod
      exact ⟨hs.1, by simpa [measure_univ] using hs.2.1⟩
    have hps_tend : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
        Tendsto (fun j => ∑' n, z ^ n * a j n) atTop (𝓝 (∑' n, z ^ n * b n)) := by
      intro z hz0 hz1
      have hcont_z : Continuous fun ξ : PointConfig d.toNat ℓ => z ^ ξ.1 * prodSym f ξ.2 := by
        rw [continuous_sigma_iff]; intro n; dsimp only; exact continuous_const.mul (prodSym_continuous hf)
      have hbd_z : ∀ ξ : PointConfig d.toNat ℓ, |z ^ ξ.1 * prodSym f ξ.2| ≤ 1 := fun ξ => by
        rw [abs_mul, abs_pow, abs_of_nonneg hz0]
        exact mul_le_one₀ (pow_le_one₀ hz0 hz1) (abs_nonneg _) (hbd_prod ξ)
      have hpull : ∀ (ν : ProbabilityMeasure (PointConfig d.toNat ℓ)),
          ∑' n, z ^ n * ∫ ξ in sliceSet d.toNat ℓ n, prodSym f ξ.2
            ∂(ν : Measure (PointConfig d.toNat ℓ)) =
          ∫ ξ, z ^ ξ.1 * prodSym f ξ.2 ∂(ν : Measure (PointConfig d.toNat ℓ)) := fun ν => by
        have ht := (integral_eq_tsum_sliceSet (ν : Measure (PointConfig d.toNat ℓ))
          (fun ξ => z ^ ξ.1 * prodSym f ξ.2) hcont_z.aestronglyMeasurable zero_le_one hbd_z).2.2
        rw [ht]
        congr 1
        funext n
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (isClopen_sliceSet d.toNat ℓ n).1.measurableSet fun ξ hξ => ?_
        congr 1
        exact congrArg (z ^ ·) hξ.symm
      simp_rw [a, b, hpull]
      exact hgen_tend z hz0 hz1 f hf hbd
    exact power_series_tendsto_coeff a b (fun j => (ha_props j).1) (fun j => (ha_props j).2)
      hb_props.1 hb_props.2 hps_tend k
  have hslice_all_tend : ∀ (k : ℕ) (F : PointConfig d.toNat ℓ →ᵇ ℝ),
      Tendsto (fun j => ∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μs j : Measure (PointConfig d.toNat ℓ)))
        atTop (𝓝 (∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ : Measure (PointConfig d.toNat ℓ)))) := by
    intro k F
    rw [Metric.tendsto_atTop]
    intro ε hε
    let g : C(Quotient (symSetoid (Cube d.toNat ℓ) k), ℝ) :=
      ⟨fun q => F ⟨k, q⟩, F.continuous.comp continuous_sigmaMk⟩
    obtain ⟨r, c, f, hf, hbd, happrox⟩ := exists_prodSym_lincomb_approx hℓ.le g (by linarith : 0 < ε / 3)
    let P : PointConfig d.toNat ℓ → ℝ := fun ξ => ∑ i : Fin r, c i * prodSym (f i) ξ.2
    have hP_lin : ∀ ν : ProbabilityMeasure (PointConfig d.toNat ℓ),
        ∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(ν : Measure (PointConfig d.toNat ℓ)) =
        ∑ i : Fin r, c i *
          ∫ ξ in sliceSet d.toNat ℓ k, prodSym (f i) ξ.2 ∂(ν : Measure (PointConfig d.toNat ℓ)) := by
      intro ν
      dsimp only [P]
      have hint_i : ∀ i : Fin r,
          Integrable (fun ξ => c i * prodSym (f i) ξ.2)
            ((ν : Measure (PointConfig d.toNat ℓ)).restrict (sliceSet d.toNat ℓ k)) := fun i => by
        have hcont_i : Continuous fun ξ : PointConfig d.toNat ℓ => prodSym (f i) ξ.2 := by
          rw [continuous_sigma_iff]; intro n; dsimp only; exact prodSym_continuous (hf i)
        have hbd_i : ∀ ξ : PointConfig d.toNat ℓ, |prodSym (f i) ξ.2| ≤ 1 := fun ⟨n, q⟩ =>
          Quotient.inductionOn q fun x => by
            change |∏ a : Fin n, f i (x a)| ≤ 1
            rw [abs_of_nonneg (Finset.prod_nonneg fun a _ => (hbd i (x a)).1)]
            exact finset_prod_le_one_of_nonneg _
              (fun a _ => (hbd i (x a)).1) (fun a _ => (hbd i (x a)).2)
        exact (((integrable_const (1 : ℝ)).mono' hcont_i.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hbd_i ξ)).const_mul
          (c i)).integrableOn
      rw [integral_finset_sum Finset.univ fun i _ => hint_i i]
      refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    have hP_int : ∀ ν : ProbabilityMeasure (PointConfig d.toNat ℓ),
        Integrable P ((ν : Measure (PointConfig d.toNat ℓ)).restrict (sliceSet d.toNat ℓ k)) := fun ν => by
      refine integrable_finset_sum Finset.univ fun i _ => ?_
      have hcont_i : Continuous fun ξ : PointConfig d.toNat ℓ => prodSym (f i) ξ.2 := by
        rw [continuous_sigma_iff]; intro n; dsimp only; exact prodSym_continuous (hf i)
      have hbd_i : ∀ ξ : PointConfig d.toNat ℓ, |prodSym (f i) ξ.2| ≤ 1 := fun ⟨n, q⟩ =>
        Quotient.inductionOn q fun x => by
          change |∏ a : Fin n, f i (x a)| ≤ 1
          rw [abs_of_nonneg (Finset.prod_nonneg fun a _ => (hbd i (x a)).1)]
          exact finset_prod_le_one_of_nonneg _
            (fun a _ => (hbd i (x a)).1) (fun a _ => (hbd i (x a)).2)
      exact (((integrable_const (1 : ℝ)).mono' hcont_i.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hbd_i ξ)).const_mul
        (c i)).integrableOn
    have herr : ∀ ν : ProbabilityMeasure (PointConfig d.toNat ℓ),
        |∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(ν : Measure (PointConfig d.toNat ℓ)) -
          ∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(ν : Measure (PointConfig d.toNat ℓ))| ≤ ε / 3 := by
      intro ν
      have hF_int : Integrable (fun ξ => F ξ)
          ((ν : Measure (PointConfig d.toNat ℓ)).restrict (sliceSet d.toNat ℓ k)) :=
        ((integrable_const ‖F‖).mono' F.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ => F.norm_coe_le_norm ξ)).integrableOn
      rw [← integral_sub hF_int (hP_int ν), ← Real.norm_eq_abs]
      have hle_ep : ∀ ξ ∈ sliceSet d.toNat ℓ k, ‖F ξ - P ξ‖ ≤ ε / 3 := by
        rintro ⟨n, q⟩ hn
        have hnk : n = k := hn
        subst hnk
        rw [Real.norm_eq_abs]
        exact (happrox q).le
      calc ‖∫ ξ in sliceSet d.toNat ℓ k, (F ξ - P ξ) ∂(ν : Measure (PointConfig d.toNat ℓ))‖
          ≤ ∫ ξ in sliceSet d.toNat ℓ k, ‖F ξ - P ξ‖ ∂(ν : Measure (PointConfig d.toNat ℓ)) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ξ in sliceSet d.toNat ℓ k, (ε / 3) ∂(ν : Measure (PointConfig d.toNat ℓ)) :=
            integral_mono_ae (hF_int.sub (hP_int ν)).norm (integrable_const (ε / 3))
              ((ae_restrict_iff' (isClopen_sliceSet d.toNat ℓ k).1.measurableSet).mpr
                (Filter.Eventually.of_forall hle_ep))
        _ = ((ν : Measure (PointConfig d.toNat ℓ)) (sliceSet d.toNat ℓ k)).toReal * (ε / 3) := by
            rw [setIntegral_const, smul_eq_mul]; rfl
        _ ≤ 1 * (ε / 3) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            have hle1 : ((ν : Measure (PointConfig d.toNat ℓ)) (sliceSet d.toNat ℓ k)).toReal ≤
                ((ν : Measure (PointConfig d.toNat ℓ)) Set.univ).toReal :=
              ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
            simpa [measure_univ] using hle1
        _ = ε / 3 := one_mul _
    have hP_tend : Tendsto (fun j => ∫ ξ in sliceSet d.toNat ℓ k, P ξ
          ∂(μs j : Measure (PointConfig d.toNat ℓ)))
        atTop (𝓝 (∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μ : Measure (PointConfig d.toNat ℓ)))) := by
      simp_rw [hP_lin]
      exact tendsto_finset_sum Finset.univ fun i _ =>
        (hslice_prod_tend k (f i) (hf i) (hbd i)).const_mul (c i)
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hP_tend) (ε / 3) (by linarith)
    refine ⟨J, fun j hj => ?_⟩
    rw [Real.dist_eq]
    have hPj := hJ j hj
    rw [Real.dist_eq] at hPj
    have htri1 := abs_sub_le
      (∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μs j : Measure (PointConfig d.toNat ℓ)))
      (∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μs j : Measure (PointConfig d.toNat ℓ)))
      (∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ : Measure (PointConfig d.toNat ℓ)))
    have htri2 := abs_sub_le
      (∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μs j : Measure (PointConfig d.toNat ℓ)))
      (∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μ : Measure (PointConfig d.toNat ℓ)))
      (∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μ : Measure (PointConfig d.toNat ℓ)))
    rw [abs_sub_comm (∫ ξ in sliceSet d.toNat ℓ k, P ξ ∂(μ : Measure (PointConfig d.toNat ℓ)))] at htri2
    linarith [herr (μs j), herr μ, hPj, htri1, htri2]
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro F
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := hevent_int 1 le_rfl
  set M : ℕ := Nat.ceil (3 * (‖F‖ + 1) * (C + 1) / ε) + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_eps : ‖F‖ * (C / (M : ℝ)) < ε / 3 := by
    have h1 : 3 * (‖F‖ + 1) * (C + 1) / ε < (M : ℝ) := by
      have := Nat.le_ceil (3 * (‖F‖ + 1) * (C + 1) / ε)
      dsimp only [M]; push_cast; linarith
    have h2 : 3 * (‖F‖ + 1) * (C + 1) < (M : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    have h3 : ‖F‖ * C < (‖F‖ + 1) * (C + 1) := by nlinarith [norm_nonneg F, hC_nn]
    rw [mul_div_assoc', div_lt_iff₀ hM_pos]
    nlinarith
  have htail_bound : ∀ (ν : ProbabilityMeasure (PointConfig d.toNat ℓ)),
      Integrable (fun ξ => (Nat.descFactorial ξ.1 1 : ℝ)) (ν : Measure (PointConfig d.toNat ℓ)) →
      ∫ ξ, (Nat.descFactorial ξ.1 1 : ℝ) ∂(ν : Measure (PointConfig d.toNat ℓ)) ≤ C →
      |∫ ξ, F ξ ∂(ν : Measure (PointConfig d.toNat ℓ)) -
        ∑ k ∈ Finset.range M, ∫ ξ in sliceSet d.toNat ℓ k, F ξ
          ∂(ν : Measure (PointConfig d.toNat ℓ))| ≤
        ‖F‖ * (C / (M : ℝ)) := by
    intro ν hν_int hν_bd
    have hF_int : Integrable (fun ξ => F ξ) (ν : Measure (PointConfig d.toNat ℓ)) :=
      (integrable_const ‖F‖).mono' F.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => F.norm_coe_le_norm ξ)
    have htail_set : MeasurableSet {ξ : PointConfig d.toNat ℓ | M ≤ ξ.1} := by
      have hcont : Continuous (Sigma.fst : PointConfig d.toNat ℓ → ℕ) :=
        continuous_sigma_iff.mpr fun _ => continuous_const
      exact ((isClopen_discrete {k : ℕ | M ≤ k}).preimage hcont).1.measurableSet
    have hdecomp : ∫ ξ, F ξ ∂(ν : Measure (PointConfig d.toNat ℓ)) -
        ∑ k ∈ Finset.range M, ∫ ξ in sliceSet d.toNat ℓ k, F ξ
          ∂(ν : Measure (PointConfig d.toNat ℓ)) =
        ∫ ξ, ({ξ : PointConfig d.toNat ℓ | M ≤ ξ.1}).indicator (fun ξ => F ξ) ξ
          ∂(ν : Measure (PointConfig d.toNat ℓ)) := by
      have hsum_eq : ∑ k ∈ Finset.range M, ∫ ξ in sliceSet d.toNat ℓ k, F ξ
            ∂(ν : Measure (PointConfig d.toNat ℓ)) =
          ∫ ξ, (∑ k ∈ Finset.range M, (sliceSet d.toNat ℓ k).indicator (fun ξ => F ξ) ξ)
            ∂(ν : Measure (PointConfig d.toNat ℓ)) := by
        rw [integral_finset_sum _ fun k _ =>
          hF_int.indicator (isClopen_sliceSet d.toNat ℓ k).1.measurableSet]
        refine Finset.sum_congr rfl fun k _ =>
          (integral_indicator (isClopen_sliceSet d.toNat ℓ k).1.measurableSet).symm
      rw [hsum_eq, ← integral_sub hF_int
        (integrable_finset_sum _ fun k _ =>
          hF_int.indicator (isClopen_sliceSet d.toNat ℓ k).1.measurableSet)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      by_cases hlt : ξ.1 < M
      · have hnot : ξ ∉ {ξ : PointConfig d.toNat ℓ | M ≤ ξ.1} := by
          change ¬ M ≤ ξ.1; omega
        rw [Set.indicator_of_notMem hnot, Finset.sum_eq_single ξ.1]
        · rw [Set.indicator_of_mem (show ξ ∈ sliceSet d.toNat ℓ ξ.1 from rfl), sub_self]
        · intro k _ hne
          exact Set.indicator_of_notMem (show ξ ∉ sliceSet d.toNat ℓ k from fun h => hne h.symm) _
        · intro h
          exact absurd (Finset.mem_range.mpr hlt) h
      · have hmem : ξ ∈ {ξ : PointConfig d.toNat ℓ | M ≤ ξ.1} := by
          change M ≤ ξ.1; omega
        rw [Set.indicator_of_mem hmem]
        have hzero : ∑ k ∈ Finset.range M, (sliceSet d.toNat ℓ k).indicator (fun ξ => F ξ) ξ = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hklt := Finset.mem_range.mp hk
            exact Set.indicator_of_notMem (show ξ ∉ sliceSet d.toNat ℓ k from by change ξ.1 ≠ k; omega) _
        rw [hzero, sub_zero]
    rw [hdecomp, ← Real.norm_eq_abs]
    have hdesc1 : ∀ k : ℕ, (Nat.descFactorial k 1 : ℝ) = (k : ℝ) := fun k => by
      simp [Nat.descFactorial_one]
    calc ‖∫ ξ, ({ξ : PointConfig d.toNat ℓ | M ≤ ξ.1}).indicator (fun ξ => F ξ) ξ
            ∂(ν : Measure (PointConfig d.toNat ℓ))‖
        ≤ ∫ ξ, ‖({ξ : PointConfig d.toNat ℓ | M ≤ ξ.1}).indicator (fun ξ => F ξ) ξ‖
            ∂(ν : Measure (PointConfig d.toNat ℓ)) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ξ, (‖F‖ / (M : ℝ)) * (Nat.descFactorial ξ.1 1 : ℝ)
            ∂(ν : Measure (PointConfig d.toNat ℓ)) := by
          refine integral_mono (hF_int.indicator htail_set).norm (hν_int.const_mul _) fun ξ => ?_
          dsimp only
          rw [hdesc1]
          by_cases hmem : ξ ∈ {ξ : PointConfig d.toNat ℓ | M ≤ ξ.1}
          · rw [Set.indicator_of_mem hmem]
            have hleM : M ≤ ξ.1 := hmem
            have hle1 : (1 : ℝ) ≤ (ξ.1 : ℝ) / (M : ℝ) :=
              (one_le_div hM_pos).mpr (Nat.cast_le.mpr hleM)
            calc ‖F ξ‖ ≤ ‖F‖ := F.norm_coe_le_norm ξ
              _ = ‖F‖ * 1 := (mul_one _).symm
              _ ≤ ‖F‖ * ((ξ.1 : ℝ) / (M : ℝ)) := mul_le_mul_of_nonneg_left hle1 (norm_nonneg F)
              _ = (‖F‖ / (M : ℝ)) * (ξ.1 : ℝ) := by ring
          · rw [Set.indicator_of_notMem hmem, norm_zero]
            positivity
      _ = (‖F‖ / (M : ℝ)) * ∫ ξ, (Nat.descFactorial ξ.1 1 : ℝ)
            ∂(ν : Measure (PointConfig d.toNat ℓ)) :=
          integral_const_mul _ _
      _ ≤ (‖F‖ / (M : ℝ)) * C := mul_le_mul_of_nonneg_left hν_bd (by positivity)
      _ = ‖F‖ * (C / (M : ℝ)) := by ring
  have hhead_tend : Tendsto (fun j => ∑ k ∈ Finset.range M,
        ∫ ξ in sliceSet d.toNat ℓ k, F ξ ∂(μs j : Measure (PointConfig d.toNat ℓ)))
      atTop (𝓝 (∑ k ∈ Finset.range M, ∫ ξ in sliceSet d.toNat ℓ k, F ξ
        ∂(μ : Measure (PointConfig d.toNat ℓ)))) :=
    tendsto_finset_sum (Finset.range M) fun k _ => hslice_all_tend k F
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hhead_tend) (ε / 3) (by linarith)
  refine ⟨max K₁ K₂, fun j hj => ?_⟩
  rw [Real.dist_eq]
  have ht1 := htail_bound (μs j) (hK₁ j (le_trans (le_max_left _ _) hj))
    (le_trans (by simpa using hC₀ j 1 le_rfl) hC_ge0)
  have htμ := htail_bound μ (dpp_descFactorial_bound d m ℓ hℓ.le μ hμ 1 le_rfl).1
    (le_trans (by simpa using (dpp_descFactorial_bound d m ℓ hℓ.le μ hμ 1 le_rfl).2) hC_geμ)
  have hh := hK₂ j (le_trans (le_max_right _ _) hj)
  rw [Real.dist_eq] at hh
  have htri1 := abs_sub_le
    (∫ ξ, F ξ ∂(μs j : Measure (PointConfig d.toNat ℓ)))
    (∑ k ∈ Finset.range M, ∫ ξ in sliceSet d.toNat ℓ k, F ξ
      ∂(μs j : Measure (PointConfig d.toNat ℓ)))
    (∫ ξ, F ξ ∂(μ : Measure (PointConfig d.toNat ℓ)))
  have htri2 := abs_sub_le
    (∑ k ∈ Finset.range M, ∫ ξ in sliceSet d.toNat ℓ k, F ξ
      ∂(μs j : Measure (PointConfig d.toNat ℓ)))
    (∑ k ∈ Finset.range M, ∫ ξ in sliceSet d.toNat ℓ k, F ξ
      ∂(μ : Measure (PointConfig d.toNat ℓ)))
    (∫ ξ, F ξ ∂(μ : Measure (PointConfig d.toNat ℓ)))
  rw [abs_sub_comm (∑ k ∈ Finset.range M, ∫ ξ in sliceSet d.toNat ℓ k, F ξ
    ∂(μ : Measure (PointConfig d.toNat ℓ)))] at htri2
  linarith

end HubbardFerro.Holes
