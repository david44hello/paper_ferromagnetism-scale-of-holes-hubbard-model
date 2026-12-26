-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! # A form on a space of finite dimension: operators `0 ≤ Γ ≤ 1` and projections -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open scoped InnerProductSpace

private lemma inner_self_eq_cast_norm_sq
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (x : E) :
    ⟪x, x⟫_𝕜 = ((‖x‖ ^ 2 : ℝ) : 𝕜) := by
  first
  | simpa only [map_pow] using
      (inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) x)
  | simpa only [RCLike.ofReal_pow] using
      (inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) x)
  | simpa using (inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) x)

private lemma negative_part_sum_le {ι : Type*} [Fintype ι]
    (a c : ι → ℝ) (hc_nonneg : ∀ k, 0 ≤ c k) (hc_le : ∀ k, c k ≤ 1) :
    (∑ k ∈ Finset.univ.filter (fun k => a k < 0), a k) ≤
      ∑ k, a k * c k := by
  classical
  calc
    (∑ k ∈ Finset.univ.filter (fun k => a k < 0), a k) =
        ∑ k, if a k < 0 then a k else 0 := by
      rw [Finset.sum_filter]
    _ ≤ ∑ k, a k * c k := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases ha : a k < 0
      · rw [ite_eq_left ha]
        simpa only [mul_one] using
          (mul_le_mul_of_nonpos_left (hc_le k) (le_of_lt ha))
      · rw [ite_eq_right ha]
        exact mul_nonneg (le_of_not_gt ha) (hc_nonneg k)

private lemma exists_energy_diagonalization
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (T : V →ₗ[ℂ] W) (μ : ℝ) :
    ∃ e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
      ∀ v : V, ‖T v‖ ^ 2 - μ * ‖v‖ ^ 2 =
        ∑ k, (‖T (e k)‖ ^ 2 - μ) * ‖⟪e k, v⟫_ℂ‖ ^ 2 := by
  classical
  let A : V →ₗ[ℂ] V := T.adjoint.comp T
  have hA : A.IsSymmetric := by
    intro x y
    change ⟪T.adjoint (T x), y⟫_ℂ = ⟪x, T.adjoint (T y)⟫_ℂ
    rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  let e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V :=
    hA.eigenvectorBasis rfl
  let q : Fin (Module.finrank ℂ V) → ℝ := hA.eigenvalues rfl
  have heig (k : Fin (Module.finrank ℂ V)) :
      A (e k) = (q k : ℂ) • e k :=
    hA.apply_eigenvectorBasis rfl k
  have hprod (v : V) (k : Fin (Module.finrank ℂ V)) :
      ⟪v, e k⟫_ℂ * ⟪e k, v⟫_ℂ =
        ((‖⟪e k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    calc
      ⟪v, e k⟫_ℂ * ⟪e k, v⟫_ℂ =
          (starRingEnd ℂ) ⟪e k, v⟫_ℂ * ⟪e k, v⟫_ℂ := by
        rw [inner_conj_symm]
      _ = ((‖⟪e k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        first
        | simpa only [Complex.normSq_eq_norm_sq] using
            (Complex.conj_mul ⟪e k, v⟫_ℂ)
        | simpa only [Complex.normSq_eq_norm_sq, mul_comm] using
            (Complex.mul_conj ⟪e k, v⟫_ℂ)
  have hdiag (v : V) :
      ((‖T v‖ ^ 2 : ℝ) : ℂ) =
        ∑ k, (q k : ℂ) * ((‖⟪e k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    calc
      _ = ⟪T v, T v⟫_ℂ :=
        (inner_self_eq_cast_norm_sq (𝕜 := ℂ) (T v)).symm
      _ = ⟪v, A v⟫_ℂ := by
        change ⟪T v, T v⟫_ℂ = ⟪v, T.adjoint (T v)⟫_ℂ
        rw [LinearMap.adjoint_inner_right]
      _ = ∑ k, ⟪v, e k⟫_ℂ * ⟪e k, A v⟫_ℂ :=
        (e.sum_inner_mul_inner v (A v)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k hk
        have hcoeff :
            ⟪e k, A v⟫_ℂ = (q k : ℂ) * ⟪e k, v⟫_ℂ := by
          rw [← hA (e k) v, heig k, inner_smul_left]
          simp
        rw [hcoeff, ← hprod v k]
        ring
  have henergy (v : V) :
      ‖T v‖ ^ 2 = ∑ k, q k * ‖⟪e k, v⟫_ℂ‖ ^ 2 := by
    exact_mod_cast hdiag v
  have hq (k : Fin (Module.finrank ℂ V)) :
      ‖T (e k)‖ ^ 2 = q k := by
    have h : ((‖T (e k)‖ ^ 2 : ℝ) : ℂ) = (q k : ℂ) := by
      calc
        _ = ⟪T (e k), T (e k)⟫_ℂ :=
          (inner_self_eq_cast_norm_sq (𝕜 := ℂ) (T (e k))).symm
        _ = ⟪e k, A (e k)⟫_ℂ := by
          change ⟪T (e k), T (e k)⟫_ℂ =
            ⟪e k, T.adjoint (T (e k))⟫_ℂ
          rw [LinearMap.adjoint_inner_right]
        _ = (q k : ℂ) := by
          rw [heig k, inner_smul_right, inner_self_eq_cast_norm_sq,
            e.orthonormal.norm_eq_one k]
          simp
    exact_mod_cast h
  have hnorm (v : V) :
      ‖v‖ ^ 2 = ∑ k, ‖⟪e k, v⟫_ℂ‖ ^ 2 := by
    first
    | exact (e.sum_sq_norm_inner_right v).symm
    | exact (e.sum_sq_norm_inner_left v).symm
  refine ⟨e, ?_⟩
  intro v
  simp_rw [hq]
  rw [henergy v, hnorm v, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- The abstract statement. Let `T` be a linear map on a space of finite dimension, and `Γ = ∑_i |F_i⟩⟨F_i| ≤ 1`. In an
orthonormal basis `e_k` with `⟨T e_k, T e_l⟩ = 0` for `k ≠ l`, `Tr (T^*T - μ) Γ = ∑_k (‖T e_k‖² - μ) c_k` with `0 ≤ c_k ≤ 1`. This is at
least the sum over the `k` with `‖T e_k‖² < μ` with `c_k = 1`. -/
theorem exists_orthonormal_le {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] (T : V →ₗ[ℂ] W) (μ : ℝ) {N : ℕ} (F : Fin N → V)
    (hF : ∀ φ, ∑ i, ‖⟪φ, F i⟫_ℂ‖ ^ 2 ≤ ‖φ‖ ^ 2) :
    ∃ (n : ℕ) (ψ : Fin n → V), Orthonormal ℂ ψ ∧
      ∑ j, ‖T (ψ j)‖ ^ 2 - μ * n ≤ ∑ i, ‖T (F i)‖ ^ 2 - μ * ∑ i, ‖F i‖ ^ 2 := by
  classical
  obtain ⟨e, he⟩ := exists_energy_diagonalization T μ
  let a : Fin (Module.finrank ℂ V) → ℝ := fun k => ‖T (e k)‖ ^ 2 - μ
  let c : Fin (Module.finrank ℂ V) → ℝ :=
    fun k => ∑ i, ‖⟪e k, F i⟫_ℂ‖ ^ 2
  have hc_nonneg : ∀ k, 0 ≤ c k := by
    intro k
    exact Finset.sum_nonneg fun i hi => sq_nonneg _
  have hc_le : ∀ k, c k ≤ 1 := by
    intro k
    calc
      c k ≤ ‖e k‖ ^ 2 := hF (e k)
      _ = 1 := by
        rw [e.orthonormal.norm_eq_one k]
        norm_num
  let s : Finset (Fin (Module.finrank ℂ V)) :=
    Finset.univ.filter (fun k => a k < 0)
  have hbound : (∑ k ∈ s, a k) ≤ ∑ k, a k * c k :=
    negative_part_sum_le a c hc_nonneg hc_le
  have hright :
      (∑ i, ‖T (F i)‖ ^ 2) - μ * (∑ i, ‖F i‖ ^ 2) =
        ∑ k, a k * c k := by
    calc
      (∑ i, ‖T (F i)‖ ^ 2) - μ * (∑ i, ‖F i‖ ^ 2) =
          ∑ i, (‖T (F i)‖ ^ 2 - μ * ‖F i‖ ^ 2) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = ∑ i, ∑ k, a k * ‖⟪e k, F i⟫_ℂ‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact he (F i)
      _ = ∑ k, a k * c k := by
        rw [Finset.sum_comm]
        simp only [c, Finset.mul_sum]
  let n : ℕ := Fintype.card {k // k ∈ s}
  let u : Fin n ≃ {k // k ∈ s} := (Fintype.equivFin _).symm
  let g : Fin n → Fin (Module.finrank ℂ V) := fun j => (u j).val
  have hg : Function.Injective g := by
    intro i j hij
    apply u.injective
    exact Subtype.ext hij
  have hsum : (∑ j : Fin n, a (g j)) = ∑ k ∈ s, a k := by
    calc
      (∑ j : Fin n, a (g j)) =
          ∑ k : {k // k ∈ s}, a k.val :=
        u.sum_comp (fun k => a k.val)
      _ = ∑ k ∈ s, a k := by
        simp only [Finset.sum_coe_sort]
  have hleft :
      (∑ j : Fin n, ‖T (e (g j))‖ ^ 2) - μ * n =
        ∑ k ∈ s, a k := by
    calc
      (∑ j : Fin n, ‖T (e (g j))‖ ^ 2) - μ * n =
          ∑ j : Fin n, a (g j) := by
        simp only [a, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ = ∑ k ∈ s, a k := hsum
  refine ⟨n, fun j => e (g j), ?_, ?_⟩
  · first
    | exact e.orthonormal.comp g hg
    | exact e.orthonormal.comp hg
  · rw [hleft, hright]
    exact hbound

end HubbardTexture
