-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Defs
public import Mathlib

/-! # Negative parts of Hermitian matrices -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Trace

open scoped BigOperators ComplexConjugate

/-- The coefficient of `v` along the `k`-th eigenvector. -/
private def cf {N : Type*} [Fintype N] [DecidableEq N] {M : Matrix N N ℂ} (hM : M.IsHermitian) (k : N)
    (v : N → ℂ) : ℂ :=
  star (hM.eigenvectorBasis k).ofLp ⬝ᵥ v

private lemma inner_cf {N : Type*} [Fintype N] [DecidableEq N] {M : Matrix N N ℂ} (hM : M.IsHermitian)
    (k : N) (v : N → ℂ) : inner ℂ (hM.eigenvectorBasis k) (WithLp.toLp 2 v) = cf hM k v :=
  (EuclideanSpace.inner_eq_star_dotProduct _ _).trans (dotProduct_comm _ _)

/-- Parseval. -/
private lemma cf_parseval {N : Type*} [Fintype N] [DecidableEq N] {M : Matrix N N ℂ}
    (hM : M.IsHermitian) (v : N → ℂ) : ∑ k, ‖cf hM k v‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  calc ∑ k, ‖cf hM k v‖ ^ 2
      = ∑ k, ‖(inner ℂ (hM.eigenvectorBasis k) (WithLp.toLp 2 v) : ℂ)‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ => by rw [inner_cf]
    _ = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ N)‖ ^ 2 :=
        hM.eigenvectorBasis.sum_sq_norm_inner_right (WithLp.toLp 2 v)
    _ = ∑ x, ‖v x‖ ^ 2 := EuclideanSpace.norm_sq_eq _

private lemma cf_unit {N : Type*} [Fintype N] [DecidableEq N] {M : Matrix N N ℂ}
    (hM : M.IsHermitian) (k : N) : ∑ x, ‖(hM.eigenvectorBasis k).ofLp x‖ ^ 2 = 1 := by
  have h1 : ‖hM.eigenvectorBasis k‖ = 1 := hM.eigenvectorBasis.norm_eq_one k
  have h2 := EuclideanSpace.norm_sq_eq (hM.eigenvectorBasis k)
  rw [h1, one_pow] at h2
  exact h2.symm

private lemma cf_mulVec {N : Type*} [Fintype N] [DecidableEq N] {M : Matrix N N ℂ}
    (hM : M.IsHermitian) (k : N) (v : N → ℂ) :
    cf hM k (M.mulVec v) = (hM.eigenvalues k : ℂ) * cf hM k v := by
  have e : M.mulVec (hM.eigenvectorBasis k).ofLp
      = hM.eigenvalues k • (hM.eigenvectorBasis k).ofLp := hM.mulVec_eigenvectorBasis k
  have e2 : Matrix.vecMul (star (hM.eigenvectorBasis k).ofLp) M
      = star (M.mulVec (hM.eigenvectorBasis k).ofLp) := by
    rw [Matrix.star_mulVec, hM.eq]
  unfold cf
  rw [Matrix.dotProduct_mulVec, e2, e]
  first
    | rw [star_smul, smul_dotProduct, star_trivial (hM.eigenvalues k), Complex.real_smul]
    | simp [dotProduct, Finset.mul_sum, mul_assoc]

private lemma conj_mul_aux (l : ℝ) (z : ℂ) : conj z * ((l : ℂ) * z) = ((l * ‖z‖ ^ 2 : ℝ) : ℂ) := by
  have h : conj z * z = (‖z‖ : ℂ) ^ 2 := Complex.conj_mul' z
  rw [mul_left_comm, h, Complex.ofReal_mul, Complex.ofReal_pow]

private lemma form_eq {N : Type*} [Fintype N] [DecidableEq N] {M : Matrix N N ℂ}
    (hM : M.IsHermitian) (v : N → ℂ) :
    star v ⬝ᵥ M.mulVec v = ∑ k, ((hM.eigenvalues k * ‖cf hM k v‖ ^ 2 : ℝ) : ℂ) := by
  have h := hM.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 v) (WithLp.toLp 2 (M.mulVec v))
  have h0 : inner ℂ (WithLp.toLp 2 v : EuclideanSpace ℂ N) (WithLp.toLp 2 (M.mulVec v))
      = star v ⬝ᵥ M.mulVec v :=
    (EuclideanSpace.inner_eq_star_dotProduct _ _).trans (dotProduct_comm _ _)
  refine (h0.symm.trans h.symm).trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : inner ℂ (WithLp.toLp 2 v : EuclideanSpace ℂ N) (hM.eigenvectorBasis k)
      = conj (cf hM k v) := by
    rw [← inner_cf]
    exact (inner_conj_symm _ _).symm
  have h2 : inner ℂ (hM.eigenvectorBasis k) (WithLp.toLp 2 (M.mulVec v))
      = (hM.eigenvalues k : ℂ) * cf hM k v := (inner_cf hM k _).trans (cf_mulVec hM k v)
  exact (congrArg₂ (fun a b : ℂ => a * b) h1 h2).trans (conj_mul_aux _ _)

private lemma form_re {N : Type*} [Fintype N] [DecidableEq N] {M : Matrix N N ℂ}
    (hM : M.IsHermitian) (v : N → ℂ) :
    (star v ⬝ᵥ M.mulVec v).re = ∑ k, hM.eigenvalues k * ‖cf hM k v‖ ^ 2 := by
  rw [form_eq, ← Complex.ofReal_sum, Complex.ofReal_re]

private lemma cf_sum {N ι : Type*} [Fintype N] [DecidableEq N] [Fintype ι] {M : Matrix N N ℂ}
    (hM : M.IsHermitian) (k : N) (c : ι → ℂ) (v : ι → N → ℂ) :
    cf hM k (fun x => ∑ i, c i * v i x) = ∑ i, c i * cf hM k (v i) := by
  simp only [cf, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

/-- The row sums are at most one. -/
private lemma row_le {N ι : Type*} [Fintype N] [DecidableEq N] [Fintype ι] {M : Matrix N N ℂ}
    (hM : M.IsHermitian) (v : ι → N → ℂ)
    (hv : ∀ c : ι → ℂ, ∑ x, ‖∑ i, c i * v i x‖ ^ 2 ≤ ∑ i, ‖c i‖ ^ 2) (i : ι) :
    ∑ k, ‖cf hM k (v i)‖ ^ 2 ≤ 1 := by
  classical
  have h := hv (fun j => if j = i then 1 else 0)
  have h1 : ∀ x, ∑ j, (if j = i then (1 : ℂ) else 0) * v j x = v i x := by
    intro x
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl, one_mul]
    · intro j _ hj
      rw [ite_eq_right hj, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : ∑ j, ‖(if j = i then (1 : ℂ) else 0)‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl, norm_one, one_pow]
    · intro j _ hj
      rw [ite_eq_right hj, norm_zero]
      norm_num
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [cf_parseval]
  calc ∑ x, ‖v i x‖ ^ 2
      = ∑ x, ‖∑ j, (if j = i then (1 : ℂ) else 0) * v j x‖ ^ 2 :=
        Finset.sum_congr rfl fun x _ => by rw [h1]
    _ ≤ ∑ j, ‖(if j = i then (1 : ℂ) else 0)‖ ^ 2 := h
    _ = 1 := h2

/-- The column sums are at most one. -/
private lemma col_le {N ι : Type*} [Fintype N] [DecidableEq N] [Fintype ι] {M : Matrix N N ℂ}
    (hM : M.IsHermitian) (v : ι → N → ℂ)
    (hv : ∀ c : ι → ℂ, ∑ x, ‖∑ i, c i * v i x‖ ^ 2 ≤ ∑ i, ‖c i‖ ^ 2) (k : N) :
    ∑ i, ‖cf hM k (v i)‖ ^ 2 ≤ 1 := by
  set t : ℝ := ∑ i, ‖cf hM k (v i)‖ ^ 2 with ht
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h := hv (fun i => conj (cf hM k (v i)))
  have h1 : ∑ i, ‖conj (cf hM k (v i))‖ ^ 2 = t :=
    Finset.sum_congr rfl fun i _ => by rw [Complex.norm_conj]
  have h2 : cf hM k (fun x => ∑ i, conj (cf hM k (v i)) * v i x) = (t : ℂ) := by
    rw [cf_sum, ht, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 := conj_mul_aux 1 (cf hM k (v i))
    rwa [Complex.ofReal_one, one_mul, one_mul] at h3
  have h4 : ‖cf hM k (fun x => ∑ i, conj (cf hM k (v i)) * v i x)‖ ^ 2
      ≤ ∑ k', ‖cf hM k' (fun x => ∑ i, conj (cf hM k (v i)) * v i x)‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun k' => ‖cf hM k' (fun x => ∑ i, conj (cf hM k (v i)) * v i x)‖ ^ 2)
      (fun k' _ => sq_nonneg _) (Finset.mem_univ k)
  rw [cf_parseval, h2, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h4
  have h5 : t ^ 2 ≤ t := h4.trans (h.trans_eq h1)
  by_contra hlt
  have h6 : 1 < t := not_le.mp hlt
  nlinarith [mul_pos (sub_pos.mpr h6) (lt_trans one_pos h6)]

/-- Jensen for `x ^ p` with weights of total mass at most one. -/
private lemma jensen_sub {N : Type*} [Fintype N] (p : ℝ) (hp : 1 ≤ p) (w z : N → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k ≤ 1) (hz : ∀ k, 0 ≤ z k) :
    (∑ k, w k * z k) ^ p ≤ ∑ k, w k * z k ^ p := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (s := (Finset.univ : Finset (Option N)))
    (fun o => o.elim (1 - ∑ k, w k) w) (fun o => o.elim 0 z)
    (by
      intro o _
      cases o with
      | none => exact sub_nonneg.mpr hw1
      | some k => exact hw k)
    (by
      rw [Fintype.sum_option]
      exact sub_add_cancel _ _)
    (by
      intro o _
      cases o with
      | none => exact le_refl _
      | some k => exact hz k) hp
  rw [Fintype.sum_option, Fintype.sum_option] at h
  simp only [Option.elim_none, Option.elim_some] at h
  have hp0 : p ≠ 0 := by linarith
  rwa [Real.zero_rpow hp0, mul_zero, zero_add, zero_add] at h

private lemma neg_form_le {N : Type*} [Fintype N] [DecidableEq N] {M : Matrix N N ℂ}
    (hM : M.IsHermitian) (v : N → ℂ) :
    max 0 (-(star v ⬝ᵥ M.mulVec v).re)
      ≤ ∑ k, ‖cf hM k v‖ ^ 2 * max 0 (-hM.eigenvalues k) := by
  refine max_le (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (le_max_left _ _)) ?_
  rw [form_re, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h : ‖cf hM k v‖ ^ 2 * (-hM.eigenvalues k) ≤ ‖cf hM k v‖ ^ 2 * max 0 (-hM.eigenvalues k) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
  have e : -(hM.eigenvalues k * ‖cf hM k v‖ ^ 2) = ‖cf hM k v‖ ^ 2 * (-hM.eigenvalues k) := by
    rw [mul_neg, mul_comm]
  exact e.trans_le h

/-- The Berezin--Peierls inequality for negative parts, for a family of vectors `v` that is the image of an orthonormal
family under a contraction. -/
theorem peierls_neg {N ι : Type*} [Fintype N] [DecidableEq N] [Fintype ι] (p : ℝ) (hp : 1 ≤ p)
    {M : Matrix N N ℂ} (hM : M.IsHermitian) (v : ι → N → ℂ)
    (hv : ∀ c : ι → ℂ, ∑ x, ‖∑ i, c i * v i x‖ ^ 2 ≤ ∑ i, ‖c i‖ ^ 2) :
    ∑ i, (max 0 (-(star (v i) ⬝ᵥ M.mulVec (v i)).re)) ^ p ≤ negMoment p hM := by
  have hp0 : 0 ≤ p := by linarith
  calc ∑ i, (max 0 (-(star (v i) ⬝ᵥ M.mulVec (v i)).re)) ^ p
      ≤ ∑ i, ∑ k, ‖cf hM k (v i)‖ ^ 2 * (max 0 (-hM.eigenvalues k)) ^ p := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (Real.rpow_le_rpow (le_max_left _ _) (neg_form_le hM (v i)) hp0).trans
          (jensen_sub p hp (fun k => ‖cf hM k (v i)‖ ^ 2) (fun k => max 0 (-hM.eigenvalues k))
            (fun k => sq_nonneg _) (row_le hM v hv i) (fun k => le_max_left _ _))
    _ = ∑ k, (∑ i, ‖cf hM k (v i)‖ ^ 2) * (max 0 (-hM.eigenvalues k)) ^ p := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ k, (max 0 (-hM.eigenvalues k)) ^ p := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_of_le_one_left (Real.rpow_nonneg (le_max_left _ _) p) (col_le hM v hv k)
    _ = negMoment p hM := rfl

/-- `Tr (M γ) ≥ -B Tr M_-` for `0 ≤ γ ≤ B`, where `γ` is given by a finite family of vectors. -/
theorem trace_ge_neg {N ι : Type*} [Fintype N] [DecidableEq N] [Fintype ι]
    {M : Matrix N N ℂ} (hM : M.IsHermitian) (B : ℝ) (v : ι → N → ℂ)
    (hv : ∀ c : N → ℂ, ∑ i, ‖∑ x, conj (c x) * v i x‖ ^ 2 ≤ B * ∑ x, ‖c x‖ ^ 2) :
    -(B * negMoment 1 hM) ≤ ∑ i, (star (v i) ⬝ᵥ M.mulVec (v i)).re := by
  have hS : ∀ k, ∑ i, ‖cf hM k (v i)‖ ^ 2 ≤ B := by
    intro k
    have h := hv (hM.eigenvectorBasis k).ofLp
    rw [cf_unit, mul_one] at h
    exact h
  have hm : negMoment 1 hM = ∑ k, max 0 (-hM.eigenvalues k) :=
    Finset.sum_congr rfl fun k _ => Real.rpow_one _
  have hE : ∑ i, (star (v i) ⬝ᵥ M.mulVec (v i)).re
      = ∑ k, hM.eigenvalues k * ∑ i, ‖cf hM k (v i)‖ ^ 2 := by
    calc ∑ i, (star (v i) ⬝ᵥ M.mulVec (v i)).re
        = ∑ i, ∑ k, hM.eigenvalues k * ‖cf hM k (v i)‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ => form_re hM (v i)
      _ = ∑ k, ∑ i, hM.eigenvalues k * ‖cf hM k (v i)‖ ^ 2 := Finset.sum_comm
      _ = ∑ k, hM.eigenvalues k * ∑ i, ‖cf hM k (v i)‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  rw [hE, hm, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h0 : 0 ≤ ∑ i, ‖cf hM k (v i)‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_right (hS k) (le_max_left 0 (-hM.eigenvalues k))
  have h2 := mul_le_mul_of_nonneg_left (le_max_right 0 (-hM.eigenvalues k)) h0
  linarith

end HubbardDoping.Trace
