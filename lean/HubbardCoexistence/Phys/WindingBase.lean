-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Reset
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Preparations for Proposition 5.1 -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace

/-- Expansion of a symmetric form along a line. -/
private lemma qf_add_smul_real {κ : Type*} [Fintype κ] {A : κ → κ → ℝ} (hA : ∀ s t, A s t = A t s)
    (ψ r : κ → ℝ) (x : ℝ) : qf A (fun s => ψ s + x * r s) =
      qf A ψ + 2 * x * (∑ s, r s * ∑ t, A s t * ψ t) + x ^ 2 * qf A r := by
  have hsw : ∑ s, ∑ t, A s t * (ψ s * r t) = ∑ s, ∑ t, A s t * (r s * ψ t) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [hA]; ring
  have e1 : ∑ s, r s * ∑ t, A s t * ψ t = ∑ s, ∑ t, A s t * (r s * ψ t) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have e2 : qf A (fun s => ψ s + x * r s) = qf A ψ + x * ∑ s, ∑ t, A s t * (ψ s * r t) +
      x * ∑ s, ∑ t, A s t * (r s * ψ t) + x ^ 2 * qf A r := by
    unfold qf
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [e2, hsw, e1]; ring

private lemma nsq_add_smul_real {κ : Type*} [Fintype κ] (ψ r : κ → ℝ) (x : ℝ) :
    nsq (fun s => ψ s + x * r s) = nsq ψ + 2 * x * (∑ s, ψ s * r s) + x ^ 2 * nsq r := by
  unfold nsq
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- A nonnegative quadratic without constant term has no linear term. -/
private lemma eq_zero_of_quadratic {b c : ℝ} (h : ∀ x : ℝ, 0 ≤ 2 * x * b + x ^ 2 * c) : b = 0 := by
  have hc : 0 < |c| + 1 := by positivity
  have h1 := h (-(b / (|c| + 1)))
  have h2 : 2 * -(b / (|c| + 1)) * b + (-(b / (|c| + 1))) ^ 2 * c =
      (b / (|c| + 1)) ^ 2 * (c - 2 * (|c| + 1)) := by
    field_simp
    ring
  rw [h2] at h1
  have h3 : c - 2 * (|c| + 1) < 0 := by linarith [le_abs_self c, abs_nonneg c]
  have h4 : (b / (|c| + 1)) ^ 2 = 0 := by nlinarith [sq_nonneg (b / (|c| + 1))]
  have h5 : b / (|c| + 1) = 0 := by simpa using h4
  exact (div_eq_zero_iff.mp h5).resolve_right hc.ne'

/-- A minimizer of a symmetric matrix on a sector satisfies the eigenvalue equation there. -/
theorem minimizer_eigen {κ : Type*} [Fintype κ] {A : κ → κ → ℝ} (hA : ∀ s t, A s t = A t s)
    {P : κ → Prop} {ψ : κ → ℝ} (hψ : SuppOn P ψ) (h1 : nsq ψ = 1) (hmin : qf A ψ = bot A P) :
    ∀ s, P s → ∑ t, A s t * ψ t = bot A P * ψ s := by
  classical
  set E := bot A P with hE
  let r : κ → ℝ := fun s => if P s then ∑ t, A s t * ψ t - E * ψ s else 0
  have hrs : SuppOn P r := fun s hs => by simp [r, hs]
  have key : ∀ x : ℝ, 0 ≤ 2 * x * ∑ s, r s ^ 2 + x ^ 2 * (qf A r - E * nsq r) := by
    intro x
    have h2 : E * nsq (fun s => ψ s + x * r s) ≤ qf A fun s => ψ s + x * r s :=
      bot_mul_nsq_le_real A P fun s hs => by simp [hψ s hs, hrs s hs]
    have e1 := qf_add_smul_real hA ψ r x
    have e2 := nsq_add_smul_real ψ r x
    have e3 : ∑ s, r s ^ 2 = ∑ s, r s * ∑ t, A s t * ψ t - E * ∑ s, ψ s * r s := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : P s
      · simp only [r, hs, ite_true]; ring
      · simp [r, hs]
    rw [e1, e2, hmin, h1] at h2
    rw [e3]
    linarith
  have hz : ∑ s, r s ^ 2 = 0 := eq_zero_of_quadratic key
  intro s hs
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg (r t)).mp hz s
    (Finset.mem_univ s)
  have h4 : r s = 0 := by simpa using h3
  simp only [r, hs, ite_true] at h4
  linarith

/-! ### The kernel -/

/-- The summable weight `1 / (n + 1)^2`. -/
private def cw (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2

private lemma cw_pos (n : ℕ) : 0 < cw n := by unfold cw; positivity

private lemma sum_cw_le (N : ℕ) : ∑ n ∈ Finset.range (N + 1), cw n ≤ 2 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num [cw]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 : cw (N + 1) ≤ 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1 + 1) := by
      unfold cw
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    push_cast
    linarith

private lemma sum_cw_le_two (N : ℕ) : ∑ n ∈ Finset.range (N + 1), cw n ≤ 2 :=
  (sum_cw_le N).trans (by have : 0 < 1 / ((N : ℝ) + 1) := by positivity
                          linarith)

private lemma cw_mul_le (i j : ℕ) : cw i * cw j ≤ 4 * (cw i + cw j) * cw (i + j) := by
  unfold cw
  push_cast
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h : 1 ≤ 4 * (((i : ℝ) + 1) ^ 2 + ((j : ℝ) + 1) ^ 2) / ((i : ℝ) + j + 1) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((i : ℝ) - j)]
  have e : 4 * (1 / ((i : ℝ) + 1) ^ 2 + 1 / ((j : ℝ) + 1) ^ 2) * (1 / ((i : ℝ) + j + 1) ^ 2) =
      4 * (((i : ℝ) + 1) ^ 2 + ((j : ℝ) + 1) ^ 2) / ((i : ℝ) + j + 1) ^ 2 *
        (1 / ((i : ℝ) + 1) ^ 2 * (1 / ((j : ℝ) + 1) ^ 2)) := by
    field_simp
    ring
  rw [e]
  exact le_mul_of_one_le_left (by positivity) h

private lemma cw_le_succ (n : ℕ) : cw n ≤ 4 * cw (n + 1) := by
  unfold cw
  push_cast
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private lemma cw_le_inv {n N : ℕ} (hN : 0 < N) (h : N ≤ n) : cw n ≤ 1 / (N : ℝ) := by
  unfold cw
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (N : ℝ) ≤ n := by exact_mod_cast h
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

private lemma sum_cw_tail_le {N : ℕ} (hN : 0 < N) :
    ∑ k ∈ Finset.range N, cw (N + 1 + k) ≤ 1 / (N : ℝ) := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc ∑ k ∈ Finset.range N, cw (N + 1 + k) ≤ ∑ _k ∈ Finset.range N, 1 / ((N : ℝ) * N) := by
        refine Finset.sum_le_sum fun k _ => ?_
        unfold cw
        push_cast
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    _ = 1 / (N : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

section Kernel

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The normalized adjacency matrix. -/
private def walk (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) : Matrix V V ℝ :=
  fun a b => if G.Adj a b then 1 / ((Δ : ℝ) + 1) else 0

variable (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)

omit [Fintype V] [DecidableEq V] in
private lemma walk_nonneg (a b : V) : 0 ≤ walk G Δ a b := by
  unfold walk; split_ifs <;> positivity

omit [DecidableEq V] in
private lemma walk_row (h : DegLe G Δ) (a : V) : ∑ z, walk G Δ a z ≤ 1 := by
  unfold walk
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [div_le_one (by positivity)]
  have : ((Finset.univ.filter fun y => G.Adj a y).card : ℝ) ≤ Δ := by exact_mod_cast h a
  linarith

private lemma walk_pow_nonneg (n : ℕ) (a b : V) : 0 ≤ (walk G Δ ^ n) a b := by
  induction n generalizing a b with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (walk_nonneg G Δ a z) (ih z b)

private lemma walk_pow_row (h : DegLe G Δ) (n : ℕ) (a : V) : ∑ z, (walk G Δ ^ n) a z ≤ 1 := by
  induction n generalizing a with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    simp_rw [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc ∑ y, walk G Δ a y * ∑ z, (walk G Δ ^ n) y z ≤ ∑ y, walk G Δ a y * 1 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (walk_nonneg G Δ a y)
      _ ≤ 1 := by simpa using walk_row G Δ h a

private lemma walk_pow_le_one (h : DegLe G Δ) (n : ℕ) (a b : V) : (walk G Δ ^ n) a b ≤ 1 :=
  (Finset.single_le_sum (f := fun z => (walk G Δ ^ n) a z) (fun z _ => walk_pow_nonneg G Δ n a z)
    (Finset.mem_univ b)).trans (walk_pow_row G Δ h n a)

private lemma walk_pow_symm (n : ℕ) (a b : V) : (walk G Δ ^ n) a b = (walk G Δ ^ n) b a := by
  have h1 : (walk G Δ).transpose = walk G Δ := by
    ext x y
    simp [walk, Matrix.transpose_apply, G.adj_comm]
  have h2 : (walk G Δ ^ n).transpose = walk G Δ ^ n := by rw [Matrix.transpose_pow, h1]
  exact congrFun (congrFun h2 b) a

private lemma walk_pow_shift (n : ℕ) {a a' : V} (h : G.Adj a a') (b : V) :
    (walk G Δ ^ n) a' b ≤ ((Δ : ℝ) + 1) * (walk G Δ ^ (n + 1)) a b := by
  rw [pow_succ', Matrix.mul_apply]
  have h1 : walk G Δ a a' * (walk G Δ ^ n) a' b ≤ ∑ z, walk G Δ a z * (walk G Δ ^ n) z b :=
    Finset.single_le_sum (f := fun z => walk G Δ a z * (walk G Δ ^ n) z b)
      (fun z _ => mul_nonneg (walk_nonneg G Δ a z) (walk_pow_nonneg G Δ n z b)) (Finset.mem_univ a')
  have h2 : walk G Δ a a' = 1 / ((Δ : ℝ) + 1) := by simp [walk, h]
  have hD : (0 : ℝ) < (Δ : ℝ) + 1 := by positivity
  calc (walk G Δ ^ n) a' b = ((Δ : ℝ) + 1) * (walk G Δ a a' * (walk G Δ ^ n) a' b) := by
        rw [h2]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hD.le

/-- The weighted sum of walk matrices up to length `N`. -/
private def walkSum (N : ℕ) (a b : V) : ℝ := ∑ n ∈ Finset.range (N + 1), cw n * (walk G Δ ^ n) a b

private lemma walkSum_nonneg (N : ℕ) (a b : V) : 0 ≤ walkSum G Δ N a b :=
  Finset.sum_nonneg fun n _ => mul_nonneg (cw_pos n).le (walk_pow_nonneg G Δ n a b)

private lemma walkSum_symm (N : ℕ) (a b : V) : walkSum G Δ N a b = walkSum G Δ N b a :=
  Finset.sum_congr rfl fun n _ => by rw [walk_pow_symm]

private lemma walkSum_row (h : DegLe G Δ) (N : ℕ) (a : V) : ∑ z, walkSum G Δ N a z ≤ 2 := by
  unfold walkSum
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) (sum_cw_le_two N)
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (cw_pos n).le (walk_pow_row G Δ h n a)

/-- Tails of the walk sum, up to length `2N`, are controlled by the sum up to `N` and a constant. -/
private lemma walkSum_tail (h : DegLe G Δ) {N : ℕ} (hN : 0 < N) {i : ℕ} (hi : i ≤ N) (a b : V) :
    ∑ j ∈ Finset.range (N + 1), cw (i + j) * (walk G Δ ^ (i + j)) a b ≤
      walkSum G Δ N a b + 1 / (N : ℝ) := by
  have hnn : ∀ n, 0 ≤ cw n * (walk G Δ ^ n) a b := fun n =>
    mul_nonneg (cw_pos n).le (walk_pow_nonneg G Δ n a b)
  calc ∑ j ∈ Finset.range (N + 1), cw (i + j) * (walk G Δ ^ (i + j)) a b
      = ∑ n ∈ (Finset.range (N + 1)).map (addLeftEmbedding i), cw n * (walk G Δ ^ n) a b := by
        rw [Finset.sum_map]; rfl
    _ ≤ ∑ n ∈ Finset.range (N + 1 + N), cw n * (walk G Δ ^ n) a b := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => hnn n
        intro n hn
        simp only [Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply] at hn ⊢
        omega
    _ = walkSum G Δ N a b + ∑ k ∈ Finset.range N, cw (N + 1 + k) * (walk G Δ ^ (N + 1 + k)) a b := by
        rw [Finset.sum_range_add]; rfl
    _ ≤ walkSum G Δ N a b + 1 / (N : ℝ) := by
        refine add_le_add le_rfl (le_trans (Finset.sum_le_sum fun k _ => ?_) (sum_cw_tail_le hN))
        exact mul_le_of_le_one_right (cw_pos _).le (walk_pow_le_one G Δ h _ a b)

private lemma walkSum_conv (h : DegLe G Δ) {N : ℕ} (hN : 0 < N) (a b : V) :
    ∑ z, walkSum G Δ N a z * walkSum G Δ N z b ≤ 16 * (walkSum G Δ N a b + 1 / (N : ℝ)) := by
  set R := Finset.range (N + 1) with hR
  have e1 : ∑ z, walkSum G Δ N a z * walkSum G Δ N z b =
      ∑ i ∈ R, ∑ j ∈ R, cw i * cw j * (walk G Δ ^ (i + j)) a b := by
    unfold walkSum
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  have e2 : ∑ i ∈ R, ∑ j ∈ R, cw j * (cw (i + j) * (walk G Δ ^ (i + j)) a b) =
      ∑ i ∈ R, ∑ j ∈ R, cw i * (cw (i + j) * (walk G Δ ^ (i + j)) a b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [add_comm j i]
  have hT : 0 ≤ walkSum G Δ N a b + 1 / (N : ℝ) :=
    add_nonneg (walkSum_nonneg G Δ N a b) (by positivity)
  have e3 : ∑ i ∈ R, ∑ j ∈ R, cw i * (cw (i + j) * (walk G Δ ^ (i + j)) a b) ≤
      2 * (walkSum G Δ N a b + 1 / (N : ℝ)) := by
    calc _ ≤ ∑ i ∈ R, cw i * (walkSum G Δ N a b + 1 / (N : ℝ)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left (walkSum_tail G Δ h hN ?_ a b) (cw_pos i).le
          rw [hR, Finset.mem_range] at hi; omega
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_cw_le_two N) hT
  rw [e1]
  calc ∑ i ∈ R, ∑ j ∈ R, cw i * cw j * (walk G Δ ^ (i + j)) a b
      ≤ ∑ i ∈ R, ∑ j ∈ R, (4 * (cw i * (cw (i + j) * (walk G Δ ^ (i + j)) a b)) +
          4 * (cw j * (cw (i + j) * (walk G Δ ^ (i + j)) a b))) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have := mul_le_mul_of_nonneg_right (cw_mul_le i j) (walk_pow_nonneg G Δ (i + j) a b)
        linarith
    _ = 8 * ∑ i ∈ R, ∑ j ∈ R, cw i * (cw (i + j) * (walk G Δ ^ (i + j)) a b) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp_rw [← Finset.mul_sum] at e2
        rw [e2]; ring
    _ ≤ _ := by linarith

private lemma walkSum_shift (h : DegLe G Δ) {N : ℕ} (hN : 0 < N) {a a' : V} (haa : G.Adj a a')
    (b : V) : walkSum G Δ N a' b ≤ 4 * ((Δ : ℝ) + 1) * (walkSum G Δ N a b + 1 / (N : ℝ)) := by
  have hD : (0 : ℝ) < (Δ : ℝ) + 1 := by positivity
  have hnn : ∀ n, 0 ≤ cw n * (walk G Δ ^ n) a b := fun n =>
    mul_nonneg (cw_pos n).le (walk_pow_nonneg G Δ n a b)
  calc walkSum G Δ N a' b
      ≤ ∑ n ∈ Finset.range (N + 1),
          4 * ((Δ : ℝ) + 1) * (cw (n + 1) * (walk G Δ ^ (n + 1)) a b) := by
        refine Finset.sum_le_sum fun n _ => ?_
        calc cw n * (walk G Δ ^ n) a' b
            ≤ (4 * cw (n + 1)) * (((Δ : ℝ) + 1) * (walk G Δ ^ (n + 1)) a b) :=
              mul_le_mul (cw_le_succ n) (walk_pow_shift G Δ n haa b) (walk_pow_nonneg G Δ n a' b)
                (by have := cw_pos (n + 1); positivity)
          _ = _ := by ring
    _ = 4 * ((Δ : ℝ) + 1) * ∑ n ∈ Finset.range (N + 1), cw (n + 1) * (walk G Δ ^ (n + 1)) a b := by
        rw [Finset.mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have e1 := Finset.sum_range_succ' (fun n => cw n * (walk G Δ ^ n) a b) (N + 1)
        have e2 := Finset.sum_range_succ (fun n => cw n * (walk G Δ ^ n) a b) (N + 1)
        have e3 : cw (N + 1) * (walk G Δ ^ (N + 1)) a b ≤ 1 / (N : ℝ) :=
          (mul_le_of_le_one_right (cw_pos _).le (walk_pow_le_one G Δ h _ a b)).trans
            (cw_le_inv hN (Nat.le_succ N))
        have e4 := hnn 0
        unfold walkSum
        linarith

private lemma walkSum_adj {N : ℕ} (hN : 0 < N) {a b : V} (hab : G.Adj a b) :
    1 ≤ 4 * ((Δ : ℝ) + 1) * walkSum G Δ N a b := by
  have h1 : cw 1 * (walk G Δ ^ 1) a b ≤ walkSum G Δ N a b :=
    Finset.single_le_sum (f := fun n => cw n * (walk G Δ ^ n) a b)
      (fun n _ => mul_nonneg (cw_pos n).le (walk_pow_nonneg G Δ n a b))
      (Finset.mem_range.mpr (by omega))
  have h2 : cw 1 * (walk G Δ ^ 1) a b = 1 / (4 * ((Δ : ℝ) + 1)) := by
    rw [pow_one]
    simp only [walk, hab, ite_true, cw]
    norm_num
    ring
  have hD : (0 : ℝ) < 4 * ((Δ : ℝ) + 1) := by positivity
  rw [h2, div_le_iff₀ hD] at h1
  linarith

omit [DecidableEq V] in
private lemma sum_card_inv (hN : 0 < Fintype.card V) :
    ∑ _z : V, 1 / (Fintype.card V : ℝ) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

end Kernel

/-- A positive symmetric kernel on a graph of degree at most `Δ`, summable and stable under convolution
and under moving one argument along a bond, with one constant for all graphs. -/
theorem exists_kernel (Δ : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], DegLe G Δ →
      ∃ K : V → V → ℝ, (∀ a b, 0 < K a b) ∧ (∀ a b, K a b = K b a) ∧
        (∀ a, ∑ z, K a z ≤ C) ∧ (∀ a b, ∑ z, K a z * K z b ≤ C * K a b) ∧
        (∀ a a' b, G.Adj a a' → K a' b ≤ C * K a b) ∧ (∀ a b, G.Adj a b → 1 ≤ C * K a b) := by
  have hD : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg Δ
  refine ⟨4 * ((Δ : ℝ) + 1) + 21, by linarith, ?_⟩
  intro V _ _ G _ hG
  set N := Fintype.card V with hNdef
  have hN : V → 0 < N := fun a => Fintype.card_pos_iff.mpr ⟨a⟩
  have hNi : V → 0 < 1 / (N : ℝ) := fun a => by have := hN a; positivity
  have hS := walkSum_nonneg G Δ N
  refine ⟨fun a b => walkSum G Δ N a b + 1 / (N : ℝ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    exact add_pos_of_nonneg_of_pos (hS a b) (hNi a)
  · intro a b
    exact congrArg (· + 1 / (N : ℝ)) (walkSum_symm G Δ N a b)
  · intro a
    rw [Finset.sum_add_distrib, sum_card_inv (hN a)]
    linarith [walkSum_row G Δ hG N a]
  · intro a b
    have h1 := walkSum_conv G Δ hG (hN a) a b
    have h2 := walkSum_row G Δ hG N a
    have h3 : ∑ z, walkSum G Δ N z b ≤ 2 := by
      simp_rw [walkSum_symm G Δ N _ b]
      exact walkSum_row G Δ hG N b
    have e1 : ∑ z, (walkSum G Δ N a z + 1 / (N : ℝ)) * (walkSum G Δ N z b + 1 / (N : ℝ)) =
        ∑ z, walkSum G Δ N a z * walkSum G Δ N z b +
          1 / (N : ℝ) * (∑ z, walkSum G Δ N a z + ∑ z, walkSum G Δ N z b) + 1 / (N : ℝ) := by
      have : ∀ z, (walkSum G Δ N a z + 1 / (N : ℝ)) * (walkSum G Δ N z b + 1 / (N : ℝ)) =
          walkSum G Δ N a z * walkSum G Δ N z b +
            1 / (N : ℝ) * (walkSum G Δ N a z + walkSum G Δ N z b) + 1 / (N : ℝ) * (1 / (N : ℝ)) :=
        fun z => by ring
      rw [Finset.sum_congr rfl fun z _ => this z, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, sum_card_inv (hN a), mul_one]
    rw [e1]
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) (hNi a).le
    have h5 := mul_nonneg hD (add_nonneg (hS a b) (hNi a).le)
    nlinarith [hS a b, hNi a]
  · intro a a' b h
    have h1 := walkSum_shift G Δ hG (hN a) h b
    nlinarith [hS a b, hNi a]
  · intro a b h
    have h1 := walkSum_adj G Δ (hN a) h
    nlinarith [hS a b, hNi a, mul_nonneg hD (hNi a).le]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph with all bonds at the sites of `P` removed. -/
def offGraph (G : SimpleGraph V) (P : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ P ∧ y ∉ P
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) :
    DecidableRel (offGraph G P).Adj := fun x y => by unfold offGraph; infer_instance

/-! ### Prescribed defects -/

/-- The orbitals to flip: at each site of `P` the prescribed defect becomes a single up spin. -/
private def flipSet (P D : Finset V) : Conf V :=
  Finset.univ.filter fun p => p.1 ∈ P ∧ (p.2 = 1 ↔ p.1 ∈ D)

private lemma mem_flipSet {P D : Finset V} {x : V} {σ : Fin 2} :
    (x, σ) ∈ flipSet P D ↔ x ∈ P ∧ (σ = 1 ↔ x ∈ D) := by simp [flipSet]

/-- The configurations of `prescribed_lower`. -/
private def Presc (m : ℕ) (P D : Finset V) (c : TagConf V) : Prop :=
  TagValid m c ∧ ∀ x ∈ P, x ∉ c.1 ∧ ∀ σ : Fin 2, ((x, σ) ∈ c.2 ↔ x ∈ D)

/-- Flipping a fixed set of orbitals. -/
private def flipEquiv (T : Conf V) : TagConf V ≃ TagConf V where
  toFun c := (c.1, symmDiff c.2 T)
  invFun c := (c.1, symmDiff c.2 T)
  left_inv c := by simp
  right_inv c := by simp

private lemma prod_symmDiff_of_sq {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (hf : ∀ i, f i * f i = 1)
    (S T : Finset ι) : ∏ k ∈ symmDiff S T, f k = (∏ k ∈ S, f k) * ∏ k ∈ T, f k := by
  have h1 : ∏ k ∈ S, f k = (∏ k ∈ S \ T, f k) * ∏ k ∈ S ∩ T, f k := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have h2 : ∏ k ∈ T, f k = (∏ k ∈ T \ S, f k) * ∏ k ∈ S ∩ T, f k := by
    rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter T S),
      Finset.sdiff_union_inter]
  have h3 : (∏ k ∈ S ∩ T, f k) * ∏ k ∈ S ∩ T, f k = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ => hf k
  have h4 : ∏ k ∈ symmDiff S T, f k = (∏ k ∈ S \ T, f k) * ∏ k ∈ T \ S, f k := by
    rw [symmDiff_def, Finset.sup_eq_union, Finset.prod_union disjoint_sdiff_sdiff]
  rw [h1, h2, h4]
  linear_combination (-(∏ k ∈ S \ T, f k) * ∏ k ∈ T \ S, f k) * h3

section Flip

variable {ι : Type*} [DecidableEq ι] (s : SignRule ι) (T : Finset ι)

/-- Sign of one orbital against the flipped set. -/
private def flipWeight (l : ι) : ℝ := ∏ k ∈ T, s.sgn k l

omit [DecidableEq ι] in
private lemma flipWeight_sq (l : ι) : flipWeight s T l * flipWeight s T l = 1 := by
  unfold flipWeight
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k _ => s.sq_one k l

/-- Gauge that undoes the flip. -/
private def flipGauge (S : Finset ι) : ℝ := ∏ l ∈ S, flipWeight s T l

omit [DecidableEq ι] in
private lemma flipGauge_sq (S : Finset ι) : flipGauge s T S * flipGauge s T S = 1 := by
  unfold flipGauge
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun l _ => flipWeight_sq s T l

private lemma flipGauge_hop {a b : ι} {S : Finset ι} (hb : b ∈ S) (ha : a ∉ S) :
    flipGauge s T (hopTo a b S) * flipGauge s T S = flipWeight s T a * flipWeight s T b := by
  have h1 : flipGauge s T (hopTo a b S) = flipWeight s T a * flipGauge s T (S.erase b) := by
    unfold flipGauge hopTo
    exact Finset.prod_insert fun h => ha (Finset.mem_of_mem_erase h)
  have h2 : flipGauge s T S = flipWeight s T b * flipGauge s T (S.erase b) :=
    (Finset.mul_prod_erase S _ hb).symm
  rw [h1, h2]
  linear_combination (flipWeight s T a * flipWeight s T b) * flipGauge_sq s T (S.erase b)

/-- A hop between two orbitals outside `T` keeps its amplitude up to the gauge. -/
private lemma hopAmp_flip {a b : ι} {S : Finset ι} (hb : b ∈ S) (ha : a ∉ S) (hbT : b ∉ T) :
    hopAmp s a b (symmDiff S T) =
      flipGauge s T (hopTo a b S) * flipGauge s T S * hopAmp s a b S := by
  have h1 : (symmDiff S T).erase b = symmDiff (S.erase b) T := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_symmDiff]
    by_cases hk : k = b
    · subst hk; simp [hbT]
    · simp [hk]
  have hsq : ∀ k, s.sgn k a * s.sgn k b * (s.sgn k a * s.sgn k b) = 1 := fun k => by
    linear_combination (s.sgn k b * s.sgn k b) * s.sq_one k a + s.sq_one k b
  unfold hopAmp
  rw [h1, prod_symmDiff_of_sq _ hsq, flipGauge_hop s T hb ha, Finset.prod_mul_distrib (s := T)]
  unfold flipWeight
  ring

private lemma hopTo_flip {a b : ι} (haT : a ∉ T) (hbT : b ∉ T) (S : Finset ι) :
    hopTo a b (symmDiff S T) = symmDiff (hopTo a b S) T := by
  ext k
  simp only [hopTo, Finset.mem_insert, Finset.mem_erase, Finset.mem_symmDiff]
  by_cases hk : k = a
  · subst hk; simp [haT]
  · by_cases hkb : k = b
    · subst hkb; simp [hbT, hk]
    · simp [hk, hkb]

end Flip

section Presc

variable {m : ℕ} {P D : Finset V} {c : TagConf V}

private lemma mem_flip_off {x : V} (hx : x ∉ P) (σ : Fin 2) (S : Conf V) :
    (x, σ) ∈ symmDiff S (flipSet P D) ↔ (x, σ) ∈ S := by
  simp [Finset.mem_symmDiff, mem_flipSet, hx]

private lemma mem_flip_on (hc : Presc m P D c) {x : V} (hx : x ∈ P) (σ : Fin 2) :
    (x, σ) ∈ symmDiff c.2 (flipSet P D) ↔ σ = 0 := by
  have h := (hc.2 x hx).2 σ
  rw [Finset.mem_symmDiff, mem_flipSet, h]
  by_cases hD : x ∈ D <;> fin_cases σ <;> simp [hx, hD]

private lemma isDefect_flip (hc : Presc m P D c) (x : V) :
    IsDefect c.2 x ↔ IsDefect (symmDiff c.2 (flipSet P D)) x ∨ x ∈ P := by
  unfold IsDefect
  by_cases hx : x ∈ P
  · simp [hx, (hc.2 x hx).2]
  · simp [hx, mem_flip_off hx]

private lemma not_isDefect_flip (hc : Presc m P D c) {x : V} (hx : x ∈ P) :
    ¬IsDefect (symmDiff c.2 (flipSet P D)) x := by
  unfold IsDefect
  simp [mem_flip_on hc hx]

private lemma defects_flip (hc : Presc m P D c) :
    defects c.2 = defects (symmDiff c.2 (flipSet P D)) + P.card := by
  unfold defects
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, isDefect_flip hc x]
    simp
  · rw [Finset.disjoint_left]
    intro x hx hxP
    exact not_isDefect_flip hc hxP (Finset.mem_filter.mp hx).2

private lemma tagValid_flip (hc : Presc m P D c) : TagValid m (flipEquiv (flipSet P D) c) := by
  refine ⟨hc.1.1, fun x hx σ => ?_⟩
  have hxP : x ∉ P := fun h => (hc.2 x h).1 hx
  exact fun h => hc.1.2 x hx σ ((mem_flip_off hxP σ c.2).mp h)

/-- One hop term before and after the flip. -/
private lemma hop_term_flip (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]
    {c' : TagConf V} (hc' : Presc m P D c') (hc : Presc m P D c) (x y : V) (σ : Fin 2) :
    (if G.Adj x y ∧ (y, σ) ∈ symmDiff c.2 (flipSet P D) ∧ (x, σ) ∉ symmDiff c.2 (flipSet P D) ∧
          symmDiff c'.2 (flipSet P D) = hopTo (x, σ) (y, σ) (symmDiff c.2 (flipSet P D)) ∧
          TagMove x y σ c'.1 c.1 (symmDiff c.2 (flipSet P D))
      then hopAmp s (x, σ) (y, σ) (symmDiff c.2 (flipSet P D)) else 0) =
    flipGauge s (flipSet P D) c'.2 * flipGauge s (flipSet P D) c.2 *
      (if (offGraph G P).Adj x y ∧ (y, σ) ∈ c.2 ∧ (x, σ) ∉ c.2 ∧ c'.2 = hopTo (x, σ) (y, σ) c.2 ∧
          TagMove x y σ c'.1 c.1 c.2
        then hopAmp s (x, σ) (y, σ) c.2 else 0) := by
  by_cases hP : x ∉ P ∧ y ∉ P
  · obtain ⟨hx, hy⟩ := hP
    have hxT : (x, σ) ∉ flipSet P D := by simp [mem_flipSet, hx]
    have hyT : (y, σ) ∉ flipSet P D := by simp [mem_flipSet, hy]
    have hiff : (G.Adj x y ∧ (y, σ) ∈ symmDiff c.2 (flipSet P D) ∧
          (x, σ) ∉ symmDiff c.2 (flipSet P D) ∧
          symmDiff c'.2 (flipSet P D) = hopTo (x, σ) (y, σ) (symmDiff c.2 (flipSet P D)) ∧
          TagMove x y σ c'.1 c.1 (symmDiff c.2 (flipSet P D))) ↔
        ((offGraph G P).Adj x y ∧ (y, σ) ∈ c.2 ∧ (x, σ) ∉ c.2 ∧
          c'.2 = hopTo (x, σ) (y, σ) c.2 ∧ TagMove x y σ c'.1 c.1 c.2) := by
      rw [mem_flip_off hx, mem_flip_off hy, hopTo_flip _ hxT hyT, symmDiff_left_inj]
      unfold TagMove
      rw [mem_flip_off hy]
      simp [offGraph, hx, hy]
    by_cases h : (offGraph G P).Adj x y ∧ (y, σ) ∈ c.2 ∧ (x, σ) ∉ c.2 ∧
        c'.2 = hopTo (x, σ) (y, σ) c.2 ∧ TagMove x y σ c'.1 c.1 c.2
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, hopAmp_flip s _ h.2.1 h.2.2.1 hyT, ← h.2.2.2.1]
    · rw [ite_eq_right fun h' => h (hiff.mp h'), ite_eq_right h, mul_zero]
  · have h2 : ¬((offGraph G P).Adj x y ∧ (y, σ) ∈ c.2 ∧ (x, σ) ∉ c.2 ∧
        c'.2 = hopTo (x, σ) (y, σ) c.2 ∧ TagMove x y σ c'.1 c.1 c.2) :=
      fun h => hP h.1.2
    rw [ite_eq_right h2, mul_zero, ite_eq_right]
    rintro ⟨hadj, hy, hx, he, -⟩
    refine hP ⟨fun hxP => hx ?_, fun hyP => ?_⟩
    · rw [mem_flip_on hc hxP, ← mem_flip_on hc' hxP, he]
      exact Finset.mem_insert_self _ _
    · rw [mem_flip_on hc hyP, ← mem_flip_on hc' hyP, he] at hy
      simp only [hopTo, Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
        or_false, Prod.mk.injEq, and_true] at hy
      exact hadj.ne hy.symm

/-- Off-diagonal part of the tagged matrix. -/
private def hopPart (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]
    (c' c : TagConf V) : ℝ :=
  ∑ x : V, ∑ y : V, ∑ σ : Fin 2,
    if G.Adj x y ∧ (y, σ) ∈ c.2 ∧ (x, σ) ∉ c.2 ∧ c'.2 = hopTo (x, σ) (y, σ) c.2 ∧
        TagMove x y σ c'.1 c.1 c.2
    then hopAmp s (x, σ) (y, σ) c.2 else 0

private lemma tagMat_eq (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    (c' c : TagConf V) : tagMat s G U c' c =
      (if c' = c then U / 2 * (defects c.2 : ℝ) else 0) - hopPart s G c' c := rfl

private lemma hopPart_flip (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]
    {c' : TagConf V} (hc' : Presc m P D c') (hc : Presc m P D c) :
    hopPart s G (flipEquiv (flipSet P D) c') (flipEquiv (flipSet P D) c) =
      flipGauge s (flipSet P D) c'.2 * flipGauge s (flipSet P D) c.2 *
        hopPart s (offGraph G P) c' c := by
  unfold hopPart
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun σ _ => hop_term_flip s G hc' hc x y σ

private lemma tagMat_flip (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    {c' : TagConf V} (hc' : Presc m P D c') (hc : Presc m P D c) :
    tagMat s G U (flipEquiv (flipSet P D) c') (flipEquiv (flipSet P D) c) +
        (if flipEquiv (flipSet P D) c' = flipEquiv (flipSet P D) c then U / 2 * (P.card : ℝ) else 0) =
      flipGauge s (flipSet P D) c'.2 * flipGauge s (flipSet P D) c.2 *
        tagMat s (offGraph G P) U c' c := by
  rw [tagMat_eq, tagMat_eq, hopPart_flip s G hc' hc]
  by_cases h : c' = c
  · subst h
    have hd : (defects c'.2 : ℝ) =
        defects (flipEquiv (flipSet P D) c').2 + (P.card : ℝ) := by
      exact_mod_cast defects_flip hc
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, flipGauge_sq, hd]
    ring
  · have h' : flipEquiv (flipSet P D) c' ≠ flipEquiv (flipSet P D) c := fun e =>
      h ((flipEquiv _).injective e)
    rw [ite_eq_right h', ite_eq_right h', ite_eq_right h]
    ring

end Presc

/-- Sites of `P` carry prescribed defects (doubly occupied exactly on `D`) and no marks. The remaining
sites have at least the energy of the full lattice with the same number of marks, and each prescribed
defect costs `U/2`. -/
theorem prescribed_lower (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    (m : ℕ) (P D : Finset V) {φ : TagConf V → ℝ}
    (hφ : SuppOn (fun c : TagConf V => TagValid m c ∧
      ∀ x ∈ P, x ∉ c.1 ∧ ∀ σ : Fin 2, ((x, σ) ∈ c.2 ↔ x ∈ D)) φ) :
    (eTag G U m + U / 2 * P.card) * nsq φ ≤ qf (tagMat s (offGraph G P) U) φ := by
  set T := flipSet P D with hT
  set A' : TagConf V → TagConf V → ℝ := fun c' c =>
    tagMat s G U c' c + if c' = c then U / 2 * (P.card : ℝ) else 0 with hA'
  have h1 : bot (tagMat s (offGraph G P) U) (Presc m P D) =
      bot A' fun c => Presc m P D ((flipEquiv T).symm c) := by
    refine bot_congr (flipEquiv T) (fun c => flipGauge s T c.2) (fun c => flipGauge_sq s T c.2)
      (fun c => by simp) fun c' c hc' hc => ?_
    exact tagMat_flip s G U hc' hc
  have h2 := bot_mul_nsq_le (tagMat s (offGraph G P) U) (Presc m P D) (ψ := φ) hφ
  rcases (nsq_nonneg φ).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero] at h2 ⊢
    exact h2
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hpos.le) h2
  have hne : ∃ c, Presc m P D c := by
    by_contra hcon
    push Not at hcon
    have : φ = 0 := funext fun c => hφ c (hcon c)
    rw [nsq_eq_zero.mpr this] at hpos
    exact lt_irrefl _ hpos
  rw [h1]
  obtain ⟨c₀, hc₀⟩ := hne
  refine le_bot ⟨flipEquiv T c₀, by simpa using hc₀⟩ fun ψ hψ hn => ?_
  have h3 : bot (tagMat s G U) (TagValid m) * nsq ψ ≤ qf (tagMat s G U) ψ := by
    refine bot_mul_nsq_le _ _ fun c hc => hψ c fun h => hc ?_
    have h5 := tagValid_flip h
    rwa [← hT, Equiv.apply_symm_apply] at h5
  have h4 : qf A' ψ = qf (tagMat s G U) ψ + U / 2 * P.card := by
    rw [hA', qf_add_mat, qf_diag fun _ => U / 2 * (P.card : ℝ), ← Finset.mul_sum]
    change _ + U / 2 * (P.card : ℝ) * nsq ψ = _
    rw [hn, mul_one]
  rw [h4, eTag, bot_tagMat_sign (stdSign (V × Fin 2)) s]
  rw [hn, mul_one] at h3
  linarith

end HubbardCoexistence.Phys
