-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! # A sharp trace inequality for difference operators on an interval, by completing a square -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Trace

open scoped Matrix ComplexOrder
open Matrix

/-- The real part of the trace. -/
private def rt {κ : Type*} [Fintype κ] (X : Matrix κ κ ℂ) : ℝ := (trace X).re

section rt
variable {κ μ : Type*} [Fintype κ] [Fintype μ]

private lemma rt_add (X Y : Matrix κ κ ℂ) : rt (X + Y) = rt X + rt Y := by
  simp [rt, trace_add]

private lemma rt_sub (X Y : Matrix κ κ ℂ) : rt (X - Y) = rt X - rt Y := by
  simp [rt, trace_sub]

private lemma rt_neg (X : Matrix κ κ ℂ) : rt (-X) = -rt X := by
  simp [rt, trace_neg]

private lemma rt_zero : rt (0 : Matrix κ κ ℂ) = 0 := by
  simp [rt]

private lemma rt_smul (c : ℝ) (X : Matrix κ κ ℂ) : rt (c • X) = c * rt X := by
  simp [rt, trace_smul]

private lemma rt_comm (X : Matrix κ μ ℂ) (Y : Matrix μ κ ℂ) : rt (X * Y) = rt (Y * X) := by
  simp only [rt, trace_mul_comm X Y]

private lemma rt_star (X : Matrix κ κ ℂ) : rt Xᴴ = rt X := by
  simp [rt, trace_conjTranspose]

private lemma rt_nonneg {X : Matrix κ κ ℂ} (hX : X.PosSemidef) : 0 ≤ rt X :=
  (Complex.le_def.mp hX.trace_nonneg).1

/-- `Tr (Z Aᴴ A) ≥ 0` for `Z ≥ 0`. -/
private lemma rt_mul_gram_nonneg {Z : Matrix κ κ ℂ} (hZ : Z.PosSemidef) (A : Matrix μ κ ℂ) :
    0 ≤ rt (Z * (Aᴴ * A)) := by
  have h := rt_nonneg (hZ.mul_mul_conjTranspose_same A)
  rwa [Matrix.mul_assoc, rt_comm, Matrix.mul_assoc] at h

/-- Completing the square with a Hermitian matrix: `Tr (Q - 4tB)² ≥ 0`. -/
private lemma rt_square {Q B : Matrix κ κ ℂ} (hQ : Qᴴ = Q) (hB : Bᴴ = B) (t : ℝ) :
    8 * t * rt (Q * B) - 16 * t ^ 2 * rt (B * B) ≤ rt (Q * Q) := by
  have h := rt_nonneg (posSemidef_conjTranspose_mul_self (Q - (4 * t) • B))
  have h1 : (Q - (4 * t) • B)ᴴ = Q - (4 * t) • B := by
    rw [conjTranspose_sub, conjTranspose_smul, hQ, hB]; simp
  rw [h1] at h
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, rt_sub, rt_smul] at h
  have h2 := rt_comm B Q
  rw [h2] at h
  nlinarith [h]

end rt

section words
variable {ι : Type*} [Fintype ι]

/-- The potential whose differences appear in the summation. -/
private def Psi (K g r : Matrix ι ι ℂ) : ℝ :=
  -rt (K * K * g) + 2 * rt (K * g * g) - 4 / 3 * rt (g * g * g)
    + rt (K * r) - 2 * rt (g * r) + 1 / 2 * rt (r * (K - (g + g)) * (K - (g + g)))

/-- The telescoping identity, only cyclicity of the trace is used. -/
private lemma telescope (K g r s : Matrix ι ι ℂ) :
    rt ((K - (g + g)) * (s - r)) - 1 / 2 * rt ((r + s) * (K - (g + g)) * (K - (g + g))) =
      2 * rt (s * s) - 2 / 3 * rt (s * s * s) + Psi K (g + s) s - Psi K g r := by
  have cyc : ∀ x y z : Matrix ι ι ℂ, rt (x * (y * z)) = rt (y * (z * x)) := fun x y z => by
    rw [rt_comm, Matrix.mul_assoc]
  simp only [Psi, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, rt_add, rt_sub,
    Matrix.mul_assoc]
  linarith [cyc K g g, cyc g K g, cyc K s s, cyc s K s, cyc K g s, cyc g s K, cyc s K g,
    cyc K s g, cyc s g K, cyc g K s, cyc g g s, cyc g s g, cyc s g g, cyc s s g, cyc s g s, cyc g s s,
    cyc K K g, cyc K g K, cyc g K K, cyc K K s, cyc K s K, cyc s K K,
    cyc K K r, cyc K r K, cyc r K K, cyc K r g, cyc r g K, cyc g K r,
    cyc K g r, cyc g r K, cyc r K g, cyc r g g, cyc g r g, cyc g g r,
    rt_comm K g, rt_comm K s, rt_comm K r, rt_comm g s, rt_comm g r]

end words

section step
variable {α ι : Type*} [Fintype α] [Fintype ι]

/-- One step: `Tr K (D - AY)ᴴ (D - AY) ≥ 0`, with the term `Tr K Yᴴ Dᴴ D Y ≥ 0` dropped. -/
private lemma step_ineq (A0 A1 : Matrix α ι ℂ) (K G : Matrix ι ι ℂ) (hK : K.PosSemidef) (hG : Gᴴ = G)
    (hS : A0ᴴ * A1 - A1ᴴ * A0 = G * K * K - K * K * G) :
    rt ((K - (G * K + G * K)) * (A1ᴴ * A1 * K - A0ᴴ * A0 * K)) - 1 / 2 *
        rt ((A0ᴴ * A0 * K + A1ᴴ * A1 * K) * (K - (G * K + G * K)) * (K - (G * K + G * K))) ≤
      rt (K * ((A1 - A0)ᴴ * (A1 - A0))) := by
  have hKH : Kᴴ = K := hK.1
  obtain ⟨Y, hY⟩ : ∃ Y, Y = K - (K * G + K * G) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = K - (G * K + G * K) := ⟨_, rfl⟩
  have hYZ : Yᴴ = Z := by
    simp [hY, hZ, conjTranspose_sub, conjTranspose_add, conjTranspose_mul, hKH, hG]
  have hKZ : Y * K = K * Z := by
    simp only [hY, hZ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  obtain ⟨D, hD⟩ : ∃ D, D = A1 - A0 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = A0 + A1 := ⟨_, rfl⟩
  have h1 := rt_mul_gram_nonneg hK (D + D - W * Y)
  have h2 := rt_mul_gram_nonneg hK (D * Y)
  have e1 : (D + D - W * Y)ᴴ * (D + D - W * Y) + (D * Y)ᴴ * (D * Y) =
      Dᴴ * D + Dᴴ * D + Dᴴ * D + Dᴴ * D - (Dᴴ * W * Y + Dᴴ * W * Y) - (Z * (Wᴴ * D) + Z * (Wᴴ * D))
        + Z * (Wᴴ * W + Dᴴ * D) * Y := by
    simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_mul, hYZ, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have e2 : Wᴴ * W + Dᴴ * D = A0ᴴ * A0 + A0ᴴ * A0 + (A1ᴴ * A1 + A1ᴴ * A1) := by
    simp only [hD, hW, conjTranspose_sub, conjTranspose_add, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_add, Matrix.add_mul]
    abel
  have e3 : Wᴴ * D = A1ᴴ * A1 - A0ᴴ * A0 + (G * K * K - K * K * G) := by
    rw [← hS]
    simp only [hD, hW, conjTranspose_add, Matrix.mul_sub, Matrix.add_mul]
    abel
  have e4 : rt (K * (Dᴴ * W * Y)) = rt (K * (Z * (Wᴴ * D))) := by
    rw [← rt_star]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hYZ, hKH]
    rw [rt_comm]
  have h3 : 0 ≤ rt (K * ((D + D - W * Y)ᴴ * (D + D - W * Y) + (D * Y)ᴴ * (D * Y))) := by
    rw [Matrix.mul_add, rt_add]; exact add_nonneg h1 h2
  rw [e1, e2] at h3
  simp only [Matrix.mul_add, Matrix.mul_sub, rt_add, rt_sub, e4] at h3
  -- the commutator part vanishes
  have e5 : rt (K * (Z * (Wᴴ * D))) = rt (Z * (A1ᴴ * A1 * K - A0ᴴ * A0 * K)) := by
    have e6 : rt (K * (Z * (G * K * K - K * K * G))) = 0 := by
      have a1 : rt (K * (K * (G * (K * K)))) = rt (K * (K * (K * (K * G)))) := by
        rw [← Matrix.mul_assoc K K (G * (K * K)), rt_comm]
        simp only [Matrix.mul_assoc]
        rw [rt_comm]
        simp only [Matrix.mul_assoc]
      have a2 : rt (K * (G * (K * (G * (K * K))))) = rt (K * (G * (K * (K * (K * G))))) := by
        rw [← Matrix.mul_assoc K G (K * (G * (K * K))), rt_comm]
        simp only [Matrix.mul_assoc]
      simp only [hZ, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, rt_add, rt_sub,
        Matrix.mul_assoc]
      linarith
    rw [e3, Matrix.mul_add, Matrix.mul_add, rt_add, e6, add_zero, rt_comm]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have e7 : ∀ R : Matrix ι ι ℂ, rt (K * (Z * R * Y)) = rt (R * K * Z * Z) := by
    intro R
    have : K * (Z * R * Y) = (K * Z) * (R * Y) := by simp only [Matrix.mul_assoc]
    rw [this, ← hKZ, rt_comm]
    have : R * Y * (Y * K) = R * Y * (K * Z) := by rw [hKZ]
    rw [this]
    have : R * Y * (K * Z) = R * (Y * K) * Z := by simp only [Matrix.mul_assoc]
    rw [this, hKZ]
    simp only [Matrix.mul_assoc]
  rw [e5] at h3
  simp only [Matrix.add_mul, Matrix.mul_add, rt_add, e7] at h3
  rw [← hZ, ← hD]
  simp only [Matrix.add_mul, rt_add]
  linarith

/-- `Tr (RK)³ ≤ c Tr (RK)²` for `0 ≤ R ≤ 1` and `0 ≤ K ≤ c`. -/
private lemma cube_le [DecidableEq ι] (k : ι → ℝ) (c : ℝ) (hk : ∀ i, 0 ≤ k i) (hkc : ∀ i, k i ≤ c)
    (R : Matrix ι ι ℂ) (hR : Rᴴ = R)
    (hR1 : ∀ Z : Matrix ι ι ℂ, Z.PosSemidef → rt (Z * R) ≤ rt Z) :
    rt (R * diagonal (fun i => (k i : ℂ)) * (R * diagonal fun i => (k i : ℂ)) *
        (R * diagonal fun i => (k i : ℂ))) ≤
      c * rt (R * diagonal (fun i => (k i : ℂ)) * (R * diagonal fun i => (k i : ℂ))) := by
  obtain ⟨K, hKd⟩ : ∃ K : Matrix ι ι ℂ, K = diagonal fun i => (k i : ℂ) := ⟨_, rfl⟩
  have hK : K.PosSemidef := by
    rw [hKd, posSemidef_diagonal_iff]
    intro i
    exact_mod_cast hk i
  have hKH : Kᴴ = K := hK.1
  have hP : (R * K * R).PosSemidef := by
    have := hK.mul_mul_conjTranspose_same R
    rwa [hR] at this
  have hZ : (K * R * K * (R * K)).PosSemidef := by
    have := hK.mul_mul_conjTranspose_same (K * R)
    rwa [conjTranspose_mul, hR, hKH] at this
  have h1 := hR1 _ hZ
  have h2 : rt (K * R * K * (R * K)) ≤ c * rt (R * K * R * K) := by
    have e : rt (K * R * K * (R * K)) = rt (R * K * R * (K * K)) := by
      have : K * R * K * (R * K) = K * (R * K * R * K) := by simp only [Matrix.mul_assoc]
      rw [this, rt_comm]
      simp only [Matrix.mul_assoc]
    rw [e, hKd, diagonal_mul_diagonal, ← hKd]
    simp only [rt, hKd, trace, diag_apply, mul_diagonal, Complex.re_sum]
    rw [← hKd, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 : 0 ≤ ((R * K * R) i i).re := (Complex.le_def.mp hP.diag_nonneg).1
    rw [← Complex.ofReal_mul, Complex.re_mul_ofReal, Complex.re_mul_ofReal]
    have := mul_le_mul_of_nonneg_right (hkc i) (mul_nonneg h0 (hk i))
    nlinarith
  rw [← hKd]
  have e3 : rt (R * K * (R * K) * (R * K)) = rt (K * R * K * (R * K) * R) := by
    have : R * K * (R * K) * (R * K) = R * (K * R * K * (R * K)) := by simp only [Matrix.mul_assoc]
    rw [this, rt_comm]
  have e4 : R * K * (R * K) = R * K * R * K := by simp only [Matrix.mul_assoc]
  rw [e3, e4]
  linarith

end step

private lemma sum_Icc_shift (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- Let the columns of `U` be orthonormal eigenvectors of `-Δ - Q` on `{1, …, M}` with Dirichlet conditions, with
eigenvalues `-k_i²`. Then `(1 - √q / 3) ∑ k_i³ ≤ (3/16) ∑ Tr Q_n²` if all `k_i² ≤ q ≤ 1`. -/
theorem line_square {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] (M : ℕ)
    (U : ℕ → Matrix α ι ℂ) (Q : ℕ → Matrix α α ℂ) (k : ι → ℝ) (q : ℝ) (hU0 : U 0 = 0) (hUM : U (M + 1) = 0)
    (horth : ∑ n ∈ Finset.range (M + 1), (U n)ᴴ * U n = 1) (hQ : ∀ n, (Q n).IsHermitian)
    (heq : ∀ n ∈ Finset.Icc 1 M, (2 : ℂ) • U n - U (n + 1) - U (n - 1) - Q n * U n =
      -(U n * diagonal fun i => ((k i ^ 2 : ℝ) : ℂ)))
    (hk : ∀ i, 0 ≤ k i) (hkq : ∀ i, k i ^ 2 ≤ q) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (1 - Real.sqrt q / 3) * ∑ i, k i ^ 3 ≤ 3 / 16 * ∑ n ∈ Finset.Icc 1 M, (trace (Q n * Q n)).re := by
  obtain ⟨K, hKd⟩ : ∃ K : Matrix ι ι ℂ, K = diagonal fun i => (k i : ℂ) := ⟨_, rfl⟩
  have hK : K.PosSemidef := by
    rw [hKd, posSemidef_diagonal_iff]
    intro i
    exact_mod_cast hk i
  have hKH : Kᴴ = K := hK.1
  have hKK : (diagonal fun i => ((k i ^ 2 : ℝ) : ℂ)) = K * K := by
    rw [hKd, diagonal_mul_diagonal]
    congr 1
    ext i
    push_cast
    ring
  have hT3 : rt (K * K * K) = ∑ i, k i ^ 3 := by
    rw [hKd, diagonal_mul_diagonal, diagonal_mul_diagonal, rt, trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [hKK] at heq
  -- the recursion
  have hrec : ∀ n < M, Q (n + 1) * U (n + 1) =
      U (n + 1) + U (n + 1) - U (n + 2) - U n + U (n + 1) * (K * K) := by
    intro n hn
    have h := heq (n + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [two_smul, Nat.add_sub_cancel] at h
    rw [← sub_eq_zero] at h ⊢
    rw [← neg_eq_zero, ← h]
    abel
  obtain ⟨R, hR⟩ : ∃ R : ℕ → Matrix ι ι ℂ, R = fun n => (U n)ᴴ * U n := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Matrix ι ι ℂ, G = fun n => ∑ m ∈ Finset.range (n + 1), R m := ⟨_, rfl⟩
  have hRa : ∀ n, (U n)ᴴ * U n = R n := fun n => by rw [hR]
  have hRH : ∀ n, (R n)ᴴ = R n := fun n => by
    rw [hR]; simp [conjTranspose_mul]
  have hR0 : R 0 = 0 := by rw [hR]; simp [hU0]
  have hRM : R (M + 1) = 0 := by rw [hR]; simp [hUM]
  have hGs : ∀ n, G (n + 1) = G n + R (n + 1) := fun n => by
    rw [hG]; exact Finset.sum_range_succ _ _
  have hG0 : G 0 = 0 := by rw [hG]; simp [hR0]
  have hGM : G M = 1 := by rw [hG, hR]; exact horth
  have hGM1 : G (M + 1) = 1 := by rw [hGs, hGM, hRM, add_zero]
  have hGH : ∀ n, (G n)ᴴ = G n := fun n => by
    rw [hG]; simp only [conjTranspose_sum, hRH]
  -- the Wronskian type identity
  have hS : ∀ n ≤ M, (U n)ᴴ * U (n + 1) - (U (n + 1))ᴴ * U n = G n * K * K - K * K * G n := by
    intro n
    induction n with
    | zero => intro _; simp [hU0, hG0]
    | succ n ih =>
      intro hn
      have ih := ih (by omega)
      have h := hrec n (by omega)
      have hU2 : U (n + 2) = U (n + 1) + U (n + 1) - U n + U (n + 1) * (K * K) - Q (n + 1) * U (n + 1) := by
        rw [h]; abel
      have hU2H : (U (n + 2))ᴴ = (U (n + 1))ᴴ + (U (n + 1))ᴴ - (U n)ᴴ + K * K * (U (n + 1))ᴴ
          - (U (n + 1))ᴴ * Q (n + 1) := by
        rw [hU2]
        simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_mul, hKH, (hQ (n + 1)).eq]
      have e : (U (n + 1))ᴴ * U (n + 2) - (U (n + 2))ᴴ * U (n + 1) =
          ((U n)ᴴ * U (n + 1) - (U (n + 1))ᴴ * U n) + ((U (n + 1))ᴴ * U (n + 1) * K * K
            - K * K * ((U (n + 1))ᴴ * U (n + 1))) := by
        rw [hU2H, hU2]
        simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]
        abel
      change (U (n + 1))ᴴ * U (n + 2) - (U (n + 2))ᴴ * U (n + 1) = _
      rw [e, ih, hRa, hGs]
      simp only [Matrix.mul_add, Matrix.add_mul]
      abel
  have hc : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hc1 : Real.sqrt q ≤ 1 := Real.sqrt_le_one.mpr hq1
  -- the cubic term
  have hcube : ∀ n ≤ M, rt (R n * K * (R n * K) * (R n * K)) ≤ Real.sqrt q * rt (R n * K * (R n * K)) := by
    intro n hn
    rw [hKd]
    refine cube_le k (Real.sqrt q) hk (fun i => Real.le_sqrt_of_sq_le (hkq i)) (R n) (hRH n) ?_
    intro Z hZ
    have h1 : rt Z = ∑ m ∈ Finset.range (M + 1), rt (Z * R m) := by
      have : Z = ∑ m ∈ Finset.range (M + 1), Z * R m := by
        rw [← Finset.mul_sum, hR, horth, Matrix.mul_one]
      conv_lhs => rw [this]
      simp only [rt, trace_sum, Complex.re_sum]
    rw [h1]
    refine Finset.single_le_sum (f := fun m => rt (Z * R m)) (fun m _ => ?_) (Finset.mem_range.mpr (by omega))
    rw [hR]
    exact rt_mul_gram_nonneg hZ (U m)
  -- one step
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℝ, E = fun n => rt (K * ((U (n + 1) - U n)ᴴ * (U (n + 1) - U n))) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ, P = fun n => Psi K (G n * K) (R n * K) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = fun n => rt (R n * K * (R n * K)) := ⟨_, rfl⟩
  have hstep : ∀ n ≤ M, 2 * b (n + 1) - 2 / 3 * rt (R (n + 1) * K * (R (n + 1) * K) * (R (n + 1) * K))
      + P (n + 1) - P n ≤ E n := by
    intro n hn
    have h := step_ineq (U n) (U (n + 1)) K (G n) hK (hGH n) (hS n hn)
    rw [hRa, hRa, telescope, ← Matrix.add_mul, ← hGs] at h
    rw [hE, hP, hb]
    exact h
  have hstep' : ∀ n < M, (2 - 2 / 3 * Real.sqrt q) * b (n + 1) + P (n + 1) - P n ≤ E n := by
    intro n hn
    have h1 := hstep n (by omega)
    have h2 := hcube (n + 1) (by omega)
    have h3 : b (n + 1) = rt (R (n + 1) * K * (R (n + 1) * K)) := by rw [hb]
    rw [← h3] at h2
    linarith
  -- the square in `Q`
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℝ, p = fun n => rt (K * ((U n)ᴴ * (U (n + 1) - U n))) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 - Real.sqrt q / 3 := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; linarith
  have hsq : ∀ n < M, 8 * t * (E n + rt (K * K * (R (n + 1) * K)) + p n - p (n + 1)) - 16 * t ^ 2 * b (n + 1) ≤
      rt (Q (n + 1) * Q (n + 1)) := by
    intro n hn
    have hBH : (U (n + 1) * K * (U (n + 1))ᴴ)ᴴ = U (n + 1) * K * (U (n + 1))ᴴ := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hKH, Matrix.mul_assoc]
    have h := rt_square (hQ (n + 1)).eq hBH t
    have e1 : rt (U (n + 1) * K * (U (n + 1))ᴴ * (U (n + 1) * K * (U (n + 1))ᴴ)) = b (n + 1) := by
      have : U (n + 1) * K * (U (n + 1))ᴴ * (U (n + 1) * K * (U (n + 1))ᴴ) =
          U (n + 1) * (K * (R (n + 1) * K * (U (n + 1))ᴴ)) := by
        rw [← hRa]; simp only [Matrix.mul_assoc]
      rw [this, rt_comm]
      have : K * (R (n + 1) * K * (U (n + 1))ᴴ) * U (n + 1) = K * (R (n + 1) * K * R (n + 1)) := by
        rw [← hRa]; simp only [Matrix.mul_assoc]
      rw [this, rt_comm, hb]
      simp only [Matrix.mul_assoc]
    have e2 : rt (Q (n + 1) * (U (n + 1) * K * (U (n + 1))ᴴ)) =
        E n + rt (K * K * (R (n + 1) * K)) + p n - p (n + 1) := by
      have : Q (n + 1) * (U (n + 1) * K * (U (n + 1))ᴴ) = (Q (n + 1) * U (n + 1)) * (K * (U (n + 1))ᴴ) := by
        simp only [Matrix.mul_assoc]
      rw [this, rt_comm, hrec n hn]
      have e3 : rt (K * K * (R (n + 1) * K)) = rt (K * (R (n + 1) * (K * K))) := by
        rw [Matrix.mul_assoc, rt_comm]
        simp only [Matrix.mul_assoc]
      rw [e3, hE, hp, ← hRa]
      simp only [← rt_add, ← rt_sub]
      congr 1
      simp only [conjTranspose_sub, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [e1, e2] at h
    exact h
  have hP0 : P 0 = 0 := by
    rw [hP]; simp [Psi, hG0, hR0, rt_zero]
  have hp0 : p 0 = 0 := by
    rw [hp]; simp [hU0, rt_zero]
  -- summation
  have hsum : ∀ N ≤ M, 8 * t * (P N + rt (K * K * (G N * K)) - p N) ≤
      ∑ n ∈ Finset.range N, rt (Q (n + 1) * Q (n + 1)) := by
    intro N
    induction N with
    | zero => intro _; simp [hP0, hp0, hG0, rt_zero]
    | succ N ih =>
      intro hN
      have h0 := ih (by omega)
      have h1 := hsq N (by omega)
      have h2 := mul_le_mul_of_nonneg_left (hstep' N (by omega)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) ht0)
      have h3 : 8 * t * ((2 - 2 / 3 * Real.sqrt q) * b (N + 1)) = 16 * t ^ 2 * b (N + 1) := by
        rw [ht]; ring
      rw [Finset.sum_range_succ, hGs, Matrix.add_mul, Matrix.mul_add, rt_add]
      linarith
  have hlast := hstep M le_rfl
  have hPM : P (M + 1) = -(1 / 3) * rt (K * K * K) := by
    rw [hP]
    simp only [Psi, hGM1, hRM, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, rt_zero]
    ring
  have hEM : E M = -p M := by
    rw [hE, hp, ← rt_neg]
    simp [hUM]
  have hbM : b (M + 1) = 0 := by rw [hb]; simp [hRM, rt_zero]
  rw [hPM, hEM, hbM, hRM] at hlast
  simp only [Matrix.zero_mul, rt_zero] at hlast
  have hfin := hsum M le_rfl
  rw [hGM, Matrix.one_mul] at hfin
  have h5 := mul_le_mul_of_nonneg_left hlast (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) ht0)
  rw [sum_Icc_shift (fun n => (trace (Q n * Q n)).re), ← hT3, ← ht]
  change _ ≤ 3 / 16 * ∑ n ∈ Finset.range M, rt (Q (n + 1) * Q (n + 1))
  linarith

end HubbardDoping.Trace
