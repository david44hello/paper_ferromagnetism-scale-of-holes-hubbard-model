-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Section 4.2 (Part 1): Trace-Norm Chain, Eq. (4.3), Eq. (4.4), and Gauge Fixing

Establishes the finite-dimensional matrix trace-norm / Hilbert-Schmidt inequalities used in Section 4.2:
- Eq. (4.4): `‖X Xᴴ - Y Yᴴ‖₁ ≤ (‖X‖₂ + ‖Y‖₂) ‖X - Y‖₂`
- Trace-norm convergence of `1_W Γ 1_W` to `1_W F 1_W ⊗ P_0`
- Gauge-fixing `u(y), v(y)` with `1 - v(y) ≤ |n(y) - n_0|^2`
- Dropping `W \ Ω_s` in trace norm via Cauchy-Schwarz
- Eq. (4.3) tail bound `‖1_{W_ℓ(x)} F A‖_2^2`
-/

@[expose] public section

noncomputable section

namespace HubbardFerro.Holes

open MeasureTheory HubbardCoexistence
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

/-- Hilbert-Schmidt norm squared `‖A‖_2^2 = ∑_{i, j} ‖A i j‖^2` of a complex matrix. -/
def matHSSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2

/-- Hilbert-Schmidt norm `‖A‖_2 = √(∑_{i,j} ‖A i j‖^2)`. -/
def matHS {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  Real.sqrt (matHSSq A)

/-- Trace norm `‖A‖₁` of a Hermitian matrix `A = Aᴴ`, defined as the sum of absolute values of its
eigenvalues (`∑ i, |λ_i|`). -/
def hermTraceNorm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : A.IsHermitian) : ℝ :=
  ∑ i : n, |hA.eigenvalues i|

/-- Trace norm `‖A‖₁` of a general square matrix `A`: `sup_{‖U‖_op ≤ 1} |Tr(U A)|`, or
equivalently `Tr √(Aᴴ A) = ∑_i √(λ_i(Aᴴ A))`. Here we define it concretely via the eigenvalues
of the positive semidefinite matrix `Aᴴ * A`. -/
def matTraceNorm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℝ :=
  ∑ i : n, Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i)

private lemma matHSSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ matHSSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma matHS_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ matHS A :=
  Real.sqrt_nonneg _

private lemma matHSSq_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    matHSSq Aᴴ = matHSSq A := by
  unfold matHSSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply]

private lemma matHS_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    matHS Aᴴ = matHS A := by
  unfold matHS
  rw [matHSSq_conjTranspose]

private lemma matHSSq_eq_re_trace_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    matHSSq A = (Aᴴ * A).trace.re := by
  unfold matHSSq
  rw [Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h : (star (A i j) * A i j).re = ‖A i j‖ ^ 2 := by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact h.symm

private lemma diagonal_real_conjTranspose {n : Type*} [DecidableEq n] (d : n → ℝ) :
    (Matrix.diagonal (fun i => (d i : ℂ)))ᴴ = Matrix.diagonal (fun i => (d i : ℂ)) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.conjTranspose_apply, h, eq_comm]

private lemma conj_mul_conj {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : Wᴴ * W = 1) (A B : Matrix n n ℂ) :
    (W * A * Wᴴ) * (W * B * Wᴴ) = W * (A * B) * Wᴴ := by
  calc
    (W * A * Wᴴ) * (W * B * Wᴴ) = W * A * ((Wᴴ * W) * B) * Wᴴ := by
      simp only [Matrix.mul_assoc]
    _ = W * (A * B) * Wᴴ := by
      rw [hW, Matrix.one_mul]
      simp only [Matrix.mul_assoc]

private lemma sum_eigenvalues_of_unitary_diag {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hdiag : B = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) *
      (U : Matrix n n ℂ)ᴴ) (f : ℝ → ℝ) :
    ∑ i : n, f (hB.eigenvalues i) = ∑ i : n, f (d i) := by
  have hU_mul : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hcp : B.charpoly = ∏ i : n, (Polynomial.X - Polynomial.C (d i : ℂ)) := by
    rw [hdiag, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  have hroots : Multiset.map (RCLike.ofReal ∘ hB.eigenvalues) Finset.univ.val =
      Multiset.map (fun i => (d i : ℂ)) Finset.univ.val := by
    rw [← hB.roots_charpoly_eq_eigenvalues, hcp, Polynomial.roots_prod]
    · simp [Polynomial.roots_X_sub_C]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hmap := congrArg (Multiset.map (f ∘ Complex.re)) hroots
  simp only [Multiset.map_map] at hmap
  have hsum := congrArg Multiset.sum hmap
  change (Multiset.map (fun i => f (hB.eigenvalues i)) Finset.univ.val).sum =
    (Multiset.map (fun i => f (d i)) Finset.univ.val).sum
  simpa only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] using hsum

private lemma posSemidef_exists_herm_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ R : Matrix n n ℂ, Rᴴ = R ∧ R * R = A := by
  let U := hA.isHermitian.eigenvectorUnitary
  let d := hA.isHermitian.eigenvalues
  let Ds : Matrix n n ℂ := Matrix.diagonal fun i => (Real.sqrt (d i) : ℂ)
  let R : Matrix n n ℂ := (U : Matrix n n ℂ) * Ds * (U : Matrix n n ℂ)ᴴ
  refine ⟨R, ?_, ?_⟩
  · dsimp [R]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      diagonal_real_conjTranspose, Matrix.mul_assoc]
  · have hU_mul : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
      Unitary.coe_star_mul_self U
    have hDs2 : Ds * Ds = Matrix.diagonal (RCLike.ofReal ∘ d) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
    calc
      R * R = (U : Matrix n n ℂ) * (Ds * Ds) * (U : Matrix n n ℂ)ᴴ :=
        conj_mul_conj hU_mul Ds Ds
      _ = A := by
        rw [hDs2]
        simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hA.isHermitian.spectral_theorem.symm

private lemma posSemidef_of_herm_idempotent {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hPh : Pᴴ = P) (hPp : P * P = P) :
    (1 - P).PosSemidef := by
  have h1 : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPp]
    abel
  rw [← h1]
  exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)

private lemma exists_polar_contraction {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    ∃ U : Matrix n n ℂ, (1 - U * Uᴴ).PosSemidef ∧ (1 - Uᴴ * U).PosSemidef ∧
      (U * A).trace.re = matTraceNorm A := by
  let hAA := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  let W := hAA.eigenvectorUnitary
  let Wm : Matrix n n ℂ := (W : Matrix n n ℂ)
  let lam := hAA.eigenvalues
  let s : n → ℝ := fun j => Real.sqrt (lam j)
  let Ds : Matrix n n ℂ := Matrix.diagonal fun j => (s j : ℂ)
  let Dinv : Matrix n n ℂ := Matrix.diagonal fun j =>
    ((if s j = 0 then (0 : ℝ) else (s j)⁻¹ : ℝ) : ℂ)
  let Dp : Matrix n n ℂ := Matrix.diagonal fun j =>
    ((if s j = 0 then (0 : ℝ) else 1 : ℝ) : ℂ)
  let Aabs : Matrix n n ℂ := Wm * Ds * Wmᴴ
  let Apinv : Matrix n n ℂ := Wm * Dinv * Wmᴴ
  let P : Matrix n n ℂ := Wm * Dp * Wmᴴ
  let U : Matrix n n ℂ := Apinv * Aᴴ
  have hW_mul : Wmᴴ * Wm = 1 := Unitary.coe_star_mul_self W
  have hlam_nn : ∀ j, 0 ≤ lam j := (Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg
  have hDs2 : Ds * Ds = Matrix.diagonal (RCLike.ofReal ∘ lam) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext j
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, s]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_nn j)]
  have hAA_eq : Aᴴ * A = Aabs * Aabs := by
    calc
      Aᴴ * A = Wm * Matrix.diagonal (RCLike.ofReal ∘ lam) * Wmᴴ := by
        simpa [Wm, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hAA.spectral_theorem
      _ = Wm * (Ds * Ds) * Wmᴴ := by rw [hDs2]
      _ = Aabs * Aabs := (conj_mul_conj hW_mul Ds Ds).symm
  have hDinv_Ds : Dinv * Ds = Dp := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j
    by_cases hs : s j = 0 <;> simp [hs]
  have hDs_Dinv : Ds * Dinv = Dp := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j
    by_cases hs : s j = 0 <;> simp [hs]
  have hDp_Ds : Dp * Ds = Ds := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j
    by_cases hs : s j = 0 <;> simp [hs]
  have hDp_Dinv : Dp * Dinv = Dinv := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j
    by_cases hs : s j = 0 <;> simp [hs]
  have hDp_Dp : Dp * Dp = Dp := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j
    by_cases hs : s j = 0 <;> simp [hs]
  have hApinv_Aabs : Apinv * Aabs = P := by
    rw [conj_mul_conj hW_mul Dinv Ds, hDinv_Ds]
  have hAabs_Apinv : Aabs * Apinv = P := by
    rw [conj_mul_conj hW_mul Ds Dinv, hDs_Dinv]
  have hP_Aabs : P * Aabs = Aabs := by
    rw [conj_mul_conj hW_mul Dp Ds, hDp_Ds]
  have hP_Apinv : P * Apinv = Apinv := by
    rw [conj_mul_conj hW_mul Dp Dinv, hDp_Dinv]
  have hP_P : P * P = P := by
    rw [conj_mul_conj hW_mul Dp Dp, hDp_Dp]
  have hApinv_h : Apinvᴴ = Apinv := by
    dsimp [Apinv]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      diagonal_real_conjTranspose, Matrix.mul_assoc]
  have hP_h : Pᴴ = P := by
    dsimp [P]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      diagonal_real_conjTranspose, Matrix.mul_assoc]
  have hUUh : U * Uᴴ = P := by
    calc
      U * Uᴴ = Apinv * (Aᴴ * A) * Apinvᴴ := by
        simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (Apinv * Aabs) * (Aabs * Apinv) := by
        rw [hAA_eq, hApinv_h]; simp only [Matrix.mul_assoc]
      _ = P := by rw [hApinv_Aabs, hAabs_Apinv, hP_P]
  have hUhU_h : (Uᴴ * U)ᴴ = Uᴴ * U := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hUhU_p : (Uᴴ * U) * (Uᴴ * U) = Uᴴ * U := by
    calc
      (Uᴴ * U) * (Uᴴ * U) = Uᴴ * (U * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (P * Apinv * Aᴴ) := by rw [hUUh]; simp only [U, Matrix.mul_assoc]
      _ = Uᴴ * U := by rw [hP_Apinv]
  have hUA : U * A = Aabs := by
    calc
      U * A = Apinv * (Aᴴ * A) := by simp only [U, Matrix.mul_assoc]
      _ = (Apinv * Aabs) * Aabs := by rw [hAA_eq]; simp only [Matrix.mul_assoc]
      _ = Aabs := by rw [hApinv_Aabs, hP_Aabs]
  refine ⟨U, ?_, ?_, ?_⟩
  · rw [hUUh]
    exact posSemidef_of_herm_idempotent hP_h hP_P
  · exact posSemidef_of_herm_idempotent hUhU_h hUhU_p
  · rw [hUA]
    have htr : Aabs.trace = ∑ j : n, (s j : ℂ) := by
      dsimp [Aabs]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW_mul, Matrix.one_mul, Matrix.trace_diagonal]
    rw [htr, Complex.re_sum]
    simp [matTraceNorm, s, lam]

private lemma re_trace_mul_le_matTraceNorm {n : Type*} [Fintype n] [DecidableEq n]
    (U B : Matrix n n ℂ) (hU : (1 - U * Uᴴ).PosSemidef) :
    (U * B).trace.re ≤ matTraceNorm B := by
  let hBB := (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian
  let V := hBB.eigenvectorUnitary
  let Vm : Matrix n n ℂ := (V : Matrix n n ℂ)
  have hV_mul_r : Vm * Vmᴴ = 1 := Unitary.coe_mul_star_self V
  have hV_mul_l : Vmᴴ * Vm = 1 := Unitary.coe_star_mul_self V
  have htr : (U * B).trace = ∑ j : n, (Vmᴴ * U * B * Vm) j j := by
    have h1 : (U * B).trace = (Vmᴴ * U * B * Vm).trace := by
      calc
        (U * B).trace = (U * B * 1).trace := by rw [Matrix.mul_one]
        _ = ((U * B * Vm) * Vmᴴ).trace := by rw [← hV_mul_r]; simp only [Matrix.mul_assoc]
        _ = (Vmᴴ * (U * B * Vm)).trace := Matrix.trace_mul_comm _ _
        _ = (Vmᴴ * U * B * Vm).trace := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace]
    rfl
  rw [htr, Complex.re_sum]
  unfold matTraceNorm
  refine Finset.sum_le_sum fun j _ => ?_
  let v : n → ℂ := fun i => Vm i j
  let x : n → ℂ := Uᴴ *ᵥ v
  let y : n → ℂ := B *ᵥ v
  have hentry : (Vmᴴ * U * B * Vm) j j = star x ⬝ᵥ y := by
    have h1 : Vmᴴ * U * B * Vm = (Vmᴴ * U) * (B * Vm) := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp only [x, v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
      Pi.star_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hcs : ‖star x ⬝ᵥ y‖ ≤ Real.sqrt (∑ k : n, ‖x k‖ ^ 2) * Real.sqrt (∑ k : n, ‖y k‖ ^ 2) := by
    have h1 : ‖star x ⬝ᵥ y‖ ≤ ∑ k : n, ‖x k‖ * ‖y k‖ := by
      calc
        ‖∑ k : n, star (x k) * y k‖ ≤ ∑ k : n, ‖star (x k) * y k‖ := norm_sum_le _ _
        _ = ∑ k : n, ‖x k‖ * ‖y k‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_star]
    have h2 : (∑ k : n, ‖x k‖ * ‖y k‖) ^ 2 ≤
        (∑ k : n, ‖x k‖ ^ 2) * (∑ k : n, ‖y k‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖x k‖) (fun k => ‖y k‖)
    have h3 : ∑ k : n, ‖x k‖ * ‖y k‖ ≤
        Real.sqrt (∑ k : n, ‖x k‖ ^ 2) * Real.sqrt (∑ k : n, ‖y k‖ ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le h2
    exact h1.trans h3
  have hv_norm : (star v ⬝ᵥ v).re = 1 := by
    have hvv : star v ⬝ᵥ v = (Vmᴴ * Vm) j j := by
      simp [v, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hvv, hV_mul_l, Matrix.one_apply_eq, Complex.one_re]
  have hx_le : ∑ k : n, ‖x k‖ ^ 2 ≤ 1 := by
    have hx_eq : ∑ k : n, ‖x k‖ ^ 2 = (star v ⬝ᵥ (U * Uᴴ) *ᵥ v).re := by
      have hxx : (star x ⬝ᵥ x).re = ∑ k : n, ‖x k‖ ^ 2 := by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [← hxx]
      congr 1
      simp only [x]
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
    have hnn := hU.re_dotProduct_nonneg v
    simp only [RCLike.re_to_complex, Matrix.sub_mulVec, Matrix.one_mulVec,
      dotProduct_sub, Complex.sub_re] at hnn
    rw [hx_eq]
    linarith
  have hy_eq : ∑ k : n, ‖y k‖ ^ 2 = hBB.eigenvalues j := by
    have hyy : (star y ⬝ᵥ y).re = ∑ k : n, ‖y k‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [← hyy]
    have h1 : star y ⬝ᵥ y = (Vmᴴ * (Bᴴ * B) * Vm) j j := by
      have h2 : star y ⬝ᵥ y = star v ⬝ᵥ (Bᴴ * B) *ᵥ v := by
        simp only [y]
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          Matrix.dotProduct_mulVec]
      rw [h2]
      have h3 : (Vmᴴ * (Bᴴ * B) * Vm) j j = (Vmᴴ * ((Bᴴ * B) * Vm)) j j := by
        rw [Matrix.mul_assoc]
      rw [h3, Matrix.mul_apply, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct]
    have hdiag : Vmᴴ * (Bᴴ * B) * Vm = Matrix.diagonal (RCLike.ofReal ∘ hBB.eigenvalues) := by
      have hspec := hBB.conjStarAlgAut_star_eigenvectorUnitary
      simpa [Vm, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using hspec
    rw [h1, hdiag, Matrix.diagonal_apply_eq]
    simp
  calc
    ((Vmᴴ * U * B * Vm) j j).re ≤ ‖(Vmᴴ * U * B * Vm) j j‖ := Complex.re_le_norm _
    _ = ‖star x ⬝ᵥ y‖ := by rw [hentry]
    _ ≤ Real.sqrt (∑ k : n, ‖x k‖ ^ 2) * Real.sqrt (∑ k : n, ‖y k‖ ^ 2) := hcs
    _ ≤ 1 * Real.sqrt (hBB.eigenvalues j) := by
      rw [hy_eq]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      calc
        Real.sqrt (∑ k : n, ‖x k‖ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hx_le
        _ = 1 := Real.sqrt_one
    _ = Real.sqrt (hBB.eigenvalues j) := one_mul _

private lemma re_trace_mul_le_hs {n m : Type*} [Fintype n] [Fintype m]
    (X : Matrix n m ℂ) (Y : Matrix m n ℂ) :
    (X * Y).trace.re ≤ matHS X * matHS Y := by
  have h1 : (X * Y).trace.re ≤ ‖(X * Y).trace‖ := Complex.re_le_norm _
  have h2 : ‖(X * Y).trace‖ ≤ ∑ p : n × m, ‖X p.1 p.2‖ * ‖Y p.2 p.1‖ := by
    have htr : (X * Y).trace = ∑ p : n × m, X p.1 p.2 * Y p.2 p.1 := by
      rw [Matrix.trace, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.diag_apply, Matrix.mul_apply]
    rw [htr]
    calc
      ‖∑ p : n × m, X p.1 p.2 * Y p.2 p.1‖ ≤ ∑ p : n × m, ‖X p.1 p.2 * Y p.2 p.1‖ :=
        norm_sum_le _ _
      _ = ∑ p : n × m, ‖X p.1 p.2‖ * ‖Y p.2 p.1‖ := by
        refine Finset.sum_congr rfl fun p _ => norm_mul _ _
  have h3 : (∑ p : n × m, ‖X p.1 p.2‖ * ‖Y p.2 p.1‖) ^ 2 ≤
      (∑ p : n × m, ‖X p.1 p.2‖ ^ 2) * (∑ p : n × m, ‖Y p.2 p.1‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : n × m => ‖X p.1 p.2‖)
      (fun p : n × m => ‖Y p.2 p.1‖)
  have hX : ∑ p : n × m, ‖X p.1 p.2‖ ^ 2 = matHSSq X := by
    rw [Fintype.sum_prod_type]; rfl
  have hY : ∑ p : n × m, ‖Y p.2 p.1‖ ^ 2 = matHSSq Y := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
  rw [hX, hY] at h3
  have h4 : ∑ p : n × m, ‖X p.1 p.2‖ * ‖Y p.2 p.1‖ ≤ matHS X * matHS Y := by
    unfold matHS
    rw [← Real.sqrt_mul (matHSSq_nonneg X)]
    exact Real.le_sqrt_of_sq_le h3
  exact (h1.trans h2).trans h4

private lemma matHS_mul_le_of_contraction {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (U : Matrix n n ℂ) (A : Matrix n m ℂ) (hU : (1 - Uᴴ * U).PosSemidef) :
    matHS (U * A) ≤ matHS A := by
  unfold matHS
  refine Real.sqrt_le_sqrt ?_
  rw [matHSSq_eq_re_trace_conjTranspose_mul_self, matHSSq_eq_re_trace_conjTranspose_mul_self]
  have hpsd : (Aᴴ * (1 - Uᴴ * U) * A).PosSemidef := hU.conjTranspose_mul_mul_same A
  have htr_nn : 0 ≤ (Aᴴ * (1 - Uᴴ * U) * A).trace.re := by
    have htr := hpsd.trace_nonneg
    rw [Complex.nonneg_iff] at htr
    exact htr.1
  have hsub : Aᴴ * (1 - Uᴴ * U) * A = Aᴴ * A - (U * A)ᴴ * (U * A) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [hsub, Matrix.trace_sub, Complex.sub_re] at htr_nn
  linarith

/-- For a positive semidefinite matrix `A`, `matTraceNorm A = A.trace.re`. -/
theorem matTraceNorm_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    matTraceNorm A = A.trace.re := by
  let U := hA.isHermitian.eigenvectorUnitary
  let d := hA.isHermitian.eigenvalues
  have hU_mul : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hA_eq : A = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) *
      (U : Matrix n n ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA.isHermitian.spectral_theorem
  have hAA_diag : Aᴴ * A = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) *
      (U : Matrix n n ℂ)ᴴ := by
    rw [hA.isHermitian.eq]
    calc
      A * A = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (d i : ℂ)) *
          Matrix.diagonal (fun i => (d i : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
        conv_lhs => rw [hA_eq]
        exact conj_mul_conj hU_mul _ _
      _ = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) *
          (U : Matrix n n ℂ)ᴴ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 2; congr 1; ext i
        push_cast; ring
  have hsum := sum_eigenvalues_of_unitary_diag
    (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian U (fun i => d i ^ 2) hAA_diag
    Real.sqrt
  unfold matTraceNorm
  rw [hsum]
  have hsqrt : ∑ i : n, Real.sqrt (d i ^ 2) = ∑ i : n, d i :=
    Finset.sum_congr rfl fun i _ => Real.sqrt_sq (hA.eigenvalues_nonneg i)
  rw [hsqrt, hA.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  simp [d]

/-- Triangle inequality for `matTraceNorm`: `‖A + B‖₁ ≤ ‖A‖₁ + ‖B‖₁`. -/
theorem matTraceNorm_add_le {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    matTraceNorm (A + B) ≤ matTraceNorm A + matTraceNorm B := by
  obtain ⟨U, hU1, _, hUtr⟩ := exists_polar_contraction (A + B)
  calc
    matTraceNorm (A + B) = (U * (A + B)).trace.re := hUtr.symm
    _ = (U * A).trace.re + (U * B).trace.re := by
      rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    _ ≤ matTraceNorm A + matTraceNorm B :=
      add_le_add (re_trace_mul_le_matTraceNorm U A hU1) (re_trace_mul_le_matTraceNorm U B hU1)

/-- Schatten-1 / Hilbert-Schmidt product inequality: `‖A * B‖₁ ≤ ‖A‖₂ * ‖B‖₂`. -/
theorem matTraceNorm_mul_le_hs {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n m ℂ) (B : Matrix m n ℂ) :
    matTraceNorm (A * B) ≤ matHS A * matHS B := by
  obtain ⟨U, _, hU2, hUtr⟩ := exists_polar_contraction (A * B)
  calc
    matTraceNorm (A * B) = (U * (A * B)).trace.re := hUtr.symm
    _ = ((U * A) * B).trace.re := by rw [Matrix.mul_assoc]
    _ ≤ matHS (U * A) * matHS B := re_trace_mul_le_hs (U * A) B
    _ ≤ matHS A * matHS B :=
      mul_le_mul_of_nonneg_right (matHS_mul_le_of_contraction U A hU2) (matHS_nonneg B)

/-- **Equation (4.4):**
For any matrices `X, Y : Matrix n m ℂ`,
`‖X Xᴴ - Y Yᴴ‖₁ ≤ (‖X‖₂ + ‖Y‖₂) ‖X - Y‖₂`. -/
theorem traceNorm_gram_sub_le {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (X Y : Matrix n m ℂ) :
    matTraceNorm (X * Xᴴ - Y * Yᴴ) ≤ (matHS X + matHS Y) * matHS (X - Y) := by
  have hsplit : X * Xᴴ - Y * Yᴴ = (X - Y) * Xᴴ + Y * (X - Y)ᴴ := by
    rw [Matrix.sub_mul, Matrix.conjTranspose_sub, Matrix.mul_sub]
    abel
  rw [hsplit]
  calc
    matTraceNorm ((X - Y) * Xᴴ + Y * (X - Y)ᴴ)
        ≤ matTraceNorm ((X - Y) * Xᴴ) + matTraceNorm (Y * (X - Y)ᴴ) :=
      matTraceNorm_add_le _ _
    _ ≤ matHS (X - Y) * matHS Xᴴ + matHS Y * matHS (X - Y)ᴴ :=
      add_le_add (matTraceNorm_mul_le_hs _ _) (matTraceNorm_mul_le_hs _ _)
    _ = (matHS X + matHS Y) * matHS (X - Y) := by
      rw [matHS_conjTranspose, matHS_conjTranspose]
      ring

/-- **Gauge-fixing inequality (Section 4.2):**
For unit vectors `χ₀, χ : Fin 2 → ℂ` with Bloch directions `n₀, n`, there exists a phase `u : ℂ`
with `‖u‖ = 1` such that `v := (u * (star χ₀ ⬝ᵥ χ)).re ≥ 0`, `(u * (star χ₀ ⬝ᵥ χ)).im = 0`,
`v ≤ 1`, and `1 - v ≤ (1 / 4) * ∑ a : Fin 3, (blochVec χ a - blochVec χ₀ a) ^ 2`. -/
theorem gauge_phase_bound (χ₀ χ : Fin 2 → ℂ)
    (h₀ : ∑ i : Fin 2, ‖χ₀ i‖ ^ 2 = 1) (hχ : ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) :
    ∃ (u : ℂ) (v : ℝ), ‖u‖ = 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
      u * (star χ₀ ⬝ᵥ χ) = (v : ℂ) ∧
      1 - v ≤ (1 / 4 : ℝ) * ∑ a : Fin 3, (blochVec χ a - blochVec χ₀ a) ^ 2 := by
  let z : ℂ := star χ₀ ⬝ᵥ χ
  let v : ℝ := ‖z‖
  let u : ℂ := if z = 0 then 1 else star z / (v : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    split_ifs with hz
    · simp
    · have hv_pos : 0 < v := norm_pos_iff.mpr hz
      rw [norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hv_pos.le, div_self hv_pos.ne']
  have hv_nn : 0 ≤ v := norm_nonneg z
  have huz : u * z = (v : ℂ) := by
    dsimp [u]
    split_ifs with hz
    · simp [v, hz]
    · have hv_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hzz : star z * z = ((v ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.conj_mul']
        simp [v]
      calc
        star z / (v : ℂ) * z = (star z * z) / (v : ℂ) := by ring
        _ = ((v : ℂ) * (v : ℂ)) / (v : ℂ) := by rw [hzz]; push_cast; ring
        _ = (v : ℂ) := mul_div_cancel_right₀ (v : ℂ) hv_ne
  have hbloch : ∑ a : Fin 3, (blochVec χ a - blochVec χ₀ a) ^ 2 = 4 * (1 - v ^ 2) := by
    have hnorm0 : (χ₀ 0).re ^ 2 + (χ₀ 0).im ^ 2 + ((χ₀ 1).re ^ 2 + (χ₀ 1).im ^ 2) = 1 := by
      have h0' : Complex.normSq (χ₀ 0) + Complex.normSq (χ₀ 1) = 1 := by
        simpa [Fin.sum_univ_two, Complex.sq_norm] using h₀
      simp only [Complex.normSq_apply] at h0'
      linarith
    have hnorm1 : (χ 0).re ^ 2 + (χ 0).im ^ 2 + ((χ 1).re ^ 2 + (χ 1).im ^ 2) = 1 := by
      have h1' : Complex.normSq (χ 0) + Complex.normSq (χ 1) = 1 := by
        simpa [Fin.sum_univ_two, Complex.sq_norm] using hχ
      simp only [Complex.normSq_apply] at h1'
      linarith
    have hv2 : v ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      dsimp [v]
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hz_re : z.re = (χ₀ 0).re * (χ 0).re + (χ₀ 0).im * (χ 0).im +
        (χ₀ 1).re * (χ 1).re + (χ₀ 1).im * (χ 1).im := by
      simp only [z, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
        Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hz_im : z.im = (χ₀ 0).re * (χ 0).im - (χ₀ 0).im * (χ 0).re +
        (χ₀ 1).re * (χ 1).im - (χ₀ 1).im * (χ 1).re := by
      simp only [z, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
        Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hb0 : ∀ ψ : Fin 2 → ℂ, blochVec ψ 0 =
        2 * ((ψ 0).re * (ψ 1).re + (ψ 0).im * (ψ 1).im) := fun ψ => by
      simp [blochVec, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    have hb1 : ∀ ψ : Fin 2 → ℂ, blochVec ψ 1 =
        2 * ((ψ 0).re * (ψ 1).im - (ψ 0).im * (ψ 1).re) := fun ψ => by
      simp [blochVec, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    have hb2 : ∀ ψ : Fin 2 → ℂ, blochVec ψ 2 =
        (ψ 0).re ^ 2 + (ψ 0).im ^ 2 - ((ψ 1).re ^ 2 + (ψ 1).im ^ 2) := fun ψ => by
      simp [blochVec, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [Fin.sum_univ_three, hb0, hb0, hb1, hb1, hb2, hb2, hv2, hz_re, hz_im]
    have hid :
        (2 * ((χ 0).re * (χ 1).re + (χ 0).im * (χ 1).im) -
          2 * ((χ₀ 0).re * (χ₀ 1).re + (χ₀ 0).im * (χ₀ 1).im)) ^ 2 +
        (2 * ((χ 0).re * (χ 1).im - (χ 0).im * (χ 1).re) -
          2 * ((χ₀ 0).re * (χ₀ 1).im - (χ₀ 0).im * (χ₀ 1).re)) ^ 2 +
        (((χ 0).re ^ 2 + (χ 0).im ^ 2 - ((χ 1).re ^ 2 + (χ 1).im ^ 2)) -
          ((χ₀ 0).re ^ 2 + (χ₀ 0).im ^ 2 - ((χ₀ 1).re ^ 2 + (χ₀ 1).im ^ 2))) ^ 2 +
        4 * (((χ₀ 0).re * (χ 0).re + (χ₀ 0).im * (χ 0).im +
              (χ₀ 1).re * (χ 1).re + (χ₀ 1).im * (χ 1).im) ^ 2 +
            ((χ₀ 0).re * (χ 0).im - (χ₀ 0).im * (χ 0).re +
              (χ₀ 1).re * (χ 1).im - (χ₀ 1).im * (χ 1).re) ^ 2) =
        (((χ 0).re ^ 2 + (χ 0).im ^ 2 + ((χ 1).re ^ 2 + (χ 1).im ^ 2)) +
          ((χ₀ 0).re ^ 2 + (χ₀ 0).im ^ 2 + ((χ₀ 1).re ^ 2 + (χ₀ 1).im ^ 2))) ^ 2 := by
      ring
    rw [hnorm1, hnorm0] at hid
    linarith
  have hsum_nn : 0 ≤ ∑ a : Fin 3, (blochVec χ a - blochVec χ₀ a) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv_le : v ≤ 1 := by nlinarith
  refine ⟨u, v, hu_norm, hv_nn, hv_le, huz, ?_⟩
  rw [hbloch]
  nlinarith

private lemma traceNorm_sub_proj_le {W : Type*} [Fintype W] [DecidableEq W]
    (γ P Q : Matrix W W ℂ) (hγ : γ.PosSemidef)
    (hPQ : P + Q = 1) (hPh : Pᴴ = P) (hQh : Qᴴ = Q)
    (hP_tr : (P * γ * P).trace.re ≤ γ.trace.re) :
    matTraceNorm (γ - P * γ * P) ≤
      2 * Real.sqrt γ.trace.re * Real.sqrt (Q * γ * Q).trace.re + (Q * γ * Q).trace.re := by
  have hsplit : γ - P * γ * P = Q * γ * P + P * γ * Q + Q * γ * Q := by
    calc
      γ - P * γ * P = (P + Q) * γ * (P + Q) - P * γ * P := by
        rw [hPQ, Matrix.one_mul, Matrix.mul_one]
      _ = Q * γ * P + P * γ * Q + Q * γ * Q := by
        simp only [Matrix.add_mul, Matrix.mul_add]
        abel
  obtain ⟨R, hRh, hRR⟩ := posSemidef_exists_herm_sqrt hγ
  have hQγP : Q * γ * P = (R * Q)ᴴ * (R * P) := by
    calc
      Q * γ * P = Q * (R * R) * P := by rw [hRR]
      _ = (R * Q)ᴴ * (R * P) := by
        rw [Matrix.conjTranspose_mul, hRh, hQh]; simp only [Matrix.mul_assoc]
  have hPγQ : P * γ * Q = (R * P)ᴴ * (R * Q) := by
    calc
      P * γ * Q = P * (R * R) * Q := by rw [hRR]
      _ = (R * P)ᴴ * (R * Q) := by
        rw [Matrix.conjTranspose_mul, hRh, hPh]; simp only [Matrix.mul_assoc]
  have hQγQ_psd : (Q * γ * Q).PosSemidef := by
    simpa only [hQh] using hγ.mul_mul_conjTranspose_same Q
  have hRP_le : matHS (R * P) ≤ Real.sqrt γ.trace.re := by
    unfold matHS
    refine Real.sqrt_le_sqrt ?_
    rw [matHSSq_eq_re_trace_conjTranspose_mul_self]
    have h1 : (R * P)ᴴ * (R * P) = P * γ * P := by
      calc
        (R * P)ᴴ * (R * P) = P * (R * R) * P := by
          rw [Matrix.conjTranspose_mul, hRh, hPh]; simp only [Matrix.mul_assoc]
        _ = P * γ * P := by rw [hRR]
    rw [h1]
    exact hP_tr
  have hRQ_eq : matHS (R * Q) = Real.sqrt (Q * γ * Q).trace.re := by
    unfold matHS
    congr 1
    rw [matHSSq_eq_re_trace_conjTranspose_mul_self]
    have h1 : (R * Q)ᴴ * (R * Q) = Q * γ * Q := by
      calc
        (R * Q)ᴴ * (R * Q) = Q * (R * R) * Q := by
          rw [Matrix.conjTranspose_mul, hRh, hQh]; simp only [Matrix.mul_assoc]
        _ = Q * γ * Q := by rw [hRR]
    rw [h1]
  have h1 : matTraceNorm (Q * γ * P) ≤ matHS (R * Q) * matHS (R * P) := by
    rw [hQγP]
    have h := matTraceNorm_mul_le_hs (R * Q)ᴴ (R * P)
    rwa [matHS_conjTranspose] at h
  have h2 : matTraceNorm (P * γ * Q) ≤ matHS (R * P) * matHS (R * Q) := by
    rw [hPγQ]
    have h := matTraceNorm_mul_le_hs (R * P)ᴴ (R * Q)
    rwa [matHS_conjTranspose] at h
  rw [hsplit]
  calc
    matTraceNorm (Q * γ * P + P * γ * Q + Q * γ * Q)
        ≤ matTraceNorm (Q * γ * P + P * γ * Q) + matTraceNorm (Q * γ * Q) :=
      matTraceNorm_add_le _ _
    _ ≤ (matTraceNorm (Q * γ * P) + matTraceNorm (P * γ * Q)) + matTraceNorm (Q * γ * Q) :=
      add_le_add (matTraceNorm_add_le _ _) le_rfl
    _ ≤ (matHS (R * Q) * matHS (R * P) + matHS (R * P) * matHS (R * Q)) +
        (Q * γ * Q).trace.re := by
      rw [matTraceNorm_of_posSemidef hQγQ_psd]
      exact add_le_add (add_le_add h1 h2) le_rfl
    _ ≤ (Real.sqrt (Q * γ * Q).trace.re * Real.sqrt γ.trace.re +
        Real.sqrt γ.trace.re * Real.sqrt (Q * γ * Q).trace.re) + (Q * γ * Q).trace.re := by
      rw [hRQ_eq]
      have ha : Real.sqrt (Q * γ * Q).trace.re * matHS (R * P) ≤
          Real.sqrt (Q * γ * Q).trace.re * Real.sqrt γ.trace.re :=
        mul_le_mul_of_nonneg_left hRP_le (Real.sqrt_nonneg _)
      have hb : matHS (R * P) * Real.sqrt (Q * γ * Q).trace.re ≤
          Real.sqrt γ.trace.re * Real.sqrt (Q * γ * Q).trace.re :=
        mul_le_mul_of_nonneg_right hRP_le (Real.sqrt_nonneg _)
      linarith
    _ = 2 * Real.sqrt γ.trace.re * Real.sqrt (Q * γ * Q).trace.re + (Q * γ * Q).trace.re := by
      ring

/-- **Dropping a subset `Sᶜ` in trace norm (Section 4.2):**
For any positive semidefinite matrix `γ` on `W` and subset `S ⊆ W`, letting `γ_S` be the
restriction of `γ` to `S × S` (zero outside), we have
`‖γ - γ_S‖₁ ≤ 2 * √(Tr(γ)) * √(Tr(1_{Sᶜ} γ)) + Tr(1_{Sᶜ} γ)`. -/
theorem traceNorm_sub_restrict_le {W : Type*} [Fintype W] [DecidableEq W]
    (γ : Matrix W W ℂ) (hγ : γ.PosSemidef) (S : Finset W) :
    let γS : Matrix W W ℂ := Matrix.of fun i j => if i ∈ S ∧ j ∈ S then γ i j else 0
    let trOut : ℝ := ∑ i ∈ Sᶜ, (γ i i).re
    matTraceNorm (γ - γS) ≤ 2 * Real.sqrt γ.trace.re * Real.sqrt trOut + trOut := by
  intro γS trOut
  let P : Matrix W W ℂ := Matrix.diagonal fun i => if i ∈ S then (1 : ℂ) else 0
  let Q : Matrix W W ℂ := Matrix.diagonal fun i => if i ∈ S then (0 : ℂ) else 1
  have hPQ : P + Q = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : i ∈ S <;> simp [P, Q, hi]
    · simp [P, Q, hij]
  have hPh : Pᴴ = P := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : i ∈ S <;> simp [P, hi]
    · simp [P, Matrix.conjTranspose_apply, hij, eq_comm]
  have hQh : Qᴴ = Q := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : i ∈ S <;> simp [Q, hi]
    · simp [Q, Matrix.conjTranspose_apply, hij, eq_comm]
  have hγS : P * γ * P = γS := by
    ext i j
    simp only [P, γS, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
  have hdiag_nn : ∀ i : W, 0 ≤ (γ i i).re := fun i => by
    have h := hγ.re_dotProduct_nonneg (Pi.single i (1 : ℂ))
    have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ γ *ᵥ Pi.single i (1 : ℂ) = γ i i := by
      rw [Matrix.mulVec_single, dotProduct, Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simpa only [RCLike.re_to_complex, hval] using h
  have hP_tr : (P * γ * P).trace.re ≤ γ.trace.re := by
    rw [hγS, Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [γS, Matrix.diag_apply, Matrix.of_apply, and_self]
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [hi, ↓reduceIte, Complex.zero_re]
      exact hdiag_nn i
  have hQγQ_tr : (Q * γ * Q).trace.re = trOut := by
    rw [Matrix.trace, Complex.re_sum]
    have h1 : ∑ i : W, ((Q * γ * Q).diag i).re =
        ∑ i : W, if i ∈ Sᶜ then (γ i i).re else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Q, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Finset.mem_compl]
      by_cases hi : i ∈ S <;> simp [hi]
    rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  rw [← hγS, ← hQγQ_tr]
  exact traceNorm_sub_proj_le γ P Q hγ hPQ hPh hQh hP_tr

/-- **Trace-norm bound for `1_W Γ 1_W - 1_W F 1_W ⊗ P_0` (Section 4.2, eq. after (4.4)):**
For any positive semidefinite `Γ` on `Ω × Fin 2` with `Γ ≤ 1`, any `Y` of the form `1_W F P_0`,
letting `X = 1_W Γ`,
`‖1_W Γ 1_W - Y Yᴴ‖₁ ≤ Tr(1_W (Γ - Γ^2)) + (‖X‖₂ + ‖Y‖₂) ‖X - Y‖₂`. -/
theorem traceNorm_window_gamma_sub_le {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (Γ : Matrix m m ℂ) (hΓ0 : Γ.PosSemidef) (hΓ1 : (1 - Γ).PosSemidef)
    (P_W : Matrix n m ℂ) (Y : Matrix n m ℂ) :
    matTraceNorm (P_W * Γ * P_Wᴴ - Y * Yᴴ) ≤
      (P_W * (Γ - Γ * Γ) * P_Wᴴ).trace.re +
        (matHS (P_W * Γ) + matHS Y) * matHS (P_W * Γ - Y) := by
  have hsplit : P_W * Γ * P_Wᴴ - Y * Yᴴ =
      P_W * (Γ - Γ * Γ) * P_Wᴴ + ((P_W * Γ) * (P_W * Γ)ᴴ - Y * Yᴴ) := by
    rw [Matrix.conjTranspose_mul, hΓ0.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel
  have hΓ_sub_psd : (Γ - Γ * Γ).PosSemidef := by
    let U := hΓ0.isHermitian.eigenvectorUnitary
    let Um : Matrix m m ℂ := (U : Matrix m m ℂ)
    let d := hΓ0.isHermitian.eigenvalues
    have hU_mul : Umᴴ * Um = 1 := Unitary.coe_star_mul_self U
    have hΓ_eq : Γ = Um * Matrix.diagonal (fun i => (d i : ℂ)) * Umᴴ := by
      simpa [Um, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hΓ0.isHermitian.spectral_theorem
    have hd_le : ∀ i : m, d i ≤ 1 := fun i => by
      let u : m → ℂ := fun k => Um k i
      have hu_norm : (star u ⬝ᵥ u).re = 1 := by
        have h1 : star u ⬝ᵥ u = (Umᴴ * Um) i i := by
          simp [u, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [h1, hU_mul, Matrix.one_apply_eq, Complex.one_re]
      have hu_Γ : (star u ⬝ᵥ Γ *ᵥ u).re = d i := by
        have h1 : star u ⬝ᵥ Γ *ᵥ u = (Umᴴ * Γ * Um) i i := by
          have h2 : (Umᴴ * Γ * Um) i i = (Umᴴ * (Γ * Um)) i i := by rw [Matrix.mul_assoc]
          rw [h2, Matrix.mul_apply, dotProduct]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [u, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct]
        have hdiag : Umᴴ * Γ * Um = Matrix.diagonal (RCLike.ofReal ∘ d) := by
          simpa [Um, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using
            hΓ0.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
        rw [h1, hdiag, Matrix.diagonal_apply_eq]
        simp
      have hnn := hΓ1.re_dotProduct_nonneg u
      simp only [RCLike.re_to_complex, Matrix.sub_mulVec, Matrix.one_mulVec,
        dotProduct_sub, Complex.sub_re] at hnn
      linarith
    have hd_prod_nn : ∀ i : m, 0 ≤ d i - d i ^ 2 := fun i => by
      have h0 := hΓ0.eigenvalues_nonneg i
      have h1 := hd_le i
      nlinarith
    let Dr : Matrix m m ℂ := Matrix.diagonal fun i => (Real.sqrt (d i - d i ^ 2) : ℂ)
    have hfac : Γ - Γ * Γ = (Dr * Umᴴ)ᴴ * (Dr * Umᴴ) := by
      have hDr2 : Dr * Dr = Matrix.diagonal fun i => ((d i - d i ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd_prod_nn i)]
      have hΓ2 : Γ * Γ = Um * Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * Umᴴ := by
        calc
          Γ * Γ = Um * (Matrix.diagonal (fun i => (d i : ℂ)) *
              Matrix.diagonal (fun i => (d i : ℂ))) * Umᴴ := by
            conv_lhs => rw [hΓ_eq]
            exact conj_mul_conj hU_mul _ _
          _ = Um * Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * Umᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; congr 1; ext i; push_cast; ring
      have hsub_diag :
          Matrix.diagonal (fun i => (d i : ℂ)) - Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) =
          Matrix.diagonal (fun i => ((d i - d i ^ 2 : ℝ) : ℂ)) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      calc
        Γ - Γ * Γ = Um * Matrix.diagonal (fun i => (d i : ℂ)) * Umᴴ -
            Um * Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * Umᴴ := by
          rw [hΓ2]; nth_rw 1 [hΓ_eq]
        _ = Um * (Matrix.diagonal (fun i => (d i : ℂ)) -
            Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ))) * Umᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = Um * (Dr * Dr) * Umᴴ := by rw [hsub_diag, hDr2]
        _ = (Dr * Umᴴ)ᴴ * (Dr * Umᴴ) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            diagonal_real_conjTranspose]
          simp only [Matrix.mul_assoc]
          rfl
    rw [hfac]
    exact Matrix.posSemidef_conjTranspose_mul_self (Dr * Umᴴ)
  have hPW_psd : (P_W * (Γ - Γ * Γ) * P_Wᴴ).PosSemidef :=
    hΓ_sub_psd.mul_mul_conjTranspose_same P_W
  rw [hsplit]
  calc
    matTraceNorm (P_W * (Γ - Γ * Γ) * P_Wᴴ + ((P_W * Γ) * (P_W * Γ)ᴴ - Y * Yᴴ))
        ≤ matTraceNorm (P_W * (Γ - Γ * Γ) * P_Wᴴ) +
            matTraceNorm ((P_W * Γ) * (P_W * Γ)ᴴ - Y * Yᴴ) :=
      matTraceNorm_add_le _ _
    _ ≤ (P_W * (Γ - Γ * Γ) * P_Wᴴ).trace.re +
        (matHS (P_W * Γ) + matHS Y) * matHS (P_W * Γ - Y) := by
      rw [matTraceNorm_of_posSemidef hPW_psd]
      exact add_le_add le_rfl (traceNorm_gram_sub_le (P_W * Γ) Y)

end HubbardFerro.Holes
