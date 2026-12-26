-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Section 2: Lemma 2.1 (i), (iii), (iv) — Algebraic and Spectral Core

Proves the pure linear-algebraic and spectral steps of Lemma 2.1:
- Part (i): Pauli trace orthogonality `tr |N̂(K)|^2 = 2 |m̂(K)|^2` and `tr |P̂(K)|^2 ≥ ½ |m̂(K)|^2`.
- Part (iii): Affine identity `𝒬_θ = 𝒬_{θ'} + (θ' - θ) 𝒲`, extreme-point reduction of any
  `0 ≤ Γ ≤ P` to a convex combination of orthogonal projections `Π ≤ P`, and the excess identity
  `𝒳(Γ) = Tr(e_+ Γ) + Tr(e_- (P - Γ)) - θ 𝒲(Γ)` giving (2.3) from (2.2).
- Part (iv): Fermi-shell `τ`-optimization over `(0, 1]` giving (2.4) `‖Γ - F P‖_2^2 ≤ B`
  and (2.5) `0 ≤ ρ_F |Ω| - Tr(F Γ), Tr((1 - F) Γ), Tr(Γ (1 - Γ)) ≤ 3 B`.
-/

@[expose] public section

noncomputable section

namespace HubbardFerro.Excess

open MeasureTheory HubbardCoexistence HubbardTexture
open scoped BigOperators InnerProductSpace Matrix ComplexOrder

/-! ### Helpers for Part (i): Pauli matrices and rank-one projections -/

private lemma sum_norm_sq_eq_re_im (χ : Fin 2 → ℂ) (hχ : ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) :
    (χ 0).re ^ 2 + (χ 0).im ^ 2 + ((χ 1).re ^ 2 + (χ 1).im ^ 2) = 1 := by
  have h0 : ‖χ 0‖ ^ 2 = (χ 0).re ^ 2 + (χ 0).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h1 : ‖χ 1‖ ^ 2 = (χ 1).re ^ 2 + (χ 1).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [Fin.sum_univ_two, h0, h1] at hχ
  exact hχ

private lemma rankOneProj_trace (χ : Fin 2 → ℂ) (hχ : ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) :
    (rankOneProj χ).trace = 1 := by
  have h := sum_norm_sq_eq_re_im χ hχ
  simp only [Matrix.trace, Matrix.diag, rankOneProj, Matrix.of_apply, Fin.sum_univ_two]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re]
    linarith [sq (χ 0).re, sq (χ 0).im, sq (χ 1).re, sq (χ 1).im]
  · simp only [Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_im]
    ring

private lemma rankOneProj_conjTranspose (χ : Fin 2 → ℂ) :
    (rankOneProj χ)ᴴ = rankOneProj χ := by
  ext i j
  simp [rankOneProj, mul_comm]

private lemma rankOneProj_mul_self (χ : Fin 2 → ℂ) (hχ : ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) :
    rankOneProj χ * rankOneProj χ = rankOneProj χ := by
  have htr : ∑ k : Fin 2, star (χ k) * χ k = 1 := by
    have h := rankOneProj_trace χ hχ
    simp only [Matrix.trace, Matrix.diag, rankOneProj, Matrix.of_apply] at h
    convert h using 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  ext i j
  simp only [Matrix.mul_apply, rankOneProj, Matrix.of_apply]
  calc ∑ k : Fin 2, χ i * star (χ k) * (χ k * star (χ j))
      = χ i * (∑ k : Fin 2, star (χ k) * χ k) * star (χ j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = χ i * star (χ j) := by rw [htr, mul_one]

/-- **Pauli decomposition of a rank-one projection:** for a unit vector `χ : Fin 2 → ℂ`,
`signN (rankOneProj χ) = ∑ a : Fin 3, (blochVec χ a : ℂ) • pauli a`. -/
theorem signN_rankOneProj_eq_bloch (χ : Fin 2 → ℂ) (hχ : ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) :
    HubbardPlane.signN (rankOneProj χ) = ∑ a : Fin 3, ((blochVec χ a : ℝ) : ℂ) • pauli a := by
  have h1 := sum_norm_sq_eq_re_im χ hχ
  have htr := rankOneProj_trace χ hχ
  rw [HubbardPlane.signN, htr, one_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.sum_apply, Fin.sum_univ_three, smul_eq_mul,
    rankOneProj, Matrix.of_apply, blochVec, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Pi.star_apply, Complex.star_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
      Complex.re_ofNat, Complex.im_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq] <;>
    (ring_nf; try linarith)

private lemma pairZsq_pauli_comb (cI : ℂ) (c : Fin 3 → ℂ) :
    ∑ i : Fin 2, ∑ j : Fin 2,
      ‖(cI • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ∑ a : Fin 3, c a • pauli a) i j‖ ^ 2 =
      2 * ‖cI‖ ^ 2 + 2 * ∑ a : Fin 3, ‖c a‖ ^ 2 := by
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    cI • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ∑ a : Fin 3, c a • pauli a
  have h00 : M 0 0 = cI + c 2 := by
    simp [M, pauli, Fin.sum_univ_three]
  have h01 : M 0 1 = c 0 - Complex.I * c 1 := by
    simp [M, pauli, Fin.sum_univ_three]; ring
  have h10 : M 1 0 = c 0 + Complex.I * c 1 := by
    simp [M, pauli, Fin.sum_univ_three]; ring
  have h11 : M 1 1 = cI - c 2 := by
    simp [M, pauli, Fin.sum_univ_three]; ring
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, h00, h01, h10, h11,
    Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

private lemma signN_zero : HubbardPlane.signN 0 = 0 := by
  simp [HubbardPlane.signN]

private lemma latHat_finset {d : ℕ} (Ω : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → ℂ)
    (hf : ∀ x, x ∉ Ω → f x = 0) (K : TorMom d) :
    HubbardTexture.latHat f K = ∑ x ∈ Ω, UnitAddTorus.mFourier (-x) K * f x := by
  unfold HubbardTexture.latHat
  refine tsum_eq_sum fun x hx => ?_
  rw [hf x hx, mul_zero]

/-- **Lemma 2.1(i), 2D case:** `tr |N̂(K)|^2 = 2 |m̂(K)|^2`. -/
theorem pairZsq_signN_eq_two_magHat {d : ℕ} (Ω : Finset (Fin d → ℤ))
    (χ : (Fin d → ℤ) → Fin 2 → ℂ) (hχ : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    (K : TorMom d) :
    HubbardTexture.pairZsq
      (HubbardTexture.latHatMat fun x => HubbardPlane.signN (if x ∈ Ω then rankOneProj (χ x) else 0)) K =
      2 * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2 := by
  have hmat :
      HubbardTexture.latHatMat
        (fun x => HubbardPlane.signN (if x ∈ Ω then rankOneProj (χ x) else 0)) K =
      (0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ∑ a : Fin 3, magHat Ω χ K a • pauli a := by
    ext i j
    simp only [HubbardTexture.latHatMat, Matrix.of_apply, zero_smul, zero_add,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [latHat_finset Ω _ (fun x hx => by simp [hx, signN_zero])]
    calc ∑ x ∈ Ω, (UnitAddTorus.mFourier (-x) K : ℂ) *
            HubbardPlane.signN (if x ∈ Ω then rankOneProj (χ x) else 0) i j
        = ∑ x ∈ Ω, (UnitAddTorus.mFourier (-x) K : ℂ) *
            (∑ a : Fin 3, ((blochVec (χ x) a : ℝ) : ℂ) * pauli a i j) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [ite_eq_left hx, signN_rankOneProj_eq_bloch (χ x) (hχ x hx)]
            simp [Matrix.sum_apply, Matrix.smul_apply]
      _ = ∑ a : Fin 3, (∑ x ∈ Ω, (UnitAddTorus.mFourier (-x) K : ℂ) *
            ((blochVec (χ x) a : ℝ) : ℂ)) * pauli a i j := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
      _ = ∑ a : Fin 3, magHat Ω χ K a * pauli a i j := rfl
  unfold HubbardTexture.pairZsq
  rw [hmat, pairZsq_pauli_comb]
  simp

/-- **Lemma 2.1(i), 3D case:** `tr |P̂(K)|^2 ≥ ½ |m̂(K)|^2`. -/
theorem pairZsq_proj_ge_half_magHat {d : ℕ} (Ω : Finset (Fin d → ℤ))
    (χ : (Fin d → ℤ) → Fin 2 → ℂ) (hχ : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    (K : TorMom d) :
    (1 / 2 : ℝ) * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2 ≤
      HubbardTexture.pairZsq
        (HubbardTexture.latHatMat fun x => if x ∈ Ω then rankOneProj (χ x) else 0) K := by
  let cI : ℂ := (1 / 2 : ℂ) * ∑ x ∈ Ω, (UnitAddTorus.mFourier (-x) K : ℂ)
  let c : Fin 3 → ℂ := fun a => (1 / 2 : ℂ) * magHat Ω χ K a
  have hmat :
      HubbardTexture.latHatMat (fun x => if x ∈ Ω then rankOneProj (χ x) else 0) K =
      cI • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ∑ a : Fin 3, c a • pauli a := by
    have hdecomp : ∀ x ∈ Ω,
        rankOneProj (χ x) =
          (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            ∑ a : Fin 3, ((1 / 2 : ℂ) * ((blochVec (χ x) a : ℝ) : ℂ)) • pauli a := by
      intro x hx
      have hs := signN_rankOneProj_eq_bloch (χ x) (hχ x hx)
      have htr := rankOneProj_trace (χ x) (hχ x hx)
      unfold HubbardPlane.signN at hs
      rw [htr, one_smul] at hs
      have h2 : (2 : ℂ) • rankOneProj (χ x) =
          (1 : Matrix (Fin 2) (Fin 2) ℂ) + ∑ a : Fin 3, ((blochVec (χ x) a : ℝ) : ℂ) • pauli a := by
        rw [← hs]; abel
      have h3 := congrArg ((1 / 2 : ℂ) • ·) h2
      simp only [smul_smul, smul_add, Finset.smul_sum] at h3
      norm_num at h3
      exact h3
    ext i j
    simp only [HubbardTexture.latHatMat, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul]
    rw [latHat_finset Ω _ (fun x hx => by simp [hx])]
    calc ∑ x ∈ Ω, (UnitAddTorus.mFourier (-x) K : ℂ) *
            (if x ∈ Ω then rankOneProj (χ x) else 0) i j
        = ∑ x ∈ Ω, ((UnitAddTorus.mFourier (-x) K : ℂ) *
              ((1 / 2 : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) +
            ∑ a : Fin 3, (UnitAddTorus.mFourier (-x) K : ℂ) *
              (((1 / 2 : ℂ) * ((blochVec (χ x) a : ℝ) : ℂ)) * pauli a i j)) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [ite_eq_left hx, hdecomp x hx]
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
              mul_add, Finset.mul_sum]
      _ = (∑ x ∈ Ω, (UnitAddTorus.mFourier (-x) K : ℂ) *
              ((1 / 2 : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j)) +
          ∑ x ∈ Ω, ∑ a : Fin 3, (UnitAddTorus.mFourier (-x) K : ℂ) *
              (((1 / 2 : ℂ) * ((blochVec (χ x) a : ℝ) : ℂ)) * pauli a i j) :=
            Finset.sum_add_distrib
      _ = cI * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j + ∑ a : Fin 3, c a * pauli a i j := by
            congr 1
            · simp only [cI, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              simp only [c, magHat, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => by ring
  unfold HubbardTexture.pairZsq
  rw [hmat, pairZsq_pauli_comb]
  have hc : 2 * ∑ a : Fin 3, ‖c a‖ ^ 2 = (1 / 2 : ℝ) * ∑ a : Fin 3, ‖magHat Ω χ K a‖ ^ 2 := by
    simp only [c, norm_mul, mul_pow]
    have hhalf : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
    simp_rw [hhalf, ← Finset.mul_sum]
    ring
  rw [hc]
  linarith [sq_nonneg ‖cI‖]

/-! ### Helpers for Part (iii): Spectral decomposition and admissible projections -/

private lemma finsupp_quad_eq_dotProduct {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (v : ι →₀ ℂ) :
    (v.sum fun i xi => v.sum fun j xj => star xi * A i j * xj) = star (⇑v) ⬝ᵥ A *ᵥ (⇑v) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma posSemidef_re_quad_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (v : ι → ℂ) :
    0 ≤ (star v ⬝ᵥ A *ᵥ v).re := by
  have h := hA.2 (Finsupp.equivFunOnFinite.symm v)
  rw [finsupp_quad_eq_dotProduct] at h
  exact (Complex.le_def.mp h).1

private lemma spectral_rankOne_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℂ} (hΓ : Γ.IsHermitian) :
    let e : ι → ι → ℂ := fun k => (hΓ.eigenvectorBasis k).ofLp
    let R : ι → Matrix ι ι ℂ := fun k => Matrix.of fun a b => e k a * star (e k b)
    (∀ k l, star (e k) ⬝ᵥ e l = if k = l then 1 else 0) ∧
    (∀ k, (R k)ᴴ = R k) ∧
    (∀ k l, R k * R l = if k = l then R k else 0) ∧
    Γ = ∑ k : ι, (hΓ.eigenvalues k : ℂ) • R k := by
  intro e R
  have hon : ∀ k l, star (e k) ⬝ᵥ e l = if k = l then 1 else 0 := by
    intro k l
    have h1 := orthonormal_iff_ite.mp hΓ.eigenvectorBasis.orthonormal k l
    rw [← h1]
    exact ((EuclideanSpace.inner_eq_star_dotProduct _ _).trans (dotProduct_comm _ _)).symm
  have hRh : ∀ k, (R k)ᴴ = R k := by
    intro k; ext a b; simp [R, mul_comm]
  have hRmul : ∀ k l, R k * R l = if k = l then R k else 0 := by
    intro k l
    ext a b
    simp only [Matrix.mul_apply, R, Matrix.of_apply]
    have hsum : ∑ c : ι, e k a * star (e k c) * (e l c * star (e l b)) =
        e k a * (star (e k) ⬝ᵥ e l) * star (e l b) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hsum, hon k l]
    split_ifs with hkl
    · subst hkl; simp
    · simp
  have hdecomp : Γ = ∑ k : ι, (hΓ.eigenvalues k : ℂ) • R k := by
    let S : Matrix ι ι ℂ := ∑ k : ι, (hΓ.eigenvalues k : ℂ) • R k
    have hmul_eig : ∀ j : ι, Γ *ᵥ e j = S *ᵥ e j := by
      intro j
      have h1 : Γ *ᵥ e j = hΓ.eigenvalues j • e j := hΓ.mulVec_eigenvectorBasis j
      have h2 : S *ᵥ e j = (hΓ.eigenvalues j : ℂ) • e j := by
        ext a
        simp only [S, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, Pi.smul_apply, R, Matrix.of_apply]
        calc ∑ b : ι, (∑ k : ι, (hΓ.eigenvalues k : ℂ) * (e k a * star (e k b))) * e j b
            = ∑ k : ι, (hΓ.eigenvalues k : ℂ) * e k a * (star (e k) ⬝ᵥ e j) := by
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => by ring
          _ = (hΓ.eigenvalues j : ℂ) * e j a := by
                simp_rw [hon]
                simp
      rw [h1, h2]
      ext a
      simp [Complex.real_smul]
    have hmul_all : ∀ x : ι → ℂ, Γ *ᵥ x = S *ᵥ x := by
      intro x
      let x' : EuclideanSpace ℂ ι := WithLp.toLp 2 x
      have hx : x = ∑ j : ι, hΓ.eigenvectorBasis.repr x' j • e j := by
        have hrepr := (hΓ.eigenvectorBasis.sum_repr x').symm
        have := congrArg WithLp.ofLp hrepr
        simpa [x', e] using this
      rw [hx, Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hmul_eig j]
    ext a b
    have hmul := congrFun (hmul_all (Pi.single b 1)) a
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hmul
    exact hmul
  exact ⟨hon, hRh, hRmul, hdecomp⟩

private lemma admissible_eig_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Γ : Matrix ι ι ℂ} (hPh : Pᴴ = P) (hPp : P * P = P)
    (hΓ0 : Γ.PosSemidef) (hΓP : (P - Γ).PosSemidef) :
    let hΓ := hΓ0.isHermitian
    let e : ι → ι → ℂ := fun k => (hΓ.eigenvectorBasis k).ofLp
    (∀ k, 0 ≤ hΓ.eigenvalues k) ∧
    (∀ k, 0 < hΓ.eigenvalues k → P *ᵥ e k = e k) ∧
    (∀ k, hΓ.eigenvalues k ≤ 1) := by
  intro hΓ e
  obtain ⟨hon, _, _, hdecomp⟩ := spectral_rankOne_decomp hΓ
  have hnonneg : ∀ k, 0 ≤ hΓ.eigenvalues k := by
    intro k
    have hq := posSemidef_re_quad_nonneg hΓ0 (e k)
    have h1 : Γ *ᵥ e k = hΓ.eigenvalues k • e k := hΓ.mulVec_eigenvectorBasis k
    rw [h1, dotProduct_smul, hon k k, ite_eq_left rfl] at hq
    simpa [Complex.real_smul] using hq
  have hfix : ∀ k, 0 < hΓ.eigenvalues k → P *ᵥ e k = e k := by
    intro k hkpos
    let w : ι → ℂ := (1 - P) *ᵥ e k
    have hPw : P *ᵥ w = 0 := by
      simp only [w, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hPp, sub_self,
        Matrix.zero_mulVec]
    have hle : (star w ⬝ᵥ Γ *ᵥ w).re ≤ 0 := by
      have h := posSemidef_re_quad_nonneg hΓP w
      rw [Matrix.sub_mulVec, hPw, zero_sub, dotProduct_neg, Complex.neg_re] at h
      linarith
    have hquad : (star w ⬝ᵥ Γ *ᵥ w).re =
        ∑ j : ι, hΓ.eigenvalues j * ‖star (e j) ⬝ᵥ w‖ ^ 2 := by
      have h1 : star w ⬝ᵥ Γ *ᵥ w =
          ∑ j : ι, (hΓ.eigenvalues j : ℂ) * (star (star (e j) ⬝ᵥ w) * (star (e j) ⬝ᵥ w)) := by
        conv_lhs => rw [hdecomp]
        simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply,
          star_sum, star_mul', star_star]
        calc ∑ a : ι, star (w a) * ∑ b : ι, e j a * star (e j b) * w b
            = (∑ a : ι, star (w a) * e j a) * (∑ b : ι, star (e j b) * w b) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => ?_
                simp_rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => by ring
          _ = (∑ a : ι, e j a * star (w a)) * (∑ b : ι, star (e j b) * w b) := by
                congr 1
                refine Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [h1, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.re_ofReal_mul]
      congr 1
      have hz : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
        rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.sq_norm, Complex.normSq_apply]
        ring
      exact hz (star (e j) ⬝ᵥ w)
    rw [hquad] at hle
    have hterm : hΓ.eigenvalues k * ‖star (e k) ⬝ᵥ w‖ ^ 2 ≤ 0 := by
      have hsub : hΓ.eigenvalues k * ‖star (e k) ⬝ᵥ w‖ ^ 2 ≤
          ∑ j : ι, hΓ.eigenvalues j * ‖star (e j) ⬝ᵥ w‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => hΓ.eigenvalues j * ‖star (e j) ⬝ᵥ w‖ ^ 2)
          (fun j _ => mul_nonneg (hnonneg j) (sq_nonneg _)) (Finset.mem_univ k)
      linarith
    have hnorm0 : ‖star (e k) ⬝ᵥ w‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖star (e k) ⬝ᵥ w‖]
    have hdot0 : star (e k) ⬝ᵥ w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    have hww : star w ⬝ᵥ w = 0 := by
      have h1Ph : (1 - P)ᴴ = 1 - P := by simp [Matrix.conjTranspose_sub, hPh]
      have h1Pp : (1 - P) * (1 - P) = 1 - P := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPp]
        abel
      calc star w ⬝ᵥ w
          = (star (e k) ᵥ* (1 - P)ᴴ) ⬝ᵥ ((1 - P) *ᵥ e k) := by
              simp only [w, Matrix.star_mulVec]
        _ = star (e k) ⬝ᵥ ((1 - P)ᴴ * (1 - P)) *ᵥ e k := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = star (e k) ⬝ᵥ w := by rw [h1Ph, h1Pp]
        _ = 0 := hdot0
    have hw0 : w = 0 := by
      have hre : ∑ a : ι, ‖w a‖ ^ 2 = 0 := by
        have h0 := congrArg Complex.re hww
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at h0
        convert h0 using 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.sq_norm, Complex.normSq_apply]
        ring
      ext a
      have ha : ‖w a‖ ^ 2 = 0 := by
        have hle' := Finset.single_le_sum (f := fun b => ‖w b‖ ^ 2)
          (fun b _ => sq_nonneg ‖w b‖) (Finset.mem_univ a)
        linarith [sq_nonneg ‖w a‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ha)
    have hsub : e k - P *ᵥ e k = 0 := by
      simpa [w, Matrix.sub_mulVec, Matrix.one_mulVec] using hw0
    exact (sub_eq_zero.mp hsub).symm
  have hle1 : ∀ k, hΓ.eigenvalues k ≤ 1 := by
    intro k
    by_cases hk : 0 < hΓ.eigenvalues k
    · have hq := posSemidef_re_quad_nonneg hΓP (e k)
      have h1 : Γ *ᵥ e k = hΓ.eigenvalues k • e k := hΓ.mulVec_eigenvectorBasis k
      rw [Matrix.sub_mulVec, hfix k hk, h1, dotProduct_sub, dotProduct_smul, hon k k,
        ite_eq_left rfl] at hq
      simp only [Complex.sub_re, Complex.one_re, Complex.real_smul, Complex.re_ofReal_mul] at hq
      linarith
    · linarith [not_lt.mp hk]
  exact ⟨hnonneg, hfix, hle1⟩

/-- **Extreme-point reduction (Lemma 2.1(iii)):** Any finite-dimensional Hermitian matrix
`0 ≤ Γ ≤ P` (with `P` an orthogonal projection) is a finite convex combination of orthogonal
projections `Π_k` satisfying `0 ≤ Π_k ≤ P`. -/
theorem convex_comb_projections_of_admissible {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Γ : Matrix ι ι ℂ} (hPh : Pᴴ = P) (hPp : P * P = P)
    (hΓ0 : Γ.PosSemidef) (hΓP : (P - Γ).PosSemidef) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (Q : Fin m → Matrix ι ι ℂ),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
      (∀ k, (Q k)ᴴ = Q k ∧ Q k * Q k = Q k ∧ (P - Q k).PosSemidef) ∧
      Γ = ∑ k, (w k : ℂ) • Q k := by
  let hΓ := hΓ0.isHermitian
  obtain ⟨hon, hRh, hRmul, hdecomp⟩ := spectral_rankOne_decomp hΓ
  obtain ⟨hnonneg, hfix, hle1⟩ := admissible_eig_props hPh hPp hΓ0 hΓP
  let n : ℕ := Fintype.card ι
  let eqv : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let lam0 : Fin n → ℝ := fun i => hΓ.eigenvalues (eqv i)
  let σ : Equiv.Perm (Fin n) := Tuple.sort lam0
  let idx : Fin n ≃ ι := σ.trans eqv
  let μ : Fin n → ℝ := fun i => hΓ.eigenvalues (idx i)
  let R : Fin n → Matrix ι ι ℂ := fun i =>
    Matrix.of fun a b => (hΓ.eigenvectorBasis (idx i)).ofLp a * star ((hΓ.eigenvectorBasis (idx i)).ofLp b)
  have hμ_mono : Monotone μ := Tuple.monotone_sort lam0
  have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i => hnonneg (idx i)
  have hμ_le1 : ∀ i, μ i ≤ 1 := fun i => hle1 (idx i)
  have hPR : ∀ i, 0 < μ i → P * R i = R i := by
    intro i hi
    ext a b
    simp only [Matrix.mul_apply, R, Matrix.of_apply]
    have h1 := congrFun (hfix (idx i) hi) a
    simp only [Matrix.mulVec, dotProduct] at h1
    calc ∑ c : ι, P a c * ((hΓ.eigenvectorBasis (idx i)).ofLp c *
            star ((hΓ.eigenvectorBasis (idx i)).ofLp b))
        = (∑ c : ι, P a c * (hΓ.eigenvectorBasis (idx i)).ofLp c) *
            star ((hΓ.eigenvectorBasis (idx i)).ofLp b) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => by ring
      _ = (hΓ.eigenvectorBasis (idx i)).ofLp a * star ((hΓ.eigenvectorBasis (idx i)).ofLp b) := by
            rw [h1]
  have hRP : ∀ i, 0 < μ i → R i * P = R i := by
    intro i hi
    have h1 := congrArg Matrix.conjTranspose (hPR i hi)
    rw [Matrix.conjTranspose_mul, hPh, hRh (idx i)] at h1
    exact h1
  -- Cumulative thresholds `t : Fin (n + 2) → ℝ`: `t 0 = 0`, `t (i+1) = μ i`, `t (n+1) = 1`.
  let t : Fin (n + 2) → ℝ := fun j =>
    if h0 : j.val = 0 then 0
    else if hlt : j.val - 1 < n then μ ⟨j.val - 1, hlt⟩
    else 1
  have ht0 : t 0 = 0 := by simp [t]
  have ht_last : t (Fin.last (n + 1)) = 1 := by
    simp [t, Fin.last]
  have ht_succ : ∀ i : Fin n, t ⟨i.val + 1, by omega⟩ = μ i := by
    intro i
    simp [t]
  have ht_mono : Monotone t := by
    intro a b hab
    change a.val ≤ b.val at hab
    dsimp only [t]
    by_cases ha0 : a.val = 0
    · simp only [ha0, ↓reduceDIte]
      by_cases hb0 : b.val = 0
      · simp [hb0]
      · simp only [hb0, ↓reduceDIte]
        by_cases hb1 : b.val - 1 < n
        · simp only [hb1, ↓reduceDIte]; exact hμ_nonneg _
        · simp only [hb1, ↓reduceDIte]; exact zero_le_one
    · have hb0 : b.val ≠ 0 := by omega
      simp only [ha0, hb0, ↓reduceDIte]
      by_cases ha1 : a.val - 1 < n
      · simp only [ha1, ↓reduceDIte]
        by_cases hb1 : b.val - 1 < n
        · simp only [hb1, ↓reduceDIte]
          exact hμ_mono (show (⟨a.val - 1, ha1⟩ : Fin n) ≤ ⟨b.val - 1, hb1⟩ by
            change a.val - 1 ≤ b.val - 1; omega)
        · simp only [hb1, ↓reduceDIte]; exact hμ_le1 _
      · have hb1 : ¬ b.val - 1 < n := by omega
        simp only [ha1, hb1, ↓reduceDIte]; exact le_rfl
  let w : Fin (n + 1) → ℝ := fun k => t k.succ - t k.castSucc
  let Q : Fin (n + 1) → Matrix ι ι ℂ := fun k =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => k.val ≤ i.val ∧ 0 < μ i), R i
  refine ⟨n + 1, w, Q, ?_, ?_, ?_, ?_⟩
  · intro k
    exact sub_nonneg.mpr (ht_mono (Fin.castSucc_le_succ k))
  · have htel : ∀ m : ℕ, ∀ f : Fin (m + 1) → ℝ,
        ∑ k : Fin m, (f k.succ - f k.castSucc) = f (Fin.last m) - f 0 := by
      intro m f
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        have h1 := ih (fun j => f j.castSucc)
        simp only [Fin.castSucc_zero] at h1
        have hsum : ∑ x : Fin m, (f x.castSucc.succ - f x.castSucc.castSucc) =
            f (Fin.last m).castSucc - f 0 := by
          convert h1 using 2 with x
          rw [Fin.succ_castSucc]
        rw [hsum, Fin.succ_last]
        ring
    rw [htel (n + 1) t, ht_last, ht0, sub_zero]
  · intro k
    let S := Finset.univ.filter (fun i : Fin n => k.val ≤ i.val ∧ 0 < μ i)
    have hQh : (Q k)ᴴ = Q k := by
      change (∑ i ∈ S, R i)ᴴ = ∑ i ∈ S, R i
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ => hRh (idx i)
    have hQp : Q k * Q k = Q k := by
      change (∑ i ∈ S, R i) * (∑ j ∈ S, R j) = ∑ i ∈ S, R i
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum]
      calc ∑ j ∈ S, R i * R j
          = ∑ j ∈ S, if idx i = idx j then R i else 0 :=
              Finset.sum_congr rfl fun j _ => hRmul (idx i) (idx j)
        _ = ∑ j ∈ S, if j = i then R i else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hij : j = i
              · subst hij; simp
              · have hne : idx i ≠ idx j := fun h => hij (idx.injective h).symm
                rw [ite_eq_right hne, ite_eq_right hij]
        _ = R i := by simp [hi]
    have hPQ : P * Q k = Q k := by
      change P * ∑ i ∈ S, R i = ∑ i ∈ S, R i
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun i hi => hPR i (Finset.mem_filter.mp hi).2.2
    have hQP : Q k * P = Q k := by
      change (∑ i ∈ S, R i) * P = ∑ i ∈ S, R i
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => hRP i (Finset.mem_filter.mp hi).2.2
    have hsub : P - Q k = (P - Q k)ᴴ * (P - Q k) := by
      rw [Matrix.conjTranspose_sub, hPh, hQh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        hPp, hPQ, hQP, hQp]
      abel
    refine ⟨hQh, hQp, ?_⟩
    rw [hsub]
    exact Matrix.posSemidef_conjTranspose_mul_self (P - Q k)
  · calc Γ = ∑ k : ι, (hΓ.eigenvalues k : ℂ) • R (idx.symm k) := by
            refine hdecomp.trans (Finset.sum_congr rfl fun k _ => ?_)
            simp [R]
      _ = ∑ i : Fin n, (μ i : ℂ) • R i := by
            refine (Equiv.sum_comp idx fun k => (hΓ.eigenvalues k : ℂ) • R (idx.symm k)).symm.trans ?_
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [μ]
      _ = ∑ k : Fin (n + 1), (w k : ℂ) • Q k := by
            have hswap :
                ∑ k : Fin (n + 1), (w k : ℂ) • Q k =
                ∑ i : Fin n,
                  (∑ k : Fin (n + 1), if k.val ≤ i.val ∧ 0 < μ i then (w k : ℂ) else 0) • R i := by
              calc ∑ k : Fin (n + 1), (w k : ℂ) • Q k
                  = ∑ k : Fin (n + 1), ∑ i : Fin n,
                      (if k.val ≤ i.val ∧ 0 < μ i then (w k : ℂ) else 0) • R i := by
                      refine Finset.sum_congr rfl fun k _ => ?_
                      simp only [Q, Finset.smul_sum, Finset.sum_filter]
                      refine Finset.sum_congr rfl fun i _ => ?_
                      split_ifs <;> simp
                _ = ∑ i : Fin n, ∑ k : Fin (n + 1),
                      (if k.val ≤ i.val ∧ 0 < μ i then (w k : ℂ) else 0) • R i := Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_smul.symm
            rw [hswap]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : 0 < μ i
            · congr 1
              have hsum_w :
                  ∑ k : Fin (n + 1), (if k.val ≤ i.val ∧ 0 < μ i then w k else 0) = μ i := by
                have htel_le : ∀ (m : ℕ) (hm : m ≤ n),
                    ∑ k : Fin (n + 1), (if k.val ≤ m then w k else 0) =
                      t ⟨m + 1, by omega⟩ - t 0 := by
                  intro m
                  induction m with
                  | zero =>
                    intro _
                    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
                    · simp only [Fin.val_zero, le_refl, ↓reduceIte, w]
                      rfl
                    · intro k _ hk
                      have : ¬ k.val ≤ 0 := by
                        intro hle; apply hk; ext; simp only [Fin.val_zero]; omega
                      rw [ite_eq_right this]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  | succ m ihm =>
                    intro hm
                    have hsplit : ∀ k : Fin (n + 1),
                        (if k.val ≤ m + 1 then w k else 0) =
                          (if k.val ≤ m then w k else 0) +
                            if k = ⟨m + 1, by omega⟩ then w k else 0 := by
                      intro k
                      by_cases h1 : k.val ≤ m
                      · have h2 : k.val ≤ m + 1 := by omega
                        have h3 : k ≠ ⟨m + 1, by omega⟩ := fun h => by
                          have := congrArg Fin.val h; dsimp at this; omega
                        simp [h1, h2, h3]
                      · by_cases h2 : k.val ≤ m + 1
                        · have h3 : k = ⟨m + 1, by omega⟩ := by ext; dsimp; omega
                          simp [h3]
                        · have h3 : k ≠ ⟨m + 1, by omega⟩ := fun h => by
                            have := congrArg Fin.val h; dsimp at this; omega
                          simp [h1, h2, h3]
                    simp_rw [hsplit, Finset.sum_add_distrib]
                    rw [ihm (by omega), Finset.sum_ite_eq' Finset.univ ⟨m + 1, by omega⟩ w,
                      ite_eq_left (Finset.mem_univ _)]
                    have hsucc_eq : (⟨m + 1, by omega⟩ : Fin (n + 1)).succ =
                        ⟨m + 1 + 1, by omega⟩ := rfl
                    have hcast_eq : (⟨m + 1, by omega⟩ : Fin (n + 1)).castSucc =
                        ⟨m + 1, by omega⟩ := rfl
                    dsimp only [w]
                    rw [hsucc_eq, hcast_eq]
                    ring
                have h1 : ∀ k : Fin (n + 1),
                    (if k.val ≤ i.val ∧ 0 < μ i then w k else 0) =
                      if k.val ≤ i.val then w k else 0 := fun k => by simp [hi]
                simp_rw [h1]
                rw [htel_le i.val (Nat.le_of_lt i.isLt), ht_succ i, ht0, sub_zero]
              conv_lhs => rw [← hsum_w, Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              split_ifs <;> simp
            · have hμ0 : μ i = 0 := le_antisymm (not_lt.mp hi) (hμ_nonneg i)
              simp [hμ0]

/-! ### Helpers for `momTrace`, `projMat`, `multiW`, and `turnW` -/

private lemma mFourier_integral_eq_ite {d : ℕ} (k : Fin d → ℤ) :
    (∫ p : TorMom d, (UnitAddTorus.mFourier k p : ℂ)) = if k = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp
    (UnitAddTorus.orthonormal_mFourier (d := Fin d))) 0 k
  simp only [ContinuousMap.inner_toLp, UnitAddTorus.mFourier_zero, ContinuousMap.coe_one,
    Pi.one_apply, map_one, mul_one] at h
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  have htvol : (volume : Measure (TorMom d)) =
      Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    change Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle)) = _
    rw [hvol]
  rw [htvol]
  refine Eq.trans h ?_
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right (Ne.symm hk), ite_eq_right hk]

private lemma momKernel_continuous {d : ℕ} (Ω : Finset (Fin d → ℤ))
    (A : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    Continuous (fun p : TorMom d =>
      (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        UnitAddTorus.mFourier (y.1 - x.1) p * A (x, i) (y, i)).re) := by
  refine Complex.continuous_re.comp ?_
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    continuous_finsetSum _ fun i _ => ?_
  exact (UnitAddTorus.mFourier (y.1 - x.1)).continuous.mul continuous_const

private lemma integrable_mul_momKernel {d : ℕ} {f : TorMom d → ℝ} (hf : Integrable f)
    (Ω : Finset (Fin d → ℤ)) (A : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    Integrable (fun p : TorMom d =>
      f p * (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        UnitAddTorus.mFourier (y.1 - x.1) p * A (x, i) (y, i)).re) := by
  have hc := momKernel_continuous Ω A
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine (hf.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p => ?_)
  rw [norm_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC p (Set.mem_univ p)) (norm_nonneg _)

private lemma momTrace_one {d : ℕ} (Ω : Finset (Fin d → ℤ))
    (A : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    momTrace (fun _ => 1) Ω A = A.trace.re := by
  unfold momTrace
  simp only [one_mul]
  have hint : ∀ x : ↥Ω, ∀ y : ↥Ω, ∀ i : Fin 2,
      Integrable (fun p : TorMom d =>
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * A (x, i) (y, i)) := by
    intro x y i
    exact ((UnitAddTorus.mFourier (y.1 - x.1)).continuous.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_sum : Integrable (fun p : TorMom d =>
      ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * A (x, i) (y, i)) :=
    integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
      integrable_finsetSum _ fun i _ => hint x y i
  have hre : (∫ p : TorMom d, (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * A (x, i) (y, i)).re) =
      (∫ p : TorMom d, ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * A (x, i) (y, i)).re :=
    Complex.reCLM.integral_comp_comm hint_sum
  rw [hre]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    integrable_finsetSum _ fun i _ => hint x y i]
  have hinner : ∀ x : ↥Ω,
      (∫ p : TorMom d, ∑ y : ↥Ω, ∑ i : Fin 2,
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * A (x, i) (y, i)) =
      ∑ i : Fin 2, A (x, i) (x, i) := by
    intro x
    rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun i _ => hint x y i]
    calc ∑ y : ↥Ω, ∫ p : TorMom d, ∑ i : Fin 2,
            (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * A (x, i) (y, i)
        = ∑ y : ↥Ω, ∑ i : Fin 2,
            (∫ p : TorMom d, (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ)) * A (x, i) (y, i) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [integral_finsetSum _ fun i _ => hint x y i]
            refine Finset.sum_congr rfl fun i _ => integral_mul_const _ _
      _ = ∑ y : ↥Ω, if y = x then ∑ i : Fin 2, A (x, i) (x, i) else 0 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            simp_rw [mFourier_integral_eq_ite]
            by_cases hyx : y = x
            · subst hyx; simp
            · have hne : y.1 - x.1 ≠ 0 := fun h => hyx (Subtype.ext (sub_eq_zero.mp h))
              simp [hyx, hne]
      _ = ∑ i : Fin 2, A (x, i) (x, i) := by simp
  simp_rw [hinner]
  congr 1
  simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]

private lemma momTrace_projMat {d : ℕ} (f : TorMom d → ℝ) (Ω : Finset (Fin d → ℤ))
    (χ : (Fin d → ℤ) → Fin 2 → ℂ) (hχ : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) :
    momTrace f Ω (projMat Ω χ) = (Ω.card : ℝ) * ∫ p : TorMom d, f p := by
  unfold momTrace
  have hker : ∀ p : TorMom d,
      (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * projMat Ω χ (x, i) (y, i)).re =
      (Ω.card : ℝ) := by
    intro p
    have h1 : ∀ x : ↥Ω,
        (∑ y : ↥Ω, ∑ i : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * projMat Ω χ (x, i) (y, i)) = 1 := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp only [sub_self, UnitAddTorus.mFourier_zero, ContinuousMap.coe_one, Pi.one_apply,
          one_mul, projMat, Matrix.of_apply, ↓reduceIte]
        have htr := rankOneProj_trace (χ x.1) (hχ x.1 x.2)
        simpa [Matrix.trace, Matrix.diag] using htr
      · intro y _ hyx
        have hxy : x ≠ y := hyx.symm
        simp [projMat, hxy]
      · intro h; exact absurd (Finset.mem_univ x) h
    simp_rw [h1]
    simp
  simp_rw [hker]
  rw [integral_mul_const, mul_comm]

private lemma momTrace_add_fn {d : ℕ} {f g : TorMom d → ℝ} (hf : Integrable f) (hg : Integrable g)
    (Ω : Finset (Fin d → ℤ)) (A : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    momTrace (fun p => f p + g p) Ω A = momTrace f Ω A + momTrace g Ω A := by
  unfold momTrace
  simp_rw [add_mul]
  exact integral_add (integrable_mul_momKernel hf Ω A) (integrable_mul_momKernel hg Ω A)

private lemma momTrace_sub_fn {d : ℕ} {f g : TorMom d → ℝ} (hf : Integrable f) (hg : Integrable g)
    (Ω : Finset (Fin d → ℤ)) (A : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    momTrace (fun p => f p - g p) Ω A = momTrace f Ω A - momTrace g Ω A := by
  unfold momTrace
  simp_rw [sub_mul]
  exact integral_sub (integrable_mul_momKernel hf Ω A) (integrable_mul_momKernel hg Ω A)

private lemma momTrace_const_mul_fn {d : ℕ} (c : ℝ) (f : TorMom d → ℝ)
    (Ω : Finset (Fin d → ℤ)) (A : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    momTrace (fun p => c * f p) Ω A = c * momTrace f Ω A := by
  unfold momTrace
  simp_rw [mul_assoc]
  exact integral_const_mul c _

private lemma momTrace_sub_mat {d : ℕ} {f : TorMom d → ℝ} (hf : Integrable f)
    (Ω : Finset (Fin d → ℤ)) (A B : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    momTrace f Ω (A - B) = momTrace f Ω A - momTrace f Ω B := by
  unfold momTrace
  have hpt : ∀ p : TorMom d,
      f p * (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (A - B) (x, i) (y, i)).re =
      f p * (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * A (x, i) (y, i)).re -
      f p * (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * B (x, i) (y, i)).re := by
    intro p
    simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, Complex.sub_re]
  simp_rw [hpt]
  exact integral_sub (integrable_mul_momKernel hf Ω A) (integrable_mul_momKernel hf Ω B)

private lemma multiW_continuous (d : Dim) (n₀ s₀ : ℕ) : Continuous (multiW d n₀ s₀) := by
  unfold multiW scaleAvg
  refine continuous_finsetSum _ fun a _ => continuous_const.mul <|
    continuous_finsetSum _ fun i _ => continuous_const.mul <|
      continuous_finsetSum _ fun s _ => ?_
  refine Continuous.div_const ?_ _
  exact (((UnitAddTorus.mFourier (Pi.single a (s : ℤ))).continuous).sub continuous_const).norm.pow 2

private lemma integrable_of_continuous_torMom {d : ℕ} {f : TorMom d → ℝ} (hf : Continuous f) :
    Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma trace_re_conjTranspose_mul_self_mul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hB : B.PosSemidef) :
    0 ≤ (Aᴴ * A * B).trace.re := by
  have hcyc : (Aᴴ * A * B).trace = (A * B * Aᴴ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [hcyc, Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  let u : ι → ℂ := fun j => star (A i j)
  have hdiag : (A * B * Aᴴ).diag i = star u ⬝ᵥ B *ᵥ u := by
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
      Matrix.mulVec, u, Pi.star_apply, star_star]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hdiag]
  exact posSemidef_re_quad_nonneg hB u

private lemma diagBlock_posSemidef {d : ℕ} {Ω : Finset (Fin d → ℤ)}
    {Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ} (hΓ : Γ.PosSemidef) (x : ↥Ω) :
    (Matrix.of fun i j : Fin 2 => Γ (x, i) (x, j)).PosSemidef := by
  constructor
  · ext i j
    have hh := congrFun (congrFun hΓ.isHermitian (x, i)) (x, j)
    simpa [Matrix.conjTranspose_apply] using hh
  · intro v
    rw [finsupp_quad_eq_dotProduct]
    let w : ↥Ω × Fin 2 → ℂ := fun p => if p.1 = x then v p.2 else 0
    have hEq : star (⇑v) ⬝ᵥ (Matrix.of fun i j : Fin 2 => Γ (x, i) (x, j)) *ᵥ (⇑v) =
        star w ⬝ᵥ Γ *ᵥ w := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Fintype.sum_prod_type]
      symm
      rw [Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        · simp [w]
        · rw [Finset.sum_eq_single x]
          · refine Finset.sum_congr rfl fun j _ => by simp [w]
          · intro y _ hyx
            simp [w, hyx]
          · intro h; exact absurd (Finset.mem_univ x) h
      · intro y _ hyx
        simp [w, hyx]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [hEq]
    have h := hΓ.2 (Finsupp.equivFunOnFinite.symm w)
    rw [finsupp_quad_eq_dotProduct] at h
    exact h

private lemma one_sub_Msite_factor (d : Dim) (Ω : Finset (Fin d.toNat → ℤ))
    (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ) (hχ : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    (z : Fin d.toNat → ℤ) :
    let Psite : Matrix (Fin 2) (Fin 2) ℂ := if z ∈ Ω then rankOneProj (χ z) else 0
    let Msite : Matrix (Fin 2) (Fin 2) ℂ := if d = .d3 then Psite else HubbardPlane.signN Psite
    ∃ (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ), 0 ≤ c ∧ (1 : Matrix (Fin 2) (Fin 2) ℂ) - Msite = (c : ℂ) • (Aᴴ * A) := by
  intro Psite Msite
  by_cases hz : z ∈ Ω
  · have hPh : (rankOneProj (χ z))ᴴ = rankOneProj (χ z) := rankOneProj_conjTranspose (χ z)
    have hPp : rankOneProj (χ z) * rankOneProj (χ z) = rankOneProj (χ z) :=
      rankOneProj_mul_self (χ z) (hχ z hz)
    have htr : (rankOneProj (χ z)).trace = 1 := rankOneProj_trace (χ z) (hχ z hz)
    have h1P : (1 - rankOneProj (χ z))ᴴ * (1 - rankOneProj (χ z)) = 1 - rankOneProj (χ z) := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPp]
      abel
    by_cases hd : d = .d3
    · refine ⟨1, 1 - rankOneProj (χ z), zero_le_one, ?_⟩
      simp only [Msite, Psite, hz, hd, ↓reduceIte, Complex.ofReal_one, one_smul, h1P]
    · refine ⟨2, 1 - rankOneProj (χ z), by norm_num, ?_⟩
      simp only [Msite, Psite, hz, hd, ↓reduceIte, HubbardPlane.signN, htr, one_smul, h1P]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_ofNat]
      ring
  · refine ⟨1, 1, zero_le_one, ?_⟩
    have hM0 : Msite = 0 := by
      simp [Msite, Psite, hz, signN_zero]
    simp [hM0]

/-- **Excess energy decomposition (Lemma 2.1(iii)):**
`𝒳(Γ) = Tr(e_+ Γ) + Tr(e_- (P - Γ)) - θ 𝒲(Γ)` and `0 ≤ 𝒲(Γ)`. -/
theorem excessX_eq_pos_neg_sub_turnW (d : Dim) (n₀ s₀ : ℕ) (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (μ : ℝ)
    (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) (hΓ : IsAdmissibleGamma Ω χ Γ) :
    excessX d n₀ s₀ μ Ω χ Γ =
      momTrace (posPartE d n₀ s₀ μ) Ω Γ +
        momTrace (negPartE d n₀ s₀ μ) Ω (projMat Ω χ - Γ) -
        thetaVal d * turnW d n₀ s₀ Ω χ Γ ∧
    0 ≤ turnW d n₀ s₀ Ω χ Γ := by
  have _ := hn
  have _ := hs
  constructor
  · have hw_cont : Continuous (multiW d n₀ s₀) := multiW_continuous d n₀ s₀
    have hw_int : Integrable (multiW d n₀ s₀) := integrable_of_continuous_torMom hw_cont
    have hpos_int : Integrable (posPartE d n₀ s₀ μ) :=
      integrable_of_continuous_torMom (continuous_const.max (hw_cont.sub continuous_const))
    have hneg_int : Integrable (negPartE d n₀ s₀ μ) :=
      integrable_of_continuous_torMom (continuous_const.max (continuous_const.sub hw_cont))
    have hconst_int : Integrable (fun _ : TorMom d.toNat => μ) :=
      integrable_of_continuous_torMom continuous_const
    have hpt : (fun p => posPartE d n₀ s₀ μ p - negPartE d n₀ s₀ μ p) =
        fun p => multiW d n₀ s₀ p - μ := by
      funext p
      unfold posPartE negPartE
      rcases le_total (multiW d n₀ s₀ p) μ with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; linarith
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; linarith
    have h1 : momTrace (negPartE d n₀ s₀ μ) Ω (projMat Ω χ - Γ) =
        (Ω.card : ℝ) * (∫ p : TorMom d.toNat, negPartE d n₀ s₀ μ p) -
          momTrace (negPartE d n₀ s₀ μ) Ω Γ := by
      rw [momTrace_sub_mat hneg_int, momTrace_projMat _ Ω χ hχ]
    have h2 : momTrace (posPartE d n₀ s₀ μ) Ω Γ - momTrace (negPartE d n₀ s₀ μ) Ω Γ =
        momTrace (multiW d n₀ s₀) Ω Γ - μ * Γ.trace.re := by
      rw [← momTrace_sub_fn hpos_int hneg_int, hpt, momTrace_sub_fn hw_int hconst_int]
      have hμtr : momTrace (fun _ : TorMom d.toNat => μ) Ω Γ = μ * Γ.trace.re := by
        have hEq : (fun _ : TorMom d.toNat => μ) = fun _ => μ * (1 : ℝ) := by
          funext _; ring
        rw [hEq, momTrace_const_mul_fn, momTrace_one]
      rw [hμtr]
    unfold excessX formQ
    linarith
  · unfold turnW scaleAvg
    have hcoeff : 0 ≤ (if d = .d3 then (1 / 2 : ℝ) else 1 / 4) := by split_ifs <;> norm_num
    refine mul_nonneg hcoeff (Finset.sum_nonneg fun a _ => ?_)
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => ?_)
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
    set Msite : (Fin d.toNat → ℤ) → Matrix (Fin 2) (Fin 2) ℂ := fun z =>
      if d = .d3 then (if z ∈ Ω then rankOneProj (χ z) else 0)
      else HubbardPlane.signN (if z ∈ Ω then rankOneProj (χ z) else 0)
    set B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => Γ (x, i) (x, j)
    have hB : B.PosSemidef := diagBlock_posSemidef hΓ.1 x
    have hterm : ∀ z : Fin d.toNat → ℤ, 0 ≤ (((1 : Matrix (Fin 2) (Fin 2) ℂ) - Msite z) * B).trace.re := by
      intro z
      obtain ⟨c, A, hc, hfac⟩ := one_sub_Msite_factor d Ω χ hχ z
      rw [hfac, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      exact mul_nonneg hc (trace_re_conjTranspose_mul_self_mul_nonneg hB)
    have hsplit : (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Msite (x.1 + Pi.single a (s : ℤ)) - Msite (x.1 - Pi.single a (s : ℤ)) =
        (1 - Msite (x.1 + Pi.single a (s : ℤ))) + (1 - Msite (x.1 - Pi.single a (s : ℤ))) := by
      rw [two_smul]; abel
    rw [hsplit, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    exact add_nonneg (hterm _) (hterm _)

/-! ### Helpers for Part (iv): Monotonicity of `momTrace`, operator bounds, and `τ`-optimization -/

private lemma momKernel_nonneg_of_posSemidef {d : ℕ} {Ω : Finset (Fin d → ℤ)}
    {A : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ} (hA : A.PosSemidef) (p : TorMom d) :
    0 ≤ (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
      (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * A (x, i) (y, i)).re := by
  have hsum :
      (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * A (x, i) (y, i)) =
      ∑ i : Fin 2,
        let v : ↥Ω × Fin 2 → ℂ := fun q => if q.2 = i then (UnitAddTorus.mFourier q.1 p : ℂ) else 0
        star v ⬝ᵥ A *ᵥ v := by
    have hswap :
        (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * A (x, i) (y, i)) =
        ∑ i : Fin 2, ∑ x : ↥Ω, ∑ y : ↥Ω,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * A (x, i) (y, i) := by
      calc _ = ∑ x : ↥Ω, ∑ i : Fin 2, ∑ y : ↥Ω,
              (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * A (x, i) (y, i) :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
    symm
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        have hmf : (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) =
            star (UnitAddTorus.mFourier x.1 p : ℂ) * (UnitAddTorus.mFourier y.1 p : ℂ) := by
          have h1 : UnitAddTorus.mFourier (y.1 - x.1) p =
              UnitAddTorus.mFourier (-x.1) p * UnitAddTorus.mFourier y.1 p := by
            rw [sub_eq_neg_add, UnitAddTorus.mFourier_add]
          rw [h1, UnitAddTorus.mFourier_neg]
          rfl
        rw [hmf]
        ring
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsum, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => posSemidef_re_quad_nonneg hA _

private lemma momTrace_nonneg {d : ℕ} {f : TorMom d → ℝ} (hf : ∀ p, 0 ≤ f p)
    {Ω : Finset (Fin d → ℤ)} {A : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ} (hA : A.PosSemidef) :
    0 ≤ momTrace f Ω A :=
  integral_nonneg fun p => mul_nonneg (hf p) (momKernel_nonneg_of_posSemidef hA p)

private lemma momTrace_mono_fn {d : ℕ} {f g : TorMom d → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hfg : ∀ p, f p ≤ g p)
    {Ω : Finset (Fin d → ℤ)} {A : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ} (hA : A.PosSemidef) :
    momTrace f Ω A ≤ momTrace g Ω A :=
  integral_mono (integrable_mul_momKernel hf Ω A) (integrable_mul_momKernel hg Ω A)
    fun p => mul_le_mul_of_nonneg_right (hfg p) (momKernel_nonneg_of_posSemidef hA p)

private lemma momTrace_mono_mat {d : ℕ} {f : TorMom d → ℝ}
    (hf : Integrable f) (hf0 : ∀ p, 0 ≤ f p)
    {Ω : Finset (Fin d → ℤ)} {A B : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ}
    (hAB : (B - A).PosSemidef) :
    momTrace f Ω A ≤ momTrace f Ω B := by
  have h := momTrace_nonneg hf0 hAB
  rw [momTrace_sub_mat hf] at h
  linarith

private lemma projMat_isHermitian {d : ℕ} (Ω : Finset (Fin d → ℤ))
    (χ : (Fin d → ℤ) → Fin 2 → ℂ) :
    (projMat Ω χ)ᴴ = projMat Ω χ := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [Matrix.conjTranspose_apply, projMat, Matrix.of_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [rankOneProj, mul_comm]
  · have hyx : y ≠ x := Ne.symm hxy
    simp [hxy, hyx]

private lemma projMat_mul_self {d : ℕ} (Ω : Finset (Fin d → ℤ))
    (χ : (Fin d → ℤ) → Fin 2 → ℂ) (hχ : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) :
    projMat Ω χ * projMat Ω χ = projMat Ω χ := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [Matrix.mul_apply, projMat, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      have h := congrFun (congrFun (rankOneProj_mul_self (χ x.1) (hχ x.1 x.2)) i) j
      simpa [Matrix.mul_apply] using h
    · simp [hxy]
  · intro z _ hzx
    have hxz : x ≠ z := hzx.symm
    simp [hxz]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma admissible_sq_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Γ : Matrix ι ι ℂ} (hPh : Pᴴ = P) (hPp : P * P = P)
    (hΓ0 : Γ.PosSemidef) (hΓP : (P - Γ).PosSemidef) :
    (Γ - Γ * Γ).PosSemidef ∧
    ((P - Γ) - (P - Γ) * (P - Γ)).PosSemidef ∧
    ((P - Γ) - (Γ - Γ * Γ)).PosSemidef ∧
    (Γ - (Γ - Γ * Γ)).PosSemidef := by
  let hΓ := hΓ0.isHermitian
  obtain ⟨_, hRh, hRmul, hdecomp⟩ := spectral_rankOne_decomp hΓ
  obtain ⟨hnonneg, hfix, hle1⟩ := admissible_eig_props hPh hPp hΓ0 hΓP
  let R : ι → Matrix ι ι ℂ := fun k =>
    Matrix.of fun a b => (hΓ.eigenvectorBasis k).ofLp a * star ((hΓ.eigenvectorBasis k).ofLp b)
  have hPΓ : P * Γ = Γ := by
    rw [hdecomp, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul]
    by_cases hk : 0 < hΓ.eigenvalues k
    · congr 1
      ext a b
      simp only [Matrix.mul_apply, Matrix.of_apply]
      have h1 := congrFun (hfix k hk) a
      simp only [Matrix.mulVec, dotProduct] at h1
      calc ∑ c : ι, P a c * ((hΓ.eigenvectorBasis k).ofLp c *
              star ((hΓ.eigenvectorBasis k).ofLp b))
          = (∑ c : ι, P a c * (hΓ.eigenvectorBasis k).ofLp c) *
              star ((hΓ.eigenvectorBasis k).ofLp b) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun c _ => by ring
        _ = (hΓ.eigenvectorBasis k).ofLp a * star ((hΓ.eigenvectorBasis k).ofLp b) := by rw [h1]
    · have h0 : hΓ.eigenvalues k = 0 := le_antisymm (not_lt.mp hk) (hnonneg k)
      simp [h0]
  have hΓP_mul : Γ * P = Γ := by
    have h1 := congrArg Matrix.conjTranspose hPΓ
    rw [Matrix.conjTranspose_mul, hPh, hΓ.eq] at h1
    exact h1
  have hΓsq : Γ * Γ = ∑ k : ι, ((hΓ.eigenvalues k ^ 2 : ℝ) : ℂ) • R k := by
    conv_lhs => rw [hdecomp]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_sum]
    calc (hΓ.eigenvalues k : ℂ) • ∑ l : ι, R k * ((hΓ.eigenvalues l : ℂ) • R l)
        = ∑ l : ι, if l = k then ((hΓ.eigenvalues k ^ 2 : ℝ) : ℂ) • R k else 0 := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Matrix.mul_smul, hRmul k l]
            by_cases hlk : l = k
            · subst hlk
              rw [ite_eq_left rfl, ite_eq_left rfl, smul_smul, ← Complex.ofReal_mul, ← pow_two]
            · have hkl : k ≠ l := Ne.symm hlk
              rw [ite_eq_right hkl, ite_eq_right hlk, smul_zero, smul_zero]
      _ = ((hΓ.eigenvalues k ^ 2 : ℝ) : ℂ) • R k := by simp
  have hΓsub_sq : Γ - Γ * Γ =
      ∑ k : ι, ((hΓ.eigenvalues k * (1 - hΓ.eigenvalues k) : ℝ) : ℂ) • R k := by
    rw [hΓsq]
    conv_lhs => arg 1; rw [hdecomp]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_smul]
    congr 1
    push_cast
    ring
  have hpos1 : (Γ - Γ * Γ).PosSemidef := by
    rw [hΓsub_sq]
    refine Matrix.posSemidef_sum Finset.univ fun k _ => ?_
    have hcoeff : 0 ≤ hΓ.eigenvalues k * (1 - hΓ.eigenvalues k) :=
      mul_nonneg (hnonneg k) (sub_nonneg.mpr (hle1 k))
    have hRpos : (R k).PosSemidef := by
      have h1 : R k = (R k)ᴴ * R k := by rw [hRh k, hRmul k k, ite_eq_left rfl]
      rw [h1]
      exact Matrix.posSemidef_conjTranspose_mul_self (R k)
    exact hRpos.smul (Complex.zero_le_real.mpr hcoeff)
  have hid : (P - Γ) * (P - Γ) = (P - Γ) - (Γ - Γ * Γ) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPp, hPΓ, hΓP_mul]
  have hpos2 : ((P - Γ) - (P - Γ) * (P - Γ)).PosSemidef := by
    have hEq : (P - Γ) - (P - Γ) * (P - Γ) = Γ - Γ * Γ := by rw [hid]; abel
    rw [hEq]
    exact hpos1
  have hpos3 : ((P - Γ) - (Γ - Γ * Γ)).PosSemidef := by
    rw [← hid]
    have hEq : (P - Γ) * (P - Γ) = (P - Γ)ᴴ * (P - Γ) := by
      rw [Matrix.conjTranspose_sub, hPh, hΓ.eq]
    rw [hEq]
    exact Matrix.posSemidef_conjTranspose_mul_self (P - Γ)
  have hpos4 : (Γ - (Γ - Γ * Γ)).PosSemidef := by
    have hEq : Γ - (Γ - Γ * Γ) = Γᴴ * Γ := by rw [hΓ.eq]; abel
    rw [hEq]
    exact Matrix.posSemidef_conjTranspose_mul_self Γ
  exact ⟨hpos1, hpos2, hpos3, hpos4⟩

private lemma integrable_indicator_of_measurable {d : ℕ} {p : TorMom d → Prop}
    [DecidablePred p] (hp : MeasurableSet {t : TorMom d | p t}) :
    Integrable (fun t : TorMom d => if p t then (1 : ℝ) else 0) := by
  have hm : Measurable (fun t : TorMom d => if p t then (1 : ℝ) else 0) :=
    Measurable.ite hp measurable_const measurable_const
  refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  split_ifs <;> norm_num

private lemma optimize_tau {C_sh C_2 M Y A : ℝ}
    (hCsh : 0 < C_sh) (_hC2 : 0 < C_2) (hM : 0 ≤ M) (hY : 0 ≤ Y)
    (hA : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → A ≤ C_sh * τ * M + C_2 * τ⁻¹ * Y) :
    A ≤ 2 * max C_sh C_2 * M ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) + 2 * max C_sh C_2 * Y := by
  set K := max C_sh C_2
  have hK : 0 < K := lt_of_lt_of_le hCsh (le_max_left _ _)
  have hAK : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → A ≤ K * (τ * M + τ⁻¹ * Y) := by
    intro τ hτ0 hτ1
    have h1 := hA τ hτ0 hτ1
    have h2 : C_sh * τ * M ≤ K * (τ * M) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hτ0.le hM)
    have h3 : C_2 * τ⁻¹ * Y ≤ K * (τ⁻¹ * Y) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (inv_nonneg.mpr hτ0.le) hY)
    linarith
  have hterm1_nonneg : 0 ≤ 2 * K * M ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK.le) (Real.rpow_nonneg hM _))
      (Real.rpow_nonneg hY _)
  have hterm2_nonneg : 0 ≤ 2 * K * Y := mul_nonneg (mul_nonneg (by norm_num) hK.le) hY
  rcases hM.eq_or_lt with rfl | hMpos
  · have h1 := hAK 1 zero_lt_one le_rfl
    simp only [mul_zero, inv_one, one_mul, zero_add] at h1
    linarith
  · rcases hY.eq_or_lt with rfl | hYpos
    · by_contra hgt
      push Not at hgt
      have hApos : 0 < A := by linarith
      set τ := min 1 (A / (2 * K * M))
      have hτ0 : 0 < τ := lt_min zero_lt_one (div_pos hApos (by positivity))
      have hτ1 : τ ≤ 1 := min_le_left _ _
      have h1 := hAK τ hτ0 hτ1
      have hτle : τ ≤ A / (2 * K * M) := min_le_right _ _
      have hKM : 0 < K * M := mul_pos hK hMpos
      have h2 : K * (τ * M + τ⁻¹ * 0) ≤ A / 2 := by
        rw [mul_zero, add_zero]
        calc K * (τ * M) = (K * M) * τ := by ring
          _ ≤ (K * M) * (A / (2 * K * M)) := mul_le_mul_of_nonneg_left hτle hKM.le
          _ = A / 2 := by field_simp
      linarith
    · by_cases hYM : Y ≤ M
      · set τ := (Y / M) ^ (1 / 2 : ℝ)
        have hτ0 : 0 < τ := Real.rpow_pos_of_pos (div_pos hYpos hMpos) _
        have hτ1 : τ ≤ 1 := by
          exact Real.rpow_le_one (div_nonneg hYpos.le hMpos.le)
            ((div_le_one hMpos).mpr hYM) (by norm_num)
        have h1 := hAK τ hτ0 hτ1
        have hτ_eq : τ = Y ^ (1 / 2 : ℝ) / M ^ (1 / 2 : ℝ) :=
          Real.div_rpow hYpos.le hMpos.le _
        have hM_sq : M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) = M := by
          rw [← Real.rpow_add hMpos]; norm_num
        have hY_sq : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
          rw [← Real.rpow_add hYpos]; norm_num
        have hM_ne : M ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hMpos _).ne'
        have hY_ne : Y ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hYpos _).ne'
        have hsimp : τ * M + τ⁻¹ * Y = 2 * M ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) := by
          rw [hτ_eq, inv_div]
          have hA1 : Y ^ (1 / 2 : ℝ) / M ^ (1 / 2 : ℝ) * M = M ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) := by
            calc Y ^ (1 / 2 : ℝ) / M ^ (1 / 2 : ℝ) * M
                = Y ^ (1 / 2 : ℝ) / M ^ (1 / 2 : ℝ) * (M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ)) := by
                    rw [hM_sq]
              _ = M ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) := by field_simp
          have hA2 : M ^ (1 / 2 : ℝ) / Y ^ (1 / 2 : ℝ) * Y = M ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) := by
            calc M ^ (1 / 2 : ℝ) / Y ^ (1 / 2 : ℝ) * Y
                = M ^ (1 / 2 : ℝ) / Y ^ (1 / 2 : ℝ) * (Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) := by
                    rw [hY_sq]
              _ = M ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) := by field_simp
          rw [hA1, hA2]
          ring
        rw [hsimp] at h1
        linarith
      · have hMY : M ≤ Y := le_of_not_ge hYM
        have h1 := hAK 1 zero_lt_one le_rfl
        simp only [one_mul, inv_one] at h1
        have h2 : K * (M + Y) ≤ 2 * K * Y := by nlinarith
        linarith

/-- **Lemma 2.1(iv):** Given the Fermi-shell measure bounds
`vol {0 ≤ e < τ μ} ≤ C_sh τ μ^{d/2}` and `vol {-τ μ < e < 0} ≤ C_sh τ μ^{d/2}` for `0 < τ ≤ 1`,
and given (2.3) `Tr(e_+ Γ) + Tr(e_- (P - Γ)) ≤ C_2 𝒳(Γ)`, prove equations (2.4) and (2.5)! -/
theorem lemma_2_1_part_iv (d : Dim) (n₀ s₀ : ℕ) {μ C_sh C_2 : ℝ}
    (hμ : 0 < μ) (hCsh : 0 < C_sh) (hC2 : 0 < C_2)
    (hshell_pos : ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      ∫ p : TorMom d.toNat, (if 0 ≤ multiW d n₀ s₀ p - μ ∧ multiW d n₀ s₀ p - μ < τ * μ then (1 : ℝ) else 0) ≤
        C_sh * τ * μ ^ (d.toReal / 2))
    (hshell_neg : ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      ∫ p : TorMom d.toNat, (if 0 < μ - multiW d n₀ s₀ p ∧ μ - multiW d n₀ s₀ p < τ * μ then (1 : ℝ) else 0) ≤
        C_sh * τ * μ ^ (d.toReal / 2))
    (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) (hΓ : IsAdmissibleGamma Ω χ Γ)
    (hX0 : 0 ≤ excessX d n₀ s₀ μ Ω χ Γ)
    (hsea : momTrace (posPartE d n₀ s₀ μ) Ω Γ + momTrace (negPartE d n₀ s₀ μ) Ω (projMat Ω χ - Γ) ≤
      C_2 * excessX d n₀ s₀ μ Ω χ Γ) :
    let X := excessX d n₀ s₀ μ Ω χ Γ
    let C := 4 * max C_sh C_2
    let B := C * (μ ^ (d.toReal / 2) * (Ω.card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X) ^ (1 / 2 : ℝ) +
      C * (μ⁻¹ * X)
    hsDistSq d n₀ s₀ μ Ω χ Γ ≤ B ∧
    0 ≤ fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ω Γ ∧
    fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ω Γ ≤ 3 * B ∧
    momTrace (fun p => 1 - fermiInd d n₀ s₀ μ p) Ω Γ ≤ 3 * B ∧
    impurityTrace Γ ≤ 3 * B := by
  intro X C B
  set P := projMat Ω χ
  have hPh : Pᴴ = P := projMat_isHermitian Ω χ
  have hPp : P * P = P := projMat_mul_self Ω χ hχ
  have hw_cont : Continuous (multiW d n₀ s₀) := multiW_continuous d n₀ s₀
  have hw_meas : Measurable (multiW d n₀ s₀) := hw_cont.measurable
  have hpos_int : Integrable (posPartE d n₀ s₀ μ) :=
    integrable_of_continuous_torMom (continuous_const.max (hw_cont.sub continuous_const))
  have hneg_int : Integrable (negPartE d n₀ s₀ μ) :=
    integrable_of_continuous_torMom (continuous_const.max (continuous_const.sub hw_cont))
  have hF_int : Integrable (fermiInd d n₀ s₀ μ) := by
    unfold fermiInd
    exact integrable_indicator_of_measurable (measurableSet_lt hw_meas measurable_const)
  have h1F_int : Integrable (fun p => 1 - fermiInd d n₀ s₀ μ p) :=
    (integrable_const (1 : ℝ)).sub hF_int
  have hF_nonneg : ∀ p, 0 ≤ fermiInd d n₀ s₀ μ p := fun p => by
    unfold fermiInd; split_ifs <;> norm_num
  have h1F_nonneg : ∀ p, 0 ≤ 1 - fermiInd d n₀ s₀ μ p := fun p => by
    unfold fermiInd; split_ifs <;> norm_num
  have hpos_nonneg : 0 ≤ momTrace (posPartE d n₀ s₀ μ) Ω Γ :=
    momTrace_nonneg (fun p => le_max_left _ _) hΓ.1
  have hneg_nonneg : 0 ≤ momTrace (negPartE d n₀ s₀ μ) Ω (P - Γ) :=
    momTrace_nonneg (fun p => le_max_left _ _) hΓ.2
  have hpos_le : momTrace (posPartE d n₀ s₀ μ) Ω Γ ≤ C_2 * X := by linarith
  have hneg_le : momTrace (negPartE d n₀ s₀ μ) Ω (P - Γ) ≤ C_2 * X := by linarith
  -- Bound `momTrace (1 - F) Ω Γ` for any `τ ∈ (0, 1]`
  have h1F_tau : ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      momTrace (fun p => 1 - fermiInd d n₀ s₀ μ p) Ω Γ ≤
        C_sh * τ * (μ ^ (d.toReal / 2) * (Ω.card : ℝ)) + C_2 * τ⁻¹ * (μ⁻¹ * X) := by
    intro τ hτ0 hτ1
    let ind : TorMom d.toNat → ℝ := fun p =>
      if 0 ≤ multiW d n₀ s₀ p - μ ∧ multiW d n₀ s₀ p - μ < τ * μ then 1 else 0
    have hind_int : Integrable ind := by
      refine integrable_indicator_of_measurable ?_
      exact (measurableSet_le measurable_const (hw_meas.sub measurable_const)).inter
        (measurableSet_lt (hw_meas.sub measurable_const) measurable_const)
    have hind_nonneg : ∀ p, 0 ≤ ind p := fun p => by dsimp only [ind]; split_ifs <;> norm_num
    have hpt : ∀ p, 1 - fermiInd d n₀ s₀ μ p ≤ ind p + (τ * μ)⁻¹ * posPartE d n₀ s₀ μ p := by
      intro p
      have hτμ : 0 < τ * μ := mul_pos hτ0 hμ
      unfold fermiInd posPartE
      dsimp only [ind]
      by_cases hlt : multiW d n₀ s₀ p < μ
      · rw [ite_eq_left hlt, sub_self]
        have h1 : 0 ≤ (if 0 ≤ multiW d n₀ s₀ p - μ ∧ multiW d n₀ s₀ p - μ < τ * μ then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        exact add_nonneg h1 (mul_nonneg (inv_nonneg.mpr hτμ.le) (le_max_left _ _))
      · rw [ite_eq_right hlt, sub_zero]
        have hge : 0 ≤ multiW d n₀ s₀ p - μ := by linarith
        by_cases hsh : multiW d n₀ s₀ p - μ < τ * μ
        · rw [ite_eq_left ⟨hge, hsh⟩]
          linarith [mul_nonneg (inv_nonneg.mpr hτμ.le) (le_max_left (0 : ℝ) (multiW d n₀ s₀ p - μ))]
        · rw [ite_eq_right (fun h => hsh h.2), zero_add]
          have hge2 : τ * μ ≤ multiW d n₀ s₀ p - μ := not_lt.mp hsh
          rw [max_eq_right hge]
          calc (1 : ℝ) = (τ * μ)⁻¹ * (τ * μ) := (inv_mul_cancel₀ hτμ.ne').symm
            _ ≤ (τ * μ)⁻¹ * (multiW d n₀ s₀ p - μ) :=
                mul_le_mul_of_nonneg_left hge2 (inv_nonneg.mpr hτμ.le)
    calc momTrace (fun p => 1 - fermiInd d n₀ s₀ μ p) Ω Γ
        ≤ momTrace (fun p => ind p + (τ * μ)⁻¹ * posPartE d n₀ s₀ μ p) Ω Γ :=
            momTrace_mono_fn h1F_int (hind_int.add (hpos_int.const_mul _)) hpt hΓ.1
      _ = momTrace ind Ω Γ + (τ * μ)⁻¹ * momTrace (posPartE d n₀ s₀ μ) Ω Γ := by
            rw [momTrace_add_fn hind_int (hpos_int.const_mul _), momTrace_const_mul_fn]
      _ ≤ momTrace ind Ω P + (τ * μ)⁻¹ * (C_2 * X) := by
            have h1 := momTrace_mono_mat hind_int hind_nonneg hΓ.2
            have h2 := mul_le_mul_of_nonneg_left hpos_le (inv_nonneg.mpr (mul_pos hτ0 hμ).le)
            linarith
      _ = (Ω.card : ℝ) * (∫ p : TorMom d.toNat, ind p) + (τ * μ)⁻¹ * (C_2 * X) := by
            rw [momTrace_projMat ind Ω χ hχ]
      _ ≤ (Ω.card : ℝ) * (C_sh * τ * μ ^ (d.toReal / 2)) + (τ * μ)⁻¹ * (C_2 * X) := by
            have h1 := mul_le_mul_of_nonneg_left (hshell_pos τ hτ0 hτ1) (Nat.cast_nonneg Ω.card)
            linarith
      _ = C_sh * τ * (μ ^ (d.toReal / 2) * (Ω.card : ℝ)) + C_2 * τ⁻¹ * (μ⁻¹ * X) := by
            rw [mul_inv]; ring
  -- Bound `momTrace F Ω (P - Γ)` for any `τ ∈ (0, 1]`
  have hF_tau : ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      momTrace (fermiInd d n₀ s₀ μ) Ω (P - Γ) ≤
        C_sh * τ * (μ ^ (d.toReal / 2) * (Ω.card : ℝ)) + C_2 * τ⁻¹ * (μ⁻¹ * X) := by
    intro τ hτ0 hτ1
    let ind : TorMom d.toNat → ℝ := fun p =>
      if 0 < μ - multiW d n₀ s₀ p ∧ μ - multiW d n₀ s₀ p < τ * μ then 1 else 0
    have hind_int : Integrable ind := by
      refine integrable_indicator_of_measurable ?_
      exact (measurableSet_lt measurable_const (measurable_const.sub hw_meas)).inter
        (measurableSet_lt (measurable_const.sub hw_meas) measurable_const)
    have hind_nonneg : ∀ p, 0 ≤ ind p := fun p => by dsimp only [ind]; split_ifs <;> norm_num
    have hpt : ∀ p, fermiInd d n₀ s₀ μ p ≤ ind p + (τ * μ)⁻¹ * negPartE d n₀ s₀ μ p := by
      intro p
      have hτμ : 0 < τ * μ := mul_pos hτ0 hμ
      unfold fermiInd negPartE
      dsimp only [ind]
      by_cases hlt : multiW d n₀ s₀ p < μ
      · rw [ite_eq_left hlt]
        have hpos' : 0 < μ - multiW d n₀ s₀ p := by linarith
        by_cases hsh : μ - multiW d n₀ s₀ p < τ * μ
        · rw [ite_eq_left ⟨hpos', hsh⟩]
          linarith [mul_nonneg (inv_nonneg.mpr hτμ.le) (le_max_left (0 : ℝ) (μ - multiW d n₀ s₀ p))]
        · rw [ite_eq_right (fun h => hsh h.2), zero_add]
          have hge2 : τ * μ ≤ μ - multiW d n₀ s₀ p := not_lt.mp hsh
          rw [max_eq_right hpos'.le]
          calc (1 : ℝ) = (τ * μ)⁻¹ * (τ * μ) := (inv_mul_cancel₀ hτμ.ne').symm
            _ ≤ (τ * μ)⁻¹ * (μ - multiW d n₀ s₀ p) :=
                mul_le_mul_of_nonneg_left hge2 (inv_nonneg.mpr hτμ.le)
      · rw [ite_eq_right hlt]
        have h1 : 0 ≤ (if 0 < μ - multiW d n₀ s₀ p ∧ μ - multiW d n₀ s₀ p < τ * μ then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        exact add_nonneg h1 (mul_nonneg (inv_nonneg.mpr hτμ.le) (le_max_left _ _))
    have hPsub : (P - (P - Γ)).PosSemidef := by
      simpa using hΓ.1
    calc momTrace (fermiInd d n₀ s₀ μ) Ω (P - Γ)
        ≤ momTrace (fun p => ind p + (τ * μ)⁻¹ * negPartE d n₀ s₀ μ p) Ω (P - Γ) :=
            momTrace_mono_fn hF_int (hind_int.add (hneg_int.const_mul _)) hpt hΓ.2
      _ = momTrace ind Ω (P - Γ) + (τ * μ)⁻¹ * momTrace (negPartE d n₀ s₀ μ) Ω (P - Γ) := by
            rw [momTrace_add_fn hind_int (hneg_int.const_mul _), momTrace_const_mul_fn]
      _ ≤ momTrace ind Ω P + (τ * μ)⁻¹ * (C_2 * X) := by
            have h1 := momTrace_mono_mat hind_int hind_nonneg hPsub
            have h2 := mul_le_mul_of_nonneg_left hneg_le (inv_nonneg.mpr (mul_pos hτ0 hμ).le)
            linarith
      _ = (Ω.card : ℝ) * (∫ p : TorMom d.toNat, ind p) + (τ * μ)⁻¹ * (C_2 * X) := by
            rw [momTrace_projMat ind Ω χ hχ]
      _ ≤ (Ω.card : ℝ) * (C_sh * τ * μ ^ (d.toReal / 2)) + (τ * μ)⁻¹ * (C_2 * X) := by
            have h1 := mul_le_mul_of_nonneg_left (hshell_neg τ hτ0 hτ1) (Nat.cast_nonneg Ω.card)
            linarith
      _ = C_sh * τ * (μ ^ (d.toReal / 2) * (Ω.card : ℝ)) + C_2 * τ⁻¹ * (μ⁻¹ * X) := by
            rw [mul_inv]; ring
  -- Optimize over `τ ∈ (0, 1]`
  have hM0 : 0 ≤ μ ^ (d.toReal / 2) * (Ω.card : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hμ.le _) (Nat.cast_nonneg _)
  have hY0 : 0 ≤ μ⁻¹ * X := mul_nonneg (inv_nonneg.mpr hμ.le) hX0
  have hhalfB : 2 * max C_sh C_2 * (μ ^ (d.toReal / 2) * (Ω.card : ℝ)) ^ (1 / 2 : ℝ) *
      (μ⁻¹ * X) ^ (1 / 2 : ℝ) + 2 * max C_sh C_2 * (μ⁻¹ * X) = B / 2 := by
    dsimp only [B, C]; ring
  have h1F_le : momTrace (fun p => 1 - fermiInd d n₀ s₀ μ p) Ω Γ ≤ B / 2 := by
    rw [← hhalfB]
    exact optimize_tau hCsh hC2 hM0 hY0 h1F_tau
  have hF_le : momTrace (fermiInd d n₀ s₀ μ) Ω (P - Γ) ≤ B / 2 := by
    rw [← hhalfB]
    exact optimize_tau hCsh hC2 hM0 hY0 hF_tau
  have hF_eq : fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ω Γ =
      momTrace (fermiInd d n₀ s₀ μ) Ω (P - Γ) := by
    rw [momTrace_sub_mat hF_int, momTrace_projMat _ Ω χ hχ]
    unfold fermiRho
    ring
  have hF_nonneg_tr : 0 ≤ momTrace (fermiInd d n₀ s₀ μ) Ω (P - Γ) :=
    momTrace_nonneg hF_nonneg hΓ.2
  have hB0 : 0 ≤ B := by linarith
  -- Operator inequalities for `hsDistSq` and `impurityTrace`
  obtain ⟨hsq1, hsq2, hsq3, hsq4⟩ := admissible_sq_bounds hPh hPp hΓ.1 hΓ.2
  have hhs : hsDistSq d n₀ s₀ μ Ω χ Γ ≤ B := by
    unfold hsDistSq
    have h1 := momTrace_mono_mat h1F_int h1F_nonneg hsq1
    have h2 := momTrace_mono_mat hF_int hF_nonneg hsq2
    linarith
  have himp : impurityTrace Γ ≤ B := by
    unfold impurityTrace
    rw [← momTrace_one Ω (Γ - Γ * Γ)]
    have hones : (fun _ : TorMom d.toNat => (1 : ℝ)) =
        fun p => fermiInd d n₀ s₀ μ p + (1 - fermiInd d n₀ s₀ μ p) := by
      funext p; ring
    rw [hones, momTrace_add_fn hF_int h1F_int]
    have h1 := momTrace_mono_mat hF_int hF_nonneg hsq3
    have h2 := momTrace_mono_mat h1F_int h1F_nonneg hsq4
    linarith
  refine ⟨hhs, ?_, ?_, ?_, ?_⟩
  · rw [hF_eq]; exact hF_nonneg_tr
  · rw [hF_eq]; linarith
  · linarith
  · linarith

/-- Nonnegativity of the last two traces in (2.5) for a positive contraction
dominated by the site projection. This part needs no smallness condition. -/
theorem lemma_2_1_nonnegative_traces (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ)
    (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ)
    (hχ : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) (hΓ : IsAdmissibleGamma Ω χ Γ) :
    0 ≤ momTrace (fun p => 1 - fermiInd d n₀ s₀ μ p) Ω Γ ∧ 0 ≤ impurityTrace Γ := by
  constructor
  · exact momTrace_nonneg (fun p => by unfold fermiInd; split_ifs <;> norm_num) hΓ.1
  · have hsq := (admissible_sq_bounds (projMat_isHermitian Ω χ)
      (projMat_mul_self Ω χ hχ) hΓ.1 hΓ.2).1
    unfold impurityTrace
    rw [← momTrace_one Ω (Γ - Γ * Γ)]
    exact momTrace_nonneg (fun _ => zero_le_one) hsq

end HubbardFerro.Excess
