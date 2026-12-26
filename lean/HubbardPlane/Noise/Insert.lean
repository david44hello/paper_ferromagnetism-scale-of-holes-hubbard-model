-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Noise.Lower
import all HubbardPlane.Noise.Lower
import all HubbardTexture.Angle.Frames
import all HubbardTexture.Angle.Flip
import all HubbardDoping.Spin.Wall
import all HubbardDoping.Spin.Weights
public import HubbardTexture.Angle.Flip

/-! # The lowered vectors of a cell with one more spin

Two comparisons between a cell `A` and the cell `A ∪ {s}`. If the spin at `s` has the direction `χ`, then `(2j)⁻¹ S^- b` of the larger
cell is `(2j)⁻¹ S^- b ⊗ χ_s` up to a vector of the weight `C |A|⁻²` (equation (D.1)). And `b_{χ,B} ⊗ χ_s^⊥` is the vector of the larger cell
with one more flipped site plus its lowered vector `(2j)⁻¹ S^- b`, up to the same error (equation (D.8)). -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardTexture
open MeasureTheory Classical
open scoped ComplexConjugate Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### The operators -/

private lemma lowerOp_insert {A : Finset V} {s : V} (hs : s ∉ A) (χ : Fin 2 → ℂ) :
    lowerOp (insert s A) χ = siteOp s (Matrix.vecMulVec (perp χ) (star χ)) + lowerOp A χ := by
  unfold lowerOp
  exact Finset.sum_insert hs

/-- The products of the matrices `|a⟩⟨b|`. -/
private lemma vec_mul_vec (a b c d : Fin 2 → ℂ) :
    Matrix.vecMulVec a (star b) * Matrix.vecMulVec c (star d) = ip b c • Matrix.vecMulVec a (star d) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, ip, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma ip_perp (χ : Fin 2 → ℂ) : ip χ (perp χ) = 0 := by
  simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def]
  change conj (χ 0) * -conj (χ 1) + conj (χ 1) * conj (χ 0) = 0
  ring

section Ops

variable {A : Finset V} {s : V} (hs : s ∉ A) {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) {ν k : ℕ} (hk : k + 2 * ν = A.card)

/-- The projection onto the vectors `χ_B ⊗ χ_s`. -/
private def pU (s : V) (χ : Fin 2 → ℂ) : Op V := siteOp s (Matrix.vecMulVec χ (star χ))

/-- The lowering operator of the spin at `s`. -/
private def pQ (s : V) (χ : Fin 2 → ℂ) : Op V := siteOp s (Matrix.vecMulVec (perp χ) (star χ))

include hχ in
private lemma pQ_mul_pU : pQ s χ * pU s χ = pQ s χ := by
  rw [pQ, pU, siteOp_mul, vec_mul_vec, hχ, one_smul]

include hχ in
private lemma pQ_star : pQ s χ * star (pQ s χ) = siteOp s (Matrix.vecMulVec (perp χ) (star (perp χ))) := by
  have e : star (Matrix.vecMulVec (perp χ) (star χ)) = Matrix.vecMulVec χ (star (perp χ)) := by
    ext i j
    simp [Matrix.vecMulVec_apply, Matrix.star_apply, mul_comm]
  rw [pQ, siteOp_star, siteOp_mul, e, vec_mul_vec, hχ, one_smul]

include hs hχ in
private lemma com_top (m : Matrix (Fin 2) (Fin 2) ℂ) : Commute (siteOp s m) (topProj A χ ν) :=
  com_topProj (fun a => siteOp_comm_spinA hs _ a) hχ ν

include hs hχ hk in
/-- `S^-_{A ∪ s} (T u) = S^-_A T u + T s^-`. -/
private lemma low_insert_top : lowerOp (insert s A) χ * (topProj A χ ν * pU s χ) =
    lowerOp A χ * (topProj A χ ν * pU s χ) + topProj A χ ν * pQ s χ := by
  rw [lowerOp_insert hs, add_mul, add_comm]
  congr 1
  rw [← mul_assoc, (com_top hs hχ _).eq, mul_assoc]
  congr 1
  exact pQ_mul_pU hχ

include hs hχ hk in
/-- The part of `T s^-` with the total spin `(k+1)/2`. -/
private lemma up_part : spinProj (insert s A) (k + 1) * (topProj A χ ν * pQ s χ) =
    (1 / ((k : ℂ) + 1)) • (lowerOp (insert s A) χ * (topProj A χ ν * pU s χ)) := by
  have hν : 2 * ν ≤ A.card := by omega
  have hk' : A.card - 2 * ν = k := by omega
  obtain ⟨t1, t2, t3, t4⟩ := topProj_facts A χ hχ ν hν
  have hPT : spinProj A k * topProj A χ ν = topProj A χ ν := by
    have := spinProj_mul_top A χ ν
    rwa [hk'] at this
  rw [hk'] at t4
  set T := topProj A χ ν with hT
  have hPQ := (com_spinProj_insert A (Finset.subset_insert s A) k (k + 1)).eq
  have e1 : spinProj (insert s A) (k + 1) * (T * pQ s χ) =
      (spinProj A k * spinProj (insert s A) (k + 1)) * (T * pQ s χ) := by
    rw [hPQ, mul_assoc, ← mul_assoc (spinProj A k), hPT]
  -- the scalar product of the two spins on `T s^-`
  have hdot : (2 : ℂ) • spinDot s A * (T * pQ s χ) = -((k : ℂ) / 2) • (T * pQ s χ) + lowerOp A χ * (T * pU s χ) := by
    have hc := complete χ (unit_eq χ hχ) (spinA {s}) (spinA A)
    rw [← nv_eq, ← nv_eq, ← raise_eq, ← lower_eq, ← raise_eq, ← lower_eq, ← lowerOp_eq, ← lowerOp_eq] at hc
    have r1 : raise {s} χ = siteOp s (Matrix.vecMulVec χ (star (perp χ))) := by simp [raise]
    have cT : ∀ m, siteOp s m * T = T * siteOp s m := fun m => (com_top hs hχ m).eq
    -- the first part
    have a1 : (∑ a, (nvec χ a : ℂ) • spinA {s} a) * pQ s χ = -(1 / 2 : ℂ) • pQ s χ := by
      have h1 := site_dir s hχ
      have h2 : siteOp s (Matrix.vecMulVec χ (star χ)) * pQ s χ = 0 := by
        rw [pQ, siteOp_mul, vec_mul_vec, ip_perp, zero_smul]
        have := siteOp_smul' s 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)
        simpa using this
      rw [h1, add_mul, smul_mul_assoc, one_mul] at h2
      rw [eq_neg_of_add_eq_zero_right h2, neg_smul]
    have cS : Commute (∑ a, (nvec χ a : ℂ) • spinA {s} a) (∑ a, (nvec χ a : ℂ) • spinA A a) :=
      Commute.sum_left _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
        ((spinA_commute_of_disjoint (Finset.disjoint_singleton_left.2 hs) a b).smul_left _).smul_right _
    have cST : (∑ a, (nvec χ a : ℂ) • spinA {s} a) * T = T * ∑ a, (nvec χ a : ℂ) • spinA {s} a := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, spinA_single, cT]
    have b1 : (∑ a, (nvec χ a : ℂ) • spinA {s} a) * (∑ a, (nvec χ a : ℂ) • spinA A a) * (T * pQ s χ) =
        (-((k : ℂ) / 4)) • (T * pQ s χ) := by
      rw [mul_assoc, ← mul_assoc _ T, t4, smul_mul_assoc, mul_smul_comm, ← mul_assoc, cST, mul_assoc, a1, mul_smul_comm,
        smul_smul]
      congr 1
      ring
    have b2 : raise {s} χ * lowerOp A χ * (T * pQ s χ) = lowerOp A χ * (T * pU s χ) := by
      rw [r1, (siteOp_comm_lowerOp hs _ χ).eq, mul_assoc]
      congr 1
      rw [← mul_assoc, cT, mul_assoc]
      congr 1
      rw [pQ, siteOp_mul, vec_mul_vec, perp_unit' hχ, one_smul, pU]
    have b3 : lowerOp {s} χ * raise A χ * (T * pQ s χ) = 0 := by
      rw [mul_assoc, ← mul_assoc (raise A χ), t3, zero_mul, mul_zero]
    have hsd : spinDot s A = ∑ a, spinA {s} a * spinA A a := rfl
    rw [hsd, hc, smul_mul_assoc, add_mul, smul_mul_assoc, add_mul, b1, b2, b3, add_zero]
    module
  have cPl : spinProj A k * lowerOp A χ = lowerOp A χ * spinProj A k := by
    rw [lowerOp_eq, lower_eq]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, spinA_spinProj]
  rw [e1, spinProj_up A s hs k, smul_mul_assoc, mul_assoc, add_mul, smul_mul_assoc, one_mul, hdot, low_insert_top hs hχ hk]
  congr 1
  rw [mul_add, mul_smul_comm, ← mul_assoc _ T, hPT, mul_add, mul_smul_comm, ← mul_assoc _ T, hPT, ← mul_assoc _ (lowerOp A χ), cPl,
    mul_assoc, ← mul_assoc _ T, hPT]
  module

include hs hχ hk in
/-- The vectors with one more flipped site: the part of `T s^-` with the total spin `(k-1)/2`. -/
private lemma down_part (hk1 : 1 ≤ k) : spinProj (insert s A) (k - 1) * (pQ s χ * (weightProj A χ ν * pU s χ)) =
    topProj A χ ν * pQ s χ - spinProj (insert s A) (k + 1) * (topProj A χ ν * pQ s χ) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hk' : A.card - 2 * ν = j + 1 := by omega
  rw [Nat.add_sub_cancel]
  have e1 : pQ s χ * (weightProj A χ ν * pU s χ) = weightProj A χ ν * pQ s χ := by
    have h1 : pQ s χ * weightProj A χ ν = weightProj A χ ν * pQ s χ :=
      (com_weightProj (fun a => siteOp_comm_spinA hs _ a) hχ ν).eq
    rw [← mul_assoc, h1, mul_assoc, pQ_mul_pU hχ]
  have hT : topProj A χ ν = spinProj A (j + 1) * weightProj A χ ν := by rw [topProj, hk']
  have hPT : spinProj A (j + 1) * topProj A χ ν = topProj A χ ν := by
    have := spinProj_mul_top A χ ν
    rwa [hk'] at this
  have c1 := (com_spinProj_insert A (Finset.subset_insert s A) (j + 1) (j + 2)).eq
  have c2 := (com_spinProj_insert A (Finset.subset_insert s A) (j + 1) j).eq
  have h1 : topProj A χ ν * pQ s χ = spinProj (insert s A) (j + 2) * (topProj A χ ν * pQ s χ) +
      spinProj (insert s A) j * (topProj A χ ν * pQ s χ) := by
    have h2 := congrArg (· * (topProj A χ ν * pQ s χ)) (spinProj_split A s hs j)
    simp only [add_mul] at h2
    rw [c1, c2, mul_assoc, mul_assoc, ← mul_assoc _ (topProj A χ ν), hPT] at h2
    exact h2
  rw [e1, ← mul_assoc, down_only A s hs hχ ν j (by omega), ← hT, mul_assoc]
  exact (sub_eq_of_eq_add' h1).symm

end Ops

/-! ### The weights of the three parts -/

/-- The three error vectors as operators on `χ_B ⊗ χ_s`. -/
private def y1 (A : Finset V) (s : V) (ν : ℕ) (χ : Fin 2 → ℂ) : Op V := lowerOp A χ * (topProj A χ ν * pU s χ)
private def y2 (A : Finset V) (s : V) (ν : ℕ) (χ : Fin 2 → ℂ) : Op V := topProj A χ ν * pQ s χ
private def y3 (A : Finset V) (s : V) (ν k : ℕ) (χ : Fin 2 → ℂ) : Op V :=
  lowerOp (insert s A) χ * ((spinProj (insert s A) (k + 1) - spinProj A k) * (weightProj A χ ν * pU s χ))

section Weights

variable {A : Finset V} {s : V} (hs : s ∉ A) {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) {ν k : ℕ} (hk : k + 2 * ν = A.card)

private lemma sqn_star (M : Op V) (Ψ : Cfg V → ℂ) : sqn (star M *ᵥ Ψ) = quad (M * star M) Ψ := by
  rw [← quad_sq, star_star]

include hs hχ hk in
private lemma weight_y1 (Ψ : Cfg V → ℂ) : sqn (star (y1 A s ν χ) *ᵥ Ψ) ≤ quad (lowTop A ν χ) Ψ := by
  have hν : 2 * ν ≤ A.card := by omega
  have hp : IsPr (topProj A χ ν * pU s χ) := (topProj_pr A hχ hν).mul (dir_pr s hχ) (com_top hs hχ _).symm
  have e : y1 A s ν χ * star (y1 A s ν χ) = star (raise A χ) * (topProj A χ ν * pU s χ) * raise A χ := by
    rw [y1, star_mul, hp.1, lowerOp_eq, star_star, mul_assoc, ← mul_assoc (topProj A χ ν * pU s χ), hp.2, ← mul_assoc]
  rw [sqn_star, e, quad_conj, lowTop_eq A hχ hν, quad_conj]
  exact (topProj_pr A hχ hν).mul_le (dir_pr s hχ) (com_top hs hχ _).symm _

include hs hχ hk in
private lemma weight_y2 (Ψ : Cfg V → ℂ) : sqn (star (y2 A s ν χ) *ᵥ Ψ) ≤ quad (topProj A χ ν) Ψ := by
  have hν : 2 * ν ≤ A.card := by omega
  have hT := topProj_pr A hχ hν
  have hd : IsPr (siteOp s (Matrix.vecMulVec (perp χ) (star (perp χ)))) := dir_pr s (perp_unit' hχ)
  have e : y2 A s ν χ * star (y2 A s ν χ) = topProj A χ ν * siteOp s (Matrix.vecMulVec (perp χ) (star (perp χ))) := by
    rw [y2, star_mul, hT.1, mul_assoc, ← mul_assoc (pQ s χ), pQ_star hχ, (com_top hs hχ _).eq, ← mul_assoc, hT.2]
  rw [sqn_star, e]
  exact hT.mul_le hd (com_top hs hχ _).symm _

include hs hχ hk in
private lemma weight_y3 (Ψ : Cfg V → ℂ) :
    sqn (star (y3 A s ν k χ) *ᵥ Ψ) ≤ 1 / ((k : ℝ) + 3) * quad (lowTop (insert s A) ν χ) Ψ := by
  have hν : 2 * ν ≤ A.card := by omega
  have hc : (insert s A).card = A.card + 1 := Finset.card_insert_of_notMem hs
  have hν' : 2 * ν ≤ (insert s A).card := by omega
  have huW : Commute (pU s χ) (weightProj A χ ν) := com_weightProj (fun a => siteOp_comm_spinA hs _ a) hχ ν
  have hWp : IsPr (weightProj A χ ν) := ⟨(weightProj_facts A χ hχ ν).1.star_eq, (weightProj_facts A χ hχ ν).2.1⟩
  have hp : IsPr (weightProj A χ ν * pU s χ) := hWp.mul (dir_pr s hχ) huW.symm
  have hS := topProj_pr (insert s A) hχ hν'
  have hP2 := spinProj_pr A (k + 2)
  have hcom : Commute (topProj (insert s A) χ ν) (spinProj A (k + 2)) :=
    (com_topProj (fun a => spinProj_commute A (k + 2) _ (totSq_commute_of_subset (Finset.subset_insert s A) a)) hχ ν).symm
  set D := spinProj (insert s A) (k + 1) - spinProj A k with hD
  have e : y3 A s ν k χ * star (y3 A s ν k χ) = star (raise (insert s A) χ) *
      (((1 / ((k : ℝ) + 3) : ℝ) : ℂ) • (topProj (insert s A) χ ν * spinProj A (k + 2))) * raise (insert s A) χ := by
    rw [y3, ← hD, star_mul, star_mul D, hp.1, lowerOp_eq, star_star]
    have h1 : D * (weightProj A χ ν * pU s χ) * ((weightProj A χ ν * pU s χ) * star D) =
        D * (weightProj A χ ν * pU s χ) * star D := by
      rw [mul_assoc, ← mul_assoc (weightProj A χ ν * pU s χ), hp.2, ← mul_assoc]
    have h2 := defect_sq A s hs hχ ν hν k (by omega)
    calc _ = star (raise (insert s A) χ) * (D * (weightProj A χ ν * pU s χ) * ((weightProj A χ ν * pU s χ) * star D)) *
          raise (insert s A) χ := by simp only [mul_assoc]
      _ = _ := by rw [h1, hD, pU, h2, hcom.eq]
  rw [sqn_star, e, quad_conj, quad_smul, lowTop_eq _ hχ hν', quad_conj]
  exact mul_le_mul_of_nonneg_left (hS.mul_le hP2 hcom _) (by positivity)

private lemma sqn_smul (c : ℝ) (Ψ : Cfg V → ℂ) : sqn ((c : ℂ) • Ψ) = c ^ 2 * sqn Ψ := by
  unfold sqn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Pi.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma sqn_three (x y z : Cfg V → ℂ) : sqn (x + y + z) ≤ 3 * (sqn x + sqn y + sqn z) := by
  unfold sqn
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  have h : ‖(x + y + z) τ‖ ≤ ‖x τ‖ + ‖y τ‖ + ‖z τ‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h' : ‖(x + y + z) τ‖ ^ 2 ≤ (‖x τ‖ + ‖y τ‖ + ‖z τ‖) ^ 2 := by gcongr
  nlinarith [sq_nonneg (‖x τ‖ - ‖y τ‖), sq_nonneg (‖y τ‖ - ‖z τ‖), sq_nonneg (‖x τ‖ - ‖z τ‖)]

include hs hχ hk in
/-- The weight of a family of vectors `X (χ_B ⊗ χ_s)`, if `X` is a combination of the three parts. -/
private lemma weight_comb {X : Op V} (hX : Supp (insert s A) X) (c1 c2 c3 : ℝ)
    (h : X * (weightProj A χ ν * pU s χ) = (c1 : ℂ) • y1 A s ν χ + (c2 : ℂ) • y2 A s ν χ + (c3 : ℂ) • y3 A s ν k χ)
    (Ψ : Cfg V → ℂ) :
    ∑ B ∈ A.powersetCard ν, partNorm (insert s A) (X *ᵥ withSpin A s χ χ B) Ψ ≤
      3 * (c1 ^ 2 * quad (lowTop A ν χ) Ψ + c2 ^ 2 * quad (topProj A χ ν) Ψ +
        c3 ^ 2 * (1 / ((k : ℝ) + 3) * quad (lowTop (insert s A) ν χ) Ψ)) := by
  have huW : Commute (pU s χ) (weightProj A χ ν) := com_weightProj (fun a => siteOp_comm_spinA hs _ a) hχ ν
  have hWp : IsPr (weightProj A χ ν) := ⟨(weightProj_facts A χ hχ ν).1.star_eq, (weightProj_facts A χ hχ ν).2.1⟩
  have hp : IsPr (weightProj A χ ν * pU s χ) := hWp.mul (dir_pr s hχ) huW.symm
  have e1 : X * (weightProj A χ ν * pU s χ) * star X =
      (X * (weightProj A χ ν * pU s χ)) * star (X * (weightProj A χ ν * pU s χ)) := by
    rw [star_mul, hp.1, mul_assoc X (weightProj A χ ν * pU s χ) (weightProj A χ ν * pU s χ * star X),
      ← mul_assoc (weightProj A χ ν * pU s χ) (weightProj A χ ν * pU s χ) (star X), hp.2, mul_assoc X]
  have hr : ∀ (c : ℝ) (M : Op V), star ((c : ℂ) • M) *ᵥ Ψ = (c : ℂ) • (star M *ᵥ Ψ) := fun c M => by
    rw [star_smul, Matrix.smul_mulVec]
    congr 1
    exact Complex.conj_ofReal c
  rw [frame_one hs hX χ χ ν Ψ]
  change quad (X * (weightProj A χ ν * pU s χ) * star X) Ψ ≤ _
  rw [e1, ← sqn_star, h, star_add, star_add, Matrix.add_mulVec, Matrix.add_mulVec, hr, hr, hr]
  refine (sqn_three _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [sqn_smul, sqn_smul, sqn_smul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (weight_y1 hs hχ hk Ψ) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (weight_y2 hs hχ hk Ψ) (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left (weight_y3 hs hχ hk Ψ) (sq_nonneg _))

end Weights

/-! ### The two vectors of the cell with one more spin -/

section Vectors

variable {A : Finset V} {s : V} (hs : s ∉ A)

private lemma withSpin_flip (A : Finset V) (hs : s ∉ A) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) (B : Finset V) :
    withSpin A s χ (perp χ) B = pQ s χ *ᵥ withSpin A s χ χ B := by
  funext σ
  rw [pQ, siteOp_mulVec]
  have h1 : ∀ i, prodVec A χ B (Function.update σ s i) = prodVec A χ B σ := fun i =>
    ind_prodVec A χ B _ _ fun y hy => Function.update_of_ne (fun h : y = s => hs (by rw [← h]; exact hy)) _ _
  simp only [withSpin, h1, Function.update_self, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Fin.sum_univ_two]
  have h2 := ip_unit.1 hχ
  linear_combination -(prodVec A χ B σ * perp χ (σ s)) * h2

private lemma lowVec_eq (A : Finset V) (z : Dir) (B : Finset V) (hB : B ⊆ A) (k : ℕ) (hk : k + 2 * B.card = A.card) :
    lowVec A (z, B) = ((Real.sqrt ((k : ℝ) + 1) / k : ℝ) : ℂ) •
      (lowerOp A (dirVec z) *ᵥ (spinProj A k *ᵥ prodVec A (dirVec z) B)) := by
  have h : A.card - 2 * B.card = k := by omega
  unfold lowVec
  dsimp only
  rw [cellVec_eq A z B hB k hk, h, Matrix.mulVec_smul, smul_smul]
  congr 1
  push_cast
  ring

include hs in
private lemma lowAlign_eq (z : Dir) (B : Finset V) (hB : B ⊆ A) (k : ℕ) (hk : k + 2 * B.card = A.card) (φ : Fin 2 → ℂ) :
    (fun σ => lowVec A (z, B) σ * φ (σ s)) = ((Real.sqrt ((k : ℝ) + 1) / k : ℝ) : ℂ) •
      ((lowerOp A (dirVec z) * spinProj A k) *ᵥ withSpin A s (dirVec z) φ B) := by
  have h1 : ∀ σ τ : Cfg V, (∀ y, y ∉ A → σ y = τ y) → φ (σ s) = φ (τ s) := fun σ τ h => by rw [h s hs]
  have h2 : (lowerOp A (dirVec z) * spinProj A k) *ᵥ withSpin A s (dirVec z) φ B =
      fun σ => ((lowerOp A (dirVec z) * spinProj A k) *ᵥ prodVec A (dirVec z) B) σ * φ (σ s) :=
    mulVec_mul_indep ((supp_lowerOp A _).mul (supp_spinProj A k)) (prodVec A (dirVec z) B) (fun σ => φ (σ s)) h1
  rw [h2, lowVec_eq A z B hB k hk, Matrix.mulVec_mulVec]
  funext σ
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma sqrt_facts (k : ℝ) (hk : 1 ≤ k) : ∃ a b c : ℝ, a = Real.sqrt k ∧ b = Real.sqrt (k + 1) ∧ c = Real.sqrt (k + 2) ∧
    1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ a ^ 2 = k ∧ b ^ 2 = k + 1 ∧ c ^ 2 = k + 2 := by
  refine ⟨_, _, _, rfl, rfl, rfl, ?_, Real.sqrt_le_sqrt (by linarith), Real.sqrt_le_sqrt (by linarith),
    Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)⟩
  rw [Real.one_le_sqrt]
  exact hk

/-- The coefficients of the first comparison. -/
private lemma coef_one (k : ℝ) (hk : 1 ≤ k) :
    (Real.sqrt (k + 2) / (k + 1) - Real.sqrt (k + 1) / k) ^ 2 ≤ 4 / k ^ 2 ∧ (Real.sqrt (k + 2) / (k + 1)) ^ 2 ≤ 4 / k := by
  obtain ⟨a, b, c, -, hb, hc, a1, ab, bc, a2, b2, c2⟩ := sqrt_facts k hk
  rw [← hb, ← hc]
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k + 1 := by linarith
  constructor
  · have e : c / (k + 1) - b / k = ((c - b) - c / (k + 1)) / k := by field_simp; ring
    have h1 : c ≤ k + 1 := by nlinarith
    have h2 : c / (k + 1) ≤ 1 := by rw [div_le_one hk1]; exact h1
    have h3 : 0 ≤ c / (k + 1) := div_nonneg (by linarith) hk1.le
    have h4 : c - b ≤ 1 := by nlinarith
    rw [e, div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  · rw [div_pow, c2, div_le_div_iff₀ (by positivity) hk0]
    nlinarith

/-- The coefficients of the second comparison. -/
private lemma coef_two (k : ℝ) (hk : 1 ≤ k) :
    (Real.sqrt (k + 2) / (k + 1) - Real.sqrt k / (k + 1)) ^ 2 ≤ 4 / k ^ 2 ∧
    (Real.sqrt k - Real.sqrt (k + 1) + (Real.sqrt (k + 2) / (k + 1) - Real.sqrt k / (k + 1))) ^ 2 ≤ 4 / k := by
  obtain ⟨a, b, c, ha, hb, hc, a1, ab, bc, a2, b2, c2⟩ := sqrt_facts k hk
  rw [← ha, ← hb, ← hc]
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k + 1 := by linarith
  have e : c / (k + 1) - a / (k + 1) = (c - a) / (k + 1) := by ring
  have h1 : 0 ≤ c - a := by linarith
  have h2 : c - a ≤ 1 := by nlinarith
  have h3 : (b - a) * a ≤ 1 := by nlinarith
  have h4 : 0 ≤ (c - a) / (k + 1) := by positivity
  have h5 : (c - a) / (k + 1) ≤ 1 / k := div_le_div₀ zero_le_one h2 hk0 (by linarith)
  have h6 : (b - a) ^ 2 ≤ 1 / k := by
    rw [le_div_iff₀ hk0, ← a2]
    have : 0 ≤ (b - a) * a := by nlinarith
    calc (b - a) ^ 2 * a ^ 2 = ((b - a) * a) ^ 2 := by ring
      _ ≤ 1 := by nlinarith
  rw [e]
  have h7 : ((c - a) / (k + 1)) ^ 2 ≤ 1 / k ^ 2 := by
    calc ((c - a) / (k + 1)) ^ 2 ≤ (1 / k) ^ 2 := by gcongr
      _ = 1 / k ^ 2 := by rw [div_pow, one_pow]
  have h8 : 1 / k ^ 2 ≤ 1 / k := one_div_le_one_div_of_le hk0 (by nlinarith)
  refine ⟨h7.trans (by gcongr; norm_num), ?_⟩
  have h9 : (4 : ℝ) / k = 4 * (1 / k) := by ring
  rw [h9]
  nlinarith [sq_nonneg (a - b - (c - a) / (k + 1))]

end Vectors

/-- The integral of the bound of `weight_comb`, summed over the numbers of flipped sites. -/
private lemma comb_integral (A : Finset V) (s : V) (hs : s ∉ A) (hA : 4 ≤ A.card) (Ψ : Cfg V → ℂ) (c1 c2 : ℕ → ℝ)
    (h1 : ∀ ν ∈ few A, c1 ν ^ 2 ≤ 4 / ((A.card - 2 * ν : ℕ) : ℝ) ^ 2)
    (h2 : ∀ ν ∈ few A, c2 ν ^ 2 ≤ 4 / ((A.card - 2 * ν : ℕ) : ℝ)) :
    ∑ ν ∈ few A, ∫ z, 3 * (c1 ν ^ 2 * quad (lowTop A ν (dirVec z)) Ψ + c2 ν ^ 2 * quad (topProj A (dirVec z) ν) Ψ +
      (Real.sqrt (((A.card - 2 * ν : ℕ) : ℝ) + 2) / (((A.card - 2 * ν : ℕ) : ℝ) + 1)) ^ 2 *
        (1 / (((A.card - 2 * ν : ℕ) : ℝ) + 3) * quad (lowTop (insert s A) ν (dirVec z)) Ψ)) ∂dirMeasure ≤
      400 / (A.card : ℝ) ^ 2 * sqn Ψ := by
  have hmem : ∀ ν ∈ few A, 4 * ν ≤ A.card := fun ν hν => (Finset.mem_filter.1 hν).2
  have hc : (insert s A).card = A.card + 1 := Finset.card_insert_of_notMem hs
  have hn : (4 : ℝ) ≤ A.card := by exact_mod_cast hA
  have hn0 : (0 : ℝ) < A.card := by linarith
  have hterm : ∀ ν ∈ few A, ∫ z, 3 * (c1 ν ^ 2 * quad (lowTop A ν (dirVec z)) Ψ + c2 ν ^ 2 * quad (topProj A (dirVec z) ν) Ψ +
      (Real.sqrt (((A.card - 2 * ν : ℕ) : ℝ) + 2) / (((A.card - 2 * ν : ℕ) : ℝ) + 1)) ^ 2 *
        (1 / (((A.card - 2 * ν : ℕ) : ℝ) + 3) * quad (lowTop (insert s A) ν (dirVec z)) Ψ)) ∂dirMeasure ≤
      100 / (A.card : ℝ) ^ 2 * (quad (spinProj A (A.card - 2 * ν)) Ψ +
        quad (spinProj (insert s A) ((insert s A).card - 2 * ν)) Ψ) := by
    intro ν hν
    have h4 := hmem ν hν
    have c1' := h1 ν hν
    have c2' := h2 ν hν
    obtain ⟨k, hk⟩ : ∃ k, k = A.card - 2 * ν := ⟨_, rfl⟩
    have hk' : (insert s A).card - 2 * ν = k + 1 := by omega
    rw [hk']
    rw [← hk] at c1' c2' ⊢
    have i1 : Integrable (fun z : Dir => quad (lowTop A ν (dirVec z)) Ψ) dirMeasure :=
      integrable_dir (cont_quad (cont_lowTop A ν) Ψ)
    have i2 : Integrable (fun z : Dir => quad (topProj A (dirVec z) ν) Ψ) dirMeasure :=
      integrable_dir (cont_quad (cont_topProj A ν) Ψ)
    have i3 : Integrable (fun z : Dir => quad (lowTop (insert s A) ν (dirVec z)) Ψ) dirMeasure :=
      integrable_dir (cont_quad (cont_lowTop (insert s A) ν) Ψ)
    have i12 : Integrable (fun z : Dir => c1 ν ^ 2 * quad (lowTop A ν (dirVec z)) Ψ + c2 ν ^ 2 * quad (topProj A (dirVec z) ν) Ψ)
        dirMeasure := (i1.const_mul _).add (i2.const_mul _)
    rw [integral_const_mul, integral_add i12 ((i3.const_mul _).const_mul _),
      integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, int_dir (cont_lowTop A ν), int_dir (M := fun χ => topProj A χ ν) (cont_topProj A ν),
      int_dir (cont_lowTop (insert s A) ν), mint_lowTop A ν (by omega) k hk, mint_top A ν (by omega) k hk,
      mint_lowTop (insert s A) ν (by omega) (k + 1) hk'.symm, quad_smul, quad_smul, quad_smul]
    have q1 := (spinProj_pr A k).nonneg Ψ
    have q2 := (spinProj_pr (insert s A) (k + 1)).nonneg Ψ
    set S1 := quad (spinProj A k) Ψ
    set S2 := quad (spinProj (insert s A) (k + 1)) Ψ
    have hkA : (A.card : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : A.card ≤ 2 * k)
    have hk2 : (2 : ℝ) ≤ k := by linarith
    push_cast
    generalize (k : ℝ) = x at *
    have hx : 0 < x := by linarith
    have hsq : Real.sqrt (x + 2) ^ 2 = x + 2 := Real.sq_sqrt (by linarith)
    have r1 : x / (x + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have r2 : (x + 1)⁻¹ ≤ 1 / x := by rw [← one_div]; exact one_div_le_one_div_of_le hx (by linarith)
    have t1 : c1 ν ^ 2 * (x / (x + 1) * S1) ≤ 4 / x ^ 2 * S1 := by
      calc c1 ν ^ 2 * (x / (x + 1) * S1) ≤ 4 / x ^ 2 * (1 * S1) := by gcongr
        _ = _ := by ring
    have t2 : c2 ν ^ 2 * ((x + 1)⁻¹ * S1) ≤ 4 / x ^ 2 * S1 := by
      calc c2 ν ^ 2 * ((x + 1)⁻¹ * S1) ≤ 4 / x * (1 / x * S1) := by gcongr
        _ = _ := by ring
    have t3 : (Real.sqrt (x + 2) / (x + 1)) ^ 2 * (1 / (x + 3) * ((x + 1) / (x + 1 + 1) * S2)) ≤ 1 / x ^ 2 * S2 := by
      have e : (Real.sqrt (x + 2) / (x + 1)) ^ 2 * (1 / (x + 3) * ((x + 1) / (x + 1 + 1) * S2)) =
          1 / ((x + 1) * (x + 3)) * S2 := by
        rw [div_pow, hsq, show x + 1 + 1 = x + 2 by ring]
        field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by nlinarith)) q2
    have r3 : 1 / x ^ 2 ≤ 4 / (A.card : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have t4 := mul_le_mul_of_nonneg_right r3 q1
    have t5 := mul_le_mul_of_nonneg_right r3 q2
    have e1 : 4 / x ^ 2 * S1 = 4 * (1 / x ^ 2 * S1) := by ring
    have e2 : 100 / (A.card : ℝ) ^ 2 * (S1 + S2) = 25 * (4 / (A.card : ℝ) ^ 2 * S1) + 25 * (4 / (A.card : ℝ) ^ 2 * S2) := by ring
    have p1 : 0 ≤ 4 / (A.card : ℝ) ^ 2 * S1 := by positivity
    have p2 : 0 ≤ 4 / (A.card : ℝ) ^ 2 * S2 := by positivity
    rw [e1] at t1 t2
    rw [e2]
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have b1 := sum_few_sqn A Ψ
  have b2 : ∑ ν ∈ few A, quad (spinProj (insert s A) ((insert s A).card - 2 * ν)) Ψ ≤ sqn Ψ := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun ν hν => ?_) fun ν _ _ => (spinProj_pr _ _).nonneg Ψ)
      (sum_few_sqn (insert s A) Ψ)
    have h4 := hmem ν hν
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩
  have h0 := sqn_nn Ψ
  have h5 : 0 ≤ 1 / (A.card : ℝ) ^ 2 := by positivity
  have e : 400 / (A.card : ℝ) ^ 2 * sqn Ψ = 100 / (A.card : ℝ) ^ 2 * (4 * sqn Ψ) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Equation (D.1)**: the lowered vector of the cell with one more spin in the direction `χ`. -/
theorem low_align_error (A : Finset V) (s : V) (hs : s ∉ A) (hA : 4 ≤ A.card) (Ψ : Cfg V → ℂ) :
    Integrable (fun p : Label V => if p.2 ⊆ A ∧ 4 * p.2.card ≤ A.card then
      partNorm (insert s A) (fun σ => lowVec (insert s A) p σ - lowVec A p σ * dirVec p.1 (σ s)) Ψ else 0) (labelMeasure V) ∧
    ∫ p : Label V, (if p.2 ⊆ A ∧ 4 * p.2.card ≤ A.card then
      partNorm (insert s A) (fun σ => lowVec (insert s A) p σ - lowVec A p σ * dirVec p.1 (σ s)) Ψ else 0) ∂labelMeasure V ≤
      400 / (A.card : ℝ) ^ 2 * sqn Ψ := by
  have hmem : ∀ ν ∈ few A, 4 * ν ≤ A.card := fun ν hν => (Finset.mem_filter.1 hν).2
  have hc : (insert s A).card = A.card + 1 := Finset.card_insert_of_notMem hs
  obtain ⟨h1, h2⟩ := label_bound A (insert s A) (fun p σ => lowVec (insert s A) p σ - lowVec A p σ * dirVec p.1 (σ s))
    (fun σ => (measurable_lowVec (insert s A) σ).sub ((measurable_lowVec A σ).mul (measurable_dirVec_label (σ s)))) Ψ
    (fun ν χ => 3 * ((Real.sqrt (((A.card - 2 * ν : ℕ) : ℝ) + 2) / (((A.card - 2 * ν : ℕ) : ℝ) + 1) -
        Real.sqrt (((A.card - 2 * ν : ℕ) : ℝ) + 1) / ((A.card - 2 * ν : ℕ) : ℝ)) ^ 2 * quad (lowTop A ν χ) Ψ +
      (Real.sqrt (((A.card - 2 * ν : ℕ) : ℝ) + 2) / (((A.card - 2 * ν : ℕ) : ℝ) + 1)) ^ 2 * quad (topProj A χ ν) Ψ +
      (Real.sqrt (((A.card - 2 * ν : ℕ) : ℝ) + 2) / (((A.card - 2 * ν : ℕ) : ℝ) + 1)) ^ 2 *
        (1 / (((A.card - 2 * ν : ℕ) : ℝ) + 3) * quad (lowTop (insert s A) ν χ) Ψ)))
    (fun ν => continuous_const.mul (((continuous_const.mul (cont_quad (cont_lowTop A ν) Ψ)).add
      (continuous_const.mul (cont_quad (cont_topProj A ν) Ψ))).add
        (continuous_const.mul (continuous_const.mul (cont_quad (cont_lowTop (insert s A) ν) Ψ)))))
    (fun ν hν z => by
      have h4 := hmem ν hν
      obtain ⟨k, hk⟩ : ∃ k, k = A.card - 2 * ν := ⟨_, rfl⟩
      rw [← hk]
      have hχ := dirVec_unit z
      set χ := dirVec z with hχd
      set c2 : ℝ := Real.sqrt ((k : ℝ) + 2) / ((k : ℝ) + 1) with hc2
      set c0 : ℝ := Real.sqrt ((k : ℝ) + 1) / k with hc0
      set X : Op V := (c2 : ℂ) • (lowerOp (insert s A) χ * spinProj (insert s A) (k + 1)) -
        (c0 : ℂ) • (lowerOp A χ * spinProj A k) with hX
      have hsub := Finset.subset_insert s A
      have hSX : Supp (insert s A) X := fun σ τ h => by
        have a1 := ((supp_lowerOp (insert s A) χ).mul (supp_spinProj (insert s A) (k + 1))) σ τ h
        have a2 := (((supp_lowerOp A χ).mul (supp_spinProj A k)).mono hsub) σ τ h
        simp only [hX, Matrix.sub_apply, Matrix.smul_apply, a1, a2, smul_zero, sub_zero]
      have hvec : ∀ B ∈ A.powersetCard ν, (fun σ => lowVec (insert s A) (z, B) σ - lowVec A (z, B) σ * dirVec z (σ s)) =
          X *ᵥ withSpin A s χ χ B := by
        intro B hB
        obtain ⟨b1, b2⟩ := Finset.mem_powersetCard.1 hB
        have e1 := lowVec_eq (insert s A) z B (b1.trans hsub) (k + 1) (by omega)
        have e2 := lowAlign_eq hs z B b1 k (by omega) (dirVec z)
        rw [prodVec_insert_aligned A s hs _ B b1, Matrix.mulVec_mulVec] at e1
        have e3 : (Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) : ℝ) = c2 := by
          rw [hc2]; push_cast; congr 2; ring
        rw [e3] at e1
        funext σ
        have e4 := congrFun e2 σ
        rw [e4, e1, hX, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
        rfl
      rw [Finset.sum_congr rfl fun B hB => by rw [hvec B hB]]
      refine weight_comb hs hχ (by omega) hSX (c2 - c0) c2 c2 ?_ Ψ
      have hT : spinProj A k * (weightProj A χ ν * pU s χ) = topProj A χ ν * pU s χ := by
        rw [topProj, ← hk, mul_assoc]
      have hL := low_insert_top hs hχ (k := k) (ν := ν) (by omega)
      have h5 : lowerOp (insert s A) χ * spinProj (insert s A) (k + 1) * (weightProj A χ ν * pU s χ) =
          y1 A s ν χ + y2 A s ν χ + y3 A s ν k χ := by
        rw [y3, sub_mul, hT, mul_sub, hL, y1, y2, mul_assoc]
        abel
      rw [hX, sub_mul, smul_mul_assoc, smul_mul_assoc, h5, mul_assoc (lowerOp A χ), hT]
      change _ - (c0 : ℂ) • y1 A s ν χ = _
      push_cast
      module)
  refine ⟨h1, h2.trans ?_⟩
  refine comb_integral A s hs hA Ψ _ _ (fun ν hν => ?_) fun ν hν => ?_
  · exact (coef_one _ (by have := hmem ν hν; exact_mod_cast (by omega : 1 ≤ A.card - 2 * ν))).1
  · exact (coef_one _ (by have := hmem ν hν; exact_mod_cast (by omega : 1 ≤ A.card - 2 * ν))).2

/-- **Equation (D.8)**: a flipped spin at `s` next to the cell `A`. -/
theorem low_flipped_error (A : Finset V) (s : V) (hs : s ∉ A) (hA : 4 ≤ A.card) (Ψ : Cfg V → ℂ) :
    Integrable (fun p : Label V => if p.2 ⊆ A ∧ 4 * p.2.card ≤ A.card then
      partNorm (insert s A) (fun σ => cellVec (insert s A) (p.1, insert s p.2) σ + lowVec (insert s A) p σ -
        flippedVec A s p σ) Ψ else 0) (labelMeasure V) ∧
    ∫ p : Label V, (if p.2 ⊆ A ∧ 4 * p.2.card ≤ A.card then
      partNorm (insert s A) (fun σ => cellVec (insert s A) (p.1, insert s p.2) σ + lowVec (insert s A) p σ -
        flippedVec A s p σ) Ψ else 0) ∂labelMeasure V ≤
      400 / (A.card : ℝ) ^ 2 * sqn Ψ := by
  have hmem : ∀ ν ∈ few A, 4 * ν ≤ A.card := fun ν hν => (Finset.mem_filter.1 hν).2
  have hc : (insert s A).card = A.card + 1 := Finset.card_insert_of_notMem hs
  obtain ⟨h1, h2⟩ := label_bound A (insert s A)
    (fun p σ => cellVec (insert s A) (p.1, insert s p.2) σ + lowVec (insert s A) p σ - flippedVec A s p σ)
    (fun σ => (((measurable_cellVec_label (insert s A) σ).comp (measurable_insert_label s)).add
      (measurable_lowVec (insert s A) σ)).sub (measurable_flippedVec A s σ)) Ψ
    (fun ν χ => 3 * ((Real.sqrt (((A.card - 2 * ν : ℕ) : ℝ) + 2) / (((A.card - 2 * ν : ℕ) : ℝ) + 1) -
        Real.sqrt ((A.card - 2 * ν : ℕ) : ℝ) / (((A.card - 2 * ν : ℕ) : ℝ) + 1)) ^ 2 * quad (lowTop A ν χ) Ψ +
      (Real.sqrt ((A.card - 2 * ν : ℕ) : ℝ) - Real.sqrt (((A.card - 2 * ν : ℕ) : ℝ) + 1) +
        (Real.sqrt (((A.card - 2 * ν : ℕ) : ℝ) + 2) / (((A.card - 2 * ν : ℕ) : ℝ) + 1) -
        Real.sqrt ((A.card - 2 * ν : ℕ) : ℝ) / (((A.card - 2 * ν : ℕ) : ℝ) + 1))) ^ 2 * quad (topProj A χ ν) Ψ +
      (Real.sqrt (((A.card - 2 * ν : ℕ) : ℝ) + 2) / (((A.card - 2 * ν : ℕ) : ℝ) + 1)) ^ 2 *
        (1 / (((A.card - 2 * ν : ℕ) : ℝ) + 3) * quad (lowTop (insert s A) ν χ) Ψ)))
    (fun ν => continuous_const.mul (((continuous_const.mul (cont_quad (cont_lowTop A ν) Ψ)).add
      (continuous_const.mul (cont_quad (cont_topProj A ν) Ψ))).add
        (continuous_const.mul (continuous_const.mul (cont_quad (cont_lowTop (insert s A) ν) Ψ)))))
    (fun ν hν z => by
      have h4 := hmem ν hν
      obtain ⟨k, hk⟩ : ∃ k, k = A.card - 2 * ν := ⟨_, rfl⟩
      have hk1 : 1 ≤ k := by omega
      rw [← hk]
      have hχ := dirVec_unit z
      set χ := dirVec z with hχd
      set c2 : ℝ := Real.sqrt ((k : ℝ) + 2) / ((k : ℝ) + 1) with hc2
      set a : ℝ := Real.sqrt (k : ℝ) with ha
      set b : ℝ := Real.sqrt ((k : ℝ) + 1) with hb
      set X : Op V := (a : ℂ) • (spinProj (insert s A) (k - 1) * pQ s χ) +
        (c2 : ℂ) • (lowerOp (insert s A) χ * spinProj (insert s A) (k + 1)) - (b : ℂ) • (spinProj A k * pQ s χ) with hX
      have hsub := Finset.subset_insert s A
      have hSq : Supp (insert s A) (pQ s χ) := fun σ τ h => by
        obtain ⟨y, hy, hne⟩ := h
        rw [pQ, siteOp, Matrix.of_apply, ite_eq_right]
        exact fun h => hne (h y fun e => hy (e ▸ Finset.mem_insert_self s A))
      have hSX : Supp (insert s A) X := fun σ τ h => by
        have a1 := ((supp_lowerOp (insert s A) χ).mul (supp_spinProj (insert s A) (k + 1))) σ τ h
        have a2 := (((supp_spinProj A k).mono hsub).mul hSq) σ τ h
        have a3 := ((supp_spinProj (insert s A) (k - 1)).mul hSq) σ τ h
        simp only [hX, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, a1, a2, a3, smul_zero, sub_zero, add_zero]
      have hvec : ∀ B ∈ A.powersetCard ν, (fun σ => cellVec (insert s A) (z, insert s B) σ + lowVec (insert s A) (z, B) σ -
          flippedVec A s (z, B) σ) = X *ᵥ withSpin A s χ χ B := by
        intro B hB
        obtain ⟨b1, b2⟩ := Finset.mem_powersetCard.1 hB
        have hsB : s ∉ B := fun h => hs (b1 h)
        have e0 : cellVec (insert s A) (z, insert s B) = (a : ℂ) • ((spinProj (insert s A) (k - 1) * pQ s χ) *ᵥ withSpin A s χ χ B) := by
          rw [cellVec_eq (insert s A) z (insert s B) (Finset.insert_subset_insert s b1) (k - 1)
            (by rw [Finset.card_insert_of_notMem hsB]; omega), prodVec_insert_flipped A s hs _ B, withSpin_flip A hs χ hχ,
            Matrix.mulVec_mulVec]
          congr 3
          rw [Nat.cast_sub hk1]
          push_cast
          ring
        have e1 := lowVec_eq (insert s A) z B (b1.trans hsub) (k + 1) (by omega)
        rw [prodVec_insert_aligned A s hs _ B b1, Matrix.mulVec_mulVec] at e1
        have e3 : (Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) : ℝ) = c2 := by
          rw [hc2]; push_cast; congr 2; ring
        rw [e3] at e1
        have e2 : flippedVec A s (z, B) = (b : ℂ) • ((spinProj A k * pQ s χ) *ᵥ withSpin A s χ χ B) := by
          rw [flippedVec_eq hs z B b1 k (by omega), withSpin_flip A hs χ hχ, Matrix.mulVec_mulVec]
        funext σ
        rw [e0, e1, e2, hX, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
        rfl
      rw [Finset.sum_congr rfl fun B hB => by rw [hvec B hB]]
      refine weight_comb hs hχ (by omega) hSX (c2 - a / ((k : ℝ) + 1)) (a - b + (c2 - a / ((k : ℝ) + 1))) c2 ?_ Ψ
      have hT : spinProj A k * (weightProj A χ ν * pU s χ) = topProj A χ ν * pU s χ := by
        rw [topProj, ← hk, mul_assoc]
      have hL := low_insert_top hs hχ (k := k) (ν := ν) (by omega)
      have h5 : lowerOp (insert s A) χ * spinProj (insert s A) (k + 1) * (weightProj A χ ν * pU s χ) =
          y1 A s ν χ + y2 A s ν χ + y3 A s ν k χ := by
        rw [y3, sub_mul, hT, mul_sub, hL, y1, y2, mul_assoc]
        abel
      have h6 : spinProj (insert s A) (k - 1) * pQ s χ * (weightProj A χ ν * pU s χ) =
          y2 A s ν χ - (1 / ((k : ℂ) + 1)) • (y1 A s ν χ + y2 A s ν χ) := by
        rw [mul_assoc, down_part hs hχ (by omega) hk1, up_part hs hχ (by omega), hL]
        rfl
      have h7 : spinProj A k * pQ s χ * (weightProj A χ ν * pU s χ) = y2 A s ν χ := by
        have e1 : pQ s χ * weightProj A χ ν = weightProj A χ ν * pQ s χ :=
          (com_weightProj (fun a => siteOp_comm_spinA hs _ a) hχ ν).eq
        rw [mul_assoc, ← mul_assoc (pQ s χ), e1, mul_assoc, pQ_mul_pU hχ, ← mul_assoc, y2, topProj, ← hk]
      rw [hX, sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, h5, h6, h7]
      push_cast
      module)
  refine ⟨h1, h2.trans ?_⟩
  refine comb_integral A s hs hA Ψ _ _ (fun ν hν => ?_) fun ν hν => ?_
  · exact (coef_two _ (by have := hmem ν hν; exact_mod_cast (by omega : 1 ≤ A.card - 2 * ν))).1
  · exact (coef_two _ (by have := hmem ν hν; exact_mod_cast (by omega : 1 ≤ A.card - 2 * ν))).2

end HubbardPlane
