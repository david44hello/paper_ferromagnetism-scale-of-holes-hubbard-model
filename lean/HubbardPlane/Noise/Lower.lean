-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Noise.Defs
public import HubbardTexture.Angle.Frames
import all HubbardTexture.Angle.Frames
import all HubbardDoping.Spin.Wall
import all HubbardDoping.Spin.Weights

/-! # The lowered vectors of one cell (Lemma D.1 (a))

Let `T = P_j W_ν(χ)` with `2j = |A| - 2ν = k`. Then `S^- T S^+ = 2 ∑_a S_a T S_a - (k²/2) T`, because `S^+ T = 0` and
`S_χ T = (k/2) T`. So this operator is continuous in the direction `χ`, its integral is `k/(k+1) P_j`, and its first moment is
proportional to `S_a P_j`. The sum of the weights of the vectors `(2j)⁻¹ S^- b_{χ,B}` over `B` is `(k+1)/k²` times its expectation. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardTexture
open MeasureTheory Classical
open scoped ComplexConjugate Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### The lowering operator -/

/-- `S^-` is the adjoint of `S^+`. -/
lemma lowerOp_eq (A : Finset V) (χ : Fin 2 → ℂ) : lowerOp A χ = star (raise A χ) := by
  unfold lowerOp raise
  rw [star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [siteOp_star]
  congr 1
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.star_apply, mul_comm]

lemma siteOp_comm_lowerOp {A : Finset V} {y : V} (hy : y ∉ A) (m : Matrix (Fin 2) (Fin 2) ℂ) (χ : Fin 2 → ℂ) :
    Commute (siteOp y m) (lowerOp A χ) := by
  unfold lowerOp
  exact Commute.sum_right _ _ _ fun x hx => siteOp_commute (fun h : y = x => hy (by rw [h]; exact hx)) _ _

private lemma supp_lowerOp (A : Finset V) (χ : Fin 2 → ℂ) : Supp A (lowerOp A χ) :=
  supp_of_commute fun _ hy m => siteOp_comm_lowerOp hy m χ

/-- An operator can be moved from the vector to the state. -/
private lemma partNorm_op {T : Finset V} {M : Op V} (hM : Supp T M) (ρ Ψ : Cfg V → ℂ) :
    partNorm T (M *ᵥ ρ) Ψ = partNorm T ρ (star M *ᵥ Ψ) := by
  rw [partNorm_mulVec hM, partNorm_eq_quad, ← quad_conj, star_star]

/-! ### Integrals of operators over the direction -/

private lemma mint_add {M N : (Fin 2 → ℂ) → Op V} (hM : Continuous M) (hN : Continuous N) :
    mint (fun χ => M χ + N χ) = mint M + mint N := by
  ext σ τ
  exact integral_add (integrable_dir (cont_entry hM σ τ)) (integrable_dir (cont_entry hN σ τ))

private lemma mint_smul (c : ℂ) (M : (Fin 2 → ℂ) → Op V) : mint (fun χ => c • M χ) = c • mint M := by
  ext σ τ
  exact integral_const_mul c _

private lemma mint_sub {M N : (Fin 2 → ℂ) → Op V} (hM : Continuous M) (hN : Continuous N) :
    mint (fun χ => M χ - N χ) = mint M - mint N := by
  ext σ τ
  exact integral_sub (integrable_dir (cont_entry hM σ τ)) (integrable_dir (cont_entry hN σ τ))

private lemma mint_sum {ι : Type*} (s : Finset ι) (M : ι → (Fin 2 → ℂ) → Op V) (hM : ∀ i, Continuous (M i)) :
    mint (fun χ => ∑ i ∈ s, M i χ) = ∑ i ∈ s, mint (M i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext σ τ
    simp [mint]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [mint_add (hM i) (continuous_finsetSum _ fun j _ => hM j), ih]

private lemma mint_mul_const {M : (Fin 2 → ℂ) → Op V} (hM : Continuous M) (C : Op V) :
    mint (fun χ => M χ * C) = mint M * C := by
  ext σ τ
  simp only [mint, Matrix.of_apply, Matrix.mul_apply]
  rw [integral_finsetSum _ fun α _ => (integrable_dir (cont_entry hM σ α)).mul_const _]
  exact Finset.sum_congr rfl fun α _ => integral_mul_const _ _

/-! ### The operator `S^- T S^+` -/

/-- `S^- P_j W_ν(χ) S^+`, written as an operator that is continuous in `χ`. -/
def lowTop (A : Finset V) (ν : ℕ) (χ : Fin 2 → ℂ) : Op V :=
  (2 : ℂ) • ∑ a, spinA A a * topProj A χ ν * spinA A a - (((A.card - 2 * ν : ℕ) : ℂ) ^ 2 / 2) • topProj A χ ν

theorem lowTop_eq (A : Finset V) {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) {ν : ℕ} (hν : 2 * ν ≤ A.card) :
    lowTop A ν χ = star (raise A χ) * topProj A χ ν * raise A χ := by
  have h := unit_eq χ hχ
  obtain ⟨t1, t2, t3, t4⟩ := topProj_facts A χ hχ ν hν
  have hc := complete χ h (fun a => spinA A a * topProj A χ ν) (spinA A)
  have e : ∀ p : Fin 3 → ℂ, ∑ a, p a • (spinA A a * topProj A χ ν) = (∑ a, p a • spinA A a) * topProj A χ ν := fun p => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => (smul_mul_assoc _ _ _).symm
  have t5 : (∑ a, nv χ a • spinA A a) * topProj A χ ν = (((A.card - 2 * ν : ℕ) : ℂ) / 2) • topProj A χ ν := by
    rw [← nv_eq]; exact t4
  have t6 : topProj A χ ν * (∑ a, nv χ a • spinA A a) = (((A.card - 2 * ν : ℕ) : ℂ) / 2) • topProj A χ ν := by
    have h1 := congrArg star t5
    rw [star_mul, t1.star_eq, s_star, star_smul, t1.star_eq] at h1
    rw [h1]
    congr 1
    simp
  rw [e, e, e, ← raise_eq, ← lower_eq, t3, zero_mul, zero_add, t5, smul_mul_assoc, t6] at hc
  unfold lowTop
  rw [hc]
  module

private lemma cont_lowTop (A : Finset V) (ν : ℕ) : Continuous (lowTop A ν) := by
  have c := cont_topProj A ν
  have c1 : Continuous fun χ : Fin 2 → ℂ => ∑ a, spinA A a * topProj A χ ν * spinA A a :=
    continuous_finsetSum _ fun a _ => (continuous_const.mul c).mul continuous_const
  exact (cont_smulM (g := fun _ => (2 : ℂ)) continuous_const c1).sub
    (cont_smulM (g := fun _ => (((A.card - 2 * ν : ℕ) : ℂ) ^ 2 / 2)) continuous_const c)

private lemma spinA_spinProj (A : Finset V) (k : ℕ) (a : Fin 3) : spinProj A k * spinA A a = spinA A a * spinProj A k :=
  (spinProj_commute A k _ (totSq_commute A a)).eq

private lemma mint_lowTop (A : Finset V) (ν : ℕ) (hν : 2 * ν ≤ A.card) (k : ℕ) (hk : k = A.card - 2 * ν) :
    mint (lowTop A ν) = (((k : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ) • spinProj A k := by
  have c := cont_topProj A ν
  have c1 : ∀ a, Continuous fun χ : Fin 2 → ℂ => spinA A a * topProj A χ ν * spinA A a := fun a =>
    (continuous_const.mul c).mul continuous_const
  have h1 : mint (lowTop A ν) = (2 : ℂ) • ∑ a, spinA A a * mint (fun χ => topProj A χ ν) * spinA A a -
      (((A.card - 2 * ν : ℕ) : ℂ) ^ 2 / 2) • mint (fun χ => topProj A χ ν) := by
    have s1 : Continuous fun χ : Fin 2 → ℂ => (2 : ℂ) • ∑ a, spinA A a * topProj A χ ν * spinA A a :=
      cont_smulM (g := fun _ => (2 : ℂ)) continuous_const (continuous_finsetSum _ fun a _ => c1 a)
    have s2 : Continuous fun χ : Fin 2 → ℂ => (((A.card - 2 * ν : ℕ) : ℂ) ^ 2 / 2) • topProj A χ ν :=
      cont_smulM (g := fun _ => (((A.card - 2 * ν : ℕ) : ℂ) ^ 2 / 2)) continuous_const c
    unfold lowTop
    rw [mint_sub s1 s2, mint_smul, mint_smul, mint_sum _ _ c1]
    congr 2
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mint_mul_const (M := fun χ => spinA A a * topProj A χ ν) (continuous_const.mul c), mint_const_mul _ c]
  have h2 : ∑ a, spinA A a * spinProj A k * spinA A a = (((k : ℝ) / 2 * ((k : ℝ) / 2 + 1) : ℝ) : ℂ) • spinProj A k := by
    rw [← ((spinProj_facts A).1 k).2.2, totSq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, spinA_spinProj, ← mul_assoc]
  rw [h1, mint_top A ν hν k hk, ← hk]
  simp only [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
  rw [h2, smul_smul, smul_smul, smul_smul, ← sub_smul]
  congr 1
  have h3 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  push_cast
  field_simp
  ring

/-- `∑_b S_b S_a S_b = (S² - 1) S_a`. -/
private lemma spin_sandwich (A : Finset V) (a : Fin 3) :
    ∑ b, spinA A b * spinA A a * spinA A b = totSq A * spinA A a - spinA A a := by
  have h01 : spinA A 0 * spinA A 1 = spinA A 1 * spinA A 0 + Complex.I • spinA A 2 := by
    rw [← sub_eq_iff_eq_add']; exact spinA_comm A 0
  have h12 : spinA A 1 * spinA A 2 = spinA A 2 * spinA A 1 + Complex.I • spinA A 0 := by
    rw [← sub_eq_iff_eq_add']; exact spinA_comm A 1
  have h20 : spinA A 2 * spinA A 0 = spinA A 0 * spinA A 2 + Complex.I • spinA A 1 := by
    rw [← sub_eq_iff_eq_add']; exact spinA_comm A 2
  have hI : ∀ X : Op V, Complex.I • Complex.I • X = -X := fun X => by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have key : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases key a with rfl | rfl | rfl <;> simp only [totSq, Fin.sum_univ_three, add_mul] <;>
    generalize spinA A 0 = x at * <;> generalize spinA A 1 = y at * <;> generalize spinA A 2 = z at *
  · change x * x * x + y * x * y + z * x * z = x * x * x + y * y * x + z * z * x - x
    have e1 : y * x * y = y * y * x + Complex.I • (y * z) := by
      rw [mul_assoc, h01, mul_add, mul_smul_comm, mul_assoc]
    have e2 : z * x * z = z * z * x - Complex.I • (z * y) := by
      rw [mul_assoc z x z, eq_sub_iff_add_eq.2 h20.symm, mul_sub, mul_smul_comm, mul_assoc]
    rw [e1, e2, h12, smul_add, hI]
    abel
  · change x * y * x + y * y * y + z * y * z = x * x * y + y * y * y + z * z * y - y
    have e1 : x * y * x = x * x * y - Complex.I • (x * z) := by
      rw [mul_assoc x y x, eq_sub_iff_add_eq.2 h01.symm, mul_sub, mul_smul_comm, mul_assoc]
    have e2 : z * y * z = z * z * y + Complex.I • (z * x) := by
      rw [mul_assoc, h12, mul_add, mul_smul_comm, mul_assoc]
    rw [e1, e2, h20, smul_add, hI]
    abel
  · change x * z * x + y * z * y + z * z * z = x * x * z + y * y * z + z * z * z - z
    have e1 : x * z * x = x * x * z + Complex.I • (x * y) := by
      rw [mul_assoc, h20, mul_add, mul_smul_comm, mul_assoc]
    have e2 : y * z * y = y * y * z - Complex.I • (y * x) := by
      rw [mul_assoc y z y, eq_sub_iff_add_eq.2 h12.symm, mul_sub, mul_smul_comm, mul_assoc]
    rw [e1, e2, h01, smul_add, hI]
    abel

private lemma mint_lowTop_one (A : Finset V) (ν : ℕ) (hν : 2 * ν ≤ A.card) (k : ℕ) (hk : k = A.card - 2 * ν) (a : Fin 3) :
    mint (fun χ => (nvec χ a : ℂ) • lowTop A ν χ) =
      ((((k : ℝ) - 2) / (((k : ℝ) + 1) * ((k : ℝ) / 2 + 1)) : ℝ) : ℂ) • (spinA A a * spinProj A k) := by
  have c : Continuous fun χ : Fin 2 → ℂ => (nvec χ a : ℂ) • topProj A χ ν := cont_smulM (cont_nvecC a) (cont_topProj A ν)
  have c1 : ∀ b, Continuous fun χ : Fin 2 → ℂ => spinA A b * ((nvec χ a : ℂ) • topProj A χ ν) * spinA A b := fun b =>
    (continuous_const.mul c).mul continuous_const
  have h0 : (fun χ => (nvec χ a : ℂ) • lowTop A ν χ) = fun χ => (2 : ℂ) • ∑ b, spinA A b * ((nvec χ a : ℂ) • topProj A χ ν) *
      spinA A b - (((A.card - 2 * ν : ℕ) : ℂ) ^ 2 / 2) • ((nvec χ a : ℂ) • topProj A χ ν) := by
    funext χ
    unfold lowTop
    simp only [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
    module
  have h1 : mint (fun χ => (nvec χ a : ℂ) • lowTop A ν χ) =
      (2 : ℂ) • ∑ b, spinA A b * mint (fun χ => (nvec χ a : ℂ) • topProj A χ ν) * spinA A b -
      (((A.card - 2 * ν : ℕ) : ℂ) ^ 2 / 2) • mint (fun χ => (nvec χ a : ℂ) • topProj A χ ν) := by
    have s1 : Continuous fun χ : Fin 2 → ℂ => (2 : ℂ) • ∑ b, spinA A b * ((nvec χ a : ℂ) • topProj A χ ν) * spinA A b :=
      cont_smulM (g := fun _ => (2 : ℂ)) continuous_const (continuous_finsetSum _ fun b _ => c1 b)
    have s2 : Continuous fun χ : Fin 2 → ℂ => (((A.card - 2 * ν : ℕ) : ℂ) ^ 2 / 2) • ((nvec χ a : ℂ) • topProj A χ ν) :=
      cont_smulM (g := fun _ => (((A.card - 2 * ν : ℕ) : ℂ) ^ 2 / 2)) continuous_const c
    rw [h0, mint_sub s1 s2, mint_smul, mint_smul, mint_sum _ _ c1]
    congr 2
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mint_mul_const (M := fun χ => spinA A b * ((nvec χ a : ℂ) • topProj A χ ν)) (continuous_const.mul c),
      mint_const_mul _ c]
  have h2 : ∑ b, spinA A b * (spinA A a * spinProj A k) * spinA A b =
      (((k : ℝ) / 2 * ((k : ℝ) / 2 + 1) - 1 : ℝ) : ℂ) • (spinA A a * spinProj A k) := by
    have e1 : ∑ b, spinA A b * (spinA A a * spinProj A k) * spinA A b =
        (∑ b, spinA A b * spinA A a * spinA A b) * spinProj A k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_assoc, mul_assoc _ (spinProj A k), spinA_spinProj, ← mul_assoc]
    rw [e1, spin_sandwich, sub_mul, (totSq_commute A a).eq, mul_assoc, ((spinProj_facts A).1 k).2.2, mul_smul_comm]
    push_cast
    module
  rw [h1, mint_top_one A ν hν k hk a, ← hk]
  simp only [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
  rw [h2, smul_smul, smul_smul, smul_smul, ← sub_smul]
  congr 1
  have h3 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  have h4 : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (k + 1))
  have h5 : ((k : ℂ) / 2 + 1) ≠ 0 := by
    have : (k : ℂ) / 2 + 1 = ((k : ℂ) + 2) / 2 := by ring
    rw [this]; exact div_ne_zero h4 two_ne_zero
  push_cast
  field_simp
  ring

/-! ### The weight of the lowered vectors -/

private lemma lowTop_nonneg (A : Finset V) {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) {ν : ℕ} (hν : 2 * ν ≤ A.card) (Ψ : Cfg V → ℂ) :
    0 ≤ quad (lowTop A ν χ) Ψ := by
  rw [lowTop_eq A hχ hν, quad_conj]
  exact (topProj_pr A hχ hν).nonneg _

/-- The sum over the sets of `ν` flipped sites, for one direction. -/
private lemma low_sum_dir (A : Finset V) (z : Dir) (ν : ℕ) (hν : 2 * ν ≤ A.card) (k : ℕ) (hk : k = A.card - 2 * ν)
    (Ψ : Cfg V → ℂ) :
    ∑ B ∈ A.powersetCard ν, partNorm A (lowVec A (z, B)) Ψ =
      ((k : ℝ) + 1) / (k : ℝ) ^ 2 * quad (lowTop A ν (dirVec z)) Ψ := by
  have h1 : ∀ B ∈ A.powersetCard ν, partNorm A (lowVec A (z, B)) Ψ =
      1 / (k : ℝ) ^ 2 * partNorm A (cellVec A (z, B)) (raise A (dirVec z) *ᵥ Ψ) := by
    intro B hB
    have h2 := (Finset.mem_powersetCard.1 hB).2
    have h3 : lowVec A (z, B) = fun σ => ((k : ℂ))⁻¹ * (lowerOp A (dirVec z) *ᵥ cellVec A (z, B)) σ := by
      unfold lowVec
      simp only [h2, ← hk]
      rfl
    rw [h3, partNorm_smul_fun, partNorm_op (supp_lowerOp A _), lowerOp_eq, star_star]
    congr 1
    rw [norm_inv, Complex.norm_natCast]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_partNorm_cellVec A z ν hν, ← hk, lowTop_eq A (dirVec_unit z) hν,
    quad_conj]
  ring

theorem measurable_lowVec (A : Finset V) (σ : Cfg V) : Measurable fun p : Label V => lowVec A p σ := by
  have h1 : ∀ σ τ : Cfg V, Measurable fun p : Label V => lowerOp A (dirVec p.1) σ τ := by
    intro σ τ
    have h2 : Continuous fun χ : Fin 2 → ℂ => lowerOp A χ σ τ := by
      unfold lowerOp
      simp only [Matrix.sum_apply]
      refine continuous_finsetSum _ fun y _ => ?_
      simp only [siteOp, Matrix.of_apply]
      by_cases h : ∀ w, w ≠ y → σ w = τ w
      · simp only [ite_eq_left h, Matrix.vecMulVec_apply, Pi.star_apply]
        refine Continuous.mul ?_ (continuous_star.comp (continuous_apply _))
        have h3 : Continuous fun χ : Fin 2 → ℂ => perp χ := by
          unfold perp
          refine continuous_pi fun i => ?_
          fin_cases i
          · exact (Complex.continuous_conj.comp (continuous_apply 1)).neg
          · exact Complex.continuous_conj.comp (continuous_apply 0)
        exact (continuous_apply _).comp h3
      · simp only [ite_eq_right h]
        exact continuous_const
    exact h2.measurable.comp (measurable_dirVec.comp measurable_fst)
  unfold lowVec
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  refine Measurable.mul ?_ (Finset.measurable_sum _ fun τ _ => (h1 σ τ).mul (measurable_cellVec_label A τ))
  have h3 : Measurable fun B : Finset V => (((A.card - 2 * B.card : ℕ) : ℂ))⁻¹ := measurable_from_top
  exact h3.comp measurable_snd

theorem lowVec_congr (A : Finset V) (p : Label V) (σ τ : Cfg V) (h : ∀ y ∈ A, σ y = τ y) : lowVec A p σ = lowVec A p τ := by
  have h1 : Ind A (cellVec A p) := fun σ τ h => cellVec_congr A p σ τ h
  have h2 := ind_mulVec (fun y hy m => siteOp_comm_lowerOp hy m (dirVec p.1)) h1 σ τ h
  unfold lowVec
  simp only [Pi.smul_apply, h2]

theorem lowVec_bounded (A : Finset V) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : Label V) (σ : Cfg V), ‖lowVec A p σ‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := cellVec_bounded A
  have h0 : ∀ (z : Dir) (i : Fin 2), ‖dirVec z i‖ ≤ 1 := fun z i => by
    have h := dirVec_mem z
    rw [mem_closedBall_zero_iff] at h
    exact (norm_le_pi_norm _ i).trans h
  have h1 : ∀ (z : Dir) (i : Fin 2), ‖perp (dirVec z) i‖ ≤ 1 := fun z i => by
    fin_cases i
    · change ‖-conj (dirVec z 1)‖ ≤ 1
      rw [norm_neg, RCLike.norm_conj]; exact h0 z 1
    · change ‖conj (dirVec z 0)‖ ≤ 1
      rw [RCLike.norm_conj]; exact h0 z 0
  have h2 : ∀ (z : Dir) (σ τ : Cfg V), ‖lowerOp A (dirVec z) σ τ‖ ≤ A.card := by
    intro z σ τ
    unfold lowerOp
    rw [Matrix.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    have h3 : ∀ y ∈ A, ‖siteOp y (Matrix.vecMulVec (perp (dirVec z)) (star (dirVec z))) σ τ‖ ≤ 1 := by
      intro y _
      simp only [siteOp, Matrix.of_apply]
      split_ifs
      · rw [Matrix.vecMulVec_apply, norm_mul, Pi.star_apply, norm_star]
        exact mul_le_one₀ (h1 z _) (norm_nonneg _) (h0 z _)
      · simp
    refine (Finset.sum_le_sum h3).trans ?_
    simp
  refine ⟨(Fintype.card (Cfg V) : ℝ) * (A.card * M), by positivity, fun p σ => ?_⟩
  unfold lowVec
  rw [Pi.smul_apply, norm_smul, norm_inv, Complex.norm_natCast]
  have h4 : ‖(lowerOp A (dirVec p.1) *ᵥ cellVec A p) σ‖ ≤ (Fintype.card (Cfg V) : ℝ) * (A.card * M) := by
    simp only [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun τ _ => ?_).trans (le_of_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ])))
    rw [norm_mul]
    exact mul_le_mul (h2 _ _ _) (hM _ _) (norm_nonneg _) (Nat.cast_nonneg _)
  have h5 : (((A.card - 2 * p.2.card : ℕ) : ℝ))⁻¹ ≤ 1 := by
    rcases Nat.eq_zero_or_pos (A.card - 2 * p.2.card) with h | h
    · rw [h]; simp
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast h)
  calc _ ≤ 1 * ((Fintype.card (Cfg V) : ℝ) * (A.card * M)) := mul_le_mul h5 h4 (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- **Lemma D.1 (a)** for one cell. -/
theorem low_size (A : Finset V) (hA : 4 ≤ A.card) (Ψ : Cfg V → ℂ) :
    Integrable (fun p : Label V => if p.2 ⊆ A ∧ 4 * p.2.card ≤ A.card then partNorm A (lowVec A p) Ψ else 0)
      (labelMeasure V) ∧
    ∫ p : Label V, (if p.2 ⊆ A ∧ 4 * p.2.card ≤ A.card then partNorm A (lowVec A p) Ψ else 0) ∂labelMeasure V ≤
      2 / (A.card : ℝ) * sqn Ψ := by
  have hmem : ∀ ν ∈ few A, 4 * ν ≤ A.card := fun ν hν => (Finset.mem_filter.1 hν).2
  obtain ⟨h1, h2⟩ := label_bound A A (lowVec A) (measurable_lowVec A) Ψ
    (fun ν χ => (((A.card - 2 * ν : ℕ) : ℝ) + 1) / ((A.card - 2 * ν : ℕ) : ℝ) ^ 2 * quad (lowTop A ν χ) Ψ)
    (fun ν => continuous_const.mul (cont_quad (cont_lowTop A ν) Ψ))
    (fun ν hν z => (low_sum_dir A z ν (by have := hmem ν hν; omega) _ rfl Ψ).le)
  refine ⟨h1, h2.trans ?_⟩
  have hn : (4 : ℝ) ≤ A.card := by exact_mod_cast hA
  have hn0 : (0 : ℝ) < A.card := by linarith
  have hterm : ∀ ν ∈ few A, ∫ z, (((A.card - 2 * ν : ℕ) : ℝ) + 1) / ((A.card - 2 * ν : ℕ) : ℝ) ^ 2 *
      quad (lowTop A ν (dirVec z)) Ψ ∂dirMeasure ≤ 2 / (A.card : ℝ) * quad (spinProj A (A.card - 2 * ν)) Ψ := by
    intro ν hν
    have h4 := hmem ν hν
    rw [integral_const_mul, int_dir (cont_lowTop A ν), mint_lowTop A ν (by omega) _ rfl, quad_smul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ ((spinProj_pr _ _).nonneg Ψ)
    have h3 : (A.card : ℝ) ≤ 2 * ((A.card - 2 * ν : ℕ) : ℝ) := by exact_mod_cast (by omega : A.card ≤ 2 * (A.card - 2 * ν))
    generalize ((A.card - 2 * ν : ℕ) : ℝ) = x at h3 ⊢
    have hx : 0 < x := by linarith
    have e : (x + 1) / x ^ 2 * (x / (x + 1)) = 1 / x := by field_simp
    rw [e, div_le_div_iff₀ hx hn0]
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_few_sqn A Ψ) (by positivity)

end HubbardPlane
