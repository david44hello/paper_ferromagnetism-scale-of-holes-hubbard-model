-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.HubLocal.Window
public import HubbardCoexistence.Phys.Bridge
public import HubbardCoexistence.Phys.PhaseDefs
import Mathlib

/-!
# Complex vectors and the matrix elements of the window operators

`cf M X` is the expectation of the real matrix `M` in the complex vector `X`.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.HubLocal

open Rot
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

section Forms

variable {κ : Type*} [Fintype κ]

/-- Expectation of a real matrix in a complex vector. -/
def cf (M : Matrix κ κ ℝ) (X : κ → ℂ) : ℂ :=
  ∑ c', ∑ c, (M c' c : ℂ) * (starRingEnd ℂ (X c') * X c)

/-- Real part of a vector. -/
def reV (X : κ → ℂ) (c : κ) : ℝ := (X c).re

/-- Imaginary part of a vector. -/
def imV (X : κ → ℂ) (c : κ) : ℝ := (X c).im

lemma nsq_reim (X : κ → ℂ) : nsq X = nsq (reV X) + nsq (imV X) := by
  unfold nsq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [reV, imV, Real.norm_eq_abs, sq_abs]
  ring

lemma sum_weight_reim (w : κ → ℝ) (X : κ → ℂ) :
    ∑ c, w c * ‖X c‖ ^ 2 = ∑ c, w c * reV X c ^ 2 + ∑ c, w c * imV X c ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [reV, imV]
  ring

lemma qf_reim (M : κ → κ → ℝ) (X : κ → ℂ) : qf M X = qf M (reV X) + qf M (imV X) := by
  unfold qf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [reV, imV, Complex.inner, RCLike.inner_apply, conj_trivial, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

lemma cf_re (M : Matrix κ κ ℝ) (X : κ → ℂ) : (cf M X).re = qf M X := by
  unfold cf qf
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

lemma cf_re' (M : Matrix κ κ ℝ) (X : κ → ℂ) :
    (cf M X).re = bf M (reV X) (reV X) + bf M (imV X) (imV X) := by
  unfold cf
  rw [bf_eq_sum, bf_eq_sum, ← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [reV, imV, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma cf_im (M : Matrix κ κ ℝ) (X : κ → ℂ) :
    (cf M X).im = bf M (reV X) (imV X) - bf M (imV X) (reV X) := by
  unfold cf
  rw [bf_eq_sum, bf_eq_sum, ← Finset.sum_sub_distrib, Complex.im_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [← Finset.sum_sub_distrib, Complex.im_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [reV, imV, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma cf_sub (M N : Matrix κ κ ℝ) (X : κ → ℂ) : cf (M - N) X = cf M X - cf N X := by
  unfold cf
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.sub_apply]
  push_cast; ring

lemma cf_congr_supp {M N : Matrix κ κ ℝ} {P : κ → Prop} {X : κ → ℂ} (hX : SuppOn P X)
    (h : ∀ c' c, P c' → P c → M c' c = N c' c) : cf M X = cf N X := by
  unfold cf
  refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => ?_
  by_cases h1 : P c'
  · by_cases h2 : P c
    · rw [h c' c h1 h2]
    · simp [hX c h2]
  · simp [hX c' h1]

/-- Operator norm bound. -/
lemma norm_cf_le [DecidableEq κ] (M : Matrix κ κ ℝ) (X : κ → ℂ) : ‖cf M X‖ ≤ 2 * ‖M‖ * nsq X := by
  have h1 := Complex.norm_le_abs_re_add_abs_im (cf M X)
  rw [cf_re', cf_im] at h1
  have a1 := abs_bf_le M (reV X) (reV X) one_pos
  have a2 := abs_bf_le M (imV X) (imV X) one_pos
  have a3 := abs_bf_le M (reV X) (imV X) one_pos
  have a4 := abs_bf_le M (imV X) (reV X) one_pos
  have b1 := abs_add_le (bf M (reV X) (reV X)) (bf M (imV X) (imV X))
  have b2 := abs_sub (bf M (reV X) (imV X)) (bf M (imV X) (reV X))
  rw [nsq_reim]
  linarith

/-- Schur bound for a signed partial injection that stays in the set `T`. -/
lemma norm_cf_le_of_injective (E : Matrix κ κ ℝ) (T : κ → Prop) [DecidablePred T]
    (h1 : ∀ c' c, |E c' c| ≤ 1) (h2 : ∀ c' c, E c' c ≠ 0 → T c' ∧ T c)
    (h3 : ∀ c' c d, E c' c ≠ 0 → E c' d ≠ 0 → c = d) (h4 : ∀ c' d c, E c' c ≠ 0 → E d c ≠ 0 → c' = d)
    (X : κ → ℂ) : ‖cf E X‖ ≤ ∑ c, if T c then ‖X c‖ ^ 2 else 0 := by
  classical
  have key : ∀ f : κ → ℝ, (∀ c, |f c| ≤ 1) → (∀ c d, f c ≠ 0 → f d ≠ 0 → c = d) → ∀ p : Prop,
      [Decidable p] → (∀ c, f c ≠ 0 → p) → ∑ c, |f c| ≤ if p then 1 else 0 := by
    intro f hf hi p _ hp
    by_cases h : ∃ c, f c ≠ 0
    · obtain ⟨c, hc⟩ := h
      rw [ite_eq_left (hp c hc), Finset.sum_eq_single c]
      · exact hf c
      · intro d _ hd
        by_contra h0
        exact hd (hi d c (fun h => h0 (by rw [h, abs_zero])) hc)
      · simp
    · push Not at h
      rw [Finset.sum_eq_zero fun c _ => by rw [h c, abs_zero]]
      split_ifs <;> norm_num
  have hs := abs_qf_le_of_row_sum (fun c' c => |E c' c|) (fun c => if T c then 1 else 0)
    (fun c => ‖X c‖)
    (fun c' => by
      simp only [abs_abs]
      exact key (E c') (h1 c') (fun c d => h3 c' c d) (T c') fun c hc => (h2 c' c hc).1)
    (fun c => by
      simp only [abs_abs]
      exact key (fun c' => E c' c) (fun c' => h1 c' c) (fun c' d => h4 c' d c) (T c)
        fun c' hc => (h2 c' c hc).2)
  have e : ‖cf E X‖ ≤ qf (fun c' c => |E c' c|) fun c => ‖X c‖ := by
    unfold cf qf
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c' _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  refine e.trans ((le_abs_self _).trans (hs.trans (le_of_eq ?_)))
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

end Forms

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The rotation -/

lemma bf_rotM' (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    (A : Matrix (TagConf V) (TagConf V) ℝ) (φ ψ : TagConf V → ℝ) :
    bf A (rotE s G U φ) (rotE s G U ψ) = bf (cexp (U⁻¹ • genM s G) A 1) φ ψ := by
  have h : cexp (U⁻¹ • genM s G) A 1 = (rotM s G U)ᵀ * A * rotM s G U := by
    rw [rotM_transpose]; rfl
  rw [h, rotE_apply, rotE_apply, bf, bf, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec φ, Matrix.vecMul_transpose]

/-- Expectations in a rotated complex vector. -/
lemma cf_rot (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    (A : Matrix (TagConf V) (TagConf V) ℝ) {X Y : TagConf V → ℂ}
    (h1 : reV X = rotE s G U (reV Y)) (h2 : imV X = rotE s G U (imV Y)) :
    cf A X = cf (cexp (U⁻¹ • genM s G) A 1) Y := by
  apply Complex.ext
  · rw [cf_re', cf_re', h1, h2, bf_rotM', bf_rotM']
  · rw [cf_im, cf_im, h1, h2, bf_rotM', bf_rotM']

/-! ### Fock vectors as vectors on configurations without marks -/

/-- A Fock vector, extended by zero to configurations with marks. -/
def lift (ψ : Conf V → ℂ) (c : TagConf V) : ℂ := if c.1 = ∅ then ψ c.2 else 0

lemma sum_lift (F : TagConf V → ℂ → ℂ) (hF : ∀ c, F c 0 = 0) (ψ : Conf V → ℂ) :
    ∑ c, F c (lift ψ c) = ∑ S, F (∅, S) (ψ S) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ∅]
  · exact Finset.sum_congr rfl fun S _ => by simp [lift]
  · intro Y _ hY
    exact Finset.sum_eq_zero fun S _ => by simp [lift, hY, hF]
  · simp

lemma spinUnit_apply (z : V) (τ σ : Fin 2) (χ : Fock (V × Fin 2)) (S : Conf V) :
    spinUnit z τ σ χ S = if Single z τ S then
      (hopAmp (stdSign (V × Fin 2)) (z, σ) (z, τ) S : ℂ) * χ (hopTo (z, σ) (z, τ) S) else 0 := by
  unfold spinUnit
  rw [Module.End.mul_apply, singleOp_apply]
  have hocc : siteOcc S z * (2 - siteOcc S z) = if (z, 0) ∈ S ↔ (z, 1) ∈ S then 0 else 1 := by
    unfold siteOcc
    rw [Fin.sum_univ_two]
    by_cases h0 : (z, (0 : Fin 2)) ∈ S <;> by_cases h1 : (z, (1 : Fin 2)) ∈ S <;> simp [h0, h1] <;>
      norm_num
  have hdef : ((z, 0) ∈ S ↔ (z, 1) ∈ S) ↔ ((z, τ) ∈ S ↔ (z, 1 - τ) ∈ S) := Rot.isDefect_iff τ S z
  rw [hocc]
  by_cases hτ : τ = σ
  · subst hτ
    rw [create_annihilate_self_apply, hopAmp_self]
    by_cases h : Single z τ S
    · rw [ite_eq_left h, ite_eq_left h.1, hopTo_self h.1, ite_eq_right]
      · simp
      · rw [hdef]; exact fun h' => h.2 (h'.mp h.1)
    · rw [ite_eq_right h]
      by_cases h1 : (z, τ) ∈ S
      · have h2 : (z, 1 - τ) ∈ S := by
          by_contra h2; exact h ⟨h1, h2⟩
        rw [ite_eq_left (hdef.mpr (iff_of_true h1 h2)), zero_mul]
      · rw [ite_eq_right h1, mul_zero]
  · have hne : ((z, τ) : V × Fin 2) ≠ (z, σ) := fun h => hτ (Prod.ext_iff.mp h).2
    have hσ : σ = 1 - τ := (fin2_cases τ σ).elim (fun h => absurd h hτ) fun h => h.2
    rw [create_annihilate_apply hne]
    by_cases h : Single z τ S
    · have h2 : (z, σ) ∉ S := hσ ▸ h.2
      have h3 : ¬((z, 0) ∈ S ↔ (z, 1) ∈ S) := by
        rw [hdef]; exact fun h' => h.2 (h'.mp h.1)
      rw [ite_eq_left h, ite_eq_right h3, one_mul, ite_eq_left ⟨h.1, h2⟩]
    · rw [ite_eq_right h, ite_eq_right (c := (z, τ) ∈ S ∧ (z, σ) ∉ S), mul_zero]
      rw [hσ]; exact h

/-- The matrix unit of a spin on amplitudes. -/
lemma lift_spinUnit (z : V) (τ σ : Fin 2) (χ : Fock (V × Fin 2)) (c' : TagConf V) :
    lift (spinUnit z τ σ χ) c' =
      ∑ c, (siteM (stdSign (V × Fin 2)) z τ σ c' c : ℂ) * lift χ c := by
  have h1 : ∀ c, siteM (stdSign (V × Fin 2)) z τ σ c' c = if Single z τ c'.2 ∧
      c = flipMap z σ τ c' then hopAmp (stdSign (V × Fin 2)) (z, σ) (z, τ) c'.2 else 0 := by
    intro c
    have := congrFun (congrFun (siteM_transpose (stdSign (V × Fin 2)) z σ τ) c') c
    rw [← this, Matrix.transpose_apply, siteM_apply]
  simp_rw [h1]
  by_cases h : Single z τ c'.2
  · rw [Finset.sum_eq_single (flipMap z σ τ c')]
    · rw [ite_eq_left ⟨h, rfl⟩]
      unfold lift
      rw [spinUnit_apply, ite_eq_left h]
      by_cases h0 : c'.1 = ∅ <;> simp [flipMap, h0]
    · intro c _ hc
      rw [ite_eq_right fun h' => hc h'.2]; simp
    · simp
  · rw [Finset.sum_eq_zero fun c _ => by rw [ite_eq_right fun h' => h h'.1]; simp]
    unfold lift
    rw [spinUnit_apply, ite_eq_right h, ite_self]

lemma lift_prod {ι : Type*} (z : ι → V) (τ σ : ι → Fin 2) (l : List ι) (χ : Fock (V × Fin 2))
    (c' : TagConf V) :
    lift ((l.map fun i => spinUnit (z i) (τ i) (σ i)).prod χ) c' =
      ∑ c, (winM (stdSign (V × Fin 2)) z τ σ l c' c : ℂ) * lift χ c := by
  induction l generalizing c' with
  | nil =>
    rw [List.map_nil, List.prod_nil, Module.End.one_apply, Finset.sum_eq_single c']
    · simp [winM]
    · intro c _ hc; simp [winM, Ne.symm hc]
    · simp
  | cons i l ih =>
    have e : winM (stdSign (V × Fin 2)) z τ σ (i :: l) =
        siteM (stdSign (V × Fin 2)) (z i) (τ i) (σ i) * winM (stdSign (V × Fin 2)) z τ σ l := by
      simp [winM]
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, lift_spinUnit, e]
    simp_rw [ih, Finset.mul_sum, Matrix.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    push_cast; ring

/-- Expectation of a product of matrix units in a Fock vector. -/
theorem inner_prod_spinUnit {ι : Type*} (z : ι → V) (τ σ : ι → Fin 2) (l : List ι)
    (ψ : Fock (V × Fin 2)) :
    ⟪ψ, (l.map fun i => spinUnit (z i) (τ i) (σ i)).prod ψ⟫_ℂ =
      cf (winM (stdSign (V × Fin 2)) z τ σ l) (lift ψ) := by
  have h1 : cf (winM (stdSign (V × Fin 2)) z τ σ l) (lift ψ) =
      ∑ c', starRingEnd ℂ (lift ψ c') *
        lift ((l.map fun i => spinUnit (z i) (τ i) (σ i)).prod ψ) c' := by
    unfold cf
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [lift_prod, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [h1, PiLp.inner_apply]
  rw [sum_lift (fun c a => starRingEnd ℂ a * lift ((l.map fun i => spinUnit (z i) (τ i) (σ i)).prod ψ) c)
    (fun c => by simp)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [RCLike.inner_apply, mul_comm]
  simp [lift]

/-- Trace against the density operator of a vector. -/
theorem trace_pureOp {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Module.End ℂ (Fock ι)) (ψ : Fock ι) :
    LinearMap.trace ℂ (Fock ι) (B * pureOp ψ) = ⟪ψ, B ψ⟫_ℂ := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Finset ι) ℂ)]
  have h : ∀ i, (B * pureOp ψ) i = ⟪ψ, i⟫_ℂ • B ψ := fun i => by
    rw [Module.End.mul_apply]
    change B (⟪ψ, i⟫_ℂ • ψ) = _
    rw [map_smul]
  simp_rw [h, inner_smul_right]
  exact (EuclideanSpace.basisFun (Finset ι) ℂ).sum_inner_mul_inner ψ (B ψ)

end HubbardCoexistence.Phys.HubLocal
