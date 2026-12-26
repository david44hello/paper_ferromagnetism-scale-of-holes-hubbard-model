-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Measurement.Scalar
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib

/-! # Finite Fourier transform of a vector-valued function of several cyclic variables -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Measurement

open scoped BigOperators InnerProductSpace ComplexConjugate

variable {N : ℕ} [NeZero N] {I : Type*} [Fintype I] [DecidableEq I]
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The character `exp (2 π i ω · a / N)`. -/
def phase (ω a : I → ZMod N) : ℂ := ZMod.stdAddChar (∑ i, ω i * a i)

omit [DecidableEq I] in
lemma phase_add (ω a b : I → ZMod N) : phase ω (a + b) = phase ω a * phase ω b := by
  unfold phase
  rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply, mul_add]

omit [DecidableEq I] in
lemma phase_neg (ω a : I → ZMod N) : phase ω (-a) = conj (phase ω a) := by
  unfold phase
  rw [← AddChar.map_neg_eq_conj, ← Finset.sum_neg_distrib]
  simp only [Pi.neg_apply, mul_neg]

lemma phase_single (ω : I → ZMod N) (i : I) : phase ω (Pi.single i 1) = ZMod.stdAddChar (ω i) := by
  unfold phase
  congr 1
  rw [Finset.sum_eq_single i] <;> simp +contextual

lemma sum_prod_cyc (f : I → ZMod N → ℂ) : ∑ ω : I → ZMod N, ∏ i, f i (ω i) = ∏ i, ∑ t, f i t := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

omit [Fintype I] [DecidableEq I] in
lemma stdAddChar_sum {ι : Type*} [Fintype ι] (g : ι → ZMod N) :
    (ZMod.stdAddChar (∑ i, g i) : ℂ) = ∏ i, (ZMod.stdAddChar (g i) : ℂ) := by
  classical
  have key : ∀ s : Finset ι, (ZMod.stdAddChar (∑ i ∈ s, g i) : ℂ) =
      ∏ i ∈ s, (ZMod.stdAddChar (g i) : ℂ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]
  exact key _

lemma sum_phase (b : I → ZMod N) :
    ∑ ω : I → ZMod N, phase ω b = if b = 0 then (N : ℂ) ^ Fintype.card I else 0 := by
  have h1 : ∀ ω : I → ZMod N, phase ω b = ∏ i, (ZMod.stdAddChar (ω i * b i) : ℂ) := fun ω => by
    unfold phase
    exact stdAddChar_sum _
  simp_rw [h1]
  rw [sum_prod_cyc fun i t => (ZMod.stdAddChar (t * b i) : ℂ)]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
  split_ifs with h
  · subst h; simp [ZMod.card]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [ite_eq_right (show ¬b i = 0 from hi), Nat.cast_zero])

/-- Normalized Fourier transform. -/
def four (f : (I → ZMod N) → E) (ω : I → ZMod N) : E :=
  (((Real.sqrt ((N : ℝ) ^ Fintype.card I))⁻¹ : ℝ) : ℂ) • ∑ a, phase ω (-a) • f a

/-- Parseval's identity. -/
lemma sum_inner_four (f g : (I → ZMod N) → E) :
    ∑ ω, ⟪four f ω, four g ω⟫_ℂ = ∑ a, ⟪f a, g a⟫_ℂ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set c : ℝ := (Real.sqrt ((N : ℝ) ^ Fintype.card I))⁻¹ with hc
  have hc2 : (c : ℂ) * c * (N : ℂ) ^ Fintype.card I = 1 := by
    have : c * c * (N : ℝ) ^ Fintype.card I = 1 := by
      rw [hc, ← mul_inv, Real.mul_self_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
    exact_mod_cast this
  have h1 : ∀ ω, ⟪four f ω, four g ω⟫_ℂ =
      ∑ a, ∑ b, (c : ℂ) * c * ⟪f a, g b⟫_ℂ * phase ω (a - b) := by
    intro ω
    unfold four
    rw [← hc, inner_smul_left, inner_smul_right, sum_inner, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [inner_smul_left, inner_smul_right, phase_neg ω a, Complex.conj_conj, sub_eq_add_neg,
      phase_add, Complex.conj_ofReal]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_phase, sub_eq_zero]
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left rfl]
    linear_combination ⟪f a, g a⟫_ℂ * hc2
  · intro b _ hb; rw [ite_eq_right (Ne.symm hb), mul_zero]
  · simp

lemma sum_norm_four (f : (I → ZMod N) → E) : ∑ ω, ‖four f ω‖ ^ 2 = ∑ a, ‖f a‖ ^ 2 := by
  have h := sum_inner_four f f
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

lemma map_four (L : E →L[ℂ] F) (f : (I → ZMod N) → E) (ω : I → ZMod N) :
    L (four f ω) = four (fun a => L (f a)) ω := by
  unfold four
  simp only [map_smul, map_sum]

lemma four_sum {ι : Type*} (s : Finset ι) (f : ι → (I → ZMod N) → E) (ω : I → ZMod N) :
    four (fun a => ∑ j ∈ s, f j a) ω = ∑ j ∈ s, four (f j) ω := by
  unfold four
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]

/-- Multiplication by a character is a shift. -/
lemma four_shift (f : (I → ZMod N) → E) (ω : I → ZMod N) (i : I) :
    four (fun a => f (a + Pi.single i 1)) ω = (ZMod.stdAddChar (ω i) : ℂ) • four f ω := by
  unfold four
  rw [smul_comm]
  congr 1
  rw [← (Equiv.subRight (Pi.single i (1 : ZMod N))).sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [neg_sub, sub_eq_add_neg, phase_add, phase_single, smul_smul]

/-- Product of the sine weights. -/
def wt (a : I → ZMod N) : ℝ := ∏ i, sineWt (a i)

lemma sum_prod_cyc_real (f : I → ZMod N → ℝ) :
    ∑ ω : I → ZMod N, ∏ i, f i (ω i) = ∏ i, ∑ t, f i t := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma sum_wt_sq (hN : 2 ≤ N) : ∑ a : I → ZMod N, wt a ^ 2 = 1 := by
  unfold wt
  simp_rw [← Finset.prod_pow]
  rw [sum_prod_cyc_real fun _ t => sineWt t ^ 2]
  simp [sum_sineWt_sq hN]

lemma wt_shift_eq_zero {a : I → ZMod N} {i : I} (h : ¬(a i).val + 1 < N) :
    wt (a + Pi.single i 1) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [Pi.add_apply, Pi.single_eq_same]
  exact sineWt_add_one_eq_zero h

lemma sum_wt_shift (hN : 2 ≤ N) (i : I) :
    ∑ a : I → ZMod N, wt a * wt (a + Pi.single i 1) = Real.cos (Real.pi / N) := by
  unfold wt
  simp_rw [← Finset.prod_mul_distrib, Pi.add_apply]
  rw [sum_prod_cyc_real fun j t => sineWt t * sineWt (t + (Pi.single i 1 : I → ZMod N) j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_eq_one, mul_one]
  · simp only [Pi.single_eq_same]
    exact sum_sineWt_shift hN
  · intro j hj
    rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
    simp_rw [add_zero, ← sq]
    exact sum_sineWt_sq hN

end HubbardCoexistence.Phys.Measurement
