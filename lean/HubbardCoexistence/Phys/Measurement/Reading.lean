-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Measurement.Unitary
public import HubbardCoexistence.Phys.Measurement.Fourier
import Mathlib

/-! # Joint measurement of commuting operators with finitely many outcomes

For commuting self-adjoint `A i` with `0 ≤ A i ≤ 1` the outcome `ω` acts by the Fourier transform of
`a ↦ wt a • exp (i ∑ a_i A_i)`.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Measurement

open scoped BigOperators InnerProductSpace ComplexConjugate

section Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma inner_self_ofReal (x : E) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- Pythagoras for eigenvectors with distinct real eigenvalues. -/
lemma norm_sum_eigen [CompleteSpace E] {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) (s : Finset ℝ) (y : ℝ → E)
    (hy : ∀ μ ∈ s, T (y μ) = (μ : ℂ) • y μ) : ‖∑ μ ∈ s, y μ‖ ^ 2 = ∑ μ ∈ s, ‖y μ‖ ^ 2 := by
  have horth : ∀ μ ∈ s, ∀ ν ∈ s, ν ≠ μ → ⟪y μ, y ν⟫_ℂ = 0 := by
    intro μ hμ ν hν hne
    have h1 : ⟪T (y μ), y ν⟫_ℂ = ⟪y μ, T (y ν)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hT.star_eq]
    rw [hy μ hμ, hy ν hν, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
    have h2 : ((ν : ℂ) - μ) * ⟪y μ, y ν⟫_ℂ = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (by exact_mod_cast sub_eq_zero.mp h) hne
    · exact h
  have h : ⟪∑ μ ∈ s, y μ, ∑ μ ∈ s, y μ⟫_ℂ = ∑ μ ∈ s, ⟪y μ, y μ⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [inner_sum, Finset.sum_eq_single_of_mem μ hμ fun ν hν hne => horth μ hμ ν hν hne]
  simp_rw [inner_self_ofReal] at h
  exact_mod_cast h

/-- Decomposition of a vector into eigenvectors with distinct real eigenvalues. -/
lemma exists_eigen_split [FiniteDimensional ℂ E] {T : E →L[ℂ] E} (hT : (T : E →ₗ[ℂ] E).IsSymmetric)
    (ψ : E) : ∃ (s : Finset ℝ) (y : ℝ → E), (∀ μ, T (y μ) = (μ : ℂ) • y μ) ∧ ∑ μ ∈ s, y μ = ψ := by
  classical
  let b := hT.eigenvectorBasis rfl
  let lam := hT.eigenvalues rfl
  refine ⟨Finset.univ.image lam, fun μ => ∑ j, if lam j = μ then ⟪b j, ψ⟫_ℂ • b j else 0, ?_, ?_⟩
  · intro μ
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [map_smul]
      have := hT.apply_eigenvectorBasis rfl j
      rw [← h, smul_comm]
      congr 1
    · simp
  · rw [Finset.sum_comm]
    conv_rhs => rw [← b.sum_repr ψ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq]
    simp [b.repr_apply_apply]

end Spectral

variable {N : ℕ} [NeZero N] {I : Type*} [Fintype I] [DecidableEq I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

section Def

variable [CompleteSpace E]

/-- The generator `∑ a_i A_i`. -/
def gen (A : I → E →L[ℂ] E) (a : I → ZMod N) : E →L[ℂ] E := ∑ i, (a i).val • A i

/-- The unnormalized amplitude of the outcome `ω`. -/
def meas (A : I → E →L[ℂ] E) (ω : I → ZMod N) (ψ : E) : E :=
  four (fun a => (wt a : ℂ) • expI (gen A a) ψ) ω

variable {A : I → E →L[ℂ] E}

omit [DecidableEq I] in
omit [NeZero N] in
lemma gen_selfAdjoint (hA : ∀ i, IsSelfAdjoint (A i)) (a : I → ZMod N) : IsSelfAdjoint (gen A a) := by
  unfold gen
  exact sum_mem (S := selfAdjoint (E →L[ℂ] E)) fun i _ => nsmul_mem (S := selfAdjoint (E →L[ℂ] E)) (hA i) _

omit [DecidableEq I] [NeZero N] [CompleteSpace E] in
lemma commute_gen {Z : E →L[ℂ] E} (h : ∀ i, Commute Z (A i)) (a : I → ZMod N) : Commute Z (gen A a) :=
  Commute.sum_right _ _ _ fun i _ => (h i).smul_right _

omit [CompleteSpace E] [NeZero N] in
lemma gen_shift (hN : 2 ≤ N) {a : I → ZMod N} {i : I} (h : (a i).val + 1 < N) :
    gen A (a + Pi.single i 1) = gen A a + A i := by
  have : Fact (1 < N) := ⟨hN⟩
  unfold gen
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ (fun i => (a i).val • A i)
    (Finset.mem_univ i), Pi.add_apply, Pi.single_eq_same,
    ZMod.val_add_of_lt (by rwa [ZMod.val_one]), ZMod.val_one, add_smul, one_smul]
  rw [Finset.sum_congr rfl fun j hj => by
    rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]]
  abel

omit [CompleteSpace E] in
lemma meas_sum {ι : Type*} (s : Finset ι) (f : ι → E) (ω : I → ZMod N) :
    meas A ω (∑ j ∈ s, f j) = ∑ j ∈ s, meas A ω (f j) := by
  unfold meas
  rw [← four_sum]
  congr 1
  funext a
  rw [map_sum, Finset.smul_sum]

omit [CompleteSpace E] in
lemma meas_smul (c : ℂ) (φ : E) (ω : I → ZMod N) : meas A ω (c • φ) = c • meas A ω φ := by
  simp only [meas, four, map_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  ring

lemma commute_meas {Z : E →L[ℂ] E} (h : ∀ i, Commute Z (A i)) (ω : I → ZMod N) (ψ : E) :
    Z (meas A ω ψ) = meas A ω (Z ψ) := by
  unfold meas
  rw [map_four]
  congr 1
  funext a
  rw [map_smul]
  congr 1
  exact congrArg (fun T : E →L[ℂ] E => T ψ) (commute_expI (commute_gen h a)).eq

omit [CompleteSpace E] in
/-- Any quadratic cost is averaged over the group elements. -/
lemma sum_norm_map_meas {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (L : E →L[ℂ] F)
    (ψ : E) : ∑ ω : I → ZMod N, ‖L (meas A ω ψ)‖ ^ 2 =
      ∑ a : I → ZMod N, wt a ^ 2 * ‖L (expI (gen A a) ψ)‖ ^ 2 := by
  unfold meas
  simp_rw [map_four, sum_norm_four, map_smul, norm_smul, mul_pow]
  simp

lemma sum_norm_meas (hN : 2 ≤ N) (hA : ∀ i, IsSelfAdjoint (A i)) (ψ : E) :
    ∑ ω : I → ZMod N, ‖meas A ω ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have := sum_norm_map_meas (N := N) (A := A) (ContinuousLinearMap.id ℂ E) ψ
  simp only [ContinuousLinearMap.id_apply] at this
  rw [this]
  simp_rw [norm_expI_apply (gen_selfAdjoint hA _)]
  rw [← Finset.sum_mul, sum_wt_sq hN, one_mul]

/-- First harmonic of the outcome distribution on an eigenvector. -/
lemma sum_char_meas (hN : 2 ≤ N) (hA : ∀ i, IsSelfAdjoint (A i)) (hc : ∀ i j, Commute (A i) (A j))
    {i : I} {φ : E} {μ : ℝ} (hφ : A i φ = (μ : ℂ) • φ) :
    ∑ ω : I → ZMod N, (ZMod.stdAddChar (ω i) : ℂ) * (‖meas A ω φ‖ ^ 2 : ℝ) =
      Real.cos (Real.pi / N) * Complex.exp (μ * Complex.I) * (‖φ‖ ^ 2 : ℝ) := by
  set f : (I → ZMod N) → E := fun a => (wt a : ℂ) • expI (gen A a) φ with hf
  have h1 : ∀ ω : I → ZMod N, (ZMod.stdAddChar (ω i) : ℂ) * (‖meas A ω φ‖ ^ 2 : ℝ) =
      ⟪four f ω, four (fun a => f (a + Pi.single i 1)) ω⟫_ℂ := by
    intro ω
    rw [four_shift, inner_smul_right, inner_self_ofReal]
    rfl
  simp_rw [h1]
  rw [sum_inner_four]
  have h2 : ∀ a : I → ZMod N, ⟪f a, f (a + Pi.single i 1)⟫_ℂ =
      ((wt a * wt (a + Pi.single i 1) : ℝ) : ℂ) * (Complex.exp (μ * Complex.I) * (‖φ‖ ^ 2 : ℝ)) := by
    intro a
    simp only [hf]
    by_cases h : (a i).val + 1 < N
    · have h3 : expI (gen A (a + Pi.single i 1)) φ =
          Complex.exp (μ * Complex.I) • expI (gen A a) φ := by
        rw [gen_shift hN h, expI_add (commute_gen (fun j => hc i j) a).symm, mul_apply_eq_comp,
          expI_apply_eigen hφ, map_smul]
      rw [h3, inner_smul_left, inner_smul_right, inner_smul_right, inner_self_ofReal,
        norm_expI_apply (gen_selfAdjoint hA a), Complex.conj_ofReal]
      push_cast
      ring
    · rw [wt_shift_eq_zero h]; simp
  simp_rw [h2]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_wt_shift hN]
  ring

/-- Mean phase error on an eigenvector. -/
lemma sum_phase_err (hN : 2 ≤ N) (hA : ∀ i, IsSelfAdjoint (A i)) (hc : ∀ i j, Commute (A i) (A j))
    {i : I} {φ : E} {μ : ℝ} (hφ : A i φ = (μ : ℂ) • φ) :
    ∑ ω : I → ZMod N, (1 - Real.cos (angle (ω i) - μ)) * ‖meas A ω φ‖ ^ 2 =
      (1 - Real.cos (Real.pi / N)) * ‖φ‖ ^ 2 := by
  have h1 := congrArg (fun z : ℂ => (Complex.exp ((-μ : ℝ) * Complex.I) * z).re)
    (sum_char_meas hN hA hc hφ)
  rw [Finset.mul_sum, Complex.re_sum] at h1
  have h2 : ∀ ω : I → ZMod N, (Complex.exp ((-μ : ℝ) * Complex.I) *
      ((ZMod.stdAddChar (ω i) : ℂ) * (‖meas A ω φ‖ ^ 2 : ℝ))).re =
      Real.cos (angle (ω i) - μ) * ‖meas A ω φ‖ ^ 2 := by
    intro ω
    rw [stdAddChar_eq_exp, ← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, neg_add_eq_sub]
  have h3 : (Complex.exp ((-μ : ℝ) * Complex.I) * (Real.cos (Real.pi / N) *
      Complex.exp (μ * Complex.I) * (‖φ‖ ^ 2 : ℝ))).re = Real.cos (Real.pi / N) * ‖φ‖ ^ 2 := by
    have : Complex.exp ((-μ : ℝ) * Complex.I) * Complex.exp (μ * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    have e : Complex.exp ((-μ : ℝ) * Complex.I) * (Real.cos (Real.pi / N) *
      Complex.exp (μ * Complex.I) * (‖φ‖ ^ 2 : ℝ)) = ((Real.cos (Real.pi / N) * ‖φ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      push_cast at this
      linear_combination ((Complex.cos (Real.pi / N)) * (‖φ‖ : ℂ) ^ 2) * this
    rw [e, Complex.ofReal_re]
  simp_rw [h2] at h1
  rw [h3] at h1
  simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
  rw [h1, sum_norm_meas hN hA]

/-- Mean absolute reading error on an eigenvector. -/
lemma sum_read_err (hN : 2 ≤ N) (hA : ∀ i, IsSelfAdjoint (A i)) (hc : ∀ i j, Commute (A i) (A j))
    {i : I} {φ : E} {μ : ℝ} (hφ : A i φ = (μ : ℂ) • φ) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    ∑ ω : I → ZMod N, |readAngle (ω i) - μ| * ‖meas A ω φ‖ ^ 2 ≤ 13 / N * ‖φ‖ ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have hq : Real.pi ^ 2 < 9.93 := by nlinarith
  have hq0 : 0 < Real.pi ^ 2 := by positivity
  have hp := sum_phase_err hN hA hc hφ
  have hcos : 1 - Real.cos (Real.pi / N) ≤ Real.pi ^ 2 / (2 * N ^ 2) := by
    have := Real.one_sub_sq_div_two_le_cos (x := Real.pi / N)
    rw [div_pow] at this
    have e : Real.pi ^ 2 / (2 * N ^ 2) = Real.pi ^ 2 / N ^ 2 / 2 := by field_simp
    rw [e]; linarith
  have hstep : ∀ ω : I → ZMod N, |readAngle (ω i) - μ| * ‖meas A ω φ‖ ^ 2 ≤
      N * Real.pi ^ 2 / 4 * ((1 - Real.cos (angle (ω i) - μ)) * ‖meas A ω φ‖ ^ 2) +
        1 / (2 * N) * ‖meas A ω φ‖ ^ 2 := by
    intro ω
    have h2 := readAngle_err (t := ω i) h0 h1
    have h3 : (readAngle (ω i) - μ) ^ 2 ≤ Real.pi ^ 2 / 2 * (1 - Real.cos (angle (ω i) - μ)) := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Real.pi ^ 2 / 2)
      refine le_trans (le_of_eq ?_) this
      field_simp
    have h4 : |readAngle (ω i) - μ| ≤ N / 2 * (readAngle (ω i) - μ) ^ 2 + 1 / (2 * N) := by
      rw [← sq_abs (readAngle (ω i) - μ)]
      set x := |readAngle (ω i) - μ|
      have : 0 ≤ (N * x - 1) ^ 2 / (2 * N) := by positivity
      have e : (N * x - 1) ^ 2 / (2 * N) = N / 2 * x ^ 2 + 1 / (2 * N) - x := by
        field_simp; ring
      linarith
    have h5 : |readAngle (ω i) - μ| ≤
        N * Real.pi ^ 2 / 4 * (1 - Real.cos (angle (ω i) - μ)) + 1 / (2 * N) := by
      refine h4.trans ?_
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ N / 2)
      linarith
    calc _ ≤ (N * Real.pi ^ 2 / 4 * (1 - Real.cos (angle (ω i) - μ)) + 1 / (2 * N)) *
          ‖meas A ω φ‖ ^ 2 := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun ω _ => hstep ω).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp, sum_norm_meas hN hA,
    ← mul_assoc, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc N * Real.pi ^ 2 / 4 * (1 - Real.cos (Real.pi / N)) + 1 / (2 * N)
      ≤ N * Real.pi ^ 2 / 4 * (Real.pi ^ 2 / (2 * N ^ 2)) + 1 / (2 * N) := by gcongr
    _ = (Real.pi ^ 2 * Real.pi ^ 2 / 8 + 1 / 2) / N := by field_simp; ring
    _ ≤ 13 / N := by
        gcongr
        nlinarith

end Def

variable [FiniteDimensional ℂ E] {A : I → E →L[ℂ] E}

/-- Mean value of a Lipschitz function of one reading: compare with the spectral mean. -/
theorem reading (hN : 2 ≤ N) (hA : ∀ i, IsSelfAdjoint (A i)) (hc : ∀ i j, Commute (A i) (A j))
    (i : I) (hpos : ∀ φ, 0 ≤ (⟪φ, A i φ⟫_ℂ).re) (hle : ∀ φ, (⟪φ, A i φ⟫_ℂ).re ≤ ‖φ‖ ^ 2) (ψ : E) :
    ∃ (s : Finset ℝ) (y : ℝ → E), (∀ μ, A i (y μ) = (μ : ℂ) • y μ) ∧
      ‖ψ‖ ^ 2 = ∑ μ ∈ s, ‖y μ‖ ^ 2 ∧ (⟪ψ, A i ψ⟫_ℂ).re = ∑ μ ∈ s, μ * ‖y μ‖ ^ 2 ∧
      ∀ F : ℝ → ℝ, (∀ p q, |F p - F q| ≤ |p - q|) →
        |∑ ω : I → ZMod N, F (readAngle (ω i)) * ‖meas A ω ψ‖ ^ 2 - ∑ μ ∈ s, F μ * ‖y μ‖ ^ 2| ≤
          13 / N * ‖ψ‖ ^ 2 := by
  obtain ⟨s, y, hy, hsum⟩ := exists_eigen_split
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hA i)) ψ
  have hn : ‖ψ‖ ^ 2 = ∑ μ ∈ s, ‖y μ‖ ^ 2 := by
    rw [← hsum]; exact norm_sum_eigen (hA i) s y fun μ _ => hy μ
  have hval : ∀ μ, (⟪y μ, A i (y μ)⟫_ℂ).re = μ * ‖y μ‖ ^ 2 := by
    intro μ
    rw [hy, inner_smul_right, inner_self_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  refine ⟨s, y, hy, hn, ?_, fun F hF => ?_⟩
  · -- the quadratic form through the polarized Pythagoras identity
    have hz : ∀ t : ℝ, ‖ψ + (t : ℂ) • A i ψ‖ ^ 2 = ∑ μ ∈ s, (1 + t * μ) ^ 2 * ‖y μ‖ ^ 2 := by
      intro t
      have e : ψ + (t : ℂ) • A i ψ = ∑ μ ∈ s, ((1 + t * μ : ℝ) : ℂ) • y μ := by
        rw [← hsum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [hy, smul_smul]
        push_cast
        rw [add_smul, one_smul]
      rw [e, norm_sum_eigen (hA i) s (fun μ => ((1 + t * μ : ℝ) : ℂ) • y μ) fun μ _ => by
        rw [map_smul, hy, smul_comm]]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hp := hz 1
    have hm := hz (-1)
    have hpar : ∀ t : ℝ, ‖ψ + (t : ℂ) • A i ψ‖ ^ 2 =
        ‖ψ‖ ^ 2 + 2 * (t * (⟪ψ, A i ψ⟫_ℂ).re) + t ^ 2 * ‖A i ψ‖ ^ 2 := by
      intro t
      have := norm_add_sq (𝕜 := ℂ) ψ ((t : ℂ) • A i ψ)
      rw [this, inner_smul_right, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp
    rw [hpar] at hp hm
    have hd : ∑ μ ∈ s, (1 + 1 * μ) ^ 2 * ‖y μ‖ ^ 2 - ∑ μ ∈ s, (1 + -1 * μ) ^ 2 * ‖y μ‖ ^ 2 =
        4 * ∑ μ ∈ s, μ * ‖y μ‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ => by ring
    linarith
  · have hw : ∀ ω : I → ZMod N, ‖meas A ω ψ‖ ^ 2 = ∑ μ ∈ s, ‖meas A ω (y μ)‖ ^ 2 := by
      intro ω
      rw [← hsum, meas_sum]
      refine norm_sum_eigen (hA i) s _ fun μ _ => ?_
      rw [commute_meas (fun j => hc i j), hy, meas_smul]
    have h1 : ∑ ω : I → ZMod N, F (readAngle (ω i)) * ‖meas A ω ψ‖ ^ 2 - ∑ μ ∈ s, F μ * ‖y μ‖ ^ 2 =
        ∑ μ ∈ s, ∑ ω : I → ZMod N, (F (readAngle (ω i)) - F μ) * ‖meas A ω (y μ)‖ ^ 2 := by
      simp_rw [hw, Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, sum_norm_meas hN hA]
    rw [h1, hn, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
    by_cases h0 : y μ = 0
    · have hz : ∀ ω : I → ZMod N, ‖meas A ω (y μ)‖ ^ 2 = 0 := by
        have := sum_norm_meas (N := N) hN hA (y μ)
        rw [h0, norm_zero, zero_pow two_ne_zero, ← h0] at this
        intro ω
        exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp this ω (Finset.mem_univ ω)
      simp_rw [hz]; simp [h0]
    · have hpos' : 0 < ‖y μ‖ ^ 2 := by positivity
      have b0 := hpos (y μ)
      have b1 := hle (y μ)
      rw [hval] at b0 b1
      have m0 : 0 ≤ μ := nonneg_of_mul_nonneg_left b0 hpos'
      have m1 : μ ≤ 1 := by
        by_contra h; push Not at h; nlinarith
      refine le_trans ?_ (sum_read_err hN hA hc (hy μ) m0 m1)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖meas A ω (y μ)‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right (hF _ _) (by positivity)

/-- The mean reading is the expectation. -/
theorem reading_mean (hN : 2 ≤ N) (hA : ∀ i, IsSelfAdjoint (A i)) (hc : ∀ i j, Commute (A i) (A j))
    (i : I) (hpos : ∀ φ, 0 ≤ (⟪φ, A i φ⟫_ℂ).re) (hle : ∀ φ, (⟪φ, A i φ⟫_ℂ).re ≤ ‖φ‖ ^ 2) (ψ : E) :
    |∑ ω : I → ZMod N, readAngle (ω i) * ‖meas A ω ψ‖ ^ 2 - (⟪ψ, A i ψ⟫_ℂ).re| ≤ 13 / N * ‖ψ‖ ^ 2 := by
  obtain ⟨s, y, -, -, h2, h3⟩ := reading (N := N) hN hA hc i hpos hle ψ
  rw [h2]
  exact h3 id fun _ _ => le_rfl

/-- Readings rarely exceed an upper bound of the operator. -/
theorem reading_overshoot (hN : 2 ≤ N) (hA : ∀ i, IsSelfAdjoint (A i))
    (hc : ∀ i j, Commute (A i) (A j)) (i : I) (hpos : ∀ φ, 0 ≤ (⟪φ, A i φ⟫_ℂ).re)
    (hle : ∀ φ, (⟪φ, A i φ⟫_ℂ).re ≤ ‖φ‖ ^ 2) {α δ : ℝ} (hδ : 0 ≤ δ)
    (hub : ∀ φ, (⟪φ, A i φ⟫_ℂ).re ≤ (α + δ) * ‖φ‖ ^ 2) (ψ : E) :
    ∑ ω : I → ZMod N, max 0 (readAngle (ω i) - α) * ‖meas A ω ψ‖ ^ 2 ≤ (δ + 13 / N) * ‖ψ‖ ^ 2 := by
  obtain ⟨s, y, h0, h1, -, h3⟩ := reading (N := N) hN hA hc i hpos hle ψ
  have h4 := h3 (fun p => max 0 (p - α)) fun p q => by
    have := abs_max_sub_max_le_abs (p - α) (q - α) 0
    rw [max_comm 0, max_comm 0]
    simpa using this
  have h5 : ∑ μ ∈ s, max 0 (μ - α) * ‖y μ‖ ^ 2 ≤ δ * ‖ψ‖ ^ 2 := by
    rw [h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun μ _ => ?_
    by_cases hz : y μ = 0
    · simp [hz]
    · have hpos' : 0 < ‖y μ‖ ^ 2 := by positivity
      have b := hub (y μ)
      rw [h0, inner_smul_right, inner_self_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re] at b
      have hμ : μ ≤ α + δ := le_of_mul_le_mul_right b hpos'
      exact mul_le_mul_of_nonneg_right (max_le hδ (by linarith)) hpos'.le
  have h6 := (abs_le.mp h4).2
  rw [add_mul]
  linarith

end HubbardCoexistence.Phys.Measurement
