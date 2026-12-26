-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Spin.Moments

/-! # Adding one spin -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Spin

open scoped BigOperators ComplexConjugate Matrix
open MeasureTheory Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `S_s · S_A` for a further spin at `s`. -/
def spinDot (s : V) (A : Finset V) : Op V := ∑ a, spinA {s} a * spinA A a

private lemma addition_sum_fin_three {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) :
    (∑ a, f a) = f 0 + f 1 + f 2 := by
  simp [Fin.sum_univ_succ, add_assoc]

private lemma addition_siteOp_smul (x : V) (c : ℂ)
    (m : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp x (c • m) = c • siteOp x m := by
  ext σ τ
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · simp [siteOp, h]
  · simp [siteOp, h]

private lemma addition_siteOp_one (x : V) :
    siteOp x (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 : Op V) := by
  ext σ τ
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · by_cases hx : σ x = τ x
    · have he : σ = τ := by
        funext y
        by_cases hy : y = x
        · simpa [hy] using hx
        · exact h y hy
      subst τ
      simp [siteOp]
    · have he : σ ≠ τ := by
        intro he
        exact hx (congrFun he x)
      simp [siteOp, h, hx, he, Matrix.one_apply]
  · have he : σ ≠ τ := by
      intro he
      subst τ
      exact h (by simp)
    simp [siteOp, h, he, Matrix.one_apply]

private lemma addition_sigma_sq (a : Fin 3) :
    sigma a * sigma a = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [sigma, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_sq]

private lemma addition_sigma_next (a : Fin 3) :
    sigma a * sigma (a + 1) = Complex.I • sigma (a + 2) := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [sigma, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_sq]

private lemma addition_sigma_prev (a : Fin 3) :
    sigma (a + 1) * sigma a = (-Complex.I) • sigma (a + 2) := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [sigma, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_sq]

private lemma addition_spin_singleton_sq (s : V) (a : Fin 3) :
    spinA {s} a * spinA {s} a = (1 / 4 : ℂ) • (1 : Op V) := by
  simp only [spinA, Finset.sum_singleton]
  rw [siteOp_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
    addition_sigma_sq, addition_siteOp_smul, addition_siteOp_one]
  norm_num

private lemma addition_spin_singleton_next (s : V) (a : Fin 3) :
    spinA {s} a * spinA {s} (a + 1) =
      (Complex.I / 2) • spinA {s} (a + 2) := by
  simp only [spinA, Finset.sum_singleton]
  rw [siteOp_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
    addition_sigma_next, smul_smul]
  simp only [addition_siteOp_smul, smul_smul]
  congr 1
  ring

private lemma addition_spin_singleton_prev (s : V) (a : Fin 3) :
    spinA {s} (a + 1) * spinA {s} a =
      (-Complex.I / 2) • spinA {s} (a + 2) := by
  simp only [spinA, Finset.sum_singleton]
  rw [siteOp_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
    addition_sigma_prev, smul_smul]
  simp only [addition_siteOp_smul, smul_smul]
  congr 1
  ring

private lemma addition_totSq_singleton (s : V) :
    totSq {s} = (3 / 4 : ℂ) • (1 : Op V) := by
  simp only [totSq, addition_sum_fin_three, addition_spin_singleton_sq]
  module

theorem totSq_insert (A : Finset V) (s : V) (hs : s ∉ A) :
    totSq (insert s A) = totSq A + (3 / 4 : ℂ) • (1 : Op V) + (2 : ℂ) • spinDot s A := by
  have hdisj : Disjoint ({s} : Finset V) A := by
    simpa using hs
  have hins (a : Fin 3) :
      spinA (insert s A) a = spinA {s} a + spinA A a := by
    simp [spinA, Finset.sum_insert, hs]
  have hcomm (a : Fin 3) :
      spinA A a * spinA {s} a = spinA {s} a * spinA A a :=
    (spinA_commute_of_disjoint hdisj a a).eq.symm
  calc
    totSq (insert s A) =
        ∑ a : Fin 3, (spinA A a * spinA A a +
          spinA {s} a * spinA {s} a +
          (2 : ℂ) • (spinA {s} a * spinA A a)) := by
      unfold totSq
      apply Finset.sum_congr rfl
      intro a ha
      simp only [hins, add_mul, mul_add, hcomm]
      module
    _ = totSq A + totSq {s} + (2 : ℂ) • spinDot s A := by
      simp only [totSq, spinDot, Finset.sum_add_distrib, Finset.smul_sum]
    _ = totSq A + (3 / 4 : ℂ) • (1 : Op V) + (2 : ℂ) • spinDot s A := by
      rw [addition_totSq_singleton]

/-- `S_s · S_A` satisfies `X² + X/2 = S_A²/4`. -/
theorem spinDot_sq (A : Finset V) (s : V) (hs : s ∉ A) :
    spinDot s A * spinDot s A + (1 / 2 : ℂ) • spinDot s A = (1 / 4 : ℂ) • totSq A := by
  have hdisj : Disjoint ({s} : Finset V) A := by
    simpa using hs
  have hcomm (a b : Fin 3) :
      spinA A a * spinA {s} b = spinA {s} b * spinA A a :=
    (spinA_commute_of_disjoint hdisj b a).eq.symm
  have hmul (a b : Fin 3) :
      (spinA {s} a * spinA A a) * (spinA {s} b * spinA A b) =
        (spinA {s} a * spinA {s} b) * (spinA A a * spinA A b) := by
    calc
      (spinA {s} a * spinA A a) * (spinA {s} b * spinA A b) =
          spinA {s} a * (spinA A a * spinA {s} b) * spinA A b := by
        noncomm_ring
      _ = spinA {s} a * (spinA {s} b * spinA A a) * spinA A b := by
        rw [hcomm a b]
      _ = (spinA {s} a * spinA {s} b) * (spinA A a * spinA A b) := by
        noncomm_ring
  have hsq :
      spinDot s A * spinDot s A =
        ∑ a : Fin 3, ∑ b : Fin 3,
          (spinA {s} a * spinA {s} b) * (spinA A a * spinA A b) := by
    unfold spinDot
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    exact hmul a b
  have h01 :
      spinA {s} 0 * spinA {s} 1 = (Complex.I / 2) • spinA {s} 2 :=
    addition_spin_singleton_next s 0
  have h12 :
      spinA {s} 1 * spinA {s} 2 = (Complex.I / 2) • spinA {s} 0 :=
    addition_spin_singleton_next s 1
  have h20 :
      spinA {s} 2 * spinA {s} 0 = (Complex.I / 2) • spinA {s} 1 :=
    addition_spin_singleton_next s 2
  have h10 :
      spinA {s} 1 * spinA {s} 0 = (-Complex.I / 2) • spinA {s} 2 :=
    addition_spin_singleton_prev s 0
  have h21 :
      spinA {s} 2 * spinA {s} 1 = (-Complex.I / 2) • spinA {s} 0 :=
    addition_spin_singleton_prev s 1
  have h02 :
      spinA {s} 0 * spinA {s} 2 = (-Complex.I / 2) • spinA {s} 1 :=
    addition_spin_singleton_prev s 2
  have hexpand :
      spinDot s A * spinDot s A =
        (1 / 4 : ℂ) • totSq A +
          (Complex.I / 2) •
            (spinA {s} 0 * (spinA A 1 * spinA A 2 - spinA A 2 * spinA A 1) +
             spinA {s} 1 * (spinA A 2 * spinA A 0 - spinA A 0 * spinA A 2) +
             spinA {s} 2 * (spinA A 0 * spinA A 1 - spinA A 1 * spinA A 0)) := by
    rw [hsq]
    simp only [totSq, addition_sum_fin_three, addition_spin_singleton_sq,
      h01, h12, h20, h10, h21, h02, smul_mul_assoc, one_mul,
      mul_sub, smul_add, smul_sub]
    module
  have hc01 :
      spinA A 0 * spinA A 1 - spinA A 1 * spinA A 0 =
        Complex.I • spinA A 2 :=
    spinA_comm A 0
  have hc12 :
      spinA A 1 * spinA A 2 - spinA A 2 * spinA A 1 =
        Complex.I • spinA A 0 :=
    spinA_comm A 1
  have hc20 :
      spinA A 2 * spinA A 0 - spinA A 0 * spinA A 2 =
        Complex.I • spinA A 1 :=
    spinA_comm A 2
  have hcross :
      spinA {s} 0 * (spinA A 1 * spinA A 2 - spinA A 2 * spinA A 1) +
        spinA {s} 1 * (spinA A 2 * spinA A 0 - spinA A 0 * spinA A 2) +
        spinA {s} 2 * (spinA A 0 * spinA A 1 - spinA A 1 * spinA A 0) =
          Complex.I • spinDot s A := by
    rw [hc12, hc20, hc01]
    simp only [mul_smul_comm, spinDot, addition_sum_fin_three, smul_add]
  have hI : (Complex.I / 2) * Complex.I = -(1 / 2 : ℂ) := by
    calc
      (Complex.I / 2) * Complex.I = Complex.I ^ 2 / 2 := by ring
      _ = -(1 / 2 : ℂ) := by rw [Complex.I_sq]; norm_num
  rw [hexpand, hcross, smul_smul, hI]
  module

private def addition_eigenvalue (k : ℕ) : ℂ :=
  (k : ℂ) / 2 * ((k : ℂ) / 2 + 1)

private lemma addition_spinProj_eigen (A : Finset V) (k : ℕ) :
    totSq A * spinProj A k = addition_eigenvalue k • spinProj A k := by
  simpa [addition_eigenvalue] using ((spinProj_facts A).1 k).2.2

private lemma addition_eigenvalue_injective :
    Function.Injective addition_eigenvalue := by
  intro k l h
  have hc :
      (((k : ℝ) / 2 * ((k : ℝ) / 2 + 1) : ℝ) : ℂ) =
        (((l : ℝ) / 2 * ((l : ℝ) / 2 + 1) : ℝ) : ℂ) := by
    simpa [addition_eigenvalue] using h
  have hr := Complex.ofReal_injective hc
  have hf : ((k : ℝ) - (l : ℝ)) * ((k : ℝ) + (l : ℝ) + 2) = 0 := by
    nlinarith [hr]
  have hp : 0 < (k : ℝ) + (l : ℝ) + 2 := by positivity
  have he : (k : ℝ) = (l : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (ne_of_gt hp))
  exact_mod_cast he

private lemma addition_spinProj_mul_of_eigen_ne
    (C : Finset V) (M : Op V) (lam : ℂ)
    (hM : totSq C * M = lam • M) (l : ℕ)
    (hl : addition_eigenvalue l ≠ lam) :
    spinProj C l * M = 0 := by
  have hcomm : Commute (spinProj C l) (totSq C) :=
    spinProj_commute C l (totSq C) (Commute.refl _)
  have heq :
      addition_eigenvalue l • (spinProj C l * M) =
        lam • (spinProj C l * M) := by
    calc
      addition_eigenvalue l • (spinProj C l * M) =
          (totSq C * spinProj C l) * M := by
        rw [addition_spinProj_eigen, smul_mul_assoc]
      _ = spinProj C l * (totSq C * M) := by
        rw [← hcomm.eq, mul_assoc]
      _ = lam • (spinProj C l * M) := by
        rw [hM, mul_smul_comm]
  have hz :
      (addition_eigenvalue l - lam) • (spinProj C l * M) = 0 := by
    rw [sub_smul, heq, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hl)

private lemma addition_spinProj_mul_of_eigen
    (C : Finset V) (M : Op V) (k : ℕ)
    (hM : totSq C * M = addition_eigenvalue k • M) :
    spinProj C k * M = M := by
  have hfix (l : ℕ) :
      spinProj C k * (spinProj C l * M) = spinProj C l * M := by
    by_cases hl : l = k
    · subst l
      rw [← mul_assoc, ((spinProj_facts C).1 k).2.1]
    · have hz : spinProj C l * M = 0 :=
        addition_spinProj_mul_of_eigen_ne C M (addition_eigenvalue k) hM l
          (fun he => hl (addition_eigenvalue_injective he))
      rw [hz, mul_zero]
  have hsum := (spinProj_facts C).2.2.2
  calc
    spinProj C k * M =
        spinProj C k *
          ((∑ ν ∈ Finset.range (C.card / 2 + 1),
            spinProj C (C.card - 2 * ν)) * M) := by
      rw [hsum, one_mul]
    _ = ∑ ν ∈ Finset.range (C.card / 2 + 1),
        spinProj C k * (spinProj C (C.card - 2 * ν) * M) := by
      rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ ν ∈ Finset.range (C.card / 2 + 1),
        spinProj C (C.card - 2 * ν) * M := by
      apply Finset.sum_congr rfl
      intro ν hν
      exact hfix _
    _ = M := by
      rw [← Finset.sum_mul, hsum, one_mul]

private lemma addition_spinDot_totSq_commute
    (A : Finset V) (s : V) (hs : s ∉ A) :
    Commute (totSq A) (spinDot s A) := by
  have hdisj : Disjoint ({s} : Finset V) A := by
    simpa using hs
  have hcomm (a b : Fin 3) :
      spinA A a * spinA {s} b = spinA {s} b * spinA A a :=
    (spinA_commute_of_disjoint hdisj b a).eq.symm
  have hsite (a : Fin 3) :
      totSq A * spinA {s} a = spinA {s} a * totSq A := by
    simp only [totSq, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [mul_assoc, hcomm b a, ← mul_assoc, hcomm b a, mul_assoc]
  show totSq A * spinDot s A = spinDot s A * totSq A
  simp only [spinDot, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← mul_assoc, hsite a, mul_assoc, (totSq_commute A a).eq, ← mul_assoc]

private lemma addition_spinProj_commute_insert
    (A : Finset V) (s : V) (hs : s ∉ A) (k l : ℕ) :
    Commute (spinProj A k) (spinProj (insert s A) l) := by
  have hPS :
      spinProj A k * totSq A = totSq A * spinProj A k :=
    (spinProj_commute A k (totSq A) (Commute.refl _)).eq
  have hPX :
      spinProj A k * spinDot s A = spinDot s A * spinProj A k :=
    (spinProj_commute A k (spinDot s A)
      (addition_spinDot_totSq_commute A s hs)).eq
  have hTP : Commute (totSq (insert s A)) (spinProj A k) := by
    show totSq (insert s A) * spinProj A k =
      spinProj A k * totSq (insert s A)
    simp only [totSq_insert A s hs, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one]
    rw [← hPS, ← hPX]
  exact (spinProj_commute (insert s A) l (spinProj A k) hTP).symm

private lemma addition_spinDot_branches
    (A : Finset V) (s : V) (hs : s ∉ A) (k : ℕ) :
    (totSq (insert s A) *
        (spinProj A k * (((k : ℂ) / 2 + 1) • (1 : Op V) +
          (2 : ℂ) • spinDot s A)) =
      addition_eigenvalue (k + 1) •
        (spinProj A k * (((k : ℂ) / 2 + 1) • (1 : Op V) +
          (2 : ℂ) • spinDot s A))) ∧
    (totSq (insert s A) *
        (spinProj A k * (((k : ℂ) / 2) • (1 : Op V) -
          (2 : ℂ) • spinDot s A)) =
      (((k : ℂ) / 2 - 1 / 2) * ((k : ℂ) / 2 + 1 / 2)) •
        (spinProj A k * (((k : ℂ) / 2) • (1 : Op V) -
          (2 : ℂ) • spinDot s A))) := by
  have hPX :
      spinProj A k * spinDot s A = spinDot s A * spinProj A k :=
    (spinProj_commute A k (spinDot s A)
      (addition_spinDot_totSq_commute A s hs)).eq
  have hPXX :
      (spinProj A k * spinDot s A) * spinDot s A =
        ((1 / 4 : ℂ) * addition_eigenvalue k) • spinProj A k -
          (1 / 2 : ℂ) • (spinProj A k * spinDot s A) := by
    have hh := congrArg (fun M : Op V => M * spinProj A k) (spinDot_sq A s hs)
    simp only [add_mul, smul_mul_assoc, addition_spinProj_eigen, smul_smul] at hh
    have hm :
        (spinDot s A * spinDot s A) * spinProj A k =
          (spinProj A k * spinDot s A) * spinDot s A := by
      rw [mul_assoc, ← hPX, ← mul_assoc, ← hPX]
    rw [hm, ← hPX] at hh
    exact eq_sub_iff_add_eq.mpr hh
  have hTP :
      totSq (insert s A) * spinProj A k =
        (addition_eigenvalue k + 3 / 4) • spinProj A k +
          (2 : ℂ) • (spinProj A k * spinDot s A) := by
    rw [totSq_insert A s hs]
    simp only [add_mul, smul_mul_assoc, one_mul, addition_spinProj_eigen]
    rw [← hPX]
    module
  constructor
  · rw [← mul_assoc, hTP]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one,
      smul_smul, hPXX, smul_sub, smul_add]
    simp only [addition_eigenvalue, Nat.cast_add, Nat.cast_one]
    module
  · rw [← mul_assoc, hTP]
    simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one,
      smul_smul, hPXX, smul_sub, smul_add]
    simp only [addition_eigenvalue]
    module

private lemma addition_spinProj_up_supported
    (A : Finset V) (s : V) (hs : s ∉ A) (k : ℕ) (hk : k ≤ A.card) :
    spinProj A k * spinProj (insert s A) (k + 1) =
      (1 / ((k : ℂ) + 1)) •
        (spinProj A k * (((k : ℂ) / 2 + 1) • (1 : Op V) +
          (2 : ℂ) • spinDot s A)) := by
  let U : Op V :=
    spinProj A k * (((k : ℂ) / 2 + 1) • (1 : Op V) +
      (2 : ℂ) • spinDot s A)
  let D : Op V :=
    spinProj A k * (((k : ℂ) / 2) • (1 : Op V) -
      (2 : ℂ) • spinDot s A)
  obtain ⟨hU, hD⟩ := addition_spinDot_branches A s hs k
  have hden : (k : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show k + 1 ≠ 0 by omega)
  have hgap :
      addition_eigenvalue (k + 1) -
        (((k : ℂ) / 2 - 1 / 2) * ((k : ℂ) / 2 + 1 / 2)) =
          (k : ℂ) + 1 := by
    simp only [addition_eigenvalue, Nat.cast_add, Nat.cast_one]
    ring
  have hne :
      addition_eigenvalue (k + 1) ≠
        (((k : ℂ) / 2 - 1 / 2) * ((k : ℂ) / 2 + 1 / 2)) := by
    intro he
    rw [he, sub_self] at hgap
    exact hden hgap.symm
  have hQU : spinProj (insert s A) (k + 1) * U = U :=
    addition_spinProj_mul_of_eigen (insert s A) U (k + 1)
      (by simpa only [U] using hU)
  have hQD : spinProj (insert s A) (k + 1) * D = 0 :=
    addition_spinProj_mul_of_eigen_ne (insert s A) D
      (((k : ℂ) / 2 - 1 / 2) * ((k : ℂ) / 2 + 1 / 2))
      (by simpa only [D] using hD) (k + 1) hne
  have hsum : U + D = ((k : ℂ) + 1) • spinProj A k := by
    dsimp [U, D]
    simp only [mul_add, mul_sub, mul_smul_comm, mul_one]
    module
  have h :
      U = ((k : ℂ) + 1) •
        (spinProj (insert s A) (k + 1) * spinProj A k) := by
    have hh := congrArg (fun M : Op V => spinProj (insert s A) (k + 1) * M) hsum
    simpa only [mul_add, hQU, hQD, add_zero, mul_smul_comm] using hh
  have hQP :
      spinProj (insert s A) (k + 1) * spinProj A k =
        (1 / ((k : ℂ) + 1)) • U := by
    calc
      spinProj (insert s A) (k + 1) * spinProj A k =
          (1 / ((k : ℂ) + 1)) •
            (((k : ℂ) + 1) •
              (spinProj (insert s A) (k + 1) * spinProj A k)) := by
        simp [smul_smul, one_div, hden]
      _ = (1 / ((k : ℂ) + 1)) • U := by rw [← h]
  rw [(addition_spinProj_commute_insert A s hs k (k + 1)).eq]
  exact hQP

/-- The projection onto total spin `(k+1)/2` of `A ∪ {s}` if `A` has total spin `k/2`. -/
theorem spinProj_up (A : Finset V) (s : V) (hs : s ∉ A) (k : ℕ) :
    spinProj A k * spinProj (insert s A) (k + 1) =
      (1 / ((k : ℂ) + 1)) • (spinProj A k * (((k : ℂ) / 2 + 1) • (1 : Op V) + (2 : ℂ) • spinDot s A)) := by
  by_cases hk : k ≤ A.card
  · exact addition_spinProj_up_supported A s hs k hk
  · have hz : spinProj A k = 0 := by
      by_contra hz
      exact hk (((spinProj_facts A).2.2.1 k hz).1)
    simp [hz]

private lemma addition_spinProj_down_supported
    (A : Finset V) (s : V) (hs : s ∉ A) (k : ℕ) (hk : k + 1 ≤ A.card) :
    spinProj A (k + 1) * spinProj (insert s A) k =
      (1 / ((k : ℂ) + 2)) •
        (spinProj A (k + 1) * ((((k : ℂ) + 1) / 2) • (1 : Op V) -
          (2 : ℂ) • spinDot s A)) := by
  let U : Op V :=
    spinProj A (k + 1) * ((((k + 1 : ℕ) : ℂ) / 2 + 1) • (1 : Op V) +
      (2 : ℂ) • spinDot s A)
  let D : Op V :=
    spinProj A (k + 1) * ((((k + 1 : ℕ) : ℂ) / 2) • (1 : Op V) -
      (2 : ℂ) • spinDot s A)
  obtain ⟨hU, hD⟩ := addition_spinDot_branches A s hs (k + 1)
  have hd :
      ((((k + 1 : ℕ) : ℂ) / 2 - 1 / 2) *
        (((k + 1 : ℕ) : ℂ) / 2 + 1 / 2)) =
          addition_eigenvalue k := by
    simp only [addition_eigenvalue, Nat.cast_add, Nat.cast_one]
    ring
  rw [hd] at hD
  have hden : (k : ℂ) + 2 ≠ 0 := by
    exact_mod_cast (show k + 2 ≠ 0 by omega)
  have hne : addition_eigenvalue k ≠ addition_eigenvalue ((k + 1) + 1) := by
    intro he
    have hn := addition_eigenvalue_injective he
    omega
  have hQU : spinProj (insert s A) k * U = 0 :=
    addition_spinProj_mul_of_eigen_ne (insert s A) U
      (addition_eigenvalue ((k + 1) + 1))
      (by simpa only [U] using hU) k hne
  have hQD : spinProj (insert s A) k * D = D :=
    addition_spinProj_mul_of_eigen (insert s A) D k
      (by simpa only [D] using hD)
  have hsum : U + D = ((k : ℂ) + 2) • spinProj A (k + 1) := by
    dsimp [U, D]
    simp only [mul_add, mul_sub, mul_smul_comm, mul_one,
      Nat.cast_add, Nat.cast_one]
    module
  have h :
      D = ((k : ℂ) + 2) •
        (spinProj (insert s A) k * spinProj A (k + 1)) := by
    have hh := congrArg (fun M : Op V => spinProj (insert s A) k * M) hsum
    simpa only [mul_add, hQU, hQD, zero_add, mul_smul_comm] using hh
  have hQP :
      spinProj (insert s A) k * spinProj A (k + 1) =
        (1 / ((k : ℂ) + 2)) • D := by
    calc
      spinProj (insert s A) k * spinProj A (k + 1) =
          (1 / ((k : ℂ) + 2)) •
            (((k : ℂ) + 2) •
              (spinProj (insert s A) k * spinProj A (k + 1))) := by
        simp [smul_smul, one_div, hden]
      _ = (1 / ((k : ℂ) + 2)) • D := by rw [← h]
  rw [(addition_spinProj_commute_insert A s hs (k + 1) k).eq]
  simpa only [D, Nat.cast_add, Nat.cast_one] using hQP

/-- The projection onto total spin `k/2` of `A ∪ {s}` if `A` has total spin `(k+1)/2`. -/
theorem spinProj_down (A : Finset V) (s : V) (hs : s ∉ A) (k : ℕ) :
    spinProj A (k + 1) * spinProj (insert s A) k =
      (1 / ((k : ℂ) + 2)) • (spinProj A (k + 1) * ((((k : ℂ) + 1) / 2) • (1 : Op V) - (2 : ℂ) • spinDot s A)) := by
  by_cases hk : k + 1 ≤ A.card
  · exact addition_spinProj_down_supported A s hs k hk
  · have hz : spinProj A (k + 1) = 0 := by
      by_contra hz
      exact hk (((spinProj_facts A).2.2.1 (k + 1) hz).1)
    simp [hz]

/-- No other total spins of `A ∪ {s}` occur. -/
theorem spinProj_split (A : Finset V) (s : V) (hs : s ∉ A) (k : ℕ) :
    spinProj A (k + 1) = spinProj A (k + 1) * spinProj (insert s A) (k + 2) +
      spinProj A (k + 1) * spinProj (insert s A) k := by
  have hden : (k : ℂ) + 2 ≠ 0 := by
    exact_mod_cast (show k + 2 ≠ 0 by omega)
  have hdeneq : (k : ℂ) + 1 + 1 = (k : ℂ) + 2 := by
    ring
  have hsum :
      ((((k : ℂ) + 1) / 2 + 1) • (1 : Op V) + (2 : ℂ) • spinDot s A) +
        ((((k : ℂ) + 1) / 2) • (1 : Op V) - (2 : ℂ) • spinDot s A) =
          ((k : ℂ) + 2) • (1 : Op V) := by
    module
  rw [show k + 2 = (k + 1) + 1 by omega,
    spinProj_up A s hs (k + 1), spinProj_down A s hs k]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [hdeneq, ← smul_add, ← mul_add, hsum, mul_smul_comm, mul_one, smul_smul]
  simp [one_div, hden]

private lemma addition_highest_weight_eigen
    (C : Finset V) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1)
    (M : Op V) (m : ℂ)
    (hraise : raise C χ * M = 0)
    (hweight : (∑ a, (nvec χ a : ℂ) • spinA C a) * M = m • M) :
    totSq C * M = (m * (m + 1)) • M := by
  let N : Op V := ∑ a, (nvec χ a : ℂ) • spinA C a
  have hNM : N * M = m • M := hweight
  have hN2 : N * N * M = (m * m) • M := by
    rw [mul_assoc, hNM, mul_smul_comm, hNM, smul_smul]
  have hh :
      (star (raise C χ) * raise C χ) * M =
        (totSq C - N * N - N) * M := by
    simpa only [N] using
      congrArg (fun K : Op V => K * M) (lower_mul_raise C χ hχ)
  rw [mul_assoc, hraise, mul_zero, sub_mul, sub_mul, hN2, hNM] at hh
  have he : totSq C * M - (m * m) • M = m • M :=
    sub_eq_zero.mp hh.symm
  calc
    totSq C * M = m • M + (m * m) • M := sub_eq_iff_eq_add.mp he
    _ = (m * (m + 1)) • M := by module

private lemma addition_weightProj_commute
    (A : Finset V) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1)
    (ν : ℕ) (M : Op V)
    (hM : Commute (∑ a, (nvec χ a : ℂ) • spinA A a) M) :
    Commute (weightProj A χ ν) M := by
  let N : Op V := ∑ a, (nvec χ a : ℂ) • spinA A a
  let W : ℕ → Op V := weightProj A χ
  let lam : ℕ → ℂ := fun i => (A.card : ℂ) / 2 - i
  have hNstar : star N = N := by
    dsimp only [N]
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have haStar : star (spinA A a) = spinA A a :=
      spinA_isSelfAdjoint A a
    rw [star_smul, haStar]
    simp
  have hWstar (i : ℕ) : star (W i) = W i :=
    (weightProj_facts A χ hχ i).1
  have hNW (i : ℕ) : N * W i = lam i • W i :=
    (weightProj_facts A χ hχ i).2.2.1
  have hWN (i : ℕ) : W i * N = lam i • W i := by
    have hh := congrArg star (hNW i)
    simpa [star_mul, star_smul, hNstar, hWstar, lam] using hh
  have hNM : N * M = M * N := hM.eq
  have hcross (i j : ℕ) (hij : i ≠ j) :
      W i * M * W j = 0 := by
    have heq :
        lam i • (W i * M * W j) =
          lam j • (W i * M * W j) := by
      calc
        lam i • (W i * M * W j) =
            (W i * N) * M * W j := by
          rw [hWN i, smul_mul_assoc, smul_mul_assoc]
        _ = W i * (N * M) * W j := by noncomm_ring
        _ = W i * (M * N) * W j := by rw [hNM]
        _ = (W i * M) * (N * W j) := by noncomm_ring
        _ = lam j • (W i * M * W j) := by
          rw [hNW j, mul_smul_comm]
    have hne : lam i - lam j ≠ 0 := by
      intro he
      have hijC : (i : ℂ) = (j : ℂ) := by
        dsimp only [lam] at he
        linear_combination -he
      exact hij (by exact_mod_cast hijC)
    have hz : (lam i - lam j) • (W i * M * W j) = 0 := by
      rw [sub_smul, heq, sub_self]
    exact (smul_eq_zero.mp hz).resolve_left hne
  have hsum :
      (∑ i ∈ Finset.range (A.card + 1), W i) = 1 :=
    (weightProj_orthogonal A χ hχ).2
  show W ν * M = M * W ν
  calc
    W ν * M =
        (W ν * M) * (∑ i ∈ Finset.range (A.card + 1), W i) := by
      rw [hsum, mul_one]
    _ = ∑ i ∈ Finset.range (A.card + 1), W ν * M * W i := by
      rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (A.card + 1), W i * M * W ν := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hiν : i = ν
      · subst i
        rfl
      · rw [hcross ν i (Ne.symm hiν), hcross i ν hiν]
    _ = (∑ i ∈ Finset.range (A.card + 1), W i) * M * W ν := by
      rw [Finset.sum_mul, Finset.sum_mul]
    _ = M * W ν := by rw [hsum, one_mul]

private lemma addition_spinA_siteOp_commute
    (A : Finset V) (s : V) (hs : s ∉ A)
    (m : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 3) :
    Commute (spinA A a) (siteOp s m) := by
  show spinA A a * siteOp s m = siteOp s m * spinA A a
  simp only [spinA, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have hxs : x ≠ s := by
    intro he
    subst x
    exact hs hx
  exact (siteOp_commute hxs ((1 / 2 : ℂ) • sigma a) m).eq

private lemma addition_totSq_siteOp_commute
    (A : Finset V) (s : V) (hs : s ∉ A)
    (m : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (totSq A) (siteOp s m) := by
  show totSq A * siteOp s m = siteOp s m * totSq A
  simp only [totSq, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hc := (addition_spinA_siteOp_commute A s hs m a).eq
  rw [mul_assoc, hc, ← mul_assoc, hc, mul_assoc]

private lemma addition_topProj_siteOp_commute
    (A : Finset V) (s : V) (hs : s ∉ A)
    (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) (ν : ℕ)
    (m : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (topProj A χ ν) (siteOp s m) := by
  have hN :
      Commute (∑ a, (nvec χ a : ℂ) • spinA A a) (siteOp s m) := by
    show (∑ a, (nvec χ a : ℂ) • spinA A a) * siteOp s m =
      siteOp s m * (∑ a, (nvec χ a : ℂ) • spinA A a)
    simp only [Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm]
    apply Finset.sum_congr rfl
    intro a ha
    rw [(addition_spinA_siteOp_commute A s hs m a).eq]
  have hW := addition_weightProj_commute A χ hχ ν (siteOp s m) hN
  have hP := spinProj_commute A (A.card - 2 * ν) (siteOp s m)
    (addition_totSq_siteOp_commute A s hs m)
  change (spinProj A (A.card - 2 * ν) * weightProj A χ ν) * siteOp s m =
    siteOp s m * (spinProj A (A.card - 2 * ν) * weightProj A χ ν)
  rw [mul_assoc, hW.eq, ← mul_assoc, hP.eq, mul_assoc]

private lemma addition_weightProj_singleton_zero
    (s : V) (χ : Fin 2 → ℂ) :
    weightProj {s} χ 0 = siteOp s (Matrix.vecMulVec χ (star χ)) := by
  ext σ τ
  simp [weightProj, siteOp, prodVec, flipVec, Matrix.vecMulVec]

/-- The projections `W_i` act on an eigenoperator of the weight `S_χ` as `1` or as `0`. -/
private lemma addition_weightProj_mul_of_eigen
    (C : Finset V) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) (M : Op V) (l : ℕ)
    (hl : l ∈ Finset.range (C.card + 1))
    (hM : (∑ a, (nvec χ a : ℂ) • spinA C a) * M = ((C.card : ℂ) / 2 - l) • M) (i : ℕ) :
    weightProj C χ i * M = if i = l then M else 0 := by
  let N : Op V := ∑ a, (nvec χ a : ℂ) • spinA C a
  have hNM : N * M = ((C.card : ℂ) / 2 - l) • M := hM
  have hz (j : ℕ) (hj : j ≠ l) : weightProj C χ j * M = 0 := by
    have hc : weightProj C χ j * N = N * weightProj C χ j :=
      (addition_weightProj_commute C χ hχ j N (Commute.refl _)).eq
    have hNW : N * weightProj C χ j = ((C.card : ℂ) / 2 - j) • weightProj C χ j :=
      (weightProj_facts C χ hχ j).2.2.1
    have heq : ((C.card : ℂ) / 2 - j) • (weightProj C χ j * M) =
        ((C.card : ℂ) / 2 - l) • (weightProj C χ j * M) := by
      rw [← smul_mul_assoc, ← hNW, ← hc, mul_assoc, hNM, mul_smul_comm]
    have hz' : (((C.card : ℂ) / 2 - j) - ((C.card : ℂ) / 2 - l)) •
        (weightProj C χ j * M) = 0 := by
      rw [sub_smul, heq, sub_self]
    refine (smul_eq_zero.mp hz').resolve_left ?_
    intro he
    have hjl : (j : ℂ) = (l : ℂ) := by linear_combination -he
    exact hj (by exact_mod_cast hjl)
  by_cases hi : i = l
  · subst i
    rw [if_pos rfl]
    have hsum := (weightProj_orthogonal C χ hχ).2
    calc
      weightProj C χ l * M = ∑ j ∈ Finset.range (C.card + 1), weightProj C χ j * M :=
        (Finset.sum_eq_single l (fun j _ hj => hz j hj) (fun h => (h hl).elim)).symm
      _ = M := by rw [← Finset.sum_mul, hsum, one_mul]
  · rw [if_neg hi, hz i hi]

open scoped ComplexOrder in
/-- With total spin `j` the weight `j + 1` does not occur. -/
private lemma addition_spinProj_mul_weightProj_zero
    (A : Finset V) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) (ν : ℕ) (hν : 2 * (ν + 1) ≤ A.card) :
    spinProj A (A.card - 2 * (ν + 1)) * weightProj A χ ν = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, A.card = k + 2 * (ν + 1) := ⟨A.card - 2 * (ν + 1), by omega⟩
  have hkk : A.card - 2 * (ν + 1) = k := by omega
  have hcast : (A.card : ℂ) = (k : ℂ) + 2 * ((ν : ℂ) + 1) := by exact_mod_cast hk
  rw [hkk]
  let N : Op V := ∑ a, (nvec χ a : ℂ) • spinA A a
  let Z : Op V := spinProj A k * weightProj A χ ν
  have hc : spinProj A k * weightProj A χ ν = weightProj A χ ν * spinProj A k :=
    (spinProj_commute A k _ (weightProj_facts A χ hχ ν).2.2.2).eq
  have hSZ : totSq A * Z = addition_eigenvalue k • Z := by
    dsimp only [Z]
    rw [← mul_assoc, addition_spinProj_eigen, smul_mul_assoc]
  have hNZ : N * Z = ((k : ℂ) / 2 + 1) • Z := by
    have hNW : N * weightProj A χ ν = ((A.card : ℂ) / 2 - ν) • weightProj A χ ν :=
      (weightProj_facts A χ hχ ν).2.2.1
    dsimp only [Z]
    rw [hc, ← mul_assoc, hNW, smul_mul_assoc, hcast]
    congr 1
    ring
  have hRZ : star (raise A χ) * (raise A χ * Z) = (-((k : ℂ) + 2)) • Z := by
    have hh : (star (raise A χ) * raise A χ) * Z = (totSq A - N * N - N) * Z := by
      simpa only [N] using congrArg (fun K : Op V => K * Z) (lower_mul_raise A χ hχ)
    rw [← mul_assoc, hh, sub_mul, sub_mul, mul_assoc, hNZ, mul_smul_comm, hNZ, hSZ]
    simp only [addition_eigenvalue]
    module
  have hgram : star (raise A χ * Z) * (raise A χ * Z) = (-((k : ℂ) + 2)) • (star Z * Z) := by
    rw [star_mul, mul_assoc, hRZ, mul_smul_comm]
  have ha : 0 ≤ (star (raise A χ * Z) * (raise A χ * Z)).trace :=
    (Matrix.posSemidef_conjTranspose_mul_self (raise A χ * Z)).trace_nonneg
  have hb : 0 ≤ (star Z * Z).trace :=
    (Matrix.posSemidef_conjTranspose_mul_self Z).trace_nonneg
  rw [hgram, Matrix.trace_smul, smul_eq_mul] at ha
  have hbr := (Complex.le_def.mp hb).1
  have hbi := (Complex.le_def.mp hb).2
  have har := (Complex.le_def.mp ha).1
  simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat,
    Complex.im_ofNat] at hbr hbi har
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hre : (star Z * Z).trace.re = 0 := by nlinarith
  have htr : (star Z * Z).trace = 0 := Complex.ext hre hbi.symm
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr

/-- `W_ν(A ∪ {s}) = W_ν(A) u + W_{ν-1}(A) d`, where `u` and `d` project the spin at `s` on `χ` and on `perp χ`. -/
private lemma addition_weightProj_insert
    (A : Finset V) (s : V) (hs : s ∉ A) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) (ν : ℕ) (hν : ν ≤ A.card) :
    weightProj (insert s A) χ ν = weightProj A χ ν * weightProj {s} χ 0 +
      ∑ i ∈ Finset.range (A.card + 1), if ν = i + 1 then weightProj A χ i * weightProj {s} χ 1 else 0 := by
  have hNInsert : (∑ a, (nvec χ a : ℂ) • spinA (insert s A) a) =
      (∑ a, (nvec χ a : ℂ) • spinA {s} a) + ∑ a, (nvec χ a : ℂ) • spinA A a := by
    have hi (a : Fin 3) : spinA (insert s A) a = spinA {s} a + spinA A a := by
      simp [spinA, Finset.sum_insert, hs]
    simp only [hi, smul_add, Finset.sum_add_distrib]
  have hdisj : Disjoint ({s} : Finset V) A := by simpa using hs
  have hNN : Commute (∑ a, (nvec χ a : ℂ) • spinA A a) (∑ a, (nvec χ a : ℂ) • spinA {s} a) :=
    Commute.sum_left _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
      ((spinA_commute_of_disjoint hdisj b a).symm.smul_left _).smul_right _
  have hcard : (((insert s A).card : ℕ) : ℂ) = (A.card : ℂ) + 1 := by
    rw [Finset.card_insert_of_notMem hs]
    push_cast
    ring
  -- the weight of a product
  have hW (i t : ℕ) : (∑ a, (nvec χ a : ℂ) • spinA (insert s A) a) *
      (weightProj A χ i * weightProj {s} χ t) =
        (((insert s A).card : ℂ) / 2 - ((i + t : ℕ) : ℂ)) • (weightProj A χ i * weightProj {s} χ t) := by
    have hc := (addition_weightProj_commute A χ hχ i _ hNN).eq
    have h1 := (weightProj_facts A χ hχ i).2.2.1
    have h2 := (weightProj_facts {s} χ hχ t).2.2.1
    rw [hNInsert, add_mul, ← mul_assoc, ← hc, mul_assoc, h2, ← mul_assoc, h1, hcard]
    simp only [mul_smul_comm, smul_mul_assoc, Finset.card_singleton]
    push_cast
    module
  have hmem (i t : ℕ) (hi : i ∈ Finset.range (A.card + 1)) (ht : t ≤ 1) :
      i + t ∈ Finset.range ((insert s A).card + 1) := by
    rw [Finset.card_insert_of_notMem hs]
    simp only [Finset.mem_range] at hi ⊢
    omega
  have hsumA := (weightProj_orthogonal A χ hχ).2
  have hsums : weightProj {s} χ 0 + weightProj {s} χ 1 = (1 : Op V) := by
    have hh := (weightProj_orthogonal ({s} : Finset V) χ hχ).2
    simpa [Finset.sum_range_succ] using hh
  have hone : (1 : Op V) = ∑ i ∈ Finset.range (A.card + 1),
      (weightProj A χ i * weightProj {s} χ 0 + weightProj A χ i * weightProj {s} χ 1) := by
    simp only [← mul_add, hsums, mul_one, hsumA]
  calc
    weightProj (insert s A) χ ν = weightProj (insert s A) χ ν * 1 := (mul_one _).symm
    _ = ∑ i ∈ Finset.range (A.card + 1),
        ((if ν = i then weightProj A χ i * weightProj {s} χ 0 else 0) +
          if ν = i + 1 then weightProj A χ i * weightProj {s} χ 1 else 0) := by
      rw [hone, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_add,
        addition_weightProj_mul_of_eigen (insert s A) χ hχ _ (i + 0) (hmem i 0 hi (by omega)) (hW i 0) ν,
        addition_weightProj_mul_of_eigen (insert s A) χ hχ _ (i + 1) (hmem i 1 hi le_rfl) (hW i 1) ν]
      rfl
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]

private lemma addition_insert_weight_first
    (A : Finset V) (s : V) (hs : s ∉ A) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1)
    (ν : ℕ) (hν : 2 * ν ≤ A.card) :
    spinProj A (A.card - 2 * ν) * weightProj (insert s A) χ ν =
      topProj A χ ν * siteOp s (Matrix.vecMulVec χ (star χ)) := by
  rw [addition_weightProj_insert A s hs χ hχ ν (by omega), addition_weightProj_singleton_zero, mul_add,
    ← mul_assoc, Finset.mul_sum, Finset.sum_eq_zero, add_zero]
  · rfl
  · intro i _
    by_cases hi : ν = i + 1
    · subst hi
      rw [if_pos rfl, ← mul_assoc, addition_spinProj_mul_weightProj_zero A χ hχ i hν, zero_mul]
    · rw [if_neg hi, mul_zero]

private lemma addition_insert_weight_highest
    (A : Finset V) (s : V) (hs : s ∉ A) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1)
    (ν : ℕ) (hν : 2 * ν ≤ A.card) :
    let M : Op V := topProj A χ ν * siteOp s (Matrix.vecMulVec χ (star χ))
    spinProj A (A.card - 2 * ν) * weightProj (insert s A) χ ν = M ∧
      raise (insert s A) χ * M = 0 ∧
      (∑ a, (nvec χ a : ℂ) • spinA (insert s A) a) * M =
        (((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1 / 2) • M := by
  let P : Op V := topProj A χ ν
  let U : Op V := siteOp s (Matrix.vecMulVec χ (star χ))
  let L : Op V := siteOp s (Matrix.vecMulVec χ (star (perp χ)))
  let Ns : Op V := ∑ a, (nvec χ a : ℂ) • spinA {s} a
  let NA : Op V := ∑ a, (nvec χ a : ℂ) • spinA A a
  have hTopR : raise A χ * P = 0 :=
    (topProj_facts A χ hχ ν hν).2.2.1
  have hTopN :
      NA * P = (((A.card - 2 * ν : ℕ) : ℂ) / 2) • P :=
    (topProj_facts A χ hχ ν hν).2.2.2
  have hLocalR : L * U = 0 := by
    have hh := (raise_mul_weightProj ({s} : Finset V) χ hχ 0).2
    simpa only [raise, Finset.sum_singleton,
      addition_weightProj_singleton_zero, L, U] using hh
  have hLocalN : Ns * U = (1 / 2 : ℂ) • U := by
    have hh := (weightProj_facts ({s} : Finset V) χ hχ 0).2.2.1
    simpa only [addition_weightProj_singleton_zero, Finset.card_singleton,
      Nat.cast_one, Nat.cast_zero, sub_zero, Ns, U] using hh
  have hLcomm : L * P = P * L :=
    (addition_topProj_siteOp_commute A s hs χ hχ ν
      (Matrix.vecMulVec χ (star (perp χ)))).eq.symm
  have hNscomm : Ns * P = P * Ns := by
    dsimp only [Ns]
    simp only [Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm]
    apply Finset.sum_congr rfl
    intro a ha
    have hc : spinA {s} a * P = P * spinA {s} a := by
      simpa only [spinA, Finset.sum_singleton, P] using
        (addition_topProj_siteOp_commute A s hs χ hχ ν
          ((1 / 2 : ℂ) • sigma a)).eq.symm
    rw [hc]
  have hRaiseInsert : raise (insert s A) χ = L + raise A χ := by
    simp [raise, L, Finset.sum_insert, hs]
  have hNInsert :
      (∑ a, (nvec χ a : ℂ) • spinA (insert s A) a) = Ns + NA := by
    have hi (a : Fin 3) :
        spinA (insert s A) a = spinA {s} a + spinA A a := by
      simp [spinA, Finset.sum_insert, hs]
    simp only [hi, smul_add, Finset.sum_add_distrib, Ns, NA]
  change spinProj A (A.card - 2 * ν) * weightProj (insert s A) χ ν = P * U ∧
    raise (insert s A) χ * (P * U) = 0 ∧
    (∑ a, (nvec χ a : ℂ) • spinA (insert s A) a) * (P * U) =
      (((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1 / 2) • (P * U)
  refine ⟨addition_insert_weight_first A s hs χ hχ ν hν, ?_, ?_⟩
  · calc
      raise (insert s A) χ * (P * U) =
          L * (P * U) + raise A χ * (P * U) := by
        rw [hRaiseInsert, add_mul]
      _ = P * (L * U) + (raise A χ * P) * U := by
        rw [← mul_assoc L P U, hLcomm, mul_assoc P L U,
          ← mul_assoc (raise A χ) P U]
      _ = 0 := by rw [hLocalR, hTopR, mul_zero, zero_mul, add_zero]
  · calc
      (∑ a, (nvec χ a : ℂ) • spinA (insert s A) a) * (P * U) =
          Ns * (P * U) + NA * (P * U) := by
        rw [hNInsert, add_mul]
      _ = P * (Ns * U) + (NA * P) * U := by
        rw [← mul_assoc Ns P U, hNscomm, mul_assoc P Ns U,
          ← mul_assoc NA P U]
      _ = P * ((1 / 2 : ℂ) • U) +
          ((((A.card - 2 * ν : ℕ) : ℂ) / 2) • P) * U := by
        rw [hLocalN, hTopN]
      _ = (((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1 / 2) • (P * U) := by
        simp only [mul_smul_comm, smul_mul_assoc]
        module

private lemma addition_spinProj_mul_topProj_core
    (A : Finset V) (s : V) (hs : s ∉ A) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1)
    (ν : ℕ) (hν : 2 * ν ≤ A.card) :
    spinProj A (A.card - 2 * ν) * topProj (insert s A) χ ν =
      topProj A χ ν * siteOp s (Matrix.vecMulVec χ (star χ)) := by
  let k : ℕ := A.card - 2 * ν
  let M : Op V := topProj A χ ν * siteOp s (Matrix.vecMulVec χ (star χ))
  obtain ⟨hW, hR, hN⟩ := addition_insert_weight_highest A s hs χ hχ ν hν
  have hW' : spinProj A k * weightProj (insert s A) χ ν = M := hW
  have hR' : raise (insert s A) χ * M = 0 := hR
  have hN' :
      (∑ a, (nvec χ a : ℂ) • spinA (insert s A) a) * M =
        ((k : ℂ) / 2 + 1 / 2) • M := hN
  have hEig :
      totSq (insert s A) * M = addition_eigenvalue (k + 1) • M := by
    have he := addition_highest_weight_eigen (insert s A) χ hχ M
      ((k : ℂ) / 2 + 1 / 2) hR' hN'
    have hcoeff :
        ((k : ℂ) / 2 + 1 / 2) * ((k : ℂ) / 2 + 1 / 2 + 1) =
          addition_eigenvalue (k + 1) := by
      simp only [addition_eigenvalue, Nat.cast_add, Nat.cast_one]
      ring
    rw [hcoeff] at he
    exact he
  have hQM : spinProj (insert s A) (k + 1) * M = M :=
    addition_spinProj_mul_of_eigen (insert s A) M (k + 1) hEig
  have hcard : (insert s A).card - 2 * ν = k + 1 := by
    dsimp only [k]
    rw [Finset.card_insert_of_notMem hs]
    omega
  change spinProj A k *
    (spinProj (insert s A) ((insert s A).card - 2 * ν) *
      weightProj (insert s A) χ ν) = M
  rw [hcard, ← mul_assoc,
    (addition_spinProj_commute_insert A s hs k (k + 1)).eq, mul_assoc, hW']
  exact hQM

/-- A highest weight vector of `A` with an aligned spin at `s` is a highest weight vector of `A ∪ {s}`, and all with
total spin `k/2` in `A` are of this form. -/
theorem spinProj_mul_topProj (A : Finset V) (s : V) (hs : s ∉ A) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) (ν : ℕ)
    (hν : 2 * ν ≤ A.card) :
    spinProj A (A.card - 2 * ν) * topProj (insert s A) χ ν =
      topProj A χ ν * siteOp s (Matrix.vecMulVec χ (star χ)) := by
  exact addition_spinProj_mul_topProj_core A s hs χ hχ ν hν

private lemma addition_quad_zero (Ψ : Cfg V → ℂ) :
    quad (0 : Op V) Ψ = 0 := by
  change (∑ σ, star (Ψ σ) * (∑ τ, (0 : ℂ) * Ψ τ)).re = 0
  simp

private lemma addition_quad_add (M N : Op V) (Ψ : Cfg V → ℂ) :
    quad (M + N) Ψ = quad M Ψ + quad N Ψ := by
  change
    (∑ σ, star (Ψ σ) * (∑ τ, (M σ τ + N σ τ) * Ψ τ)).re =
      (∑ σ, star (Ψ σ) * (∑ τ, M σ τ * Ψ τ)).re +
        (∑ σ, star (Ψ σ) * (∑ τ, N σ τ * Ψ τ)).re
  simp only [add_mul, Finset.sum_add_distrib, mul_add, Complex.add_re]

private lemma addition_quad_sub (M N : Op V) (Ψ : Cfg V → ℂ) :
    quad (M - N) Ψ = quad M Ψ - quad N Ψ := by
  have h := addition_quad_add (M - N) N Ψ
  rw [sub_add_cancel] at h
  linarith

private lemma addition_quad_real_smul (r : ℝ) (M : Op V) (Ψ : Cfg V → ℂ) :
    quad ((r : ℂ) • M) Ψ = r * quad M Ψ := by
  have h :
      (∑ σ, star (Ψ σ) * (∑ τ, ((r : ℂ) * M σ τ) * Ψ τ)) =
        (r : ℂ) * (∑ σ, star (Ψ σ) * (∑ τ, M σ τ * Ψ τ)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    apply Finset.sum_congr rfl
    intro τ hτ
    ring
  change
    (∑ σ, star (Ψ σ) * (∑ τ, ((r : ℂ) * M σ τ) * Ψ τ)).re =
      r * (∑ σ, star (Ψ σ) * (∑ τ, M σ τ * Ψ τ)).re
  rw [h]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma addition_quad_sum {ι : Type*} (I : Finset ι)
    (M : ι → Op V) (Ψ : Cfg V → ℂ) :
    quad (∑ i ∈ I, M i) Ψ = ∑ i ∈ I, quad (M i) Ψ := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, addition_quad_zero]
  | @insert i I hi ih =>
      simp only [Finset.sum_insert hi, addition_quad_add, ih]

private lemma addition_quad_star_mul_self_nonneg (M : Op V) (Ψ : Cfg V → ℂ) :
    0 ≤ quad (star M * M) Ψ := by
  have heq :
      star Ψ ⬝ᵥ (star M * M) *ᵥ Ψ =
        ∑ ρ, star ((M *ᵥ Ψ) ρ) * ((M *ᵥ Ψ) ρ) := by
    change
      (∑ σ, star (Ψ σ) *
        (∑ τ, (∑ ρ, star (M ρ σ) * M ρ τ) * Ψ τ)) =
        ∑ ρ, star (∑ σ, M ρ σ * Ψ σ) * (∑ τ, M ρ τ * Ψ τ)
    simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    calc
      (∑ σ, ∑ τ, ∑ ρ,
          star (Ψ σ) * ((star (M ρ σ) * M ρ τ) * Ψ τ)) =
        ∑ σ, ∑ ρ, ∑ τ,
          star (Ψ σ) * ((star (M ρ σ) * M ρ τ) * Ψ τ) := by
        apply Finset.sum_congr rfl
        intro σ hσ
        rw [Finset.sum_comm]
      _ = ∑ ρ, ∑ σ, ∑ τ,
          star (Ψ σ) * ((star (M ρ σ) * M ρ τ) * Ψ τ) := by
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro ρ hρ
        rw [Finset.sum_comm]
        simp only [mul_assoc]
  change 0 ≤ (star Ψ ⬝ᵥ (star M * M) *ᵥ Ψ).re
  rw [heq]
  have hpos (ρ : Cfg V) :
      0 ≤ (star ((M *ᵥ Ψ) ρ) * ((M *ᵥ Ψ) ρ)).re := by
    change 0 ≤ (conj ((M *ᵥ Ψ) ρ) * ((M *ᵥ Ψ) ρ)).re
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (((M *ᵥ Ψ) ρ).re), sq_nonneg (((M *ᵥ Ψ) ρ).im)]
  have hsum (J : Finset (Cfg V)) :
      0 ≤ (∑ ρ ∈ J, star ((M *ᵥ Ψ) ρ) * ((M *ᵥ Ψ) ρ)).re := by
    induction J using Finset.induction_on with
    | empty =>
        simp
    | @insert ρ J hρ ih =>
        rw [Finset.sum_insert hρ, Complex.add_re]
        exact add_nonneg (hpos ρ) ih
  exact hsum Finset.univ

private lemma addition_lowered_facts
    (A : Finset V) (s : V) (hs : s ∉ A) (k : ℕ) :
    IsSelfAdjoint (spinProj A (k + 1) * spinProj (insert s A) k) ∧
      (spinProj A (k + 1) * spinProj (insert s A) k) *
        (spinProj A (k + 1) * spinProj (insert s A) k) =
          spinProj A (k + 1) * spinProj (insert s A) k := by
  let P : Op V := spinProj A (k + 1)
  let Q : Op V := spinProj (insert s A) k
  have hpstar : star P = P := ((spinProj_facts A).1 (k + 1)).1
  have hqstar : star Q = Q := ((spinProj_facts (insert s A)).1 k).1
  have hpid : P * P = P := ((spinProj_facts A).1 (k + 1)).2.1
  have hqid : Q * Q = Q := ((spinProj_facts (insert s A)).1 k).2.1
  have hc : P * Q = Q * P :=
    (addition_spinProj_commute_insert A s hs (k + 1) k).eq
  constructor
  · change star (P * Q) = P * Q
    rw [star_mul, hqstar, hpstar, ← hc]
  · change (P * Q) * (P * Q) = P * Q
    calc
      (P * Q) * (P * Q) = P * (Q * P) * Q := by noncomm_ring
      _ = P * (P * Q) * Q := by rw [← hc]
      _ = (P * P) * (Q * Q) := by noncomm_ring
      _ = P * Q := by rw [hpid, hqid]

private lemma addition_lowered_orthogonal
    (A : Finset V) (s : V) (hs : s ∉ A) (k l : ℕ) (hkl : k ≠ l) :
    (spinProj A (k + 1) * spinProj (insert s A) k) *
      (spinProj A (l + 1) * spinProj (insert s A) l) = 0 := by
  have hc :
      spinProj (insert s A) k * spinProj A (l + 1) =
        spinProj A (l + 1) * spinProj (insert s A) k :=
    (addition_spinProj_commute_insert A s hs (l + 1) k).eq.symm
  have hn : k + 1 ≠ l + 1 := by omega
  calc
    (spinProj A (k + 1) * spinProj (insert s A) k) *
        (spinProj A (l + 1) * spinProj (insert s A) l) =
      spinProj A (k + 1) *
        (spinProj (insert s A) k * spinProj A (l + 1)) *
          spinProj (insert s A) l := by noncomm_ring
    _ = spinProj A (k + 1) *
        (spinProj A (l + 1) * spinProj (insert s A) k) *
          spinProj (insert s A) l := by rw [hc]
    _ = (spinProj A (k + 1) * spinProj A (l + 1)) *
        (spinProj (insert s A) k * spinProj (insert s A) l) := by noncomm_ring
    _ = 0 := by
      rw [(spinProj_facts A).2.1 (k + 1) (l + 1) hn, zero_mul]

private lemma addition_lowered_energy
    (A : Finset V) (s : V) (hs : s ∉ A) (k : ℕ) :
    (∑ q ∈ A, pairOp s q) *
        (spinProj A (k + 1) * spinProj (insert s A) k) =
      (((A.card : ℝ) / 4 + ((k : ℝ) + 3) / 4 : ℝ) : ℂ) •
        (spinProj A (k + 1) * spinProj (insert s A) k) := by
  let R : Op V := spinProj A (k + 1) * spinProj (insert s A) k
  have hc := (addition_spinProj_commute_insert A s hs (k + 1) k).eq
  have hS : totSq A * R = addition_eigenvalue (k + 1) • R := by
    dsimp only [R]
    rw [← mul_assoc, addition_spinProj_eigen, smul_mul_assoc]
  have hT : totSq (insert s A) * R = addition_eigenvalue k • R := by
    dsimp only [R]
    calc
      totSq (insert s A) *
          (spinProj A (k + 1) * spinProj (insert s A) k) =
        totSq (insert s A) *
          (spinProj (insert s A) k * spinProj A (k + 1)) := by rw [hc]
      _ = addition_eigenvalue k •
          (spinProj (insert s A) k * spinProj A (k + 1)) := by
        rw [← mul_assoc, addition_spinProj_eigen, smul_mul_assoc]
      _ = addition_eigenvalue k •
          (spinProj A (k + 1) * spinProj (insert s A) k) := by rw [← hc]
  have hh := congrArg (fun M : Op V => M * R) (totSq_insert A s hs)
  simp only [add_mul, smul_mul_assoc, one_mul] at hh
  rw [hT, hS] at hh
  have hx2 :
      (2 : ℂ) • (spinDot s A * R) =
        addition_eigenvalue k • R -
          (addition_eigenvalue (k + 1) • R + (3 / 4 : ℂ) • R) := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact hh.symm
  have hx :
      spinDot s A * R =
        (1 / 2 : ℂ) •
          (addition_eigenvalue k • R -
            (addition_eigenvalue (k + 1) • R + (3 / 4 : ℂ) • R)) := by
    calc
      spinDot s A * R = (1 / 2 : ℂ) • ((2 : ℂ) • (spinDot s A * R)) := by
        simp [smul_smul]
      _ = (1 / 2 : ℂ) •
          (addition_eigenvalue k • R -
            (addition_eigenvalue (k + 1) • R + (3 / 4 : ℂ) • R)) := by rw [hx2]
  change (∑ q ∈ A, pairOp s q) * R =
    (((A.card : ℝ) / 4 + ((k : ℝ) + 3) / 4 : ℝ) : ℂ) • R
  rw [sum_pairOp_site A s hs]
  simp only [sub_mul, smul_mul_assoc, one_mul]
  change ((A.card : ℂ) / 4) • R - spinDot s A * R = _
  rw [hx]
  push_cast
  simp only [addition_eigenvalue, Nat.cast_add, Nat.cast_one,
    smul_sub, smul_add, smul_smul]
  module

private lemma addition_spin_lowered_nonempty
    (A : Finset V) (s : V) (hs : s ∉ A) (hA : A ≠ ∅) (Ψ : Cfg V → ℂ) :
    ∑ k ∈ Finset.range (A.card + 1),
        quad (spinProj A (k + 1) * spinProj (insert s A) k) Ψ ≤
      4 / (A.card : ℝ) * ∑ q ∈ A, pairE s q Ψ := by
  let I := Finset.range (A.card + 1)
  let Rk : ℕ → Op V := fun k =>
    spinProj A (k + 1) * spinProj (insert s A) k
  let R : Op V := ∑ k ∈ I, Rk k
  let H : Op V := ∑ q ∈ A, pairOp s q
  let B : Op V := 1 - R
  have hkstar (k : ℕ) : star (Rk k) = Rk k :=
    (addition_lowered_facts A s hs k).1
  have hkidem (k : ℕ) : Rk k * Rk k = Rk k :=
    (addition_lowered_facts A s hs k).2
  have horth (k l : ℕ) (hkl : k ≠ l) : Rk k * Rk l = 0 :=
    addition_lowered_orthogonal A s hs k l hkl
  have henergy (k : ℕ) :
      H * Rk k =
        (((A.card : ℝ) / 4 + ((k : ℝ) + 3) / 4 : ℝ) : ℂ) • Rk k :=
    addition_lowered_energy A s hs k
  have hHstar : star H = H := by
    change star (∑ q ∈ A, pairOp s q) = ∑ q ∈ A, pairOp s q
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hsq : s ≠ q := by
      intro he
      subst q
      exact hs hq
    exact (pairOp_proj hsq).1
  have hcommk (k : ℕ) : Rk k * H = H * Rk k := by
    have hh := congrArg star (henergy k)
    have hr :
        Rk k * H =
          (((A.card : ℝ) / 4 + ((k : ℝ) + 3) / 4 : ℝ) : ℂ) • Rk k := by
      simpa [star_mul, star_smul, hHstar, hkstar] using hh
    rw [hr, henergy k]
  have hRstar : star R = R := by
    change star (∑ k ∈ I, Rk k) = ∑ k ∈ I, Rk k
    simp only [star_sum, hkstar]
  have hRkR (k : ℕ) (hk : k ∈ I) : Rk k * R = Rk k := by
    change Rk k * (∑ l ∈ I, Rk l) = Rk k
    rw [Finset.mul_sum]
    calc
      (∑ l ∈ I, Rk k * Rk l) = Rk k * Rk k := by
        apply Finset.sum_eq_single k
        · intro l hl hlk
          exact horth k l (Ne.symm hlk)
        · intro hnot
          exact (hnot hk).elim
      _ = Rk k := hkidem k
  have hRR : R * R = R := by
    calc
      R * R = ∑ k ∈ I, Rk k * R := by
        dsimp only [R]
        rw [Finset.sum_mul]
      _ = ∑ k ∈ I, Rk k := by
        apply Finset.sum_congr rfl
        intro k hk
        exact hRkR k hk
      _ = R := rfl
  have hRH : R * H = H * R := by
    change (∑ k ∈ I, Rk k) * H = H * (∑ k ∈ I, Rk k)
    simp only [Finset.sum_mul, Finset.mul_sum, hcommk]
  have hBstar : star B = B := by
    change star ((1 : Op V) - R) = (1 : Op V) - R
    rw [star_sub, star_one, hRstar]
  have hRHR : R * H * R = H * R := by
    rw [hRH, mul_assoc, hRR]
  have hBHB : star B * H * B = H - H * R := by
    rw [hBstar]
    change ((1 : Op V) - R) * H * ((1 : Op V) - R) = H - H * R
    calc
      ((1 : Op V) - R) * H * ((1 : Op V) - R) =
          H - H * R - R * H + R * H * R := by noncomm_ring
      _ = H - H * R := by
        rw [hRHR, hRH]
        noncomm_ring
  have hgram_sum :
      (∑ q ∈ A, star (pairOp s q * B) * (pairOp s q * B)) =
        star B * H * B := by
    change (∑ q ∈ A, star (pairOp s q * B) * (pairOp s q * B)) =
      star B * (∑ q ∈ A, pairOp s q) * B
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q hq
    have hsq : s ≠ q := by
      intro he
      subst q
      exact hs hq
    have hpstar : star (pairOp s q) = pairOp s q := (pairOp_proj hsq).1
    have hpid : pairOp s q * pairOp s q = pairOp s q := (pairOp_proj hsq).2.1
    rw [star_mul, hpstar]
    calc
      (star B * pairOp s q) * (pairOp s q * B) =
          star B * (pairOp s q * pairOp s q) * B := by noncomm_ring
      _ = star B * pairOp s q * B := by rw [hpid]
  have hres' : 0 ≤ quad (H - H * R) Ψ := by
    rw [← hBHB, ← hgram_sum, addition_quad_sum]
    apply Finset.sum_nonneg
    intro q hq
    exact addition_quad_star_mul_self_nonneg (pairOp s q * B) Ψ
  have hres : quad (H * R) Ψ ≤ quad H Ψ := by
    rw [addition_quad_sub] at hres'
    linarith
  have hposk (k : ℕ) : 0 ≤ quad (Rk k) Ψ := by
    have hh := addition_quad_star_mul_self_nonneg (Rk k) Ψ
    simpa only [hkstar k, hkidem k] using hh
  have hweighted :
      quad (H * R) Ψ =
        ∑ k ∈ I, ((A.card : ℝ) / 4 + ((k : ℝ) + 3) / 4) * quad (Rk k) Ψ := by
    change quad (H * (∑ k ∈ I, Rk k)) Ψ = _
    rw [Finset.mul_sum, addition_quad_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [henergy k, addition_quad_real_smul]
  have hlower :
      (A.card : ℝ) / 4 * (∑ k ∈ I, quad (Rk k) Ψ) ≤ quad (H * R) Ψ := by
    rw [hweighted, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    apply mul_le_mul_of_nonneg_right _ (hposk k)
    have hp : 0 ≤ ((k : ℝ) + 3) / 4 := by positivity
    linarith
  have hquadH : quad H Ψ = ∑ q ∈ A, pairE s q Ψ := by
    change quad (∑ q ∈ A, pairOp s q) Ψ = _
    rw [addition_quad_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hsq : s ≠ q := by
      intro he
      subst q
      exact hs hq
    exact (pairOp_proj hsq).2.2 Ψ
  have hcost :
      (A.card : ℝ) / 4 * (∑ k ∈ I, quad (Rk k) Ψ) ≤ ∑ q ∈ A, pairE s q Ψ := by
    rw [← hquadH]
    exact hlower.trans hres
  have hnNat : 0 < A.card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
  have hn : 0 < (A.card : ℝ) := by exact_mod_cast hnNat
  have hratio :
      (∑ k ∈ I, quad (Rk k) Ψ) ≤
        (∑ q ∈ A, pairE s q Ψ) / ((A.card : ℝ) / 4) := by
    apply (le_div_iff₀ (show 0 < (A.card : ℝ) / 4 by positivity)).2
    nlinarith [hcost]
  change (∑ k ∈ I, quad (Rk k) Ψ) ≤ _
  calc
    (∑ k ∈ I, quad (Rk k) Ψ) ≤
        (∑ q ∈ A, pairE s q Ψ) / ((A.card : ℝ) / 4) := hratio
    _ = 4 / (A.card : ℝ) * ∑ q ∈ A, pairE s q Ψ := by
      field_simp [ne_of_gt hn] <;> ring

/-- If the spin at `s` lowers the total spin of `A`, then this costs singlets of `s` with the spins of `A`. -/
theorem spin_lowered (A : Finset V) (s : V) (hs : s ∉ A) (Ψ : Cfg V → ℂ) :
    ∑ k ∈ Finset.range (A.card + 1), quad (spinProj A (k + 1) * spinProj (insert s A) k) Ψ ≤
      4 / (A.card : ℝ) * ∑ q ∈ A, pairE s q Ψ := by
  by_cases hA : A = ∅
  · subst A
    have hz : spinProj (∅ : Finset V) 1 = 0 := by
      by_contra hz
      have hh := ((spinProj_facts (∅ : Finset V)).2.2.1 1 hz).1
      simpa using hh
    simp [hz, quad]
  · exact addition_spin_lowered_nonempty A s hs hA Ψ

end HubbardDoping.Spin
