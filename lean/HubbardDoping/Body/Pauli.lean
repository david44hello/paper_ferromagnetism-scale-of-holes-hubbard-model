-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! # The Pauli principle for the one-particle density matrix -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Body

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The value of an antisymmetric function of a list of points, written with a function `F` on finite sets and a sign
rule `sg`: one point is `x` and the others are `Y`. It is zero if `x` is one of the others. -/
def amp {M : Type*} [AddCommGroup M] [Module ℂ M] (sg : V → V → ℝ) (F : Finset V → M) (Y : Finset V) (x : V) : M :=
  if x ∈ Y then 0 else ((∏ z ∈ Y, sg z x : ℝ) : ℂ) • F (insert x Y)

/-- Reindexing by `Y ↦ insert x Y`. -/
private lemma sum_flip {β : Type*} [AddCommMonoid β] (x : V) (g : Finset V → β) :
    ∑ Y : Finset V, (if x ∈ Y then 0 else g (insert x Y)) = ∑ X : Finset V, (if x ∈ X then g X else 0) := by
  have h1 : ∑ Y : Finset V, (if x ∈ Y then 0 else g (insert x Y))
      = ∑ Y ∈ Finset.univ.filter (fun Y : Finset V => x ∉ Y), g (insert x Y) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases h : x ∈ Y <;> simp [h]
  rw [h1, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun Y => insert x Y) (fun X => X.erase x) ?_ ?_ ?_ ?_ ?_
  · intro Y _
    simp
  · intro X _
    simp
  · intro Y hY
    exact Finset.erase_insert (Finset.mem_filter.mp hY).2
  · intro X hX
    exact Finset.insert_erase (Finset.mem_filter.mp hX).2
  · intro Y _
    rfl

omit [Fintype V] [DecidableEq V] in
/-- The sign product. -/
private lemma sign_sq (sg : V → V → ℝ) (hsq : ∀ z x, sg z x * sg z x = 1) (Y : Finset V) (x : V) :
    (∏ z ∈ Y, sg z x) * (∏ z ∈ Y, sg z x) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun z _ => hsq z x

/-- Diagonal part of the anticommutation relation. -/
private lemma car_diag (sg : V → V → ℝ) (hsq : ∀ z x, sg z x * sg z x = 1) (F : Finset V → ℂ) (x : V) :
    ∑ Y : Finset V, amp sg F Y x * (starRingEnd ℂ) (amp sg F Y x)
      + ∑ X : Finset V, (if x ∈ X then ((∏ z ∈ X.erase x, sg z x : ℝ) : ℂ) * F (X.erase x) else 0)
          * (starRingEnd ℂ) (if x ∈ X then ((∏ z ∈ X.erase x, sg z x : ℝ) : ℂ) * F (X.erase x) else 0)
      = ∑ X : Finset V, F X * (starRingEnd ℂ) (F X) := by
  have hs : ∀ (Y : Finset V) (u : ℂ), (((∏ z ∈ Y, sg z x : ℝ) : ℂ) * u)
      * (starRingEnd ℂ) (((∏ z ∈ Y, sg z x : ℝ) : ℂ) * u) = u * (starRingEnd ℂ) u := by
    intro Y u
    have h : ((∏ z ∈ Y, sg z x : ℝ) : ℂ) * ((∏ z ∈ Y, sg z x : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, sign_sq sg hsq Y x, Complex.ofReal_one]
    rw [map_mul, Complex.conj_ofReal]
    calc _ = (((∏ z ∈ Y, sg z x : ℝ) : ℂ) * ((∏ z ∈ Y, sg z x : ℝ) : ℂ)) * (u * (starRingEnd ℂ) u) := by ring
      _ = _ := by rw [h, one_mul]
  have h1 : ∑ Y : Finset V, amp sg F Y x * (starRingEnd ℂ) (amp sg F Y x)
      = ∑ X : Finset V, (if x ∈ X then F X * (starRingEnd ℂ) (F X) else 0) := by
    rw [← sum_flip x (fun X => F X * (starRingEnd ℂ) (F X))]
    refine Finset.sum_congr rfl fun Y _ => ?_
    unfold amp
    by_cases h : x ∈ Y
    · rw [ite_eq_left h, ite_eq_left h, zero_mul]
    · rw [ite_eq_right h, ite_eq_right h, smul_eq_mul]
      exact hs Y _
  have h2 : ∑ X : Finset V, (if x ∈ X then ((∏ z ∈ X.erase x, sg z x : ℝ) : ℂ) * F (X.erase x) else 0)
          * (starRingEnd ℂ) (if x ∈ X then ((∏ z ∈ X.erase x, sg z x : ℝ) : ℂ) * F (X.erase x) else 0)
      = ∑ Y : Finset V, (if x ∈ Y then 0 else F Y * (starRingEnd ℂ) (F Y)) := by
    have e1 : ∀ X : Finset V, (if x ∈ X then ((∏ z ∈ X.erase x, sg z x : ℝ) : ℂ) * F (X.erase x) else 0)
          * (starRingEnd ℂ) (if x ∈ X then ((∏ z ∈ X.erase x, sg z x : ℝ) : ℂ) * F (X.erase x) else 0)
        = (if x ∈ X then F (X.erase x) * (starRingEnd ℂ) (F (X.erase x)) else 0) := by
      intro X
      by_cases h : x ∈ X
      · rw [ite_eq_left h, ite_eq_left h]
        exact hs _ _
      · rw [ite_eq_right h, ite_eq_right h, zero_mul]
    rw [Finset.sum_congr rfl fun X _ => e1 X,
      ← sum_flip x (fun X => F (X.erase x) * (starRingEnd ℂ) (F (X.erase x)))]
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases h : x ∈ Y
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, Finset.erase_insert h]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases h : x ∈ X <;> simp [h]

/-- Reindexing by `Z ↦ Z ∪ {x, y}`. -/
private lemma sum_flip_two {β : Type*} [AddCommMonoid β] {x y : V} (hxy : x ≠ y) (g : Finset V → β) :
    ∑ X : Finset V, (if x ∈ X then (if y ∈ X then g X else 0) else 0)
      = ∑ Z : Finset V, (if y ∈ Z then 0 else (if x ∈ Z then 0 else g (insert x (insert y Z)))) := by
  rw [← sum_flip x (fun X => if y ∈ X then g X else 0)]
  have e1 : ∀ Y : Finset V, (if x ∈ Y then 0 else (if y ∈ insert x Y then g (insert x Y) else 0))
      = (if y ∈ Y then (if x ∈ Y then 0 else g (insert x Y)) else 0) := by
    intro Y
    by_cases h : x ∈ Y <;> by_cases h' : y ∈ Y <;> simp [h, h', hxy.symm]
  rw [Finset.sum_congr rfl fun Y _ => e1 Y,
    ← sum_flip y (fun Y => if x ∈ Y then 0 else g (insert x Y))]
  refine Finset.sum_congr rfl fun Z _ => ?_
  by_cases h : x ∈ Z <;> by_cases h' : y ∈ Z <;> simp [h, h', hxy]

/-- Off-diagonal part of the anticommutation relation. -/
private lemma car_off (sg : V → V → ℝ) (hsq : ∀ z x, sg z x * sg z x = 1)
    (hanti : ∀ z x, z ≠ x → sg x z = -sg z x) (F : Finset V → ℂ) {x y : V} (hxy : x ≠ y) :
    ∑ Y : Finset V, amp sg F Y x * (starRingEnd ℂ) (amp sg F Y y)
      + ∑ X : Finset V, (if y ∈ X then ((∏ z ∈ X.erase y, sg z y : ℝ) : ℂ) * F (X.erase y) else 0)
          * (starRingEnd ℂ) (if x ∈ X then ((∏ z ∈ X.erase x, sg z x : ℝ) : ℂ) * F (X.erase x) else 0)
      = 0 := by
  have e1 : ∀ X : Finset V, (if y ∈ X then ((∏ z ∈ X.erase y, sg z y : ℝ) : ℂ) * F (X.erase y) else 0)
          * (starRingEnd ℂ) (if x ∈ X then ((∏ z ∈ X.erase x, sg z x : ℝ) : ℂ) * F (X.erase x) else 0)
      = (if x ∈ X then (if y ∈ X then (((∏ z ∈ X.erase y, sg z y : ℝ) : ℂ) * F (X.erase y))
          * (starRingEnd ℂ) (((∏ z ∈ X.erase x, sg z x : ℝ) : ℂ) * F (X.erase x)) else 0) else 0) := by
    intro X
    by_cases h : x ∈ X
    · by_cases h' : y ∈ X
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h', ite_eq_left h']
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_right h', ite_eq_right h', zero_mul]
    · rw [ite_eq_right h, ite_eq_right h, map_zero, mul_zero]
  rw [Finset.sum_congr rfl fun X _ => e1 X,
    sum_flip_two hxy (fun X => (((∏ z ∈ X.erase y, sg z y : ℝ) : ℂ) * F (X.erase y))
          * (starRingEnd ℂ) (((∏ z ∈ X.erase x, sg z x : ℝ) : ℂ) * F (X.erase x))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun Z _ => ?_
  unfold amp
  by_cases h' : y ∈ Z
  · rw [ite_eq_left h', ite_eq_left h', map_zero, mul_zero, add_zero]
  by_cases h : x ∈ Z
  · simp [h]
  have hx : x ∉ insert y Z := by simp [h, hxy]
  have hy : y ∉ insert x Z := by simp [h', hxy.symm]
  have hs : sg x y * sg y x = -1 := by
    rw [hanti x y hxy, mul_neg, hsq]
  have hsc : ((sg x y : ℝ) : ℂ) * ((sg y x : ℝ) : ℂ) = -1 := by
    rw [← Complex.ofReal_mul, hs, Complex.ofReal_neg, Complex.ofReal_one]
  rw [ite_eq_right h, ite_eq_right h', ite_eq_right h', ite_eq_right h]
  simp only [smul_eq_mul]
  rw [Finset.erase_insert hx, Finset.insert_comm x y Z, Finset.erase_insert hy,
    Finset.prod_insert h, Finset.prod_insert h']
  simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  linear_combination ((∏ z ∈ Z, sg z y : ℝ) : ℂ) * F (insert x Z) * ((∏ z ∈ Z, sg z x : ℝ) : ℂ)
    * (starRingEnd ℂ) (F (insert y Z)) * hsc

omit [DecidableEq V] in
/-- Expansion of the square of a sum. -/
private lemma expand_sq (a : V → ℂ) :
    (∑ x, a x) * (starRingEnd ℂ) (∑ x, a x) = ∑ x, ∑ y, a x * (starRingEnd ℂ) (a y) := by
  rw [map_sum, Finset.sum_mul_sum]

/-- The canonical anticommutation relation, as an identity of quadratic forms. -/
private lemma car_identity (sg : V → V → ℝ) (hsq : ∀ z x, sg z x * sg z x = 1)
    (hanti : ∀ z x, z ≠ x → sg x z = -sg z x) (F : Finset V → ℂ) (c : V → ℂ) :
    ∑ Y : Finset V, (∑ x, c x * amp sg F Y x) * (starRingEnd ℂ) (∑ x, c x * amp sg F Y x)
      + ∑ X : Finset V, (∑ x, (starRingEnd ℂ) (c x)
            * (if x ∈ X then ((∏ z ∈ X.erase x, sg z x : ℝ) : ℂ) * F (X.erase x) else 0))
          * (starRingEnd ℂ) (∑ x, (starRingEnd ℂ) (c x)
            * (if x ∈ X then ((∏ z ∈ X.erase x, sg z x : ℝ) : ℂ) * F (X.erase x) else 0))
      = (∑ x, c x * (starRingEnd ℂ) (c x)) * ∑ X : Finset V, F X * (starRingEnd ℂ) (F X) := by
  set B : Finset V → V → ℂ := fun X x =>
    if x ∈ X then ((∏ z ∈ X.erase x, sg z x : ℝ) : ℂ) * F (X.erase x) else 0 with hB
  have key : ∀ x y, ∑ Y : Finset V, amp sg F Y x * (starRingEnd ℂ) (amp sg F Y y)
      + ∑ X : Finset V, B X y * (starRingEnd ℂ) (B X x)
      = if x = y then ∑ X : Finset V, F X * (starRingEnd ℂ) (F X) else 0 := by
    intro x y
    by_cases h : x = y
    · subst h
      rw [ite_eq_left rfl]
      exact car_diag sg hsq F x
    · rw [ite_eq_right h]
      exact car_off sg hsq hanti F h
  have h1 : ∑ Y : Finset V, (∑ x, c x * amp sg F Y x) * (starRingEnd ℂ) (∑ x, c x * amp sg F Y x)
      = ∑ x, ∑ y, (c x * (starRingEnd ℂ) (c y))
          * ∑ Y : Finset V, amp sg F Y x * (starRingEnd ℂ) (amp sg F Y y) := by
    rw [Finset.sum_congr rfl fun Y _ => expand_sq (fun x => c x * amp sg F Y x), Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [map_mul]
    ring
  have h2 : ∑ X : Finset V, (∑ x, (starRingEnd ℂ) (c x) * B X x)
        * (starRingEnd ℂ) (∑ x, (starRingEnd ℂ) (c x) * B X x)
      = ∑ x, ∑ y, (c x * (starRingEnd ℂ) (c y))
          * ∑ X : Finset V, B X y * (starRingEnd ℂ) (B X x) := by
    rw [Finset.sum_congr rfl fun X _ => expand_sq (fun x => (starRingEnd ℂ) (c x) * B X x),
      Finset.sum_congr rfl fun X _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [map_mul, Complex.conj_conj]
    ring
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun y _ => (mul_add (c x * (starRingEnd ℂ) (c y)) _ _).symm,
    Finset.sum_congr rfl fun y _ => congrArg (fun t => c x * (starRingEnd ℂ) (c y) * t) (key x y)]
  simp

/-- The same identity for `Complex.normSq`, with the second sum dropped. -/
private lemma pauli_normSq (sg : V → V → ℝ) (hsq : ∀ z x, sg z x * sg z x = 1)
    (hanti : ∀ z x, z ≠ x → sg x z = -sg z x) (F : Finset V → ℂ) (c : V → ℂ) :
    ∑ Y : Finset V, Complex.normSq (∑ x, c x * amp sg F Y x)
      ≤ (∑ x, Complex.normSq (c x)) * ∑ X : Finset V, Complex.normSq (F X) := by
  have h := car_identity sg hsq hanti F c
  simp only [Complex.mul_conj] at h
  have h' : ∑ Y : Finset V, Complex.normSq (∑ x, c x * amp sg F Y x)
      + ∑ X : Finset V, Complex.normSq (∑ x, (starRingEnd ℂ) (c x)
            * (if x ∈ X then ((∏ z ∈ X.erase x, sg z x : ℝ) : ℂ) * F (X.erase x) else 0))
      = (∑ x, Complex.normSq (c x)) * ∑ X : Finset V, Complex.normSq (F X) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum,
      Complex.ofReal_sum, Complex.ofReal_sum]
    exact h
  rw [← h']
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun X _ => Complex.normSq_nonneg _)

/-- `0 ≤ γ ≤ ‖F‖²` for the one-particle density matrix `γ` of an antisymmetric function. -/
theorem pauli_bound (sg : V → V → ℝ) (hsq : ∀ z x, sg z x * sg z x = 1)
    (hanti : ∀ z x, z ≠ x → sg x z = -sg z x) (F : Finset V → ℂ) (c : V → ℂ) :
    ∑ Y : Finset V, ‖∑ x, c x * amp sg F Y x‖ ^ 2 ≤ (∑ x, ‖c x‖ ^ 2) * ∑ X : Finset V, ‖F X‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq]
  exact pauli_normSq sg hsq hanti F c

omit [Fintype V] in
/-- The norm of one value. -/
private lemma norm_amp_sq (sg : V → V → ℝ) (hsq : ∀ z x, sg z x * sg z x = 1)
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] (F : Finset V → M) (Y : Finset V) (x : V) :
    ‖amp sg F Y x‖ ^ 2 = if x ∈ Y then 0 else ‖F (insert x Y)‖ ^ 2 := by
  unfold amp
  by_cases h : x ∈ Y
  · rw [ite_eq_left h, ite_eq_left h, norm_zero]
    norm_num
  · rw [ite_eq_right h, ite_eq_right h, norm_smul, mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_ofReal,
      sign_sq sg hsq Y x, one_mul]

/-- Every configuration is counted once for each of its points. -/
theorem sum_amp_sq (sg : V → V → ℝ) (hsq : ∀ z x, sg z x * sg z x = 1)
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] (F : Finset V → M) (φ : V → ℝ) :
    ∑ Y : Finset V, ∑ x, φ x * ‖amp sg F Y x‖ ^ 2 = ∑ X : Finset V, (∑ x ∈ X, φ x) * ‖F X‖ ^ 2 := by
  have h1 : ∀ x : V, ∑ Y : Finset V, φ x * ‖amp sg F Y x‖ ^ 2
      = ∑ X : Finset V, (if x ∈ X then φ x * ‖F X‖ ^ 2 else 0) := by
    intro x
    rw [← sum_flip x (fun X => φ x * ‖F X‖ ^ 2)]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [norm_amp_sq sg hsq F Y x]
    by_cases h : x ∈ Y
    · rw [ite_eq_left h, ite_eq_left h, mul_zero]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_mul, Finset.sum_ite_mem, Finset.univ_inter]

end HubbardDoping.Body
