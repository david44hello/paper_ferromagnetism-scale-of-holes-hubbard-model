-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Trace.Square
public import HubbardDoping.Trace.Finite

/-! # The trace inequality for `-Δ - Q` on an interval -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Trace

open scoped Matrix ComplexOrder
open Matrix

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The matrix of `-Δ - Q` on `{0, …, M-1}` with Dirichlet conditions, for functions with values in `ℂ^α`. -/
def lineMatrix (M : ℕ) (Q : Fin M → Matrix α α ℂ) : Matrix (Fin M × α) (Fin M × α) ℂ := fun x y =>
  (if x = y then 2 else 0) - (if x.2 = y.2 ∧ (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val) then 1 else 0) -
    (if x.1 = y.1 then Q x.1 x.2 y.2 else 0)

/-- The function on `ℕ` that is `g` on `{1, …, M}`, shifted by one, and zero elsewhere. -/
def lineExt {M : ℕ} (g : Fin M × α → ℂ) (n : ℕ) (a : α) : ℂ :=
  if h : 1 ≤ n ∧ n ≤ M then g (⟨n - 1, by omega⟩, a) else 0

theorem lineMatrix_isHermitian (M : ℕ) (Q : Fin M → Matrix α α ℂ) (hQ : ∀ n, (Q n).IsHermitian) :
    (lineMatrix M Q).IsHermitian := by
  ext x y
  rw [conjTranspose_apply]
  unfold lineMatrix
  have h1 : (y = x) = (x = y) := propext eq_comm
  have h2 : (y.2 = x.2 ∧ (y.1.val + 1 = x.1.val ∨ x.1.val + 1 = y.1.val)) =
      (x.2 = y.2 ∧ (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val)) :=
    propext ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  have h3 : star (if y.1 = x.1 then Q y.1 y.2 x.2 else 0) = if x.1 = y.1 then Q x.1 x.2 y.2 else 0 := by
    by_cases h : x.1 = y.1
    · simp only [h, ite_true]
      exact (hQ y.1).apply x.2 y.2
    · have h' : ¬ y.1 = x.1 := fun e => h e.symm
      simp only [h, h', ite_false, star_zero]
  rw [star_sub, star_sub, h3]
  simp only [h1, h2]
  congr 2
  · split_ifs <;> simp
  · split_ifs <;> simp

omit [Fintype α] [DecidableEq α] in
lemma lineExt_zero {M : ℕ} (g : Fin M × α → ℂ) (a : α) : lineExt g 0 a = 0 := by
  unfold lineExt
  exact dite_eq_right (by omega)

omit [Fintype α] [DecidableEq α] in
lemma lineExt_top {M : ℕ} (g : Fin M × α → ℂ) (a : α) : lineExt g (M + 1) a = 0 := by
  unfold lineExt
  exact dite_eq_right (by omega)

omit [Fintype α] [DecidableEq α] in
lemma lineExt_succ {M : ℕ} (g : Fin M × α → ℂ) (i : Fin M) (a : α) : lineExt g (i.val + 1) a = g (i, a) := by
  unfold lineExt
  rw [dite_eq_left (⟨by omega, by omega⟩ : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ M)]
  rfl

private lemma sum_shift {M : ℕ} (g : Fin M × α → ℂ) (m : ℕ) (a : α) :
    ∑ y : Fin M × α, (if a = y.2 ∧ m = y.1.val + 1 then (1 : ℂ) else 0) * g y = lineExt g m a := by
  unfold lineExt
  by_cases h : 1 ≤ m ∧ m ≤ M
  · rw [dite_eq_left h, Finset.sum_eq_single ((⟨m - 1, by omega⟩ : Fin M), a)]
    · have h1 : a = a ∧ m = m - 1 + 1 := ⟨rfl, by omega⟩
      simp only [← h1.2, and_self, ite_true, one_mul]
    · rintro ⟨j, b⟩ _ hne
      have h1 : ¬ (a = b ∧ m = j.val + 1) := by
        rintro ⟨rfl, h2⟩
        apply hne
        congr 1
        apply Fin.ext
        simp only
        omega
      simp only [h1, ite_false, zero_mul]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero ?_
    rintro ⟨j, b⟩ _
    have h1 : ¬ (a = b ∧ m = j.val + 1) := by
      rintro ⟨_, h2⟩
      have := j.isLt
      omega
    simp only [h1, ite_false, zero_mul]

/-- The action of `lineMatrix`. -/
lemma lineMatrix_mulVec (M : ℕ) (Q : Fin M → Matrix α α ℂ) (g : Fin M × α → ℂ) (i : Fin M) (a : α) :
    (lineMatrix M Q).mulVec g (i, a) =
      2 * lineExt g (i.val + 1) a - (lineExt g (i.val + 2) a + lineExt g i.val a) -
        (Q i).mulVec (fun b => g (i, b)) a := by
  have h1 : ∑ y : Fin M × α, (if (i, a) = y then (2 : ℂ) else 0) * g y = 2 * lineExt g (i.val + 1) a := by
    rw [lineExt_succ, Finset.sum_eq_single (i, a)]
    · simp
    · intro y _ hy
      have : ¬ (i, a) = y := fun e => hy e.symm
      simp only [this, ite_false, zero_mul]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  have h2 : ∑ y : Fin M × α,
      (if a = y.2 ∧ (i.val + 1 = y.1.val ∨ y.1.val + 1 = i.val) then (1 : ℂ) else 0) * g y =
      lineExt g (i.val + 2) a + lineExt g i.val a := by
    rw [← sum_shift, ← sum_shift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← add_mul]
    congr 1
    by_cases ha : a = y.2
    · by_cases hb : i.val + 1 = y.1.val
      · have hb1 : i.val + 2 = y.1.val + 1 := by omega
        have hb2 : ¬ i.val = y.1.val + 1 := by omega
        have hb3 : i.val + 1 = y.1.val ∨ y.1.val + 1 = i.val := Or.inl hb
        simp only [ha, hb1, hb2, hb3, and_true, and_false, ite_true, ite_false, add_zero]
      · have hb1 : ¬ i.val + 2 = y.1.val + 1 := by omega
        by_cases hc : y.1.val + 1 = i.val
        · have hc1 : i.val = y.1.val + 1 := hc.symm
          have hb3 : i.val + 1 = y.1.val ∨ y.1.val + 1 = i.val := Or.inr hc
          rw [ite_eq_left ⟨ha, hb3⟩, ite_eq_right fun h => hb1 h.2, ite_eq_left ⟨ha, hc1⟩, zero_add]
        · have hc1 : ¬ i.val = y.1.val + 1 := fun e => hc e.symm
          rw [ite_eq_right fun h => h.2.elim hb hc, ite_eq_right fun h => hb1 h.2,
            ite_eq_right fun h => hc1 h.2, zero_add]
    · simp only [ha, false_and, ite_false, add_zero]
  have h3 : ∑ y : Fin M × α, (if i = y.1 then Q i a y.2 else 0) * g y = (Q i).mulVec (fun b => g (i, b)) a := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp only [ite_true]
      rfl
    · intro j _ hj
      have : ¬ i = j := fun e => hj e.symm
      simp only [this, ite_false, zero_mul, Finset.sum_const_zero]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  rw [← h1, ← h2, ← h3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  change ∑ y, lineMatrix M Q (i, a) y * g y = _
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← sub_mul, ← sub_mul]
  rfl

/-- Summation by parts. -/
private lemma sum_parts (h : ℕ → ℂ) (h0 : h 0 = 0) (m : ℕ) :
    ∑ n ∈ Finset.range m, (star (h (n + 1)) * (2 * h (n + 1) - (h (n + 2) + h n))).re =
      ∑ n ∈ Finset.range m, ‖h (n + 1) - h n‖ ^ 2 - (star (h m) * (h (m + 1) - h m)).re := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.star_def, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    ring

private lemma sum_parts_top (h : ℕ → ℂ) (M : ℕ) (h0 : h 0 = 0) (hM : h (M + 1) = 0) :
    ∑ n ∈ Finset.range M, (star (h (n + 1)) * (2 * h (n + 1) - (h (n + 2) + h n))).re =
      ∑ n ∈ Finset.range (M + 1), ‖h (n + 1) - h n‖ ^ 2 := by
  rw [sum_parts h h0, Finset.sum_range_succ, hM, ← Complex.normSq_eq_norm_sq (0 - h M), Complex.normSq_apply]
  simp only [Complex.star_def, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    Complex.zero_re, Complex.zero_im]
  ring

/-- The quadratic form of `lineMatrix`. -/
theorem lineMatrix_form (M : ℕ) (Q : Fin M → Matrix α α ℂ) (g : Fin M × α → ℂ) :
    (star g ⬝ᵥ (lineMatrix M Q).mulVec g).re =
      ∑ n ∈ Finset.range (M + 1), ∑ a, ‖lineExt g (n + 1) a - lineExt g n a‖ ^ 2 -
        ∑ n, (star (fun a => g (n, a)) ⬝ᵥ (Q n).mulVec fun a => g (n, a)).re := by
  have h1 : star g ⬝ᵥ (lineMatrix M Q).mulVec g =
      ∑ i : Fin M, ∑ a, star (lineExt g (i.val + 1) a) *
        (2 * lineExt g (i.val + 1) a - (lineExt g (i.val + 2) a + lineExt g i.val a)) -
      ∑ i : Fin M, star (fun a => g (i, a)) ⬝ᵥ (Q i).mulVec fun a => g (i, a) := by
    rw [← Finset.sum_sub_distrib]
    change ∑ y : Fin M × α, star (g y) * (lineMatrix M Q).mulVec g y = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = _ - ∑ a, star (g (i, a)) * (Q i).mulVec (fun a => g (i, a)) a
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [lineMatrix_mulVec, mul_sub (star (g (i, a))), lineExt_succ]
  rw [h1, Complex.sub_re, Complex.re_sum, Complex.re_sum]
  congr 1
  simp only [Complex.re_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range (M + 1))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← sum_parts_top (fun n => lineExt g n a) M (lineExt_zero g a) (lineExt_top g a)]
  exact Fin.sum_univ_eq_sum_range (fun n => (star (lineExt g (n + 1) a) *
    (2 * lineExt g (n + 1) a - (lineExt g (n + 2) a + lineExt g n a))).re) M

omit [DecidableEq α] in
/-- The scalar product in terms of `lineExt`. -/
private lemma sum_lineExt {M : ℕ} (g g' : Fin M × α → ℂ) :
    ∑ n ∈ Finset.range (M + 1), ∑ a, star (lineExt g n a) * lineExt g' n a = ∑ y, star (g y) * g' y := by
  rw [Finset.sum_range_succ', Fintype.sum_prod_type,
    ← Fin.sum_univ_eq_sum_range (fun n => ∑ a, star (lineExt g (n + 1) a) * lineExt g' (n + 1) a) M]
  simp only [lineExt_zero, lineExt_succ, mul_zero, Finset.sum_const_zero, add_zero]

/-- `Q` on `{1, …, M}`, shifted by one, and zero elsewhere. -/
private def lineQ {M : ℕ} (Q : Fin M → Matrix α α ℂ) (n : ℕ) : Matrix α α ℂ :=
  if h : 1 ≤ n ∧ n ≤ M then Q ⟨n - 1, by omega⟩ else 0

omit [Fintype α] [DecidableEq α] in
private lemma lineQ_succ {M : ℕ} (Q : Fin M → Matrix α α ℂ) (i : Fin M) : lineQ Q (i.val + 1) = Q i := by
  unfold lineQ
  rw [dite_eq_left (⟨by omega, by omega⟩ : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ M)]
  rfl

omit [Fintype α] [DecidableEq α] in
private lemma lineQ_isHermitian {M : ℕ} (Q : Fin M → Matrix α α ℂ) (hQ : ∀ n, (Q n).IsHermitian) (n : ℕ) :
    (lineQ Q n).IsHermitian := by
  unfold lineQ
  split_ifs with h
  · exact hQ _
  · exact isHermitian_zero

omit [DecidableEq α] in
private lemma sum_lineQ {M : ℕ} (Q : Fin M → Matrix α α ℂ) :
    ∑ n ∈ Finset.Icc 1 M, (trace (lineQ Q n * lineQ Q n)).re = ∑ n, (trace (Q n * Q n)).re := by
  have h1 : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [h1, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
    ← Fin.sum_univ_eq_sum_range (fun n => (trace (lineQ Q (1 + n) * lineQ Q (1 + n))).re) M]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm 1 i.val, lineQ_succ]

private lemma eig_orth {N : Type*} [Fintype N] [DecidableEq N] {H : Matrix N N ℂ} (hH : H.IsHermitian) (i j : N) :
    ∑ y, star ((hH.eigenvectorBasis i).ofLp y) * (hH.eigenvectorBasis j).ofLp y = if i = j then 1 else 0 := by
  rw [← orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i j]
  exact ((EuclideanSpace.inner_eq_star_dotProduct _ _).trans (dotProduct_comm _ _)).symm

private lemma eig_unit {N : Type*} [Fintype N] [DecidableEq N] {H : Matrix N N ℂ} (hH : H.IsHermitian) (j : N) :
    ∑ y, ‖(hH.eigenvectorBasis j).ofLp y‖ ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis j)
  rw [hH.eigenvectorBasis.norm_eq_one j, one_pow] at h
  exact h.symm

/-- The eigenvalues are at least `-q`. -/
private lemma neg_eig_le (M : ℕ) (Q : Fin M → Matrix α α ℂ) (hH : (lineMatrix M Q).IsHermitian) (q : ℝ)
    (hQq : ∀ n (v : α → ℂ), (star v ⬝ᵥ (Q n).mulVec v).re ≤ q * ∑ a, ‖v a‖ ^ 2) (j : Fin M × α) :
    -hH.eigenvalues j ≤ q := by
  have h1 : hH.eigenvalues j =
      (star (hH.eigenvectorBasis j).ofLp ⬝ᵥ (lineMatrix M Q).mulVec (hH.eigenvectorBasis j).ofLp).re :=
    hH.eigenvalues_eq j
  rw [lineMatrix_form] at h1
  have h2 : 0 ≤ ∑ n ∈ Finset.range (M + 1), ∑ a, ‖lineExt (hH.eigenvectorBasis j).ofLp (n + 1) a -
      lineExt (hH.eigenvectorBasis j).ofLp n a‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  have h3 : ∑ n, (star (fun a => (hH.eigenvectorBasis j).ofLp (n, a)) ⬝ᵥ
      (Q n).mulVec fun a => (hH.eigenvectorBasis j).ofLp (n, a)).re ≤ q := by
    refine (Finset.sum_le_sum fun n _ => hQq n _).trans_eq ?_
    rw [← Finset.mul_sum, ← Fintype.sum_prod_type (fun y => ‖(hH.eigenvectorBasis j).ofLp y‖ ^ 2), eig_unit, mul_one]
  linarith

private lemma rpow_three_halves (x : ℝ) (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = Real.sqrt x ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- `negMoment (3/2)` as a sum over the negative eigenvalues. -/
private lemma negMoment_eq {N : Type*} [Fintype N] [DecidableEq N] {H : Matrix N N ℂ} (hH : H.IsHermitian) :
    negMoment (3 / 2) hH = ∑ j : {j // hH.eigenvalues j < 0}, Real.sqrt (-hH.eigenvalues j.1) ^ 3 := by
  unfold negMoment
  rw [← Finset.sum_subtype (Finset.univ.filter fun j => hH.eigenvalues j < 0) (fun j => by simp)
    (fun j => Real.sqrt (-hH.eigenvalues j) ^ 3), Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : hH.eigenvalues j < 0
  · have h1 : 0 ≤ -hH.eigenvalues j := by linarith
    rw [ite_eq_left h, max_eq_right h1, rpow_three_halves _ h1]
  · have h1 : -hH.eigenvalues j ≤ 0 := by linarith
    rw [ite_eq_right h, max_eq_left h1, Real.zero_rpow (by norm_num)]

/-- The eigenvalue equation at one site. -/
private lemma eig_eq (M : ℕ) (Q : Fin M → Matrix α α ℂ) (hH : (lineMatrix M Q).IsHermitian) (j : Fin M × α)
    (i : Fin M) (a : α) :
    2 * lineExt (hH.eigenvectorBasis j).ofLp (i.val + 1) a - lineExt (hH.eigenvectorBasis j).ofLp (i.val + 2) a -
      lineExt (hH.eigenvectorBasis j).ofLp i.val a -
      ∑ b, Q i a b * lineExt (hH.eigenvectorBasis j).ofLp (i.val + 1) b =
      (hH.eigenvalues j : ℂ) * lineExt (hH.eigenvectorBasis j).ofLp (i.val + 1) a := by
  have h1 : (lineMatrix M Q).mulVec (hH.eigenvectorBasis j).ofLp (i, a) =
      (hH.eigenvalues j : ℂ) * lineExt (hH.eigenvectorBasis j).ofLp (i.val + 1) a := by
    rw [lineExt_succ, ← Complex.real_smul]
    exact congrFun (hH.mulVec_eigenvectorBasis j) (i, a)
  have h2 : ∑ b, Q i a b * lineExt (hH.eigenvectorBasis j).ofLp (i.val + 1) b =
      (Q i).mulVec (fun b => (hH.eigenvectorBasis j).ofLp (i, b)) a :=
    Finset.sum_congr rfl fun b _ => by rw [lineExt_succ]
  rw [lineMatrix_mulVec] at h1
  rw [h2, ← h1]
  ring

/-- The sum of the powers `3/2` of the negative eigenvalues. -/
theorem lineMatrix_negMoment (M : ℕ) (Q : Fin M → Matrix α α ℂ) (hQ : ∀ n, (Q n).IsHermitian) (q : ℝ) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (hQq : ∀ n (v : α → ℂ), (star v ⬝ᵥ (Q n).mulVec v).re ≤ q * ∑ a, ‖v a‖ ^ 2) :
    (1 - Real.sqrt q / 3) * negMoment (3 / 2) (lineMatrix_isHermitian M Q hQ) ≤
      3 / 16 * ∑ n, (trace (Q n * Q n)).re := by
  have hH := lineMatrix_isHermitian M Q hQ
  have hsq : ∀ j : {j // hH.eigenvalues j < 0},
      Real.sqrt (-hH.eigenvalues j.1) ^ 2 = -hH.eigenvalues j.1 := fun j =>
    Real.sq_sqrt (by linarith [j.2])
  rw [negMoment_eq, ← sum_lineQ]
  refine line_square M
    (fun n => Matrix.of fun a (j : {j // hH.eigenvalues j < 0}) => lineExt (hH.eigenvectorBasis j.1).ofLp n a)
    (lineQ Q) (fun j => Real.sqrt (-hH.eigenvalues j.1)) q ?_ ?_ ?_ (lineQ_isHermitian Q hQ) ?_
    (fun j => Real.sqrt_nonneg _) (fun j => (hsq j).trans_le (neg_eig_le M Q hH q hQq j.1)) hq hq1
  · ext a j
    exact lineExt_zero (hH.eigenvectorBasis j.1).ofLp a
  · ext a j
    exact lineExt_top (hH.eigenvectorBasis j.1).ofLp a
  · ext i j
    rw [Matrix.sum_apply, Matrix.one_apply]
    refine ((sum_lineExt _ _).trans (eig_orth hH i.1 j.1)).trans ?_
    simp only [Subtype.ext_iff]
  · intro n hn
    rw [Finset.mem_Icc] at hn
    obtain ⟨i, rfl⟩ : ∃ i : Fin M, n = i.val + 1 := ⟨⟨n - 1, by omega⟩, by simp only; omega⟩
    ext a j
    rw [lineQ_succ, Matrix.neg_apply, Matrix.mul_diagonal, hsq j, Complex.ofReal_neg]
    refine (eig_eq M Q hH j.1 i a).trans ?_
    rw [Matrix.of_apply]
    ring

end HubbardDoping.Trace
