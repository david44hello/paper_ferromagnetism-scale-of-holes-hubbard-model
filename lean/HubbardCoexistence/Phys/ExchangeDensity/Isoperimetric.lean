-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Boxes
import Mathlib

/-! # A discrete isoperimetric inequality in a box

Two points of a box are joined by a path that changes one coordinate after the other. Averaging over
all pairs bounds the mean oscillation of a function by its nearest-neighbour differences. -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators

namespace ExDensity

variable {d : ℕ}

/-- Exchanging the coordinates in `K` permutes the pairs of points of a product set. -/
lemma sum_piecewise_swap (I : Fin d → Finset ℤ) (K : Finset (Fin d))
    (F : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) :
    ∑ x ∈ Fintype.piFinset I, ∑ y ∈ Fintype.piFinset I, F (K.piecewise y x) (K.piecewise x y) =
      ∑ x ∈ Fintype.piFinset I, ∑ y ∈ Fintype.piFinset I, F x y := by
  rw [← Finset.sum_product', ← Finset.sum_product']
  have hmem : ∀ x y : Fin d → ℤ, x ∈ Fintype.piFinset I → y ∈ Fintype.piFinset I →
      K.piecewise x y ∈ Fintype.piFinset I := by
    intro x y hx hy
    rw [Fintype.mem_piFinset] at *
    intro j
    by_cases hj : j ∈ K
    · rw [Finset.piecewise_eq_of_mem _ _ _ hj]; exact hx j
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hj]; exact hy j
  have hinv : ∀ x y : Fin d → ℤ, K.piecewise (K.piecewise x y) (K.piecewise y x) = x := by
    intro x y
    funext j
    by_cases hj : j ∈ K <;> simp [hj]
  refine Finset.sum_nbij' (fun q => (K.piecewise q.2 q.1, K.piecewise q.1 q.2))
    (fun q => (K.piecewise q.2 q.1, K.piecewise q.1 q.2)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_product] at hq ⊢
    exact ⟨hmem _ _ hq.2 hq.1, hmem _ _ hq.1 hq.2⟩
  · intro q hq
    rw [Finset.mem_product] at hq ⊢
    exact ⟨hmem _ _ hq.2 hq.1, hmem _ _ hq.1 hq.2⟩
  · intro q _; exact Prod.ext (hinv _ _) (hinv _ _)
  · intro q _; exact Prod.ext (hinv _ _) (hinv _ _)
  · intro q _; rfl

/-- One coordinate after the other. -/
lemma sum_path_le (I : Fin d → Finset ℤ) (f : (Fin d → ℤ) → ℝ) (K : Finset (Fin d)) :
    ∑ x ∈ Fintype.piFinset I, ∑ y ∈ Fintype.piFinset I, |f x - f (K.piecewise y x)| ≤
      ∑ j ∈ K, ∑ x ∈ Fintype.piFinset I, ∑ y ∈ Fintype.piFinset I,
        |f x - f (Function.update x j (y j))| := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert j K hj ih =>
    rw [Finset.sum_insert hj, ← sum_piecewise_swap I K fun x y => |f x - f (Function.update x j (y j))|]
    refine le_trans ?_ (add_le_add le_rfl ih)
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    rw [Finset.piecewise_insert, Finset.piecewise_eq_of_notMem _ x y hj, add_comm]
    exact abs_sub_le _ _ _

/-- Telescoping along an interval. -/
lemma abs_sub_le_sum_Ico (g : ℤ → ℝ) (a b : ℤ) {s t : ℤ} (hs : s ∈ Finset.Ico a b)
    (ht : t ∈ Finset.Ico a b) :
    |g s - g t| ≤ ∑ r ∈ Finset.Ico a b, if r + 1 ∈ Finset.Ico a b then |g (r + 1) - g r| else 0 := by
  have h1 : ∀ s t : ℤ, s ≤ t → |g t - g s| ≤ ∑ r ∈ Finset.Ico s t, |g (r + 1) - g r| := by
    intro s t hst
    obtain ⟨n, rfl⟩ := Int.le.dest hst
    clear hst
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [← add_assoc]
      set t : ℤ := s + n with ht
      have hst : s ≤ t := by omega
      have : Finset.Ico s (t + 1) = insert t (Finset.Ico s t) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp)]
      have := abs_sub_le (g (t + 1)) (g t) (g s)
      linarith
  have h2 : ∀ s t : ℤ, s ∈ Finset.Ico a b → t ∈ Finset.Ico a b → s ≤ t →
      |g t - g s| ≤ ∑ r ∈ Finset.Ico a b,
        if r + 1 ∈ Finset.Ico a b then |g (r + 1) - g r| else 0 := by
    intro s t hs ht hst
    refine (h1 s t hst).trans ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_Ico] at *
    omega
  rcases le_total s t with h | h
  · rw [abs_sub_comm]; exact h2 s t hs ht h
  · exact h2 t s ht hs h

/-- Resampling one coordinate. -/
lemma sum_update (I : Fin d → Finset ℤ) (j : Fin d) (h : (Fin d → ℤ) → ℝ) :
    ∑ x ∈ Fintype.piFinset I, ∑ r ∈ I j, h (Function.update x j r) =
      (I j).card * ∑ x ∈ Fintype.piFinset I, h x := by
  have hmem : ∀ (x : Fin d → ℤ) (r : ℤ), x ∈ Fintype.piFinset I → r ∈ I j →
      Function.update x j r ∈ Fintype.piFinset I := by
    intro x r hx hr
    rw [Fintype.mem_piFinset] at *
    intro k
    by_cases hk : k = j
    · subst hk; simpa using hr
    · simpa [hk] using hx k
  have h1 : ((I j).card : ℝ) * ∑ x ∈ Fintype.piFinset I, h x =
      ∑ x ∈ Fintype.piFinset I, ∑ _r ∈ I j, h x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_const, nsmul_eq_mul]
  rw [h1, ← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij' (fun q => (Function.update q.1 j q.2, q.1 j))
    (fun q => (Function.update q.1 j q.2, q.1 j)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_product] at hq ⊢
    exact ⟨hmem _ _ hq.1 hq.2, Fintype.mem_piFinset.mp hq.1 j⟩
  · intro q hq
    rw [Finset.mem_product] at hq ⊢
    exact ⟨hmem _ _ hq.1 hq.2, Fintype.mem_piFinset.mp hq.1 j⟩
  · intro q _; simp
  · intro q _; simp
  · intro q _; rfl

lemma update_succ (x : Fin d → ℤ) (j : Fin d) (r : ℤ) :
    Function.update x j (r + 1) = Function.update x j r + Pi.single j 1 := by
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

/-- Oscillation of `f` between `x` and the point with one resampled coordinate. -/
lemma line_le (I : Fin d → Finset ℤ) (a b : ℤ) (j : Fin d) (hI : I j = Finset.Ico a b)
    (f : (Fin d → ℤ) → ℝ) {x y : Fin d → ℤ} (hx : x ∈ Fintype.piFinset I)
    (hy : y ∈ Fintype.piFinset I) :
    |f x - f (Function.update x j (y j))| ≤ ∑ r ∈ I j,
      (fun z => if z + Pi.single j 1 ∈ Fintype.piFinset I then
        |f (z + Pi.single j 1) - f z| else 0) (Function.update x j r) := by
  rw [Fintype.mem_piFinset] at hx hy
  have hxj := hx j
  have hyj := hy j
  rw [hI] at hxj hyj
  have h2 := abs_sub_le_sum_Ico (fun r => f (Function.update x j r)) a b hxj hyj
  simp only [Function.update_eq_self] at h2
  refine h2.trans (le_of_eq ?_)
  rw [hI]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only
  rw [← update_succ]
  refine if_congr ?_ rfl rfl
  rw [Fintype.mem_piFinset, ← hI]
  constructor
  · intro hr k
    by_cases hk : k = j
    · subst hk; simpa using hr
    · simpa [hk] using hx k
  · intro h; simpa using h j

/-- Averaged over the resampled coordinate. -/
lemma resample_le (I : Fin d → Finset ℤ) (a b : ℤ) (j : Fin d) (hI : I j = Finset.Ico a b)
    (f : (Fin d → ℤ) → ℝ) :
    ∑ x ∈ Fintype.piFinset I, ∑ y ∈ Fintype.piFinset I, |f x - f (Function.update x j (y j))| ≤
      (Fintype.piFinset I).card * ((I j).card * ∑ x ∈ Fintype.piFinset I,
        if x + Pi.single j 1 ∈ Fintype.piFinset I then |f (x + Pi.single j 1) - f x| else 0) := by
  have h := sum_update I j fun z => if z + Pi.single j 1 ∈ Fintype.piFinset I then
    |f (z + Pi.single j 1) - f z| else 0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun y hy => line_le I a b j hI f hx hy

/-- The mean oscillation of `f` on a box is bounded by its nearest-neighbour differences. -/
lemma oscillation_le (c : Fin d → ℤ) (ℓ : Fin d → ℕ) (f : (Fin d → ℤ) → ℝ) :
    ∑ x ∈ latBox c ℓ, ∑ y ∈ latBox c ℓ, |f x - f y| ≤
      ∑ j, (latBox c ℓ).card * (ℓ j * ∑ x ∈ latBox c ℓ,
        if x + Pi.single j 1 ∈ latBox c ℓ then |f (x + Pi.single j 1) - f x| else 0) := by
  unfold latBox
  have h0 := sum_path_le (fun j => Finset.Ico (c j) (c j + ℓ j)) f Finset.univ
  simp only [Finset.piecewise_univ] at h0
  refine h0.trans (Finset.sum_le_sum fun j _ => ?_)
  have h1 := resample_le (fun j => Finset.Ico (c j) (c j + ℓ j)) (c j) (c j + ℓ j) j rfl f
  have h2 : (Finset.Ico (c j) (c j + ℓ j)).card = ℓ j := by simp
  simp only [h2] at h1
  exact h1

/-- In a cube of side `l`, the product of the sizes of a set and of its complement is controlled by the
bonds that leave the set. -/
lemma isoperimetric (c : Fin d → ℤ) (l : ℕ) (S : Finset (Fin d → ℤ)) :
    (((latBox c fun _ => l).filter (· ∈ S)).card : ℝ) *
        ((latBox c fun _ => l).filter (· ∉ S)).card ≤
      (latBox c fun _ => l).card * (l * ∑ x ∈ (latBox c fun _ => l).filter (· ∈ S),
        ∑ j : Fin d, ((if x + Pi.single j 1 ∉ S then (1 : ℝ) else 0) +
          if x - Pi.single j 1 ∉ S then 1 else 0)) := by
  set Q := latBox c fun _ => l with hQ
  let f : (Fin d → ℤ) → ℝ := fun x => if x ∈ S then 1 else 0
  have h1 : ((Q.filter (· ∈ S)).card : ℝ) * (Q.filter (· ∉ S)).card ≤
      ∑ x ∈ Q, ∑ y ∈ Q, |f x - f y| := by
    have h2 : ((Q.filter (· ∈ S)).card : ℝ) * (Q.filter (· ∉ S)).card =
        ∑ x ∈ Q, ∑ y ∈ Q, (if x ∈ S then (1 : ℝ) else 0) * if y ∉ S then 1 else 0 := by
      rw [← Finset.sum_mul_sum, Finset.sum_boole, Finset.sum_boole]
    rw [h2]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    simp only [f]
    split_ifs <;> simp
  refine h1.trans ((oscillation_le c (fun _ => l) f).trans ?_)
  rw [← hQ, ← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)
  rw [Finset.sum_comm (s := Q.filter (· ∈ S))]
  refine Finset.sum_le_sum fun j _ => ?_
  have h3 : ∀ x ∈ Q, (if x + Pi.single j 1 ∈ Q then |f (x + Pi.single j 1) - f x| else 0) ≤
      (if x ∈ S ∧ x + Pi.single j 1 ∉ S then (1 : ℝ) else 0) +
        if x + Pi.single j 1 ∈ Q ∧ x ∉ S ∧ x + Pi.single j 1 ∈ S then 1 else 0 := by
    intro x _
    by_cases ha : x + Pi.single j 1 ∈ Q <;> by_cases hb : x ∈ S <;>
      by_cases hc : x + Pi.single j 1 ∈ S <;> simp [f, ha, hb, hc]
  refine (Finset.sum_le_sum h3).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hb : x ∈ S <;> simp [hb]
  · rw [Finset.sum_boole, Finset.sum_boole, Finset.filter_filter]
    refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (· + Pi.single j 1) ?_
      (add_left_injective _).injOn)
    intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨hx.2.1, hx.2.2.2, by simpa using hx.2.2.1⟩

end ExDensity

end HubbardCoexistence.Phys
