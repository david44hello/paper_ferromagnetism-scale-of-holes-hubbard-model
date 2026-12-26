-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Exclusion.Tripod
import Mathlib

/-!
# Two walkers in a box

The squared norm of an antisymmetric two-walker amplitude in a box with sides at most `m` is at most a
constant times `m²` times the nearest-neighbour cost of the first walker.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Exclusion

open scoped BigOperators

/-! ### Arms -/

section Arms

variable {d : ℕ}

/-- All axes, with `a` last. -/
def axes (a : Fin d) : List (Fin d) := (List.finRange d).erase a ++ [a]

lemma mem_others (a i : Fin d) : i ∈ (List.finRange d).erase a ↔ i ≠ a := by
  rw [List.Nodup.mem_erase_iff (List.nodup_finRange d)]
  simp

lemma mem_axes (a i : Fin d) : i ∈ axes a := by
  by_cases h : i = a <;> simp [axes, mem_others, h]

lemma nodup_axes (a : Fin d) : (axes a).Nodup := by
  rw [axes, List.nodup_append]
  refine ⟨(List.nodup_finRange d).erase a, List.nodup_singleton a, ?_⟩
  intro i hi j hj
  rw [List.mem_singleton] at hj
  rw [hj]; exact (mem_others a i).mp hi

lemma length_axes (a : Fin d) : (axes a).length = d := by
  have h1 : 0 < d := a.pos
  rw [axes, List.length_append, List.length_erase_of_mem (List.mem_finRange a), List.length_finRange]
  simp only [List.length_singleton]
  omega

lemma dest_axes (a : Fin d) (x o : Fin d → ℕ) : dest (axes a) x o = o := by
  funext i; simp [dest, mem_axes]

variable {V : Type*} [DecidableEq V] (pt : (Fin d → ℕ) → V)

/-- An arm touches only points that have the starting value of the last coordinate, or agree with the
centre in all other coordinates. -/
lemma fixesOff_arm {S : Set V} (a : Fin d) (x o : Fin d → ℕ)
    (h : ∀ p : Fin d → ℕ, (∀ i, p i ∈ Set.uIcc (x i) (o i)) →
      (p a = x a ∨ ∀ i, i ≠ a → p i = o i) → pt p ∈ S) :
    FixesOff S (route pt (axes a) x o) := by
  rw [axes, route_append]
  refine (fixesOff_route pt _ x o fun p h1 h2 => h p h1 (Or.inl (h2 a ?_))).mul
    (fixesOff_route pt _ _ o fun p h1 h2 => ?_)
  · rw [mem_others]; simp
  · have h3 : ∀ i, i ≠ a → p i = o i := fun i hi => by
      rw [h2 i (by simpa using hi), dest, ite_eq_left ((mem_others a i).mpr hi)]
    refine h p (fun i => ?_) (Or.inr h3)
    by_cases hi : i = a
    · subst hi
      have h4 := h1 i
      rwa [dest, ite_eq_right (by rw [mem_others]; simp)] at h4
    · rw [h3 i hi]; exact Set.right_mem_uIcc

lemma arm_end (a : Fin d) (x o : Fin d → ℕ) : route pt (axes a) x o (pt o) = pt x := by
  have := route_end pt (axes a) x o
  rwa [dest_axes] at this

end Arms

/-! ### The exchange with arms in a box -/

section Good

variable {V : Type*} [DecidableEq V] {d : ℕ} (pt : (Fin d → ℕ) → V) {ℓ : Fin d → ℕ}
variable {W : Type*} [NormedAddCommGroup W] (A : PermAct V W) (f : V → V → W)

/-- Squared covariant difference of the first walker along the arm from `x` to `o`, axis `a` last,
while the second walker rests at `y`. -/
def armE (a : Fin d) (x o y : Fin d → ℕ) : ℝ := hop pt A (fun v => f v (pt y)) (axes a) x o ^ 2

lemma armE_nonneg (a : Fin d) (x o y : Fin d → ℕ) : 0 ≤ armE pt A f a x o y := sq_nonneg _

lemma armE_eq (a : Fin d) (x o y : Fin d → ℕ) : armE pt A f a x o y =
    ‖A.act (route pt (axes a) x o) (f (pt o) (pt y)) - f (pt x) (pt y)‖ ^ 2 := by
  rw [armE, hop, dest_axes]

/-- The six arm costs of one exchange. -/
def sixE (a b : Fin d) (x y o z : Fin d → ℕ) : ℝ :=
  armE pt A f a x o y + armE pt A f b z o y + armE pt A f a y o z +
    armE pt A f a x o z + armE pt A f b z o x + armE pt A f a y o x

lemma mem_box_of_uIcc {x o p : Fin d → ℕ} (hx : x ∈ boxIdx ℓ) (ho : o ∈ boxIdx ℓ)
    (h : ∀ i, p i ∈ Set.uIcc (x i) (o i)) : p ∈ boxIdx ℓ := by
  rw [mem_boxIdx] at *
  intro i
  have := h i
  rw [Set.mem_uIcc] at this
  have := hx i; have := ho i
  omega

variable {pt A f}

lemma good_exchange (hinj : Set.InjOn pt (boxIdx ℓ : Set (Fin d → ℕ))) (hf : IsPair A f)
    {a b : Fin d} (hab : a ≠ b) {x y o z : Fin d → ℕ} (hx : x ∈ boxIdx ℓ) (hy : y ∈ boxIdx ℓ)
    (ho : o ∈ boxIdx ℓ) (hz : z ∈ boxIdx ℓ) (h1 : x a < o a) (h2 : o a < y a)
    (h3 : z b ∉ Set.uIcc (x b) (o b)) (h4 : z b ∉ Set.uIcc (y b) (o b)) :
    ∃ w ∈ boxIdx ℓ, w b ≠ o b ∧ w b ∈ Set.uIcc (z b) (o b) ∧
      ‖f (pt x) (pt y) + A.act (Equiv.swap (pt o) (pt w)) (f (pt x) (pt y))‖ ^ 2 ≤
        6 * sixE pt A f a b x y o z := by
  set SA : Set V := pt '' {p | p ∈ boxIdx ℓ ∧ p a < o a ∧ p b ≠ z b} with hSA
  set SB : Set V := pt '' {p | p ∈ boxIdx ℓ ∧ o a < p a ∧ p b ≠ z b} with hSB
  set SC : Set V := pt '' {p | p ∈ boxIdx ℓ ∧ p b ≠ o b ∧ p b ∈ Set.uIcc (z b) (o b) ∧
    (p b = z b ∨ p a = o a)} with hSC
  have hzo : z b ≠ o b := fun h => h3 (h ▸ Set.right_mem_uIcc)
  have hxz : x b ≠ z b := fun h => h3 (h ▸ Set.left_mem_uIcc)
  have hyz : y b ≠ z b := fun h => h4 (h ▸ Set.left_mem_uIcc)
  have hPS : FixesOff (insert (pt o) SA) (route pt (axes a) x o) := by
    refine fixesOff_arm pt a x o fun p hp hor => ?_
    have hpB := mem_box_of_uIcc hx ho hp
    have hpb : p b ≠ z b := fun h => h3 (h ▸ hp b)
    rcases hor with h | h
    · exact Or.inr ⟨p, ⟨hpB, h ▸ h1, hpb⟩, rfl⟩
    · by_cases hpa : p a = o a
      · refine Or.inl (congrArg pt (funext fun i => ?_))
        by_cases hi : i = a
        · rw [hi, hpa]
        · exact h i hi
      · refine Or.inr ⟨p, ⟨hpB, ?_, hpb⟩, rfl⟩
        have := hp a
        rw [Set.mem_uIcc] at this
        omega
  have hQS : FixesOff (insert (pt o) SB) (route pt (axes a) y o) := by
    refine fixesOff_arm pt a y o fun p hp hor => ?_
    have hpB := mem_box_of_uIcc hy ho hp
    have hpb : p b ≠ z b := fun h => h4 (h ▸ hp b)
    rcases hor with h | h
    · exact Or.inr ⟨p, ⟨hpB, h ▸ h2, hpb⟩, rfl⟩
    · by_cases hpa : p a = o a
      · refine Or.inl (congrArg pt (funext fun i => ?_))
        by_cases hi : i = a
        · rw [hi, hpa]
        · exact h i hi
      · refine Or.inr ⟨p, ⟨hpB, ?_, hpb⟩, rfl⟩
        have := hp a
        rw [Set.mem_uIcc] at this
        omega
  have hRS : FixesOff (insert (pt o) SC) (route pt (axes b) z o) := by
    refine fixesOff_arm pt b z o fun p hp hor => ?_
    have hpB := mem_box_of_uIcc hz ho hp
    rcases hor with h | h
    · exact Or.inr ⟨p, ⟨hpB, h ▸ hzo, hp b, Or.inl h⟩, rfl⟩
    · by_cases hpb : p b = o b
      · refine Or.inl (congrArg pt (funext fun i => ?_))
        by_cases hi : i = b
        · rw [hi, hpb]
        · exact h i hi
      · exact Or.inr ⟨p, ⟨hpB, hpb, hp b, Or.inr (h a hab)⟩, rfl⟩
  have hAB : ∀ v ∈ SA, v ∉ SB := by
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    have : q = p := hinj hq.1 hp.1 he
    subst this
    exact absurd hp.2.1 (not_lt_of_gt hq.2.1)
  have hAC : ∀ v ∈ SA, v ∉ SC := by
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    have : q = p := hinj hq.1 hp.1 he
    subst this
    rcases hq.2.2.2 with h | h
    · exact hp.2.2 h
    · exact absurd h hp.2.1.ne
  have hBC : ∀ v ∈ SB, v ∉ SC := by
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    have : q = p := hinj hq.1 hp.1 he
    subst this
    rcases hq.2.2.2 with h | h
    · exact hp.2.2 h
    · exact absurd h hp.2.1.ne'
  have hoA : pt o ∉ SA := by
    rintro ⟨q, hq, he⟩
    have : q = o := hinj hq.1 ho he
    subst this
    exact lt_irrefl _ hq.2.1
  have hoB : pt o ∉ SB := by
    rintro ⟨q, hq, he⟩
    have : q = o := hinj hq.1 ho he
    subst this
    exact lt_irrefl _ hq.2.1
  have hoC : pt o ∉ SC := by
    rintro ⟨q, hq, he⟩
    have : q = o := hinj hq.1 ho he
    subst this
    exact hq.2.1 rfl
  have ex := arm_end pt a x o
  have ey := arm_end pt a y o
  have ez := arm_end pt b z o
  have mx : pt x ∈ SA := ⟨x, ⟨hx, h1, hxz⟩, rfl⟩
  have my : pt y ∈ SB := ⟨y, ⟨hy, h2, hyz⟩, rfl⟩
  have mz : pt z ∈ SC := ⟨z, ⟨hz, hzo, Set.left_mem_uIcc, Or.inl rfl⟩, rfl⟩
  obtain ⟨hw, hid⟩ := tripod_perm _ _ _ SA SB SC (pt o) hPS hQS hRS hAB hAC hBC hoA hoB hoC
    (ex.symm ▸ mx) (ey.symm ▸ my) (ez.symm ▸ mz)
  rw [ex, ey] at hid
  obtain ⟨w, hwm, hwe⟩ := hw
  rw [← hwe] at hid
  have mw : pt w ∈ SC := ⟨w, hwm, rfl⟩
  refine ⟨w, hwm.1, hwm.2.1, hwm.2.2.1, ?_⟩
  have hex := hf.exchange _ _ _ (pt x) (pt y) (pt z) (pt o) (pt w) (fun h => hoA (h ▸ mx))
    (fun h => hoB (h ▸ my)) (fun h => hAC _ mx (h ▸ mw)) (fun h => hBC _ my (h ▸ mw)) hid
  simp only [sixE, armE_eq]
  refine (pow_le_pow_left₀ (norm_nonneg _) hex 2).trans ?_
  generalize ‖A.act (route pt (axes a) x o) (f (pt o) (pt y)) - f (pt x) (pt y)‖ = t1
  generalize ‖A.act (route pt (axes b) z o) (f (pt o) (pt y)) - f (pt z) (pt y)‖ = t2
  generalize ‖A.act (route pt (axes a) y o) (f (pt o) (pt z)) - f (pt y) (pt z)‖ = t3
  generalize ‖A.act (route pt (axes a) x o) (f (pt o) (pt z)) - f (pt x) (pt z)‖ = t4
  generalize ‖A.act (route pt (axes b) z o) (f (pt o) (pt x)) - f (pt z) (pt x)‖ = t5
  generalize ‖A.act (route pt (axes a) y o) (f (pt o) (pt x)) - f (pt y) (pt x)‖ = t6
  nlinarith [sq_nonneg (t1 - t2), sq_nonneg (t1 - t3), sq_nonneg (t1 - t4), sq_nonneg (t1 - t5),
    sq_nonneg (t1 - t6), sq_nonneg (t2 - t3), sq_nonneg (t2 - t4), sq_nonneg (t2 - t5),
    sq_nonneg (t2 - t6), sq_nonneg (t3 - t4), sq_nonneg (t3 - t5), sq_nonneg (t3 - t6),
    sq_nonneg (t4 - t5), sq_nonneg (t4 - t6), sq_nonneg (t5 - t6)]

end Good

/-! ### Averaging -/

section Average

variable {P : Type*}

/-- Sums of the six arm costs over all positions. -/
lemma six_sum_le (B : Finset P) (ga gb : P → P → P → ℝ) (E : ℝ)
    (hEa : ∑ y ∈ B, ∑ x ∈ B, ∑ o ∈ B, ga x o y ≤ E)
    (hEb : ∑ y ∈ B, ∑ x ∈ B, ∑ o ∈ B, gb x o y ≤ E) :
    ∑ x ∈ B, ∑ y ∈ B, ∑ o ∈ B, ∑ z ∈ B,
      (ga x o y + gb z o y + ga y o z + ga x o z + gb z o x + ga y o x) ≤ 6 * (B.card * E) := by
  have hc : (0 : ℝ) ≤ B.card := by positivity
  have t1 : ∀ g : P → P → P → ℝ, ∑ x ∈ B, ∑ y ∈ B, ∑ o ∈ B, ∑ _z ∈ B, g x o y =
      B.card * ∑ y ∈ B, ∑ x ∈ B, ∑ o ∈ B, g x o y := fun g => by
    rw [Finset.sum_comm]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have t2 : ∀ g : P → P → P → ℝ, ∑ _x ∈ B, ∑ y ∈ B, ∑ o ∈ B, ∑ z ∈ B, g z o y =
      B.card * ∑ y ∈ B, ∑ x ∈ B, ∑ o ∈ B, g x o y := fun g => by
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
  have t3 : ∀ g : P → P → P → ℝ, ∑ _x ∈ B, ∑ y ∈ B, ∑ o ∈ B, ∑ z ∈ B, g y o z =
      B.card * ∑ y ∈ B, ∑ x ∈ B, ∑ o ∈ B, g x o y := fun g => by
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Finset.sum_comm (f := fun y x => ∑ o ∈ B, g x o y)]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
  have t4 : ∀ g : P → P → P → ℝ, ∑ x ∈ B, ∑ _y ∈ B, ∑ o ∈ B, ∑ z ∈ B, g x o z =
      B.card * ∑ y ∈ B, ∑ x ∈ B, ∑ o ∈ B, g x o y := fun g => by
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm (f := fun y x => ∑ o ∈ B, g x o y)]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
  have t5 : ∀ g : P → P → P → ℝ, ∑ x ∈ B, ∑ _y ∈ B, ∑ o ∈ B, ∑ z ∈ B, g z o x =
      B.card * ∑ y ∈ B, ∑ x ∈ B, ∑ o ∈ B, g x o y := fun g => by
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
  have t6 : ∀ g : P → P → P → ℝ, ∑ x ∈ B, ∑ y ∈ B, ∑ o ∈ B, ∑ _z ∈ B, g y o x =
      B.card * ∑ y ∈ B, ∑ x ∈ B, ∑ o ∈ B, g x o y := fun g => by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  simp only [Finset.sum_add_distrib]
  rw [t1 ga, t2 gb, t3 ga, t4 ga, t5 gb, t6 ga]
  nlinarith [mul_le_mul_of_nonneg_left hEa hc, mul_le_mul_of_nonneg_left hEb hc]

/-- The averaging argument: good five-tuples have positive density and every cost is spread evenly. -/
lemma average_bound (B X Y O Z Z' : Finset P) (hX : X ⊆ B) (hY : Y ⊆ B) (hO : O ⊆ B) (hZ : Z ⊆ B)
    (hZ' : Z' ⊆ B) (r E : ℝ) (hr : 0 ≤ r) (cX : (B.card : ℝ) ≤ r * X.card)
    (cY : (B.card : ℝ) ≤ r * Y.card) (cO : (B.card : ℝ) ≤ r * O.card)
    (cZ : (B.card : ℝ) ≤ r * Z.card) (cZ' : (B.card : ℝ) ≤ r * Z'.card) (hB : 0 < B.card)
    (F : P → P → ℝ) (hF : ∀ x y, 0 ≤ F x y) (ga gb : P → P → P → ℝ)
    (hga : ∀ x o y, 0 ≤ ga x o y) (hgb : ∀ x o y, 0 ≤ gb x o y)
    (hEa : ∑ y ∈ B, ∑ x ∈ B, ∑ o ∈ B, ga x o y ≤ E)
    (hEb : ∑ y ∈ B, ∑ x ∈ B, ∑ o ∈ B, gb x o y ≤ E)
    (h1 : ∀ x ∈ X, ∀ y ∈ Y, ∀ o ∈ O, ∀ z ∈ Z, ∀ z' ∈ Z', F x y ≤
      12 * ((ga x o y + gb z o y + ga y o z + ga x o z + gb z o x + ga y o x) +
        (ga x o y + gb z' o y + ga y o z' + ga x o z' + gb z' o x + ga y o x)))
    (h2 : ∀ x₀ ∈ B, ∀ y₀ ∈ B, ∀ x ∈ B, ∀ y ∈ B, F x₀ y₀ ≤
      3 * (ga x₀ x y₀ + ga y₀ y x + F x y)) :
    B.card * ∑ x ∈ B, ∑ y ∈ B, F x y ≤ r ^ 2 * (6 + 432 * r ^ 3) * E := by
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hB
  set Q : P → P → P → P → ℝ := fun x y o z =>
    ga x o y + gb z o y + ga y o z + ga x o z + gb z o x + ga y o x with hQ
  have hQ0 : ∀ x y o z, 0 ≤ Q x y o z := fun x y o z => by
    have := hga x o y; have := hgb z o y; have := hga y o z; have := hga x o z
    have := hgb z o x; have := hga y o x
    simp only [hQ]; positivity
  have hE0 : 0 ≤ E := le_trans (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => hga _ _ _) hEa
  -- the good pairs
  have s1 : ∀ x ∈ X, ∀ y ∈ Y,
      (B.card : ℝ) ^ 2 * F x y ≤ 24 * r ^ 3 * ∑ o ∈ B, ∑ z ∈ B, Q x y o z := by
    intro x hx y hy
    have e1 : (O.card : ℝ) * (Z.card * (Z'.card * F x y)) =
        ∑ _o ∈ O, ∑ _z ∈ Z, ∑ _z' ∈ Z', F x y := by simp
    have e2 : ∑ o ∈ O, ∑ z ∈ Z, ∑ z' ∈ Z', (Q x y o z + Q x y o z') ≤
        ∑ o ∈ B, ∑ z ∈ B, ∑ z' ∈ B, (Q x y o z + Q x y o z') := by
      have nn : ∀ o z z', 0 ≤ Q x y o z + Q x y o z' := fun o z z' =>
        add_nonneg (hQ0 _ _ _ _) (hQ0 _ _ _ _)
      refine (Finset.sum_le_sum fun o _ => (Finset.sum_le_sum fun z _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hZ' fun z' _ _ => nn o z z').trans
        (Finset.sum_le_sum_of_subset_of_nonneg hZ fun z _ _ =>
          Finset.sum_nonneg fun z' _ => nn o z z')).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hO fun o _ _ =>
          Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun z' _ => nn o z z')
    have e3 : ∑ o ∈ B, ∑ z ∈ B, ∑ z' ∈ B, (Q x y o z + Q x y o z') =
        2 * (B.card * ∑ o ∈ B, ∑ z ∈ B, Q x y o z) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    have e4 : (O.card : ℝ) * (Z.card * (Z'.card * F x y)) ≤
        12 * (2 * (B.card * ∑ o ∈ B, ∑ z ∈ B, Q x y o z)) := by
      rw [e1, ← e3]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left e2 (by norm_num))
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun o ho => Finset.sum_le_sum fun z hz =>
        Finset.sum_le_sum fun z' hz' => h1 x hx y hy o ho z hz z' hz'
    have e5 : (B.card : ℝ) * (B.card * (B.card * F x y)) ≤
        (r * O.card) * ((r * Z.card) * ((r * Z'.card) * F x y)) := by
      have := hF x y
      gcongr
    have e6 : (B.card : ℝ) * ((B.card : ℝ) ^ 2 * F x y) ≤
        B.card * (24 * r ^ 3 * ∑ o ∈ B, ∑ z ∈ B, Q x y o z) := by
      calc (B.card : ℝ) * ((B.card : ℝ) ^ 2 * F x y) = B.card * (B.card * (B.card * F x y)) := by ring
        _ ≤ (r * O.card) * ((r * Z.card) * ((r * Z'.card) * F x y)) := e5
        _ = r ^ 3 * (O.card * (Z.card * (Z'.card * F x y))) := by ring
        _ ≤ r ^ 3 * (12 * (2 * (B.card * ∑ o ∈ B, ∑ z ∈ B, Q x y o z))) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left e6 hb
  have hQsum := six_sum_le B ga gb E hEa hEb
  set G : ℝ := ∑ x ∈ X, ∑ y ∈ Y, F x y with hG
  have s2 : (B.card : ℝ) * G ≤ 144 * r ^ 3 * E := by
    have e1 : (B.card : ℝ) ^ 2 * G ≤ 24 * r ^ 3 * (6 * (B.card * E)) := by
      calc (B.card : ℝ) ^ 2 * G = ∑ x ∈ X, ∑ y ∈ Y, (B.card : ℝ) ^ 2 * F x y := by
            simp only [hG, Finset.mul_sum]
        _ ≤ ∑ x ∈ X, ∑ y ∈ Y, 24 * r ^ 3 * ∑ o ∈ B, ∑ z ∈ B, Q x y o z :=
            Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => s1 x hx y hy
        _ = 24 * r ^ 3 * ∑ x ∈ X, ∑ y ∈ Y, ∑ o ∈ B, ∑ z ∈ B, Q x y o z := by
            simp only [Finset.mul_sum]
        _ ≤ 24 * r ^ 3 * ∑ x ∈ B, ∑ y ∈ B, ∑ o ∈ B, ∑ z ∈ B, Q x y o z := by
            have nn : ∀ x y, 0 ≤ ∑ o ∈ B, ∑ z ∈ B, Q x y o z := fun x y =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hQ0 _ _ _ _
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (Finset.sum_le_sum fun x _ =>
              Finset.sum_le_sum_of_subset_of_nonneg hY fun y _ _ => nn x y).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hX fun x _ _ =>
                Finset.sum_nonneg fun y _ => nn x y)
        _ ≤ _ := mul_le_mul_of_nonneg_left hQsum (by positivity)
    refine le_of_mul_le_mul_left ?_ hb
    calc (B.card : ℝ) * (B.card * G) = (B.card : ℝ) ^ 2 * G := by ring
      _ ≤ _ := e1
      _ = _ := by ring
  -- all pairs
  have s3 : ∀ x₀ ∈ B, ∀ y₀ ∈ B, (X.card : ℝ) * (Y.card * F x₀ y₀) ≤
      3 * (B.card * ∑ x ∈ B, ga x₀ x y₀ + ∑ x ∈ B, ∑ y ∈ B, ga y₀ y x + G) := by
    intro x₀ hx₀ y₀ hy₀
    calc (X.card : ℝ) * (Y.card * F x₀ y₀) = ∑ _x ∈ X, ∑ _y ∈ Y, F x₀ y₀ := by simp
      _ ≤ ∑ x ∈ X, ∑ y ∈ Y, 3 * (ga x₀ x y₀ + ga y₀ y x + F x y) :=
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
            h2 x₀ hx₀ y₀ hy₀ x (hX hx) y (hY hy)
      _ = 3 * (∑ x ∈ X, ∑ y ∈ Y, (ga x₀ x y₀ + ga y₀ y x) + G) := by
          simp only [hG, Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ 3 * (∑ x ∈ B, ∑ y ∈ B, (ga x₀ x y₀ + ga y₀ y x) + G) := by
          have nn : ∀ x y, 0 ≤ ga x₀ x y₀ + ga y₀ y x := fun x y => add_nonneg (hga _ _ _) (hga _ _ _)
          gcongr
          exact (Finset.sum_le_sum fun x _ =>
              Finset.sum_le_sum_of_subset_of_nonneg hY fun y _ _ => nn x y).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hX fun x _ _ =>
                Finset.sum_nonneg fun y _ => nn x y)
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  set N : ℝ := ∑ x ∈ B, ∑ y ∈ B, F x y with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hF _ _
  have s4 : (X.card : ℝ) * (Y.card * N) ≤ 3 * (B.card * E + B.card * E + B.card * (B.card * G)) := by
    calc (X.card : ℝ) * (Y.card * N) = ∑ x₀ ∈ B, ∑ y₀ ∈ B, (X.card : ℝ) * (Y.card * F x₀ y₀) := by
          simp only [hN, Finset.mul_sum]
      _ ≤ ∑ x₀ ∈ B, ∑ y₀ ∈ B,
          3 * (B.card * ∑ x ∈ B, ga x₀ x y₀ + ∑ x ∈ B, ∑ y ∈ B, ga y₀ y x + G) :=
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => s3 x hx y hy
      _ = 3 * (B.card * ∑ x₀ ∈ B, ∑ y₀ ∈ B, ∑ x ∈ B, ga x₀ x y₀ +
            B.card * ∑ y₀ ∈ B, ∑ x ∈ B, ∑ y ∈ B, ga y₀ y x + B.card * (B.card * G)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ _ := by
          rw [Finset.sum_comm (f := fun x₀ y₀ => ∑ x ∈ B, ga x₀ x y₀)]
          gcongr
  refine le_of_mul_le_mul_left ?_ hb
  calc (B.card : ℝ) * (B.card * N) ≤ (r * X.card) * ((r * Y.card) * N) := by gcongr
    _ = r ^ 2 * (X.card * (Y.card * N)) := by ring
    _ ≤ r ^ 2 * (3 * (B.card * E + B.card * E + B.card * (B.card * G))) := by gcongr
    _ ≤ r ^ 2 * (3 * (B.card * E + B.card * E + B.card * (144 * r ^ 3 * E))) := by gcongr
    _ = _ := by ring

end Average

/-! ### The two-walker inequality -/

section Bound

variable {V : Type*} [DecidableEq V] {d : ℕ} {pt : (Fin d → ℕ) → V} {ℓ : Fin d → ℕ}
variable {W : Type*} [NormedAddCommGroup W] {A : PermAct V W} {f : V → V → W}

lemma armE_sum_le {m : ℕ} (hm : ∀ j, ℓ j ≤ m) (a : Fin d) :
    ∑ y ∈ boxIdx ℓ, ∑ x ∈ boxIdx ℓ, ∑ o ∈ boxIdx ℓ, armE pt A f a x o y ≤
      4 ^ d * ((boxIdx ℓ).card * (m : ℝ) ^ 2 *
        ∑ y ∈ boxIdx ℓ, stepSum pt ℓ A fun v => f v (pt y)) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have := hop_sum_le pt ℓ A (fun v => f v (pt y)) hm (axes a) (nodup_axes a)
  rwa [length_axes] at this

lemma IsPair.norm_symm (hf : IsPair A f) (x y : V) : ‖f x y‖ = ‖f y x‖ := by
  rw [hf.anti x y, norm_neg]

/-- Transfer of the norm from one pair of positions to another. -/
lemma IsPair.transfer (hf : IsPair A f) (a : Fin d) (x₀ y₀ x y : Fin d → ℕ) :
    ‖f (pt x₀) (pt y₀)‖ ^ 2 ≤
      3 * (armE pt A f a x₀ x y₀ + armE pt A f a y₀ y x + ‖f (pt x) (pt y)‖ ^ 2) := by
  rw [armE_eq, armE_eq]
  have e1 := norm_sub_norm_le (f (pt x₀) (pt y₀))
    (A.act (route pt (axes a) x₀ x) (f (pt x) (pt y₀)))
  have e2 := norm_sub_norm_le (f (pt y₀) (pt x))
    (A.act (route pt (axes a) y₀ y) (f (pt y) (pt x)))
  rw [A.norm_act, norm_sub_rev] at e1 e2
  rw [hf.norm_symm (pt y₀) (pt x), hf.norm_symm (pt y) (pt x)] at e2
  set t1 := ‖A.act (route pt (axes a) x₀ x) (f (pt x) (pt y₀)) - f (pt x₀) (pt y₀)‖
  set t2 := ‖A.act (route pt (axes a) y₀ y) (f (pt y) (pt x)) - f (pt y₀) (pt x)‖
  set t3 := ‖f (pt x) (pt y)‖
  have e3 : ‖f (pt x₀) (pt y₀)‖ ≤ t1 + t2 + t3 := by linarith
  nlinarith [pow_le_pow_left₀ (norm_nonneg (f (pt x₀) (pt y₀))) e3 2, sq_nonneg (t1 - t2),
    sq_nonneg (t1 - t3), sq_nonneg (t2 - t3)]

/-- A box of coordinate ranges with density at least `1/5` in every coordinate. -/
lemma card_box_le (I : Fin d → Finset ℕ) (h : ∀ j, ℓ j ≤ 5 * (I j).card) :
    ((boxIdx ℓ).card : ℝ) ≤ 5 ^ d * (Fintype.piFinset I).card := by
  have : (boxIdx ℓ).card ≤ 5 ^ d * (Fintype.piFinset I).card := by
    rw [boxIdx, Fintype.card_piFinset, Fintype.card_piFinset]
    calc ∏ j, (Finset.range (ℓ j)).card ≤ ∏ j : Fin d, 5 * (I j).card :=
          Finset.prod_le_prod fun j _ => by rw [Finset.card_range]; exact h j
      _ = 5 ^ d * ∏ j, (I j).card := by simp [Finset.prod_mul_distrib]
  exact_mod_cast this

/-- Boxes with at least three sites along two axes. -/
lemma two_walker_large {m : ℕ} (hinj : Set.InjOn pt (boxIdx ℓ : Set (Fin d → ℕ)))
    (hf : IsPair A f)
    (spin : ∀ o w w' : V, o ≠ w → o ≠ w' → w ≠ w' → ∀ φ : W, ‖φ‖ ^ 2 ≤
      2 * ‖φ + A.act (Equiv.swap o w) φ‖ ^ 2 + 2 * ‖φ + A.act (Equiv.swap o w') φ‖ ^ 2)
    (h1 : ∀ j, 1 ≤ ℓ j) (hm : ∀ j, ℓ j ≤ m) {a b : Fin d} (hab : a ≠ b) (ha : 3 ≤ ℓ a)
    (hb : 3 ≤ ℓ b) :
    ∑ x ∈ boxIdx ℓ, ∑ y ∈ boxIdx ℓ, ‖f (pt x) (pt y)‖ ^ 2 ≤
      ((5 : ℝ) ^ d) ^ 2 * (6 + 432 * ((5 : ℝ) ^ d) ^ 3) * 4 ^ d * (m : ℝ) ^ 2 *
        ∑ y ∈ boxIdx ℓ, stepSum pt ℓ A fun v => f v (pt y) := by
  set S : ℝ := ∑ y ∈ boxIdx ℓ, stepSum pt ℓ A fun v => f v (pt y) with hS
  set k : Fin d → ℕ := fun j => ℓ j / 3 with hk
  have hka : 1 ≤ k a := by simp only [hk]; omega
  have hkb : 1 ≤ k b := by simp only [hk]; omega
  -- low, middle and high thirds
  let box (Ia Ib : Finset ℕ) : Fin d → Finset ℕ := fun j =>
    if j = a then Ia else if j = b then Ib else Finset.range (ℓ j)
  let lo (j : Fin d) : Finset ℕ := Finset.range (k j)
  let mi (j : Fin d) : Finset ℕ := Finset.Ico (k j) (2 * k j)
  let hi (j : Fin d) : Finset ℕ := Finset.Ico (2 * k j) (3 * k j)
  have hsub : ∀ Ia Ib : Finset ℕ, (∀ n ∈ Ia, n < ℓ a) → (∀ n ∈ Ib, n < ℓ b) →
      Fintype.piFinset (box Ia Ib) ⊆ boxIdx ℓ := by
    intro Ia Ib h2 h3 p hp
    rw [Fintype.mem_piFinset] at hp
    rw [mem_boxIdx]
    intro j
    have := hp j
    simp only [box] at this
    by_cases hja : j = a
    · subst hja; rw [ite_eq_left rfl] at this; exact h2 _ this
    · rw [ite_eq_right hja] at this
      by_cases hjb : j = b
      · subst hjb; rw [ite_eq_left rfl] at this; exact h3 _ this
      · rw [ite_eq_right hjb] at this; exact Finset.mem_range.mp this
  have hcard : ∀ Ia Ib : Finset ℕ, ℓ a ≤ 5 * Ia.card → ℓ b ≤ 5 * Ib.card →
      ((boxIdx ℓ).card : ℝ) ≤ 5 ^ d * (Fintype.piFinset (box Ia Ib)).card := by
    intro Ia Ib h2 h3
    refine card_box_le _ fun j => ?_
    simp only [box]
    by_cases hja : j = a
    · subst hja; rw [ite_eq_left rfl]; exact h2
    · rw [ite_eq_right hja]
      by_cases hjb : j = b
      · subst hjb; rw [ite_eq_left rfl]; exact h3
      · rw [ite_eq_right hjb, Finset.card_range]; omega
  have hval : ∀ (Ia Ib : Finset ℕ) (p : Fin d → ℕ), p ∈ Fintype.piFinset (box Ia Ib) →
      p a ∈ Ia ∧ p b ∈ Ib := by
    intro Ia Ib p hp
    rw [Fintype.mem_piFinset] at hp
    have h2 := hp a
    have h3 := hp b
    simp only [box, ite_eq_right hab.symm, ite_true] at h2 h3
    exact ⟨h2, h3⟩
  have lo_lt : ∀ j, ∀ n ∈ lo j, n < ℓ j := fun j n hn => by
    simp only [lo, hk, Finset.mem_range] at hn; omega
  have mi_lt : ∀ j, ∀ n ∈ mi j, n < ℓ j := fun j n hn => by
    simp only [mi, hk, Finset.mem_Ico] at hn; omega
  have hi_lt : ∀ j, ∀ n ∈ hi j, n < ℓ j := fun j n hn => by
    simp only [hi, hk, Finset.mem_Ico] at hn; omega
  have lo_c : ∀ j, 3 ≤ ℓ j → ℓ j ≤ 5 * (lo j).card := fun j hj => by
    simp only [lo, hk, Finset.card_range]; omega
  have mi_c : ∀ j, 3 ≤ ℓ j → ℓ j ≤ 5 * (mi j).card := fun j hj => by
    simp only [mi, hk, Nat.card_Ico]; omega
  have hi_c : ∀ j, 3 ≤ ℓ j → ℓ j ≤ 5 * (hi j).card := fun j hj => by
    simp only [hi, hk, Nat.card_Ico]; omega
  have full_lt : ∀ j, ∀ n ∈ Finset.range (ℓ j), n < ℓ j := fun j n hn => Finset.mem_range.mp hn
  have full_c : ∀ j, ℓ j ≤ 5 * (Finset.range (ℓ j)).card := fun j => by
    rw [Finset.card_range]; omega
  have hBpos : 0 < (boxIdx ℓ).card := by
    refine Finset.card_pos.mpr ⟨fun _ => 0, ?_⟩
    rw [mem_boxIdx]; exact fun j => h1 j
  have hmain := average_bound (boxIdx ℓ) (Fintype.piFinset (box (lo a) (mi b)))
    (Fintype.piFinset (box (hi a) (mi b))) (Fintype.piFinset (box (mi a) (mi b)))
    (Fintype.piFinset (box (Finset.range (ℓ a)) (hi b)))
    (Fintype.piFinset (box (Finset.range (ℓ a)) (lo b)))
    (hsub _ _ (lo_lt a) (mi_lt b)) (hsub _ _ (hi_lt a) (mi_lt b)) (hsub _ _ (mi_lt a) (mi_lt b))
    (hsub _ _ (full_lt a) (hi_lt b)) (hsub _ _ (full_lt a) (lo_lt b))
    (5 ^ d) (4 ^ d * ((boxIdx ℓ).card * (m : ℝ) ^ 2 * S)) (by positivity)
    (hcard _ _ (lo_c a ha) (mi_c b hb)) (hcard _ _ (hi_c a ha) (mi_c b hb))
    (hcard _ _ (mi_c a ha) (mi_c b hb)) (hcard _ _ (full_c a) (hi_c b hb))
    (hcard _ _ (full_c a) (lo_c b hb)) hBpos
    (fun x y => ‖f (pt x) (pt y)‖ ^ 2) (fun _ _ => by positivity)
    (armE pt A f a) (armE pt A f b) (armE_nonneg pt A f a) (armE_nonneg pt A f b)
    (armE_sum_le hm a) (armE_sum_le hm b) ?_
    (fun x₀ _ y₀ _ x _ y _ => hf.transfer a x₀ y₀ x y)
  · have hb' : (0 : ℝ) < (boxIdx ℓ).card := by exact_mod_cast hBpos
    refine le_of_mul_le_mul_left (hmain.trans (le_of_eq ?_)) hb'
    ring
  · intro x hx y hy o ho z hz z' hz'
    have bx := hsub _ _ (lo_lt a) (mi_lt b) hx
    have by' := hsub _ _ (hi_lt a) (mi_lt b) hy
    have bo := hsub _ _ (mi_lt a) (mi_lt b) ho
    have bz := hsub _ _ (full_lt a) (hi_lt b) hz
    have bz' := hsub _ _ (full_lt a) (lo_lt b) hz'
    obtain ⟨xa, xb⟩ := hval _ _ _ hx
    obtain ⟨ya, yb⟩ := hval _ _ _ hy
    obtain ⟨oa, ob⟩ := hval _ _ _ ho
    obtain ⟨-, zb⟩ := hval _ _ _ hz
    obtain ⟨-, zb'⟩ := hval _ _ _ hz'
    simp only [lo, mi, hi, Finset.mem_range, Finset.mem_Ico] at xa xb ya yb oa ob zb zb'
    obtain ⟨w, hwB, hw1, hw2, hw3⟩ := good_exchange hinj hf hab bx by' bo bz (by omega) (by omega)
      (by rw [Set.mem_uIcc]; omega) (by rw [Set.mem_uIcc]; omega)
    obtain ⟨w', hwB', hw1', hw2', hw3'⟩ := good_exchange hinj hf hab bx by' bo bz' (by omega)
      (by omega) (by rw [Set.mem_uIcc]; omega) (by rw [Set.mem_uIcc]; omega)
    rw [Set.mem_uIcc] at hw2 hw2'
    have n1 : pt o ≠ pt w := fun h => hw1 (by rw [hinj bo hwB h])
    have n2 : pt o ≠ pt w' := fun h => hw1' (by rw [hinj bo hwB' h])
    have n3 : pt w ≠ pt w' := fun h => by
      have : w = w' := hinj hwB hwB' h
      subst this
      omega
    have := spin (pt o) (pt w) (pt w') n1 n2 n3 (f (pt x) (pt y))
    simp only [sixE] at hw3 hw3'
    linarith

/-- Constant of the two-walker inequality. -/
def walkConst (d κ : ℕ) : ℝ :=
  4 ^ d * (((5 : ℝ) ^ d) ^ 2 * (6 + 432 * ((5 : ℝ) ^ d) ^ 3) + (2 * κ : ℝ) ^ d)

lemma walkConst_pos (d κ : ℕ) : 0 < walkConst d κ := by unfold walkConst; positivity

/-- The two-walker inequality in a box of bounded aspect ratio. -/
theorem two_walker_bound [NormedSpace ℝ W] {m κ : ℕ} (hd : 2 ≤ d)
    (hinj : Set.InjOn pt (boxIdx ℓ : Set (Fin d → ℕ))) (hf : IsPair A f)
    (spin : ∀ o w w' : V, o ≠ w → o ≠ w' → w ≠ w' → ∀ φ : W, ‖φ‖ ^ 2 ≤
      2 * ‖φ + A.act (Equiv.swap o w) φ‖ ^ 2 + 2 * ‖φ + A.act (Equiv.swap o w') φ‖ ^ 2)
    (h1 : ∀ j, 1 ≤ ℓ j) (hm : ∀ j, ℓ j ≤ m) (hκ : ∀ i j, ℓ i ≤ κ * ℓ j) :
    ∑ x ∈ boxIdx ℓ, ∑ y ∈ boxIdx ℓ, ‖f (pt x) (pt y)‖ ^ 2 ≤
      walkConst d κ * (m : ℝ) ^ 2 * ∑ y ∈ boxIdx ℓ, stepSum pt ℓ A fun v => f v (pt y) := by
  set S : ℝ := ∑ y ∈ boxIdx ℓ, stepSum pt ℓ A fun v => f v (pt y) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => stepSum_nonneg _ _ _ _
  set a : Fin d := ⟨0, by omega⟩ with ha
  set b : Fin d := ⟨1, by omega⟩ with hb
  have hab : a ≠ b := by simp [ha, hb]
  by_cases hbig : 3 ≤ ℓ a ∧ 3 ≤ ℓ b
  · refine (two_walker_large hinj hf spin h1 hm hab hbig.1 hbig.2).trans ?_
    rw [← hS]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hS0
    have h2 : (0 : ℝ) ≤ 4 ^ d * (2 * κ : ℝ) ^ d := by positivity
    rw [walkConst]
    linarith
  · -- all sides are at most `2 κ`; walk straight to the coincidence
    have hsmall : ∀ j, ℓ j ≤ 2 * κ := by
      intro j
      by_cases h2 : 3 ≤ ℓ a
      · have h3 : ℓ b ≤ 2 := by omega
        exact (hκ j b).trans (by nlinarith)
      · have h3 : ℓ a ≤ 2 := by omega
        exact (hκ j a).trans (by nlinarith)
    have hself : ∀ v, f v v = 0 := fun v => by
      have h2 : (2 : ℝ) • f v v = 0 := by
        rw [two_smul]
        nth_rewrite 1 [hf.anti v v]
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hpt : ∀ x y : Fin d → ℕ, ‖f (pt x) (pt y)‖ ^ 2 = armE pt A f a x y y := fun x y => by
      rw [armE_eq, hself, A.act_zero, zero_sub, norm_neg]
    have hcard : ((boxIdx ℓ).card : ℝ) ≤ (2 * κ : ℝ) ^ d := by
      have : (boxIdx ℓ).card ≤ (2 * κ) ^ d := by
        rw [boxIdx, Fintype.card_piFinset]
        calc ∏ j, (Finset.range (ℓ j)).card ≤ ∏ _j : Fin d, 2 * κ :=
              Finset.prod_le_prod fun j _ => by rw [Finset.card_range]; exact hsmall j
          _ = (2 * κ) ^ d := by simp
      exact_mod_cast this
    calc ∑ x ∈ boxIdx ℓ, ∑ y ∈ boxIdx ℓ, ‖f (pt x) (pt y)‖ ^ 2
        ≤ ∑ x ∈ boxIdx ℓ, ∑ y ∈ boxIdx ℓ, ∑ o ∈ boxIdx ℓ, armE pt A f a x o y := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y hy => ?_
          rw [hpt]
          exact Finset.single_le_sum (f := fun o => armE pt A f a x o y)
            (fun o _ => armE_nonneg _ _ _ _ _ _ _) hy
      _ = ∑ y ∈ boxIdx ℓ, ∑ x ∈ boxIdx ℓ, ∑ o ∈ boxIdx ℓ, armE pt A f a x o y := Finset.sum_comm
      _ ≤ 4 ^ d * ((boxIdx ℓ).card * (m : ℝ) ^ 2 * S) := armE_sum_le hm a
      _ ≤ 4 ^ d * ((2 * κ : ℝ) ^ d * (m : ℝ) ^ 2 * S) := by gcongr
      _ = 4 ^ d * (2 * κ : ℝ) ^ d * ((m : ℝ) ^ 2 * S) := by ring
      _ ≤ walkConst d κ * ((m : ℝ) ^ 2 * S) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h2 : (0 : ℝ) ≤ 4 ^ d * (((5 : ℝ) ^ d) ^ 2 * (6 + 432 * ((5 : ℝ) ^ d) ^ 3)) := by
            positivity
          rw [walkConst]
          linarith
      _ = _ := by ring

end Bound

end HubbardCoexistence.Phys.Exclusion
