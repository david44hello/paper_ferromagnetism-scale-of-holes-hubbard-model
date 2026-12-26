-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Plaquette
import Mathlib

/-!
# Walks that drag one spin next to another

A vacancy at `x` first walks to the front of the site `p`, then drags the spin of `p` through the lattice
until it is a neighbour of the site `q`. The walk stays in the boxes spanned by `x, q` and by `p, q`.
Going around the square that contains both spins and back gives a cyclic permutation that contains `p`
and `q`.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Droplet

open scoped BigOperators
open Plaquette

/-! ### Walks of the vacancy and two tracked particles -/

section Reach

variable {d : ℕ}

/-- The vacancy moves from `h` to `h'` in at most `n` steps inside `Z`, and the particles that sat on
`P` and `Q` end on `P'` and `Q'`. -/
def Reach (Z : Set (Fin d → ℤ)) (n : ℕ) (h P Q h' P' Q' : Fin d → ℤ) : Prop :=
  ∃ l : List (Fin d → ℤ), IsWalk IntStep h l ∧ l.length ≤ n ∧ (∀ y ∈ l, y ∈ Z) ∧ walkLast h l = h' ∧
    walkPerm h l P' = P ∧ walkPerm h l Q' = Q

lemma Reach.trans {Z : Set (Fin d → ℤ)} {n m : ℕ} {h P Q h' P' Q' h'' P'' Q'' : Fin d → ℤ}
    (h1 : Reach Z n h P Q h' P' Q') (h2 : Reach Z m h' P' Q' h'' P'' Q'') :
    Reach Z (n + m) h P Q h'' P'' Q'' := by
  obtain ⟨l, a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨l', b1, b2, b3, b4, b5, b6⟩ := h2
  refine ⟨l ++ l', isWalk_append.mpr ⟨a1, by rw [a4]; exact b1⟩, by rw [List.length_append]; omega, ?_,
    by rw [walkLast_append, a4, b4], ?_, ?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact a3 y hy
    · exact b3 y hy
  · rw [walkPerm_append, a4, Equiv.Perm.mul_apply, b5, a5]
  · rw [walkPerm_append, a4, Equiv.Perm.mul_apply, b6, a6]

lemma Reach.mono {Z Z' : Set (Fin d → ℤ)} {n n' : ℕ} {h P Q h' P' Q' : Fin d → ℤ}
    (h1 : Reach Z n h P Q h' P' Q') (hZ : Z ⊆ Z') (hn : n ≤ n') : Reach Z' n' h P Q h' P' Q' := by
  obtain ⟨l, a1, a2, a3, a4⟩ := h1
  exact ⟨l, a1, a2.trans hn, fun y hy => hZ (a3 y hy), a4⟩

/-- A walk that meets neither particle. -/
lemma reach_free {Z : Set (Fin d → ℤ)} {h P Q : Fin d → ℤ} {l : List (Fin d → ℤ)}
    (h1 : IsWalk IntStep h l) (hZ : ∀ y ∈ l, y ∈ Z) (hP : P ∉ h :: l) (hQ : Q ∉ h :: l) :
    Reach Z l.length h P Q (walkLast h l) P Q :=
  ⟨l, h1, le_rfl, hZ, rfl, walkPerm_apply_of_notMem hP, walkPerm_apply_of_notMem hQ⟩

/-- The vacancy exchanges with the first particle. -/
lemma reach_swap {Z : Set (Fin d → ℤ)} {h P Q : Fin d → ℤ} (h1 : IntStep h P) (hZ : P ∈ Z)
    (hQP : Q ≠ P) (hQh : Q ≠ h) : Reach Z 1 h P Q P h Q := by
  refine ⟨[P], ⟨h1, trivial⟩, le_rfl, by simpa using hZ, rfl, ?_, ?_⟩
  · simp [walkPerm]
  · simp [walkPerm, Equiv.swap_apply_of_ne_of_ne hQh hQP]

/-- Points of the box spanned by `a` and `b`. -/
def Box (a b : Fin d → ℤ) : Set (Fin d → ℤ) := {y | ∀ j, min (a j) (b j) ≤ y j ∧ y j ≤ max (a j) (b j)}

/-- Distance by coordinate steps. -/
def dist1 (a b : Fin d → ℤ) : ℕ := ∑ j, (b j - a j).natAbs

/-- The vacancy goes from `h` to `h'`, first along the axis `i₀`. -/
lemma reach_ell {i₀ i₁ : Fin d} (hi : i₁ ≠ i₀) {h h' P Q : Fin d → ℤ}
    (hP1 : h i₁ ≠ P i₁) (hQ1 : h i₁ ≠ Q i₁) (hP0 : h' i₀ ≠ P i₀) (hQ0 : h' i₀ ≠ Q i₀) :
    Reach (Box h h') (dist1 h h' + dist1 h h') h P Q h' P Q := by
  classical
  let M : Fin d → ℤ := Function.update h i₀ (h' i₀)
  have hM0 : M i₀ = h' i₀ := by simp [M]
  have hM1 : ∀ j, j ≠ i₀ → M j = h j := fun j hj => by simp [M, hj]
  obtain ⟨l₁, w1, e1, n1, b1⟩ := exists_box_walk _ h M rfl
  obtain ⟨l₂, w2, e2, n2, b2⟩ := exists_box_walk _ M h' rfl
  have hd1 : ∑ j, (M j - h j).natAbs ≤ dist1 h h' := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j = i₀
    · subst hj; rw [hM0]
    · rw [hM1 j hj]; simp
  have hd2 : ∑ j, (h' j - M j).natAbs ≤ dist1 h h' := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j = i₀
    · subst hj; rw [hM0]; simp
    · rw [hM1 j hj]
  have c1 : ∀ y ∈ h :: l₁, y i₁ = h i₁ := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · have := b1 y hy i₁
      rw [hM1 i₁ hi] at this
      omega
  have c2 : ∀ y ∈ M :: l₂, y i₀ = h' i₀ := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hM0
    · have := b2 y hy i₀
      rw [hM0] at this
      omega
  have r1 : Reach (Box h h') l₁.length h P Q M P Q := by
    have := reach_free (Z := Box h h') w1 (fun y hy j => ?_) (P := P) (Q := Q)
      (fun hin => hP1 (c1 _ hin).symm) (fun hin => hQ1 (c1 _ hin).symm)
    · rwa [e1] at this
    · have := b1 y hy j
      by_cases hj : j = i₀
      · subst hj; rwa [hM0] at this
      · rw [hM1 j hj] at this; omega
  have r2 : Reach (Box h h') l₂.length M P Q h' P Q := by
    have := reach_free (Z := Box h h') w2 (fun y hy j => ?_) (P := P) (Q := Q)
      (fun hin => hP0 (c2 _ hin).symm) (fun hin => hQ0 (c2 _ hin).symm)
    · rwa [e2] at this
    · have := b2 y hy j
      by_cases hj : j = i₀
      · subst hj; rw [hM0] at this; omega
      · rwa [hM1 j hj] at this
  exact (r1.trans r2).mono subset_rfl (by omega)

lemma intStep_symm {p q : Fin d → ℤ} (h : IntStep p q) : IntStep q p := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, hj.symm⟩

lemma intStep_ne {p q : Fin d → ℤ} (h : IntStep p q) : p ≠ q := by
  rintro rfl
  obtain ⟨j, hj | hj⟩ := h <;> · have := congrFun hj j; simp at this

lemma intStep_add {p q : Fin d → ℤ} (h : IntStep p q) (a : Fin d → ℤ) : IntStep (p + a) (q + a) := by
  obtain ⟨j, hj | hj⟩ := h
  · exact ⟨j, Or.inl (by rw [hj]; abel)⟩
  · exact ⟨j, Or.inr (by rw [hj]; abel)⟩

/-- A particle is dragged along a walk, the vacancy staying at the side `a` of it. -/
lemma reach_drag {Z : Set (Fin d → ℤ)} {a Q : Fin d → ℤ} (ha : ∀ y, IntStep y (y + a)) :
    ∀ (l : List (Fin d → ℤ)) (y : Fin d → ℤ),
      IsWalk (fun u v => IntStep u v ∧ v ≠ u + a ∧ u ≠ v + a) y l →
      (∀ u ∈ y :: l, u ∈ Z ∧ u + a ∈ Z ∧ Q ≠ u ∧ Q ≠ u + a) →
      Reach Z (5 * l.length) (y + a) y Q (walkLast y l + a) (walkLast y l) Q := by
  intro l
  induction l with
  | nil =>
    intro y _ _
    exact ⟨[], trivial, le_rfl, by simp, rfl, by simp [walkPerm, walkLast], by simp [walkPerm]⟩
  | cons v l ih =>
    intro y hw hpts
    obtain ⟨⟨hyv, n1, n2⟩, hw'⟩ := hw
    obtain ⟨zy, zya, qy, qya⟩ := hpts y List.mem_cons_self
    obtain ⟨zv, zva, qv, qva⟩ := hpts v (List.mem_cons_of_mem _ List.mem_cons_self)
    have nyv := intStep_ne hyv
    have nya : y ≠ y + a := intStep_ne (ha y)
    have nva : v ≠ v + a := intStep_ne (ha v)
    have s1 : Reach Z 2 (y + a) y Q v y Q := by
      refine reach_free (l := [v + a, v]) ⟨intStep_add hyv a, intStep_symm (ha v), trivial⟩ ?_ ?_ ?_
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> assumption
      · simp [nya, n2, nyv]
      · simp [qya, qva, qv]
    have s2 : Reach Z 1 v y Q y v Q := reach_swap (intStep_symm hyv) zy qy qv
    have s3 : Reach Z 2 y v Q (v + a) v Q := by
      refine reach_free (l := [y + a, v + a]) ⟨ha y, intStep_add hyv a, trivial⟩ ?_ ?_ ?_
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> assumption
      · simp [nva, n1, nyv.symm]
      · simp [qy, qya, qva]
    have s4 := ih v hw' fun u hu => hpts u (List.mem_cons_of_mem _ hu)
    refine (((s1.trans s2).trans s3).trans s4).mono subset_rfl ?_
    simp only [List.length_cons]
    omega

lemma isWalk_restrict {V : Type*} {R R' : V → V → Prop} {K : V → Prop}
    (hR : ∀ u v, R u v → K u → K v → R' u v) : ∀ (l : List V) (x : V), IsWalk R x l →
      (∀ u ∈ x :: l, K u) → IsWalk R' x l := by
  intro l
  induction l with
  | nil => intros; trivial
  | cons y l ih =>
    intro x h hK
    exact ⟨hR _ _ h.1 (hK x List.mem_cons_self) (hK y (List.mem_cons_of_mem _ List.mem_cons_self)),
      ih y h.2 fun u hu => hK u (List.mem_cons_of_mem _ hu)⟩

/-- Dragging along a box walk. -/
lemma reach_drag_box {i : Fin d} {y y' a Q : Fin d → ℤ} (ha : ∀ y, IntStep y (y + a)) (hai : a i ≠ 0)
    (hyi : y' i = y i) (hQ : ∀ u ∈ Box y y', Q ≠ u ∧ Q ≠ u + a) :
    Reach {u | u ∈ Box y y' ∨ ∃ t ∈ Box y y', u = t + a} (5 * dist1 y y') (y + a) y Q (y' + a) y' Q := by
  obtain ⟨l, w, e, n, b⟩ := exists_box_walk _ y y' rfl
  have hb : ∀ u ∈ y :: l, u ∈ Box y y' := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · intro j; omega
    · exact b u hu
  have hi : ∀ u ∈ y :: l, u i = y i := by
    intro u hu
    have := hb u hu i
    rw [hyi] at this
    omega
  have w' : IsWalk (fun u v => IntStep u v ∧ v ≠ u + a ∧ u ≠ v + a) y l := by
    refine isWalk_restrict (K := fun u => u i = y i) (fun u v h1 h2 h3 => ⟨h1, ?_, ?_⟩) l y w hi
    · intro h; have := congrFun h i; simp [h2, h3, hai] at this
    · intro h; have := congrFun h i; simp [h2, h3, hai] at this
  have := reach_drag (Z := {u | u ∈ Box y y' ∨ ∃ t ∈ Box y y', u = t + a}) (Q := Q) ha l y w'
    fun u hu => ⟨Or.inl (hb u hu), Or.inr ⟨u, hb u hu, rfl⟩, hQ u (hb u hu)⟩
  rw [e, n] at this
  exact this

end Reach

end HubbardCoexistence.Phys.Droplet
