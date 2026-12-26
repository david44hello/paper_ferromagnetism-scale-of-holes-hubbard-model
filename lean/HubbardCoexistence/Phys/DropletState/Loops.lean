-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.DropletState.Track
import Mathlib

/-! # Closed walks that cycle two given sites -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Droplet

open scoped BigOperators
open Plaquette

variable {d : ℕ}

/-- Points near the box of `x, q` or near the box of `p, q`. -/
def Tube (x p q : Fin d → ℤ) : Set (Fin d → ℤ) :=
  {y | (∀ j, min (x j) (q j) - 3 ≤ y j ∧ y j ≤ max (x j) (q j) + 3) ∨
    ∀ j, min (p j) (q j) - 3 ≤ y j ∧ y j ≤ max (p j) (q j) + 3}

/-- Positions for which the straight routes meet no obstacle. -/
def Generic (i₀ i₁ : Fin d) (x p q : Fin d → ℤ) : Prop :=
  x i₁ ≠ p i₁ ∧ x i₁ ≠ q i₁ ∧ 4 ≤ |p i₀ - q i₀| ∧ 4 ≤ |p i₁ - q i₁|

lemma dist1_le {a b : Fin d → ℤ} {B : ℕ} (h : ∀ j, |b j - a j| ≤ B) : dist1 a b ≤ d * B := by
  have : ∀ j ∈ (Finset.univ : Finset (Fin d)), (b j - a j).natAbs ≤ B := by
    intro j _
    have := abs_le.mp (h j)
    omega
  unfold dist1
  simpa using Finset.sum_le_card_nsmul _ _ _ this

lemma single_abs_le (i j : Fin d) (e : ℤ) (he : |e| ≤ 1) :
    |(Pi.single i e : Fin d → ℤ) j| ≤ 1 := by
  by_cases h : j = i
  · subst h; simpa using he
  · simp [h]

/-- The vacancy drags the spin of `p` to a neighbour of `q`. -/
theorem exists_drag {i₀ i₁ : Fin d} (hi : i₁ ≠ i₀) {x p q : Fin d → ℤ} (hg : Generic i₀ i₁ x p q)
    {B : ℕ} (hB : ∀ j, |x j - q j| ≤ B ∧ |p j - q j| ≤ B) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ Reach (Tube x p q) (17 * d * (B + 1)) x p q
      (q - Pi.single i₀ σ + Pi.single i₁ 1) (q - Pi.single i₀ σ) q := by
  obtain ⟨g1, g2, g3, g4⟩ := hg
  obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ((σ = 1 ∧ p i₀ + 4 ≤ q i₀) ∨ (σ = -1 ∧ q i₀ + 4 ≤ p i₀)) := by
    rcases le_abs.mp g3 with h | h
    · exact ⟨-1, Or.inr rfl, Or.inr ⟨rfl, by omega⟩⟩
    · exact ⟨1, Or.inl rfl, Or.inl ⟨rfl, by omega⟩⟩
  refine ⟨σ, hσ, ?_⟩
  have hσ1 : |σ| ≤ 1 := by rcases hσ with rfl | rfl <;> simp
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> simp
  obtain ⟨u, hu⟩ : ∃ u : Fin d → ℤ, u = Pi.single i₀ σ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin d → ℤ, f = Pi.single i₁ 1 := ⟨_, rfl⟩
  have u0 : u i₀ = σ := by simp [hu]
  have u1 : u i₁ = 0 := by simp [hu, hi]
  have f0 : f i₀ = 0 := by simp [hf, hi.symm]
  have f1 : f i₁ = 1 := by simp [hf]
  have uj : ∀ j, |u j| ≤ 1 := fun j => hu ▸ single_abs_le i₀ j σ hσ1
  have fj : ∀ j, |f j| ≤ 1 := fun j => hf ▸ single_abs_le i₁ j 1 (by simp)
  have stepu : ∀ y : Fin d → ℤ, IntStep y (y + u) := by
    intro y
    refine ⟨i₀, ?_⟩
    rcases hσ with rfl | rfl
    · left; rw [hu]
    · right; rw [hu, add_assoc, ← Pi.single_add]; simp
  have stepf : ∀ y : Fin d → ℤ, IntStep y (y + f) := fun y => ⟨i₁, Or.inl (by rw [hf])⟩
  rw [← hu, ← hf]
  let z : Fin d → ℤ := fun j => q j + 2
  let p' : Fin d → ℤ := Function.update q i₀ (p i₀)
  have p0 : p' i₀ = p i₀ := by simp [p']
  have pj : ∀ j, j ≠ i₀ → p' j = q j := fun j hj => by simp [p', hj]
  have hpu : ∀ j, (p + u) j = p j + u j := fun j => rfl
  -- to the front of `p`
  have r1 : Reach (Tube x p q) (d * (B + 2) + d * (B + 2)) x p q z p q := by
    refine (reach_ell hi (h := x) (h' := z) g1 g2 ?_ ?_).mono ?_ ?_
    · show q i₀ + 2 ≠ p i₀; omega
    · show q i₀ + 2 ≠ q i₀; omega
    · intro y hy
      left; intro j
      have := hy j
      simp only [z] at this
      omega
    · have := dist1_le (a := x) (b := z) (B := B + 2) (fun j => by
        have := abs_le.mp (hB j).1
        simp only [z]; rw [abs_le]; push_cast; omega)
      omega
  have r2 : Reach (Tube x p q) (d * (B + 3) + d * (B + 3)) z p q (p + u) p q := by
    refine (reach_ell hi (h := z) (h' := p + u) ?_ ?_ ?_ ?_).mono ?_ ?_
    · show q i₁ + 2 ≠ p i₁
      intro h; rw [← h] at g4; simp at g4
    · show q i₁ + 2 ≠ q i₁; omega
    · rw [hpu, u0]; omega
    · rw [hpu, u0]; omega
    · intro y hy
      right; intro j
      have := hy j
      have h2 := abs_le.mp (uj j)
      simp only [z, hpu] at this
      omega
    · have := dist1_le (a := z) (b := p + u) (B := B + 3) (fun j => by
        have h1 := abs_le.mp (hB j).2
        have h2 := abs_le.mp (uj j)
        rw [hpu]
        simp only [z]; rw [abs_le]; push_cast; omega)
      omega
  -- the coordinates other than `i₀`
  have hbox1 : ∀ y ∈ Box p p', ∀ j, min (p j) (q j) ≤ y j ∧ y j ≤ max (p j) (q j) := by
    intro y hy j
    have := hy j
    by_cases hj : j = i₀
    · subst hj; rw [p0] at this; omega
    · rwa [pj j hj] at this
  have hy0 : ∀ y ∈ Box p p', y i₀ = p i₀ := by
    intro y hy
    have := hy i₀
    rw [p0] at this
    omega
  have r3 : Reach (Tube x p q) (5 * (d * B)) (p + u) p q (p' + u) p' q := by
    refine (reach_drag_box (i := i₀) (y := p) (y' := p') (a := u) (Q := q) stepu (by rw [u0]; exact hσ0)
      p0 ?_).mono ?_ ?_
    · intro y hy
      have h1 := hy0 y hy
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := congrFun h i₀; omega
      · have := congrFun h i₀
        rw [Pi.add_apply, u0] at this
        omega
    · rintro y (hy | ⟨t, ht, rfl⟩)
      · right; intro j
        have := hbox1 y hy j
        omega
      · right; intro j
        have h1 := hbox1 t ht j
        have h2 := abs_le.mp (uj j)
        rw [Pi.add_apply]
        omega
    · have := dist1_le (a := p) (b := p') (B := B) (fun j => by
        by_cases hj : j = i₀
        · subst hj; rw [p0]; simp
        · rw [pj j hj, abs_sub_comm]; exact (hB j).2)
      omega
  -- the vacancy changes the side
  have hTp : ∀ v : Fin d → ℤ, (∀ j, |v j| ≤ 2) → p' + v ∈ Tube x p q := by
    intro v hv
    right; intro j
    have h2 := abs_le.mp (hv j)
    rw [Pi.add_apply]
    by_cases hj : j = i₀
    · subst hj; rw [p0]; omega
    · rw [pj j hj]; omega
  have r4 : Reach (Tube x p q) 2 (p' + u) p' q (p' + f) p' q := by
    have hw : IsWalk IntStep (p' + u) [p' + u + f, p' + f] := by
      refine ⟨stepf _, ?_, trivial⟩
      have := intStep_symm (stepu (p' + f))
      rwa [show p' + f + u = p' + u + f by abel] at this
    refine reach_free hw ?_ ?_ ?_
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · rw [add_assoc]
        refine hTp _ fun j => ?_
        have h1 := abs_le.mp (uj j)
        have h2 := abs_le.mp (fj j)
        rw [Pi.add_apply, abs_le]; omega
      · exact hTp _ fun j => (fj j).trans (by norm_num)
    · intro hin
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
      rcases hin with h | h | h
      · have := congrFun h i₀; rw [Pi.add_apply, u0] at this; omega
      · have := congrFun h i₀; rw [Pi.add_apply, Pi.add_apply, u0, f0] at this; omega
      · have := congrFun h i₁; rw [Pi.add_apply, f1] at this; omega
    · intro hin
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
      rcases hin with h | h | h
      · have := congrFun h i₀; rw [Pi.add_apply, u0, p0] at this; omega
      · have := congrFun h i₀; rw [Pi.add_apply, Pi.add_apply, u0, f0, p0] at this; omega
      · have := congrFun h i₀; rw [Pi.add_apply, f0, p0] at this; omega
  -- along `i₀`
  have hqu : ∀ j, (q - u) j = q j - u j := fun j => rfl
  have uo : ∀ j, j ≠ i₀ → u j = 0 := fun j hj => by simp [hu, hj]
  have hbox2 : ∀ y ∈ Box p' (q - u), (∀ j, j ≠ i₀ → y j = q j) ∧
      min (p i₀) (q i₀ - σ) ≤ y i₀ ∧ y i₀ ≤ max (p i₀) (q i₀ - σ) := by
    intro y hy
    refine ⟨fun j hj => ?_, ?_⟩
    · have := hy j
      rw [hqu, pj j hj, uo j hj] at this
      omega
    · have := hy i₀
      rwa [hqu, p0, u0] at this
  have r5 : Reach (Tube x p q) (5 * (d * (B + 1))) (p' + f) p' q (q - u + f) (q - u) q := by
    refine (reach_drag_box (i := i₁) (y := p') (y' := q - u) (a := f) (Q := q) stepf (by rw [f1]; simp)
      (by rw [hqu, pj i₁ hi, u1, sub_zero]) ?_).mono ?_ ?_
    · intro y hy
      obtain ⟨h1, h2⟩ := hbox2 y hy
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := congrFun h i₀; omega
      · have := congrFun h i₁
        rw [Pi.add_apply, f1, h1 i₁ hi] at this
        omega
    · have hin : ∀ y ∈ Box p' (q - u), ∀ v : Fin d → ℤ, (∀ j, |v j| ≤ 1) → y + v ∈ Tube x p q := by
        intro y hy v hv
        obtain ⟨h1, h2⟩ := hbox2 y hy
        right; intro j
        have h3 := abs_le.mp (hv j)
        rw [Pi.add_apply]
        by_cases hj : j = i₀
        · subst hj; omega
        · rw [h1 j hj]; omega
      rintro y (hy | ⟨t, ht, rfl⟩)
      · have := hin y hy 0 (by simp)
        rwa [add_zero] at this
      · exact hin t ht f fj
    · have := dist1_le (a := p') (b := q - u) (B := B + 1) (fun j => by
        rw [hqu]
        have h1 := abs_le.mp (hB j).2
        have h2 := abs_le.mp (uj j)
        by_cases hj : j = i₀
        · subst hj; rw [p0, abs_le]; push_cast; omega
        · rw [pj j hj, abs_le]; push_cast; omega)
      omega
  have hd1 : 1 ≤ d := i₀.pos
  refine ((((r1.trans r2).trans r3).trans r4).trans r5).mono subset_rfl ?_
  nlinarith

lemma walkPerm_walkLast {V : Type*} [DecidableEq V] (x : V) (l : List V) :
    walkPerm x l (walkLast x l) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => simp [walkPerm, walkLast, ih]

lemma walkPerm_loop_conj {V : Type*} [DecidableEq V] (x : V) (l : List V) (u v w z : V) :
    walkPerm x (loop x l u v w) (walkPerm x l z) =
      walkPerm x l (walkPerm (walkLast x l) [u, v, w, walkLast x l] z) := by
  rw [loop, walkPerm_append, walkPerm_append]
  have : walkLast (walkLast x l) [u, v, w, walkLast x l] = walkLast x l := rfl
  rw [this, walkPerm_walkBack]
  simp

/-- Conjugated plaquette cycles. -/
lemma walkPerm_loop_cycle {V : Type*} [DecidableEq V] {x : V} {l : List V} {u v w : V}
    (h1 : walkLast x l ≠ u) (h2 : walkLast x l ≠ v) (h3 : walkLast x l ≠ w) (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) :
    let π := walkPerm x l
    walkPerm x (loop x l u v w) (π u) = π v ∧ walkPerm x (loop x l u v w) (π v) = π w ∧
      walkPerm x (loop x l u v w) (π w) = π u ∧
      ∀ z, z ≠ π u → z ≠ π v → z ≠ π w → walkPerm x (loop x l u v w) z = z := by
  intro π
  obtain ⟨s1, s2, s3, s4⟩ := walkPerm_square h1 h2 h3 huv huw hvw
  refine ⟨by rw [walkPerm_loop_conj, s1], by rw [walkPerm_loop_conj, s2],
    by rw [walkPerm_loop_conj, s3], fun z z1 z2 z3 => ?_⟩
  obtain ⟨t, rfl⟩ := π.surjective z
  rw [walkPerm_loop_conj, s4 t (fun h => z1 (h ▸ rfl)) (fun h => z2 (h ▸ rfl)) fun h => z3 (h ▸ rfl)]

/-- Data of two opposite closed walks from `x` that cycle `p, q` and a third site. -/
structure LoopData (x p q : Fin d → ℤ) (n : ℕ) where
  l₁ : List (Fin d → ℤ)
  l₂ : List (Fin d → ℤ)
  r : Fin d → ℤ
  walk₁ : IsWalk IntStep x l₁
  walk₂ : IsWalk IntStep x l₂
  len₁ : l₁.length ≤ n
  len₂ : l₂.length ≤ n
  tube : ∀ y ∈ l₁, y ∈ Tube x p q
  last₁ : walkLast x l₁ = x
  last₂ : walkLast x l₂ = x
  perm₁ : walkPerm x l₁ p = q ∧ walkPerm x l₁ q = r ∧ walkPerm x l₁ r = p ∧
    ∀ z, z ≠ p → z ≠ q → z ≠ r → walkPerm x l₁ z = z
  perm₂ : walkPerm x l₂ r = q ∧ walkPerm x l₂ q = p ∧ walkPerm x l₂ p = r ∧
    ∀ z, z ≠ r → z ≠ q → z ≠ p → walkPerm x l₂ z = z
  pq : p ≠ q
  pr : p ≠ r
  qr : q ≠ r
  rx : r ≠ x
  mem : r ∈ l₁
  sub : ∀ y ∈ l₂, y ∈ l₁

lemma mem_tube_self (x p q : Fin d → ℤ) : x ∈ Tube x p q := by
  left; intro j; omega

lemma mem_tube_near {x p q y : Fin d → ℤ} (h : ∀ j, |y j - q j| ≤ 3) : y ∈ Tube x p q := by
  left; intro j
  have := abs_le.mp (h j)
  omega

theorem exists_loopData {i₀ i₁ : Fin d} (hi : i₁ ≠ i₀) {x p q : Fin d → ℤ} (hg : Generic i₀ i₁ x p q)
    {B : ℕ} (hB : ∀ j, |x j - q j| ≤ B ∧ |p j - q j| ≤ B) :
    Nonempty (LoopData x p q (38 * d * (B + 1))) := by
  obtain ⟨σ, hσ, l, w, n, z, e, hp, hq⟩ := exists_drag hi hg hB
  have hσ1 : |σ| ≤ 1 := by rcases hσ with rfl | rfl <;> simp
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> simp
  obtain ⟨u, hu⟩ : ∃ u : Fin d → ℤ, u = Pi.single i₀ σ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin d → ℤ, f = Pi.single i₁ 1 := ⟨_, rfl⟩
  have u0 : u i₀ = σ := by simp [hu]
  have u1 : u i₁ = 0 := by simp [hu, hi]
  have f0 : f i₀ = 0 := by simp [hf, hi.symm]
  have f1 : f i₁ = 1 := by simp [hf]
  have uj : ∀ j, |u j| ≤ 1 := fun j => hu ▸ single_abs_le i₀ j σ hσ1
  have fj : ∀ j, |f j| ≤ 1 := fun j => hf ▸ single_abs_le i₁ j 1 (by simp)
  have stepu : ∀ y : Fin d → ℤ, IntStep y (y + u) := by
    intro y
    refine ⟨i₀, ?_⟩
    rcases hσ with rfl | rfl
    · left; rw [hu]
    · right; rw [hu, add_assoc, ← Pi.single_add]; simp
  have stepf : ∀ y : Fin d → ℤ, IntStep y (y + f) := fun y => ⟨i₁, Or.inl (by rw [hf])⟩
  rw [← hu] at hp
  rw [← hu, ← hf] at e
  -- the square
  have s1 : IntStep (q - u + f) (q - u) := intStep_symm (stepf _)
  have s2 : IntStep (q - u) q := by have := stepu (q - u); rwa [sub_add_cancel] at this
  have s3 : IntStep q (q + f) := stepf q
  have s4 : IntStep (q + f) (q - u + f) := by
    have := intStep_symm (stepu (q - u + f))
    rwa [show q - u + f + u = q + f by abel] at this
  have aq : q - u + f ≠ q := fun h => by have := congrFun h i₁; simp [u1, f1] at this
  have uw : q - u ≠ q + f := fun h => by have := congrFun h i₁; simp [u1, f1] at this
  have c1 := walkPerm_loop_cycle (x := x) (l := l) (u := q - u) (v := q) (w := q + f)
    (by rw [e]; exact intStep_ne s1) (by rw [e]; exact aq) (by rw [e]; exact (intStep_ne s4).symm)
    (intStep_ne s2) uw (intStep_ne s3)
  have c2 := walkPerm_loop_cycle (x := x) (l := l) (u := q + f) (v := q) (w := q - u)
    (by rw [e]; exact (intStep_ne s4).symm) (by rw [e]; exact aq) (by rw [e]; exact intStep_ne s1)
    (intStep_ne s3).symm uw.symm (intStep_ne s2).symm
  simp only [hp, hq] at c1 c2
  obtain ⟨r, hr⟩ : ∃ r, r = walkPerm x l (q + f) := ⟨_, rfl⟩
  rw [← hr] at c1 c2
  have rx : r ≠ x := by
    intro h
    have h1 := walkPerm_walkLast x l
    rw [e] at h1
    exact (intStep_ne s4).symm ((walkPerm x l).injective (h1.trans (h.symm.trans hr)))
  have hmem : r ∈ loop x l (q - u) q (q + f) := by
    by_contra hno
    have h1 : r ∉ x :: l := by
      intro h
      rcases List.mem_cons.mp h with h | h
      · exact rx h
      · exact hno (by simp [loop, h])
    have h2 := walkPerm_apply_of_notMem h1
    rw [hr] at h2
    have h3 : r = q + f := by rw [hr]; exact (walkPerm x l).injective h2
    exact hno (by simp [loop, h3])
  have hd1 : 1 ≤ d := i₀.pos
  have hlen : 2 * l.length + 4 ≤ 38 * d * (B + 1) := by nlinarith
  have hsymm : ∀ a b : Fin d → ℤ, IntStep a b → IntStep b a := fun a b h => intStep_symm h
  refine ⟨⟨loop x l (q - u) q (q + f), loop x l (q + f) q (q - u), r, ?_, ?_, ?_, ?_, ?_,
    walkLast_loop .., walkLast_loop .., c1, c2, ?_, ?_, ?_, rx, hmem,
    fun y hy => mem_loop_symm hy⟩⟩
  · exact isWalk_loop hsymm w (by rwa [e]) s2 s3 (by rwa [e])
  · exact isWalk_loop hsymm w (by rw [e]; exact intStep_symm s4) (intStep_symm s3) (intStep_symm s2)
      (by rw [e]; exact intStep_symm s1)
  · rw [length_loop]; exact hlen
  · rw [length_loop]; exact hlen
  · intro y hy
    simp only [loop, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, e] at hy
    have near : ∀ v : Fin d → ℤ, (∀ j, |v j| ≤ 3) → q + v ∈ Tube x p q := fun v hv =>
      mem_tube_near fun j => by rw [Pi.add_apply, add_sub_cancel_left]; exact hv j
    rcases hy with hy | (rfl | rfl | rfl | rfl) | hy
    · exact z y hy
    · rw [sub_eq_add_neg]
      exact near _ fun j => by rw [Pi.neg_apply, abs_neg]; exact (uj j).trans (by norm_num)
    · exact mem_tube_near fun j => by simp
    · exact near _ fun j => (fj j).trans (by norm_num)
    · rw [sub_eq_add_neg, add_assoc]
      refine near _ fun j => ?_
      have h1 := abs_le.mp (uj j)
      have h2 := abs_le.mp (fj j)
      rw [Pi.add_apply, Pi.neg_apply, abs_le]; omega
    · rcases List.mem_cons.mp (mem_of_mem_walkBack hy) with rfl | hy
      · exact mem_tube_self _ _ _
      · exact z y hy
  · rw [← hp]
    nth_rewrite 2 [← hq]
    exact fun h => intStep_ne s2 ((walkPerm x l).injective h)
  · rw [← hp, hr]; exact fun h => uw ((walkPerm x l).injective h)
  · nth_rewrite 1 [← hq]
    rw [hr]; exact fun h => intStep_ne s3 ((walkPerm x l).injective h)

end HubbardCoexistence.Phys.Droplet
