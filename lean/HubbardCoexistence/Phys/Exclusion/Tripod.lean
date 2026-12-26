-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Exclusion.Routes
import Mathlib

/-!
# The exchange of two walkers around a tripod

Three arms meet only at a centre `o`. Sliding the first walker from `x` through `o` to `z`, the second
from `y` through `o` to `x`, and the first from `z` through `o` to `y` exchanges the walkers and, among
the other sites, exchanges only the contents of `o` and of the first site of the arm to `z`.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Exclusion

open scoped BigOperators

lemma permApplyInv {V : Type*} (D : Equiv.Perm V) (p : V) : D (D⁻¹ p) = p := D.apply_symm_apply p

lemma permInvApply {V : Type*} (D : Equiv.Perm V) (p : V) : D⁻¹ (D p) = p := D.symm_apply_apply p

/-- The permutation identity behind the exchange. -/
lemma tripod_perm {V : Type*} [DecidableEq V] (A B C : Equiv.Perm V) (SA SB SC : Set V) (o : V)
    (hA : FixesOff (insert o SA) A) (hB : FixesOff (insert o SB) B) (hC : FixesOff (insert o SC) C)
    (hAB : ∀ p ∈ SA, p ∉ SB) (hAC : ∀ p ∈ SA, p ∉ SC) (hBC : ∀ p ∈ SB, p ∉ SC)
    (hoA : o ∉ SA) (hoB : o ∉ SB) (hoC : o ∉ SC)
    (hx : A o ∈ SA) (hy : B o ∈ SB) (hz : C o ∈ SC) :
    C⁻¹ o ∈ SC ∧ A * C⁻¹ * B * A⁻¹ * C * B⁻¹ =
      Equiv.swap (A o) (B o) * Equiv.swap o (C⁻¹ o) := by
  -- a permutation fixing everything off `insert o S` maps `S` into itself except for the one point
  -- that goes to `o`
  have key : ∀ (S : Set V) (D : Equiv.Perm V), FixesOff (insert o S) D → o ∉ S → D o ∈ S →
      (D⁻¹ o ∈ S) ∧ (∀ p ∉ S, p ≠ o → D p = p ∧ D⁻¹ p = p) ∧
      (∀ p ∈ S, p ≠ D o → D⁻¹ p ∈ S) ∧ (∀ p ∈ S, p ≠ D⁻¹ o → D p ∈ S) := by
    intro S D hD ho hDo
    have hfix : ∀ p ∉ S, p ≠ o → D p = p ∧ D⁻¹ p = p := fun p hp hpo => by
      have h1 : D p = p := hD p (by simp [hp, hpo])
      exact ⟨h1, by rw [Equiv.Perm.inv_eq_iff_eq, h1]⟩
    refine ⟨?_, hfix, ?_, ?_⟩
    · by_contra h
      by_cases h1 : D⁻¹ o = o
      · rw [Equiv.Perm.inv_eq_iff_eq] at h1
        exact ho (h1 ▸ hDo)
      · have h2 := (hfix _ h h1).1
        rw [permApplyInv] at h2
        exact h1 h2.symm
    · intro p hp hne
      by_contra h
      by_cases h1 : D⁻¹ p = o
      · rw [Equiv.Perm.inv_eq_iff_eq] at h1; exact hne h1
      · have h2 := (hfix _ h h1).1
        rw [permApplyInv] at h2
        exact h (h2 ▸ hp)
    · intro p hp hne
      by_contra h
      by_cases h1 : D p = o
      · exact hne (by rw [← h1, permInvApply])
      · have h2 := (hfix _ h h1).2
        rw [permInvApply] at h2
        exact h (h2 ▸ hp)
  obtain ⟨hA1, hA2, hA3, hA4⟩ := key SA A hA hoA hx
  obtain ⟨hB1, hB2, hB3, hB4⟩ := key SB B hB hoB hy
  obtain ⟨hC1, hC2, hC3, hC4⟩ := key SC C hC hoC hz
  refine ⟨hC1, ?_⟩
  have neo : ∀ (S : Set V), o ∉ S → ∀ p ∈ S, p ≠ o := fun S ho p hp h => ho (h ▸ hp)
  have hBA : ∀ p ∈ SB, p ∉ SA := fun p h1 h2 => hAB p h2 h1
  have hCA : ∀ p ∈ SC, p ∉ SA := fun p h1 h2 => hAC p h2 h1
  have hCB : ∀ p ∈ SC, p ∉ SB := fun p h1 h2 => hBC p h2 h1
  -- how the three permutations act on the arms of the others
  have a1 : ∀ p, p ∈ SB → A p = p ∧ A⁻¹ p = p := fun p h => hA2 p (hBA p h) (neo SB hoB p h)
  have a2 : ∀ p, p ∈ SC → A p = p ∧ A⁻¹ p = p := fun p h => hA2 p (hCA p h) (neo SC hoC p h)
  have b1 : ∀ p, p ∈ SA → B p = p ∧ B⁻¹ p = p := fun p h => hB2 p (hAB p h) (neo SA hoA p h)
  have b2 : ∀ p, p ∈ SC → B p = p ∧ B⁻¹ p = p := fun p h => hB2 p (hCB p h) (neo SC hoC p h)
  have c1 : ∀ p, p ∈ SA → C p = p ∧ C⁻¹ p = p := fun p h => hC2 p (hAC p h) (neo SA hoA p h)
  have c2 : ∀ p, p ∈ SB → C p = p ∧ C⁻¹ p = p := fun p h => hC2 p (hBC p h) (neo SB hoB p h)
  have hxy : A o ≠ B o := fun h => hAB _ hx (h ▸ hy)
  have hxw : A o ≠ C⁻¹ o := fun h => hAC _ hx (h ▸ hC1)
  have hyw : B o ≠ C⁻¹ o := fun h => hBC _ hy (h ▸ hC1)
  have hxo := neo SA hoA _ hx
  have hyo := neo SB hoB _ hy
  have hwo := neo SC hoC _ hC1
  ext p
  simp only [Equiv.Perm.mul_apply]
  by_cases hpo : p = o
  · subst hpo
    rw [(c2 _ hB1).1, (a1 _ hB1).2, permApplyInv, (a2 _ hC1).1, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hxw.symm hyw.symm]
  by_cases hpA : p ∈ SA
  · rw [(b1 p hpA).2, (c1 p hpA).1, Equiv.swap_apply_of_ne_of_ne hpo (fun h => hAC p hpA (h ▸ hC1))]
    by_cases hpx : p = A o
    · subst hpx
      rw [permInvApply, (c2 _ hy).2, (a1 _ hy).1, Equiv.swap_apply_left]
    · have h1 := hA3 p hpA hpx
      rw [(b1 _ h1).1, (c1 _ h1).2, permApplyInv,
        Equiv.swap_apply_of_ne_of_ne hpx (fun h => hAB p hpA (h ▸ hy))]
  by_cases hpB : p ∈ SB
  · rw [Equiv.swap_apply_of_ne_of_ne hpo (fun h => hBC p hpB (h ▸ hC1))]
    by_cases hpy : p = B o
    · subst hpy
      rw [permInvApply, (a2 _ hz).2, (b2 _ hz).1, permInvApply,
        Equiv.swap_apply_right]
    · have h1 := hB3 p hpB hpy
      rw [(c2 _ h1).1, (a1 _ h1).2, permApplyInv, (c2 _ hpB).2, (a1 _ hpB).1,
        Equiv.swap_apply_of_ne_of_ne (fun h => hAB _ hx (by rw [← h]; exact hpB)) hpy]
  by_cases hpC : p ∈ SC
  · rw [(b2 p hpC).2]
    by_cases hpw : p = C⁻¹ o
    · subst hpw
      rw [permApplyInv, (b1 _ hA1).1, (c1 _ hA1).2, permApplyInv,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxo.symm hyo.symm]
    · have h1 := hC4 p hpC hpw
      rw [(a2 _ h1).2, (b2 _ h1).1, permInvApply, (a2 _ hpC).1,
        Equiv.swap_apply_of_ne_of_ne hpo hpw,
        Equiv.swap_apply_of_ne_of_ne (fun h => hAC _ hx (by rw [← h]; exact hpC))
          (fun h => hBC _ hy (by rw [← h]; exact hpC))]
  · rw [(hB2 p hpB hpo).2, (hC2 p hpC hpo).1, (hA2 p hpA hpo).2, (hB2 p hpB hpo).1,
      (hC2 p hpC hpo).2, (hA2 p hpA hpo).1,
      Equiv.swap_apply_of_ne_of_ne hpo (fun h => hpC (h ▸ hC1)),
      Equiv.swap_apply_of_ne_of_ne (fun h => hpA (by rw [h]; exact hx))
        (fun h => hpB (by rw [h]; exact hy))]

/-- Two-walker amplitudes: antisymmetric in the walkers and blind to the contents under them. -/
structure IsPair {V W : Type*} [DecidableEq V] [NormedAddCommGroup W] (A : PermAct V W)
    (f : V → V → W) : Prop where
  anti : ∀ x y, f y x = -f x y
  blind : ∀ x y, A.act (Equiv.swap x y) (f x y) = f x y

section Exchange

variable {V : Type*} [DecidableEq V] {W : Type*} [NormedAddCommGroup W] {A : PermAct V W}
variable {f : V → V → W}

/-- Moving the second walker costs the same as moving the first one with exchanged roles. -/
lemma IsPair.second (hf : IsPair A f) (σ : Equiv.Perm V) (x y y' : V) :
    ‖A.act σ (f x y') - f x y‖ = ‖A.act σ (f y' x) - f y x‖ := by
  rw [hf.anti y' x, hf.anti y x, A.act_neg, ← norm_neg]
  congr 1; abel

/-- The exchange route bounds the symmetric combination of `f x y` and its transposed copy. -/
lemma IsPair.exchange (hf : IsPair A f) (P Q R : Equiv.Perm V) (x y z o w : V)
    (hox : o ≠ x) (hoy : o ≠ y) (hwx : w ≠ x) (hwy : w ≠ y)
    (h : P * R⁻¹ * Q * P⁻¹ * R * Q⁻¹ = Equiv.swap x y * Equiv.swap o w) :
    ‖f x y + A.act (Equiv.swap o w) (f x y)‖ ≤
      ‖A.act P (f o y) - f x y‖ + ‖A.act R (f o y) - f z y‖ + ‖A.act Q (f o z) - f y z‖ +
      ‖A.act P (f o z) - f x z‖ + ‖A.act R (f o x) - f z x‖ + ‖A.act Q (f o x) - f y x‖ := by
  have hcomm : Equiv.swap x y * Equiv.swap o w = Equiv.swap o w * Equiv.swap y x := by
    rw [Equiv.swap_comm y x]
    refine Equiv.Perm.Disjoint.commute fun v => ?_
    by_cases h1 : v = o
    · subst h1; exact Or.inl (Equiv.swap_apply_of_ne_of_ne hox hoy)
    by_cases h2 : v = w
    · subst h2; exact Or.inl (Equiv.swap_apply_of_ne_of_ne hwx hwy)
    exact Or.inr (Equiv.swap_apply_of_ne_of_ne h1 h2)
  have hend : ‖f x y + A.act (Equiv.swap o w) (f x y)‖ =
      ‖A.act (P * R⁻¹ * Q * P⁻¹ * R * Q⁻¹) (f y x) - f x y‖ := by
    rw [h, hcomm, A.act_mul, hf.blind, hf.anti x y, A.act_neg, ← norm_neg]
    congr 1; abel
  rw [hend]
  have t1 := A.tele (P * R⁻¹ * Q * P⁻¹ * R) Q⁻¹ (f x y) (f o x) (f y x)
  have t2 := A.tele (P * R⁻¹ * Q * P⁻¹) R (f x y) (f z x) (f o x)
  have t3 := A.tele (P * R⁻¹ * Q) P⁻¹ (f x y) (f z o) (f z x)
  have t4 := A.tele (P * R⁻¹) Q (f x y) (f z y) (f z o)
  have t5 := A.tele P R⁻¹ (f x y) (f o y) (f z y)
  rw [A.norm_inv_sub] at t1 t3 t5
  rw [hf.second P z x o] at t3
  rw [hf.second Q z y o] at t4
  linarith

end Exchange

end HubbardCoexistence.Phys.Exclusion
