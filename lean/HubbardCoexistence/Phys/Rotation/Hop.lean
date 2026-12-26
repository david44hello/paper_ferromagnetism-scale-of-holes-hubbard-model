-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Rotation.Partial
public import Mathlib.Basic.Sign.Defs
import Mathlib.Tactic

/-!
# One hop of one electron on tagged configurations

A bond `b = (x, y, σ)` moves an electron of spin `σ` from `y` to `x`. The hop is split by its type
`ε`: it raises (`1`), lowers (`-1`) or keeps (`0`) the number of defects.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Rot

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

variable {V : Type*} [DecidableEq V]

/-- Target, source and spin of a hop. -/
abbrev Bond (V : Type*) : Type _ := V × V × Fin 2

/-- The reversed hop. -/
def Bond.rev (b : Bond V) : Bond V := (b.2.1, b.1, b.2.2)

omit [DecidableEq V] in
lemma Bond.rev_rev (b : Bond V) : b.rev.rev = b := rfl

/-- Domain of the hop `b` of type `ε`. -/
def HopCond (ε : SignType) (b : Bond V) (c : TagConf V) : Prop :=
  (b.2.1, b.2.2) ∈ c.2 ∧ (b.1, b.2.2) ∉ c.2 ∧ b.2.1 ∉ c.1 ∧
    ((ε = 1 ∧ (b.1, 1 - b.2.2) ∈ c.2 ∧ (b.2.1, 1 - b.2.2) ∉ c.2 ∧ b.1 ∉ c.1) ∨
     (ε = -1 ∧ (b.1, 1 - b.2.2) ∉ c.2 ∧ (b.2.1, 1 - b.2.2) ∈ c.2 ∧ b.1 ∉ c.1) ∨
     (ε = 0 ∧ (b.1, 1 - b.2.2) ∈ c.2 ∧ (b.2.1, 1 - b.2.2) ∈ c.2 ∧ b.1 ∉ c.1) ∨
     (ε = 0 ∧ (b.1, 1 - b.2.2) ∉ c.2 ∧ (b.2.1, 1 - b.2.2) ∉ c.2))

instance (ε : SignType) (b : Bond V) : DecidablePred (HopCond ε b) := fun c => by
  unfold HopCond; infer_instance

/-- New marks after the hop. -/
def markMove (x y : V) (Y : Finset V) : Finset V := if x ∈ Y then insert y (Y.erase x) else Y

/-- The configuration after the hop. -/
def hopMap (b : Bond V) (c : TagConf V) : TagConf V :=
  (markMove b.1 b.2.1 c.1, hopTo (b.1, b.2.2) (b.2.1, b.2.2) c.2)

/-- Amplitude of the hop. -/
def amp (s : SignRule (V × Fin 2)) (b : Bond V) (c : TagConf V) : ℝ :=
  hopAmp s (b.1, b.2.2) (b.2.1, b.2.2) c.2

lemma mem_hopTo {ι : Type*} [DecidableEq ι] (a b p : ι) (S : Finset ι) :
    p ∈ hopTo a b S ↔ p = a ∨ (p ≠ b ∧ p ∈ S) := by
  simp [hopTo]

lemma mem_markMove (x y z : V) (Y : Finset V) :
    z ∈ markMove x y Y ↔ (x ∈ Y ∧ (z = y ∨ (z ≠ x ∧ z ∈ Y))) ∨ (x ∉ Y ∧ z ∈ Y) := by
  unfold markMove
  by_cases h : x ∈ Y <;> simp [h]

omit [DecidableEq V] in
lemma HopCond.ne {ε : SignType} {b : Bond V} {c : TagConf V} (h : HopCond ε b c) : b.1 ≠ b.2.1 := by
  intro e
  have h1 := h.1
  have h2 := h.2.1
  rw [e] at h2
  exact h2 h1

lemma spin_ne (σ : Fin 2) : 1 - σ ≠ σ := by fin_cases σ <;> decide

/-! ### Signs -/

section Signs

variable {ι : Type*} [DecidableEq ι] (s : SignRule ι)

lemma hopAmp_sq (a b : ι) (S : Finset ι) : hopAmp s a b S * hopAmp s a b S = 1 := by
  unfold hopAmp
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k _ => ?_
  linear_combination (s.sgn k b * s.sgn k b) * s.sq_one k a + s.sq_one k b

lemma hopAmp_rev {a b : ι} {S : Finset ι} (ha : a ∉ S) :
    hopAmp s b a (hopTo a b S) = hopAmp s a b S := by
  unfold hopAmp hopTo
  rw [Finset.erase_insert (fun h => ha (Finset.mem_of_mem_erase h))]
  exact Finset.prod_congr rfl fun k _ => mul_comm _ _

lemma hopTo_rev {a b : ι} {S : Finset ι} (ha : a ∉ S) (hb : b ∈ S) :
    hopTo b a (hopTo a b S) = S := by
  unfold hopTo
  rw [Finset.erase_insert (fun h => ha (Finset.mem_of_mem_erase h)), Finset.insert_erase hb]

/-- Two hops on four different orbitals commute, signs included. -/
lemma hopAmp_comm {a b a' b' : ι} {S : Finset ι} (ha : a ∉ S) (hb : b ∈ S) (ha' : a' ∉ S)
    (hb' : b' ∈ S) (haa : a ≠ a') (hbb : b ≠ b') :
    hopAmp s a' b' (hopTo a b S) * hopAmp s a b S =
      hopAmp s a b (hopTo a' b' S) * hopAmp s a' b' S := by
  have hab : a ≠ b := fun h => ha (h ▸ hb)
  have hab' : a ≠ b' := fun h => ha (h ▸ hb')
  have ha'b : a' ≠ b := fun h => ha' (h ▸ hb)
  have ha'b' : a' ≠ b' := fun h => ha' (h ▸ hb')
  set R := (S.erase b).erase b' with hR
  have hR' : (S.erase b').erase b = R := Finset.erase_right_comm
  have haR : a ∉ R := fun h => ha (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have ha'R : a' ∉ R := fun h => ha' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hbR : b ∉ R := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
  have hb'R : b' ∉ R := fun h => (Finset.mem_erase.mp h).1 rfl
  have e1 : (hopTo a b S).erase b' = insert a R := by
    unfold hopTo; rw [Finset.erase_insert_of_ne hab']
  have e2 : (hopTo a' b' S).erase b = insert a' R := by
    unfold hopTo; rw [Finset.erase_insert_of_ne ha'b, hR']
  have e3 : S.erase b = insert b' R := by
    rw [hR, Finset.insert_erase (Finset.mem_erase.mpr ⟨hbb.symm, hb'⟩)]
  have e4 : S.erase b' = insert b R := by
    rw [← hR', Finset.insert_erase (Finset.mem_erase.mpr ⟨hbb, hb⟩)]
  unfold hopAmp
  rw [e1, e2, e3, e4, Finset.prod_insert haR, Finset.prod_insert ha'R, Finset.prod_insert hbR,
    Finset.prod_insert hb'R, s.anti a a' haa, s.anti b b' hbb, s.anti b' a hab'.symm,
    s.anti b a' ha'b.symm]
  linear_combination (s.sgn a a' * (∏ k ∈ R, s.sgn k a' * s.sgn k b') * s.sgn b b' *
    ∏ k ∈ R, s.sgn k a * s.sgn k b) * (s.sq_one b' a - s.sq_one b a')

lemma hopTo_comm {a b a' b' : ι} (S : Finset ι) (hab' : a ≠ b') (ha'b : a' ≠ b) :
    hopTo a' b' (hopTo a b S) = hopTo a b (hopTo a' b' S) := by
  ext p
  simp only [mem_hopTo]
  by_cases h1 : p = a <;> by_cases h2 : p = a' <;> by_cases h3 : p = b <;> by_cases h4 : p = b' <;>
    simp_all

end Signs

/-! ### Reversal and commutation -/

lemma hopCond_rev {ε : SignType} {b : Bond V} {c : TagConf V} (h : HopCond ε b c) :
    HopCond (-ε) b.rev (hopMap b c) := by
  have hne := h.ne
  obtain ⟨x, y, σ⟩ := b
  have hs := spin_ne σ
  simp only [HopCond, Bond.rev, hopMap, mem_hopTo, mem_markMove, Prod.mk.injEq] at h hne ⊢
  cases ε <;> simp_all <;> tauto

lemma hopMap_rev {ε : SignType} {b : Bond V} {c : TagConf V} (h : HopCond ε b c) :
    hopMap b.rev (hopMap b c) = c := by
  have hne := h.ne
  obtain ⟨x, y, σ⟩ := b
  refine Prod.ext ?_ (hopTo_rev h.2.1 h.1)
  have hy : y ∉ c.1 := h.2.2.1
  ext z
  simp only [hopMap, Bond.rev, mem_markMove] at hne ⊢
  by_cases h1 : z = x <;> by_cases h2 : z = y <;> by_cases h3 : x ∈ c.1 <;> simp_all

lemma amp_rev (s : SignRule (V × Fin 2)) {ε : SignType} {b : Bond V} {c : TagConf V}
    (h : HopCond ε b c) : amp s b.rev (hopMap b c) = amp s b c :=
  hopAmp_rev s h.2.1

/-- Two bonds touch when they share a site. -/
def Touch (b b' : Bond V) : Prop :=
  b.1 = b'.1 ∨ b.1 = b'.2.1 ∨ b.2.1 = b'.1 ∨ b.2.1 = b'.2.1

instance : DecidableRel (Touch (V := V)) := fun b b' => by unfold Touch; infer_instance

omit [DecidableEq V] in
lemma Touch.symm {b b' : Bond V} (h : Touch b b') : Touch b' b := by
  unfold Touch at *; tauto

lemma hopCond_hopMap {b b' : Bond V} (ht : ¬Touch b b') (ε : SignType) (c : TagConf V) :
    HopCond ε b (hopMap b' c) ↔ HopCond ε b c := by
  obtain ⟨x, y, σ⟩ := b
  obtain ⟨x', y', σ'⟩ := b'
  simp only [Touch, not_or] at ht
  obtain ⟨h1, h2, h3, h4⟩ := ht
  simp only [HopCond, hopMap, mem_hopTo, mem_markMove, ne_eq, Prod.mk.injEq, h1, h2, h3, h4]
  by_cases hx : x' ∈ c.1 <;> simp [hx]

lemma hopMap_comm {b b' : Bond V} (ht : ¬Touch b b') (c : TagConf V) :
    hopMap b (hopMap b' c) = hopMap b' (hopMap b c) := by
  obtain ⟨x, y, σ⟩ := b
  obtain ⟨x', y', σ'⟩ := b'
  simp only [Touch, not_or] at ht
  obtain ⟨h1, h2, h3, h4⟩ := ht
  refine Prod.ext ?_ (hopTo_comm _ ?_ ?_)
  · ext z
    simp only [hopMap, mem_markMove]
    have h1' := Ne.symm h1
    have h2' := Ne.symm h2
    have h3' := Ne.symm h3
    have h4' := Ne.symm h4
    by_cases hx : x ∈ c.1 <;> by_cases hx' : x' ∈ c.1 <;> by_cases e1 : z = x <;>
      by_cases e2 : z = y <;> by_cases e3 : z = x' <;> by_cases e4 : z = y' <;> simp_all
  · simp [Ne.symm h3]
  · simp [h2]

lemma amp_comm (s : SignRule (V × Fin 2)) {ε ε' : SignType} {b b' : Bond V} {c : TagConf V}
    (ht : ¬Touch b b') (h : HopCond ε b c) (h' : HopCond ε' b' c) :
    amp s b' (hopMap b c) * amp s b c = amp s b (hopMap b' c) * amp s b' c := by
  simp only [Touch, not_or] at ht
  exact hopAmp_comm s h.2.1 h.1 h'.2.1 h'.1 (fun e => ht.1 (Prod.mk.inj e).1)
    (fun e => ht.2.2.2 (Prod.mk.inj e).1)

/-! ### The matrices of the hops -/

variable [Fintype V]

/-- Matrix of the hop `b` of type `ε`. -/
def hopM (s : SignRule (V × Fin 2)) (ε : SignType) (b : Bond V) :
    Matrix (TagConf V) (TagConf V) ℝ := pm (HopCond ε b) (hopMap b) (amp s b)

omit [Fintype V] in
lemma hopM_apply (s : SignRule (V × Fin 2)) (ε : SignType) (b : Bond V) (c' c : TagConf V) :
    hopM s ε b c' c = if HopCond ε b c ∧ c' = hopMap b c then amp s b c else 0 := rfl

omit [Fintype V] in
lemma hopM_ne_zero {s : SignRule (V × Fin 2)} {ε : SignType} {b : Bond V} {c' c : TagConf V}
    (h : hopM s ε b c' c ≠ 0) : HopCond ε b c ∧ c' = hopMap b c := by
  by_contra hn
  exact h (by rw [hopM_apply, ite_eq_right hn])

omit [Fintype V] in
lemma hopM_transpose (s : SignRule (V × Fin 2)) (ε : SignType) (b : Bond V) :
    (hopM s ε b)ᵀ = hopM s (-ε) b.rev := by
  refine pm_transpose (fun c h => ⟨hopCond_rev h, hopMap_rev h, amp_rev s h⟩) (fun c h => ?_)
  have h1 := hopCond_rev h
  rw [neg_neg, Bond.rev_rev] at h1
  exact ⟨h1, hopMap_rev h, amp_rev s h⟩

lemma hopM_norm_le (s : SignRule (V × Fin 2)) (ε : SignType) (b : Bond V) : ‖hopM s ε b‖ ≤ 1 := by
  refine pm_norm_le (fun c d hc hd h => ?_) (fun c _ => hopAmp_sq s _ _ _)
  rw [← hopMap_rev hc, h, hopMap_rev hd]

lemma hopM_comm (s : SignRule (V × Fin 2)) (ε ε' : SignType) {b b' : Bond V} (ht : ¬Touch b b') :
    hopM s ε b * hopM s ε' b' = hopM s ε' b' * hopM s ε b := by
  have ht' : ¬Touch b' b := fun h => ht h.symm
  unfold hopM
  rw [pm_mul, pm_mul]
  refine pm_congr (fun c => ?_) (fun c _ => hopMap_comm ht c) (fun c h => ?_)
  · rw [hopCond_hopMap ht, hopCond_hopMap ht', and_comm]
  · have h2 := (hopCond_hopMap ht ε c).mp h.2
    exact (amp_comm s ht h2 h.1).symm

end HubbardCoexistence.Phys.Rot
