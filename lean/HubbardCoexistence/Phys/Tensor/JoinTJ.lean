-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Tensor.Join
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projected configurations on a lattice made of two regions, and singlet expectations
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Tensor

open scoped BigOperators InnerProductSpace

section JoinT

variable {V V₁ V₂ : Type*} (e : V₁ ⊕ V₂ ≃ V)

/-- Projected configuration with prescribed restrictions to the two regions. -/
def joinT (η₁ : TJConf V₁) (η₂ : TJConf V₂) : TJConf V := fun x => Sum.elim η₁ η₂ (e.symm x)

@[simp] lemma joinT_inl (η₁ : TJConf V₁) (η₂ : TJConf V₂) (a : V₁) :
    joinT e η₁ η₂ (e (Sum.inl a)) = η₁ a := by simp [joinT]

@[simp] lemma joinT_inr (η₁ : TJConf V₁) (η₂ : TJConf V₂) (b : V₂) :
    joinT e η₁ η₂ (e (Sum.inr b)) = η₂ b := by simp [joinT]

lemma funext_split {η η' : TJConf V} (hl : ∀ a, η (e (Sum.inl a)) = η' (e (Sum.inl a)))
    (hr : ∀ b, η (e (Sum.inr b)) = η' (e (Sum.inr b))) : η = η' := by
  funext x
  obtain ⟨x, rfl⟩ := e.surjective x
  rcases x with a | b
  · exact hl a
  · exact hr b

@[simp] lemma joinT_inj {η₁ η₁' : TJConf V₁} {η₂ η₂' : TJConf V₂} :
    joinT e η₁ η₂ = joinT e η₁' η₂' ↔ η₁ = η₁' ∧ η₂ = η₂' := by
  constructor
  · intro h
    constructor
    · funext a; rw [← joinT_inl e η₁ η₂, h, joinT_inl]
    · funext b; rw [← joinT_inr e η₁ η₂, h, joinT_inr]
  · rintro ⟨rfl, rfl⟩; rfl

lemma exists_joinT (η : TJConf V) : ∃ η₁ η₂, joinT e η₁ η₂ = η :=
  ⟨fun a => η (e (Sum.inl a)), fun b => η (e (Sum.inr b)), funext_split e (by simp) (by simp)⟩

lemma holes_joinT [Fintype V] [Fintype V₁] [Fintype V₂] (η₁ : TJConf V₁) (η₂ : TJConf V₂) :
    holes (joinT e η₁ η₂) = joinS e (holes η₁) (holes η₂) := by
  refine ext_split e ?_ ?_ <;> simp [holes]

variable [DecidableEq V]

lemma swapAt_left_arg {W : Type*} [DecidableEq W] (η : TJConf W) (x y : W) :
    swapAt x y η x = η y := by simp [swapAt]

lemma swapAt_right_arg {W : Type*} [DecidableEq W] (η : TJConf W) (x y : W) :
    swapAt x y η y = η x := by simp [swapAt]

lemma swapAt_other {W : Type*} [DecidableEq W] (η : TJConf W) {x y z : W} (hx : z ≠ x)
    (hy : z ≠ y) : swapAt x y η z = η z := by
  simp [swapAt, Equiv.swap_apply_of_ne_of_ne hx hy]

variable [DecidableEq V₁] [DecidableEq V₂]

omit [DecidableEq V₂] in
lemma swapAt_left (x y : V₁) (η₁ : TJConf V₁) (η₂ : TJConf V₂) :
    swapAt (e (Sum.inl x)) (e (Sum.inl y)) (joinT e η₁ η₂) = joinT e (swapAt x y η₁) η₂ := by
  refine funext_split e (fun a => ?_) fun b => ?_
  · have : Equiv.swap (e (Sum.inl x)) (e (Sum.inl y)) (e (Sum.inl a)) =
        e (Sum.inl (Equiv.swap x y a)) :=
      (e.injective.comp Sum.inl_injective).swap_apply x y a
    simp [swapAt, this]
  · rw [swapAt_other _ (by simp) (by simp)]
    simp

omit [DecidableEq V₁] in
lemma swapAt_right (x y : V₂) (η₁ : TJConf V₁) (η₂ : TJConf V₂) :
    swapAt (e (Sum.inr x)) (e (Sum.inr y)) (joinT e η₁ η₂) = joinT e η₁ (swapAt x y η₂) := by
  refine funext_split e (fun a => ?_) fun b => ?_
  · rw [swapAt_other _ (by simp) (by simp)]
    simp
  · have : Equiv.swap (e (Sum.inr x)) (e (Sum.inr y)) (e (Sum.inr b)) =
        e (Sum.inr (Equiv.swap x y b)) :=
      (e.injective.comp Sum.inr_injective).swap_apply x y b
    simp [swapAt, this]

variable [Fintype V] [Fintype V₁] [Fintype V₂]

omit [DecidableEq V₂] in
lemma holeSign_left (s₁ : SignRule V₁) (s₂ : SignRule V₂) (x y : V₁) (η₁ : TJConf V₁)
    (η₂ : TJConf V₂) :
    holeSign (glue e s₁ s₂) (e (Sum.inl x)) (e (Sum.inl y)) (joinT e η₁ η₂) =
      holeSign s₁ x y η₁ := by
  simp [holeSign, holes_joinT, erase_left, prod_joinS]

omit [DecidableEq V₁] in
lemma holeSign_right (s₁ : SignRule V₁) (s₂ : SignRule V₂) (x y : V₂) (η₁ : TJConf V₁)
    (η₂ : TJConf V₂) :
    holeSign (glue e s₁ s₂) (e (Sum.inr x)) (e (Sum.inr y)) (joinT e η₁ η₂) =
      holeSign s₂ x y η₂ := by
  simp [holeSign, holes_joinT, erase_right, prod_joinS]

omit [Fintype V] [Fintype V₂] [DecidableEq V₂] in
/-- A vacancy that leaves the first region changes the number of vacancies there. -/
lemma card_holes_lr {a : V₁} {b : V₂} {η₁ η₁' : TJConf V₁} {η₂ η₂' : TJConf V₂}
    (ha : η₁ a = none) (hb : η₂ b ≠ none)
    (h : joinT e η₁' η₂' = swapAt (e (Sum.inl a)) (e (Sum.inr b)) (joinT e η₁ η₂)) :
    (holes η₁').card ≠ (holes η₁).card := by
  have h1 : holes η₁' = (holes η₁).erase a := by
    ext z
    have hz : η₁' z = swapAt (e (Sum.inl a)) (e (Sum.inr b)) (joinT e η₁ η₂) (e (Sum.inl z)) := by
      rw [← h, joinT_inl]
    by_cases hza : z = a
    · subst hza
      rw [swapAt_left_arg, joinT_inr] at hz
      simp [holes, hz, hb]
    · rw [swapAt_other _ (by simpa using hza) (by simp), joinT_inl] at hz
      simp [holes, hz, hza]
  have ha' : a ∈ holes η₁ := by simp [holes, ha]
  rw [h1, Finset.card_erase_of_mem ha']
  have := Finset.card_pos.mpr ⟨a, ha'⟩
  omega

omit [Fintype V] [Fintype V₁] [DecidableEq V₁] in
lemma card_holes_rl {a : V₁} {b : V₂} {η₁ η₁' : TJConf V₁} {η₂ η₂' : TJConf V₂}
    (hb : η₂ b = none) (ha : η₁ a ≠ none)
    (h : joinT e η₁' η₂' = swapAt (e (Sum.inr b)) (e (Sum.inl a)) (joinT e η₁ η₂)) :
    (holes η₂').card ≠ (holes η₂).card := by
  have h1 : holes η₂' = (holes η₂).erase b := by
    ext z
    have hz : η₂' z = swapAt (e (Sum.inr b)) (e (Sum.inl a)) (joinT e η₁ η₂) (e (Sum.inr z)) := by
      rw [← h, joinT_inr]
    by_cases hzb : z = b
    · subst hzb
      rw [swapAt_left_arg, joinT_inl] at hz
      simp [holes, hz, ha]
    · rw [swapAt_other _ (by simpa using hzb) (by simp), joinT_inr] at hz
      simp [holes, hz, hzb]
  have hb' : b ∈ holes η₂ := by simp [holes, hb]
  rw [h1, Finset.card_erase_of_mem hb']
  have := Finset.card_pos.mpr ⟨b, hb'⟩
  omega

variable {G : SimpleGraph V} [DecidableRel G.Adj] {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
  {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
  (h₁ : ∀ x y, G.Adj (e (Sum.inl x)) (e (Sum.inl y)) ↔ G₁.Adj x y)
  (h₂ : ∀ x y, G.Adj (e (Sum.inr x)) (e (Sum.inr y)) ↔ G₂.Adj x y)

include h₁ h₂

/-- The projected hopping on configurations with fixed vacancy number in each region. -/
theorem tjHopMat_joinT (s₁ : SignRule V₁) (s₂ : SignRule V₂) {η₁' η₁ : TJConf V₁}
    {η₂' η₂ : TJConf V₂} (hc₁ : (holes η₁').card = (holes η₁).card)
    (hc₂ : (holes η₂').card = (holes η₂).card) :
    tjHopMat (glue e s₁ s₂) G (joinT e η₁' η₂') (joinT e η₁ η₂) =
      prodMat (tjHopMat s₁ G₁) (tjHopMat s₂ G₂) η₁' η₂' η₁ η₂ := by
  unfold tjHopMat prodMat
  rw [sum_split₂ e]
  · simp only [joinT_inl, joinT_inr, swapAt_left, swapAt_right, joinT_inj, holeSign_left,
      holeSign_right, h₁, h₂]
    by_cases ha : η₁' = η₁ <;> by_cases hb : η₂' = η₂
    · simp [ha, hb]; ring
    all_goals simp [ha, hb]
  · intro a b
    refine ite_eq_right ?_
    rintro ⟨-, ha, hb, h⟩
    rw [joinT_inl] at ha
    rw [joinT_inr] at hb
    exact card_holes_lr e ha hb h hc₁
  · intro a b
    refine ite_eq_right ?_
    rintro ⟨-, hb, ha, h⟩
    rw [joinT_inl] at ha
    rw [joinT_inr] at hb
    exact card_holes_rl e hb ha h hc₂

/-- The exchange without bonds across. -/
theorem exchangeMat_joinT (hc : ∀ x y, ¬G.Adj (e (Sum.inl x)) (e (Sum.inr y)))
    (η₁' η₁ : TJConf V₁) (η₂' η₂ : TJConf V₂) :
    exchangeMat G (joinT e η₁' η₂') (joinT e η₁ η₂) =
      prodMat (exchangeMat G₁) (exchangeMat G₂) η₁' η₂' η₁ η₂ := by
  unfold exchangeMat prodMat
  rw [sum_split₂ e]
  · simp only [singletMat, joinT_inl, joinT_inr, swapAt_left, swapAt_right, joinT_inj, h₁, h₂]
    by_cases ha : η₁' = η₁ <;> by_cases hb : η₂' = η₂
    · simp [ha, hb]; ring
    all_goals simp [ha, hb]
  · intro a b
    simp [hc]
  · intro a b
    have : ¬G.Adj (e (Sum.inr b)) (e (Sum.inl a)) := fun h => hc _ _ h.symm
    simp [this]

end JoinT

/-! ### Singlet expectations -/

section Singlet

lemma qf_sum_mat {κ α : Type*} [Fintype κ] (I : Finset α) (A : α → κ → κ → ℝ) (ψ : κ → ℝ) :
    qf (fun s t => ∑ i ∈ I, A i s t) ψ = ∑ i ∈ I, qf (A i) ψ := by
  unfold qf
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma swapAt_swapAt (x y : V) (η : TJConf V) : swapAt x y (swapAt x y η) = η := by
  funext z; simp [swapAt]

/-- The singlet expectation is a quarter of the sum of the squared exchange differences. -/
lemma qf_singletMat (x y : V) (ψ : TJConf V → ℝ) :
    qf (singletMat x y) ψ =
      ∑ η, if η x ≠ none ∧ η y ≠ none then (ψ η - ψ (swapAt x y η)) ^ 2 / 4 else 0 := by
  have h1 : qf (singletMat x y) ψ =
      ∑ η, if η x ≠ none ∧ η y ≠ none then (ψ η ^ 2 - ψ η * ψ (swapAt x y η)) / 2 else 0 := by
    unfold qf
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases h : η x ≠ none ∧ η y ≠ none
    · have : ∀ η' : TJConf V, singletMat x y η' η * ⟪ψ η', ψ η⟫_ℝ =
          (if η' = η then ψ η * ψ η' / 2 else 0) -
            (if η' = swapAt x y η then ψ η * ψ η' / 2 else 0) := by
        intro η'
        rw [singletMat, ite_eq_left h]
        simp only [RCLike.inner_apply, conj_trivial]
        split_ifs <;> ring
      rw [ite_eq_left h, Finset.sum_congr rfl fun η' _ => this η', Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      ring
    · simp [singletMat, h]
  have h2 : ∑ η : TJConf V, (if η x ≠ none ∧ η y ≠ none then ψ η ^ 2 else 0) =
      ∑ η : TJConf V, if η x ≠ none ∧ η y ≠ none then ψ (swapAt x y η) ^ 2 else 0 := by
    refine (Equiv.sum_comp (Function.Involutive.toPerm (swapAt x y) (swapAt_swapAt x y))
      fun η : TJConf V => if η x ≠ none ∧ η y ≠ none then ψ η ^ 2 else 0).symm.trans ?_
    refine Finset.sum_congr rfl fun η _ => ?_
    change (if swapAt x y η x ≠ none ∧ swapAt x y η y ≠ none then ψ (swapAt x y η) ^ 2 else 0) = _
    rw [swapAt_left_arg, swapAt_right_arg]
    exact if_congr and_comm rfl rfl
  have h3 : ∑ η : TJConf V, (if η x ≠ none ∧ η y ≠ none then
      (ψ η - ψ (swapAt x y η)) ^ 2 / 4 else 0) =
      ∑ η : TJConf V, (if η x ≠ none ∧ η y ≠ none then
        (ψ η ^ 2 - ψ η * ψ (swapAt x y η)) / 2 else 0) +
      (∑ η : TJConf V, (if η x ≠ none ∧ η y ≠ none then ψ (swapAt x y η) ^ 2 else 0) -
        ∑ η : TJConf V, if η x ≠ none ∧ η y ≠ none then ψ η ^ 2 else 0) / 4 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η _ => ?_
    split_ifs <;> ring
  rw [h1, h3, h2]
  ring

lemma qf_singletMat_nonneg (x y : V) (ψ : TJConf V → ℝ) : 0 ≤ qf (singletMat x y) ψ := by
  rw [qf_singletMat]
  refine Finset.sum_nonneg fun η _ => ?_
  split_ifs
  · positivity
  · exact le_rfl

lemma qf_singletMat_le (x y : V) (ψ : TJConf V → ℝ) : qf (singletMat x y) ψ ≤ nsq ψ := by
  have h2 : ∑ η : TJConf V, ψ (swapAt x y η) ^ 2 = ∑ η : TJConf V, ψ η ^ 2 :=
    Equiv.sum_comp (Function.Involutive.toPerm (swapAt x y) (swapAt_swapAt x y)) fun η => ψ η ^ 2
  have h3 : nsq ψ = ∑ η : TJConf V, (ψ η ^ 2 + ψ (swapAt x y η) ^ 2) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, h2]
    simp [nsq]
  rw [qf_singletMat, h3]
  refine Finset.sum_le_sum fun η _ => ?_
  split_ifs
  · nlinarith [sq_nonneg (ψ η + ψ (swapAt x y η))]
  · positivity

end Singlet

end HubbardCoexistence.Phys.Tensor
