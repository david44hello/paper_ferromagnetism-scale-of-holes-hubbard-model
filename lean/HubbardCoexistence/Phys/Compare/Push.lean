-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Bot
import Mathlib

/-! # Pushforward of vectors along maps of configurations, with a register -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Compare

open scoped BigOperators InnerProductSpace

section General

variable {κ κ' : Type*} [Fintype κ] [Fintype κ']
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma qf_sum_mat {β : Type*} [Fintype β] (A : β → κ → κ → ℝ) (ψ : κ → H) :
    qf (fun s t => ∑ b, A b s t) ψ = ∑ b, qf (A b) ψ := by
  unfold qf
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, t]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

lemma qf_neg_mat (A : κ → κ → ℝ) (ψ : κ → H) : qf (fun s t => -A s t) ψ = -qf A ψ := by
  unfold qf
  simp_rw [neg_mul, Finset.sum_neg_distrib]

omit [Fintype κ'] in
lemma qf_congr_supp {A B : κ → κ → ℝ} {P : κ → Prop} {ψ : κ → H} (hψ : SuppOn P ψ)
    (h : ∀ s t, P s → P t → A s t = B s t) : qf A ψ = qf B ψ := by
  unfold qf
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  by_cases hs : P s
  · by_cases ht : P t
    · rw [h s t hs ht]
    · simp [hψ t ht]
  · simp [hψ s hs]

omit [InnerProductSpace ℝ H] in
lemma sum_weight_congr {P : κ → Prop} {ψ : κ → H} (hψ : SuppOn P ψ) {w w' : κ → ℝ}
    (h : ∀ s, P s → w s = w' s) : ∑ s, w s * ‖ψ s‖ ^ 2 = ∑ s, w' s * ‖ψ s‖ ^ 2 := by
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : P s
  · rw [h s hs]
  · simp [hψ s hs]

/-- Push a vector forward along a map of configurations. -/
def push [DecidableEq κ'] (π : κ → κ') (v : κ → H) : κ' → H := fun η => ∑ c, if π c = η then v c else 0

variable [DecidableEq κ']

lemma sum_push (F : κ' → H →ₗ[ℝ] ℝ) (π : κ → κ') (v : κ → H) :
    ∑ η, F η (push π v η) = ∑ c, F (π c) (v c) := by
  unfold push
  simp_rw [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (π c)]
  · simp
  · intro η _ hη; simp [Ne.symm hη]
  · simp

lemma qf_push (A : κ' → κ' → ℝ) (π : κ → κ') (v : κ → H) :
    qf A (push π v) = qf (fun s t => A (π s) (π t)) v := by
  have h1 : ∀ a : H, ∀ η', ∑ η, A η' η * ⟪a, push π v η⟫_ℝ = ∑ t, A η' (π t) * ⟪a, v t⟫_ℝ := by
    intro a η'
    simpa using sum_push (fun η => A η' η • (innerSL ℝ a).toLinearMap) π v
  have h2 : ∀ t, ∑ η', A η' (π t) * ⟪push π v η', v t⟫_ℝ = ∑ s, A (π s) (π t) * ⟪v s, v t⟫_ℝ := by
    intro t
    have := sum_push (fun η' => A η' (π t) • (innerSL ℝ (v t)).toLinearMap) π v
    simpa [real_inner_comm] using this
  unfold qf
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [h2]
  rw [Finset.sum_comm]

lemma sum_push_sq (w : κ' → ℝ) (π : κ → κ') (v : κ → H)
    (h : ∀ s t, s ≠ t → π s = π t → ⟪v s, v t⟫_ℝ = 0) :
    ∑ η, w η * ‖push π v η‖ ^ 2 = ∑ s, w (π s) * ‖v s‖ ^ 2 := by
  rw [← qf_diag w (push π v), qf_push]
  unfold qf
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ ht
    by_cases hπ : π s = π t
    · simp [h s t (Ne.symm ht) hπ]
    · simp [hπ]
  · simp

lemma nsq_push (π : κ → κ') (v : κ → H)
    (h : ∀ s t, s ≠ t → π s = π t → ⟪v s, v t⟫_ℝ = 0) : nsq (push π v) = nsq v := by
  simpa [nsq] using sum_push_sq (fun _ => 1) π v h

omit [Fintype κ'] [InnerProductSpace ℝ H] in
lemma suppOn_push {π : κ → κ'} {v : κ → H} {P : κ' → Prop} (h : ∀ c, v c ≠ 0 → P (π c)) :
    SuppOn P (push π v) := by
  intro η hη
  unfold push
  refine Finset.sum_eq_zero fun c _ => ?_
  split_ifs with hc
  · by_contra hv
    exact hη (hc ▸ h c hv)
  · rfl

/-- A form that conserves `k` is bounded below by the bottoms of the sectors. -/
lemma sum_bot_le_qf (A : κ → κ → ℝ) (k : κ → ℕ) (hA : ∀ s t, k s ≠ k t → A s t = 0) (ψ : κ → H) :
    ∑ s, bot A (fun t => k t = k s) * ‖ψ s‖ ^ 2 ≤ qf A ψ := by
  classical
  let I : Finset ℕ := Finset.univ.image k
  let ψm : ℕ → κ → H := fun m s => if k s = m then ψ s else 0
  have hI : ∀ s, k s ∈ I := fun s => Finset.mem_image_of_mem k (Finset.mem_univ s)
  have h1 : qf A ψ = ∑ m ∈ I, qf A (ψm m) := by
    unfold qf
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => I) (by simp)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => I) (by simp)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single (k s)]
    · by_cases hst : k t = k s
      · simp [ψm, hst]
      · rw [hA s t (Ne.symm hst)]; simp
    · intro m _ hm; simp [ψm, Ne.symm hm]
    · intro h; exact absurd (hI s) h
  have h2 : ∑ s, bot A (fun t => k t = k s) * ‖ψ s‖ ^ 2 =
      ∑ m ∈ I, bot A (fun t => k t = m) * nsq (ψm m) := by
    unfold nsq
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => I) (by simp)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (k s)]
    · simp [ψm]
    · intro m _ hm; simp [ψm, Ne.symm hm]
    · intro h; exact absurd (hI s) h
  rw [h1, h2]
  refine Finset.sum_le_sum fun m _ => bot_mul_nsq_le A _ fun s hs => ?_
  simp [ψm, hs]

omit [Fintype κ'] [DecidableEq κ'] in
/-- Schur test for a sum of signed partial injections. -/
lemma abs_qf_family_le {β : Type*} [Fintype β] (p : β → κ → κ → Prop)
    [∀ b s t, Decidable (p b s t)] (a : β → κ → ℝ) (ha : ∀ b s, |a b s| ≤ 1)
    (F F' : β → κ → κ) (q q' : β → κ → Prop) [∀ b s, Decidable (q b s)] [∀ b s, Decidable (q' b s)]
    (h1 : ∀ b s t, p b s t → s = F b t ∧ q b t) (h2 : ∀ b s t, p b s t → t = F' b s ∧ q' b s)
    (w : κ → ℝ) (hw : ∀ s, ((Finset.univ.filter fun b => q b s).card : ℝ) ≤ w s)
    (hw' : ∀ s, ((Finset.univ.filter fun b => q' b s).card : ℝ) ≤ w s) (ψ : κ → H) :
    |qf (fun s t => ∑ b, if p b s t then a b t else 0) ψ| ≤ ∑ s, w s * ‖ψ s‖ ^ 2 := by
  classical
  have hterm : ∀ b s t, |if p b s t then a b t else 0| ≤ if p b s t then 1 else 0 := by
    intro b s t; split_ifs
    · exact ha b t
    · simp
  refine abs_qf_le_of_row_sum _ w ψ (fun s => ?_) fun t => ?_
  · calc ∑ t, |∑ b, if p b s t then a b t else 0|
        ≤ ∑ t, ∑ b, (if p b s t then (1 : ℝ) else 0) := Finset.sum_le_sum fun t _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hterm b s t)
      _ = ∑ b, ∑ t, (if p b s t then (1 : ℝ) else 0) := Finset.sum_comm
      _ ≤ ∑ b, (if q' b s then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun b _ => ?_
          calc ∑ t, (if p b s t then (1 : ℝ) else 0)
              ≤ ∑ t, (if t = F' b s then (if q' b s then (1 : ℝ) else 0) else 0) := by
                refine Finset.sum_le_sum fun t _ => ?_
                by_cases hp : p b s t
                · obtain ⟨e, hq⟩ := h2 b s t hp
                  rw [ite_eq_left hp, ite_eq_left e, ite_eq_left hq]
                · rw [ite_eq_right hp]; split_ifs <;> norm_num
            _ = _ := by simp
      _ = ((Finset.univ.filter fun b => q' b s).card : ℝ) := by simp
      _ ≤ w s := hw' s
  · calc ∑ s, |∑ b, if p b s t then a b t else 0|
        ≤ ∑ s, ∑ b, (if p b s t then (1 : ℝ) else 0) := Finset.sum_le_sum fun s _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hterm b s t)
      _ = ∑ b, ∑ s, (if p b s t then (1 : ℝ) else 0) := Finset.sum_comm
      _ ≤ ∑ b, (if q b t then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun b _ => ?_
          calc ∑ s, (if p b s t then (1 : ℝ) else 0)
              ≤ ∑ s, (if s = F b t then (if q b t then (1 : ℝ) else 0) else 0) := by
                refine Finset.sum_le_sum fun s _ => ?_
                by_cases hp : p b s t
                · obtain ⟨e, hq⟩ := h1 b s t hp
                  rw [ite_eq_left hp, ite_eq_left e, ite_eq_left hq]
                · rw [ite_eq_right hp]; split_ifs <;> norm_num
            _ = _ := by simp
      _ = ((Finset.univ.filter fun b => q b t).card : ℝ) := by simp
      _ ≤ w t := hw t

end General

/-! ### Registers -/

section Register

variable {κ κ' ρ : Type*} [Fintype κ] [Fintype κ'] [DecidableEq κ'] [Fintype ρ] [DecidableEq ρ]

/-- The vector `f c * ψ c` stored in the register slot `reg c`. -/
def regVec (reg : κ → ρ) (f ψ : κ → ℝ) (c : κ) : EuclideanSpace ℝ ρ :=
  EuclideanSpace.single (reg c) (f c * ψ c)

omit [Fintype κ] in
lemma inner_regVec (reg : κ → ρ) (f ψ : κ → ℝ) (s t : κ) :
    ⟪regVec reg f ψ s, regVec reg f ψ t⟫_ℝ =
      if reg s = reg t then f s * f t * (ψ s * ψ t) else 0 := by
  unfold regVec
  rw [EuclideanSpace.inner_single_left]
  by_cases h : reg s = reg t
  · simp [h]; ring
  · simp [h]

omit [Fintype κ] in
lemma norm_regVec_sq (reg : κ → ρ) (f ψ : κ → ℝ) (s : κ) :
    ‖regVec reg f ψ s‖ ^ 2 = (f s * ψ s) ^ 2 := by
  unfold regVec
  simp [mul_pow]

lemma qf_push_reg (A : κ' → κ' → ℝ) (π : κ → κ') (reg : κ → ρ) (f ψ : κ → ℝ) :
    qf A (push π (regVec reg f ψ)) =
      qf (fun s t => if reg s = reg t then f s * f t * A (π s) (π t) else 0) ψ := by
  rw [qf_push]
  unfold qf
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [inner_regVec]
  by_cases h : reg s = reg t
  · simp only [h, ite_true, RCLike.inner_apply, conj_trivial]; ring
  · simp [h]

/-- For a nonnegative form, register values in `T` may be dropped. -/
lemma qf_push_reg_ge (A : κ' → κ' → ℝ) (hA : ∀ χ : κ' → EuclideanSpace ℝ ρ, 0 ≤ qf A χ)
    (π : κ → κ') (reg : κ → ρ) (f ψ : κ → ℝ) (T : ρ → Prop) [DecidablePred T] :
    qf (fun s t => if reg s = reg t ∧ ¬T (reg t) then f s * f t * A (π s) (π t) else 0) ψ ≤
      qf A (push π (regVec reg f ψ)) := by
  have h := hA (push π (regVec reg (fun c => if T (reg c) then f c else 0) ψ))
  rw [qf_push_reg] at h ⊢
  have hsplit : qf (fun s t => if reg s = reg t then f s * f t * A (π s) (π t) else 0) ψ =
      qf (fun s t => if reg s = reg t ∧ ¬T (reg t) then f s * f t * A (π s) (π t) else 0) ψ +
      qf (fun s t => if reg s = reg t then
        (if T (reg s) then f s else 0) * (if T (reg t) then f t else 0) * A (π s) (π t) else 0) ψ := by
    rw [← qf_add_mat]
    congr 1
    funext s t
    by_cases h1 : reg s = reg t
    · by_cases h2 : T (reg t) <;> simp [h1, h2]
    · simp [h1]
  linarith

end Register

end HubbardCoexistence.Phys.Compare
