-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PinnedHubbard.Energy
public import HubbardCoexistence.Phys.Tensor.Join
import Mathlib

/-!
# The energy inside and outside a region as energies of the two factors

The lattice `V` is the union of two parts `W` and `X` through `e : W ⊕ X ≃ V`. With the glued sign rule the
energy inside is the Hubbard form of the first part, with the second part as a register, and conversely.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace HubbardCoexistence.Phys.Pin

open scoped BigOperators InnerProductSpace
open Tensor

variable {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype X]
  [DecidableEq X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (e : W ⊕ X ≃ V)

/-- Sites of the first part. -/
def InW (z : V) : Prop := (e.symm z).isLeft

instance : DecidablePred (InW e) := fun z => by unfold InW; infer_instance

@[simp] lemma inW_inl (w : W) : InW e (e (Sum.inl w)) := by simp [InW]

@[simp] lemma not_inW_inr (x : X) : ¬InW e (e (Sum.inr x)) := by simp [InW]

/-- Configurations are pairs. -/
lemma sum_conf (F : Conf V → ℝ) :
    ∑ S, F S = ∑ S₁ : Conf W, ∑ S₂ : Conf X, F (joinS (orb e) S₁ S₂) :=
  sum_join (fun _ _ _ _ h => (joinS_inj (orb e)).mp h) fun S hS => by
    obtain ⟨S₁, S₂, h⟩ := exists_joinS (orb e) S
    exact absurd h (hS S₁ S₂)

lemma sum_bd (F : Bd V → ℝ) : ∑ b, F b = ∑ x, ∑ y, ∑ σ, F ((x, y), σ) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]

lemma sum_bd_ll (F : Bd V → ℝ) (hF : ∀ b, ¬(InW e b.1.1 ∧ InW e b.1.2) → F b = 0) :
    ∑ b, F b = ∑ b : Bd W, F ((e (Sum.inl b.1.1), e (Sum.inl b.1.2)), b.2) := by
  rw [sum_bd, sum_bd]
  rw [sum_split₂ e]
  · have : ∑ x : X, ∑ y : X, ∑ σ, F ((e (Sum.inr x), e (Sum.inr y)), σ) = 0 :=
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun σ _ =>
        hF _ fun h => not_inW_inr e x h.1
    rw [this, add_zero]
  · intro a b
    exact Finset.sum_eq_zero fun σ _ => hF _ fun h => not_inW_inr e b h.2
  · intro a b
    exact Finset.sum_eq_zero fun σ _ => hF _ fun h => not_inW_inr e b h.1

lemma sum_bd_rr (F : Bd V → ℝ) (hF : ∀ b, InW e b.1.1 ∨ InW e b.1.2 → F b = 0) :
    ∑ b, F b = ∑ b : Bd X, F ((e (Sum.inr b.1.1), e (Sum.inr b.1.2)), b.2) := by
  rw [sum_bd, sum_bd]
  rw [sum_split₂ e]
  · have : ∑ x : W, ∑ y : W, ∑ σ, F ((e (Sum.inl x), e (Sum.inl y)), σ) = 0 :=
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun σ _ =>
        hF _ (Or.inl (inW_inl e x))
    rw [this, zero_add]
  · intro a b
    exact Finset.sum_eq_zero fun σ _ => hF _ (Or.inl (inW_inl e a))
  · intro a b
    exact Finset.sum_eq_zero fun σ _ => hF _ (Or.inr (inW_inl e a))

lemma isDefect_inl (S : Conf W) (T : Conf X) (w : W) :
    IsDefect (joinS (orb e) S T) (e (Sum.inl w)) ↔ IsDefect S w := by
  simp only [IsDefect, orb_inl, inl_mem_joinS]

lemma dp_joinS (S : Conf W) (T : Conf X) : dp (InW e) (joinS (orb e) S T) = defects S := by
  have h : (dp (InW e) (joinS (orb e) S T) : ℝ) = defects S := by
    unfold dp defects
    simp only [Finset.card_filter, Nat.cast_sum]
    rw [sum_split e]
    simp only [inW_inl, not_inW_inr, true_and, false_and, ite_false, Nat.cast_zero,
      Finset.sum_const_zero, add_zero, isDefect_inl]
  exact_mod_cast h

variable {G : SimpleGraph V} [DecidableRel G.Adj] {G₁ : SimpleGraph W} [DecidableRel G₁.Adj]
  {G₂ : SimpleGraph X} [DecidableRel G₂.Adj]
  (h₁ : ∀ x y, G.Adj (e (Sum.inl x)) (e (Sum.inl y)) ↔ G₁.Adj x y)
  (h₂ : ∀ x y, G.Adj (e (Sum.inr x)) (e (Sum.inr y)) ↔ G₂.Adj x y)
  (s₁ : SignRule (W × Fin 2)) (s₂ : SignRule (X × Fin 2)) (U : ℝ)

include h₁ in
/-- The energy inside, with the second part as a register. -/
theorem inF_eq (φ : Conf V → H) : inF (glue (orb e) s₁ s₂) G (InW e) U φ =
    ∑ T : Conf X, qf (hubMat s₁ G₁ U) fun S => φ (joinS (orb e) S T) := by
  simp_rw [qf_hubMat, Finset.sum_sub_distrib]
  unfold inF hopE
  congr 1
  · rw [sum_conf e, Finset.sum_comm]
    exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S _ => by rw [dp_joinS]
  · rw [sum_bd_ll e _ fun b hb => Finset.sum_eq_zero fun S _ => ite_eq_right fun h => hb h.1.2]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Conf X)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sum_conf e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S _ => ?_
    have hc : (EIn G (InW e) ((e (Sum.inl b.1.1), e (Sum.inl b.1.2)), b.2) ∧
        Ok ((e (Sum.inl b.1.1), e (Sum.inl b.1.2)), b.2) (joinS (orb e) S T)) ↔
        (G₁.Adj b.1.1 b.1.2 ∧ Ok b S) := by
      simp only [EIn, Ok, h₁, inW_inl, and_true, orb_inl, inl_mem_joinS]
    refine if_congr hc ?_ rfl
    simp only [amp, mv, orb_inl, hopAmp_left, hopTo_left]

include h₂ in
/-- The energy outside, with the first part as a register. -/
theorem outF_eq (φ : Conf V → H) : outF (glue (orb e) s₁ s₂) G (InW e) U φ =
    ∑ S : Conf W, qf (hubMat s₂ G₂ U) fun T => φ (joinS (orb e) S T) := by
  simp_rw [qf_hubMat, Finset.sum_sub_distrib]
  unfold outF hopE
  congr 1
  · rw [sum_conf e]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S _ => ?_
    rw [dp_joinS, defects_joinS, add_sub_cancel_left]
  · rw [sum_bd_rr e _ fun b hb => Finset.sum_eq_zero fun S _ => ite_eq_right fun h => h.1.2 hb]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Conf W)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sum_conf e]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S _ => ?_
    have hc : (EOut G (InW e) ((e (Sum.inr b.1.1), e (Sum.inr b.1.2)), b.2) ∧
        Ok ((e (Sum.inr b.1.1), e (Sum.inr b.1.2)), b.2) (joinS (orb e) T S)) ↔
        (G₂.Adj b.1.1 b.1.2 ∧ Ok b S) := by
      simp only [EOut, Ok, Touches, h₂, not_inW_inr, or_self, not_false_eq_true, and_true, orb_inr,
        inr_mem_joinS]
    refine if_congr hc ?_ rfl
    simp only [amp, mv, orb_inr, hopAmp_right, hopTo_right]

include h₂ in
theorem outF_lower (φ : Conf V → H) :
    eFree G₂ U * nsq φ ≤ outF (glue (orb e) s₁ s₂) G (InW e) U φ := by
  rw [outF_eq e h₂ s₁ s₂ U, eFree, bot_hubMat_sign _ s₂]
  have h : nsq φ = ∑ S : Conf W, nsq fun T : Conf X => φ (joinS (orb e) S T) := sum_conf e _
  rw [h, Finset.mul_sum]
  exact Finset.sum_le_sum fun S _ => bot_mul_nsq_le _ _ fun T hT => absurd trivial hT

lemma nsq_conf (φ : Conf V → H) :
    nsq φ = ∑ T : Conf X, nsq fun S : Conf W => φ (joinS (orb e) S T) := by
  unfold nsq
  rw [sum_conf e, Finset.sum_comm]

/-! ### Real and imaginary parts -/

/-- Real or imaginary part. -/
def part (c : Fin 2) (z : ℂ) : ℝ := if c = 0 then z.re else z.im

lemma inner_part (z w : ℂ) : ⟪z, w⟫_ℝ = ∑ c, part c z * part c w := by
  simp [part, Fin.sum_univ_two, Complex.inner, Complex.mul_re]
  ring

lemma norm_part (z : ℂ) : ‖z‖ ^ 2 = ∑ c, part c z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_part]
  exact Finset.sum_congr rfl fun c _ => (sq _).symm

lemma qf_part {κ : Type*} [Fintype κ] (A : κ → κ → ℝ) (φ : κ → ℂ) :
    qf A φ = ∑ c, qf A fun x => part c (φ x) := by
  unfold qf
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [inner_part, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by simp only [RCLike.inner_apply, conj_trivial]; ring

lemma nsq_part {κ : Type*} [Fintype κ] (φ : κ → ℂ) : nsq φ = ∑ c, nsq fun x => part c (φ x) := by
  unfold nsq
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_part]
  simp only [Real.norm_eq_abs, sq_abs]

end HubbardCoexistence.Phys.Pin
