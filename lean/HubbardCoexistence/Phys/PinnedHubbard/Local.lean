-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Compare.Density
public import HubbardCoexistence.Phys.Rotation
public import HubbardCoexistence.Phys.Bridge.Projected
import Mathlib

/-!
# One hole in a finite graph: from the Hubbard form to the projected form, on vectors

The rotation of Lemma 4.1 turns a vector with one missing electron into a one-vacancy vector of the
projected model. The rotated vector is close to the given one.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace HubbardCoexistence.Phys.Pin

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator
open Compare

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The rotation is close to the identity -/

lemma norm_exp_sub_one_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
    [CStarRing A] [StarModule ℝ A] {S : A} (hS : star S = -S) :
    ‖NormedSpace.exp ((1 : ℝ) • S) - 1‖ ≤ ‖S‖ := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun u : ℝ => NormedSpace.exp (u • S))
    (f' := fun u => NormedSpace.exp (u • S) * S) (C := ‖S‖) ?_ ?_
  · simpa using h
  · intro u _
    exact (hasDerivAt_exp_smul_const (𝕂 := ℝ) S u).hasDerivWithinAt
  · intro u _
    have h1 : NormedSpace.exp (u • S) ∈ unitary A :=
      NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
        (by rw [skewAdjoint.mem_iff, star_smul, hS, smul_neg, star_trivial])
    exact (CStarRing.norm_coe_unitary_mul ⟨_, h1⟩ S).le

lemma norm_genM_le (s : SignRule (V × Fin 2)) {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hG : DegLe G Δ) : ‖Rot.genM s G‖ ≤ 4 * Δ * Fintype.card V := by
  have h : Rot.genM s G = ∑ b ∈ Rot.bonds G, (Rot.hopM s (-1) b - Rot.hopM s 1 b) := by
    simp only [Rot.genM, Rot.Vop, Finset.sum_sub_distrib]; abel
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ b ∈ Rot.bonds G, ‖Rot.hopM s (-1) b - Rot.hopM s 1 b‖ ≤ 2 := fun b _ => by
    refine (norm_sub_le _ _).trans ?_
    linarith [Rot.hopM_norm_le s (-1) b, Rot.hopM_norm_le s 1 b]
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul]
  linarith [Rot.card_bonds_le hG]

lemma nsq_mulVec_le {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℝ) (f : κ → ℝ) :
    nsq (A *ᵥ f) ≤ ‖A‖ ^ 2 * nsq f := by
  rw [Rot.nsq_eq_norm, Rot.nsq_eq_norm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 f)) 2

lemma rotE_symm_close (s : SignRule (V × Fin 2)) {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hG : DegLe G Δ) {U : ℝ} (hU : 0 < U) (f : TagConf V → ℝ) :
    nsq (fun c => (Rot.rotE s G U).symm f c - f c) ≤
      (4 * Δ * Fintype.card V / U) ^ 2 * nsq f := by
  have h1 : (fun c => (Rot.rotE s G U).symm f c - f c) = (Rot.rotM' s G U - 1) *ᵥ f := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rfl
  rw [h1]
  refine (nsq_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (nsq_nonneg f))
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  refine (norm_exp_sub_one_le (Rot.star_gen s G U)).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hU), mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (norm_genM_le s hG) hU.le

open Rot in
/-- The conclusions of `rotation_form` for the explicit rotation. -/
theorem rotData_rotE (s : SignRule (V × Fin 2)) {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hG : DegLe G Δ) {U : ℝ} (hU : 1 ≤ U) : RotData s G U (rotC Δ) (rotE s G U) where
  norm := nsq_rotE s G U
  supp m n ψ := suppOn_rotE s G U _
    (fun ε b c h => by rw [tagValid_hopMap_iff h, card_electrons_hopMap h]) ψ
  form m ψ hψ := by
    have hφ : SuppOn (TagValid m) (rotE s G U ψ) :=
      (suppOn_rotE s G U _ (fun ε b c h => tagValid_hopMap_iff h) ψ).mp hψ
    have h1 : qf (tagMat s G U) (rotE s G U ψ) = _ :=
      qf_congr_on (fun c' c hc => tagMat_eq s G U c' c hc.2) hφ
    have h2 : qf (tagV0 s G) ψ = bf (Vop s G 0) ψ ψ :=
      qf_congr_on (fun c' c hc => tagV0_eq s G c' c hc.2) hψ
    have h3 : bf (exchM s G) ψ ψ = 4 * qf (fockExchange s G) ψ := by
      rw [← qf_eq_bf, ← qf_mul_mat]
      unfold qf
      exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => by rw [exchM_eq]
    have h4 := rotated_form s hG hU ψ
    have h5 : ∀ c : TagConf V, ((Finset.univ.filter fun z => Dbl z c).card : ℝ) = doublons c.2 := by
      intro c
      unfold doublons Dbl
      congr!
    have h6 : (4 / U * qf (fockExchange s G) ψ : ℝ) = U⁻¹ * (4 * qf (fockExchange s G) ψ) := by
      ring
    rw [h1, h2, h6, ← h3, ← bf_onsite]
    simp only [udef_eq, ← h5]
    exact h4

/-! ### Splitting along a conserved quantity -/

lemma qf_split {κ : Type*} [Fintype κ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : κ → κ → ℝ) (Q : κ → Prop) [DecidablePred Q] (hA : ∀ s t, ¬(Q s ↔ Q t) → A s t = 0) (φ : κ → H) :
    qf A φ = qf A (fun s => if Q s then φ s else 0) + qf A (fun s => if Q s then 0 else φ s) := by
  unfold qf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h1 : Q s <;> by_cases h2 : Q t
  · simp [h1, h2]
  · rw [hA s t (by tauto)]; simp
  · rw [hA s t (by tauto)]; simp
  · simp [h1, h2]

/-! ### The one-hole sector -/

lemma qf_tag_unmarked (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    (f : Conf V → ℝ) : qf (tagMat s G U) (push unmarked f) = qf (hubMat s G U) f := by
  rw [qf_push]
  congr 1
  funext S' S
  exact (hubMat_eq s G U S' S).symm

lemma push_unmarked (f : Conf V → ℝ) (S : Conf V) : push unmarked f (unmarked S) = f S := by
  unfold push
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hT
    exact ite_eq_right fun h => hT (congrArg Prod.snd h)
  · simp

variable {s : SignRule (V × Fin 2)} {s' : SignRule V} {G : SimpleGraph V} [DecidableRel G.Adj]
  {g : TJConf V → ℝ} {U C : ℝ} {W : (TagConf V → ℝ) ≃ₗ[ℝ] (TagConf V → ℝ)}

/-- The one-vacancy vector of the projected model made from a vector with one missing electron. -/
def oneVac (g : TJConf V → ℝ) (W : (TagConf V → ℝ) ≃ₗ[ℝ] (TagConf V → ℝ)) (f : Conf V → ℝ)
    (η : TJConf V) : ℝ :=
  if (holes η).card = 1 then g η * W.symm (push unmarked f) (unmarked (emb η)) else 0

lemma unmarked_emb_injective : Function.Injective fun η : TJConf V => unmarked (emb η) :=
  fun _ _ h => emb_injective (congrArg Prod.snd h)

/-- The hypothesis on the electron number. -/
def OneOut (S : Conf V) : Prop := S.card + 1 = Fintype.card V

lemma supp_symm (hW : RotData s G U C W) {f : Conf V → ℝ} (hf : SuppOn OneOut f) :
    SuppOn (fun c : TagConf V => TagValid 0 c ∧ c.2.card = Fintype.card V - 1)
      (W.symm (push unmarked f)) := by
  refine (hW.supp 0 _ _).mpr ?_
  rw [LinearEquiv.apply_symm_apply]
  refine suppOn_push fun S hS => ⟨⟨rfl, by simp [unmarked]⟩, ?_⟩
  have : OneOut S := by
    by_contra h; exact hS (hf S h)
  unfold OneOut at this
  change S.card = _
  omega

lemma oneVac_close (hg : VacGauge s s' G g) {Δ : ℕ} (hG : DegLe G Δ) (hU : 0 < U) {f : Conf V → ℝ}
    (hf : SuppOn OneOut f) :
    ∑ η, (oneVac g (Rot.rotE s G U) f η - g η * f (emb η)) ^ 2 ≤
      (4 * Δ * Fintype.card V / U) ^ 2 * nsq f := by
  have h1 := rotE_symm_close s hG hU (push unmarked f)
  have h2 : nsq (push unmarked f) = nsq f := nsq_push _ _ fun S T hST h =>
    absurd (congrArg Prod.snd h) hST
  rw [h2] at h1
  refine le_trans ?_ h1
  have h3 : ∀ η, (oneVac g (Rot.rotE s G U) f η - g η * f (emb η)) ^ 2 ≤
      ((Rot.rotE s G U).symm (push unmarked f) (unmarked (emb η)) -
        push unmarked f (unmarked (emb η))) ^ 2 := by
    intro η
    rw [push_unmarked]
    unfold oneVac
    split_ifs with h
    · rw [← mul_sub, mul_pow, sq (g η), hg.sq, one_mul]
    · have : f (emb η) = 0 := hf _ fun h' => h (by
        unfold OneOut at h'
        have := Compare.card_emb η
        omega)
      rw [this]; simp; positivity
  refine (Finset.sum_le_sum fun η _ => h3 η).trans ?_
  rw [nsq_real, ← Finset.sum_image (s := Finset.univ) (g := fun η : TJConf V => unmarked (emb η))
    (f := fun c => ((Rot.rotE s G U).symm (push unmarked f) c - push unmarked f c) ^ 2)
    unmarked_emb_injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _


lemma doublons_eq_zero {S : Conf V} (h : doublons S = 0) : ∃ η, emb η = S := by
  refine exists_emb_of_noDouble fun x hx => ?_
  have : x ∈ Finset.univ.filter fun x => (x, 0) ∈ S ∧ (x, 1) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  rw [Finset.card_eq_zero.mp h] at this
  exact absurd this (Finset.notMem_empty x)

section Sector

variable {ψ : TagConf V → ℝ}
  (hs : SuppOn (fun c : TagConf V => TagValid 0 c ∧ c.2.card = Fintype.card V - 1) ψ)
  (hn : 1 ≤ Fintype.card V)

include hs hn

omit [DecidableEq V] in
lemma fst_empty {c : TagConf V} (hc : ψ c ≠ 0) : c.1 = ∅ := by
  by_contra h
  exact hc (hs c fun h' => h (Finset.card_eq_zero.mp h'.1.1))

lemma empties_sector {c : TagConf V} (hc : ψ c ≠ 0) : (empties c.2).card = 1 + doublons c.2 := by
  have h1 : c.2.card = Fintype.card V - 1 := by
    by_contra h
    exact hc (hs c fun h' => h h'.2)
  have := card_add_empties c.2
  omega

lemma push_markAll_markHoles (η : TJConf V) :
    push markAll ψ (markHoles η) = ψ (unmarked (emb η)) := by
  unfold push
  rw [Finset.sum_eq_single (unmarked (emb η))]
  · rw [ite_eq_left (markAll_unmarked_emb η)]
  · intro c _ hc
    split_ifs with h
    · by_contra h0
      refine hc (Prod.ext (fst_empty hs hn h0) ?_)
      have h2 : (markAll c).2 = (markHoles η).2 := by rw [h]
      exact h2
    · rfl
  · simp

lemma markHoles_of_filled {c : TagConf V} (hc : push markAll ψ c ≠ 0)
    (h1 : (holes (tagFill c)).card = 1) : c = markHoles (tagFill c) := by
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have h2 : markAll d = c := by
    by_contra h; exact hd (ite_eq_right h)
  rw [ite_eq_left h2] at hd
  have h3 := empties_sector hs hn hd
  rw [holes_tagFill, ← h2] at h1
  change (empties d.2).card = 1 at h1
  obtain ⟨η, hη⟩ := doublons_eq_zero (S := d.2) (by omega)
  have h4 : d = unmarked (emb η) := Prod.ext (fst_empty hs hn hd) hη.symm
  rw [← h2, h4, markAll_unmarked_emb, tagFill_markHoles]

/-- On one-vacancy configurations the filled vector lives on the trivial register. -/
lemma pullVec_one (g : TJConf V → ℝ) {η : TJConf V} (hη : (holes η).card = 1) :
    pullVec s g (push markAll ψ) η =
      (g η * ψ (unmarked (emb η))) • (EuclideanSpace.single (∅ : Conf V) (1 : ℝ)) := by
  change (∑ c, if tagFill c = η then regVec tagReg (pullSign s g) (push markAll ψ) c else 0) = _
  rw [Finset.sum_eq_single (markHoles η)]
  · rw [ite_eq_left (tagFill_markHoles η)]
    unfold regVec
    rw [tagReg_markHoles, pullSign_markHoles, push_markAll_markHoles hs hn η]
    ext T
    by_cases h : T = ∅ <;> simp [h]
  · intro c _ hc
    split_ifs with h
    · unfold regVec
      have : push markAll ψ c = 0 := by
        by_contra h0
        exact hc (h ▸ markHoles_of_filled hs hn h0 (by rw [h]; exact hη))
      rw [this, mul_zero]
      simp
    · rfl
  · simp

lemma sum_pullVec_sector (hg : VacGauge s s' G g) (w : TJConf V → ℝ) (w' : ℕ → ℝ)
    (h : ∀ η, w η = w' (holes η).card) :
    ∑ η, w η * ‖pullVec s g (push markAll ψ) η‖ ^ 2 = ∑ c, w' (1 + doublons c.2) * ψ c ^ 2 := by
  rw [sum_pullVec hg]
  have hinj : ∀ a b : TagConf V, a ≠ b → markAll a = markAll b → ψ a * ψ b = 0 := by
    intro a b hab he
    by_contra h0
    have h2 : (markAll a).2 = (markAll b).2 := by rw [he]
    refine hab (Prod.ext ?_ h2)
    rw [fst_empty hs hn (left_ne_zero_of_mul h0), fst_empty hs hn (right_ne_zero_of_mul h0)]
  rw [weight_push hinj fun c => w (tagFill c)]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : ψ c = 0
  · simp [hc]
  · have : (holes (tagFill (markAll c))).card = 1 + doublons c.2 := by
      rw [holes_tagFill]; exact empties_sector hs hn hc
    rw [h, this]

end Sector

lemma qf_smul_vec {κ : Type*} [Fintype κ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : κ → κ → ℝ) (u : κ → ℝ) {v : H} (hv : ‖v‖ = 1) : qf A (fun x => u x • v) = qf A u := by
  unfold qf
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Vector form of the lower bound with one hole. The mass that is lost by keeping only one-vacancy
configurations is charged an extra energy of order `U`. -/
theorem local_lower (hg : VacGauge s s' G g) {Δ : ℕ} (hG : DegLe G Δ) (hW : RotData s G U C W)
    (hU : 0 < U) (hUC : 2 * (C / U) + 3 * Δ ≤ 5 * U / 8) (hn : 1 ≤ Fintype.card V) {f : Conf V → ℝ}
    (hf : SuppOn OneOut f) :
    nsq (oneVac g W f) ≤ nsq f ∧
    U / 2 * nsq f + qf (tjMat s' G (4 / U)) (oneVac g W f) +
        (bot (tjMat s' G (4 / U)) (fun η => (holes η).card = 1) + U / 4) *
          (nsq f - nsq (oneVac g W f)) -
        (C / U + C * Fintype.card V / U ^ 2) * nsq f ≤ qf (hubMat s G U) f := by
  classical
  set T := bot (tjMat s' G (4 / U)) (fun η => (holes η).card = 1) with hT
  set ψ := W.symm (push unmarked f) with hψ
  have hs := supp_symm hW hf
  rw [← hψ] at hs
  have hWψ : W ψ = push unmarked f := LinearEquiv.apply_symm_apply _ _
  have hs0 : SuppOn (fun c : TagConf V => c.1 = ∅) ψ :=
    suppOn_mono hs fun c hc => Finset.card_eq_zero.mp hc.1.1
  have hnf : nsq (push unmarked f) = nsq f := nsq_push _ _ fun S T hST h =>
    absurd (congrArg Prod.snd h) hST
  have hnψ : nsq ψ = nsq f := by rw [← hW.norm, hWψ, hnf]
  have hform := (abs_le.mp (hW.form 0 ψ (suppOn_mono hs fun c hc => hc.1))).1
  rw [hWψ, qf_tag_unmarked, hnψ] at hform
  have hV := (abs_le.mp (qf_tagV0_hub (s := s) hG hs0)).1
  set χ := push markAll ψ with hχ
  have htj := qf_tj_pullVec hg (J := 4 / U) (by positivity) (χ := χ)
    (suppOn_push fun c _ => marksOK_markAll c)
  rw [hχ, qf_push, qf_push, ← qf_fockExchange_hub hs0, ← hχ] at htj
  set v := pullVec s g χ with hv
  set M := ∑ c, (doublons c.2 : ℝ) * ψ c ^ 2 with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun c _ => by positivity
  -- the two parts of the filled vector
  have hsplit := qf_split (tjMat s' G (4 / U)) (fun η => (holes η).card = 1)
    (fun η η' h => tjMat_eq_zero s' G (4 / U) η η' fun e => h (by rw [e])) v
  have hone : (fun η => if (holes η).card = 1 then v η else 0) = fun η =>
      oneVac g W f η • (EuclideanSpace.single (∅ : Conf V) (1 : ℝ)) := by
    funext η
    unfold oneVac
    split_ifs with h
    · rw [hv, hχ, pullVec_one hs hn g h]
    · rw [zero_smul]
  have hsing : ‖(EuclideanSpace.single (∅ : Conf V) (1 : ℝ))‖ = 1 := by simp
  have hq1 : qf (tjMat s' G (4 / U)) (fun η => if (holes η).card = 1 then v η else 0) =
      qf (tjMat s' G (4 / U)) (oneVac g W f) := by
    rw [hone, qf_smul_vec _ _ hsing]
  have hn1 : nsq (oneVac g W f) = ∑ c, (if 1 + doublons c.2 = 1 then 1 else 0) * ψ c ^ 2 := by
    rw [← sum_pullVec_sector hs hn hg (fun η => if (holes η).card = 1 then (1 : ℝ) else 0)
      (fun k => if k = 1 then 1 else 0) fun η => rfl]
    unfold nsq
    refine Finset.sum_congr rfl fun η _ => ?_
    have := congrFun hone η
    by_cases h : (holes η).card = 1
    · rw [ite_eq_left h] at this ⊢
      rw [← hχ, ← hv, this, norm_smul, hsing, mul_one, one_mul]
    · rw [ite_eq_right h, zero_mul]
      unfold oneVac
      rw [ite_eq_right h]; simp
  have hnf' : nsq f = ∑ c, ψ c ^ 2 := by rw [← hnψ, nsq_real]
  have hle : nsq (oneVac g W f) ≤ nsq f := by
    rw [hn1, hnf']
    refine Finset.sum_le_sum fun c _ => ?_
    split_ifs
    · rw [one_mul]
    · rw [zero_mul]; positivity
  have hdiff : nsq f - nsq (oneVac g W f) = ∑ c, (if 1 + doublons c.2 = 1 then 0 else 1) * ψ c ^ 2 := by
    rw [hn1, hnf', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  have hdM : nsq f - nsq (oneVac g W f) ≤ M := by
    rw [hdiff, hM]
    refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    split_ifs with h
    · positivity
    · have : 1 ≤ doublons c.2 := by omega
      exact_mod_cast this
  -- the part with more vacancies
  have hrest : T * (nsq f - nsq (oneVac g W f)) - Δ * M ≤
      qf (tjMat s' G (4 / U)) (fun η => if (holes η).card = 1 then 0 else v η) := by
    refine le_trans ?_ (sum_bot_le_qf (tjMat s' G (4 / U)) (fun η => (holes η).card)
      (tjMat_eq_zero s' G (4 / U)) _)
    have h1 : ∑ η, (if (holes η).card = 1 then 0 else T - Δ * ((holes η).card - 1 : ℝ)) * ‖v η‖ ^ 2 ≤
        ∑ η, bot (tjMat s' G (4 / U)) (fun t => (holes t).card = (holes η).card) *
          ‖(if (holes η).card = 1 then 0 else v η)‖ ^ 2 := by
      refine Finset.sum_le_sum fun η _ => ?_
      by_cases h : (holes η).card = 1
      · rw [ite_eq_left h, ite_eq_left h]; simp
      · rw [ite_eq_right h, ite_eq_right h]
        by_cases h0 : (holes η).card = 0
        · have hz : ‖v η‖ ^ 2 = 0 := by
            have h2 := sum_pullVec_sector hs hn hg
              (fun η => if (holes η).card = 0 then (1 : ℝ) else 0) (fun k => if k = 0 then 1 else 0)
              fun η => rfl
            have h3 : ∑ c, (if 1 + doublons c.2 = 0 then (1 : ℝ) else 0) * ψ c ^ 2 = 0 :=
              Finset.sum_eq_zero fun c _ => by rw [ite_eq_right (by omega), zero_mul]
            rw [h3] at h2
            have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun η _ => by
              split_ifs <;> positivity).mp h2 η (Finset.mem_univ _)
            simpa [h0] using h4
          rw [hz, mul_zero, mul_zero]
        · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h2 := tj_fill_many (G := G) s' hG (J := 4 / U) (by positivity) 1 ((holes η).card - 1)
            (by have := Finset.card_le_univ (holes η); omega)
          have e : 1 + ((holes η).card - 1) = (holes η).card := by omega
          rw [e, Nat.cast_sub (by omega), Nat.cast_one] at h2
          linarith
    refine le_trans (le_of_eq ?_) h1
    rw [sum_pullVec_sector hs hn hg _ (fun k => if k = 1 then 0 else T - Δ * ((k : ℝ) - 1)) fun η => rfl,
      hdiff, hM, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with h
    · have : doublons c.2 = 0 := by omega
      rw [this]; simp
    · push_cast; ring
  have hdef : ∑ c, (defects c.2 : ℝ) * ψ c ^ 2 = nsq f + 2 * M := by
    rw [hnf', hM, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : ψ c = 0
    · simp [hc]
    · rw [defects_physical, empties_sector hs hn hc]; push_cast; ring
  have hu : ∑ c, (udef c : ℝ) * ψ c ^ 2 = nsq f + 2 * M := by
    rw [← hdef]
    exact sum_congr_supp hs0 fun c hc => by rw [udef_unmarked hc]
  have he : ∑ c, U / 2 * defects c.2 * ψ c ^ 2 = U / 2 * (nsq f + 2 * M) := by
    rw [← hdef, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [he, hu] at hform
  rw [hsplit, hq1] at htj
  refine ⟨hle, ?_⟩
  have h4 := mul_le_mul_of_nonneg_right hUC hM0
  have h5 := mul_le_mul_of_nonneg_left hdM (by positivity : 0 ≤ U / 4)
  have h6 : (C / U + C * Fintype.card V / U ^ 2) * nsq f =
      C / U * nsq f + C * Fintype.card V / U ^ 2 * nsq f := by ring
  rw [h6]
  linarith

end HubbardCoexistence.Phys.Pin
