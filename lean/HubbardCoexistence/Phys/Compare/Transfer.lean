-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Compare.Steps
import Mathlib

/-! # Transfer of states between the tagged and the projected model -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Compare

open scoped BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s : SignRule (V × Fin 2)} {s' : SignRule V} {G : SimpleGraph V} {g : TJConf V → ℝ}

/-! ### From tagged states to projected ensembles -/

/-- Fill the unmarked defects and keep the register. -/
def pullVec (s : SignRule (V × Fin 2)) (g : TJConf V → ℝ) (χ : TagConf V → ℝ) :
    TJConf V → EuclideanSpace ℝ (Conf V) :=
  push tagFill (regVec tagReg (pullSign s g) χ)

lemma sum_pullVec (hg : VacGauge s s' G g) (χ : TagConf V → ℝ) (w : TJConf V → ℝ) :
    ∑ η, w η * ‖pullVec s g χ η‖ ^ 2 = ∑ c, w (tagFill c) * χ c ^ 2 := by
  unfold pullVec
  rw [sum_push_sq]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [norm_regVec_sq, mul_pow, sq (pullSign s g c), pullSign_sq hg, one_mul]
  · intro c' c hne h1
    rw [inner_regVec, ite_eq_right]
    exact fun h2 => hne (tagConf_ext h1 h2)

lemma qf_hop_pullVec [DecidableRel G.Adj] (hg : VacGauge s s' G g) {χ : TagConf V → ℝ}
    (hχ : SuppOn MarksOK χ) : qf (tjHopMat s' G) (pullVec s g χ) = qf (tagMark s G) χ := by
  unfold pullVec
  rw [qf_push_reg]
  exact qf_congr_supp hχ fun c' c h' h => (tagMark_pull hg h h').symm

lemma qf_fockExchange [DecidableRel G.Adj] (χ : TagConf V → ℝ) :
    qf (fockExchange s G) χ =
      (1 / 2) * ∑ x, ∑ y, if G.Adj x y then qf (fockSinglet s x y) χ else 0 := by
  have : (fockExchange s G : TagConf V → TagConf V → ℝ) = fun c' c =>
      (1 / 2) * ∑ x : V, ∑ y : V, if G.Adj x y then fockSinglet s x y c' c else 0 := rfl
  rw [this, qf_mul_mat, qf_sum_mat]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [qf_sum_mat]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rfl
  · simp [qf]

lemma qf_exchange_pullVec [DecidableRel G.Adj] (hg : VacGauge s s' G g) (χ : TagConf V → ℝ) :
    qf (fockExchange s G) χ ≤ qf (exchangeMat G) (pullVec s g χ) := by
  rw [qf_fockExchange, qf_exchangeMat]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  split_ifs with hxy
  · refine le_trans (le_of_eq ?_) (qf_push_reg_ge (singletMat x y) (qf_singletMat_nonneg x y) tagFill
      tagReg (pullSign s g) χ (Touch x y))
    congr 1
    funext c' c
    exact fockSinglet_pull hg hxy
  · exact le_rfl

lemma qf_tj_pullVec [DecidableRel G.Adj] (hg : VacGauge s s' G g) {J : ℝ} (hJ : 0 ≤ J)
    {χ : TagConf V → ℝ} (hχ : SuppOn MarksOK χ) :
    qf (tjMat s' G J) (pullVec s g χ) ≤ qf (tagMark s G) χ - J * qf (fockExchange s G) χ := by
  rw [qf_tjMat, qf_hop_pullVec hg hχ]
  have := mul_le_mul_of_nonneg_left (qf_exchange_pullVec hg χ) hJ
  linarith

/-- Lower bound for the tagged form through the sector bottoms of the projected model. -/
lemma sum_bot_le_tagged [DecidableRel G.Adj] (hg : VacGauge s s' G g) {J : ℝ} (hJ : 0 ≤ J)
    {χ : TagConf V → ℝ} (hχ : SuppOn MarksOK χ) :
    ∑ c, bot (tjMat s' G J) (fun η => (holes η).card = c.1.card) * χ c ^ 2 ≤
      qf (tagMark s G) χ - J * qf (fockExchange s G) χ := by
  refine le_trans (le_of_eq ?_) ((sum_bot_le_qf (tjMat s' G J) (fun η => (holes η).card)
    (tjMat_eq_zero s' G J) (pullVec s g χ)).trans (qf_tj_pullVec hg hJ hχ))
  rw [sum_pullVec hg χ (fun η => bot (tjMat s' G J) fun t => (holes t).card = (holes η).card)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [holes_tagFill]

/-! ### From projected states to tagged states -/

/-- Mark every vacancy. -/
def markHoles (η : TJConf V) : TagConf V := (holes η, emb η)

omit [DecidableEq V] in
lemma marksOK_markHoles (η : TJConf V) : MarksOK (markHoles η) := by
  intro x hx σ
  rw [markHoles, mem_holes] at hx
  simp [markHoles, hx]

lemma tagFill_markHoles (η : TJConf V) : tagFill (markHoles η) = η := by
  funext x
  unfold tagFill markHoles
  simp only [mem_holes, mem_emb]
  rcases hx : η x with _ | ρ
  · simp
  · fin_cases ρ <;> simp

lemma tagReg_markHoles (η : TJConf V) : tagReg (markHoles η) = ∅ := by
  unfold tagReg
  rw [tagFill_markHoles]
  exact symmDiff_self _

lemma pullSign_markHoles (s : SignRule (V × Fin 2)) (g : TJConf V → ℝ) (η : TJConf V) :
    pullSign s g (markHoles η) = g η := by
  unfold pullSign
  rw [tagFill_markHoles, tagReg_markHoles]
  simp [flipGauge]

lemma qf_gauge (A : TJConf V → TJConf V → ℝ) (g φ : TJConf V → ℝ) :
    qf (fun η' η => g η' * g η * A η' η) φ = qf A fun η => g η * φ η := by
  unfold qf
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma qf_mark_markHoles [DecidableRel G.Adj] (hg : VacGauge s s' G g) (φ : TJConf V → ℝ) :
    qf (fun η' η => tagMark s G (markHoles η') (markHoles η)) (fun η => g η * φ η) =
      qf (tjHopMat s' G) φ := by
  rw [← qf_gauge]
  congr 1
  funext η' η
  rw [tagMark_pull hg (marksOK_markHoles η) (marksOK_markHoles η'), tagReg_markHoles, tagReg_markHoles,
    ite_eq_left rfl, pullSign_markHoles, pullSign_markHoles, tagFill_markHoles, tagFill_markHoles]
  linear_combination (g η * g η * tjHopMat s' G η' η) * hg.sq η' + tjHopMat s' G η' η * hg.sq η

lemma qf_exch_markHoles [DecidableRel G.Adj] (hg : VacGauge s s' G g) (φ : TJConf V → ℝ) :
    qf (fun η' η => fockExchange s G (markHoles η') (markHoles η)) (fun η => g η * φ η) =
      qf (exchangeMat G) φ := by
  rw [← qf_gauge]
  congr 1
  funext η' η
  unfold fockExchange exchangeMat
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hxy
  · have hT : ¬Touch x y (∅ : Conf V) := by rintro ⟨ρ, h | h⟩ <;> simp at h
    rw [fockSinglet_pull hg hxy, tagReg_markHoles, tagReg_markHoles,
      ite_eq_left ⟨rfl, hT⟩, pullSign_markHoles, pullSign_markHoles, tagFill_markHoles, tagFill_markHoles]
    linear_combination (g η * g η * singletMat x y η' η) * hg.sq η' + singletMat x y η' η * hg.sq η
  · simp

/-! ### Counting -/

lemma defects_eq {c : TagConf V} (hc : MarksOK c) : defects c.2 = c.1.card + udef c := by
  unfold defects udef
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hx : x ∈ c.1
    · simp only [hx, true_or, iff_true]
      unfold IsDefect
      simp [hc x hx]
    · simp [hx]
  · rw [Finset.disjoint_left]
    intro x hx h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h.1 hx

lemma doublons_le_udef {c : TagConf V} (hc : MarksOK c) : doublons c.2 ≤ udef c := by
  unfold doublons udef
  refine Finset.card_le_card fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  refine ⟨fun h => hc x h 0 hx.1, ?_⟩
  unfold IsDefect
  simp [hx.1, hx.2]

lemma defects_physical (S : Conf V) : defects S = (empties S).card + doublons S := by
  unfold defects doublons empties
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    unfold IsDefect
    tauto
  · rw [Finset.disjoint_left]
    intro x hx h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h hx
    exact hx.1 h.1

lemma card_add_empties (S : Conf V) : S.card + (empties S).card = Fintype.card V + doublons S := by
  have h1 : S.card = ∑ x : V, ((if (x, 0) ∈ S then 1 else 0) + if (x, 1) ∈ S then 1 else 0) := by
    have : S.card = ∑ p : V × Fin 2, if p ∈ S then 1 else 0 := by simp
    rw [this, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
  have h2 : (empties S).card = ∑ x : V, if (x, 0) ∉ S ∧ (x, 1) ∉ S then 1 else 0 := by
    unfold empties; rw [Finset.card_filter]
  have h3 : doublons S = ∑ x : V, if (x, 0) ∈ S ∧ (x, 1) ∈ S then 1 else 0 := by
    unfold doublons; rw [Finset.card_filter]
  have h4 : Fintype.card V = ∑ _x : V, 1 := by simp
  rw [h1, h2, h3, h4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases ha : (x, 0) ∈ S <;> by_cases hb : (x, 1) ∈ S <;> simp [ha, hb]

lemma defects_emb (η : TJConf V) : defects (emb η) = (holes η).card := by
  unfold defects holes
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold IsDefect
  rw [mem_emb, mem_emb]
  rcases hx : η x with _ | ρ
  · simp
  · fin_cases ρ <;> simp

lemma doublons_emb (η : TJConf V) : doublons (emb η) = 0 := by
  unfold doublons
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _
  rw [mem_emb, mem_emb]
  rintro ⟨h1, h2⟩
  rw [h1] at h2; simp at h2

lemma empties_emb (η : TJConf V) : empties (emb η) = holes η := by
  ext x
  rw [mem_empties 0, mem_emb, mem_emb, mem_holes]
  rcases hx : η x with _ | ρ
  · simp
  · fin_cases ρ <;> simp

lemma card_emb (η : TJConf V) : (emb η).card + (holes η).card = Fintype.card V := by
  have := card_add_empties (emb η)
  rwa [empties_emb, doublons_emb, add_zero] at this

lemma udef_markHoles (η : TJConf V) : udef (markHoles η) = 0 := by
  have := defects_eq (marksOK_markHoles η)
  change defects (emb η) = (holes η).card + _ at this
  rw [defects_emb] at this
  omega

/-! ### Physical sector as the tagged sector without marks -/

/-- A configuration without marks. -/
def unmarked (S : Conf V) : TagConf V := (∅, S)

lemma hubMat_eq (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    (S' S : Conf V) : hubMat s G U S' S = tagMat s G U (unmarked S') (unmarked S) := by
  unfold hubMat tagMat unmarked TagMove
  simp

lemma bot_hub_eq_tag (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    (n : ℕ) : bot (hubMat s G U) (fun S => S.card = n) =
      bot (tagMat s G U) fun c => TagValid 0 c ∧ c.2.card = n := by
  have hinj : ∀ (χ : Conf V → ℝ) (S T : Conf V), S ≠ T → unmarked S = unmarked T → ⟪χ S, χ T⟫_ℝ = 0 :=
    fun χ S T h1 h2 => absurd (congrArg Prod.snd h2) h1
  have hq : ∀ χ : Conf V → ℝ, qf (tagMat s G U) (push unmarked χ) = qf (hubMat s G U) χ := by
    intro χ
    rw [qf_push]
    congr 1
    funext S' S
    exact (hubMat_eq s G U S' S).symm
  unfold bot
  congr 1
  ext r
  constructor
  · rintro ⟨χ, h1, h2, rfl⟩
    refine ⟨push unmarked χ, suppOn_push fun S hS => ?_, ?_, (hq χ).symm⟩
    · refine ⟨⟨rfl, by simp [unmarked]⟩, ?_⟩
      by_contra h
      exact hS (h1 S h)
    · rw [nsq_push _ _ (hinj χ), h2]
  · rintro ⟨Φ, h1, h2, rfl⟩
    have hΦ : Φ = push unmarked fun S => Φ (unmarked S) := by
      funext c
      unfold push
      by_cases hc : c.1 = ∅
      · have : c = unmarked c.2 := Prod.ext hc rfl
        rw [Finset.sum_eq_single c.2]
        · rw [ite_eq_left this.symm]; exact congrArg Φ this
        · intro S _ hS
          refine ite_eq_right fun h => hS ?_
          rw [← h]; rfl
        · simp
      · rw [h1 c (fun h => hc (Finset.card_eq_zero.mp h.1.1))]
        symm
        refine Finset.sum_eq_zero fun S _ => ite_eq_right fun h => hc ?_
        rw [← h]; rfl
    refine ⟨fun S => Φ (unmarked S), fun S hS => h1 _ fun h => hS h.2, ?_, ?_⟩
    · rw [← h2, ← nsq_push _ _ (hinj _), ← hΦ]
    · rw [← hq, ← hΦ]

end HubbardCoexistence.Phys.Compare
