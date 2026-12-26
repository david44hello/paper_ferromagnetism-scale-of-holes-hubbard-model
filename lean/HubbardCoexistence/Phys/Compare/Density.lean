-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Compare.Transfer
import Mathlib

/-! # Upper and lower density bounds from a rotated form -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Compare

open scoped BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s : SignRule (V × Fin 2)} {s' : SignRule V} {G : SimpleGraph V} [DecidableRel G.Adj]
  {g : TJConf V → ℝ}

/-- The conclusion of `rotation_form` for one graph. -/
structure RotData (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U C : ℝ)
    (W : (TagConf V → ℝ) ≃ₗ[ℝ] (TagConf V → ℝ)) : Prop where
  norm : ∀ ψ, nsq (W ψ) = nsq ψ
  supp : ∀ m n ψ, SuppOn (fun c : TagConf V => TagValid m c ∧ c.2.card = n) ψ ↔
    SuppOn (fun c : TagConf V => TagValid m c ∧ c.2.card = n) (W ψ)
  form : ∀ m ψ, SuppOn (TagValid m) ψ →
    |qf (tagMat s G U) (W ψ) -
        ((∑ c, U / 2 * defects c.2 * ψ c ^ 2) + qf (tagV0 s G) ψ - 4 / U * qf (fockExchange s G) ψ)| ≤
      C / U * (∑ c, (udef c : ℝ) * ψ c ^ 2) + U / 8 * (∑ c, (doublons c.2 : ℝ) * ψ c ^ 2) +
        C * Fintype.card V / U ^ 2 * nsq ψ

lemma nsq_real {κ : Type*} [Fintype κ] (ψ : κ → ℝ) : nsq ψ = ∑ c, ψ c ^ 2 := by
  unfold nsq
  simp only [Real.norm_eq_abs, sq_abs]

lemma sum_congr_supp {κ : Type*} [Fintype κ] {P : κ → Prop} {ψ : κ → ℝ} (hψ : SuppOn P ψ) {w w' : κ → ℝ}
    (h : ∀ c, P c → w c = w' c) : ∑ c, w c * ψ c ^ 2 = ∑ c, w' c * ψ c ^ 2 := by
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : P c
  · rw [h c hc]
  · simp [hψ c hc]

lemma sum_le_supp {κ : Type*} [Fintype κ] {P : κ → Prop} {ψ : κ → ℝ} (hψ : SuppOn P ψ) {w w' : κ → ℝ}
    (h : ∀ c, P c → w c ≤ w' c) : ∑ c, w c * ψ c ^ 2 ≤ ∑ c, w' c * ψ c ^ 2 := by
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases hc : P c
  · exact mul_le_mul_of_nonneg_right (h c hc) (sq_nonneg _)
  · simp [hψ c hc]

omit [Fintype V] [DecidableEq V] in
lemma marksOK_of_valid {m : ℕ} {c : TagConf V} (h : TagValid m c) : MarksOK c := h.2

lemma suppOn_mono {κ : Type*} {P Q : κ → Prop} {ψ : κ → ℝ} (hψ : SuppOn P ψ) (h : ∀ c, P c → Q c) :
    SuppOn Q ψ := fun c hc => hψ c fun hp => hc (h c hp)

lemma qf_tagV0_tag {Δ : ℕ} (hG : DegLe G Δ) {ψ : TagConf V → ℝ} (hψ : SuppOn MarksOK ψ) :
    |qf (tagV0 s G) ψ - qf (tagMark s G) ψ| ≤ 4 * Δ * ∑ c, (udef c : ℝ) * ψ c ^ 2 := by
  have h1 : qf (tagV0 s G) ψ = qf (tagMark s G) ψ + qf (stepMat s G RestStep) ψ := by
    rw [← qf_add_mat]
    exact qf_congr_supp hψ fun c' c _ hc => tagV0_tag s G hc
  rw [h1, add_sub_cancel_left]
  refine (abs_qf_rest_le s hG ψ).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Real.norm_eq_abs, sq_abs]; ring

lemma qf_tagV0_hub {Δ : ℕ} (hG : DegLe G Δ) {ψ : TagConf V → ℝ} (hψ : SuppOn (fun c => c.1 = ∅) ψ) :
    |qf (tagV0 s G) ψ - qf (fun c' c => tagMark s G (markAll c') (markAll c)) ψ| ≤
      2 * Δ * ∑ c, (doublons c.2 : ℝ) * ψ c ^ 2 := by
  have h1 : qf (tagV0 s G) ψ = qf (fun c' c => tagMark s G (markAll c') (markAll c)) ψ +
      qf (stepMat s G DoubStep) ψ := by
    rw [← qf_add_mat]
    exact qf_congr_supp hψ fun c' c hc' hc => tagV0_hub s G hc hc'
  rw [h1, add_sub_cancel_left]
  refine (abs_qf_doub_le s hG ψ).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Real.norm_eq_abs, sq_abs]; ring

lemma qf_fockExchange_hub {ψ : TagConf V → ℝ} (hψ : SuppOn (fun c => c.1 = ∅) ψ) :
    qf (fockExchange s G) ψ = qf (fun c' c => fockExchange s G (markAll c') (markAll c)) ψ :=
  qf_congr_supp hψ fun _ _ hc' hc => (fockExchange_markAll s G hc hc').symm

lemma exists_holes {h : ℕ} (hh : h ≤ Fintype.card V) : ∃ η : TJConf V, (holes η).card = h := by
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := h)
    (by simpa using hh)
  refine ⟨fun x => if x ∈ A then none else some 0, ?_⟩
  rw [← hA]; congr 1; ext x; simp

lemma weight_push {κ κ' : Type*} [Fintype κ] [Fintype κ'] [DecidableEq κ'] {π : κ → κ'} {v : κ → ℝ}
    (h : ∀ a b, a ≠ b → π a = π b → v a * v b = 0) (w : κ' → ℝ) :
    ∑ c, w c * push π v c ^ 2 = ∑ a, w (π a) * v a ^ 2 := by
  have := sum_push_sq w π v fun a b hab he => by
    simp only [RCLike.inner_apply, conj_trivial]
    rw [mul_comm]; exact h a b hab he
  simpa only [Real.norm_eq_abs, sq_abs] using this

/-! ### Upper bounds -/

section Upper

variable {U C : ℝ} {W : (TagConf V → ℝ) ≃ₗ[ℝ] (TagConf V → ℝ)}

omit [DecidableRel G.Adj] in
lemma gauge_sq_mul (hg : VacGauge s s' G g) (φ : TJConf V → ℝ) (η : TJConf V) :
    (g η * φ η) ^ 2 = φ η ^ 2 := by rw [mul_pow, sq (g η), hg.sq, one_mul]

lemma tag_upper (hg : VacGauge s s' G g) {Δ : ℕ} (hG : DegLe G Δ) (hW : RotData s G U C W) {h : ℕ}
    (hh : h ≤ Fintype.card V) :
    bot (tagMat s G U) (TagValid h) ≤ U * h / 2 +
      bot (tjMat s' G (4 / U)) (fun η => (holes η).card = h) + C * Fintype.card V / U ^ 2 := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_minimizer (tjMat s' G (4 / U)) (exists_holes hh)
  set ψ : TagConf V → ℝ := push markHoles fun η => g η * φ η with hψ
  have hinj : ∀ a b : TJConf V, a ≠ b → markHoles a = markHoles b → g a * φ a * (g b * φ b) = 0 :=
    fun a b hab he => absurd (by rw [← tagFill_markHoles a, he, tagFill_markHoles]) hab
  have hw : ∀ w : TagConf V → ℝ, ∑ c, w c * ψ c ^ 2 = ∑ η, w (markHoles η) * φ η ^ 2 := by
    intro w
    rw [hψ, weight_push hinj]
    exact Finset.sum_congr rfl fun η _ => by rw [gauge_sq_mul hg]
  have hs : SuppOn (fun c : TagConf V => TagValid h c ∧ c.2.card = Fintype.card V - h) ψ := by
    refine suppOn_push fun η hη => ?_
    have hc : (holes η).card = h := by
      by_contra hc; exact hη (by rw [h1 η hc, mul_zero])
    refine ⟨⟨hc, marksOK_markHoles η⟩, ?_⟩
    have := card_emb η
    change (emb η).card = _
    omega
  have hn1 : ∑ η, φ η ^ 2 = 1 := by rw [← nsq_real]; exact h2
  have hn : nsq ψ = 1 := by
    have := hw fun _ => 1
    simp only [one_mul] at this
    rw [nsq_real, this, hn1]
  have hs' := suppOn_mono hs fun c hc => hc.1
  have hb := bot_mul_nsq_le_real (tagMat s G U) (TagValid h)
    (suppOn_mono ((hW.supp h _ ψ).mp hs) fun c hc => hc.1)
  have hf := (abs_le.mp (hW.form h ψ hs')).2
  have hV := qf_tagV0_tag (s := s) hG (suppOn_mono hs' fun c hc => marksOK_of_valid hc)
  have hu : ∑ c, (udef c : ℝ) * ψ c ^ 2 = 0 := by
    rw [hw]; simp [udef_markHoles]
  have hd : ∑ c, (doublons c.2 : ℝ) * ψ c ^ 2 = 0 := by
    rw [hw fun c => (doublons c.2 : ℝ)]
    refine Finset.sum_eq_zero fun η _ => ?_
    change (doublons (emb η) : ℝ) * _ = 0
    rw [doublons_emb]; simp
  have he : ∑ c, U / 2 * defects c.2 * ψ c ^ 2 = U * h / 2 := by
    rw [hw fun c => U / 2 * (defects c.2 : ℝ),
      sum_congr_supp (w' := fun _ => U / 2 * (h : ℝ)) h1, ← Finset.mul_sum, hn1]
    · ring
    · intro η hη
      change U / 2 * (defects (emb η) : ℝ) = _
      rw [defects_emb, hη]
  have hm : qf (tagMark s G) ψ = qf (tjHopMat s' G) φ := by
    rw [hψ, qf_push]; exact qf_mark_markHoles hg φ
  have hx : qf (fockExchange s G) ψ = qf (exchangeMat G) φ := by
    rw [hψ, qf_push]; exact qf_exch_markHoles hg φ
  rw [hu, mul_zero] at hV
  have hV' : qf (tagV0 s G) ψ = qf (tagMark s G) ψ := by
    have := abs_eq_zero.mp (le_antisymm hV (abs_nonneg _)); linarith
  rw [hu, hd, he, hV', hm, hx, hn] at hf
  rw [hW.norm, hn] at hb
  rw [qf_tjMat] at h3
  linarith

lemma markAll_unmarked_emb (η : TJConf V) : markAll (unmarked (emb η)) = markHoles η := by
  unfold markAll unmarked markHoles
  simp only [empties_emb]

lemma udef_unmarked {c : TagConf V} (hc : c.1 = ∅) : udef c = defects c.2 := by
  have := defects_eq (c := c) fun x hx => by simp [hc] at hx
  rw [this, hc]; simp

lemma hub_upper (hg : VacGauge s s' G g) {Δ : ℕ} (hG : DegLe G Δ) (hW : RotData s G U C W) {h : ℕ}
    (hh : h ≤ Fintype.card V) :
    bot (hubMat s G U) (fun S => S.card = Fintype.card V - h) ≤ U * h / 2 +
      bot (tjMat s' G (4 / U)) (fun η => (holes η).card = h) + C / U * h +
        C * Fintype.card V / U ^ 2 := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_minimizer (tjMat s' G (4 / U)) (exists_holes hh)
  set ψ : TagConf V → ℝ := push (fun η => unmarked (emb η)) fun η => g η * φ η with hψ
  have hinj : ∀ a b : TJConf V, a ≠ b → unmarked (emb a) = unmarked (emb b) →
      g a * φ a * (g b * φ b) = 0 := by
    intro a b hab he
    refine absurd ?_ hab
    rw [← tagFill_markHoles a, ← markAll_unmarked_emb, he, markAll_unmarked_emb, tagFill_markHoles]
  have hw : ∀ w : TagConf V → ℝ, ∑ c, w c * ψ c ^ 2 = ∑ η, w (unmarked (emb η)) * φ η ^ 2 := by
    intro w
    rw [hψ, weight_push hinj]
    exact Finset.sum_congr rfl fun η _ => by rw [gauge_sq_mul hg]
  have hs : SuppOn (fun c : TagConf V => TagValid 0 c ∧ c.2.card = Fintype.card V - h) ψ := by
    refine suppOn_push fun η hη => ?_
    have hc : (holes η).card = h := by
      by_contra hc; exact hη (by rw [h1 η hc, mul_zero])
    refine ⟨⟨rfl, by simp [unmarked]⟩, ?_⟩
    have := card_emb η
    change (emb η).card = _
    omega
  have hs0 : SuppOn (fun c : TagConf V => c.1 = ∅) ψ :=
    suppOn_mono hs fun c hc => Finset.card_eq_zero.mp hc.1.1
  have hn1 : ∑ η, φ η ^ 2 = 1 := by rw [← nsq_real]; exact h2
  have hn : nsq ψ = 1 := by
    have := hw fun _ => 1
    simp only [one_mul] at this
    rw [nsq_real, this, hn1]
  have hb := bot_mul_nsq_le_real (tagMat s G U) _ ((hW.supp 0 _ ψ).mp hs)
  have hf := (abs_le.mp (hW.form 0 ψ (suppOn_mono hs fun c hc => hc.1))).2
  have hV := qf_tagV0_hub (s := s) hG hs0
  have hd : ∑ c, (doublons c.2 : ℝ) * ψ c ^ 2 = 0 := by
    rw [hw fun c => (doublons c.2 : ℝ)]
    refine Finset.sum_eq_zero fun η _ => ?_
    change (doublons (emb η) : ℝ) * _ = 0
    rw [doublons_emb]; simp
  have hdef : ∑ c, (defects c.2 : ℝ) * ψ c ^ 2 = h := by
    rw [hw fun c => (defects c.2 : ℝ), sum_congr_supp (w' := fun _ => (h : ℝ)) h1, ← Finset.mul_sum, hn1,
      mul_one]
    intro η hη
    change (defects (emb η) : ℝ) = _
    rw [defects_emb, hη]
  have hu : ∑ c, (udef c : ℝ) * ψ c ^ 2 = h := by
    rw [← hdef]
    exact sum_congr_supp hs0 fun c hc => by rw [udef_unmarked hc]
  have he : ∑ c, U / 2 * defects c.2 * ψ c ^ 2 = U * h / 2 := by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hdef]; ring
  have hm : qf (fun c' c => tagMark s G (markAll c') (markAll c)) ψ = qf (tjHopMat s' G) φ := by
    rw [hψ, qf_push]
    simp only [markAll_unmarked_emb]
    exact qf_mark_markHoles hg φ
  have hx : qf (fockExchange s G) ψ = qf (exchangeMat G) φ := by
    rw [qf_fockExchange_hub hs0, hψ, qf_push]
    simp only [markAll_unmarked_emb]
    exact qf_exch_markHoles hg φ
  rw [hd, mul_zero] at hV
  have hV' : qf (tagV0 s G) ψ = qf (tjHopMat s' G) φ := by
    have := abs_eq_zero.mp (le_antisymm hV (abs_nonneg _)); linarith
  rw [hu, hd, he, hV', hx, hn] at hf
  rw [hW.norm, hn, ← bot_hub_eq_tag] at hb
  rw [qf_tjMat] at h3
  linarith

end Upper

/-! ### Lower bounds -/

section Lower

variable {U C : ℝ} {W : (TagConf V → ℝ) ≃ₗ[ℝ] (TagConf V → ℝ)}

lemma suppOn_symm (hW : RotData s G U C W) {m : ℕ} {Φ : TagConf V → ℝ} (hΦ : SuppOn (TagValid m) Φ) :
    SuppOn (TagValid m) (W.symm Φ) := by
  let N := Finset.range (Fintype.card (V × Fin 2) + 1)
  let part : ℕ → TagConf V → ℝ := fun n c => if c.2.card = n then Φ c else 0
  have h1 : Φ = ∑ n ∈ N, part n := by
    funext c
    rw [Finset.sum_apply, Finset.sum_eq_single c.2.card]
    · simp [part]
    · intro n _ hn; simp [part, Ne.symm hn]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ c.2))) h
  intro c hc
  rw [h1, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun n _ => ?_
  refine (hW.supp m n (W.symm (part n))).mpr ?_ c fun h => hc h.1
  rw [LinearEquiv.apply_symm_apply]
  intro c' hc'
  by_cases h2 : c'.2.card = n
  · have : ¬TagValid m c' := fun h => hc' ⟨h, h2⟩
    simp [part, hΦ c' this]
  · simp [part, h2]

omit [DecidableEq V] in
lemma exists_tagValid {h : ℕ} (hh : h ≤ Fintype.card V) : ∃ c : TagConf V, TagValid h c := by
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := h)
    (by simpa using hh)
  exact ⟨(A, ∅), hA, by simp⟩

lemma tag_lower (hg : VacGauge s s' G g) {Δ : ℕ} (hG : DegLe G Δ) (hW : RotData s G U C W) (hU : 0 < U)
    (hUC : C / U + 4 * Δ ≤ 3 * U / 8) {h : ℕ} (hh : h ≤ Fintype.card V) :
    U * h / 2 + bot (tjMat s' G (4 / U)) (fun η => (holes η).card = h) ≤
      bot (tagMat s G U) (TagValid h) + C * Fintype.card V / U ^ 2 := by
  obtain ⟨Φ, h1, h2, h3⟩ := exists_minimizer (tagMat s G U) (exists_tagValid (V := V) hh)
  set ψ := W.symm Φ with hψ
  have hWψ : W ψ = Φ := by rw [hψ, LinearEquiv.apply_symm_apply]
  have hs : SuppOn (TagValid h) ψ := suppOn_symm hW h1
  have hsM : SuppOn MarksOK ψ := suppOn_mono hs fun c hc => marksOK_of_valid hc
  have hn : nsq ψ = 1 := by rw [← hW.norm, hWψ, h2]
  have hn1 : ∑ c, ψ c ^ 2 = 1 := by rw [← nsq_real]; exact hn
  have hf := (abs_le.mp (hW.form h ψ hs)).1
  have hV := (abs_le.mp (qf_tagV0_tag (s := s) hG hsM)).1
  have hT := sum_bot_le_tagged hg (J := 4 / U) (by positivity) hsM
  rw [sum_congr_supp (w' := fun _ => bot (tjMat s' G (4 / U)) fun η => (holes η).card = h) hs
    (fun c hc => by rw [hc.1]), ← Finset.mul_sum, hn1, mul_one] at hT
  set D := ∑ c, (udef c : ℝ) * ψ c ^ 2 with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun c _ => by positivity
  have hM : ∑ c, (doublons c.2 : ℝ) * ψ c ^ 2 ≤ D :=
    sum_le_supp hsM fun c hc => by exact_mod_cast doublons_le_udef hc
  have he : ∑ c, U / 2 * defects c.2 * ψ c ^ 2 = U * h / 2 + U / 2 * D := by
    rw [sum_congr_supp (w' := fun c => U / 2 * (h : ℝ) + U / 2 * udef c) hs
      (fun c hc => by rw [defects_eq (marksOK_of_valid hc), hc.1]; push_cast; ring)]
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, hn1, hD, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun c _ => by ring
  rw [he, hn, hWψ, h3] at hf
  have h4 := mul_le_mul_of_nonneg_right hUC hD0
  have h5 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ U / 8)
  linarith

lemma tj_fill_many (s' : SignRule V) {Δ : ℕ} (hG : DegLe G Δ) {J : ℝ} (hJ : 0 ≤ J) (h M : ℕ)
    (hM : h + M ≤ Fintype.card V) :
    bot (tjMat s' G J) (fun η => (holes η).card = h) ≤
      bot (tjMat s' G J) (fun η => (holes η).card = h + M) + Δ * M := by
  induction M with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := tj_fill_one s' hG hJ (r := h + k) (by omega)
    push_cast
    rw [← add_assoc]
    linarith

lemma hub_lower (hg : VacGauge s s' G g) {Δ : ℕ} (hG : DegLe G Δ) (hW : RotData s G U C W) (hU : 0 < U)
    (hUC : 2 * (C / U) + 3 * Δ ≤ 7 * U / 8) {h : ℕ} (hh : h ≤ Fintype.card V) :
    U * h / 2 + bot (tjMat s' G (4 / U)) (fun η => (holes η).card = h) ≤
      bot (hubMat s G U) (fun S => S.card = Fintype.card V - h) + C / U * h +
        C * Fintype.card V / U ^ 2 := by
  have hne : ∃ c : TagConf V, TagValid 0 c ∧ c.2.card = Fintype.card V - h := by
    obtain ⟨η, hη⟩ := exists_holes hh
    refine ⟨unmarked (emb η), ⟨rfl, by simp [unmarked]⟩, ?_⟩
    have := card_emb η
    change (emb η).card = _
    omega
  obtain ⟨Φ, h1, h2, h3⟩ := exists_minimizer (tagMat s G U) hne
  rw [← bot_hub_eq_tag] at h3
  set ψ := W.symm Φ with hψ
  have hWψ : W ψ = Φ := by rw [hψ, LinearEquiv.apply_symm_apply]
  have hs : SuppOn (fun c : TagConf V => TagValid 0 c ∧ c.2.card = Fintype.card V - h) ψ :=
    (hW.supp 0 _ ψ).mpr (by rw [hWψ]; exact h1)
  have hs0 : SuppOn (fun c : TagConf V => c.1 = ∅) ψ :=
    suppOn_mono hs fun c hc => Finset.card_eq_zero.mp hc.1.1
  have hn : nsq ψ = 1 := by rw [← hW.norm, hWψ, h2]
  have hn1 : ∑ c, ψ c ^ 2 = 1 := by rw [← nsq_real]; exact hn
  have hf := (abs_le.mp (hW.form 0 ψ (suppOn_mono hs fun c hc => hc.1))).1
  have hV := (abs_le.mp (qf_tagV0_hub (s := s) hG hs0)).1
  have hT := sum_bot_le_tagged hg (J := 4 / U) (by positivity) (χ := push markAll ψ)
    (suppOn_push fun c _ => marksOK_markAll c)
  have hinj : ∀ a b : TagConf V, a ≠ b → markAll a = markAll b → ψ a * ψ b = 0 := by
    intro a b hab he
    by_cases ha : a.1 = ∅
    · by_cases hb : b.1 = ∅
      · have h2 : (markAll a).2 = (markAll b).2 := by rw [he]
        exact absurd (Prod.ext (ha.trans hb.symm) h2) hab
      · rw [hs0 b hb, mul_zero]
    · rw [hs0 a ha, zero_mul]
  rw [weight_push hinj (fun c => bot (tjMat s' G (4 / U)) fun η => (holes η).card = c.1.card),
    qf_push, qf_push, ← qf_fockExchange_hub hs0] at hT
  have hE : ∀ c : TagConf V, c.2.card = Fintype.card V - h → (empties c.2).card = h + doublons c.2 := by
    intro c hc
    have := card_add_empties c.2
    omega
  set M := ∑ c, (doublons c.2 : ℝ) * ψ c ^ 2 with hMdef
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun c _ => by positivity
  have hB : bot (tjMat s' G (4 / U)) (fun η => (holes η).card = h) - Δ * M ≤
      ∑ c, bot (tjMat s' G (4 / U)) (fun η => (holes η).card = (markAll c).1.card) * ψ c ^ 2 := by
    have : bot (tjMat s' G (4 / U)) (fun η => (holes η).card = h) - Δ * M =
        ∑ c, (bot (tjMat s' G (4 / U)) (fun η => (holes η).card = h) - Δ * doublons c.2) * ψ c ^ 2 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, hn1, mul_one, hMdef, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [this]
    refine sum_le_supp hs fun c hc => ?_
    have e : (markAll c).1.card = h + doublons c.2 := hE c hc.2
    have hle : h + doublons c.2 ≤ Fintype.card V := by
      rw [← hE c hc.2]; exact Finset.card_le_univ _
    rw [e]
    have := tj_fill_many (G := G) s' hG (J := 4 / U) (by positivity) h (doublons c.2) hle
    linarith
  have hdef : ∑ c, (defects c.2 : ℝ) * ψ c ^ 2 = h + 2 * M := by
    rw [sum_congr_supp (w' := fun c => (h : ℝ) + 2 * doublons c.2) hs
      (fun c hc => by rw [defects_physical, hE c hc.2]; push_cast; ring)]
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, hn1, mul_one, hMdef, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by ring
  have hu : ∑ c, (udef c : ℝ) * ψ c ^ 2 = h + 2 * M := by
    rw [← hdef]
    exact sum_congr_supp hs0 fun c hc => by rw [udef_unmarked hc]
  have he : ∑ c, U / 2 * defects c.2 * ψ c ^ 2 = U / 2 * (h + 2 * M) := by
    rw [← hdef, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [he, hu, hn, hWψ, h3] at hf
  have h4 := mul_le_mul_of_nonneg_right hUC hM0
  linarith

end Lower

end HubbardCoexistence.Phys.Compare
