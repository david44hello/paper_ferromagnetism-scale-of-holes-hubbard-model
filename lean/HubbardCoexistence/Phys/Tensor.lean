-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Reset
import HubbardCoexistence.Phys.Tensor.JoinTJ
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Splitting the lattice into two regions -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open Tensor

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The induced graph on the sites satisfying `p`. -/
def subGraph (G : SimpleGraph V) (p : V → Prop) : SimpleGraph {x // p x} where
  Adj x y := G.Adj x.1 y.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.1 h⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Prop) :
    DecidableRel (subGraph G p).Adj := fun x y => by unfold subGraph; infer_instance

/-! ### Conservation of the electron number and sector minimizers -/

section Sectors

private lemma card_hopTo {ι : Type*} [DecidableEq ι] {a b : ι} {S : Finset ι} (hb : b ∈ S)
    (ha : a ∉ S) : (hopTo a b S).card = S.card := by
  have h : a ∉ S.erase b := fun h => ha (Finset.mem_of_mem_erase h)
  rw [hopTo, Finset.card_insert_of_notMem h, Finset.card_erase_of_mem hb]
  have := Finset.card_pos.mpr ⟨b, hb⟩
  omega

private lemma hubMat_eq_zero (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : ℝ) {S' S : Conf V} (h : S'.card ≠ S.card) : hubMat s G U S' S = 0 := by
  have h0 : S' ≠ S := fun e => h (by rw [e])
  unfold hubMat
  rw [ite_eq_right h0, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun σ _ =>
    ite_eq_right ?_
  rintro ⟨-, hy, hx, rfl⟩
  exact h (card_hopTo hy hx)

/-- The unrestricted bottom is reached at a fixed electron number. -/
private lemma exists_card_eHub_le (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) :
    ∃ S₀ : Conf V, eHub G U S₀.card ≤ eFree G U := by
  obtain ⟨S₀, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Conf V))
    (fun S => eHub G U S.card) ⟨∅, Finset.mem_univ _⟩
  refine ⟨S₀, le_bot ⟨∅, trivial⟩ fun ψ _ hn => ?_⟩
  set A := hubMat (stdSign (V × Fin 2)) G U
  let N := (Fintype.card (V × Fin 2)) + 1
  let f : Fin N → Conf V → ℝ := fun n S => if S.card = n then 1 else 0
  have hf : ∀ S, ∑ n, f n S ^ 2 = 1 := by
    intro S
    have hS : S.card < N := Nat.lt_succ_of_le (Finset.card_le_univ S)
    rw [Finset.sum_eq_single ⟨S.card, hS⟩]
    · simp [f]
    · intro n _ hne
      have : S.card ≠ n := fun h => hne (Fin.ext h.symm)
      simp [f, this]
    · simp
  have hq := ims_identity A f hf ψ
  have hz : ∑ s, ∑ t, A s t * (∑ n, (f n s - f n t) ^ 2) * inner ℝ (ψ s) (ψ t) = 0 := by
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
    by_cases h : s.card = t.card
    · simp [f, h]
    · simp [A, hubMat_eq_zero _ G U h]
  rw [hz, mul_zero, sub_zero] at hq
  have hN : ∑ n, nsq (fun S => f n S • ψ S) = 1 := by
    rw [← hn]
    unfold nsq
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_mul, hf, one_mul]
  rw [← hq, ← mul_one (eHub G U S₀.card), ← hN, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  by_cases hex : ∃ S : Conf V, S.card = n
  · obtain ⟨S, hS⟩ := hex
    have h1 : eHub G U S₀.card ≤ eHub G U n := hS ▸ hmin S (Finset.mem_univ _)
    refine (mul_le_mul_of_nonneg_right h1 (nsq_nonneg _)).trans ?_
    refine bot_mul_nsq_le_real A _ fun T hT => ?_
    simp [f, hT]
  · have h0 : (fun S => f n S • ψ S) = 0 := by
      funext S
      have : S.card ≠ n := fun h => hex ⟨S, h⟩
      simp [f, this]
    rw [h0]
    simp [nsq, qf]

private lemma exists_holes_card {W : Type*} [Fintype W] {m : ℕ} (h : m ≤ Fintype.card W) :
    ∃ η : TJConf W, (holes η).card = m := by
  classical
  obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset W)) h
  refine ⟨fun x => if x ∈ t then none else some 0, ?_⟩
  rw [← ht]
  congr 1
  ext x
  simp [holes]

end Sectors

variable (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Prop) [DecidablePred p]

/-! ### Exchange across the cut -/

section Cross

private lemma qf_exchangeMat (ψ : TJConf V → ℝ) :
    qf (exchangeMat G) ψ =
      (1 / 2) * ∑ x : V, ∑ y : V, if G.Adj x y then qf (singletMat x y) ψ else 0 := by
  have h : qf (exchangeMat G) ψ = qf (fun η' η => (1 / 2 : ℝ) *
      ∑ x : V, ∑ y : V, if G.Adj x y then singletMat x y η' η else 0) ψ := rfl
  rw [h, qf_mul_mat, qf_sum_mat]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [qf_sum_mat]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rfl
  · simp [qf]

private lemma qf_exchangeMat_cut (ψ : TJConf V → ℝ) :
    qf (exchangeMat G) ψ = qf (exchangeMat (cutGraph G p)) ψ +
      (1 / 2) * ∑ x : V, ∑ y : V,
        if G.Adj x y ∧ ¬(p x ↔ p y) then qf (singletMat x y) ψ else 0 := by
  rw [qf_exchangeMat, qf_exchangeMat, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : G.Adj x y <;> by_cases h' : (p x ↔ p y) <;> simp [cutGraph, h, h']

private lemma exchange_cut_le (ψ : TJConf V → ℝ) :
    qf (exchangeMat (cutGraph G p)) ψ ≤ qf (exchangeMat G) ψ := by
  rw [qf_exchangeMat_cut G p]
  have : 0 ≤ ∑ x : V, ∑ y : V,
      if G.Adj x y ∧ ¬(p x ↔ p y) then qf (singletMat x y) ψ else 0 := by
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · exact qf_singletMat_nonneg x y ψ
    · exact le_rfl
  linarith

private lemma exchange_le_cut_add (ψ : TJConf V → ℝ) (hψ : nsq ψ = 1) :
    qf (exchangeMat G) ψ ≤ qf (exchangeMat (cutGraph G p)) ψ + cutSize G p := by
  rw [qf_exchangeMat_cut G p]
  have h1 : ∑ x : V, ∑ y : V,
      (if G.Adj x y ∧ ¬(p x ↔ p y) then qf (singletMat x y) ψ else 0) ≤ cutSize G p := by
    have h2 : (cutSize G p : ℝ) = ∑ x : V, ∑ y : V,
        if G.Adj x y ∧ ¬(p x ↔ p y) then (1 : ℝ) else 0 := by
      unfold cutSize
      rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
      simp
    rw [h2]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    split_ifs
    · exact hψ ▸ qf_singletMat_le x y ψ
    · exact le_rfl
  have h3 : (0 : ℝ) ≤ cutSize G p := Nat.cast_nonneg _
  linarith

end Cross

theorem subGraph_degLe {Δ : ℕ} (h : DegLe G Δ) : DegLe (subGraph G p) Δ := by
  intro x
  refine le_trans ?_ (h x.1)
  refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro y hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] [DecidablePred p] in
theorem subGraph_bipartite (h : Bipartite G) : Bipartite (subGraph G p) := by
  obtain ⟨ε, hε⟩ := h
  exact ⟨fun x => ε x.1, fun x y hxy => hε x.1 y.1 hxy⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma cut_ll (x y : {x // p x}) :
    (cutGraph G p).Adj (Equiv.sumCompl p (Sum.inl x)) (Equiv.sumCompl p (Sum.inl y)) ↔
      (subGraph G p).Adj x y := by
  simp [cutGraph, subGraph, x.2, y.2]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma cut_rr (x y : {x // ¬p x}) :
    (cutGraph G p).Adj (Equiv.sumCompl p (Sum.inr x)) (Equiv.sumCompl p (Sum.inr y)) ↔
      (subGraph G fun x => ¬p x).Adj x y := by
  simp [cutGraph, subGraph, x.2, y.2]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma cut_lr (x : {x // p x}) (y : {x // ¬p x}) :
    ¬(cutGraph G p).Adj (Equiv.sumCompl p (Sum.inl x)) (Equiv.sumCompl p (Sum.inr y)) := by
  simp [cutGraph, x.2, y.2]

/-- Decoupled lower bound, tagged model: marks in `p`, no bond across. -/
theorem tag_split_lower (U : ℝ) (m : ℕ) (I : V → Prop) (hI : ∀ x, I x → p x)
    (hne : ∃ c : TagConf V, TagValid m c ∧ ∀ x ∈ c.1, I x) :
    eTag (subGraph G p) U m + eFree (subGraph G fun x => ¬p x) U ≤
      bot (tagMat (stdSign (V × Fin 2)) (cutGraph G p) U)
        (fun c => TagValid m c ∧ ∀ x ∈ c.1, I x) := by
  let e := Equiv.sumCompl p
  rw [eTag, eFree, bot_tagMat_sign (stdSign (V × Fin 2)) (glue (orb e) (stdSign _) (stdSign _))]
  refine bot_add_bot_le (fun c T => (joinS e c.1 ∅, joinS (orb e) c.2 T)) ?_ hne ?_ ?_
  · rintro ⟨Y, S⟩ T ⟨Y', S'⟩ T' h
    simp only [Prod.mk.injEq, joinS_inj, and_true] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · intro c' T' c T _ _ _ _
    exact tagMat_joinS e (cut_ll G p) (cut_rr G p) _ _ (cut_lr G p) U c' c T' T
  · rintro ⟨Y, S⟩ ⟨⟨hm, hv⟩, hY⟩
    obtain ⟨Y₁, Y₂, rfl⟩ := exists_joinS e Y
    obtain ⟨S₁, S₂, rfl⟩ := exists_joinS (orb e) S
    have h0 : Y₂ = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun y hy => y.2 (hI _ (hY y.1 ?_))
      exact (inr_mem_joinS e).mpr hy
    subst h0
    refine ⟨(Y₁, S₁), S₂, rfl, ⟨?_, ?_⟩, trivial⟩
    · simpa [card_joinS] using hm
    · intro x hx σ hσ
      exact hv (e (Sum.inl x)) ((inl_mem_joinS e).mpr hx) σ ((inl_mem_joinS (orb e)).mpr hσ)

/-- Decoupled lower bound, projected model: vacancies in `p`, no bond across. -/
theorem tj_split_lower (J : ℝ) (m : ℕ) (I : V → Prop) (hI : ∀ x, I x → p x)
    (hne : ∃ η : TJConf V, (holes η).card = m ∧ ∀ x ∈ holes η, I x) :
    eTJ (subGraph G p) J m + eTJ (subGraph G fun x => ¬p x) J 0 ≤
      bot (tjMat (stdSign V) (cutGraph G p) J)
        (fun η => (holes η).card = m ∧ ∀ x ∈ holes η, I x) := by
  let e := Equiv.sumCompl p
  rw [eTJ, eTJ, bot_tjMat_sign (stdSign V) (glue e (stdSign _) (stdSign _))]
  refine bot_add_bot_le (joinT e) (fun _ _ _ _ h => (joinT_inj e).mp h) hne ?_ ?_
  · intro η₁' η₂' η₁ η₂ h₁' h₂' h₁ h₂
    unfold tjMat
    rw [tjHopMat_joinT e (cut_ll G p) (cut_rr G p) _ _ (h₁'.trans h₁.symm) (h₂'.trans h₂.symm),
      exchangeMat_joinT e (cut_ll G p) (cut_rr G p) (cut_lr G p)]
    unfold prodMat
    split_ifs <;> ring
  · rintro η ⟨hm, hη⟩
    obtain ⟨η₁, η₂, rfl⟩ := exists_joinT e η
    rw [holes_joinT] at hm hη
    have h0 : holes η₂ = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun y hy => y.2 (hI _ (hη y.1 ?_))
      exact (inr_mem_joinS e).mpr hy
    refine ⟨η₁, η₂, rfl, ?_, by rw [h0, Finset.card_empty]⟩
    simpa [card_joinS, h0] using hm

/-- Cutting exchange bonds away from the vacancies. -/
theorem tj_cut (J : ℝ) (hJ : 0 ≤ J) (m : ℕ) (I : V → Prop)
    (hsep : ∀ x y, I x → G.Adj x y → p x ∧ p y)
    (hne : ∃ η : TJConf V, (holes η).card = m ∧ ∀ x ∈ holes η, I x) :
    bot (tjMat (stdSign V) (cutGraph G p) J)
        (fun η => (holes η).card = m ∧ ∀ x ∈ holes η, I x) - J * cutSize G p ≤
      bot (tjMat (stdSign V) G J) (fun η => (holes η).card = m ∧ ∀ x ∈ holes η, I x) := by
  refine le_bot hne fun ψ hψ hn => ?_
  have h1 := bot_mul_nsq_le_real (tjMat (stdSign V) (cutGraph G p) J) _ hψ
  rw [hn, mul_one] at h1
  have hq : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj], qf (tjMat (stdSign V) G' J) ψ =
      qf (tjHopMat (stdSign V) G') ψ - J * qf (exchangeMat G') ψ := fun G' _ => by
    rw [← qf_mul_mat, ← qf_sub_mat]; rfl
  have hhop : qf (tjHopMat (stdSign V) G) ψ = qf (tjHopMat (stdSign V) (cutGraph G p)) ψ := by
    unfold qf
    refine Finset.sum_congr rfl fun η' _ => Finset.sum_congr rfl fun η _ => ?_
    by_cases hη : (holes η).card = m ∧ ∀ x ∈ holes η, I x
    · congr 1
      unfold tjHopMat
      congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => if_congr ?_ rfl rfl
      refine ⟨fun ⟨hxy, hx, h⟩ => ⟨⟨hxy, ?_⟩, hx, h⟩, fun ⟨hxy, h⟩ => ⟨hxy.1, h⟩⟩
      obtain ⟨px, py⟩ := hsep x y (hη.2 x (by simp [holes, hx])) hxy
      exact iff_of_true px py
    · rw [hψ η hη]; simp
  rw [hq] at h1 ⊢
  have h2 := mul_le_mul_of_nonneg_left (exchange_le_cut_add G p ψ hn) hJ
  rw [hhop]
  linarith

theorem hub_split_upper (U : ℝ) (n₁ n₂ : ℕ) (h₁ : n₁ ≤ 2 * Fintype.card {x // p x})
    (h₂ : n₂ ≤ 2 * Fintype.card {x // ¬p x}) :
    eHub G U (n₁ + n₂) ≤ eHub (subGraph G p) U n₁ + eHub (subGraph G fun x => ¬p x) U n₂ := by
  let e := Equiv.sumCompl p
  have hex : ∀ (W : Type _) [Fintype W] (n : ℕ), n ≤ 2 * Fintype.card W →
      ∃ S : Conf W, S.card = n := by
    intro W _ n hn
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (W × Fin 2))) (n := n) (by simp; omega)
    exact ⟨S, hS⟩
  unfold eHub
  rw [bot_hubMat_sign (stdSign (V × Fin 2)) (glue (orb e) (stdSign _) (stdSign _))]
  refine bot_le_bot_add (joinS (orb e)) (fun _ _ _ _ h => (joinS_inj (orb e)).mp h)
    (hex _ _ h₁) (hex _ _ h₂) (fun ψ => le_rfl) ?_ ?_
  · intro S' T' S T hS' hT' hS hT
    exact hubMat_joinS e (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) _ _ U
      (hS'.trans hS.symm) (hT'.trans hT.symm)
  · intro S T hS hT
    rw [card_joinS, hS, hT]

/-- Product trials on the full graph. -/
theorem free_split_upper (U : ℝ) :
    eFree G U ≤ eFree (subGraph G p) U + eFree (subGraph G fun x => ¬p x) U := by
  obtain ⟨S₁, hS₁⟩ := exists_card_eHub_le (subGraph G p) U
  obtain ⟨S₂, hS₂⟩ := exists_card_eHub_le (subGraph G fun x => ¬p x) U
  have hcard : ∀ (W : Type _) [Fintype W] (S : Conf W), S.card ≤ 2 * Fintype.card W := by
    intro W _ S
    refine (Finset.card_le_univ S).trans ?_
    simp; omega
  have h1 := hub_split_upper G p U S₁.card S₂.card (hcard _ S₁) (hcard _ S₂)
  have h2 : eFree G U ≤ eHub G U (S₁.card + S₂.card) :=
    bot_anti (fun _ _ => trivial)
      ⟨joinS (orb (Equiv.sumCompl p)) S₁ S₂, card_joinS _ _ _⟩
  linarith

theorem tj_split_upper (J : ℝ) (hJ : 0 ≤ J) (m₁ m₂ : ℕ) (h₁ : m₁ ≤ Fintype.card {x // p x})
    (h₂ : m₂ ≤ Fintype.card {x // ¬p x}) :
    eTJ G J (m₁ + m₂) ≤ eTJ (subGraph G p) J m₁ + eTJ (subGraph G fun x => ¬p x) J m₂ := by
  let e := Equiv.sumCompl p
  let s := glue e (stdSign _) (stdSign _)
  unfold eTJ
  rw [bot_tjMat_sign (stdSign V) s]
  refine bot_le_bot_add (joinT e) (fun _ _ _ _ h => (joinT_inj e).mp h)
    (B := fun η' η => tjHopMat s G η' η - J * exchangeMat (cutGraph G p) η' η)
    (exists_holes_card h₁) (exists_holes_card h₂) ?_ ?_ ?_
  · intro ψ
    have h := mul_le_mul_of_nonneg_left (exchange_cut_le G p ψ) hJ
    rw [qf_sub_mat, qf_mul_mat]
    have hq : qf (tjMat s G J) ψ = qf (tjHopMat s G) ψ - J * qf (exchangeMat G) ψ := by
      rw [← qf_mul_mat, ← qf_sub_mat]; rfl
    rw [hq]
    linarith
  · intro η₁' η₂' η₁ η₂ h₁' h₂' h₁ h₂
    rw [tjHopMat_joinT e (G := G) (G₁ := subGraph G p) (G₂ := subGraph G fun x => ¬p x)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) _ _ (h₁'.trans h₁.symm) (h₂'.trans h₂.symm),
      exchangeMat_joinT e (cut_ll G p) (cut_rr G p) (cut_lr G p)]
    unfold prodMat tjMat
    split_ifs <;> ring
  · intro η₁ η₂ h₁ h₂
    rw [holes_joinT, card_joinS, h₁, h₂]

end HubbardCoexistence.Phys
