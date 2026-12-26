-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Tensor
public import HubbardCoexistence.Phys.Compare
public import HubbardCoexistence.Phys.Localize.Moves
import Mathlib

/-!
# Comparison through a region that contains all marks or vacancies

The rotation of Lemma 4.1 is applied only inside the region, so its error is proportional to the size
of the region and of its boundary.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Localize

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma tagValid_zero_iff (I : V → Prop) (c : TagConf V) :
    (TagValid 0 c ∧ ∀ x ∈ c.1, I x) ↔ TagValid 0 c := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun x hx => ?_⟩⟩
  rw [Finset.card_eq_zero.mp h.1] at hx
  exact absurd hx (Finset.notMem_empty x)

omit [DecidableEq V] in
lemma holes_zero_iff (I : V → Prop) (η : TJConf V) :
    ((holes η).card = 0 ∧ ∀ x ∈ holes η, I x) ↔ (holes η).card = 0 := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun x hx => ?_⟩⟩
  rw [Finset.card_eq_zero.mp h] at hx
  exact absurd hx (Finset.notMem_empty x)

omit [Fintype V] [DecidableEq V] in
lemma exists_tagValid_zero (I : V → Prop) : ∃ c : TagConf V, TagValid 0 c ∧ ∀ x ∈ c.1, I x :=
  ⟨(∅, ∅), ⟨rfl, by simp⟩, by simp⟩

omit [DecidableEq V] in
lemma exists_holes_zero (I : V → Prop) :
    ∃ η : TJConf V, (holes η).card = 0 ∧ ∀ x ∈ holes η, I x := by
  have h : holes (fun _ : V => (some 0 : Option (Fin 2))) = ∅ := by ext x; simp [holes]
  exact ⟨fun _ => some 0, by rw [h]; rfl, by simp [h]⟩

variable (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Prop) [DecidablePred p]

/-- Without vacancies the exchange energy is almost additive. -/
lemma eTJ_zero_split (J : ℝ) (hJ : 0 ≤ J) :
    eTJ (subGraph G p) J 0 + eTJ (subGraph G fun x => ¬p x) J 0 - J * cutSize G p ≤ eTJ G J 0 := by
  have h1 := tj_split_lower G p J 0 (fun _ => False) (by simp) (exists_holes_zero _)
  have h2 := tj_cut G p J hJ 0 (fun _ => False) (by simp) (exists_holes_zero _)
  have e : (fun η : TJConf V => (holes η).card = 0 ∧ ∀ x ∈ holes η, False) =
      fun η => (holes η).card = 0 := funext fun η => propext (holes_zero_iff _ η)
  rw [e] at h1 h2
  unfold eTJ at *
  linarith

omit [DecidableEq V] in
lemma card_le_of_subset {h : ℕ} {X : Finset V} (hX : X.card = h) (hp : ∀ x ∈ X, p x) :
    h ≤ Fintype.card {x // p x} := by
  rw [Fintype.card_subtype, ← hX]
  exact Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp x hx⟩

omit [DecidableEq V] in
lemma card_split : Fintype.card {x // p x} + Fintype.card {x // ¬p x} = Fintype.card V := by
  rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter_add_card_filter_not,
    Finset.card_univ]

end General

/-- The free bottom is almost additive, second inequality of (4.6). -/
theorem eFree_split (Δ : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (p : V → Prop) [DecidablePred p] (U : ℝ), DegLe G Δ → 0 < U →
      eFree (subGraph G p) U + eFree (subGraph G fun x => ¬p x) U - C * cutSize G p / U ≤
        eFree G U := by
  obtain ⟨C, hC, hcut⟩ := tag_cut Δ
  refine ⟨C, hC, fun V _ _ G _ p _ U hΔ hU => ?_⟩
  have h1 := tag_split_lower G p U 0 (fun _ => False) (by simp) (exists_tagValid_zero _)
  have h2 := hcut V G p (fun _ => False) U 0 hΔ hU (exists_tagValid_zero _) (by simp)
  have e : (fun c : TagConf V => TagValid 0 c ∧ ∀ x ∈ c.1, False) = TagValid 0 :=
    funext fun c => propext (tagValid_zero_iff _ c)
  rw [e] at h1 h2
  rw [eTag_zero] at h1
  have h3 := eTag_zero G U
  unfold eTag at h3
  linarith

/-- Lower bound for the tagged energy from a localized bottom. -/
theorem tag_lower_region (Δ : ℕ) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (p I : V → Prop) [DecidablePred p] (U δ : ℝ) (h : ℕ),
      DegLe G Δ → Bipartite G → U₀ ≤ U → (∀ x, I x → p x) →
      (∀ x y, I x → G.Adj x y → p x ∧ p y) →
      (∃ c : TagConf V, TagValid h c ∧ ∀ x ∈ c.1, I x) →
      bot (tagMat (stdSign (V × Fin 2)) G U) (fun c => TagValid h c ∧ ∀ x ∈ c.1, I x) ≤
        eTag G U h + δ →
      U * h / 2 + eTJ G (4 / U) h - eTJ G (4 / U) 0 -
          (δ + C * (cutSize G p / U + Fintype.card {x // p x} / U ^ 2)) ≤
        eTag G U h - eFree G U := by
  obtain ⟨C₁, hC₁, hcut⟩ := tag_cut Δ
  obtain ⟨U₀, C₂, hU₀, hC₂, hdens⟩ := density_tag Δ
  refine ⟨U₀, C₁ + 4 + 2 * C₂, hU₀, by positivity, ?_⟩
  intro V _ _ G _ p I _ U δ h hΔ hb hU hIp hsep hne hloc
  have hUpos : 0 < U := hU₀.trans_le hU
  have hhp : h ≤ Fintype.card {x // p x} := by
    obtain ⟨c, hc, hcI⟩ := hne
    exact card_le_of_subset p hc.1 fun x hx => hIp x (hcI x hx)
  have a1 := hcut V G p I U h hΔ hUpos hne hsep
  have a2 := tag_split_lower G p U h I hIp hne
  have a3 := free_split_upper G p U
  have a4 := (abs_le.mp (hdens _ (subGraph G p) U h (subGraph_degLe G p hΔ)
    (subGraph_bipartite G p hb) hU hhp)).1
  have a5 := (abs_le.mp (hdens _ (subGraph G p) U 0 (subGraph_degLe G p hΔ)
    (subGraph_bipartite G p hb) hU (Nat.zero_le _))).2
  rw [eTag_zero] at a5
  have a6 := tj_split_upper G p (4 / U) (by positivity) h 0 hhp (Nat.zero_le _)
  have a7 := eTJ_zero_split G p (4 / U) (by positivity)
  rw [add_zero] at a6
  have e1 : C₁ * cutSize G p / U = C₁ * (cutSize G p / U) := by ring
  have e2 : 4 / U * cutSize G p = 4 * (cutSize G p / U) := by ring
  have e3 : C₂ * Fintype.card {x // p x} / U ^ 2 = C₂ * (Fintype.card {x // p x} / U ^ 2) := by ring
  have p1 : (0 : ℝ) ≤ cutSize G p / U := by positivity
  have p2 : (0 : ℝ) ≤ Fintype.card {x // p x} / U ^ 2 := by positivity
  rw [e1] at a1
  rw [e2] at a7
  rw [e3] at a4 a5
  simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero] at a5
  nlinarith [mul_nonneg hC₁.le p2, mul_nonneg hC₂.le p1]

/-- Upper bound for the Hubbard energy from a localized projected bottom. -/
theorem hub_upper_region (Δ : ℕ) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (p I : V → Prop) [DecidablePred p] (U δ : ℝ) (h : ℕ),
      DegLe G Δ → Bipartite G → U₀ ≤ U → (∀ x, I x → p x) →
      (∀ x y, I x → G.Adj x y → p x ∧ p y) →
      (∃ η : TJConf V, (holes η).card = h ∧ ∀ x ∈ holes η, I x) →
      bot (tjMat (stdSign V) G (4 / U)) (fun η => (holes η).card = h ∧ ∀ x ∈ holes η, I x) ≤
        eTJ G (4 / U) h + δ →
      eFree G U = eHub G U (Fintype.card V) →
      eFree (subGraph G fun x => ¬p x) U =
        eHub (subGraph G fun x => ¬p x) U (Fintype.card {x // ¬p x}) →
      eHub G U (Fintype.card V - h) - eHub G U (Fintype.card V) ≤
        U * h / 2 + eTJ G (4 / U) h - eTJ G (4 / U) 0 +
          (δ + C * (cutSize G p / U + Fintype.card {x // p x} / U ^ 2 + h / U)) := by
  obtain ⟨C₁, hC₁, hfree⟩ := eFree_split Δ
  obtain ⟨U₁, C₂, hU₁, hC₂, hdens⟩ := density_tag Δ
  obtain ⟨U₂, C₃, hU₂, hC₃, hhub⟩ := density_hub Δ
  refine ⟨max U₁ U₂, C₁ + 4 + C₂ + C₃, lt_max_of_lt_left hU₁, by positivity, ?_⟩
  intro V _ _ G _ p I _ U δ h hΔ hb hU hIp hsep hne hloc half₁ half₂
  have hU1 : U₁ ≤ U := (le_max_left _ _).trans hU
  have hU2 : U₂ ≤ U := (le_max_right _ _).trans hU
  have hUpos : 0 < U := hU₁.trans_le hU1
  have hhp : h ≤ Fintype.card {x // p x} := by
    obtain ⟨η, hη, hηI⟩ := hne
    exact card_le_of_subset p hη fun x hx => hIp x (hηI x hx)
  have a1 := tj_cut G p (4 / U) (by positivity) h I hsep hne
  have a2 := tj_split_lower G p (4 / U) h I hIp hne
  have a3 := tj_split_upper G p (4 / U) (by positivity) 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have a4 := hub_split_upper G p U (Fintype.card {x // p x} - h) (Fintype.card {x // ¬p x})
    (by omega) (by omega)
  have hc : Fintype.card {x // p x} - h + Fintype.card {x // ¬p x} = Fintype.card V - h := by
    have := card_split p
    omega
  rw [hc] at a4
  have a5 := (abs_le.mp (hhub _ (subGraph G p) U h (subGraph_degLe G p hΔ)
    (subGraph_bipartite G p hb) hU2 hhp)).2
  have a6 := (abs_le.mp (hdens _ (subGraph G p) U 0 (subGraph_degLe G p hΔ)
    (subGraph_bipartite G p hb) hU1 (Nat.zero_le _))).1
  rw [eTag_zero] at a6
  have a7 := hfree V G p U hΔ hUpos
  rw [add_zero] at a3
  have e1 : C₁ * cutSize G p / U = C₁ * (cutSize G p / U) := by ring
  have e2 : 4 / U * cutSize G p = 4 * (cutSize G p / U) := by ring
  have e3 : C₂ * Fintype.card {x // p x} / U ^ 2 = C₂ * (Fintype.card {x // p x} / U ^ 2) := by ring
  have p1 : (0 : ℝ) ≤ cutSize G p / U := by positivity
  have p2 : (0 : ℝ) ≤ Fintype.card {x // p x} / U ^ 2 := by positivity
  have p3 : (0 : ℝ) ≤ h / U := by positivity
  rw [e1] at a7
  rw [e2] at a1
  rw [e3] at a6
  simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero] at a6
  nlinarith [mul_nonneg hC₁.le p2, mul_nonneg hC₁.le p3, mul_nonneg hC₂.le p1,
    mul_nonneg hC₂.le p3, mul_nonneg hC₃.le p1]

end HubbardCoexistence.Phys.Localize
