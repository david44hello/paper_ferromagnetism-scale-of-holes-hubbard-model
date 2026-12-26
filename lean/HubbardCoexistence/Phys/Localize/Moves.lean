-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Kinetic
public import HubbardCoexistence.Phys.Localize.Ims
import Mathlib

/-! # Localization of the marks and of the vacancies on a graph -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Localize

open scoped BigOperators InnerProductSpace

/-! ### Counting -/

lemma sum_ite_le_of_unique {α : Type*} [Fintype α] (C : α → Prop) [DecidablePred C] (D : Prop)
    [Decidable D] {ε : ℝ} (hε : 0 ≤ ε) (hCD : ∀ s, C s → D) (huniq : ∀ s t, C s → C t → s = t) :
    ∑ s, (if C s then ε else 0) ≤ if D then ε else 0 := by
  classical
  by_cases h : ∃ s, C s
  · obtain ⟨s, hs⟩ := h
    rw [Finset.sum_eq_single s, ite_eq_left hs, ite_eq_left (hCD s hs)]
    · intro t _ hts
      exact ite_eq_right fun ht => hts (huniq t s ht hs)
    · simp
  · push Not at h
    rw [Finset.sum_eq_zero fun s _ => ite_eq_right (h s)]
    split_ifs <;> simp [hε]

lemma sum_rotate {α β : Type*} [Fintype α] [Fintype β] (F : α → α → β → ℝ) :
    ∑ c, ∑ x, ∑ y, F x y c = ∑ y, ∑ x, ∑ c, F x y c := by
  rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => Finset.sum_comm]
  exact Finset.sum_comm

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma sum_marked_bonds_le (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : DegLe G Δ)
    (X : Finset V) (h : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ x, ∑ y, (if X.card = h ∧ G.Adj x y ∧ x ∈ X then ε else 0) ≤ h * Δ * ε := by
  by_cases hX : X.card = h
  · have h1 : ∀ x, ∑ y, (if X.card = h ∧ G.Adj x y ∧ x ∈ X then ε else 0) ≤
        if x ∈ X then Δ * ε else 0 := by
      intro x
      by_cases hx : x ∈ X
      · simp only [hX, hx, true_and, and_true, ite_true]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hΔ x) hε
      · simp [hx]
    refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
      Finset.univ_inter, hX]
    ring
  · simp only [hX, false_and, ite_false, Finset.sum_const_zero]
    positivity

/-! ### Signs and moves -/

lemma SignRule.abs_sgn {ι : Type*} (s : SignRule ι) (k i : ι) : |s.sgn k i| = 1 := by
  have h := s.sq_one k i
  rcases mul_self_eq_one_iff.mp h with h | h <;> simp [h]

lemma abs_hopAmp {ι : Type*} [DecidableEq ι] (s : SignRule ι) (a b : ι) (S : Finset ι) :
    |hopAmp s a b S| = 1 := by
  unfold hopAmp
  rw [Finset.abs_prod]
  simp [abs_mul, SignRule.abs_sgn]

lemma abs_holeSign (s : SignRule V) (x y : V) (η : TJConf V) : |holeSign s x y η| = 1 := by
  unfold holeSign
  rw [Finset.abs_prod]
  simp [abs_mul, SignRule.abs_sgn]

lemma eq_of_hopTo {ι : Type*} [DecidableEq ι] {a b : ι} {S : Finset ι} (hb : b ∈ S) (ha : a ∉ S) :
    S = insert b ((hopTo a b S).erase a) := by
  unfold hopTo
  rw [Finset.erase_insert (fun h => ha (Finset.mem_of_mem_erase h)), Finset.insert_erase hb]

omit [DecidableEq V] in
lemma mem_holes {η : TJConf V} {x : V} : x ∈ holes η ↔ η x = none := by simp [holes]

omit [Fintype V] in
lemma swapAt_swapAt (x y : V) (η : TJConf V) : swapAt x y (swapAt x y η) = η := by
  funext z; simp [swapAt]

lemma holes_swapAt_move {x y : V} {η : TJConf V} (hx : η x = none) (hy : η y ≠ none) :
    holes (swapAt x y η) = insert y ((holes η).erase x) := by
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  ext z
  simp only [mem_holes, swapAt, Function.comp_apply, Finset.mem_insert, Finset.mem_erase]
  by_cases hzx : z = x
  · subst hzx; simp [hxy, hy]
  · by_cases hzy : z = y
    · subst hzy; simp [hx]
    · simp [Equiv.swap_apply_of_ne_of_ne hzx hzy, hzx, hzy]

lemma holes_swapAt_occ {x y : V} {η : TJConf V} (hx : η x ≠ none) (hy : η y ≠ none) :
    holes (swapAt x y η) = holes η := by
  ext z
  simp only [mem_holes, swapAt, Function.comp_apply]
  by_cases hzx : z = x
  · subst hzx; simp [hx, hy]
  · by_cases hzy : z = y
    · subst hzy; simp [hx, hy]
    · simp [Equiv.swap_apply_of_ne_of_ne hzx hzy]

/-! ### The tagged model -/

/-- A mark at `x` moves to `y`. -/
def MarkHop (G : SimpleGraph V) (h : ℕ) (x y : V) (σ : Fin 2) (c' c : TagConf V) : Prop :=
  c.1.card = h ∧ G.Adj x y ∧ (y, σ) ∈ c.2 ∧ (x, σ) ∉ c.2 ∧ c'.2 = hopTo (x, σ) (y, σ) c.2 ∧
    x ∈ c.1 ∧ y ∉ c.1 ∧ c'.1 = insert y (c.1.erase x)

instance (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℕ) (x y : V) (σ : Fin 2)
    (c' c : TagConf V) : Decidable (MarkHop G h x y σ c' c) := by unfold MarkHop; infer_instance

omit [Fintype V] in
lemma MarkHop.target_card {G : SimpleGraph V} {h : ℕ} {x y : V} {σ : Fin 2} {c' c : TagConf V}
    (hm : MarkHop G h x y σ c' c) : c'.1.card = h := by
  obtain ⟨h1, _, _, _, _, hx, hy, h2⟩ := hm
  rw [h2, Finset.card_insert_of_notMem (fun h => hy (Finset.mem_of_mem_erase h)),
    Finset.card_erase_add_one hx, h1]

omit [Fintype V] in
lemma MarkHop.source_eq {G : SimpleGraph V} {h : ℕ} {x y : V} {σ : Fin 2} {c' c : TagConf V}
    (hm : MarkHop G h x y σ c' c) :
    c = (insert x (c'.1.erase y), insert (y, σ) (c'.2.erase (x, σ))) := by
  obtain ⟨_, _, hyσ, hxσ, h2, hx, hy, h1⟩ := hm
  refine Prod.ext ?_ ?_
  · simp only
    rw [h1, Finset.erase_insert (fun h => hy (Finset.mem_of_mem_erase h)), Finset.insert_erase hx]
  · simp only
    rw [h2]
    exact eq_of_hopTo hyσ hxσ

/-- Majorant of the localization error of the tagged matrix. -/
def tagMaj (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℕ) (ε : ℝ) (c' c : TagConf V) : ℝ :=
  ∑ σ : Fin 2, ∑ x, ∑ y, if MarkHop G h x y σ c' c then ε else 0

lemma tagMaj_col (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : DegLe G Δ) (h : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (c : TagConf V) : ∑ c', tagMaj G h ε c' c ≤ 2 * (h * Δ * ε) := by
  unfold tagMaj
  rw [Finset.sum_comm, Fin.sum_univ_two, two_mul]
  have key : ∀ σ : Fin 2, ∑ c' : TagConf V, ∑ x, ∑ y, (if MarkHop G h x y σ c' c then ε else 0) ≤
      h * Δ * ε := by
    intro σ
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) (sum_marked_bonds_le G hΔ c.1 h hε)
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => sum_ite_le_of_unique _ _ hε ?_ ?_
    · exact fun c' hm => ⟨hm.1, hm.2.1, hm.2.2.2.2.2.1⟩
    · intro c₁ c₂ h₁ h₂
      exact Prod.ext (h₁.2.2.2.2.2.2.2.trans h₂.2.2.2.2.2.2.2.symm)
        (h₁.2.2.2.2.1.trans h₂.2.2.2.2.1.symm)
  exact add_le_add (key 0) (key 1)

lemma tagMaj_row (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : DegLe G Δ) (h : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (c' : TagConf V) : ∑ c, tagMaj G h ε c' c ≤ 2 * (h * Δ * ε) := by
  unfold tagMaj
  rw [Finset.sum_comm, Fin.sum_univ_two, two_mul]
  have key : ∀ σ : Fin 2, ∑ c : TagConf V, ∑ x, ∑ y, (if MarkHop G h x y σ c' c then ε else 0) ≤
      h * Δ * ε := by
    intro σ
    rw [sum_rotate]
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) (sum_marked_bonds_le G hΔ c'.1 h hε)
    refine Finset.sum_le_sum fun x _ => sum_ite_le_of_unique _ _ hε ?_ ?_
    · intro c hm
      refine ⟨hm.target_card, hm.2.1.symm, ?_⟩
      rw [hm.2.2.2.2.2.2.2]
      exact Finset.mem_insert_self _ _
    · intro c₁ c₂ h₁ h₂
      exact h₁.source_eq.trans h₂.source_eq.symm
  exact add_le_add (key 0) (key 1)

lemma tagMat_localization_le (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : ℝ) (h : ℕ) {ε D : ℝ} (hD0 : 0 ≤ D) {c' c : TagConf V} (hc : TagValid h c)
    (hsame : c'.1 = c.1 → D = 0)
    (hmove : ∀ x y, G.Adj x y → x ∈ c.1 → y ∉ c.1 → c'.1 = insert y (c.1.erase x) → D ≤ ε) :
    |tagMat s G U c' c| * D ≤ tagMaj G h ε c' c := by
  have hε : ∀ x y σ, MarkHop G h x y σ c' c → D ≤ ε := fun x y σ hm =>
    hmove x y hm.2.1 hm.2.2.2.2.2.1 hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2
  by_cases hs : c'.1 = c.1
  · rw [hsame hs, mul_zero]
    unfold tagMaj
    refine Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    split_ifs with hm
    · exact hD0.trans (hε x y σ hm)
    · exact le_rfl
  · have hne : c' ≠ c := fun h => hs (h ▸ rfl)
    unfold tagMat tagMaj
    rw [ite_eq_right hne, zero_sub, abs_neg]
    have h1 : |∑ x : V, ∑ y : V, ∑ σ : Fin 2,
        if G.Adj x y ∧ (y, σ) ∈ c.2 ∧ (x, σ) ∉ c.2 ∧ c'.2 = hopTo (x, σ) (y, σ) c.2 ∧
          TagMove x y σ c'.1 c.1 c.2 then hopAmp s (x, σ) (y, σ) c.2 else 0| ≤
        ∑ x : V, ∑ y : V, ∑ σ : Fin 2, if MarkHop G h x y σ c' c then 1 else 0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
      split_ifs with h2 h3 h3
      · rw [abs_hopAmp]
      · exfalso
        obtain ⟨ha, hy, hx, hh, hm⟩ := h2
        rcases hm with ⟨_, hm⟩ | ⟨hxm, _, hm⟩
        · exact hs hm
        · exact h3 ⟨hc.1, ha, hy, hx, hh, hxm, fun hym => hc.2 y hym σ hy, hm⟩
      · simp
      · simp
    refine (mul_le_mul_of_nonneg_right h1 hD0).trans (le_of_eq_of_le ?_
      (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        (?_ : (if MarkHop G h x y σ c' c then D else 0) ≤ _)))
    · simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
      conv_rhs => rw [Finset.sum_comm]; enter [2, x]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    · split_ifs with hm
      · exact hε x y σ hm
      · exact le_rfl

/-- Localization of the marks. -/
theorem tag_localize {α : Type*} [Fintype α] (s : SignRule (V × Fin 2)) (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : DegLe G Δ) (U : ℝ) (h : ℕ) (hh : h ≤ Fintype.card V)
    (g : α → Finset V → ℝ) (hg : ∀ X, ∑ a, g a X ^ 2 = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hmove : ∀ X x y, G.Adj x y → x ∈ X → y ∉ X →
      ∑ a, (g a (insert y (X.erase x)) - g a X) ^ 2 ≤ ε)
    (I : α → V → Prop) (hI : ∀ a X, g a X ≠ 0 → ∀ x ∈ X, I a x) :
    ∃ a, (∃ c : TagConf V, TagValid h c ∧ g a c.1 ≠ 0) ∧
      bot (tagMat s G U) (fun c => TagValid h c ∧ ∀ x ∈ c.1, I a x) ≤
        bot (tagMat s G U) (TagValid h) + h * Δ * ε := by
  have hne : ∃ c : TagConf V, TagValid h c := by
    obtain ⟨X, -, hX⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := h)
      (by simpa using hh)
    exact ⟨(X, ∅), hX, by simp⟩
  have := exists_localized (tagMat s G U) (tagMaj G h ε) (TagValid h) hne (fun a c => g a c.1)
    (fun c => hg c.1) (2 * (h * Δ * ε)) ?_ ?_ (tagMaj_row G hΔ h hε) (tagMaj_col G hΔ h hε)
    (fun a c => ∀ x ∈ c.1, I a x) (fun a c _ hc => hI a c.1 hc)
  · obtain ⟨a, h1, h2⟩ := this
    exact ⟨a, h1, h2.trans (le_of_eq (by ring))⟩
  · intro c' c _ hc
    refine tagMat_localization_le s G U h (Finset.sum_nonneg fun _ _ => sq_nonneg _) hc ?_ ?_
    · intro he; simp [he]
    · intro x y hxy hx hy he
      simp only [he]
      exact hmove c.1 x y hxy hx hy
  · intro c' c
    unfold tagMaj
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    split_ifs <;> simp [hε]

/-! ### The projected model -/

/-- A vacancy at `x` moves to `y`. -/
def HoleHop (G : SimpleGraph V) (h : ℕ) (x y : V) (η' η : TJConf V) : Prop :=
  (holes η).card = h ∧ G.Adj x y ∧ η x = none ∧ η y ≠ none ∧ η' = swapAt x y η

instance (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℕ) (x y : V) (η' η : TJConf V) :
    Decidable (HoleHop G h x y η' η) := by unfold HoleHop; infer_instance

/-- Majorant of the localization error of the projected matrix. -/
def tjMaj (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℕ) (ε : ℝ) (η' η : TJConf V) : ℝ :=
  ∑ x, ∑ y, if HoleHop G h x y η' η then ε else 0

lemma tjMaj_col (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : DegLe G Δ) (h : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (η : TJConf V) : ∑ η', tjMaj G h ε η' η ≤ h * Δ * ε := by
  unfold tjMaj
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (sum_marked_bonds_le G hΔ (holes η) h hε)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => sum_ite_le_of_unique _ _ hε ?_ ?_
  · exact fun η' hm => ⟨hm.1, hm.2.1, mem_holes.mpr hm.2.2.1⟩
  · exact fun η₁ η₂ h₁ h₂ => h₁.2.2.2.2.trans h₂.2.2.2.2.symm

lemma tjMaj_row (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : DegLe G Δ) (h : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (η' : TJConf V) : ∑ η, tjMaj G h ε η' η ≤ h * Δ * ε := by
  unfold tjMaj
  rw [sum_rotate]
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) (sum_marked_bonds_le G hΔ (holes η') h hε)
  refine Finset.sum_le_sum fun x _ => sum_ite_le_of_unique _ _ hε ?_ ?_
  · rintro η ⟨h1, h2, h3, h4, rfl⟩
    rw [holes_swapAt_move h3 h4]
    refine ⟨?_, h2.symm, Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem (fun h => h4 (mem_holes.mp (Finset.mem_of_mem_erase h))),
      Finset.card_erase_add_one (mem_holes.mpr h3), h1]
  · intro η₁ η₂ h₁ h₂
    rw [← swapAt_swapAt x y η₁, ← h₁.2.2.2.2, h₂.2.2.2.2, swapAt_swapAt]

lemma exchangeMat_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] {η' η : TJConf V}
    (h : holes η' ≠ holes η) : exchangeMat G η' η = 0 := by
  unfold exchangeMat
  rw [Finset.sum_eq_zero, mul_zero]
  intro x _
  refine Finset.sum_eq_zero fun y _ => ?_
  split_ifs with hxy
  · unfold singletMat
    split_ifs with h1 h2 h3 h3
    · exact absurd (h2 ▸ rfl) h
    · exact absurd (h2 ▸ rfl) h
    · exact absurd (h3 ▸ holes_swapAt_occ h1.1 h1.2) h
    · simp
    · rfl
  · rfl

lemma tjMat_localization_le (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : ℝ) (h : ℕ) {ε D : ℝ} (hD0 : 0 ≤ D) {η' η : TJConf V} (hη : (holes η).card = h)
    (hsame : holes η' = holes η → D = 0)
    (hmove : ∀ x y, G.Adj x y → x ∈ holes η → y ∉ holes η →
      holes η' = insert y ((holes η).erase x) → D ≤ ε) :
    |tjMat s G J η' η| * D ≤ tjMaj G h ε η' η := by
  have hε : ∀ x y, HoleHop G h x y η' η → D ≤ ε := by
    rintro x y ⟨_, h2, h3, h4, rfl⟩
    exact hmove x y h2 (mem_holes.mpr h3) (fun h => h4 (mem_holes.mp h)) (holes_swapAt_move h3 h4)
  by_cases hs : holes η' = holes η
  · rw [hsame hs, mul_zero]
    unfold tjMaj
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    split_ifs with hm
    · exact hD0.trans (hε x y hm)
    · exact le_rfl
  · unfold tjMat tjHopMat tjMaj
    rw [exchangeMat_eq_zero G hs, mul_zero, sub_zero, abs_neg]
    have h1 : |∑ x : V, ∑ y : V,
        if G.Adj x y ∧ η x = none ∧ η y ≠ none ∧ η' = swapAt x y η then holeSign s x y η else 0| ≤
        ∑ x : V, ∑ y : V, if HoleHop G h x y η' η then 1 else 0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      split_ifs with h2 h3 h3
      · rw [abs_holeSign]
      · exact absurd ⟨hη, h2⟩ h3
      · simp
      · simp
    refine (mul_le_mul_of_nonneg_right h1 hD0).trans ?_
    simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    split_ifs with hm
    · exact hε x y hm
    · exact le_rfl

/-- Localization of the vacancies. -/
theorem tj_localize {α : Type*} [Fintype α] (s : SignRule V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : DegLe G Δ) (J : ℝ) (h : ℕ) (hh : h ≤ Fintype.card V)
    (g : α → Finset V → ℝ) (hg : ∀ X, ∑ a, g a X ^ 2 = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hmove : ∀ X x y, G.Adj x y → x ∈ X → y ∉ X →
      ∑ a, (g a (insert y (X.erase x)) - g a X) ^ 2 ≤ ε)
    (I : α → V → Prop) (hI : ∀ a X, g a X ≠ 0 → ∀ x ∈ X, I a x) :
    ∃ a, (∃ η : TJConf V, (holes η).card = h ∧ g a (holes η) ≠ 0) ∧
      bot (tjMat s G J) (fun η => (holes η).card = h ∧ ∀ x ∈ holes η, I a x) ≤
        bot (tjMat s G J) (fun η => (holes η).card = h) + h * Δ * ε := by
  have hne : ∃ η : TJConf V, (holes η).card = h := by
    obtain ⟨X, -, hX⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := h)
      (by simpa using hh)
    refine ⟨fun x => if x ∈ X then none else some 0, ?_⟩
    rw [← hX]
    congr 1
    ext x
    simp [holes]
  have hw : 0 ≤ (h : ℝ) * Δ * ε := by positivity
  have := exists_localized (tjMat s G J) (tjMaj G h ε) (fun η => (holes η).card = h) hne
    (fun a η => g a (holes η)) (fun η => hg (holes η)) (2 * (h * Δ * ε)) ?_ ?_
    (fun η => (tjMaj_row G hΔ h hε η).trans (by linarith))
    (fun η => (tjMaj_col G hΔ h hε η).trans (by linarith))
    (fun a η => ∀ x ∈ holes η, I a x) (fun a η _ hc => hI a (holes η) hc)
  · obtain ⟨a, h1, h2⟩ := this
    exact ⟨a, h1, h2.trans (le_of_eq (by ring))⟩
  · intro η' η _ hη
    refine tjMat_localization_le s G J h (Finset.sum_nonneg fun _ _ => sq_nonneg _) hη ?_ ?_
    · intro he; simp [he]
    · intro x y hxy hx hy he
      simp only [he]
      exact hmove (holes η) x y hxy hx hy
  · intro η' η
    unfold tjMaj
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    split_ifs <;> simp [hε]

/-! ### The free bottom is attained at a fixed electron number -/

lemma hubMat_eq_zero (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    {S' S : Conf V} (h : S'.card ≠ S.card) : hubMat s G U S' S = 0 := by
  unfold hubMat
  rw [ite_eq_right (fun he : S' = S => h (he ▸ rfl)), zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun σ _ => ?_
  refine ite_eq_right ?_
  rintro ⟨_, hy, hx, rfl⟩
  apply h
  unfold hopTo
  rw [Finset.card_insert_of_notMem (fun h => hx (Finset.mem_of_mem_erase h)),
    Finset.card_erase_add_one hy]

theorem exists_eHub_le_eFree (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) :
    ∃ n ≤ 2 * Fintype.card V, eHub G U n ≤ eFree G U := by
  let f : Fin (2 * Fintype.card V + 1) → Conf V → ℝ := fun n S => if S.card = n then 1 else 0
  have hcard : ∀ S : Conf V, S.card < 2 * Fintype.card V + 1 := by
    intro S
    have := Finset.card_le_univ S
    rw [Fintype.card_prod, Fintype.card_fin] at this
    omega
  have hf : ∀ S, ∑ n, f n S ^ 2 = 1 := by
    intro S
    rw [Finset.sum_eq_single (⟨S.card, hcard S⟩ : Fin _)]
    · simp [f]
    · intro n _ hn
      have : S.card ≠ n := fun h => hn (Fin.ext h.symm)
      simp [f, this]
    · simp
  have key := exists_localized (hubMat (stdSign (V × Fin 2)) G U) (fun _ _ => 0)
    (fun _ => True) ⟨∅, trivial⟩ f hf 0 ?_ (fun _ _ => le_rfl) (by simp) (by simp)
    (fun n S => S.card = n) ?_
  · obtain ⟨n, -, hn⟩ := key
    refine ⟨n, by omega, ?_⟩
    simpa [eHub, eFree] using hn
  · intro S T _ _
    by_cases h : S.card = T.card
    · simp [f, h]
    · simp [hubMat_eq_zero _ G U h]
  · intro n S _ h
    by_contra hne
    exact h (ite_eq_right hne)

end HubbardCoexistence.Phys.Localize
