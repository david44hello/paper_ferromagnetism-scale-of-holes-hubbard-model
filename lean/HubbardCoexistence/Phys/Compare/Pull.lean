-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Rotation
public import HubbardCoexistence.Phys.Compare.Fill
import Mathlib

/-! # From tagged configurations to projected configurations with a register

`tagFill` replaces every unmarked defect by a single up spin, `tagReg` records what was replaced. -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Compare

open scoped BigOperators InnerProductSpace

/-! ### Hops and symmetric differences -/

section Hops

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
lemma prod_mul_self_one (F : ι → ℝ) (hF : ∀ k, F k * F k = 1) (A : Finset ι) :
    (∏ k ∈ A, F k) * ∏ k ∈ A, F k = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k _ => hF k

lemma prod_symmDiff_sign (F : ι → ℝ) (hF : ∀ k, F k * F k = 1) (A B : Finset ι) :
    ∏ k ∈ symmDiff A B, F k = (∏ k ∈ A, F k) * ∏ k ∈ B, F k := by
  have h : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  rw [h, Finset.prod_union disjoint_sdiff_sdiff, ← Finset.prod_inter_mul_prod_sdiff A B F,
    ← Finset.prod_inter_mul_prod_sdiff B A F, Finset.inter_comm B A]
  linear_combination (-(∏ k ∈ A \ B, F k) * ∏ k ∈ B \ A, F k) * prod_mul_self_one F hF (A ∩ B)

/-- Sign that undoes the change of the spectator orbitals `T`. -/
def flipGauge (s : SignRule ι) (T S : Finset ι) : ℝ := ∏ o ∈ T, ∏ k ∈ S, s.sgn o k

omit [DecidableEq ι] in
lemma flipGauge_sq (s : SignRule ι) (T S : Finset ι) : flipGauge s T S * flipGauge s T S = 1 :=
  prod_mul_self_one _ (fun o => prod_mul_self_one _ (fun k => s.sq_one o k) S) T

lemma flipGauge_hop (s : SignRule ι) (T : Finset ι) {S : Finset ι} {a b : ι} (hb : b ∈ S) (ha : a ∉ S) :
    flipGauge s T (hopTo a b S) * flipGauge s T S = ∏ o ∈ T, s.sgn o a * s.sgn o b := by
  unfold flipGauge hopTo
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun o _ => ?_
  rw [Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h)), ← Finset.mul_prod_erase S _ hb]
  linear_combination (s.sgn o a * s.sgn o b) * prod_mul_self_one _ (fun k => s.sq_one o k) (S.erase b)

lemma hopAmp_flip (s : SignRule ι) {S T : Finset ι} {a b : ι} (hb : b ∈ S) (ha : a ∉ S) (hbT : b ∉ T) :
    hopAmp s a b S =
      flipGauge s T (hopTo a b S) * flipGauge s T S * hopAmp s a b (symmDiff S T) := by
  have hF : ∀ k, (s.sgn k a * s.sgn k b) * (s.sgn k a * s.sgn k b) = 1 := fun k => by
    linear_combination (s.sgn k b * s.sgn k b) * s.sq_one k a + s.sq_one k b
  have he : (symmDiff S T).erase b = symmDiff (S.erase b) T := by
    ext k
    by_cases hk : k = b
    · subst hk; simp [Finset.mem_symmDiff, hbT]
    · simp [Finset.mem_symmDiff, hk]
  rw [flipGauge_hop s T hb ha]
  unfold hopAmp
  rw [he, prod_symmDiff_sign _ hF]
  linear_combination (-(∏ k ∈ S.erase b, s.sgn k a * s.sgn k b)) *
    prod_mul_self_one (fun k => s.sgn k a * s.sgn k b) hF T

lemma hopTo_symmDiff {S T : Finset ι} {a b : ι} (haT : a ∉ T) (hbT : b ∉ T) :
    hopTo a b (symmDiff S T) = symmDiff (hopTo a b S) T := by
  ext k
  unfold hopTo
  by_cases hka : k = a
  · subst hka; simp [Finset.mem_symmDiff, haT]
  · by_cases hkb : k = b
    · subst hkb; simp [Finset.mem_symmDiff, hbT, hka]
    · simp [Finset.mem_symmDiff, hka, hkb]

end Hops

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Occupation sets of projected configurations -/

omit [DecidableEq V] in
@[simp] lemma mem_emb {η : TJConf V} {z : V} {ρ : Fin 2} : (z, ρ) ∈ emb η ↔ η z = some ρ := by
  simp [emb]

lemma emb_swap_vac {η : TJConf V} {x y : V} {σ : Fin 2} (hx : η x = none) (hy : η y = some σ) :
    emb (swapAt x y η) = hopTo (x, σ) (y, σ) (emb η) := by
  have hxy : x ≠ y := fun h => by rw [h, hy] at hx; simp at hx
  ext ⟨z, ρ⟩
  rw [mem_emb]
  unfold hopTo
  by_cases hzx : z = x
  · subst hzx; simp [swapAt_left, hy, hx, eq_comm]
  · by_cases hzy : z = y
    · subst hzy; simp [swapAt_right, hx, hy, hxy, eq_comm]
    · simp [swapAt_of_ne _ hzx hzy, hzx, hzy]

lemma emb_swap_exch {η : TJConf V} {x y : V} {σ τ : Fin 2} (hxy : x ≠ y) (hx : η x = some τ)
    (hy : η y = some σ) (hτ : τ ≠ σ) :
    emb (swapAt x y η) = hopTo (y, τ) (x, τ) (hopTo (x, σ) (y, σ) (emb η)) := by
  ext ⟨z, ρ⟩
  rw [mem_emb]
  unfold hopTo
  by_cases hzx : z = x
  · subst hzx
    simp only [swapAt_left, hy, Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq, mem_emb, hx, hxy,
      true_and, false_and, false_or, not_false_eq_true, Option.some.injEq, ne_eq]
    constructor
    · rintro rfl; exact ⟨fun h => hτ h.symm, Or.inl rfl⟩
    · rintro ⟨h1, h2 | h2⟩
      · exact h2.symm
      · exact absurd h2.symm h1
  · by_cases hzy : z = y
    · subst hzy
      simp only [swapAt_right, hx, Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq, mem_emb, hy, hzx,
        true_and, false_and, false_or, not_false_eq_true, Option.some.injEq, ne_eq]
      constructor
      · rintro rfl; exact Or.inl rfl
      · rintro (h | ⟨h1, h2⟩)
        · exact h.symm
        · exact absurd h2.symm h1
    · simp [swapAt_of_ne _ hzx hzy, hzx, hzy]

/-! ### The filling map and its register -/

/-- Marks sit on empty sites. -/
def MarksOK (c : TagConf V) : Prop := ∀ x ∈ c.1, ∀ σ : Fin 2, (x, σ) ∉ c.2

/-- Marked sites become vacancies, unmarked defects become single up spins. -/
def tagFill (c : TagConf V) : TJConf V := fun x =>
  if x ∈ c.1 then none else if (x, 1) ∈ c.2 ∧ (x, 0) ∉ c.2 then some 1 else some 0

/-- The orbitals in which a configuration differs from its filling. -/
def tagReg (c : TagConf V) : Conf V := symmDiff (emb (tagFill c)) c.2

omit [Fintype V] in
lemma tagFill_eq_none {c : TagConf V} {x : V} : tagFill c x = none ↔ x ∈ c.1 := by
  unfold tagFill; split_ifs <;> simp_all

lemma holes_tagFill (c : TagConf V) : holes (tagFill c) = c.1 := by
  ext x; rw [mem_holes, tagFill_eq_none]

lemma snd_eq (c : TagConf V) : c.2 = symmDiff (emb (tagFill c)) (tagReg c) := by
  unfold tagReg; rw [symmDiff_symmDiff_cancel_left]

lemma mem_tagReg {c : TagConf V} {z : V} {ρ : Fin 2} :
    (z, ρ) ∈ tagReg c ↔ ¬(tagFill c z = some ρ ↔ (z, ρ) ∈ c.2) := by
  unfold tagReg
  rw [Finset.mem_symmDiff, mem_emb]
  tauto

lemma tagConf_ext {c c' : TagConf V} (h1 : tagFill c' = tagFill c) (h2 : tagReg c' = tagReg c) :
    c' = c := by
  refine Prod.ext ?_ ?_
  · rw [← holes_tagFill, h1, holes_tagFill]
  · rw [snd_eq c', h1, h2, ← snd_eq]

lemma notMem_tagReg_of_mark {c : TagConf V} (hc : MarksOK c) {x : V} (hx : x ∈ c.1) (ρ : Fin 2) :
    (x, ρ) ∉ tagReg c := by
  rw [mem_tagReg, tagFill_eq_none.mpr hx]
  simp [hc x hx ρ]

omit [Fintype V] in
lemma tagFill_congr {c c' : TagConf V} {z : V} (h1 : z ∈ c'.1 ↔ z ∈ c.1)
    (h2 : ∀ ρ : Fin 2, (z, ρ) ∈ c'.2 ↔ (z, ρ) ∈ c.2) : tagFill c' z = tagFill c z := by
  unfold tagFill
  simp only [h1, h2]

lemma fin2_eq_or (ρ σ : Fin 2) : ρ = σ ∨ ρ = 1 - σ := by
  fin_cases ρ <;> fin_cases σ <;> simp

lemma fin2_ne (σ : Fin 2) : 1 - σ ≠ σ := by fin_cases σ <;> simp

lemma fin2_eq_of_ne {τ σ : Fin 2} (h : τ ≠ σ) : τ = 1 - σ := (fin2_eq_or τ σ).resolve_left h

lemma tagFill_single {c : TagConf V} {y : V} {σ : Fin 2} (hy : y ∉ c.1) (h1 : (y, σ) ∈ c.2)
    (h2 : (y, 1 - σ) ∉ c.2) : tagFill c y = some σ ∧ ∀ ρ, (y, ρ) ∉ tagReg c := by
  have h : tagFill c y = some σ := by
    unfold tagFill
    fin_cases σ <;> simp_all
  refine ⟨h, fun ρ => ?_⟩
  rw [mem_tagReg, h]
  rcases fin2_eq_or ρ σ with rfl | rfl
  · simp [h1]
  · simp [h2, (fin2_ne σ).symm]

lemma mem_of_notMem_tagReg {c : TagConf V} {y : V} {ρ : Fin 2} (h : (y, ρ) ∉ tagReg c) :
    (y, ρ) ∈ c.2 ↔ tagFill c y = some ρ := by
  rw [mem_tagReg, not_not] at h; exact h.symm

/-- Filling a configuration that was assembled from a projected one and an old register. -/
lemma fill_reg_of_build {c c' : TagConf V} {η₂ : TJConf V} (h1 : c'.1 = holes η₂)
    (h2 : c'.2 = symmDiff (emb η₂) (tagReg c))
    (hloc : ∀ z, η₂ z = tagFill c z ∨ ∀ ρ, (z, ρ) ∉ tagReg c) :
    tagFill c' = η₂ ∧ tagReg c' = tagReg c := by
  have hf : tagFill c' = η₂ := by
    funext z
    rcases hloc z with h | h
    · rw [h]
      refine tagFill_congr ?_ fun ρ => ?_
      · rw [h1, mem_holes, h, tagFill_eq_none]
      · rw [h2, Finset.mem_symmDiff, mem_emb, h, mem_tagReg]; tauto
    · have hm : ∀ ρ, (z, ρ) ∈ c'.2 ↔ η₂ z = some ρ := fun ρ => by
        rw [h2, Finset.mem_symmDiff, mem_emb]; simp [h ρ]
      unfold tagFill
      simp only [h1, hm, mem_holes]
      rcases hz : η₂ z with _ | ρ
      · simp
      · fin_cases ρ <;> simp
  refine ⟨hf, ?_⟩
  unfold tagReg at h2 ⊢
  rw [hf, h2, symmDiff_symmDiff_cancel_left]

/-! ### The gauge -/

/-- The conclusions of `vacancy_gauge`. -/
structure VacGauge (s : SignRule (V × Fin 2)) (s' : SignRule V) (G : SimpleGraph V)
    (g : TJConf V → ℝ) : Prop where
  sq : ∀ η, g η * g η = 1
  hop : ∀ x y η σ, G.Adj x y → η x = none → η y = some σ →
    hopAmp s (x, σ) (y, σ) (emb η) = g (swapAt x y η) * g η * holeSign s' x y η
  exch : ∀ x y η σ τ, G.Adj x y → η x = some τ → η y = some σ → τ ≠ σ →
    hopAmp s (y, τ) (x, τ) (hopTo (x, σ) (y, σ) (emb η)) * hopAmp s (x, σ) (y, σ) (emb η) =
      -(g (swapAt x y η) * g η)

lemma exists_vacGauge (G : SimpleGraph V) [DecidableRel G.Adj] (hb : Bipartite G)
    (s : SignRule (V × Fin 2)) (s' : SignRule V) : ∃ g, VacGauge s s' G g := by
  obtain ⟨g, h1, h2, h3⟩ := vacancy_gauge G hb s s'
  exact ⟨g, h1, h2, h3⟩

/-- Sign of the filling map. -/
def pullSign (s : SignRule (V × Fin 2)) (g : TJConf V → ℝ) (c : TagConf V) : ℝ :=
  g (tagFill c) * flipGauge s (tagReg c) c.2

variable {s : SignRule (V × Fin 2)} {s' : SignRule V} {G : SimpleGraph V} {g : TJConf V → ℝ}

lemma pullSign_sq (hg : VacGauge s s' G g) (c : TagConf V) : pullSign s g c * pullSign s g c = 1 := by
  unfold pullSign
  linear_combination (flipGauge s (tagReg c) c.2 * flipGauge s (tagReg c) c.2) * hg.sq (tagFill c) +
    flipGauge_sq s (tagReg c) c.2

/-! ### Mark moves are vacancy moves -/

/-- The mark move `x ← y` with spin `σ`. -/
def MarkStep (x y : V) (σ : Fin 2) (c' c : TagConf V) : Prop :=
  (y, σ) ∈ c.2 ∧ (x, σ) ∉ c.2 ∧ c'.2 = hopTo (x, σ) (y, σ) c.2 ∧ x ∈ c.1 ∧ (y, 1 - σ) ∉ c.2 ∧
    c'.1 = insert y (c.1.erase x)

instance (x y : V) (σ : Fin 2) (c' c : TagConf V) : Decidable (MarkStep x y σ c' c) := by
  unfold MarkStep; infer_instance

/-- The hops that move a mark. -/
def tagMark (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (c' c : TagConf V) : ℝ :=
  -∑ x : V, ∑ y : V, ∑ σ : Fin 2,
    if G.Adj x y ∧ MarkStep x y σ c' c then hopAmp s (x, σ) (y, σ) c.2 else 0

lemma markStep_iff {c c' : TagConf V} {x y : V} {σ : Fin 2} (hc : MarksOK c) (hx : x ∈ c.1)
    (hσ : tagFill c y = some σ) (hT : ∀ ρ, (y, ρ) ∉ tagReg c) :
    MarkStep x y σ c' c ↔ tagFill c' = swapAt x y (tagFill c) ∧ tagReg c' = tagReg c := by
  have hx0 : tagFill c x = none := tagFill_eq_none.mpr hx
  have hy0 : tagFill c y ≠ none := by rw [hσ]; simp
  have hTx : ∀ ρ, (x, ρ) ∉ tagReg c := notMem_tagReg_of_mark hc hx
  have e1 : insert y (c.1.erase x) = holes (swapAt x y (tagFill c)) := by
    rw [holes_swapAt hx0 hy0, holes_tagFill]
  have e2 : hopTo (x, σ) (y, σ) c.2 = symmDiff (emb (swapAt x y (tagFill c))) (tagReg c) := by
    rw [emb_swap_vac hx0 hσ, ← hopTo_symmDiff (hTx σ) (hT σ), ← snd_eq]
  constructor
  · rintro ⟨_, _, h2, _, _, h1⟩
    refine fill_reg_of_build (h1.trans e1) (h2.trans e2) fun z => ?_
    by_cases hzx : z = x
    · subst hzx; exact Or.inr hTx
    · by_cases hzy : z = y
      · subst hzy; exact Or.inr hT
      · exact Or.inl (swapAt_of_ne _ hzx hzy)
  · rintro ⟨h1, h2⟩
    refine ⟨?_, hc x hx σ, ?_, hx, ?_, ?_⟩
    · rw [mem_of_notMem_tagReg (hT σ), hσ]
    · rw [snd_eq c', h1, h2, e2]
    · rw [mem_of_notMem_tagReg (hT _), hσ]
      simpa using (fin2_ne σ).symm
    · rw [← holes_tagFill c', h1, e1]

lemma mark_term (hg : VacGauge s s' G g) {c c' : TagConf V} (hc : MarksOK c) (hc' : MarksOK c')
    {x y : V} (hxy : G.Adj x y) :
    ∑ σ : Fin 2, (if MarkStep x y σ c' c then hopAmp s (x, σ) (y, σ) c.2 else 0) =
      if tagReg c' = tagReg c then pullSign s g c' * pullSign s g c *
        (if tagFill c x = none ∧ tagFill c y ≠ none ∧ tagFill c' = swapAt x y (tagFill c) then
          holeSign s' x y (tagFill c) else 0) else 0 := by
  by_cases hx : x ∈ c.1
  swap
  · have h1 : ∀ σ, ¬MarkStep x y σ c' c := fun σ h => hx h.2.2.2.1
    have h2 : tagFill c x ≠ none := fun h => hx (tagFill_eq_none.mp h)
    simp [h1, h2]
  by_cases hy : y ∈ c.1
  · have h1 : ∀ σ, ¬MarkStep x y σ c' c := fun σ h => hc y hy σ h.1
    have h2 : tagFill c y = none := tagFill_eq_none.mpr hy
    simp [h1, h2]
  have hx0 : tagFill c x = none := tagFill_eq_none.mpr hx
  obtain ⟨σ, hσ⟩ : ∃ σ, tagFill c y = some σ :=
    Option.ne_none_iff_exists'.mp fun h => hy (tagFill_eq_none.mp h)
  by_cases hT : ∀ ρ, (y, ρ) ∉ tagReg c
  · have hy0 : tagFill c y ≠ none := by rw [hσ]; simp
    rw [Finset.sum_eq_single σ]
    · by_cases hm : MarkStep x y σ c' c
      · obtain ⟨h1, h2⟩ := (markStep_iff hc hx hσ hT).mp hm
        rw [ite_eq_left hm, ite_eq_left h2, ite_eq_left ⟨hx0, hy0, h1⟩]
        rw [hopAmp_flip s (T := tagReg c) hm.1 hm.2.1 (hT σ)]
        have e : symmDiff c.2 (tagReg c) = emb (tagFill c) := by
          conv_lhs => rw [snd_eq c]
          rw [symmDiff_symmDiff_cancel_right]
        rw [e, hg.hop x y _ σ hxy hx0 hσ, ← hm.2.2.1]
        unfold pullSign
        rw [h1, h2]
        ring
      · rw [ite_eq_right hm]
        rw [markStep_iff hc hx hσ hT] at hm
        by_cases h2 : tagReg c' = tagReg c
        · have h1 : tagFill c' ≠ swapAt x y (tagFill c) := fun h => hm ⟨h, h2⟩
          simp [h1]
        · rw [ite_eq_right h2]
    · intro ρ _ hρ
      refine ite_eq_right ?_
      rintro ⟨h1, _⟩
      rw [mem_of_notMem_tagReg (hT ρ), hσ] at h1
      exact hρ (by simpa using h1.symm)
    · simp
  · have h1 : ∀ σ, ¬MarkStep x y σ c' c := fun σ h => hT (tagFill_single hy h.1 h.2.2.2.2.1).2
    simp only [h1, ite_false, Finset.sum_const_zero]
    symm
    by_cases h2 : tagReg c' = tagReg c
    · rw [ite_eq_left h2, ite_eq_right, mul_zero]
      rintro ⟨_, _, h3⟩
      apply hT
      rw [← h2]
      refine notMem_tagReg_of_mark hc' ?_
      rw [← tagFill_eq_none, h3, swapAt_right, hx0]
    · rw [ite_eq_right h2]

/-- On configurations with marks on empty sites, mark moves are the pullback of vacancy moves. -/
lemma tagMark_pull [DecidableRel G.Adj] (hg : VacGauge s s' G g) {c c' : TagConf V} (hc : MarksOK c)
    (hc' : MarksOK c') :
    tagMark s G c' c = if tagReg c' = tagReg c then pullSign s g c' * pullSign s g c *
      tjHopMat s' G (tagFill c') (tagFill c) else 0 := by
  have h : ∀ x y, (∑ σ : Fin 2, if G.Adj x y ∧ MarkStep x y σ c' c then
      hopAmp s (x, σ) (y, σ) c.2 else 0) =
      if tagReg c' = tagReg c then pullSign s g c' * pullSign s g c *
        (if G.Adj x y ∧ tagFill c x = none ∧ tagFill c y ≠ none ∧
          tagFill c' = swapAt x y (tagFill c) then holeSign s' x y (tagFill c) else 0) else 0 := by
    intro x y
    by_cases hxy : G.Adj x y
    · simpa only [hxy, true_and] using mark_term hg hc hc' hxy
    · simp [hxy]
  unfold tagMark tjHopMat
  simp_rw [h]
  split_ifs
  · simp_rw [← Finset.mul_sum]; ring
  · simp

/-! ### Exchange -/

/-- The register is nontrivial at `x` or `y`. -/
def Touch (x y : V) (T : Conf V) : Prop := ∃ ρ : Fin 2, (x, ρ) ∈ T ∨ (y, ρ) ∈ T

instance (x y : V) : DecidablePred (Touch x y) := fun T => by unfold Touch; infer_instance

lemma fockSinglet_pull (hg : VacGauge s s' G g) {c c' : TagConf V} {x y : V} (hxy : G.Adj x y) :
    fockSinglet s x y c' c = if tagReg c' = tagReg c ∧ ¬Touch x y (tagReg c) then
      pullSign s g c' * pullSign s g c * singletMat x y (tagFill c') (tagFill c) else 0 := by
  have hne : x ≠ y := G.ne_of_adj hxy
  unfold fockSinglet
  by_cases hx : x ∈ c.1
  · have h1 : singletMat x y (tagFill c') (tagFill c) = 0 := by
      unfold singletMat; simp [tagFill_eq_none.mpr hx]
    simp [hx, h1]
  by_cases hy : y ∈ c.1
  · have h1 : singletMat x y (tagFill c') (tagFill c) = 0 := by
      unfold singletMat; simp [tagFill_eq_none.mpr hy]
    simp [hy, h1]
  by_cases hT : Touch x y (tagReg c)
  · have hn : ¬(tagReg c' = tagReg c ∧ ¬Touch x y (tagReg c)) := fun h => h.2 hT
    rw [ite_eq_right hn]
    refine Finset.sum_eq_zero fun σ _ => ite_eq_right ?_
    rintro ⟨_, _, _, h1, h2, h3, h4⟩
    obtain ⟨ρ, hρ | hρ⟩ := hT
    · have h4' : (x, 1 - (1 - σ)) ∉ c.2 := by rwa [sub_sub_cancel]
      exact (tagFill_single hx h3 h4').2 ρ hρ
    · exact (tagFill_single hy h1 h2).2 ρ hρ
  have hTx : ∀ ρ, (x, ρ) ∉ tagReg c := fun ρ h => hT ⟨ρ, Or.inl h⟩
  have hTy : ∀ ρ, (y, ρ) ∉ tagReg c := fun ρ h => hT ⟨ρ, Or.inr h⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, tagFill c x = some τ :=
    Option.ne_none_iff_exists'.mp fun h => hx (tagFill_eq_none.mp h)
  obtain ⟨σ, hσ⟩ : ∃ σ, tagFill c y = some σ :=
    Option.ne_none_iff_exists'.mp fun h => hy (tagFill_eq_none.mp h)
  have mx : ∀ ρ, (x, ρ) ∈ c.2 ↔ τ = ρ := fun ρ => by
    rw [mem_of_notMem_tagReg (hTx ρ), hτ, Option.some.injEq]
  have my : ∀ ρ, (y, ρ) ∈ c.2 ↔ σ = ρ := fun ρ => by
    rw [mem_of_notMem_tagReg (hTy ρ), hσ, Option.some.injEq]
  have hS : singletMat x y (tagFill c') (tagFill c) = ((if tagFill c' = tagFill c then 1 else 0) -
      (if tagFill c' = swapAt x y (tagFill c) then 1 else 0)) / 2 := by
    unfold singletMat; rw [ite_eq_left]; simp [hσ, hτ]
  by_cases hτσ : τ = σ
  · subst hτσ
    have hsw : swapAt x y (tagFill c) = tagFill c := by
      funext z
      by_cases hzx : z = x
      · subst hzx; rw [swapAt_left, hσ, hτ]
      · by_cases hzy : z = y
        · subst hzy; rw [swapAt_right, hσ, hτ]
        · exact swapAt_of_ne _ hzx hzy
    rw [hS, hsw, sub_self, zero_div, mul_zero, ite_self]
    refine Finset.sum_eq_zero fun ρ _ => ite_eq_right ?_
    rintro ⟨_, _, _, h1, _, h3, _⟩
    rw [my] at h1; rw [mx] at h3
    exact fin2_ne ρ (h3.symm.trans h1)
  have hτ' : τ = 1 - σ := fin2_eq_of_ne hτσ
  rw [Finset.sum_eq_single σ]
  rotate_left
  · intro ρ _ hρ
    refine ite_eq_right ?_
    rintro ⟨_, _, _, h1, _⟩
    rw [my] at h1; exact hρ h1.symm
  · simp
  rw [← hτ', hS]
  -- the double hop
  set S₁ : Conf V := hopTo (x, σ) (y, σ) c.2 with hS₁
  have hh : holes (swapAt x y (tagFill c)) = c.1 := by
    rw [holes_swapAt_occ (by simp [hτ]) (by simp [hσ]), holes_tagFill]
  have e1 : S₁ = symmDiff (hopTo (x, σ) (y, σ) (emb (tagFill c))) (tagReg c) := by
    rw [hS₁, ← hopTo_symmDiff (hTx σ) (hTy σ), ← snd_eq]
  have e2 : hopTo (y, τ) (x, τ) S₁ = symmDiff (emb (swapAt x y (tagFill c))) (tagReg c) := by
    rw [emb_swap_exch hne hτ hσ hτσ, ← hopTo_symmDiff (hTy τ) (hTx τ), ← e1]
  have hA : (c'.1 = c.1 ∧ c'.2 = c.2) ↔ tagReg c' = tagReg c ∧ tagFill c' = tagFill c := by
    constructor
    · rintro ⟨h1, h2⟩; rw [Prod.ext h1 h2]; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩; rw [tagConf_ext h2 h1]; exact ⟨rfl, rfl⟩
  have hB : (c'.1 = c.1 ∧ c'.2 = hopTo (y, τ) (x, τ) S₁) ↔
      tagReg c' = tagReg c ∧ tagFill c' = swapAt x y (tagFill c) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine (fill_reg_of_build (h1.trans hh.symm) (h2.trans e2) fun z => ?_).symm
      by_cases hzx : z = x
      · subst hzx; exact Or.inr hTx
      · by_cases hzy : z = y
        · subst hzy; exact Or.inr hTy
        · exact Or.inl (swapAt_of_ne _ hzx hzy)
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [← holes_tagFill c', h2, hh]
      · rw [snd_eq c', h1, h2, e2]
  have hneg : swapAt x y (tagFill c) ≠ tagFill c := fun h => by
    have := congrFun h x
    rw [swapAt_left, hσ, hτ, Option.some.injEq] at this
    exact hτσ this.symm
  have hyS : (y, σ) ∈ c.2 := (my σ).mpr rfl
  have hxS : (x, σ) ∉ c.2 := fun h => hτσ ((mx σ).mp h)
  have hxS₁ : (x, τ) ∈ S₁ := by
    rw [hS₁]; unfold hopTo
    simp [(mx τ).mpr rfl, hne]
  have hyS₁ : (y, τ) ∉ S₁ := by
    rw [hS₁]; unfold hopTo
    simp [hne.symm, Ne.symm hτσ, my]
  have hcond : (x ∉ c.1 ∧ y ∉ c.1 ∧ c'.1 = c.1 ∧ (y, σ) ∈ c.2 ∧ (y, τ) ∉ c.2 ∧ (x, τ) ∈ c.2 ∧
      (x, σ) ∉ c.2) ↔ c'.1 = c.1 :=
    ⟨fun h => h.2.2.1, fun h => ⟨hx, hy, h, hyS, fun h' => hτσ ((my τ).mp h').symm, (mx τ).mpr rfl, hxS⟩⟩
  simp only [hcond]
  -- the sign of the double hop
  have hamp : hopAmp s (y, τ) (x, τ) S₁ * hopAmp s (x, σ) (y, σ) c.2 =
      -(flipGauge s (tagReg c) (hopTo (y, τ) (x, τ) S₁) * flipGauge s (tagReg c) c.2 *
        (g (swapAt x y (tagFill c)) * g (tagFill c))) := by
    rw [hopAmp_flip s (T := tagReg c) hyS hxS (hTy σ), hopAmp_flip s (T := tagReg c) hxS₁ hyS₁ (hTx τ),
      ← hS₁]
    have e3 : symmDiff c.2 (tagReg c) = emb (tagFill c) := by
      conv_lhs => rw [snd_eq c]
      rw [symmDiff_symmDiff_cancel_right]
    have e4 : symmDiff S₁ (tagReg c) = hopTo (x, σ) (y, σ) (emb (tagFill c)) := by
      rw [e1, symmDiff_symmDiff_cancel_right]
    rw [e3, e4]
    have h1 := hg.exch x y (tagFill c) σ τ hxy hτ hσ hτσ
    have h2 := flipGauge_sq s (tagReg c) S₁
    linear_combination (flipGauge s (tagReg c) (hopTo (y, τ) (x, τ) S₁) * flipGauge s (tagReg c) c.2) * h1 +
      (flipGauge s (tagReg c) (hopTo (y, τ) (x, τ) S₁) * flipGauge s (tagReg c) c.2 *
        hopAmp s (y, τ) (x, τ) (hopTo (x, σ) (y, σ) (emb (tagFill c))) *
        hopAmp s (x, σ) (y, σ) (emb (tagFill c))) * h2
  by_cases h1 : c'.1 = c.1
  swap
  · rw [ite_eq_right h1]
    symm
    refine ite_eq_right_iff.mpr ?_
    rintro ⟨h2, _⟩
    have n1 : tagFill c' ≠ tagFill c := fun h => h1 (hA.mpr ⟨h2, h⟩).1
    have n2 : tagFill c' ≠ swapAt x y (tagFill c) := fun h => h1 (hB.mpr ⟨h2, h⟩).1
    simp [n1, n2]
  rw [ite_eq_left h1]
  by_cases h2 : c'.2 = c.2
  · have hcc : c' = c := Prod.ext h1 h2
    subst hcc
    have n1 : ¬c'.2 = hopTo (y, τ) (x, τ) S₁ := fun h => hneg (hB.mp ⟨rfl, h⟩).2.symm
    have hp : tagReg c' = tagReg c' ∧ ¬Touch x y (tagReg c') := ⟨rfl, hT⟩
    rw [ite_eq_left hp, pullSign_sq hg, ite_eq_left (rfl : c'.2 = c'.2), ite_eq_right n1,
      ite_eq_left (rfl : tagFill c' = tagFill c'), ite_eq_right (Ne.symm hneg)]
    ring
  by_cases h3 : c'.2 = hopTo (y, τ) (x, τ) S₁
  · obtain ⟨h4, h5⟩ := hB.mp ⟨h1, h3⟩
    rw [ite_eq_right h2, ite_eq_left h3, ite_eq_left ⟨h4, hT⟩, h5, ite_eq_right hneg, ite_eq_left rfl, hamp]
    unfold pullSign
    rw [h4, h5, h3]
    ring
  · rw [ite_eq_right h2, ite_eq_right h3]
    symm
    rw [add_zero, mul_zero]
    refine ite_eq_right_iff.mpr ?_
    rintro ⟨h4, _⟩
    have n1 : tagFill c' ≠ tagFill c := fun h => h2 (hA.mpr ⟨h4, h⟩).2
    have n2 : tagFill c' ≠ swapAt x y (tagFill c) := fun h => h3 (hB.mpr ⟨h4, h⟩).2
    simp [n1, n2]

end HubbardCoexistence.Phys.Compare
