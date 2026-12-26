-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PinnedHubbard.Energy
import Mathlib

/-!
# The cutoff of the net deficit (Section 7.2)

The multiplier depends on `∑_z g_z (1 - n_z)` with a slowly varying profile `g`. It is one when the only
defect of the region is a vacancy in the pinned set, and it vanishes when no vacancy sits in the support of
the profile.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace HubbardCoexistence.Phys.Pin

open scoped BigOperators InnerProductSpace
open Compare

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Electron number of a site. -/
def occ (z : V) (S : Conf V) : ℝ := ∑ σ : Fin 2, if (z, σ) ∈ S then 1 else 0

/-- The site is empty. -/
def Vac (z : V) (S : Conf V) : Prop := (z, 0) ∉ S ∧ (z, 1) ∉ S

instance (z : V) : DecidablePred (Vac z) := fun S => by unfold Vac; infer_instance

omit [Fintype V] in
lemma Vac.defect {z : V} {S : Conf V} (h : Vac z S) : IsDefect S z := iff_of_false h.1 h.2

omit [Fintype V] in
lemma occ_nonneg (z : V) (S : Conf V) : 0 ≤ occ z S :=
  Finset.sum_nonneg fun σ _ => by split_ifs <;> norm_num

omit [Fintype V] in
lemma occ_eq (z : V) (S : Conf V) :
    occ z S = (if (z, 0) ∈ S then 1 else 0) + if (z, 1) ∈ S then 1 else 0 := by
  unfold occ; rw [Fin.sum_univ_two]

omit [Fintype V] in
lemma occ_of_vac {z : V} {S : Conf V} (h : Vac z S) : occ z S = 0 := by
  simp [occ_eq, h.1, h.2]

omit [Fintype V] in
lemma occ_of_not_defect {z : V} {S : Conf V} (h : ¬IsDefect S z) : occ z S = 1 := by
  unfold IsDefect at h
  rw [occ_eq]
  by_cases h0 : (z, (0 : Fin 2)) ∈ S <;> by_cases h1 : (z, (1 : Fin 2)) ∈ S <;> simp_all

omit [Fintype V] in
lemma one_le_occ {z : V} {S : Conf V} (h : ¬Vac z S) : 1 ≤ occ z S := by
  unfold Vac at h
  rw [occ_eq]
  by_cases h0 : (z, (0 : Fin 2)) ∈ S <;> by_cases h1 : (z, (1 : Fin 2)) ∈ S <;> simp_all

omit [Fintype V] in
lemma occ_mv {b : Bd V} (hb : b.1.1 ≠ b.1.2) {S : Conf V} (h : Ok b S) (z : V) :
    occ z (mv b S) = occ z S + ((if z = b.1.1 then 1 else 0) - if z = b.1.2 then 1 else 0) := by
  obtain ⟨⟨x, y⟩, σ⟩ := b
  obtain ⟨h1, h2⟩ := h
  simp only at hb h1 h2 ⊢
  have key : ∀ τ : Fin 2, (if (z, τ) ∈ mv ((x, y), σ) S then (1 : ℝ) else 0) =
      (if (z, τ) ∈ S then 1 else 0) +
        ((if z = x ∧ τ = σ then 1 else 0) - if z = y ∧ τ = σ then 1 else 0) := by
    intro τ
    unfold mv hopTo
    simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    by_cases c1 : z = x ∧ τ = σ
    · obtain ⟨rfl, rfl⟩ := c1
      simp [h2, hb]
    · by_cases c2 : z = y ∧ τ = σ
      · obtain ⟨rfl, rfl⟩ := c2
        simp [h1, Ne.symm hb]
      · simp [c1, c2]
  unfold occ
  simp_rw [key, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 2
  · by_cases c : z = x <;> simp [c]
  · by_cases c : z = y <;> simp [c]

/-- The weighted net deficit. -/
def deficit (g : V → ℝ) (S : Conf V) : ℝ := ∑ z, g z * (1 - occ z S)

lemma deficit_mv (g : V → ℝ) {b : Bd V} (hb : b.1.1 ≠ b.1.2) {S : Conf V} (h : Ok b S) :
    deficit g (mv b S) = deficit g S + (g b.1.2 - g b.1.1) := by
  unfold deficit
  simp_rw [occ_mv hb h]
  have : ∀ z, g z * (1 - (occ z S + ((if z = b.1.1 then 1 else 0) - if z = b.1.2 then 1 else 0))) =
      g z * (1 - occ z S) + ((if z = b.1.2 then g z else 0) - if z = b.1.1 then g z else 0) := by
    intro z; split_ifs <;> ring
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp

/-- The deficit clamped to `[0, 1]`, as an angle. -/
def angle (g : V → ℝ) (S : Conf V) : ℝ := Real.pi / 2 * min 1 (max 0 (deficit g S))

/-- The multiplier. -/
def cut₁ (g : V → ℝ) (S : Conf V) : ℝ := Real.sin (angle g S)

/-- Its complement. -/
def cut₂ (g : V → ℝ) (S : Conf V) : ℝ := Real.cos (angle g S)

lemma cut_sq (g : V → ℝ) (S : Conf V) : cut₁ g S ^ 2 + cut₂ g S ^ 2 = 1 := Real.sin_sq_add_cos_sq _

lemma cut₁_mem (g : V → ℝ) (S : Conf V) : 0 ≤ cut₁ g S ∧ cut₁ g S ≤ 1 := by
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_, Real.sin_le_one _⟩
  · unfold angle; have := Real.pi_pos; positivity
  · unfold angle
    have h1 : min 1 (max 0 (deficit g S)) ≤ 1 := min_le_left _ _
    have h0 := Real.pi_pos
    nlinarith

lemma sin_cos_dist (a b : ℝ) :
    (Real.sin a - Real.sin b) ^ 2 + (Real.cos a - Real.cos b) ^ 2 ≤ (a - b) ^ 2 := by
  have h1 : (Real.sin a - Real.sin b) ^ 2 + (Real.cos a - Real.cos b) ^ 2 = 2 - 2 * Real.cos (a - b) := by
    rw [Real.cos_sub]
    linear_combination Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq b
  have h2 := Real.one_sub_sq_div_two_le_cos (x := a - b)
  rw [h1]; linarith

lemma clamp_dist (a b : ℝ) : |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| :=
  (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (by simp) ((abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) le_rfl)))

lemma cut_change (g : V → ℝ) {b : Bd V} (hb : b.1.1 ≠ b.1.2) {S : Conf V} (h : Ok b S) :
    (cut₁ g (mv b S) - cut₁ g S) ^ 2 + (cut₂ g (mv b S) - cut₂ g S) ^ 2 ≤
      3 * (g b.1.2 - g b.1.1) ^ 2 := by
  refine (sin_cos_dist _ _).trans ?_
  unfold angle
  have h1 := clamp_dist (deficit g (mv b S)) (deficit g S)
  rw [deficit_mv g hb h, add_sub_cancel_left] at h1
  have h2 := sq_le_sq' (neg_le_of_abs_le h1) (le_of_abs_le h1)
  rw [sq_abs] at h2
  rw [deficit_mv g hb h, ← mul_sub, mul_pow]
  have h3 : (Real.pi / 2) ^ 2 ≤ 3 := by
    have a := Real.pi_lt_d2
    have b := Real.pi_pos
    nlinarith
  exact mul_le_mul h3 h2 (sq_nonneg _) (by norm_num)

/-- Conditions on the profile of the cutoff: `p` is the region, `D` the pinned set. -/
structure Profile (G : SimpleGraph V) (p D : V → Prop) (g : V → ℝ) (r : ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ g z
  supp : ∀ z, g z ≠ 0 → p z
  edge : ∀ x y, G.Adj x y → p x → ¬p y → g x = 0
  step : ∀ x y, G.Adj x y → |g x - g y| ≤ r
  core : ∀ x, D x → p x ∧ g x = 1 ∧ ∀ y, G.Adj x y → g y = 1

variable {G : SimpleGraph V} [DecidableRel G.Adj] {p D : V → Prop} [DecidablePred p] {g : V → ℝ} {r : ℝ}

lemma eq_of_dp_le {S : Conf V} (h : dp p S ≤ 1) {x y : V} (hx : p x) (hy : p y) (dx : IsDefect S x)
    (dy : IsDefect S y) : x = y :=
  Finset.card_le_one.mp h x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, dx⟩) y
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, dy⟩)

lemma two_le_dp {S : Conf V} {x y : V} (hxy : x ≠ y) (hx : p x) (hy : p y) (dx : IsDefect S x)
    (dy : IsDefect S y) : 2 ≤ dp p S := by
  by_contra h
  exact hxy (eq_of_dp_le (by omega) hx hy dx dy)

lemma deficit_nonpos (hg : Profile G p D g r) {S : Conf V} (h : ∀ z, 0 < g z → ¬Vac z S) :
    deficit g S ≤ 0 := by
  refine Finset.sum_nonpos fun z _ => ?_
  rcases (hg.nonneg z).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos h0.le (by linarith [one_le_occ (h z h0)])

lemma cut_off (hg : Profile G p D g r) {S : Conf V} (h : ∀ z, 0 < g z → ¬Vac z S) :
    cut₁ g S = 0 ∧ cut₂ g S = 1 := by
  have : angle g S = 0 := by
    unfold angle
    rw [max_eq_left (deficit_nonpos hg h), min_eq_right zero_le_one, mul_zero]
  unfold cut₁ cut₂
  rw [this]
  exact ⟨Real.sin_zero, Real.cos_zero⟩

/-- A configuration kept by the cutoff has a vacancy inside the support of the profile. -/
lemma exists_vac (hg : Profile G p D g r) {S : Conf V} (h : cut₁ g S ≠ 0) :
    ∃ z, p z ∧ 0 < g z ∧ Vac z S := by
  by_contra hc
  push Not at hc
  exact h (cut_off hg fun z hz hv => hc z (hg.supp z hz.ne') hz hv).1

/-- If the only defect of the region is a vacancy in the pinned set the multiplier is one. -/
lemma cut₁_eq_one (hg : Profile G p D g r) {S : Conf V} (h : dp p S ≤ 1) {x : V} (hx : D x)
    (hv : Vac x S) : cut₁ g S = 1 := by
  obtain ⟨hpx, hgx, -⟩ := hg.core x hx
  have h1 : deficit g S = 1 := by
    unfold deficit
    rw [Finset.sum_eq_single x]
    · rw [occ_of_vac hv, hgx]; norm_num
    · intro z _ hz
      by_cases h0 : g z = 0
      · rw [h0, zero_mul]
      · have : ¬IsDefect S z := fun hd => hz (eq_of_dp_le h (hg.supp z h0) hpx hd hv.defect)
        rw [occ_of_not_defect this, sub_self, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold cut₁ angle
  rw [h1]
  simp

/-- No vacancy in the pinned set. -/
def NoPin (D : V → Prop) (S : Conf V) : Prop := ∀ x, D x → ¬Vac x S

/-- Hops that change the multiplier between configurations with at most one defect in the region move a
vacancy outside the pinned set. -/
lemma cut_moves (hg : Profile G p D g r) {b : Bd V} {S : Conf V} (hadj : G.Adj b.1.1 b.1.2)
    (h : Ok b S) (h1 : dp p S ≤ 1) (h2 : dp p (mv b S) ≤ 1)
    (hne : (cut₁ g (mv b S) - cut₁ g S) ^ 2 + (cut₂ g (mv b S) - cut₂ g S) ^ 2 ≠ 0) :
    NoPin D S ∧ NoPin D (mv b S) ∧ Heavy p b S ∧ Heavy p (rev b) (mv b S) := by
  have hb := G.ne_of_adj hadj
  have hgne : g b.1.2 ≠ g b.1.1 := by
    intro e
    have := cut_change g hb h
    rw [e, sub_self] at this
    exact hne (le_antisymm (by simpa using this) (by positivity))
  -- both ends lie in the region
  have hp : p b.1.1 ∧ p b.1.2 := by
    by_cases c1 : p b.1.1 <;> by_cases c2 : p b.1.2
    · exact ⟨c1, c2⟩
    · have e1 := hg.edge _ _ hadj c1 c2
      have e2 : g b.1.2 = 0 := by by_contra h0; exact c2 (hg.supp _ h0)
      exact absurd (e2.trans e1.symm) hgne
    · have e1 := hg.edge _ _ hadj.symm c2 c1
      have e2 : g b.1.1 = 0 := by by_contra h0; exact c1 (hg.supp _ h0)
      exact absurd (e1.trans e2.symm) hgne
    · have e1 : g b.1.2 = 0 := by by_contra h0; exact c2 (hg.supp _ h0)
      have e2 : g b.1.1 = 0 := by by_contra h0; exact c1 (hg.supp _ h0)
      exact absurd (e1.trans e2.symm) hgne
  obtain ⟨f1, f2, f3⟩ := defect_flip hb h
  -- one of the ends is the defect
  have hone : ¬(IsDefect S b.1.1 ∧ IsDefect S b.1.2) := fun hd => hb (eq_of_dp_le h1 hp.1 hp.2 hd.1 hd.2)
  have hsome : IsDefect S b.1.1 ∨ IsDefect S b.1.2 := by
    by_contra hd
    push Not at hd
    exact hb (eq_of_dp_le h2 hp.1 hp.2 (f1.mpr hd.1) (f2.mpr hd.2))
  -- some vacancy is present, otherwise nothing changes
  have hvac : (∃ z, p z ∧ Vac z S) ∨ ∃ z, p z ∧ Vac z (mv b S) := by
    by_contra hd
    push Not at hd
    obtain ⟨a1, a2⟩ := cut_off hg (S := S) fun z hz => hd.1 z (hg.supp z hz.ne')
    obtain ⟨a3, a4⟩ := cut_off hg (S := mv b S) fun z hz => hd.2 z (hg.supp z hz.ne')
    exact hne (by rw [a1, a2, a3, a4]; norm_num)
  have hD : ∀ x y, G.Adj x y → D x → g x = g y := fun x y hxy hx => by
    obtain ⟨-, e1, e2⟩ := hg.core x hx
    rw [e1, e2 y hxy]
  have hDS : NoPin D S := by
    intro x hx hv
    have hpx := (hg.core x hx).1
    rcases hsome with hd | hd
    · have := eq_of_dp_le h1 hpx hp.1 hv.defect hd
      subst this
      exact hgne (hD _ _ hadj hx).symm
    · have := eq_of_dp_le h1 hpx hp.2 hv.defect hd
      subst this
      exact hgne (hD _ _ hadj.symm hx)
  have hDS' : NoPin D (mv b S) := by
    intro x hx hv
    have hpx := (hg.core x hx).1
    have hs' : IsDefect (mv b S) b.1.1 ∨ IsDefect (mv b S) b.1.2 := by
      rw [f1, f2]; tauto
    rcases hs' with hd | hd
    · have := eq_of_dp_le h2 hpx hp.1 hv.defect hd
      subst this
      exact hgne (hD _ _ hadj hx).symm
    · have := eq_of_dp_le h2 hpx hp.2 hv.defect hd
      subst this
      exact hgne (hD _ _ hadj.symm hx)
  refine ⟨hDS, hDS', ?_, ?_⟩
  · unfold Heavy; tauto
  · unfold Heavy rev
    simp only
    rw [f1, f2]; tauto

/-- Across the boundary the localized vector connects only configurations with two defects. -/
lemma cut_cross (hg : Profile G p D g r) {b : Bd V} {S : Conf V} (hc : ECross G p b) (h : Ok b S)
    (h1 : cut₁ g S ≠ 0) (h2 : cut₁ g (mv b S) ≠ 0) : 2 ≤ dp p S ∨ 2 ≤ dp p (mv b S) := by
  have hb := G.ne_of_adj hc.1
  -- an end of the bond in the region has profile zero
  have hz1 : p b.1.1 → g b.1.1 = 0 := fun hp => hg.edge _ _ hc.1 hp fun hq => hc.2 (iff_of_true hp hq)
  have hz2 : p b.1.2 → g b.1.2 = 0 := fun hp =>
    hg.edge _ _ hc.1.symm hp fun hq => hc.2 (iff_of_true hq hp)
  have key : ∀ T : Conf V, cut₁ g T ≠ 0 →
      ((p b.1.1 ∧ IsDefect T b.1.1) ∨ (p b.1.2 ∧ IsDefect T b.1.2)) → 2 ≤ dp p T := by
    intro T hT hd
    obtain ⟨z, hz, hgz, hv⟩ := exists_vac hg hT
    rcases hd with hd | hd
    · exact two_le_dp (fun e => by rw [e, hz1 hd.1] at hgz; exact lt_irrefl _ hgz) hz hd.1 hv.defect hd.2
    · exact two_le_dp (fun e => by rw [e, hz2 hd.1] at hgz; exact lt_irrefl _ hgz) hz hd.1 hv.defect hd.2
  rcases heavy_or hb h (eCross_touch b hc).2 with hh | hh
  · exact Or.inl (key S h1 hh)
  · exact Or.inr (key _ h2 hh.symm)

end HubbardCoexistence.Phys.Pin
