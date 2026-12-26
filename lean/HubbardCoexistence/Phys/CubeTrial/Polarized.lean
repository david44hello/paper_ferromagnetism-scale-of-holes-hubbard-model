-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Tensor
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Polarized trial states with one vacancy per region

The sites carry labels in `Fin h`. The trial state is fully polarized, has exactly one vacancy in every
label class, and its amplitude is the product of the values of a nonnegative function `u` at the
vacancies. With a sign rule that compares labels first, all vacancy signs inside a class are `+1`, and
a vacancy that leaves its class has amplitude zero.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.CubeTrial

open scoped BigOperators InnerProductSpace

section Hop

variable {W : Type*} [Fintype W] [DecidableEq W]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The hopping form as a sum over vacancy moves. -/
theorem qf_tjHopMat_eq (s : SignRule W) (G : SimpleGraph W) [DecidableRel G.Adj] (ψ : TJConf W → H) :
    qf (tjHopMat s G) ψ = -∑ η, ∑ x, ∑ y,
      if G.Adj x y ∧ η x = none ∧ η y ≠ none then
        holeSign s x y η * ⟪ψ (swapAt x y η), ψ η⟫_ℝ else 0 := by
  unfold qf tjHopMat
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (swapAt x y η)]
  · by_cases hc : G.Adj x y ∧ η x = none ∧ η y ≠ none
    · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2.1, hc.2.2, rfl⟩]
    · rw [ite_eq_right hc, ite_eq_right fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩, zero_mul]
  · intro η' _ hne
    rw [ite_eq_right fun h => hne h.2.2.2, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [DecidableEq W] in
theorem mem_holes {η : TJConf W} {x : W} : x ∈ holes η ↔ η x = none := by simp [holes]

/-- The vacancies after a vacancy moves from `x` to `y`. -/
theorem holes_swapAt {η : TJConf W} {x y : W} (hx : η x = none) (hy : η y ≠ none) :
    holes (swapAt x y η) = insert y ((holes η).erase x) := by
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  ext z
  rw [mem_holes, Finset.mem_insert, Finset.mem_erase, mem_holes]
  unfold swapAt
  rw [Function.comp_apply]
  by_cases hzx : z = x
  · subst hzx
    rw [Equiv.swap_apply_left]
    exact ⟨fun h => absurd h hy, fun h => h.elim (fun e => absurd e hxy) fun e => absurd rfl e.1⟩
  · by_cases hzy : z = y
    · subst hzy
      rw [Equiv.swap_apply_right]
      exact ⟨fun _ => Or.inl rfl, fun _ => hx⟩
    · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
      exact ⟨fun h => Or.inr ⟨hzx, h⟩, fun h => h.elim (fun e => absurd e hzy) fun e => e.2⟩

end Hop

section Trial

variable {W : Type*} [Fintype W] [DecidableEq W] {h : ℕ}

/-- The sign rule that compares labels first and the enumeration second. -/
def labelSign (lab : W → Fin h) : SignRule W where
  sgn k i := if toLex (lab k, Fintype.equivFin W k) < toLex (lab i, Fintype.equivFin W i) then -1 else 1
  sq_one k i := by split_ifs <;> norm_num
  anti k i hki := by
    have hne : toLex (lab k, Fintype.equivFin W k) ≠ toLex (lab i, Fintype.equivFin W i) := by
      intro e
      exact hki ((Fintype.equivFin W).injective (congrArg Prod.snd (toLex.injective e)))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_left hlt, ite_eq_right (not_lt_of_gt hlt)]; norm_num
    · rw [ite_eq_left hgt, ite_eq_right (not_lt_of_gt hgt)]

omit [DecidableEq W] in
theorem labelSign_congr (lab : W → Fin h) {z x y : W} (hzx : lab z ≠ lab x) (hxy : lab y = lab x) :
    (labelSign lab).sgn z y = (labelSign lab).sgn z x := by
  have key : ∀ w, lab z ≠ lab w →
      ((toLex (lab z, Fintype.equivFin W z) < toLex (lab w, Fintype.equivFin W w)) ↔ lab z < lab w) := by
    intro w hw
    rw [Prod.Lex.toLex_lt_toLex]
    exact ⟨fun h => h.elim id fun e => absurd e.1 hw, Or.inl⟩
  unfold labelSign
  simp only [key x hzx, key y fun e => hzx (e.trans hxy)]
  rw [hxy]

/-- Polarized configurations with one vacancy in each label class. -/
def PolGood (lab : W → Fin h) (η : TJConf W) : Prop :=
  (holes η).card = h ∧ Set.InjOn lab (holes η : Set W) ∧ ∀ x, η x ≠ some 1

open Classical in
/-- Product amplitude on the polarized configurations. -/
def polTrial (lab : W → Fin h) (u : W → ℝ) (η : TJConf W) : ℝ :=
  if PolGood lab η then ∏ x ∈ holes η, u x else 0

omit [Fintype W] in
theorem swapAt_ne_up {x y : W} {η : TJConf W} (hη : ∀ z, η z ≠ some 1) (z : W) :
    swapAt x y η z ≠ some 1 := hη _

/-- A move inside a label class. -/
theorem polTrial_swap_same {lab : W → Fin h} {u : W → ℝ} {η : TJConf W} (hη : PolGood lab η) {x y : W}
    (hx : η x = none) (hy : η y ≠ none) (hl : lab y = lab x) :
    polTrial lab u (swapAt x y η) = u y * ∏ z ∈ (holes η).erase x, u z := by
  have hyn : y ∉ (holes η).erase x := fun hm => hy (mem_holes.mp (Finset.mem_of_mem_erase hm))
  have hgood : PolGood lab (swapAt x y η) := by
    refine ⟨?_, ?_, swapAt_ne_up hη.2.2⟩
    · rw [holes_swapAt hx hy, Finset.card_insert_of_notMem hyn,
        Finset.card_erase_add_one (mem_holes.mpr hx), hη.1]
    · rw [holes_swapAt hx hy, Finset.coe_insert, Set.injOn_insert (by exact_mod_cast hyn)]
      refine ⟨hη.2.1.mono (by exact_mod_cast Finset.erase_subset _ _), ?_⟩
      rintro ⟨z, hz, hzy⟩
      have hz' : z ∈ (holes η).erase x := by exact_mod_cast hz
      rw [Finset.mem_erase] at hz'
      exact hz'.1 (hη.2.1 (by exact_mod_cast hz'.2) (by exact_mod_cast mem_holes.mpr hx)
        (hzy.trans hl))
  unfold polTrial
  rw [ite_eq_left hgood, holes_swapAt hx hy, Finset.prod_insert hyn]

/-- A move into another label class. -/
theorem polTrial_swap_other {lab : W → Fin h} {u : W → ℝ} {η : TJConf W} (hη : PolGood lab η) {x y : W}
    (hx : η x = none) (hy : η y ≠ none) (hl : lab y ≠ lab x) :
    polTrial lab u (swapAt x y η) = 0 := by
  unfold polTrial
  rw [ite_eq_right]
  intro hg
  have himg : (holes η).image lab = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hη.2.1, hη.1, Fintype.card_fin]
  obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ (lab y))
  have hzx : z ≠ x := fun e => hl (by rw [← hzy, e])
  have hzy' : z ≠ y := fun e => hy (e ▸ mem_holes.mp hz)
  refine hzy' (hg.2.1 ?_ ?_ hzy)
  · rw [holes_swapAt hx hy]
    exact_mod_cast Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hz⟩)
  · rw [holes_swapAt hx hy]
    exact_mod_cast Finset.mem_insert_self _ _

theorem holeSign_label {lab : W → Fin h} {η : TJConf W} (hη : PolGood lab η) {x y : W}
    (hx : η x = none) (hl : lab y = lab x) : holeSign (labelSign lab) x y η = 1 := by
  unfold holeSign
  refine Finset.prod_eq_one fun z hz => ?_
  rw [Finset.mem_erase] at hz
  have hzx : lab z ≠ lab x := fun e =>
    hz.1 (hη.2.1 (by exact_mod_cast hz.2) (by exact_mod_cast mem_holes.mpr hx) e)
  rw [labelSign_congr lab hzx hl, (labelSign lab).sq_one]

/-- All moves of one vacancy. -/
theorem polTrial_hop_sum (G : SimpleGraph W) [DecidableRel G.Adj] {lab : W → Fin h} {u : W → ℝ}
    {η : TJConf W} (hη : PolGood lab η) {x : W} (hx : η x = none) :
    (∑ y, if G.Adj x y ∧ η x = none ∧ η y ≠ none then
        holeSign (labelSign lab) x y η * polTrial lab u (swapAt x y η) else 0) =
      (∑ y, if G.Adj x y ∧ lab y = lab x then u y else 0) * ∏ z ∈ (holes η).erase x, u z := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases ha : G.Adj x y
  · by_cases hl : lab y = lab x
    · have hy : η y ≠ none := fun e => G.ne_of_adj ha
        (hη.2.1 (by exact_mod_cast mem_holes.mpr hx) (by exact_mod_cast mem_holes.mpr e) hl.symm)
      rw [ite_eq_left ⟨ha, hx, hy⟩, ite_eq_left ⟨ha, hl⟩, holeSign_label hη hx hl, one_mul,
        polTrial_swap_same hη hx hy hl]
    · rw [ite_eq_right (c := G.Adj x y ∧ lab y = lab x) fun e => hl e.2, zero_mul]
      split_ifs with hc
      · rw [polTrial_swap_other hη hx hc.2.2 hl, mul_zero]
      · rfl
  · rw [ite_eq_right fun e => ha e.1, ite_eq_right fun e => ha e.1, zero_mul]

omit [DecidableEq W] in
theorem polTrial_nonneg {lab : W → Fin h} {u : W → ℝ} (hu : ∀ x, 0 ≤ u x) (η : TJConf W) :
    0 ≤ polTrial lab u η := by
  unfold polTrial
  split_ifs
  · exact Finset.prod_nonneg fun x _ => hu x
  · exact le_rfl

/-- The total amplitude flowing out of a polarized configuration. -/
theorem polTrial_flow (G : SimpleGraph W) [DecidableRel G.Adj] {lab : W → Fin h} {u : W → ℝ} {lam : ℝ}
    (hu : ∀ x, 0 ≤ u x)
    (heig : ∀ x, lam * u x ≤ ∑ y, if G.Adj x y ∧ lab y = lab x then u y else 0) {η : TJConf W}
    (hη : PolGood lab η) :
    lam * h * polTrial lab u η ≤ ∑ x, ∑ y, if G.Adj x y ∧ η x = none ∧ η y ≠ none then
        holeSign (labelSign lab) x y η * polTrial lab u (swapAt x y η) else 0 := by
  have h0 : ∀ x, x ∉ holes η → (∑ y, if G.Adj x y ∧ η x = none ∧ η y ≠ none then
        holeSign (labelSign lab) x y η * polTrial lab u (swapAt x y η) else 0) = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun y _ => ite_eq_right fun e => hx (mem_holes.mpr e.2.1)
  rw [← Finset.sum_subset (Finset.subset_univ (holes η)) fun x _ hx => h0 x hx]
  have hval : polTrial lab u η = ∏ x ∈ holes η, u x := ite_eq_left hη
  have h1 : ∀ x ∈ holes η, lam * polTrial lab u η ≤ ∑ y, if G.Adj x y ∧ η x = none ∧ η y ≠ none then
        holeSign (labelSign lab) x y η * polTrial lab u (swapAt x y η) else 0 := by
    intro x hx
    rw [polTrial_hop_sum G hη (mem_holes.mp hx), hval, ← Finset.mul_prod_erase _ _ hx, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (heig x) (Finset.prod_nonneg fun z _ => hu z)
  calc lam * h * polTrial lab u η = ∑ x ∈ holes η, lam * polTrial lab u η := by
        rw [Finset.sum_const, hη.1, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum h1

/-- A polarized state has no singlets. -/
theorem qf_exchange_polTrial (G : SimpleGraph W) [DecidableRel G.Adj] (lab : W → Fin h) (u : W → ℝ) :
    qf (exchangeMat G) (polTrial lab u) = 0 := by
  unfold qf
  refine Finset.sum_eq_zero fun η' _ => Finset.sum_eq_zero fun η _ => ?_
  by_cases hη : PolGood lab η
  · have hz : exchangeMat G η' η = 0 := by
      unfold exchangeMat
      rw [Finset.sum_eq_zero, mul_zero]
      intro x _
      refine Finset.sum_eq_zero fun y _ => ?_
      split_ifs with hadj
      · unfold singletMat
        split_ifs with h1 h2 h3 h3 <;> try norm_num
        · exact h3 (by rw [h2]; exact (swapAt_eq_self h1 hη.2.2).symm)
        · exact h2 (by rw [h3]; exact swapAt_eq_self h1 hη.2.2)
      · rfl
    rw [hz, zero_mul]
  · have : polTrial lab u η = 0 := ite_eq_right hη
    rw [this, inner_zero_right, mul_zero]
where
  swapAt_eq_self {x y : W} {η : TJConf W} (h1 : η x ≠ none ∧ η y ≠ none) (h2 : ∀ z, η z ≠ some 1) :
      swapAt x y η = η := by
    have hup : ∀ z, η z ≠ none → η z = some 0 := by
      intro z hz
      obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.mp hz
      have h1' := h2 z
      rw [hσ] at h1' ⊢
      fin_cases σ
      · rfl
      · exact absurd rfl h1'
    funext z
    unfold swapAt
    rw [Function.comp_apply]
    by_cases hzx : z = x
    · subst hzx; rw [Equiv.swap_apply_left, hup _ h1.1, hup _ h1.2]
    · by_cases hzy : z = y
      · subst hzy; rw [Equiv.swap_apply_right, hup _ h1.1, hup _ h1.2]
      · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]

/-- The configuration with vacancies exactly at the representatives `r i`. -/
theorem polTrial_pos {lab : W → Fin h} {u : W → ℝ} (r : Fin h → W) (hr : ∀ i, lab (r i) = i)
    (hur : ∀ i, 0 < u (r i)) : ∃ η : TJConf W, 0 < polTrial lab u η := by
  have hinj : Function.Injective r := fun i j e => by rw [← hr i, ← hr j, e]
  let η : TJConf W := fun x => if x ∈ Finset.univ.image r then none else some 0
  have hh : holes η = Finset.univ.image r := by
    ext x
    rw [mem_holes]
    change (if x ∈ Finset.univ.image r then none else some 0) = none ↔ _
    by_cases hx : x ∈ Finset.univ.image r
    · simp only [hx, ite_true]
    · simp only [hx, ite_false, reduceCtorEq]
  have hgood : PolGood lab η := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hh, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · rw [hh]
      intro x hx y hy e
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      rw [hr, hr] at e
      rw [e]
    · intro x
      change (if x ∈ Finset.univ.image r then none else some 0) ≠ some 1
      split_ifs <;> simp
  refine ⟨η, ?_⟩
  unfold polTrial
  rw [ite_eq_left hgood, hh]
  refine Finset.prod_pos fun x hx => ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact hur i

/-- Energy of the polarized trial state: `lam` per vacancy, when `u` is a nonnegative subsolution of the
adjacency operator inside the label classes. -/
theorem eTJ_le_polarized (G : SimpleGraph W) [DecidableRel G.Adj] (J : ℝ) (lab : W → Fin h) (u : W → ℝ)
    (lam : ℝ) (hu : ∀ x, 0 ≤ u x) (r : Fin h → W) (hr : ∀ i, lab (r i) = i) (hur : ∀ i, 0 < u (r i))
    (heig : ∀ x, lam * u x ≤ ∑ y, if G.Adj x y ∧ lab y = lab x then u y else 0) :
    eTJ G J h ≤ -(lam * h) := by
  unfold eTJ
  rw [bot_tjMat_sign (stdSign W) (labelSign lab)]
  have hsupp : SuppOn (fun η : TJConf W => (holes η).card = h) (polTrial lab u) :=
    fun η hη => ite_eq_right fun hg => hη hg.1
  have hpos : 0 < nsq (polTrial lab u) := by
    obtain ⟨η, hη⟩ := polTrial_pos (lab := lab) r hr hur
    refine lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hη.ne') 2 : 0 < ‖polTrial lab u η‖ ^ 2) ?_
    exact Finset.single_le_sum (f := fun s => ‖polTrial lab u s‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ η)
  refine bot_le_of_trial hsupp hpos ?_
  have h1 : qf (tjMat (labelSign lab) G J) (polTrial lab u) =
      qf (tjHopMat (labelSign lab) G) (polTrial lab u) := by
    unfold tjMat
    rw [qf_sub_mat, qf_mul_mat, qf_exchange_polTrial, mul_zero, sub_zero]
  rw [h1, qf_tjHopMat_eq, neg_mul, neg_le_neg_iff]
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun η _ => ?_
  by_cases hη : PolGood lab η
  · have h2 := mul_le_mul_of_nonneg_right (polTrial_flow G hu heig hη)
      (polTrial_nonneg (lab := lab) hu η)
    rw [Real.norm_eq_abs, sq_abs]
    refine le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq ?_))
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · simp only [RCLike.inner_apply, conj_trivial]; ring
    · rw [zero_mul]
  · have h0 : polTrial lab u η = 0 := ite_eq_right hη
    simp [h0]

end Trial

end HubbardCoexistence.Phys.CubeTrial
