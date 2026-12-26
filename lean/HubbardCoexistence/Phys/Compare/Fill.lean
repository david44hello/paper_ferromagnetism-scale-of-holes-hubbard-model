-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Kinetic
public import HubbardCoexistence.Phys.Compare.Push
import Mathlib

/-! # Filling one vacancy of the projected model -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Compare

open scoped BigOperators InnerProductSpace

variable {V : Type*} [DecidableEq V]

/-! ### Exchange of the contents of two sites -/

lemma swapAt_left (x y : V) (η : TJConf V) : swapAt x y η x = η y := by simp [swapAt]

lemma swapAt_right (x y : V) (η : TJConf V) : swapAt x y η y = η x := by simp [swapAt]

lemma swapAt_of_ne {x y z : V} (η : TJConf V) (hx : z ≠ x) (hy : z ≠ y) : swapAt x y η z = η z := by
  simp [swapAt, Equiv.swap_apply_of_ne_of_ne hx hy]

lemma swapAt_swapAt (x y : V) (η : TJConf V) : swapAt x y (swapAt x y η) = η := by
  funext z; simp [swapAt]

lemma swapAt_update {x y i : V} (hx : i ≠ x) (hy : i ≠ y) (η : TJConf V) (a : Option (Fin 2)) :
    swapAt x y (Function.update η i a) = Function.update (swapAt x y η) i a := by
  funext z
  by_cases hzi : z = i
  · subst hzi; rw [swapAt_of_ne _ hx hy]; simp
  · rw [Function.update_of_ne hzi]
    unfold swapAt
    simp only [Function.comp_apply]
    rw [Function.update_of_ne]
    intro h
    exact hzi ((Equiv.swap x y).injective (h.trans (Equiv.swap_apply_of_ne_of_ne hx hy).symm))

lemma update_inj_of_none {η η' : TJConf V} {i : V} {a : Option (Fin 2)} (h : η i = none)
    (h' : η' i = none) : Function.update η' i a = Function.update η i a ↔ η' = η := by
  constructor
  · intro e
    funext z
    by_cases hz : z = i
    · subst hz; rw [h, h']
    · simpa [hz] using congrFun e z
  · rintro rfl; rfl

variable [Fintype V]

omit [DecidableEq V] in
@[simp] lemma mem_holes {η : TJConf V} {x : V} : x ∈ holes η ↔ η x = none := by simp [holes]

lemma holes_update {η : TJConf V} {i : V} {σ : Fin 2} :
    holes (Function.update η i (some σ)) = (holes η).erase i := by
  ext z
  by_cases hz : z = i <;> simp [hz]

lemma holes_swapAt {x y : V} {η : TJConf V} (hx : η x = none) (hy : η y ≠ none) :
    holes (swapAt x y η) = insert y ((holes η).erase x) := by
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  ext z
  by_cases hzx : z = x
  · subst hzx; simp [swapAt_left, hy, hxy]
  · by_cases hzy : z = y
    · subst hzy; simp [swapAt_right, hx]
    · simp [swapAt_of_ne _ hzx hzy, hzx, hzy]

lemma holes_swapAt_occ {x y : V} {η : TJConf V} (hx : η x ≠ none) (hy : η y ≠ none) :
    holes (swapAt x y η) = holes η := by
  ext z
  by_cases hzx : z = x
  · subst hzx; simp [swapAt_left, hx, hy]
  · by_cases hzy : z = y
    · subst hzy; simp [swapAt_right, hx, hy]
    · simp [swapAt_of_ne _ hzx hzy]

lemma card_holes_swapAt {x y : V} {η : TJConf V} (hx : η x = none) (hy : η y ≠ none) :
    (holes (swapAt x y η)).card = (holes η).card := by
  rw [holes_swapAt hx hy, Finset.card_insert_of_notMem (by simp [hy]), Finset.card_erase_of_mem (by simp [hx])]
  have : 0 < (holes η).card := Finset.card_pos.mpr ⟨x, by simp [hx]⟩
  omega

lemma abs_holeSign (s : SignRule V) (x y : V) (η : TJConf V) : |holeSign s x y η| ≤ 1 := by
  unfold holeSign
  rw [Finset.abs_prod]
  refine (Finset.prod_eq_one fun z _ => ?_).le
  have h : ∀ k i, |s.sgn k i| = 1 := fun k i => by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, sq, s.sq_one, one_pow]
  rw [abs_mul, h, h, one_mul]

/-- A vacancy hop conserves the number of vacancies, and so does the exchange. -/
lemma tjMat_eq_zero (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ)
    (η' η : TJConf V) (h : (holes η').card ≠ (holes η).card) : tjMat s G J η' η = 0 := by
  have h1 : tjHopMat s G η' η = 0 := by
    unfold tjHopMat
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ite_eq_right ?_
    rintro ⟨_, hx, hy, rfl⟩
    exact h (card_holes_swapAt hx hy)
  have h2 : exchangeMat G η' η = 0 := by
    unfold exchangeMat
    rw [Finset.sum_eq_zero, mul_zero]
    refine fun x _ => Finset.sum_eq_zero fun y _ => ?_
    split_ifs
    · unfold singletMat
      split_ifs with hocc h3 h4 h4
      · exact absurd (by rw [h3]) h
      · exact absurd (by rw [h3]) h
      · exact absurd (by rw [h4, holes_swapAt_occ hocc.1 hocc.2]) h
      · simp
      · rfl
    · rfl
  rw [tjMat, h1, h2]; simp

/-! ### The singlet projection is nonnegative -/

section Nonneg

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma qf_singletMat_nonneg (x y : V) (χ : TJConf V → H) : 0 ≤ qf (singletMat x y) χ := by
  let O : TJConf V → Prop := fun η => η x ≠ none ∧ η y ≠ none
  have e1 : qf (singletMat x y) χ =
      ∑ η, if O η then (‖χ η‖ ^ 2 - ⟪χ (swapAt x y η), χ η⟫_ℝ) / 2 else 0 := by
    unfold qf
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    unfold singletMat
    by_cases hO : O η
    · have hO' : η x ≠ none ∧ η y ≠ none := hO
      simp only [hO', hO, ite_true, and_self, ne_eq, not_false_eq_true]
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
        zero_mul]
      simp
    · have hO' : ¬(η x ≠ none ∧ η y ≠ none) := hO
      simp only [hO', hO, ite_false, zero_mul, Finset.sum_const_zero]
  have hsw : ∀ η, O (swapAt x y η) ↔ O η := fun η => by
    simp only [O, swapAt_left, swapAt_right]; exact and_comm
  let sw : TJConf V ≃ TJConf V := ⟨swapAt x y, swapAt x y, swapAt_swapAt x y, swapAt_swapAt x y⟩
  have e2 : ∑ η, (if O η then ‖χ (swapAt x y η)‖ ^ 2 else 0) = ∑ η, if O η then ‖χ η‖ ^ 2 else 0 := by
    rw [← sw.sum_comp fun η => if O η then ‖χ η‖ ^ 2 else 0]
    refine Finset.sum_congr rfl fun η _ => ?_
    have : sw η = swapAt x y η := rfl
    rw [this]
    simp only [hsw]
  have e3 : 0 ≤ ∑ η, if O η then ‖χ (swapAt x y η) - χ η‖ ^ 2 else 0 :=
    Finset.sum_nonneg fun η _ => by split_ifs <;> positivity
  have e4 : ∑ η, (if O η then ‖χ (swapAt x y η) - χ η‖ ^ 2 else 0) =
      ∑ η, (if O η then ‖χ (swapAt x y η)‖ ^ 2 else 0) + ∑ η, (if O η then ‖χ η‖ ^ 2 else 0)
        - 2 * ∑ η, (if O η then ⟪χ (swapAt x y η), χ η⟫_ℝ else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun η _ => ?_
    split_ifs
    · rw [norm_sub_sq_real]; ring
    · simp
  have e5 : qf (singletMat x y) χ = ((∑ η, if O η then ‖χ η‖ ^ 2 else 0) -
      ∑ η, (if O η then ⟪χ (swapAt x y η), χ η⟫_ℝ else 0)) / 2 := by
    rw [e1, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun η _ => ?_
    split_ifs <;> simp
  rw [e5]
  linarith

end Nonneg

lemma qf_exchangeMat {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : TJConf V → H) :
    qf (exchangeMat G) χ =
      (1 / 2) * ∑ x, ∑ y, if G.Adj x y then qf (singletMat x y) χ else 0 := by
  have : (exchangeMat G : TJConf V → TJConf V → ℝ) = fun η' η =>
      (1 / 2) * ∑ x : V, ∑ y : V, if G.Adj x y then singletMat x y η' η else 0 := rfl
  rw [this, qf_mul_mat, qf_sum_mat]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [qf_sum_mat]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rfl
  · simp [qf]

lemma qf_tjMat {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (s : SignRule V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) (χ : TJConf V → H) :
    qf (tjMat s G J) χ = qf (tjHopMat s G) χ - J * qf (exchangeMat G) χ := by
  rw [← qf_mul_mat, ← qf_sub_mat]
  rfl

/-! ### Row sums -/

lemma card_pairs_le {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ) (A : Finset V) :
    (Finset.univ.filter fun b : V × V => b.1 ∈ A ∧ G.Adj b.1 b.2).card ≤ Δ * A.card := by
  refine Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst) (t := A) (fun b hb => ?_) Δ fun x _ => ?_
  · exact (Finset.mem_filter.mp hb).2.1
  · refine le_trans (Finset.card_le_card_of_injOn Prod.snd (t := Finset.univ.filter fun y => G.Adj x y)
      ?_ ?_) (hG x)
    · rintro ⟨x', y⟩ h
      simp at h ⊢
      obtain ⟨⟨_, h⟩, rfl⟩ := h
      exact h
    · rintro ⟨x', y⟩ h ⟨x'', y'⟩ h' e
      simp at h h' e ⊢
      exact ⟨h.2.trans h'.2.symm, e⟩

lemma card_pairs_le' {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ) (A : Finset V) :
    (Finset.univ.filter fun b : V × V => b.2 ∈ A ∧ G.Adj b.1 b.2).card ≤ Δ * A.card := by
  refine le_trans (le_of_eq ?_) (card_pairs_le hG A)
  refine Finset.card_bij (fun b _ => (b.2, b.1)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ h; simp at h ⊢; exact ⟨h.1, h.2.symm⟩
  · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h; simp at h ⊢; exact ⟨h.2, h.1⟩
  · rintro ⟨x, y⟩ h
    refine ⟨(y, x), ?_, rfl⟩
    simp at h ⊢; exact ⟨h.1, h.2.symm⟩

lemma tjHopMat_eq_pairs (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] :
    (tjHopMat s G : TJConf V → TJConf V → ℝ) = fun η' η => -∑ b : V × V,
      if G.Adj b.1 b.2 ∧ η b.1 = none ∧ η b.2 ≠ none ∧ η' = swapAt b.1 b.2 η
        then holeSign s b.1 b.2 η else 0 := by
  funext η' η
  rw [Fintype.sum_prod_type]
  rfl

lemma abs_qf_tjHop_le (s : SignRule V) {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hG : DegLe G Δ) (φ : TJConf V → ℝ) :
    |qf (tjHopMat s G) φ| ≤ ∑ η, (Δ * (holes η).card : ℝ) * ‖φ η‖ ^ 2 := by
  rw [tjHopMat_eq_pairs, qf_neg_mat, abs_neg]
  have key := abs_qf_family_le
    (p := fun (b : V × V) η' η => G.Adj b.1 b.2 ∧ η b.1 = none ∧ η b.2 ≠ none ∧ η' = swapAt b.1 b.2 η)
    (a := fun b η => holeSign s b.1 b.2 η) (fun b η => abs_holeSign s _ _ _)
    (F := fun b => swapAt b.1 b.2) (F' := fun b => swapAt b.1 b.2)
    (q := fun b η => b.1 ∈ holes η ∧ G.Adj b.1 b.2) (q' := fun b η => b.2 ∈ holes η ∧ G.Adj b.1 b.2)
    (by
      rintro b η' η ⟨h1, h2, _, h4⟩
      exact ⟨h4, by simpa using h2, h1⟩)
    (by
      rintro b η' η ⟨h1, h2, _, rfl⟩
      exact ⟨(swapAt_swapAt _ _ _).symm, by simpa [swapAt_right] using h2, h1⟩)
    (fun η => (Δ * (holes η).card : ℝ))
    (fun η => by exact_mod_cast card_pairs_le hG (holes η))
    (fun η => by exact_mod_cast card_pairs_le' hG (holes η)) φ
  exact key

/-! ### Filling one vacancy -/

/-- Sign that undoes the removal of the vacancy `i`. -/
def fillGauge (s : SignRule V) (i : V) (η : TJConf V) : ℝ := ∏ z ∈ holes η, s.sgn i z

omit [DecidableEq V] in
lemma fillGauge_sq (s : SignRule V) (i : V) (η : TJConf V) : fillGauge s i η * fillGauge s i η = 1 := by
  unfold fillGauge
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun z _ => s.sq_one i z

lemma fillGauge_swap (s : SignRule V) (i : V) {x y : V} {η : TJConf V} (hx : η x = none)
    (hy : η y ≠ none) : fillGauge s i (swapAt x y η) * fillGauge s i η = s.sgn i x * s.sgn i y := by
  unfold fillGauge
  rw [holes_swapAt hx hy, Finset.prod_insert (by simp [hy]),
    ← Finset.mul_prod_erase (holes η) _ (show x ∈ holes η by simp [hx])]
  have : (∏ z ∈ (holes η).erase x, s.sgn i z) * (∏ z ∈ (holes η).erase x, s.sgn i z) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun z _ => s.sq_one i z
  linear_combination (s.sgn i x * s.sgn i y) * this

lemma holeSign_update (s : SignRule V) {i x y : V} {η : TJConf V} (hi : η i = none) (hx : i ≠ x) :
    holeSign s x y η =
      s.sgn i x * s.sgn i y * holeSign s x y (Function.update η i (some 0)) := by
  unfold holeSign
  rw [holes_update, Finset.erase_right_comm, Finset.mul_prod_erase ((holes η).erase x)
    (fun z => s.sgn z x * s.sgn z y) (by simp [hx, hi])]

/-- Multiplier of the filling map. -/
def fillCoef (s : SignRule V) (c : TJConf V × V) : ℝ := if c.1 c.2 = none then fillGauge s c.2 c.1 else 0

/-- The filling map. -/
def fillMap (c : TJConf V × V) : TJConf V := Function.update c.1 c.2 (some 0)

lemma fill_hop_entry (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] (i : V)
    (η' η : TJConf V) :
    fillCoef s (η', i) * fillCoef s (η, i) * tjHopMat s G (fillMap (η', i)) (fillMap (η, i)) =
      -∑ x : V, ∑ y : V, if G.Adj x y ∧ η x = none ∧ η y ≠ none ∧ η' = swapAt x y η then
        (if η i = none ∧ i ≠ x then holeSign s x y η else 0) else 0 := by
  unfold fillCoef fillMap tjHopMat
  simp only [mul_neg, neg_inj]
  by_cases hi : η i = none
  swap
  · simp only [hi, ite_false, mul_zero, zero_mul, false_and, ite_self, Finset.sum_const_zero]
  by_cases hi' : η' i = none
  swap
  · simp only [hi', ite_false, zero_mul]
    symm
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases h : G.Adj x y ∧ η x = none ∧ η y ≠ none ∧ η' = swapAt x y η
    · rw [ite_eq_left h]
      obtain ⟨_, _, hy, rfl⟩ := h
      refine ite_eq_right ?_
      rintro ⟨_, hix⟩
      have hiy : i ≠ y := fun e => hy (e ▸ hi)
      rw [swapAt_of_ne _ hix hiy] at hi'
      exact hi' hi
    · rw [ite_eq_right h]
  simp only [hi, hi', ite_true, true_and]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hix : i = x
  · subst hix; simp
  by_cases hiy : i = y
  · subst hiy
    rw [ite_eq_right, ite_eq_right, mul_zero]
    · rintro ⟨_, _, h, _⟩; exact h hi
    · rintro ⟨_, h1, _, h2⟩
      have := congrFun h2 i
      rw [swapAt_right, h1] at this
      simp at this
  have hcond : (G.Adj x y ∧ Function.update η i (some 0) x = none ∧ Function.update η i (some 0) y ≠ none ∧
      Function.update η' i (some 0) = swapAt x y (Function.update η i (some 0))) ↔
      (G.Adj x y ∧ η x = none ∧ η y ≠ none ∧ η' = swapAt x y η) := by
    rw [swapAt_update hix hiy, update_inj_of_none (by rw [swapAt_of_ne _ hix hiy, hi]) hi',
      Function.update_of_ne (Ne.symm hix), Function.update_of_ne (Ne.symm hiy)]
  by_cases h : G.Adj x y ∧ η x = none ∧ η y ≠ none ∧ η' = swapAt x y η
  · rw [ite_eq_left (hcond.mpr h), ite_eq_left h, ite_eq_left hix, holeSign_update s hi hix]
    obtain ⟨_, hx, hy, rfl⟩ := h
    rw [fillGauge_swap s i hx hy]
  · rw [ite_eq_right (fun h' => h (hcond.mp h')), ite_eq_right h, mul_zero]

lemma fill_hop_sum (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (η' η : TJConf V) (hη : (holes η).card = r + 1) :
    ∑ i, fillCoef s (η', i) * fillCoef s (η, i) * tjHopMat s G (fillMap (η', i)) (fillMap (η, i)) =
      r * tjHopMat s G η' η := by
  simp_rw [fill_hop_entry]
  rw [Finset.sum_neg_distrib, Finset.sum_comm, tjHopMat, mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : G.Adj x y ∧ η x = none ∧ η y ≠ none ∧ η' = swapAt x y η
  · simp only [ite_eq_left h]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    have : (Finset.univ.filter fun i => η i = none ∧ i ≠ x) = (holes η).erase x := by
      ext i; simp [and_comm]
    rw [this, Finset.card_erase_of_mem (by simp [h.2.1]), hη]
    rfl
  · simp only [ite_eq_right h, Finset.sum_const_zero, mul_zero]

lemma fill_singlet_entry (s : SignRule V) {i x y : V} (hx : i ≠ x) (hy : i ≠ y) (η' η : TJConf V) :
    fillCoef s (η', i) * fillCoef s (η, i) * singletMat x y (fillMap (η', i)) (fillMap (η, i)) =
      if η i = none then singletMat x y η' η else 0 := by
  unfold fillCoef fillMap
  by_cases hi : η i = none
  swap
  · simp [hi]
  simp only [hi, ite_true]
  unfold singletMat
  rw [Function.update_of_ne (Ne.symm hx), Function.update_of_ne (Ne.symm hy), swapAt_update hx hy]
  by_cases hocc : η x ≠ none ∧ η y ≠ none
  swap
  · simp only [ite_eq_right hocc, mul_zero]
  simp only [ite_eq_left hocc]
  have hsw : swapAt x y η i = none := by rw [swapAt_of_ne _ hx hy, hi]
  by_cases hi' : η' i = none
  · rw [ite_eq_left hi']
    simp only [update_inj_of_none hi hi', update_inj_of_none hsw hi']
    by_cases h1 : η' = η
    · subst h1; rw [fillGauge_sq, one_mul]
    · by_cases h2 : η' = swapAt x y η
      · have : fillGauge s i η' = fillGauge s i η := by
          unfold fillGauge; rw [h2, holes_swapAt_occ hocc.1 hocc.2]
        rw [this, fillGauge_sq, one_mul]
      · simp [h1, h2]
  · have h1 : η' ≠ η := fun h => hi' (h ▸ hi)
    have h2 : η' ≠ swapAt x y η := fun h => hi' (h ▸ hsw)
    simp [hi', h1, h2]

lemma fill_singlet_sum (s : SignRule V) (x y : V) (η' η : TJConf V) :
    ∑ i, (if ¬(i = x ∨ i = y) then
      fillCoef s (η', i) * fillCoef s (η, i) * singletMat x y (fillMap (η', i)) (fillMap (η, i)) else 0) =
      (holes η).card * singletMat x y η' η := by
  by_cases hocc : η x ≠ none ∧ η y ≠ none
  swap
  · have : singletMat x y η' η = 0 := by unfold singletMat; rw [ite_eq_right hocc]
    rw [this, mul_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h
    · rfl
    · push Not at h
      rw [fill_singlet_entry s h.1 h.2, this, ite_self]
  · have : ∀ i, (if ¬(i = x ∨ i = y) then fillCoef s (η', i) * fillCoef s (η, i) *
        singletMat x y (fillMap (η', i)) (fillMap (η, i)) else 0) =
        if η i = none then singletMat x y η' η else 0 := by
      intro i
      by_cases h : i = x ∨ i = y
      · have : η i ≠ none := by rcases h with rfl | rfl; exacts [hocc.1, hocc.2]
        simp [h, this]
      · rw [ite_eq_left h]
        push Not at h
        exact fill_singlet_entry s h.1 h.2 η' η
    simp_rw [this]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl

omit [DecidableEq V] in
/-- A form on a product that is diagonal in the second factor, on a vector not depending on it. -/
lemma qf_prod_diag {κ : Type*} [Fintype κ] [DecidableEq V] (K : V → κ → κ → ℝ) (φ : κ → ℝ) :
    qf (fun s t : κ × V => if s.2 = t.2 then K t.2 s.1 t.1 else 0) (fun c => φ c.1) =
      qf (fun s t => ∑ i, K i s t) φ := by
  unfold qf
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- The trial ensemble with one vacancy filled. -/
def fillVec (s : SignRule V) (φ : TJConf V → ℝ) : TJConf V → EuclideanSpace ℝ V :=
  push fillMap (regVec Prod.snd (fillCoef s) fun c => φ c.1)

lemma nsq_fillVec (s : SignRule V) {r : ℕ} {φ : TJConf V → ℝ}
    (hφ : SuppOn (fun η => (holes η).card = r) φ) : nsq (fillVec s φ) = r * nsq φ := by
  unfold fillVec
  rw [nsq_push]
  · unfold nsq
    simp only [norm_regVec_sq, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    have : ∀ i, (fillCoef s (η, i) * φ η) ^ 2 = if η i = none then φ η ^ 2 else 0 := by
      intro i
      unfold fillCoef
      split_ifs
      · rw [mul_pow, sq (fillGauge s i η), fillGauge_sq, one_mul]
      · simp
    simp_rw [this]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Real.norm_eq_abs, sq_abs]
    by_cases h : (holes η).card = r
    · rw [← h]; rfl
    · simp [hφ η h]
  · rintro ⟨η', i⟩ ⟨η, j⟩ hne he
    rw [inner_regVec]
    split_ifs with hij
    · simp only at hij
      subst hij
      by_cases h1 : η' i = none
      · by_cases h2 : η i = none
        · exact absurd (by rw [(update_inj_of_none h2 h1).mp he]) hne
        · simp [fillCoef, h2]
      · simp [fillCoef, h1]
    · rfl

lemma suppOn_fillVec (s : SignRule V) {r : ℕ} {φ : TJConf V → ℝ}
    (hφ : SuppOn (fun η => (holes η).card = r + 1) φ) :
    SuppOn (fun η => (holes η).card = r) (fillVec s φ) := by
  refine suppOn_push ?_
  rintro ⟨η, i⟩ h
  have h1 : η i = none := by
    by_contra hi; exact h (by simp [regVec, fillCoef, hi])
  have h2 : (holes η).card = r + 1 := by
    by_contra hc; exact h (by simp [regVec, hφ η hc])
  unfold fillMap
  rw [holes_update, Finset.card_erase_of_mem (by simpa using h1), h2]
  rfl

lemma qf_hop_fillVec (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    {φ : TJConf V → ℝ} (hφ : SuppOn (fun η => (holes η).card = r + 1) φ) :
    qf (tjHopMat s G) (fillVec s φ) = r * qf (tjHopMat s G) φ := by
  unfold fillVec
  rw [qf_push_reg, ← qf_mul_mat, ← qf_congr_supp (A := fun η' η => ∑ i, fillCoef s (η', i) *
    fillCoef s (η, i) * tjHopMat s G (fillMap (η', i)) (fillMap (η, i))) hφ
    (fun η' η _ hη => fill_hop_sum s G η' η hη), ← qf_prod_diag]
  congr 1
  funext c' c
  rcases c' with ⟨η', i⟩; rcases c with ⟨η, j⟩
  by_cases h : i = j
  · subst h; rfl
  · simp [h]

lemma qf_singlet_fillVec (s : SignRule V) (x y : V) {r : ℕ}
    {φ : TJConf V → ℝ} (hφ : SuppOn (fun η => (holes η).card = r) φ) :
    r * qf (singletMat x y) φ ≤ qf (singletMat x y) (fillVec s φ) := by
  unfold fillVec
  refine le_trans (le_of_eq ?_) (qf_push_reg_ge (singletMat x y) (qf_singletMat_nonneg x y) fillMap
    Prod.snd (fillCoef s) (fun c => φ c.1) fun i => i = x ∨ i = y)
  rw [← qf_mul_mat, ← qf_congr_supp (A := fun η' η => ∑ i, (if ¬(i = x ∨ i = y) then
      fillCoef s (η', i) * fillCoef s (η, i) * singletMat x y (fillMap (η', i)) (fillMap (η, i)) else 0)) hφ
    (fun η' η _ hη => by rw [fill_singlet_sum, hη]), ← qf_prod_diag]
  congr 1
  funext c' c
  rcases c' with ⟨η', i⟩; rcases c with ⟨η, j⟩
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Filling one vacancy, for one sign rule. -/
lemma tj_fill_one (s : SignRule V) {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ)
    {J : ℝ} (hJ : 0 ≤ J) {r : ℕ} (hr : r + 1 ≤ Fintype.card V) :
    bot (tjMat s G J) (fun η => (holes η).card = r) ≤
      bot (tjMat s G J) (fun η => (holes η).card = r + 1) + Δ := by
  have hne : ∃ η : TJConf V, (holes η).card = r + 1 := by
    obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := r + 1)
      (by simpa using hr)
    refine ⟨fun x => if x ∈ A then none else some 0, ?_⟩
    rw [← hA]; congr 1; ext x; simp
  obtain ⟨φ, h1, h2, h3⟩ := exists_minimizer (tjMat s G J) hne
  have hn : nsq (fillVec s φ) = r + 1 := by
    rw [nsq_fillVec s h1, h2]; push_cast; ring
  refine bot_le_of_trial (suppOn_fillVec s h1) (by rw [hn]; positivity) ?_
  rw [hn, ← h3, qf_tjMat, qf_tjMat, qf_hop_fillVec s G h1]
  have hX : (r + 1 : ℝ) * qf (exchangeMat G) φ ≤ qf (exchangeMat G) (fillVec s φ) := by
    rw [qf_exchangeMat, qf_exchangeMat, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs
    · have := qf_singlet_fillVec s x y h1
      push_cast at this; exact this
    · simp
  have hT : -(Δ * (r + 1) : ℝ) ≤ qf (tjHopMat s G) φ := by
    have := abs_qf_tjHop_le s hG φ
    rw [sum_weight_congr (w' := fun _ => (Δ * (r + 1) : ℝ)) h1 (fun η hη => by
      rw [hη]; push_cast; ring), ← Finset.mul_sum] at this
    have e : ∑ η, ‖φ η‖ ^ 2 = 1 := h2
    rw [e, mul_one] at this
    exact (abs_le.mp this).1
  have hJX := mul_le_mul_of_nonneg_left hX hJ
  linarith

end HubbardCoexistence.Phys.Compare
