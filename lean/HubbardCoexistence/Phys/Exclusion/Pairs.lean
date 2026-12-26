-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Exclusion.Sos
public import HubbardCoexistence.Phys.Exclusion.Spin
public import HubbardCoexistence.Phys.Exclusion.Tripod
import Mathlib

/-!
# Two labelled vacancies

For a fixed set `Z` of spectator vacancies, a state gives an antisymmetric amplitude of two labelled
vacancies. Sites of `Z` and the two labels carry dummy spins; the amplitude vanishes when a label meets
a spectator or the other label. Summing over `Z` with suitable weights recovers norms and bond costs.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Exclusion

open scoped BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The projected configuration with vacancies `S` and the spins `τ` elsewhere. -/
def withHoles (S : Finset V) (τ : V → Fin 2) : TJConf V := fun v => if v ∈ S then none else some (τ v)

omit [Fintype V] in
lemma withHoles_none {S : Finset V} {τ : V → Fin 2} {v : V} : withHoles S τ v = none ↔ v ∈ S := by
  unfold withHoles; split_ifs with h <;> simp [h]

lemma holes_withHoles (S : Finset V) (τ : V → Fin 2) : holes (withHoles S τ) = S := by
  ext v; rw [mem_holes, withHoles_none]

/-- Number of spin fillings above a projected configuration. -/
lemma card_withHoles (S : Finset V) (η : TJConf V) :
    (Finset.univ.filter fun τ : V → Fin 2 => withHoles S τ = η).card =
      if holes η = S then 2 ^ S.card else 0 := by
  split_ifs with h
  · have h1 : (Finset.univ.filter fun τ : V → Fin 2 => withHoles S τ = η) =
        Fintype.piFinset fun v => if v ∈ S then Finset.univ else
          Finset.univ.filter fun σ : Fin 2 => some σ = η v := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro rfl v
        by_cases hv : v ∈ S <;> simp [hv, withHoles]
      · intro h2
        funext v
        have h3 := h2 v
        by_cases hv : v ∈ S
        · have : η v = none := by rw [← mem_holes, h]; exact hv
          simp [withHoles, hv, this]
        · simpa [withHoles, hv] using h3
    rw [h1, Fintype.card_piFinset]
    have h2 : ∀ v, (if v ∈ S then (Finset.univ : Finset (Fin 2)) else
        Finset.univ.filter fun σ : Fin 2 => some σ = η v).card = if v ∈ S then 2 else 1 := by
      intro v
      by_cases hv : v ∈ S
      · simp [hv]
      · have h3 : η v ≠ none := fun h4 => hv (by rw [← h, mem_holes]; exact h4)
        obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.mp h3
        simp only [hv, ite_false, hσ, Option.some.injEq]
        rw [Finset.filter_eq' Finset.univ σ]; simp
    simp only [h2]
    rw [Finset.prod_ite_mem]; simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro τ _ rfl
    exact h (holes_withHoles S τ)

lemma sum_withHoles (S : Finset V) (G : TJConf V → ℝ) :
    ∑ τ : V → Fin 2, G (withHoles S τ) = 2 ^ S.card * ∑ η, if holes η = S then G η else 0 := by
  calc ∑ τ : V → Fin 2, G (withHoles S τ)
      = ∑ τ : V → Fin 2, ∑ η, if withHoles S τ = η then G η else 0 := by simp
    _ = ∑ η, ∑ τ : V → Fin 2, if withHoles S τ = η then G η else 0 := Finset.sum_comm
    _ = ∑ η, ((Finset.univ.filter fun τ : V → Fin 2 => withHoles S τ = η).card : ℝ) * G η := by
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [card_withHoles]
        split_ifs <;> simp

/-- Sign of two labelled vacancies `x, y` in the presence of the spectators `Z`. -/
def pairSign (s : SignRule V) (Z : Finset V) (x y : V) : ℝ :=
  s.sgn x y * ∏ z ∈ Z, s.sgn z x * s.sgn z y

omit [Fintype V] [DecidableEq V] in
lemma pairSign_mul_self (s : SignRule V) (Z : Finset V) (x y : V) :
    pairSign s Z x y * pairSign s Z x y = 1 := by
  have h : (∏ z ∈ Z, s.sgn z x * s.sgn z y) * (∏ z ∈ Z, s.sgn z x * s.sgn z y) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun z _ => ?_
    linear_combination (s.sgn z y * s.sgn z y) * s.sq_one z x + s.sq_one z y
  unfold pairSign
  linear_combination ((∏ z ∈ Z, s.sgn z x * s.sgn z y) * (∏ z ∈ Z, s.sgn z x * s.sgn z y)) *
    s.sq_one x y + h

omit [Fintype V] [DecidableEq V] in
lemma pairSign_symm (s : SignRule V) (Z : Finset V) {x y : V} (h : x ≠ y) :
    pairSign s Z y x = -pairSign s Z x y := by
  unfold pairSign
  rw [s.anti x y h, neg_mul]
  congr 2
  exact Finset.prod_congr rfl fun z _ => mul_comm _ _

/-- A move of the first label acts with the vacancy sign. -/
lemma pairSign_move (s : SignRule V) (Z : Finset V) {x x' y : V} (hxy : x ≠ y) (hx'y : x' ≠ y)
    (hx : x ∉ Z) (hy : y ∉ Z) {η : TJConf V} (hη : holes η = insert x (insert y Z)) :
    pairSign s Z x' y * pairSign s Z x y = holeSign s x x' η := by
  have h1 : (holes η).erase x = insert y Z := by
    rw [hη, Finset.erase_insert]
    simp [hxy, hx]
  unfold holeSign pairSign
  rw [h1, Finset.prod_insert hy, s.anti x y hxy, s.anti x' y hx'y]
  have h2 : (∏ z ∈ Z, s.sgn z x' * s.sgn z y) * (∏ z ∈ Z, s.sgn z x * s.sgn z y) =
      ∏ z ∈ Z, s.sgn z x * s.sgn z x' := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z _ => ?_
    linear_combination (s.sgn z x * s.sgn z x') * s.sq_one z y
  linear_combination (s.sgn x' y * s.sgn x y) * h2

/-- Both labels are off the spectators and distinct. -/
abbrev Free (Z : Finset V) (x y : V) : Prop := x ≠ y ∧ x ∉ Z ∧ y ∉ Z

/-- Amplitude of two labelled vacancies. -/
def pairAmp (s : SignRule V) (ψ : TJConf V → H) (Z : Finset V) (x y : V) : SpinFn V H :=
  WithLp.toLp 2 fun τ =>
    if Free Z x y then pairSign s Z x y • ψ (withHoles (insert x (insert y Z)) τ) else 0

omit [Fintype V] in
lemma withHoles_swap_mem {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∈ S) (τ : V → Fin 2) :
    withHoles S (τ ∘ Equiv.swap x y) = withHoles S τ := by
  funext v
  unfold withHoles
  by_cases hv : v ∈ S
  · simp [hv]
  · have h1 : v ≠ x := fun h => hv (h ▸ hx)
    have h2 : v ≠ y := fun h => hv (h ▸ hy)
    simp [hv, Equiv.swap_apply_of_ne_of_ne h1 h2]

omit [Fintype V] in
lemma withHoles_move {T : Finset V} {x x' : V} (hx : x ∉ T) (hx' : x' ∉ T) (hne : x ≠ x')
    (τ : V → Fin 2) :
    withHoles (insert x' T) (τ ∘ Equiv.swap x x') = swapAt x x' (withHoles (insert x T) τ) := by
  funext v
  unfold withHoles swapAt
  simp only [Function.comp_apply]
  by_cases h1 : v = x
  · subst h1
    simp [hne, hx, hne.symm, hx']
  by_cases h2 : v = x'
  · subst h2; simp
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    simp [h1, h2]

lemma isPair_pairAmp (s : SignRule V) (ψ : TJConf V → H) (Z : Finset V) :
    IsPair (spinAct V H) (pairAmp s ψ Z) where
  anti x y := by
    ext τ
    simp only [pairAmp, PiLp.neg_apply]
    by_cases h : Free Z x y
    · have h' : Free Z y x := ⟨h.1.symm, h.2.2, h.2.1⟩
      rw [ite_eq_left h, ite_eq_left h', pairSign_symm s Z h.1, neg_smul, Finset.insert_comm]
    · have h' : ¬Free Z y x := fun h2 => h ⟨h2.1.symm, h2.2.2, h2.2.1⟩
      rw [ite_eq_right h, ite_eq_right h', neg_zero]
  blind x y := by
    ext τ
    simp only [pairAmp, spinAct]
    rw [withHoles_swap_mem (by simp) (by simp)]

/-- Squared norm of the pair amplitude. -/
lemma norm_pairAmp_sq (s : SignRule V) (ψ : TJConf V → H) (Z : Finset V) (x y : V) :
    ‖pairAmp s ψ Z x y‖ ^ 2 = if Free Z x y then
      2 ^ (Z.card + 2) * ∑ η, (if holes η = insert x (insert y Z) then ‖ψ η‖ ^ 2 else 0) else 0 := by
  rw [PiLp.norm_sq_eq_of_L2]
  by_cases h : Free Z x y
  · have h1 : (insert x (insert y Z)).card = Z.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [h.1, h.2.1]), Finset.card_insert_of_notMem h.2.2]
    rw [ite_eq_left h, ← h1, ← sum_withHoles _ fun η => ‖ψ η‖ ^ 2]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [pairAmp]
    rw [ite_eq_left h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq, pairSign_mul_self, one_mul]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun τ _ => ?_
    simp [pairAmp, h]

/-- One step of the first label, for a fixed spin filling. -/
lemma step_pointwise (s : SignRule V) (ψ : TJConf V → H) (Z : Finset V) {x x' : V} (y : V)
    (hne : x ≠ x') (τ : V → Fin 2) :
    ‖pairAmp s ψ Z x' y (τ ∘ Equiv.swap x x') - pairAmp s ψ Z x y τ‖ ^ 2 ≤
      2 * (if Free Z x y then ordTerm s x x' ψ (withHoles (insert x (insert y Z)) τ) else 0) +
        2 * (if Free Z x' y then ordTerm s x' x ψ (withHoles (insert x' (insert y Z)) τ) else 0) := by
  have n1 := ordTerm_nonneg s x x' ψ (withHoles (insert x (insert y Z)) τ)
  have n2 := ordTerm_nonneg s x' x ψ (withHoles (insert x' (insert y Z)) τ)
  simp only [pairAmp]
  have sgn_norm : ∀ (u v : V) (χ : H), ‖pairSign s Z u v • χ‖ ^ 2 = ‖χ‖ ^ 2 := fun u v χ => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq, pairSign_mul_self, one_mul]
  by_cases h : Free Z x y
  · by_cases h' : Free Z x' y
    · set η := withHoles (insert x (insert y Z)) τ with hη
      have hx : η x = none := withHoles_none.mpr (by simp)
      have hx' : η x' ≠ none := by
        rw [Ne, hη, withHoles_none]
        simp [hne.symm, h'.1, h'.2.1]
      have e1 : ordTerm s x x' ψ η =
          (1 / 2) * ‖ψ (swapAt x x' η) - holeSign s x x' η • ψ η‖ ^ 2 := by
        unfold ordTerm; rw [ite_eq_left hx, ite_eq_right hx']
      rw [ite_eq_left h, ite_eq_left h', ite_eq_left h, ite_eq_left h', withHoles_move (by simp [h.1, h.2.1])
        (by simp [h'.1, h'.2.1]) hne, ← hη]
      have e2 : pairSign s Z x' y • ψ (swapAt x x' η) - pairSign s Z x y • ψ η =
          pairSign s Z x' y • (ψ (swapAt x x' η) - holeSign s x x' η • ψ η) := by
        rw [← pairSign_move s Z h.1 h'.1 h.2.1 h.2.2 (holes_withHoles _ τ), smul_sub, smul_smul,
          ← mul_assoc, pairSign_mul_self, one_mul]
      rw [e2, sgn_norm]
      linarith
    · have hm : x' ∈ insert x (insert y Z) := by
        by_contra hc
        simp only [Finset.mem_insert, not_or] at hc
        exact h' ⟨hc.2.1, hc.2.2, h.2.2⟩
      set η := withHoles (insert x (insert y Z)) τ with hη
      have hx : η x = none := withHoles_none.mpr (by simp)
      have hx' : η x' = none := withHoles_none.mpr hm
      have e1 : ordTerm s x x' ψ η = ‖ψ η‖ ^ 2 := by unfold ordTerm; rw [ite_eq_left hx, ite_eq_left hx']
      rw [ite_eq_left h, ite_eq_right h', ite_eq_left h, ite_eq_right h', zero_sub, norm_neg, sgn_norm]
      linarith
  · by_cases h' : Free Z x' y
    · have hm : x ∈ insert x' (insert y Z) := by
        by_contra hc
        simp only [Finset.mem_insert, not_or] at hc
        exact h ⟨hc.2.1, hc.2.2, h'.2.2⟩
      set η := withHoles (insert x' (insert y Z)) τ with hη
      have hx' : η x' = none := withHoles_none.mpr (by simp)
      have hx : η x = none := withHoles_none.mpr hm
      have e1 : ordTerm s x' x ψ η = ‖ψ η‖ ^ 2 := by unfold ordTerm; rw [ite_eq_left hx', ite_eq_left hx]
      rw [ite_eq_right h, ite_eq_left h', ite_eq_right h, ite_eq_left h', sub_zero, sgn_norm,
        withHoles_swap_mem hm (by simp), ← hη]
      linarith
    · rw [ite_eq_right h, ite_eq_right h', ite_eq_right h, ite_eq_right h']; simp

/-- Weighted sum over the spectators and the second label. -/
def spectatorSum (B : Finset V) (x : V) (G : TJConf V → ℝ) : ℝ :=
  ∑ Z : Finset V, ∑ y ∈ B, ((2 : ℝ) ^ (Z.card + 2) * ((Z ∩ B).card + 1))⁻¹ *
    if Free Z x y then
      2 ^ (Z.card + 2) * ∑ η, (if holes η = insert x (insert y Z) then G η else 0) else 0

lemma free_iff {Z : Finset V} {x y : V} {η : TJConf V} :
    (Free Z x y ∧ holes η = insert x (insert y Z)) ↔
      (x ∈ holes η ∧ y ∈ (holes η).erase x) ∧ Z = ((holes η).erase x).erase y := by
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨⟨by simp [h4], by simp [h4, h1.symm]⟩, ?_⟩
    rw [h4, Finset.erase_insert (by simp [h1, h2]), Finset.erase_insert h3]
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    refine ⟨⟨(Finset.ne_of_mem_erase h2).symm, ?_, Finset.notMem_erase _ _⟩, ?_⟩
    · intro h; exact Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h)
    · rw [Finset.insert_erase h2, Finset.insert_erase h1]

lemma spectatorSum_eq (B : Finset V) {x : V} (hx : x ∈ B) (G : TJConf V → ℝ) :
    spectatorSum B x G =
      ∑ η, if η x = none ∧ 2 ≤ (holes η ∩ B).card then G η else 0 := by
  have h1 : ∀ (Z : Finset V) (y : V), ((2 : ℝ) ^ (Z.card + 2) * ((Z ∩ B).card + 1))⁻¹ *
      (if Free Z x y then
        2 ^ (Z.card + 2) * ∑ η, (if holes η = insert x (insert y Z) then G η else 0) else 0) =
      ∑ η, if x ∈ holes η ∧ y ∈ (holes η).erase x then
        (if Z = ((holes η).erase x).erase y then (((Z ∩ B).card : ℝ) + 1)⁻¹ * G η else 0) else 0 := by
    intro Z y
    have h2 : ((2 : ℝ) ^ (Z.card + 2) * ((Z ∩ B).card + 1))⁻¹ * 2 ^ (Z.card + 2) =
        (((Z ∩ B).card : ℝ) + 1)⁻¹ := by
      rw [mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have h3 : (if Free Z x y then
        2 ^ (Z.card + 2) * ∑ η, (if holes η = insert x (insert y Z) then G η else 0) else 0) =
        2 ^ (Z.card + 2) * ∑ η, (if Free Z x y ∧ holes η = insert x (insert y Z) then G η else 0) := by
      by_cases h : Free Z x y
      · rw [ite_eq_left h]
        refine congrArg _ (Finset.sum_congr rfl fun η _ => ?_)
        by_cases h4 : holes η = insert x (insert y Z)
        · rw [ite_eq_left h4, ite_eq_left ⟨h, h4⟩]
        · rw [ite_eq_right h4, ite_eq_right fun h5 => h4 h5.2]
      · rw [ite_eq_right h, Finset.sum_eq_zero, mul_zero]
        exact fun η _ => ite_eq_right fun h5 => h h5.1
    rw [h3, ← mul_assoc, h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [← ite_and]
    by_cases h : Free Z x y ∧ holes η = insert x (insert y Z)
    · rw [ite_eq_left h, ite_eq_left (free_iff.mp h)]
    · rw [ite_eq_right h, ite_eq_right fun h4 => h (free_iff.mpr h4), mul_zero]
  unfold spectatorSum
  rw [Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun y _ => h1 Z y]
  calc _ = ∑ Z : Finset V, ∑ η : TJConf V, ∑ y ∈ B, (if x ∈ holes η ∧ y ∈ (holes η).erase x then
        (if Z = ((holes η).erase x).erase y then (((Z ∩ B).card : ℝ) + 1)⁻¹ * G η else 0) else 0) :=
        Finset.sum_congr rfl fun Z _ => Finset.sum_comm
    _ = ∑ η : TJConf V, ∑ y ∈ B, ∑ Z : Finset V, (if x ∈ holes η ∧ y ∈ (holes η).erase x then
        (if Z = ((holes η).erase x).erase y then (((Z ∩ B).card : ℝ) + 1)⁻¹ * G η else 0) else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun η _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun η _ => ?_
        by_cases hx0 : η x = none
        · have hxm : x ∈ holes η := mem_holes.mpr hx0
          have hxB : x ∈ holes η ∩ B := Finset.mem_inter.mpr ⟨hxm, hx⟩
          have e1 : ∀ y ∈ B, (∑ Z : Finset V, (if x ∈ holes η ∧ y ∈ (holes η).erase x then
              (if Z = ((holes η).erase x).erase y then (((Z ∩ B).card : ℝ) + 1)⁻¹ * G η else 0)
              else 0)) = if y ∈ (holes η).erase x then
                (((holes η ∩ B).card : ℝ) - 1)⁻¹ * G η else 0 := by
            intro y hy
            by_cases hyh : y ∈ (holes η).erase x
            · simp only [hxm, hyh, and_self, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
              congr 2
              have e2 : ((holes η).erase x).erase y ∩ B = ((holes η ∩ B).erase x).erase y := by
                ext v; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
              have e3 : y ∈ (holes η ∩ B).erase x := by
                simp only [Finset.mem_inter, Finset.mem_erase] at hyh ⊢; tauto
              have e4 := Finset.card_erase_add_one e3
              have e5 := Finset.card_erase_add_one hxB
              rw [e2]
              have e6 : (((holes η ∩ B).erase x).erase y).card + 1 + 1 = (holes η ∩ B).card := by
                rw [e4, e5]
              rw [← e6]; push_cast; ring
            · simp [hyh]
          rw [Finset.sum_congr rfl e1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have e7 : (B.filter fun y => y ∈ (holes η).erase x) = (holes η ∩ B).erase x := by
            ext v; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_filter]; tauto
          have e5 := Finset.card_erase_add_one hxB
          rw [e7]
          by_cases h2 : 2 ≤ (holes η ∩ B).card
          · rw [ite_eq_left ⟨hx0, h2⟩, ← mul_assoc]
            have e8 : (((holes η ∩ B).erase x).card : ℝ) = (holes η ∩ B).card - 1 := by
              rw [← e5]; push_cast; ring
            have e9 : (2 : ℝ) ≤ (holes η ∩ B).card := by exact_mod_cast h2
            rw [e8, mul_inv_cancel₀ (by linarith), one_mul]
          · rw [ite_eq_right fun h => h2 h.2]
            have e8 : ((holes η ∩ B).erase x).card = 0 := by omega
            rw [e8]; simp
        · have hxm : x ∉ holes η := fun h => hx0 (mem_holes.mp h)
          simp [hx0, hxm]

/-- Weight of a set of spectators. -/
def specWt (B Z : Finset V) : ℝ := ((2 : ℝ) ^ (Z.card + 2) * ((Z ∩ B).card + 1))⁻¹

omit [Fintype V] in
lemma specWt_nonneg (B Z : Finset V) : 0 ≤ specWt B Z := by unfold specWt; positivity

/-- Norms: summing over spectators and label positions gives the weight `m 1_{m ≥ 2}`. -/
lemma sum_norm_pairAmp (s : SignRule V) (ψ : TJConf V → H) (B : Finset V) :
    ∑ Z : Finset V, specWt B Z * ∑ x ∈ B, ∑ y ∈ B, ‖pairAmp s ψ Z x y‖ ^ 2 =
      ∑ η, (if 2 ≤ (holes η ∩ B).card then ((holes η ∩ B).card : ℝ) else 0) * ‖ψ η‖ ^ 2 := by
  calc _ = ∑ x ∈ B, spectatorSum B x fun η => ‖ψ η‖ ^ 2 := by
        unfold spectatorSum specWt
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Z _ => ?_
        simp only [Finset.mul_sum, norm_pairAmp_sq]
    _ = ∑ x ∈ B, ∑ η, (if η x = none ∧ 2 ≤ (holes η ∩ B).card then ‖ψ η‖ ^ 2 else 0) :=
        Finset.sum_congr rfl fun x hx => spectatorSum_eq B hx _
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun η _ => ?_
        by_cases h : 2 ≤ (holes η ∩ B).card
        · simp only [h, and_true, ite_true]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 3
          ext v; simp only [Finset.mem_filter, Finset.mem_inter, mem_holes]; tauto
        · simp [h]

/-- Costs: summing one step over spectators and the resting label gives at most the bond cost. -/
lemma sum_step_pairAmp (s : SignRule V) (ψ : TJConf V → H) (B : Finset V) {x x' : V} (hx : x ∈ B)
    (hx' : x' ∈ B) (hne : x ≠ x') :
    ∑ Z : Finset V, specWt B Z * ∑ y ∈ B,
        ‖(spinAct V H).act (Equiv.swap x x') (pairAmp s ψ Z x' y) - pairAmp s ψ Z x y‖ ^ 2 ≤
      2 * (ordCost s x x' ψ + ordCost s x' x ψ) := by
  have h1 : ∀ (Z : Finset V) (y : V),
      ‖(spinAct V H).act (Equiv.swap x x') (pairAmp s ψ Z x' y) - pairAmp s ψ Z x y‖ ^ 2 ≤
        2 * (if Free Z x y then 2 ^ (Z.card + 2) *
            ∑ η, (if holes η = insert x (insert y Z) then ordTerm s x x' ψ η else 0) else 0) +
          2 * (if Free Z x' y then 2 ^ (Z.card + 2) *
            ∑ η, (if holes η = insert x' (insert y Z) then ordTerm s x' x ψ η else 0) else 0) := by
    intro Z y
    have h2 : ∀ (u : V) (G : TJConf V → ℝ),
        (∑ τ : V → Fin 2, if Free Z u y then G (withHoles (insert u (insert y Z)) τ) else 0) =
          if Free Z u y then 2 ^ (Z.card + 2) *
            ∑ η, (if holes η = insert u (insert y Z) then G η else 0) else 0 := by
      intro u G
      by_cases h : Free Z u y
      · simp only [ite_eq_left h]
        rw [sum_withHoles, Finset.card_insert_of_notMem (by simp [h.1, h.2.1]),
          Finset.card_insert_of_notMem h.2.2]
      · simp only [ite_eq_right h, Finset.sum_const_zero]
    rw [← h2 x, ← h2 x', PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun τ _ => step_pointwise s ψ Z y hne τ
  have h3 : ∀ {u u' : V}, u ∈ B → spectatorSum B u (ordTerm s u u' ψ) ≤ ordCost s u u' ψ := by
    intro u u' hu
    rw [spectatorSum_eq B hu, ordCost_eq]
    refine Finset.sum_le_sum fun η _ => ?_
    split_ifs
    · exact le_rfl
    · exact ordTerm_nonneg _ _ _ _ _
  calc _ ≤ ∑ Z : Finset V, specWt B Z * ∑ y ∈ B,
        (2 * (if Free Z x y then 2 ^ (Z.card + 2) *
            ∑ η, (if holes η = insert x (insert y Z) then ordTerm s x x' ψ η else 0) else 0) +
          2 * (if Free Z x' y then 2 ^ (Z.card + 2) *
            ∑ η, (if holes η = insert x' (insert y Z) then ordTerm s x' x ψ η else 0) else 0)) :=
        Finset.sum_le_sum fun Z _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun y _ => h1 Z y) (specWt_nonneg B Z)
    _ = 2 * (spectatorSum B x (ordTerm s x x' ψ) + spectatorSum B x' (ordTerm s x' x ψ)) := by
        unfold spectatorSum specWt
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Z _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
    _ ≤ _ := by
        have := h3 (u' := x') hx
        have := h3 (u' := x) hx'
        linarith

end HubbardCoexistence.Phys.Exclusion
