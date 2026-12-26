-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Gauge.Signs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Projected configurations as occupation sets, and the vacancy gauge -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Projected configurations as occupation sets. -/
def emb (η : TJConf V) : Conf V := Finset.univ.filter fun p => η p.1 = some p.2

/-! ### Projected configurations -/

section Projected

omit [DecidableEq V] in
theorem mem_emb (η : TJConf V) (x : V) (σ : Fin 2) : (x, σ) ∈ emb η ↔ η x = some σ := by
  simp [emb]

omit [DecidableEq V] in
theorem emb_injective : Function.Injective (emb (V := V)) := by
  intro η η' h
  funext x
  have key : ∀ σ : Fin 2, η x = some σ ↔ η' x = some σ := fun σ => by
    rw [← mem_emb, ← mem_emb, h]
  cases h1 : η x with
  | none =>
    cases h2 : η' x with
    | none => rfl
    | some σ => exact absurd ((key σ).mpr h2) (by simp [h1])
  | some σ => exact ((key σ).mp h1).symm

omit [Fintype V] in
theorem swapAt_left (x y : V) (η : TJConf V) : swapAt x y η x = η y := by simp [swapAt]

omit [Fintype V] in
theorem swapAt_right (x y : V) (η : TJConf V) : swapAt x y η y = η x := by simp [swapAt]

omit [Fintype V] in
theorem swapAt_of_ne {x y z : V} (hx : z ≠ x) (hy : z ≠ y) (η : TJConf V) :
    swapAt x y η z = η z := by simp [swapAt, Equiv.swap_apply_of_ne_of_ne hx hy]

omit [Fintype V] in
theorem swapAt_swapAt (x y : V) (η : TJConf V) : swapAt x y (swapAt x y η) = η := by
  funext z; simp [swapAt]

omit [Fintype V] in
theorem swapAt_comm (x y : V) (η : TJConf V) : swapAt x y η = swapAt y x η := by
  simp [swapAt, Equiv.swap_comm]

omit [Fintype V] in
theorem eq_swapAt_iff (x y : V) (η η' : TJConf V) : η' = swapAt x y η ↔ η = swapAt x y η' := by
  constructor <;> rintro rfl <;> exact (swapAt_swapAt x y _).symm

omit [DecidableEq V] in
theorem mem_holes (η : TJConf V) (x : V) : x ∈ holes η ↔ η x = none := by simp [holes]

/-- A vacancy move seen on the occupation set. -/
theorem emb_swapAt_hop {x y : V} {η : TJConf V} {σ : Fin 2} (hx : η x = none)
    (hy : η y = some σ) : emb (swapAt x y η) = hopTo (x, σ) (y, σ) (emb η) := by
  have hxy : x ≠ y := fun h => by simp [h, hy] at hx
  ext ⟨z, ρ⟩
  rw [mem_emb]
  simp only [hopTo, Finset.mem_insert, Finset.mem_erase, mem_emb, ne_eq, Prod.mk.injEq]
  by_cases hzx : z = x
  · subst hzx; simp [swapAt_left, hy, hx, eq_comm]
  · by_cases hzy : z = y
    · subst hzy; simp [swapAt_right, hx, hy, hzx, eq_comm]
    · simp [swapAt_of_ne hzx hzy, hzx, hzy]

/-- A spin exchange seen on the occupation set. -/
theorem emb_swapAt_exchange {x y : V} {η : TJConf V} {σ τ : Fin 2} (hxy : x ≠ y)
    (hx : η x = some τ) (hy : η y = some σ) (hτσ : τ ≠ σ) :
    emb (swapAt x y η) = hopTo (y, τ) (x, τ) (hopTo (x, σ) (y, σ) (emb η)) := by
  ext ⟨z, ρ⟩
  rw [mem_emb]
  simp only [hopTo, Finset.mem_insert, Finset.mem_erase, mem_emb, ne_eq, Prod.mk.injEq]
  by_cases hzx : z = x
  · subst hzx
    simp only [swapAt_left, hy, hx, hxy, false_and, true_and, Option.some.injEq, false_or,
      not_false_eq_true]
    constructor
    · rintro rfl; exact ⟨fun h => hτσ h.symm, Or.inl rfl⟩
    · rintro ⟨h1, h2 | h2⟩
      · exact h2.symm
      · exact absurd h2.symm h1
  · by_cases hzy : z = y
    · subst hzy
      simp only [swapAt_right, hx, hy, hzx, true_and, Option.some.injEq, false_and, false_or,
        not_false_eq_true]
      constructor
      · rintro rfl; exact Or.inl rfl
      · rintro (h | ⟨h1, h2⟩)
        · exact h.symm
        · exact absurd h2.symm h1
    · simp [swapAt_of_ne hzx hzy, hzx, hzy]

theorem holes_swapAt_hop {x y : V} {η : TJConf V} (hx : η x = none) (hy : η y ≠ none) :
    holes (swapAt x y η) = hopTo y x (holes η) := by
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  ext z
  simp only [hopTo, Finset.mem_insert, Finset.mem_erase, mem_holes, ne_eq]
  by_cases hzx : z = x
  · subst hzx; simp [swapAt_left, hy, hxy]
  · by_cases hzy : z = y
    · subst hzy; simp [swapAt_right, hx]
    · simp [swapAt_of_ne hzx hzy, hzx, hzy]

theorem holes_swapAt_exchange {x y : V} {η : TJConf V} (hx : η x ≠ none) (hy : η y ≠ none) :
    holes (swapAt x y η) = holes η := by
  ext z
  simp only [mem_holes]
  by_cases hzx : z = x
  · subst hzx; simp [swapAt_left, hy, hx]
  · by_cases hzy : z = y
    · subst hzy; simp [swapAt_right, hx, hy]
    · simp [swapAt_of_ne hzx hzy]

theorem card_emb (η : TJConf V) : (emb η).card + (holes η).card = Fintype.card V := by
  have h1 : (emb η).card = ((holes η)ᶜ).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · rintro ⟨x, σ⟩ h
      rw [mem_emb] at h
      simp [mem_holes, h]
    · rintro ⟨x, σ⟩ h ⟨x', σ'⟩ h' hxx
      rw [mem_emb] at h h'
      obtain rfl : x = x' := hxx
      rw [h] at h'
      simpa using h'
    · intro x hx
      rw [Finset.mem_compl, mem_holes] at hx
      obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.mp hx
      exact ⟨(x, σ), (mem_emb _ _ _).mpr hσ, rfl⟩
  rw [h1, Finset.card_compl]
  have := Finset.card_le_univ (holes η)
  omega

end Projected

/-! ### The gauges -/

theorem holeSign_eq_hopAmp (s : SignRule V) (x y : V) (η : TJConf V) :
    holeSign s x y η = hopAmp s y x (holes η) :=
  Finset.prod_congr rfl fun _ _ => mul_comm _ _

/-- Orbital sign rule built from a sign rule on the sites. -/
def liftSign (t : SignRule V) : SignRule (V × Fin 2) where
  sgn p q := if p.1 = q.1 then (if p.2 < q.2 then -1 else 1) else t.sgn p.1 q.1
  sq_one p q := by
    split_ifs
    · norm_num
    · norm_num
    · exact t.sq_one _ _
  anti := by
    rintro ⟨x, σ⟩ ⟨y, τ⟩ h
    by_cases hxy : x = y
    · subst hxy
      have hστ : σ ≠ τ := fun h' => h (by rw [h'])
      rcases lt_or_gt_of_ne hστ with h1 | h1
      · simp [h1, not_lt_of_gt h1]
      · simp [h1, not_lt_of_gt h1]
    · simp [hxy, Ne.symm hxy, t.anti x y hxy]

/-- For the lifted rule a vacancy move has the amplitude of the hop on the set of occupied sites. -/
theorem hopAmp_liftSign (t : SignRule V) {x y : V} {η : TJConf V} {σ : Fin 2} (hx : η x = none)
    (hy : η y = some σ) :
    hopAmp (liftSign t) (x, σ) (y, σ) (emb η) = hopAmp t x y (holes η)ᶜ := by
  unfold hopAmp
  refine Finset.prod_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
  · rintro ⟨z, ρ⟩ h
    rw [Finset.mem_erase, mem_emb] at h
    rw [Finset.mem_erase, Finset.mem_compl, mem_holes]
    refine ⟨?_, by simp [h.2]⟩
    rintro rfl
    exact h.1 (by rw [hy] at h; simpa [eq_comm] using h.2)
  · rintro ⟨z, ρ⟩ h ⟨z', ρ'⟩ h' hzz
    rw [Finset.mem_erase, mem_emb] at h h'
    obtain rfl : z = z' := hzz
    rw [h.2] at h'
    simpa using h'.2
  · intro z hz
    rw [Finset.mem_erase, Finset.mem_compl, mem_holes] at hz
    obtain ⟨ρ, hρ⟩ := Option.ne_none_iff_exists'.mp hz.2
    refine ⟨(z, ρ), ?_, rfl⟩
    rw [Finset.mem_erase, mem_emb]
    exact ⟨fun h => hz.1 (Prod.ext_iff.mp h).1, hρ⟩
  · rintro ⟨z, ρ⟩ h
    rw [Finset.mem_erase, mem_emb] at h
    have hzx : z ≠ x := by rintro rfl; simp [hx] at h
    have hzy : z ≠ y := by
      rintro rfl
      exact h.1 (by rw [hy] at h; simpa [eq_comm] using h.2)
    simp [liftSign, hzx, hzy]

/-- For the lifted rule a spin exchange, performed as two hops, has amplitude `-1`. -/
theorem hopAmp_liftSign_exchange (t : SignRule V) {x y : V} (hxy : x ≠ y) {η : TJConf V}
    {σ τ : Fin 2} (hx : η x = some τ) (hy : η y = some σ) (hτσ : τ ≠ σ) :
    hopAmp (liftSign t) (y, τ) (x, τ) (hopTo (x, σ) (y, σ) (emb η)) *
      hopAmp (liftSign t) (x, σ) (y, σ) (emb η) = -1 := by
  set R := ((emb η).erase (y, σ)).erase (x, τ) with hR
  have hm : (x, τ) ∈ (emb η).erase (y, σ) := by
    rw [Finset.mem_erase, mem_emb]
    exact ⟨fun h => hxy (Prod.ext_iff.mp h).1, hx⟩
  have e1 : (hopTo (x, σ) (y, σ) (emb η)).erase (x, τ) = insert (x, σ) R := by
    unfold hopTo
    rw [Finset.erase_insert_of_ne fun h => hτσ (Prod.ext_iff.mp h).2.symm]
  have e2 : (emb η).erase (y, σ) = insert (x, τ) R := (Finset.insert_erase hm).symm
  have h1 : (x, σ) ∉ R := by
    intro h
    have := (mem_emb _ _ _).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    rw [hx] at this
    exact hτσ (by simpa using this)
  have h2 : (x, τ) ∉ R := Finset.notMem_erase _ _
  have hprod : (∏ k ∈ R, (liftSign t).sgn k (y, τ) * (liftSign t).sgn k (x, τ)) *
      (∏ k ∈ R, (liftSign t).sgn k (x, σ) * (liftSign t).sgn k (y, σ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one ?_
    rintro ⟨z, ρ⟩ h
    have hz1 := Finset.mem_erase.mp h
    have hz2 := Finset.mem_erase.mp hz1.2
    have hz3 := (mem_emb _ _ _).mp hz2.2
    have hzx : z ≠ x := by
      rintro rfl
      rw [hx] at hz3
      exact hz1.1 (by simpa [eq_comm] using hz3)
    have hzy : z ≠ y := by
      rintro rfl
      rw [hy] at hz3
      exact hz2.1 (by simpa [eq_comm] using hz3)
    simp only [liftSign, hzx, hzy, ite_false]
    linear_combination (t.sgn z x * t.sgn z x) * t.sq_one z y + t.sq_one z x
  unfold hopAmp
  rw [e1, e2, Finset.prod_insert h1, Finset.prod_insert h2]
  have hq : (liftSign t).sgn (x, σ) (x, τ) * (liftSign t).sgn (x, τ) (x, σ) = -1 := by
    rw [(liftSign t).anti (x, τ) (x, σ) fun h => hτσ (Prod.ext_iff.mp h).2]
    linear_combination (-1 : ℝ) * (liftSign t).sq_one (x, τ) (x, σ)
  have hu : (liftSign t).sgn (x, σ) (y, τ) * (liftSign t).sgn (x, τ) (y, σ) = 1 := by
    simp only [liftSign, hxy, ite_false]
    exact t.sq_one x y
  linear_combination ((liftSign t).sgn (x, σ) (y, τ) * (liftSign t).sgn (x, τ) (y, σ) *
      ((liftSign t).sgn (x, σ) (x, τ) * (liftSign t).sgn (x, τ) (x, σ))) * hprod +
    ((liftSign t).sgn (x, σ) (x, τ) * (liftSign t).sgn (x, τ) (x, σ)) * hu + hq

/-- The two-colouring as a sign. -/
def colourSign (ε : V → Bool) (x : V) : ℝ := if ε x then 1 else -1

omit [Fintype V] [DecidableEq V] in
theorem colourSign_mul_self (ε : V → Bool) (x : V) : colourSign ε x * colourSign ε x = 1 := by
  unfold colourSign; split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
theorem colourSign_mul_of_ne {ε : V → Bool} {x y : V} (h : ε x ≠ ε y) :
    colourSign ε x * colourSign ε y = -1 := by
  unfold colourSign
  cases hx : ε x <;> cases hy : ε y <;> simp_all

/-- The vacancy gauge of Section 2 on a bipartite graph. -/
theorem exists_vacancyGauge (G : SimpleGraph V) [DecidableRel G.Adj] (hb : Bipartite G)
    (s : SignRule (V × Fin 2)) (s' : SignRule V) :
    ∃ g : TJConf V → ℝ, (∀ η, g η * g η = 1) ∧
      (∀ x y η σ, G.Adj x y → η x = none → η y = some σ →
        hopAmp s (x, σ) (y, σ) (emb η) = g (swapAt x y η) * g η * holeSign s' x y η) ∧
      (∀ x y η σ τ, G.Adj x y → η x = some τ → η y = some σ → τ ≠ σ →
        hopAmp s (y, τ) (x, τ) (hopTo (x, σ) (y, σ) (emb η)) * hopAmp s (x, σ) (y, σ) (emb η) =
          -(g (swapAt x y η) * g η)) := by
  obtain ⟨ε, hε⟩ := hb
  obtain ⟨gF, hgF, hhop⟩ := exists_hopGauge (liftSign s') s
  let w : V → ℝ := fun z => colSign s' z * colourSign ε z
  have hw : ∀ z, w z * w z = 1 := fun z => by
    linear_combination (colourSign ε z * colourSign ε z) * colSign_mul_self s' z +
      colourSign_mul_self ε z
  let gV : Finset V → ℝ := fun T => ∏ z ∈ T, w z
  have hgV : ∀ T, gV T * gV T = 1 := fun T => prod_mul_self_eq_one T w hw
  refine ⟨fun η => gF (emb η) * gV (holes η), fun η => ?_, ?_, ?_⟩
  · linear_combination (gV (holes η) * gV (holes η)) * hgF (emb η) + hgV (holes η)
  · intro x y η σ hadj hx hy
    have hxS : (x, σ) ∉ emb η := by simp [mem_emb, hx]
    have hyS : (y, σ) ∈ emb η := by simp [mem_emb, hy]
    have hxh : x ∈ holes η := by simp [mem_holes, hx]
    have hyh : y ∉ holes η := by simp [mem_holes, hy]
    have h1 : gV (holes (swapAt x y η)) * gV (holes η) = w y * w x := by
      rw [holes_swapAt_hop hx (by simp [hy])]
      exact prod_hopTo_mul w hw hxh hyh
    have h2 : hopAmp s' x y (holes η)ᶜ * holeSign s' x y η = -(colSign s' y * colSign s' x) := by
      rw [holeSign_eq_hopAmp]
      exact hopAmp_compl s' hxh hyh
    have h3 : holeSign s' x y η * holeSign s' x y η = 1 := by
      rw [holeSign_eq_hopAmp]; exact hopAmp_mul_self _ _ _ _
    have h4 : hopAmp s' x y (holes η)ᶜ =
        gV (holes (swapAt x y η)) * gV (holes η) * holeSign s' x y η := by
      have h5 := colourSign_mul_of_ne (hε x y hadj)
      rw [h1]
      change _ = colSign s' y * colourSign ε y * (colSign s' x * colourSign ε x) * _
      linear_combination (-hopAmp s' x y (holes η)ᶜ) * h3 + holeSign s' x y η * h2 -
        (holeSign s' x y η * colSign s' y * colSign s' x) * h5
    change _ = gF (emb (swapAt x y η)) * gV (holes (swapAt x y η)) * (gF (emb η) * gV (holes η)) * _
    rw [hhop _ _ _ hyS hxS, hopAmp_liftSign s' hx hy, emb_swapAt_hop hx hy, h4]
    ring
  · intro x y η σ τ hadj hx hy hτσ
    have hxy : x ≠ y := G.ne_of_adj hadj
    have hxS : (x, σ) ∉ emb η := by simpa [mem_emb, hx] using hτσ
    have hyS : (y, σ) ∈ emb η := by simp [mem_emb, hy]
    have hxS' : (x, τ) ∈ hopTo (x, σ) (y, σ) (emb η) := by
      simp [hopTo, mem_emb, hx, hxy]
    have hyS' : (y, τ) ∉ hopTo (x, σ) (y, σ) (emb η) := by
      simp [hopTo, mem_emb, hy, hxy.symm, hτσ, hτσ.symm]
    have h1 := hopAmp_liftSign_exchange s' hxy hx hy hτσ
    change _ = -(gF (emb (swapAt x y η)) * gV (holes (swapAt x y η)) * (gF (emb η) * gV (holes η)))
    rw [hhop _ _ _ hyS hxS, hhop _ _ _ hxS' hyS', emb_swapAt_exchange hxy hx hy hτσ,
      holes_swapAt_exchange (by simp [hx]) (by simp [hy])]
    have h2 := hgF (hopTo (x, σ) (y, σ) (emb η))
    have h3 := hgV (holes η)
    set A := gF (hopTo (y, τ) (x, τ) (hopTo (x, σ) (y, σ) (emb η)))
    set B := gF (hopTo (x, σ) (y, σ) (emb η))
    set C := gF (emb η)
    linear_combination (A * C * (B * B)) * h1 - (A * C) * h2 + (A * C) * h3

end HubbardCoexistence.Phys
