-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Bridge.Lattice
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The projected `t-J` operator on amplitudes, in the vacancy gauge -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The projected space -/

omit [DecidableEq V] in
theorem noDouble_emb (η : TJConf V) : NoDouble (emb η) := by
  rintro x ⟨h0, h1⟩
  rw [mem_emb] at h0 h1
  rw [h0] at h1
  simp at h1

theorem exists_emb_of_noDouble {S : Conf V} (hS : NoDouble S) : ∃ η, emb η = S := by
  refine ⟨fun x => if (x, 0) ∈ S then some 0 else if (x, 1) ∈ S then some 1 else none, ?_⟩
  ext ⟨x, σ⟩
  rw [mem_emb]
  have h := hS x
  by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S
  · exact absurd ⟨h0, h1⟩ h
  all_goals
    rcases (by decide : ∀ ρ : Fin 2, ρ = 0 ∨ ρ = 1) σ with rfl | rfl <;> simp [h0, h1]

omit [Fintype V] [DecidableEq V] in
theorem not_noDouble_of_mem {S : Conf V} {x : V} {σ τ : Fin 2} (hστ : σ ≠ τ) (h1 : (x, σ) ∈ S)
    (h2 : (x, τ) ∈ S) : ¬NoDouble S := by
  intro h
  refine h x ?_
  rcases (by decide : ∀ ρ ρ' : Fin 2, ρ ≠ ρ' → (ρ = 0 ∧ ρ' = 1) ∨ (ρ = 1 ∧ ρ' = 0)) σ τ hστ with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h1, h2⟩
  · exact ⟨h2, h1⟩

theorem projectionOp_eq_self {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ projectedSpace V) :
    projectionOp V ψ = ψ := by
  ext S
  change (if NoDouble S then ψ S else 0) = ψ S
  split_ifs with h
  · rfl
  · exact (hψ S h).symm

theorem projected_apply (A : Module.End ℂ (Fock (V × Fin 2))) {ψ : Fock (V × Fin 2)}
    (hψ : ψ ∈ projectedSpace V) (η : TJConf V) :
    (projectionOp V * A * projectionOp V) ψ (emb η) = A ψ (emb η) := by
  rw [Module.End.mul_apply, Module.End.mul_apply, projectionOp_eq_self hψ]
  exact ite_eq_left (noDouble_emb η)

theorem siteOcc_emb (η : TJConf V) (x : V) : siteOcc (emb η) x = if η x = none then 0 else 1 := by
  unfold siteOcc
  simp_rw [mem_emb]
  cases h : η x with
  | none => simp
  | some σ => simp

/-! ### Hopping -/

/-- What the vacancy gauge provides for one ordered bond. -/
structure IsVacancyGauge (G : SimpleGraph V) (g : TJConf V → ℝ) : Prop where
  sq_one : ∀ η, g η * g η = 1
  hop : ∀ x y η σ, G.Adj x y → η x = none → η y = some σ →
    hopAmp (stdSign (V × Fin 2)) (x, σ) (y, σ) (emb η) =
      g (swapAt x y η) * g η * holeSign (stdSign V) x y η
  exchange : ∀ x y η σ τ, G.Adj x y → η x = some τ → η y = some σ → τ ≠ σ →
    hopAmp (stdSign (V × Fin 2)) (y, τ) (x, τ) (hopTo (x, σ) (y, σ) (emb η)) *
        hopAmp (stdSign (V × Fin 2)) (x, σ) (y, σ) (emb η) = -(g (swapAt x y η) * g η)

variable {G : SimpleGraph V} {g : TJConf V → ℝ}

/-- The hop of an electron from `y` to `x`, summed over spins, on projected amplitudes. -/
theorem hop_projected (hg : IsVacancyGauge G g) {ψ : Fock (V × Fin 2)}
    (hψ : ψ ∈ projectedSpace V) {x y : V} (hadj : G.Adj x y) (η' : TJConf V) :
    ∑ σ : Fin 2, (create (x, σ) * annihilate (y, σ)) ψ (emb η') =
      if η' y = none ∧ η' x ≠ none then
        ((g η' * g (swapAt x y η') * holeSign (stdSign V) y x η' : ℝ) : ℂ) *
          ψ (emb (swapAt x y η')) else 0 := by
  have hne : ∀ σ : Fin 2, ((x, σ) : V × Fin 2) ≠ (y, σ) := fun σ h =>
    G.ne_of_adj hadj (Prod.ext_iff.mp h).1
  simp_rw [create_annihilate_apply (hne _), mem_emb]
  cases hx : η' x with
  | none => simp
  | some σ₀ =>
    rw [Finset.sum_eq_single σ₀]
    rotate_left
    · intro σ _ hσ
      exact ite_eq_right fun h => hσ (by simpa [eq_comm] using h.1)
    · intro h; exact absurd (Finset.mem_univ _) h
    cases hy : η' y with
    | none =>
      rw [ite_eq_left (by simp), ite_eq_left (by simp), hg.hop y x η' σ₀ hadj.symm hy hx,
        ← emb_swapAt_hop hy hx, swapAt_comm y x]
      congr 2
      ring
    | some τ =>
      rw [ite_eq_right (c := (some τ = none ∧ some σ₀ ≠ none)) (by simp)]
      by_cases hτ : τ = σ₀
      · subst hτ; simp
      · rw [ite_eq_left (by simpa using hτ), hψ _ ?_, mul_zero]
        refine not_noDouble_of_mem (x := y) hτ ?_ (mem_hopTo_self _ _ _)
        have h1 : ((y, τ) : V × Fin 2) ≠ (x, σ₀) := fun h =>
          G.ne_of_adj hadj (Prod.ext_iff.mp h).1.symm
        simp [hopTo, h1, mem_emb, hy]

/-! ### Exchange -/

theorem hopTo_exchange {ι : Type*} [DecidableEq ι] {a b c d : ι} {S : Finset ι}
    (hab : a ≠ b) (hcb : c ≠ b) :
    hopTo a b (hopTo c d S) = hopTo c b (hopTo a d S) := by
  unfold hopTo
  rw [Finset.erase_insert_of_ne hcb, Finset.erase_insert_of_ne hab, Finset.insert_comm]

/-- One term of the spin exchange on projected amplitudes. -/
theorem exchange_term (hg : IsVacancyGauge G g) (ψ : Fock (V × Fin 2)) {x y : V}
    (hadj : G.Adj x y) (η' : TJConf V) (σ τ : Fin 2) :
    ((create (x, σ) * annihilate (x, τ)) * (create (y, τ) * annihilate (y, σ))) ψ (emb η') =
      if η' x = some σ ∧ η' y = some τ then
        ((g η' * g (swapAt x y η') : ℝ) : ℂ) * ψ (emb (swapAt x y η')) else 0 := by
  have hxy : x ≠ y := G.ne_of_adj hadj
  rw [Module.End.mul_apply]
  by_cases hστ : σ = τ
  · subst hστ
    rw [create_annihilate_self_apply, create_annihilate_self_apply]
    simp only [mem_emb]
    by_cases hx : η' x = some σ
    · by_cases hy : η' y = some σ
      · have hsw : swapAt x y η' = η' := by
          funext z
          by_cases hzx : z = x
          · subst hzx; rw [swapAt_left, hx, hy]
          · by_cases hzy : z = y
            · subst hzy; rw [swapAt_right, hx, hy]
            · exact swapAt_of_ne hzx hzy η'
        rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left ⟨hx, hy⟩, hsw, hg.sq_one, Complex.ofReal_one,
          one_mul]
      · rw [ite_eq_left hx, ite_eq_right hy, ite_eq_right fun h => hy h.2]
    · rw [ite_eq_right hx, ite_eq_right fun h => hx h.1]
  · have h1 : ((x, σ) : V × Fin 2) ≠ (x, τ) := fun h => hστ (Prod.ext_iff.mp h).2
    have h2 : ((y, τ) : V × Fin 2) ≠ (y, σ) := fun h => hστ (Prod.ext_iff.mp h).2.symm
    have h3 : ∀ ρ ρ' : Fin 2, ((y, ρ) : V × Fin 2) ≠ (x, ρ') := fun ρ ρ' h =>
      hxy (Prod.ext_iff.mp h).1.symm
    have hmem : ∀ ρ : Fin 2, (y, ρ) ∈ hopTo (x, τ) (x, σ) (emb η') ↔ η' y = some ρ := by
      intro ρ
      simp [hopTo, h3, mem_emb]
    rw [create_annihilate_apply h1, create_annihilate_apply h2]
    simp only [mem_emb, hmem]
    by_cases hx : η' x = some σ
    · by_cases hy : η' y = some τ
      · have hσS : (x, σ) ∈ emb η' := (mem_emb _ _ _).mpr hx
        have hτS : (y, τ) ∈ emb η' := (mem_emb _ _ _).mpr hy
        have hτx : (x, τ) ∉ emb η' := by rw [mem_emb, hx]; simpa using hστ
        have hσy : (y, σ) ∉ emb η' := by rw [mem_emb, hy]; simpa using Ne.symm hστ
        have hamp := hopAmp_exchange (stdSign (V × Fin 2)) hτS hσS hσy hτx (h3 σ τ) (h3 τ σ)
        have hgauge := hg.exchange y x η' σ τ hadj.symm hy hx (Ne.symm hστ)
        rw [ite_eq_left ⟨hx, by rw [hx]; simpa using hστ⟩,
          ite_eq_left ⟨hy, by rw [hy]; simpa using Ne.symm hστ⟩, ite_eq_left ⟨hx, hy⟩,
          hopTo_exchange h2.symm (h3 τ τ).symm,
          ← emb_swapAt_exchange hxy.symm hy hx (Ne.symm hστ), swapAt_comm y x, ← mul_assoc,
          ← Complex.ofReal_mul]
        rw [swapAt_comm y x] at hgauge
        congr 2
        linear_combination hamp - hgauge
      · simp [hy]
    · rw [ite_eq_right fun h => hx h.1, ite_eq_right fun h => hx h.1]

/-- The singlet projection on projected amplitudes. -/
theorem singletOp_projected (hg : IsVacancyGauge G g) (ψ : Fock (V × Fin 2)) {x y : V}
    (hadj : G.Adj x y) (η' : TJConf V) :
    singletOp x y ψ (emb η') = if η' x ≠ none ∧ η' y ≠ none then
      (ψ (emb η') - ((g η' * g (swapAt x y η') : ℝ) : ℂ) * ψ (emb (swapAt x y η'))) / 2 else 0 := by
  have hsum : ∑ σ : Fin 2, ∑ τ : Fin 2,
      ((create (x, σ) * annihilate (x, τ)) * (create (y, τ) * annihilate (y, σ))) ψ (emb η') =
      if η' x ≠ none ∧ η' y ≠ none then
        ((g η' * g (swapAt x y η') : ℝ) : ℂ) * ψ (emb (swapAt x y η')) else 0 := by
    simp_rw [exchange_term hg ψ hadj η']
    cases hx : η' x with
    | none => simp
    | some σ₀ =>
      cases hy : η' y with
      | none => simp
      | some τ₀ => simp [ite_and]
  unfold singletOp
  rw [spin_dot]
  simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    end_sum_apply, hsum]
  rw [Module.End.mul_apply, singleOp_apply, singleOp_apply, Module.End.mul_apply, siteNumber_apply,
    siteNumber_apply, siteOcc_emb, siteOcc_emb]
  by_cases hx : η' x = none <;> by_cases hy : η' y = none <;> simp [hx, hy]
  ring

/-! ### The matrix side -/

theorem tjHop_sum (hg : IsVacancyGauge G g) [DecidableRel G.Adj] {ψ : Fock (V × Fin 2)}
    (hψ : ψ ∈ projectedSpace V) (η' : TJConf V) (x y : V) :
    ∑ η : TJConf V, ((g η' * g η * (if G.Adj x y ∧ η x = none ∧ η y ≠ none ∧ η' = swapAt x y η
        then holeSign (stdSign V) x y η else 0) : ℝ) : ℂ) * ψ (emb η) =
      if G.Adj x y then ∑ σ : Fin 2, (create (x, σ) * annihilate (y, σ)) ψ (emb η') else 0 := by
  by_cases hadj : G.Adj x y
  swap
  · rw [ite_eq_right hadj]
    exact Finset.sum_eq_zero fun η _ => by simp [hadj]
  rw [ite_eq_left hadj, hop_projected hg hψ hadj, Finset.sum_eq_single (swapAt x y η')]
  · rw [swapAt_left, swapAt_right, swapAt_swapAt]
    by_cases h : η' y = none ∧ η' x ≠ none
    · rw [ite_eq_left h, ite_eq_left ⟨hadj, h.1, h.2, rfl⟩, swapAt_comm x y,
        holeSign_swapAt _ h.1 h.2]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2.1, h'.2.2.1⟩, mul_zero, Complex.ofReal_zero,
        zero_mul]
  · intro η _ hη
    rw [ite_eq_right fun h => hη ((eq_swapAt_iff x y η η').mp h.2.2.2), mul_zero,
      Complex.ofReal_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem singlet_sum (hg : IsVacancyGauge G g) [DecidableRel G.Adj] (ψ : Fock (V × Fin 2))
    (η' : TJConf V) (x y : V) :
    ∑ η : TJConf V, ((g η' * g η * (if G.Adj x y then singletMat x y η' η else 0) : ℝ) : ℂ) *
        ψ (emb η) = if G.Adj x y then singletOp x y ψ (emb η') else 0 := by
  by_cases hadj : G.Adj x y
  swap
  · rw [ite_eq_right hadj]
    exact Finset.sum_eq_zero fun η _ => by simp [hadj]
  simp_rw [ite_eq_left hadj]
  rw [singletOp_projected hg ψ hadj]
  simp_rw [singletMat_symm x y η' _]
  by_cases h : η' x ≠ none ∧ η' y ≠ none
  · unfold singletMat
    rw [ite_eq_left h]
    simp_rw [ite_eq_left h]
    have hterm : ∀ η : TJConf V, ((g η' * g η * (((if η = η' then 1 else 0) -
        if η = swapAt x y η' then 1 else 0) / 2) : ℝ) : ℂ) * ψ (emb η) =
        (if η = η' then ((g η' * g η : ℝ) : ℂ) * ψ (emb η) / 2 else 0) -
          if η = swapAt x y η' then ((g η' * g η : ℝ) : ℂ) * ψ (emb η) / 2 else 0 := by
      intro η
      split_ifs <;> push_cast <;> ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
      ite_eq_left (Finset.mem_univ _), hg.sq_one, Complex.ofReal_one, one_mul]
    ring
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun η _ => ?_
    unfold singletMat
    rw [ite_eq_right h, mul_zero, Complex.ofReal_zero, zero_mul]

/-- The projected `t-J` Hamiltonian acts on gauged amplitudes through `tjMat`. -/
theorem tJOp_apply (hg : IsVacancyGauge G g) [DecidableRel G.Adj] (J : ℝ) {ψ : Fock (V × Fin 2)}
    (hψ : ψ ∈ projectedSpace V) (η' : TJConf V) :
    tJOp G J ψ (emb η') =
      ∑ η, ((g η' * g η * tjMat (stdSign V) G J η' η : ℝ) : ℂ) * ψ (emb η) := by
  have hdouble : ∀ f : V → V → TJConf V → ℝ,
      ∑ η, ((g η' * g η * (∑ x : V, ∑ y : V, f x y η) : ℝ) : ℂ) * ψ (emb η) =
        ∑ x : V, ∑ y : V, ∑ η, ((g η' * g η * f x y η : ℝ) : ℂ) * ψ (emb η) := by
    intro f
    simp_rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  have hhop := hdouble fun x y η =>
    if G.Adj x y ∧ η x = none ∧ η y ≠ none ∧ η' = swapAt x y η then holeSign (stdSign V) x y η else 0
  have hexc := hdouble fun x y η => if G.Adj x y then singletMat x y η' η else 0
  simp_rw [tjHop_sum hg hψ η'] at hhop
  simp_rw [singlet_sum hg ψ η'] at hexc
  have hsplit : ∀ η, ((g η' * g η * tjMat (stdSign V) G J η' η : ℝ) : ℂ) * ψ (emb η) =
      -(((g η' * g η * (∑ x : V, ∑ y : V,
        if G.Adj x y ∧ η x = none ∧ η y ≠ none ∧ η' = swapAt x y η
          then holeSign (stdSign V) x y η else 0) : ℝ) : ℂ) * ψ (emb η)) -
      ((J / 2 : ℝ) : ℂ) * (((g η' * g η * (∑ x : V, ∑ y : V,
        if G.Adj x y then singletMat x y η' η else 0) : ℝ) : ℂ) * ψ (emb η)) := by
    intro η
    unfold tjMat tjHopMat exchangeMat
    push_cast
    ring
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, hhop, hexc]
  unfold tJOp
  rw [LinearMap.sub_apply, PiLp.sub_apply, projected_apply _ hψ, hoppingOp_apply,
    LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, end_sum_apply]
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [end_sum_apply]
  exact Finset.sum_congr rfl fun y _ => end_ite_apply _ _ _ _

end HubbardCoexistence.Phys
