-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Bridge
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A vacancy gauge that is compatible with the exchange of any two spins -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Pinned

open scoped BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vacancy gauge for which the exchange of the spins of two occupied sites, adjacent or not, has the
sign of a spin permutation. -/
structure IsFullGauge (G : SimpleGraph V) (g : TJConf V → ℝ) : Prop extends IsVacancyGauge G g where
  full : ∀ x y η σ τ, x ≠ y → η x = some τ → η y = some σ → τ ≠ σ →
    hopAmp (stdSign (V × Fin 2)) (y, τ) (x, τ) (hopTo (x, σ) (y, σ) (emb η)) *
        hopAmp (stdSign (V × Fin 2)) (x, σ) (y, σ) (emb η) = -(g (swapAt x y η) * g η)

theorem exists_fullGauge (G : SimpleGraph V) [DecidableRel G.Adj] (hb : Bipartite G) :
    ∃ g : TJConf V → ℝ, IsFullGauge G g := by
  obtain ⟨ε, hε⟩ := hb
  let s := stdSign (V × Fin 2)
  let s' := stdSign V
  obtain ⟨gF, hgF, hhop⟩ := exists_hopGauge (liftSign s') s
  let w : V → ℝ := fun z => colSign s' z * colourSign ε z
  have hw : ∀ z, w z * w z = 1 := fun z => by
    linear_combination (colourSign ε z * colourSign ε z) * colSign_mul_self s' z +
      colourSign_mul_self ε z
  let gV : Finset V → ℝ := fun T => ∏ z ∈ T, w z
  have hgV : ∀ T, gV T * gV T = 1 := fun T => prod_mul_self_eq_one T w hw
  have hfull : ∀ x y η σ τ, x ≠ y → η x = some τ → η y = some σ → τ ≠ σ →
      hopAmp s (y, τ) (x, τ) (hopTo (x, σ) (y, σ) (emb η)) * hopAmp s (x, σ) (y, σ) (emb η) =
        -(gF (emb (swapAt x y η)) * gV (holes (swapAt x y η)) * (gF (emb η) * gV (holes η))) := by
    intro x y η σ τ hxy hx hy hτσ
    have hxS : (x, σ) ∉ emb η := by simpa [mem_emb, hx] using hτσ
    have hyS : (y, σ) ∈ emb η := by simp [mem_emb, hy]
    have hxS' : (x, τ) ∈ hopTo (x, σ) (y, σ) (emb η) := by
      simp [hopTo, mem_emb, hx, hxy]
    have hyS' : (y, τ) ∉ hopTo (x, σ) (y, σ) (emb η) := by
      simp [hopTo, mem_emb, hy, hxy.symm, hτσ, hτσ.symm]
    have h1 := hopAmp_liftSign_exchange s' hxy hx hy hτσ
    rw [hhop _ _ _ hyS hxS, hhop _ _ _ hxS' hyS', emb_swapAt_exchange hxy hx hy hτσ,
      holes_swapAt_exchange (by simp [hx]) (by simp [hy])]
    have h2 := hgF (hopTo (x, σ) (y, σ) (emb η))
    have h3 := hgV (holes η)
    set A := gF (hopTo (y, τ) (x, τ) (hopTo (x, σ) (y, σ) (emb η)))
    set B := gF (hopTo (x, σ) (y, σ) (emb η))
    set C := gF (emb η)
    linear_combination (A * C * (B * B)) * h1 - (A * C) * h2 + (A * C) * h3
  refine ⟨fun η => gF (emb η) * gV (holes η), ⟨fun η => ?_, ?_, ?_⟩, hfull⟩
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
  · exact fun x y η σ τ hadj hx hy hτσ => hfull x y η σ τ (G.ne_of_adj hadj) hx hy hτσ

/-- The graph with the single bond `x y`. -/
def oneBond (x y : V) (hxy : x ≠ y) : SimpleGraph V where
  Adj a b := (a = x ∧ b = y) ∨ (a = y ∧ b = x)
  symm := ⟨fun _ _ h => h.symm.imp (fun h => ⟨h.2, h.1⟩) fun h => ⟨h.2, h.1⟩⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hxy (h1.symm.trans h2)
    · exact hxy (h2.symm.trans h1)⟩

/-- The singlet projection of any two distinct sites on projected amplitudes. -/
theorem singletOp_pair {G : SimpleGraph V} {g : TJConf V → ℝ} (hg : IsFullGauge G g)
    (ψ : Fock (V × Fin 2)) {x y : V} (hxy : x ≠ y) (η : TJConf V) :
    singletOp x y ψ (emb η) = if η x ≠ none ∧ η y ≠ none then
      (ψ (emb η) - ((g η * g (swapAt x y η) : ℝ) : ℂ) * ψ (emb (swapAt x y η))) / 2 else 0 := by
  classical
  let G₀ := oneBond x y hxy
  have hb : Bipartite G₀ := by
    refine ⟨fun z => decide (z = x), ?_⟩
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [hxy.symm]
    · simp [hxy.symm]
  obtain ⟨g₀, h1, h2, h3⟩ := vacancy_gauge G₀ hb (stdSign (V × Fin 2)) (stdSign V)
  have hadj : G₀.Adj x y := Or.inl ⟨rfl, rfl⟩
  rw [singletOp_projected (G := G₀) ⟨h1, h2, h3⟩ ψ hadj η]
  by_cases h : η x ≠ none ∧ η y ≠ none
  swap
  · rw [ite_eq_right h, ite_eq_right h]
  rw [ite_eq_left h, ite_eq_left h]
  suffices hs : g₀ η * g₀ (swapAt x y η) = g η * g (swapAt x y η) by rw [hs]
  obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.mp h.1
  obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.mp h.2
  by_cases hs : τ = σ
  · have hsw : swapAt x y η = η := by
      funext z
      by_cases hzx : z = x
      · subst hzx; rw [swapAt_left, hτ, hσ, hs]
      · by_cases hzy : z = y
        · subst hzy; rw [swapAt_right, hτ, hσ, hs]
        · exact swapAt_of_ne hzx hzy η
    rw [hsw, h1, hg.sq_one]
  · have e1 := h3 x y η σ τ hadj hτ hσ hs
    have e2 := hg.full x y η σ τ hxy hτ hσ hs
    linarith

end HubbardCoexistence.Phys.Pinned
