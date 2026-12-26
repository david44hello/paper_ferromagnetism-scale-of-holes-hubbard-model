-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PinnedHubbard.Spin
import Mathlib

/-!
# Singlet probabilities of a lifted one-vacancy ensemble
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace HubbardCoexistence.Phys.Pin

open scoped BigOperators InnerProductSpace
open Compare Tensor

/-! ### A vacancy gauge that sees only the vacancies -/

/-- For the lifted sign rule the vacancy gauge can be chosen to depend only on the set of vacancies. -/
theorem exists_liftGauge {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (hb : Bipartite G) (t : SignRule W) :
    ∃ g : TJConf W → ℝ, VacGauge (liftSign t) t G g ∧ ∀ η η', holes η = holes η' → g η = g η' := by
  obtain ⟨ε, hε⟩ := hb
  let w : W → ℝ := fun z => colSign t z * colourSign ε z
  have hw : ∀ z, w z * w z = 1 := fun z => by
    linear_combination (colourSign ε z * colourSign ε z) * colSign_mul_self t z +
      colourSign_mul_self ε z
  let gV : Finset W → ℝ := fun T => ∏ z ∈ T, w z
  have hgV : ∀ T, gV T * gV T = 1 := fun T => prod_mul_self_eq_one T w hw
  refine ⟨fun η => gV (holes η), ⟨fun η => hgV _, ?_, ?_⟩, fun η η' h => congrArg gV h⟩
  · intro x y η σ hadj hx hy
    have hxh : x ∈ holes η := by simp [hx]
    have hyh : y ∉ holes η := by simp [hy]
    have h1 : gV (holes (swapAt x y η)) * gV (holes η) = w y * w x := by
      rw [holes_swapAt_hop hx (by simp [hy])]
      exact prod_hopTo_mul w hw hxh hyh
    have h2 : hopAmp t x y (holes η)ᶜ * holeSign t x y η = -(colSign t y * colSign t x) := by
      rw [holeSign_eq_hopAmp]
      exact hopAmp_compl t hxh hyh
    have h3 : holeSign t x y η * holeSign t x y η = 1 := by
      rw [holeSign_eq_hopAmp]; exact hopAmp_mul_self _ _ _ _
    have h5 := colourSign_mul_of_ne (hε x y hadj)
    change _ = gV (holes (swapAt x y η)) * gV (holes η) * holeSign t x y η
    rw [hopAmp_liftSign t hx hy, h1]
    change _ = colSign t y * colourSign ε y * (colSign t x * colourSign ε x) * _
    linear_combination (-hopAmp t x y (holes η)ᶜ) * h3 + holeSign t x y η * h2 -
      (holeSign t x y η * colSign t y * colSign t x) * h5
  · intro x y η σ τ hadj hx hy hτσ
    have hxy : x ≠ y := G.ne_of_adj hadj
    rw [hopAmp_liftSign_exchange t hxy hx hy hτσ,
      holes_swapAt_exchange (by simp [hx]) (by simp [hy]), hgV]

/-- A spin flip on one site has amplitude one for the lifted rule. -/
lemma hopAmp_onsite {W : Type*} [Fintype W] [DecidableEq W] (t : SignRule W) (x : W) {σ τ : Fin 2}
    (h : σ ≠ τ) {S : Conf W} (hτ : (x, σ) ∉ S) : hopAmp (liftSign t) (x, σ) (x, τ) S = 1 := by
  unfold hopAmp
  refine Finset.prod_eq_one ?_
  rintro ⟨z, ρ⟩ hz
  obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hz
  have hzx : z ≠ x := by
    rintro rfl
    have : ρ = σ ∨ ρ = τ :=
      (by decide : ∀ ρ σ τ : Fin 2, σ ≠ τ → ρ = σ ∨ ρ = τ) ρ σ τ h
    rcases this with rfl | rfl
    · exact hτ h2
    · exact h1 rfl
  simp only [liftSign, hzx, ite_false]
  exact t.sq_one z x

lemma emb_exchange {W : Type*} [Fintype W] [DecidableEq W] {x y : W} (hxy : x ≠ y) {η : TJConf W}
    {σ τ : Fin 2} (hx : η x = some σ) (hy : η y = some τ) (h : σ ≠ τ) :
    hopTo (y, σ) (y, τ) (hopTo (x, τ) (x, σ) (emb η)) = emb (swapAt x y η) := by
  ext ⟨z, ρ⟩
  simp only [hopTo, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq, Phys.mem_emb]
  by_cases hzx : z = x
  · subst hzx
    rw [Phys.swapAt_left, hy, hx]
    simp only [hxy, false_and, true_and, false_or, not_false_eq_true, Option.some.injEq]
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact h1.symm
      · exact absurd h2.symm h1
    · intro h1; exact Or.inl h1.symm
  · by_cases hzy : z = y
    · subst hzy
      rw [Phys.swapAt_right, hx, hy]
      simp only [hzx, false_and, true_and, not_false_eq_true, Option.some.injEq, false_or]
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        · exact h1.symm
        · exact absurd h2.symm h1
      · intro h1; exact Or.inl h1.symm
    · rw [Phys.swapAt_of_ne hzx hzy]
      simp [hzx, hzy]

variable {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype X]
  [DecidableEq X] (e : W ⊕ X ≃ V)

lemma inner_cpx (u v : EuclideanSpace ℝ (Reg X)) : ∑ T, ⟪cpx u T, cpx v T⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [inner_part]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [part_cpx, part_cpx]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

section Lifted

variable {t : SignRule W} {s₂ : SignRule (X × Fin 2)} {γ : Conf V → ℝ} (hγ : ∀ S, γ S * γ S = 1)
  (hhop : ∀ a b S, b ∈ S → a ∉ S → hopAmp (glue (orb e) (liftSign t) s₂) a b S =
    γ (hopTo a b S) * γ S * hopAmp (stdSign (V × Fin 2)) a b S)
  {g : TJConf W → ℝ} (hg : ∀ η, g η * g η = 1) (hgh : ∀ η η', holes η = holes η' → g η = g η')
  {u : TJConf W → EuclideanSpace ℝ (Reg X)} {ψ : Fock (V × Fin 2)}
  (hψ : ∀ S, ψ S = γ S • lift e g u S)

include hγ hhop hψ in
/-- One term of the exchange on a lifted ensemble. -/
lemma lift_exchange_term {x y : W} (hxy : x ≠ y) (η : TJConf W) (T : Conf X) (σ τ : Fin 2) :
    ((create (e (Sum.inl x), σ) * annihilate (e (Sum.inl x), τ)) *
      (create (e (Sum.inl y), τ) * annihilate (e (Sum.inl y), σ))) ψ (joinS (orb e) (emb η) T) =
      if η x = some σ ∧ η y = some τ then
        γ (joinS (orb e) (emb η) T) • lift e g u (joinS (orb e) (emb (swapAt x y η)) T) else 0 := by
  have hmem : ∀ (S : Conf W) (z : W) (ρ : Fin 2),
      (e (Sum.inl z), ρ) ∈ joinS (orb e) S T ↔ (z, ρ) ∈ S := fun S z ρ => by
    rw [orb_inl, inl_mem_joinS]
  rw [Module.End.mul_apply]
  by_cases hστ : σ = τ
  · subst hστ
    rw [create_annihilate_self_apply, create_annihilate_self_apply]
    simp only [hmem, Phys.mem_emb]
    by_cases hx : η x = some σ
    · by_cases hy : η y = some σ
      · have hsw : swapAt x y η = η := by
          funext z
          by_cases hzx : z = x
          · subst hzx; rw [Phys.swapAt_left, hx, hy]
          · by_cases hzy : z = y
            · subst hzy; rw [Phys.swapAt_right, hx, hy]
            · exact Phys.swapAt_of_ne hzx hzy η
        rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left ⟨hx, hy⟩, hsw, hψ]
      · rw [ite_eq_left hx, ite_eq_right hy, ite_eq_right fun h => hy h.2]
    · rw [ite_eq_right hx, ite_eq_right fun h => hx h.1]
  · have h1 : ((e (Sum.inl x), σ) : V × Fin 2) ≠ (e (Sum.inl x), τ) := fun h => hστ (Prod.ext_iff.mp h).2
    have h2 : ((e (Sum.inl y), τ) : V × Fin 2) ≠ (e (Sum.inl y), σ) := fun h =>
      hστ (Prod.ext_iff.mp h).2.symm
    rw [create_annihilate_apply h1, create_annihilate_apply h2]
    by_cases hx : η x = some σ
    swap
    · have hn : ¬((e (Sum.inl x), σ) ∈ joinS (orb e) (emb η) T ∧
          (e (Sum.inl x), τ) ∉ joinS (orb e) (emb η) T) := fun h =>
        hx ((Phys.mem_emb _ _ _).mp ((hmem _ _ _).mp h.1))
      have hn' : ¬(η x = some σ ∧ η y = some τ) := fun h => hx h.1
      rw [ite_eq_right hn, ite_eq_right hn']
    by_cases hy : η y = some τ
    swap
    · have : ¬((e (Sum.inl y), τ) ∈ hopTo (e (Sum.inl x), τ) (e (Sum.inl x), σ) (joinS (orb e) (emb η) T) ∧
          (e (Sum.inl y), σ) ∉ hopTo (e (Sum.inl x), τ) (e (Sum.inl x), σ) (joinS (orb e) (emb η) T)) := by
        rintro ⟨h3, -⟩
        rw [orb_inl, orb_inl, orb_inl, hopTo_left, inl_mem_joinS] at h3
        simp only [hopTo, Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq, Ne.symm hxy, false_and,
          false_or, Phys.mem_emb] at h3
        exact hy h3.2
      have hn' : ¬(η x = some σ ∧ η y = some τ) := fun h => hy h.2
      rw [ite_eq_right this, ite_eq_right hn', mul_zero, ite_self]
    have a1 : (x, σ) ∈ emb η := (Phys.mem_emb _ _ _).mpr hx
    have a2 : (x, τ) ∉ emb η := by rw [Phys.mem_emb, hx]; simpa using hστ
    have a3 : (y, τ) ∈ hopTo (x, τ) (x, σ) (emb η) := by
      simp [hopTo, hy, Ne.symm hxy]
    have a4 : (y, σ) ∉ hopTo (x, τ) (x, σ) (emb η) := by
      simp [hopTo, Phys.mem_emb, hy, Ne.symm hxy, Ne.symm hστ]
    simp only [orb_inl, hopTo_left, inl_mem_joinS]
    rw [ite_eq_left ⟨a1, a2⟩, ite_eq_left ⟨a3, a4⟩, ite_eq_left ⟨hx, hy⟩, emb_exchange hxy hx hy hστ, hψ]
    have b1 := hhop (orb e (Sum.inl (x, τ))) (orb e (Sum.inl (x, σ))) (joinS (orb e) (emb η) T)
      ((inl_mem_joinS _).mpr a1) (fun h => a2 ((inl_mem_joinS _).mp h))
    have b2 := hhop (orb e (Sum.inl (y, σ))) (orb e (Sum.inl (y, τ)))
      (joinS (orb e) (hopTo (x, τ) (x, σ) (emb η)) T)
      ((inl_mem_joinS _).mpr a3) (fun h => a4 ((inl_mem_joinS _).mp h))
    rw [hopAmp_left, hopAmp_onsite t x (Ne.symm hστ) a2, hopTo_left] at b1
    rw [hopAmp_left, hopAmp_onsite t y hστ a4, hopTo_left, emb_exchange hxy hx hy hστ] at b2
    set S₀ := joinS (orb e) (emb η) T
    set S₁ := joinS (orb e) (hopTo (x, τ) (x, σ) (emb η)) T
    set S₂ := joinS (orb e) (emb (swapAt x y η)) T
    set A := hopAmp (stdSign (V × Fin 2)) (orb e (Sum.inl (x, τ))) (orb e (Sum.inl (x, σ))) S₀
    set B := hopAmp (stdSign (V × Fin 2)) (orb e (Sum.inl (y, σ))) (orb e (Sum.inl (y, τ))) S₁
    have hA : A = γ S₁ * γ S₀ := by
      linear_combination (-A) * hγ S₁ - (γ S₁ * γ S₁ * A) * hγ S₀ - (γ S₁ * γ S₀) * b1
    have hB : B = γ S₂ * γ S₁ := by
      linear_combination (-B) * hγ S₂ - (γ S₂ * γ S₂ * B) * hγ S₁ - (γ S₂ * γ S₁) * b2
    rw [hA, hB]
    simp only [Complex.real_smul]
    have c1 := congrArg (fun r : ℝ => (r : ℂ)) (hγ S₁)
    have c2 := congrArg (fun r : ℝ => (r : ℂ)) (hγ S₂)
    push_cast at c1 c2 ⊢
    linear_combination ((γ S₀ : ℂ) * γ S₂ * γ S₂ * lift e g u S₂) * c1 +
      ((γ S₀ : ℂ) * lift e g u S₂) * c2

include hγ hhop hg hgh hψ in
/-- The singlet expectation of a lifted ensemble. -/
theorem expect_singlet_lift {x y : W} (hxy : x ≠ y) :
    expect (singletOp (e (Sum.inl x)) (e (Sum.inl y))) ψ = singletIn x y (fun _ => True) u := by
  have hval : ∀ (η : TJConf W) (T : Conf X),
      singletOp (e (Sum.inl x)) (e (Sum.inl y)) ψ (joinS (orb e) (emb η) T) =
        if η x ≠ none ∧ η y ≠ none then (γ (joinS (orb e) (emb η) T) / 2) •
          (g η • cpx (u η) T - g η • cpx (u (swapAt x y η)) T) else 0 := by
    intro η T
    have hsum : ∑ σ : Fin 2, ∑ τ : Fin 2,
        ((create (e (Sum.inl x), σ) * annihilate (e (Sum.inl x), τ)) *
          (create (e (Sum.inl y), τ) * annihilate (e (Sum.inl y), σ))) ψ (joinS (orb e) (emb η) T) =
        if η x ≠ none ∧ η y ≠ none then
          γ (joinS (orb e) (emb η) T) • lift e g u (joinS (orb e) (emb (swapAt x y η)) T) else 0 := by
      simp_rw [lift_exchange_term e hγ hhop hψ hxy]
      cases hx : η x with
      | none => simp
      | some σ₀ =>
        cases hy : η y with
        | none => simp
        | some τ₀ => simp [ite_and]
    have hocc : ∀ z : W, siteOcc (joinS (orb e) (emb η) T) (e (Sum.inl z)) =
        if η z = none then 0 else 1 := by
      intro z
      rw [← siteOcc_emb]
      unfold siteOcc
      refine Finset.sum_congr rfl fun σ _ => if_congr ?_ rfl rfl
      rw [orb_inl, inl_mem_joinS]
    unfold singletOp
    rw [spin_dot]
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
      end_sum_apply, hsum]
    rw [Module.End.mul_apply, singleOp_apply, singleOp_apply, Module.End.mul_apply, siteNumber_apply,
      siteNumber_apply, hocc, hocc]
    by_cases hx : η x = none
    · simp [hx]
    by_cases hy : η y = none
    · simp [hy]
    have hh : g (swapAt x y η) = g η := hgh _ _ (holes_swapAt_exchange hx hy)
    simp only [hx, hy, ne_eq, not_false_eq_true, and_self, ite_true, ite_false]
    rw [hψ, lift_emb, lift_emb, hh]
    simp only [Complex.real_smul]
    push_cast
    ring
  have hγn : ∀ S (z w : ℂ), ⟪γ S • z, (γ S / 2) • w⟫_ℝ = 1 / 2 * ⟪z, w⟫_ℝ := by
    intro S z w
    rw [real_inner_smul_left, real_inner_smul_right]
    linear_combination (⟪z, w⟫_ℝ / 2) * hγ S
  have hgn : ∀ η (z w : ℂ), ⟪g η • z, g η • w⟫_ℝ = ⟪z, w⟫_ℝ := by
    intro η z w
    rw [real_inner_smul_left, real_inner_smul_right]
    linear_combination (⟪z, w⟫_ℝ) * hg η
  have h1 : expect (singletOp (e (Sum.inl x)) (e (Sum.inl y))) ψ =
      ∑ η : TJConf W, if η x ≠ none ∧ η y ≠ none then
        1 / 2 * (‖u η‖ ^ 2 - ⟪u η, u (swapAt x y η)⟫_ℝ) else 0 := by
    rw [expect_eq, sum_proj e]
    · refine Finset.sum_congr rfl fun η _ => ?_
      by_cases hc : η x ≠ none ∧ η y ≠ none
      · rw [ite_eq_left hc]
        have : ∀ T, ⟪ψ (joinS (orb e) (emb η) T),
            singletOp (e (Sum.inl x)) (e (Sum.inl y)) ψ (joinS (orb e) (emb η) T)⟫_ℝ =
            1 / 2 * (⟪cpx (u η) T, cpx (u η) T⟫_ℝ - ⟪cpx (u η) T, cpx (u (swapAt x y η)) T⟫_ℝ) := by
          intro T
          rw [hval, ite_eq_left hc, hψ, lift_emb, hγn, inner_sub_right, hgn, hgn]
        simp_rw [this]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, inner_cpx, inner_cpx, real_inner_self_eq_norm_sq]
      · rw [ite_eq_right hc]
        refine Finset.sum_eq_zero fun T _ => ?_
        rw [hval, ite_eq_right hc, inner_zero_right]
    · intro S T hS
      rw [hψ, lift_off e g u T hS, smul_zero, inner_zero_left]
  rw [h1]
  unfold singletIn
  have h2 : ∑ η : TJConf W, (if η x ≠ none ∧ η y ≠ none then ‖u (swapAt x y η)‖ ^ 2 else 0) =
      ∑ η : TJConf W, if η x ≠ none ∧ η y ≠ none then ‖u η‖ ^ 2 else 0 := by
    have := Equiv.sum_comp (Function.Involutive.toPerm (swapAt x y) (Phys.swapAt_swapAt x y))
      fun η : TJConf W => if η x ≠ none ∧ η y ≠ none then ‖u η‖ ^ 2 else 0
    rw [← this]
    refine Finset.sum_congr rfl fun η _ => ?_
    change _ = if swapAt x y η x ≠ none ∧ swapAt x y η y ≠ none then ‖u (swapAt x y η)‖ ^ 2 else 0
    rw [Phys.swapAt_left, Phys.swapAt_right]
    exact if_congr and_comm rfl rfl
  have h3 : ∀ η : TJConf W, (if True ∧ η x ≠ none ∧ η y ≠ none then
      ‖u (swapAt x y η) - u η‖ ^ 2 / 4 else 0) =
      1 / 4 * (if η x ≠ none ∧ η y ≠ none then ‖u (swapAt x y η)‖ ^ 2 else 0) +
      1 / 4 * (if η x ≠ none ∧ η y ≠ none then ‖u η‖ ^ 2 else 0) -
      1 / 2 * (if η x ≠ none ∧ η y ≠ none then ⟪u η, u (swapAt x y η)⟫_ℝ else 0) := by
    intro η
    by_cases hc : η x ≠ none ∧ η y ≠ none
    · rw [ite_eq_left ⟨trivial, hc⟩, ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, norm_sub_sq_real,
        real_inner_comm]
      ring
    · rw [ite_eq_right fun h => hc h.2, ite_eq_right hc, ite_eq_right hc, ite_eq_right hc]; ring
  simp_rw [h3, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h2]
  have h4 : ∀ η : TJConf W, (if η x ≠ none ∧ η y ≠ none then
      1 / 2 * (‖u η‖ ^ 2 - ⟪u η, u (swapAt x y η)⟫_ℝ) else 0) =
      1 / 2 * (if η x ≠ none ∧ η y ≠ none then ‖u η‖ ^ 2 else 0) -
      1 / 2 * (if η x ≠ none ∧ η y ≠ none then ⟪u η, u (swapAt x y η)⟫_ℝ else 0) := by
    intro η; split_ifs <;> ring
  simp_rw [h4, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end Lifted

end HubbardCoexistence.Phys.Pin
