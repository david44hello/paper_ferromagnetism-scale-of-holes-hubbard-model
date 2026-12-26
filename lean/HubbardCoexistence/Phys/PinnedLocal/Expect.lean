-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PinnedLocal.Gauge
public import HubbardCoexistence.Phys.Droplet
public import HubbardCoexistence.Phys.Crossover.Singlet
import Mathlib

/-! # Expectations of the local operators in the vacancy gauge -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Pinned

open scoped BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Gauged amplitudes of a Fock vector on the projected configurations. -/
def gst (g : TJConf V → ℝ) (ψ : Fock (V × Fin 2)) : TJConf V → ℂ := fun η => (g η : ℂ) * ψ (emb η)

section Linear

variable {ι : Type*} [Fintype ι]

lemma expect_add (A B : Module.End ℂ (Fock ι)) (ψ : Fock ι) :
    expect (A + B) ψ = expect A ψ + expect B ψ := by
  simp [expect, inner_add_right]

lemma expect_sub (A B : Module.End ℂ (Fock ι)) (ψ : Fock ι) :
    expect (A - B) ψ = expect A ψ - expect B ψ := by
  simp [expect, inner_sub_right]

lemma expect_smul (c : ℝ) (A : Module.End ℂ (Fock ι)) (ψ : Fock ι) :
    expect ((c : ℂ) • A) ψ = c * expect A ψ := by
  unfold expect
  rw [LinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul]

lemma expect_sum {α : Type*} (T : Finset α) (A : α → Module.End ℂ (Fock ι)) (ψ : Fock ι) :
    expect (∑ i ∈ T, A i) ψ = ∑ i ∈ T, expect (A i) ψ := by
  simp [expect, LinearMap.sum_apply, inner_sum]

end Linear

section Diagonal

variable {G : SimpleGraph V} {g : TJConf V → ℝ} {ψ : Fock (V × Fin 2)}

/-- Expectations in the projected space as sums over projected configurations. -/
lemma expect_emb (A : Module.End ℂ (Fock (V × Fin 2))) (hψ : ψ ∈ projectedSpace V) :
    expect A ψ = ∑ η, (⟪ψ (emb η), A ψ (emb η)⟫_ℂ).re := by
  unfold expect
  rw [PiLp.inner_apply, Complex.re_sum]
  symm
  refine Fintype.sum_of_injective emb emb_injective _ _ (fun S hS => ?_) fun η => rfl
  have : ψ S = 0 := by
    refine hψ S fun hd => hS ?_
    obtain ⟨η, rfl⟩ := exists_emb_of_noDouble hd
    exact ⟨η, rfl⟩
  simp [this]

omit [DecidableEq V] in
lemma norm_gst_sq (hg : ∀ η, g η * g η = 1) (η : TJConf V) :
    ‖gst g ψ η‖ ^ 2 = ‖ψ (emb η)‖ ^ 2 := by
  unfold gst
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, hg, one_mul]

/-- Diagonal operators. -/
lemma expect_diag (hg : ∀ η, g η * g η = 1) (A : Module.End ℂ (Fock (V × Fin 2)))
    (hψ : ψ ∈ projectedSpace V) (a : TJConf V → ℝ) (hA : ∀ η, A ψ (emb η) = (a η : ℂ) * ψ (emb η)) :
    expect A ψ = ∑ η, a η * ‖gst g ψ η‖ ^ 2 := by
  rw [expect_emb A hψ]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [hA, norm_gst_sq hg, ← smul_eq_mul, inner_smul_right, Complex.re_ofReal_mul,
    inner_self_eq_norm_sq_to_K]
  norm_cast

lemma nsq_gst (hg : ∀ η, g η * g η = 1) (hψ : ψ ∈ projectedSpace V) : nsq (gst g ψ) = ‖ψ‖ ^ 2 := by
  have h := expect_diag hg (1 : Module.End ℂ (Fock (V × Fin 2))) hψ (fun _ => 1) (by simp)
  simp only [one_mul] at h
  unfold nsq
  rw [← h]
  simp only [expect, Module.End.one_apply]
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

lemma deficit_apply_emb (x : V) (ψ : Fock (V × Fin 2)) (η : TJConf V) :
    (1 - siteNumber x : Module.End ℂ (Fock (V × Fin 2))) ψ (emb η) =
      ((if η x = none then 1 else 0 : ℝ) : ℂ) * ψ (emb η) := by
  rw [LinearMap.sub_apply, PiLp.sub_apply, siteNumber_apply, Module.End.one_apply, siteOcc_emb]
  split_ifs <;> simp

lemma vacancy_apply_emb (x : V) (ψ : Fock (V × Fin 2)) (η : TJConf V) :
    vacancyOp x ψ (emb η) = ((if η x = none then 1 else 0 : ℝ) : ℂ) * ψ (emb η) := by
  unfold vacancyOp
  rw [Module.End.mul_apply]
  simp only [LinearMap.sub_apply, PiLp.sub_apply, Module.End.one_apply,
    create_annihilate_self_apply, mem_emb]
  cases h : η x with
  | none => simp
  | some σ => fin_cases σ <;> simp

lemma single_apply_emb (x : V) (ψ : Fock (V × Fin 2)) (η : TJConf V) :
    singleOp x ψ (emb η) = ((if η x ≠ none then 1 else 0 : ℝ) : ℂ) * ψ (emb η) := by
  rw [singleOp_apply, siteOcc_emb]
  by_cases h : η x = none
  · simp [h]
  · simp [h]; ring

lemma vacProb_eq {H : Type*} [NormedAddCommGroup H] (x : V) (φ : TJConf V → H) :
    vacProb x φ = ∑ η, (if η x = none then 1 else 0 : ℝ) * ‖φ η‖ ^ 2 := by
  unfold vacProb
  exact Finset.sum_congr rfl fun η _ => by split_ifs <;> simp

lemma expect_vacancy (hg : ∀ η, g η * g η = 1) (hψ : ψ ∈ projectedSpace V) (x : V) :
    expect (vacancyOp x) ψ = vacProb x (gst g ψ) := by
  rw [expect_diag hg _ hψ _ (vacancy_apply_emb x ψ), vacProb_eq]

lemma expect_deficit (hg : ∀ η, g η * g η = 1) (hψ : ψ ∈ projectedSpace V) (D : Finset V) :
    expect (deficitOp D) ψ = ∑ x ∈ D, vacProb x (gst g ψ) := by
  unfold deficitOp
  rw [expect_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [expect_diag hg _ hψ _ (deficit_apply_emb x ψ), vacProb_eq]

/-- The projected Hamiltonian in the gauged amplitudes. -/
lemma expect_tJ [DecidableRel G.Adj] (hg : IsVacancyGauge G g) (hψ : ψ ∈ projectedSpace V) (J : ℝ) :
    expect (tJOp G J) ψ = qf (tjMat (stdSign V) G J) (gst g ψ) := by
  rw [expect_emb _ hψ]
  unfold qf
  refine Finset.sum_congr rfl fun η' _ => ?_
  rw [tJOp_apply hg J hψ, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [gst, Complex.inner, RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

end Diagonal

/-! ### Spins -/

section Spins

variable {G : SimpleGraph V} {g : TJConf V → ℝ} {ψ : Fock (V × Fin 2)}

lemma expect_singlet (hg : IsFullGauge G g) (hψ : ψ ∈ projectedSpace V) {x y : V} (hxy : x ≠ y) :
    expect (singletOp x y) ψ = singletIn x y (fun _ => True) (gst g ψ) := by
  rw [← Crossover.sngl_eq_singletIn, ← Crossover.qf_singletMat, expect_emb _ hψ]
  unfold qf
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [singletOp_pair hg ψ hxy η]
  have hsymm : ∀ η' : TJConf V, singletMat x y η η' = if η x ≠ none ∧ η y ≠ none then
      ((if η' = η then 1 else 0) - (if η' = swapAt x y η then 1 else 0)) / 2 else 0 := by
    intro η'
    rw [singletMat_symm]; rfl
  simp_rw [hsymm]
  by_cases h : η x ≠ none ∧ η y ≠ none
  swap
  · simp [h]
  simp only [ite_eq_left h]
  have hterm : ∀ η' : TJConf V, ((if η' = η then (1 : ℝ) else 0) -
      (if η' = swapAt x y η then 1 else 0)) / 2 * ⟪gst g ψ η, gst g ψ η'⟫_ℝ =
      (if η' = η then ⟪gst g ψ η, gst g ψ η'⟫_ℝ / 2 else 0) -
        if η' = swapAt x y η then ⟪gst g ψ η, gst g ψ η'⟫_ℝ / 2 else 0 := by
    intro η'; split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    ite_eq_left (Finset.mem_univ _), real_inner_self_eq_norm_sq, norm_gst_sq hg.sq_one]
  have h2 : ‖ψ (emb η)‖ ^ 2 = (ψ (emb η)).re * (ψ (emb η)).re + (ψ (emb η)).im * (ψ (emb η)).im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [h2]
  have e2 : ((2 : ℂ)) = ((2 : ℝ) : ℂ) := by norm_num
  rw [e2, RCLike.inner_apply]
  simp only [gst, Complex.inner, map_mul, Complex.conj_ofReal, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.sub_re, Complex.sub_im]
  ring

/-- `S_x · S_x = 3/4` on an occupied site. -/
lemma spin_self_apply_emb (x : V) (ψ : Fock (V × Fin 2)) (η : TJConf V) :
    (∑ a : Fin 3, spinOp a x * spinOp a x : Module.End ℂ (Fock (V × Fin 2))) ψ (emb η) =
      ((if η x ≠ none then 3 / 4 else 0 : ℝ) : ℂ) * ψ (emb η) := by
  rw [spin_dot]
  have key : ∀ σ τ : Fin 2, ((create (x, σ) * annihilate (x, τ)) *
      (create (x, τ) * annihilate (x, σ))) ψ (emb η) = if η x = some σ then ψ (emb η) else 0 := by
    intro σ τ
    rw [Module.End.mul_apply]
    by_cases hστ : σ = τ
    · subst hστ
      rw [create_annihilate_self_apply, create_annihilate_self_apply]
      simp only [mem_emb]
      split_ifs <;> rfl
    · have h1 : ((x, σ) : V × Fin 2) ≠ (x, τ) := fun h => hστ (Prod.ext_iff.mp h).2
      rw [create_annihilate_apply h1]
      simp only [mem_emb]
      by_cases hx : η x = some σ
      · have hσ : (x, σ) ∈ emb η := (mem_emb _ _ _).mpr hx
        have hτ : (x, τ) ∉ emb η := by rw [mem_emb, hx]; simpa using hστ
        rw [ite_eq_left ⟨hx, by rw [hx]; simpa using hστ⟩, create_annihilate_apply h1.symm,
          ite_eq_left ⟨by simp [hopTo], by simp [hopTo, h1]⟩, ite_eq_left hx, ← mul_assoc,
          ← Complex.ofReal_mul]
        have h2 := hopAmp_reverse (stdSign (V × Fin 2)) (a := (x, τ)) (b := (x, σ)) (S := emb η) hτ
        have h3 : hopTo (x, σ) (x, τ) (hopTo (x, τ) (x, σ) (emb η)) = emb η := by
          unfold hopTo
          rw [Finset.erase_insert (fun h => hτ (Finset.mem_of_mem_erase h)), Finset.insert_erase hσ]
        rw [h3, h2, hopAmp_mul_self, Complex.ofReal_one, one_mul]
      · rw [ite_eq_right fun h => hx h.1, ite_eq_right hx]
  simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    end_sum_apply, key]
  rw [Module.End.mul_apply, siteNumber_apply, siteNumber_apply, siteOcc_emb]
  cases h : η x with
  | none => simp
  | some σ => fin_cases σ <;> simp <;> ring

lemma expect_spin_self (hg : ∀ η, g η * g η = 1) (hψ : ψ ∈ projectedSpace V) (x : V) :
    expect (∑ a : Fin 3, spinOp a x * spinOp a x) ψ =
      3 / 4 * (nsq (gst g ψ) - vacProb x (gst g ψ)) := by
  rw [expect_diag hg _ hψ _ (spin_self_apply_emb x ψ), vacProb_eq]
  unfold nsq
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun η _ => by by_cases h : η x = none <;> simp [h]

lemma expect_spin_pair (hg : IsFullGauge G g) (hψ : ψ ∈ projectedSpace V)
    (h1 : SuppOn (fun η => (holes η).card = 1) (gst g ψ)) {x y : V} (hxy : x ≠ y) :
    expect (∑ a : Fin 3, spinOp a x * spinOp a y) ψ =
      1 / 4 * (nsq (gst g ψ) - vacProb x (gst g ψ) - vacProb y (gst g ψ)) -
        singletIn x y (fun _ => True) (gst g ψ) := by
  have e : (∑ a : Fin 3, spinOp a x * spinOp a y : Module.End ℂ (Fock (V × Fin 2))) =
      ((1 / 4 : ℝ) : ℂ) • (singleOp x * singleOp y) - singletOp x y := by
    have hc : ((1 / 4 : ℝ) : ℂ) = 1 / 4 := by norm_num
    unfold singletOp
    rw [hc, sub_sub_cancel]
  rw [e, expect_sub, expect_smul, expect_singlet hg hψ hxy]
  congr 2
  have hd : ∀ η, (singleOp x * singleOp y : Module.End ℂ (Fock (V × Fin 2))) ψ (emb η) =
      ((if η x ≠ none ∧ η y ≠ none then 1 else 0 : ℝ) : ℂ) * ψ (emb η) := by
    intro η
    rw [Module.End.mul_apply, single_apply_emb, single_apply_emb]
    by_cases hx : η x = none <;> by_cases hy : η y = none <;> simp [hx, hy]
  rw [expect_diag hg.sq_one _ hψ _ hd, vacProb_eq, vacProb_eq]
  unfold nsq
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hη : (holes η).card = 1
  · by_cases hx : η x = none <;> by_cases hy : η y = none
    · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hη
      have a1 : x ∈ holes η := (mem_holes _ _).mpr hx
      have a2 : y ∈ holes η := (mem_holes _ _).mpr hy
      rw [hz, Finset.mem_singleton] at a1 a2
      exact absurd (a1.trans a2.symm) hxy
    all_goals simp [hx, hy]
  · simp [h1 η hη]

/-- Singlet expectations summed over ordered pairs of distinct sites of `D`. -/
def pairSum {H : Type*} [NormedAddCommGroup H] (D : Finset V) (φ : TJConf V → H) : ℝ :=
  ∑ x ∈ D, ∑ y ∈ D, if x ≠ y then
    ∑ η, (if η x ≠ none ∧ η y ≠ none then ‖φ (swapAt x y η) - φ η‖ ^ 2 / 4 else 0) else 0

/-- The squared total spin of `D` in a normalized state with one vacancy. -/
theorem expect_totalSpinSq (hg : IsFullGauge G g) (hψ : ψ ∈ projectedSpace V)
    (h1 : SuppOn (fun η => (holes η).card = 1) (gst g ψ)) (hn : nsq (gst g ψ) = 1) (D : Finset V) :
    expect (totalSpinSq D) ψ =
      (D.card : ℝ) ^ 2 / 4 + D.card / 2 -
        (D.card / 2 + 1 / 4) * ∑ x ∈ D, vacProb x (gst g ψ) - pairSum D (gst g ψ) := by
  set φ := gst g ψ with hφ
  set N : ℝ := (D.card : ℝ) with hN
  set Q := ∑ x ∈ D, vacProb x φ with hQ
  have e : totalSpinSq D = ∑ x ∈ D, ∑ y ∈ D, ∑ a : Fin 3, spinOp a x * spinOp a y := by
    unfold totalSpinSq
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [e, expect_sum]
  have hrow : ∀ x ∈ D, expect (∑ y ∈ D, ∑ a : Fin 3, spinOp a x * spinOp a y) ψ =
      1 / 2 - 1 / 2 * vacProb x φ + 1 / 4 * (N * (1 - vacProb x φ) - Q) + 1 / 4 * vacProb x φ -
        ∑ y ∈ D, if x ≠ y then
          ∑ η, (if η x ≠ none ∧ η y ≠ none then ‖φ (swapAt x y η) - φ η‖ ^ 2 / 4 else 0) else 0 := by
    intro x hx
    rw [expect_sum]
    have hy : ∀ y ∈ D, expect (∑ a : Fin 3, spinOp a x * spinOp a y) ψ =
        ((if x = y then 1 / 2 - 1 / 4 * vacProb x φ else 0) +
          1 / 4 * (1 - vacProb x φ - vacProb y φ)) -
        if x ≠ y then
          ∑ η, (if η x ≠ none ∧ η y ≠ none then ‖φ (swapAt x y η) - φ η‖ ^ 2 / 4 else 0) else 0 := by
      intro y _
      by_cases hxy : x = y
      · subst hxy
        rw [expect_spin_self hg.sq_one hψ, hn]
        simp only [ne_eq, not_true_eq_false, ite_false, ite_true]
        ring
      · rw [expect_spin_pair hg hψ h1 hxy, hn]
        simp [hxy, singletIn, hφ]
    rw [Finset.sum_congr rfl hy, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
      ite_eq_left hx, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hrow, Finset.sum_sub_distrib]
  unfold pairSum
  congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul]
  rw [← hQ, ← hN]
  ring

end Spins

end HubbardCoexistence.Phys.Pinned
