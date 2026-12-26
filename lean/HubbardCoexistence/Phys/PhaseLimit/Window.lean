-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseDefs
import Mathlib

/-! # Spin matrices of a finite set of sites -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.PhaseLimit

open scoped BigOperators ComplexOrder

variable {V ι ι' : Type*} [Fintype V] [DecidableEq V]

/-- The configuration `η` with the spins `τ` written on the sites `e i`. -/
def putSpins (e : ι → V) (τ : ι → Fin 2) (η : TJConf V) : TJConf V := by
  classical
  exact fun y => if h : ∃ i, e i = y then some (τ h.choose) else η y

/-- The event that the sites `e i` carry the spins `σ i`. -/
def HasSpins (e : ι → V) (σ : ι → Fin 2) (η : TJConf V) : Prop := ∀ i, η (e i) = some (σ i)

section Put

variable {e : ι → V}

omit [Fintype V] [DecidableEq V] in
lemma putSpins_apply (he : Function.Injective e) (τ : ι → Fin 2) (η : TJConf V) (i : ι) :
    putSpins e τ η (e i) = some (τ i) := by
  have h : ∃ k, e k = e i := ⟨i, rfl⟩
  unfold putSpins
  rw [dite_eq_left h, he h.choose_spec]

omit [Fintype V] [DecidableEq V] in
lemma putSpins_of_ne {y : V} (h : ∀ i, e i ≠ y) (τ : ι → Fin 2) (η : TJConf V) :
    putSpins e τ η y = η y := by
  unfold putSpins
  rw [dite_eq_right (by simpa using h)]

omit [Fintype V] [DecidableEq V] in
lemma putSpins_eq (he : Function.Injective e) {τ : ι → Fin 2} {η ζ : TJConf V}
    (h1 : HasSpins e τ ζ) (h2 : ∀ y, (∀ i, e i ≠ y) → ζ y = η y) : putSpins e τ η = ζ := by
  funext y
  by_cases h : ∃ i, e i = y
  · obtain ⟨i, rfl⟩ := h
    rw [putSpins_apply he, h1 i]
  · have h' : ∀ i, e i ≠ y := by simpa using h
    rw [putSpins_of_ne h', h2 y h']

omit [Fintype V] [DecidableEq V] in
lemma hasSpins_put (he : Function.Injective e) (τ : ι → Fin 2) (η : TJConf V) :
    HasSpins e τ (putSpins e τ η) := putSpins_apply he τ η

omit [Fintype V] [DecidableEq V] in
lemma putSpins_put (he : Function.Injective e) (σ τ : ι → Fin 2) (η : TJConf V) :
    putSpins e σ (putSpins e τ η) = putSpins e σ η :=
  putSpins_eq he (hasSpins_put he σ η) fun y hy => by
    rw [putSpins_of_ne hy, putSpins_of_ne hy]

omit [Fintype V] [DecidableEq V] in
lemma putSpins_self (he : Function.Injective e) {σ : ι → Fin 2} {η : TJConf V}
    (h : HasSpins e σ η) : putSpins e σ η = η := putSpins_eq he h fun _ _ => rfl

open Classical in
/-- Changing the spins on the sites `e i` moves one event onto another. -/
lemma sum_put {M : Type*} [AddCommMonoid M] (he : Function.Injective e) (σ τ : ι → Fin 2)
    (f : TJConf V → M) :
    ∑ η, (if HasSpins e σ η then f (putSpins e τ η) else 0) =
      ∑ η, if HasSpins e τ η then f η else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (putSpins e τ) (putSpins e σ) ?_ ?_ ?_ ?_ ?_
  · intro η _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hasSpins_put he τ η⟩
  · intro η _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hasSpins_put he σ η⟩
  · intro η hη
    rw [putSpins_put he, putSpins_self he (Finset.mem_filter.mp hη).2]
  · intro η hη
    rw [putSpins_put he, putSpins_self he (Finset.mem_filter.mp hη).2]
  · intro η _
    rfl

omit [Fintype V] [DecidableEq V] in
lemma exists_hasSpins {η : TJConf V} (h : ∀ i, η (e i) ≠ none) : ∃ σ, HasSpins e σ η :=
  ⟨fun i => (η (e i)).get (Option.isSome_iff_ne_none.mpr (h i)), fun i => by simp⟩

omit [Fintype V] [DecidableEq V] in
lemma HasSpins.unique {σ σ' : ι → Fin 2} {η : TJConf V} (h : HasSpins e σ η)
    (h' : HasSpins e σ' η) : σ = σ' :=
  funext fun i => Option.some.inj ((h i).symm.trans (h' i))

omit [Fintype V] [DecidableEq V] in
lemma HasSpins.ne_none {σ : ι → Fin 2} {η : TJConf V} (h : HasSpins e σ η) (i : ι) :
    η (e i) ≠ none := by simp [h i]

open Classical in
omit [Fintype V] [DecidableEq V] in
/-- Summing over the spins of an occupied set of sites. -/
lemma sum_hasSpins [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommMonoid M] (η : TJConf V) (c : M) :
    ∑ σ : ι → Fin 2, (if HasSpins e σ η then c else 0) = if ∀ i, η (e i) ≠ none then c else 0 := by
  split_ifs with h
  · obtain ⟨σ, hσ⟩ := exists_hasSpins h
    rw [Finset.sum_eq_single σ (fun τ _ hτ => ite_eq_right fun h' => hτ (h'.unique hσ)) (by simp),
      ite_eq_left hσ]
  · exact Finset.sum_eq_zero fun σ _ => ite_eq_right fun hσ => h hσ.ne_none

end Put

/-! ### The spin matrix -/

open Classical in
/-- Spin matrix of the sites `e i` in the vector `φ`. -/
def spinMat (φ : TJConf V → ℂ) (e : ι → V) (σ τ : ι → Fin 2) : ℂ :=
  ∑ η, if HasSpins e σ η then starRingEnd ℂ (φ (putSpins e τ η)) * φ η else 0

lemma placeWindow_eq {d L : ℕ} (x : Site d L) (W : Window d) (τ : W → Fin 2)
    (η : TJConf (Site d L)) :
    placeWindow x W τ η = putSpins (fun i : W => x + toTorus L i.1) τ η := by
  funext y
  unfold placeWindow putSpins
  by_cases h : ∃ i : W, x + toTorus L i.1 = y
  · rw [dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h]

lemma windowMat_eq {d L : ℕ} [NeZero L] (φ : TJConf (Site d L) → ℂ) (x : Site d L) (W : Window d)
    (σ τ : W → Fin 2) :
    windowMat φ x W σ τ = spinMat φ (fun i : W => x + toTorus L i.1) σ τ := by
  unfold windowMat spinMat
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases h : HasSpins (fun i : W => x + toTorus L i.1) σ η
  · have h' : ∀ i : W, η (x + toTorus L i.1) = some (σ i) := h
    rw [ite_eq_left h', ite_eq_left h, placeWindow_eq]
  · have h' : ¬∀ i : W, η (x + toTorus L i.1) = some (σ i) := h
    rw [ite_eq_right h', ite_eq_right h]

variable {φ : TJConf V → ℂ} {e : ι → V}

open Classical in
lemma spinMat_gram (he : Function.Injective e) (σ τ : ι → Fin 2) :
    spinMat φ e σ τ = ∑ η, if HasSpins e (fun _ => 0) η then
      φ (putSpins e σ η) * starRingEnd ℂ (φ (putSpins e τ η)) else 0 := by
  unfold spinMat
  rw [← sum_put he (fun _ => 0) σ]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [putSpins_put he, mul_comm]

lemma spinMat_posSemidef [Fintype ι] [DecidableEq ι] (he : Function.Injective e) :
    (Matrix.of (spinMat φ e)).PosSemidef := by
  classical
  have h : Matrix.of (spinMat φ e) = ∑ η, if HasSpins e (fun _ => 0) η then
      Matrix.vecMulVec (fun σ => φ (putSpins e σ η)) (star fun σ => φ (putSpins e σ η)) else 0 := by
    ext σ τ
    rw [Matrix.sum_apply, Matrix.of_apply, spinMat_gram he]
    refine Finset.sum_congr rfl fun η _ => ?_
    split_ifs
    · rfl
    · rfl
  rw [h]
  refine Matrix.posSemidef_sum _ fun η _ => ?_
  split_ifs
  · exact Matrix.posSemidef_vecMulVec_self_star _
  · exact Matrix.PosSemidef.zero

open Classical in
/-- Entries on an event that does not depend on the spins are bounded by its probability. -/
lemma norm_event_le (he : Function.Injective e) (P : TJConf V → Prop)
    (hP : ∀ τ η, P (putSpins e τ η) ↔ P η) (σ τ : ι → Fin 2) :
    ‖∑ η, if HasSpins e σ η ∧ P η then starRingEnd ℂ (φ (putSpins e τ η)) * φ η else 0‖ ≤
      ∑ η, if P η then ‖φ η‖ ^ 2 else 0 := by
  set f : TJConf V → ℝ := fun η => if P η then ‖φ η‖ ^ 2 else 0 with hf
  have hf0 : ∀ η, 0 ≤ f η := fun η => by simp only [hf]; split_ifs <;> positivity
  have hle : ∀ ρ : ι → Fin 2, ∑ η, (if HasSpins e ρ η then f η else 0) ≤ ∑ η, f η := fun ρ =>
    Finset.sum_le_sum fun η _ => by split_ifs; exacts [le_rfl, hf0 η]
  have h1 : ‖∑ η, if HasSpins e σ η ∧ P η then starRingEnd ℂ (φ (putSpins e τ η)) * φ η else 0‖ ≤
      ∑ η, ((if HasSpins e σ η then f (putSpins e τ η) else 0) +
        if HasSpins e σ η then f η else 0) / 2 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun η _ => ?_)
    by_cases h : HasSpins e σ η
    · by_cases hp : P η
      · rw [ite_eq_left ⟨h, hp⟩, ite_eq_left h, ite_eq_left h]
        simp only [hf, hP, ite_eq_left hp]
        rw [norm_mul, RCLike.norm_conj]
        nlinarith [sq_nonneg (‖φ (putSpins e τ η)‖ - ‖φ η‖)]
      · rw [ite_eq_right fun h' => hp h'.2, ite_eq_left h, ite_eq_left h]
        simp [hf, hP, hp]
    · simp [h]
  refine h1.trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_put he]
  linarith [hle σ, hle τ]

lemma norm_spinMat_le (he : Function.Injective e) (σ τ : ι → Fin 2) :
    ‖spinMat φ e σ τ‖ ≤ nsq φ := by
  classical
  have := norm_event_le (φ := φ) he (fun _ => True) (fun _ _ => Iff.rfl) σ τ
  simpa [spinMat, nsq] using this

open Classical in
lemma vacancy_event_le [Fintype ι] [DecidableEq ι] (e : ι → V) (P : TJConf V → Prop)
    (hP : ∀ η, P η → ∃ i, η (e i) = none) :
    (∑ η, if P η then ‖φ η‖ ^ 2 else 0) ≤ ∑ i, vacProb (e i) φ := by
  unfold vacProb
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun η _ => ?_
  have h0 : ∀ i ∈ Finset.univ, 0 ≤ if η (e i) = none then ‖φ η‖ ^ 2 else 0 := fun i _ => by
    split_ifs <;> positivity
  split_ifs with h
  · obtain ⟨i, hi⟩ := hP η h
    exact (by simp [hi] : ‖φ η‖ ^ 2 ≤ if η (e i) = none then ‖φ η‖ ^ 2 else 0).trans
      (Finset.single_le_sum h0 (Finset.mem_univ i))
  · exact Finset.sum_nonneg h0

open Classical in
lemma trace_spinMat [Fintype ι] [DecidableEq ι] (he : Function.Injective e) :
    ∑ σ, spinMat φ e σ σ = ∑ η, if ∀ i, η (e i) ≠ none then ((‖φ η‖ ^ 2 : ℝ) : ℂ) else 0 := by
  unfold spinMat
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← sum_hasSpins]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with h
  · rw [putSpins_self he h, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · rfl

lemma norm_trace_sub_le [Fintype ι] [DecidableEq ι] (he : Function.Injective e) :
    ‖∑ σ, spinMat φ e σ σ - (nsq φ : ℂ)‖ ≤ ∑ i, vacProb (e i) φ := by
  classical
  have h : ∑ σ, spinMat φ e σ σ - (nsq φ : ℂ) =
      -((∑ η, if ¬∀ i, η (e i) ≠ none then ‖φ η‖ ^ 2 else 0 : ℝ) : ℂ) := by
    rw [trace_spinMat he, eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, sub_eq_zero]
    unfold nsq
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η _ => ?_
    split_ifs <;> simp
  rw [h, norm_neg, Complex.norm_real, Real.norm_of_nonneg
    (Finset.sum_nonneg fun η _ => by split_ifs <;> positivity)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun η _ => ?_))
    (vacancy_event_le e (fun η => ¬∀ i, η (e i) ≠ none) fun η hη => by simpa using hη)
  by_cases hη : ∀ i, η (e i) ≠ none
  · rw [ite_eq_right (not_not.mpr hη), ite_eq_right (not_not.mpr hη)]
  · rw [ite_eq_left hη, ite_eq_left hη]

/-- Relabelling the sites. -/
lemma spinMat_comp {g : ι' → ι} (hg : Function.Bijective g) (he : Function.Injective e)
    (σ τ : ι → Fin 2) : spinMat φ (e ∘ g) (σ ∘ g) (τ ∘ g) = spinMat φ e σ τ := by
  classical
  unfold spinMat
  refine Finset.sum_congr rfl fun η _ => ?_
  have h1 : HasSpins (e ∘ g) (σ ∘ g) η ↔ HasSpins e σ η :=
    ⟨fun h i => by obtain ⟨k, rfl⟩ := hg.2 i; exact h k, fun h k => h (g k)⟩
  have h2 : putSpins (e ∘ g) (τ ∘ g) η = putSpins e τ η :=
    putSpins_eq (he.comp hg.1) (fun k => putSpins_apply he τ η (g k)) fun y hy =>
      putSpins_of_ne (fun i => by obtain ⟨k, rfl⟩ := hg.2 i; exact hy k) τ η
  simp only [h1, h2]

open Classical in
/-- Partial trace of a spin matrix, before the error estimate. -/
lemma partial_trace_eq [Fintype ι] [DecidableEq ι] {f : ι' → ι} (hf : Function.Injective f)
    (he : Function.Injective e) (σ τ : ι' → Fin 2) :
    (∑ σ' : ι → Fin 2, ∑ τ' : ι → Fin 2,
      if (∀ i, σ' (f i) = σ i) ∧ (∀ i, τ' (f i) = τ i) ∧ (∀ k, (∀ i, f i ≠ k) → σ' k = τ' k) then
        spinMat φ e σ' τ' else 0) =
      ∑ η, if HasSpins (e ∘ f) σ η ∧ ∀ k, η (e k) ≠ none then
        starRingEnd ℂ (φ (putSpins (e ∘ f) τ η)) * φ η else 0 := by
  have h1 : ∀ σ' τ' : ι → Fin 2,
      (if (∀ i, σ' (f i) = σ i) ∧ (∀ i, τ' (f i) = τ i) ∧ (∀ k, (∀ i, f i ≠ k) → σ' k = τ' k) then
        spinMat φ e σ' τ' else 0) =
      ∑ η, if HasSpins e σ' η ∧ (∀ i, σ' (f i) = σ i) ∧ (∀ i, τ' (f i) = τ i) ∧
          (∀ k, (∀ i, f i ≠ k) → σ' k = τ' k) then
        starRingEnd ℂ (φ (putSpins e τ' η)) * φ η else 0 := by
    intro σ' τ'
    unfold spinMat
    split_ifs with h
    · exact Finset.sum_congr rfl fun η _ => if_congr ⟨fun h' => ⟨h', h⟩, fun h' => h'.1⟩ rfl rfl
    · exact (Finset.sum_eq_zero fun η _ => ite_eq_right fun h' => h h'.2).symm
  simp_rw [h1]
  rw [Finset.sum_congr rfl fun σ' _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hocc : ∀ k, η (e k) ≠ none
  · obtain ⟨ρ, hρ⟩ := exists_hasSpins hocc
    rw [Finset.sum_eq_single ρ (fun σ' _ hne => Finset.sum_eq_zero fun τ' _ =>
      ite_eq_right fun h => hne (h.1.unique hρ)) (by simp)]
    let ρ' : ι → Fin 2 := fun k => if h : ∃ i, f i = k then τ h.choose else ρ k
    have hρ1 : ∀ i, ρ' (f i) = τ i := fun i => by
      have h : ∃ k, f k = f i := ⟨i, rfl⟩
      simp only [ρ', dite_eq_left h, hf h.choose_spec]
    have hρ2 : ∀ k, (∀ i, f i ≠ k) → ρ k = ρ' k := fun k hk => by
      simp only [ρ']
      rw [dite_eq_right (by simpa using hk)]
    rw [Finset.sum_eq_single ρ' (fun τ' _ hne => ite_eq_right fun h => hne ?_) (by simp)]
    · have hput : putSpins e ρ' η = putSpins (e ∘ f) τ η := by
        refine (putSpins_eq (he.comp hf) (fun i => ?_) fun y hy => ?_).symm
        · rw [Function.comp_apply, putSpins_apply he, hρ1]
        · by_cases hy' : ∃ k, e k = y
          · obtain ⟨k, rfl⟩ := hy'
            rw [putSpins_apply he, ← hρ2 k fun i hi => hy i (by rw [Function.comp_apply, hi]), hρ k]
          · exact putSpins_of_ne (by simpa using hy') _ _
      rw [hput]
      refine if_congr ?_ rfl rfl
      constructor
      · exact fun h => ⟨fun i => by rw [← h.2.1 i]; exact hρ (f i), hocc⟩
      · exact fun h => ⟨hρ, fun i => Option.some.inj ((hρ (f i)).symm.trans (h.1 i)), hρ1, hρ2⟩
    · funext k
      by_cases hk : ∃ i, f i = k
      · obtain ⟨i, rfl⟩ := hk
        rw [h.2.2.1, hρ1]
      · have hk' : ∀ i, f i ≠ k := by simpa using hk
        rw [← h.2.2.2 k hk', hρ2 k hk']
  · rw [ite_eq_right fun h => hocc h.2]
    exact Finset.sum_eq_zero fun σ' _ => Finset.sum_eq_zero fun τ' _ =>
      ite_eq_right fun h => hocc h.1.ne_none

/-- Spin matrices are consistent up to the vacancy probabilities. -/
lemma norm_partial_trace_sub_le [Fintype ι] [DecidableEq ι] {f : ι' → ι} (hf : Function.Injective f)
    (he : Function.Injective e) (σ τ : ι' → Fin 2) [∀ σ' τ' : ι → Fin 2, Decidable
      ((∀ i, σ' (f i) = σ i) ∧ (∀ i, τ' (f i) = τ i) ∧ (∀ k, (∀ i, f i ≠ k) → σ' k = τ' k))] :
    ‖spinMat φ (e ∘ f) σ τ - ∑ σ' : ι → Fin 2, ∑ τ' : ι → Fin 2,
      if (∀ i, σ' (f i) = σ i) ∧ (∀ i, τ' (f i) = τ i) ∧ (∀ k, (∀ i, f i ≠ k) → σ' k = τ' k) then
        spinMat φ e σ' τ' else 0‖ ≤ ∑ k, vacProb (e k) φ := by
  classical
  have h0 := partial_trace_eq (φ := φ) hf he σ τ
  have h1 : (∑ σ' : ι → Fin 2, ∑ τ' : ι → Fin 2,
      if (∀ i, σ' (f i) = σ i) ∧ (∀ i, τ' (f i) = τ i) ∧ (∀ k, (∀ i, f i ≠ k) → σ' k = τ' k) then
        spinMat φ e σ' τ' else 0) =
      ∑ η, if HasSpins (e ∘ f) σ η ∧ ∀ k, η (e k) ≠ none then
        starRingEnd ℂ (φ (putSpins (e ∘ f) τ η)) * φ η else 0 := by
    rw [← h0]
    exact Finset.sum_congr rfl fun σ' _ => Finset.sum_congr rfl fun τ' _ => by congr
  rw [h1]
  obtain ⟨P, hPdef⟩ : ∃ P : TJConf V → Prop, ∀ η, P η ↔ ∃ k, (∀ i, f i ≠ k) ∧ η (e k) = none :=
    ⟨_, fun _ => Iff.rfl⟩
  have h2 : spinMat φ (e ∘ f) σ τ - (∑ η, if HasSpins (e ∘ f) σ η ∧ ∀ k, η (e k) ≠ none then
        starRingEnd ℂ (φ (putSpins (e ∘ f) τ η)) * φ η else 0) =
      ∑ η, if HasSpins (e ∘ f) σ η ∧ P η then
        starRingEnd ℂ (φ (putSpins (e ∘ f) τ η)) * φ η else 0 := by
    unfold spinMat
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases h : HasSpins (e ∘ f) σ η
    · by_cases hocc : ∀ k, η (e k) ≠ none
      · rw [ite_eq_left h, ite_eq_left ⟨h, hocc⟩, ite_eq_right fun hP => ?_, sub_self]
        obtain ⟨k, -, hk⟩ := (hPdef η).mp hP.2
        exact hocc k hk
      · have hP : P η := by
          push Not at hocc
          obtain ⟨k, hk⟩ := hocc
          refine (hPdef η).mpr ⟨k, fun i hi => ?_, hk⟩
          have h3 := h.ne_none i
          rw [Function.comp_apply, hi] at h3
          exact h3 hk
        rw [ite_eq_left h, ite_eq_right fun h' => hocc h'.2, sub_zero, ite_eq_left ⟨h, hP⟩]
    · simp [h]
  rw [h2]
  refine (norm_event_le (he.comp hf) P (fun ρ η => ?_) σ τ).trans
    (vacancy_event_le e P fun η hη => ?_)
  · rw [hPdef, hPdef]
    refine exists_congr fun k => and_congr_right fun hk => ?_
    rw [putSpins_of_ne (e := e ∘ f) fun i hi => hk i (he hi)]
  · obtain ⟨k, -, hk⟩ := (hPdef η).mp hη
    exact ⟨k, hk⟩

/-- On two sites the spin matrix determines the singlet expectation. -/
lemma sngl_eq_spinMat [Fintype ι] [DecidableEq ι] (he : Function.Injective e) {u v : V} {fl : ι → ι}
    (hfl : Function.Involutive fl) (hsw : ∀ i, e (fl i) = Equiv.swap u v (e i))
    (hran : ∀ y, (∃ i, e i = y) ↔ y = u ∨ y = v) :
    ((∑ σ, spinMat φ e σ σ - ∑ σ, spinMat φ e (fun i => σ (fl i)) σ).re) / 2 =
      Crossover.sngl u v φ := by
  classical
  have hocc : ∀ η : TJConf V, (∀ i, η (e i) ≠ none) ↔ η u ≠ none ∧ η v ≠ none := by
    intro η
    constructor
    · intro h
      obtain ⟨i, hi⟩ := (hran u).mpr (Or.inl rfl)
      obtain ⟨k, hk⟩ := (hran v).mpr (Or.inr rfl)
      exact ⟨hi ▸ h i, hk ▸ h k⟩
    · intro h i
      rcases (hran _).mp ⟨i, rfl⟩ with h' | h' <;> rw [h']
      exacts [h.1, h.2]
  have h1 : ∑ σ, spinMat φ e (fun i => σ (fl i)) σ =
      ∑ η, if ∀ i, η (e i) ≠ none then starRingEnd ℂ (φ (swapAt u v η)) * φ η else 0 := by
    unfold spinMat
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [← sum_hasSpins, ← (Equiv.arrowCongr hfl.toPerm (Equiv.refl (Fin 2))).sum_comp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have e1 : (fun i => (Equiv.arrowCongr hfl.toPerm (Equiv.refl (Fin 2))) σ (fl i)) = σ := by
      funext i
      simp [Function.Involutive.toPerm, Equiv.arrowCongr, hfl i]
    rw [e1]
    by_cases h : HasSpins e σ η
    · rw [ite_eq_left h, ite_eq_left h]
      congr 3
      refine putSpins_eq he (fun i => ?_) fun y hy => ?_
      · unfold swapAt
        rw [Function.comp_apply, ← hsw, h]
        simp [Equiv.arrowCongr, Function.Involutive.toPerm]
      · have := (hran y).not.mp (by simpa using hy)
        push Not at this
        exact Crossover.swapAt_of_ne this.1 this.2 η
    · rw [ite_eq_right h, ite_eq_right h]
  rw [trace_spinMat he, h1]
  have h2 := Crossover.sum_swap_occ u v φ
  have h3 : Crossover.sngl u v φ = (1 / 4) * ((∑ η : TJConf V,
      if η u ≠ none ∧ η v ≠ none then ‖φ (swapAt u v η)‖ ^ 2 else 0) +
      (∑ η : TJConf V, if η u ≠ none ∧ η v ≠ none then ‖φ η‖ ^ 2 else 0)) -
      (1 / 2) * ∑ η : TJConf V, if η u ≠ none ∧ η v ≠ none then
        (starRingEnd ℂ (φ (swapAt u v η)) * φ η).re else 0 := by
    unfold Crossover.sngl
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun η _ => ?_
    split_ifs
    · rw [norm_sub_sq_real, Complex.inner, mul_comm (starRingEnd ℂ _)]
      ring
    · simp
  rw [h3, h2, Complex.sub_re, Complex.re_sum, Complex.re_sum]
  simp only [hocc]
  have h4 : (∑ η : TJConf V, (if η u ≠ none ∧ η v ≠ none then ((‖φ η‖ ^ 2 : ℝ) : ℂ) else 0).re) =
      ∑ η : TJConf V, if η u ≠ none ∧ η v ≠ none then ‖φ η‖ ^ 2 else 0 :=
    Finset.sum_congr rfl fun η _ => by
      split_ifs
      · exact Complex.ofReal_re _
      · rfl
  have h5 : (∑ η : TJConf V, (if η u ≠ none ∧ η v ≠ none then
        starRingEnd ℂ (φ (swapAt u v η)) * φ η else 0).re) =
      ∑ η : TJConf V, if η u ≠ none ∧ η v ≠ none then
        (starRingEnd ℂ (φ (swapAt u v η)) * φ η).re else 0 :=
    Finset.sum_congr rfl fun η _ => by split_ifs <;> rfl
  rw [h4, h5]
  ring

end HubbardCoexistence.Phys.PhaseLimit
