-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Paper.Defs
public import HubbardDoping.Body.General
public import HubbardCoexistence.Paper.Lemmas
public import HubbardCoexistence.Phys.Crossover.Bonds
public import HubbardCoexistence.Phys.TheoremTwo
import Mathlib

/-! # From the spin vectors on finite sets of holes to the states of the projected model -/

@[expose] public section

noncomputable section

namespace HubbardDoping

open HubbardCoexistence HubbardCoexistence.Phys HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The spin vector of a state for the set `X` of holes, with dummy spins at `X`. -/
def holeVec (ψ : TJConf V → ℂ) (X : Finset V) (σ : Cfg V) : ℂ :=
  if ∀ x ∈ X, σ x = 0 then ψ (fun y => if y ∈ X then none else some (σ y)) else 0

/-- The state with given spin vectors. -/
def confOf (f : Finset V → Cfg V → ℂ) (η : TJConf V) : ℂ := f (holes η) fun y => (η y).getD 0

/-! ### Configurations as pairs of a set of holes and a spin configuration -/

/-- The configuration with the vacancies `X` and the spins `σ` at the other sites. -/
def mkConf (X : Finset V) (σ : Cfg V) : TJConf V := fun y => if y ∈ X then none else some (σ y)

omit [Fintype V] in
lemma mkConf_eq_none {X : Finset V} {σ : Cfg V} {y : V} : mkConf X σ y = none ↔ y ∈ X := by
  simp [mkConf]

lemma holes_mkConf (X : Finset V) (σ : Cfg V) : holes (mkConf X σ) = X := by
  ext y
  simp [holes, mkConf]

omit [Fintype V] in
lemma getD_mkConf {X : Finset V} {σ : Cfg V} (h : ∀ x ∈ X, σ x = 0) :
    (fun y => (mkConf X σ y).getD 0) = σ := by
  funext y
  by_cases hy : y ∈ X
  · simp [mkConf, hy, h y hy]
  · simp [mkConf, hy]

lemma mkConf_holes (η : TJConf V) : mkConf (holes η) (fun y => (η y).getD 0) = η := by
  funext y
  by_cases hy : η y = none
  · simp [mkConf, holes, hy]
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hy
    simp [mkConf, holes, ht]

lemma holeVec_eq (ψ : TJConf V → ℂ) (X : Finset V) (σ : Cfg V) :
    holeVec ψ X σ = if ∀ x ∈ X, σ x = 0 then ψ (mkConf X σ) else 0 := rfl

/-- A sum over the configurations is a sum over the sets of holes and the spins. -/
lemma sum_conf {β : Type*} [AddCommMonoid β] (F : TJConf V → β) :
    ∑ η, F η = ∑ X : Finset V, ∑ σ : Cfg V, if ∀ x ∈ X, σ x = 0 then F (mkConf X σ) else 0 := by
  rw [← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun η => (holes η, fun y => (η y).getD 0)) (fun p => mkConf p.1 p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro η _
    refine Finset.mem_filter.mpr ⟨by simp, fun x hx => ?_⟩
    have : η x = none := by simpa [holes] using hx
    simp [this]
  · intro p _
    exact Finset.mem_univ _
  · intro η _
    exact mkConf_holes η
  · intro p hp
    exact Prod.ext (holes_mkConf _ _) (getD_mkConf (Finset.mem_filter.mp hp).2)
  · intro η _
    exact congrArg F (mkConf_holes η).symm

/-- Weights that depend on the set of holes only. -/
lemma sum_sets (ψ : TJConf V → ℂ) (C : Finset V → Prop) [DecidablePred C] :
    ∑ X : Finset V, (if C X then sqn (holeVec ψ X) else 0) =
      ∑ η, if C (holes η) then ‖ψ η‖ ^ 2 else 0 := by
  rw [sum_conf]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [holes_mkConf]
  by_cases h : C X
  · simp only [h, ite_true, sqn]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [holeVec_eq]
    split_ifs <;> simp
  · simp [h]

theorem holeVec_dummy (ψ : TJConf V → ℂ) (X : Finset V) : Dummy X (holeVec ψ X) := by
  rintro σ ⟨x, hx, h⟩
  exact ite_eq_right fun h' => h (h' x hx)

theorem holeVec_confOf (f : Finset V → Cfg V → ℂ) (hf : ∀ X, Dummy X (f X)) : holeVec (confOf f) = f := by
  funext X σ
  rw [holeVec_eq]
  split_ifs with h
  · unfold confOf
    rw [holes_mkConf, getD_mkConf h]
  · push Not at h
    exact (hf X σ h).symm

theorem sum_sqn_holeVec (ψ : TJConf V → ℂ) : ∑ X, sqn (holeVec ψ X) = nsq ψ := by
  have := sum_sets ψ fun _ => True
  simpa [nsq] using this

theorem signRule_isSignRule {d L : ℕ} [NeZero L] (s : SignRule (Site d L)) : IsSignRule s.sgn :=
  ⟨s.sq_one, s.anti⟩

/-! ### Signs and exchanges -/

/-- Reindexing by `Y ↦ insert x Y`. -/
lemma sum_insert_flip {β : Type*} [AddCommMonoid β] (x : V) (g : Finset V → β) :
    ∑ Y : Finset V, (if x ∈ Y then 0 else g (insert x Y)) = ∑ X : Finset V, (if x ∈ X then g X else 0) := by
  have h1 : ∑ Y : Finset V, (if x ∈ Y then 0 else g (insert x Y))
      = ∑ Y ∈ Finset.univ.filter (fun Y : Finset V => x ∉ Y), g (insert x Y) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases h : x ∈ Y <;> simp [h]
  rw [h1, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun Y => insert x Y) (fun X => X.erase x) ?_ ?_ ?_ ?_ ?_
  · intro Y _
    simp
  · intro X _
    simp
  · intro Y hY
    exact Finset.erase_insert (Finset.mem_filter.mp hY).2
  · intro X hX
    exact Finset.insert_erase (Finset.mem_filter.mp hX).2
  · intro Y _
    rfl

omit [Fintype V] [DecidableEq V] in
lemma signProd_sq (s : SignRule V) (Y : Finset V) (x : V) :
    (∏ z ∈ Y, s.sgn z x) * (∏ z ∈ Y, s.sgn z x) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun z _ => s.sq_one z x

lemma norm_sign_mul {c : ℝ} (hc : c * c = 1) (z : ℂ) : ‖(c : ℂ) * z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq c, hc, one_mul]

omit [Fintype V] in
lemma amp_apply (sg : V → V → ℝ) (F : Finset V → Cfg V → ℂ) {Y : Finset V} {x : V} (h : x ∉ Y) (σ : Cfg V) :
    amp sg F Y x σ = ((∏ z ∈ Y, sg z x : ℝ) : ℂ) * F (insert x Y) σ := by
  unfold amp
  rw [ite_eq_right h]
  rfl

omit [Fintype V] in
lemma amp_mem (sg : V → V → ℝ) (F : Finset V → Cfg V → ℂ) {Y : Finset V} {x : V} (h : x ∈ Y) :
    amp sg F Y x = 0 := ite_eq_left h

lemma sqn_amp (s : SignRule V) (F : Finset V → Cfg V → ℂ) (Y : Finset V) (x : V) :
    sqn (amp s.sgn F Y x) = if x ∈ Y then 0 else sqn (F (insert x Y)) := by
  split_ifs with h
  · simp [amp_mem _ _ h, sqn]
  · unfold sqn
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [amp_apply _ _ h, norm_sign_mul (signProd_sq s Y x)]

lemma pairE_amp (s : SignRule V) (F : Finset V → Cfg V → ℂ) (p q : V) (Y : Finset V) (x : V) :
    pairE p q (amp s.sgn F Y x) = if x ∈ Y then 0 else pairE p q (F (insert x Y)) := by
  split_ifs with h
  · simp [amp_mem _ _ h, pairE]
  · unfold pairE
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [amp_apply _ _ h, amp_apply _ _ h, ← mul_sub, norm_sign_mul (signProd_sq s Y x)]

omit [Fintype V] in
lemma swapCfg_swapCfg (p q : V) (σ : Cfg V) : swapCfg p q (swapCfg p q σ) = σ := by
  funext y
  simp [swapCfg]

omit [Fintype V] in
lemma swapCfg_comm (p q : V) (σ : Cfg V) : swapCfg p q σ = swapCfg q p σ := by
  unfold swapCfg
  rw [Equiv.swap_comm]

lemma sum_swapCfg {β : Type*} [AddCommMonoid β] (p q : V) (g : Cfg V → β) :
    ∑ σ, g (swapCfg p q σ) = ∑ σ, g σ :=
  Equiv.sum_comp (Function.Involutive.toPerm (swapCfg p q) (swapCfg_swapCfg p q)) g

omit [Fintype V] in
lemma swapAt_mkConf {p q : V} {X Z : Finset V} (h : ∀ y, Equiv.swap p q y ∈ X ↔ y ∈ Z) (σ : Cfg V) :
    swapAt p q (mkConf X σ) = mkConf Z (swapCfg p q σ) := by
  funext y
  simp [swapAt, mkConf, swapCfg, h]

/-- The value of a state after an exchange of two sites. -/
lemma holeVec_swap (ψ : TJConf V → ℂ) {p q : V} {X Z : Finset V} (h : ∀ y, Equiv.swap p q y ∈ X ↔ y ∈ Z)
    (σ : Cfg V) :
    holeVec ψ Z (swapCfg p q σ) = if ∀ x ∈ X, σ x = 0 then ψ (swapAt p q (mkConf X σ)) else 0 := by
  rw [holeVec_eq, swapAt_mkConf h]
  refine if_congr ⟨fun h1 x hx => ?_, fun h1 x hx => h1 _ ((h x).mpr hx)⟩ rfl rfl
  have := h1 (Equiv.swap p q x) ((h _).mp (by simpa using hx))
  simpa [swapCfg] using this

omit [Fintype V] in
lemma swap_mem_insert {p q : V} {Y : Finset V} (hp : p ∉ Y) (hq : q ∉ Y) (y : V) :
    Equiv.swap p q y ∈ insert p Y ↔ y ∈ insert q Y := by
  by_cases h1 : y = p
  · subst h1
    by_cases h2 : y = q <;> simp_all [eq_comm]
  · by_cases h2 : y = q
    · subst h2
      simp
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]

omit [Fintype V] in
lemma swap_mem_of_notMem {p q : V} {X : Finset V} (hp : p ∉ X) (hq : q ∉ X) (y : V) :
    Equiv.swap p q y ∈ X ↔ y ∈ X := by
  by_cases h1 : y = p
  · subst h1
    simp [hp, hq]
  · by_cases h2 : y = q
    · subst h2
      simp [hp, hq]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-! ### The cost of one bond -/

/-- The cost of an ordered pair as a sum over the positions `Y` of the other holes. -/
lemma ordCost_eq (s : SignRule V) (ψ : TJConf V → ℂ) {p q : V} (hpq : p ≠ q) :
    ordCost s p q ψ = ∑ Y : Finset V, if p ∈ Y then 0 else
      (if q ∈ Y then sqn (holeVec ψ (insert p Y)) else
        (1 / 2) * ∑ σ, ‖amp s.sgn (holeVec ψ) Y q (swapCfg p q σ) - amp s.sgn (holeVec ψ) Y p σ‖ ^ 2) := by
  have h1 : ordCost s p q ψ = ∑ X : Finset V, if p ∈ X then
      (if q ∈ X then sqn (holeVec ψ X) else
        (1 / 2) * ∑ σ, ‖amp s.sgn (holeVec ψ) (X.erase p) q (swapCfg p q σ) -
          amp s.sgn (holeVec ψ) (X.erase p) p σ‖ ^ 2) else 0 := by
    unfold ordCost
    rw [sum_conf]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [mkConf_eq_none]
    by_cases hp : p ∈ X
    · by_cases hq : q ∈ X
      · simp only [hp, hq, ite_true, sqn]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [holeVec_eq]
        split_ifs <;> simp
      · simp only [hp, hq, ite_true, ite_false]
        obtain ⟨Y, hY, rfl⟩ : ∃ Y : Finset V, p ∉ Y ∧ insert p Y = X :=
          ⟨X.erase p, Finset.notMem_erase p X, Finset.insert_erase hp⟩
        have hqY : q ∉ Y := fun h => hq (Finset.mem_insert_of_mem h)
        rw [Finset.erase_insert hY, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [amp_apply _ _ hY, amp_apply _ _ hqY, holeVec_swap ψ (swap_mem_insert hY hqY), holeVec_eq]
        split_ifs with h
        · have e1 : holeSign s p q (mkConf (insert p Y) σ) =
              (∏ z ∈ Y, s.sgn z p) * ∏ z ∈ Y, s.sgn z q := by
            unfold holeSign
            rw [holes_mkConf, Finset.erase_insert hY, Finset.prod_mul_distrib]
          have hq2 := signProd_sq s Y q
          rw [e1, ← norm_sign_mul hq2]
          set u := ∏ z ∈ Y, s.sgn z p
          set v := ∏ z ∈ Y, s.sgn z q
          have hv : (v : ℂ) * v = 1 := by exact_mod_cast hq2
          congr 3
          rw [Complex.real_smul]
          push_cast
          linear_combination (-(u : ℂ) * ψ (mkConf (insert p Y) σ)) * hv
        · simp
    · simp [hp]
  rw [h1, ← sum_insert_flip p]
  refine Finset.sum_congr rfl fun Y _ => ?_
  by_cases hp : p ∈ Y
  · simp [hp]
  · simp [hp, hpq.symm]

/-- The hops along one bond, in both directions. -/
lemma bond_eq (s : SignRule V) (ψ : TJConf V → ℂ) {p q : V} (hpq : p ≠ q) :
    ∑ Y : Finset V, sqn (fun σ => amp s.sgn (holeVec ψ) Y q σ - amp s.sgn (holeVec ψ) Y p (swapCfg p q σ)) =
      ordCost s p q ψ + ordCost s q p ψ := by
  rw [ordCost_eq s ψ hpq, ordCost_eq s ψ hpq.symm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  have hT : ∑ σ, ‖amp s.sgn (holeVec ψ) Y q (swapCfg p q σ) - amp s.sgn (holeVec ψ) Y p σ‖ ^ 2 =
      sqn (fun σ => amp s.sgn (holeVec ψ) Y q σ - amp s.sgn (holeVec ψ) Y p (swapCfg p q σ)) := by
    unfold sqn
    rw [← sum_swapCfg p q fun σ => ‖amp s.sgn (holeVec ψ) Y q σ - amp s.sgn (holeVec ψ) Y p (swapCfg p q σ)‖ ^ 2]
    simp only [swapCfg_swapCfg]
  have hT' : ∑ σ, ‖amp s.sgn (holeVec ψ) Y p (swapCfg q p σ) - amp s.sgn (holeVec ψ) Y q σ‖ ^ 2 =
      sqn (fun σ => amp s.sgn (holeVec ψ) Y q σ - amp s.sgn (holeVec ψ) Y p (swapCfg p q σ)) := by
    unfold sqn
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [norm_sub_rev, swapCfg_comm]
  rw [hT, hT']
  by_cases hp : p ∈ Y <;> by_cases hq : q ∈ Y
  · simp [hp, hq, amp_mem, sqn]
  · have := sqn_amp s (holeVec ψ) Y q
    simp only [hp, hq, ite_true, ite_false, amp_mem, Pi.zero_apply, sub_zero, zero_add] at this ⊢
    exact this
  · have := sqn_amp s (holeVec ψ) Y p
    simp only [hp, hq, ite_true, ite_false, amp_mem, Pi.zero_apply, zero_sub, add_zero] at this ⊢
    rw [← this]
    unfold sqn
    simp only [norm_neg]
    exact sum_swapCfg p q fun σ => ‖amp s.sgn (holeVec ψ) Y p σ‖ ^ 2
  · simp only [hp, hq, ite_false]
    ring

/-- The kinetic form of the projected model is the sum over the hops of one hole, equation (2.1). -/
theorem kin_eq_kinSum {d L : ℕ} [NeZero L] (hL : 3 ≤ L) (s : SignRule (Site d L)) (ψ : TJConf (Site d L) → ℂ) :
    kin s (torusGraph d L) ψ = kinSum s.sgn (holeVec ψ) := by
  have hne : ∀ (a : Fin d) (x : Site d L), x ≠ x + Pi.single a 1 := by
    intro a x h
    have h1 := congrFun h a
    simp only [Pi.add_apply, Pi.single_eq_same, left_eq_add] at h1
    exact Crossover.one_ne_zero_zmod (by omega) h1
  have h1 : kinSum s.sgn (holeVec ψ) =
      ∑ a, ∑ x, (ordCost s x (x + Pi.single a 1) ψ + ordCost s (x + Pi.single a 1) x ψ) := by
    unfold kinSum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact bond_eq s ψ (hne a x)
  have h2 : kin s (torusGraph d L) ψ = ∑ x, ∑ p, ordCost s x (Crossover.stepBy p x) ψ := by
    unfold kin
    refine Finset.sum_congr rfl fun x _ => ?_
    exact le_antisymm (Crossover.sum_adj_le x fun y => Crossover.ordCost_nonneg s x y ψ)
      (Crossover.sum_stepBy_le hL x fun y => Crossover.ordCost_nonneg s x y ψ)
  rw [h1, h2, Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool, Finset.sum_add_distrib]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (Pi.single a 1 : Site d L))]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  funext k
  by_cases hk : k = a
  · subst hk
    simp [Crossover.stepBy]
  · simp [Crossover.stepBy, hk]

theorem sum_vacProb_eq {d L : ℕ} [NeZero L] (s : SignRule (Site d L)) (ψ : TJConf (Site d L) → ℂ) (φ : Site d L → ℝ) :
    ∑ Y : Finset (Site d L), ∑ x, φ x * sqn (amp s.sgn (holeVec ψ) Y x) = ∑ x, φ x * vacProb x ψ := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [sqn_amp]
  rw [sum_insert_flip x fun X => sqn (holeVec ψ X), sum_sets ψ fun X => x ∈ X]
  unfold vacProb
  simp [holes]

/-- Singlets of two sites near a hole, for a state of the projected model. -/
theorem singletIn_eq {d L : ℕ} [NeZero L] (s : SignRule (Site d L)) (ψ : TJConf (Site d L) → ℂ) (x p q : Site d L)
    (hp : p ≠ q) (hx : x ≠ p) (hx' : x ≠ q) :
    ∑ Y : Finset (Site d L), (if p ∉ insert x Y ∧ q ∉ insert x Y then pairE p q (amp s.sgn (holeVec ψ) Y x) else 0) =
      singletIn p q (fun η => η x = none) ψ := by
  have h1 : ∀ Y : Finset (Site d L),
      (if p ∉ insert x Y ∧ q ∉ insert x Y then pairE p q (amp s.sgn (holeVec ψ) Y x) else 0) =
      if x ∈ Y then 0 else (fun X => if p ∉ X ∧ q ∉ X then pairE p q (holeVec ψ X) else 0) (insert x Y) := by
    intro Y
    rw [pairE_amp]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl fun Y _ => h1 Y,
    sum_insert_flip x fun X => if p ∉ X ∧ q ∉ X then pairE p q (holeVec ψ X) else 0]
  unfold singletIn
  rw [sum_conf]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [ne_eq, mkConf_eq_none]
  by_cases h : x ∈ X ∧ p ∉ X ∧ q ∉ X
  · obtain ⟨h1, h2, h3⟩ := h
    simp only [h1, h2, h3, not_false_eq_true, and_self, ite_true, pairE]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [holeVec_swap ψ (swap_mem_of_notMem h2 h3), holeVec_eq]
    split_ifs
    · rw [norm_sub_rev]
    · simp
  · simp only [h, ite_false, ite_self, Finset.sum_const_zero]
    by_cases h1 : x ∈ X
    · rw [ite_eq_left h1, ite_eq_right fun h2 => h ⟨h1, h2⟩]
    · rw [ite_eq_right h1]

/-! ### Translated partitions of the torus into boxes -/

section Shift

open HubbardCoexistence.Phys.Crossover (cell cells corner sides stepBy)

variable {d L : ℕ} [NeZero L] {q : ℕ}

omit [NeZero L] in
lemma boxPt_shift (t c : Site d L) (v : Fin d → ℕ) : boxPt (t + c) v = t + boxPt c v := by
  funext j
  simp [boxPt, add_assoc]

lemma sum_box_shift (hq : 1 ≤ q) {B : Fin d → ℕ} (hB : B ∈ cells d L q) (t : Site d L) (g : Site d L → ℝ) :
    ∑ v ∈ boxIdx (sides L q B), g (boxPt (t + corner L q B) v) = ∑ x, if cell q (x - t) = B then g x else 0 := by
  simp only [boxPt_shift]
  rw [Crossover.sum_box_eq hq hB fun x => g (t + x),
    ← (Equiv.subRight t).sum_comp fun x : Site d L => if cell q x = B then g (t + x) else 0]
  simp

lemma kinBox_shift_le (hL : 3 ≤ L) (hq : 1 ≤ q) {B : Fin d → ℕ} (hB : B ∈ cells d L q) (t : Site d L)
    (s : SignRule (Site d L)) (ψ : TJConf (Site d L) → ℂ) :
    kinBox s (t + corner L q B) (sides L q B) ψ ≤
      ∑ x, if cell q (x - t) = B then
        ∑ y, (if (torusGraph d L).Adj x y then ordCost s x y ψ else 0) else 0 := by
  classical
  set c := t + corner L q B with hc
  set ℓ := sides L q B with hℓ
  have hn := fun x y => Crossover.ordCost_nonneg s x y ψ
  have h1 : ∑ v ∈ boxIdx ℓ, ∑ j, (if v j + 1 < ℓ j then
      ordCost s (boxPt c v) (boxPt c (v + Pi.single j 1)) ψ else 0) ≤
      ∑ x, if cell q (x - t) = B then ∑ j, ordCost s x (stepBy (j, true) x) ψ else 0 := by
    rw [← sum_box_shift hq hB t]
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun j _ => ?_
    rw [Crossover.boxPt_add]
    split_ifs
    exacts [le_rfl, hn _ _]
  have h2 : ∑ v ∈ boxIdx ℓ, ∑ j, (if v j + 1 < ℓ j then
      ordCost s (boxPt c (v + Pi.single j 1)) (boxPt c v) ψ else 0) ≤
      ∑ x, if cell q (x - t) = B then ∑ j, ordCost s x (stepBy (j, false) x) ψ else 0 := by
    rw [← sum_box_shift hq hB t, Finset.sum_comm, Finset.sum_comm (s := boxIdx _)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_filter]
    have hinj : Set.InjOn (fun v : Fin d → ℕ => v + Pi.single j 1)
        ((boxIdx ℓ).filter fun v => v j + 1 < ℓ j : Set (Fin d → ℕ)) :=
      fun v _ w _ h => add_right_cancel h
    calc ∑ v ∈ (boxIdx ℓ).filter (fun v => v j + 1 < ℓ j),
          ordCost s (boxPt c (v + Pi.single j 1)) (boxPt c v) ψ
        = ∑ v ∈ (boxIdx ℓ).filter (fun v => v j + 1 < ℓ j),
          ordCost s (boxPt c (v + Pi.single j 1))
            (stepBy (j, false) (boxPt c (v + Pi.single j 1))) ψ :=
          Finset.sum_congr rfl fun v _ => by rw [← Crossover.boxPt_sub]
      _ = ∑ w ∈ ((boxIdx ℓ).filter fun v => v j + 1 < ℓ j).image (fun v => v + Pi.single j 1),
          ordCost s (boxPt c w) (stepBy (j, false) (boxPt c w)) ψ := by
          rw [Finset.sum_image hinj]
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun _ _ _ => hn _ _
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
          obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
          refine Crossover.mem_boxIdx.mpr fun k => ?_
          by_cases hk : k = j
          · subst hk; simpa using hv2
          · simpa [hk] using Crossover.mem_boxIdx.mp hv1 k
  have h3 : kinBox s c ℓ ψ = ∑ v ∈ boxIdx ℓ, ∑ j, (if v j + 1 < ℓ j then
      ordCost s (boxPt c v) (boxPt c (v + Pi.single j 1)) ψ else 0) +
      ∑ v ∈ boxIdx ℓ, ∑ j, (if v j + 1 < ℓ j then
      ordCost s (boxPt c (v + Pi.single j 1)) (boxPt c v) ψ else 0) := by
    unfold kinBox
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [h3]
  refine (add_le_add h1 h2).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs
  · refine le_trans (le_of_eq ?_) (Crossover.sum_stepBy_le hL x fun y => hn x y)
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp
  · simp

/-- The forms of the boxes of one translated partition add up to at most the torus form. -/
lemma sum_kinBox_shift_le (hL : 3 ≤ L) (hq : 1 ≤ q) (hqL : q ≤ L) (t : Site d L) (s : SignRule (Site d L))
    (ψ : TJConf (Site d L) → ℂ) :
    ∑ B ∈ cells d L q, kinBox s (t + corner L q B) (sides L q B) ψ ≤ kin s (torusGraph d L) ψ := by
  refine (Finset.sum_le_sum fun B hB => kinBox_shift_le hL hq hB t s ψ).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Crossover.cell_mem_cells hq hqL (x - t))]

lemma boxHoles_shift (hq : 1 ≤ q) {B : Fin d → ℕ} (hB : B ∈ cells d L q) (t : Site d L)
    (η : TJConf (Site d L)) :
    boxHoles (t + corner L q B) (sides L q B) η = ((holes η).filter fun x => cell q (x - t) = B).card := by
  have h1 : boxHoles (t + corner L q B) (sides L q B) η =
      boxHoles (corner L q B) (sides L q B) fun x => η (t + x) := by
    unfold boxHoles
    simp only [boxPt_shift]
  rw [h1, Crossover.boxHoles_eq hq hB]
  refine Finset.card_nbij' (fun x => t + x) (fun x => x - t) ?_ ?_ ?_ ?_
  · intro x hx
    simpa [holes] using hx
  · intro x hx
    simpa [holes] using hx
  · intro x _
    simp
  · intro x _
    simp

/-- Two points of a circle at distance at most `b` lie in one interval of the first partition or in one interval of the
partition translated by `2 b`. -/
lemma axis_shift_nat {b : ℕ} (hb : 1 ≤ b) (hq : q = 4 * b) (hL : 16 * b ≤ L) (x : ZMod L) (w : ℕ) (hw : w ≤ b) :
    Crossover.cellIdx q x = Crossover.cellIdx q (x + (w : ZMod L)) ∨
      Crossover.cellIdx q (x - ((2 * b : ℕ) : ZMod L)) =
        Crossover.cellIdx q (x + (w : ZMod L) - ((2 * b : ℕ) : ZMod L)) := by
  have hq1 : 1 ≤ q := by omega
  have hqL : q ≤ L := by omega
  have hX : x.val < L := ZMod.val_lt x
  have hx : ((x.val : ℕ) : ZMod L) = x := ZMod.natCast_zmod_val x
  set X := x.val with hXdef
  have hv0 : 2 * b ≤ X → (x - ((2 * b : ℕ) : ZMod L)).val = X - 2 * b := by
    intro h
    rw [← hx, ← Nat.cast_sub h, ZMod.val_natCast_of_lt (by omega)]
  have hv1 : 2 * b ≤ X → (x + (w : ZMod L) - ((2 * b : ℕ) : ZMod L)).val = X + w - 2 * b := by
    intro h
    rw [← hx, ← Nat.cast_add, ← Nat.cast_sub (by omega), ZMod.val_natCast_of_lt (by omega)]
  by_cases hc : X + w < L
  · have hv2 : (x + (w : ZMod L)).val = X + w := by
      rw [← hx, ← Nat.cast_add, ZMod.val_natCast_of_lt hc]
    obtain ⟨i, hi⟩ : ∃ i, Crossover.cellIdx q x = i := ⟨_, rfl⟩
    have hiL : i < L / q := hi ▸ Crossover.cellIdx_lt hq1 hqL x
    have h1 := (Crossover.cellIdx_eq_iff hq1 hiL x).mp hi
    rw [← hXdef] at h1
    by_cases h2 : X + w < i * q + Crossover.cellLen L q i
    · left
      rw [hi]
      exact ((Crossover.cellIdx_eq_iff hq1 hiL _).mpr (by rw [hv2]; omega)).symm
    · right
      have h3 : Crossover.cellLen L q i = q := by
        have h4 := (Crossover.cellLen_bounds hq1 hiL).2.2
        unfold Crossover.cellLen at h2 h4 ⊢
        split_ifs at h2 h4 ⊢ <;> omega
      rw [h3] at h1 h2
      have hX2 : 2 * b ≤ X := by omega
      rw [(Crossover.cellIdx_eq_iff hq1 hiL (x - ((2 * b : ℕ) : ZMod L))).mpr (by rw [h3, hv0 hX2]; omega),
        (Crossover.cellIdx_eq_iff hq1 hiL (x + (w : ZMod L) - ((2 * b : ℕ) : ZMod L))).mpr
          (by rw [h3, hv1 hX2]; omega)]
  · right
    have hX2 : 2 * b ≤ X := by omega
    have h0 : 1 ≤ L / q := (Nat.one_le_div_iff hq1).mpr hqL
    obtain ⟨i, hi⟩ : ∃ i, i + 1 = L / q := ⟨L / q - 1, by omega⟩
    have hiL : i < L / q := by omega
    have h1 : i * q + q ≤ L := by
      have h2 := Nat.div_mul_le_self L q
      rw [← hi] at h2
      linarith [show (i + 1) * q = i * q + q by ring]
    have h3 : Crossover.cellLen L q i = L - i * q := ite_eq_left hi
    rw [(Crossover.cellIdx_eq_iff hq1 hiL (x - ((2 * b : ℕ) : ZMod L))).mpr (by rw [h3, hv0 hX2]; omega),
      (Crossover.cellIdx_eq_iff hq1 hiL (x + (w : ZMod L) - ((2 * b : ℕ) : ZMod L))).mpr
        (by rw [h3, hv1 hX2]; omega)]

/-- The translations by `0` or `2 b` in every coordinate. -/
def shiftVec (d L b : ℕ) (e : Fin d → Bool) : Site d L := fun j => if e j then ((2 * b : ℕ) : ZMod L) else 0

lemma axis_shift {b : ℕ} (hb : 1 ≤ b) (hq : q = 4 * b) (hL : 16 * b ≤ L) (x : ZMod L) (u : ℤ) (hu : |u| ≤ b) :
    ∃ e : Bool, Crossover.cellIdx q (x - if e then ((2 * b : ℕ) : ZMod L) else 0) =
      Crossover.cellIdx q (x + (u : ZMod L) - if e then ((2 * b : ℕ) : ZMod L) else 0) := by
  have h : Crossover.cellIdx q x = Crossover.cellIdx q (x + (u : ZMod L)) ∨
      Crossover.cellIdx q (x - ((2 * b : ℕ) : ZMod L)) =
        Crossover.cellIdx q (x + (u : ZMod L) - ((2 * b : ℕ) : ZMod L)) := by
    obtain ⟨w, rfl | rfl⟩ := Int.eq_nat_or_neg u
    · rw [Int.cast_natCast]
      exact axis_shift_nat hb hq hL x w (by simpa using hu)
    · have h1 := axis_shift_nat hb hq hL (x + ((-(w : ℤ) : ℤ) : ZMod L)) w (by simpa using hu)
      have h2 : x + ((-(w : ℤ) : ℤ) : ZMod L) + (w : ZMod L) = x := by push_cast; ring
      rw [h2] at h1
      exact h1.imp Eq.symm Eq.symm
  rcases h with h | h
  · exact ⟨false, by simpa using h⟩
  · exact ⟨true, by simpa using h⟩

lemma exists_shift {b : ℕ} (hb : 1 ≤ b) (hq : q = 4 * b) (hL : 16 * b ≤ L) {x z : Site d L}
    (h : Body.Near b x z) : ∃ e, cell q (x - shiftVec d L b e) = cell q (z - shiftVec d L b e) := by
  obtain ⟨u, hu, rfl⟩ := h
  choose e he using fun j => axis_shift hb hq hL (x j) (u j) (hu j)
  exact ⟨e, funext fun j => he j⟩

open Classical in
/-- Holes with another hole at distance at most `b` are counted in the boxes with at least two holes. -/
lemma card_close_holes_le {b : ℕ} (hb : 1 ≤ b) (hq : q = 4 * b) (hL : 16 * b ≤ L) (η : TJConf (Site d L)) :
    ((holes η).filter fun x => ∃ z ∈ (holes η).erase x, Body.Near b x z).card ≤
      ∑ e : Fin d → Bool, ∑ B ∈ cells d L q,
        if 2 ≤ boxHoles (shiftVec d L b e + corner L q B) (sides L q B) η then
          boxHoles (shiftVec d L b e + corner L q B) (sides L q B) η else 0 := by
  have hq1 : 1 ≤ q := by omega
  have hqL : q ≤ L := by omega
  let S : (Fin d → Bool) → Finset (Site d L) := fun e => (holes η).filter fun x =>
    ∃ z ∈ (holes η).erase x, cell q (x - shiftVec d L b e) = cell q (z - shiftVec d L b e)
  have h1 : ((holes η).filter fun x => ∃ z ∈ (holes η).erase x, Body.Near b x z) ⊆ Finset.univ.biUnion S := by
    intro x hx
    obtain ⟨hx1, z, hz, hn⟩ := Finset.mem_filter.mp hx
    obtain ⟨e, he⟩ := exists_shift hb hq hL hn
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, Finset.mem_filter.mpr ⟨hx1, z, hz, he⟩⟩
  refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => ?_))
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => cell q (x - shiftVec d L b e)) (t := cells d L q)
    fun x _ => Crossover.cell_mem_cells hq1 hqL _]
  refine Finset.sum_le_sum fun B hB => ?_
  rw [boxHoles_shift hq1 hB]
  have hsub : ((S e).filter fun x => cell q (x - shiftVec d L b e) = B) ⊆
      (holes η).filter fun x => cell q (x - shiftVec d L b e) = B :=
    Finset.filter_subset_filter _ (Finset.filter_subset _ _)
  split_ifs with h2
  · exact Finset.card_le_card hsub
  · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    apply h2
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx3, z, hz, he⟩ := Finset.mem_filter.mp hx1
    obtain ⟨hzx, hz1⟩ := Finset.mem_erase.mp hz
    rw [← Finset.card_pair hzx.symm]
    refine Finset.card_le_card fun y hy => ?_
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_filter.mpr ⟨hx3, hx2⟩
    · rw [Finset.mem_singleton.mp hy]
      exact Finset.mem_filter.mpr ⟨hz1, he ▸ hx2⟩

end Shift

open Classical in
/-- The left side of Lemma 2.2 as an expectation. -/
lemma sum_close_eq {d L : ℕ} [NeZero L] (s : SignRule (Site d L)) (ψ : TJConf (Site d L) → ℂ) (b : ℕ) :
    ∑ Y : Finset (Site d L), ∑ x : Site d L,
        (if ∃ z ∈ Y, Body.Near b x z then sqn (amp s.sgn (holeVec ψ) Y x) else 0) =
      ∑ η, (((holes η).filter fun x => ∃ z ∈ (holes η).erase x, Body.Near b x z).card : ℝ) * ‖ψ η‖ ^ 2 := by
  have h1 : ∀ x : Site d L, ∑ Y : Finset (Site d L),
      (if ∃ z ∈ Y, Body.Near b x z then sqn (amp s.sgn (holeVec ψ) Y x) else 0) =
      ∑ η, if x ∈ holes η ∧ ∃ z ∈ (holes η).erase x, Body.Near b x z then ‖ψ η‖ ^ 2 else 0 := by
    intro x
    rw [← sum_sets ψ fun X => x ∈ X ∧ ∃ z ∈ X.erase x, Body.Near b x z]
    have h2 := sum_insert_flip x fun X : Finset (Site d L) =>
      if ∃ z ∈ X.erase x, Body.Near b x z then sqn (holeVec ψ X) else 0
    refine Eq.trans (Finset.sum_congr rfl fun Y _ => ?_) (h2.trans (Finset.sum_congr rfl fun X _ => ?_))
    · rw [sqn_amp]
      by_cases h : x ∈ Y
      · simp [h]
      · rw [ite_eq_right h, ite_eq_right h, Finset.erase_insert h]
    · by_cases h : x ∈ X <;> simp [h]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 3
  ext x
  simp

/-- **Lemma 2.2**, from the exclusion lemma of the earlier paper. -/
theorem twoHoleBound (d : ℕ) (hd : 2 ≤ d) : TwoHoleBound d := by
  classical
  obtain ⟨c, hc, H⟩ := lemma_2_1_exclusion.{0} d 2 hd
  refine ⟨2 ^ d * 64 / c + 16, by positivity, fun L _ b sg f hb hCL hsg hf => ?_⟩
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hC0 : (0 : ℝ) ≤ 2 ^ d * 64 / c := by positivity
  have hL : 16 * b ≤ L := by
    have : (16 : ℝ) * b ≤ L := le_trans (by nlinarith) hCL
    exact_mod_cast this
  let s : SignRule (Site d L) := ⟨sg, hsg.1, hsg.2⟩
  obtain ⟨ψ, rfl⟩ : ∃ ψ, f = holeVec ψ := ⟨confOf f, (holeVec_confOf f hf).symm⟩
  have hkin : kinSum sg (holeVec ψ) = kin s (torusGraph d L) ψ := (kin_eq_kinSum (by omega) s ψ).symm
  have hk0 : 0 ≤ kin s (torusGraph d L) ψ := Crossover.kin_nonneg s _ ψ
  have hlhs := sum_close_eq s ψ b
  rw [hkin]
  set q := 4 * b with hq
  have hq1 : 1 ≤ q := by omega
  have hqL : q ≤ L := by omega
  let m : (Fin d → Bool) → (Fin d → ℕ) → TJConf (Site d L) → ℝ := fun e B η =>
    if 2 ≤ boxHoles (shiftVec d L b e + Crossover.corner L q B) (Crossover.sides L q B) η then
      (boxHoles (shiftVec d L b e + Crossover.corner L q B) (Crossover.sides L q B) η : ℝ) else 0
  have hbox : ∀ (e : Fin d → Bool), ∀ B ∈ Crossover.cells d L q, ∑ η, m e B η * ‖ψ η‖ ^ 2 ≤
      64 * (b : ℝ) ^ 2 / c * kinBox s (shiftVec d L b e + Crossover.corner L q B) (Crossover.sides L q B) ψ := by
    intro e B hB
    have hlen := fun j => Crossover.cellLen_bounds hq1 (Crossover.mem_cells.mp hB j)
    have h1 := H ℂ L s (shiftVec d L b e + Crossover.corner L q B) (Crossover.sides L q B) (8 * b) ψ
      (fun j => by have := hlen j; simp only [Crossover.sides]; omega)
      (fun i j => by have := hlen i; have := hlen j; simp only [Crossover.sides]; omega)
    have h2 : c / ((8 * b : ℕ) : ℝ) ^ 2 * ∑ η, m e B η * ‖ψ η‖ ^ 2 ≤
        kinBox s (shiftVec d L b e + Crossover.corner L q B) (Crossover.sides L q B) ψ := h1
    have h3 : ∑ η, m e B η * ‖ψ η‖ ^ 2 =
        64 * (b : ℝ) ^ 2 / c * (c / ((8 * b : ℕ) : ℝ) ^ 2 * ∑ η, m e B η * ‖ψ η‖ ^ 2) := by
      push_cast
      field_simp
      ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  calc _ = ∑ η, (((holes η).filter fun x => ∃ z ∈ (holes η).erase x, Body.Near b x z).card : ℝ) *
        ‖ψ η‖ ^ 2 := hlhs
    _ ≤ ∑ η, (∑ e : Fin d → Bool, ∑ B ∈ Crossover.cells d L q, m e B η) * ‖ψ η‖ ^ 2 := by
        refine Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := card_close_holes_le hb hq hL η
        have h2 : (((holes η).filter fun x => ∃ z ∈ (holes η).erase x, Body.Near b x z).card : ℝ) ≤ _ :=
          Nat.cast_le.mpr this
        refine h2.trans (le_of_eq ?_)
        push_cast
        rfl
    _ = ∑ e : Fin d → Bool, ∑ B ∈ Crossover.cells d L q, ∑ η, m e B η * ‖ψ η‖ ^ 2 := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ ≤ ∑ e : Fin d → Bool, 64 * (b : ℝ) ^ 2 / c * kin s (torusGraph d L) ψ := by
        refine Finset.sum_le_sum fun e _ => ?_
        refine (Finset.sum_le_sum (hbox e)).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_kinBox_shift_le (by omega) hq1 hqL _ s ψ) (by positivity)
    _ = 2 ^ d * 64 / c * (b : ℝ) ^ 2 * kin s (torusGraph d L) ψ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (2 ^ d * 64 / c + 16) * (b : ℝ) ^ 2 * kin s (torusGraph d L) ψ := by
        gcongr
        linarith

/-! ### The bottoms -/

lemma card_site_dim (d : Dim) (L : ℕ) [NeZero L] : Fintype.card (Site d.toNat L) = torusSites d L := by
  simp [torusSites, ZMod.card]

/-- The smallest kinetic energy with `h` holes. -/
theorem kineticMin_eq (d : Dim) (L : ℕ) [NeZero L] (hL : IsEvenTorusSize L) (h : ℕ) (hh : h ≤ torusSites d L) :
    kineticMin d L h = eTJ (torusGraph d.toNat L) 0 h + 2 * d.toReal * h := by
  unfold kineticMin
  rw [← card_site_dim d L] at hh ⊢
  rw [tJEnergy_eq (torusGraph d.toNat L) (torus_bipartite _ _ hL.2) 0 h hh]

/-- `Y_h` in terms of the bottoms of the projected model. -/
theorem torusY_eq (d : Dim) (L : ℕ) [NeZero L] (hL : IsEvenTorusSize L) (U : ℝ) (h : ℕ) (hh : h ≤ torusSites d L) :
    torusY d L U h = eTJ (torusGraph d.toNat L) (exchangeJ U) h - eTJ (torusGraph d.toNat L) (exchangeJ U) 0 +
      2 * d.toReal * h := by
  unfold torusY excessY torusF
  rw [← card_site_dim d L] at hh ⊢
  rw [tJEnergy_eq (torusGraph d.toNat L) (torus_bipartite _ _ hL.2) _ h hh,
    tJEnergy_eq (torusGraph d.toNat L) (torus_bipartite _ _ hL.2) _ 0 (Nat.zero_le _)]

end HubbardDoping
