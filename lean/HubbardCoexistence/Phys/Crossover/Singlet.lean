-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Kinetic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Singlet expectations, dimer states and the dimer-replacement trial (Section 3) -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Crossover

open scoped BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Swaps and singlet expectations -/

omit [Fintype V] in
lemma swapAt_swapAt (i j : V) (η : TJConf V) : swapAt i j (swapAt i j η) = η := by
  funext x; simp [swapAt]

omit [Fintype V] in
lemma swapAt_fst (i j : V) (η : TJConf V) : swapAt i j η i = η j := by simp [swapAt]

omit [Fintype V] in
lemma swapAt_snd (i j : V) (η : TJConf V) : swapAt i j η j = η i := by simp [swapAt]

omit [Fintype V] in
lemma swapAt_of_ne {i j x : V} (hi : x ≠ i) (hj : x ≠ j) (η : TJConf V) :
    swapAt i j η x = η x := by simp [swapAt, Equiv.swap_apply_of_ne_of_ne hi hj]

omit [DecidableEq V] in
lemma mem_holes {η : TJConf V} {x : V} : x ∈ holes η ↔ η x = none := by simp [holes]

/-- `swapAt` as a permutation of the configurations. -/
def swapEquiv (i j : V) : TJConf V ≃ TJConf V :=
  ⟨swapAt i j, swapAt i j, swapAt_swapAt i j, swapAt_swapAt i j⟩

lemma holes_swapAt {i j : V} {η : TJConf V} (hi : η i ≠ none) (hj : η j ≠ none) :
    holes (swapAt i j η) = holes η := by
  ext x
  simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h1 : x = i
  · subst h1; simp [swapAt_fst, hi, hj]
  by_cases h2 : x = j
  · subst h2; simp [swapAt_snd, hi, hj]
  rw [swapAt_of_ne h1 h2]

/-- Singlet expectation of the pair `(i, j)`. -/
def sngl (i j : V) (ψ : TJConf V → H) : ℝ :=
  ∑ η, if η i ≠ none ∧ η j ≠ none then ‖ψ (swapAt i j η) - ψ η‖ ^ 2 / 4 else 0

omit [InnerProductSpace ℝ H] in
lemma sngl_nonneg (i j : V) (ψ : TJConf V → H) : 0 ≤ sngl i j ψ :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

omit [InnerProductSpace ℝ H] in
lemma sum_swap_occ (i j : V) (ψ : TJConf V → H) :
    ∑ η : TJConf V, (if η i ≠ none ∧ η j ≠ none then ‖ψ (swapAt i j η)‖ ^ 2 else 0) =
      ∑ η : TJConf V, if η i ≠ none ∧ η j ≠ none then ‖ψ η‖ ^ 2 else 0 := by
  rw [← (swapEquiv i j).sum_comp]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [swapEquiv, Equiv.coe_fn_mk, swapAt_fst, swapAt_snd, swapAt_swapAt]
  simp only [and_comm]

lemma qf_singletMat (i j : V) (ψ : TJConf V → H) : qf (singletMat i j) ψ = sngl i j ψ := by
  have h1 : qf (singletMat i j) ψ = ∑ η : TJConf V, if η i ≠ none ∧ η j ≠ none then
      (‖ψ η‖ ^ 2 - ⟪ψ (swapAt i j η), ψ η⟫_ℝ) / 2 else 0 := by
    unfold qf
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    unfold singletMat
    split_ifs with h
    · have e : ∀ η' : TJConf V, ((if η' = η then (1 : ℝ) else 0) -
          (if η' = swapAt i j η then 1 else 0)) / 2 * ⟪ψ η', ψ η⟫_ℝ =
          (if η' = η then ⟪ψ η', ψ η⟫_ℝ / 2 else 0) -
            (if η' = swapAt i j η then ⟪ψ η', ψ η⟫_ℝ / 2 else 0) := by
        intro η'; split_ifs <;> ring
      simp_rw [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        real_inner_self_eq_norm_sq]
      ring
    · simp
  have e : ∀ η : TJConf V, (if η i ≠ none ∧ η j ≠ none then
      ‖ψ (swapAt i j η) - ψ η‖ ^ 2 / 4 else 0) =
      (if η i ≠ none ∧ η j ≠ none then (‖ψ η‖ ^ 2 - ⟪ψ (swapAt i j η), ψ η⟫_ℝ) / 2 else 0) +
        ((if η i ≠ none ∧ η j ≠ none then ‖ψ (swapAt i j η)‖ ^ 2 else 0) -
          (if η i ≠ none ∧ η j ≠ none then ‖ψ η‖ ^ 2 else 0)) / 4 := by
    intro η
    split_ifs with h
    · rw [norm_sub_sq_real]; ring
    · simp
  unfold sngl
  simp_rw [e, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [sum_swap_occ, h1]
  simp

omit [InnerProductSpace ℝ H] in
lemma sngl_le_nsq (i j : V) (ψ : TJConf V → H) : sngl i j ψ ≤ nsq ψ := by
  have h1 : sngl i j ψ ≤ ∑ η : TJConf V, ((if η i ≠ none ∧ η j ≠ none then
      ‖ψ (swapAt i j η)‖ ^ 2 else 0) + (if η i ≠ none ∧ η j ≠ none then ‖ψ η‖ ^ 2 else 0)) / 2 := by
    refine Finset.sum_le_sum fun η _ => ?_
    split_ifs with h
    · have h2 := norm_sub_le (ψ (swapAt i j η)) (ψ η)
      have h3 := norm_nonneg (ψ (swapAt i j η) - ψ η)
      nlinarith [sq_nonneg (‖ψ (swapAt i j η)‖ - ‖ψ η‖)]
    · simp
  refine h1.trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_swap_occ, add_self_div_two]
  refine Finset.sum_le_sum fun η _ => ?_
  split_ifs
  · exact le_rfl
  · positivity

lemma qf_sum_mat {κ α : Type*} [Fintype κ] (S : Finset α) (A : α → κ → κ → ℝ) (ψ : κ → H) :
    qf (fun s t => ∑ x ∈ S, A x s t) ψ = ∑ x ∈ S, qf (A x) ψ := by
  unfold qf
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_rhs => rw [Finset.sum_comm]

/-- The exchange form is half the sum of the singlet expectations over ordered bonds. -/
lemma qf_exchangeMat (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : TJConf V → H) :
    qf (exchangeMat G) ψ = (1 / 2) * ∑ x, ∑ y, if G.Adj x y then sngl x y ψ else 0 := by
  have h1 : qf (exchangeMat G) ψ =
      (1 / 2) * qf (fun η' η => ∑ x : V, ∑ y : V, if G.Adj x y then singletMat x y η' η else 0) ψ :=
    qf_mul_mat _ _ _
  rw [h1, qf_sum_mat Finset.univ fun x η' η => ∑ y : V, if G.Adj x y then singletMat x y η' η else 0]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [qf_sum_mat Finset.univ fun y η' η => if G.Adj x y then singletMat x y η' η else 0]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · exact qf_singletMat x y ψ
  · simp [qf]

/-! ### Dimer states -/

/-- Antisymmetric spin function of two sites. -/
def pairSign (a b : Option (Fin 2)) : ℝ :=
  if a = some 0 ∧ b = some 1 then 1 else if a = some 1 ∧ b = some 0 then -1 else 0

lemma pairSign_swap (a b : Option (Fin 2)) : pairSign b a = -pairSign a b := by
  unfold pairSign
  rcases a with _ | a <;> rcases b with _ | b
  · simp
  · simp
  · simp
  · fin_cases a <;> fin_cases b <;> simp

/-- Product of singlets on the pairs `(a, τ a)`, `a ∈ A`, with arbitrary spins elsewhere. -/
def dimerState (A : Finset V) (τ : V → V) (η : TJConf V) : ℝ :=
  if holes η = ∅ then ∏ a ∈ A, pairSign (η a) (η (τ a)) else 0

lemma dimerState_swap {A : Finset V} {τ : V → V} (hinj : Set.InjOn τ A) (hdis : ∀ a ∈ A, τ a ∉ A)
    {a : V} (ha : a ∈ A) {η : TJConf V} (h1 : η a ≠ none) (h2 : η (τ a) ≠ none) :
    dimerState A τ (swapAt a (τ a) η) = -dimerState A τ η := by
  unfold dimerState
  rw [holes_swapAt h1 h2]
  split_ifs with h
  · rw [← Finset.mul_prod_erase _ _ ha, ← Finset.mul_prod_erase _ _ ha, swapAt_fst, swapAt_snd,
      pairSign_swap, neg_mul]
    congr 2
    refine Finset.prod_congr rfl fun x hx => ?_
    obtain ⟨hxa, hxA⟩ := Finset.mem_erase.mp hx
    have h3 : x ≠ τ a := by rintro rfl; exact hdis a ha hxA
    have h4 : τ x ≠ a := by rintro rfl; exact hdis x hxA ha
    have h5 : τ x ≠ τ a := fun e => hxa (hinj hxA ha e)
    rw [swapAt_of_ne hxa h3, swapAt_of_ne h4 h5]
  · simp

theorem exists_dimer (A : Finset V) (τ : V → V) (hinj : Set.InjOn τ A) (hdis : ∀ a ∈ A, τ a ∉ A) :
    ∃ D : TJConf V → ℝ, SuppOn (fun η => holes η = ∅) D ∧ 0 < nsq D ∧
      ∀ a ∈ A, sngl a (τ a) D = nsq D := by
  classical
  refine ⟨dimerState A τ, fun η hη => ite_eq_right hη, ?_, ?_⟩
  · let η₀ : TJConf V := fun x => if x ∈ A then some 0 else some 1
    have h0 : dimerState A τ η₀ = 1 := by
      have hh : holes η₀ = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun x _ => ?_
        simp only [η₀]; split_ifs <;> simp
      unfold dimerState
      rw [ite_eq_left hh]
      refine Finset.prod_eq_one fun a ha => ?_
      simp [η₀, ha, hdis a ha, pairSign]
    have h1 : ‖dimerState A τ η₀‖ ^ 2 ≤ nsq (dimerState A τ) :=
      Finset.single_le_sum (f := fun η => ‖dimerState A τ η‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ η₀)
    rw [h0] at h1
    norm_num at h1
    linarith
  · intro a ha
    refine Finset.sum_congr rfl fun η _ => ?_
    split_ifs with h
    · rw [dimerState_swap hinj hdis ha h.1 h.2]
      simp only [Real.norm_eq_abs, sq_abs]; ring
    · have hne : holes η ≠ ∅ := by
        intro he
        have hn : ∀ x, η x ≠ none := fun x hx => by
          have : x ∈ holes η := by simp [holes, hx]
          simp [he] at this
        exact h ⟨hn _, hn _⟩
      simp [dimerState, hne]

/-! ### Replacing the contents of a region -/

/-- Contents `a` on `R` and `b` elsewhere. -/
def glue (R : V → Prop) [DecidablePred R] (a b : TJConf V) : TJConf V := fun x => if R x then a x else b x

section Glue

variable (R : V → Prop) [DecidablePred R]

/-- Exchanging the contents of `R` between two copies. -/
def glueEquiv : TJConf V × TJConf V ≃ TJConf V × TJConf V where
  toFun p := (glue R p.1 p.2, glue R p.2 p.1)
  invFun p := (glue R p.1 p.2, glue R p.2 p.1)
  left_inv p := by
    ext1 <;> funext x <;> by_cases h : R x <;> simp [glue, h]
  right_inv p := by
    ext1 <;> funext x <;> by_cases h : R x <;> simp [glue, h]

omit [Fintype V] in
lemma glue_swap_in {i j : V} (hi : R i) (hj : R j) (a b : TJConf V) :
    glue R (swapAt i j a) b = swapAt i j (glue R a b) ∧ glue R b (swapAt i j a) = glue R b a := by
  constructor <;> funext x <;> by_cases h1 : x = i
  · subst h1; simp [glue, hi, hj, swapAt_fst]
  · by_cases h2 : x = j
    · subst h2; simp [glue, hi, hj, swapAt_snd]
    · simp [glue, swapAt_of_ne h1 h2]
  · subst h1; simp [glue, hi]
  · by_cases h2 : x = j
    · subst h2; simp [glue, hj]
    · simp [glue, swapAt_of_ne h1 h2]

omit [Fintype V] in
lemma glue_swap_out {i j : V} (hi : ¬R i) (hj : ¬R j) (a b : TJConf V) :
    glue R (swapAt i j a) b = glue R a b ∧ glue R b (swapAt i j a) = swapAt i j (glue R b a) := by
  constructor <;> funext x <;> by_cases h1 : x = i
  · subst h1; simp [glue, hi]
  · by_cases h2 : x = j
    · subst h2; simp [glue, hj]
    · simp [glue, swapAt_of_ne h1 h2]
  · subst h1; simp [glue, hi, hj, swapAt_fst]
  · by_cases h2 : x = j
    · subst h2; simp [glue, hi, hj, swapAt_snd]
    · simp [glue, swapAt_of_ne h1 h2]

/-- The trial ensemble: contents of `R` replaced by `D`, the old contents kept in the register. -/
def replaced (D ψ : TJConf V → ℝ) (ζ : TJConf V) : EuclideanSpace ℝ (TJConf V) :=
  WithLp.toLp 2 fun ρ => D (glue R ζ ρ) * ψ (glue R ρ ζ)

omit [DecidableEq V] in
lemma sum_glue [DecidableEq V] (f g : TJConf V → ℝ) :
    ∑ ζ, ∑ ρ, f (glue R ζ ρ) * g (glue R ρ ζ) = (∑ ζ, f ζ) * ∑ ρ, g ρ := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact (glueEquiv R).sum_comp fun p => f p.1 * g p.2

lemma nsq_replaced (D ψ : TJConf V → ℝ) : nsq (replaced R D ψ) = nsq D * nsq ψ := by
  unfold nsq
  rw [← sum_glue R]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp [replaced, mul_pow]

lemma sngl_replaced_in {i j : V} (hi : R i) (hj : R j) (D ψ : TJConf V → ℝ) :
    sngl i j (replaced R D ψ) = sngl i j D * nsq ψ := by
  unfold nsq sngl
  rw [← sum_glue R]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  have e1 : ∀ ρ, glue R ζ ρ i = ζ i := fun ρ => by simp [glue, hi]
  have e2 : ∀ ρ, glue R ζ ρ j = ζ j := fun ρ => by simp [glue, hj]
  simp_rw [e1, e2]
  split_ifs with h
  · rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [replaced, PiLp.sub_apply, (glue_swap_in R hi hj ζ ρ).1, (glue_swap_in R hi hj ζ ρ).2,
      Real.norm_eq_abs, sq_abs]
    ring
  · simp

lemma sngl_replaced_out {i j : V} (hi : ¬R i) (hj : ¬R j) (D ψ : TJConf V → ℝ) :
    sngl i j (replaced R D ψ) = nsq D * sngl i j ψ := by
  unfold nsq sngl
  rw [← sum_glue R]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  have e1 : ∀ ρ, glue R ρ ζ i = ζ i := fun ρ => by simp [glue, hi]
  have e2 : ∀ ρ, glue R ρ ζ j = ζ j := fun ρ => by simp [glue, hj]
  simp_rw [e1, e2]
  split_ifs with h
  · rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [replaced, PiLp.sub_apply, (glue_swap_out R hi hj ζ ρ).1,
      (glue_swap_out R hi hj ζ ρ).2, Real.norm_eq_abs, sq_abs]
    ring
  · simp

lemma replaced_supp {D ψ : TJConf V → ℝ} (hD : SuppOn (fun η => holes η = ∅) D)
    (hψ : SuppOn (fun η => ∀ x ∈ holes η, R x) ψ) :
    SuppOn (fun η => (holes η).card = 0) (replaced R D ψ) := by
  intro ζ hζ
  obtain ⟨x, hx⟩ : (holes ζ).Nonempty := Finset.card_ne_zero.mp hζ
  have hx' : ζ x = none := by simpa [holes] using hx
  ext ρ
  simp only [replaced, PiLp.zero_apply, mul_eq_zero]
  by_cases h : R x
  · left
    refine hD _ fun he => ?_
    have : x ∈ holes (glue R ζ ρ) := mem_holes.mpr (by simp [glue, h, hx'])
    simp [he] at this
  · right
    exact hψ _ fun he => h (he x (mem_holes.mpr (by simp [glue, h, hx'])))

end Glue

/-- Largest exchange sum over configurations without vacancies. -/
def maxEx (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  -bot (fun η' η => -exchangeMat G η' η) fun η => (holes η).card = 0

lemma qf_exchange_le (G : SimpleGraph V) [DecidableRel G.Adj] {Φ : TJConf V → H}
    (hΦ : SuppOn (fun η => (holes η).card = 0) Φ) : qf (exchangeMat G) Φ ≤ maxEx G * nsq Φ := by
  have h1 := bot_mul_nsq_le (fun η' η => -exchangeMat G η' η) _ hΦ
  have h2 : qf (fun η' η => -exchangeMat G η' η) Φ = -qf (exchangeMat G) Φ := by
    unfold qf; simp [Finset.sum_neg_distrib]
  rw [h2] at h1
  unfold maxEx
  linarith

/-- Dimers in a region `R` that contains all vacancies, everything else unchanged. -/
theorem dimer_trial (G : SimpleGraph V) [DecidableRel G.Adj] (R : V → Prop) [DecidablePred R]
    (A : Finset V) (τ : V → V) (hinj : Set.InjOn τ A) (hdis : ∀ a ∈ A, τ a ∉ A)
    (hAR : ∀ a ∈ A, R a ∧ R (τ a) ∧ G.Adj a (τ a)) {ψ : TJConf V → ℝ}
    (hψ : SuppOn (fun η => ∀ x ∈ holes η, R x) ψ) :
    (A.card / 2 : ℝ) * nsq ψ +
        (1 / 2) * ∑ i, ∑ j, (if G.Adj i j ∧ ¬R i ∧ ¬R j then sngl i j ψ else 0) ≤
      maxEx G * nsq ψ := by
  obtain ⟨D, hD, hpos, hdim⟩ := exists_dimer A τ hinj hdis
  have h1 := qf_exchange_le G (replaced_supp R hD hψ)
  rw [nsq_replaced, qf_exchangeMat] at h1
  have hin : (A.card : ℝ) * (nsq D * nsq ψ) ≤
      ∑ i, ∑ j, if G.Adj i j ∧ R i ∧ R j then sngl i j (replaced R D ψ) else 0 := by
    have hnn : ∀ i j, 0 ≤ if G.Adj i j ∧ R i ∧ R j then sngl i j (replaced R D ψ) else 0 :=
      fun i j => by split_ifs; exacts [sngl_nonneg _ _ _, le_rfl]
    calc (A.card : ℝ) * (nsq D * nsq ψ) = ∑ a ∈ A, nsq D * nsq ψ := by simp
      _ ≤ ∑ a ∈ A, ∑ j, if G.Adj a j ∧ R a ∧ R j then sngl a j (replaced R D ψ) else 0 := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨r1, r2, r3⟩ := hAR a ha
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun j _ => hnn a j)
            (Finset.mem_univ (τ a)))
          rw [ite_eq_left ⟨r3, r1, r2⟩, sngl_replaced_in R r1 r2, hdim a ha]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ => Finset.sum_nonneg fun j _ => hnn i j
  have hout : ∑ i, ∑ j, (if G.Adj i j ∧ ¬R i ∧ ¬R j then sngl i j (replaced R D ψ) else 0) =
      nsq D * ∑ i, ∑ j, (if G.Adj i j ∧ ¬R i ∧ ¬R j then sngl i j ψ else 0) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [sngl_replaced_out R h.2.1 h.2.2]
    · simp
  have hsplit : (∑ i, ∑ j, if G.Adj i j ∧ R i ∧ R j then sngl i j (replaced R D ψ) else 0) +
      ∑ i, ∑ j, (if G.Adj i j ∧ ¬R i ∧ ¬R j then sngl i j (replaced R D ψ) else 0) ≤
      ∑ i, ∑ j, if G.Adj i j then sngl i j (replaced R D ψ) else 0 := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have := sngl_nonneg i j (replaced R D ψ)
    by_cases h1 : G.Adj i j <;> by_cases h2 : R i <;> by_cases h3 : R j <;> simp [h1, h2, h3, this]
  rw [hout] at hsplit
  refine le_of_mul_le_mul_left ?_ hpos
  nlinarith

/-! ### Resolving the vacancy set -/

/-- The part of `ψ` with vacancy set `X`. -/
def holePart (X : Finset V) (ψ : TJConf V → H) (η : TJConf V) : H := if holes η = X then ψ η else 0

omit [InnerProductSpace ℝ H] in
lemma sum_holePart_weight (w : TJConf V → ℝ) (ψ : TJConf V → H) :
    ∑ X, ∑ η, w η * ‖holePart X ψ η‖ ^ 2 = ∑ η, w η * ‖ψ η‖ ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.sum_eq_single (holes η)]
  · simp [holePart]
  · intro X _ hX; simp [holePart, hX.symm]
  · simp

omit [InnerProductSpace ℝ H] in
lemma sum_holePart_nsq (ψ : TJConf V → H) : ∑ X, nsq (holePart X ψ) = nsq ψ := by
  simpa [nsq] using sum_holePart_weight (fun _ => 1) ψ

omit [InnerProductSpace ℝ H] in
lemma sum_holePart_singletIn (i j : V) (Q : TJConf V → Prop) [DecidablePred Q] (ψ : TJConf V → H) :
    ∑ X, singletIn i j Q (holePart X ψ) = singletIn i j Q ψ := by
  unfold singletIn
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs with h
  · have hh := holes_swapAt h.2.1 h.2.2
    rw [Finset.sum_eq_single (holes η)]
    · simp [holePart, hh]
    · intro X _ hX; simp [holePart, hh, hX.symm]
    · simp
  · simp

omit [InnerProductSpace ℝ H] in
lemma sngl_eq_singletIn (i j : V) (ψ : TJConf V → H) : sngl i j ψ = singletIn i j (fun _ => True) ψ := by
  simp [sngl, singletIn]

omit [InnerProductSpace ℝ H] in
lemma sum_holePart_sngl (i j : V) (ψ : TJConf V → H) :
    ∑ X, sngl i j (holePart X ψ) = sngl i j ψ := by
  simp_rw [sngl_eq_singletIn]; exact sum_holePart_singletIn i j _ ψ

lemma sum_holePart_exchange (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : TJConf V → H) :
    ∑ X, qf (exchangeMat G) (holePart X ψ) = qf (exchangeMat G) ψ := by
  simp_rw [qf_exchangeMat]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · exact sum_holePart_sngl x y ψ
  · simp

omit [InnerProductSpace ℝ H] in
lemma singletIn_nonneg (i j : V) (Q : TJConf V → Prop) [DecidablePred Q] (ψ : TJConf V → H) :
    0 ≤ singletIn i j Q ψ := Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

omit [InnerProductSpace ℝ H] in
/-- On the sector `holes = X`, a vacancy at `x ∈ X` is certain. -/
lemma sngl_holePart_eq {X : Finset V} {x : V} (hx : x ∈ X) (i j : V) (ψ : TJConf V → H) :
    sngl i j (holePart X ψ) = singletIn i j (fun η => η x = none) (holePart X ψ) := by
  unfold sngl singletIn
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases h : η i ≠ none ∧ η j ≠ none
  · by_cases hX : holes η = X
    · have : η x = none := by simpa [holes] using (hX ▸ hx : x ∈ holes η)
      simp [h, this]
    · simp [holePart, holes_swapAt h.1 h.2, hX]
  · simp only [h, and_false, ite_false]

end HubbardCoexistence.Phys.Crossover
