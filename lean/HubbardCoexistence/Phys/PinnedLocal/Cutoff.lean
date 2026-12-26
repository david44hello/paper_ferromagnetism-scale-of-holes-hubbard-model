-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Localize.Moves
public import HubbardCoexistence.Phys.Droplet
import Mathlib

/-! # Localizing one vacancy, with an error weighted by its position -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Pinned

open scoped BigOperators InnerProductSpace

section Weighted

variable {κ : Type*} [Fintype κ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Energy lost by a quadratic partition, with a position dependent Schur weight. -/
lemma ims_weighted {α : Type*} [Fintype α] (A B : κ → κ → ℝ) (P : κ → Prop)
    (f : α → κ → ℝ) (hf : ∀ s, ∑ a, f a s ^ 2 = 1) (w : κ → ℝ)
    (hB : ∀ s t, P s → P t → |A s t| * ∑ a, (f a s - f a t) ^ 2 ≤ B s t) (hB0 : ∀ s t, 0 ≤ B s t)
    (hrow : ∀ s, ∑ t, B s t ≤ w s) (hcol : ∀ t, ∑ s, B s t ≤ w t)
    {ψ : κ → H} (hψ : SuppOn P ψ) :
    ∑ a, qf A (fun s => f a s • ψ s) ≤ qf A ψ + 1 / 2 * ∑ s, w s * ‖ψ s‖ ^ 2 := by
  rw [ims_identity A f hf ψ]
  have h1 : -(∑ s, ∑ t, A s t * (∑ a, (f a s - f a t) ^ 2) * ⟪ψ s, ψ t⟫_ℝ) ≤
      qf B (fun s => ‖ψ s‖) := by
    unfold qf
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have hD : 0 ≤ ∑ a, (f a s - f a t) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hs : P s
    · by_cases ht : P t
      · refine (neg_le_abs _).trans ?_
        have e : ⟪‖ψ s‖, ‖ψ t‖⟫_ℝ = ‖ψ s‖ * ‖ψ t‖ := by
          simp only [RCLike.inner_apply, conj_trivial]; ring
        rw [abs_mul, abs_mul, abs_of_nonneg hD, e]
        exact mul_le_mul (hB s t hs ht) (abs_real_inner_le_norm _ _) (abs_nonneg _) (hB0 s t)
      · simp [hψ t ht]
    · simp [hψ s hs]
  have h2 : qf B (fun s => ‖ψ s‖) ≤ ∑ s, w s * ‖ψ s‖ ^ 2 := by
    refine (le_abs_self _).trans ((abs_qf_le_of_row_sum B w _ ?_ ?_).trans (le_of_eq ?_))
    · intro s; simpa only [abs_of_nonneg (hB0 _ _)] using hrow s
    · intro t; simpa only [abs_of_nonneg (hB0 _ _)] using hcol t
    · simp
  linarith

lemma nsq_cos_sin (a : κ → ℝ) (ψ : κ → H) :
    nsq (fun s => Real.cos (a s) • ψ s) + nsq (fun s => Real.sin (a s) • ψ s) = nsq ψ := by
  unfold nsq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    ← add_mul, Real.cos_sq_add_sin_sq, one_mul]

end Weighted

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Sum of a site function over the vacancies. -/
def ang (θ : V → ℝ) (η : TJConf V) : ℝ := ∑ x ∈ holes η, θ x

omit [DecidableEq V] in
lemma ang_of_holes {θ : V → ℝ} {η : TJConf V} {x : V} (h : holes η = {x}) : ang θ η = θ x := by
  simp [ang, h]

/-- Localization of a single vacancy. The angle `θ` vanishes on `D` and next to `D`, so the error only
sees the probability of a vacancy outside `D`. -/
theorem localize_one (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : DegLe G Δ) (J : ℝ) (θ : V → ℝ) (D : V → Prop) [DecidablePred D] {ε : ℝ} (hε : 0 ≤ ε)
    (hstep : ∀ x y, G.Adj x y → (θ x - θ y) ^ 2 ≤ ε) (hD : ∀ x, D x → θ x = 0)
    (hD' : ∀ x y, G.Adj x y → D x → θ y = 0) (φ : TJConf V → H)
    (hφ : SuppOn (fun η => (holes η).card = 1) φ) :
    qf (tjMat s G J) (fun η => Real.cos (ang θ η) • φ η) +
        qf (tjMat s G J) (fun η => Real.sin (ang θ η) • φ η) ≤
      qf (tjMat s G J) φ +
        1 / 2 * (Δ * ε * ∑ η, if ∀ x ∈ holes η, ¬D x then ‖φ η‖ ^ 2 else 0) := by
  classical
  let f : Fin 2 → TJConf V → ℝ := ![fun η => Real.cos (ang θ η), fun η => Real.sin (ang θ η)]
  let out : TJConf V → Prop := fun η => ∀ x ∈ holes η, ¬D x
  let B : TJConf V → TJConf V → ℝ := fun η' η =>
    if out η' ∧ out η then Localize.tjMaj G 1 ε η' η else 0
  have hmaj0 : ∀ η' η, 0 ≤ Localize.tjMaj G 1 ε η' η := fun η' η =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hB0 : ∀ η' η, 0 ≤ B η' η := fun η' η => by
    dsimp only [B]
    split_ifs
    · exact hmaj0 _ _
    · exact le_rfl
  have hdist : ∀ η' η, ∑ a, (f a η' - f a η) ^ 2 =
      2 - 2 * Real.cos (ang θ η' - ang θ η) := by
    intro η' η
    rw [Fin.sum_univ_two, Real.cos_sub]
    change (Real.cos _ - Real.cos _) ^ 2 + (Real.sin _ - Real.sin _) ^ 2 = _
    linear_combination Real.cos_sq_add_sin_sq (ang θ η') + Real.cos_sq_add_sin_sq (ang θ η)
  have hdist_le : ∀ η' η, ∑ a, (f a η' - f a η) ^ 2 ≤ (ang θ η' - ang θ η) ^ 2 := by
    intro η' η
    rw [hdist]
    have := Real.one_sub_sq_div_two_le_cos (x := ang θ η' - ang θ η)
    linarith
  have key := ims_weighted (tjMat s G J) B (fun η => (holes η).card = 1) f (fun η => by
      rw [Fin.sum_univ_two]; exact Real.cos_sq_add_sin_sq _)
    (fun η => if out η then Δ * ε else 0) ?_ hB0 ?_ ?_ hφ
  · rw [Fin.sum_univ_two] at key
    refine key.trans (le_of_eq ?_)
    congr 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    simp only [ite_mul, zero_mul, mul_ite, mul_zero]
    rfl
  · intro η' η h' h
    obtain ⟨x', hx'⟩ := Finset.card_eq_one.mp h'
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
    have hDnn : 0 ≤ ∑ a, (f a η' - f a η) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmaj := Localize.tjMat_localization_le s G J 1 (ε := ε) hDnn (η' := η') (η := η) h
      (fun he => by rw [hdist, ang, ang, he]; simp) (fun u v huv hu hv hh => by
        refine (hdist_le η' η).trans ?_
        rw [hx, Finset.mem_singleton] at hu
        subst hu
        rw [hx] at hh
        have hv' : holes η' = {v} := by rw [hh]; simp
        rw [ang_of_holes hv', ang_of_holes hx, ← neg_sub, neg_sq]
        exact hstep u v huv)
    dsimp only [B]
    by_cases hout : out η' ∧ out η
    · rw [ite_eq_left hout]; exact hmaj
    · rw [ite_eq_right hout]
      -- one of the two vacancies is in `D`: both angles vanish or the matrix element does
      by_cases hsame : x' = x
      · have : ∑ a, (f a η' - f a η) ^ 2 = 0 := by
          rw [hdist, ang, ang, hx, hx', hsame]; simp
        rw [this, mul_zero]
      by_cases hadj : G.Adj x x'
      · have hz : θ x' = 0 ∧ θ x = 0 := by
          rw [not_and_or] at hout
          rcases hout with ho | ho
          · simp only [out, hx', Finset.mem_singleton, forall_eq, not_not] at ho
            exact ⟨hD x' ho, hD' x' x hadj.symm ho⟩
          · simp only [out, hx, Finset.mem_singleton, forall_eq, not_not] at ho
            exact ⟨hD' x x' hadj ho, hD x ho⟩
        have : ∑ a, (f a η' - f a η) ^ 2 = 0 := by
          rw [hdist, ang_of_holes hx, ang_of_holes hx', hz.1, hz.2]; simp
        rw [this, mul_zero]
      · have h0 : Localize.tjMaj G 1 ε η' η = 0 := by
          unfold Localize.tjMaj
          refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ite_eq_right ?_
          rintro ⟨_, huv, hu, hv, he⟩
          have h1 := Localize.holes_swapAt_move hu hv
          have hu' : u ∈ holes η := Localize.mem_holes.mpr hu
          rw [hx, Finset.mem_singleton] at hu'
          subst hu'
          rw [← he, hx', hx] at h1
          have : x' = v := by simpa using h1
          exact hadj (this ▸ huv)
        rw [← h0]; exact hmaj
  · intro η'
    by_cases ho : out η'
    · rw [ite_eq_left ho]
      have := Localize.tjMaj_row G hΔ 1 hε η'
      rw [Nat.cast_one, one_mul] at this
      refine (Finset.sum_le_sum fun η _ => ?_).trans this
      dsimp only [B]
      split_ifs
      · exact le_rfl
      · exact hmaj0 _ _
    · rw [ite_eq_right ho]
      refine le_of_eq (Finset.sum_eq_zero fun η _ => ite_eq_right fun h => ho h.1)
  · intro η
    by_cases ho : out η
    · rw [ite_eq_left ho]
      have := Localize.tjMaj_col G hΔ 1 hε η
      rw [Nat.cast_one, one_mul] at this
      refine (Finset.sum_le_sum fun η' _ => ?_).trans this
      dsimp only [B]
      split_ifs
      · exact le_rfl
      · exact hmaj0 _ _
    · rw [ite_eq_right ho]
      refine le_of_eq (Finset.sum_eq_zero fun η' _ => ite_eq_right fun h => ho h.2)

omit [InnerProductSpace ℝ H] in
/-- The vacancy probability outside a set of sites. -/
lemma sum_out (D : Finset V) (φ : TJConf V → H) (hφ : SuppOn (fun η => (holes η).card = 1) φ) :
    (∑ η, if ∀ x ∈ holes η, x ∉ D then ‖φ η‖ ^ 2 else 0) = nsq φ - ∑ x ∈ D, vacProb x φ := by
  unfold vacProb nsq
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases h : (holes η).card = 1
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
    have hy : ∀ y, η y = none ↔ y = x := fun y => by
      rw [← Localize.mem_holes, hx, Finset.mem_singleton]
    simp only [hx, Finset.mem_singleton, forall_eq, hy, Finset.sum_ite_eq']
    by_cases hD : x ∈ D <;> simp [hD]
  · simp [hφ η h]

omit [InnerProductSpace ℝ H] in
lemma sum_vacProb (φ : TJConf V → H) (hφ : SuppOn (fun η => (holes η).card = 1) φ) :
    ∑ x, vacProb x φ = nsq φ := by
  have h := sum_out Finset.univ φ hφ
  rw [Finset.sum_eq_zero] at h
  · linarith
  · intro η _
    by_cases h : (holes η).card = 1
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
      simp [hx]
    · simp [hφ η h]

end HubbardCoexistence.Phys.Pinned
