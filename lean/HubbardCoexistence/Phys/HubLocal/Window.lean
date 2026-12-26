-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Rotation
import Mathlib

/-!
# Spin operators of a window and the rotation

Products of matrix units of the spins at finitely many sites commute with every hop that does not touch
these sites, so the rotation changes them by at most a constant times the number of sites over `U`.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.HubLocal

open Rot
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

variable {V : Type*} [DecidableEq V]

/-- The site `z` carries one electron, of spin `σ`. -/
def Single (z : V) (σ : Fin 2) (S : Conf V) : Prop := (z, σ) ∈ S ∧ (z, 1 - σ) ∉ S

instance (z : V) (σ : Fin 2) : DecidablePred (Single z σ) := fun S => by unfold Single; infer_instance

/-- Replace the spin `σ` at `z` by `τ`. -/
def flipMap (z : V) (τ σ : Fin 2) (c : TagConf V) : TagConf V := (c.1, hopTo (z, τ) (z, σ) c.2)

lemma fin2_cases (τ σ : Fin 2) : τ = σ ∨ (τ = 1 - σ ∧ σ = 1 - τ) := by
  fin_cases τ <;> fin_cases σ <;> simp

lemma hopTo_self {ι : Type*} [DecidableEq ι] {a : ι} {S : Finset ι} (ha : a ∈ S) : hopTo a a S = S := by
  unfold hopTo; exact Finset.insert_erase ha

lemma hopAmp_self {ι : Type*} [DecidableEq ι] (s : SignRule ι) (a : ι) (S : Finset ι) :
    hopAmp s a a S = 1 := by
  unfold hopAmp; exact Finset.prod_eq_one fun k _ => s.sq_one k a

omit [DecidableEq V] in
lemma Single.notMem {z : V} {τ σ : Fin 2} {S : Conf V} (h : Single z σ S) (hτ : τ ≠ σ) : (z, τ) ∉ S := by
  rcases fin2_cases τ σ with rfl | ⟨rfl, _⟩
  · exact absurd rfl hτ
  · exact h.2

lemma single_flip {z : V} {τ σ : Fin 2} {S : Conf V} (h : Single z σ S) :
    Single z τ (hopTo (z, τ) (z, σ) S) := by
  have hs := spin_ne τ
  refine ⟨by simp [mem_hopTo], ?_⟩
  rcases fin2_cases τ σ with rfl | ⟨h1, h2⟩
  · rw [hopTo_self h.1]; exact h.2
  · rw [← h2, mem_hopTo]; simp [h2, hs]

lemma flip_flip {z : V} {τ σ : Fin 2} {S : Conf V} (h : Single z σ S) :
    hopTo (z, σ) (z, τ) (hopTo (z, τ) (z, σ) S) = S := by
  by_cases hτ : τ = σ
  · subst hτ; rw [hopTo_self h.1, hopTo_self h.1]
  · exact hopTo_rev (h.notMem hτ) h.1

lemma amp_flip (s : SignRule (V × Fin 2)) {z : V} {τ σ : Fin 2} {S : Conf V} (h : Single z σ S) :
    hopAmp s (z, σ) (z, τ) (hopTo (z, τ) (z, σ) S) = hopAmp s (z, τ) (z, σ) S := by
  by_cases hτ : τ = σ
  · subst hτ; rw [hopAmp_self, hopAmp_self]
  · exact hopAmp_rev s (h.notMem hτ)

lemma single_hopTo_of_ne {z x y : V} (hx : z ≠ x) (hy : z ≠ y) {σ ρ ρ' : Fin 2} {S : Conf V} :
    Single z σ (hopTo (x, ρ) (y, ρ') S) ↔ Single z σ S := by
  simp [Single, mem_hopTo, hx, hy]

/-! ### The matrix unit at one site -/

/-- The matrix unit `|τ⟩⟨σ|` at the site `z`. -/
def siteM (s : SignRule (V × Fin 2)) (z : V) (τ σ : Fin 2) : Matrix (TagConf V) (TagConf V) ℝ :=
  pm (fun c => Single z σ c.2) (flipMap z τ σ) fun c => hopAmp s (z, τ) (z, σ) c.2

lemma siteM_apply (s : SignRule (V × Fin 2)) (z : V) (τ σ : Fin 2) (c' c : TagConf V) :
    siteM s z τ σ c' c = if Single z σ c.2 ∧ c' = flipMap z τ σ c then hopAmp s (z, τ) (z, σ) c.2
      else 0 := rfl

lemma siteM_transpose (s : SignRule (V × Fin 2)) (z : V) (τ σ : Fin 2) :
    (siteM s z τ σ)ᵀ = siteM s z σ τ :=
  pm_transpose (fun _ h => ⟨single_flip h, Prod.ext rfl (flip_flip h), amp_flip s h⟩)
    fun _ h => ⟨single_flip h, Prod.ext rfl (flip_flip h), amp_flip s h⟩

variable [Fintype V]

lemma siteM_norm_le (s : SignRule (V × Fin 2)) (z : V) (τ σ : Fin 2) : ‖siteM s z τ σ‖ ≤ 1 := by
  refine pm_norm_le (fun c d hc hd h => ?_) fun c _ => hopAmp_sq s _ _ _
  have h1 := congrArg (flipMap z σ τ) h
  have e : ∀ c : TagConf V, Single z σ c.2 → flipMap z σ τ (flipMap z τ σ c) = c := fun c hc =>
    Prod.ext rfl (flip_flip hc)
  rwa [e c hc, e d hd] at h1

lemma siteM_comm (s : SignRule (V × Fin 2)) {z : V} (τ σ : Fin 2) (ε : SignType) {b : Bond V}
    (h1 : z ≠ b.1) (h2 : z ≠ b.2.1) : Commute (hopM s ε b) (siteM s z τ σ) := by
  change hopM s ε b * siteM s z τ σ = siteM s z τ σ * hopM s ε b
  obtain ⟨x, y, ρ⟩ := b
  simp only at h1 h2
  have h1' := h1.symm
  have h2' := h2.symm
  unfold hopM siteM
  rw [pm_mul, pm_mul]
  have hc : ∀ c : TagConf V, HopCond ε (x, y, ρ) (flipMap z τ σ c) ↔ HopCond ε (x, y, ρ) c := by
    intro c
    simp only [HopCond, flipMap, mem_hopTo, ne_eq, Prod.mk.injEq, h1', h2', false_and, false_or,
      not_false_eq_true, true_and]
  have hs : ∀ c : TagConf V, Single z σ (hopMap (x, y, ρ) c).2 ↔ Single z σ c.2 := fun c =>
    single_hopTo_of_ne h1 h2
  refine pm_congr (fun c => ?_) (fun c _ => ?_) fun c h => ?_
  · rw [hc, hs, and_comm]
  · refine Prod.ext rfl (hopTo_comm _ ?_ ?_)
    · simp [h2]
    · simp [h1']
  · have h3 : Single z σ c.2 := h.1
    have h4 := (hc c).mp h.2
    change hopAmp s (x, ρ) (y, ρ) (hopTo (z, τ) (z, σ) c.2) * hopAmp s (z, τ) (z, σ) c.2 =
      hopAmp s (z, τ) (z, σ) (hopTo (x, ρ) (y, ρ) c.2) * hopAmp s (x, ρ) (y, ρ) c.2
    by_cases hτ : τ = σ
    · subst hτ; rw [hopTo_self h3.1, hopAmp_self, hopAmp_self, one_mul, mul_one]
    · exact hopAmp_comm s (h3.notMem hτ) h3.1 h4.2.1 h4.1 (by simp [h1]) (by simp [h2])

/-! ### Products over a list of sites -/

section Products

variable {ι : Type*}

/-- Product of matrix units `|τ_i⟩⟨σ_i|` at the sites `z_i`. -/
def winM (s : SignRule (V × Fin 2)) (z : ι → V) (τ σ : ι → Fin 2) (l : List ι) :
    Matrix (TagConf V) (TagConf V) ℝ := (l.map fun i => siteM s (z i) (τ i) (σ i)).prod

lemma winM_norm_le (s : SignRule (V × Fin 2)) (z : ι → V) (τ σ : ι → Fin 2) (l : List ι) :
    ‖winM s z τ σ l‖ ≤ 1 := by
  induction l with
  | nil =>
    simp only [winM, List.map_nil, List.prod_nil]
    exact (CStarRing.norm_one).le
  | cons i l ih =>
    have e : winM s z τ σ (i :: l) = siteM s (z i) (τ i) (σ i) * winM s z τ σ l := by
      simp [winM]
    rw [e]
    exact (norm_mul_le _ _).trans (mul_le_one₀ (siteM_norm_le s _ _ _) (norm_nonneg _) ih)

lemma winM_comm (s : SignRule (V × Fin 2)) (z : ι → V) (τ σ : ι → Fin 2) (l : List ι) (ε : SignType)
    {b : Bond V} (h : ∀ i ∈ l, z i ≠ b.1 ∧ z i ≠ b.2.1) :
    cm (hopM s ε b) (winM s z τ σ l) = 0 := by
  have : Commute (hopM s ε b) (winM s z τ σ l) := by
    refine Commute.list_prod_right _ _ fun X hX => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hX
    exact siteM_comm s _ _ ε (h i hi).1 (h i hi).2
  exact sub_eq_zero.mpr this.eq

variable {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}

lemma card_touch_sites_le (hG : DegLe G Δ) (A : Finset V) :
    ((bonds G).filter fun b => b.1 ∈ A ∨ b.2.1 ∈ A).card ≤ 4 * Δ * A.card := by
  have h1 : ((bonds G).filter fun b => b.1 ∈ A).card ≤ 2 * Δ * A.card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun b : Bond V => b.1) (t := A)
      (fun b hb => (Finset.mem_filter.mp hb).2) _ fun z hz => ?_
    refine (Finset.card_le_card fun b hb => ?_).trans (card_target_le hG z)
    simp only [Finset.mem_filter] at hb ⊢
    exact ⟨hb.1.1, hb.2⟩
  have h2 : ((bonds G).filter fun b => b.2.1 ∈ A).card ≤ 2 * Δ * A.card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun b : Bond V => b.2.1) (t := A)
      (fun b hb => (Finset.mem_filter.mp hb).2) _ fun z hz => ?_
    refine (Finset.card_le_card fun b hb => ?_).trans (card_source_le hG z)
    simp only [Finset.mem_filter] at hb ⊢
    exact ⟨hb.1.1, hb.2⟩
  rw [Finset.filter_or]
  refine (Finset.card_union_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  ring

lemma cm_gen_winM_le (hG : DegLe G Δ) (s : SignRule (V × Fin 2)) (z : ι → V) (τ σ : ι → Fin 2)
    (l : List ι) : ‖cm (genM s G) (winM s z τ σ l)‖ ≤ 16 * Δ * l.length := by
  classical
  let A : Finset V := (l.map z).toFinset
  have hA : A.card ≤ l.length := (List.toFinset_card_le _).trans (by simp)
  let t : Bond V → Matrix (TagConf V) (TagConf V) ℝ := fun b => hopM s (-1) b - hopM s 1 b
  have ht : genM s G = ∑ b ∈ bonds G, t b := by
    simp only [genM, Vop, t, Finset.sum_sub_distrib]; abel
  have ht2 : ∀ b, ‖t b‖ ≤ 2 := fun b => by
    refine (norm_sub_le _ _).trans ?_
    linarith [hopM_norm_le s (-1) b, hopM_norm_le s 1 b]
  have h0 : ∀ b, ¬(b.1 ∈ A ∨ b.2.1 ∈ A) → cm (t b) (winM s z τ σ l) = 0 := by
    intro b hb
    rw [not_or] at hb
    have h1 : ∀ i ∈ l, z i ≠ b.1 ∧ z i ≠ b.2.1 := by
      intro i hi
      have hz : z i ∈ A := List.mem_toFinset.mpr (List.mem_map_of_mem hi)
      exact ⟨fun h => hb.1 (h ▸ hz), fun h => hb.2 (h ▸ hz)⟩
    have : cm (t b) (winM s z τ σ l) = cm (hopM s (-1) b) (winM s z τ σ l) -
        cm (hopM s 1 b) (winM s z τ σ l) := by
      simp only [t, cm]; noncomm_ring
    rw [this, winM_comm s z τ σ l _ h1, winM_comm s z τ σ l _ h1, sub_zero]
  have h4 : ∀ b, ‖cm (t b) (winM s z τ σ l)‖ ≤ 4 := by
    intro b
    refine (norm_cm_le _ _).trans ?_
    have := mul_le_mul (ht2 b) (winM_norm_le s z τ σ l) (norm_nonneg _) zero_le_two
    linarith
  rw [ht, cm_sum_left]
  have h5 : ∑ b ∈ bonds G, cm (t b) (winM s z τ σ l) =
      ∑ b ∈ bonds G with (b.1 ∈ A ∨ b.2.1 ∈ A), cm (t b) (winM s z τ σ l) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · rfl
    · exact h0 b hb
  rw [h5]
  have h6 : (((bonds G).filter fun b => b.1 ∈ A ∨ b.2.1 ∈ A).card : ℝ) ≤ 4 * Δ * l.length := by
    have := (card_touch_sites_le hG A).trans (Nat.mul_le_mul_left (4 * Δ) hA)
    exact_mod_cast this
  calc _ ≤ ∑ b ∈ bonds G with (b.1 ∈ A ∨ b.2.1 ∈ A), ‖cm (t b) (winM s z τ σ l)‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ bonds G with (b.1 ∈ A ∨ b.2.1 ∈ A), (4 : ℝ) := Finset.sum_le_sum fun b _ => h4 b
    _ = (((bonds G).filter fun b => b.1 ∈ A ∨ b.2.1 ∈ A).card : ℝ) * 4 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * Δ * l.length * 4 := mul_le_mul_of_nonneg_right h6 (by norm_num)
    _ = _ := by ring

/-- The rotation changes the window operator by `O(|W| / U)`. -/
lemma cexp_winM_le (hG : DegLe G Δ) (s : SignRule (V × Fin 2)) (z : ι → V) (τ σ : ι → Fin 2)
    (l : List ι) {U : ℝ} (hU : 0 < U) :
    ‖cexp (U⁻¹ • genM s G) (winM s z τ σ l) 1 - winM s z τ σ l‖ ≤ 16 * Δ * l.length / U := by
  refine (cexp_taylor_one (star_gen s G U) _ ⟨zero_le_one, le_rfl⟩).trans ?_
  rw [cm_smul_left, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hU, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (cm_gen_winM_le hG s z τ σ l) (by positivity)

end Products

end HubbardCoexistence.Phys.HubLocal
