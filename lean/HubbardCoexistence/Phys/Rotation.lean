-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Gauge
public import HubbardCoexistence.Phys.Rotation.Flow
import Mathlib.Tactic

/-! # The local rotation of Lemma 4.1 -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Hopping part of the tagged matrix. -/
def tagHop (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (c' c : TagConf V) : ℝ :=
  -∑ x : V, ∑ y : V, ∑ σ : Fin 2,
      if G.Adj x y ∧ (y, σ) ∈ c.2 ∧ (x, σ) ∉ c.2 ∧ c'.2 = hopTo (x, σ) (y, σ) c.2 ∧
          TagMove x y σ c'.1 c.1 c.2
      then hopAmp s (x, σ) (y, σ) c.2 else 0

/-- Number of unmarked defects. -/
def udef (c : TagConf V) : ℕ := (Finset.univ.filter fun x => x ∉ c.1 ∧ IsDefect c.2 x).card

/-- Number of doubly occupied sites. -/
def doublons (S : Conf V) : ℕ := (Finset.univ.filter fun x => (x, 0) ∈ S ∧ (x, 1) ∈ S).card

/-- The part `V_0` of the hopping that keeps the number of unmarked defects. -/
def tagV0 (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (c' c : TagConf V) : ℝ :=
  if udef c' = udef c then tagHop s G c' c else 0

/-- Singlet projection on two unmarked singly occupied sites, zero otherwise. The off-diagonal
entry is the amplitude of the two hops that exchange the spins. -/
def fockSinglet (s : SignRule (V × Fin 2)) (x y : V) (c' c : TagConf V) : ℝ :=
  ∑ σ : Fin 2,
    if x ∉ c.1 ∧ y ∉ c.1 ∧ c'.1 = c.1 ∧ (y, σ) ∈ c.2 ∧ (y, 1 - σ) ∉ c.2 ∧
        (x, 1 - σ) ∈ c.2 ∧ (x, σ) ∉ c.2 then
      (1 / 2) * ((if c'.2 = c.2 then 1 else 0) +
        if c'.2 = hopTo (y, 1 - σ) (x, 1 - σ) (hopTo (x, σ) (y, σ) c.2) then
          hopAmp s (y, 1 - σ) (x, 1 - σ) (hopTo (x, σ) (y, σ) c.2) * hopAmp s (x, σ) (y, σ) c.2
        else 0)
    else 0

/-- Sum of the singlet projections over unoriented bonds. -/
def fockExchange (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]
    (c' c : TagConf V) : ℝ :=
  (1 / 2) * ∑ x : V, ∑ y : V, if G.Adj x y then fockSinglet s x y c' c else 0

/-! ### The matrices as sums of hop matrices -/

namespace Rot

omit [DecidableEq V] in
lemma sum_spin (σ : Fin 2) (f : Fin 2 → ℝ) : ∑ τ, f τ = f σ + f (1 - σ) := by
  fin_cases σ
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two, add_comm]

lemma udef_eq (c : TagConf V) : udef c = udf c := by
  unfold udef udf Ud
  congr!

omit [DecidableEq V] in
lemma sum_bonds (G : SimpleGraph V) [DecidableRel G.Adj] (f : Bond V → ℝ) :
    ∑ b ∈ bonds G, f b = ∑ x : V, ∑ y : V, ∑ σ : Fin 2, if G.Adj x y then f (x, y, σ) else 0 := by
  rw [bonds, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]

lemma vop_apply (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (ε : SignType)
    (c' c : TagConf V) : Vop s G ε c' c = -∑ b ∈ bonds G, hopM s ε b c' c := by
  rw [Vop, Matrix.neg_apply, Matrix.sum_apply]

omit [Fintype V] in
/-- A tagged hop of a valid configuration has exactly one type. -/
lemma tag_term (s : SignRule (V × Fin 2)) (x y : V) (σ : Fin 2) (c' c : TagConf V)
    (hv : ∀ z ∈ c.1, ∀ τ : Fin 2, (z, τ) ∉ c.2) :
    (if (y, σ) ∈ c.2 ∧ (x, σ) ∉ c.2 ∧ c'.2 = hopTo (x, σ) (y, σ) c.2 ∧ TagMove x y σ c'.1 c.1 c.2
      then hopAmp s (x, σ) (y, σ) c.2 else 0) =
      hopM s 0 (x, y, σ) c' c + hopM s 1 (x, y, σ) c' c + hopM s (-1) (x, y, σ) c' c := by
  have hiff : ((y, σ) ∈ c.2 ∧ (x, σ) ∉ c.2 ∧ c'.2 = hopTo (x, σ) (y, σ) c.2 ∧
      TagMove x y σ c'.1 c.1 c.2) ↔ (y, σ) ∈ c.2 ∧ (x, σ) ∉ c.2 ∧
        (x ∈ c.1 → (y, 1 - σ) ∉ c.2) ∧ c' = hopMap (x, y, σ) c := by
    rw [Prod.ext_iff]
    simp only [TagMove, hopMap, markMove]
    by_cases hx : x ∈ c.1
    · simp only [hx, not_true_eq_false, false_and, true_and, false_or, true_implies, ite_true]
      tauto
    · simp only [hx, not_false_eq_true, false_and, true_and, or_false, false_implies, ite_false]
      tauto
  have hy : (y, σ) ∈ c.2 → y ∉ c.1 := fun h hy => hv y hy σ h
  have hx : x ∈ c.1 → (x, 1 - σ) ∉ c.2 := fun h => hv x h (1 - σ)
  simp only [hiff, hopM_apply, HopCond, amp]
  by_cases a6 : c' = hopMap (x, y, σ) c
  · by_cases a1 : (y, σ) ∈ c.2
    · have a0 := hy a1
      by_cases a2 : (x, σ) ∈ c.2
      · simp [a2]
      · by_cases a3 : x ∈ c.1
        · have a4 := hx a3
          by_cases a5 : (y, 1 - σ) ∈ c.2 <;> simp [a0, a1, a2, a3, a4, a5, a6]
        · by_cases a4 : (x, 1 - σ) ∈ c.2 <;> by_cases a5 : (y, 1 - σ) ∈ c.2 <;>
            simp [a0, a1, a2, a3, a4, a5, a6]
    · simp [a1]
  · simp [a6]

lemma tagHop_eq (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]
    (c' c : TagConf V) (hv : ∀ z ∈ c.1, ∀ τ : Fin 2, (z, τ) ∉ c.2) :
    tagHop s G c' c = Vop s G 0 c' c + Vop s G 1 c' c + Vop s G (-1) c' c := by
  rw [vop_apply, vop_apply, vop_apply, ← neg_add, ← neg_add, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, sum_bonds, tagHop]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun σ _ => ?_
  rw [← tag_term s x y σ c' c hv]
  by_cases h : G.Adj x y <;> simp [h]

lemma tagV0_eq (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]
    (c' c : TagConf V) (hv : ∀ z ∈ c.1, ∀ τ : Fin 2, (z, τ) ∉ c.2) :
    tagV0 s G c' c = Vop s G 0 c' c := by
  have key : ∀ ε : SignType, ¬((udf c' : ℤ) = udf c + 2 * (ε : ℤ)) → Vop s G ε c' c = 0 := by
    intro ε h
    rw [vop_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_contra hb
    obtain ⟨h1, rfl⟩ := hopM_ne_zero hb
    exact h (udf_hopMap h1 hv)
  rw [tagV0, udef_eq, udef_eq]
  split_ifs with h
  · rw [tagHop_eq s G c' c hv, key 1 (by simp [h]), key (-1) (by simp [h]), add_zero, add_zero]
  · exact (key 0 (by simpa using h)).symm

/-! ### The exchange part -/

lemma sum_opp (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) (σ : Fin 2) (h : G.Adj x y)
    (f : Bond V → ℝ) : ∑ b' ∈ bonds G with Opp (x, y, σ) b', f b' = ∑ τ, f (y, x, τ) := by
  symm
  refine Finset.sum_nbij' (fun τ => (y, x, τ)) (fun b => b.2.2) ?_ ?_ ?_ ?_ ?_
  · intro τ _
    exact Finset.mem_filter.mpr ⟨(mem_bonds G _).mpr h.symm, rfl, rfl⟩
  · intro b _; exact Finset.mem_univ _
  · intro τ _; rfl
  · rintro ⟨x', y', τ⟩ hb
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hb).2
    simp only at h1 h2
    rw [h1, h2]
  · intro τ _; rfl

/-- Creating a pair and removing it on the same bond. -/
lemma back_apply (s : SignRule (V × Fin 2)) (x y : V) (σ : Fin 2) (c' c : TagConf V) :
    (hopM s (-1) (y, x, σ) * hopM s 1 (x, y, σ)) c' c =
      if HopCond 1 (x, y, σ) c ∧ c' = c then 1 else 0 := by
  unfold hopM
  rw [pm_mul, pm_apply]
  by_cases h : HopCond 1 (x, y, σ) c
  · have h1 : HopCond (-1) (y, x, σ) (hopMap (x, y, σ) c) := hopCond_rev h
    have h2 : hopMap (y, x, σ) (hopMap (x, y, σ) c) = c := hopMap_rev h
    have h3 : amp s (y, x, σ) (hopMap (x, y, σ) c) = amp s (x, y, σ) c := amp_rev s h
    have h4 : amp s (x, y, σ) c * amp s (x, y, σ) c = 1 := hopAmp_sq s _ _ _
    simp only [h, h1, h2, h3, h4, true_and]
  · simp [h]

omit [Fintype V] in
lemma swap_cond {x y : V} {σ : Fin 2} {c : TagConf V} (h : HopCond 1 (x, y, σ) c) :
    HopCond (-1) (y, x, 1 - σ) (hopMap (x, y, σ) c) := by
  have hne : x ≠ y := h.ne
  have hyx := hne.symm
  have hs := spin_ne σ
  have hs2 : 1 - (1 - σ) = σ := sub_sub_cancel 1 σ
  simp only [HopCond, hopMap, mem_hopTo, mem_markMove, hs2, ne_eq, Prod.mk.injEq] at h ⊢
  simp_all

/-- Creating a pair and removing it with the other spin. -/
lemma swap_apply (s : SignRule (V × Fin 2)) (x y : V) (σ : Fin 2) (c' c : TagConf V) :
    (hopM s (-1) (y, x, 1 - σ) * hopM s 1 (x, y, σ)) c' c =
      if HopCond 1 (x, y, σ) c ∧ c'.1 = c.1 ∧
          c'.2 = hopTo (y, 1 - σ) (x, 1 - σ) (hopTo (x, σ) (y, σ) c.2) then
        hopAmp s (y, 1 - σ) (x, 1 - σ) (hopTo (x, σ) (y, σ) c.2) * hopAmp s (x, σ) (y, σ) c.2
      else 0 := by
  unfold hopM
  rw [pm_mul, pm_apply]
  by_cases h : HopCond 1 (x, y, σ) c
  · have h1 := swap_cond h
    have hx : x ∉ c.1 := by
      have := h.2.2.2
      simp at this
      exact this.2.2
    have hy : y ∉ c.1 := h.2.2.1
    have h2 : hopMap (y, x, 1 - σ) (hopMap (x, y, σ) c) =
        (c.1, hopTo (y, 1 - σ) (x, 1 - σ) (hopTo (x, σ) (y, σ) c.2)) := by
      simp [hopMap, markMove, hx, hy]
    simp only [h, h1, h2, true_and, Prod.ext_iff]
    rfl
  · simp [h]

lemma singlet_term (s : SignRule (V × Fin 2)) (x y : V) (c' c : TagConf V) :
    2 * fockSinglet s x y c' c = ∑ σ : Fin 2, ∑ τ : Fin 2,
      (hopM s (-1) (y, x, τ) * hopM s 1 (x, y, σ)) c' c := by
  rw [fockSinglet, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [sum_spin σ, back_apply, swap_apply]
  have hc : (x ∉ c.1 ∧ y ∉ c.1 ∧ c'.1 = c.1 ∧ (y, σ) ∈ c.2 ∧ (y, 1 - σ) ∉ c.2 ∧
      (x, 1 - σ) ∈ c.2 ∧ (x, σ) ∉ c.2) ↔ HopCond 1 (x, y, σ) c ∧ c'.1 = c.1 := by
    simp [HopCond]
    tauto
  simp only [hc]
  by_cases h1 : HopCond 1 (x, y, σ) c
  · by_cases h2 : c'.1 = c.1
    · have h3 : c' = c ↔ c'.2 = c.2 := by simp [Prod.ext_iff, h2]
      simp only [h1, h2, h3, true_and, ite_true]
      ring
    · have h3 : ¬c' = c := fun h => h2 (by rw [h])
      simp [h2, h3]
  · simp [h1]

lemma exchM_eq (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]
    (c' c : TagConf V) : exchM s G c' c = 4 * fockExchange s G c' c := by
  have h1 : exchM s G c' c = ∑ b ∈ bonds G, ∑ b' ∈ bonds G with Opp b b',
      (hopM s (-1) b' * hopM s 1 b) c' c := by
    rw [exchM, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun b _ => Matrix.sum_apply _ _ _ _
  rw [h1, sum_bonds, fockExchange]
  have h2 : (4 : ℝ) * (1 / 2 * ∑ x : V, ∑ y : V, if G.Adj x y then fockSinglet s x y c' c else 0) =
      ∑ x : V, ∑ y : V, if G.Adj x y then 2 * fockSinglet s x y c' c else 0 := by
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · ring
    · ring
  rw [h2]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : G.Adj x y
  · simp only [h, ite_true]
    rw [singlet_term]
    exact Finset.sum_congr rfl fun σ _ => sum_opp G x y σ h _
  · simp [h]

/-! ### Forms on valid configurations -/

lemma qf_congr_on {κ : Type*} [Fintype κ] {A : κ → κ → ℝ} {B : Matrix κ κ ℝ} {P : κ → Prop}
    (h : ∀ c' c, P c → A c' c = B c' c) {ψ : κ → ℝ} (hψ : SuppOn P ψ) : qf A ψ = bf B ψ ψ := by
  rw [← qf_eq_bf]
  unfold qf
  refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : P c
  · rw [h c' c hc]
  · simp [hψ c hc]

lemma tagMat_eq (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    (c' c : TagConf V) (hv : ∀ z ∈ c.1, ∀ τ : Fin 2, (z, τ) ∉ c.2) :
    tagMat s G U c' c =
      ((U / 2) • defM V + (Vop s G 0 + Vop s G 1 + Vop s G (-1)) :
        Matrix (TagConf V) (TagConf V) ℝ) c' c := by
  have h : tagMat s G U c' c =
      (if c' = c then U / 2 * (defects c.2 : ℝ) else 0) + tagHop s G c' c := by
    rw [tagMat, tagHop, sub_eq_add_neg]
  rw [h, tagHop_eq s G c' c hv]
  simp only [Matrix.add_apply, Matrix.smul_apply, defM, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hc : c' = c
  · subst hc; simp
  · simp [hc]

lemma bf_onsite (U : ℝ) (ψ : TagConf V → ℝ) :
    bf ((U / 2) • defM V) ψ ψ = ∑ c, U / 2 * defects c.2 * ψ c ^ 2 := by
  rw [bf_smul, bf, defM, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mulVec_diagonal]
  ring

end Rot

open Rot in
/-- Lemma 4.1, rotated form. A norm-preserving bijection `W` that keeps the number of marks, their
validity and the electron number turns the tagged Hamiltonian into on-site energy, defect-preserving
hopping and exchange, with the errors of (4.3)--(4.4). -/
theorem rotation_form (Δ : ℕ) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (s : SignRule (V × Fin 2)) (U : ℝ), DegLe G Δ → U₀ ≤ U →
      ∃ W : (TagConf V → ℝ) ≃ₗ[ℝ] (TagConf V → ℝ),
        (∀ ψ, nsq (W ψ) = nsq ψ) ∧
        (∀ m n ψ, SuppOn (fun c : TagConf V => TagValid m c ∧ c.2.card = n) ψ ↔
          SuppOn (fun c : TagConf V => TagValid m c ∧ c.2.card = n) (W ψ)) ∧
        ∀ m ψ, SuppOn (TagValid m) ψ →
          |qf (tagMat s G U) (W ψ) -
              ((∑ c, U / 2 * defects c.2 * ψ c ^ 2) + qf (tagV0 s G) ψ -
                4 / U * qf (fockExchange s G) ψ)| ≤
            C / U * (∑ c, (udef c : ℝ) * ψ c ^ 2) + U / 8 * (∑ c, (doublons c.2 : ℝ) * ψ c ^ 2) +
              C * Fintype.card V / U ^ 2 * nsq ψ := by
  refine ⟨1, rotC Δ, one_pos, by unfold rotC; positivity, ?_⟩
  intro V _ _ G _ s U hG hU
  refine ⟨rotE s G U, nsq_rotE s G U, fun m n ψ => ?_, fun m ψ hψ => ?_⟩
  · refine suppOn_rotE s G U _ (fun ε b c h => ?_) ψ
    rw [tagValid_hopMap_iff h, card_electrons_hopMap h]
  · have hφ : SuppOn (TagValid m) (rotE s G U ψ) :=
      (suppOn_rotE s G U _ (fun ε b c h => tagValid_hopMap_iff h) ψ).mp hψ
    have h1 : qf (tagMat s G U) (rotE s G U ψ) = _ :=
      qf_congr_on (fun c' c hc => tagMat_eq s G U c' c hc.2) hφ
    have h2 : qf (tagV0 s G) ψ = bf (Vop s G 0) ψ ψ :=
      qf_congr_on (fun c' c hc => tagV0_eq s G c' c hc.2) hψ
    have h3 : bf (exchM s G) ψ ψ = 4 * qf (fockExchange s G) ψ := by
      rw [← qf_eq_bf, ← qf_mul_mat]
      unfold qf
      exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => by rw [exchM_eq]
    have h4 := rotated_form s hG hU ψ
    have h5 : ∀ c : TagConf V, ((Finset.univ.filter fun z => Dbl z c).card : ℝ) = doublons c.2 := by
      intro c
      unfold doublons Dbl
      congr!
    have h6 : (4 / U * qf (fockExchange s G) ψ : ℝ) = U⁻¹ * (4 * qf (fockExchange s G) ψ) := by
      ring
    rw [h1, h2, h6, ← h3, ← bf_onsite]
    simp only [udef_eq, ← h5]
    exact h4

end HubbardCoexistence.Phys
