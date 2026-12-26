-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Droplet
public import HubbardCoexistence.Phys.Tensor
public import HubbardCoexistence.Phys.Tensor.JoinTJ
public import HubbardCoexistence.Phys.Crossover.Singlet
public import HubbardCoexistence.Phys.CubeTrial.Polarized
import Mathlib

/-! # Cutting a region with its vacancy out of the lattice

The configuration of the exterior is kept as a register: a state of the whole lattice becomes a state of
the region with values in a larger space. -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Pinned

open scoped BigOperators InnerProductSpace
open Tensor

/-! ### One vacancy has no sign -/

section Sign

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma tjHopMat_one (s t : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] (η' : TJConf V)
    {η : TJConf V} (h : (holes η).card = 1) : tjHopMat s G η' η = tjHopMat t G η' η := by
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h
  unfold tjHopMat
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hc : G.Adj x y ∧ η x = none ∧ η y ≠ none ∧ η' = swapAt x y η
  · rw [ite_eq_left hc, ite_eq_left hc]
    have hx : x ∈ holes η := by simp [holes, hc.2.1]
    have he : (holes η).erase x = ∅ := by
      rw [hz, Finset.mem_singleton] at hx
      rw [hz, hx]; simp
    simp [holeSign, he]
  · rw [ite_eq_right hc, ite_eq_right hc]

lemma qf_congr_supp {κ : Type*} [Fintype κ] {A B : κ → κ → ℝ} {P : κ → Prop} {ψ : κ → H}
    (hψ : SuppOn P ψ) (h : ∀ s t, P s → P t → A s t = B s t) : qf A ψ = qf B ψ := by
  unfold qf
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  by_cases hs : P s
  · by_cases ht : P t
    · rw [h s t hs ht]
    · simp [hψ t ht]
  · simp [hψ s hs]

lemma qf_tjMat_sign (s t : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ)
    {χ : TJConf V → H} (hχ : SuppOn (fun η => (holes η).card = 1) χ) :
    qf (tjMat s G J) χ = qf (tjMat t G J) χ :=
  qf_congr_supp hχ fun η' η _ h => by unfold tjMat; rw [tjHopMat_one s t G η' h]

lemma qf_tjMat_split (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ)
    (χ : TJConf V → H) :
    qf (tjMat s G J) χ = qf (tjHopMat s G) χ - J * qf (exchangeMat G) χ := by
  rw [← qf_mul_mat, ← qf_sub_mat]; rfl

end Sign

/-! ### The register -/

/-- The state of the first region, with the configuration of the second region as a register. -/
def reg {V V₁ V₂ H : Type*} (e : V₁ ⊕ V₂ ≃ V) (χ : TJConf V → H) :
    TJConf V₁ → PiLp 2 (fun _ : TJConf V₂ => H) := fun η₁ =>
  WithLp.toLp 2 fun η₂ => χ (joinT e η₁ η₂)

section Register

variable {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V] [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
  [DecidableEq V₂] (e : V₁ ⊕ V₂ ≃ V)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma sum_joinT (F : TJConf V → ℝ) : ∑ η, F η = ∑ η₁, ∑ η₂, F (joinT e η₁ η₂) := by
  refine sum_join (fun _ _ _ _ h => (joinT_inj e).mp h) fun s hs => ?_
  obtain ⟨a, b, h⟩ := exists_joinT e s
  exact absurd h (hs a b)

omit [Fintype V] [DecidableEq V] [Fintype V₁] [DecidableEq V₁] in
lemma inner_reg (χ : TJConf V → H) (a b : TJConf V₁) :
    ⟪reg e χ a, reg e χ b⟫_ℝ = ∑ c, ⟪χ (joinT e a c), χ (joinT e b c)⟫_ℝ := by
  rw [PiLp.inner_apply]; rfl

omit [Fintype V] [DecidableEq V] [Fintype V₁] [DecidableEq V₁] [InnerProductSpace ℝ H] in
lemma norm_reg_sq (χ : TJConf V → H) (a : TJConf V₁) :
    ‖reg e χ a‖ ^ 2 = ∑ c, ‖χ (joinT e a c)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; rfl

omit [Fintype V] [DecidableEq V] [Fintype V₁] [DecidableEq V₁] [InnerProductSpace ℝ H] in
lemma norm_reg_sub_sq (χ : TJConf V → H) (a b : TJConf V₁) :
    ‖reg e χ a - reg e χ b‖ ^ 2 = ∑ c, ‖χ (joinT e a c) - χ (joinT e b c)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; rfl

omit [InnerProductSpace ℝ H] in
lemma nsq_reg (χ : TJConf V → H) : nsq (reg e χ) = nsq χ := by
  unfold nsq
  rw [sum_joinT e]
  exact Finset.sum_congr rfl fun a _ => norm_reg_sq e χ a

omit [InnerProductSpace ℝ H] in
lemma vacProb_reg (χ : TJConf V → H) (x : V₁) :
    vacProb x (reg e χ) = vacProb (e (Sum.inl x)) χ := by
  unfold vacProb
  rw [sum_joinT e]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [joinT_inl]
  split_ifs
  · exact norm_reg_sq e χ a
  · simp

omit [InnerProductSpace ℝ H] in
lemma singletIn_reg (χ : TJConf V → H) (x y : V₁) :
    singletIn x y (fun _ => True) (reg e χ) =
      singletIn (e (Sum.inl x)) (e (Sum.inl y)) (fun _ => True) χ := by
  unfold singletIn
  rw [sum_joinT e]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [joinT_inl, Tensor.swapAt_left]
  split_ifs
  · rw [norm_reg_sub_sq, Finset.sum_div]
  · simp

omit [Fintype V] [DecidableEq V] in
lemma qf_reg (A : TJConf V₁ → TJConf V₁ → ℝ) (χ : TJConf V → H) :
    qf A (reg e χ) = ∑ c, qf A fun a => χ (joinT e a c) := by
  unfold qf
  simp_rw [inner_reg, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- A matrix without coupling between the regions. -/
lemma qf_join_reg {χ : TJConf V → H} {A : TJConf V → TJConf V → ℝ} {A₁ : TJConf V₁ → TJConf V₁ → ℝ}
    {A₂ : TJConf V₂ → TJConf V₂ → ℝ}
    (hA : ∀ a' b' a b, χ (joinT e a' b') ≠ 0 → χ (joinT e a b) ≠ 0 →
      A (joinT e a' b') (joinT e a b) = prodMat A₁ A₂ a' b' a b) :
    qf A χ = qf A₁ (reg e χ) + ∑ a, qf A₂ (fun b => χ (joinT e a b)) := by
  have h1 : qf A χ = ∑ a', ∑ b', ∑ a, ∑ b,
      prodMat A₁ A₂ a' b' a b * ⟪χ (joinT e a' b'), χ (joinT e a b)⟫_ℝ := by
    unfold qf
    rw [sum_joinT e]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [sum_joinT e]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h' : χ (joinT e a' b') = 0
    · simp [h']
    by_cases h : χ (joinT e a b) = 0
    · simp [h]
    rw [hA a' b' a b h' h]
  rw [h1, qf_reg]
  unfold prodMat qf
  simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  congr 1
  · simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Cutting the exchange bonds between `p` and its complement. -/
lemma exchange_le_cut (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Prop) [DecidablePred p]
    (χ : TJConf V → H) :
    qf (exchangeMat G) χ ≤ qf (exchangeMat (cutGraph G p)) χ + cutSize G p * nsq χ := by
  rw [Crossover.qf_exchangeMat, Crossover.qf_exchangeMat]
  have h1 : ∑ x, ∑ y, (if G.Adj x y then Crossover.sngl x y χ else 0) ≤
      ∑ x, ∑ y, (if (cutGraph G p).Adj x y then Crossover.sngl x y χ else 0) +
        cutSize G p * nsq χ := by
    have h2 : (cutSize G p : ℝ) * nsq χ = ∑ x : V, ∑ y : V,
        if G.Adj x y ∧ ¬(p x ↔ p y) then nsq χ else 0 := by
      unfold cutSize
      rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have := Crossover.sngl_le_nsq x y χ
    by_cases h : G.Adj x y <;> by_cases h' : (p x ↔ p y) <;> simp [cutGraph, h, h', this]
  have h3 : 0 ≤ (cutSize G p : ℝ) * nsq χ := mul_nonneg (Nat.cast_nonneg _) (nsq_nonneg _)
  linarith

omit [DecidableEq V] [DecidableEq V₁] [DecidableEq V₂] [InnerProductSpace ℝ H] in
/-- A vacancy confined to `p` sits in the first region. -/
lemma card_of_ne_zero (p : V → Prop) (hp₂ : ∀ b, ¬p (e (Sum.inr b))) (I : V → Prop)
    (hI : ∀ x, I x → p x) {χ : TJConf V → H}
    (hχ : SuppOn (fun η => (holes η).card = 1 ∧ ∀ x ∈ holes η, I x) χ) {a : TJConf V₁} {b : TJConf V₂}
    (h : χ (joinT e a b) ≠ 0) : (holes a).card = 1 ∧ (holes b).card = 0 := by
  have hP : (holes (joinT e a b)).card = 1 ∧ ∀ x ∈ holes (joinT e a b), I x :=
    by_contra fun hn => h (hχ _ hn)
  have hb : holes b = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun y hy => hp₂ y (hI _ (hP.2 _ ?_))
    rw [holes_joinT]
    exact (inr_mem_joinS e).mpr hy
  have hc := hP.1
  rw [holes_joinT, card_joinS, hb, Finset.card_empty, add_zero] at hc
  exact ⟨hc, by rw [hb, Finset.card_empty]⟩

omit [DecidableEq V] [DecidableEq V₁] [InnerProductSpace ℝ H] in
lemma suppOn_reg (p : V → Prop) (hp₂ : ∀ b, ¬p (e (Sum.inr b))) (I : V → Prop)
    (hI : ∀ x, I x → p x) {χ : TJConf V → H}
    (hχ : SuppOn (fun η => (holes η).card = 1 ∧ ∀ x ∈ holes η, I x) χ) :
    SuppOn (fun η => (holes η).card = 1) (reg e χ) := fun a ha => by
  have h0 : ∀ b, χ (joinT e a b) = 0 := fun b =>
    by_contra fun h => ha (card_of_ne_zero e p hp₂ I hI hχ h).1
  have h1 := norm_reg_sq e χ a
  simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at h1
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
  {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]

/-- The energy of the region with the exterior as a register. The vacancy stays away from the cut. -/
theorem cut_energy {J : ℝ} (hJ : 0 ≤ J) (p : V → Prop) [DecidablePred p]
    (hp₁ : ∀ a, p (e (Sum.inl a))) (hp₂ : ∀ b, ¬p (e (Sum.inr b)))
    (h₁ : ∀ x y, G.Adj (e (Sum.inl x)) (e (Sum.inl y)) ↔ G₁.Adj x y)
    (h₂ : ∀ x y, G.Adj (e (Sum.inr x)) (e (Sum.inr y)) ↔ G₂.Adj x y)
    (I : V → Prop) (hI : ∀ x, I x → p x) (hsep : ∀ x y, I x → G.Adj x y → p y)
    (s : SignRule V) (s₁ : SignRule V₁) {χ : TJConf V → H}
    (hχ : SuppOn (fun η => (holes η).card = 1 ∧ ∀ x ∈ holes η, I x) χ) :
    qf (tjMat s₁ G₁ J) (reg e χ) + eTJ G₂ J 0 * nsq χ ≤
      qf (tjMat s G J) χ + J * cutSize G p * nsq χ := by
  have hχ1 : SuppOn (fun η => (holes η).card = 1) χ := fun η hη => hχ η fun h => hη h.1
  let t : SignRule V := glue e s₁ (stdSign V₂)
  rw [qf_tjMat_sign s t G J hχ1]
  -- no hop crosses the cut
  have hhop : qf (tjHopMat t G) χ = qf (tjHopMat t (cutGraph G p)) χ := by
    refine qf_congr_supp hχ fun η' η _ h => ?_
    unfold tjHopMat
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => if_congr ?_ rfl rfl
    refine ⟨fun ⟨hxy, hx, h'⟩ => ⟨⟨hxy, ?_⟩, hx, h'⟩, fun ⟨hxy, h⟩ => ⟨hxy.1, h⟩⟩
    have hxI := h.2 x (by simp [holes, hx])
    exact iff_of_true (hI x hxI) (hsep x y hxI hxy)
  have hcut : qf (tjMat t (cutGraph G p) J) χ ≤ qf (tjMat t G J) χ + J * cutSize G p * nsq χ := by
    rw [qf_tjMat_split, qf_tjMat_split, hhop]
    have := mul_le_mul_of_nonneg_left (exchange_le_cut G p χ) hJ
    linarith
  refine le_trans ?_ hcut
  -- the vacancy sits in the first region
  have hloc := fun a b => card_of_ne_zero e p hp₂ I hI hχ (a := a) (b := b)
  have hc₁ : ∀ x y, (cutGraph G p).Adj (e (Sum.inl x)) (e (Sum.inl y)) ↔ G₁.Adj x y := fun x y => by
    simp [cutGraph, hp₁, h₁]
  have hc₂ : ∀ x y, (cutGraph G p).Adj (e (Sum.inr x)) (e (Sum.inr y)) ↔ G₂.Adj x y := fun x y => by
    simp [cutGraph, hp₂, h₂]
  have hc₃ : ∀ x y, ¬(cutGraph G p).Adj (e (Sum.inl x)) (e (Sum.inr y)) := fun x y => by
    simp [cutGraph, hp₁, hp₂]
  have hsplit := qf_join_reg e (χ := χ) (A := tjMat t (cutGraph G p) J) (A₁ := tjMat s₁ G₁ J)
    (A₂ := tjMat (stdSign V₂) G₂ J) (by
      intro a' b' a b h' h
      obtain ⟨u1, u2⟩ := hloc a' b' h'
      obtain ⟨v1, v2⟩ := hloc a b h
      unfold tjMat
      rw [tjHopMat_joinT e hc₁ hc₂ _ _ (u1.trans v1.symm) (u2.trans v2.symm),
        exchangeMat_joinT e hc₁ hc₂ hc₃]
      unfold prodMat
      split_ifs <;> ring)
  rw [hsplit]
  have hext : eTJ G₂ J 0 * nsq χ ≤
      ∑ a, qf (tjMat (stdSign V₂) G₂ J) (fun b => χ (joinT e a b)) := by
    unfold nsq
    rw [sum_joinT e, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    exact bot_mul_nsq_le (tjMat (stdSign V₂) G₂ J) (fun η => (holes η).card = 0) fun b hb =>
      by_contra fun h => hb (hloc a b h).2
  linarith

end Register

/-! ### Values in a standard Euclidean space -/

section Model

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H']

lemma qf_isometry {κ : Type*} [Fintype κ] (T : H ≃ₗᵢ[ℝ] H') (A : κ → κ → ℝ) (u : κ → H) :
    qf A (fun s => T (u s)) = qf A u := by
  unfold qf; simp only [T.inner_map_map]

lemma nsq_isometry {κ : Type*} [Fintype κ] (T : H ≃ₗᵢ[ℝ] H') (u : κ → H) :
    nsq (fun s => T (u s)) = nsq u := by
  unfold nsq; simp only [T.norm_map]

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma vacProb_isometry (T : H ≃ₗᵢ[ℝ] H') (x : V) (u : TJConf V → H) :
    vacProb x (fun s => T (u s)) = vacProb x u := by
  unfold vacProb; simp only [T.norm_map]

lemma singletIn_isometry (T : H ≃ₗᵢ[ℝ] H') (x y : V) (u : TJConf V → H) :
    singletIn x y (fun _ => True) (fun s => T (u s)) = singletIn x y (fun _ => True) u := by
  unfold singletIn; simp only [← map_sub, T.norm_map]

end Model

end HubbardCoexistence.Phys.Pinned
