-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.OneHoleStability
public import HubbardCoexistence.Phys.PinnedLocal.Register
public import HubbardCoexistence.Phys.ExchangeDensity
public import HubbardCoexistence.Phys.BallTrial.Region
public import HubbardCoexistence.Phys.TorusBox
import Mathlib

/-!
# Extending a one-vacancy state to a larger region (Proposition 6.2 for all cubes)

A one-vacancy state on a region `S` is multiplied by a state of `T \ S` without vacancies and with the largest
exchange sum. The vacancy density and the hopping form do not change, and the exchange deficit changes by at
most the number of bonds between `S` and `T \ S`. On cubes of side of order `R` this is an error of relative
order `1 / R` in the scaled energy, so the lower bound and the stability of the one-hole energy hold on smaller
cubes as soon as they hold on larger ones.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace CubeExtension

open Tensor

/-! ### Product with a state without vacancies -/

section Product

variable {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V] [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
  [DecidableEq V₂] (e : V₁ ⊕ V₂ ≃ V)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The state `ψ` of the first region times the real state `χ` of the second region. -/
def extend (χ : TJConf V₂ → ℝ) (ψ : TJConf V₁ → H) : TJConf V → H := fun η =>
  χ (fun b => η (e (Sum.inr b))) • ψ fun a => η (e (Sum.inl a))

omit [Fintype V] [DecidableEq V] [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] in
@[simp] lemma extend_joinT (χ : TJConf V₂ → ℝ) (ψ : TJConf V₁ → H) (a : TJConf V₁) (b : TJConf V₂) :
    extend e χ ψ (joinT e a b) = χ b • ψ a := by
  simp [extend]

lemma qf_smul_vec {κ : Type*} [Fintype κ] (A : κ → κ → ℝ) (χ : κ → ℝ) (v : H) :
    qf A (fun b => χ b • v) = qf A χ * ‖v‖ ^ 2 := by
  unfold qf
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma sum_sq_eq_nsq {κ : Type*} [Fintype κ] (χ : κ → ℝ) : ∑ b, χ b ^ 2 = nsq χ := by
  simp [nsq]

variable {χ : TJConf V₂ → ℝ} {ψ : TJConf V₁ → H}

omit [Fintype V] [DecidableEq V] [Fintype V₁] [DecidableEq V₁] in
lemma norm_reg_extend (h1 : nsq χ = 1) (a : TJConf V₁) : ‖Pinned.reg e (extend e χ ψ) a‖ ^ 2 = ‖ψ a‖ ^ 2 := by
  rw [Pinned.norm_reg_sq]
  simp_rw [extend_joinT, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_mul, sum_sq_eq_nsq, h1, one_mul]

lemma nsq_extend (h1 : nsq χ = 1) : nsq (extend e χ ψ) = nsq ψ := by
  rw [← Pinned.nsq_reg e]
  exact Finset.sum_congr rfl fun a _ => norm_reg_extend e h1 a

lemma vacProb_extend_inl (h1 : nsq χ = 1) (x : V₁) :
    vacProb (e (Sum.inl x)) (extend e χ ψ) = vacProb x ψ := by
  rw [← Pinned.vacProb_reg e]
  unfold vacProb
  simp_rw [norm_reg_extend e h1]

lemma vacProb_extend_inr (h0 : SuppOn (fun η => (holes η).card = 0) χ) (y : V₂) :
    vacProb (e (Sum.inr y)) (extend e χ ψ) = 0 := by
  unfold vacProb
  rw [Pinned.sum_joinT e]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  rw [joinT_inr]
  split_ifs with hb
  · have hχ : χ b = 0 := h0 b fun hc => by
      have hy : y ∈ holes b := CubeTrial.mem_holes.mpr hb
      rw [Finset.card_eq_zero.mp hc] at hy
      exact absurd hy (Finset.notMem_empty y)
    simp [hχ]
  · rfl

omit [DecidableEq V] [DecidableEq V₁] [DecidableEq V₂] in
lemma suppOn_extend (h0 : SuppOn (fun η => (holes η).card = 0) χ)
    (hψ : SuppOn (fun η => (holes η).card = 1) ψ) :
    SuppOn (fun η => (holes η).card = 1) (extend e χ ψ) := by
  intro η hη
  obtain ⟨a, b, rfl⟩ := exists_joinT e η
  change ¬(holes (joinT e a b)).card = 1 at hη
  rw [holes_joinT, card_joinS] at hη
  rw [extend_joinT]
  by_cases ha : (holes a).card = 1
  · rw [h0 b fun hb => hη (by rw [ha, hb]), zero_smul]
  · rw [hψ a ha, smul_zero]

omit [Fintype V] [DecidableEq V] [DecidableEq V₁] [DecidableEq V₂] in
/-- Vacancy numbers where the product does not vanish. -/
lemma card_of_extend_ne (h0 : SuppOn (fun η => (holes η).card = 0) χ)
    (hψ : SuppOn (fun η => (holes η).card = 1) ψ) {a : TJConf V₁} {b : TJConf V₂}
    (h : extend e χ ψ (joinT e a b) ≠ 0) : (holes a).card = 1 ∧ (holes b).card = 0 := by
  rw [extend_joinT] at h
  exact ⟨by_contra fun ha => h (by rw [hψ a ha, smul_zero]),
    by_contra fun hb => h (by rw [h0 b hb, zero_smul])⟩

/-- The form of a matrix without coupling between the regions. -/
lemma qf_extend (h1 : nsq χ = 1) {A : TJConf V → TJConf V → ℝ} {A₁ : TJConf V₁ → TJConf V₁ → ℝ}
    {A₂ : TJConf V₂ → TJConf V₂ → ℝ}
    (hA : ∀ a' b' a b, extend e χ ψ (joinT e a' b') ≠ 0 → extend e χ ψ (joinT e a b) ≠ 0 →
      A (joinT e a' b') (joinT e a b) = prodMat A₁ A₂ a' b' a b) :
    qf A (extend e χ ψ) = qf A₁ ψ + qf A₂ χ * nsq ψ := by
  rw [Pinned.qf_join_reg e hA, Pinned.qf_reg]
  simp_rw [extend_joinT, qf_smul, qf_smul_vec]
  rw [← Finset.sum_mul, sum_sq_eq_nsq, h1, one_mul, ← Finset.mul_sum]
  rfl

lemma qf_hop_zero {W : Type*} [Fintype W] [DecidableEq W] (s : SignRule W) (G : SimpleGraph W)
    [DecidableRel G.Adj] {χ : TJConf W → ℝ} (h0 : SuppOn (fun η => (holes η).card = 0) χ) :
    qf (tjHopMat s G) χ = 0 := by
  rw [CubeTrial.qf_tjHopMat_eq, neg_eq_zero]
  refine Finset.sum_eq_zero fun η _ => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  split_ifs with hc
  · have : χ η = 0 := h0 η fun hcard => by
      have hx : x ∈ holes η := CubeTrial.mem_holes.mpr hc.2.1
      rw [Finset.card_eq_zero.mp hcard] at hx
      exact absurd hx (Finset.notMem_empty x)
    rw [this, inner_zero_right, mul_zero]
  · rfl

variable {G : SimpleGraph V} [DecidableRel G.Adj] {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
  {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]

/-- The hopping form does not change: a hop across the boundary has expectation zero. -/
lemma qf_hop_extend (h₁ : ∀ x y, G.Adj (e (Sum.inl x)) (e (Sum.inl y)) ↔ G₁.Adj x y)
    (h₂ : ∀ x y, G.Adj (e (Sum.inr x)) (e (Sum.inr y)) ↔ G₂.Adj x y)
    (s : SignRule V) (s₁ : SignRule V₁) (h0 : SuppOn (fun η => (holes η).card = 0) χ) (h1 : nsq χ = 1)
    (hψ : SuppOn (fun η => (holes η).card = 1) ψ) :
    qf (tjHopMat s G) (extend e χ ψ) = qf (tjHopMat s₁ G₁) ψ := by
  have hsign : qf (tjHopMat s G) (extend e χ ψ) =
      qf (tjHopMat (glue e s₁ (stdSign V₂)) G) (extend e χ ψ) :=
    Pinned.qf_congr_supp (suppOn_extend e h0 hψ) fun η' η _ h => Pinned.tjHopMat_one _ _ G η' h
  rw [hsign, qf_extend e h1 (A₁ := tjHopMat s₁ G₁) (A₂ := tjHopMat (stdSign V₂) G₂), qf_hop_zero _ _ h0,
    zero_mul, add_zero]
  intro a' b' a b h' h
  obtain ⟨u1, u2⟩ := card_of_extend_ne e h0 hψ h'
  obtain ⟨v1, v2⟩ := card_of_extend_ne e h0 hψ h
  exact tjHopMat_joinT e h₁ h₂ _ _ (u1.trans v1.symm) (u2.trans v2.symm)

lemma exchange_cut_le (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Prop) [DecidablePred p]
    (φ : TJConf V → H) : qf (exchangeMat (cutGraph G p)) φ ≤ qf (exchangeMat G) φ := by
  rw [Crossover.qf_exchangeMat, Crossover.qf_exchangeMat]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_)
    (by norm_num)
  have := Crossover.sngl_nonneg x y φ
  by_cases h : G.Adj x y <;> by_cases h' : (p x ↔ p y) <;> simp [cutGraph, h, h', this]

/-- The exchange sums of the two regions add up, except for the bonds across. -/
lemma qf_exchange_extend (p : V → Prop) [DecidablePred p] (hp₁ : ∀ a, p (e (Sum.inl a)))
    (hp₂ : ∀ b, ¬p (e (Sum.inr b)))
    (h₁ : ∀ x y, G.Adj (e (Sum.inl x)) (e (Sum.inl y)) ↔ G₁.Adj x y)
    (h₂ : ∀ x y, G.Adj (e (Sum.inr x)) (e (Sum.inr y)) ↔ G₂.Adj x y) (h1 : nsq χ = 1) (hn : nsq ψ = 1) :
    qf (exchangeMat G₁) ψ + qf (exchangeMat G₂) χ ≤ qf (exchangeMat G) (extend e χ ψ) ∧
      qf (exchangeMat G) (extend e χ ψ) ≤
        qf (exchangeMat G₁) ψ + qf (exchangeMat G₂) χ + cutSize G p := by
  have hc₁ : ∀ x y, (cutGraph G p).Adj (e (Sum.inl x)) (e (Sum.inl y)) ↔ G₁.Adj x y := fun x y => by
    simp [cutGraph, hp₁, h₁]
  have hc₂ : ∀ x y, (cutGraph G p).Adj (e (Sum.inr x)) (e (Sum.inr y)) ↔ G₂.Adj x y := fun x y => by
    simp [cutGraph, hp₂, h₂]
  have hc₃ : ∀ x y, ¬(cutGraph G p).Adj (e (Sum.inl x)) (e (Sum.inr y)) := fun x y => by
    simp [cutGraph, hp₁, hp₂]
  have hcut : qf (exchangeMat (cutGraph G p)) (extend e χ ψ) =
      qf (exchangeMat G₁) ψ + qf (exchangeMat G₂) χ := by
    rw [qf_extend e h1 (A₁ := exchangeMat G₁) (A₂ := exchangeMat G₂) fun a' b' a b _ _ =>
      exchangeMat_joinT e hc₁ hc₂ hc₃ a' a b' b, hn, mul_one]
  rw [← hcut]
  refine ⟨exchange_cut_le G p _, ?_⟩
  have h := Pinned.exchange_le_cut G p (extend e χ ψ)
  rwa [nsq_extend e h1, hn, mul_one] at h

end Product

/-! ### Regions of the lattice -/

section Regions

variable {d : ℕ} {S T : Finset (Fin d → ℤ)}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The sites of `S`, seen inside `T`. -/
def innerEquiv (h : S ⊆ T) : {x // x ∈ S} ≃ {x : {x // x ∈ T} // x.1 ∈ S} where
  toFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The region `T` as the union of `S` and the rest. -/
def splitEquiv (h : S ⊆ T) : {x // x ∈ S} ⊕ {x : {x // x ∈ T} // x.1 ∉ S} ≃ {x // x ∈ T} :=
  (Equiv.sumCongr (innerEquiv h) (Equiv.refl _)).trans (Equiv.sumCompl fun x : {x // x ∈ T} => x.1 ∈ S)

lemma splitEquiv_inl (h : S ⊆ T) (x : {x // x ∈ S}) : splitEquiv h (Sum.inl x) = ⟨x.1, h x.2⟩ := rfl

lemma splitEquiv_inr (h : S ⊆ T) (y : {x : {x // x ∈ T} // x.1 ∉ S}) : splitEquiv h (Sum.inr y) = y.1 := rfl

lemma exMax_inner (h : S ⊆ T) :
    exMax (subGraph (regionGraph T) fun x => x.1 ∈ S) = exMax (regionGraph S) :=
  (ExDensity.exMax_congr (innerEquiv h) fun _ _ => Iff.rfl).symm

/-- The bonds between `S` and the rest of `T`, counted in both directions. -/
lemma cutSize_le_latBoundary (S T : Finset (Fin d → ℤ)) :
    (cutSize (regionGraph T) (fun x => x.1 ∈ S) : ℝ) ≤ 2 * latBoundary S := by
  have h3 := ExDensity.cut_half_le T S (· ∈ S) (fun _ _ h => h) (fun _ _ h => h)
  have h4 : (cutSize (regionGraph T) (fun x => x.1 ∈ S) : ℝ) =
      ∑ x : {x // x ∈ T}, ∑ y : {x // x ∈ T},
        (if (regionGraph T).Adj x y ∧ x.1 ∈ S ∧ ¬y.1 ∈ S then (1 : ℝ) else 0) +
      ∑ x : {x // x ∈ T}, ∑ y : {x // x ∈ T},
        (if (regionGraph T).Adj x y ∧ y.1 ∈ S ∧ ¬x.1 ∈ S then (1 : ℝ) else 0) := by
    unfold cutSize
    rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases ha : (regionGraph T).Adj x y <;> by_cases hx : x.1 ∈ S <;> by_cases hy : y.1 ∈ S <;>
      simp [ha, hx, hy]
  have h5 : ∑ x : {x // x ∈ T}, ∑ y : {x // x ∈ T},
        (if (regionGraph T).Adj x y ∧ y.1 ∈ S ∧ ¬x.1 ∈ S then (1 : ℝ) else 0) =
      ∑ x : {x // x ∈ T}, ∑ y : {x // x ∈ T},
        (if (regionGraph T).Adj x y ∧ x.1 ∈ S ∧ ¬y.1 ∈ S then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [(regionGraph T).adj_comm y x]
  rw [h4, h5]
  linarith

/-- Extension of a one-vacancy ensemble from `S` to `T`. -/
theorem exists_extension (h : S ⊆ T) (s : SignRule {x // x ∈ S}) (t : SignRule {x // x ∈ T})
    {ψ : TJConf {x // x ∈ S} → H} (hψ : SuppOn (fun η => (holes η).card = 1) ψ) (hn : nsq ψ = 1) :
    ∃ Ψ : TJConf {x // x ∈ T} → H, SuppOn (fun η => (holes η).card = 1) Ψ ∧ nsq Ψ = 1 ∧
      (∀ x (hx : x ∈ S), vacProb ⟨x, h hx⟩ Ψ = vacProb ⟨x, hx⟩ ψ) ∧
      (∀ x (hx : x ∈ T), x ∉ S → vacProb ⟨x, hx⟩ Ψ = 0) ∧
      qf (tjHopMat t (regionGraph T)) Ψ = qf (tjHopMat s (regionGraph S)) ψ ∧
      |(exMax (regionGraph T) - qf (exchangeMat (regionGraph T)) Ψ) -
          (exMax (regionGraph S) - qf (exchangeMat (regionGraph S)) ψ)| ≤ 2 * latBoundary S := by
  let G₂ := subGraph (regionGraph T) fun x => ¬x.1 ∈ S
  obtain ⟨χ, h0, h1, h2⟩ := ExDensity.exists_exMax G₂
  have a₁ : ∀ x y, (regionGraph T).Adj (splitEquiv h (Sum.inl x)) (splitEquiv h (Sum.inl y)) ↔
      (regionGraph S).Adj x y := fun _ _ => Iff.rfl
  have a₂ : ∀ x y, (regionGraph T).Adj (splitEquiv h (Sum.inr x)) (splitEquiv h (Sum.inr y)) ↔
      G₂.Adj x y := fun _ _ => Iff.rfl
  refine ⟨extend (splitEquiv h) χ ψ, suppOn_extend _ h0 hψ, (nsq_extend _ h1).trans hn,
    fun x hx => vacProb_extend_inl (splitEquiv h) h1 ⟨x, hx⟩,
    fun x hx hxS => vacProb_extend_inr (splitEquiv h) h0 ⟨⟨x, hx⟩, hxS⟩,
    qf_hop_extend _ a₁ a₂ t s h0 h1 hψ, ?_⟩
  obtain ⟨b1, b2⟩ := qf_exchange_extend (splitEquiv h) (fun x : {x // x ∈ T} => x.1 ∈ S)
    (fun x => x.2) (fun y => y.2) a₁ a₂ h1 hn
  have c1 := ExDensity.exMax_sub_add_le (regionGraph T) fun x => x.1 ∈ S
  have c2 := ExDensity.exMax_le_sub_add (regionGraph T) fun x => x.1 ∈ S
  rw [exMax_inner h] at c1 c2
  have hb := cutSize_le_latBoundary S T
  rw [h2] at b1 b2
  change _ + exMax G₂ ≤ _ at c1
  change _ ≤ _ + exMax G₂ + _ at c2
  rw [abs_le]
  constructor <;> linarith

/-- The one-vacancy excess grows by at most the exchange across the boundary when the region grows. -/
theorem openExcess_extend (h : S ⊆ T) (hS : S.Nonempty) {J : ℝ} (hJ : 0 ≤ J) :
    openExcess T J ≤ openExcess S J + J * (2 * latBoundary S) := by
  have hne : ∃ η : TJConf {x // x ∈ S}, (holes η).card = 1 := by
    obtain ⟨o, ho⟩ := hS
    refine ⟨fun x => if x = ⟨o, ho⟩ then none else some 0, Finset.card_eq_one.mpr ⟨⟨o, ho⟩, ?_⟩⟩
    ext x
    simp [holes]
  obtain ⟨ψ, h1, h2, h3⟩ := exists_minimizer (tjMat (stdSign {x // x ∈ S}) (regionGraph S) J) hne
  obtain ⟨Ψ, g1, g2, -, -, g3, g4⟩ := exists_extension h (stdSign _) (stdSign _) h1 h2
  have k1 := DropletKinetic.excess_le (stdSign _) (regionGraph T) hJ g1 g2
  have k2 := DropletKinetic.le_excess (stdSign _) (regionGraph S) J ψ
  have k3 : qf (tjMat (stdSign _) (regionGraph S) J) ψ = eTJ (regionGraph S) J 1 := h3
  rw [k3] at k2
  rw [g3] at k1
  have k4 := mul_le_mul_of_nonneg_left (abs_le.mp g4).2 hJ
  rw [mul_sub] at k4
  unfold openExcess
  linarith

end Regions

/-! ### Cubes -/

section Cubes

variable {d : ℕ}

/-- The boundary of a cube of side `m`. -/
lemma latBoundary_cube_le (hd : 1 ≤ d) (c : Fin d → ℤ) {m : ℕ} (hm : 1 ≤ m) :
    (latBoundary (latBox c fun _ => m) : ℝ) ≤ 2 * d * (m : ℝ) ^ (d - 1) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := ExDensity.latBoundary_box_le c (ℓ := fun _ : Fin d => m) (l := m) fun _ => le_rfl
  have h2 : ((latBox c fun _ : Fin d => m).card : ℝ) = (m : ℝ) ^ d := by
    rw [ExDensity.card_latBox]; simp
  rw [h2] at h1
  have h3 : (m : ℝ) ^ d = m * (m : ℝ) ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [h3] at h1
  refine le_of_mul_le_mul_left ?_ hm0
  linarith

/-- The scaled boundary of a cube of side at most `A R` is of order `1 / R`. -/
lemma boundary_scaled (hd : 1 ≤ d) (c : Fin d → ℤ) {m : ℕ} (hm : 1 ≤ m) {A R : ℝ} (hR : 0 < R)
    (hmA : (m : ℝ) ≤ A * R) :
    2 * (latBoundary (latBox c fun _ => m) : ℝ) / R ^ d ≤ 4 * d * A ^ (d - 1) / R := by
  have h1 := latBoundary_cube_le hd c hm
  have h2 : (m : ℝ) ^ (d - 1) ≤ A ^ (d - 1) * R ^ (d - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg m) hmA _
  have h3 : R ^ d = R ^ (d - 1) * R := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have h4 : 2 * (latBoundary (latBox c fun _ => m) : ℝ) ≤ 4 * d * A ^ (d - 1) * R ^ (d - 1) := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * d)
    linarith
  rw [div_le_div_iff₀ (by positivity) hR, h3]
  nlinarith [mul_le_mul_of_nonneg_right h4 hR.le]

lemma latBox_mono (c : Fin d → ℤ) {m m' : ℕ} (h : m ≤ m') :
    (latBox c fun _ => m) ⊆ latBox c fun _ => m' := by
  intro x hx
  rw [ExDensity.mem_latBox] at hx ⊢
  exact fun j => ⟨(hx j).1, (hx j).2.trans_le (by have : (m : ℤ) ≤ m' := by exact_mod_cast h
                                                  linarith)⟩

lemma ctrCube_mono {k k' : ℕ} (h : k ≤ k') : ctrCube d k ⊆ ctrCube d k' := by
  intro x hx
  unfold ctrCube at hx ⊢
  rw [ExDensity.mem_latBox] at hx ⊢
  intro j
  have h1 := hx j
  push_cast at h1 ⊢
  have h2 : (k : ℤ) ≤ k' := by exact_mod_cast h
  constructor <;> linarith [h1.1, h1.2]

end Cubes

end CubeExtension

open CubeExtension

/-- The lower bound for the one-vacancy energy on cubes with side between `M₀ R` and `M R`. -/
theorem one_hole_box_small (d : ℕ) (hd : 2 ≤ d) (hFK : FaberKrahn d) (M₀ : ℝ) (hM₀ : 0 < M₀) (M : ℕ)
    (η : ℝ) (hη : 0 < η) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (R : ℝ) (m : ℕ), R₀ ≤ R → M₀ * R ≤ m → (m : ℝ) ≤ M * R →
      oneHoleConst d - η ≤ R ^ 2 * openExcess (latBox (0 : Fin d → ℤ) fun _ => m) (R ^ (d + 2))⁻¹ := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨R₁, hR₁, hbox⟩ := one_hole_box d hd hFK (max M 2) (η / 2) (half_pos hη)
  refine ⟨max 1 (max R₁ (8 * d / η)), lt_max_of_lt_left one_pos, fun R m hR hm hmM => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR2 : R₁ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hR3 : 8 * d / η ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hR0 : 0 < R := by linarith
  have hM : (M : ℝ) ≤ (max M 2 : ℕ) := by exact_mod_cast le_max_left M 2
  have h2 : (2 : ℝ) ≤ (max M 2 : ℕ) := by exact_mod_cast le_max_right M 2
  rcases le_or_gt R m with hRm | hmR
  · have h1 := hbox R m hR2 hRm (hmM.trans (mul_le_mul_of_nonneg_right hM hR0.le))
    change oneHoleConst d - η / 2 ≤ _ at h1
    linarith
  · have hm1 : 1 ≤ m := by
      have : (0 : ℝ) < m := (mul_pos hM₀ hR0).trans_le hm
      exact_mod_cast this
    have hle : m ≤ ⌈R⌉₊ := by exact_mod_cast hmR.le.trans (Nat.le_ceil R)
    have hceil : ((⌈R⌉₊ : ℕ) : ℝ) ≤ (max M 2 : ℕ) * R := by
      have h3 := (Nat.ceil_lt_add_one hR0.le).le
      have h4 := mul_le_mul_of_nonneg_right h2 hR0.le
      linarith
    have h1 := hbox R ⌈R⌉₊ hR2 (Nat.le_ceil R) hceil
    change oneHoleConst d - η / 2 ≤ _ at h1
    have hne : (latBox (0 : Fin d → ℤ) fun _ => m).Nonempty :=
      ⟨0, ExDensity.mem_latBox.mpr fun j => ⟨le_rfl, by simpa using Nat.lt_of_succ_le hm1⟩⟩
    have h5 := openExcess_extend (latBox_mono (0 : Fin d → ℤ) hle) hne
      (J := (R ^ (d + 2))⁻¹) (by positivity)
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg R)
    rw [mul_add, OneHoleStability.exCost_eq hR0] at h6
    have h7 := boundary_scaled hd1 (0 : Fin d → ℤ) hm1 (A := 1) hR0 (by linarith)
    rw [one_pow, mul_one] at h7
    have h8 : 4 * (d : ℝ) / R ≤ η / 2 := by
      rw [div_le_iff₀ hη] at hR3
      rw [div_le_iff₀ hR0]
      linarith
    linarith

/-- Stability of the one-vacancy energy on every cube of side at most of order `R`. No distance between the
optimal ball and the boundary of the scaled cube is needed. -/
theorem one_hole_stability_any (d : ℕ) (hd : 2 ≤ d) (hFK : FaberKrahn d) (r : ℝ) (hr : 0 < r)
    (hopt : dropletEnergy d r = oneHoleConst d) (φ : Space d → ℝ) (hφ : IsGroundMode r φ) (M : ℕ)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧
      ∀ (n k : ℕ) (R : ℝ) (s : SignRule {x // x ∈ ctrCube d k})
        (ψ : TJConf {x // x ∈ ctrCube d k} → EuclideanSpace ℝ (Fin n)),
        R₀ ≤ R → (k : ℝ) ≤ M * R → IsDropletState R r δ ψ →
        R ^ 2 * (qf (tjMat s (regionGraph (ctrCube d k)) (R ^ (d + 2))⁻¹) ψ -
            eTJ (regionGraph (ctrCube d k)) (R ^ (d + 2))⁻¹ 0 + 2 * d) ≤ oneHoleConst d + δ →
        ∑ x ∈ ctrCube d k, |cubeProb ψ x -
            φ (WithLp.toLp 2 fun j => (x j : ℝ) / R) ^ 2 / R ^ d| ≤ η ∧
          |R ^ 2 * (qf (tjHopMat s (regionGraph (ctrCube d k))) ψ + 2 * d) -
              dirichletEig 1 (Metric.ball (0 : Space d) r)| ≤ η ∧
          |(exMax (regionGraph (ctrCube d k)) - qf (exchangeMat (regionGraph (ctrCube d k))) ψ) / R ^ d -
              exchangeDensity d * (volume (Metric.ball (0 : Space d) r)).toReal| ≤ η := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨δ, R₁, hδ, hR₁, hstab⟩ :=
    one_hole_stability d hd hFK r hr hopt φ hφ (max M ⌈r + 2⌉₊) (η / 2) (half_pos hη)
  -- the scaled number of bonds across the boundary is at most `K / R`
  set K : ℝ := 4 * d * (2 * M + 1) ^ (d - 1) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨δ / 2, max (max 1 R₁) (K / min (δ / 2) (η / 2)), half_pos hδ,
    lt_max_of_lt_left (lt_max_of_lt_left one_pos), fun n k R s ψ hR hkM hψ hen => ?_⟩
  have hR1 : 1 ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hR2 : R₁ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hR0 : 0 < R := by linarith
  have hKR : K / R ≤ min (δ / 2) (η / 2) := by
    have hpos : 0 < min (δ / 2) (η / 2) := lt_min (half_pos hδ) (half_pos hη)
    have h1 := (le_max_right _ _).trans hR
    rw [div_le_iff₀ hpos] at h1
    rw [div_le_iff₀ hR0]
    linarith
  have hKδ := hKR.trans (min_le_left _ _)
  have hKη := hKR.trans (min_le_right _ _)
  obtain ⟨hsupp, hnorm, hvac⟩ := hψ
  -- the larger cube
  set k' : ℕ := max k ⌈(r + 1) * R⌉₊ with hk'
  have hkk' : k ≤ k' := le_max_left _ _
  have hk'1 : (r + 1) * R ≤ k' :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right k ⌈(r + 1) * R⌉₊)
  have hk'2 : (k' : ℝ) ≤ (max M ⌈r + 2⌉₊ : ℕ) * R := by
    rw [hk', Nat.cast_max, Nat.cast_max]
    refine max_le (hkM.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR0.le)) ?_
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (r + 1) * R)).le
    have h2 : (r + 1) * R + 1 ≤ (r + 2) * R := by linarith
    exact (h1.trans h2).trans
      (mul_le_mul_of_nonneg_right ((Nat.le_ceil (r + 2)).trans (le_max_right _ _)) hR0.le)
  have hsub : ctrCube d k ⊆ ctrCube d k' := ctrCube_mono hkk'
  obtain ⟨Ψ, g1, g2, g3, g4, g5, g6⟩ := exists_extension hsub s (stdSign _) hsupp hnorm
  -- the error of the exchange deficit
  have hbd : 2 * (latBoundary (ctrCube d k) : ℝ) / R ^ d ≤ K / R := by
    refine boundary_scaled hd1 _ (by omega) hR0 ?_
    push_cast
    linarith
  have hprob : ∀ x ∈ ctrCube d k, cubeProb Ψ x = cubeProb ψ x := fun x hx => by
    unfold cubeProb
    rw [dite_eq_left hx, dite_eq_left (hsub hx), g3 x hx]
  have hprob0 : ∀ x ∈ ctrCube d k', x ∉ ctrCube d k → cubeProb Ψ x = 0 := fun x hx hxk => by
    unfold cubeProb
    rw [dite_eq_left hx, g4 x hx hxk]
  have hstate : IsDropletState R r δ Ψ := by
    refine ⟨g1, g2, le_trans (le_of_eq ?_) (hvac.trans (by linarith))⟩
    rw [← Finset.sum_subset (Finset.sdiff_subset_sdiff hsub (Finset.Subset.refl _)) fun x hx hx' => ?_]
    · exact Finset.sum_congr rfl fun x hx => hprob x (Finset.mem_sdiff.mp hx).1
    · rw [Finset.mem_sdiff] at hx hx'
      exact hprob0 x hx.1 fun h => hx' ⟨h, hx.2⟩
  set Y := exMax (regionGraph (ctrCube d k)) - qf (exchangeMat (regionGraph (ctrCube d k))) ψ with hY
  set Y' := exMax (regionGraph (ctrCube d k')) - qf (exchangeMat (regionGraph (ctrCube d k'))) Ψ with hY'
  have hYY : |Y' / R ^ d - Y / R ^ d| ≤ K / R := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < R ^ d)]
    exact (div_le_div_of_nonneg_right g6 (by positivity)).trans hbd
  obtain ⟨y1, y2⟩ := abs_le.mp hYY
  -- the energy of the extension
  have hJ : 0 ≤ (R ^ (d + 2))⁻¹ := by positivity
  have hen' : R ^ 2 * (qf (tjMat (stdSign _) (regionGraph (ctrCube d k')) (R ^ (d + 2))⁻¹) Ψ -
      eTJ (regionGraph (ctrCube d k')) (R ^ (d + 2))⁻¹ 0 + 2 * d) ≤ oneHoleConst d + δ := by
    have k1 := BallTrial.neg_exMax_le (regionGraph (ctrCube d k')) hJ
    have k2 : qf (tjMat (stdSign _) (regionGraph (ctrCube d k')) (R ^ (d + 2))⁻¹) Ψ -
        eTJ (regionGraph (ctrCube d k')) (R ^ (d + 2))⁻¹ 0 + 2 * d ≤
        qf (tjHopMat s (regionGraph (ctrCube d k))) ψ + 2 * d + (R ^ (d + 2))⁻¹ * Y' := by
      rw [DropletKinetic.qf_tjMat, g5, hY']
      linarith
    have k3 := mul_le_mul_of_nonneg_left k2 (sq_nonneg R)
    rw [mul_add (R ^ 2) _ ((R ^ (d + 2))⁻¹ * Y'), OneHoleStability.exCost_eq hR0] at k3
    have k4 := (OneHoleStability.cost_le hR0 s ψ).trans hen
    unfold OneHoleStability.kinCost OneHoleStability.exCost at k4
    linarith
  obtain ⟨r1, r2, r3⟩ := hstab n k' R (stdSign _) Ψ hR2 hk'1 hk'2 hstate hen'
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ (r1.trans (by linarith))
    refine le_trans (le_of_eq ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => abs_nonneg _)
    exact Finset.sum_congr rfl fun x hx => by rw [hprob x hx]
  · rw [g5] at r2
    linarith
  · obtain ⟨z1, z2⟩ := abs_le.mp r3
    rw [abs_le]
    constructor <;> linarith

end HubbardCoexistence.Phys
