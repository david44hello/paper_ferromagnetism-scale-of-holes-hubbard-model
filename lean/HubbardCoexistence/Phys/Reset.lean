-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Gauge
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One-site resets: Lemma 4.2 and the cut estimate (4.6) -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph with all bonds between `p` and its complement removed. -/
def cutGraph (G : SimpleGraph V) (p : V → Prop) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (p x ↔ p y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Prop) [DecidablePred p] :
    DecidableRel (cutGraph G p).Adj := fun x y => by unfold cutGraph; infer_instance

/-- Number of ordered bonds between `p` and its complement. -/
def cutSize (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Prop) [DecidablePred p] : ℕ :=
  (Finset.univ.filter fun q : V × V => G.Adj q.1 q.2 ∧ ¬(p q.1 ↔ p q.2)).card

namespace Reset

/-! ### Hops as partial maps of tagged configurations -/

/-- The hop of spin `σ` from `y` to `x` is allowed on `c`. -/
def HopOk (x y : V) (σ : Fin 2) (c : TagConf V) : Prop :=
  (y, σ) ∈ c.2 ∧ (x, σ) ∉ c.2 ∧ (x ∈ c.1 → (y, 1 - σ) ∉ c.2)

instance (x y : V) (σ : Fin 2) (c : TagConf V) : Decidable (HopOk x y σ c) := by
  unfold HopOk; infer_instance

/-- Result of the hop of spin `σ` from `y` to `x`. -/
def mv (x y : V) (σ : Fin 2) (c : TagConf V) : TagConf V :=
  (if x ∈ c.1 then insert y (c.1.erase x) else c.1, hopTo (x, σ) (y, σ) c.2)

/-- Every mark sits on an empty site. -/
def MarksEmpty (c : TagConf V) : Prop := ∀ x ∈ c.1, ∀ σ : Fin 2, (x, σ) ∉ c.2

/-- Contribution of one configuration to the expectation of one directed hop. -/
def hopTerm (s : SignRule (V × Fin 2)) (x y : V) (σ : Fin 2) (Φ : TagConf V → ℝ) (c : TagConf V) : ℝ :=
  if HopOk x y σ c then hopAmp s (x, σ) (y, σ) c.2 * (Φ (mv x y σ c) * Φ c) else 0

omit [Fintype V] in
lemma tagMove_iff (x y : V) (σ : Fin 2) (c' c : TagConf V) :
    ((y, σ) ∈ c.2 ∧ (x, σ) ∉ c.2 ∧ c'.2 = hopTo (x, σ) (y, σ) c.2 ∧ TagMove x y σ c'.1 c.1 c.2) ↔
      (HopOk x y σ c ∧ c' = mv x y σ c) := by
  obtain ⟨Y', S'⟩ := c'
  obtain ⟨Y, S⟩ := c
  by_cases hx : x ∈ Y <;> simp [HopOk, mv, TagMove, hx, Prod.ext_iff] <;> tauto

lemma qf_tagMat (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    (Φ : TagConf V → ℝ) :
    qf (tagMat s G U) Φ = ∑ c, U / 2 * defects c.2 * Φ c ^ 2 -
      ∑ x, ∑ y, ∑ σ, if G.Adj x y then ∑ c, hopTerm s x y σ Φ c else 0 := by
  unfold tagMat
  rw [qf_sub_mat]
  congr 1
  · unfold qf
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single c]
    · simp [sq]
    · intro b _ hb; simp [hb.symm]
    · simp
  · unfold qf
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
    have hstep : ∀ c : TagConf V, ∀ x y : V, ∀ σ : Fin 2,
        (∑ c' : TagConf V, (if G.Adj x y ∧ (y, σ) ∈ c.2 ∧ (x, σ) ∉ c.2 ∧
            c'.2 = hopTo (x, σ) (y, σ) c.2 ∧ TagMove x y σ c'.1 c.1 c.2
          then hopAmp s (x, σ) (y, σ) c.2 else 0) * ⟪Φ c', Φ c⟫_ℝ) =
        if G.Adj x y then hopTerm s x y σ Φ c else 0 := by
      intro c x y σ
      simp only [tagMove_iff]
      by_cases hG : G.Adj x y
      · by_cases hc : HopOk x y σ c
        · simp [hG, hc, hopTerm, mul_comm]
        · simp [hG, hc, hopTerm]
      · simp [hG]
    calc _ = ∑ c : TagConf V, ∑ x, ∑ y, ∑ σ, if G.Adj x y then hopTerm s x y σ Φ c else 0 := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ => hstep c x y σ
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          by_cases hG : G.Adj x y <;> simp [hG]

/-! ### Injectivity of a hop and the resulting form bound -/

omit [Fintype V] in
lemma mv_mv {x y : V} (hxy : x ≠ y) {σ : Fin 2} {c : TagConf V} (hc : MarksEmpty c)
    (h : HopOk x y σ c) : mv y x σ (mv x y σ c) = c := by
  obtain ⟨Y, S⟩ := c
  obtain ⟨h1, h2, h3⟩ := h
  have hy : y ∉ Y := fun hy => hc y hy σ h1
  simp only at h1 h2 h3
  refine Prod.ext ?_ ?_
  · by_cases hx : x ∈ Y
    · ext z
      simp only [mv, hx, ite_true, Finset.mem_insert, Finset.mem_erase, true_or]
      by_cases hz : z = x
      · simp [hz, hx]
      · by_cases hz' : z = y <;> simp [hz, hz', hy, hxy.symm]
    · simp [mv, hx, hy]
  · ext p
    simp only [mv, hopTo, Finset.mem_insert, Finset.mem_erase]
    by_cases hp : p = (y, σ)
    · simp [hp, h1]
    · by_cases hp' : p = (x, σ)
      · simp [hp', h2, hxy]
      · simp [hp, hp']

/-- Pointwise bounds on the allowed hops add up, because a hop is injective. -/
lemma abs_sum_hopTerm_le (s : SignRule (V × Fin 2)) {x y : V} (hxy : x ≠ y) (σ : Fin 2)
    {Φ : TagConf V → ℝ} (hΦ : SuppOn MarksEmpty Φ) (w u v : TagConf V → ℝ)
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c)
    (h : ∀ c, MarksEmpty c → HopOk x y σ c →
      |w c| * (|Φ (mv x y σ c)| * |Φ c|) ≤ u c + v (mv x y σ c)) :
    |∑ c, w c * hopTerm s x y σ Φ c| ≤ ∑ c, u c + ∑ c, v c := by
  classical
  have habs : ∀ S, |hopAmp s (x, σ) (y, σ) S| = 1 := by
    intro S
    unfold hopAmp
    rw [Finset.abs_prod]
    refine Finset.prod_eq_one fun k _ => ?_
    have h1 : ∀ a b, |s.sgn a b| = 1 := fun a b => by
      have := s.sq_one a b
      rw [← abs_mul_abs_self, ← sq] at this
      nlinarith [abs_nonneg (s.sgn a b)]
    rw [abs_mul, h1, h1, one_mul]
  let T : Finset (TagConf V) := Finset.univ.filter fun c => MarksEmpty c ∧ HopOk x y σ c
  have hterm : ∀ c, |w c * hopTerm s x y σ Φ c| ≤
      if c ∈ T then u c + v (mv x y σ c) else 0 := by
    intro c
    by_cases hc : MarksEmpty c
    · by_cases ho : HopOk x y σ c
      · have := h c hc ho
        simpa [T, hc, ho, hopTerm, abs_mul, habs] using this
      · simp [T, ho, hopTerm]
    · simp [T, hc, hopTerm, hΦ c hc]
  calc |∑ c, w c * hopTerm s x y σ Φ c| ≤ ∑ c, |w c * hopTerm s x y σ Φ c| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, if c ∈ T then u c + v (mv x y σ c) else 0 := Finset.sum_le_sum fun c _ => hterm c
    _ = ∑ c ∈ T, u c + ∑ c ∈ T, v (mv x y σ c) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib]
    _ ≤ ∑ c, u c + ∑ c, v c := by
        refine add_le_add (Finset.sum_le_univ_sum_of_nonneg hu) ?_
        have hinj : Set.InjOn (mv x y σ) (T : Set (TagConf V)) := by
          intro c hc c' hc' he
          have hc := (Finset.mem_filter.mp hc).2
          have hc' := (Finset.mem_filter.mp hc').2
          rw [← mv_mv hxy hc.1 hc.2, he, mv_mv hxy hc'.1 hc'.2]
        rw [← Finset.sum_image (f := v) hinj]
        exact Finset.sum_le_univ_sum_of_nonneg hv

/-! ### The gauge of the electrons on one site -/

/-- Sign of the electrons on `i` relative to all others. -/
def lam (s : SignRule (V × Fin 2)) (i : V) (S : Conf V) : ℝ :=
  ∏ o ∈ S.filter (fun o => o.1 = i), ∏ k ∈ S.filter (fun k => k.1 ≠ i), s.sgn o k

omit [Fintype V] in
lemma lam_sq (s : SignRule (V × Fin 2)) (i : V) (S : Conf V) : lam s i S * lam s i S = 1 := by
  unfold lam
  simp only [← Finset.prod_mul_distrib, s.sq_one, Finset.prod_const_one]

omit [Fintype V] in
/-- Up to the gauge `lam`, a hop away from `i` does not see the electrons on `i`. -/
lemma hopAmp_eq_lam (s : SignRule (V × Fin 2)) {i x y : V} (hx : x ≠ i) (hy : y ≠ i) {σ : Fin 2}
    {S : Conf V} (h1 : (y, σ) ∈ S) (h2 : (x, σ) ∉ S) :
    hopAmp s (x, σ) (y, σ) S = lam s i (hopTo (x, σ) (y, σ) S) * lam s i S *
      hopAmp s (x, σ) (y, σ) (S.filter fun k => k.1 ≠ i) := by
  set a : V × Fin 2 := (x, σ) with ha
  set b : V × Fin 2 := (y, σ) with hb
  have e1 : (hopTo a b S).filter (fun o => o.1 = i) = S.filter (fun o => o.1 = i) := by
    ext p
    simp only [hopTo, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨_, h⟩, h'⟩
      · exact absurd h' hx
      · exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨Or.inr ⟨fun e => hy (by rw [← h', e]), h⟩, h'⟩
  have e2 : (hopTo a b S).filter (fun o => o.1 ≠ i) =
      insert a ((S.filter fun o => o.1 ≠ i).erase b) := by
    ext p
    simp only [hopTo, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨h0, h⟩, h'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h0, h, h'⟩
    · rintro (rfl | ⟨h0, h, h'⟩)
      · exact ⟨Or.inl rfl, hx⟩
      · exact ⟨Or.inr ⟨h0, h⟩, h'⟩
  have hbm : b ∈ S.filter (fun o => o.1 ≠ i) := Finset.mem_filter.mpr ⟨h1, hy⟩
  have ham : a ∉ (S.filter fun o => o.1 ≠ i).erase b := fun h =>
    h2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
  have hsplit : hopAmp s a b S = (∏ k ∈ S.filter (fun o => o.1 = i), s.sgn k a * s.sgn k b) *
      hopAmp s a b (S.filter fun k => k.1 ≠ i) := by
    unfold hopAmp
    rw [← Finset.prod_filter_mul_prod_filter_not (S.erase b) (fun o => o.1 = i)]
    congr 1
    · refine Finset.prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨⟨fun e => hy (by rw [← h', e]), h⟩, h'⟩
    · refine Finset.prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
  have hlam : lam s i (hopTo a b S) * lam s i S =
      ∏ k ∈ S.filter (fun o => o.1 = i), s.sgn k a * s.sgn k b := by
    unfold lam
    rw [e1, e2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun o _ => ?_
    rw [Finset.prod_insert ham, ← Finset.mul_prod_erase _ _ hbm]
    have : (∏ k ∈ (S.filter fun o => o.1 ≠ i).erase b, s.sgn o k) *
        (∏ k ∈ (S.filter fun o => o.1 ≠ i).erase b, s.sgn o k) = 1 := by
      simp only [← Finset.prod_mul_distrib, s.sq_one, Finset.prod_const_one]
    linear_combination (s.sgn o a * s.sgn o b) * this
  rw [hsplit, hlam]

/-! ### Resetting one site -/

/-- The content of the site `i` is exactly the mark `μ` and the spins `ν`. -/
def AtSite (i : V) (μ : Bool) (ν : Finset (Fin 2)) (c : TagConf V) : Prop :=
  (i ∈ c.1 ↔ μ = true) ∧ ∀ σ, (i, σ) ∈ c.2 ↔ σ ∈ ν

instance (i : V) (μ : Bool) (ν : Finset (Fin 2)) (c : TagConf V) : Decidable (AtSite i μ ν c) := by
  unfold AtSite; infer_instance

/-- Replace the content of the site `i` by the mark `μ` and the spins `ν`. -/
def setAt (i : V) (μ : Bool) (ν : Finset (Fin 2)) (c : TagConf V) : TagConf V :=
  (if μ then insert i c.1 else c.1.erase i,
    Finset.univ.filter fun p => if p.1 = i then p.2 ∈ ν else p ∈ c.2)

lemma mem_setAt_fst {i : V} {μ : Bool} {ν : Finset (Fin 2)} {c : TagConf V} {z : V} :
    z ∈ (setAt i μ ν c).1 ↔ if z = i then μ = true else z ∈ c.1 := by
  by_cases hz : z = i <;> cases μ <;> simp [setAt, hz]

lemma mem_setAt_snd {i : V} {μ : Bool} {ν : Finset (Fin 2)} {c : TagConf V} {p : V × Fin 2} :
    p ∈ (setAt i μ ν c).2 ↔ if p.1 = i then p.2 ∈ ν else p ∈ c.2 := by
  simp [setAt]

lemma atSite_setAt (i : V) (μ : Bool) (ν : Finset (Fin 2)) (c : TagConf V) :
    AtSite i μ ν (setAt i μ ν c) := by
  constructor
  · simp [mem_setAt_fst]
  · intro σ; simp [mem_setAt_snd]

lemma setAt_setAt (i : V) (μ μ' : Bool) (ν ν' : Finset (Fin 2)) (c : TagConf V) :
    setAt i μ ν (setAt i μ' ν' c) = setAt i μ ν c := by
  refine Prod.ext ?_ ?_
  · ext z; simp only [mem_setAt_fst]; split_ifs <;> rfl
  · ext p; simp only [mem_setAt_snd]; split_ifs <;> rfl

lemma setAt_eq_self {i : V} {μ : Bool} {ν : Finset (Fin 2)} {c : TagConf V} (h : AtSite i μ ν c) :
    setAt i μ ν c = c := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [mem_setAt_fst]
    split_ifs with hz
    · rw [hz]; exact h.1.symm
    · rfl
  · ext ⟨z, σ⟩
    simp only [mem_setAt_snd]
    split_ifs with hz
    · rw [hz]; exact (h.2 σ).symm
    · rfl

/-- Change of variables of a reset: the old content of the site goes to the register `α`. -/
lemma sum_reset (i : V) (μ t : Bool) (ν : Finset (Fin 2)) (F : TagConf V → ℝ) :
    ∑ α : Finset (Fin 2), ∑ c, (if AtSite i μ ν c then F (setAt i t α c) else 0) =
      ∑ c, if (i ∈ c.1 ↔ t = true) then F c else 0 := by
  rw [← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun q => setAt i t q.1 q.2)
    (fun c => (Finset.univ.filter fun σ => (i, σ) ∈ c.2, setAt i μ ν c)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨α, c⟩ _
    simp [mem_setAt_fst]
  · intro c _
    simp [atSite_setAt]
  · rintro ⟨α, c⟩ hq
    have hc : AtSite i μ ν c := (Finset.mem_filter.mp hq).2
    refine Prod.ext ?_ ?_
    · ext σ; simp [mem_setAt_snd]
    · simp only [setAt_setAt]; exact setAt_eq_self hc
  · intro c hc
    have hc : i ∈ c.1 ↔ t = true := (Finset.mem_filter.mp hc).2
    simp only [setAt_setAt]
    exact setAt_eq_self ⟨hc, fun σ => by simp⟩
  · rintro ⟨α, c⟩ _; rfl

lemma mv_setAt {i x y : V} (hx : x ≠ i) (hy : y ≠ i) (σ : Fin 2) (t : Bool) (α : Finset (Fin 2))
    (c : TagConf V) : mv x y σ (setAt i t α c) = setAt i t α (mv x y σ c) := by
  have hxm : x ∈ (setAt i t α c).1 ↔ x ∈ c.1 := by simp [mem_setAt_fst, hx]
  refine Prod.ext ?_ ?_
  · ext z
    simp only [mem_setAt_fst]
    by_cases hxc : x ∈ c.1
    · simp only [mv, hxm, hxc, ite_true, Finset.mem_insert, Finset.mem_erase, mem_setAt_fst]
      by_cases hz : z = i
      · simp [hz, hy.symm, hx.symm]
      · simp [hz]
    · simp only [mv, hxm, hxc, ite_false, mem_setAt_fst]
  · ext ⟨z, τ⟩
    simp only [mem_setAt_snd]
    simp only [mv, hopTo, Finset.mem_insert, Finset.mem_erase, mem_setAt_snd, Prod.mk.injEq, ne_eq]
    by_cases hz : z = i
    · simp [hz, hy.symm, hx.symm]
    · simp [hz]

lemma hopOk_setAt {i x y : V} (hx : x ≠ i) (hy : y ≠ i) (σ : Fin 2) (t : Bool)
    (α : Finset (Fin 2)) (c : TagConf V) : HopOk x y σ (setAt i t α c) ↔ HopOk x y σ c := by
  simp [HopOk, mem_setAt_fst, mem_setAt_snd, hx, hy]

omit [Fintype V] in
lemma atSite_mv {i x y : V} (hx : x ≠ i) (hy : y ≠ i) (σ : Fin 2) (μ : Bool)
    (ν : Finset (Fin 2)) (c : TagConf V) : AtSite i μ ν (mv x y σ c) ↔ AtSite i μ ν c := by
  have h1 : i ∈ (mv x y σ c).1 ↔ i ∈ c.1 := by
    by_cases hxc : x ∈ c.1 <;> simp [mv, hxc, hx.symm, hy.symm]
  have h2 : ∀ τ, (i, τ) ∈ (mv x y σ c).2 ↔ (i, τ) ∈ c.2 := by
    intro τ; simp [mv, hopTo, hx.symm, hy.symm]
  simp only [AtSite, h1, h2]

/-- Trial vector of the reset of `i` to the content `(μ, ν)`, in the register component `α`: the old
content of `i` was `(t, α)`. -/
def resetVec (s : SignRule (V × Fin 2)) (i : V) (μ : Bool) (ν : Finset (Fin 2)) (t : Bool)
    (α : Finset (Fin 2)) (Φ : TagConf V → ℝ) (c : TagConf V) : ℝ :=
  if AtSite i μ ν c then lam s i c.2 * lam s i (setAt i t α c).2 * Φ (setAt i t α c) else 0

lemma resetVec_sq (s : SignRule (V × Fin 2)) (i : V) (μ : Bool) (ν : Finset (Fin 2)) (t : Bool)
    (α : Finset (Fin 2)) (Φ : TagConf V → ℝ) (c : TagConf V) :
    resetVec s i μ ν t α Φ c ^ 2 = if AtSite i μ ν c then Φ (setAt i t α c) ^ 2 else 0 := by
  unfold resetVec
  split_ifs
  · have h1 := lam_sq s i c.2
    have h2 := lam_sq s i (setAt i t α c).2
    linear_combination (Φ (setAt i t α c) ^ 2 * (lam s i (setAt i t α c).2) ^ 2) * h1 +
      Φ (setAt i t α c) ^ 2 * h2
  · simp

lemma sum_diag_resetVec (s : SignRule (V × Fin 2)) (i : V) (μ : Bool) (ν : Finset (Fin 2)) (t : Bool)
    (Φ : TagConf V → ℝ) (D : TagConf V → ℝ) :
    ∑ α, ∑ c, D c * resetVec s i μ ν t α Φ c ^ 2 =
      ∑ c, if (i ∈ c.1 ↔ t = true) then D (setAt i μ ν c) * Φ c ^ 2 else 0 := by
  rw [← sum_reset i μ t ν (fun c => D (setAt i μ ν c) * Φ c ^ 2)]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun c _ => ?_
  rw [resetVec_sq]
  split_ifs with h
  · rw [setAt_setAt, setAt_eq_self h]
  · simp

/-- A reset preserves the value of every hop not touching the site. -/
lemma sum_hopTerm_resetVec (s : SignRule (V × Fin 2)) {i x y : V} (hx : x ≠ i) (hy : y ≠ i)
    (σ : Fin 2) (μ : Bool) (ν : Finset (Fin 2)) (t : Bool) (Φ : TagConf V → ℝ) :
    ∑ α, ∑ c, hopTerm s x y σ (resetVec s i μ ν t α Φ) c =
      ∑ c, if (i ∈ c.1 ↔ t = true) then hopTerm s x y σ Φ c else 0 := by
  rw [← sum_reset i μ t ν (hopTerm s x y σ Φ)]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun c _ => ?_
  unfold hopTerm resetVec
  simp only [atSite_mv hx hy, hopOk_setAt hx hy, mv_setAt hx hy]
  by_cases hA : AtSite i μ ν c
  · by_cases ho : HopOk x y σ c
    · simp only [hA, ho, ite_true]
      have ho' := (hopOk_setAt hx hy σ t α c).mpr ho
      have h1 := hopAmp_eq_lam s hx hy ho.1 ho.2.1
      have h2 := hopAmp_eq_lam s hx hy ho'.1 ho'.2.1
      have e0 : (setAt i t α c).2.filter (fun k => k.1 ≠ i) = c.2.filter (fun k => k.1 ≠ i) := by
        ext p
        simp only [Finset.mem_filter, mem_setAt_snd]
        constructor
        · rintro ⟨h, h'⟩; simp only [h', ite_false] at h; exact ⟨h, h'⟩
        · rintro ⟨h, h'⟩; simp only [h', ite_false]; exact ⟨h, h'⟩
      have e1 : hopTo (x, σ) (y, σ) (setAt i t α c).2 = (setAt i t α (mv x y σ c)).2 := by
        rw [← mv_setAt hx hy]; rfl
      have e2 : hopTo (x, σ) (y, σ) c.2 = (mv x y σ c).2 := rfl
      rw [h1, h2, e0, e1, e2]
      have q1 := lam_sq s i c.2
      have q2 := lam_sq s i (mv x y σ c).2
      set A := hopAmp s (x, σ) (y, σ) (c.2.filter fun k => k.1 ≠ i)
      set l1 := lam s i c.2
      set l2 := lam s i (mv x y σ c).2
      set l3 := lam s i (setAt i t α c).2
      set l4 := lam s i (setAt i t α (mv x y σ c)).2
      set f1 := Φ (setAt i t α c)
      set f2 := Φ (setAt i t α (mv x y σ c))
      linear_combination (A * l3 * l4 * f1 * f2 * l2 * l2) * q1 + (A * l3 * l4 * f1 * f2) * q2
    · simp [hA, ho]
  · simp [hA]

/-- A hop touching the site has zero value after the reset, because it changes the content. -/
lemma hopTerm_resetVec_touch (s : SignRule (V × Fin 2)) {i x y : V} (hxy : x ≠ y)
    (hi : x = i ∨ y = i) (σ : Fin 2) (μ : Bool) (ν : Finset (Fin 2)) (t : Bool)
    (α : Finset (Fin 2)) (Φ : TagConf V → ℝ) (c : TagConf V) :
    hopTerm s x y σ (resetVec s i μ ν t α Φ) c = 0 := by
  unfold hopTerm
  split_ifs with ho
  · by_cases h1 : AtSite i μ ν c
    · have h2 : ¬AtSite i μ ν (mv x y σ c) := by
        intro h2
        rcases hi with rfl | rfl
        · have : (x, σ) ∈ (mv x y σ c).2 := by simp [mv, hopTo]
          exact ho.2.1 ((h1.2 σ).mpr ((h2.2 σ).mp this))
        · have : (y, σ) ∉ (mv x y σ c).2 := by simp [mv, hopTo, hxy.symm]
          exact this ((h2.2 σ).mpr ((h1.2 σ).mp ho.1))
      simp [resetVec, h2]
    · simp [resetVec, h1]
  · rfl

/-- Defect count after a reset. -/
lemma defects_setAt (i : V) (μ : Bool) (ν : Finset (Fin 2)) (c : TagConf V) :
    defects (setAt i μ ν c).2 + (if IsDefect c.2 i then 1 else 0) =
      defects c.2 + (if ((0 : Fin 2) ∈ ν ↔ (1 : Fin 2) ∈ ν) then 1 else 0) := by
  unfold defects
  simp only [Finset.card_filter]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h1 : ∑ z ∈ Finset.univ.erase i, (if IsDefect (setAt i μ ν c).2 z then 1 else 0) =
      ∑ z ∈ Finset.univ.erase i, (if IsDefect c.2 z then 1 else 0) := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz : z ≠ i := Finset.ne_of_mem_erase hz
    simp [IsDefect, mem_setAt_snd, hz]
  have h2 : IsDefect (setAt i μ ν c).2 i ↔ ((0 : Fin 2) ∈ ν ↔ (1 : Fin 2) ∈ ν) := by
    simp [IsDefect, mem_setAt_snd]
  simp only [h1, h2]
  omega

/-! ### Energy of a reset -/

/-- Variational inequality for the reset of one site. -/
lemma reset_one (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    (P : TagConf V → Prop) (i : V) (μ : Bool) (ν : Finset (Fin 2)) (t : Bool) (Φ : TagConf V → ℝ)
    (hP : ∀ α, SuppOn P (resetVec s i μ ν t α Φ)) :
    bot (tagMat s G U) P * (∑ c, if (i ∈ c.1 ↔ t = true) then Φ c ^ 2 else 0) ≤
      (∑ c, if (i ∈ c.1 ↔ t = true) then U / 2 * defects (setAt i μ ν c).2 * Φ c ^ 2 else 0) -
        ∑ x, ∑ y, ∑ σ, if G.Adj x y then
          (if x = i ∨ y = i then 0 else
            ∑ c, if (i ∈ c.1 ↔ t = true) then hopTerm s x y σ Φ c else 0) else 0 := by
  have h1 : ∑ α, nsq (resetVec s i μ ν t α Φ) = ∑ c, if (i ∈ c.1 ↔ t = true) then Φ c ^ 2 else 0 := by
    have := sum_diag_resetVec s i μ ν t Φ (fun _ => 1)
    simpa [nsq] using this
  have h2 : ∑ α, qf (tagMat s G U) (resetVec s i μ ν t α Φ) =
      (∑ c, if (i ∈ c.1 ↔ t = true) then U / 2 * defects (setAt i μ ν c).2 * Φ c ^ 2 else 0) -
        ∑ x, ∑ y, ∑ σ, if G.Adj x y then
          (if x = i ∨ y = i then 0 else
            ∑ c, if (i ∈ c.1 ↔ t = true) then hopTerm s x y σ Φ c else 0) else 0 := by
    simp only [qf_tagMat, Finset.sum_sub_distrib]
    congr 1
    · exact sum_diag_resetVec s i μ ν t Φ (fun c => U / 2 * defects c.2)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases hG : G.Adj x y
      · simp only [hG, ite_true]
        by_cases hi : x = i ∨ y = i
        · simp [hi, hopTerm_resetVec_touch s hG.ne hi]
        · simp only [hi, ite_false]
          exact sum_hopTerm_resetVec s (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h)) σ μ ν t Φ
      · simp [hG]
  rw [← h1, ← h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun α _ => bot_mul_nsq_le _ P (hP α)

/-- Number of directed hops touching a set of sites, counted with multiplicity. -/
lemma count_touch (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hdeg : DegLe G Δ) (Z : Finset V) :
    ∑ x, ∑ y, ∑ _σ : Fin 2, (if G.Adj x y then
      ((if x ∈ Z then 1 else 0) + (if y ∈ Z then 1 else 0) : ℝ) else 0) ≤ 4 * Δ * Z.card := by
  have hd : ∀ x, (∑ y, if G.Adj x y then (1 : ℝ) else 0) ≤ Δ := by
    intro x
    rw [Finset.sum_boole]
    exact_mod_cast hdeg x
  have h1 : ∑ x, ∑ y, (if G.Adj x y then (if x ∈ Z then (1 : ℝ) else 0) else 0) ≤ Δ * Z.card := by
    calc _ = ∑ x, (if x ∈ Z then ∑ y, (if G.Adj x y then (1 : ℝ) else 0) else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ Z <;> simp [hx]
      _ ≤ ∑ x, (if x ∈ Z then (Δ : ℝ) else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : x ∈ Z
          · simpa only [hx, ite_true] using hd x
          · simp [hx]
      _ = Δ * Z.card := by simp [mul_comm]
  have h2 : ∑ x, ∑ y, (if G.Adj x y then (if y ∈ Z then (1 : ℝ) else 0) else 0) ≤ Δ * Z.card := by
    rw [Finset.sum_comm]
    simpa only [G.adj_comm] using h1
  calc _ = 2 * (∑ x, ∑ y, (if G.Adj x y then (if x ∈ Z then (1 : ℝ) else 0) else 0)) +
        2 * (∑ x, ∑ y, (if G.Adj x y then (if y ∈ Z then (1 : ℝ) else 0) else 0)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases hG : G.Adj x y <;> simp [hG]
    _ ≤ 4 * Δ * Z.card := by linarith

/-- Sites whose mark status is `t`. -/
def statusSet (t : Bool) (c : TagConf V) : Finset V := Finset.univ.filter fun i => (i ∈ c.1 ↔ t = true)

/-- Number of endpoints of the bond with mark status `t`. -/
def touchWeight (t : Bool) (x y : V) (c : TagConf V) : ℝ :=
  (if x ∈ statusSet t c then 1 else 0) + (if y ∈ statusSet t c then 1 else 0)

lemma touchWeight_nonneg (t : Bool) (x y : V) (c : TagConf V) : 0 ≤ touchWeight t x y c := by
  unfold touchWeight; positivity

lemma touchWeight_mv (t : Bool) {x y : V} (hxy : x ≠ y) {σ : Fin 2} {c : TagConf V}
    (hc : MarksEmpty c) (h : HopOk x y σ c) : touchWeight t x y (mv x y σ c) = touchWeight t x y c := by
  have hy : y ∉ c.1 := fun hy => hc y hy σ h.1
  by_cases hx : x ∈ c.1 <;> cases t <;> simp [touchWeight, statusSet, mv, hx, hy, hxy]

/-- Averaging the resets over all sites of mark status `t`. -/
lemma reset_all (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hdeg : DegLe G Δ) (U : ℝ) (P : TagConf V → Prop) (μ : Bool) (ν : Finset (Fin 2)) (t : Bool)
    {m r : ℕ} {Φ : TagConf V → ℝ} (hΦ : SuppOn (TagValid m) Φ) (h1 : nsq Φ = 1)
    (hP : ∀ i α, SuppOn P (resetVec s i μ ν t α Φ))
    (hr : ∀ c : TagConf V, TagValid m c →(statusSet t c).card = r) (e : ℝ)
    (he : ∀ (i : V) (c : TagConf V), U / 2 * defects (setAt i μ ν c).2 ≤ U / 2 * defects c.2 + e ∨ ¬TagValid m c ∨
      ¬(i ∈ c.1 ↔ t = true)) :
    bot (tagMat s G U) P * r ≤ r * (qf (tagMat s G U) Φ + e) + 4 * Δ * r := by
  have hn : ∑ c, Φ c ^ 2 = 1 := by simpa [nsq] using h1
  have hE : SuppOn MarksEmpty Φ := fun c hc => hΦ c fun h => hc h.2
  -- a sum over sites of status `t` is a multiplication by `r`
  have hcount : ∀ F : TagConf V → ℝ, (∀ c, Φ c = 0 → F c = 0) →
      ∑ i, ∑ c, (if (i ∈ c.1 ↔ t = true) then F c else 0) = r * ∑ c, F c := by
    intro F hF
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : TagValid m c
    · rw [← hr c hc, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
    · simp [hF c (hΦ c hc)]
  have hterm0 : ∀ x y σ c, Φ c = 0 → hopTerm s x y σ Φ c = 0 := by
    intro x y σ c h; simp [hopTerm, h]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset V)) =>
    reset_one s G U P i μ ν t Φ (hP i)
  rw [← Finset.mul_sum, hcount (fun c => Φ c ^ 2) (fun c h => by simp [h]), hn, mul_one,
    Finset.sum_sub_distrib] at hsum
  -- on-site part
  have hsite : ∑ i, ∑ c, (if (i ∈ c.1 ↔ t = true) then
      U / 2 * defects (setAt i μ ν c).2 * Φ c ^ 2 else 0) ≤
      r * ((∑ c, U / 2 * defects c.2 * Φ c ^ 2) + e) := by
    have h2 : (∑ c, U / 2 * defects c.2 * Φ c ^ 2) + e =
        ∑ c, (U / 2 * defects c.2 + e) * Φ c ^ 2 := by
      simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hn, mul_one]
    rw [h2, ← hcount (fun c => (U / 2 * defects c.2 + e) * Φ c ^ 2) (fun c h => by simp [h])]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ => ?_
    split_ifs with hi
    · by_cases hc : TagValid m c
      · rcases he i c with h | h | h
        · exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
        · exact absurd hc h
        · exact absurd hi h
      · simp [hΦ c hc]
    · exact le_rfl
  -- hopping part
  have hhop : ∑ i, ∑ x, ∑ y, ∑ σ, (if G.Adj x y then
      (if x = i ∨ y = i then 0 else
        ∑ c, if (i ∈ c.1 ↔ t = true) then hopTerm s x y σ Φ c else 0) else 0) =
      r * (∑ x, ∑ y, ∑ σ, if G.Adj x y then ∑ c, hopTerm s x y σ Φ c else 0) -
        ∑ x, ∑ y, ∑ σ, if G.Adj x y then ∑ c, touchWeight t x y c * hopTerm s x y σ Φ c else 0 := by
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hG : G.Adj x y
    · simp only [hG, ite_true]
      set A : V → ℝ := fun i => ∑ c, if (i ∈ c.1 ↔ t = true) then hopTerm s x y σ Φ c else 0 with hA
      have hsplit : ∀ i, (if x = i ∨ y = i then 0 else A i) =
          A i - ((if x = i then A i else 0) + (if y = i then A i else 0)) := by
        intro i
        by_cases hxi : x = i
        · have : y ≠ i := fun h => hG.ne (hxi.trans h.symm)
          simp [hxi, this]
        · by_cases hyi : y = i <;> simp [hxi, hyi]
      have hxy : A x + A y = ∑ c, touchWeight t x y c * hopTerm s x y σ Φ c := by
        simp only [hA, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [touchWeight, statusSet, add_mul]
      rw [← hxy, ← hcount _ (hterm0 x y σ)]
      change ∑ i, (if x = i ∨ y = i then 0 else A i) = ∑ i, A i - (A x + A y)
      simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    · simp [hG]
  have hbound : ∑ x, ∑ y, ∑ σ, (if G.Adj x y then
      ∑ c, touchWeight t x y c * hopTerm s x y σ Φ c else 0) ≤ 4 * Δ * r := by
    calc _ ≤ ∑ x, ∑ y, ∑ _σ : Fin 2, (if G.Adj x y then
          ∑ c, touchWeight t x y c * Φ c ^ 2 else 0) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            Finset.sum_le_sum fun σ _ => ?_
          split_ifs with hG
          · refine (le_abs_self _).trans ?_
            have := abs_sum_hopTerm_le s hG.ne σ hE (touchWeight t x y)
              (fun c => touchWeight t x y c * Φ c ^ 2 / 2) (fun c => touchWeight t x y c * Φ c ^ 2 / 2)
              (fun c => by have := touchWeight_nonneg t x y c; positivity)
              (fun c => by have := touchWeight_nonneg t x y c; positivity) (by
                intro c hc ho
                have hw := touchWeight_nonneg t x y c
                rw [touchWeight_mv t hG.ne hc ho, abs_of_nonneg hw, ← sq_abs (Φ c),
                  ← sq_abs (Φ (mv x y σ c))]
                nlinarith [mul_nonneg hw (sq_nonneg (|Φ (mv x y σ c)| - |Φ c|))])
            refine this.trans (le_of_eq ?_)
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun c _ => by ring
          · exact le_rfl
      _ = ∑ c, (∑ x, ∑ y, ∑ _σ : Fin 2, (if G.Adj x y then touchWeight t x y c else 0)) *
          Φ c ^ 2 := by
          symm
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          by_cases hG : G.Adj x y <;> simp [hG]
      _ ≤ ∑ c, 4 * Δ * r * Φ c ^ 2 := by
          refine Finset.sum_le_sum fun c _ => ?_
          by_cases hc : TagValid m c
          · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [← hr c hc]
            exact count_touch G hdeg (statusSet t c)
          · simp [hΦ c hc]
      _ = 4 * Δ * r := by rw [← Finset.mul_sum, hn, mul_one]
  rw [hhop] at hsum
  rw [qf_tagMat]
  linarith

/-! ### Defect probability at a site away from the marks -/

omit [Fintype V] in
lemma isDefect_mv {x y z : V} (hxy : x ≠ y) (hz : x = z ∨ y = z) {σ : Fin 2} {c : TagConf V}
    (h : HopOk x y σ c) : IsDefect (mv x y σ c).2 z ↔ ¬IsDefect c.2 z := by
  obtain ⟨h1, h2, -⟩ := h
  rcases hz with rfl | rfl
  · fin_cases σ <;> simp_all [IsDefect, mv, hopTo]
  · fin_cases σ <;> simp_all [IsDefect, mv, hopTo, hxy.symm]

/-- A hop touching `z` couples defects at `z` to single occupations of `z`. -/
lemma hop_le_defect (s : SignRule (V × Fin 2)) {x y z : V} (hxy : x ≠ y) (hz : x = z ∨ y = z)
    (σ : Fin 2) {Φ : TagConf V → ℝ} (hΦ : SuppOn MarksEmpty Φ) (h1 : nsq Φ = 1) {l : ℝ} (hl : 0 < l) :
    |∑ c, hopTerm s x y σ Φ c| ≤ l * (∑ c, if IsDefect c.2 z then Φ c ^ 2 else 0) + l⁻¹ := by
  have hn : ∑ c, Φ c ^ 2 = 1 := by simpa [nsq] using h1
  have hl' : 0 < l⁻¹ := inv_pos.mpr hl
  have hll : l * l⁻¹ = 1 := mul_inv_cancel₀ hl.ne'
  let u : TagConf V → ℝ := fun c => (if IsDefect c.2 z then l else l⁻¹) * Φ c ^ 2 / 2
  have hu : ∀ c, 0 ≤ u c := fun c => by
    simp only [u]; split_ifs <;> positivity
  have key : ∀ a b : ℝ, |a| * |b| ≤ l * a ^ 2 / 2 + l⁻¹ * b ^ 2 / 2 := by
    intro a b
    rw [← sq_abs a, ← sq_abs b]
    have := mul_nonneg hl'.le (sq_nonneg (l * |a| - |b|))
    have e : l⁻¹ * (l * |a| - |b|) ^ 2 = (l * l⁻¹) * l * |a| ^ 2 - 2 * (l * l⁻¹) * (|a| * |b|) +
        l⁻¹ * |b| ^ 2 := by ring
    rw [e, hll] at this
    linarith
  have := abs_sum_hopTerm_le s hxy σ hΦ (fun _ => 1) u u hu hu (by
    intro c _ ho
    have hd := isDefect_mv hxy hz ho
    by_cases h : IsDefect c.2 z
    · have h' : ¬IsDefect (mv x y σ c).2 z := fun h' => (hd.mp h') h
      simp only [u, h, h', ite_true, ite_false, abs_one, one_mul]
      have := key (Φ c) (Φ (mv x y σ c))
      linarith
    · have h' : IsDefect (mv x y σ c).2 z := hd.mpr h
      simp only [u, h, h', ite_true, ite_false, abs_one, one_mul]
      have := key (Φ (mv x y σ c)) (Φ c)
      linarith)
  simp only [one_mul] at this
  refine this.trans ?_
  have hs : ∑ c, u c + ∑ c, u c ≤ ∑ c, (l * (if IsDefect c.2 z then Φ c ^ 2 else 0) + l⁻¹ * Φ c ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have : 0 ≤ l⁻¹ * Φ c ^ 2 := by positivity
    simp only [u]
    split_ifs <;> linarith
  refine hs.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hn, mul_one]

/-- In a minimizer a site that can be reset inside the sector is rarely a defect. -/
lemma defect_prob_le (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hdeg : DegLe G Δ) {U : ℝ} (hU : 0 < U) (P : TagConf V → Prop) (hPE : ∀ c, P c → MarksEmpty c)
    (z : V) (hz : ∀ c, P c → z ∉ c.1) {Φ : TagConf V → ℝ} (hΦ : SuppOn P Φ) (h1 : nsq Φ = 1)
    (hmin : qf (tagMat s G U) Φ = bot (tagMat s G U) P)
    (hP : ∀ α, SuppOn P (resetVec s z false {0} false α Φ)) :
    (∑ c, if IsDefect c.2 z then Φ c ^ 2 else 0) ≤ 256 * ((Δ : ℝ) + 1) ^ 2 / U ^ 2 := by
  have hn : ∑ c, Φ c ^ 2 = 1 := by simpa [nsq] using h1
  have hE : SuppOn MarksEmpty Φ := fun c hc => hΦ c fun h => hc (hPE c h)
  set q : ℝ := ∑ c, if IsDefect c.2 z then Φ c ^ 2 else 0 with hq
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun c _ => by split_ifs <;> positivity
  have hiff : ∀ F : TagConf V → ℝ, (∀ c, Φ c = 0 → F c = 0) →
      ∑ c, (if (z ∈ c.1 ↔ false = true) then F c else 0) = ∑ c, F c := by
    intro F hF
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : P c
    · simp [hz c hc]
    · simp [hF c (hΦ c hc)]
  have hone := reset_one s G U P z false {0} false Φ hP
  rw [hiff _ (fun c h => by simp [h]), hn, mul_one, ← hmin, qf_tagMat,
    hiff (fun c => U / 2 * defects (setAt z false {0} c).2 * Φ c ^ 2) (fun c h => by simp [h])] at hone
  have hdef : ∑ c, U / 2 * defects (setAt z false {0} c).2 * Φ c ^ 2 =
      ∑ c, U / 2 * defects c.2 * Φ c ^ 2 - U / 2 * q := by
    rw [hq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := defects_setAt z false {0} c
    simp only [Finset.mem_singleton, one_ne_zero, iff_false, not_true_eq_false, ite_false,
      add_zero] at this
    rw [← this]
    push_cast
    split_ifs <;> ring
  set l : ℝ := U / (16 * ((Δ : ℝ) + 1)) with hl
  have ha : (0 : ℝ) < (Δ : ℝ) + 1 := by positivity
  have hl0 : 0 < l := by positivity
  set B : ℝ := l * q + l⁻¹ with hB
  have hB0 : 0 ≤ B := by positivity
  have hhop : (∑ x, ∑ y, ∑ σ, if G.Adj x y then ∑ c, hopTerm s x y σ Φ c else 0) -
      (∑ x, ∑ y, ∑ σ, if G.Adj x y then (if x = z ∨ y = z then 0 else
        ∑ c, if (z ∈ c.1 ↔ false = true) then hopTerm s x y σ Φ c else 0) else 0) ≤
      4 * Δ * B := by
    have hc := mul_le_mul_of_nonneg_right (count_touch G hdeg {z}) hB0
    simp only [Finset.card_singleton, Nat.cast_one, mul_one, Finset.sum_mul] at hc
    refine le_trans ?_ hc
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      Finset.sum_le_sum fun σ _ => ?_
    by_cases hG : G.Adj x y
    · simp only [hG, ite_true]
      rw [hiff _ (fun c h => by simp [hopTerm, h])]
      by_cases hi : x = z ∨ y = z
      · simp only [hi, ite_true, sub_zero, Finset.mem_singleton]
        have h2 := (le_abs_self _).trans (hop_le_defect s hG.ne hi σ hE h1 hl0)
        have h3 : (1 : ℝ) ≤ (if x = z then 1 else 0) + (if y = z then 1 else 0) := by
          rcases hi with h | h <;> simp only [h, ite_true] <;> split_ifs <;> norm_num
        exact h2.trans (le_mul_of_one_le_left hB0 h3)
      · simp only [hi, ite_false, sub_self]
        positivity
    · simp [hG]
  have h3 : U / 2 * q ≤ 4 * Δ * B := by linarith
  have h4 : 4 * (Δ : ℝ) * B ≤ 4 * ((Δ : ℝ) + 1) * B := by
    have : (0 : ℝ) ≤ B := hB0
    nlinarith
  have h5 : 4 * ((Δ : ℝ) + 1) * B = U / 4 * q + 64 * ((Δ : ℝ) + 1) ^ 2 / U := by
    rw [hB, hl]; field_simp; ring
  have h6 : U / 4 * q ≤ 64 * ((Δ : ℝ) + 1) ^ 2 / U := by linarith
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hU] at h6
  nlinarith

end Reset

open Reset

/-- Lemma 4.2: adjacent tag counts differ by `U/2 + O(1)`, uniformly in the graph. -/
theorem tag_adjacent (Δ : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (j : ℕ),
      DegLe G Δ → 0 ≤ U → j < Fintype.card V →
      |eTag G U (j + 1) - eTag G U j - U / 2| ≤ C := by
  classical
  refine ⟨4 * Δ + 1, by positivity, ?_⟩
  intro V _ _ G _ U j hdeg hU hj
  set s := stdSign (V × Fin 2) with hs
  have hex : ∀ m, m ≤ Fintype.card V → ∃ c : TagConf V, TagValid m c := by
    intro m hm
    obtain ⟨Y, -, hY⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := m)
      (by simpa using hm)
    exact ⟨(Y, ∅), hY, by simp⟩
  have hcard : ∀ (t : Bool) (c : TagConf V), (statusSet t c).card =
      if t then c.1.card else Fintype.card V - c.1.card := by
    intro t c
    cases t
    · have : statusSet false c = c.1ᶜ := by ext i; simp [statusSet]
      simp [this, Finset.card_compl]
    · have : statusSet true c = c.1 := by ext i; simp [statusSet]
      simp [this]
  -- one more mark
  have hup : eTag G U (j + 1) ≤ eTag G U j + U / 2 + 4 * Δ := by
    obtain ⟨Φ, hΦ, h1, hmin⟩ := exists_minimizer (tagMat s G U) (hex j hj.le)
    have hr : (0 : ℝ) < ((Fintype.card V - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
    have := reset_all s G hdeg U (TagValid (j + 1)) true ∅ false (r := Fintype.card V - j) hΦ h1 (by
        intro i α c hc
        unfold resetVec
        split_ifs with hA
        · rw [hΦ, mul_zero]
          rintro ⟨h2, h3⟩
          refine hc ⟨?_, ?_⟩
          · have hi : i ∈ c.1 := hA.1.mpr rfl
            have : (setAt i false α c).1 = c.1.erase i := by simp [setAt]
            rw [this, Finset.card_erase_of_mem hi] at h2
            have := Finset.card_pos.mpr ⟨i, hi⟩
            omega
          · intro x hx σ
            by_cases hxi : x = i
            · subst hxi; simp [hA.2 σ]
            · have := h3 x (by simpa [mem_setAt_fst, hxi] using hx) σ
              simpa [mem_setAt_snd, hxi] using this
        · rfl)
      (by intro c hc; rw [hcard, hc.1]; simp) (U / 2) (by
        intro i c
        left
        have h2 := defects_setAt i true ∅ c
        have h3 : defects (setAt i true ∅ c).2 ≤ defects c.2 + 1 := by
          simp only [Finset.notMem_empty, ite_true] at h2; omega
        have h4 : (defects (setAt i true ∅ c).2 : ℝ) ≤ defects c.2 + 1 := by exact_mod_cast h3
        nlinarith)
    rw [hmin] at this
    have h5 : eTag G U (j + 1) * ((Fintype.card V - j : ℕ) : ℝ) ≤
        (eTag G U j + U / 2 + 4 * Δ) * ((Fintype.card V - j : ℕ) : ℝ) := by
      refine this.trans (le_of_eq ?_)
      unfold eTag; ring
    exact le_of_mul_le_mul_right h5 hr
  -- one mark less
  have hdown : eTag G U j ≤ eTag G U (j + 1) - U / 2 + 4 * Δ := by
    obtain ⟨Φ, hΦ, h1, hmin⟩ := exists_minimizer (tagMat s G U) (hex (j + 1) hj)
    have hr : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have := reset_all s G hdeg U (TagValid j) false {0} true (r := j + 1) hΦ h1 (by
        intro i α c hc
        unfold resetVec
        split_ifs with hA
        · rw [hΦ, mul_zero]
          rintro ⟨h2, h3⟩
          have hi : i ∉ c.1 := fun h => by simpa using hA.1.mp h
          refine hc ⟨?_, ?_⟩
          · have : (setAt i true α c).1 = insert i c.1 := by simp [setAt]
            rw [this, Finset.card_insert_of_notMem hi] at h2
            omega
          · intro x hx σ
            have hxi : x ≠ i := fun h => hi (h ▸ hx)
            have := h3 x (by simpa [mem_setAt_fst, hxi] using hx) σ
            simpa [mem_setAt_snd, hxi] using this
        · rfl)
      (by intro c hc; rw [hcard, hc.1]; simp) (-(U / 2)) (by
        intro i c
        by_cases hc : TagValid (j + 1) c
        · by_cases hi : i ∈ c.1
          · left
            have h2 := defects_setAt i false {0} c
            have h3 : IsDefect c.2 i := by simp [IsDefect, hc.2 i hi]
            simp only [h3, ite_true, Finset.mem_singleton, one_ne_zero, iff_false,
              not_true_eq_false, ite_false, add_zero] at h2
            have h4 : (defects c.2 : ℝ) = defects (setAt i false {0} c).2 + 1 := by
              exact_mod_cast h2.symm
            rw [h4]; linarith
          · right; right; simp [hi]
        · right; left; exact hc)
    rw [hmin] at this
    have h5 : eTag G U j * ((j + 1 : ℕ) : ℝ) ≤
        (eTag G U (j + 1) - U / 2 + 4 * Δ) * ((j + 1 : ℕ) : ℝ) := by
      refine this.trans (le_of_eq ?_)
      unfold eTag; ring
    exact le_of_mul_le_mul_right h5 hr
  rw [abs_le]
  constructor <;> linarith

/-- Equation (4.6), in the form with marks restricted to a region `I` not touching the cut. -/
theorem tag_cut (Δ : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (p I : V → Prop) [DecidablePred p] (U : ℝ) (m : ℕ),
      DegLe G Δ → 0 < U → (∃ c : TagConf V, TagValid m c ∧ ∀ x ∈ c.1, I x) →
      (∀ x y, I x → G.Adj x y → p x ∧ p y) →
      bot (tagMat (stdSign (V × Fin 2)) (cutGraph G p) U) (fun c => TagValid m c ∧ ∀ x ∈ c.1, I x) -
          C * cutSize G p / U ≤
        bot (tagMat (stdSign (V × Fin 2)) G U) (fun c => TagValid m c ∧ ∀ x ∈ c.1, I x) := by
  classical
  refine ⟨2 * (256 * ((Δ : ℝ) + 1) ^ 2 + 1), by positivity, ?_⟩
  intro V _ _ G _ p I _ U m hdeg hU hex hI
  set s := stdSign (V × Fin 2) with hs
  set P : TagConf V → Prop := fun c => TagValid m c ∧ ∀ x ∈ c.1, I x with hP
  obtain ⟨Φ, hΦ, h1, hmin⟩ := exists_minimizer (tagMat s G U) hex
  have hPE : ∀ c, P c → MarksEmpty c := fun c hc => hc.1.2
  have hE : SuppOn MarksEmpty Φ := fun c hc => hΦ c fun h => hc (hPE c h)
  set B : ℝ := (256 * ((Δ : ℝ) + 1) ^ 2 + 1) / U with hB
  -- a site outside `p` with a neighbour carries no mark, and can be reset
  have hprob : ∀ z w, G.Adj z w → ¬p z →
      (∑ c, if IsDefect c.2 z then Φ c ^ 2 else 0) ≤ 256 * ((Δ : ℝ) + 1) ^ 2 / U ^ 2 := by
    intro z w hzw hpz
    have hzI : ¬I z := fun h => hpz (hI z w h hzw).1
    refine defect_prob_le s G hdeg hU P hPE z (fun c hc h => hzI (hc.2 z h)) hΦ h1 hmin ?_
    intro α c hc
    unfold resetVec
    split_ifs with hA
    · rw [hΦ, mul_zero]
      rintro ⟨⟨h2, h3⟩, h4⟩
      have hi : z ∉ c.1 := fun h => by simpa using hA.1.mp h
      have hfst : (setAt z false α c).1 = c.1 := by simp [setAt, hi]
      rw [hfst] at h2 h3 h4
      refine hc ⟨⟨h2, ?_⟩, h4⟩
      intro x hx σ
      have hxi : x ≠ z := fun h => hi (h ▸ hx)
      simpa [mem_setAt_snd, hxi] using h3 x hx σ
    · rfl
  have hbond : ∀ x y σ, G.Adj x y → ¬(p x ↔ p y) → ∑ c, hopTerm s x y σ Φ c ≤ B := by
    intro x y σ hxy hcut
    have hz : ∃ z w, G.Adj z w ∧ ¬p z ∧ (x = z ∨ y = z) := by
      by_cases hx : p x
      · exact ⟨y, x, hxy.symm, fun hy => hcut ⟨fun _ => hy, fun _ => hx⟩, Or.inr rfl⟩
      · exact ⟨x, y, hxy, hx, Or.inl rfl⟩
    obtain ⟨z, w, hzw, hpz, hzz⟩ := hz
    refine (le_abs_self _).trans ((hop_le_defect s hxy.ne hzz σ hE h1 hU).trans ?_)
    have := mul_le_mul_of_nonneg_left (hprob z w hzw hpz) hU.le
    calc _ ≤ U * (256 * ((Δ : ℝ) + 1) ^ 2 / U ^ 2) + U⁻¹ := by linarith
      _ = B := by rw [hB]; field_simp
  have hqf : qf (tagMat s (cutGraph G p) U) Φ ≤ qf (tagMat s G U) Φ + cutSize G p * (2 * B) := by
    rw [qf_tagMat, qf_tagMat]
    have hsum : (∑ x, ∑ y, ∑ σ, if G.Adj x y then ∑ c, hopTerm s x y σ Φ c else 0) -
        (∑ x, ∑ y, ∑ σ, if (cutGraph G p).Adj x y then ∑ c, hopTerm s x y σ Φ c else 0) ≤
        cutSize G p * (2 * B) := by
      have hsize : (cutSize G p : ℝ) * (2 * B) =
          ∑ x, ∑ y, ∑ _σ : Fin 2, if G.Adj x y ∧ ¬(p x ↔ p y) then B else 0 := by
        unfold cutSize
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases h : G.Adj x y ∧ ¬(p x ↔ p y) <;> simp [h]
      rw [hsize]
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        Finset.sum_le_sum fun σ _ => ?_
      have hadj : (cutGraph G p).Adj x y ↔ G.Adj x y ∧ (p x ↔ p y) := Iff.rfl
      by_cases hG : G.Adj x y
      · by_cases hc : (p x ↔ p y)
        · simp [hadj, hG, hc]
        · simpa [hadj, hG, hc] using hbond x y σ hG hc
      · simp [hadj, hG]
    linarith
  have hvar := bot_mul_nsq_le_real (tagMat s (cutGraph G p) U) P hΦ
  rw [h1, mul_one] at hvar
  have hfin : (cutSize G p : ℝ) * (2 * B) =
      2 * (256 * ((Δ : ℝ) + 1) ^ 2 + 1) * cutSize G p / U := by rw [hB]; ring
  rw [hmin, hfin] at hqf
  linarith

end HubbardCoexistence.Phys
