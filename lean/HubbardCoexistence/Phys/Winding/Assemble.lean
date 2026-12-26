-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Winding.TermMark
public import HubbardCoexistence.Phys.Winding.TermVac
public import HubbardCoexistence.Phys.Winding.TermDbl
public import HubbardCoexistence.Phys.Winding.TermCreate
public import HubbardCoexistence.Phys.Winding.TermJoin
public import HubbardCoexistence.Phys.Winding.TermRepl
import Mathlib

/-!
# The weighted form estimate for the hierarchy
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Wind

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma abs_amp (s : SignRule (V × Fin 2)) (S' : Conf V) (a b : V) (σ : Fin 2) :
    |amp s S' a b σ| = 1 := by
  have h1 : ∀ k i, |s.sgn k i| = 1 := fun k i => by
    rcases mul_self_eq_one_iff.mp (s.sq_one k i) with h | h <;> simp [h]
  unfold amp hopAmp
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun k _ => by rw [abs_mul, h1, h1, one_mul]

/-! ### The terms of `feed` -/

section Feed

variable (Ψ : Finset (V × V) → Finset V → Conf V → ℝ) (A : Finset (V × V)) (Y : Finset V)
  (S' : Conf V) (a b : V) (σ : Fin 2)

/-- Move of a designated vacancy. -/
def fVac : ℝ := ∑ p ∈ A, if p.2 = b ∧ Sgl S' a then
  Ψ (insert (p.1, a) (A.erase p)) Y (pre S' a b σ) else 0

/-- Move of a designated doublon. -/
def fDbl : ℝ := ∑ p ∈ A, if p.1 = a ∧ Sgl S' b then
  Ψ (insert (b, p.2) (A.erase p)) Y (pre S' a b σ) else 0

/-- Creation of a designated pair. -/
def fCre : ℝ := if (a, b) ∈ A then Ψ (A.erase (a, b)) Y (pre S' a b σ) else 0

/-- Joining of two designated pairs. -/
def fJoin : ℝ := ∑ p ∈ A, if Sgl S' a ∧ Sgl S' b then
  Ψ (insert (p.1, a) (insert (b, p.2) (A.erase p))) Y (pre S' a b σ) else 0

/-- Replacement of a mark. -/
def fRepl : ℝ := ∑ x ∈ Y, if Sgl S' a ∧ Sgl S' b then
  Ψ (insert (b, x) A) (insert a (Y.erase x)) (pre S' a b σ) else 0

omit [Fintype V] in
lemma feed_eq : feed Ψ A Y S' a b σ = fBg Ψ A Y S' a b σ + fMk Ψ A Y S' a b σ + fVac Ψ A Y S' a b σ +
    fDbl Ψ A Y S' a b σ + fCre Ψ A Y S' a b σ + (fJoin Ψ A Y S' a b σ + fRepl Ψ A Y S' a b σ) := by
  unfold feed fBg fMk fVac fDbl fCre fJoin fRepl pre
  by_cases h : Sgl S' a ∧ Sgl S' b
  · simp only [h, and_self, if_true]
  · simp only [h, if_false, Finset.sum_const_zero, add_zero]

end Feed

/-! ### Reordering the sums over hops -/

section Reorder

variable {X : Type*} [Fintype X]

omit [DecidableEq V] in
lemma pull (F : V → V → Fin 2 → X → ℝ) :
    ∑ a, ∑ b, ∑ σ, ∑ p, F a b σ p = ∑ p, ∑ a, ∑ b, ∑ σ, F a b σ p := by
  have h1 : ∀ a b, ∑ σ, ∑ p, F a b σ p = ∑ p, ∑ σ, F a b σ p := fun a b => Finset.sum_comm
  simp only [h1]
  have h2 : ∀ a, ∑ b, ∑ p, ∑ σ, F a b σ p = ∑ p, ∑ b, ∑ σ, F a b σ p := fun a => Finset.sum_comm
  simp only [h2]
  exact Finset.sum_comm

/-- The absolute value of a sum over designated objects, taken inside. -/
lemma pull_abs [DecidableEq X] (H : V → V → Fin 2 → Prop) [∀ a b σ, Decidable (H a b σ)]
    (T : Finset X) (Q : V → V → X → Prop) [∀ a b p, Decidable (Q a b p)] (g : V → V → Fin 2 → X → ℝ)
    {w : ℝ} (hw : 0 ≤ w) (c : ℝ) :
    ∑ a, ∑ b, ∑ σ, (if H a b σ then w * (|c| * |∑ p ∈ T, if Q a b p then g a b σ p else 0|) else 0) ≤
      ∑ p, ∑ a, ∑ b, ∑ σ, if H a b σ ∧ p ∈ T ∧ Q a b p then w * (|c| * |g a b σ p|) else 0 := by
  rw [← pull]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun σ _ => ?_
  by_cases hH : H a b σ
  · rw [if_pos hH]
    calc _ ≤ w * (|c| * ∑ p ∈ T, |if Q a b p then g a b σ p else 0|) := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p ∈ T, w * (|c| * |if Q a b p then g a b σ p else 0|) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ p, if p ∈ T then w * (|c| * |if Q a b p then g a b σ p else 0|) else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = _ := by
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases h1 : p ∈ T <;> by_cases h2 : Q a b p <;> simp [hH, h1, h2]
  · rw [if_neg hH]
    exact Finset.sum_nonneg fun p _ => by rw [if_neg fun h => hH h.1]

end Reorder

section Conv

variable (G : SimpleGraph V) [DecidableRel G.Adj] {K : V → V → ℝ} (hK : ∀ a b, 0 < K a b)
  (Ψ : Finset (V × V) → Finset V → Conf V → ℝ) (A : Finset (V × V)) (Y : Finset V) (S' : Conf V)

lemma conv_mark (K : V → V → ℝ) :
    ∑ a, ∑ b, ∑ σ : Fin 2, (if HopOK G S' a b σ then
      wC K A Y b * (|Ψ A Y S'| * |fMk Ψ A Y S' a b σ|) else 0) =
    ∑ l : V × V × Fin 2, (if HopOK G S' l.1 l.2.1 l.2.2 ∧ l.2.1 ∈ Y ∧ Sgl S' l.1 then
      wC K A Y l.2.1 * (|Ψ A Y S'| *
        |Ψ A (insert l.1 (Y.erase l.2.1)) (pre S' l.1 l.2.1 l.2.2)|) else 0) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun σ _ => ?_
  unfold fMk
  by_cases h1 : HopOK G S' a b σ <;> by_cases h2 : b ∈ Y ∧ Sgl S' a <;> simp [h1, h2]

include hK

lemma conv_vac :
    ∑ a, ∑ b, ∑ σ : Fin 2, (if HopOK G S' a b σ then
      wA K A Y * (|Ψ A Y S'| * |fVac Ψ A Y S' a b σ|) else 0) ≤
    ∑ l : (V × V) × V × Fin 2, (if HopOK G S' l.2.1 l.1.2 l.2.2 ∧ l.1 ∈ A ∧ Sgl S' l.2.1 then
      wA K A Y * (|Ψ A Y S'| * |Ψ (insert (l.1.1, l.2.1) (A.erase l.1)) Y
        (pre S' l.2.1 l.1.2 l.2.2)|) else 0) := by
  unfold fVac
  refine (pull_abs (fun a b σ => HopOK G S' a b σ) A (fun a b p => p.2 = b ∧ Sgl S' a)
    (fun a b σ p => Ψ (insert (p.1, a) (A.erase p)) Y (pre S' a b σ)) (wA_nonneg hK A Y) _).trans
    (le_of_eq ?_)
  rw [Fintype.sum_prod_type (α₁ := V × V)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single p.2]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [true_and]
  · intro b _ hb
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [if_neg fun h => hb h.2.2.1.symm]
  · simp

lemma conv_dbl :
    ∑ a, ∑ b, ∑ σ : Fin 2, (if HopOK G S' a b σ then
      wA K A Y * (|Ψ A Y S'| * |fDbl Ψ A Y S' a b σ|) else 0) ≤
    ∑ l : (V × V) × V × Fin 2, (if HopOK G S' l.1.1 l.2.1 l.2.2 ∧ l.1 ∈ A ∧ Sgl S' l.2.1 then
      wA K A Y * (|Ψ A Y S'| * |Ψ (insert (l.2.1, l.1.2) (A.erase l.1)) Y
        (pre S' l.1.1 l.2.1 l.2.2)|) else 0) := by
  unfold fDbl
  refine (pull_abs (fun a b σ => HopOK G S' a b σ) A (fun a b p => p.1 = a ∧ Sgl S' b)
    (fun a b σ p => Ψ (insert (b, p.2) (A.erase p)) Y (pre S' a b σ)) (wA_nonneg hK A Y) _).trans
    (le_of_eq ?_)
  rw [Fintype.sum_prod_type (α₁ := V × V)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun σ _ => ?_
    simp only [true_and]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun σ _ => ?_
    rw [if_neg fun h => ha h.2.2.1.symm]
  · simp

omit hK in
lemma conv_create (K : V → V → ℝ) :
    ∑ a, ∑ b, ∑ σ : Fin 2, (if HopOK G S' a b σ then
      wA K A Y * (|Ψ A Y S'| * |fCre Ψ A Y S' a b σ|) else 0) =
    ∑ l : (V × V) × Fin 2, (if HopOK G S' l.1.1 l.1.2 l.2 ∧ l.1 ∈ A then
      wA K A Y * (|Ψ A Y S'| * |Ψ (A.erase l.1) Y (pre S' l.1.1 l.1.2 l.2)|) else 0) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun σ _ => ?_
  unfold fCre
  by_cases h1 : HopOK G S' a b σ <;> by_cases h2 : (a, b) ∈ A <;> simp [h1, h2]

lemma conv_join :
    ∑ a, ∑ b, ∑ σ : Fin 2, (if HopOK G S' a b σ then
      wA K A Y * (|Ψ A Y S'| * |fJoin Ψ A Y S' a b σ|) else 0) ≤
    ∑ l : (V × V) × V × V × Fin 2, (if HopOK G S' l.2.1 l.2.2.1 l.2.2.2 ∧ l.1 ∈ A ∧
        Sgl S' l.2.1 ∧ Sgl S' l.2.2.1 then
      wA K A Y * (|Ψ A Y S'| * |Ψ (insert (l.1.1, l.2.1) (insert (l.2.2.1, l.1.2) (A.erase l.1))) Y
        (pre S' l.2.1 l.2.2.1 l.2.2.2)|) else 0) := by
  unfold fJoin
  refine (pull_abs (fun a b σ => HopOK G S' a b σ) A (fun a b _ => Sgl S' a ∧ Sgl S' b)
    (fun a b σ p => Ψ (insert (p.1, a) (insert (b, p.2) (A.erase p))) Y (pre S' a b σ))
    (wA_nonneg hK A Y) _).trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type (α₁ := V × V)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]

lemma conv_repl :
    ∑ a, ∑ b, ∑ σ : Fin 2, (if HopOK G S' a b σ then
      wA K A Y * (|Ψ A Y S'| * |fRepl Ψ A Y S' a b σ|) else 0) ≤
    ∑ l : V × V × V × Fin 2, (if HopOK G S' l.2.1 l.2.2.1 l.2.2.2 ∧ l.1 ∈ Y ∧
        Sgl S' l.2.1 ∧ Sgl S' l.2.2.1 then
      wA K A Y * (|Ψ A Y S'| * |Ψ (insert (l.2.2.1, l.1) A) (insert l.2.1 (Y.erase l.1))
        (pre S' l.2.1 l.2.2.1 l.2.2.2)|) else 0) := by
  unfold fRepl
  refine (pull_abs (fun a b σ => HopOK G S' a b σ) Y (fun a b _ => Sgl S' a ∧ Sgl S' b)
    (fun a b σ x => Ψ (insert (b, x) A) (insert a (Y.erase x)) (pre S' a b σ))
    (wA_nonneg hK A Y) _).trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]

end Conv

/-! ### The total -/

section Total

variable {G : SimpleGraph V} [DecidableRel G.Adj] {U C c E : ℝ} {K : V → V → ℝ} {h Δ : ℕ}
  {Ψ : Finset (V × V) → Finset V → Conf V → ℝ}

/-- All interaction terms at one place. -/
def rest (K : V → V → ℝ) (Ψ : Finset (V × V) → Finset V → Conf V → ℝ) (A : Finset (V × V))
    (Y : Finset V) (S' : Conf V) (a b : V) (σ : Fin 2) : ℝ :=
  wC K A Y b * (|Ψ A Y S'| * |fMk Ψ A Y S' a b σ|) +
  wA K A Y * (|Ψ A Y S'| * |fVac Ψ A Y S' a b σ|) +
  wA K A Y * (|Ψ A Y S'| * |fDbl Ψ A Y S' a b σ|) +
  wA K A Y * (|Ψ A Y S'| * |fCre Ψ A Y S' a b σ|) +
  wA K A Y * (|Ψ A Y S'| * |fJoin Ψ A Y S' a b σ|) +
  wA K A Y * (|Ψ A Y S'| * |fRepl Ψ A Y S' a b σ|)

omit [Fintype V] in
lemma feed_le (hK : ∀ a b, 0 < K a b) (s : SignRule (V × Fin 2)) (A : Finset (V × V)) (Y : Finset V)
    (S' : Conf V) (a b : V) (σ : Fin 2) :
    amp s S' a b σ * (wA K A Y * Ψ A Y S' * feed Ψ A Y S' a b σ) ≤
      amp s S' a b σ * (Ψ A Y S' * (wA K A Y * fBg Ψ A Y S' a b σ +
          (wA K A Y - wC K A Y b) * fMk Ψ A Y S' a b σ)) + rest K Ψ A Y S' a b σ := by
  have h1 := wA_nonneg hK A Y
  have h2 := wC_nonneg hK A Y b
  have key : ∀ w f : ℝ, 0 ≤ w → amp s S' a b σ * (w * (Ψ A Y S' * f)) ≤ w * (|Ψ A Y S'| * |f|) := by
    intro w f hw
    refine (le_abs_self _).trans (le_of_eq ?_)
    rw [abs_mul, abs_amp, one_mul, abs_mul, abs_mul, abs_of_nonneg hw]
  have k1 := key _ (fMk Ψ A Y S' a b σ) h2
  have k2 := key _ (fVac Ψ A Y S' a b σ) h1
  have k3 := key _ (fDbl Ψ A Y S' a b σ) h1
  have k4 := key _ (fCre Ψ A Y S' a b σ) h1
  have k5 := key _ (fJoin Ψ A Y S' a b σ) h1
  have k6 := key _ (fRepl Ψ A Y S' a b σ) h1
  rw [feed_eq]
  unfold rest
  linarith

/-- The interaction terms are bounded by the cost of the designated pairs. -/
lemma rest_total (k : Ker G C K) (hG : DegLe G Δ) (hU : 0 < U)
    (hΨ : ∀ A Y S, ¬Compat h A Y S → Ψ A Y S = 0) :
    ∑ A, ∑ Y, ∑ S', ∑ a, ∑ b, ∑ σ : Fin 2,
      (if HopOK G S' a b σ then rest K Ψ A Y S' a b σ else 0) ≤
    ∑ A, ∑ Y, ∑ S', ((3 * Δ + C * Δ + 2 * (C ^ 2 * Δ) + 3 * (U / 16) + 32 / U * (Δ * C ^ 3)) *
        (A.card : ℝ) + 16 / U * (Δ * C ^ 3) * (2 * h + 1)) * (wA K A Y * Ψ A Y S' ^ 2) := by
  let Φ : St V → ℝ := fun x => Ψ x.1 x.2.1 x.2.2
  have hΦ : ∀ x, Φ x ≠ 0 → Compat h x.1 x.2.1 x.2.2 := fun x h1 => by
    by_contra h2; exact h1 (hΨ _ _ _ h2)
  have t1 := term_mark k hG hΦ
  have t2 := term_vac k hG hΦ
  have t3 := term_dbl k hG hΦ
  have t4 := term_create k hG hU hΦ
  have t5 := term_join k hG hU hΦ
  have t6 := term_repl k hG hU hΦ
  have e1 : ∀ F : Finset (V × V) → Finset V → Conf V → ℝ,
      ∑ A, ∑ Y, ∑ S', F A Y S' = ∑ x : St V, F x.1 x.2.1 x.2.2 := fun F => by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Fintype.sum_prod_type]
  rw [e1, e1]
  have t0 := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) t5) t6
  simp only [← Finset.sum_add_distrib] at t0
  refine (Finset.sum_le_sum fun x _ => ?_).trans (t0.trans (le_of_eq
    (Finset.sum_congr rfl fun x _ => ?_)))
  · have s1 := (conv_mark G Ψ x.1 x.2.1 x.2.2 K).le
    have s2 := conv_vac G k.pos Ψ x.1 x.2.1 x.2.2
    have s3 := conv_dbl G k.pos Ψ x.1 x.2.1 x.2.2
    have s4 := (conv_create G Ψ x.1 x.2.1 x.2.2 K).le
    have s5 := conv_join G k.pos Ψ x.1 x.2.1 x.2.2
    have s6 := conv_repl G k.pos Ψ x.1 x.2.1 x.2.2
    refine le_trans (le_of_eq ?_)
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add s1 s2) s3) s4) s5) s6)
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun σ _ => ?_
    unfold rest
    split_ifs
    · rfl
    · simp
  · simp only [Φ, wS]
    ring

/-- The form estimate: the eigenvalue of the hierarchy is at least the tagged bottom, up to an error of
order `h / U`. -/
theorem hierarchy_bound (s : SignRule (V × Fin 2)) (k : Ker G C K) (hG : DegLe G Δ) (hU : 0 < U)
    (hΨ : ∀ A Y S, ¬Compat h A Y S → Ψ A Y S = 0) (hne : ∃ A Y S, Ψ A Y S ≠ 0)
    (heq : ∀ A Y S', Compat h A Y S' → E * Ψ A Y S' = U / 2 * defects S' * Ψ A Y S' -
      ∑ a : V, ∑ b : V, ∑ σ : Fin 2, if G.Adj a b ∧ (a, σ) ∈ S' ∧ (b, σ) ∉ S' then
        hopAmp s (a, σ) (b, σ) (hopTo (b, σ) (a, σ) S') * feed Ψ A Y S' a b σ else 0)
    (hc : 0 ≤ c) (h0 : 0 < h) (hh : h ≤ Fintype.card V)
    (hT : ∀ j < Fintype.card V, eTag G U (j + 1) ≤ eTag G U j + (U / 2 + c))
    (hbig : 3 * Δ + C * Δ + 2 * (C ^ 2 * Δ) + 3 * (U / 16) + 32 / U * (Δ * C ^ 3) + c ≤ U) :
    eTag G U h - 48 * (Δ * C ^ 3) * h / U ≤ E := by
  -- the squared norm is positive
  have hpos : 0 < ∑ A, ∑ Y, ∑ S, wA K A Y * Ψ A Y S ^ 2 := by
    obtain ⟨A, Y, S, h1⟩ := hne
    have hco : Compat h A Y S := by by_contra h2; exact h1 (hΨ _ _ _ h2)
    have hY : Y.Nonempty := Finset.card_pos.mp (hco.card ▸ h0)
    have hnn : ∀ A Y S, 0 ≤ wA K A Y * Ψ A Y S ^ 2 := fun A Y S =>
      mul_nonneg (wA_nonneg k.pos _ _) (sq_nonneg _)
    refine Finset.sum_pos' (fun A _ => Finset.sum_nonneg fun Y _ => Finset.sum_nonneg fun S _ =>
      hnn A Y S) ⟨A, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun Y _ => Finset.sum_nonneg fun S _ => hnn A Y S)
      ⟨Y, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun S _ => hnn A Y S) ⟨S, Finset.mem_univ _, ?_⟩
    exact mul_pos (wA_pos k.pos A hY) (by positivity)
  -- the eigenvalue equation at one place, tested with the weighted marginal
  have hpt : ∀ A Y S', U / 2 * defects S' * (wA K A Y * Ψ A Y S' ^ 2) - ∑ a, ∑ b, ∑ σ : Fin 2,
        (if HopOK G S' a b σ then amp s S' a b σ * (Ψ A Y S' * (wA K A Y * fBg Ψ A Y S' a b σ +
          (wA K A Y - wC K A Y b) * fMk Ψ A Y S' a b σ)) else 0) ≤
      E * (wA K A Y * Ψ A Y S' ^ 2) + ∑ a, ∑ b, ∑ σ : Fin 2,
        (if HopOK G S' a b σ then rest K Ψ A Y S' a b σ else 0) := by
    intro A Y S'
    by_cases hco : Compat h A Y S'
    · have e1 : E * (wA K A Y * Ψ A Y S' ^ 2) = U / 2 * defects S' * (wA K A Y * Ψ A Y S' ^ 2) -
          ∑ a, ∑ b, ∑ σ : Fin 2, (if HopOK G S' a b σ then
            amp s S' a b σ * (wA K A Y * Ψ A Y S' * feed Ψ A Y S' a b σ) else 0) := by
        have e2 : ∑ a, ∑ b, ∑ σ : Fin 2, (if HopOK G S' a b σ then
            amp s S' a b σ * (wA K A Y * Ψ A Y S' * feed Ψ A Y S' a b σ) else 0) =
            wA K A Y * Ψ A Y S' * ∑ a : V, ∑ b : V, ∑ σ : Fin 2,
              if G.Adj a b ∧ (a, σ) ∈ S' ∧ (b, σ) ∉ S' then
                hopAmp s (a, σ) (b, σ) (hopTo (b, σ) (a, σ) S') * feed Ψ A Y S' a b σ else 0 := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun σ _ => ?_
          by_cases h1 : HopOK G S' a b σ
          · have h2 : G.Adj a b ∧ (a, σ) ∈ S' ∧ (b, σ) ∉ S' := h1
            rw [if_pos h1, if_pos h2]
            unfold amp pre
            ring
          · have h2 : ¬(G.Adj a b ∧ (a, σ) ∈ S' ∧ (b, σ) ∉ S') := h1
            rw [if_neg h1, if_neg h2, mul_zero]
        rw [e2]
        linear_combination (wA K A Y * Ψ A Y S') * heq A Y S' hco
      have e3 : ∑ a, ∑ b, ∑ σ : Fin 2, (if HopOK G S' a b σ then
            amp s S' a b σ * (wA K A Y * Ψ A Y S' * feed Ψ A Y S' a b σ) else 0) ≤
          ∑ a, ∑ b, ∑ σ : Fin 2,
            (if HopOK G S' a b σ then amp s S' a b σ * (Ψ A Y S' * (wA K A Y * fBg Ψ A Y S' a b σ +
              (wA K A Y - wC K A Y b) * fMk Ψ A Y S' a b σ)) else 0) + ∑ a, ∑ b, ∑ σ : Fin 2,
            (if HopOK G S' a b σ then rest K Ψ A Y S' a b σ else 0) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun σ _ => ?_
        split_ifs
        · exact feed_le k.pos s A Y S' a b σ
        · simp
      linarith
    · have h1 := hΨ A Y S' hco
      have h2 : ∀ a b σ, rest K Ψ A Y S' a b σ = 0 := fun a b σ => by unfold rest; simp [h1]
      simp [h1, h2]
  have hsum : ∑ A, ∑ Y, ∑ S', (U / 2 * defects S' * (wA K A Y * Ψ A Y S' ^ 2) -
        ∑ a, ∑ b, ∑ σ : Fin 2, (if HopOK G S' a b σ then
          amp s S' a b σ * (Ψ A Y S' * (wA K A Y * fBg Ψ A Y S' a b σ +
            (wA K A Y - wC K A Y b) * fMk Ψ A Y S' a b σ)) else 0)) ≤
      E * ∑ A, ∑ Y, ∑ S, wA K A Y * Ψ A Y S ^ 2 + ∑ A, ∑ Y, ∑ S', ∑ a, ∑ b, ∑ σ : Fin 2,
        (if HopOK G S' a b σ then rest K Ψ A Y S' a b σ else 0) := by
    simp only [Finset.mul_sum (s := (Finset.univ : Finset (Finset (V × V)))),
      Finset.mul_sum (s := (Finset.univ : Finset (Finset V))),
      Finset.mul_sum (s := (Finset.univ : Finset (Conf V)))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun Y _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun S' _ => hpt A Y S'
  have hbg := bg_total s k hΨ hc hh hT
  have hre := rest_total k hG hU hΨ
  have hQ : 0 ≤ Δ * C ^ 3 := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg k.C_pos.le _)
  have hfin : (eTag G U h - 48 * (Δ * C ^ 3) * h / U) * ∑ A, ∑ Y, ∑ S, wA K A Y * Ψ A Y S ^ 2 ≤
      E * ∑ A, ∑ Y, ∑ S, wA K A Y * Ψ A Y S ^ 2 := by
    have h1 : ∑ A, ∑ Y, ∑ S, (eTag G U h - 48 * (Δ * C ^ 3) * h / U) * (wA K A Y * Ψ A Y S ^ 2) +
        ∑ A, ∑ Y, ∑ S', ((3 * Δ + C * Δ + 2 * (C ^ 2 * Δ) + 3 * (U / 16) + 32 / U * (Δ * C ^ 3)) *
          (A.card : ℝ) + 16 / U * (Δ * C ^ 3) * (2 * h + 1)) * (wA K A Y * Ψ A Y S' ^ 2) ≤
        ∑ A, ∑ Y, ∑ S, (eTag G U h + (U - c) * A.card) * (wA K A Y * Ψ A Y S ^ 2) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun S _ => ?_
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (wA_nonneg k.pos _ _) (sq_nonneg _))
      have hA : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
      have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast h0
      have h2 : 16 / U * (Δ * C ^ 3) * (2 * h + 1) ≤ 48 * (Δ * C ^ 3) * h / U := by
        have : 48 * (Δ * C ^ 3) * h / U = 16 / U * (Δ * C ^ 3) * (3 * h) := by ring
        rw [this]
        refine mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) hQ)
      have h3 := mul_le_mul_of_nonneg_right hbig hA
      nlinarith
    have h2 : ∑ A, ∑ Y, ∑ S, (eTag G U h - 48 * (Δ * C ^ 3) * h / U) * (wA K A Y * Ψ A Y S ^ 2) =
        (eTag G U h - 48 * (Δ * C ^ 3) * h / U) * ∑ A, ∑ Y, ∑ S, wA K A Y * Ψ A Y S ^ 2 := by
      simp only [Finset.mul_sum]
    linarith
  exact le_of_mul_le_mul_right hfin hpos

end Total

end HubbardCoexistence.Phys.Wind
