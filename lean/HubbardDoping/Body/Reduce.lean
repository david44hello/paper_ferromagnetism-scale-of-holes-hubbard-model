-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Body.Bonds

/-! # The sum over all bonds -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Body

open scoped BigOperators ComplexConjugate Matrix
open MeasureTheory Classical HubbardDoping.Spin

variable {d L : ℕ} [NeZero L]

/-- The kinetic energy `⟨K⟩ = ∑_i 𝒦_i` of equation (2.1), for a state that is given by a function `f` on the sets of
holes and a sign rule. -/
def kinSum (sg : Tor d L → Tor d L → ℝ) (f : Finset (Tor d L) → Cfg (Tor d L) → ℂ) : ℝ :=
  ∑ Y : Finset (Tor d L), ∑ a, ∑ x, sqn (hopVec (amp sg f Y) a x)

/-- The expectation of the number of holes. -/
def holeSum (sg : Tor d L → Tor d L → ℝ) (f : Finset (Tor d L) → Cfg (Tor d L) → ℂ) : ℝ :=
  ∑ Y : Finset (Tor d L), ∑ x, sqn (amp sg f Y x)

/-- A sign rule. -/
def IsSignRule (sg : Tor d L → Tor d L → ℝ) : Prop :=
  (∀ z x, sg z x * sg z x = 1) ∧ ∀ z x, z ≠ x → sg x z = -sg z x

/-- **Lemma 2.1**: singlets near a hole cost kinetic energy, for every pair of offsets. -/
def LoopBound (d : ℕ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (b : ℕ) (sg : Tor d L → Tor d L → ℝ)
    (f : Finset (Tor d L) → Cfg (Tor d L) → ℂ) (u u' : Fin d → ℤ), 1 ≤ b → C * b ≤ L → IsSignRule sg →
    (∀ X, Dummy X (f X)) → (∀ j, |u j| ≤ b) → (∀ j, |u' j| ≤ b) → u ≠ 0 → u' ≠ 0 → u ≠ u' →
    ∑ Y : Finset (Tor d L), ∑ x : Tor d L, (if x + (fun j => (u j : ZMod L)) ∉ insert x Y ∧
        x + (fun j => (u' j : ZMod L)) ∉ insert x Y then
      pairE (x + fun j => (u j : ZMod L)) (x + fun j => (u' j : ZMod L)) (amp sg f Y x) else 0) ≤
      C * (b : ℝ) ^ 2 * kinSum sg f

/-- **Lemma 2.2**: two holes near each other cost kinetic energy. -/
def TwoHoleBound (d : ℕ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (b : ℕ) (sg : Tor d L → Tor d L → ℝ)
    (f : Finset (Tor d L) → Cfg (Tor d L) → ℂ), 1 ≤ b → C * b ≤ L → IsSignRule sg → (∀ X, Dummy X (f X)) →
    ∑ Y : Finset (Tor d L), ∑ x : Tor d L, (if ∃ z ∈ Y, Near b x z then sqn (amp sg f Y x) else 0) ≤
      C * (b : ℝ) ^ 2 * kinSum sg f

private def reduction_bondError (l : ℕ) (κ : ℝ) (Y : Finset (Tor d L))
    (g : Tor d L → Cfg (Tor d L) → ℂ) (a : Fin d) (x : Tor d L) : ℝ :=
  (κ ^ 2 + 1 / (l : ℝ) ^ d) *
    (sitePairs l Y x (x + Pi.single a 1) (g x) / (l : ℝ) ^ d +
      nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d)) +
    sqn (g x) / (l : ℝ) ^ (2 * d)

private def reduction_pairError (l : ℕ) (Y : Finset (Tor d L))
    (g : Tor d L → Cfg (Tor d L) → ℂ) (x : Tor d L) : ℝ :=
  (∑ a, (sitePairs l Y x (x + Pi.single a 1) (g x) +
    sitePairs l Y x (x - Pi.single a 1) (g x))) / (l : ℝ) ^ d +
    nearPairs l Y x (g x) / (l : ℝ) ^ (2 * d)

omit [NeZero L] in
private lemma reduction_amp_hole
    (sg : Tor d L → Tor d L → ℝ)
    (f : Finset (Tor d L) → Cfg (Tor d L) → ℂ)
    (hf : ∀ X, Dummy X (f X)) (Y : Finset (Tor d L)) :
    IsHoleFamily Y (amp sg f Y) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp [amp, hx]
  · intro x σ hσ
    by_cases hx : x ∈ Y
    · simp [amp, hx]
    · simp [amp, hx, hf (insert x Y) σ hσ]

private lemma reduction_sqn_nonneg (Ψ : Cfg (Tor d L) → ℂ) :
    0 ≤ sqn Ψ := by
  unfold sqn
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma reduction_pair_nonneg (p q : Tor d L)
    (Ψ : Cfg (Tor d L) → ℂ) : 0 ≤ pairE p q Ψ := by
  unfold pairE
  exact Finset.sum_nonneg fun _ _ =>
    div_nonneg (sq_nonneg _) (by norm_num)

private lemma reduction_site_nonneg (l : ℕ) (Y : Finset (Tor d L))
    (x y : Tor d L) (Ψ : Cfg (Tor d L) → ℂ) :
    0 ≤ sitePairs l Y x y Ψ := by
  unfold sitePairs
  apply Finset.sum_nonneg
  intro q hq
  split_ifs
  · exact reduction_pair_nonneg _ _ _
  · exact le_rfl

private lemma reduction_near_nonneg (l : ℕ) (Y : Finset (Tor d L))
    (x : Tor d L) (Ψ : Cfg (Tor d L) → ℂ) :
    0 ≤ nearPairs l Y x Ψ := by
  unfold nearPairs
  apply Finset.sum_nonneg
  intro p hp
  split_ifs
  · exact reduction_site_nonneg _ _ _ _ _
  · exact le_rfl

private lemma reduction_bondError_nonneg (l : ℕ) (κ : ℝ)
    (Y : Finset (Tor d L)) (g : Tor d L → Cfg (Tor d L) → ℂ)
    (a : Fin d) (x : Tor d L) :
    0 ≤ reduction_bondError l κ Y g a x := by
  have hs := reduction_site_nonneg l Y x (x + Pi.single a 1) (g x)
  have hn := reduction_near_nonneg l Y x (g x)
  have hq := reduction_sqn_nonneg (g x)
  unfold reduction_bondError
  positivity

private lemma reduction_kin_nonneg
    (sg : Tor d L → Tor d L → ℝ)
    (f : Finset (Tor d L) → Cfg (Tor d L) → ℂ) :
    0 ≤ kinSum sg f := by
  unfold kinSum
  exact Finset.sum_nonneg fun Y _ =>
    Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun x _ => reduction_sqn_nonneg _

private lemma reduction_hole_nonneg
    (sg : Tor d L → Tor d L → ℝ)
    (f : Finset (Tor d L) → Cfg (Tor d L) → ℂ) :
    0 ≤ holeSum sg f := by
  unfold holeSum
  exact Finset.sum_nonneg fun Y _ =>
    Finset.sum_nonneg fun x _ => reduction_sqn_nonneg _

private abbrev reduction_offsets (d l : ℕ) : Type :=
  Fin d → Fin (8 * l + 1)

private def reduction_offset {d : ℕ} (l : ℕ)
    (i : reduction_offsets d l) : Fin d → ℤ :=
  fun j => ((i j).val : ℤ) - ((4 * l : ℕ) : ℤ)

private lemma reduction_offset_bound (l : ℕ) (i : reduction_offsets d l)
    (j : Fin d) :
    |reduction_offset l i j| ≤ ((4 * l : ℕ) : ℤ) := by
  dsimp only [reduction_offset]
  have hi := (i j).isLt
  apply abs_le.mpr
  constructor <;> omega

private lemma reduction_offsets_card (l : ℕ) (hl : 1 ≤ l) :
    (Fintype.card (reduction_offsets d l) : ℝ) ≤
      (9 : ℝ) ^ d * (l : ℝ) ^ d := by
  have hcard :
      (Fintype.card (reduction_offsets d l) : ℝ) =
        (((8 * l + 1 : ℕ) : ℝ) ^ d) := by
    simp [reduction_offsets]
  have hlr : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hh : ((8 * l + 1 : ℕ) : ℝ) ≤ 9 * (l : ℝ) := by
    push_cast
    linarith
  calc
    _ = (((8 * l + 1 : ℕ) : ℝ) ^ d) := hcard
    _ ≤ (9 * (l : ℝ)) ^ d := by
      gcongr
    _ = (9 : ℝ) ^ d * (l : ℝ) ^ d := by rw [mul_pow]

omit [NeZero L] in
private lemma reduction_near_offset (l : ℕ) (x q : Tor d L)
    (h : Near (4 * l) x q) :
    ∃ i : reduction_offsets d l,
      x + (fun j => (reduction_offset l i j : ZMod L)) = q := by
  obtain ⟨u, hu, hq⟩ := h
  let i : reduction_offsets d l := fun j =>
    ⟨(u j + ((4 * l : ℕ) : ℤ)).toNat, by
      have hj := abs_le.mp (hu j)
      omega⟩
  have hi : reduction_offset l i = u := by
    funext j
    dsimp only [reduction_offset, i]
    have hj := abs_le.mp (hu j)
    omega
  refine ⟨i, ?_⟩
  rw [hi]
  exact hq.symm

private lemma reduction_sum_cover
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (p : β → α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hcover : ∀ a, f a ≠ 0 → ∃ b, p b = a) :
    (∑ a, f a) ≤ ∑ b, f (p b) := by
  have hpoint (a : α) :
      f a ≤ ∑ b : β, if p b = a then f a else 0 := by
    by_cases ha : f a = 0
    · simp [ha]
    · obtain ⟨b, hb⟩ := hcover a ha
      calc
        f a = (if p b = a then f a else 0) := by rw [ite_eq_left hb]
        _ ≤ ∑ b : β, if p b = a then f a else 0 := by
          exact Finset.single_le_sum
            (s := Finset.univ)
            (f := fun b' : β => if p b' = a then f a else 0)
            (fun b' _ => by
              split_ifs
              · exact hf a
              · exact le_rfl)
            (Finset.mem_univ b)
  calc
    (∑ a, f a) ≤ ∑ a : α, ∑ b : β, if p b = a then f a else 0 :=
      Finset.sum_le_sum fun a _ => hpoint a
    _ = ∑ b : β, ∑ a : α, if p b = a then f a else 0 :=
      Finset.sum_comm
    _ = ∑ b : β, f (p b) := by simp

private lemma reduction_near_sum (l : ℕ) (x : Tor d L)
    (F : Tor d L → ℝ) (hF : ∀ q, 0 ≤ F q) :
    (∑ q : Tor d L, if Near (4 * l) x q then F q else 0) ≤
      ∑ i : reduction_offsets d l,
        F (x + fun j => (reduction_offset l i j : ZMod L)) := by
  calc
    _ ≤ ∑ i : reduction_offsets d l,
        if Near (4 * l) x
            (x + fun j => (reduction_offset l i j : ZMod L)) then
          F (x + fun j => (reduction_offset l i j : ZMod L)) else 0 := by
      apply reduction_sum_cover
        (p := fun i : reduction_offsets d l =>
          x + fun j => (reduction_offset l i j : ZMod L))
      · intro q
        split_ifs
        · exact hF q
        · exact le_rfl
      · intro q hq
        have hn : Near (4 * l) x q := by
          by_contra hn
          exact hq (by simp [hn])
        exact reduction_near_offset l x q hn
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      split_ifs
      · exact le_rfl
      · exact hF _

private def reduction_loopTerm (Y : Finset (Tor d L)) (x : Tor d L)
    (u u' : Fin d → ℤ) (Ψ : Cfg (Tor d L) → ℂ) : ℝ :=
  if x + (fun j => (u j : ZMod L)) ∉ insert x Y ∧
      x + (fun j => (u' j : ZMod L)) ∉ insert x Y then
    pairE (x + fun j => (u j : ZMod L))
      (x + fun j => (u' j : ZMod L)) Ψ else 0

private lemma reduction_loopTerm_nonneg
    (Y : Finset (Tor d L)) (x : Tor d L)
    (u u' : Fin d → ℤ) (Ψ : Cfg (Tor d L) → ℂ) :
    0 ≤ reduction_loopTerm Y x u u' Ψ := by
  unfold reduction_loopTerm
  split_ifs
  · exact reduction_pair_nonneg _ _ _
  · exact le_rfl

private lemma reduction_site_offset_sum
    (l : ℕ) (Y : Finset (Tor d L)) (x : Tor d L)
    (u : Fin d → ℤ) (Ψ : Cfg (Tor d L) → ℂ) :
    sitePairs l Y x (x + fun j => (u j : ZMod L)) Ψ ≤
      ∑ i : reduction_offsets d l,
        reduction_loopTerm Y x u (reduction_offset l i) Ψ := by
  let y : Tor d L := x + fun j => (u j : ZMod L)
  let F : Tor d L → ℝ := fun q =>
    if y ≠ q ∧ y ∉ insert x Y ∧ q ∉ insert x Y then pairE y q Ψ else 0
  have hF (q : Tor d L) : 0 ≤ F q := by
    dsimp only [F]
    split_ifs
    · exact reduction_pair_nonneg _ _ _
    · exact le_rfl
  calc
    _ = ∑ q : Tor d L, if Near (4 * l) x q then F q else 0 := by
      unfold sitePairs
      apply Finset.sum_congr rfl
      intro q hq
      dsimp only [F, y]
      by_cases hn : Near (4 * l) x q <;>
        simp only [hn, and_true, and_false, ite_true, ite_false]
    _ ≤ ∑ i : reduction_offsets d l,
        F (x + fun j => (reduction_offset l i j : ZMod L)) :=
      reduction_near_sum l x F hF
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      let q : Tor d L := x + fun j => (reduction_offset l i j : ZMod L)
      change
        (if y ≠ q ∧ y ∉ insert x Y ∧ q ∉ insert x Y then
          pairE y q Ψ else 0) ≤
        (if y ∉ insert x Y ∧ q ∉ insert x Y then pairE y q Ψ else 0)
      by_cases h : y ≠ q ∧ y ∉ insert x Y ∧ q ∉ insert x Y
      · rw [ite_eq_left h, ite_eq_left ⟨h.2.1, h.2.2⟩]
      · rw [ite_eq_right h]
        split_ifs
        · exact reduction_pair_nonneg _ _ _
        · exact le_rfl

private lemma reduction_near_offset_sum
    (l : ℕ) (Y : Finset (Tor d L)) (x : Tor d L)
    (Ψ : Cfg (Tor d L) → ℂ) :
    nearPairs l Y x Ψ ≤
      ∑ i : reduction_offsets d l, ∑ i' : reduction_offsets d l,
        reduction_loopTerm Y x (reduction_offset l i) (reduction_offset l i') Ψ := by
  unfold nearPairs
  calc
    _ ≤ ∑ i : reduction_offsets d l,
        sitePairs l Y x
          (x + fun j => (reduction_offset l i j : ZMod L)) Ψ :=
      reduction_near_sum l x (fun q => sitePairs l Y x q Ψ)
        (fun q => reduction_site_nonneg l Y x q Ψ)
    _ ≤ _ :=
      Finset.sum_le_sum fun i _ =>
        reduction_site_offset_sum l Y x (reduction_offset l i) Ψ

omit [NeZero L] in
private lemma reduction_zero_offset :
    (fun j => ((0 : Fin d → ℤ) j : ZMod L)) = (0 : Tor d L) := by
  funext j
  simp

private lemma reduction_loop_degenerate
    (Y : Finset (Tor d L)) (x : Tor d L)
    (u u' : Fin d → ℤ) (Ψ : Cfg (Tor d L) → ℂ)
    (h : u = 0 ∨ u' = 0 ∨ u = u') :
    reduction_loopTerm Y x u u' Ψ = 0 := by
  rcases h with h | h | h
  · subst u
    have hx :
        x + (fun j => ((0 : Fin d → ℤ) j : ZMod L)) ∈ insert x Y := by
      rw [reduction_zero_offset, add_zero]
      exact Finset.mem_insert_self x Y
    unfold reduction_loopTerm
    exact ite_eq_right (fun hh => hh.1 hx)
  · subst u'
    have hx :
        x + (fun j => ((0 : Fin d → ℤ) j : ZMod L)) ∈ insert x Y := by
      rw [reduction_zero_offset, add_zero]
      exact Finset.mem_insert_self x Y
    unfold reduction_loopTerm
    exact ite_eq_right (fun hh => hh.2 hx)
  · subst u'
    simp [reduction_loopTerm, pairE, swapCfg]

private lemma reduction_sum_rotate
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (F : α → β → γ → ℝ) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ c, ∑ a, ∑ b, F a b c := by
  calc
    _ = ∑ a : α, ∑ c : γ, ∑ b : β, F a b c := by
      apply Finset.sum_congr rfl
      intro a ha
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private lemma reduction_loop_pair_sums
    (d : ℕ) (hd : 1 ≤ d) (hloop : LoopBound d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] (l : ℕ)
        (sg : Tor d L → Tor d L → ℝ)
        (f : Finset (Tor d L) → Cfg (Tor d L) → ℂ),
        5 ≤ l → C * l ≤ L → IsSignRule sg →
        (∀ X, Dummy X (f X)) →
        (∑ Y : Finset (Tor d L), ∑ a, ∑ x,
          sitePairs l Y x (x + Pi.single a 1) (amp sg f Y x)) ≤
          C * (l : ℝ) ^ d * ((l : ℝ) ^ 2 * kinSum sg f) ∧
        (∑ Y : Finset (Tor d L), ∑ a, ∑ x,
          sitePairs l Y x (x - Pi.single a 1) (amp sg f Y x)) ≤
          C * (l : ℝ) ^ d * ((l : ℝ) ^ 2 * kinSum sg f) ∧
        (∑ Y : Finset (Tor d L), ∑ x,
          nearPairs l Y x (amp sg f Y x)) ≤
          C * (l : ℝ) ^ (2 * d) * ((l : ℝ) ^ 2 * kinSum sg f) := by
  obtain ⟨A, hA, hbound⟩ := hloop
  let B : ℝ := 16 * A * (9 : ℝ) ^ d
  let D : ℝ := 16 * A * (9 : ℝ) ^ (2 * d)
  let C : ℝ := 1 + 4 * A + (d : ℝ) * B + D
  have hB : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hD : 0 ≤ D := by
    dsimp only [D]
    positivity
  have hdB : 0 ≤ (d : ℝ) * B := mul_nonneg (Nat.cast_nonneg d) hB
  have hCA : 4 * A ≤ C := by
    dsimp only [C]
    linarith
  have hCB : (d : ℝ) * B ≤ C := by
    dsimp only [C]
    linarith
  have hCD : D ≤ C := by
    dsimp only [C]
    linarith
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro L inst l sg f hl hL hsg hf
  have hl1 : 1 ≤ l := by omega
  have hAL : A * ((4 * l : ℕ) : ℝ) ≤ (L : ℝ) := by
    calc
      A * ((4 * l : ℕ) : ℝ) = (4 * A) * (l : ℝ) := by
        push_cast
        ring
      _ ≤ C * (l : ℝ) :=
        mul_le_mul_of_nonneg_right hCA (Nat.cast_nonneg l)
      _ ≤ (L : ℝ) := hL
  let X : ℝ := (l : ℝ) ^ 2 * kinSum sg f
  let n : ℝ := Fintype.card (reduction_offsets d l)
  have hX : 0 ≤ X := mul_nonneg (sq_nonneg _) (reduction_kin_nonneg sg f)
  have hn : 0 ≤ n := by
    dsimp only [n]
    positivity
  have hbase : 0 ≤ 16 * A * X := by positivity
  have hcard : n ≤ (9 : ℝ) ^ d * (l : ℝ) ^ d :=
    reduction_offsets_card l hl1
  have hbox : 0 ≤ (9 : ℝ) ^ d * (l : ℝ) ^ d := by positivity
  have hterm (u u' : Fin d → ℤ)
      (hu : ∀ j, |u j| ≤ ((4 * l : ℕ) : ℤ))
      (hu' : ∀ j, |u' j| ≤ ((4 * l : ℕ) : ℤ)) :
      (∑ Y : Finset (Tor d L), ∑ x : Tor d L,
        reduction_loopTerm Y x u u' (amp sg f Y x)) ≤ 16 * A * X := by
    by_cases hzero : u = 0 ∨ u' = 0 ∨ u = u'
    · have hz (Y : Finset (Tor d L)) (x : Tor d L) :
          reduction_loopTerm Y x u u' (amp sg f Y x) = 0 :=
        reduction_loop_degenerate Y x u u' (amp sg f Y x) hzero
      calc
        _ = 0 := by simp only [hz, Finset.sum_const_zero]
        _ ≤ 16 * A * X := hbase
    · have hu0 : u ≠ 0 := fun h => hzero (Or.inl h)
      have hu'0 : u' ≠ 0 := fun h => hzero (Or.inr (Or.inl h))
      have hne : u ≠ u' := fun h => hzero (Or.inr (Or.inr h))
      calc
        _ ≤ A * ((4 * l : ℕ) : ℝ) ^ 2 * kinSum sg f :=
          hbound L (4 * l) sg f u u' (by omega) hAL hsg hf hu hu' hu0 hu'0 hne
        _ = 16 * A * X := by
          dsimp only [X]
          push_cast
          ring
  have hrow (u : Fin d → ℤ)
      (hu : ∀ j, |u j| ≤ ((4 * l : ℕ) : ℤ)) :
      (∑ Y : Finset (Tor d L), ∑ x : Tor d L,
        ∑ i : reduction_offsets d l,
          reduction_loopTerm Y x u (reduction_offset l i) (amp sg f Y x)) ≤
        n * (16 * A * X) := by
    calc
      _ = ∑ i : reduction_offsets d l,
          ∑ Y : Finset (Tor d L), ∑ x : Tor d L,
            reduction_loopTerm Y x u (reduction_offset l i) (amp sg f Y x) :=
        reduction_sum_rotate _
      _ ≤ ∑ _i : reduction_offsets d l, 16 * A * X :=
        Finset.sum_le_sum fun i _ =>
          hterm u (reduction_offset l i) hu (reduction_offset_bound l i)
      _ = n * (16 * A * X) := by simp [n]
  have hs (u : Fin d → ℤ)
      (hu : ∀ j, |u j| ≤ ((4 * l : ℕ) : ℤ)) :
      (∑ Y : Finset (Tor d L), ∑ x : Tor d L,
        sitePairs l Y x (x + fun j => (u j : ZMod L)) (amp sg f Y x)) ≤
        B * (l : ℝ) ^ d * X := by
    calc
      _ ≤ ∑ Y : Finset (Tor d L), ∑ x : Tor d L,
          ∑ i : reduction_offsets d l,
            reduction_loopTerm Y x u (reduction_offset l i) (amp sg f Y x) :=
        Finset.sum_le_sum fun Y _ =>
          Finset.sum_le_sum fun x _ =>
            reduction_site_offset_sum l Y x u (amp sg f Y x)
      _ ≤ n * (16 * A * X) := hrow u hu
      _ ≤ ((9 : ℝ) ^ d * (l : ℝ) ^ d) * (16 * A * X) :=
        mul_le_mul_of_nonneg_right hcard hbase
      _ = B * (l : ℝ) ^ d * X := by
        dsimp only [B]
        ring
  have hsmall : (1 : ℤ) ≤ ((4 * l : ℕ) : ℤ) := by omega
  have hunit (a : Fin d) (z : ℤ)
      (hz : |z| ≤ ((4 * l : ℕ) : ℤ)) :
      ∀ j, |(Pi.single a z : Fin d → ℤ) j| ≤ ((4 * l : ℕ) : ℤ) := by
    intro j
    by_cases hj : a = j
    · subst j
      simpa using hz
    · simp [Ne.symm hj]
  have hplus (a : Fin d) :
      (fun j => ((Pi.single a (1 : ℤ) : Fin d → ℤ) j : ZMod L)) =
        (Pi.single a 1 : Tor d L) := by
    funext j
    by_cases hj : a = j
    · subst j
      simp
    · simp [Ne.symm hj]
  have hminus (a : Fin d) :
      (fun j => ((Pi.single a (-1 : ℤ) : Fin d → ℤ) j : ZMod L)) =
        -(Pi.single a 1 : Tor d L) := by
    funext j
    by_cases hj : a = j
    · subst j
      simp
    · simp [Ne.symm hj]
  have hp (a : Fin d) :
      (∑ Y : Finset (Tor d L), ∑ x : Tor d L,
        sitePairs l Y x (x + Pi.single a 1) (amp sg f Y x)) ≤
        B * (l : ℝ) ^ d * X := by
    simpa only [hplus a] using
      hs (Pi.single a (1 : ℤ)) (hunit a 1 (by simpa using hsmall))
  have hm (a : Fin d) :
      (∑ Y : Finset (Tor d L), ∑ x : Tor d L,
        sitePairs l Y x (x - Pi.single a 1) (amp sg f Y x)) ≤
        B * (l : ℝ) ^ d * X := by
    simpa only [hminus a, sub_eq_add_neg] using
      hs (Pi.single a (-1 : ℤ)) (hunit a (-1) (by simpa using hsmall))
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = ∑ a : Fin d, ∑ Y : Finset (Tor d L), ∑ x : Tor d L,
          sitePairs l Y x (x + Pi.single a 1) (amp sg f Y x) :=
        Finset.sum_comm
      _ ≤ ∑ _a : Fin d, B * (l : ℝ) ^ d * X :=
        Finset.sum_le_sum fun a _ => hp a
      _ = ((d : ℝ) * B) * (l : ℝ) ^ d * X := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ C * (l : ℝ) ^ d * X :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCB (pow_nonneg (Nat.cast_nonneg l) _)) hX
  · calc
      _ = ∑ a : Fin d, ∑ Y : Finset (Tor d L), ∑ x : Tor d L,
          sitePairs l Y x (x - Pi.single a 1) (amp sg f Y x) :=
        Finset.sum_comm
      _ ≤ ∑ _a : Fin d, B * (l : ℝ) ^ d * X :=
        Finset.sum_le_sum fun a _ => hm a
      _ = ((d : ℝ) * B) * (l : ℝ) ^ d * X := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ C * (l : ℝ) ^ d * X :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCB (pow_nonneg (Nat.cast_nonneg l) _)) hX
  · calc
      _ ≤ ∑ Y : Finset (Tor d L), ∑ x : Tor d L,
          ∑ i : reduction_offsets d l, ∑ i' : reduction_offsets d l,
            reduction_loopTerm Y x (reduction_offset l i)
              (reduction_offset l i') (amp sg f Y x) :=
        Finset.sum_le_sum fun Y _ =>
          Finset.sum_le_sum fun x _ =>
            reduction_near_offset_sum l Y x (amp sg f Y x)
      _ = ∑ i : reduction_offsets d l,
          ∑ Y : Finset (Tor d L), ∑ x : Tor d L,
            ∑ i' : reduction_offsets d l,
              reduction_loopTerm Y x (reduction_offset l i)
                (reduction_offset l i') (amp sg f Y x) :=
        reduction_sum_rotate _
      _ ≤ ∑ _i : reduction_offsets d l, n * (16 * A * X) :=
        Finset.sum_le_sum fun i _ =>
          hrow (reduction_offset l i) (reduction_offset_bound l i)
      _ = n * (n * (16 * A * X)) := by simp [n]
      _ ≤ ((9 : ℝ) ^ d * (l : ℝ) ^ d) *
          (((9 : ℝ) ^ d * (l : ℝ) ^ d) * (16 * A * X)) :=
        mul_le_mul hcard (mul_le_mul_of_nonneg_right hcard hbase)
          (mul_nonneg hn hbase) hbox
      _ = D * (l : ℝ) ^ (2 * d) * X := by
        simp only [D, show 2 * d = d + d by omega, pow_add]
        ring
      _ ≤ C * (l : ℝ) ^ (2 * d) * X :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCD (pow_nonneg (Nat.cast_nonneg l) _)) hX

private lemma reduction_loop_remainders
    (d : ℕ) (hd : 1 ≤ d) (hloop : LoopBound d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] (l : ℕ) (κ : ℝ)
        (sg : Tor d L → Tor d L → ℝ)
        (f : Finset (Tor d L) → Cfg (Tor d L) → ℂ),
        5 ≤ l → C * l ≤ L → IsSignRule sg →
        (∀ X, Dummy X (f X)) →
        (∑ Y : Finset (Tor d L), ∑ a, ∑ x,
          reduction_bondError l κ Y (amp sg f Y) a x) ≤
          C * ((κ ^ 2 + 1 / (l : ℝ) ^ d) * (l : ℝ) ^ 2 * kinSum sg f +
            holeSum sg f / (l : ℝ) ^ (2 * d)) ∧
        (∑ Y : Finset (Tor d L), ∑ x,
          reduction_pairError l Y (amp sg f Y) x) ≤
          C * (l : ℝ) ^ 2 * kinSum sg f := by
  obtain ⟨Cp, hCp, hraw⟩ := reduction_loop_pair_sums d hd hloop
  let D : ℝ := d
  let C : ℝ := 1 + Cp + 3 * Cp + (D + 1) * Cp + D
  have hD : 0 ≤ D := by
    dsimp only [D]
    positivity
  have hDCp : 0 ≤ D * Cp := mul_nonneg hD hCp.le
  have hCA : Cp ≤ C := by
    dsimp only [C]
    nlinarith
  have hCB : (D + 1) * Cp ≤ C := by
    dsimp only [C]
    nlinarith
  have hCD : D ≤ C := by
    dsimp only [C]
    nlinarith
  have hCP : 3 * Cp ≤ C := by
    dsimp only [C]
    nlinarith
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro L inst l κ sg f hl hL hsg hf
  have hCpL : Cp * (l : ℝ) ≤ (L : ℝ) :=
    (mul_le_mul_of_nonneg_right hCA (Nat.cast_nonneg l)).trans hL
  obtain ⟨hp, hq, hn⟩ := hraw L l sg f hl hCpL hsg hf
  have hlr : 0 < (l : ℝ) := by
    exact_mod_cast (show 0 < l by omega)
  let m : ℝ := (l : ℝ) ^ d
  let n : ℝ := (l : ℝ) ^ (2 * d)
  let X : ℝ := (l : ℝ) ^ 2 * kinSum sg f
  let Z : ℝ := holeSum sg f / n
  let P : ℝ := ∑ Y : Finset (Tor d L), ∑ a, ∑ x,
    sitePairs l Y x (x + Pi.single a 1) (amp sg f Y x)
  let Q : ℝ := ∑ Y : Finset (Tor d L), ∑ a, ∑ x,
    sitePairs l Y x (x - Pi.single a 1) (amp sg f Y x)
  let N : ℝ := ∑ Y : Finset (Tor d L), ∑ x,
    nearPairs l Y x (amp sg f Y x)
  have hm : 0 < m := pow_pos hlr _
  have hnpos : 0 < n := pow_pos hlr _
  have hK := reduction_kin_nonneg sg f
  have hH := reduction_hole_nonneg sg f
  have hX : 0 ≤ X := mul_nonneg (sq_nonneg _) hK
  have hZ : 0 ≤ Z := div_nonneg hH hnpos.le
  have hP : P ≤ Cp * m * X := hp
  have hQ : Q ≤ Cp * m * X := hq
  have hN : N ≤ Cp * n * X := hn
  have hPm : P / m ≤ Cp * X := by
    apply (div_le_iff₀ hm).2
    calc
      P ≤ Cp * m * X := hP
      _ = (Cp * X) * m := by ring
  have hQm : Q / m ≤ Cp * X := by
    apply (div_le_iff₀ hm).2
    calc
      Q ≤ Cp * m * X := hQ
      _ = (Cp * X) * m := by ring
  have hNn : N / n ≤ Cp * X := by
    apply (div_le_iff₀ hnpos).2
    calc
      N ≤ Cp * n * X := hN
      _ = (Cp * X) * n := by ring
  have hrepeat (F : Finset (Tor d L) → Tor d L → ℝ) :
      (∑ Y : Finset (Tor d L), ∑ _a : Fin d, ∑ x, F Y x) =
        D * (∑ Y : Finset (Tor d L), ∑ x, F Y x) := by
    rw [Finset.sum_comm]
    simp [D]
  have hE :
      (∑ Y : Finset (Tor d L), ∑ a, ∑ x,
        reduction_bondError l κ Y (amp sg f Y) a x) =
      (κ ^ 2 + 1 / m) * (P / m + D * (N / n)) + D * Z := by
    calc
      _ = (κ ^ 2 + 1 / m) *
          (P / m +
            (∑ Y : Finset (Tor d L), ∑ _a : Fin d, ∑ x,
              nearPairs l Y x (amp sg f Y x) / n)) +
          (∑ Y : Finset (Tor d L), ∑ _a : Fin d, ∑ x,
            sqn (amp sg f Y x) / n) := by
        simp only [reduction_bondError, P, m, n, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
      _ = _ := by
        rw [hrepeat, hrepeat]
        simp only [N, Z, holeSum, Finset.sum_div]
  have hsites :
      (∑ Y : Finset (Tor d L), ∑ x : Tor d L, ∑ a : Fin d,
        (sitePairs l Y x (x + Pi.single a 1) (amp sg f Y x) +
          sitePairs l Y x (x - Pi.single a 1) (amp sg f Y x))) = P + Q := by
    calc
      _ = ∑ Y : Finset (Tor d L), ∑ a : Fin d, ∑ x : Tor d L,
          (sitePairs l Y x (x + Pi.single a 1) (amp sg f Y x) +
            sitePairs l Y x (x - Pi.single a 1) (amp sg f Y x)) := by
        apply Finset.sum_congr rfl
        intro Y hY
        rw [Finset.sum_comm]
      _ = P + Q := by
        simp only [P, Q, Finset.sum_add_distrib]
  have hinner :
      P / m + D * (N / n) ≤ (D + 1) * Cp * X := by
    calc
      _ ≤ Cp * X + D * (Cp * X) :=
        add_le_add hPm (mul_le_mul_of_nonneg_left hNn hD)
      _ = _ := by ring
  have hk : 0 ≤ κ ^ 2 + 1 / m := by positivity
  refine ⟨?_, ?_⟩
  · calc
      _ = (κ ^ 2 + 1 / m) * (P / m + D * (N / n)) + D * Z := hE
      _ ≤ (κ ^ 2 + 1 / m) * ((D + 1) * Cp * X) + D * Z :=
        add_le_add (mul_le_mul_of_nonneg_left hinner hk) le_rfl
      _ = ((D + 1) * Cp) * ((κ ^ 2 + 1 / m) * X) + D * Z := by ring
      _ ≤ C * ((κ ^ 2 + 1 / m) * X) + C * Z :=
        add_le_add
          (mul_le_mul_of_nonneg_right hCB (mul_nonneg hk hX))
          (mul_le_mul_of_nonneg_right hCD hZ)
      _ = C * ((κ ^ 2 + 1 / (l : ℝ) ^ d) * (l : ℝ) ^ 2 * kinSum sg f +
          holeSum sg f / (l : ℝ) ^ (2 * d)) := by
        dsimp only [X, Z, m, n]
        ring
  · calc
      _ = (∑ Y : Finset (Tor d L), ∑ x : Tor d L, ∑ a : Fin d,
          (sitePairs l Y x (x + Pi.single a 1) (amp sg f Y x) +
            sitePairs l Y x (x - Pi.single a 1) (amp sg f Y x))) / m +
          N / n := by
        simp only [reduction_pairError, m, n, N,
          Finset.sum_add_distrib, Finset.sum_div, add_div]
      _ = (P + Q) / m + N / n := by rw [hsites]
      _ = P / m + Q / m + N / n := by rw [add_div]
      _ ≤ Cp * X + Cp * X + Cp * X :=
        add_le_add (add_le_add hPm hQm) hNn
      _ = (3 * Cp) * X := by ring
      _ ≤ C * X := mul_le_mul_of_nonneg_right hCP hX
      _ = C * (l : ℝ) ^ 2 * kinSum sg f := by
        dsimp only [X]
        ring

private lemma reduction_wall_average
    (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L)
    (F : Finset (Tor d L) → Fin d → Tor d L → ℝ)
    (hF : ∀ Y a x, 0 ≤ F Y a x) :
    ∃ v : Tor d L,
      (∑ Y : Finset (Tor d L), ∑ a, ∑ x,
        if cellIdx l v x = cellIdx l v (x + Pi.single a 1) then 0 else F Y a x) ≤
        (∑ Y : Finset (Tor d L), ∑ a, ∑ x, F Y a x) / (l : ℝ) := by
  let S : ℝ := ∑ Y : Finset (Tor d L), ∑ a, ∑ x, F Y a x
  let G (v : Tor d L) : ℝ :=
    ∑ Y : Finset (Tor d L), ∑ a, ∑ x,
      if cellIdx l v x = cellIdx l v (x + Pi.single a 1) then 0 else F Y a x
  change ∃ v : Tor d L, G v ≤ S / (l : ℝ)
  have hcard : (Fintype.card (Tor d L) : ℝ) = (L : ℝ) ^ d := by
    simp [Tor]
  have hsingle (Y : Finset (Tor d L)) (a : Fin d) (x : Tor d L) :
      (∑ v : Tor d L,
        if cellIdx l v x = cellIdx l v (x + Pi.single a 1) then 0 else F Y a x) ≤
        ((L : ℝ) ^ d / (l : ℝ)) * F Y a x := by
    calc
      _ = ∑ v ∈ (Finset.univ.filter fun v : Tor d L =>
          cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1)), F Y a x := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro v hv
        by_cases hc : cellIdx l v x = cellIdx l v (x + Pi.single a 1)
        · simp [hc]
        · simp [hc]
      _ = ((Finset.univ.filter fun v : Tor d L =>
          cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1)).card : ℝ) *
            F Y a x := by
        simp
      _ ≤ ((L : ℝ) ^ d / (l : ℝ)) * F Y a x :=
        mul_le_mul_of_nonneg_right (wall_fraction l hl hL x a) (hF Y a x)
  have htotal :
      (∑ v : Tor d L, G v) ≤
        (Fintype.card (Tor d L) : ℝ) * (S / (l : ℝ)) := by
    calc
      (∑ v : Tor d L, G v) =
          ∑ Y : Finset (Tor d L), ∑ a, ∑ x, ∑ v : Tor d L,
            if cellIdx l v x = cellIdx l v (x + Pi.single a 1) then 0
              else F Y a x := by
        dsimp only [G]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro Y hY
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_comm]
      _ ≤ ∑ Y : Finset (Tor d L), ∑ a, ∑ x,
          ((L : ℝ) ^ d / (l : ℝ)) * F Y a x :=
        Finset.sum_le_sum fun Y _ =>
          Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum fun x _ => hsingle Y a x
      _ = ((L : ℝ) ^ d / (l : ℝ)) * S := by
        simp only [S, Finset.mul_sum]
      _ = (Fintype.card (Tor d L) : ℝ) * (S / (l : ℝ)) := by
        rw [hcard]
        ring
  by_contra hn
  have hstrict (v : Tor d L) : S / (l : ℝ) < G v :=
    lt_of_not_ge fun hv => hn ⟨v, hv⟩
  have hsumlt :
      (Fintype.card (Tor d L) : ℝ) * (S / (l : ℝ)) <
        ∑ v : Tor d L, G v := by
    calc
      _ = ∑ _v : Tor d L, S / (l : ℝ) := by simp
      _ < ∑ v : Tor d L, G v := by
        apply Finset.sum_lt_sum
        · intro v hv
          exact (hstrict v).le
        · exact ⟨(0 : Tor d L), Finset.mem_univ _, hstrict 0⟩
  exact (not_lt_of_ge htotal) hsumlt

private lemma reduction_weighted_bond
    (l : ℕ) (v : Tor d L) (κ w C : ℝ) (Y : Finset (Tor d L))
    (g : Tor d L → Cfg (Tor d L) → ℂ) (a : Fin d) (x : Tor d L)
    (hl : 1 ≤ l) (hL : 4 ≤ L) (hg : IsHoleFamily Y g)
    (hC : 0 ≤ C) (hw : 0 < w) (hw' : w ≤ 1)
    (hwi : Integrable (fun ω => if weakBond l v κ ω Y a x then
      ‖amplAt l v Y g ω (x + Pi.single a 1) -
        bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0)
      (allMeasure _ _))
    (hwb : (∫ ω, (if weakBond l v κ ω Y a x then
      ‖amplAt l v Y g ω (x + Pi.single a 1) -
        bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0)
      ∂allMeasure _ _) ≤
      if cellIdx l v x = cellIdx l v (x + Pi.single a 1) then 0 else
        2 * sqn (hopVec g a x) + C * reduction_bondError l κ Y g a x) :
    (∫ ω, (if freeBond l v ω a x then (1 : ℝ)
      else if weakBond l v κ ω Y a x then w / 2 else 0) *
      ‖amplAt l v Y g ω (x + Pi.single a 1) -
        bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2
      ∂allMeasure _ _) ≤
      sqn (hopVec g a x) + C * w *
        (if cellIdx l v x = cellIdx l v (x + Pi.single a 1) then 0
          else reduction_bondError l κ Y g a x) := by
  let N : (Tor d L → Label (Tor d L)) → ℝ := fun ω =>
    ‖amplAt l v Y g ω (x + Pi.single a 1) -
      bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2
  let F : (Tor d L → Label (Tor d L)) → ℝ := fun ω =>
    if freeBond l v ω a x then N ω else 0
  let W : (Tor d L → Label (Tor d L)) → ℝ := fun ω =>
    if weakBond l v κ ω Y a x then N ω else 0
  have hfree := free_bond l hl hL v Y g hg a x
  have hFi : Integrable F (allMeasure _ _) := hfree.1
  have hWi : Integrable W (allMeasure _ _) := hwi
  have hFb : (∫ ω, F ω ∂allMeasure _ _) ≤
      if cellIdx l v x = cellIdx l v (x + Pi.single a 1) then
        sqn (hopVec g a x) else 0 := hfree.2
  have hWb : (∫ ω, W ω ∂allMeasure _ _) ≤
      if cellIdx l v x = cellIdx l v (x + Pi.single a 1) then 0 else
        2 * sqn (hopVec g a x) + C * reduction_bondError l κ Y g a x := hwb
  change (∫ ω, (if freeBond l v ω a x then (1 : ℝ)
    else if weakBond l v κ ω Y a x then w / 2 else 0) * N ω
    ∂allMeasure _ _) ≤ _
  have hsplit :
      (fun ω => (if freeBond l v ω a x then (1 : ℝ)
        else if weakBond l v κ ω Y a x then w / 2 else 0) * N ω) =
      (fun ω => F ω + (w / 2) * W ω) := by
    funext ω
    by_cases hf : freeBond l v ω a x
    · have hn : ¬weakBond l v κ ω Y a x := fun hh => hh.1 hf.1
      simp [F, W, hf, hn]
    · by_cases hh : weakBond l v κ ω Y a x
      · simp [F, W, hf, hh]
      · simp [F, W, hf, hh]
  rw [hsplit, integral_add hFi (hWi.const_mul (w / 2)), integral_const_mul]
  refine le_trans
    (add_le_add hFb (mul_le_mul_of_nonneg_left hWb (by positivity))) ?_
  by_cases hc : cellIdx l v x = cellIdx l v (x + Pi.single a 1)
  · simp [hc]
  · simp only [hc, ite_false]
    have hs := reduction_sqn_nonneg (hopVec g a x)
    have he := reduction_bondError_nonneg l κ Y g a x
    have hp : 0 ≤ C * w * reduction_bondError l κ Y g a x :=
      mul_nonneg (mul_nonneg hC hw.le) he
    have hhop := mul_le_mul_of_nonneg_right hw' hs
    nlinarith

private lemma reduction_marked_arithmetic
    (t p X Z A B M k C : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (hk : 0 < k) (hk' : k ≤ 1)
    (ht : t ≤ 16 * A * X) (hp : p ≤ B * X)
    (hC : 16 * A + M * (B + 1) ≤ C) :
    t + M / k * (p + Z) ≤ C / k * (X + Z) := by
  have hMk : 0 ≤ M / k := div_nonneg hM hk.le
  calc
    t + M / k * (p + Z) ≤
        16 * A * X + M / k * (B * X + Z) :=
      add_le_add ht
        (mul_le_mul_of_nonneg_left (add_le_add hp le_rfl) hMk)
    _ ≤ (16 * A * X) / k + M / k * (B * X + Z) := by
      have hdiv : 16 * A * X ≤ (16 * A * X) / k := by
        apply (le_div_iff₀ hk).2
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left hk' (by positivity : 0 ≤ 16 * A * X))
      exact add_le_add hdiv le_rfl
    _ = (16 * A * X + M * (B * X + Z)) / k := by ring
    _ ≤ ((16 * A + M * (B + 1)) * (X + Z)) / k := by
      apply div_le_div_of_nonneg_right _ hk.le
      nlinarith [mul_nonneg hA hZ, mul_nonneg hM hX,
        mul_nonneg hM (mul_nonneg hB hZ)]
    _ ≤ (C * (X + Z)) / k :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (add_nonneg hX hZ)) hk.le
    _ = C / k * (X + Z) := by ring

/-- Propositions 4.1 and 4.2, summed over all bonds, for a suitable translation of the cells. -/
theorem reduced_bound (d : ℕ) (hd : 1 ≤ d) (hloop : LoopBound d) (htwo : TwoHoleBound d) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (l : ℕ) (κ w : ℝ) (sg : Tor d L → Tor d L → ℝ)
      (f : Finset (Tor d L) → Cfg (Tor d L) → ℂ), 5 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 → 0 < w → w ≤ 1 → IsSignRule sg →
      (∀ X, Dummy X (f X)) → ∃ v : Tor d L,
      (∑ Y : Finset (Tor d L), ∑ a, ∑ x, ∫ ω, (if freeBond l v ω a x then (1 : ℝ) else if weakBond l v κ ω Y a x then w / 2 else 0) *
          ‖amplAt l v Y (amp sg f Y) ω (x + Pi.single a 1) - bondPhase l v ω a x * amplAt l v Y (amp sg f Y) ω x‖ ^ 2
            ∂allMeasure _ _) ≤
        kinSum sg f + C * w / l * ((κ ^ 2 + 1 / (l : ℝ) ^ d) * (l : ℝ) ^ 2 * kinSum sg f +
          holeSum sg f / (l : ℝ) ^ (2 * d)) ∧
      (∑ Y : Finset (Tor d L), ∑ x, ∫ ω, (if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1) then
          ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2 else 0) ∂allMeasure _ _) ≤
        C / κ ^ 4 * ((l : ℝ) ^ 2 * kinSum sg f + holeSum sg f / (l : ℝ) ^ (2 * d)) := by
  obtain ⟨Cb, hCb, hbond⟩ := weak_bond d hd
  obtain ⟨Cm, hCm, hmark⟩ := marked_site d hd
  obtain ⟨Cl, hCl, hloops⟩ := reduction_loop_remainders d hd hloop
  obtain ⟨Ct, hCt, htw⟩ := htwo
  let C : ℝ := 16 + Cl + 4 * Ct + Cb * Cl + (16 * Ct + Cm * (Cl + 1))
  have hprod : 0 ≤ Cb * Cl := mul_nonneg hCb.le hCl.le
  have hmarkprod : 0 ≤ Cm * (Cl + 1) := by positivity
  have hconstants :
      16 ≤ C ∧ Cl ≤ C ∧ 4 * Ct ≤ C ∧ Cb * Cl ≤ C ∧
        16 * Ct + Cm * (Cl + 1) ≤ C := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [C] <;> nlinarith
  rcases hconstants with ⟨h16C, hloopC, htwoC, hbondC, hmarkedC⟩
  refine ⟨C, by linarith, ?_⟩
  intro L inst l κ w sg f hl hL hκ hκ' hw hw' hsg hf
  have hl1 : 1 ≤ l := by omega
  have hlr : 0 < (l : ℝ) := by
    exact_mod_cast (show 0 < l by omega)
  have h16 : 16 * l ≤ L := by
    have hh : (16 : ℝ) * (l : ℝ) ≤ (L : ℝ) :=
      (mul_le_mul_of_nonneg_right h16C (Nat.cast_nonneg l)).trans hL
    exact_mod_cast hh
  have hL4 : 4 ≤ L := by omega
  have hL2 : 2 * l ≤ L := by omega
  have hloopL : Cl * (l : ℝ) ≤ (L : ℝ) :=
    (mul_le_mul_of_nonneg_right hloopC (Nat.cast_nonneg l)).trans hL
  have htwoL : Ct * ((4 * l : ℕ) : ℝ) ≤ (L : ℝ) := by
    calc
      Ct * ((4 * l : ℕ) : ℝ) = (4 * Ct) * (l : ℝ) := by
        push_cast
        ring
      _ ≤ C * (l : ℝ) :=
        mul_le_mul_of_nonneg_right htwoC (Nat.cast_nonneg l)
      _ ≤ (L : ℝ) := hL
  have hg (Y : Finset (Tor d L)) : IsHoleFamily Y (amp sg f Y) :=
    reduction_amp_hole sg f hf Y
  have hK := reduction_kin_nonneg sg f
  have hH := reduction_hole_nonneg sg f
  obtain ⟨hEsum, hPsum⟩ := hloops L l κ sg f hl hloopL hsg hf
  obtain ⟨v, hv⟩ := reduction_wall_average (d := d) (L := L) l hl1 hL2
    (fun Y a x => reduction_bondError l κ Y (amp sg f Y) a x)
    (fun Y a x => reduction_bondError_nonneg l κ Y (amp sg f Y) a x)
  let A : ℝ :=
    (κ ^ 2 + 1 / (l : ℝ) ^ d) * (l : ℝ) ^ 2 * kinSum sg f +
      holeSum sg f / (l : ℝ) ^ (2 * d)
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  refine ⟨v, ?_, ?_⟩
  · let S : ℝ := ∑ Y : Finset (Tor d L), ∑ a, ∑ x,
      reduction_bondError l κ Y (amp sg f Y) a x
    let R : ℝ := ∑ Y : Finset (Tor d L), ∑ a, ∑ x,
      if cellIdx l v x = cellIdx l v (x + Pi.single a 1) then 0
        else reduction_bondError l κ Y (amp sg f Y) a x
    have hS : S ≤ Cl * A := hEsum
    have hR : R ≤ S / (l : ℝ) := hv
    have hb (Y : Finset (Tor d L)) (a : Fin d) (x : Tor d L) :
        (∫ ω, (if freeBond l v ω a x then (1 : ℝ)
          else if weakBond l v κ ω Y a x then w / 2 else 0) *
          ‖amplAt l v Y (amp sg f Y) ω (x + Pi.single a 1) -
            bondPhase l v ω a x * amplAt l v Y (amp sg f Y) ω x‖ ^ 2
          ∂allMeasure _ _) ≤
          sqn (hopVec (amp sg f Y) a x) + Cb * w *
            (if cellIdx l v x = cellIdx l v (x + Pi.single a 1) then 0
              else reduction_bondError l κ Y (amp sg f Y) a x) := by
      obtain ⟨hwi, hwb⟩ :=
        hbond L l v κ Y (amp sg f Y) a x hl h16 hκ hκ' (hg Y)
      exact reduction_weighted_bond l v κ w Cb Y (amp sg f Y) a x
        hl1 hL4 (hg Y) hCb.le hw hw' hwi
        (by simpa only [reduction_bondError] using hwb)
    calc
      _ ≤ ∑ Y : Finset (Tor d L), ∑ a, ∑ x,
          (sqn (hopVec (amp sg f Y) a x) + Cb * w *
            (if cellIdx l v x = cellIdx l v (x + Pi.single a 1) then 0
              else reduction_bondError l κ Y (amp sg f Y) a x)) :=
        Finset.sum_le_sum fun Y _ =>
          Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum fun x _ => hb Y a x
      _ = kinSum sg f + Cb * w * R := by
        simp only [kinSum, R, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ kinSum sg f + Cb * w * (S / (l : ℝ)) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hR (mul_nonneg hCb.le hw.le))
      _ ≤ kinSum sg f + Cb * w * ((Cl * A) / (l : ℝ)) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hS hlr.le)
            (mul_nonneg hCb.le hw.le))
      _ = kinSum sg f + (Cb * Cl) * w / (l : ℝ) * A := by ring
      _ ≤ kinSum sg f + C * w / (l : ℝ) * A :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hbondC hw.le) hlr.le) hA)
  · let T : ℝ := ∑ Y : Finset (Tor d L), ∑ x : Tor d L,
      if ∃ z ∈ Y, Near (4 * l) x z then sqn (amp sg f Y x) else 0
    let P : ℝ := ∑ Y : Finset (Tor d L), ∑ x,
      reduction_pairError l Y (amp sg f Y) x
    have ht := htw L (4 * l) sg f (by omega) htwoL hsg hf
    have hT : T ≤ 16 * Ct * ((l : ℝ) ^ 2 * kinSum sg f) := by
      calc
        T ≤ Ct * ((4 * l : ℕ) : ℝ) ^ 2 * kinSum sg f := ht
        _ = 16 * Ct * ((l : ℝ) ^ 2 * kinSum sg f) := by
          push_cast
          ring
    have hP : P ≤ Cl * ((l : ℝ) ^ 2 * kinSum sg f) := by
      simpa only [mul_assoc] using hPsum
    have hκ4 : 0 < κ ^ 4 := pow_pos hκ _
    have hκ4' : κ ^ 4 ≤ 1 := by
      have hκ2 : κ ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hκ')]
      nlinarith [mul_nonneg (sq_nonneg κ) (sub_nonneg.mpr hκ2)]
    have hm (Y : Finset (Tor d L)) (x : Tor d L) :
        (∫ ω, (if ∃ a, droppedBond l v κ ω Y a x ∨
            droppedBond l v κ ω Y a (x - Pi.single a 1) then
          ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2 else 0)
          ∂allMeasure _ _) ≤
        (if ∃ z ∈ Y, Near (4 * l) x z then sqn (amp sg f Y x) else 0) +
          Cm / κ ^ 4 *
            (reduction_pairError l Y (amp sg f Y) x +
              sqn (amp sg f Y x) / (l : ℝ) ^ (2 * d)) := by
      simpa only [reduction_pairError] using
        (hmark L l v κ Y (amp sg f Y) x hl h16 hκ hκ' (hg Y)).2
    calc
      _ ≤ ∑ Y : Finset (Tor d L), ∑ x,
          ((if ∃ z ∈ Y, Near (4 * l) x z then sqn (amp sg f Y x) else 0) +
            Cm / κ ^ 4 *
              (reduction_pairError l Y (amp sg f Y) x +
                sqn (amp sg f Y x) / (l : ℝ) ^ (2 * d))) :=
        Finset.sum_le_sum fun Y _ =>
          Finset.sum_le_sum fun x _ => hm Y x
      _ = T + Cm / κ ^ 4 *
          (P + holeSum sg f / (l : ℝ) ^ (2 * d)) := by
        simp only [T, P, holeSum, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum, Finset.sum_div]
      _ ≤ C / κ ^ 4 *
          ((l : ℝ) ^ 2 * kinSum sg f +
            holeSum sg f / (l : ℝ) ^ (2 * d)) :=
        reduction_marked_arithmetic T P
          ((l : ℝ) ^ 2 * kinSum sg f)
          (holeSum sg f / (l : ℝ) ^ (2 * d))
          Ct Cl Cm (κ ^ 4) C
          hCt.le hCl.le hCm.le
          (mul_nonneg (sq_nonneg (l : ℝ)) hK)
          (div_nonneg hH (pow_nonneg (Nat.cast_nonneg l) _))
          hκ4 hκ4' hT hP hmarkedC

end HubbardDoping.Body
