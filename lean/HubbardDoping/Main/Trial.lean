-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Main.Bridge
public import HubbardDoping.Body.Slater
public import HubbardCoexistence.Phys.CubeTrial
public import HubbardCoexistence.Phys.TorusBox
public import HubbardCoexistence.Phys.ExchangeDensity
public import HubbardCoexistence.Phys.Measurement.Lattice
import Mathlib

/-! # Trial states: free holes in a polarized cube -/

@[expose] public section

noncomputable section

namespace HubbardDoping

open HubbardCoexistence HubbardCoexistence.Phys HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

/-! ### Polarized states -/

section Modes

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The polarized state with amplitude `F` at the set of holes. -/
def polVec (F : Finset V → ℂ) (η : TJConf V) : ℂ := if ∀ y, η y ≠ some 1 then F (holes η) else 0

omit [Fintype V] [DecidableEq V] in
theorem polarized_occ {η : TJConf V} (hη : ∀ y, η y ≠ some 1) {z : V} (hz : η z ≠ none) : η z = some 0 := by
  obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.mp hz
  have h1 := hη z
  rw [hσ] at h1 ⊢
  fin_cases σ
  · rfl
  · exact absurd rfl h1

/-- Sums over polarized configurations are sums over the sets of holes. -/
theorem sum_polarized {M : Type*} [AddCommMonoid M] (g : Finset V → M) :
    ∑ η : TJConf V, (if ∀ y, η y ≠ some 1 then g (holes η) else 0) = ∑ X, g X := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun η => holes η) (fun X y => if y ∈ X then none else some 0) ?_ ?_ ?_ ?_ ?_
  · intro η _
    exact Finset.mem_univ _
  · intro X _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y => ?_⟩
    by_cases hy : y ∈ X <;> simp [hy]
  · intro η hη
    have hη := (Finset.mem_filter.mp hη).2
    funext y
    by_cases hy : η y = none
    · simp [holes, hy]
    · simp only [CubeTrial.mem_holes, hy, ite_false]
      exact (polarized_occ hη hy).symm
  · intro X _
    ext y
    by_cases hy : y ∈ X <;> simp [holes, hy]
  · intro η _
    rfl

theorem nsq_polVec (F : Finset V → ℂ) : nsq (polVec F) = ∑ X, ‖F X‖ ^ 2 := by
  rw [← sum_polarized]
  unfold nsq polVec
  refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs <;> simp

/-- A polarized state has no singlets. -/
theorem qf_exchange_polVec (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V → ℂ) :
    qf (exchangeMat G) (polVec F) = 0 := by
  unfold qf
  refine Finset.sum_eq_zero fun η' _ => Finset.sum_eq_zero fun η _ => ?_
  by_cases hη : ∀ y, η y ≠ some 1
  · have hswap : ∀ x y, η x ≠ none ∧ η y ≠ none → swapAt x y η = η := by
      intro x y h1
      funext z
      unfold swapAt
      rw [Function.comp_apply]
      by_cases hzx : z = x
      · subst hzx; rw [Equiv.swap_apply_left, polarized_occ hη h1.1, polarized_occ hη h1.2]
      · by_cases hzy : z = y
        · subst hzy; rw [Equiv.swap_apply_right, polarized_occ hη h1.1, polarized_occ hη h1.2]
        · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
    have hz : exchangeMat G η' η = 0 := by
      unfold exchangeMat
      rw [Finset.sum_eq_zero, mul_zero]
      intro x _
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases h1 : η x ≠ none ∧ η y ≠ none
      · simp [singletMat, hswap x y h1]
      · simp [singletMat, h1]
    rw [hz, zero_mul]
  · have : polVec F η = 0 := ite_eq_right hη
    rw [this, inner_zero_right, mul_zero]

/-- Reindexing by `Y ↦ insert x Y`. -/
private theorem sum_insert_flip_trial {β : Type*} [AddCommMonoid β] (x : V) (g : Finset V → β) :
    ∑ X : Finset V, (if x ∈ X then g X else 0) = ∑ Y : Finset V, (if x ∈ Y then 0 else g (insert x Y)) := by
  have h1 : ∑ Y : Finset V, (if x ∈ Y then 0 else g (insert x Y))
      = ∑ Y ∈ Finset.univ.filter (fun Y : Finset V => x ∉ Y), g (insert x Y) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases h : x ∈ Y <;> simp [h]
  rw [h1, ← Finset.sum_filter]
  symm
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

/-- One hop of a polarized state in terms of the amplitudes with one hole singled out. -/
theorem hop_polVec (s : SignRule V) (F : Finset V → ℂ) {x y : V} (hxy : x ≠ y) :
    ∑ η : TJConf V, (if η x = none ∧ η y ≠ none then
        holeSign s x y η * inner ℝ (polVec F (swapAt x y η)) (polVec F η) else 0) =
      (∑ Y : Finset V, (starRingEnd ℂ) (amp s.sgn F Y y) * amp s.sgn F Y x).re := by
  let g : Finset V → ℝ := fun X => if y ∉ X then
    (∏ z ∈ X.erase x, s.sgn z x * s.sgn z y) * inner ℝ (F (insert y (X.erase x))) (F X) else 0
  have h1 : ∀ η : TJConf V, (if η x = none ∧ η y ≠ none then
        holeSign s x y η * inner ℝ (polVec F (swapAt x y η)) (polVec F η) else 0) =
      if ∀ y, η y ≠ some 1 then (if x ∈ holes η then g (holes η) else 0) else 0 := by
    intro η
    by_cases hη : ∀ y, η y ≠ some 1
    · rw [ite_eq_left (c := ∀ y, η y ≠ some 1) hη]
      by_cases hx : η x = none
      · by_cases hy : η y = none
        · simp [g, holes, hx, hy]
        · have hs : ∀ z, swapAt x y η z ≠ some 1 := fun z => hη _
          have e1 : polVec F (swapAt x y η) = F (insert y ((holes η).erase x)) := by
            unfold polVec
            rw [ite_eq_left hs, CubeTrial.holes_swapAt hx hy]
          have e2 : polVec F η = F (holes η) := ite_eq_left hη
          rw [ite_eq_left ⟨hx, hy⟩, e1, e2]
          simp only [g, CubeTrial.mem_holes, hx, hy, not_false_eq_true, ite_true]
          rfl
      · simp [g, holes, hx]
    · have e2 : polVec F η = 0 := ite_eq_right hη
      rw [ite_eq_right (c := ∀ y, η y ≠ some 1) hη, e2, inner_zero_right, mul_zero, ite_self]
  refine (Finset.sum_congr rfl fun η _ => h1 η).trans
    ((sum_polarized fun X => if x ∈ X then g X else 0).trans ?_)
  rw [sum_insert_flip_trial, Complex.re_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  simp only [g]
  unfold amp
  by_cases hx : x ∈ Y
  · simp [hx]
  · by_cases hy : y ∈ Y
    · simp [hy]
    · have hy' : y ∉ insert x Y := by simp [hy, hxy.symm]
      rw [ite_eq_right hx, ite_eq_left hy', ite_eq_right hx, ite_eq_right hy, Finset.erase_insert hx,
        Complex.inner, Finset.prod_mul_distrib, smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal]
      rw [show ((∏ z ∈ Y, s.sgn z y : ℝ) : ℂ) * (starRingEnd ℂ) (F (insert y Y)) *
          (((∏ z ∈ Y, s.sgn z x : ℝ) : ℂ) * F (insert x Y)) =
          (((∏ z ∈ Y, s.sgn z x) * ∏ z ∈ Y, s.sgn z y : ℝ) : ℂ) *
            (F (insert x Y) * (starRingEnd ℂ) (F (insert y Y))) by push_cast; ring, Complex.re_ofReal_mul]

end Modes

/-- Free polarized holes in orthonormal eigenfunctions of the hopping matrix of a finite graph. -/
theorem eTJ_le_modes {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) (h : ℕ)
    (φ : Fin h → V → ℝ) (lam : Fin h → ℝ) (hφ : ∀ i j, ∑ x, φ i x * φ j x = if i = j then 1 else 0)
    (heig : ∀ i x, (∑ y, if G.Adj x y then φ i y else 0) = lam i * φ i x) : eTJ G J h ≤ -∑ i, lam i := by
  obtain ⟨F, hF0, hF1, hF2⟩ := exists_slater (stdSign V).sgn (stdSign V).sq_one (stdSign V).anti h
    (fun i x => (φ i x : ℂ)) (by
      intro i j
      have h1 := congrArg (fun r : ℝ => (r : ℂ)) (hφ i j)
      push_cast at h1
      simp only [Complex.conj_ofReal]
      rw [h1]
      split_ifs <;> simp)
  have hn : nsq (polVec F) = 1 := by rw [nsq_polVec, hF1]
  have hsupp : SuppOn (fun η : TJConf V => (holes η).card = h) (polVec F) := by
    intro η hη
    unfold polVec
    rw [hF0 _ hη, ite_self]
  unfold eTJ
  refine bot_le_of_trial hsupp (by rw [hn]; exact one_pos) ?_
  rw [hn, mul_one]
  have h1 : qf (tjMat (stdSign V) G J) (polVec F) = qf (tjHopMat (stdSign V) G) (polVec F) := by
    unfold tjMat
    rw [qf_sub_mat, qf_mul_mat, qf_exchange_polVec, mul_zero, sub_zero]
  rw [h1, CubeTrial.qf_tjHopMat_eq, neg_le_neg_iff]
  refine le_of_eq ?_
  have h2 : ∀ x y, ∑ η : TJConf V, (if G.Adj x y ∧ η x = none ∧ η y ≠ none then
      holeSign (stdSign V) x y η * inner ℝ (polVec F (swapAt x y η)) (polVec F η) else 0) =
      if G.Adj x y then ∑ i, φ i y * φ i x else 0 := by
    intro x y
    by_cases hG : G.Adj x y
    · simp only [hG, true_and, ite_true]
      rw [hop_polVec (stdSign V) F (G.ne_of_adj hG), hF2 y x, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    · simp [hG]
  calc ∑ i, lam i = ∑ i, ∑ x, φ i x * (lam i * φ i x) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have := hφ i i
        rw [ite_eq_left rfl] at this
        calc lam i = lam i * ∑ x, φ i x * φ i x := by rw [this, mul_one]
          _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ i, ∑ x, ∑ y, if G.Adj x y then φ i y * φ i x else 0 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
        rw [← heig i x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs
        · ring
        · rw [mul_zero]
    _ = ∑ x, ∑ y, if G.Adj x y then ∑ i, φ i y * φ i x else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs
        · rfl
        · exact Finset.sum_const_zero
    _ = ∑ x, ∑ y, ∑ η : TJConf V, (if G.Adj x y ∧ η x = none ∧ η y ≠ none then
          holeSign (stdSign V) x y η * inner ℝ (polVec F (swapAt x y η)) (polVec F η) else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => (h2 x y).symm
    _ = ∑ η : TJConf V, ∑ x, ∑ y, (if G.Adj x y ∧ η x = none ∧ η y ≠ none then
          holeSign (stdSign V) x y η * inner ℝ (polVec F (swapAt x y η)) (polVec F η) else 0) := by
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]

/-! ### The modes of a cube -/

section Cube

/-- The angle of the mode `a`. -/
def modeAngle (m a : ℕ) : ℝ := Real.pi * a / (m + 1)

theorem modeAngle_mul (m a : ℕ) : modeAngle m a * (m + 1) = a * Real.pi := by
  have h : (0 : ℝ) < m + 1 := by positivity
  unfold modeAngle
  field_simp

theorem modeAngle_mem {m a : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ m) : 0 < modeAngle m a ∧ modeAngle m a < Real.pi := by
  have h : (0 : ℝ) < m + 1 := by positivity
  have h1' : (0 : ℝ) < a := by exact_mod_cast h1
  have h2' : (a : ℝ) < m + 1 := by exact_mod_cast Nat.lt_succ_of_le h2
  unfold modeAngle
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ h]
  exact mul_lt_mul_of_pos_left h2' Real.pi_pos

theorem modeAngle_inj {m a b : ℕ} (h : modeAngle m a = modeAngle m b) : a = b := by
  have h1 := modeAngle_mul m a
  rw [h, modeAngle_mul] at h1
  exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero h1).symm

theorem sin_last (m a : ℕ) : Real.sin (modeAngle m a * (m + 1)) = 0 := by
  rw [modeAngle_mul, Real.sin_nat_mul_pi]

/-- Two modes with different angles are orthogonal. -/
theorem sum_sin_mul {m a b : ℕ} (ha : 1 ≤ a) (ha' : a ≤ m) (hb : 1 ≤ b) (hb' : b ≤ m) (hab : a ≠ b) :
    ∑ n ∈ Finset.range m, Real.sin (modeAngle m a * (n + 1)) * Real.sin (modeAngle m b * (n + 1)) = 0 := by
  set α := modeAngle m a with hα
  set β := modeAngle m b with hβ
  have hne : Real.cos α ≠ Real.cos β := by
    intro e
    have h1 := modeAngle_mem ha ha'
    have h2 := modeAngle_mem hb hb'
    exact hab (modeAngle_inj (Real.injOn_cos ⟨h1.1.le, h1.2.le⟩ ⟨h2.1.le, h2.2.le⟩ e))
  let W : ℕ → ℝ := fun n => Real.sin (α * (n + 1)) * Real.sin (β * n) - Real.sin (α * n) * Real.sin (β * (n + 1))
  have hW : ∀ n : ℕ, (2 * Real.cos α - 2 * Real.cos β) * (Real.sin (α * (n + 1)) * Real.sin (β * (n + 1))) =
      W (n + 1) - W n := by
    intro n
    simp only [W]
    push_cast
    rw [show α * ((n : ℝ) + 1 + 1) = α * (n + 1) + α by ring, show β * ((n : ℝ) + 1 + 1) = β * (n + 1) + β by ring,
      show α * (n : ℝ) = α * (n + 1) - α by ring, show β * (n : ℝ) = β * (n + 1) - β by ring,
      Real.sin_add, Real.sin_add, Real.sin_sub, Real.sin_sub]
    ring
  have h0 : (2 * Real.cos α - 2 * Real.cos β) *
      ∑ n ∈ Finset.range m, Real.sin (α * (n + 1)) * Real.sin (β * (n + 1)) = 0 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun n _ => hW n, Finset.sum_range_sub]
    simp only [W]
    rw [hα, hβ, sin_last, sin_last]
    simp
  exact (mul_eq_zero.mp h0).resolve_left fun e => hne (by linarith)

/-- The norm of a mode. -/
theorem sum_sin_sq {m a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ m) :
    ∑ n ∈ Finset.range m, Real.sin (modeAngle m a * (n + 1)) * Real.sin (modeAngle m a * (n + 1)) =
      ((m : ℝ) + 1) / 2 := by
  set α := modeAngle m a with hα
  have hm := modeAngle_mem ha ha'
  have hs : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hm.1 hm.2).ne'
  let T : ℕ → ℝ := fun n => Real.sin (α * (2 * n + 1))
  have hT : ∀ n : ℕ, 4 * Real.sin α * (Real.sin (α * (n + 1)) * Real.sin (α * (n + 1))) =
      2 * Real.sin α - (T (n + 1) - T n) := by
    intro n
    simp only [T]
    push_cast
    rw [show α * (2 * ((n : ℝ) + 1) + 1) = 2 * (α * (n + 1)) + α by ring,
      show α * (2 * (n : ℝ) + 1) = 2 * (α * (n + 1)) - α by ring, Real.sin_add, Real.sin_sub, Real.cos_two_mul]
    linear_combination (4 * Real.sin α) * Real.sin_sq_add_cos_sq (α * (n + 1))
  have hlast : T m = -Real.sin α := by
    simp only [T]
    rw [show α * (2 * (m : ℝ) + 1) = (a : ℝ) * (2 * Real.pi) - α by
      rw [hα]; linear_combination 2 * modeAngle_mul m a, Real.sin_nat_mul_two_pi_sub]
  have h0 : 4 * Real.sin α *
      ∑ n ∈ Finset.range m, Real.sin (α * (n + 1)) * Real.sin (α * (n + 1)) = 4 * Real.sin α * (((m : ℝ) + 1) / 2) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun n _ => hT n, Finset.sum_sub_distrib, Finset.sum_range_sub, hlast]
    simp [T]
    ring
  exact mul_left_cancel₀ (mul_ne_zero four_ne_zero hs) h0

/-- One factor of a mode of the cube. -/
def mode₁ (m a : ℕ) (n : ℤ) : ℝ := √(2 / (m + 1)) * Real.sin (modeAngle m a * (n + 1))

theorem sum_mode₁ {m a b : ℕ} (ha : 1 ≤ a ∧ a ≤ m) (hb : 1 ≤ b ∧ b ≤ m) :
    ∑ n ∈ Finset.Ico (0 : ℤ) (0 + (m : ℕ)), mode₁ m a n * mode₁ m b n = if a = b then 1 else 0 := by
  have h1 : ∑ n ∈ Finset.Ico (0 : ℤ) (0 + (m : ℕ)), mode₁ m a n * mode₁ m b n =
      ∑ n ∈ Finset.range m, mode₁ m a (n : ℤ) * mode₁ m b (n : ℤ) := by
    symm
    refine Finset.sum_nbij' (fun n : ℕ => (n : ℤ)) (fun n : ℤ => n.toNat) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      have := Finset.mem_range.mp hn
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro n hn
      have := Finset.mem_Ico.mp hn
      exact Finset.mem_range.mpr (by omega)
    · intro n _
      simp
    · intro n hn
      have := Finset.mem_Ico.mp hn
      exact Int.toNat_of_nonneg this.1
    · intro n _
      rfl
  have hp : (0 : ℝ) < m + 1 := by positivity
  have hsq : √(2 / ((m : ℝ) + 1)) * √(2 / ((m : ℝ) + 1)) = 2 / (m + 1) := Real.mul_self_sqrt (by positivity)
  have h2 : ∑ n ∈ Finset.range m, mode₁ m a (n : ℤ) * mode₁ m b (n : ℤ) = 2 / ((m : ℝ) + 1) *
      ∑ n ∈ Finset.range m, Real.sin (modeAngle m a * (n + 1)) * Real.sin (modeAngle m b * (n + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold mode₁
    simp only [Int.cast_natCast]
    linear_combination (Real.sin (modeAngle m a * (n + 1)) * Real.sin (modeAngle m b * (n + 1))) * hsq
  rw [h1, h2]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, sum_sin_sq ha.1 ha.2]
    field_simp
  · rw [ite_eq_right hab, sum_sin_mul ha.1 ha.2 hb.1 hb.2 hab, mul_zero]

theorem mode₁_step (m a : ℕ) (n : ℤ) :
    mode₁ m a (n + 1) + mode₁ m a (n - 1) = 2 * Real.cos (modeAngle m a) * mode₁ m a n := by
  unfold mode₁
  push_cast
  rw [show modeAngle m a * ((n : ℝ) + 1 + 1) = modeAngle m a * (n + 1) + modeAngle m a by ring,
    show modeAngle m a * ((n : ℝ) - 1 + 1) = modeAngle m a * (n + 1) - modeAngle m a by ring, Real.sin_add,
    Real.sin_sub]
  ring

theorem mode₁_neg_one (m a : ℕ) : mode₁ m a (-1) = 0 := by simp [mode₁]

theorem mode₁_last (m a : ℕ) : mode₁ m a m = 0 := by
  unfold mode₁
  rw [Int.cast_natCast, sin_last, mul_zero]

variable {d : ℕ}

/-- The modes of a cube, on the whole lattice. -/
def modeFun (m : ℕ) (k : Fin d → ℕ) (x : Fin d → ℤ) : ℝ := ∏ j, mode₁ m (k j) (x j)

theorem sum_modeFun {m : ℕ} {k l : Fin d → ℕ} (hk : ∀ j, 1 ≤ k j ∧ k j ≤ m) (hl : ∀ j, 1 ≤ l j ∧ l j ≤ m) :
    ∑ x : {x // x ∈ latBox (0 : Fin d → ℤ) fun _ => m}, modeFun m k x.1 * modeFun m l x.1 =
      if k = l then 1 else 0 := by
  rw [Finset.sum_coe_sort (latBox (0 : Fin d → ℤ) fun _ => m) fun x => modeFun m k x * modeFun m l x]
  unfold latBox modeFun
  simp only [← Finset.prod_mul_distrib, Pi.zero_apply]
  rw [← Finset.prod_univ_sum (fun _ : Fin d => Finset.Ico (0 : ℤ) (0 + (m : ℕ)))
    fun j n => mode₁ m (k j) n * mode₁ m (l j) n]
  rw [Finset.prod_congr rfl fun j _ => sum_mode₁ (hk j) (hl j)]
  by_cases hkl : k = l
  · subst hkl
    simp
  · rw [ite_eq_right hkl]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hkl
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

theorem modeFun_update (m : ℕ) (k : Fin d → ℕ) (x : Fin d → ℤ) (j : Fin d) (y : Fin d → ℤ)
    (hy : ∀ i, i ≠ j → y i = x i) :
    modeFun m k y = (∏ i ∈ Finset.univ.erase j, mode₁ m (k i) (x i)) * mode₁ m (k j) (y j) := by
  unfold modeFun
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [hy i (Finset.ne_of_mem_erase hi)]

/-- The modes vanish at the neighbours outside of the cube. -/
theorem liftS_modeFun (m : ℕ) (k : Fin d → ℕ) (x : {x // x ∈ latBox (0 : Fin d → ℤ) fun _ => m}) (j : Fin d)
    (y : Fin d → ℤ) (hy : ∀ i, i ≠ j → y i = x.1 i) (hj : y j = x.1 j + 1 ∨ y j = x.1 j - 1) :
    Measurement.liftS (latBox (0 : Fin d → ℤ) fun _ => m) (fun z => modeFun m k z.1) y = modeFun m k y := by
  by_cases h : y ∈ latBox (0 : Fin d → ℤ) fun _ => m
  · exact Measurement.liftS_mem (fun z : {x // x ∈ latBox (0 : Fin d → ℤ) fun _ => m} => modeFun m k z.1) ⟨y, h⟩
  · rw [Measurement.liftS_out _ h]
    have hx := TorusBox.mem_latBox_zero.mp x.2
    have h0 : mode₁ m (k j) (y j) = 0 := by
      have h1 : ¬(0 ≤ y j ∧ y j < m) := by
        intro h1
        refine h (TorusBox.mem_latBox_zero.mpr fun i => ?_)
        by_cases hi : i = j
        · rw [hi]; exact h1
        · rw [hy i hi]; exact hx i
      have h2 := hx j
      have h3 : y j = -1 ∨ y j = m := by omega
      rcases h3 with h3 | h3
      · rw [h3, mode₁_neg_one]
      · rw [h3, mode₁_last]
    unfold modeFun
    exact (Finset.prod_eq_zero (Finset.mem_univ j) h0).symm

theorem modeFun_eigen (m : ℕ) (k : Fin d → ℕ) (x : {x // x ∈ latBox (0 : Fin d → ℤ) fun _ => m}) :
    (∑ y, if (regionGraph (latBox (0 : Fin d → ℤ) fun _ => m)).Adj x y then modeFun m k y.1 else 0) =
      (∑ j, 2 * Real.cos (modeAngle m (k j))) * modeFun m k x.1 := by
  rw [Measurement.sum_nbr (fun z : {x // x ∈ latBox (0 : Fin d → ℤ) fun _ => m} => modeFun m k z.1) x,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∀ i, i ≠ j → (x.1 + Pi.single j 1 : Fin d → ℤ) i = x.1 i := fun i hi => by simp [hi]
  have h2 : ∀ i, i ≠ j → (x.1 - Pi.single j 1 : Fin d → ℤ) i = x.1 i := fun i hi => by simp [hi]
  rw [liftS_modeFun m k x j _ h1 (Or.inl (by simp)), liftS_modeFun m k x j _ h2 (Or.inr (by simp)),
    modeFun_update m k x.1 j _ h1, modeFun_update m k x.1 j _ h2, modeFun_update m k x.1 j x.1 fun _ _ => rfl,
    ← mul_add]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
  rw [mode₁_step]
  ring

end Cube

/-- `h` holes in a cube of side `m` with Dirichlet conditions, in the modes `S`. -/
theorem eTJ_cube_le {d : ℕ} (m : ℕ) (J : ℝ) (S : Finset (Fin d → ℕ)) (hS : ∀ k ∈ S, ∀ j, 1 ≤ k j ∧ k j ≤ m) :
    eTJ (regionGraph (latBox (0 : Fin d → ℤ) fun _ => m)) J S.card ≤
      -2 * d * S.card + ∑ k ∈ S, ∑ j, 2 * (1 - Real.cos (Real.pi * k j / (m + 1))) := by
  let e : Fin S.card ≃ {k // k ∈ S} := S.equivFin.symm
  have h0 : ∀ i j, ∑ x : {x // x ∈ latBox (0 : Fin d → ℤ) fun _ => m}, modeFun m (e i).1 x.1 * modeFun m (e j).1 x.1 =
      if i = j then 1 else 0 := by
    intro i j
    rw [sum_modeFun (hS _ (e i).2) (hS _ (e j).2)]
    exact if_congr (by rw [← Subtype.ext_iff, e.injective.eq_iff]) rfl rfl
  have h1 := eTJ_le_modes (regionGraph (latBox (0 : Fin d → ℤ) fun _ => m)) J S.card
    (fun i x => modeFun m (e i).1 x.1) (fun i => ∑ j, 2 * Real.cos (modeAngle m ((e i).1 j))) h0
    fun i x => modeFun_eigen m (e i).1 x
  have h2 : ∑ i, ∑ j, 2 * Real.cos (modeAngle m ((e i).1 j)) = ∑ k ∈ S, ∑ j, 2 * Real.cos (modeAngle m (k j)) := by
    rw [← Finset.sum_coe_sort S fun k => ∑ j, 2 * Real.cos (modeAngle m (k j))]
    exact e.sum_comp fun k : {k // k ∈ S} => ∑ j, 2 * Real.cos (modeAngle m (k.1 j))
  have h3 : ∀ k : Fin d → ℕ, ∑ j, 2 * (1 - Real.cos (Real.pi * k j / (m + 1))) =
      2 * d - ∑ j, 2 * Real.cos (modeAngle m (k j)) := by
    intro k
    simp only [mul_sub, Finset.sum_sub_distrib, modeAngle]
    simp [mul_comm]
  rw [h2] at h1
  refine h1.trans (le_of_eq ?_)
  simp only [h3, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Without holes the energy is at least minus the largest exchange energy. -/
theorem eTJ_zero_ge_exMax {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {J : ℝ}
    (hJ : 0 ≤ J) : -(J * exMax G) ≤ eTJ G J 0 := by
  unfold eTJ
  refine le_bot ⟨fun _ => some 0, by simp [holes]⟩ fun ψ hψ h1 => ?_
  have hhop : qf (tjHopMat (stdSign V) G) ψ = 0 := by
    rw [CubeTrial.qf_tjHopMat_eq, neg_eq_zero]
    refine Finset.sum_eq_zero fun η _ => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hc
    · have : ψ η = 0 := hψ η fun hcard => by
        have hx : x ∈ holes η := CubeTrial.mem_holes.mpr hc.2.1
        rw [Finset.card_eq_zero.mp hcard] at hx
        exact absurd hx (Finset.notMem_empty x)
      rw [this, inner_zero_right, mul_zero]
    · rfl
  have hex : qf (exchangeMat G) ψ ≤ exMax G := by
    have h2 := bot_mul_nsq_le_real (fun η' η => -exchangeMat G η' η) _ hψ
    have h3 : qf (fun η' η => -exchangeMat G η' η) ψ = -qf (exchangeMat G) ψ := by
      simp [qf]
    rw [h1, mul_one, h3] at h2
    unfold exMax
    linarith
  unfold tjMat
  rw [qf_sub_mat, qf_mul_mat, hhop]
  have := mul_le_mul_of_nonneg_left hex hJ
  linarith

/-- Cutting a cube out of the undoped torus costs its exchange energy and a surface term. -/
theorem eTJ_compl_cube_le {d L m : ℕ} [NeZero L] (hm : 2 ≤ m) (hmL : m + 2 ≤ L) (z : Site d L) {J : ℝ} (hJ : 0 ≤ J) :
    eTJ (subGraph (torusGraph d L) fun x => ¬x ∈ Localize.wideBox (m - 2) z) J 0 ≤
      eTJ (torusGraph d L) J 0 + J * (exchangeDensity d * (m : ℝ) ^ d + 8 * d ^ 2 * (m : ℝ) ^ (d - 1)) := by
  have hne : ∃ η : TJConf (Site d L), (holes η).card = 0 ∧ ∀ x ∈ holes η, (fun _ : Site d L => False) x :=
    ⟨fun _ => some 0, by simp [holes], fun x hx => by simp [holes] at hx⟩
  have h1 := tj_split_lower (torusGraph d L) (fun x => x ∈ Localize.wideBox (m - 2) z) J 0 (fun _ => False)
    (fun _ h => h.elim) hne
  have h2 := tj_cut (torusGraph d L) (fun x => x ∈ Localize.wideBox (m - 2) z) J hJ 0 (fun _ => False)
    (fun _ _ h => h.elim) hne
  have hP : (fun η : TJConf (Site d L) => (holes η).card = 0 ∧ ∀ x ∈ holes η, (fun _ : Site d L => False) x) =
      fun η => (holes η).card = 0 := by
    funext η
    refine propext ⟨fun h => h.1, fun h => ⟨h, fun x hx => ?_⟩⟩
    rw [Finset.card_eq_zero.mp h] at hx
    exact absurd hx (Finset.notMem_empty x)
  rw [hP] at h1 h2
  change _ ≤ eTJ (torusGraph d L) J 0 at h2
  rw [TorusBox.eTJ_cube hm hmL z _ fun _ => Iff.rfl] at h1
  have h3 := eTJ_zero_ge_exMax (regionGraph (latBox (0 : Fin d → ℤ) fun _ => m)) hJ
  have h4 : exMax (regionGraph (latBox (0 : Fin d → ℤ) fun _ => m)) ≤ exchangeDensity d * (m : ℝ) ^ d := by
    have h := ExDensity.regMax_box_le (0 : Fin d → ℤ) (ℓ := fun _ => m) fun _ => by omega
    rw [ExDensity.card_latBox, ← exchangeDensity_eq] at h
    simpa using h
  have h5 := mul_le_mul_of_nonneg_left h4 hJ
  have h6 := mul_le_mul_of_nonneg_left (TorusBox.cutSize_cube_le hm z) hJ
  linarith

/-- Holes in a polarized cube of side `m`, and outside of it the undoped state of lowest energy. -/
theorem eTJ_torus_le (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (m : ℕ) (J : ℝ) (S : Finset (Fin d → ℕ)),
    2 ≤ m → m + 2 ≤ L → 0 ≤ J → (∀ k ∈ S, ∀ j, 1 ≤ k j ∧ k j ≤ m) →
    eTJ (torusGraph d L) J S.card ≤ eTJ (torusGraph d L) J 0 +
      J * (exchangeDensity d * (m : ℝ) ^ d + C * (m : ℝ) ^ d / m) - 2 * d * S.card +
        ∑ k ∈ S, ∑ j, 2 * (1 - Real.cos (Real.pi * k j / (m + 1))) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨8 * d ^ 2, by positivity, ?_⟩
  intro L _ m J S hm hmL hJ hS
  let z : Site d L := 0
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hcard : S.card ≤ Fintype.card {v // v ∈ latBox (0 : Fin d → ℤ) fun _ => m} := by
    rw [Fintype.card_coe, ExDensity.card_latBox]
    have h1 : S ⊆ Fintype.piFinset fun _ : Fin d => Finset.Icc 1 m := fun k hk =>
      Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr (hS k hk j)
    refine (Finset.card_le_card h1).trans (le_of_eq ?_)
    simp
  have hcongr := Fintype.card_congr
    (TorusBox.cubeEquiv hm hmL z (fun x => x ∈ Localize.wideBox (m - 2) z) fun _ => Iff.rfl)
  have h1 := tj_split_upper (torusGraph d L) (fun x => x ∈ Localize.wideBox (m - 2) z) J hJ S.card 0
    (hcard.trans (le_of_eq (hcongr.trans (congrArg (fun i => @Fintype.card _ i) (Subsingleton.elim _ _)))))
    (Nat.zero_le _)
  rw [Nat.add_zero, TorusBox.eTJ_cube hm hmL z _ fun _ => Iff.rfl] at h1
  have h2 := eTJ_cube_le m J S hS
  have h3 := eTJ_compl_cube_le hm hmL z hJ
  have h4 : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ d / m := by
    rw [eq_div_iff hm0.ne', ← pow_succ, Nat.sub_add_cancel hd]
  rw [h4, ← mul_div_assoc] at h3
  linarith

end HubbardDoping
