-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseCells.Geometry
import Mathlib

/-! # Dirichlet energy on the torus: the vacancy amplitude, and oscillation inside a cell -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.PhaseCells

open scoped BigOperators

/-! ### The vacancy amplitude -/

section Amplitude

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Triangle inequality for square roots of sums of squares. -/
lemma sqrt_sum_sub_sq_le {κ : Type*} [Fintype κ] (a b : κ → ℂ) :
    (Real.sqrt (∑ k, ‖a k‖ ^ 2) - Real.sqrt (∑ k, ‖b k‖ ^ 2)) ^ 2 ≤ ∑ k, ‖a k - b k‖ ^ 2 := by
  have h := abs_norm_sub_norm_le (WithLp.toLp 2 a : EuclideanSpace ℂ κ) (WithLp.toLp 2 b)
  have h1 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_sq_eq] at h1
  simpa using h1

/-- A vacancy move does not change the total weight of the vacancies at its two ends. -/
lemma vacProb_swap (x y : V) (φ : TJConf V → ℂ) :
    vacProb y φ = ∑ η, if η x = none then ‖φ (swapAt x y η)‖ ^ 2 else 0 := by
  unfold vacProb
  rw [← (Crossover.swapEquiv x y).sum_comp]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [Crossover.swapEquiv, Equiv.coe_fn_mk, Crossover.swapAt_snd]

lemma holeSign_abs (s : SignRule V) (x y : V) (η : TJConf V) : |holeSign s x y η| = 1 := by
  unfold holeSign
  rw [Finset.abs_prod]
  refine Finset.prod_eq_one fun z _ => ?_
  have h : ∀ a b : V, |s.sgn a b| = 1 := fun a b => by
    rcases mul_self_eq_one_iff.mp (s.sq_one a b) with h | h <;> simp [h]
  rw [abs_mul, h, h, one_mul]

/-- One ordered bond cost controls the difference of the two amplitudes. -/
lemma sqrt_vacProb_sub_sq_le (s : SignRule V) (x y : V) (φ : TJConf V → ℂ) :
    (Real.sqrt (vacProb y φ) - Real.sqrt (vacProb x φ)) ^ 2 ≤ 2 * ordCost s x y φ := by
  let a : TJConf V → ℂ := fun η => if η x = none then φ (swapAt x y η) else 0
  let b : TJConf V → ℂ := fun η => if η x = none then
    (if η y = none then φ η else holeSign s x y η • φ η) else 0
  have ha : vacProb y φ = ∑ η, ‖a η‖ ^ 2 := by
    rw [vacProb_swap x y]
    refine Finset.sum_congr rfl fun η _ => ?_
    simp only [a]; split_ifs <;> simp
  have hb : vacProb x φ = ∑ η, ‖b η‖ ^ 2 := by
    unfold vacProb
    refine Finset.sum_congr rfl fun η _ => ?_
    simp only [b]; split_ifs
    · rfl
    · rw [norm_smul, Real.norm_eq_abs, holeSign_abs, one_mul]
    · simp
  rw [ha, hb]
  refine (sqrt_sum_sub_sq_le a b).trans ?_
  unfold ordCost
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun η _ => ?_
  simp only [a, b]
  by_cases hx : η x = none
  · by_cases hy : η y = none
    · have h : swapAt x y η = η := by
        funext z
        by_cases hz : z = x
        · subst hz; rw [Crossover.swapAt_fst, hx, hy]
        by_cases hz' : z = y
        · subst hz'; rw [Crossover.swapAt_snd, hx, hy]
        rw [Crossover.swapAt_of_ne hz hz']
      simp [hx, hy, h]
    · simp only [hx, hy, ite_true, ite_false]
      linarith
  · simp [hx]

end Amplitude

lemma torEnergy_vacAmp_le_aux {d L : ℕ} [NeZero L] (hL : 3 ≤ L) (s : SignRule (Site d L))
    (φ : TJConf (Site d L) → ℂ) : torEnergy (vacAmp φ) ≤ kin s (torusGraph d L) φ := by
  have h1 : ∀ x y : Site d L, (vacAmp φ y - vacAmp φ x) ^ 2 ≤ ordCost s x y φ + ordCost s y x φ := by
    intro x y
    have h2 := sqrt_vacProb_sub_sq_le s x y φ
    have h3 := sqrt_vacProb_sub_sq_le s y x φ
    unfold vacAmp
    have h4 : (Real.sqrt (vacProb x φ) - Real.sqrt (vacProb y φ)) ^ 2 =
        (Real.sqrt (vacProb y φ) - Real.sqrt (vacProb x φ)) ^ 2 := by ring
    linarith
  have hstep : ∀ (x : Site d L) (j : Fin d), x + Pi.single j 1 = Crossover.stepBy (j, true) x :=
    fun x j => by simp [Crossover.stepBy]
  have hback : ∀ (x : Site d L) (j : Fin d),
      Crossover.stepBy (j, false) (Crossover.stepBy (j, true) x) = x := by
    intro x j
    funext k
    by_cases hk : k = j
    · subst hk; simp [Crossover.stepBy]
    · simp [Crossover.stepBy, hk]
  have hshift : ∀ j : Fin d, ∑ x : Site d L, ordCost s x (Crossover.stepBy (j, false) x) φ =
      ∑ x : Site d L, ordCost s (Crossover.stepBy (j, true) x) x φ := by
    intro j
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single j 1 : Site d L))
      fun x => ordCost s x (Crossover.stepBy (j, false) x) φ]
    refine Finset.sum_congr rfl fun x _ => ?_
    change ordCost s (x + Pi.single j 1) (Crossover.stepBy (j, false) (x + Pi.single j 1)) φ = _
    rw [hstep, hback]
  calc torEnergy (vacAmp φ) ≤ ∑ x : Site d L, ∑ j : Fin d,
        (ordCost s x (Crossover.stepBy (j, true) x) φ + ordCost s (Crossover.stepBy (j, true) x) x φ) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => by rw [hstep]; exact h1 _ _
    _ = ∑ x : Site d L, ∑ p : Fin d × Bool, ordCost s x (Crossover.stepBy p x) φ := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_add_distrib, ← hshift]
        rw [← Finset.sum_add_distrib]
        conv_rhs => rw [Finset.sum_comm]
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun j _ => by rw [Fintype.sum_bool]
    _ ≤ _ := Finset.sum_le_sum fun x _ =>
        Crossover.sum_stepBy_le hL x fun y => Crossover.ordCost_nonneg s x y φ

/-! ### Oscillation inside a box -/

section Path

lemma sq_sub_le_path (f : ℕ → ℝ) (n : ℕ) :
    (f n - f 0) ^ 2 ≤ n * ∑ k ∈ Finset.range n, (f (k + 1) - f k) ^ 2 := by
  rw [← Finset.sum_range_sub]
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun k => f (k + 1) - f k)

variable {d : ℕ}

/-- Energy of the bonds that start in `B`. -/
def startEnergy (B : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ) : ℝ :=
  ∑ u ∈ B, ∑ j : Fin d, (w (u + Pi.single j 1) - w u) ^ 2

lemma startEnergy_nonneg (B : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ) : 0 ≤ startEnergy B w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma line_mem {c : Fin d → ℤ} {ℓ : Fin d → ℕ} {z : Fin d → ℤ} {j : Fin d} {n k : ℕ}
    (hz : z ∈ latBox c ℓ) (hz' : z + Pi.single j (n : ℤ) ∈ latBox c ℓ) (hk : k ≤ n) :
    z + Pi.single j (k : ℤ) ∈ latBox c ℓ := by
  rw [ExDensity.mem_latBox] at hz hz' ⊢
  intro i
  have h1 := hz i
  have h2 := hz' i
  by_cases hi : i = j
  · subst hi
    simp only [Pi.add_apply, Pi.single_eq_same] at h2 ⊢
    omega
  · simpa [hi] using h1

lemma line_osc {c : Fin d → ℤ} {ℓ : Fin d → ℕ} {M : ℕ} (hM : ∀ j, ℓ j ≤ M)
    (w : (Fin d → ℤ) → ℝ) {z : Fin d → ℤ} {j : Fin d} {n : ℕ}
    (hz : z ∈ latBox c ℓ) (hz' : z + Pi.single j (n : ℤ) ∈ latBox c ℓ) :
    (w (z + Pi.single j (n : ℤ)) - w z) ^ 2 ≤ M * startEnergy (latBox c ℓ) w := by
  have hn : n ≤ M := by
    have h1 := ExDensity.mem_latBox.mp hz j
    have h2 := ExDensity.mem_latBox.mp hz' j
    simp only [Pi.add_apply, Pi.single_eq_same] at h2
    have := hM j
    omega
  have h1 := sq_sub_le_path (fun k => w (z + Pi.single j (k : ℤ))) n
  simp only [Nat.cast_zero, Pi.single_zero, add_zero] at h1
  refine h1.trans (mul_le_mul (by exact_mod_cast hn) ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Nat.cast_nonneg _))
  have hinj : Set.InjOn (fun k : ℕ => z + Pi.single j (k : ℤ)) (Finset.range n : Set ℕ) := by
    intro k _ k' _ h
    have := congrFun h j
    simp only [Pi.add_apply, Pi.single_eq_same, add_right_inj] at this
    exact_mod_cast this
  have h2 : ∀ k : ℕ, (z + Pi.single j ((k + 1 : ℕ) : ℤ) : Fin d → ℤ) =
      z + Pi.single j (k : ℤ) + Pi.single j 1 := by
    intro k
    rw [add_assoc, ← Pi.single_add]; push_cast; rfl
  calc ∑ k ∈ Finset.range n, (w (z + Pi.single j ((k + 1 : ℕ) : ℤ)) - w (z + Pi.single j (k : ℤ))) ^ 2
      = ∑ u ∈ (Finset.range n).image fun k : ℕ => z + Pi.single j (k : ℤ),
          (w (u + Pi.single j 1) - w u) ^ 2 := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl fun k _ => by rw [h2]
    _ ≤ ∑ u ∈ latBox c ℓ, (w (u + Pi.single j 1) - w u) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
        intro u hu
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
        exact line_mem hz hz' (Finset.mem_range.mp hk).le
    _ ≤ _ := Finset.sum_le_sum fun u _ =>
        Finset.single_le_sum (f := fun j => (w (u + Pi.single j 1) - w u) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

lemma line_osc' {c : Fin d → ℤ} {ℓ : Fin d → ℕ} {M : ℕ} (hM : ∀ j, ℓ j ≤ M)
    (w : (Fin d → ℤ) → ℝ) {z : Fin d → ℤ} {j : Fin d} {t : ℤ}
    (hz : z ∈ latBox c ℓ) (hz' : Function.update z j t ∈ latBox c ℓ) :
    |w (Function.update z j t) - w z| ≤ Real.sqrt (M * startEnergy (latBox c ℓ) w) := by
  refine Real.abs_le_sqrt ?_
  have hup : ∀ (z : Fin d → ℤ) (t : ℤ) (n : ℕ), t = z j + n →
      Function.update z j t = z + Pi.single j (n : ℤ) := by
    intro z t n h
    funext i
    by_cases hi : i = j
    · subst hi; simp [h]
    · simp [hi]
  rcases le_total (z j) t with h | h
  · obtain ⟨n, hn⟩ := Int.le.dest h
    rw [hup z t n hn.symm] at hz' ⊢
    exact line_osc hM w hz hz'
  · obtain ⟨n, hn⟩ := Int.le.dest h
    have h1 : z = Function.update z j t + Pi.single j (n : ℤ) := by
      rw [← hup (Function.update z j t) (z j) n (by simp [hn])]
      simp
    have h2 := line_osc hM w (n := n) (j := j) hz' (by rw [← h1]; exact hz)
    rw [← h1] at h2
    linarith [sq_nonneg (w (Function.update z j t) - w z),
      show (w (Function.update z j t) - w z) ^ 2 = (w z - w (Function.update z j t)) ^ 2 by ring]

/-- Oscillation in a box with sides at most `M`. -/
lemma box_osc {c : Fin d → ℤ} {ℓ : Fin d → ℕ} {M : ℕ} (hM : ∀ j, ℓ j ≤ M)
    (w : (Fin d → ℤ) → ℝ) {z z' : Fin d → ℤ} (hz : z ∈ latBox c ℓ) (hz' : z' ∈ latBox c ℓ) :
    (w z' - w z) ^ 2 ≤ (d : ℝ) ^ 2 * (M * startEnergy (latBox c ℓ) w) := by
  have hmem : ∀ T : Finset (Fin d), T.piecewise z' z ∈ latBox c ℓ := by
    intro T
    rw [ExDensity.mem_latBox] at hz hz' ⊢
    intro i
    by_cases hi : i ∈ T
    · simpa [hi] using hz' i
    · simpa [hi] using hz i
  set E := M * startEnergy (latBox c ℓ) w with hE
  have hE0 : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (startEnergy_nonneg _ _)
  have h : ∀ T : Finset (Fin d), |w (T.piecewise z' z) - w z| ≤ T.card * Real.sqrt E := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T hj ih =>
      have h1 := hmem (insert j T)
      rw [Finset.piecewise_insert] at h1 ⊢
      have h2 := line_osc' hM w (hmem T) h1
      rw [Finset.card_insert_of_notMem hj]
      push_cast
      have h3 := abs_add_le (w (Function.update (T.piecewise z' z) j (z' j)) - w (T.piecewise z' z))
        (w (T.piecewise z' z) - w z)
      rw [sub_add_sub_cancel] at h3
      linarith
  have h1 := h Finset.univ
  rw [Finset.piecewise_univ, Finset.card_univ, Fintype.card_fin] at h1
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt hE0] at h2

end Path

variable {d L l : ℕ} [NeZero L]

/-- Energy of the bonds that start in the cell `i`. -/
def cellEnergy (l : ℕ) (i : Fin d → Fin (L + 1)) (v : Site d L → ℝ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Site d L => torCell l x = i),
    ∑ j : Fin d, (v (x + Pi.single j 1) - v x) ^ 2

lemma cellEnergy_nonneg (l : ℕ) (i : Fin d → Fin (L + 1)) (v : Site d L → ℝ) :
    0 ≤ cellEnergy l i v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sum_cellEnergy (l : ℕ) (v : Site d L → ℝ) : ∑ i, cellEnergy l i v = torEnergy v :=
  Finset.sum_fiberwise _ _ _

lemma cell_osc (hl : 1 ≤ l) (hlL : l ≤ L) (v : Site d L → ℝ) {y z : Site d L}
    (h : torCell l y = torCell l z) :
    (v y - v z) ^ 2 ≤ (d : ℝ) ^ 2 * ((2 * l : ℕ) * cellEnergy l (torCell l z) v) := by
  obtain ⟨h1, h2⟩ := Measurement.cellSites_eq hl hlL (cellSites_nonempty z)
  have hy : valPt y ∈ cellSites d l L (torCell l z) := valPt_mem_cellSites.mpr h
  have hz : valPt z ∈ cellSites d l L (torCell l z) := valPt_mem_cellSites.mpr rfl
  have h3 : startEnergy (cellSites d l L (torCell l z)) (fun u => v (toTorus L u)) =
      cellEnergy l (torCell l z) v := by
    unfold startEnergy cellEnergy
    rw [← sum_cellSites]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [toTorus_add, toTorus_single, Int.cast_one]
  rw [← h3]
  rw [h2] at hy hz ⊢
  have h4 := box_osc (fun j => (h1 j).2) (fun u => v (toTorus L u)) hz hy
  simpa only [toTorus_valPt] using h4

lemma cell_oscillation_aux (hl : 1 ≤ l) (hlL : l ≤ L) (v : Site d L → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ((Finset.univ.filter fun x : Site d L => (∃ y, torCell l y = torCell l x ∧ δ < v y) ∧
        ∃ y, torCell l y = torCell l x ∧ v y < δ / 2).card : ℝ) ≤
      2 ^ d * 8 * (d : ℝ) ^ 2 * (l : ℝ) ^ (d + 1) / δ ^ 2 * torEnergy v := by
  set F := Finset.univ.filter fun x : Site d L => (∃ y, torCell l y = torCell l x ∧ δ < v y) ∧
        ∃ y, torCell l y = torCell l x ∧ v y < δ / 2 with hF
  have h1 : (F.card : ℝ) = ∑ i, ((F.filter fun x => torCell l x = i).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := torCell l) (t := Finset.univ)
      fun x _ => Finset.mem_coe.mpr (Finset.mem_univ _)
  rw [h1, ← sum_cellEnergy l v, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hE := cellEnergy_nonneg l i v
  rcases (F.filter fun x => torCell l x = i).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · rw [h0, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hxF, rfl⟩ := Finset.mem_filter.mp hx
  obtain ⟨-, ⟨y, hy, hy1⟩, z, hz, hz1⟩ := Finset.mem_filter.mp hxF
  have h2 : ((F.filter fun x' => torCell l x' = torCell l x).card : ℝ) ≤ (2 * l : ℝ) ^ d := by
    have h3 : (F.filter fun x' => torCell l x' = torCell l x).card ≤ cellCard d L l (torCell l x) :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    exact_mod_cast h3.trans (cellCard_bounds_aux hl hlL x).2
  have h4 := cell_osc hl hlL v (hy.trans hz.symm)
  rw [hz] at h4
  push_cast at h4
  have h5 : (δ / 2) ^ 2 ≤ (v y - v z) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h6 : (1 : ℝ) ≤ 8 * (d : ℝ) ^ 2 * l / δ ^ 2 * cellEnergy l (torCell l x) v := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc _ ≤ (2 * l : ℝ) ^ d * 1 := by rw [mul_one]; exact h2
    _ ≤ (2 * l : ℝ) ^ d * (8 * (d : ℝ) ^ 2 * l / δ ^ 2 * cellEnergy l (torCell l x) v) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by rw [mul_pow, pow_succ]; ring

end HubbardCoexistence.Phys.PhaseCells
