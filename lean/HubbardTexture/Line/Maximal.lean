-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Line.Defs

/-! # The maximal function on a cycle -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open scoped BigOperators

private def cycleEnergy {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ :=
  ∑ i, u i ^ 2

private theorem cycleEnergy_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    0 ≤ cycleEnergy u := by
  exact Finset.sum_nonneg fun i _ => sq_nonneg (u i)

private theorem cycleEnergy_pos {ι : Type*} [Fintype ι] (u : ι → ℝ)
    (h : cycleEnergy u ≠ 0) : 0 < cycleEnergy u := by
  apply lt_of_not_ge
  intro hle
  exact h (le_antisymm hle (cycleEnergy_nonneg u))

private theorem cycle_cauchy {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (∑ i, u i * v i) ^ 2 ≤ cycleEnergy u * cycleEnergy v := by
  classical
  simpa only [cycleEnergy] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v)

private def cycleMean {L : ℕ} [NeZero L]
    (r : ZMod L → ℕ) (u : ZMod L → ℝ) (n : ZMod L) : ℝ :=
  1 / (r n : ℝ) *
    ∑ i ∈ Finset.range (2 * r n + 1), u (n - r n + i)

private def cycleKernel {L : ℕ} [NeZero L]
    (r : ZMod L → ℕ) (n m : ZMod L) : ℝ :=
  ∑ i ∈ Finset.range (2 * r n + 1),
    if m = n - r n + i then 1 / (r n : ℝ) else 0

private def cycleAdjoint {L : ℕ} [NeZero L]
    (r : ZMod L → ℕ) (f : ZMod L → ℝ) (m : ZMod L) : ℝ :=
  ∑ n, cycleKernel r n m * f n

private theorem cycleMean_nonneg {L : ℕ} [NeZero L]
    (r : ZMod L → ℕ) (u : ZMod L → ℝ)
    (hu : ∀ n, 0 ≤ u n) (n : ZMod L) :
    0 ≤ cycleMean r u n := by
  unfold cycleMean
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hu _)

private theorem radius_mass_le_three (r : ℕ) (hr : 1 ≤ r) :
    1 / (r : ℝ) * ((2 * r + 1 : ℕ) : ℝ) ≤ 3 := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hdiv : ((2 * r + 1 : ℕ) : ℝ) / (r : ℝ) ≤ 3 := by
    apply (div_le_iff₀ hr0).2
    push_cast
    linarith
  calc
    1 / (r : ℝ) * ((2 * r + 1 : ℕ) : ℝ) =
        ((2 * r + 1 : ℕ) : ℝ) / (r : ℝ) := by ring
    _ ≤ 3 := hdiv

private theorem cycleMean_eq_kernel {L : ℕ} [NeZero L]
    (r : ZMod L → ℕ) (u : ZMod L → ℝ) (n : ZMod L) :
    cycleMean r u n = ∑ m, cycleKernel r n m * u m := by
  classical
  unfold cycleMean cycleKernel
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [Finset.mul_sum, ite_mul]

private theorem cycle_duality {L : ℕ} [NeZero L]
    (r : ZMod L → ℕ) (u f : ZMod L → ℝ) :
    (∑ n, cycleMean r u n * f n) =
      ∑ m, u m * cycleAdjoint r f m := by
  classical
  simp_rw [cycleMean_eq_kernel, cycleAdjoint, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  ring

private theorem cycleMean_crude {L : ℕ} [NeZero L]
    (r : ZMod L → ℕ) (hr : ∀ n, 1 ≤ r n)
    (u : ZMod L → ℝ) (hu : ∀ n, 0 ≤ u n) :
    cycleEnergy (cycleMean r u) ≤
      (9 * (Fintype.card (ZMod L) : ℝ) ^ 2) * cycleEnergy u := by
  classical
  let N : ℝ := (Fintype.card (ZMod L) : ℝ)
  let U : ℝ := ∑ m, u m
  have hN : 0 ≤ N := by
    dsimp [N]
    positivity
  have hU : 0 ≤ U := by
    dsimp [U]
    exact Finset.sum_nonneg fun m _ => hu m
  have hmass (n : ZMod L) : cycleMean r u n ≤ 3 * U := by
    have hpoint :
        (∑ i ∈ Finset.range (2 * r n + 1), u (n - r n + i)) ≤
          ((2 * r n + 1 : ℕ) : ℝ) * U := by
      calc
        _ ≤ ∑ i ∈ Finset.range (2 * r n + 1), U := by
          apply Finset.sum_le_sum
          intro i hi
          dsimp [U]
          exact Finset.single_le_sum (fun m _ => hu m) (Finset.mem_univ _)
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc
      cycleMean r u n ≤
          1 / (r n : ℝ) * (((2 * r n + 1 : ℕ) : ℝ) * U) := by
        exact mul_le_mul_of_nonneg_left hpoint (by positivity)
      _ = (1 / (r n : ℝ) * ((2 * r n + 1 : ℕ) : ℝ)) * U := by ring
      _ ≤ 3 * U :=
        mul_le_mul_of_nonneg_right (radius_mass_le_three (r n) (hr n)) hU
  have hsq : U ^ 2 ≤ N * cycleEnergy u := by
    simpa [U, N, cycleEnergy] using
      (cycle_cauchy (fun _ : ZMod L => (1 : ℝ)) u)
  calc
    cycleEnergy (cycleMean r u) ≤ ∑ n : ZMod L, (3 * U) ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      exact
        (sq_le_sq₀ (cycleMean_nonneg r u hu n)
          (mul_nonneg (by norm_num) hU)).2 (hmass n)
    _ = N * (3 * U) ^ 2 := by
      simp [N, nsmul_eq_mul]
    _ = (9 * N) * U ^ 2 := by ring
    _ ≤ (9 * N) * (N * cycleEnergy u) :=
      mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num) hN)
    _ = (9 * (Fintype.card (ZMod L) : ℝ) ^ 2) * cycleEnergy u := by
      dsimp [N]
      ring

private def cycleCount {L : ℕ} [NeZero L]
    (s : ℕ) (n m : ZMod L) : ℝ :=
  ∑ i ∈ Finset.range (2 * s + 1),
    if m = n - s + i then 1 else 0

private theorem cycleKernel_nonneg {L : ℕ} [NeZero L]
    (r : ZMod L → ℕ) (n m : ZMod L) :
    0 ≤ cycleKernel r n m := by
  classical
  unfold cycleKernel
  apply Finset.sum_nonneg
  intro i hi
  split_ifs <;> positivity

private theorem cycleKernel_eq_count {L : ℕ} [NeZero L]
    (r : ZMod L → ℕ) (n m : ZMod L) :
    cycleKernel r n m = 1 / (r n : ℝ) * cycleCount (r n) n m := by
  classical
  unfold cycleKernel cycleCount
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs <;> simp

private theorem cycleCount_shift {L : ℕ} [NeZero L]
    (a b : ZMod L) (r s i : ℕ) (hrs : r ≤ s)
    (hi : i < 2 * r + 1) :
    cycleCount s b (a - r + i) ≤ cycleCount (2 * s) b a := by
  classical
  let d : ℕ := s + r - i
  have hd : d + i = s + r := by
    dsimp [d]
    omega
  have hdcast :
      (d : ZMod L) + (i : ZMod L) = (s : ZMod L) + (r : ZMod L) := by
    simpa only [Nat.cast_add] using
      congrArg (fun k : ℕ => (k : ZMod L)) hd
  have heq (k : ℕ) :
      a - (r : ZMod L) + (i : ZMod L) =
          b - (s : ZMod L) + (k : ZMod L) ↔
        a = b - ((2 * s : ℕ) : ZMod L) + ((k + d : ℕ) : ZMod L) := by
    push_cast
    constructor
    · intro h
      linear_combination h - hdcast
    · intro h
      linear_combination h + hdcast
  let p : ℕ → ℝ := fun k =>
    if a = b - ((2 * s : ℕ) : ZMod L) + (k : ZMod L) then 1 else 0
  have hsub :
      (Finset.range (2 * s + 1)).image (fun k : ℕ => k + d) ⊆
        Finset.range (2 * (2 * s) + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    have hj' := Finset.mem_range.mp hj
    apply Finset.mem_range.mpr
    dsimp [d]
    omega
  calc
    cycleCount s b (a - r + i) =
        ∑ k ∈ Finset.range (2 * s + 1), p (k + d) := by
      unfold cycleCount
      apply Finset.sum_congr rfl
      intro k hk
      dsimp [p]
      simp only [heq k]
    _ = ∑ k ∈ (Finset.range (2 * s + 1)).image (fun k : ℕ => k + d),
        p k := by
      symm
      apply Finset.sum_image
      intro x hx y hy hxy
      exact Nat.add_right_cancel hxy
    _ ≤ ∑ k ∈ Finset.range (2 * (2 * s) + 1), p k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro k hk hnot
      dsimp [p]
      split_ifs <;> norm_num
    _ = cycleCount (2 * s) b a := rfl

private theorem cycleKernel_shift {L : ℕ} [NeZero L]
    (r : ZMod L → ℕ) (hr : ∀ n, 1 ≤ r n)
    (n m : ZMod L) (hnm : r n ≤ r m)
    (i : ℕ) (hi : i < 2 * r n + 1) :
    cycleKernel r m (n - r n + i) ≤
      2 * cycleKernel (fun a => 2 * r a) m n := by
  have hcount := cycleCount_shift n m (r n) (r m) i hnm hi
  have hm : (0 : ℝ) < (r m : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hr m))
  calc
    cycleKernel r m (n - r n + i) =
        1 / (r m : ℝ) * cycleCount (r m) m (n - r n + i) :=
      cycleKernel_eq_count r m (n - r n + i)
    _ ≤ 1 / (r m : ℝ) * cycleCount (2 * r m) m n :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = 2 * cycleKernel (fun a => 2 * r a) m n := by
      rw [cycleKernel_eq_count]
      push_cast
      field_simp [ne_of_gt hm] <;> ring

private theorem cycleKernel_overlap_ordered {L : ℕ} [NeZero L]
    (r : ZMod L → ℕ) (hr : ∀ n, 1 ≤ r n)
    (n m : ZMod L) (hnm : r n ≤ r m) :
    (∑ z, cycleKernel r n z * cycleKernel r m z) ≤
      6 * cycleKernel (fun a => 2 * r a) m n := by
  classical
  have hk := cycleKernel_nonneg (fun a => 2 * r a) m n
  calc
    (∑ z, cycleKernel r n z * cycleKernel r m z) =
        cycleMean r (fun z => cycleKernel r m z) n :=
      (cycleMean_eq_kernel r (fun z => cycleKernel r m z) n).symm
    _ = 1 / (r n : ℝ) *
        ∑ i ∈ Finset.range (2 * r n + 1),
          cycleKernel r m (n - r n + i) := rfl
    _ ≤ 1 / (r n : ℝ) *
        ∑ i ∈ Finset.range (2 * r n + 1),
          2 * cycleKernel (fun a => 2 * r a) m n := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      apply Finset.sum_le_sum
      intro i hi
      exact cycleKernel_shift r hr n m hnm i (Finset.mem_range.mp hi)
    _ = (1 / (r n : ℝ) * ((2 * r n + 1 : ℕ) : ℝ)) *
        (2 * cycleKernel (fun a => 2 * r a) m n) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] <;> ring
    _ ≤ 3 * (2 * cycleKernel (fun a => 2 * r a) m n) :=
      mul_le_mul_of_nonneg_right (radius_mass_le_three (r n) (hr n))
        (mul_nonneg (by norm_num) hk)
    _ = 6 * cycleKernel (fun a => 2 * r a) m n := by ring

private theorem cycleKernel_overlap {L : ℕ} [NeZero L]
    (r : ZMod L → ℕ) (hr : ∀ n, 1 ≤ r n)
    (n m : ZMod L) :
    (∑ z, cycleKernel r n z * cycleKernel r m z) ≤
      6 * (cycleKernel (fun a => 2 * r a) n m +
        cycleKernel (fun a => 2 * r a) m n) := by
  classical
  rcases le_total (r n) (r m) with hnm | hmn
  · have h := cycleKernel_overlap_ordered r hr n m hnm
    have hk := cycleKernel_nonneg (fun a => 2 * r a) n m
    linarith
  · have h := cycleKernel_overlap_ordered r hr m n hmn
    have heq :
        (∑ z, cycleKernel r m z * cycleKernel r n z) =
          ∑ z, cycleKernel r n z * cycleKernel r m z := by
      apply Finset.sum_congr rfl
      intro z hz
      ring
    rw [heq] at h
    have hk := cycleKernel_nonneg (fun a => 2 * r a) m n
    linarith

private theorem cycle_adjoint_energy {L : ℕ} [NeZero L]
    (r : ZMod L → ℕ) (f : ZMod L → ℝ) :
    cycleEnergy (cycleAdjoint r f) =
      ∑ n, ∑ m, f n * f m *
        (∑ z, cycleKernel r n z * cycleKernel r m z) := by
  classical
  calc
    cycleEnergy (cycleAdjoint r f) =
        ∑ z, ∑ n, ∑ m,
          (cycleKernel r n z * f n) * (cycleKernel r m z * f m) := by
      simp only [cycleEnergy]
      apply Finset.sum_congr rfl
      intro z hz
      simp only [cycleAdjoint, pow_two]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mul_sum]
    _ = ∑ n, ∑ m, ∑ z,
        (cycleKernel r n z * f n) * (cycleKernel r m z * f m) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.sum_comm]
    _ = ∑ n, ∑ m, f n * f m *
        (∑ z, cycleKernel r n z * cycleKernel r m z) := by
      apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      ring

private theorem cycle_adjoint_estimate {L : ℕ} [NeZero L]
    (r : ZMod L → ℕ) (hr : ∀ n, 1 ≤ r n)
    (f : ZMod L → ℝ) (hf : ∀ n, 0 ≤ f n) :
    cycleEnergy (cycleAdjoint r f) ≤
      12 * ∑ n, f n * cycleMean (fun m => 2 * r m) f n := by
  classical
  have hforward :
      (∑ n, ∑ m, f n * f m *
        cycleKernel (fun a => 2 * r a) n m) =
        ∑ n, f n * cycleMean (fun a => 2 * r a) f n := by
    simp_rw [cycleMean_eq_kernel, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro m hm
    ring
  have hbackward :
      (∑ n, ∑ m, f n * f m *
        cycleKernel (fun a => 2 * r a) m n) =
        ∑ n, f n * cycleMean (fun a => 2 * r a) f n := by
    calc
      _ = ∑ n, ∑ m, f n * f m *
          cycleKernel (fun a => 2 * r a) n m := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro n hn
        apply Finset.sum_congr rfl
        intro m hm
        ring
      _ = _ := hforward
  calc
    cycleEnergy (cycleAdjoint r f) =
        ∑ n, ∑ m, f n * f m *
          (∑ z, cycleKernel r n z * cycleKernel r m z) :=
      cycle_adjoint_energy r f
    _ ≤ ∑ n, ∑ m, f n * f m *
        (6 * (cycleKernel (fun a => 2 * r a) n m +
          cycleKernel (fun a => 2 * r a) m n)) := by
      apply Finset.sum_le_sum
      intro n hn
      apply Finset.sum_le_sum
      intro m hm
      exact mul_le_mul_of_nonneg_left (cycleKernel_overlap r hr n m)
        (mul_nonneg (hf n) (hf m))
    _ = 6 * (∑ n, ∑ m, f n * f m *
          cycleKernel (fun a => 2 * r a) n m) +
        6 * (∑ n, ∑ m, f n * f m *
          cycleKernel (fun a => 2 * r a) m n) := by
      calc
        _ = ∑ n, ∑ m,
            (6 * (f n * f m * cycleKernel (fun a => 2 * r a) n m) +
              6 * (f n * f m * cycleKernel (fun a => 2 * r a) m n)) := by
          apply Finset.sum_congr rfl
          intro n hn
          apply Finset.sum_congr rfl
          intro m hm
          ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 12 * ∑ n, f n * cycleMean (fun m => 2 * r m) f n := by
      rw [hforward, hbackward]
      ring

private theorem cycle_duality_bound {ι : Type*} [Fintype ι]
    (u v w : ι → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hdual : cycleEnergy v = ∑ i, u i * w i)
    (hstar : cycleEnergy w ≤ D * cycleEnergy v) :
    cycleEnergy v ≤ D * cycleEnergy u := by
  have hc : cycleEnergy v ^ 2 ≤ cycleEnergy u * cycleEnergy w := by
    rw [hdual]
    exact cycle_cauchy u w
  have hupper : cycleEnergy v ^ 2 ≤ D * cycleEnergy u * cycleEnergy v := by
    calc
      cycleEnergy v ^ 2 ≤ cycleEnergy u * cycleEnergy w := hc
      _ ≤ cycleEnergy u * (D * cycleEnergy v) :=
        mul_le_mul_of_nonneg_left hstar (cycleEnergy_nonneg u)
      _ = D * cycleEnergy u * cycleEnergy v := by ring
  by_contra h
  have hlt : D * cycleEnergy u < cycleEnergy v := lt_of_not_ge h
  have hvpos : 0 < cycleEnergy v :=
    lt_of_le_of_lt (mul_nonneg hD (cycleEnergy_nonneg u)) hlt
  have hgap : 0 < cycleEnergy v - D * cycleEnergy u := sub_pos.mpr hlt
  have hp := mul_pos hvpos hgap
  nlinarith

private theorem cycle_uniform_bound {L : ℕ} [NeZero L]
    (r₀ : ZMod L → ℕ) (hr₀ : ∀ n, 1 ≤ r₀ n)
    (u₀ : ZMod L → ℝ) (hu₀ : ∀ n, 0 ≤ u₀ n) :
    cycleEnergy (cycleMean r₀ u₀) ≤ 144 * cycleEnergy u₀ := by
  classical
  let B : ℝ := 9 * (Fintype.card (ZMod L) : ℝ) ^ 2
  let S : Set ℝ :=
    {b | ∃ (r : ZMod L → ℕ) (u : ZMod L → ℝ),
      (∀ n, 1 ≤ r n) ∧ (∀ n, 0 ≤ u n) ∧
        b = cycleEnergy (cycleMean r u) / cycleEnergy u}
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hzero : (0 : ℝ) ∈ S := by
    refine ⟨(fun _ => 1), (fun _ => 0), ?_, ?_, ?_⟩
    · intro n
      norm_num
    · intro n
      norm_num
    · simp [cycleEnergy, cycleMean]
  have hbdd : BddAbove S := by
    refine ⟨B, ?_⟩
    intro x hx
    rcases hx with ⟨r, u, hr, hu, rfl⟩
    by_cases he : cycleEnergy u = 0
    · simpa only [he, div_zero] using hB
    · exact (div_le_iff₀ (cycleEnergy_pos u he)).2 (cycleMean_crude r hr u hu)
  let C : ℝ := sSup S
  have hCnonneg : 0 ≤ C := le_csSup hbdd hzero
  have hbound (r : ZMod L → ℕ) (u : ZMod L → ℝ)
      (hr : ∀ n, 1 ≤ r n) (hu : ∀ n, 0 ≤ u n) :
      cycleEnergy (cycleMean r u) ≤ C * cycleEnergy u := by
    by_cases he : cycleEnergy u = 0
    · have h := cycleMean_crude r hr u hu
      simpa only [he, mul_zero] using h
    · have hm : cycleEnergy (cycleMean r u) / cycleEnergy u ∈ S :=
        ⟨r, u, hr, hu, rfl⟩
      exact (div_le_iff₀ (cycleEnergy_pos u he)).1 (le_csSup hbdd hm)
  let D : ℝ := 72 + C / 2
  have hD : 0 ≤ D := by
    change 0 ≤ 72 + C / 2
    linarith
  have hstar (r : ZMod L → ℕ) (f : ZMod L → ℝ)
      (hr : ∀ n, 1 ≤ r n) (hf : ∀ n, 0 ≤ f n) :
      cycleEnergy (cycleAdjoint r f) ≤ D * cycleEnergy f := by
    have hest := cycle_adjoint_estimate r hr f hf
    have hdouble :
        cycleEnergy (cycleMean (fun n => 2 * r n) f) ≤ C * cycleEnergy f := by
      apply hbound (fun n => 2 * r n) f
      · intro n
        have hn := hr n
        omega
      · exact hf
    have hyoung :
        12 * (∑ n, f n * cycleMean (fun m => 2 * r m) f n) ≤
          72 * cycleEnergy f +
            (1 / 2 : ℝ) * cycleEnergy (cycleMean (fun m => 2 * r m) f) := by
      calc
        _ = ∑ n, 12 * (f n * cycleMean (fun m => 2 * r m) f n) := by
          rw [Finset.mul_sum]
        _ ≤ ∑ n, (72 * f n ^ 2 +
            (1 / 2 : ℝ) * cycleMean (fun m => 2 * r m) f n ^ 2) := by
          apply Finset.sum_le_sum
          intro n hn
          nlinarith [sq_nonneg
            (12 * f n - cycleMean (fun m => 2 * r m) f n)]
        _ = _ := by
          simp only [cycleEnergy, Finset.sum_add_distrib, ← Finset.mul_sum]
    change cycleEnergy (cycleAdjoint r f) ≤ (72 + C / 2) * cycleEnergy f
    nlinarith [hest, hyoung, hdouble]
  have himproved (r : ZMod L → ℕ) (u : ZMod L → ℝ)
      (hr : ∀ n, 1 ≤ r n) (hu : ∀ n, 0 ≤ u n) :
      cycleEnergy (cycleMean r u) ≤ D * cycleEnergy u := by
    have hs := hstar r (cycleMean r u) hr (cycleMean_nonneg r u hu)
    have hd :
        cycleEnergy (cycleMean r u) =
          ∑ m, u m * cycleAdjoint r (cycleMean r u) m := by
      simpa only [cycleEnergy, pow_two] using
        (cycle_duality r u (cycleMean r u))
    exact cycle_duality_bound u (cycleMean r u)
      (cycleAdjoint r (cycleMean r u)) D hD hd hs
  have hCD : C ≤ D := by
    change sSup S ≤ D
    refine csSup_le ⟨0, hzero⟩ ?_
    intro x hx
    rcases hx with ⟨r, u, hr, hu, rfl⟩
    by_cases he : cycleEnergy u = 0
    · simpa only [he, div_zero] using hD
    · exact (div_le_iff₀ (cycleEnergy_pos u he)).2 (himproved r u hr hu)
  have hC144 : C ≤ 144 := by
    change C ≤ 72 + C / 2 at hCD
    linarith
  calc
    cycleEnergy (cycleMean r₀ u₀) ≤ C * cycleEnergy u₀ :=
      hbound r₀ u₀ hr₀ hu₀
    _ ≤ 144 * cycleEnergy u₀ :=
      mul_le_mul_of_nonneg_right hC144 (cycleEnergy_nonneg u₀)

/-- The inequality of Hardy and Littlewood in `ℓ²` on a cycle, for means over intervals `[n - r, n + r]` whose radius
`r(n)` depends on `n`. -/
theorem maximal_cycle : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (u : ZMod L → ℝ) (r : ZMod L → ℕ), (∀ n, 0 ≤ u n) →
    (∀ n, 1 ≤ r n ∧ 2 * r n + 1 ≤ L) →
    ∑ n, (1 / (r n : ℝ) * ∑ i ∈ Finset.range (2 * r n + 1), u (n - r n + i)) ^ 2 ≤ C * ∑ n, u n ^ 2 := by
  refine ⟨144, by norm_num, ?_⟩
  intro L hL u r hu hr
  simpa only [cycleEnergy, cycleMean] using
    (cycle_uniform_bound r (fun n => (hr n).1) u hu)

end HubbardTexture
