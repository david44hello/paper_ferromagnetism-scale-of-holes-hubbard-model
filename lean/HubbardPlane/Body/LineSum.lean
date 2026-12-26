-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Body.LineGeo
public import HubbardTexture.Line.Maximal

/-! # Sums over the torus of sums over windows (Appendix F) -/

@[expose] public section

noncomputable section

namespace HubbardPlane.Ln

open HubbardDoping.Spin HubbardDoping.Body Finset

variable {L : ℕ} [NeZero L]

/-- `x - r e_a`. -/
def bk (a : Fin 2) (x : T2 L) (r : ℕ) : T2 L := x - Pi.single a (r : ZMod L)

omit [NeZero L] in
lemma stp_bk (a : Fin 2) (x : T2 L) (r : ℕ) : stp a (bk a x r) r = x := by simp [stp, bk]

omit [NeZero L] in
lemma stp_bk_add (a : Fin 2) (x : T2 L) (r i : ℕ) : stp a (bk a x r) (r + i) = stp a x i := by rw [← stp_add, stp_bk]

omit [NeZero L] in
lemma stp_bk_le (a : Fin 2) (x : T2 L) {r i : ℕ} (h : i ≤ r) : stp a (bk a x r) i = bk a x (r - i) := by
  simp only [stp, bk, Nat.cast_sub h, Pi.single_sub]; abel

lemma sum_stp (a : Fin 2) (f : T2 L → ℝ) (i : ℕ) : ∑ x, f (stp a x i) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight (Pi.single a (i : ZMod L) : T2 L)) f

lemma sum_bk (a : Fin 2) (f : T2 L → ℝ) (i : ℕ) : ∑ x, f (bk a x i) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.subRight (Pi.single a (i : ZMod L) : T2 L)) f

lemma sum_window (a : Fin 2) (f : T2 L → ℝ) (s : ℕ) : ∑ x, ∑ i ∈ range s, f (stp a x i) = s * ∑ x, f x := by
  rw [sum_comm]
  simp [sum_stp]

/-- Windows of length `s`: the constant is one. -/
lemma window_sq (a : Fin 2) (f : T2 L → ℝ) (s : ℕ) :
    ∑ x, (∑ i ∈ range s, f (stp a x i)) ^ 2 ≤ (s : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
  calc _ ≤ ∑ x, (s : ℝ) * ∑ i ∈ range s, f (stp a x i) ^ 2 := by
        refine sum_le_sum fun x _ => ?_
        simpa using sq_sum_le_card_mul_sum_sq (s := range s) (f := fun i => f (stp a x i))
    _ = s * (s * ∑ x, f x ^ 2) := by rw [← mul_sum, sum_window a (fun x => f x ^ 2)]
    _ = _ := by ring

open Classical in
/-- A function that lives on the bonds across walls. -/
lemma wall_cs {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (a : Fin 2) (f : T2 L → ℝ)
    (hf : ∀ x, cellIdx l v x = cellIdx l v (x + ee a) → f x = 0) (x : T2 L) (s : ℕ) :
    (l : ℝ) * (∑ i ∈ range s, f (stp a x i)) ^ 2 ≤ ((s : ℝ) + 2 * l) * ∑ i ∈ range s, f (stp a x i) ^ 2 := by
  have h1 : ∑ i ∈ range s, f (stp a x i) =
      ∑ i ∈ (range s).filter fun i => cellIdx l v (stp a x i) ≠ cellIdx l v (stp a x i + ee a), f (stp a x i) := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · exact hf _ (not_not.1 h)
  have h2 : ((l : ℝ) * ((range s).filter fun i => cellIdx l v (stp a x i) ≠ cellIdx l v (stp a x i + ee a)).card) ≤ (s : ℝ) + 2 * l := by
    exact_mod_cast wall_count hl hL v a x s
  have h3 := sq_sum_le_card_mul_sum_sq (s := (range s).filter fun i => cellIdx l v (stp a x i) ≠ cellIdx l v (stp a x i + ee a))
    (f := fun i => f (stp a x i))
  have h4 : ∑ i ∈ (range s).filter fun i => cellIdx l v (stp a x i) ≠ cellIdx l v (stp a x i + ee a), f (stp a x i) ^ 2 ≤
      ∑ i ∈ range s, f (stp a x i) ^ 2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have h5 : 0 ≤ ∑ i ∈ (range s).filter fun i => cellIdx l v (stp a x i) ≠ cellIdx l v (stp a x i + ee a), f (stp a x i) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [h1]
  calc _ ≤ (l : ℝ) * (_ * _) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ = (l * ((range s).filter fun i => cellIdx l v (stp a x i) ≠ cellIdx l v (stp a x i + ee a)).card) * _ := by ring
    _ ≤ _ := mul_le_mul h2 h4 h5 (by positivity)

/-- The same, summed over the torus, for windows with at least `l` sites. -/
lemma wall_window_sq {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (a : Fin 2) (f : T2 L → ℝ)
    (hf : ∀ x, cellIdx l v x = cellIdx l v (x + ee a) → f x = 0) (s : ℕ) (hs : l ≤ s) :
    ∑ x, (∑ i ∈ range s, f (stp a x i)) ^ 2 ≤ 3 * (s : ℝ) ^ 2 / l * ∑ x, f x ^ 2 := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hs' : (l : ℝ) ≤ s := by exact_mod_cast hs
  have h : (l : ℝ) * ∑ x, (∑ i ∈ range s, f (stp a x i)) ^ 2 ≤ 3 * (s : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
    calc _ = ∑ x, (l : ℝ) * (∑ i ∈ range s, f (stp a x i)) ^ 2 := by rw [mul_sum]
      _ ≤ ∑ x, (3 * s : ℝ) * ∑ i ∈ range s, f (stp a x i) ^ 2 := by
          refine sum_le_sum fun x _ => (wall_cs hl hL v a f hf x s).trans ?_
          have : 0 ≤ ∑ i ∈ range s, f (stp a x i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
          gcongr
          linarith
      _ = (3 * s) * (s * ∑ x, f x ^ 2) := by rw [← mul_sum, sum_window a (fun x => f x ^ 2)]
      _ = _ := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hl0]
  linarith

/-- The maximal inequality on all lines in one direction. -/
theorem maximal_tor : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (a : Fin 2) (u : T2 L → ℝ) (r : T2 L → ℕ), (∀ x, 0 ≤ u x) →
    (∀ x, 1 ≤ r x ∧ 2 * r x + 1 ≤ L) →
    ∑ x, (1 / (r x : ℝ) * ∑ i ∈ range (2 * r x + 1), u (stp a (bk a x (r x)) i)) ^ 2 ≤ C * ∑ x, u x ^ 2 := by
  obtain ⟨C, hC, hmax⟩ := HubbardTexture.maximal_cycle
  refine ⟨C, hC, fun L _ a u r hu hr => ?_⟩
  have hLpos : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have avg : ∀ f : T2 L → ℝ, ∑ c : T2 L, ∑ n : ZMod L, f (c + Pi.single a n) = L * ∑ x, f x := by
    intro f
    rw [sum_comm]
    have : ∀ n : ZMod L, ∑ c : T2 L, f (c + Pi.single a n) = ∑ x, f x := fun n =>
      Equiv.sum_comp (Equiv.addRight (Pi.single a n : T2 L)) f
    simp [this, ZMod.card]
  have h : ∀ c : T2 L, ∑ n : ZMod L, (1 / (r (c + Pi.single a n) : ℝ) * ∑ i ∈ range (2 * r (c + Pi.single a n) + 1),
      u (stp a (bk a (c + Pi.single a n) (r (c + Pi.single a n))) i)) ^ 2 ≤ C * ∑ n : ZMod L, u (c + Pi.single a n) ^ 2 := by
    intro c
    have := hmax L (fun n => u (c + Pi.single a n)) (fun n => r (c + Pi.single a n)) (fun _ => hu _) (fun _ => hr _)
    refine le_trans (le_of_eq ?_) this
    refine sum_congr rfl fun n _ => ?_
    congr 2
    refine sum_congr rfl fun i _ => ?_
    congr 1
    simp only [stp, bk, Pi.single_add, Pi.single_sub]
    abel
  have h2 := sum_le_sum fun c (_ : c ∈ (univ : Finset (T2 L))) => h c
  rw [← mul_sum, avg (fun x => u x ^ 2),
    avg (fun x => (1 / (r x : ℝ) * ∑ i ∈ range (2 * r x + 1), u (stp a (bk a x (r x)) i)) ^ 2)] at h2
  have h3 : (L : ℝ) * ∑ x, (1 / (r x : ℝ) * ∑ i ∈ range (2 * r x + 1), u (stp a (bk a x (r x)) i)) ^ 2 ≤
      L * (C * ∑ x, u x ^ 2) := by linarith
  exact le_of_mul_le_mul_left h3 hLpos

/-- `∑_k max(k, s₀)⁻² ≤ 3 / s₀`. -/
lemma sum_inv_max (s₀ : ℕ) (hs : 1 ≤ s₀) (n : ℕ) : ∑ k ∈ range n, 1 / (max (k : ℝ) s₀) ^ 2 ≤ (3 : ℝ) / s₀ := by
  have hs0 : (1 : ℝ) ≤ s₀ := by exact_mod_cast hs
  have hs1 : (0 : ℝ) < s₀ := by linarith
  have key : ∑ k ∈ range n, 1 / (max (k : ℝ) s₀) ^ 2 ≤ min (n : ℝ) s₀ / (s₀ : ℝ) ^ 2 + 2 * (1 / s₀ - 1 / max (n : ℝ) s₀) := by
    induction n with
    | zero => simp [min_eq_left hs1.le, max_eq_right hs1.le]
    | succ n ih =>
      rw [sum_range_succ]
      rcases Nat.lt_or_ge n s₀ with h | h
      · have h1 : (n : ℝ) + 1 ≤ s₀ := by exact_mod_cast h
        push_cast
        rw [max_eq_right (by linarith : (n : ℝ) ≤ s₀), min_eq_left (by linarith : (n : ℝ) ≤ s₀)] at ih
        rw [max_eq_right (by linarith : (n : ℝ) ≤ s₀), min_eq_left h1, max_eq_right h1, add_div]
        linarith
      · have h1 : (s₀ : ℝ) ≤ n := by exact_mod_cast h
        have hn : (0 : ℝ) < n := by linarith
        push_cast
        rw [max_eq_left h1, min_eq_right h1] at ih
        rw [max_eq_left h1, min_eq_right (by linarith : (s₀ : ℝ) ≤ n + 1), max_eq_left (by linarith : (s₀ : ℝ) ≤ n + 1)]
        have h2 : 1 / (n : ℝ) ^ 2 ≤ 2 * (1 / n - 1 / (n + 1)) := by
          have e : 2 * (1 / (n : ℝ) - 1 / (n + 1)) = 2 / (n * (n + 1)) := by field_simp; ring
          rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
  refine key.trans ?_
  have h1 : min (n : ℝ) s₀ / (s₀ : ℝ) ^ 2 ≤ 1 / s₀ := by
    rw [div_le_div_iff₀ (by positivity) hs1]
    nlinarith [min_le_right (n : ℝ) s₀]
  have h2 : 0 ≤ 1 / max (n : ℝ) s₀ := by positivity
  have e : (3 : ℝ) / s₀ = 1 / s₀ + 2 * (1 / s₀) := by ring
  rw [e]
  linarith

/-- Equation (F.8): every site `m` occurs in few windows, if they are counted with the weight `r̂⁻²`. -/
theorem hat_count (a : Fin 2) (f : T2 L → ℝ) (hf : ∀ x, 0 ≤ f x) (s₀ : ℕ) (hs : 1 ≤ s₀) (r ρ : T2 L → ℕ)
    (hρ : ∀ x, ρ x ≤ 2 * max (r x) s₀) :
    ∑ x, 1 / ((max (r x) s₀ : ℕ) : ℝ) ^ 2 * ∑ i ∈ range (2 * ρ x + 1), f (stp a (bk a x (ρ x)) i) ≤ 24 / s₀ * ∑ x, f x := by
  classical
  have hs1 : (0 : ℝ) < s₀ := by exact_mod_cast hs
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ρ x ≤ M := ⟨univ.sup ρ, fun x => le_sup (f := ρ) (mem_univ x)⟩
  have split : ∀ x, ∑ i ∈ range (2 * ρ x + 1), f (stp a (bk a x (ρ x)) i) ≤
      ∑ k ∈ range (ρ x + 1), (f (stp a x k) + f (bk a x k)) := by
    intro x
    have e : 2 * ρ x + 1 = ρ x + (ρ x + 1) := by ring
    rw [e, sum_range_add, sum_add_distrib, add_comm]
    refine add_le_add (le_of_eq (sum_congr rfl fun i _ => by rw [stp_bk_add])) ?_
    calc ∑ i ∈ range (ρ x), f (stp a (bk a x (ρ x)) i) ≤ ∑ i ∈ range (ρ x + 1), f (stp a (bk a x (ρ x)) i) := by
          rw [sum_range_succ]; linarith [hf (stp a (bk a x (ρ x)) (ρ x))]
      _ = ∑ i ∈ range (ρ x + 1), f (bk a x (ρ x - i)) := by
          refine sum_congr rfl fun i hi => ?_
          rw [stp_bk_le a x (by have := mem_range.1 hi; omega)]
      _ = _ := by simpa using sum_range_reflect (fun k => f (bk a x k)) (ρ x + 1)
  have weight : ∀ x k, k < ρ x + 1 → 1 / ((max (r x) s₀ : ℕ) : ℝ) ^ 2 ≤ 4 * (1 / (max (k : ℝ) s₀) ^ 2) := by
    intro x k hk
    have h1 : max k s₀ ≤ 2 * max (r x) s₀ := by have := hρ x; omega
    have h2 : max (k : ℝ) s₀ ≤ 2 * ((max (r x) s₀ : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : (0 : ℝ) < max (k : ℝ) s₀ := lt_max_of_lt_right hs1
    have h4 : (0 : ℝ) < ((max (r x) s₀ : ℕ) : ℝ) := by linarith
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc _ ≤ ∑ x, ∑ k ∈ range (M + 1), 4 * (1 / (max (k : ℝ) s₀) ^ 2) * (f (stp a x k) + f (bk a x k)) := by
        refine sum_le_sum fun x _ => ?_
        refine (mul_le_mul_of_nonneg_left (split x) (by positivity)).trans ?_
        rw [mul_sum]
        calc _ ≤ ∑ k ∈ range (ρ x + 1), 4 * (1 / (max (k : ℝ) s₀) ^ 2) * (f (stp a x k) + f (bk a x k)) :=
              sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (weight x k (mem_range.1 hk)) (add_nonneg (hf _) (hf _))
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by have := hM x; omega)) fun k _ _ =>
              mul_nonneg (by positivity) (add_nonneg (hf _) (hf _))
    _ = ∑ k ∈ range (M + 1), 4 * (1 / (max (k : ℝ) s₀) ^ 2) * (2 * ∑ x, f x) := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [← mul_sum, sum_add_distrib, sum_stp, sum_bk]; ring
    _ = 8 * (∑ k ∈ range (M + 1), 1 / (max (k : ℝ) s₀) ^ 2) * ∑ x, f x := by
        rw [← sum_mul, ← mul_sum]; ring
    _ ≤ 8 * (3 / s₀) * ∑ x, f x := by
        have := sum_inv_max s₀ hs (M + 1)
        have h0 : 0 ≤ ∑ x, f x := sum_nonneg fun x _ => hf x
        gcongr
    _ = _ := by ring

/-! ### The mean over the scales -/

private lemma geom_bound (n : ℕ) : ∀ s : ℝ, 0 < s → ∑ i ∈ range n, 1 / ((2 : ℝ) ^ i * s) ^ 2 ≤ 2 / s ^ 2 := by
  induction n with
  | zero => intro s hs; simp; positivity
  | succ n ih =>
    intro s hs
    rw [sum_range_succ']
    have h := ih (2 * s) (by linarith)
    have e : ∀ i ∈ range n, 1 / ((2 : ℝ) ^ (i + 1) * s) ^ 2 = 1 / ((2 : ℝ) ^ i * (2 * s)) ^ 2 := by
      intro i _; rw [pow_succ]; ring
    rw [sum_congr rfl e, pow_zero, one_mul]
    have e2 : (2 : ℝ) / (2 * s) ^ 2 + 1 / s ^ 2 = 3 / 2 / s ^ 2 := by field_simp; ring
    calc _ ≤ 2 / (2 * s) ^ 2 + 1 / s ^ 2 := by linarith
      _ = 3 / 2 / s ^ 2 := e2
      _ ≤ _ := by gcongr; norm_num

private lemma tail_bound (r : ℕ) (n : ℕ) : ∀ s : ℕ, 1 ≤ s →
    ∑ i ∈ range n, (if r < 2 ^ (i + 1) * s then 1 / ((2 : ℝ) ^ i * s) ^ 2 else 0) ≤ 8 / ((max r s : ℕ) : ℝ) ^ 2 := by
  induction n with
  | zero => intro s hs; simp; positivity
  | succ n ih =>
    intro s hs
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
    by_cases h : r < 2 * s
    · have h1 : ((max r s : ℕ) : ℝ) ≤ 2 * s := by exact_mod_cast (by omega : max r s ≤ 2 * s)
      have h0 : (0 : ℝ) < ((max r s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max r s)
      calc _ ≤ ∑ i ∈ range (n + 1), 1 / ((2 : ℝ) ^ i * s) ^ 2 := by
            refine sum_le_sum fun i _ => ?_
            split_ifs
            · exact le_rfl
            · positivity
        _ ≤ 2 / (s : ℝ) ^ 2 := geom_bound _ _ hs0
        _ = 8 / (2 * (s : ℝ)) ^ 2 := by field_simp; norm_num
        _ ≤ _ := by gcongr
    · rw [sum_range_succ']
      have e1 : (if r < 2 ^ (0 + 1) * s then 1 / ((2 : ℝ) ^ 0 * s) ^ 2 else 0) = 0 := ite_eq_right (by simpa using h)
      have e2 : ∀ i ∈ range n, (if r < 2 ^ (i + 1 + 1) * s then 1 / ((2 : ℝ) ^ (i + 1) * s) ^ 2 else 0) =
          if r < 2 ^ (i + 1) * (2 * s) then 1 / ((2 : ℝ) ^ i * ((2 * s : ℕ) : ℝ)) ^ 2 else 0 := by
        intro i _
        have : 2 ^ (i + 1 + 1) * s = 2 ^ (i + 1) * (2 * s) := by ring
        rw [this]
        split_ifs
        · push_cast; rw [pow_succ]; ring
        · rfl
      rw [e1, add_zero, sum_congr rfl e2]
      have h1 := ih (2 * s) (by omega)
      have e3 : max r (2 * s) = max r s := by omega
      rwa [e3] at h1

/-- `∫ s⁻² 1(r ≤ s) dν ≤ (8 / n₀) max(r, s₀)⁻²`. -/
theorem scale_tail (n₀ s₀ : ℕ) (hs : 1 ≤ s₀) (r : ℕ) :
    scaleAvg n₀ s₀ (fun s => if r ≤ s then 1 / (s : ℝ) ^ 2 else 0) ≤ 8 / n₀ * (1 / ((max r s₀ : ℕ) : ℝ) ^ 2) := by
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast hs
  unfold scaleAvg
  have inner : ∀ i ∈ range n₀, 1 / ((2 : ℝ) ^ i * s₀) *
      ∑ s ∈ Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), (if r ≤ s then 1 / (s : ℝ) ^ 2 else 0) ≤
        if r < 2 ^ (i + 1) * s₀ then 1 / ((2 : ℝ) ^ i * s₀) ^ 2 else 0 := by
    intro i _
    have hp : (0 : ℝ) < 2 ^ i * s₀ := by positivity
    split_ifs with h
    · have h1 : ∑ s ∈ Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), (if r ≤ s then 1 / (s : ℝ) ^ 2 else 0) ≤
          ∑ s ∈ Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), 1 / ((2 : ℝ) ^ i * s₀) ^ 2 := by
        refine sum_le_sum fun s hs' => ?_
        have h2 : (2 : ℝ) ^ i * s₀ ≤ s := by exact_mod_cast (mem_Ico.1 hs').1
        split_ifs
        · gcongr
        · positivity
      have h3 : 2 ^ (i + 1) * s₀ - 2 ^ i * s₀ = 2 ^ i * s₀ := by
        have : 2 ^ (i + 1) * s₀ = 2 ^ i * s₀ + 2 ^ i * s₀ := by ring
        omega
      rw [sum_const, Nat.card_Ico, h3, nsmul_eq_mul] at h1
      push_cast at h1
      calc _ ≤ 1 / ((2 : ℝ) ^ i * s₀) * ((2 : ℝ) ^ i * s₀ * (1 / ((2 : ℝ) ^ i * s₀) ^ 2)) := by gcongr
        _ = _ := by field_simp
    · refine le_of_eq ?_
      rw [sum_eq_zero, mul_zero]
      intro s hs'
      exact ite_eq_right (by have := (mem_Ico.1 hs').2; omega)
  calc _ ≤ 1 / (n₀ : ℝ) * (8 / ((max r s₀ : ℕ) : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ((sum_le_sum inner).trans (tail_bound r n₀ s₀ hs)) (by positivity)
    _ = _ := by ring

end HubbardPlane.Ln
