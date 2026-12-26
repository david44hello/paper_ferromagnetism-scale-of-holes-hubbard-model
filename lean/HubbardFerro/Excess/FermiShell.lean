-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Defs
public import HubbardTexture.Limit.Weight
public import HubbardPlane.Limit.Weight

/-!
# Hook 3: Fermi-Shell Regularity & Rescaled `L^2` Convergence of `F = 1(w < μ)`

Proves the multiscale dispersion regularity properties of `multiW d n₀ s₀` (Section 2 & 4.2):
1. Shell volume bounds: `vol {0 ≤ w - μ < τ μ} ≤ C τ μ^{d/2}` and `vol {-τ μ < w - μ < 0} ≤ C τ μ^{d/2}`
   uniformly for `τ ∈ (0, 1]`, with `C` independent of `n₀` (for small `η`, then small `μ`).
2. Fermi-shell shift bound (Lemma 2.2(b)):
   `∫ F(p) (1 - F(p + K)) dp ≤ C ρ_F min(|K| / √μ, 1)`.
3. Asymptotics of `ρ_F` and `∫ e_- dp`:
   `ρ_F = (1 + o(1)) ϱ(μ)` and `∫ e_- dp = (1 + o(1)) L_{1,d} μ^{1 + d/2}`.
4. Rescaled `L^2` kernel convergence & eq. (4.3) tail decay:
   `R^d F(⌊R·⌋) → F_∞` in `L^2(ℝ^d)` as `η → 0`, `μ = m_c R^{-2} → 0`.
-/

@[expose] public section

noncomputable section

namespace HubbardFerro.Excess

open Filter Topology MeasureTheory HubbardCoexistence HubbardTexture
open scoped BigOperators InnerProductSpace ENNReal

/-- `multiW` agrees with `HubbardPlane.latW` (`d = 2`) and `HubbardTexture.latW` (`d = 3`). -/
theorem multiW_eq_latW_d2 (n₀ s₀ : ℕ) (t : TorMom 2) :
    multiW .d2 n₀ s₀ t = HubbardPlane.latW n₀ s₀ t := by
  rfl

theorem multiW_eq_latW_d3 (n₀ s₀ : ℕ) (t : TorMom 3) :
    multiW .d3 n₀ s₀ t = HubbardTexture.latW n₀ s₀ t := by
  rfl

set_option maxHeartbeats 1000000

/-! ### Scalar estimates for `2 - 2 cos` -/

private def aT (θ : ℝ) (s : ℕ) : ℝ := 2 - 2 * Real.cos ((s : ℝ) * θ)

private def cT (σ y : ℝ) : ℝ := (2 - 2 * Real.cos (σ * y)) / σ ^ 2

private lemma aT_nonneg (θ : ℝ) (s : ℕ) : 0 ≤ aT θ s := by
  unfold aT
  linarith [Real.cos_le_one ((s : ℝ) * θ)]

private lemma aT_ge {θ : ℝ} {s : ℕ} (h : |(s : ℝ) * θ| ≤ Real.pi) :
    1 / 4 * ((s : ℝ) * θ) ^ 2 ≤ aT θ s := by
  have h1 := Real.cos_le_one_sub_mul_cos_sq h
  have h2 : (1 : ℝ) / 8 ≤ 2 / Real.pi ^ 2 := by
    have hp := Real.pi_pos
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [Real.pi_pos, Real.pi_le_four]
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ((s : ℝ) * θ))
  unfold aT
  linarith

private lemma cT_nonneg (σ y : ℝ) : 0 ≤ cT σ y := by
  unfold cT
  have h := Real.cos_le_one (σ * y)
  exact div_nonneg (by linarith) (sq_nonneg σ)

private lemma cT_le {σ : ℝ} (hσ : 0 < σ) (y : ℝ) : cT σ y ≤ y ^ 2 := by
  unfold cT
  rw [div_le_iff₀ (by positivity)]
  have h : 1 - (σ * y) ^ 2 / 2 ≤ Real.cos (σ * y) := Real.one_sub_sq_div_two_le_cos
  have e : (σ * y) ^ 2 = y ^ 2 * σ ^ 2 := by ring
  linarith

private lemma cT_ge {σ y η R : ℝ} (hσ : 0 < σ) (hση : σ ≤ η) (hy : |y| ≤ R) (h : η * R ≤ 1) :
    (1 - (η * R) ^ 2) * y ^ 2 ≤ cT σ y := by
  have hy0 := abs_nonneg y
  have h1 : |σ * y| ≤ η * R := by
    rw [abs_mul, abs_of_pos hσ]
    exact mul_le_mul hση hy hy0 (hσ.le.trans hση)
  have hb := (abs_le.1 (Real.cos_bound (h1.trans h))).2
  have e2 : |σ * y| ^ 2 = (σ * y) ^ 2 := sq_abs (σ * y)
  have h2 : (σ * y) ^ 2 ≤ (η * R) ^ 2 := by
    have h2' := pow_le_pow_left₀ (abs_nonneg (σ * y)) h1 2
    linarith
  have h4 : |σ * y| ^ 4 = (σ * y) ^ 2 * (σ * y) ^ 2 := by
    calc |σ * y| ^ 4 = |σ * y| ^ 2 * |σ * y| ^ 2 := by ring
      _ = (σ * y) ^ 2 * (σ * y) ^ 2 := by rw [e2]
  rw [h4] at hb
  have h5 : (σ * y) ^ 2 * (σ * y) ^ 2 ≤ (σ * y) ^ 2 * (η * R) ^ 2 :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have h6 : 0 ≤ (σ * y) ^ 2 * (η * R) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold cT
  rw [le_div_iff₀ (by positivity)]
  have e : (1 - (η * R) ^ 2) * y ^ 2 * σ ^ 2 = (σ * y) ^ 2 - (σ * y) ^ 2 * (η * R) ^ 2 := by ring
  rw [e]
  linarith

private lemma cT_smul {σ y l : ℝ} (hσ : 0 < σ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (h : |σ * y| ≤ 1) :
    cT σ (l * y) ≤ l * cT σ y := by
  have hp := Real.pi_gt_three
  have ha := abs_le.1 h
  have m1 : σ * y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have m0 : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hc := strictConcaveOn_cos_Icc.concaveOn.2 m1 m0 hl0 (sub_nonneg.2 hl1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.cos_zero, mul_one] at hc
  unfold cT
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg σ)
  have e : σ * (l * y) = l * (σ * y) := by ring
  rw [e]
  linarith

private lemma cT_add {σ : ℝ} (hσ : 0 < σ) (y v : ℝ) :
    cT σ (y + v) - cT σ y ≤ |v| * |2 * y + v| := by
  have e := Real.cos_sub_cos (σ * y) (σ * (y + v))
  have e1 : (σ * y + σ * (y + v)) / 2 = σ / 2 * (2 * y + v) := by ring
  have e2 : (σ * y - σ * (y + v)) / 2 = σ / 2 * (-v) := by ring
  rw [e1, e2] at e
  have s1 : |Real.sin (σ / 2 * (2 * y + v))| ≤ σ / 2 * |2 * y + v| := by
    have h := Real.abs_sin_le_abs (x := σ / 2 * (2 * y + v))
    rwa [abs_mul (σ / 2), abs_of_pos (by positivity : 0 < σ / 2)] at h
  have s2 : |Real.sin (σ / 2 * (-v))| ≤ σ / 2 * |v| := by
    have h := Real.abs_sin_le_abs (x := σ / 2 * (-v))
    rwa [abs_mul (σ / 2), abs_neg, abs_of_pos (by positivity : 0 < σ / 2)] at h
  have p : |Real.sin (σ / 2 * (2 * y + v)) * Real.sin (σ / 2 * (-v))| ≤
      (σ / 2 * |2 * y + v|) * (σ / 2 * |v|) := by
    rw [abs_mul]
    exact mul_le_mul s1 s2 (abs_nonneg _) (by positivity)
  have q := (abs_le.1 p).1
  unfold cT
  rw [← sub_div, div_le_iff₀ (by positivity)]
  have e3 : (σ / 2 * |2 * y + v|) * (σ / 2 * |v|) * 4 = |v| * |2 * y + v| * σ ^ 2 := by ring
  have e4 : -2 * Real.sin (σ / 2 * (2 * y + v)) * Real.sin (σ / 2 * (-v)) =
      -2 * (Real.sin (σ / 2 * (2 * y + v)) * Real.sin (σ / 2 * (-v))) := by ring
  rw [e4] at e
  linarith

private lemma pair_ineq (A B : ℝ) :
    (2 - 2 * Real.cos B) / 2 ≤ (2 - 2 * Real.cos A) + (2 - 2 * Real.cos (A + B)) := by
  rw [Real.cos_add]
  have h1 := Real.sin_sq_add_cos_sq A
  have h2 := Real.sin_sq_add_cos_sq B
  generalize Real.cos A = x at *
  generalize Real.sin A = y at *
  generalize Real.cos B = u at *
  generalize Real.sin B = v at *
  have key : 3 + u - 2 * (x * u - y * v) - 2 * x =
      ((2 * (x * u - y * v) - 1 - u) ^ 2 + (2 * (x * v + y * u) - v) ^ 2) / 2 := by
    linear_combination (-2 * (v ^ 2 + u ^ 2)) * h1 + (2 * x - 5 / 2) * h2
  have k2 : 0 ≤ ((2 * (x * u - y * v) - 1 - u) ^ 2 + (2 * (x * v + y * u) - v) ^ 2) / 2 := by
    positivity
  linarith

private lemma pair_sum (M k : ℕ) (θ : ℝ) (hk : 2 * k ≤ M) :
    (M : ℝ) * aT θ k / 8 ≤ ∑ s ∈ Finset.Ico M (2 * M), aT θ s := by
  have h1 : ∑ s ∈ Finset.Ico M (2 * M - k), aT θ s ≤ ∑ s ∈ Finset.Ico M (2 * M), aT θ s :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico le_rfl (Nat.sub_le _ _)) (fun s _ _ => aT_nonneg θ s)
  have h2 : ∑ s ∈ Finset.Ico M (2 * M - k), aT θ (s + k) ≤
      ∑ s ∈ Finset.Ico M (2 * M), aT θ s := by
    rw [Finset.sum_Ico_add' (aT θ) M (2 * M - k) k]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico (Nat.le_add_right _ _) (by omega)) (fun s _ _ => aT_nonneg θ s)
  have h3 : ∑ _s ∈ Finset.Ico M (2 * M - k), aT θ k / 2 ≤
      ∑ s ∈ Finset.Ico M (2 * M - k), (aT θ s + aT θ (s + k)) := by
    refine Finset.sum_le_sum fun s _ => ?_
    have h := pair_ineq ((s : ℝ) * θ) ((k : ℝ) * θ)
    unfold aT
    push_cast
    rw [add_mul]
    exact h
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h3
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 * M - k - M := ⟨_, rfl⟩
  rw [← hm] at h3
  have h4 : (M : ℝ) ≤ 2 * (m : ℝ) := by
    have h5 : M ≤ 2 * m := by omega
    exact_mod_cast h5
  have h6 := mul_le_mul_of_nonneg_right h4 (aT_nonneg θ k)
  linarith

private lemma exists_step (M : ℕ) (hM : 2 ≤ M) {θ : ℝ} (h0 : 0 < θ) (hπ : θ ≤ Real.pi)
    (h1 : 1 ≤ (M : ℝ) * θ) :
    ∃ k : ℕ, 2 * k ≤ M ∧ (k : ℝ) * θ ≤ Real.pi ∧ 1 / 3 ≤ (k : ℝ) * θ := by
  have hp := Real.pi_gt_three
  by_cases h : (M : ℝ) * θ ≤ 2 * Real.pi
  · have a1 : 2 * (M / 2) ≤ M := by omega
    have a2 : M ≤ 3 * (M / 2) := by omega
    have b1 : 2 * ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast a1
    have b2 : (M : ℝ) ≤ 3 * ((M / 2 : ℕ) : ℝ) := by exact_mod_cast a2
    have c1 := mul_le_mul_of_nonneg_right b1 h0.le
    have c2 := mul_le_mul_of_nonneg_right b2 h0.le
    exact ⟨M / 2, a1, by linarith, by linarith⟩
  · have h' := not_le.1 h
    have f1 : ((⌊Real.pi / θ⌋₊ : ℕ) : ℝ) ≤ Real.pi / θ :=
      Nat.floor_le (div_nonneg Real.pi_pos.le h0.le)
    have f2 : Real.pi / θ < ((⌊Real.pi / θ⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    generalize ⌊Real.pi / θ⌋₊ = k at f1 f2
    have g1 : (k : ℝ) * θ ≤ Real.pi := (le_div_iff₀ h0).1 f1
    have g2 : Real.pi < ((k : ℝ) + 1) * θ := (div_lt_iff₀ h0).1 f2
    have g3 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · exfalso
        rw [hk] at g2
        norm_num at g2
        linarith
      · exact hk
    have g4 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast g3
    have g5 := mul_le_mul_of_nonneg_right g4 h0.le
    have g6 : (2 * (k : ℝ)) * θ < (M : ℝ) * θ := by linarith
    have g7 : 2 * (k : ℝ) < (M : ℝ) := lt_of_mul_lt_mul_right g6 h0.le
    have g8 : 2 * k < M := by exact_mod_cast g7
    exact ⟨k, g8.le, g1, by linarith⟩

private lemma block_sum (M : ℕ) (hM : 1 ≤ M) {θ : ℝ} (h0 : 0 < θ) (hπ : θ ≤ Real.pi)
    (h1 : 1 ≤ (M : ℝ) * θ) :
    (M : ℝ) / 288 ≤ ∑ s ∈ Finset.Ico M (2 * M), aT θ s := by
  rcases Nat.lt_or_ge M 2 with h2 | h2
  · have hM1 : M = 1 := by omega
    subst hM1
    have h3 : aT θ 1 ≤ ∑ s ∈ Finset.Ico 1 (2 * 1), aT θ s :=
      Finset.single_le_sum (f := aT θ) (fun s _ => aT_nonneg θ s)
        (Finset.mem_Ico.2 ⟨le_rfl, by norm_num⟩)
    have h4 : |((1 : ℕ) : ℝ) * θ| ≤ Real.pi := by
      rw [Nat.cast_one, one_mul, abs_of_pos h0]
      exact hπ
    have h5 := aT_ge h4
    have h6 : 1 ≤ (((1 : ℕ) : ℝ) * θ) ^ 2 := one_le_pow₀ h1
    have h7 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
    rw [h7] at h5 h6 ⊢
    linarith
  · obtain ⟨k, k1, k2, k3⟩ := exists_step M h2 h0 hπ h1
    have h3 := pair_sum M k θ k1
    have h4 : |(k : ℝ) * θ| ≤ Real.pi := by
      rw [abs_of_nonneg (by linarith)]
      exact k2
    have h5 := aT_ge h4
    have h6 : (1 / 3 : ℝ) ^ 2 ≤ ((k : ℝ) * θ) ^ 2 := pow_le_pow_left₀ (by norm_num) k3 2
    have h7 : (1 : ℝ) / 36 ≤ aT θ k := by
      linarith
    have h8 := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg (α := ℝ) M)
    linarith

/-! ### The multiscale average -/

private lemma scaleAvg_mono' {n₀ s₀ : ℕ} {φ ψ : ℕ → ℝ} (hs : 1 ≤ s₀)
    (h : ∀ s : ℕ, 1 ≤ s → s ≤ 2 ^ n₀ * s₀ → φ s ≤ ψ s) :
    HubbardFerro.scaleAvg n₀ s₀ φ ≤ HubbardFerro.scaleAvg n₀ s₀ ψ := by
  unfold HubbardFerro.scaleAvg
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hsm => ?_) (by positivity)
  rw [Finset.mem_Ico] at hsm
  rw [Finset.mem_range] at hi
  have hp : 2 ^ (i + 1) ≤ 2 ^ n₀ := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hi)
  have h1 : 1 ≤ 2 ^ i * s₀ := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) hs)
  exact h s (le_trans h1 hsm.1) (le_trans hsm.2.le (Nat.mul_le_mul_right s₀ hp))

private lemma scaleAvg_const' {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (c : ℝ) :
    HubbardFerro.scaleAvg n₀ s₀ (fun _ => c) = c := by
  exact HubbardTexture.scaleAvg_const hn hs c

private lemma scaleAvg_mul' (n₀ s₀ : ℕ) (c : ℝ) (φ : ℕ → ℝ) :
    HubbardFerro.scaleAvg n₀ s₀ (fun s => c * φ s) = c * HubbardFerro.scaleAvg n₀ s₀ φ := by
  unfold HubbardFerro.scaleAvg
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  ring

private lemma scaleAvg_add' (n₀ s₀ : ℕ) (φ ψ : ℕ → ℝ) :
    HubbardFerro.scaleAvg n₀ s₀ (fun s => φ s + ψ s) =
      HubbardFerro.scaleAvg n₀ s₀ φ + HubbardFerro.scaleAvg n₀ s₀ ψ := by
  unfold HubbardFerro.scaleAvg
  simp only [Finset.sum_add_distrib, mul_add]

private lemma scaleAvg_nonneg' {n₀ s₀ : ℕ} {φ : ℕ → ℝ} (h : ∀ s, 0 ≤ φ s) :
    0 ≤ HubbardFerro.scaleAvg n₀ s₀ φ := by
  unfold HubbardFerro.scaleAvg
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => h s)

private lemma scaleAvg_first {n₀ s₀ : ℕ} {φ : ℕ → ℝ} (hn : 1 ≤ n₀) (h : ∀ s, 0 ≤ φ s) :
    1 / (n₀ : ℝ) * (1 / (s₀ : ℝ) * ∑ s ∈ Finset.Ico s₀ (2 * s₀), φ s) ≤
      HubbardFerro.scaleAvg n₀ s₀ φ := by
  unfold HubbardFerro.scaleAvg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := Finset.single_le_sum
    (f := fun i : ℕ => 1 / ((2 : ℝ) ^ i * s₀) *
      ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), φ s)
    (s := Finset.range n₀)
    (fun i _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => h s))
    (Finset.mem_range.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  have e : 1 / (s₀ : ℝ) * ∑ s ∈ Finset.Ico s₀ (2 * s₀), φ s =
      1 / ((2 : ℝ) ^ 0 * s₀) * ∑ s ∈ Finset.Ico (2 ^ 0 * s₀) (2 ^ (0 + 1) * s₀), φ s := by
    norm_num
  rw [e]
  exact h1

private lemma scale_pos {s : ℕ} {r : ℝ} (hr : 0 < r) (h : 1 ≤ s) : 0 < (s : ℝ) * r := by
  exact mul_pos (Nat.cast_pos.2 h) hr

private lemma scale_le {n₀ s₀ s : ℕ} {r η : ℝ} (hr : 0 < r) (hη : r * (2 ^ n₀ * s₀) ≤ η)
    (h : s ≤ 2 ^ n₀ * s₀) : (s : ℝ) * r ≤ η := by
  have h1 : (s : ℝ) ≤ 2 ^ n₀ * s₀ := by exact_mod_cast h
  have h2 := mul_le_mul_of_nonneg_left h1 hr.le
  linarith

private lemma cT_eq_aT {s : ℕ} {r y : ℝ} (hr : 0 < r) :
    cT ((s : ℝ) * r) y = aT (r * |y|) s / ((s : ℝ) * r) ^ 2 := by
  unfold cT aT
  have e : |(s : ℝ) * r * y| = (s : ℝ) * (r * |y|) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg s) hr.le), mul_assoc]
  rw [← e, Real.cos_abs]

private lemma scale_lower {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {r y : ℝ} (hr : 0 < r)
    (hy : r * |y| ≤ Real.pi) :
    y ^ 2 / (4 * n₀) ≤ HubbardFerro.scaleAvg n₀ s₀ (fun s => cT ((s : ℝ) * r) y) ∨
      1 / (1152 * n₀ * ((s₀ : ℝ) * r) ^ 2) ≤
        HubbardFerro.scaleAvg n₀ s₀ (fun s => cT ((s : ℝ) * r) y) := by
  have hp := Real.pi_gt_three
  have hn' : (0 : ℝ) < n₀ := Nat.cast_pos.2 hn
  have hs' : (0 : ℝ) < s₀ := Nat.cast_pos.2 hs
  have hf := scaleAvg_first (n₀ := n₀) (s₀ := s₀) (φ := fun s => cT ((s : ℝ) * r) y) hn
    (fun s => cT_nonneg _ _)
  have hθ0 : 0 ≤ r * |y| := mul_nonneg hr.le (abs_nonneg y)
  by_cases h : (s₀ : ℝ) * (r * |y|) < 1
  · left
    refine le_trans ?_ hf
    have hsum : ∑ _s ∈ Finset.Ico s₀ (2 * s₀), y ^ 2 / 4 ≤
        ∑ s ∈ Finset.Ico s₀ (2 * s₀), cT ((s : ℝ) * r) y := by
      refine Finset.sum_le_sum fun s hsm => ?_
      rw [Finset.mem_Ico] at hsm
      have s1 : 1 ≤ s := le_trans hs hsm.1
      have s2 : (s : ℝ) ≤ 2 * s₀ := by exact_mod_cast hsm.2.le
      have s3 := mul_le_mul_of_nonneg_right s2 hθ0
      have s4 : 0 ≤ (s : ℝ) * (r * |y|) := mul_nonneg (Nat.cast_nonneg s) hθ0
      have s5 : |(s : ℝ) * (r * |y|)| ≤ Real.pi := by
        rw [abs_of_nonneg s4]
        linarith
      have s6 := aT_ge s5
      rw [cT_eq_aT hr, le_div_iff₀ (pow_pos (scale_pos hr s1) 2)]
      have e : ((s : ℝ) * (r * |y|)) ^ 2 = y ^ 2 * ((s : ℝ) * r) ^ 2 := by
        rw [← sq_abs y]
        ring
      rw [e] at s6
      linarith
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    have e1 : ((2 * s₀ - s₀ : ℕ) : ℝ) = s₀ := by
      have e2 : 2 * s₀ - s₀ = s₀ := by omega
      rw [e2]
    rw [e1] at hsum
    calc y ^ 2 / (4 * n₀) = 1 / (n₀ : ℝ) * (1 / (s₀ : ℝ) * ((s₀ : ℝ) * (y ^ 2 / 4))) := by
          first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num; done) | (field_simp; norm_num; ring)
      _ ≤ _ := by gcongr
  · right
    refine le_trans ?_ hf
    have h1 := not_lt.1 h
    have hθ : 0 < r * |y| := by
      rcases hθ0.lt_or_eq with h2 | h2
      · exact h2
      · exfalso
        rw [← h2, mul_zero] at h1
        linarith
    have hb := block_sum s₀ hs hθ hy h1
    have hsum : ∑ s ∈ Finset.Ico s₀ (2 * s₀), aT (r * |y|) s / (2 * s₀ * r) ^ 2 ≤
        ∑ s ∈ Finset.Ico s₀ (2 * s₀), cT ((s : ℝ) * r) y := by
      refine Finset.sum_le_sum fun s hsm => ?_
      rw [Finset.mem_Ico] at hsm
      have s1 : 1 ≤ s := le_trans hs hsm.1
      have s2 : (s : ℝ) ≤ 2 * s₀ := by exact_mod_cast hsm.2.le
      rw [cT_eq_aT hr]
      refine div_le_div_of_nonneg_left (aT_nonneg _ _) (pow_pos (scale_pos hr s1) 2) ?_
      exact pow_le_pow_left₀ (scale_pos hr s1).le (mul_le_mul_of_nonneg_right s2 hr.le) 2
    rw [← Finset.sum_div] at hsum
    have h2 : (s₀ : ℝ) / 288 / (2 * s₀ * r) ^ 2 ≤
        ∑ s ∈ Finset.Ico s₀ (2 * s₀), cT ((s : ℝ) * r) y :=
      le_trans (div_le_div_of_nonneg_right hb (by positivity)) hsum
    calc 1 / (1152 * n₀ * ((s₀ : ℝ) * r) ^ 2) =
          1 / (n₀ : ℝ) * (1 / (s₀ : ℝ) * ((s₀ : ℝ) / 288 / (2 * s₀ * r) ^ 2)) := by
          first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num; done) | (field_simp; norm_num; ring)
      _ ≤ _ := by gcongr

/-! ### The rescaled weight -/

private def Wf (n n₀ s₀ : ℕ) (r : ℝ) (x : Mom n) : ℝ :=
  ∑ a : Fin n, HubbardFerro.scaleAvg n₀ s₀ (fun s => cT ((s : ℝ) * r) (x a))

private lemma abs_apply_le {n : ℕ} (x : Mom n) (a : Fin n) : |x a| ≤ ‖x‖ := by
  have h := EuclideanSpace.real_norm_sq_eq x
  have h2 := Finset.single_le_sum (f := fun i => x i ^ 2) (s := Finset.univ)
    (fun i _ => sq_nonneg (x i)) (Finset.mem_univ a)
  exact abs_le_of_sq_le_sq (by rw [h]; exact h2) (norm_nonneg _)

private lemma wf_le_sq {n n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {r : ℝ} (hr : 0 < r) (x : Mom n) :
    Wf n n₀ s₀ r x ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold Wf
  refine Finset.sum_le_sum fun a _ => ?_
  calc HubbardFerro.scaleAvg n₀ s₀ (fun s => cT ((s : ℝ) * r) (x a))
      ≤ HubbardFerro.scaleAvg n₀ s₀ (fun _ => x a ^ 2) :=
        scaleAvg_mono' hs fun s h1 _ => cT_le (scale_pos hr h1) _
    _ = x a ^ 2 := scaleAvg_const' hn hs _

private lemma wf_ge {n n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {r η R : ℝ} (hr : 0 < r)
    (hη : r * (2 ^ n₀ * s₀) ≤ η) (hR : η * R ≤ 1) (x : Mom n) (hx : ‖x‖ ≤ R) :
    (1 - (η * R) ^ 2) * ‖x‖ ^ 2 ≤ Wf n n₀ s₀ r x := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  unfold Wf
  refine Finset.sum_le_sum fun a _ => ?_
  calc (1 - (η * R) ^ 2) * x a ^ 2
      = HubbardFerro.scaleAvg n₀ s₀ (fun _ => (1 - (η * R) ^ 2) * x a ^ 2) :=
        (scaleAvg_const' hn hs _).symm
    _ ≤ HubbardFerro.scaleAvg n₀ s₀ (fun s => cT ((s : ℝ) * r) (x a)) :=
        scaleAvg_mono' hs fun s h1 h2 =>
          cT_ge (scale_pos hr h1) (scale_le hr hη h2) ((abs_apply_le x a).trans hx) hR

private lemma wf_radial {n n₀ s₀ : ℕ} (hs : 1 ≤ s₀) {r η : ℝ} (hr : 0 < r)
    (hη : r * (2 ^ n₀ * s₀) ≤ η) (hη3 : η * 3 ≤ 1) (x : Mom n) (hx : ‖x‖ ≤ 3) {l : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : Wf n n₀ s₀ r (l • x) ≤ l * Wf n n₀ s₀ r x := by
  unfold Wf
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← scaleAvg_mul']
  refine scaleAvg_mono' hs fun s h1 h2 => ?_
  show cT ((s : ℝ) * r) ((l • x) a) ≤ l * cT ((s : ℝ) * r) (x a)
  have e : (l • x) a = l * x a := by simp
  rw [e]
  refine cT_smul (scale_pos hr h1) hl0 hl1 ?_
  rw [abs_mul, abs_of_pos (scale_pos hr h1)]
  have h3 := mul_le_mul (scale_le hr hη h2) ((abs_apply_le x a).trans hx) (abs_nonneg _)
    ((scale_pos hr h1).le.trans (scale_le hr hη h2))
  exact h3.trans hη3

private lemma wf_add {n n₀ s₀ : ℕ} (hn3 : n ≤ 3) (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {r : ℝ} (hr : 0 < r)
    (x y : Mom n) (hx : ‖x‖ ≤ 3) (hy : ‖y‖ ≤ 1) :
    Wf n n₀ s₀ r (x + y) - Wf n n₀ s₀ r x ≤ 21 * ‖y‖ := by
  have h : Wf n n₀ s₀ r (x + y) ≤ Wf n n₀ s₀ r x + ∑ _a : Fin n, 7 * ‖y‖ := by
    unfold Wf
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    calc HubbardFerro.scaleAvg n₀ s₀ (fun s => cT ((s : ℝ) * r) ((x + y) a))
        ≤ HubbardFerro.scaleAvg n₀ s₀ (fun s => cT ((s : ℝ) * r) (x a) + 7 * ‖y‖) := by
          refine scaleAvg_mono' hs fun s h1 _ => ?_
          show cT ((s : ℝ) * r) ((x + y) a) ≤ cT ((s : ℝ) * r) (x a) + 7 * ‖y‖
          have e : (x + y) a = x a + y a := by simp
          rw [e]
          have c1 := cT_add (scale_pos hr h1) (x a) (y a)
          have c2 := abs_apply_le x a
          have c3 := abs_apply_le y a
          have c4 : |2 * x a + y a| ≤ 7 := by
            have d1 := abs_le.1 (c2.trans hx)
            have d2 := abs_le.1 (c3.trans hy)
            exact abs_le.2 ⟨by linarith [d1.1, d2.1], by linarith [d1.2, d2.2]⟩
          have c5 := mul_le_mul c3 c4 (abs_nonneg _) (norm_nonneg y)
          linarith
      _ = HubbardFerro.scaleAvg n₀ s₀ (fun s => cT ((s : ℝ) * r) (x a)) + 7 * ‖y‖ := by
          rw [scaleAvg_add' n₀ s₀ (fun s => cT ((s : ℝ) * r) (x a)) (fun _ => 7 * ‖y‖),
            scaleAvg_const' hn hs]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have h3 : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 7 * ‖y‖)
  linarith

private lemma wf_cont (n n₀ s₀ : ℕ) (r : ℝ) : Continuous (Wf n n₀ s₀ r) := by
  unfold Wf HubbardFerro.scaleAvg cT
  refine continuous_finsetSum _ fun a _ => ?_
  have hx : Continuous fun x : Mom n => x a := by
    first
    | fun_prop
    | exact (EuclideanSpace.proj a).continuous
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  refine continuous_const.mul (continuous_finsetSum _ fun s _ => ?_)
  exact (continuous_const.sub (continuous_const.mul
    (Real.continuous_cos.comp (continuous_const.mul hx)))).div_const _

private lemma wf_coer {n n₀ s₀ : ℕ} (hn3 : n ≤ 3) (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {r η : ℝ} (hr : 0 < r)
    (hη : r * (2 ^ n₀ * s₀) ≤ η) (h48 : 48 * n₀ * η ≤ 1) (x : Mom n)
    (hbox : ∀ a, r * |x a| ≤ Real.pi) (hW : Wf n n₀ s₀ r x < 2) : ‖x‖ < 2 := by
  have hn1 : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n₀ := by linarith
  have hs' : (0 : ℝ) < s₀ := Nat.cast_pos.2 hs
  have hη0 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hsq : (48 * (n₀ : ℝ) * η) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h48
  have hsη : (s₀ : ℝ) * r ≤ η := by
    have h1 : s₀ ≤ 2 ^ n₀ * s₀ := Nat.le_mul_of_pos_left s₀ (by positivity)
    exact scale_le hr hη h1
  have step1 : ∀ a, x a ^ 2 ≤ 8 * n₀ := by
    intro a
    have h1 : HubbardFerro.scaleAvg n₀ s₀ (fun s => cT ((s : ℝ) * r) (x a)) ≤ Wf n n₀ s₀ r x := by
      unfold Wf
      exact Finset.single_le_sum
        (f := fun a : Fin n => HubbardFerro.scaleAvg n₀ s₀ (fun s => cT ((s : ℝ) * r) (x a)))
        (fun b _ => scaleAvg_nonneg' fun s => cT_nonneg _ _) (Finset.mem_univ a)
    rcases scale_lower hn hs hr (hbox a) with h2 | h2
    · have h3 : x a ^ 2 / (4 * n₀) < 2 := lt_of_le_of_lt (h2.trans h1) hW
      rw [div_lt_iff₀ (by positivity)] at h3
      linarith
    · exfalso
      have h3 : 1 / (1152 * n₀ * ((s₀ : ℝ) * r) ^ 2) < 2 := lt_of_le_of_lt (h2.trans h1) hW
      rw [div_lt_iff₀ (by positivity)] at h3
      have h4 : ((s₀ : ℝ) * r) ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (by positivity) hsη 2
      have h5 : (n₀ : ℝ) * ((s₀ : ℝ) * r) ^ 2 ≤ n₀ * η ^ 2 := mul_le_mul_of_nonneg_left h4 hn'.le
      have h6 : (n₀ : ℝ) * η ^ 2 ≤ n₀ * (n₀ * η ^ 2) := by
        have h7 : (0 : ℝ) ≤ n₀ * η ^ 2 := by positivity
        have h8 := mul_le_mul_of_nonneg_right hn1 h7
        linarith
      have h9 : (48 * (n₀ : ℝ) * η) ^ 2 = 2304 * (n₀ * (n₀ * η ^ 2)) := by ring
      rw [h9] at hsq
      linarith
  have step2 : ‖x‖ ^ 2 ≤ 24 * n₀ := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ a, x a ^ 2 ≤ ∑ _a : Fin n, 8 * (n₀ : ℝ) := Finset.sum_le_sum fun a _ => step1 a
      _ = n * (8 * (n₀ : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 24 * n₀ := by
          have h3 : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
          have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 8 * n₀)
          linarith
  have hRx : ‖x‖ ≤ Real.sqrt (24 * n₀) := Real.le_sqrt_of_sq_le step2
  have hR2 : (η * Real.sqrt (24 * n₀)) ^ 2 ≤ 1 / 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h9 : (48 * (n₀ : ℝ) * η) ^ 2 = 2304 * (n₀ * (n₀ * η ^ 2)) := by ring
    rw [h9] at hsq
    have h7 : (0 : ℝ) ≤ n₀ * η ^ 2 := by positivity
    have h8 := mul_le_mul_of_nonneg_right hn1 h7
    linarith
  have hR1 : η * Real.sqrt (24 * n₀) ≤ 1 := by
    have h1 : (η * Real.sqrt (24 * n₀)) ^ 2 ≤ 1 ^ 2 := by linarith
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h1 zero_le_one)
  have h1 := wf_ge hn hs hr hη hR1 x hRx
  have h2 : (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ (1 - (η * Real.sqrt (24 * n₀)) ^ 2) * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h3 : ‖x‖ ^ 2 < 2 ^ 2 := by linarith
  have h4 := abs_lt_of_sq_lt_sq h3 (by norm_num)
  rwa [abs_of_nonneg (norm_nonneg x)] at h4

/-- The facts on the rescaled weight that the proofs below use. -/
private structure GoodW {n : ℕ} (W : Mom n → ℝ) (B : Set (Mom n)) (δ : ℝ) : Prop where
  cont : Continuous W
  le_sq : ∀ x, W x ≤ ‖x‖ ^ 2
  ge_sq : ∀ x, ‖x‖ ≤ 3 → (1 - δ) * ‖x‖ ^ 2 ≤ W x
  coer : ∀ x ∈ B, W x < 2 → ‖x‖ < 2
  radial : ∀ x, ‖x‖ ≤ 3 → ∀ l : ℝ, 0 ≤ l → l ≤ 1 → W (l • x) ≤ l * W x
  lip : ∀ x y, ‖x‖ ≤ 3 → ‖y‖ ≤ 1 → W (x + y) - W x ≤ 21 * ‖y‖
  ball : ∀ x, ‖x‖ ≤ 3 → x ∈ B
/-- The coordinates `x = 2π t / √μ`, for both dimensions. -/
private structure Coord (n : ℕ) (e μ : ℝ) (w : ℕ → ℕ → TorMom n → ℝ) (T : TorMom n → Mom n)
    (B : Set (Mom n)) : Prop where
  meas : Measurable T
  measB : MeasurableSet B
  map : Measure.map T (volume : Measure (TorMom n)) =
    ENNReal.ofReal (μ ^ e) •
      ((ENNReal.ofReal ((2 * Real.pi) ^ n)⁻¹ • (volume : Measure (Mom n))).restrict B)
  mem : ∀ t, T t ∈ B
  box : ∀ x ∈ B, ∀ a, Real.sqrt μ * |x a| ≤ Real.pi
  ball : μ ≤ 1 → ∀ x, ‖x‖ ≤ 3 → x ∈ B
  weight : ∀ n₀ s₀ t, w n₀ s₀ t = μ * Wf n n₀ s₀ (Real.sqrt μ) (T t)
  add : μ ≤ 1 → ∀ t k, ‖T t‖ ≤ 2 → ‖T k‖ ≤ 1 → T (t + k) = T t + T k
  norm : ∀ K, ‖T K‖ = Real.sqrt (torMomNormSq K) / Real.sqrt μ

private lemma normsq_exp (u : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖ ^ 2 = 2 - 2 * Real.cos u := by
  have h : Complex.exp (Complex.I * (u : ℂ)) =
      ((Real.cos u : ℝ) : ℂ) + ((Real.sin u : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [h, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
    Complex.one_im]
  linear_combination Real.sin_sq_add_cos_sq u

private lemma term_eq {μ : ℝ} (hμ : 0 < μ) (s : ℕ) (y : ℝ) :
    ‖Complex.exp (Complex.I * (((s : ℝ) * Real.sqrt μ * y : ℝ) : ℂ)) - 1‖ ^ 2 / (s : ℝ) ^ 2 =
      μ * cT ((s : ℝ) * Real.sqrt μ) y := by
  rw [normsq_exp]
  unfold cT
  rw [mul_pow, Real.sq_sqrt hμ.le, ← mul_div_assoc, mul_comm μ, mul_div_mul_right _ _ hμ.ne']

private lemma coord_abs {μ x : ℝ} (hμ : 0 < μ) {u : UnitAddCircle}
    (hu : ((Real.sqrt μ / (2 * Real.pi) * x : ℝ) : UnitAddCircle) = u)
    (hx : x ∈ Set.Ioc (-(Real.pi / Real.sqrt μ)) (Real.pi / Real.sqrt μ)) :
    |x| = 2 * Real.pi * ‖u‖ / Real.sqrt μ := by
  have hr := Real.sqrt_pos.2 hμ
  have hp := Real.pi_pos
  have h1 : |x| ≤ Real.pi / Real.sqrt μ := abs_le.2 ⟨hx.1.le, hx.2⟩
  have hc : 0 < Real.sqrt μ / (2 * Real.pi) := by positivity
  have h2 : |Real.sqrt μ / (2 * Real.pi) * x| = Real.sqrt μ / (2 * Real.pi) * |x| := by
    rw [abs_mul, abs_of_pos hc]
  have h3 : Real.sqrt μ / (2 * Real.pi) * |x| ≤ 1 / 2 := by
    calc Real.sqrt μ / (2 * Real.pi) * |x|
        ≤ Real.sqrt μ / (2 * Real.pi) * (Real.pi / Real.sqrt μ) :=
          mul_le_mul_of_nonneg_left h1 hc.le
      _ = 1 / 2 := by first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num; done) | (field_simp; norm_num; ring)
  have h4 : ‖((Real.sqrt μ / (2 * Real.pi) * x : ℝ) : UnitAddCircle)‖ =
      |Real.sqrt μ / (2 * Real.pi) * x| := by
    refine (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 ?_
    rw [h2, abs_one]
    exact h3
  rw [← hu, h4, h2]
  first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num; done) | (field_simp; norm_num; ring)

private lemma norm_of_coords {n : ℕ} {μ : ℝ} (hμ : 0 < μ) (x : Mom n) (K : TorMom n)
    (h : ∀ a, |x a| = 2 * Real.pi * ‖K a‖ / Real.sqrt μ) :
    ‖x‖ = Real.sqrt (torMomNormSq K) / Real.sqrt μ := by
  have e : ‖x‖ ^ 2 = torMomNormSq K / μ := by
    rw [EuclideanSpace.real_norm_sq_eq]
    unfold torMomNormSq
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sq_abs (x a), h a, dist_zero_right, div_pow, Real.sq_sqrt hμ.le]
  rw [← Real.sqrt_div' _ hμ.le, ← e, Real.sqrt_sq (norm_nonneg _)]

private lemma box_abs {μ y : ℝ} (hμ : 0 < μ)
    (h : y ∈ Set.Ioc (-(Real.pi / Real.sqrt μ)) (Real.pi / Real.sqrt μ)) :
    Real.sqrt μ * |y| ≤ Real.pi := by
  have hr := Real.sqrt_pos.2 hμ
  have h1 : |y| ≤ Real.pi / Real.sqrt μ := abs_le.2 ⟨h.1.le, h.2⟩
  rw [le_div_iff₀ hr] at h1
  linarith

private lemma three_lt {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) : 3 < Real.pi / Real.sqrt μ := by
  have hr := Real.sqrt_pos.2 hμ
  have hr1 : Real.sqrt μ ≤ 1 := Real.sqrt_le_one.2 hμ1
  rw [lt_div_iff₀ hr]
  linarith [Real.pi_gt_three]

private lemma ball_box {n : ℕ} {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (x : Mom n) (hx : ‖x‖ ≤ 3)
    (a : Fin n) : x a ∈ Set.Ioc (-(Real.pi / Real.sqrt μ)) (Real.pi / Real.sqrt μ) := by
  have h1 := three_lt hμ hμ1
  have h2 := abs_le.1 ((abs_apply_le x a).trans hx)
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

private lemma coord3 {μ : ℝ} (hμ : 0 < μ) :
    Coord 3 ((3 : ℝ) / 2) μ (multiW .d3) (HubbardTexture.tx μ) (HubbardTexture.boxS μ) := by
  refine ⟨HubbardTexture.measurable_tx μ, HubbardTexture.measurableSet_boxS μ,
    HubbardTexture.map_tx hμ, HubbardTexture.tx_mem_boxS hμ, fun x hx a => box_abs hμ (hx a),
    fun h1 x hx a => ball_box hμ h1 x hx a, ?_, ?_, ?_⟩
  · intro n₀ s₀ t
    show ∑ a : Fin 3, HubbardFerro.scaleAvg n₀ s₀ (fun s =>
      ‖(UnitAddTorus.mFourier (HubbardTexture.stepZ s a) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2) = _
    unfold Wf
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← scaleAvg_mul']
    refine congrArg (HubbardFerro.scaleAvg n₀ s₀) (funext fun s => ?_)
    show ‖(UnitAddTorus.mFourier (HubbardTexture.stepZ s a) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2 =
      μ * cT ((s : ℝ) * Real.sqrt μ) (HubbardTexture.tx μ t a)
    rw [HubbardTexture.mFourier_step hμ]
    exact term_eq hμ s _
  · intro h1 t k ht hk
    refine HubbardTexture.tx_add_of_near hμ t k hk (Or.inl ht) ?_
    linarith [three_lt hμ h1]
  · intro K
    exact norm_of_coords hμ _ K fun a =>
      coord_abs hμ (HubbardTexture.coe_tx hμ K a) (HubbardTexture.tx_mem_boxS hμ K a)

private lemma coord2 {μ : ℝ} (hμ : 0 < μ) :
    Coord 2 ((2 : ℝ) / 2) μ (multiW .d2) (HubbardPlane.tx μ) (HubbardPlane.boxS μ) := by
  have hmap : Measure.map (HubbardPlane.tx μ) (volume : Measure (TorMom 2)) =
      ENNReal.ofReal (μ ^ ((2 : ℝ) / 2)) •
      ((ENNReal.ofReal ((2 * Real.pi) ^ 2)⁻¹ • (volume : Measure (Mom 2))).restrict
        (HubbardPlane.boxS μ)) := by
    have e : μ ^ ((2 : ℝ) / 2) = μ := by norm_num
    rw [e]
    exact HubbardPlane.map_tx hμ
  refine ⟨HubbardPlane.measurable_tx μ, HubbardPlane.measurableSet_boxS μ,
    hmap, HubbardPlane.tx_mem_boxS hμ, fun x hx a => box_abs hμ (hx a),
    fun h1 x hx a => ball_box hμ h1 x hx a, ?_, ?_, ?_⟩
  · intro n₀ s₀ t
    show ∑ a : Fin 2, HubbardFerro.scaleAvg n₀ s₀ (fun s =>
      ‖(UnitAddTorus.mFourier (HubbardPlane.stepZ s a) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2) = _
    unfold Wf
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← scaleAvg_mul']
    refine congrArg (HubbardFerro.scaleAvg n₀ s₀) (funext fun s => ?_)
    show ‖(UnitAddTorus.mFourier (HubbardPlane.stepZ s a) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2 =
      μ * cT ((s : ℝ) * Real.sqrt μ) (HubbardPlane.tx μ t a)
    rw [HubbardPlane.mFourier_step hμ]
    exact term_eq hμ s _
  · intro h1 t k ht hk
    refine HubbardPlane.tx_add_of_near hμ t k hk (Or.inl ht) ?_
    linarith [three_lt hμ h1]
  · intro K
    exact norm_of_coords hμ _ K fun a =>
      coord_abs hμ (HubbardPlane.coe_tx hμ K a) (HubbardPlane.tx_mem_boxS hμ K a)

private lemma exists_coord (d : Dim) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (T : TorMom d.toNat → Mom d.toNat) (B : Set (Mom d.toNat)),
      Coord d.toNat (d.toReal / 2) μ (multiW d) T B := by
  cases d
  · exact ⟨_, _, coord2 hμ⟩
  · exact ⟨_, _, coord3 hμ⟩

private lemma dim_cases (d : Dim) : d.toNat = 2 ∨ d.toNat = 3 := by
  cases d
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma dim_real (d : Dim) : d.toReal = (d.toNat : ℝ) := by
  cases d <;> norm_num [Dim.toReal, Dim.toNat]

private lemma setup (d : Dim) {n₀ : ℕ} (hn : 1 ≤ n₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (η μ : ℝ) (s₀ : ℕ), 0 < η → η ≤ η₀ → 0 < μ → μ ≤ 1 → 1 ≤ s₀ →
      Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
      ∃ (T : TorMom d.toNat → Mom d.toNat) (B : Set (Mom d.toNat)),
        Coord d.toNat (d.toReal / 2) μ (multiW d) T B ∧
        GoodW (Wf d.toNat n₀ s₀ (Real.sqrt μ)) B δ := by
  have hn1 : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n₀ := by linarith
  have hm : 0 < min 1 δ := lt_min one_pos hδ
  refine ⟨min (1 / (48 * n₀)) (min 1 δ / 3), lt_min (by positivity) (div_pos hm (by norm_num)), ?_⟩
  intro η μ s₀ hη0 hη1 hμ hμ1 hs hη
  obtain ⟨T, B, hC⟩ := exists_coord d hμ
  have hr := Real.sqrt_pos.2 hμ
  have h48 : 48 * n₀ * η ≤ 1 := by
    have h := hη1.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have h3 : η * 3 ≤ min 1 δ := by
    have h := hη1.trans (min_le_right _ _)
    rw [le_div_iff₀ (by norm_num)] at h
    exact h
  have h31 : η * 3 ≤ 1 := h3.trans (min_le_left _ _)
  have h9 : (η * 3) ^ 2 ≤ δ := by
    have h4 : (η * 3) * (η * 3) ≤ 1 * (η * 3) := mul_le_mul_of_nonneg_right h31 (by positivity)
    have h5 := h3.trans (min_le_right _ _)
    have h6 : (η * 3) ^ 2 = (η * 3) * (η * 3) := by ring
    linarith
  have hd3 : d.toNat ≤ 3 := by
    rcases dim_cases d with h | h <;> omega
  refine ⟨T, B, hC, ?_⟩
  refine ⟨wf_cont _ _ _ _, wf_le_sq hn hs hr, ?_, ?_, ?_, ?_, hC.ball hμ1⟩
  · intro x hx
    refine le_trans ?_ (wf_ge hn hs hr hη h31 x hx)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · intro x hx hW
    exact wf_coer hd3 hn hs hr hη h48 x (hC.box x hx) hW
  · intro x hx l hl0 hl1
    exact wf_radial hs hr hη h31 x hx hl0 hl1
  · intro x y hx hy
    exact wf_add hd3 hn hs hr x y hx hy

/-! ### Integrals over the torus in the coordinates -/

private lemma integral_T {n : ℕ} {e μ : ℝ} {w : ℕ → ℕ → TorMom n → ℝ} {T : TorMom n → Mom n}
    {B : Set (Mom n)} (hC : Coord n e μ w T B) (hμ : 0 < μ) (g : Mom n → ℝ) (hg : Measurable g) :
    ∫ t : TorMom n, g (T t) = μ ^ e * ((2 * Real.pi) ^ n)⁻¹ * ∫ x in B, g x := by
  have hp := Real.pi_pos
  have h1 : ∫ x, g x ∂(Measure.map T (volume : Measure (TorMom n))) = ∫ t : TorMom n, g (T t) :=
    integral_map hC.meas.aemeasurable hg.aestronglyMeasurable
  rw [← h1, hC.map, Measure.restrict_smul, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hμ.le _), ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, smul_eq_mul, mul_assoc]

private lemma int_ind {n : ℕ} {e μ : ℝ} {w : ℕ → ℕ → TorMom n → ℝ} {T : TorMom n → Mom n}
    {B : Set (Mom n)} (hC : Coord n e μ w T B) (hμ : 0 < μ) {S : Set (Mom n)}
    (hS : MeasurableSet S) :
    ∫ t : TorMom n, S.indicator (fun _ => (1 : ℝ)) (T t) =
      μ ^ e * ((2 * Real.pi) ^ n)⁻¹ * volume.real (S ∩ B) := by
  rw [integral_T hC hμ (S.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hS),
    integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, measureReal_restrict_apply hS]

private lemma ite_ind {α : Type*} (P : Prop) [Decidable P] (S : Set α) (x : α) (h : P ↔ x ∈ S) :
    (if P then (1 : ℝ) else 0) = S.indicator (fun _ => (1 : ℝ)) x := by
  by_cases hP : P
  · rw [if_pos hP, Set.indicator_of_mem (h.1 hP)]
  · rw [if_neg hP, Set.indicator_of_notMem (fun hx => hP (h.2 hx))]

private lemma pow_up {n : ℕ} (hn : n = 2 ∨ n = 3) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    (1 + τ) ^ n ≤ 1 + 7 * τ := by
  have h2 : τ * τ ≤ 1 * τ := mul_le_mul_of_nonneg_right h1 h0
  have h3 : τ * (τ * τ) ≤ 1 * (τ * τ) := mul_le_mul_of_nonneg_right h1 (mul_nonneg h0 h0)
  rcases hn with rfl | rfl
  · have e : (1 + τ) ^ 2 = 1 + 2 * τ + τ * τ := by ring
    rw [e]
    linarith
  · have e : (1 + τ) ^ 3 = 1 + 3 * τ + 3 * (τ * τ) + τ * (τ * τ) := by ring
    rw [e]
    linarith

private lemma pow_down {n : ℕ} (hn : n = 2 ∨ n = 3) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    1 - 7 * τ ≤ (1 - τ) ^ n := by
  have h2 : 0 ≤ τ * τ := mul_nonneg h0 h0
  have h3 : τ * (τ * τ) ≤ 1 * (τ * τ) := mul_le_mul_of_nonneg_right h1 h2
  rcases hn with rfl | rfl
  · have e : (1 - τ) ^ 2 = 1 - 2 * τ + τ * τ := by ring
    rw [e]
    linarith
  · have e : (1 - τ) ^ 3 = 1 - 3 * τ + 3 * (τ * τ) - τ * (τ * τ) := by ring
    rw [e]
    linarith

open scoped Pointwise in
private lemma vol_smul {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (A : Set (Mom n)) :
    volume.real (r • A) = r ^ n * volume.real A := by
  rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _), finrank_euclideanSpace_fin, measureReal_def]

private lemma fin_of_ball {n : ℕ} {S : Set (Mom n)} {r : ℝ} (h : S ⊆ Metric.ball (0 : Mom n) r) :
    volume S ≠ ⊤ := by
  exact ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono h)

private lemma real_le_ball {n : ℕ} {S : Set (Mom n)} {r : ℝ}
    (h : S ⊆ Metric.ball (0 : Mom n) r) :
    volume.real S ≤ volume.real (Metric.ball (0 : Mom n) r) := by
  exact measureReal_mono h measure_ball_lt_top.ne

open scoped Pointwise in
private lemma vol_out {n : ℕ} (hn : n = 2 ∨ n = 3) {W : Mom n → ℝ} {B : Set (Mom n)} {δ : ℝ}
    (hW : GoodW W B δ) (hB : MeasurableSet B) {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) :
    volume.real ({x | 1 ≤ W x ∧ W x < 1 + τ} ∩ B) ≤
      7 * τ * volume.real (Metric.ball (0 : Mom n) 2) := by
  have hS : MeasurableSet ({x | 1 ≤ W x ∧ W x < 1 + τ} ∩ B) := by
    refine MeasurableSet.inter ?_ hB
    exact (measurableSet_le measurable_const hW.cont.measurable).inter
      (measurableSet_lt hW.cont.measurable measurable_const)
  obtain ⟨A, hA⟩ : ∃ A : Set (Mom n), A = {x | ‖x‖ < 2 ∧ W x < 1} := ⟨_, rfl⟩
  have hAb : A ⊆ Metric.ball (0 : Mom n) 2 := by
    intro x hx
    rw [hA] at hx
    rw [mem_ball_zero_iff]
    exact hx.1
  have hAf := fin_of_ball hAb
  have hr : 0 < 1 + τ := by linarith
  have hmem : ∀ x : Mom n, ‖x‖ < 2 → W x < 1 + τ → x ∈ (1 + τ) • A := by
    intro x hx hWx
    have hl0 : 0 ≤ (1 + τ)⁻¹ := (inv_pos.2 hr).le
    have hl1 : (1 + τ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    rw [Set.mem_smul_set]
    refine ⟨(1 + τ)⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩
    rw [hA]
    constructor
    · rw [norm_smul, Real.norm_of_nonneg hl0]
      have h := mul_le_mul_of_nonneg_right hl1 (norm_nonneg x)
      linarith
    · have h := hW.radial x (by linarith) _ hl0 hl1
      have h' : (1 + τ)⁻¹ * W x < (1 + τ)⁻¹ * (1 + τ) := mul_lt_mul_of_pos_left hWx (inv_pos.2 hr)
      rw [inv_mul_cancel₀ hr.ne'] at h'
      linarith
  have hsub : A ∪ ({x | 1 ≤ W x ∧ W x < 1 + τ} ∩ B) ⊆ (1 + τ) • A := by
    intro x hx
    rcases hx with hx | hx
    · rw [hA] at hx
      exact hmem x hx.1 (by linarith [hx.2])
    · have hx1 := hx.1.2
      exact hmem x (hW.coer x hx.2 (by linarith)) hx1
  have hdis : Disjoint A ({x | 1 ≤ W x ∧ W x < 1 + τ} ∩ B) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [hA] at hx
    have a1 := hx.2
    have a2 := hx'.1.1
    linarith
  have hSb : ({x | 1 ≤ W x ∧ W x < 1 + τ} ∩ B) ⊆ Metric.ball (0 : Mom n) 2 := by
    intro x hx
    rw [mem_ball_zero_iff]
    have hx1 := hx.1.2
    exact hW.coer x hx.2 (by linarith)
  have hsf : volume ((1 + τ) • A) ≠ ⊤ := by
    rw [Measure.addHaar_smul_of_nonneg volume hr.le]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAf
  have hm := measureReal_mono hsub hsf
  rw [measureReal_union hdis hS hAf (fin_of_ball hSb), vol_smul hr.le] at hm
  have hp := mul_le_mul_of_nonneg_right (pow_up hn h0.le h1)
    (measureReal_nonneg (μ := (volume : Measure (Mom n))) (s := A))
  have hq := mul_le_mul_of_nonneg_left (real_le_ball hAb) (by linarith : 0 ≤ 7 * τ)
  linarith

open scoped Pointwise in
private lemma vol_in {n : ℕ} (hn : n = 2 ∨ n = 3) {W : Mom n → ℝ} {B : Set (Mom n)} {δ : ℝ}
    (hW : GoodW W B δ) (hB : MeasurableSet B) {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) :
    volume.real ({x | 1 - τ < W x ∧ W x < 1} ∩ B) ≤
      7 * τ * volume.real (Metric.ball (0 : Mom n) 2) := by
  have hS : MeasurableSet ({x | 1 - τ < W x ∧ W x < 1} ∩ B) := by
    refine MeasurableSet.inter ?_ hB
    exact (measurableSet_lt measurable_const hW.cont.measurable).inter
      (measurableSet_lt hW.cont.measurable measurable_const)
  obtain ⟨A, hA⟩ : ∃ A : Set (Mom n), A = {x | ‖x‖ < 2 ∧ W x < 1} := ⟨_, rfl⟩
  have hAb : A ⊆ Metric.ball (0 : Mom n) 2 := by
    intro x hx
    rw [hA] at hx
    rw [mem_ball_zero_iff]
    exact hx.1
  have hAf := fin_of_ball hAb
  have hr : 0 ≤ 1 - τ := by linarith
  have hmem : ∀ x ∈ (1 - τ) • A, ‖x‖ < 2 ∧ W x ≤ 1 - τ := by
    intro x hx
    rw [Set.mem_smul_set] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hA] at hy
    constructor
    · rw [norm_smul, Real.norm_of_nonneg hr]
      have h := mul_le_mul_of_nonneg_right (by linarith : 1 - τ ≤ 1) (norm_nonneg y)
      linarith [hy.1]
    · have h := hW.radial y (by linarith [hy.1]) _ hr (by linarith)
      have h' := mul_le_mul_of_nonneg_left hy.2.le hr
      linarith
  have hsA : (1 - τ) • A ⊆ A := by
    intro x hx
    have h := hmem x hx
    rw [hA]
    exact ⟨h.1, by linarith [h.2]⟩
  have hsub : (1 - τ) • A ∪ ({x | 1 - τ < W x ∧ W x < 1} ∩ B) ⊆ A := by
    intro x hx
    rcases hx with hx | hx
    · exact hsA hx
    · have hx1 := hx.1.2
      rw [hA]
      exact ⟨hW.coer x hx.2 (by linarith), hx1⟩
  have hdis : Disjoint ((1 - τ) • A) ({x | 1 - τ < W x ∧ W x < 1} ∩ B) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have a1 := (hmem x hx).2
    have a2 := hx'.1.1
    linarith
  have hSb : ({x | 1 - τ < W x ∧ W x < 1} ∩ B) ⊆ Metric.ball (0 : Mom n) 2 :=
    fun x hx => hAb (hsub (Or.inr hx))
  have hm := measureReal_mono hsub hAf
  rw [measureReal_union hdis hS (fin_of_ball (hsA.trans hAb)) (fin_of_ball hSb),
    vol_smul hr] at hm
  have hp := mul_le_mul_of_nonneg_right (pow_down hn h0.le h1)
    (measureReal_nonneg (μ := (volume : Measure (Mom n))) (s := A))
  have hq := mul_le_mul_of_nonneg_left (real_le_ball hAb) (by linarith : 0 ≤ 7 * τ)
  linarith

/-! ### The shells and the shift bound -/

private lemma scale_up {μ e c v V τ : ℝ} (hμ : 0 < μ) (hc : 0 ≤ c) (h : v ≤ 7 * τ * V) :
    μ ^ e * c * v ≤ 7 * V * c * τ * μ ^ e := by
  have h1 := mul_le_mul_of_nonneg_left h (mul_nonneg (Real.rpow_nonneg hμ.le e) hc)
  linarith

private lemma shell_out {n : ℕ} (hn : n = 2 ∨ n = 3) {e μ : ℝ} {w : ℕ → ℕ → TorMom n → ℝ}
    {T : TorMom n → Mom n} {B : Set (Mom n)} (hC : Coord n e μ w T B) (hμ : 0 < μ) {n₀ s₀ : ℕ}
    {δ : ℝ} (hW : GoodW (Wf n n₀ s₀ (Real.sqrt μ)) B δ) {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) :
    (∫ t : TorMom n, if 0 ≤ w n₀ s₀ t - μ ∧ w n₀ s₀ t - μ < τ * μ then (1 : ℝ) else 0) ≤
      7 * volume.real (Metric.ball (0 : Mom n) 2) * ((2 * Real.pi) ^ n)⁻¹ * τ * μ ^ e := by
  have hp := Real.pi_pos
  have hS : MeasurableSet {x : Mom n | 1 ≤ Wf n n₀ s₀ (Real.sqrt μ) x ∧
      Wf n n₀ s₀ (Real.sqrt μ) x < 1 + τ} :=
    (measurableSet_le measurable_const hW.cont.measurable).inter
      (measurableSet_lt hW.cont.measurable measurable_const)
  have hEq : ∀ t : TorMom n,
      (if 0 ≤ w n₀ s₀ t - μ ∧ w n₀ s₀ t - μ < τ * μ then (1 : ℝ) else 0) =
        {x : Mom n | 1 ≤ Wf n n₀ s₀ (Real.sqrt μ) x ∧
          Wf n n₀ s₀ (Real.sqrt μ) x < 1 + τ}.indicator (fun _ => (1 : ℝ)) (T t) := by
    intro t
    refine ite_ind _ _ _ ?_
    rw [Set.mem_setOf_eq, hC.weight]
    generalize Wf n n₀ s₀ (Real.sqrt μ) (T t) = v
    constructor
    · intro h
      exact ⟨le_of_mul_le_mul_left (by linarith [h.1] : μ * 1 ≤ μ * v) hμ,
        lt_of_mul_lt_mul_left (by linarith [h.2] : μ * v < μ * (1 + τ)) hμ.le⟩
    · intro h
      have a1 := mul_le_mul_of_nonneg_left h.1 hμ.le
      have a2 := mul_lt_mul_of_pos_left h.2 hμ
      exact ⟨by linarith, by linarith⟩
  rw [integral_congr_ae (Eventually.of_forall hEq), int_ind hC hμ hS]
  exact scale_up hμ (by positivity) (vol_out hn hW hC.measB h0 h1)

private lemma shell_in {n : ℕ} (hn : n = 2 ∨ n = 3) {e μ : ℝ} {w : ℕ → ℕ → TorMom n → ℝ}
    {T : TorMom n → Mom n} {B : Set (Mom n)} (hC : Coord n e μ w T B) (hμ : 0 < μ) {n₀ s₀ : ℕ}
    {δ : ℝ} (hW : GoodW (Wf n n₀ s₀ (Real.sqrt μ)) B δ) {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) :
    (∫ t : TorMom n, if 0 < μ - w n₀ s₀ t ∧ μ - w n₀ s₀ t < τ * μ then (1 : ℝ) else 0) ≤
      7 * volume.real (Metric.ball (0 : Mom n) 2) * ((2 * Real.pi) ^ n)⁻¹ * τ * μ ^ e := by
  have hp := Real.pi_pos
  have hS : MeasurableSet {x : Mom n | 1 - τ < Wf n n₀ s₀ (Real.sqrt μ) x ∧
      Wf n n₀ s₀ (Real.sqrt μ) x < 1} :=
    (measurableSet_lt measurable_const hW.cont.measurable).inter
      (measurableSet_lt hW.cont.measurable measurable_const)
  have hEq : ∀ t : TorMom n,
      (if 0 < μ - w n₀ s₀ t ∧ μ - w n₀ s₀ t < τ * μ then (1 : ℝ) else 0) =
        {x : Mom n | 1 - τ < Wf n n₀ s₀ (Real.sqrt μ) x ∧
          Wf n n₀ s₀ (Real.sqrt μ) x < 1}.indicator (fun _ => (1 : ℝ)) (T t) := by
    intro t
    refine ite_ind _ _ _ ?_
    rw [Set.mem_setOf_eq, hC.weight]
    generalize Wf n n₀ s₀ (Real.sqrt μ) (T t) = v
    constructor
    · intro h
      exact ⟨lt_of_mul_lt_mul_left (by linarith [h.2] : μ * (1 - τ) < μ * v) hμ.le,
        lt_of_mul_lt_mul_left (by linarith [h.1] : μ * v < μ * 1) hμ.le⟩
    · intro h
      have a1 := mul_lt_mul_of_pos_left h.1 hμ
      have a2 := mul_lt_mul_of_pos_left h.2 hμ
      exact ⟨by linarith, by linarith⟩
  rw [integral_congr_ae (Eventually.of_forall hEq), int_ind hC hμ hS]
  exact scale_up hμ (by positivity) (vol_in hn hW hC.measB h0 h1)

private lemma fermi_shell_measure_bounds_aux (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
          η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
          ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
            (∫ p : TorMom d.toNat,
              if 0 ≤ multiW d n₀ s₀ p - μ ∧ multiW d n₀ s₀ p - μ < τ * μ then (1 : ℝ) else 0) ≤
              C * τ * μ ^ (d.toReal / 2) ∧
            (∫ p : TorMom d.toNat,
              if 0 < μ - multiW d n₀ s₀ p ∧ μ - multiW d n₀ s₀ p < τ * μ then (1 : ℝ) else 0) ≤
              C * τ * μ ^ (d.toReal / 2) := by
  have hp := Real.pi_pos
  have hV := measureReal_nonneg (μ := (volume : Measure (Mom d.toNat)))
    (s := Metric.ball (0 : Mom d.toNat) 2)
  refine ⟨7 * volume.real (Metric.ball (0 : Mom d.toNat) 2) * ((2 * Real.pi) ^ d.toNat)⁻¹ + 1,
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) hV) (by positivity)) one_pos,
    fun n₀ hn₀ => ?_⟩
  obtain ⟨η₀, hη₀, H⟩ := setup d hn₀ one_pos
  refine ⟨η₀, hη₀, fun η hη hηη => ⟨1, one_pos, fun μ s₀ hμ hμ1 hs _ h2 τ hτ hτ1 => ?_⟩⟩
  obtain ⟨T, B, hC, hW⟩ := H η μ s₀ hη hηη hμ hμ1 hs h2
  have a1 := shell_out (dim_cases d) hC hμ hW hτ hτ1
  have a2 := shell_in (dim_cases d) hC hμ hW hτ hτ1
  have a3 : 0 ≤ τ * μ ^ (d.toReal / 2) := mul_nonneg hτ.le (Real.rpow_nonneg hμ.le _)
  exact ⟨a1.trans (by linarith), a2.trans (by linarith)⟩

private lemma ind_eq {d : Dim} {e μ : ℝ} {T : TorMom d.toNat → Mom d.toNat}
    {B : Set (Mom d.toNat)} (hC : Coord d.toNat e μ (multiW d) T B) (hμ : 0 < μ) (n₀ s₀ : ℕ)
    (p : TorMom d.toNat) :
    fermiInd d n₀ s₀ μ p =
      {x : Mom d.toNat | Wf d.toNat n₀ s₀ (Real.sqrt μ) x < 1}.indicator
        (fun _ => (1 : ℝ)) (T p) := by
  unfold fermiInd
  refine ite_ind _ _ _ ?_
  rw [Set.mem_setOf_eq, hC.weight]
  constructor
  · intro h
    exact lt_of_mul_lt_mul_left (by linarith : μ * _ < μ * 1) hμ.le
  · intro h
    have a := mul_lt_mul_of_pos_left h hμ
    linarith

private lemma sea_meas (n n₀ s₀ : ℕ) (r : ℝ) : MeasurableSet {x : Mom n | Wf n n₀ s₀ r x < 1} := by
  exact measurableSet_lt (wf_cont n n₀ s₀ r).measurable measurable_const

private lemma ind_meas {d : Dim} {e μ : ℝ} {T : TorMom d.toNat → Mom d.toNat}
    {B : Set (Mom d.toNat)} (hC : Coord d.toNat e μ (multiW d) T B) (hμ : 0 < μ) (n₀ s₀ : ℕ) :
    Measurable (fermiInd d n₀ s₀ μ) := by
  have h : fermiInd d n₀ s₀ μ = fun p =>
      {x : Mom d.toNat | Wf d.toNat n₀ s₀ (Real.sqrt μ) x < 1}.indicator
        (fun _ => (1 : ℝ)) (T p) := funext (ind_eq hC hμ n₀ s₀)
  rw [h]
  exact (measurable_const.indicator (sea_meas _ _ _ _)).comp hC.meas

private lemma ind01 (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) (p : TorMom d.toNat) :
    fermiInd d n₀ s₀ μ p = 0 ∨ fermiInd d n₀ s₀ μ p = 1 := by
  unfold fermiInd
  by_cases h : multiW d n₀ s₀ p < μ
  · right
    rw [if_pos h]
  · left
    rw [if_neg h]

private lemma bdd_int {n : ℕ} {f : TorMom n → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ p, ‖f p‖ ≤ C) : Integrable f := by
  exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall h)

private lemma bdd_intC {n : ℕ} {f : TorMom n → ℂ} (hf : Measurable f) (C : ℝ)
    (h : ∀ p, ‖f p‖ ≤ C) : Integrable f := by
  exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall h)

private lemma ind_int {d : Dim} {e μ : ℝ} {T : TorMom d.toNat → Mom d.toNat}
    {B : Set (Mom d.toNat)} (hC : Coord d.toNat e μ (multiW d) T B) (hμ : 0 < μ) (n₀ s₀ : ℕ) :
    Integrable (fermiInd d n₀ s₀ μ) := by
  refine bdd_int (ind_meas hC hμ n₀ s₀) 1 fun p => ?_
  rcases ind01 d n₀ s₀ μ p with h | h <;> rw [h] <;> norm_num

private lemma rho_eq {d : Dim} {e μ : ℝ} {T : TorMom d.toNat → Mom d.toNat}
    {B : Set (Mom d.toNat)} (hC : Coord d.toNat e μ (multiW d) T B) (hμ : 0 < μ) (n₀ s₀ : ℕ) :
    fermiRho d n₀ s₀ μ = μ ^ e * ((2 * Real.pi) ^ d.toNat)⁻¹ *
      volume.real ({x : Mom d.toNat | Wf d.toNat n₀ s₀ (Real.sqrt μ) x < 1} ∩ B) := by
  unfold fermiRho
  rw [integral_congr_ae (Eventually.of_forall (ind_eq hC hμ n₀ s₀)),
    int_ind hC hμ (sea_meas _ _ _ _)]

private lemma sea_ball {n : ℕ} {W : Mom n → ℝ} {B : Set (Mom n)} {δ : ℝ} (hW : GoodW W B δ) :
    ({x | W x < 1} ∩ B) ⊆ Metric.ball (0 : Mom n) 2 := by
  intro x hx
  rw [mem_ball_zero_iff]
  have h : W x < 1 := hx.1
  exact hW.coer x hx.2 (by linarith)
private lemma sea_lower {n : ℕ} {W : Mom n → ℝ} {B : Set (Mom n)} {δ : ℝ} (hW : GoodW W B δ) :
    volume.real (Metric.ball (0 : Mom n) 1) ≤ volume.real ({x | W x < 1} ∩ B) := by
  refine measureReal_mono ?_ (fin_of_ball (sea_ball hW))
  intro x hx
  rw [mem_ball_zero_iff] at hx
  refine ⟨?_, hW.ball x (by linarith)⟩
  have h1 := hW.le_sq x
  have h2 : ‖x‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg x) hx two_ne_zero
  show W x < 1
  linarith

private lemma unit_pos (n : ℕ) : 0 < volume.real (Metric.ball (0 : Mom n) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

private lemma shift_point {d : Dim} {e μ δ : ℝ} {T : TorMom d.toNat → Mom d.toNat}
    {B : Set (Mom d.toNat)} (hC : Coord d.toNat e μ (multiW d) T B) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {n₀ s₀ : ℕ} (hW : GoodW (Wf d.toNat n₀ s₀ (Real.sqrt μ)) B δ) (K : TorMom d.toNat)
    (hK : ‖T K‖ ≤ 1) (p : TorMom d.toNat) (h1 : multiW d n₀ s₀ p < μ)
    (h2 : ¬ multiW d n₀ s₀ (p + K) < μ) :
    0 < ‖T K‖ ∧ 0 < μ - multiW d n₀ s₀ p ∧ μ - multiW d n₀ s₀ p < 22 * ‖T K‖ * μ := by
  rw [hC.weight] at h1 h2 ⊢
  have a1 : Wf d.toNat n₀ s₀ (Real.sqrt μ) (T p) < 1 :=
    lt_of_mul_lt_mul_left (by linarith : μ * _ < μ * 1) hμ.le
  have a2 : 1 ≤ Wf d.toNat n₀ s₀ (Real.sqrt μ) (T (p + K)) :=
    le_of_mul_le_mul_left (by linarith [not_lt.1 h2] : μ * 1 ≤ μ * _) hμ
  have a3 : ‖T p‖ < 2 := hW.coer _ (hC.mem p) (by linarith)
  rw [hC.add hμ1 p K a3.le hK] at a2
  have a4 := hW.lip (T p) (T K) (by linarith) hK
  have a5 : 0 < ‖T K‖ := by linarith
  have a6 : μ * (1 - Wf d.toNat n₀ s₀ (Real.sqrt μ) (T p)) < μ * (22 * ‖T K‖) :=
    mul_lt_mul_of_pos_left (by linarith) hμ
  exact ⟨a5, by linarith, by linarith⟩

private lemma fermi_shell_shift_bound_aux (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
          η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
          ∀ K : TorMom d.toNat,
            ∫ p : TorMom d.toNat,
              fermiInd d n₀ s₀ μ p * (1 - fermiInd d n₀ s₀ μ (p + K)) ≤
              C * fermiRho d n₀ s₀ μ * min (Real.sqrt (torMomNormSq K) / Real.sqrt μ) 1 := by
  have hu := unit_pos d.toNat
  have hV := measureReal_nonneg (μ := (volume : Measure (Mom d.toNat)))
    (s := Metric.ball (0 : Mom d.toNat) 2)
  obtain ⟨V, hVe⟩ : ∃ V, V = volume.real (Metric.ball (0 : Mom d.toNat) 2) := ⟨_, rfl⟩
  obtain ⟨u, hue⟩ : ∃ u, u = volume.real (Metric.ball (0 : Mom d.toNat) 1) := ⟨_, rfl⟩
  rw [← hue] at hu
  rw [← hVe] at hV
  have hq : 0 ≤ 22 * (7 * V / u) := by positivity
  refine ⟨22 + 22 * (7 * V / u), by linarith, fun n₀ hn₀ => ?_⟩
  obtain ⟨η₀, hη₀, H⟩ := setup d hn₀ one_pos
  refine ⟨η₀, hη₀, fun η hη hηη => ⟨1, one_pos, fun μ s₀ hμ hμ1 hs _ h2 K => ?_⟩⟩
  obtain ⟨T, B, hC, hW⟩ := H η μ s₀ hη hηη hμ hμ1 hs h2
  have hp := Real.pi_pos
  have hc : 0 < ((2 * Real.pi) ^ d.toNat)⁻¹ := by positivity
  have hμe := Real.rpow_pos_of_pos hμ (d.toReal / 2)
  have hρ : μ ^ (d.toReal / 2) * ((2 * Real.pi) ^ d.toNat)⁻¹ * u ≤ fermiRho d n₀ s₀ μ := by
    rw [rho_eq hC hμ, hue]
    exact mul_le_mul_of_nonneg_left (sea_lower hW) (mul_nonneg hμe.le hc.le)
  have hρ0 : 0 ≤ fermiRho d n₀ s₀ μ := le_trans (by positivity) hρ
  have hle : ∫ p : TorMom d.toNat,
      fermiInd d n₀ s₀ μ p * (1 - fermiInd d n₀ s₀ μ (p + K)) ≤ fermiRho d n₀ s₀ μ := by
    unfold fermiRho
    refine integral_mono_of_nonneg (Eventually.of_forall fun p => ?_) (ind_int hC hμ n₀ s₀)
      (Eventually.of_forall fun p => ?_)
    · show 0 ≤ fermiInd d n₀ s₀ μ p * (1 - fermiInd d n₀ s₀ μ (p + K))
      rcases ind01 d n₀ s₀ μ p with h | h <;> rcases ind01 d n₀ s₀ μ (p + K) with h' | h' <;>
        rw [h, h'] <;> norm_num
    · show fermiInd d n₀ s₀ μ p * (1 - fermiInd d n₀ s₀ μ (p + K)) ≤ fermiInd d n₀ s₀ μ p
      rcases ind01 d n₀ s₀ μ p with h | h <;> rcases ind01 d n₀ s₀ μ (p + K) with h' | h' <;>
        rw [h, h'] <;> norm_num
  rw [← hC.norm K]
  have hk0 := norm_nonneg (T K)
  by_cases hk : 1 ≤ ‖T K‖
  · rw [min_eq_right hk]
    have h3 := mul_nonneg hq hρ0
    linarith
  have hk1 := not_le.1 hk
  rw [min_eq_left hk1.le]
  by_cases h22 : 22 * ‖T K‖ ≤ 1
  swap
  · have h3 := mul_nonneg (mul_nonneg hq hρ0) hk0
    have h4 := mul_le_mul_of_nonneg_right (not_le.1 h22).le hρ0
    linarith
  have hpt : ∀ p : TorMom d.toNat,
      fermiInd d n₀ s₀ μ p * (1 - fermiInd d n₀ s₀ μ (p + K)) ≤
        if 0 < μ - multiW d n₀ s₀ p ∧ μ - multiW d n₀ s₀ p < 22 * ‖T K‖ * μ
          then (1 : ℝ) else 0 := by
    intro p
    have hnn : (0 : ℝ) ≤ if 0 < μ - multiW d n₀ s₀ p ∧ μ - multiW d n₀ s₀ p < 22 * ‖T K‖ * μ
        then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    unfold fermiInd
    by_cases a1 : multiW d n₀ s₀ p < μ
    · by_cases a2 : multiW d n₀ s₀ (p + K) < μ
      · rw [if_pos a1, if_pos a2]
        linarith
      · rw [if_pos (shift_point hC hμ hμ1 hW K hk1.le p a1 a2).2, if_pos a1, if_neg a2]
        norm_num
    · rw [if_neg a1]
      linarith
  rcases hk0.lt_or_eq with hk2 | hk2
  · have b1 := shell_in (dim_cases d) hC hμ hW (by linarith : 0 < 22 * ‖T K‖) h22
    have b2 : ∫ p : TorMom d.toNat,
        fermiInd d n₀ s₀ μ p * (1 - fermiInd d n₀ s₀ μ (p + K)) ≤
        ∫ p : TorMom d.toNat,
          if 0 < μ - multiW d n₀ s₀ p ∧ μ - multiW d n₀ s₀ p < 22 * ‖T K‖ * μ
            then (1 : ℝ) else 0 := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun p => ?_) ?_
        (Eventually.of_forall hpt)
      · show 0 ≤ fermiInd d n₀ s₀ μ p * (1 - fermiInd d n₀ s₀ μ (p + K))
        rcases ind01 d n₀ s₀ μ p with h | h <;> rcases ind01 d n₀ s₀ μ (p + K) with h' | h' <;>
          rw [h, h'] <;> norm_num
      · have hwm : Measurable (multiW d n₀ s₀) := by
          have hw : multiW d n₀ s₀ = fun t => μ * Wf d.toNat n₀ s₀ (Real.sqrt μ) (T t) :=
            funext (hC.weight n₀ s₀)
          rw [hw]
          exact measurable_const.mul ((wf_cont _ _ _ _).measurable.comp hC.meas)
        have hsm : MeasurableSet {p : TorMom d.toNat |
            0 < μ - multiW d n₀ s₀ p ∧ μ - multiW d n₀ s₀ p < 22 * ‖T K‖ * μ} :=
          (measurableSet_lt measurable_const (measurable_const.sub hwm)).inter
            (measurableSet_lt (measurable_const.sub hwm) measurable_const)
        refine bdd_int (Measurable.ite hsm measurable_const measurable_const) 1 fun p => ?_
        split_ifs <;> norm_num
    rw [← hVe] at b1
    have b3 : 7 * V * ((2 * Real.pi) ^ d.toNat)⁻¹ * (22 * ‖T K‖) * μ ^ (d.toReal / 2) =
        22 * (7 * V / u) * ‖T K‖ *
          (μ ^ (d.toReal / 2) * ((2 * Real.pi) ^ d.toNat)⁻¹ * u) := by
      first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num; done) | (field_simp; norm_num; ring)
    have b4 := mul_le_mul_of_nonneg_left hρ (mul_nonneg hq hk0)
    have b5 := mul_nonneg hρ0 hk0
    linarith
  · have b1 : ∫ p : TorMom d.toNat,
        fermiInd d n₀ s₀ μ p * (1 - fermiInd d n₀ s₀ μ (p + K)) ≤ 0 := by
      refine integral_nonpos fun p => ?_
      show fermiInd d n₀ s₀ μ p * (1 - fermiInd d n₀ s₀ μ (p + K)) ≤ 0
      refine (hpt p).trans (le_of_eq (if_neg ?_))
      rintro ⟨c1, c2⟩
      rw [← hk2] at c2
      linarith
    rw [← hk2, mul_zero]
    exact b1

/-! ### Asymptotics of the density and of the energy -/

private lemma sea_upper {n : ℕ} (hn : n = 2 ∨ n = 3) {W : Mom n → ℝ} {B : Set (Mom n)} {δ κ : ℝ}
    (hW : GoodW W B δ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hδ : δ ≤ κ / 2) :
    volume.real ({x | W x < 1} ∩ B) ≤
      (1 + 7 * κ) * volume.real (Metric.ball (0 : Mom n) 1) := by
  have hsub : ({x | W x < 1} ∩ B) ⊆ Metric.ball (0 : Mom n) (1 + κ) := by
    intro x hx
    rw [mem_ball_zero_iff]
    by_contra hcon
    have h1 := not_lt.1 hcon
    have h2 : W x < 1 := hx.1
    have h3 := hW.coer x hx.2 (by linarith)
    have h4 := hW.ge_sq x (by linarith)
    have h5 : (1 + κ) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 1 - δ)
    have h7 : (1 - κ / 2) * (1 + κ) ^ 2 ≤ (1 - δ) * (1 + κ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h8 : κ * (κ * κ) ≤ 1 * κ := by
      have h9' := mul_le_mul_of_nonneg_right hκ1 hκ0.le
      have h9 : κ * κ ≤ 1 := by linarith
      have h10 := mul_le_mul_of_nonneg_left h9 hκ0.le
      linarith
    have h9 : (1 - κ / 2) * (1 + κ) ^ 2 = 1 + 3 / 2 * κ - κ * (κ * κ) / 2 := by ring
    linarith
  have h1 := real_le_ball hsub
  have h2 : volume.real (Metric.ball (0 : Mom n) (1 + κ)) =
      (1 + κ) ^ n * volume.real (Metric.ball (0 : Mom n) 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume _ (by linarith : 0 < 1 + κ),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by linarith) _),
      finrank_euclideanSpace_fin, measureReal_def]
  have h3 := mul_le_mul_of_nonneg_right (pow_up hn hκ0.le hκ1) (unit_pos n).le
  linarith

private lemma radial_int {m : ℕ} (hm : m = 1 ∨ m = 2) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ m • max 0 (1 - y ^ 2) =
      1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 3) := by
  have h1 : ∫ y in Set.Ioi (0 : ℝ), y ^ m • max 0 (1 - y ^ 2) =
      ∫ y in Set.Ioc (0 : ℝ) 1, y ^ m • max 0 (1 - y ^ 2) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun y hy => hy.1) (fun y hy => ?_)
    have hy0 : (0 : ℝ) < y := hy.1
    have hy1 : 1 < y := by
      by_contra hcon
      exact hy.2 ⟨hy0, not_lt.1 hcon⟩
    have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy1.le
    rw [max_eq_left (by linarith), smul_zero]
  have h2 : ∫ y in Set.Ioc (0 : ℝ) 1, y ^ m • max 0 (1 - y ^ 2) =
      ∫ y in Set.Ioc (0 : ℝ) 1, (y ^ m - y ^ (m + 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have hy2 : y ^ 2 ≤ 1 := pow_le_one₀ hy.1.le hy.2
    show y ^ m • max 0 (1 - y ^ 2) = y ^ m - y ^ (m + 2)
    rw [max_eq_right (by linarith), smul_eq_mul, pow_add]
    ring
  rw [h1, h2, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub ((continuous_pow m).intervalIntegrable 0 1)
      ((continuous_pow (m + 2)).intervalIntegrable 0 1), integral_pow, integral_pow]
  rcases hm with rfl | rfl <;> norm_num

private lemma model_energy {n : ℕ} (hn : n = 2 ∨ n = 3) :
    ∫ x : Mom n, max 0 (1 - ‖x‖ ^ 2) =
      (1 + (n : ℝ) / 2)⁻¹ * volume.real (Metric.ball (0 : Mom n) 1) := by
  rcases hn with rfl | rfl
  · refine (MeasureTheory.integral_fun_norm_addHaar (volume : Measure (Mom 2))
      (fun y : ℝ => max 0 (1 - y ^ 2))).trans ?_
    rw [finrank_euclideanSpace_fin]
    show (2 : ℕ) • volume.real (Metric.ball (0 : Mom 2) 1) •
      ∫ y in Set.Ioi (0 : ℝ), y ^ 1 • max 0 (1 - y ^ 2) = _
    rw [radial_int (m := 1) (Or.inl rfl)]
    simp only [nsmul_eq_mul, smul_eq_mul]
    first | (norm_num; done) | (norm_num; ring) | (norm_num; linarith) | (push_cast; ring)
  · refine (MeasureTheory.integral_fun_norm_addHaar (volume : Measure (Mom 3))
      (fun y : ℝ => max 0 (1 - y ^ 2))).trans ?_
    rw [finrank_euclideanSpace_fin]
    show (3 : ℕ) • volume.real (Metric.ball (0 : Mom 3) 1) •
      ∫ y in Set.Ioi (0 : ℝ), y ^ 2 • max 0 (1 - y ^ 2) = _
    rw [radial_int (m := 2) (Or.inr rfl)]
    simp only [nsmul_eq_mul, smul_eq_mul]
    first | (norm_num; done) | (norm_num; ring) | (norm_num; linarith) | (push_cast; ring)

private lemma ind_ball_int (n : ℕ) :
    Integrable ((Metric.ball (0 : Mom n) 2).indicator fun _ => (1 : ℝ)) := by
  rw [integrable_indicator_iff measurableSet_ball]
  exact integrableOn_const measure_ball_lt_top.ne

private lemma cut_bound {n : ℕ} (x : Mom n) (v : ℝ) (hv : 0 ≤ v) (h : v < 1 → ‖x‖ < 2) :
    ‖max 0 (1 - v)‖ ≤ (Metric.ball (0 : Mom n) 2).indicator (fun _ => (1 : ℝ)) x := by
  rw [Real.norm_of_nonneg (le_max_left _ _)]
  by_cases h1 : v < 1
  · rw [Set.indicator_of_mem (mem_ball_zero_iff.2 (h h1))]
    exact max_le zero_le_one (by linarith)
  · rw [max_eq_left (by linarith [not_lt.1 h1])]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) x

private lemma model_int (n : ℕ) : Integrable fun x : Mom n => max 0 (1 - ‖x‖ ^ 2) := by
  refine (ind_ball_int n).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (by fun_prop : Continuous fun x : Mom n => max 0 (1 - ‖x‖ ^ 2)).aestronglyMeasurable
  · refine cut_bound x (‖x‖ ^ 2) (sq_nonneg _) fun h => ?_
    by_contra hcon
    have h2 : (2 : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by norm_num) (not_lt.1 hcon) 2
    linarith

private lemma energy_lower {n : ℕ} {W : Mom n → ℝ} {B : Set (Mom n)} {δ : ℝ}
    (hW : GoodW W B δ) (hW0 : ∀ x, 0 ≤ W x) (hB : MeasurableSet B) :
    ∫ x : Mom n, max 0 (1 - ‖x‖ ^ 2) ≤ ∫ x in B, max 0 (1 - W x) := by
  have h1 : ∫ x in B, max 0 (1 - ‖x‖ ^ 2) = ∫ x : Mom n, max 0 (1 - ‖x‖ ^ 2) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have h2 : 3 < ‖x‖ := by
      by_contra hcon
      exact hx (hW.ball x (not_lt.1 hcon))
    have h3 : (3 : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h2.le 2
    exact max_eq_left (by linarith)
  rw [← h1]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => le_max_left _ _) ?_
    (Eventually.of_forall fun x => max_le_max le_rfl (by linarith [hW.le_sq x]))
  refine Integrable.mono' (ind_ball_int n).integrableOn ?_ (ae_restrict_of_forall_mem hB fun x hx => ?_)
  · exact (continuous_const.max (continuous_const.sub hW.cont)).aestronglyMeasurable
  · exact cut_bound x (W x) (hW0 x) fun h => hW.coer x hx (by linarith)

private lemma energy_upper {n : ℕ} {W : Mom n → ℝ} {B : Set (Mom n)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : GoodW W B δ) (hB : MeasurableSet B) :
    ∫ x in B, max 0 (1 - W x) ≤ (∫ x : Mom n, max 0 (1 - ‖x‖ ^ 2)) +
      4 * δ * volume.real (Metric.ball (0 : Mom n) 2) := by
  have hi : Integrable fun x : Mom n => max 0 (1 - ‖x‖ ^ 2) +
      4 * δ * (Metric.ball (0 : Mom n) 2).indicator (fun _ => (1 : ℝ)) x :=
    (model_int n).add ((ind_ball_int n).const_mul _)
  have hnn : ∀ x : Mom n, 0 ≤ (Metric.ball (0 : Mom n) 2).indicator (fun _ => (1 : ℝ)) x :=
    fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hnn2 : ∀ x : Mom n, 0 ≤ max 0 (1 - ‖x‖ ^ 2) +
      4 * δ * (Metric.ball (0 : Mom n) 2).indicator (fun _ => (1 : ℝ)) x :=
    fun x => add_nonneg (le_max_left _ _) (mul_nonneg (by linarith) (hnn x))
  have h1 : ∫ x in B, max 0 (1 - W x) ≤ ∫ x in B, (max 0 (1 - ‖x‖ ^ 2) +
      4 * δ * (Metric.ball (0 : Mom n) 2).indicator (fun _ => (1 : ℝ)) x) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => le_max_left _ _)
      hi.integrableOn (ae_restrict_of_forall_mem hB fun x hx => ?_)
    show max 0 (1 - W x) ≤ max 0 (1 - ‖x‖ ^ 2) +
      4 * δ * (Metric.ball (0 : Mom n) 2).indicator (fun _ => (1 : ℝ)) x
    refine max_le (hnn2 x) ?_
    by_cases h2 : W x < 1
    · have h3 := hW.coer x hx (by linarith)
      have h4 := hW.ge_sq x (by linarith)
      have h5 : ‖x‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg x) h3.le 2
      have h6 := mul_le_mul_of_nonneg_left h5 hδ
      have h7 : 1 - ‖x‖ ^ 2 ≤ max 0 (1 - ‖x‖ ^ 2) := le_max_right _ _
      rw [Set.indicator_of_mem (mem_ball_zero_iff.2 h3)]
      linarith
    · linarith [not_lt.1 h2, hnn2 x]
  have h2 : ∫ x in B, (max 0 (1 - ‖x‖ ^ 2) +
      4 * δ * (Metric.ball (0 : Mom n) 2).indicator (fun _ => (1 : ℝ)) x) ≤
      ∫ x : Mom n, (max 0 (1 - ‖x‖ ^ 2) +
        4 * δ * (Metric.ball (0 : Mom n) 2).indicator (fun _ => (1 : ℝ)) x) :=
    setIntegral_le_integral hi (Eventually.of_forall hnn2)
  have h3 : ∫ x : Mom n, (max 0 (1 - ‖x‖ ^ 2) +
      4 * δ * (Metric.ball (0 : Mom n) 2).indicator (fun _ => (1 : ℝ)) x) =
      (∫ x : Mom n, max 0 (1 - ‖x‖ ^ 2)) + 4 * δ * volume.real (Metric.ball (0 : Mom n) 2) := by
    rw [integral_add (model_int n) ((ind_ball_int n).const_mul _), integral_const_mul,
      integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one]
  linarith

private lemma wf_nonneg (n n₀ s₀ : ℕ) (r : ℝ) (x : Mom n) : 0 ≤ Wf n n₀ s₀ r x := by
  unfold Wf
  exact Finset.sum_nonneg fun a _ => scaleAvg_nonneg' fun s => cT_nonneg _ _

private lemma negE_eq {d : Dim} {e μ : ℝ} {T : TorMom d.toNat → Mom d.toNat}
    {B : Set (Mom d.toNat)} (hC : Coord d.toNat e μ (multiW d) T B) (hμ : 0 < μ) (n₀ s₀ : ℕ) :
    ∫ p : TorMom d.toNat, negPartE d n₀ s₀ μ p =
      μ * (μ ^ e * ((2 * Real.pi) ^ d.toNat)⁻¹ *
        ∫ x in B, max 0 (1 - Wf d.toNat n₀ s₀ (Real.sqrt μ) x)) := by
  have h : ∀ p : TorMom d.toNat, negPartE d n₀ s₀ μ p =
      μ * max 0 (1 - Wf d.toNat n₀ s₀ (Real.sqrt μ) (T p)) := by
    intro p
    unfold negPartE
    rw [hC.weight, mul_max_of_nonneg _ _ hμ.le, mul_zero, mul_sub, mul_one]
  rw [integral_congr_ae (Eventually.of_forall h), integral_const_mul,
    integral_T hC hμ (fun x => max 0 (1 - Wf d.toNat n₀ s₀ (Real.sqrt μ) x))
      (continuous_const.max (continuous_const.sub (wf_cont _ _ _ _))).measurable]

private lemma vol_unit (d : Dim) :
    volume.real (Metric.ball (0 : Mom d.toNat) 1) = unitBallVol d := by
  have hp := Real.pi_pos
  cases d
  · show volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal hp.le]
  · show volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 * Real.pi / 3
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
    ring

private lemma fermi_rho_and_negE_asymp_aux (d : Dim) (n₀ : ℕ) (hn : 1 ≤ n₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
        η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
        |fermiRho d n₀ s₀ μ - fermiDensity d μ| ≤ ε * fermiDensity d μ ∧
        |(∫ p : TorMom d.toNat, negPartE d n₀ s₀ μ p) - fermiL1 d * μ ^ (1 + d.toReal / 2)| ≤
          ε * (fermiL1 d * μ ^ (1 + d.toReal / 2)) := by
  have hp := Real.pi_pos
  have hu := unit_pos d.toNat
  have hV := measureReal_nonneg (μ := (volume : Measure (Mom d.toNat)))
    (s := Metric.ball (0 : Mom d.toNat) 2)
  have hI := model_energy (dim_cases d)
  rw [vol_unit d] at hu hI
  rw [← dim_real d] at hI
  have hdr : 0 ≤ d.toReal := by
    rw [dim_real d]
    exact Nat.cast_nonneg _
  have hf : 0 < (1 + d.toReal / 2)⁻¹ := by positivity
  have hI0 : 0 < (1 + d.toReal / 2)⁻¹ * unitBallVol d := mul_pos hf hu
  have hκ0 : 0 < min 1 (ε / 7) := lt_min one_pos (by linarith)
  have hκ1 : min 1 (ε / 7) ≤ 1 := min_le_left _ _
  have hκε : min 1 (ε / 7) ≤ ε / 7 := min_le_right _ _
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min 1 (ε / 7) := ⟨_, rfl⟩
  rw [← hκ] at hκ0 hκ1 hκε
  obtain ⟨V, hVe⟩ : ∃ V, V = volume.real (Metric.ball (0 : Mom d.toNat) 2) := ⟨_, rfl⟩
  rw [← hVe] at hV
  obtain ⟨I₀, hI₀⟩ : ∃ I₀, I₀ = (1 + d.toReal / 2)⁻¹ * unitBallVol d := ⟨_, rfl⟩
  rw [← hI₀] at hI hI0
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (κ / 2) (ε * I₀ / (4 * V + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact lt_min (by linarith) (div_pos (mul_pos hε hI0) (by linarith))
  have hδκ : δ ≤ κ / 2 := by
    rw [hδ]
    exact min_le_left _ _
  have hδI : 4 * δ * V ≤ ε * I₀ := by
    have h : δ ≤ ε * I₀ / (4 * V + 1) := by
      rw [hδ]
      exact min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  obtain ⟨η₀, hη₀, H⟩ := setup d hn hδ0
  refine ⟨η₀, hη₀, fun η hη hηη => ⟨1, one_pos, fun μ s₀ hμ hμ1 hs _ h2 => ?_⟩⟩
  obtain ⟨T, B, hC, hW⟩ := H η μ s₀ hη hηη hμ hμ1 hs h2
  have hc : 0 < ((2 * Real.pi) ^ d.toNat)⁻¹ := by positivity
  have hμe := Real.rpow_pos_of_pos hμ (d.toReal / 2)
  have hμc : 0 < μ ^ (d.toReal / 2) * ((2 * Real.pi) ^ d.toNat)⁻¹ := mul_pos hμe hc
  constructor
  · have a1 := sea_lower hW
    have a2 := sea_upper (dim_cases d) hW hκ0 hκ1 hδκ
    rw [vol_unit d] at a1 a2
    rw [rho_eq hC hμ]
    generalize volume.real
      ({x : Mom d.toNat | Wf d.toNat n₀ s₀ (Real.sqrt μ) x < 1} ∩ B) = v at a1 a2 ⊢
    have e1 : fermiDensity d μ =
        μ ^ (d.toReal / 2) * ((2 * Real.pi) ^ d.toNat)⁻¹ * unitBallVol d := by
      unfold fermiDensity
      ring
    rw [e1, ← mul_sub, abs_mul, abs_of_pos hμc, abs_of_nonneg (sub_nonneg.2 a1)]
    have a3 : v - unitBallVol d ≤ ε * unitBallVol d := by
      have a4 := mul_le_mul_of_nonneg_right hκε hu.le
      linarith
    have a5 := mul_le_mul_of_nonneg_left a3 hμc.le
    linarith
  · have a1 := energy_lower hW (wf_nonneg _ _ _ _) hC.measB
    have a2 := energy_upper hδ0.le hW hC.measB
    rw [hI] at a1 a2
    rw [← hVe] at a2
    rw [negE_eq hC hμ]
    generalize ∫ x in B, max 0 (1 - Wf d.toNat n₀ s₀ (Real.sqrt μ) x) = J at a1 a2 ⊢
    have e1 : fermiL1 d * μ ^ (1 + d.toReal / 2) =
        μ * (μ ^ (d.toReal / 2) * ((2 * Real.pi) ^ d.toNat)⁻¹) * I₀ := by
      unfold fermiL1
      rw [Real.rpow_add hμ, Real.rpow_one, hI₀]
      ring
    have hμc' := mul_pos hμ hμc
    rw [e1, ← mul_assoc, ← mul_sub, abs_mul, abs_of_pos hμc', abs_of_nonneg (sub_nonneg.2 a1)]
    have a5 := mul_le_mul_of_nonneg_left (by linarith : J - I₀ ≤ ε * I₀) hμc'.le
    linarith

/-! ### Fourier modes on the torus -/

private lemma mF_add_arg {n : ℕ} (y : Fin n → ℤ) (p q : TorMom n) :
    (UnitAddTorus.mFourier y (p + q) : ℂ) =
      UnitAddTorus.mFourier y p * UnitAddTorus.mFourier y q := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, fourier_apply, fourier_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul]

private lemma mF_norm {n : ℕ} (y : Fin n → ℤ) (p : TorMom n) :
    ‖(UnitAddTorus.mFourier y p : ℂ)‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
    Circle.norm_coe, Finset.prod_const_one]

private lemma mF_meas {n : ℕ} (y : Fin n → ℤ) :
    Measurable fun p : TorMom n => (UnitAddTorus.mFourier y p : ℂ) := by
  exact (UnitAddTorus.mFourier y).continuous.measurable

private lemma mF_single {n : ℕ} (y : Fin n → ℤ) (a : Fin n) (x : ℝ) :
    (UnitAddTorus.mFourier y (Pi.single a (x : UnitAddCircle)) : ℂ) =
      Complex.exp (Complex.I * ((2 * Real.pi * (y a : ℝ) * x : ℝ) : ℂ)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  rw [Finset.prod_eq_single a]
  · rw [Pi.single_eq_same, fourier_coe_apply]
    congr 1
    push_cast
    ring
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, fourier_eval_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

private lemma mF_int_zero {n : ℕ} (y : Fin n → ℤ) (hy : y ≠ 0) :
    ∫ p : TorMom n, (UnitAddTorus.mFourier y p : ℂ) = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, y a ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hy (funext hcon)
  have ha' : (y a : ℝ) ≠ 0 := Int.cast_ne_zero.2 ha
  refine integral_eq_zero_of_add_right_eq_neg
    (g := Pi.single a ((1 / (2 * (y a : ℝ)) : ℝ) : UnitAddCircle)) fun p => ?_
  rw [mF_add_arg, mF_single]
  have e : 2 * Real.pi * (y a : ℝ) * (1 / (2 * (y a : ℝ))) = Real.pi := by first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num; done) | (field_simp; norm_num; ring)
  rw [e, mul_comm Complex.I, Complex.exp_pi_mul_I]
  ring

private lemma tor_univ (n : ℕ) : (volume : Measure (TorMom n)).real Set.univ = 1 := by
  rw [measureReal_def, volume_pi, Measure.pi_univ]
  simp

private lemma mode_sq {n : ℕ} (y : Fin n → ℤ) {g : TorMom n → ℂ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ p, ‖g p‖ ≤ C) {c : ℂ} (hc : ∫ q : TorMom n, UnitAddTorus.mFourier y q * g q = c) :
    ∫ p : TorMom n, ‖g p - c * (starRingEnd ℂ) (UnitAddTorus.mFourier y p)‖ ^ 2 =
      (∫ p : TorMom n, ‖g p‖ ^ 2) - ‖c‖ ^ 2 := by
  have e : ∀ p : TorMom n, ‖g p - c * (starRingEnd ℂ) (UnitAddTorus.mFourier y p)‖ ^ 2 =
      ‖g p‖ ^ 2 + ‖c‖ ^ 2 -
        2 * ((starRingEnd ℂ) c * (UnitAddTorus.mFourier y p * g p)).re := by
    intro p
    have h1 : Complex.normSq (UnitAddTorus.mFourier y p) = 1 := by
      rw [← Complex.sq_norm, mF_norm, one_pow]
    have h2 : g p * ((starRingEnd ℂ) c * UnitAddTorus.mFourier y p) =
        (starRingEnd ℂ) c * (UnitAddTorus.mFourier y p * g p) := by ring
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul,
      Complex.normSq_conj, h1, mul_one, map_mul, Complex.conj_conj, h2]
  have hm : Measurable fun p : TorMom n => UnitAddTorus.mFourier y p * g p := (mF_meas y).mul hg
  have hb : ∀ p : TorMom n, ‖(UnitAddTorus.mFourier y p : ℂ) * g p‖ ≤ C := by
    intro p
    rw [norm_mul, mF_norm, one_mul]
    exact hC p
  have i0 : Integrable fun p : TorMom n =>
      (starRingEnd ℂ) c * (UnitAddTorus.mFourier y p * g p) := (bdd_intC hm C hb).const_mul _
  have i1 : Integrable fun p : TorMom n => ‖g p‖ ^ 2 := by
    refine bdd_int (hg.norm.pow_const 2) (C ^ 2) fun p => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC p) 2
  have i2 : Integrable fun _p : TorMom n => ‖c‖ ^ 2 := integrable_const _
  have i12 : Integrable fun p : TorMom n => ‖g p‖ ^ 2 + ‖c‖ ^ 2 := i1.add i2
  have i3 : Integrable fun p : TorMom n =>
      2 * ((starRingEnd ℂ) c * (UnitAddTorus.mFourier y p * g p)).re := i0.re.const_mul 2
  have hre : ∫ p : TorMom n, ((starRingEnd ℂ) c * (UnitAddTorus.mFourier y p * g p)).re =
      ‖c‖ ^ 2 := by
    refine (Complex.reCLM.integral_comp_comm i0).trans ?_
    rw [integral_const_mul, hc, ← Complex.normSq_eq_conj_mul_self]
    show ((Complex.normSq c : ℝ) : ℂ).re = ‖c‖ ^ 2
    rw [Complex.ofReal_re, Complex.sq_norm]
  rw [integral_congr_ae (Eventually.of_forall e), integral_sub i12 i3, integral_add i1 i2,
    integral_const_mul, hre, integral_const, tor_univ, smul_eq_mul]
  ring
private lemma bessel {n : ℕ} (S : Finset (Fin n → ℤ)) :
    ∀ g : TorMom n → ℂ, Measurable g → (∃ C : ℝ, ∀ p, ‖g p‖ ≤ C) →
      ∑ y ∈ S, ‖∫ p : TorMom n, UnitAddTorus.mFourier y p * g p‖ ^ 2 ≤
        ∫ p : TorMom n, ‖g p‖ ^ 2 := by
  induction S using Finset.induction_on with
  | empty =>
    intro g _ _
    rw [Finset.sum_empty]
    exact integral_nonneg fun p => sq_nonneg _
  | insert y S hy ih =>
    intro g hg hC
    obtain ⟨C, hC⟩ := hC
    rw [Finset.sum_insert hy]
    obtain ⟨c, hc⟩ : ∃ c, ∫ q : TorMom n, UnitAddTorus.mFourier y q * g q = c := ⟨_, rfl⟩
    have hsq := mode_sq y hg hC hc
    have hcm : Measurable fun p : TorMom n =>
        (starRingEnd ℂ) (UnitAddTorus.mFourier y p : ℂ) :=
      Complex.continuous_conj.measurable.comp (mF_meas y)
    have hbd : ∃ C' : ℝ, ∀ p : TorMom n,
        ‖g p - c * (starRingEnd ℂ) (UnitAddTorus.mFourier y p)‖ ≤ C' := by
      refine ⟨C + ‖c‖, fun p => ?_⟩
      refine (norm_sub_le _ _).trans (add_le_add (hC p) ?_)
      rw [norm_mul, Complex.norm_conj, mF_norm, mul_one]
    have h1 : ∑ z ∈ S, ‖∫ p : TorMom n, UnitAddTorus.mFourier z p *
        (g p - c * (starRingEnd ℂ) (UnitAddTorus.mFourier y p))‖ ^ 2 ≤
        ∫ p : TorMom n, ‖g p - c * (starRingEnd ℂ) (UnitAddTorus.mFourier y p)‖ ^ 2 :=
      ih (fun p => g p - c * (starRingEnd ℂ) (UnitAddTorus.mFourier y p))
        (hg.sub (measurable_const.mul hcm)) hbd
    have h2 : ∀ z ∈ S, ∫ p : TorMom n, UnitAddTorus.mFourier z p *
        (g p - c * (starRingEnd ℂ) (UnitAddTorus.mFourier y p)) =
        ∫ p : TorMom n, UnitAddTorus.mFourier z p * g p := by
      intro z hz
      have hzy : z + -y ≠ 0 := by
        intro h
        have h3 : z = y := by
          rw [← sub_eq_add_neg] at h
          exact sub_eq_zero.1 h
        rw [h3] at hz
        exact hy hz
      have e : ∀ p : TorMom n, (UnitAddTorus.mFourier z p : ℂ) *
          (g p - c * (starRingEnd ℂ) (UnitAddTorus.mFourier y p)) =
          UnitAddTorus.mFourier z p * g p - c * UnitAddTorus.mFourier (z + -y) p := by
        intro p
        rw [UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_neg]
        ring
      have j1 : Integrable fun p : TorMom n => UnitAddTorus.mFourier z p * g p := by
        refine bdd_intC ((mF_meas z).mul hg) C fun p => ?_
        rw [norm_mul, mF_norm, one_mul]
        exact hC p
      have j2 : Integrable fun p : TorMom n => c * (UnitAddTorus.mFourier (z + -y) p : ℂ) :=
        (bdd_intC (mF_meas _) 1 fun p => (mF_norm _ p).le).const_mul c
      rw [integral_congr_ae (Eventually.of_forall e), integral_sub j1 j2, integral_const_mul,
        mF_int_zero _ hzy, mul_zero, sub_zero]
    have h3 : ∑ z ∈ S, ‖∫ p : TorMom n, UnitAddTorus.mFourier z p *
        (g p - c * (starRingEnd ℂ) (UnitAddTorus.mFourier y p))‖ ^ 2 =
        ∑ z ∈ S, ‖∫ p : TorMom n, UnitAddTorus.mFourier z p * g p‖ ^ 2 := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [h2 z hz]
    rw [hsq, h3] at h1
    rw [hc]
    linarith

private lemma coef_shift {n : ℕ} (y : Fin n → ℤ) (g : TorMom n → ℂ) (K : TorMom n) :
    ∫ p : TorMom n, UnitAddTorus.mFourier y p * g (p + K) =
      (starRingEnd ℂ) (UnitAddTorus.mFourier y K) *
        ∫ p : TorMom n, UnitAddTorus.mFourier y p * g p := by
  have h : (starRingEnd ℂ) (UnitAddTorus.mFourier y K) * UnitAddTorus.mFourier y K = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, mF_norm, one_pow,
      Complex.ofReal_one]
  have e : ∀ p : TorMom n, UnitAddTorus.mFourier y p * g (p + K) =
      (starRingEnd ℂ) (UnitAddTorus.mFourier y K) *
        (UnitAddTorus.mFourier y (p + K) * g (p + K)) := by
    intro p
    rw [mF_add_arg]
    linear_combination (-(UnitAddTorus.mFourier y p * g (p + K))) * h
  rw [integral_congr_ae (Eventually.of_forall e), integral_const_mul]
  congr 1
  exact integral_add_right_eq_self (fun p => UnitAddTorus.mFourier y p * g p) K

private lemma normSq_neg' {n : ℕ} (K : TorMom n) : torMomNormSq (-K) = torMomNormSq K := by
  unfold torMomNormSq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.neg_apply, dist_zero_right, dist_zero_right, norm_neg]

private lemma normSq_single {n : ℕ} (a : Fin n) {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (torMomNormSq (Pi.single a (x : UnitAddCircle) : TorMom n)) ≤
      2 * Real.pi * x := by
  have hp := Real.pi_pos
  have h1 : torMomNormSq (Pi.single a (x : UnitAddCircle) : TorMom n) =
      (2 * Real.pi * ‖(x : UnitAddCircle)‖) ^ 2 := by
    unfold torMomNormSq
    rw [Finset.sum_eq_single a]
    · rw [Pi.single_eq_same, dist_zero_right]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, dist_self, mul_zero]
      norm_num
    · intro h
      exact absurd (Finset.mem_univ a) h
  have h2 : ‖(x : UnitAddCircle)‖ ≤ x := by
    have h := round_le x 0
    rw [Int.cast_zero, sub_zero, abs_of_nonneg hx] at h
    rw [UnitAddCircle.norm_eq]
    exact h
  rw [h1, Real.sqrt_sq (by positivity)]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma dir_shift {n : ℕ} {F : TorMom n → ℝ} (hF : Measurable F)
    (h01 : ∀ p, F p = 0 ∨ F p = 1) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ K : TorMom n, ∫ p, F p * (1 - F (p + K)) ≤ A * Real.sqrt (torMomNormSq K))
    (S : Finset (Fin n → ℤ)) (a : Fin n) {x : ℝ} (hx : 0 ≤ x) :
    ∑ y ∈ S, (2 - 2 * Real.cos (2 * Real.pi * (y a : ℝ) * x)) *
      ‖∫ p : TorMom n, UnitAddTorus.mFourier y p * ((F p : ℝ) : ℂ)‖ ^ 2 ≤
      4 * Real.pi * A * x := by
  obtain ⟨K, hK⟩ : ∃ K : TorMom n, K = Pi.single a (x : UnitAddCircle) := ⟨_, rfl⟩
  have hb1 : ∀ p, ‖((F p : ℝ) : ℂ)‖ ≤ 1 := by
    intro p
    rcases h01 p with h | h <;> rw [h] <;> norm_num
  have hFs : Measurable fun p : TorMom n => F (p + K) := hF.comp (measurable_add_const K)
  have hFc : Measurable fun p : TorMom n => ((F p : ℝ) : ℂ) := Complex.measurable_ofReal.comp hF
  have hFsc : Measurable fun p : TorMom n => ((F (p + K) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp hFs
  have hB : ∑ y ∈ S, ‖∫ p : TorMom n, UnitAddTorus.mFourier y p *
      (((F (p + K) : ℝ) : ℂ) - ((F p : ℝ) : ℂ))‖ ^ 2 ≤
      ∫ p : TorMom n, ‖((F (p + K) : ℝ) : ℂ) - ((F p : ℝ) : ℂ)‖ ^ 2 := bessel S (fun p => ((F (p + K) : ℝ) : ℂ) - ((F p : ℝ) : ℂ)) (hFsc.sub hFc)
    ⟨1 + 1, fun p => (norm_sub_le _ _).trans (add_le_add (hb1 _) (hb1 _))⟩
  have hcoef : ∀ y ∈ S, ‖∫ p : TorMom n, UnitAddTorus.mFourier y p *
      (((F (p + K) : ℝ) : ℂ) - ((F p : ℝ) : ℂ))‖ ^ 2 =
      (2 - 2 * Real.cos (2 * Real.pi * (y a : ℝ) * x)) *
        ‖∫ p : TorMom n, UnitAddTorus.mFourier y p * ((F p : ℝ) : ℂ)‖ ^ 2 := by
    intro y _
    have j1 : Integrable fun p : TorMom n =>
        UnitAddTorus.mFourier y p * ((F (p + K) : ℝ) : ℂ) := by
      refine bdd_intC ((mF_meas y).mul hFsc) 1 fun p => ?_
      rw [norm_mul, mF_norm, one_mul]
      exact hb1 _
    have j2 : Integrable fun p : TorMom n => UnitAddTorus.mFourier y p * ((F p : ℝ) : ℂ) := by
      refine bdd_intC ((mF_meas y).mul hFc) 1 fun p => ?_
      rw [norm_mul, mF_norm, one_mul]
      exact hb1 _
    have e1 : ∫ p : TorMom n, UnitAddTorus.mFourier y p *
        (((F (p + K) : ℝ) : ℂ) - ((F p : ℝ) : ℂ)) =
        (starRingEnd ℂ) (UnitAddTorus.mFourier y K - 1) *
          ∫ p : TorMom n, UnitAddTorus.mFourier y p * ((F p : ℝ) : ℂ) := by
      have e0 : ∀ p : TorMom n, UnitAddTorus.mFourier y p *
          (((F (p + K) : ℝ) : ℂ) - ((F p : ℝ) : ℂ)) =
          UnitAddTorus.mFourier y p * ((F (p + K) : ℝ) : ℂ) -
            UnitAddTorus.mFourier y p * ((F p : ℝ) : ℂ) := fun p => mul_sub _ _ _
      rw [integral_congr_ae (Eventually.of_forall e0), integral_sub j1 j2,
        coef_shift y (fun p => ((F p : ℝ) : ℂ)) K, map_sub, map_one, sub_mul, one_mul]
    rw [e1, norm_mul, Complex.norm_conj, mul_pow, hK, mF_single, normsq_exp]
  rw [Finset.sum_congr rfl hcoef] at hB
  refine hB.trans ?_
  have hsplit : ∀ p : TorMom n, ‖((F (p + K) : ℝ) : ℂ) - ((F p : ℝ) : ℂ)‖ ^ 2 =
      F p * (1 - F (p + K)) + F (p + K) * (1 - F (p + K + -K)) := by
    intro p
    rw [add_neg_cancel_right]
    rcases h01 p with h | h <;> rcases h01 (p + K) with h' | h' <;> rw [h, h'] <;> norm_num
  have k1 : Integrable fun p : TorMom n => F p * (1 - F (p + K)) := by
    refine bdd_int (hF.mul (measurable_const.sub hFs)) 1 fun p => ?_
    rcases h01 p with h | h <;> rcases h01 (p + K) with h' | h' <;> rw [h, h'] <;> norm_num
  have hFn : Measurable fun p : TorMom n => F (p + K + -K) :=
    hF.comp ((measurable_add_const K).add_const (-K))
  have k2 : Integrable fun p : TorMom n => F (p + K) * (1 - F (p + K + -K)) := by
    refine bdd_int (hFs.mul (measurable_const.sub hFn)) 1 fun p => ?_
    rcases h01 (p + K + -K) with h | h <;> rcases h01 (p + K) with h' | h' <;>
      rw [h, h'] <;> norm_num
  have k3 : ∫ p : TorMom n, F (p + K) * (1 - F (p + K + -K)) =
      ∫ p : TorMom n, F p * (1 - F (p + -K)) :=
    integral_add_right_eq_self (fun p => F p * (1 - F (p + -K))) K
  rw [integral_congr_ae (Eventually.of_forall hsplit), integral_add k1 k2, k3]
  have m1 := hA K
  have m2 := hA (-K)
  rw [normSq_neg'] at m2
  have m3 : Real.sqrt (torMomNormSq K) ≤ 2 * Real.pi * x := by
    rw [hK]
    exact normSq_single a hx
  have m4 := mul_le_mul_of_nonneg_left m3 hA0
  linarith

private lemma dyadic {v : ℝ} (hv : 1 / 4 ≤ v) :
    ∃ j : ℕ, 1 ≤ 2 - 2 * Real.cos (2 * Real.pi * (v / 2 ^ j)) := by
  have hp := Real.pi_pos
  obtain ⟨j, h1, h2⟩ := exists_nat_pow_near (by linarith : 1 ≤ 4 * v) one_lt_two
  refine ⟨j, ?_⟩
  have hj : (0 : ℝ) < 2 ^ j := by positivity
  have h3 : 1 / 4 ≤ v / 2 ^ j := by
    rw [le_div_iff₀ hj]
    linarith
  have h4 : v / 2 ^ j ≤ 1 / 2 := by
    rw [div_le_iff₀ hj]
    rw [pow_succ] at h2
    linarith
  have h5 := mul_le_mul_of_nonneg_left h3 hp.le
  have h6 := mul_le_mul_of_nonneg_left h4 hp.le
  have h7 : Real.cos (2 * Real.pi * (v / 2 ^ j)) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  linarith

private lemma dir_tail {n : ℕ} {F : TorMom n → ℝ} (hF : Measurable F)
    (h01 : ∀ p, F p = 0 ∨ F p = 1) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ K : TorMom n, ∫ p, F p * (1 - F (p + K)) ≤ A * Real.sqrt (torMomNormSq K))
    (S : Finset (Fin n → ℤ)) (a : Fin n) {h : ℝ} (hh : 0 < h)
    (hS : ∀ y ∈ S, 1 / 4 ≤ |(y a : ℝ)| * h) :
    ∑ y ∈ S, ‖∫ p : TorMom n, UnitAddTorus.mFourier y p * ((F p : ℝ) : ℂ)‖ ^ 2 ≤
      8 * Real.pi * A * h := by
  have hp := Real.pi_pos
  have hcos : ∀ (y : Fin n → ℤ) (j : ℕ),
      Real.cos (2 * Real.pi * (|(y a : ℝ)| * h / 2 ^ j)) =
        Real.cos (2 * Real.pi * (y a : ℝ) * (h / 2 ^ j)) := by
    intro y j
    have hj : 0 ≤ h / 2 ^ j := by positivity
    rw [← Real.cos_abs (2 * Real.pi * (y a : ℝ) * (h / 2 ^ j)), abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_nonneg hj]
    congr 1
    ring
  have hex : ∀ y : Fin n → ℤ, ∃ j : ℕ, y ∈ S →
      1 ≤ 2 - 2 * Real.cos (2 * Real.pi * (y a : ℝ) * (h / 2 ^ j)) := by
    intro y
    by_cases hy : y ∈ S
    · obtain ⟨j, hj⟩ := dyadic (hS y hy)
      rw [hcos] at hj
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h' => absurd h' hy⟩
  choose j hj using hex
  have h1 : ∑ y ∈ S, ‖∫ p : TorMom n, UnitAddTorus.mFourier y p * ((F p : ℝ) : ℂ)‖ ^ 2 ≤
      ∑ y ∈ S, ∑ i ∈ Finset.range (S.sup j + 1),
        (2 - 2 * Real.cos (2 * Real.pi * (y a : ℝ) * (h / 2 ^ i))) *
          ‖∫ p : TorMom n, UnitAddTorus.mFourier y p * ((F p : ℝ) : ℂ)‖ ^ 2 := by
    refine Finset.sum_le_sum fun y hy => ?_
    have hmem : j y ∈ Finset.range (S.sup j + 1) :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hy))
    have h2 := Finset.single_le_sum
      (f := fun i => (2 - 2 * Real.cos (2 * Real.pi * (y a : ℝ) * (h / 2 ^ i))) *
        ‖∫ p : TorMom n, UnitAddTorus.mFourier y p * ((F p : ℝ) : ℂ)‖ ^ 2)
      (fun i _ => mul_nonneg
        (by linarith [Real.cos_le_one (2 * Real.pi * (y a : ℝ) * (h / 2 ^ i))])
        (sq_nonneg _)) hmem
    refine le_trans ?_ h2
    have h3 := mul_le_mul_of_nonneg_right (hj y hy)
      (sq_nonneg ‖∫ p : TorMom n, UnitAddTorus.mFourier y p * ((F p : ℝ) : ℂ)‖)
    rwa [one_mul] at h3
  rw [Finset.sum_comm] at h1
  refine h1.trans ?_
  have h2 : ∑ i ∈ Finset.range (S.sup j + 1), ∑ y ∈ S,
      (2 - 2 * Real.cos (2 * Real.pi * (y a : ℝ) * (h / 2 ^ i))) *
        ‖∫ p : TorMom n, UnitAddTorus.mFourier y p * ((F p : ℝ) : ℂ)‖ ^ 2 ≤
      ∑ i ∈ Finset.range (S.sup j + 1), 4 * Real.pi * A * h * (1 / (2 : ℝ)) ^ i := by
    refine Finset.sum_le_sum fun i _ => ?_
    refine (dir_shift hF h01 hA0 hA S a (by positivity : 0 ≤ h / 2 ^ i)).trans (le_of_eq ?_)
    rw [one_div, inv_pow, div_eq_mul_inv]
    ring
  refine h2.trans ?_
  rw [← Finset.mul_sum]
  have h3 := mul_le_mul_of_nonneg_left (sum_geometric_two_le (S.sup j + 1))
    (by positivity : 0 ≤ 4 * Real.pi * A * h)
  linarith

private lemma tail_sum {n : ℕ} (hn3 : n ≤ 3) {F : TorMom n → ℝ} (hF : Measurable F)
    (h01 : ∀ p, F p = 0 ∨ F p = 1) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ K : TorMom n, ∫ p, F p * (1 - F (p + K)) ≤ A * Real.sqrt (torMomNormSq K))
    {Q : ℝ} (hQ : 0 < Q) (S : Finset (Fin n → ℤ))
    (hS : ∀ y ∈ S, Q ^ 2 ≤ ∑ j : Fin n, ((y j : ℤ) : ℝ) ^ 2) :
    ∑ y ∈ S, ‖∫ p : TorMom n, UnitAddTorus.mFourier y p * ((F p : ℝ) : ℂ)‖ ^ 2 ≤
      12 * Real.pi * A / Q := by
  classical
  have hp := Real.pi_pos
  have h3 : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
  have hex : ∀ y ∈ S, ∃ a : Fin n, Q / 2 ≤ |(y a : ℝ)| := by
    intro y hy
    by_contra hcon
    push_neg at hcon
    have h1 : ∑ j : Fin n, ((y j : ℤ) : ℝ) ^ 2 ≤ ∑ _j : Fin n, Q ^ 2 / 4 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (hcon i).le 2
      rw [sq_abs] at h2
      linarith
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ Q ^ 2 / 4)
    have h5 := hS y hy
    have h6 : 0 < Q ^ 2 := by positivity
    linarith
  have h1 : ∑ y ∈ S, ‖∫ p : TorMom n, UnitAddTorus.mFourier y p * ((F p : ℝ) : ℂ)‖ ^ 2 ≤
      ∑ y ∈ S, ∑ a : Fin n, if Q / 2 ≤ |(y a : ℝ)| then
        ‖∫ p : TorMom n, UnitAddTorus.mFourier y p * ((F p : ℝ) : ℂ)‖ ^ 2 else 0 := by
    refine Finset.sum_le_sum fun y hy => ?_
    obtain ⟨a, ha⟩ := hex y hy
    have hnn : ∀ b : Fin n, (0 : ℝ) ≤ if Q / 2 ≤ |(y b : ℝ)| then
        ‖∫ p : TorMom n, UnitAddTorus.mFourier y p * ((F p : ℝ) : ℂ)‖ ^ 2 else 0 := by
      intro b
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    have h2 := Finset.single_le_sum
      (f := fun a : Fin n => if Q / 2 ≤ |(y a : ℝ)| then
        ‖∫ p : TorMom n, UnitAddTorus.mFourier y p * ((F p : ℝ) : ℂ)‖ ^ 2 else 0)
      (fun b _ => hnn b) (Finset.mem_univ a)
    refine le_trans (le_of_eq ?_) h2
    exact (if_pos ha).symm
  rw [Finset.sum_comm] at h1
  refine h1.trans ?_
  have h2 : ∑ a : Fin n, ∑ y ∈ S, (if Q / 2 ≤ |(y a : ℝ)| then
      ‖∫ p : TorMom n, UnitAddTorus.mFourier y p * ((F p : ℝ) : ℂ)‖ ^ 2 else 0) ≤
      ∑ _a : Fin n, 4 * Real.pi * A / Q := by
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.sum_filter]
    refine (dir_tail hF h01 hA0 hA (S.filter fun y => Q / 2 ≤ |(y a : ℝ)|) a
      (by positivity : 0 < 1 / (2 * Q)) ?_).trans (le_of_eq ?_)
    · intro y hy
      have h4 := mul_le_mul_of_nonneg_right (Finset.mem_filter.1 hy).2
        (by positivity : 0 ≤ 1 / (2 * Q))
      have h5 : Q / 2 * (1 / (2 * Q)) = 1 / 4 := by
        first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num; done) | (field_simp; norm_num; ring)
      linarith
    · first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num; done) | (field_simp; norm_num; ring)
  refine h2.trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 4 * Real.pi * A / Q)
  have h5 : 3 * (4 * Real.pi * A / Q) = 12 * Real.pi * A / Q := by ring
  linarith

/-! ### The tail of the kernel -/

private lemma scale_pow (d : Dim) {m R : ℝ} (hm : 0 < m) (hR : 0 < R) :
    R ^ d.toNat * (m * R ^ (-2 : ℤ)) ^ (d.toReal / 2) = m ^ (d.toReal / 2) := by
  have h1 : R ^ (-2 : ℤ) = (R ^ 2)⁻¹ := by
    rw [zpow_neg]
    first | (norm_cast; done) | (simp [zpow_ofNat]; done) | rfl
  have h2 : (R ^ 2) ^ (d.toReal / 2) = R ^ d.toNat := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le, ← Real.rpow_natCast R d.toNat, dim_real]
    congr 1
    push_cast
    ring
  rw [h1, Real.mul_rpow hm.le (by positivity), Real.inv_rpow (by positivity), h2]
  first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num; done) | (field_simp; norm_num; ring)

private lemma scale_sqrt {m R : ℝ} (hm : 0 < m) (hR : 0 < R) :
    Real.sqrt (m * R ^ (-2 : ℤ)) = Real.sqrt m / R := by
  have h1 : m * R ^ (-2 : ℤ) = m / R ^ 2 := by
    rw [zpow_neg, div_eq_mul_inv]
    first | (norm_cast; done) | (simp [zpow_ofNat]; done) | rfl
  rw [h1, Real.sqrt_div hm.le, Real.sqrt_sq hR.le]

private lemma fermi_kernel_tail_small_aux (d : Dim) (m ε : ℝ) (hm : 0 < m) (hε : 0 < ε) :
    ∃ ℓ'₀ : ℝ, 0 < ℓ'₀ ∧ ∀ ℓ' : ℝ, ℓ'₀ ≤ ℓ' →
      ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (R : ℝ) (s₀ : ℕ), R₀ ≤ R → 1 ≤ s₀ →
          η / 2 ≤ Real.sqrt (m * R ^ (-2 : ℤ)) * (2 ^ n₀ * s₀) →
          Real.sqrt (m * R ^ (-2 : ℤ)) * (2 ^ n₀ * s₀) ≤ η →
          R ^ d.toNat * ∑' y : Fin d.toNat → ℤ,
            (if (ℓ' * R / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2 then
              ‖∫ p : TorMom d.toNat, (UnitAddTorus.mFourier y p : ℂ) *
                ((fermiInd d n₀ s₀ (m * R ^ (-2 : ℤ)) p : ℝ) : ℂ)‖ ^ 2
            else 0) ≤ ε := by
  have hp := Real.pi_pos
  obtain ⟨C, hC0, HC⟩ := fermi_shell_shift_bound_aux d
  have hq : 0 < unitBallVol d / (2 * Real.pi) ^ d.toNat := by
    have hu := unit_pos d.toNat
    rw [vol_unit d] at hu
    positivity
  obtain ⟨q, hqe⟩ : ∃ q, q = unitBallVol d / (2 * Real.pi) ^ d.toNat := ⟨_, rfl⟩
  rw [← hqe] at hq
  have hme := Real.rpow_pos_of_pos hm (d.toReal / 2)
  have hsm := Real.sqrt_pos.2 hm
  have hℓpos : 0 < 96 * Real.pi * C * q * m ^ (d.toReal / 2) / (Real.sqrt m * ε) := by positivity
  refine ⟨96 * Real.pi * C * q * m ^ (d.toReal / 2) / (Real.sqrt m * ε), hℓpos, ?_⟩
  intro ℓ hℓ n₀ hn₀
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le hℓpos hℓ
  obtain ⟨η₁, hη₁, H1⟩ := HC n₀ hn₀
  obtain ⟨η₂, hη₂, H2⟩ := fermi_rho_and_negE_asymp_aux d n₀ hn₀ one_pos
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun η hη hηη => ?_⟩
  obtain ⟨μ₁, hμ₁, H1⟩ := H1 η hη (hηη.trans (min_le_left _ _))
  obtain ⟨μ₂, hμ₂, H2⟩ := H2 η hη (hηη.trans (min_le_right _ _))
  have hμm : 0 < min μ₁ μ₂ := lt_min hμ₁ hμ₂
  refine ⟨max 1 (m / min μ₁ μ₂), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro R s₀ hR hs h1 h2
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hμ : 0 < m * R ^ (-2 : ℤ) := by positivity
  have hμle : m * R ^ (-2 : ℤ) ≤ min μ₁ μ₂ := by
    have e : m * R ^ (-2 : ℤ) = m / R ^ 2 := by
      rw [zpow_neg, div_eq_mul_inv]
      first | (norm_cast; done) | (simp [zpow_ofNat]; done) | rfl
    rw [e, div_le_iff₀ (by positivity)]
    have a1 := (le_max_right _ _).trans hR
    rw [div_le_iff₀ hμm] at a1
    have a2 : R ≤ R ^ 2 := by
      have a3 := mul_le_mul_of_nonneg_right hR1 hR0.le
      have a4 : R ^ 2 = R * R := by ring
      linarith
    have a3 := mul_le_mul_of_nonneg_left a2 hμm.le
    linarith
  have hshift := H1 _ s₀ hμ (hμle.trans (min_le_left _ _)) hs h1 h2
  have hrho := (H2 _ s₀ hμ (hμle.trans (min_le_right _ _)) hs h1 h2).1
  have hpow := scale_pow d hm hR0
  have hsq := scale_sqrt hm hR0
  obtain ⟨μ, hμe⟩ : ∃ μ, μ = m * R ^ (-2 : ℤ) := ⟨_, rfl⟩
  rw [← hμe] at hμ hshift hrho hpow hsq ⊢
  obtain ⟨T, B, hT⟩ := exists_coord d hμ
  have hFm := ind_meas hT hμ n₀ s₀
  have hρ0 : 0 ≤ fermiRho d n₀ s₀ μ := by
    unfold fermiRho
    refine integral_nonneg fun p => ?_
    show 0 ≤ fermiInd d n₀ s₀ μ p
    rcases ind01 d n₀ s₀ μ p with h | h <;> rw [h] <;> norm_num
  have hρ : fermiRho d n₀ s₀ μ ≤ 2 * (q * μ ^ (d.toReal / 2)) := by
    have a1 := (abs_le.1 hrho).2
    unfold fermiDensity at a1
    rw [← hqe] at a1
    linarith
  have hsμ := Real.sqrt_pos.2 hμ
  have hA0 : 0 ≤ C * fermiRho d n₀ s₀ μ / Real.sqrt μ := by positivity
  have hA : ∀ K : TorMom d.toNat,
      ∫ p, fermiInd d n₀ s₀ μ p * (1 - fermiInd d n₀ s₀ μ (p + K)) ≤
        C * fermiRho d n₀ s₀ μ / Real.sqrt μ * Real.sqrt (torMomNormSq K) := by
    intro K
    refine (hshift K).trans ?_
    have a1 := mul_le_mul_of_nonneg_left
      (min_le_left (Real.sqrt (torMomNormSq K) / Real.sqrt μ) 1) (mul_nonneg hC0.le hρ0)
    refine a1.trans (le_of_eq ?_)
    ring
  have hQ : 0 < ℓ * R / 4 := by positivity
  have hd3 : d.toNat ≤ 3 := by
    rcases dim_cases d with h | h <;> omega
  have hsum : ∑' y : Fin d.toNat → ℤ,
      (if (ℓ * R / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2 then
        ‖∫ p : TorMom d.toNat, (UnitAddTorus.mFourier y p : ℂ) *
          ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)‖ ^ 2 else 0) ≤
      12 * Real.pi * (C * fermiRho d n₀ s₀ μ / Real.sqrt μ) / (ℓ * R / 4) := by
    refine Real.tsum_le_of_sum_le (fun y => ?_) fun S => ?_
    · show (0 : ℝ) ≤ if (ℓ * R / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2 then
        ‖∫ p : TorMom d.toNat, (UnitAddTorus.mFourier y p : ℂ) *
          ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)‖ ^ 2 else 0
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    · rw [← Finset.sum_filter]
      exact tail_sum hd3 hFm (ind01 d n₀ s₀ μ) hA0 hA hQ _
        fun y hy => (Finset.mem_filter.1 hy).2
  have hRn : 0 < R ^ d.toNat := by positivity
  refine (mul_le_mul_of_nonneg_left hsum hRn.le).trans ?_
  have e1 : R ^ d.toNat * (12 * Real.pi * (C * fermiRho d n₀ s₀ μ / Real.sqrt μ) /
      (ℓ * R / 4)) = 48 * Real.pi * C / (Real.sqrt m * ℓ) *
        (R ^ d.toNat * fermiRho d n₀ s₀ μ) := by
    rw [hsq]
    first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num; done) | (field_simp; norm_num; ring)
  have e2 : R ^ d.toNat * fermiRho d n₀ s₀ μ ≤ 2 * (q * m ^ (d.toReal / 2)) := by
    have a1 := mul_le_mul_of_nonneg_left hρ hRn.le
    have a2 : R ^ d.toNat * (2 * (q * μ ^ (d.toReal / 2))) =
        2 * (q * (R ^ d.toNat * μ ^ (d.toReal / 2))) := by ring
    rw [a2, hpow] at a1
    exact a1
  have e3 := mul_le_mul_of_nonneg_left e2
    (by positivity : 0 ≤ 48 * Real.pi * C / (Real.sqrt m * ℓ))
  rw [e1]
  refine e3.trans ?_
  rw [div_le_iff₀ (by positivity)] at hℓ
  have e4 : 48 * Real.pi * C / (Real.sqrt m * ℓ) * (2 * (q * m ^ (d.toReal / 2))) =
      96 * Real.pi * C * q * m ^ (d.toReal / 2) / (Real.sqrt m * ℓ) := by ring
  rw [e4, div_le_iff₀ (by positivity)]
  linarith

/-- **Fermi-shell measure bounds (Lemma 2.1(iv) / Hook 3):**
There exists `C > 0` (depending only on `d`, independent of `n₀`) such that for every `n₀ ≥ 1`,
all sufficiently small `η > 0`, and all sufficiently small `μ > 0` with
`2^{n₀} s₀ ∈ [½ η μ^{-1/2}, η μ^{-1/2}]`, for all `0 < τ ≤ 1`:
- `vol {0 ≤ w - μ < τ μ} ≤ C τ μ^{d/2}`,
- `vol {-τ μ < w - μ < 0} ≤ C τ μ^{d/2}`. -/
theorem fermi_shell_measure_bounds (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
          η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
          ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
            (∫ p : TorMom d.toNat,
              if 0 ≤ multiW d n₀ s₀ p - μ ∧ multiW d n₀ s₀ p - μ < τ * μ then (1 : ℝ) else 0) ≤
              C * τ * μ ^ (d.toReal / 2) ∧
            (∫ p : TorMom d.toNat,
              if 0 < μ - multiW d n₀ s₀ p ∧ μ - multiW d n₀ s₀ p < τ * μ then (1 : ℝ) else 0) ≤
              C * τ * μ ^ (d.toReal / 2) :=
  fermi_shell_measure_bounds_aux d

/-- **Fermi-shell shift bound (Lemma 2.2(b) / Hook 3):**
There exists `C > 0` (depending only on `d`, independent of `n₀`) such that for every `n₀ ≥ 1`,
all sufficiently small `η > 0`, and all sufficiently small `μ > 0`, for all `K ∈ TorMom d`:
`∫ F(p) (1 - F(p + K)) dp ≤ C ρ_F min(|K| / √μ, 1)`. -/
theorem fermi_shell_shift_bound (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
          η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
          ∀ K : TorMom d.toNat,
            ∫ p : TorMom d.toNat,
              fermiInd d n₀ s₀ μ p * (1 - fermiInd d n₀ s₀ μ (p + K)) ≤
              C * fermiRho d n₀ s₀ μ * min (Real.sqrt (torMomNormSq K) / Real.sqrt μ) 1 :=
  fermi_shell_shift_bound_aux d

/-- **Asymptotics of `ρ_F` and `∫ e_- dp` (Section 2):**
For every `n₀ ≥ 1` and `ε > 0`, for all sufficiently small `η > 0` and `μ > 0`,
`|ρ_F / ϱ(μ) - 1| ≤ ε` and `|(∫ e_- dp) / (L_{1,d} μ^{1+d/2}) - 1| ≤ ε`. -/
theorem fermi_rho_and_negE_asymp (d : Dim) (n₀ : ℕ) (hn : 1 ≤ n₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
        η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
        |fermiRho d n₀ s₀ μ - fermiDensity d μ| ≤ ε * fermiDensity d μ ∧
        |(∫ p : TorMom d.toNat, negPartE d n₀ s₀ μ p) - fermiL1 d * μ ^ (1 + d.toReal / 2)| ≤
          ε * (fermiL1 d * μ ^ (1 + d.toReal / 2)) :=
  fermi_rho_and_negE_asymp_aux d n₀ hn hε

/-- **Eq. (4.3) tail decay of the Fermi kernel (Section 4.2 / Hook 3):**
For every `ε > 0` and `m > 0`, there exists `ℓ'₀ > 0` such that for all `ℓ' ≥ ℓ'₀`,
for every `n₀ ≥ 1`, all sufficiently small `η`, and all sufficiently large `R` (with `μ = m R^{-2}`),
`R^d ∑'_{|y| ≥ ℓ' R / 4} |F(y)|^2 ≤ ε`. -/
theorem fermi_kernel_tail_small (d : Dim) (m ε : ℝ) (hm : 0 < m) (hε : 0 < ε) :
    ∃ ℓ'₀ : ℝ, 0 < ℓ'₀ ∧ ∀ ℓ' : ℝ, ℓ'₀ ≤ ℓ' →
      ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (R : ℝ) (s₀ : ℕ), R₀ ≤ R → 1 ≤ s₀ →
          let μ := m * R ^ (-2 : ℤ)
          η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
          R ^ d.toNat * ∑' y : Fin d.toNat → ℤ,
            (if (ℓ' * R / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2 then
              ‖∫ p : TorMom d.toNat, (UnitAddTorus.mFourier y p : ℂ) *
                ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)‖ ^ 2
            else 0) ≤ ε :=
  fermi_kernel_tail_small_aux d m ε hm hε

end HubbardFerro.Excess
