-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Measurement.Lattice
public import HubbardCoexistence.Phys.Measurement.Near
public import HubbardCoexistence.Phys.Measurement.Cells
import Mathlib

/-! # The measurement of the cell exchange densities on a cube -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Measurement

open scoped BigOperators InnerProductSpace

variable {d l m : ℕ}

/-- Nearest-neighbour graph of the cube. -/
abbrev cubeG (d m : ℕ) : SimpleGraph (Cube d m) := regionGraph (latBox (0 : Fin d → ℤ) fun _ => m)

/-- Weights of the exchange density in the cell `i`, divided by `d`. -/
def cellWt (d l m : ℕ) (i : Fin d → Fin (m + 1)) (u v : Cube d m) : ℝ :=
  if (cubeG d m).Adj u v ∧ cellOf l m u.1 = i ∧ cellOf l m v.1 = i then
    1 / (2 * d * (cellSites d l m i).card) else 0

/-- The exchange density in the cell `i`, divided by `d`. -/
def cellOp (d l m : ℕ) (i : Fin d → Fin (m + 1)) : Amp (Cube d m) →L[ℂ] Amp (Cube d m) :=
  exOp (cellWt d l m i)

lemma cellWt_nonneg (i : Fin d → Fin (m + 1)) (u v : Cube d m) : 0 ≤ cellWt d l m i u v := by
  unfold cellWt; split_ifs <;> positivity

lemma mem_cellSites (x : Cube d m) : x.1 ∈ cellSites d l m (cellOf l m x.1) :=
  Finset.mem_filter.mpr ⟨x.2, rfl⟩

lemma cellWt_le (hd : 1 ≤ d) (hl : 1 ≤ l) (hlm : l ≤ m) (i : Fin d → Fin (m + 1)) (u v : Cube d m) :
    cellWt d l m i u v ≤ 1 / (2 * d * (l : ℝ) ^ d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  unfold cellWt
  split_ifs with h
  · have hc : (l : ℝ) ^ d ≤ (cellSites d l m i).card := by
      exact_mod_cast cellSites_card hl hlm ⟨u.1, h.2.1 ▸ mem_cellSites u⟩
    gcongr
  · positivity

lemma card_cell (i : Fin d → Fin (m + 1)) :
    ∑ u : Cube d m, (if cellOf l m u.1 = i then (1 : ℝ) else 0) = (cellSites d l m i).card := by
  rw [Finset.sum_coe_sort (latBox (0 : Fin d → ℤ) fun _ => m) fun x =>
    if cellOf l m x = i then (1 : ℝ) else 0]
  unfold cellSites
  rw [Finset.card_filter]; push_cast; rfl

lemma sum_cellWt_le (i : Fin d → Fin (m + 1)) : ∑ u, ∑ v, cellWt d l m i u v ≤ 1 := by
  set c : ℝ := ((cellSites d l m i).card : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  calc ∑ u, ∑ v, cellWt d l m i u v
      ≤ ∑ u, ∑ v, (if cellOf l m u.1 = i then (1 : ℝ) else 0) *
          ((if (cubeG d m).Adj u v then (1 : ℝ) else 0) * (1 / (2 * d * c))) := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        unfold cellWt
        rw [← hc]
        have : 0 ≤ 1 / (2 * d * c) := by positivity
        by_cases h1 : (cubeG d m).Adj u v <;> by_cases h2 : cellOf l m u.1 = i <;>
          by_cases h3 : cellOf l m v.1 = i <;> simp only [h1, h2, h3, and_true, true_and, and_self,
            and_false, false_and, ite_true, ite_false, one_mul, zero_mul, le_refl] <;> exact this
    _ = ∑ u : Cube d m, (if cellOf l m u.1 = i then (1 : ℝ) else 0) *
          (dg (cubeG d m) u * (1 / (2 * d * c))) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_mul, ← dg_eq]
    _ ≤ ∑ u : Cube d m, (if cellOf l m u.1 = i then (1 : ℝ) else 0) *
          (2 * d * (1 / (2 * d * c))) := by
        refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num)
        exact mul_le_mul_of_nonneg_right (dg_le u) (by positivity)
    _ = (2 * d * c) / (2 * d * c) := by
        rw [← Finset.sum_mul, card_cell, ← hc]; ring
    _ ≤ 1 := div_self_le_one _

lemma cellOp_comm (i j : Fin d → Fin (m + 1)) : Commute (cellOp d l m i) (cellOp d l m j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  refine exOp_comm_exOp fun x y u v h1 h2 => ?_
  have a : cellOf l m x.1 = i ∧ cellOf l m y.1 = i := by
    by_contra h; exact h1 (ite_eq_right fun e => h e.2)
  have b : cellOf l m u.1 = j ∧ cellOf l m v.1 = j := by
    by_contra h; exact h2 (ite_eq_right fun e => h e.2)
  have key : ∀ p q : Cube d m, cellOf l m p.1 = j → cellOf l m q.1 = i → p ≠ q := by
    rintro p q hp hq rfl; exact hij (hq.symm.trans hp)
  exact ⟨key _ _ b.1 a.1, key _ _ b.1 a.2, key _ _ b.2 a.1, key _ _ b.2 a.2⟩

lemma nsq_coe (φ : Amp (Cube d m)) : nsq (fun η => φ η) = ‖φ‖ ^ 2 := (norm_sq_eq φ).symm

lemma cellOp_nonneg (i : Fin d → Fin (m + 1)) (φ : Amp (Cube d m)) :
    0 ≤ (⟪φ, cellOp d l m i φ⟫_ℂ).re := by
  unfold cellOp
  rw [re_inner_exOp]
  exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (cellWt_nonneg i u v) (Crossover.sngl_nonneg _ _ _)

lemma cellOp_le_one (i : Fin d → Fin (m + 1)) (φ : Amp (Cube d m)) :
    (⟪φ, cellOp d l m i φ⟫_ℂ).re ≤ ‖φ‖ ^ 2 := by
  unfold cellOp
  rw [re_inner_exOp]
  calc _ ≤ ∑ u, ∑ v, cellWt d l m i u v * ‖φ‖ ^ 2 := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (cellWt_nonneg i u v)
        rw [← nsq_coe]; exact Crossover.sngl_le_nsq _ _ _
    _ = (∑ u, ∑ v, cellWt d l m i u v) * ‖φ‖ ^ 2 := by simp_rw [Finset.sum_mul]
    _ ≤ 1 * ‖φ‖ ^ 2 := mul_le_mul_of_nonneg_right (sum_cellWt_le i) (by positivity)
    _ = _ := one_mul _

/-- The expectation of the cell operator in terms of singlet expectations. -/
lemma cellOp_expect (hd : 1 ≤ d) (i : Fin d → Fin (m + 1)) (φ : Amp (Cube d m)) :
    d * (⟪φ, cellOp d l m i φ⟫_ℂ).re =
      (1 / 2 * ∑ u, ∑ v, if (cubeG d m).Adj u v ∧ cellOf l m u.1 = i ∧ cellOf l m v.1 = i then
        Crossover.sngl u v (fun η => φ η) else 0) / (cellSites d l m i).card := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  unfold cellOp
  rw [re_inner_exOp, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold cellWt
  split_ifs
  · by_cases h0 : ((cellSites d l m i).card : ℝ) = 0
    · rw [h0]; simp
    · field_simp
  · simp

lemma qf_singletMat_cplx (u v : Cube d m) (ψ : TJConf (Cube d m) → ℝ) :
    qf (singletMat u v) ψ = Crossover.sngl u v fun η => cplx ψ η := by
  rw [Crossover.qf_singletMat]
  unfold Crossover.sngl
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [cplx_apply, ← Complex.ofReal_sub, Complex.norm_real]

lemma cellExchange_eq (hd : 1 ≤ d) (i : Fin d → Fin (m + 1)) (ψ : TJConf (Cube d m) → ℝ) :
    cellExchange d l m i ψ = d * (⟪cplx ψ, cellOp d l m i (cplx ψ)⟫_ℂ).re := by
  rw [cellOp_expect hd]
  unfold cellExchange
  simp only [qf_singletMat_cplx]

/-- Transport along one bond changes the generator by at most `8 N / l ^ d`. -/
lemma gen_transport_le (hd : 1 ≤ d) (hl : 1 ≤ l) (hlm : l ≤ m) {N : ℕ} [NeZero N]
    (a : (Fin d → Fin (m + 1)) → ZMod N) (x y : Cube d m) :
    ‖sw x y * gen (cellOp d l m) a * sw x y - gen (cellOp d l m) a‖ ≤ 8 * N / (l : ℝ) ^ d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hg : gen (cellOp d l m) a = exOp fun u v => ∑ i, ((a i).val : ℝ) * cellWt d l m i u v :=
    gen_exOp _ a
  have hone : ∀ u v : Cube d m, ∑ i, ((a i).val : ℝ) * cellWt d l m i u v =
      ((a (cellOf l m u.1)).val : ℝ) * cellWt d l m (cellOf l m u.1) u v := by
    intro u v
    refine Finset.sum_eq_single _ (fun i _ hi => ?_) (by simp)
    have : cellWt d l m i u v = 0 := ite_eq_right fun h => hi h.2.1.symm
    rw [this, mul_zero]
  rw [hg]
  have key := norm_transport_le (cubeG d m) (Δ := 2 * d) region_degLe
    (w := fun u v => ∑ i, ((a i).val : ℝ) * cellWt d l m i u v)
    (W := N * (1 / (2 * d * (l : ℝ) ^ d))) (by positivity)
    (fun u v => Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (cellWt_nonneg i u v))
    (fun u v => by
      rw [hone]
      refine mul_le_mul ?_ (cellWt_le hd hl hlm _ u v) (cellWt_nonneg _ u v) (by positivity)
      exact_mod_cast (ZMod.val_lt _).le)
    (fun u v h => by
      rw [hone]
      have : cellWt d l m (cellOf l m u.1) u v = 0 := ite_eq_right fun e => h e.1
      rw [this, mul_zero]) x y
  refine key.trans (le_of_eq ?_)
  push_cast
  field_simp

/-- Singlet expectations conditioned on the vacancy. -/
lemma sngl_vac (x u v : Cube d m) (ψ : TJConf (Cube d m) → ℝ) :
    Crossover.sngl u v (fun η => vac x (cplx ψ) η) = singletIn u v (fun η => η x = none) ψ := by
  unfold Crossover.sngl singletIn
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases h : η u ≠ none ∧ η v ≠ none
  · rw [ite_eq_left h]
    simp only [vac_apply, sw_none_iff h x, cplx_apply]
    by_cases hx : η x = none
    · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left ⟨hx, h⟩, ← Complex.ofReal_sub, Complex.norm_real]
    · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right fun e => hx e.1]; simp
  · rw [ite_eq_right h, ite_eq_right fun e => h e.2]

/-- The vacancy sits in cells with little exchange. -/
lemma sum_vac_cellOp_le {C : ℝ} (hd : 1 ≤ d) (hl : 1 ≤ l) (hlm : l ≤ m)
    {s : SignRule (Cube d m)} {ψ : TJConf (Cube d m) → ℝ} {k : ℝ}
    (hC : ∑ x : Cube d m, ∑ u : Cube d m, ∑ v : Cube d m,
      (if (cubeG d m).Adj u v ∧ (∀ j, |u.1 j - x.1 j| ≤ (2 * l : ℕ)) ∧
          (∀ j, |v.1 j - x.1 j| ≤ (2 * l : ℕ)) then
        singletIn u v (fun η => η x = none) ψ else 0) ≤ C * ((2 * l : ℕ) : ℝ) ^ (d + 2) * k) :
    ∑ x : Cube d m, d * (⟪vac x (cplx ψ), cellOp d l m (cellOf l m x.1) (vac x (cplx ψ))⟫_ℂ).re ≤
      C * 2 ^ (d + 1) * (l : ℝ) ^ 2 * k := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hsn : ∀ (x u v : Cube d m), 0 ≤ singletIn u v (fun η => η x = none) ψ := fun x u v =>
    Finset.sum_nonneg fun η _ => by split_ifs <;> positivity
  have hx : ∀ x : Cube d m,
      d * (⟪vac x (cplx ψ), cellOp d l m (cellOf l m x.1) (vac x (cplx ψ))⟫_ℂ).re ≤
      1 / (2 * (l : ℝ) ^ d) * ∑ u : Cube d m, ∑ v : Cube d m,
        (if (cubeG d m).Adj u v ∧ (∀ j, |u.1 j - x.1 j| ≤ (2 * l : ℕ)) ∧
          (∀ j, |v.1 j - x.1 j| ≤ (2 * l : ℕ)) then
        singletIn u v (fun η => η x = none) ψ else 0) := by
    intro x
    rw [cellOp_expect hd]
    have hc : (l : ℝ) ^ d ≤ (cellSites d l m (cellOf l m x.1)).card := by
      exact_mod_cast cellSites_card hl hlm ⟨x.1, mem_cellSites x⟩
    have hle : (∑ u, ∑ v, if (cubeG d m).Adj u v ∧ cellOf l m u.1 = cellOf l m x.1 ∧
          cellOf l m v.1 = cellOf l m x.1 then
          Crossover.sngl u v (fun η => vac x (cplx ψ) η) else 0) ≤
        ∑ u : Cube d m, ∑ v : Cube d m,
        (if (cubeG d m).Adj u v ∧ (∀ j, |u.1 j - x.1 j| ≤ (2 * l : ℕ)) ∧
          (∀ j, |v.1 j - x.1 j| ≤ (2 * l : ℕ)) then
        singletIn u v (fun η => η x = none) ψ else 0) := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      rw [sngl_vac]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd ⟨h1.1, cell_close hl hlm x.2 u.2 h1.2.1, cell_close hl hlm x.2 v.2 h1.2.2⟩ h2
      · exact hsn x u v
      · exact le_rfl
    have h0 : 0 ≤ ∑ u : Cube d m, ∑ v : Cube d m,
        (if (cubeG d m).Adj u v ∧ (∀ j, |u.1 j - x.1 j| ≤ (2 * l : ℕ)) ∧
          (∀ j, |v.1 j - x.1 j| ≤ (2 * l : ℕ)) then
        singletIn u v (fun η => η x = none) ψ else 0) :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
        split_ifs
        · exact hsn x u v
        · exact le_rfl
    calc _ ≤ (1 / 2 * _) / ((cellSites d l m (cellOf l m x.1)).card : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) (by positivity)
      _ ≤ (1 / 2 * _) / (l : ℝ) ^ d :=
          div_le_div_of_nonneg_left (mul_nonneg (by norm_num) h0) (by positivity) hc
      _ = _ := by field_simp
  refine (Finset.sum_le_sum fun x _ => hx x).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hC (by positivity)).trans (le_of_eq ?_)
  push_cast
  rw [mul_pow, pow_add (l : ℝ), pow_succ (2 : ℝ) (d + 1)]
  field_simp

/-- The measurement with outcomes in a finite type. -/
theorem measure_core (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (l m n : ℕ) (s : SignRule (Cube d m)) (ψ : TJConf (Cube d m) → ℝ) (k : ℝ),
      1 ≤ l → l ≤ m → 1 ≤ n → SuppOn (fun η => (holes η).card = 1) ψ → nsq ψ = 1 →
      k = qf (tjHopMat s (cubeG d m)) ψ + 2 * d →
      ∃ (N : ℕ) (u : Fin N → Cube d m → ℝ) (r : Fin N → (Fin d → Fin (m + 1)) → ℝ),
        (∀ ω x, 0 ≤ u ω x) ∧ (∀ ω i, 0 ≤ r ω i) ∧ (∑ ω, ∑ x, u ω x ^ 2) = 1 ∧
        (∑ ω, latEnergy (liftS _ (u ω))) ≤ (Real.sqrt k + C * n / (l : ℝ) ^ d) ^ 2 ∧
        (∑ ω, ∑ x, u ω x ^ 2 * r ω (cellOf l m x.1)) ≤ C * (l : ℝ) ^ 2 * k + C / n ∧
        ∀ i, (cellSites d l m i).Nonempty →
          |(∑ ω, (∑ x, u ω x ^ 2) * r ω i) - cellExchange d l m i ψ| ≤ C / n ∧
          (∑ ω, (∑ x, u ω x ^ 2) * max 0 (r ω i - exchangeDensity d)) ≤ C / n + C / l := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  obtain ⟨C₁, hC₁, hnear⟩ := near_bound d hd
  obtain ⟨C₂, hC₂, hcell⟩ := cell_exchange_le d hd1
  refine ⟨16 * d + C₁ * 2 ^ (d + 1) + C₂, by positivity, fun l m n s ψ k hl hlm hn hψ h1 hk => ?_⟩
  set C : ℝ := 16 * d + C₁ * 2 ^ (d + 1) + C₂ with hC
  have hp : 0 ≤ C₁ * 2 ^ (d + 1) := by positivity
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 2 ≤ n + 1 := by omega
  set A := cellOp d l m with hA
  set Ψ := cplx ψ with hΨ
  have hsa : ∀ i, IsSelfAdjoint (A i) := fun i => exOp_selfAdjoint _
  have hcm : ∀ i j, Commute (A i) (A j) := cellOp_comm
  have hvA : ∀ (x : Cube d m) i, Commute (vac x) (A i) := fun x i => vac_comm_exOp x _
  have hnorm : ‖Ψ‖ ^ 2 = 1 := by rw [hΨ, norm_cplx, h1]
  have hnorm1 : ‖Ψ‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg Ψ), hnorm, Real.sqrt_one]
  have hone : OneHole Ψ := fun η hη => by rw [hΨ, cplx_apply, hψ η hη, Complex.ofReal_zero]
  have hcost : cost (cubeG d m) (2 * d) Ψ = k := by
    rw [hΨ, cost_cplx _ s _ hψ, h1, mul_one, hk]
  have hk0 : 0 ≤ k := hcost ▸ cost_nonneg (fun x => dg_le x) Ψ
  -- a measured state still has one vacancy
  have honeM : ∀ ω : (Fin d → Fin (m + 1)) → ZMod (n + 1), OneHole (meas A ω Ψ) := by
    intro ω
    rw [oneHole_iff, commute_meas (fun i => Commute.sum_left _ _ _ fun x _ => hvA x i),
      (oneHole_iff Ψ).mp hone]
  have hmass : ∀ ω : (Fin d → Fin (m + 1)) → ZMod (n + 1),
      ∑ x, ‖vac x (meas A ω Ψ)‖ ^ 2 = ‖meas A ω Ψ‖ ^ 2 := fun ω => sum_vac_sq (honeM ω)
  have h13 : 13 / ((n + 1 : ℕ) : ℝ) ≤ 13 / n := by
    push_cast
    exact div_le_div_of_nonneg_left (by norm_num) hn0 (by linarith)
  -- outcomes are numbered
  let ε := (Fintype.equivFin ((Fin d → Fin (m + 1)) → ZMod (n + 1))).symm
  have hre : ∀ F : ((Fin d → Fin (m + 1)) → ZMod (n + 1)) → ℝ, ∑ ω, F (ε ω) = ∑ ω, F ω :=
    fun F => ε.sum_comp F
  refine ⟨_, fun ω x => ‖vac x (meas A (ε ω) Ψ)‖, fun ω i => d * readAngle (ε ω i),
    fun ω x => norm_nonneg _, fun ω i => mul_nonneg hd0.le (readAngle_nonneg _), ?_, ?_, ?_, ?_⟩
  · simp_rw [hmass]
    rw [hre fun ω => ‖meas A ω Ψ‖ ^ 2, sum_norm_meas hN hsa, hnorm]
  · rw [hre fun ω => latEnergy (liftS _ fun x => ‖vac x (meas A ω Ψ)‖)]
    refine (Finset.sum_le_sum fun ω _ => latEnergy_le_cost _).trans ?_
    have key := sum_cost_meas (N := n + 1) hN (G := cubeG d m) (D := 2 * d) (fun x => dg_le x)
      (cellWt d l m) (δ := 8 * ((n + 1 : ℕ) : ℝ) / (l : ℝ) ^ d) (by positivity)
      (fun a x y => gen_transport_le hd1 hl hlm a x y) hone
    refine key.trans ?_
    rw [hcost, hnorm1, mul_one]
    refine pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ?_) 2
    have e : (2 * d / 2 : ℝ) = d := by ring
    have hsq : Real.sqrt d ≤ d := by
      rw [Real.sqrt_le_left hd0.le]
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      nlinarith
    rw [e]
    calc 8 * ((n + 1 : ℕ) : ℝ) / (l : ℝ) ^ d * Real.sqrt d ≤ 8 * (2 * n) / (l : ℝ) ^ d * d := by
          gcongr
          push_cast; linarith
      _ = 16 * d * n / (l : ℝ) ^ d := by ring
      _ ≤ C * n / (l : ℝ) ^ d := by gcongr; linarith
  · have e1 : ∑ ω, ∑ x : Cube d m, ‖vac x (meas A (ε ω) Ψ)‖ ^ 2 * (d * readAngle (ε ω (cellOf l m x.1))) =
        ∑ x : Cube d m, d * ∑ ω : (Fin d → Fin (m + 1)) → ZMod (n + 1),
          readAngle (ω (cellOf l m x.1)) * ‖meas A ω (vac x Ψ)‖ ^ 2 := by
      rw [hre fun ω => ∑ x : Cube d m, ‖vac x (meas A ω Ψ)‖ ^ 2 * (d * readAngle (ω (cellOf l m x.1))),
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [commute_meas (hvA x)]; ring
    rw [e1]
    have e2 : ∀ x : Cube d m, d * ∑ ω : (Fin d → Fin (m + 1)) → ZMod (n + 1),
          readAngle (ω (cellOf l m x.1)) * ‖meas A ω (vac x Ψ)‖ ^ 2 ≤
        d * (⟪vac x Ψ, A (cellOf l m x.1) (vac x Ψ)⟫_ℂ).re + 13 * d / n * ‖vac x Ψ‖ ^ 2 := by
      intro x
      have := (abs_le.mp (reading_mean (N := n + 1) hN hsa hcm (cellOf l m x.1)
        (cellOp_nonneg _) (cellOp_le_one _) (vac x Ψ))).2
      have h2 := mul_le_mul_of_nonneg_right h13 (sq_nonneg ‖vac x Ψ‖)
      have h3 := mul_le_mul_of_nonneg_left (this.trans h2) hd0.le
      have h4 : (d : ℝ) * (13 / n * ‖vac x Ψ‖ ^ 2) = 13 * d / n * ‖vac x Ψ‖ ^ 2 := by ring
      rw [h4] at h3
      linarith
    refine (Finset.sum_le_sum fun x _ => e2 x).trans ?_
    have e3 : ∑ x : Cube d m, (13 * d / n : ℝ) * ‖vac x Ψ‖ ^ 2 = (13 * d / n : ℝ) := by
      rw [← Finset.mul_sum, sum_vac_sq hone, hnorm, mul_one]
    rw [Finset.sum_add_distrib, e3]
    have h5 := sum_vac_cellOp_le (C := C₁) (k := k) (s := s) hd1 hl hlm (by
      have := hnear m (2 * l) s ψ (by omega) hψ
      rw [h1, mul_one, ← hk] at this
      convert this using 6)
    refine add_le_add (h5.trans ?_) ?_
    · gcongr; linarith
    · gcongr; linarith
  · intro i hi
    have hmr : ∀ F : ℝ → ℝ, ∑ ω, (∑ x : Cube d m, ‖vac x (meas A (ε ω) Ψ)‖ ^ 2) * F (readAngle (ε ω i)) =
        ∑ ω : (Fin d → Fin (m + 1)) → ZMod (n + 1), F (readAngle (ω i)) * ‖meas A ω Ψ‖ ^ 2 := by
      intro F
      rw [hre fun ω => (∑ x : Cube d m, ‖vac x (meas A ω Ψ)‖ ^ 2) * F (readAngle (ω i))]
      exact Finset.sum_congr rfl fun ω _ => by rw [hmass]; ring
    have h13' : 13 / ((n + 1 : ℕ) : ℝ) * ‖Ψ‖ ^ 2 ≤ 13 / n := by rwa [hnorm, mul_one]
    have hfin : 13 * d / n ≤ C / n := by gcongr; linarith
    constructor
    · rw [hmr fun p => d * p, cellExchange_eq hd1]
      have := reading_mean (N := n + 1) hN hsa hcm i (cellOp_nonneg _) (cellOp_le_one _) Ψ
      have e3 : ∑ ω : (Fin d → Fin (m + 1)) → ZMod (n + 1), d * readAngle (ω i) * ‖meas A ω Ψ‖ ^ 2 -
          d * (⟪Ψ, A i Ψ⟫_ℂ).re = d * (∑ ω : (Fin d → Fin (m + 1)) → ZMod (n + 1),
            readAngle (ω i) * ‖meas A ω Ψ‖ ^ 2 - (⟪Ψ, A i Ψ⟫_ℂ).re) := by
        rw [mul_sub, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun ω _ => by ring
      rw [e3, abs_mul, abs_of_pos hd0]
      refine le_trans (mul_le_mul_of_nonneg_left (this.trans h13') hd0.le) (le_trans (le_of_eq ?_) hfin)
      ring
    · rw [hmr fun p => max 0 (d * p - exchangeDensity d)]
      have hcard : (0 : ℝ) < (cellSites d l m i).card := by exact_mod_cast Finset.card_pos.mpr hi
      have hub : ∀ φ : Amp (Cube d m), (⟪φ, A i φ⟫_ℂ).re ≤
          (exchangeDensity d / d + C₂ / (l * d)) * ‖φ‖ ^ 2 := by
        intro φ
        have h2 := hcell l m i (fun η => φ η) hl hlm hi
        rw [nsq_coe] at h2
        have h3 := cellOp_expect (l := l) hd1 i φ
        have h4 : d * (⟪φ, A i φ⟫_ℂ).re ≤ (exchangeDensity d + C₂ / l) * ‖φ‖ ^ 2 := by
          rw [hA, h3, div_le_iff₀ hcard]
          refine h2.trans (le_of_eq (by ring))
        have h5 : (exchangeDensity d / d + C₂ / (l * d)) * ‖φ‖ ^ 2 =
            (exchangeDensity d + C₂ / l) * ‖φ‖ ^ 2 / d := by field_simp
        rw [h5, le_div_iff₀ hd0]
        linarith
      have key := reading_overshoot (N := n + 1) hN hsa hcm i (cellOp_nonneg _) (cellOp_le_one _)
        (by positivity) hub Ψ
      have e4 : ∑ ω : (Fin d → Fin (m + 1)) → ZMod (n + 1),
          max 0 (d * readAngle (ω i) - exchangeDensity d) * ‖meas A ω Ψ‖ ^ 2 =
          d * ∑ ω : (Fin d → Fin (m + 1)) → ZMod (n + 1),
            max 0 (readAngle (ω i) - exchangeDensity d / d) * ‖meas A ω Ψ‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← mul_assoc, mul_max_of_nonneg _ _ hd0.le, mul_zero, mul_sub, mul_div_cancel₀ _ hd0.ne']
      rw [e4]
      refine (mul_le_mul_of_nonneg_left key hd0.le).trans ?_
      rw [hnorm, mul_one, mul_add]
      have e5 : (d : ℝ) * (C₂ / (l * d)) = C₂ / l := by field_simp
      have e6 : (d : ℝ) * (13 / ((n + 1 : ℕ) : ℝ)) ≤ 13 * d / n := by
        refine (mul_le_mul_of_nonneg_left h13 hd0.le).trans (le_of_eq (by ring))
      have e7 : C₂ / l ≤ C / l := by gcongr; linarith
      rw [e5]
      linarith

end HubbardCoexistence.Phys.Measurement
