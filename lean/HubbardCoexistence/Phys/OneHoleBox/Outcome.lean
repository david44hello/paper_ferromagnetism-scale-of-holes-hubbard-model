-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.OneHoleBox.Cells
import Mathlib

/-! # Averaging the free-domain inequality over the outcomes of the measurement -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.OneHole

open scoped BigOperators

variable {d : ℕ}

lemma latEnergy_nonneg (v : (Fin d → ℤ) →₀ ℝ) : 0 ≤ latEnergy v :=
  tsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma latEnergy_smul (c : ℝ) (v : (Fin d → ℤ) →₀ ℝ) : latEnergy (c • v) = c ^ 2 * latEnergy v := by
  unfold latEnergy
  rw [← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finsupp.smul_apply, smul_eq_mul]
  ring

/-- The free-domain inequality for an unnormalized function, with the leakage as an error term. -/
lemma outcome_bound {S B : Finset (Fin d → ℤ)} {v : (Fin d → ℤ) →₀ ℝ} {R a K ε η : ℝ}
    (hv : v.support ⊆ S) (ha : 0 ≤ a) (hR : 0 < R) (hK : 0 ≤ K) (hε : 0 < ε) (hη : 0 ≤ η)
    (hfree : ∀ w : (Fin d → ℤ) →₀ ℝ, (∑ x ∈ w.support, w x ^ 2) = 1 →
      (∑ x ∈ w.support \ B, w x ^ 2) ≤ ε → K - η ≤ R ^ 2 * latEnergy w + a * B.card / R ^ d) :
    (K - η) * ∑ x ∈ S, v x ^ 2 ≤ R ^ 2 * latEnergy v + a * B.card / R ^ d * ∑ x ∈ S, v x ^ 2 +
      K / ε * ∑ x ∈ S \ B, v x ^ 2 := by
  classical
  set p := ∑ x ∈ S, v x ^ 2 with hp
  set q := ∑ x ∈ S \ B, v x ^ 2 with hq
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE := latEnergy_nonneg v
  have hE' : 0 ≤ R ^ 2 * latEnergy v := by positivity
  have hB' : 0 ≤ a * B.card / R ^ d := by positivity
  by_cases hbad : ε * p < q
  · have h1 : K * p ≤ K / ε * q := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]
      nlinarith
    nlinarith [mul_nonneg hB' hp0, mul_nonneg hη hp0]
  · have hgood : q ≤ ε * p := not_lt.mp hbad
    rcases hp0.eq_or_lt with h0 | hpos
    · rw [← h0]
      have : 0 ≤ K / ε * q := by positivity
      linarith
    · set c : ℝ := (Real.sqrt p)⁻¹ with hc
      have hc0 : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'
      have hcp : c ^ 2 * p = 1 := by
        rw [hc, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      have hsup : (c • v).support = v.support := Finsupp.support_smul_eq hc0
      have hsum : ∀ T : Finset (Fin d → ℤ), ∑ x ∈ T, (c • v) x ^ 2 = c ^ 2 * ∑ x ∈ T, v x ^ 2 := by
        intro T
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by simp [mul_pow]
      have hzero : ∀ x, x ∉ v.support → v x ^ 2 = 0 := fun x hx => by
        rw [Finsupp.notMem_support_iff.mp hx]
        ring
      have e1 : ∑ x ∈ v.support, v x ^ 2 = p := Finset.sum_subset hv fun x _ hx => hzero x hx
      have e2 : ∑ x ∈ v.support \ B, v x ^ 2 = q := by
        refine Finset.sum_subset (Finset.sdiff_subset_sdiff hv subset_rfl) fun x hx hx' => hzero x ?_
        intro h
        exact hx' (Finset.mem_sdiff.mpr ⟨h, (Finset.mem_sdiff.mp hx).2⟩)
      have h2 := hfree (c • v) (by rw [hsup, hsum, e1, hcp]) (by
        rw [hsup, hsum, e2]
        calc c ^ 2 * q ≤ c ^ 2 * (ε * p) := by gcongr
          _ = ε * (c ^ 2 * p) := by ring
          _ = ε := by rw [hcp, mul_one])
      rw [latEnergy_smul] at h2
      have h3 := mul_le_mul_of_nonneg_right h2 hpos.le
      have h4 : (R ^ 2 * (c ^ 2 * latEnergy v) + a * B.card / R ^ d) * p =
          R ^ 2 * latEnergy v * (c ^ 2 * p) + a * B.card / R ^ d * p := by ring
      rw [h4, hcp, mul_one] at h3
      have : 0 ≤ K / ε * q := by positivity
      linarith

/-- Sites whose cell has a reading at most `τ`. -/
def lowSites (d l m : ℕ) (r : (Fin d → Fin (m + 1)) → ℝ) (τ : ℝ) : Finset (Fin d → ℤ) :=
  (cube d m).filter fun x => r (cellOf l m x) ≤ τ

/-- Readings above the threshold are at most the density plus the overshoot. -/
lemma sum_reading_le (l m : ℕ) (r : (Fin d → Fin (m + 1)) → ℝ) {τ a : ℝ} (hτ : 0 ≤ τ) :
    ∑ x ∈ cube d m, r (cellOf l m x) ≤ (τ + a) * (cube d m).card - a * (lowSites d l m r τ).card +
      ∑ x ∈ cube d m, max 0 (r (cellOf l m x) - a) := by
  classical
  have h1 : ((lowSites d l m r τ).card : ℝ) =
      ∑ x ∈ cube d m, if r (cellOf l m x) ≤ τ then (1 : ℝ) else 0 := by
    rw [lowSites, Finset.sum_boole]
  have h2 : (τ + a) * ((cube d m).card : ℝ) = ∑ _x ∈ cube d m, (τ + a) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have h3 := le_max_left 0 (r (cellOf l m x) - a)
  have h4 := le_max_right 0 (r (cellOf l m x) - a)
  split_ifs with h
  · linarith
  · linarith

/-- The vacancy is rarely in a cell with a reading above `τ`. -/
lemma leak_le (l m : ℕ) (r : (Fin d → Fin (m + 1)) → ℝ) (hr : ∀ i, 0 ≤ r i) (v : (Fin d → ℤ) →₀ ℝ)
    {τ : ℝ} : τ * ∑ x ∈ cube d m \ lowSites d l m r τ, v x ^ 2 ≤
      ∑ x ∈ cube d m, v x ^ 2 * r (cellOf l m x) := by
  classical
  rw [Finset.mul_sum]
  calc ∑ x ∈ cube d m \ lowSites d l m r τ, τ * v x ^ 2
      ≤ ∑ x ∈ cube d m \ lowSites d l m r τ, v x ^ 2 * r (cellOf l m x) := by
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
        have h1 : ¬r (cellOf l m x) ≤ τ := fun h => hx2 (Finset.mem_filter.mpr ⟨hx1, h⟩)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (not_le.mp h1).le (sq_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x _ _ =>
        mul_nonneg (sq_nonneg _) (hr _)

/-- The mean exchange inside the cells, in terms of the mean number of low sites. -/
lemma mean_exchange_le {N : ℕ} (l m : ℕ) (p : Fin N → ℝ) (r : Fin N → (Fin d → Fin (m + 1)) → ℝ)
    (X : (Fin d → Fin (m + 1)) → ℝ) {τ a e₁ e₂ : ℝ} (hτ : 0 ≤ τ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1)
    (h : ∀ i, (cellSites d l m i).Nonempty → |(∑ ω, p ω * r ω i) - X i| ≤ e₁ ∧
      ∑ ω, p ω * max 0 (r ω i - a) ≤ e₂) :
    ∑ x ∈ cube d m, X (cellOf l m x) ≤ (a + τ + e₁ + e₂) * (cube d m).card -
      a * ∑ ω, p ω * (lowSites d l m (r ω) τ).card := by
  classical
  have hcell : ∀ x ∈ cube d m, (cellSites d l m (cellOf l m x)).Nonempty := fun x hx =>
    ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have h1 : ∑ x ∈ cube d m, X (cellOf l m x) ≤
      ∑ x ∈ cube d m, (∑ ω, p ω * r ω (cellOf l m x) + e₁) := by
    refine Finset.sum_le_sum fun x hx => ?_
    have := (abs_le.mp (h _ (hcell x hx)).1).1
    linarith
  have h2 : ∑ x ∈ cube d m, ∑ ω, p ω * max 0 (r ω (cellOf l m x) - a) ≤ (cube d m).card * e₂ := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (h _ (hcell x hx)).2
  have h3 : ∑ ω, p ω * ∑ x ∈ cube d m, r ω (cellOf l m x) ≤
      ∑ ω, p ω * ((τ + a) * (cube d m).card - a * (lowSites d l m (r ω) τ).card +
        ∑ x ∈ cube d m, max 0 (r ω (cellOf l m x) - a)) :=
    Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (sum_reading_le l m (r ω) hτ) (hp ω)
  have h4 : ∑ ω, p ω * ((τ + a) * (cube d m).card - a * (lowSites d l m (r ω) τ).card +
        ∑ x ∈ cube d m, max 0 (r ω (cellOf l m x) - a)) =
      (∑ ω, p ω) * ((τ + a) * (cube d m).card) - a * ∑ ω, p ω * (lowSites d l m (r ω) τ).card +
        ∑ x ∈ cube d m, ∑ ω, p ω * max 0 (r ω (cellOf l m x) - a) := by
    rw [Finset.sum_comm (s := cube d m), Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.mul_sum]
    ring
  have h5 : ∑ x ∈ cube d m, (∑ ω, p ω * r ω (cellOf l m x) + e₁) =
      ∑ ω, p ω * ∑ x ∈ cube d m, r ω (cellOf l m x) + (cube d m).card * e₁ := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
  rw [h4, hp1, one_mul] at h3
  rw [h5] at h1
  linarith

/-- Lengths for the cells and the reading: every error below is a multiple of `δ`. -/
lemma exists_scales (d : ℕ) (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → 1 / R ≤ δ ∧ ∃ l n : ℕ, 2 ≤ l ∧ 1 ≤ n ∧ (l : ℝ) ≤ δ * R ∧
      1 / (l : ℝ) ≤ δ ∧ 1 / (n : ℝ) ≤ δ ∧ R * (n / (l : ℝ) ^ d) ≤ δ := by
  refine ⟨8 / δ ^ 4, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  have h8 : 8 ≤ δ ^ 4 * R := by
    rw [div_le_iff₀ (by positivity)] at hR
    linarith
  have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
  have hδ3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ.le hδ1
  have hx : 8 ≤ δ ^ 2 * R := by
    have : δ ^ 4 * R ≤ δ ^ 2 * R := by nlinarith [mul_pos (pow_pos hδ 2) hR0]
    linarith
  have hy : 8 ≤ δ * R := by
    have : δ ^ 2 * R ≤ δ * R := by nlinarith [mul_pos hδ hR0]
    linarith
  set l : ℕ := ⌊δ * R⌋₊ with hl
  set n : ℕ := ⌈1 / δ⌉₊ with hn
  have hl1 : (l : ℝ) ≤ δ * R := Nat.floor_le (by positivity)
  have hl2 : δ * R < l + 1 := Nat.lt_floor_add_one _
  have hl3 : δ * R / 2 ≤ l := by linarith
  have hl4 : (4 : ℝ) ≤ l := by linarith
  have hlpos : (0 : ℝ) < l := by linarith
  have hn1 : 1 / δ ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hdinv : 1 ≤ 1 / δ := (one_le_div hδ).mpr hδ1
  have hnpos : (0 : ℝ) < n := by linarith
  refine ⟨?_, l, n, ?_, ?_, hl1, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hR0]
    linarith
  · have : (2 : ℝ) ≤ l := by linarith
    exact_mod_cast this
  · have : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  · rw [div_le_iff₀ hlpos]
    nlinarith
  · rw [div_le_iff₀ hnpos]
    rw [div_le_iff₀ hδ] at hn1
    linarith
  · have h1 : (l : ℝ) ^ 2 ≤ (l : ℝ) ^ d := pow_le_pow_right₀ (by linarith) hd
    have h2 : (n : ℝ) ≤ 2 / δ := by
      have : 2 / δ = 1 / δ + 1 / δ := by ring
      linarith
    have h3 : (δ * R / 2) ^ 2 ≤ (l : ℝ) ^ 2 := by gcongr
    calc R * (n / (l : ℝ) ^ d) ≤ R * ((2 / δ) / (δ * R / 2) ^ 2) := by
          gcongr
          exact h3.trans h1
      _ = 8 / (δ ^ 3 * R) := by
          field_simp
          ring
      _ ≤ δ := by
          rw [div_le_iff₀ (by positivity)]
          linarith [show δ * (δ ^ 3 * R) = δ ^ 4 * R by ring]

end HubbardCoexistence.Phys.OneHole
