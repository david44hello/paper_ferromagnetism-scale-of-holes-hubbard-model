-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.DropletState.Shell
public import HubbardCoexistence.Phys.DropletState.Divide
public import HubbardCoexistence.Phys.DropletState.Offsets
import Mathlib

/-! # Nested balls, the central cube and the change of amplitudes -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Droplet

open scoped BigOperators Topology
open MeasureTheory Filter Modes Plaquette

variable {d : ℕ}

/-- A small central cube for two nested balls. -/
lemma exists_beta {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h1 : r₁ < r₂) (d : ℕ) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ r₁ ^ 2 + 2 * β * d * r₁ + d * β ^ 2 ≤ r₂ ^ 2 ∧ d * β ^ 2 < r₁ ^ 2 := by
  have hlim : Tendsto (fun β : ℝ => r₁ ^ 2 + 2 * β * d * r₁ + d * β ^ 2) (𝓝[>] 0) (𝓝 (r₁ ^ 2)) := by
    have : Continuous fun β : ℝ => r₁ ^ 2 + 2 * β * d * r₁ + d * β ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim' : Tendsto (fun β : ℝ => d * β ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun β : ℝ => d * β ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have e1 := hlim.eventually_lt_const (show r₁ ^ 2 < r₂ ^ 2 by gcongr)
  have e2 := hlim'.eventually_lt_const (show 0 < r₁ ^ 2 by positivity)
  have e3 : ∀ᶠ β : ℝ in 𝓝[>] 0, 0 < β := self_mem_nhdsWithin
  have e4 : ∀ᶠ β : ℝ in 𝓝[>] 0, β < 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const one_pos
  obtain ⟨β, h1, h2, h3, h4⟩ := (e1.and (e2.and (e3.and e4))).exists
  exact ⟨β, h3, h4.le, h1.le, h2⟩

/-- Sizes of the central cube and of the frame at scale `R`. -/
structure Sizes (r β R : ℝ) (b K : ℕ) : Prop where
  b_le : (b : ℝ) + 3 ≤ β * R
  le_b : β * R ≤ 2 * b + 1
  one_b : 1 ≤ b
  le_K : (r + 1) * R ≤ K
  K_le : 2 * ((2 * K : ℕ) : ℝ) + 1 ≤ (4 * r + 9) * R

lemma exists_sizes {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) :
    ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ ∃ b K : ℕ, Sizes r β R b K := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (8 / β)] with R h1 h2
  rw [div_le_iff₀ hβ, mul_comm] at h2
  have h3 : ⌊β * R⌋₊ ≤ β * R := Nat.floor_le (by linarith)
  have h4 := Nat.lt_floor_add_one (β * R)
  have h5 : 8 ≤ ⌊β * R⌋₊ := Nat.le_floor (by exact_mod_cast h2)
  obtain ⟨b, hb⟩ : ∃ b, ⌊β * R⌋₊ = b + 3 := ⟨⌊β * R⌋₊ - 3, by omega⟩
  have hb5 : 5 ≤ b := by omega
  have hb5' : (5 : ℝ) ≤ b := by exact_mod_cast hb5
  rw [hb] at h3 h4
  push_cast at h3 h4
  have h6 := Nat.le_ceil ((r + 1) * R)
  have h7 := Nat.ceil_lt_add_one (show 0 ≤ (r + 1) * R by positivity)
  refine ⟨h1, b, ⌈(r + 1) * R⌉₊, h3, by linarith, by omega, h6, ?_⟩
  push_cast
  linarith

section Geometry

variable {r r₁ r₂ β R : ℝ} {b K : ℕ}

lemma Sizes.b_le_K (h : Sizes r β R b K) (hr : 0 < r) (hR : 0 < R) (hβ : β ≤ 1) : b ≤ K := by
  have h1 := h.b_le
  have h2 := h.le_K
  have h3 : β * R ≤ 1 * R := by gcongr
  have h4 : (b : ℝ) ≤ K := by nlinarith
  exact_mod_cast h4

lemma cube_mono {k k' : ℕ} (h : k ≤ k') : ctrCube d k ⊆ ctrCube d k' := by
  intro x hx
  rw [mem_ctrCube] at hx ⊢
  exact fun j => (hx j).trans (by exact_mod_cast h)

lemma sub_mem_cube {k : ℕ} {x y : Fin d → ℤ} (hx : x ∈ ctrCube d k) (hy : y ∈ ctrCube d k) :
    y - x ∈ ctrCube d (2 * k) := by
  rw [mem_ctrCube] at hx hy ⊢
  intro j
  have h1 := abs_le.mp (hx j)
  have h2 := abs_le.mp (hy j)
  rw [Pi.sub_apply, abs_le]
  push_cast
  omega

lemma Sizes.ball_sub (h : Sizes r β R b K) (hR : 0 < R) (h1 : 0 ≤ r₁) (h2 : r₁ ≤ r) :
    latticeBall d (R * r₁) ⊆ ctrCube d K := by
  refine latticeBall_subset_ctrCube (by positivity) (le_trans ?_ h.le_K)
  nlinarith

lemma Sizes.cube_sub_ball (h : Sizes r β R b K) (hR : 0 < R) (h1 : 0 < r₁)
    (hβ1 : d * β ^ 2 < r₁ ^ 2) : ctrCube d b ⊆ latticeBall d (R * r₁) := by
  intro x hx
  rw [mem_ctrCube] at hx
  rw [mem_latticeBall (by positivity)]
  have hb : (b : ℝ) ≤ β * R := by linarith [h.b_le]
  calc ∑ j, (x j : ℝ) ^ 2 ≤ ∑ _j : Fin d, (β * R) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) (le_trans ?_ hb) 2
        exact_mod_cast hx j
    _ = R ^ 2 * (d * β ^ 2) := by simp; ring
    _ < R ^ 2 * r₁ ^ 2 := by gcongr
    _ = _ := by ring

lemma Sizes.card_cube (h : Sizes r β R b K) (hR : 0 < R) (hβ : 0 < β) :
    (β * R) ^ d ≤ ((ctrCube d b).card : ℝ) := by
  rw [card_ctrCube]
  push_cast
  exact pow_le_pow_left₀ (by positivity) h.le_b d

lemma Sizes.card_le {X : Finset (Fin d → ℤ)} (h : Sizes r β R b K) (hX : X ⊆ ctrCube d K) :
    (X.card : ℝ) ≤ ((4 * r + 9) * R) ^ d := by
  have h1 := Finset.card_le_card hX
  rw [card_ctrCube] at h1
  have h2 : (X.card : ℝ) ≤ (2 * K + 1 : ℝ) ^ d := by exact_mod_cast h1
  refine h2.trans (pow_le_pow_left₀ (by positivity) (le_trans ?_ h.K_le) d)
  push_cast
  have : (0 : ℝ) ≤ K := by positivity
  linarith

end Geometry

/-! ### Change of amplitudes -/

section Scale

variable {S : Finset (Fin d → ℤ)}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma siteProb_scale {ψ w : TJConf {x // x ∈ S} → H} {a : (Fin d → ℤ) → ℝ}
    (h : ∀ (x : {x // x ∈ S}) η, η x = none → ψ η = a x.1 • w η) (x : Fin d → ℤ) :
    siteProb ψ x = a x ^ 2 * siteProb w x := by
  unfold siteProb
  split_ifs with hx
  · unfold vacProb
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    split_ifs with hη
    · rw [h ⟨x, hx⟩ η hη, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    · rw [mul_zero]
  · rw [mul_zero]

lemma singAt_scale {ψ w : TJConf {x // x ∈ S} → H} {a : (Fin d → ℤ) → ℝ}
    (h : ∀ (x : {x // x ∈ S}) η, η x = none → ψ η = a x.1 • w η) (x p q : Fin d → ℤ) :
    singAt x p q ψ = a x ^ 2 * singAt x p q w := by
  unfold singAt
  split_ifs with hx
  · unfold singletIn
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    split_ifs with hη
    · obtain ⟨h1, h2, h3⟩ := hη
      have e1 : (⟨x, hx.1⟩ : {x // x ∈ S}) ≠ ⟨p, hx.2.1⟩ := fun e => h2 (e ▸ h1)
      have e2 : (⟨x, hx.1⟩ : {x // x ∈ S}) ≠ ⟨q, hx.2.2⟩ := fun e => h3 (e ▸ h1)
      have h4 : swapAt (⟨p, hx.2.1⟩ : {x // x ∈ S}) ⟨q, hx.2.2⟩ η ⟨x, hx.1⟩ = none := by
        rw [swapAt, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne e1 e2, h1]
      rw [h _ η h1, h _ _ h4, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    · rw [mul_zero]
  · rw [mul_zero]

end Scale

/-- The mode is small near the boundary. -/
lemma mode_small_near {r : ℝ} (hr : 0 < r) {φ : Space d → ℝ} (hφ : IsGroundMode r φ) {τ : ℝ}
    (hτ : 0 < τ) : ∃ r₀ : ℝ, r₀ < r ∧ ∀ u : Space d, r₀ ≤ ‖u‖ → φ u ≤ τ := by
  obtain ⟨ρ, hρ, h⟩ := mode_uniform hφ hτ
  refine ⟨max (r / 2) (r - ρ / 2), max_lt (by linarith) (by linarith), fun u hu => ?_⟩
  have hu1 : r / 2 ≤ ‖u‖ := (le_max_left _ _).trans hu
  have hu2 : r - ρ / 2 ≤ ‖u‖ := (le_max_right _ _).trans hu
  by_cases hin : u ∈ Metric.ball (0 : Space d) r
  · have hnu : 0 < ‖u‖ := by linarith
    have hur : ‖u‖ < r := by simpa using hin
    have h1 : φ ((r / ‖u‖) • u) = 0 := by
      apply hφ.2.2.1
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_mul_cancel₀ _ hnu.ne']
      exact lt_irrefl r
    have h2 : dist u ((r / ‖u‖) • u) < ρ := by
      have : (r / ‖u‖) • u - u = ((r - ‖u‖) / ‖u‖) • u := by
        rw [sub_div, div_self hnu.ne', sub_smul, one_smul]
      rw [dist_comm, dist_eq_norm, this, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (by linarith) hnu), div_mul_cancel₀ _ hnu.ne']
      linarith
    have h3 := h _ _ h2
    rw [h1, sub_zero] at h3
    exact (le_abs_self _).trans h3.le
  · rw [hφ.2.2.1 u hin]; exact hτ.le

end HubbardCoexistence.Phys.Droplet
