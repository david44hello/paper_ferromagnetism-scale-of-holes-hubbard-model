-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib

/-! # Section 8: order of the choices of the parameters

First the amplitude `ε₀`, the kinetic loss `θ` and the logarithmic width `K` of the cutoff, then the number `q`
of readings, then the small number `σ` that bounds all inverse powers of `R`. -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Split

open Filter Topology

lemma ev_small (M : ℝ) {t : ℝ} (ht : 0 < t) : ∀ᶠ x in 𝓝[>] (0 : ℝ), M * x ≤ t := by
  have h : Tendsto (fun x : ℝ => M * x) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const_mul M).tendsto' 0 0 (mul_zero M)).mono_left nhdsWithin_le_nhds
  exact h.eventually_le_const ht

lemma ev_pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin

lemma ev_div (M : ℝ) {t : ℝ} (ht : 0 < t) : ∀ᶠ m : ℕ in atTop, M / m ≤ t :=
  (tendsto_const_div_atTop_nhds_zero_nat M).eventually_le_const ht

/-- The conditions on the parameters; `c₁, …, c₈` are the constants of the estimates used, `a` is the
exchange density. -/
structure GoodParams (a c η c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ cl τ ε₀ θ σ δ₀ : ℝ) (K q : ℕ) : Prop where
  τ_pos : 0 < τ
  τ_η : 14 * τ ≤ η
  τ_c : 4 * τ ≤ c₈ * c
  τ_cl : (4 / a + 1) * τ ≤ cl * c
  ε_pos : 0 < ε₀
  ε_one : ε₀ ≤ 1
  ε_vol : c₇ * ε₀ ≤ c / 8
  ε_cut : c₆ * (5 * ε₀) ≤ τ
  θ_pos : 0 < θ
  θ_one : θ ≤ 1
  θ_cut : c₆ * (2 * (c₈ * c)) * θ ≤ τ
  K_one : 1 ≤ K
  K_cut : c₆ * (5 * (c₈ * c)) / K ≤ τ
  q_one : 1 ≤ q
  q_read : c₅ / q ≤ τ
  q_leak : 16 * (Real.exp K ^ 2 / ε₀ ^ 2) * c * c₅ / q ≤ τ
  σ_pos : 0 < σ
  σ_one : 1 * σ ≤ 1
  σ_η : 1 * σ ≤ η
  σ_cut : c₆ * ((1 + 1 / θ) * (c₅ * q) ^ 2 * (4 * c) + c₂ + 1) * σ ≤ τ
  σ_kin : (1 + 1 / θ) * (c₅ * q) ^ 2 * (4 * c) * σ ≤ c₈ * c
  σ_leak : 8 * (Real.exp K ^ 2 / ε₀ ^ 2) * c₅ * (c₈ * c) * σ ≤ τ
  σ_mix : c₄ * (Real.exp K ^ 2 / ε₀ ^ 2) * (5 * (c₈ * c)) * σ ≤ τ
  σ_mix' : a * (c₄ * (Real.exp K ^ 2 / ε₀ ^ 2) * (5 * (c₈ * c))) * σ ≤ τ
  σ_cell : c₁ * σ ≤ τ
  σ_max : (c₃ + c₂) * σ ≤ τ
  σ_vac : 4 * c * σ ≤ η
  σ_win : c₅ * (1 / η) * q * σ ≤ η
  δ_pos : 0 < δ₀
  δ_one : 1 * δ₀ ≤ 1
  δ_c : 1 * δ₀ ≤ c / 2
  δ_τ : 1 * δ₀ ≤ τ
  δ_cut : c₆ * δ₀ ≤ τ

theorem exists_params {c η c₇ c₈ cl : ℝ} (a c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) (hc : 0 < c) (hη : 0 < η)
    (hc₈ : 0 < c₈) (hcl : 0 < cl) :
    ∃ (τ ε₀ θ σ δ₀ : ℝ) (K q : ℕ), GoodParams a c η c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ cl τ ε₀ θ σ δ₀ K q := by
  have h8 : 0 < c₈ * c := by positivity
  have hl : 0 < cl * c := by positivity
  have hc2 : 0 < c / 2 := by positivity
  have hc8 : 0 < c / 8 := by positivity
  obtain ⟨τ, ⟨⟨t1, t2⟩, t3⟩, t4⟩ := (((ev_small 14 hη).and (ev_small 4 h8)).and
    (ev_small (4 / a + 1) hl)).and self_mem_nhdsWithin |>.exists
  have hτ : 0 < τ := t4
  obtain ⟨ε₀, ⟨⟨e1, e2⟩, e3⟩, e4⟩ := (((ev_small 1 one_pos).and (ev_small c₇ hc8)).and
    (ev_small (c₆ * 5) hτ)).and self_mem_nhdsWithin |>.exists
  obtain ⟨θ, ⟨f1, f2⟩, f3⟩ := ((ev_small 1 one_pos).and
    (ev_small (c₆ * (2 * (c₈ * c))) hτ)).and self_mem_nhdsWithin |>.exists
  obtain ⟨K, g1, g2⟩ := ((eventually_ge_atTop 1).and (ev_div (c₆ * (5 * (c₈ * c))) hτ)).exists
  obtain ⟨q, ⟨q1, q2⟩, q3⟩ := (((eventually_ge_atTop 1).and (ev_div c₅ hτ)).and
    (ev_div (16 * (Real.exp K ^ 2 / ε₀ ^ 2) * c * c₅) hτ)).exists
  obtain ⟨σ, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ :=
    (ev_pos.and
    ((ev_small 1 one_pos).and ((ev_small 1 hη).and
    ((ev_small (c₆ * ((1 + 1 / θ) * (c₅ * q) ^ 2 * (4 * c) + c₂ + 1)) hτ).and
    ((ev_small ((1 + 1 / θ) * (c₅ * q) ^ 2 * (4 * c)) h8).and
    ((ev_small (8 * (Real.exp K ^ 2 / ε₀ ^ 2) * c₅ * (c₈ * c)) hτ).and
    ((ev_small (c₄ * (Real.exp K ^ 2 / ε₀ ^ 2) * (5 * (c₈ * c))) hτ).and
    ((ev_small (a * (c₄ * (Real.exp K ^ 2 / ε₀ ^ 2) * (5 * (c₈ * c)))) hτ).and
    ((ev_small c₁ hτ).and ((ev_small (c₃ + c₂) hτ).and
    ((ev_small (4 * c) hη).and (ev_small (c₅ * (1 / η) * q) hη)))))))))))).exists
  obtain ⟨δ₀, d0, d1, d2, d3, d4⟩ :=
    (ev_pos.and
    ((ev_small 1 one_pos).and ((ev_small 1 hc2).and
    ((ev_small 1 hτ).and (ev_small c₆ hτ))))).exists
  exact ⟨τ, ε₀, θ, σ, δ₀, K, q, hτ, t1, t2, t3, e4, by linarith, e2, by linarith, f3, by linarith, f2,
    g1, g2, q1, q2, q3, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, d0, d1, d2, d3, d4⟩

end HubbardCoexistence.Phys.Split
