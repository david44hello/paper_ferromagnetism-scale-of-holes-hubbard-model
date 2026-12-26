-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.DropletState.Small
import Mathlib

/-! # Division by the mode leaves a small transport cost -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Droplet

open scoped BigOperators Topology
open MeasureTheory Filter Modes Plaquette

variable {d : ℕ}

section ModeFacts

variable {r : ℝ} {φ : Space d → ℝ}

lemma mode_compact (hφ : IsGroundMode r φ) : HasCompactSupport φ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space d) r)
    fun x hx => hφ.2.2.1 x fun h => hx (Metric.ball_subset_closedBall h)

lemma mode_uniform (hφ : IsGroundMode r φ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ u v : Space d, dist u v < ρ → |φ u - φ v| < τ := by
  have := hφ.1.uniformContinuous_of_tendsto_cocompact (x := 0) (mode_compact hφ).is_zero_at_infty
  obtain ⟨ρ, h1, h2⟩ := Metric.uniformContinuous_iff.mp this τ hτ
  exact ⟨ρ, h1, fun u v h => h2 h⟩

lemma mode_nonneg (hφ : IsGroundMode r φ) (u : Space d) : 0 ≤ φ u := by
  by_cases hu : u ∈ Metric.ball (0 : Space d) r
  · exact (hφ.2.1 u hu).le
  · exact (hφ.2.2.1 u hu).ge

lemma mode_bounded (hφ : IsGroundMode r φ) : ∃ K : ℝ, 0 < K ∧ ∀ u, φ u ≤ K := by
  obtain ⟨K, hK⟩ := (mode_compact hφ).exists_bound_of_continuous hφ.1
  exact ⟨max K 1, lt_max_of_lt_right one_pos, fun u =>
    ((le_abs_self _).trans (hK u)).trans (le_max_left _ _)⟩

/-- Positive lower bound on smaller balls. -/
lemma mode_lower (hφ : IsGroundMode r φ) {r₂ : ℝ} (h0 : 0 ≤ r₂) (h1 : r₂ < r) :
    ∃ m : ℝ, 0 < m ∧ ∀ u ∈ Metric.closedBall (0 : Space d) r₂, m ≤ φ u := by
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_closedBall (0 : Space d) r₂).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self h0⟩ hφ.1.continuousOn
  exact ⟨φ u₀, hφ.2.1 _ (Metric.closedBall_subset_ball h1 hu₀), fun u hu => hmin hu⟩

end ModeFacts

lemma latPt_div (R θ : ℝ) (x : Fin d → ℤ) : latPt (R / θ) x = θ • latPt R x := by
  ext j
  simp only [latPt_apply, PiLp.smul_apply, smul_eq_mul, div_div_eq_mul_div]
  ring

/-- The lattice Laplacian of a sampled function. -/
lemma latLap_sample (G : Space d → ℝ) (R : ℝ) (x : Fin d → ℤ) :
    latLap (fun x => G (latPt R x)) x = negDiff G R⁻¹ (latPt R x) := by
  unfold latLap negDiff
  exact Finset.sum_congr rfl fun j _ => by simp only [latPt_single, latPt_sub]

/-- Energy balance on a general region. `D` carries almost all the mass, and `T` is the smaller region on
which `g` is bounded below by `m`. -/
lemma regE_divHole_le {S D T : Finset (Fin d → ℤ)} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hTS : T ⊆ S) (hDS : D ⊆ S) (s : SignRule {x // x ∈ S})
    {ψ : TJConf {x // x ∈ S} → H} (hψ : OneVac ψ) (hn1 : nsq ψ = 1) {g : (Fin d → ℤ) → ℝ}
    (hg : ∀ x, 0 < g x) {R m A Kc e δ : ℝ} (hm : 0 < m) (hgm : ∀ x ∈ T, m ≤ g x)
    (hL1 : ∀ x ∈ D, A ≤ R ^ 2 * (latLap g x / g x)) (hL2 : ∀ x, -Kc ≤ R ^ 2 * (latLap g x / g x))
    (hAK : 0 ≤ A + Kc) (hout : ∑ x ∈ S \ D, siteProb ψ x ≤ δ)
    (hen : R ^ 2 * (qf (tjHopMat s (regionGraph S)) ψ + 2 * d) ≤ e) :
    m ^ 2 * (R ^ 2 * regE T s (divHole (fun z : {x // x ∈ S} => g z.1) ψ)) ≤ e - A + δ * (A + Kc) := by
  have hjac := kinetic_jacobi s hψ hn1 hg
  rw [sum_mul_vacProb (fun x => latLap g x / g x) ψ] at hjac
  have h2 := regE_le hTS s (divHole (fun z : {x // x ∈ S} => g z.1) ψ) (c := m ^ 2)
    (F := fun x y => g x.1 * g y.1 * ordCost s x y (divHole (fun z : {x // x ∈ S} => g z.1) ψ))
    (fun x y => mul_nonneg (mul_nonneg (hg _).le (hg _).le) (ordCost_nonneg ..)) fun x y hx hy => by
      refine mul_le_mul_of_nonneg_right ?_ (ordCost_nonneg ..)
      rw [sq]
      exact mul_le_mul (hgm _ hx) (hgm _ hy) hm.le (hg _).le
  have htot : ∑ x ∈ S \ D, siteProb ψ x + ∑ x ∈ D, siteProb ψ x = 1 := by
    rw [Finset.sum_sdiff hDS, sum_siteProb hψ, hn1]
  have a1 : A * ∑ x ∈ D, siteProb ψ x ≤ ∑ x ∈ D, R ^ 2 * (latLap g x / g x) * siteProb ψ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hL1 x hx) (siteProb_nonneg ψ x)
  have a2 : -Kc * ∑ x ∈ S \ D, siteProb ψ x ≤
      ∑ x ∈ S \ D, R ^ 2 * (latLap g x / g x) * siteProb ψ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hL2 x) (siteProb_nonneg ψ x)
  have a3 : R ^ 2 * ∑ x ∈ S, latLap g x / g x * siteProb ψ x =
      ∑ x ∈ S \ D, R ^ 2 * (latLap g x / g x) * siteProb ψ x +
        ∑ x ∈ D, R ^ 2 * (latLap g x / g x) * siteProb ψ x := by
    rw [Finset.sum_sdiff hDS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h7 := mul_le_mul_of_nonneg_right hout hAK
  have hD1 : ∑ x ∈ D, siteProb ψ x = 1 - ∑ x ∈ S \ D, siteProb ψ x := by linarith
  rw [hD1] at a1
  have h3 := mul_le_mul_of_nonneg_left hjac (sq_nonneg R)
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg R)
  rw [mul_add, a3] at h3
  linarith

/-- After division by a function close to the mode the transport cost in a smaller ball is small. -/
theorem small_transport {r : ℝ} (hr : 0 < r) {φ : Space d → ℝ} (hφ : IsGroundMode r φ) {r₂ : ℝ}
    (h0 : 0 < r₂) (h1 : r₂ < r) {η : ℝ} (hη : 0 < η) :
    EvD d r fun n k R s ψ => ∃ (w : TJConf {x // x ∈ ctrCube d k} → Val n) (a : (Fin d → ℤ) → ℝ),
      OneVac w ∧ (∀ x, 0 < a x) ∧ (∀ x ∈ latticeBall d (R * r), |a x - φ (latPt R x)| ≤ η) ∧
        (∀ (x : {x // x ∈ ctrCube d k}) η, η x = none → ψ η = a x.1 • w η) ∧
        R ^ 2 * regE (latticeBall d (R * r₂)) s w ≤ η := by
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = dirichletEig 1 (Metric.ball (0 : Space d) r) := ⟨_, rfl⟩
  obtain ⟨m, hm, hmφ⟩ := mode_lower hφ h0.le h1
  obtain ⟨ρ, hρ, hρφ⟩ := mode_uniform hφ hη
  -- the scaling parameter
  obtain ⟨t, ht0, ht1, ht2, ht3⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ t * r < ρ ∧
      |lam| * (2 * t) ≤ η * m ^ 2 / 4 := by
    refine ⟨min (1 / 2) (min (ρ / (2 * r)) (η * m ^ 2 / (8 * (|lam| + 1)))), by positivity,
      min_le_left _ _, ?_, ?_⟩
    · have h2 := (min_le_right (1 / 2 : ℝ) (min (ρ / (2 * r)) (η * m ^ 2 / (8 * (|lam| + 1))))).trans
        (min_le_left _ _)
      calc _ ≤ ρ / (2 * r) * r := by gcongr
        _ = ρ / 2 := by field_simp
        _ < ρ := by linarith
    · have h2 := (min_le_right (1 / 2 : ℝ) (min (ρ / (2 * r)) (η * m ^ 2 / (8 * (|lam| + 1))))).trans
        (min_le_right _ _)
      calc _ ≤ (|lam| + 1) * (2 * (η * m ^ 2 / (8 * (|lam| + 1)))) := by
            gcongr
            linarith
        _ = _ := by field_simp; ring
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 - t := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have hθsq : θ ^ 2 ≤ 1 := by nlinarith
  have hθsq0 : 0 < θ ^ 2 := by positivity
  have hθl : lam - θ ^ 2 * lam ≤ η * m ^ 2 / 4 := by
    have e1 : 0 ≤ 1 - θ ^ 2 := by linarith
    have e2 : 1 - θ ^ 2 ≤ 2 * t := by rw [hθ]; nlinarith
    calc lam - θ ^ 2 * lam = lam * (1 - θ ^ 2) := by ring
      _ ≤ |lam| * (1 - θ ^ 2) := by gcongr; exact le_abs_self _
      _ ≤ |lam| * (2 * t) := by gcongr
      _ ≤ _ := ht3
  obtain ⟨G, c, C, hc, hC, hGc, hGφ, hGd⟩ := exists_comparison hr hφ hθ0 hθ1
  obtain ⟨τ, hτ, hτc⟩ : ∃ τ : ℝ, 0 < τ ∧ τ / c = η * m ^ 2 / 4 :=
    ⟨c * (η * m ^ 2 / 4), by positivity, by field_simp⟩
  obtain ⟨h₀, hh₀, hd⟩ := hGd τ hτ
  obtain ⟨Kc, hKc⟩ : ∃ Kc, Kc = (C + τ) / c := ⟨_, rfl⟩
  have hKc0 : 0 < Kc := by rw [hKc]; positivity
  obtain ⟨δ, hδ0, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (1 + |lam| + Kc) = η * m ^ 2 / 4 :=
    ⟨η * m ^ 2 / 4 / (1 + |lam| + Kc), by positivity, by field_simp⟩
  refine ((EvD.basic (d := d) r hδ0).and (EvD.of_eventually ((eventually_gt_atTop 0).and
    (eventually_ge_atTop (1 / h₀))))).mono ?_
  rintro n k R s ψ ⟨⟨hk, ⟨hψ, hn1, hout⟩, hen⟩, hR, hRh⟩
  rw [← hlam] at hen hd
  replace hout : ∑ x ∈ ctrCube d k \ latticeBall d (R * r), siteProb ψ x ≤ δ := hout
  have hDS : latticeBall d (R * r) ⊆ ctrCube d k :=
    latticeBall_subset_ctrCube (by positivity) (by nlinarith)
  -- the lattice function
  obtain ⟨g, hgdef⟩ : ∃ g : (Fin d → ℤ) → ℝ, g = fun x => G (latPt (R / θ) x) := ⟨_, rfl⟩
  have hgx : ∀ x, g x = G (latPt (R / θ) x) := fun x => by rw [hgdef]
  have hgc : ∀ x, c ≤ g x := fun x => by rw [hgx]; exact hGc _
  have hg : ∀ x, 0 < g x := fun x => hc.trans_le (hgc x)
  have hgφ : ∀ x ∈ latticeBall d (R * r),
      latPt (R / θ) x ∈ Metric.closedBall (0 : Space d) (θ * r) := by
    intro x hx
    have := (mem_latticeBall_iff hR hr.le).mp hx
    rw [latPt_div, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hθ0]
    exact mul_le_mul_of_nonneg_left this.le hθ0.le
  have hgφ' : ∀ x ∈ latticeBall d (R * r), g x = φ (θ • latPt R x) := by
    intro x hx
    rw [hgx, hGφ _ (hgφ x hx), latPt_div]
  have hh : (0 : ℝ) < (R / θ)⁻¹ := by positivity
  have hhle : (R / θ)⁻¹ ≤ h₀ := by
    rw [inv_div]
    rw [div_le_iff₀ hh₀] at hRh
    rw [div_le_iff₀ hR]
    linarith
  have hscale : R ^ 2 * ((R / θ)⁻¹) ^ 2 = θ ^ 2 := by field_simp
  have hL1 : ∀ x ∈ latticeBall d (R * r), θ ^ 2 * lam - τ / c ≤ R ^ 2 * (latLap g x / g x) := by
    intro x hx
    have h3 := (hd _ hh hhle (latPt (R / θ) x)).1 (hgφ x hx)
    rw [← latLap_sample, ← hgdef, ← hgx] at h3
    have h4 := div_le_div_of_nonneg_right h3 (hg x).le
    calc θ ^ 2 * lam - τ / c ≤ θ ^ 2 * lam - θ ^ 2 * (τ / g x) := by
          have h5 : τ / g x ≤ τ / c := div_le_div_of_nonneg_left hτ.le hc (hgc x)
          have h6 : 0 ≤ τ / g x := by have := hg x; positivity
          have h7 : θ ^ 2 * (τ / g x) ≤ 1 * (τ / g x) := by gcongr
          linarith
      _ = R ^ 2 * ((lam * g x - τ) * (R / θ)⁻¹ ^ 2 / g x) := by
          have := (hg x).ne'
          rw [← hscale]; field_simp
      _ ≤ _ := by gcongr
  have hL2 : ∀ x, -Kc ≤ R ^ 2 * (latLap g x / g x) := by
    intro x
    have h3 := (hd _ hh hhle (latPt (R / θ) x)).2
    rw [← latLap_sample, ← hgdef] at h3
    have h4 := div_le_div_of_nonneg_right h3 (hg x).le
    calc -Kc ≤ -(θ ^ 2 * ((C + τ) / g x)) := by
          have h5 : (C + τ) / g x ≤ Kc := by
            rw [hKc]; exact div_le_div_of_nonneg_left (by positivity) hc (hgc x)
          have h6 : 0 ≤ (C + τ) / g x := by have := hg x; positivity
          have h7 : θ ^ 2 * ((C + τ) / g x) ≤ 1 * ((C + τ) / g x) := by gcongr
          linarith
      _ = R ^ 2 * (-(C + τ) * (R / θ)⁻¹ ^ 2 / g x) := by
          have := (hg x).ne'
          rw [← hscale]; field_simp
      _ ≤ _ := by gcongr
  have hT : latticeBall d (R * r₂) ⊆ latticeBall d (R * r) :=
    latticeBall_mono (by positivity) (by gcongr)
  have hgm : ∀ x ∈ latticeBall d (R * r₂), m ≤ g x := by
    intro x hx
    rw [hgφ' x (hT hx)]
    apply hmφ
    have := (mem_latticeBall_iff hR h0.le).mp hx
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hθ0]
    nlinarith [norm_nonneg (latPt R x)]
  -- the energy balance
  have h5 : |θ ^ 2 * lam| ≤ |lam| := by
    rw [abs_mul, abs_of_pos hθsq0]
    calc θ ^ 2 * |lam| ≤ 1 * |lam| := by gcongr
      _ = |lam| := one_mul _
  have hAK : 0 ≤ θ ^ 2 * lam - τ / c + (|lam| + Kc) := by
    have h6 := neg_abs_le (θ ^ 2 * lam)
    have h7 : τ / c ≤ Kc := by rw [hKc]; gcongr; linarith
    linarith
  have hmain := regE_divHole_le (hT.trans hDS) hDS s hψ hn1 hg hm hgm hL1
    (Kc := |lam| + Kc) (fun x => by linarith [hL2 x, abs_nonneg lam]) hAK hout hen
  refine ⟨divHole (fun z : {x // x ∈ ctrCube d k} => g z.1) ψ, g, oneVac_divHole hψ _, hg, ?_, ?_, ?_⟩
  · intro x hx
    rw [hgφ' x hx]
    refine (hρφ _ _ ?_).le
    have h2 := ((mem_latticeBall_iff hR hr.le).mp hx).le
    have h3 : θ • latPt R x - latPt R x = -(t • latPt R x) := by rw [hθ, sub_smul, one_smul]; abel
    rw [dist_eq_norm, h3, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    exact (mul_le_mul_of_nonneg_left h2 ht0.le).trans_lt ht2
  · intro x ζ hζ
    rw [divHole_apply hψ _ hζ, smul_smul, mul_inv_cancel₀ (hg x.1).ne', one_smul]
  · have hm2 : 0 < m ^ 2 := by positivity
    refine le_of_mul_le_mul_left (hmain.trans ?_) hm2
    have h8 : δ * (θ ^ 2 * lam - τ / c + (|lam| + Kc)) ≤ 2 * (δ * (1 + |lam| + Kc)) - δ := by
      have h9 : θ ^ 2 * lam - τ / c + (|lam| + Kc) ≤ 2 * (1 + |lam| + Kc) - 1 := by
        have h10 := le_abs_self (θ ^ 2 * lam)
        have h11 : 0 < τ / c := by positivity
        linarith
      calc _ ≤ δ * (2 * (1 + |lam| + Kc) - 1) := by gcongr
        _ = _ := by ring
    linarith

end HubbardCoexistence.Phys.Droplet
