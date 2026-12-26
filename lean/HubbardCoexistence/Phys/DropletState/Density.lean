-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.DropletState.Frame
import Mathlib

/-! # The vacancy profile is the squared mode -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Droplet

open scoped BigOperators Topology
open MeasureTheory Filter Modes Plaquette

variable {d : ℕ}

/-! ### Vectors that are nearly proportional and nearly normalized -/

lemma abs_sqrt_sub_one_le {x : ℝ} (hx : 0 ≤ x) : |√x - 1| ≤ |x - 1| := by
  have h1 := Real.sqrt_nonneg x
  have h2 : x - 1 = (√x - 1) * (√x + 1) := by nlinarith [Real.sq_sqrt hx]
  rw [h2, abs_mul]
  have h3 : 1 ≤ |√x + 1| := by rw [abs_of_pos (by linarith)]; linarith
  nlinarith [abs_nonneg (√x - 1)]

lemma sum_abs_sq_sub_le {ι : Type*} (X : Finset ι) (f g : ι → ℝ) {α ε : ℝ} (hα : 0 ≤ α) (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1) (hfg : ∑ i ∈ X, (f i - α * g i) ^ 2 ≤ ε ^ 2) (hf : |∑ i ∈ X, f i ^ 2 - 1| ≤ ε)
    (hg : |∑ i ∈ X, g i ^ 2 - 1| ≤ ε) : ∑ i ∈ X, |f i ^ 2 - g i ^ 2| ≤ 16 * ε := by
  classical
  let F : EuclideanSpace ℝ {i // i ∈ X} := WithLp.toLp 2 fun i => f i.1
  let G : EuclideanSpace ℝ {i // i ∈ X} := WithLp.toLp 2 fun i => g i.1
  have hn : ∀ h : ι → ℝ, ‖(WithLp.toLp 2 fun i : {i // i ∈ X} => h i.1 :
      EuclideanSpace ℝ {i // i ∈ X})‖ = √(∑ i ∈ X, h i ^ 2) := by
    intro h
    rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort X]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp
  have hF : |‖F‖ - 1| ≤ ε := by
    rw [hn f]
    exact (abs_sqrt_sub_one_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hf
  have hG : |‖G‖ - 1| ≤ ε := by
    rw [hn g]
    exact (abs_sqrt_sub_one_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hg
  have hFG : ‖F - α • G‖ ≤ ε := by
    have : F - α • G = WithLp.toLp 2 fun i : {i // i ∈ X} => f i.1 - α * g i.1 := by
      ext i; simp [F, G]
    rw [this, hn fun i => f i - α * g i]
    exact Real.sqrt_le_iff.mpr ⟨h0, hfg⟩
  have hdiff : ‖F - G‖ ≤ 4 * ε := by
    have e1 : F - G = (F - α • G) + (α - 1) • G := by rw [sub_smul, one_smul]; abel
    have e2 : |‖F‖ - α * ‖G‖| ≤ ε := by
      have := abs_norm_sub_norm_le F (α • G)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα] at this
      exact this.trans hFG
    have e3 : ‖(α - 1) • G‖ ≤ 3 * ε := by
      rw [norm_smul, Real.norm_eq_abs, ← abs_of_nonneg (norm_nonneg G), ← abs_mul,
        abs_le]
      have := abs_le.mp hF
      have := abs_le.mp hG
      have := abs_le.mp e2
      constructor <;> linarith
    rw [e1]
    exact (norm_add_le _ _).trans (by linarith)
  have hsum : ‖F + G‖ ≤ 4 := by
    have := abs_le.mp hF
    have := abs_le.mp hG
    exact (norm_add_le _ _).trans (by linarith)
  calc ∑ i ∈ X, |f i ^ 2 - g i ^ 2| = ∑ i ∈ X, |f i - g i| * |f i + g i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← abs_mul]; congr 1; ring
    _ ≤ √(∑ i ∈ X, |f i - g i| ^ 2) * √(∑ i ∈ X, |f i + g i| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = ‖F - G‖ * ‖F + G‖ := by
        simp only [sq_abs]
        rw [← hn fun i => f i - g i, ← hn fun i => f i + g i]
        rfl
    _ ≤ (4 * ε) * 4 := by gcongr
    _ = 16 * ε := by ring

/-! ### Averages over the central cube -/

lemma exists_small_column {ι κ : Type*} (X : Finset ι) (Z : Finset κ) (F : ι → κ → ℝ) {c M : ℝ}
    (hc : 0 < c) (hZ : c ≤ (Z.card : ℝ)) (hM : 0 ≤ M) (h : ∑ x ∈ X, ∑ z ∈ Z, F x z ≤ M) :
    ∃ z ∈ Z, ∑ x ∈ X, F x z ≤ M / c := by
  have hpos : (0 : ℝ) < Z.card := hc.trans_le hZ
  have hne : Z.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  rw [Finset.sum_comm] at h
  obtain ⟨z, hz, h1⟩ := Finset.exists_le_of_sum_le (f := fun z => ∑ x ∈ X, F x z)
    (g := fun _ => M / Z.card) hne (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hpos.ne']; exact h)
  exact ⟨z, hz, h1.trans (div_le_div_of_nonneg_left hM hc hZ)⟩

/-- Numerical core: transport, bounds of the multiplier and the central cube give a nearly constant
quotient. All constants are independent of the scale. -/
lemma amp_core {X : Finset (Fin d → ℤ)} {p f a φ' : (Fin d → ℤ) → ℝ} {α₀ C₁ η m Φ Q A : ℝ}
    (hf : ∀ x ∈ X, f x = a x * p x) (hη : 0 < η) (hη1 : η ≤ 1) (hm : 0 < m)
    (hC1 : 0 ≤ C₁) (hA : 0 < A)
    (ha1 : ∀ x ∈ X, m ≤ a x) (ha2 : ∀ x ∈ X, a x ≤ Φ) (haφ : ∀ x ∈ X, |a x - φ' x| ≤ η)
    (hsum : ∑ x ∈ X, (p x - α₀) ^ 2 ≤ C₁ * η) (hf1 : ∑ x ∈ X, f x ^ 2 ≤ 1)
    (hcard : Q ≤ X.card) (hcard' : (X.card : ℝ) ≤ A * Q) :
    ∑ x ∈ X, (f x - α₀ * φ' x) ^ 2 ≤
      (2 * Φ ^ 2 * C₁ + 2 * ((2 + 2 * Φ ^ 2 * C₁) / m ^ 2) * A) * η := by
  have h1 : ∑ x ∈ X, (f x - a x * α₀) ^ 2 ≤ Φ ^ 2 * (C₁ * η) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (sq_nonneg Φ))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [hf x hx, ← mul_sub, mul_pow]
    have h2 := ha2 x hx
    have h3 := hm.le.trans (ha1 x hx)
    gcongr
  have h2 : Q * (m ^ 2 * α₀ ^ 2) ≤ 2 + 2 * Φ ^ 2 * C₁ := by
    calc Q * (m ^ 2 * α₀ ^ 2) ≤ X.card * (m ^ 2 * α₀ ^ 2) := by gcongr
      _ = ∑ _x ∈ X, m ^ 2 * α₀ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ X, (2 * f x ^ 2 + 2 * (f x - a x * α₀) ^ 2) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have h3 : m ^ 2 * α₀ ^ 2 ≤ a x ^ 2 * α₀ ^ 2 := by have := ha1 x hx; gcongr
          nlinarith [sq_nonneg (2 * f x - a x * α₀)]
      _ = 2 * ∑ x ∈ X, f x ^ 2 + 2 * ∑ x ∈ X, (f x - a x * α₀) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * 1 + 2 * (Φ ^ 2 * (C₁ * η)) := by gcongr
      _ ≤ 2 * 1 + 2 * (Φ ^ 2 * (C₁ * 1)) := by gcongr
      _ = _ := by ring
  have h3 : Q * α₀ ^ 2 ≤ (2 + 2 * Φ ^ 2 * C₁) / m ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h4 : ∑ x ∈ X, (a x * α₀ - α₀ * φ' x) ^ 2 ≤ (2 + 2 * Φ ^ 2 * C₁) / m ^ 2 * A * η := by
    calc ∑ x ∈ X, (a x * α₀ - α₀ * φ' x) ^ 2 ≤ ∑ _x ∈ X, η * α₀ ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have h5 : (a x * α₀ - α₀ * φ' x) ^ 2 = |a x - φ' x| ^ 2 * α₀ ^ 2 := by rw [sq_abs]; ring
          rw [h5]
          have h6 : |a x - φ' x| ^ 2 ≤ η := by
            calc |a x - φ' x| ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (haφ x hx) 2
              _ ≤ η := by nlinarith
          gcongr
      _ = X.card * (η * α₀ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A * Q) * (η * α₀ ^ 2) := by gcongr
      _ = Q * α₀ ^ 2 * (A * η) := by ring
      _ ≤ (2 + 2 * Φ ^ 2 * C₁) / m ^ 2 * (A * η) := by gcongr
      _ = _ := by ring
  calc ∑ x ∈ X, (f x - α₀ * φ' x) ^ 2
      ≤ ∑ x ∈ X, (2 * (f x - a x * α₀) ^ 2 + 2 * (a x * α₀ - α₀ * φ' x) ^ 2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        nlinarith [sq_nonneg ((f x - a x * α₀) - (a x * α₀ - α₀ * φ' x))]
    _ = 2 * ∑ x ∈ X, (f x - a x * α₀) ^ 2 + 2 * ∑ x ∈ X, (a x * α₀ - α₀ * φ' x) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (Φ ^ 2 * (C₁ * η)) + 2 * ((2 + 2 * Φ ^ 2 * C₁) / m ^ 2 * A * η) := by gcongr
    _ = _ := by ring

/-- In a ball strictly inside the droplet the amplitude is nearly proportional to the mode. -/
theorem amp_close {r : ℝ} (hr : 0 < r) {φ : Space d → ℝ} (hφ : IsGroundMode r φ) {r₁ : ℝ}
    (h0 : 0 < r₁) (h1 : r₁ < r) {ε : ℝ} (hε : 0 < ε) :
    EvD d r fun _ _ R _ ψ => ∃ α₀ : ℝ, 0 ≤ α₀ ∧
      ∑ x ∈ latticeBall d (R * r₁), (√(siteProb ψ x) - α₀ * φ (latPt R x)) ^ 2 ≤ ε := by
  obtain ⟨r₂, h12, h2r⟩ := exists_between h1
  have h20 : 0 < r₂ := h0.trans h12
  obtain ⟨β, hβ0, hβ1, hβ2, hβ3⟩ := exists_beta h0 h12 d
  obtain ⟨m, hm, hmφ⟩ := mode_lower hφ h0.le h1
  obtain ⟨Φ, hΦ, hΦφ⟩ := mode_bounded hφ
  obtain ⟨A, hA⟩ : ∃ A, A = 4 * r + 9 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = A ^ d * (2 * (d * A) ^ 2) / β ^ d := ⟨_, rfl⟩
  have hC10 : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = 2 * (Φ + 1) ^ 2 * C₁ +
      2 * ((2 + 2 * (Φ + 1) ^ 2 * C₁) / (m / 2) ^ 2) * (A ^ d / β ^ d) := ⟨_, rfl⟩
  have hC20 : 0 < C₂ := by rw [hC₂]; positivity
  obtain ⟨η, hη0, hη1, hηm, hηε⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ m / 2 ∧ C₂ * η ≤ ε := by
    refine ⟨min 1 (min (m / 2) (ε / C₂)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have := (min_le_right 1 (min (m / 2) (ε / C₂))).trans (min_le_right _ _)
    calc _ ≤ C₂ * (ε / C₂) := by gcongr
      _ = ε := by field_simp
  refine (((EvD.basic (d := d) r one_pos).and (small_transport hr hφ h20 h2r hη0)).and
    (EvD.of_eventually (exists_sizes hr hβ0))).mono ?_
  rintro n k R s ψ ⟨⟨⟨hk, ⟨hψ, hn1, -⟩, -⟩, w, a, hw, ha0, haφ, hψw, hE⟩, hR1, b, K, hs⟩
  have hR : 0 < R := by linarith
  have hXS : latticeBall d (R * r₁) ⊆ ctrCube d k :=
    latticeBall_subset_ctrCube (by positivity) (by nlinarith)
  have hTS : latticeBall d (R * r₂) ⊆ ctrCube d k :=
    latticeBall_subset_ctrCube (by positivity) (by nlinarith)
  have hXD : latticeBall d (R * r₁) ⊆ latticeBall d (R * r) :=
    latticeBall_mono (by positivity) (by gcongr)
  have hXK := hs.ball_sub (d := d) hR h0.le h1.le
  have hZK := cube_mono (d := d) (hs.b_le_K hr hR hβ1)
  have hE0 := regE_nonneg (latticeBall d (R * r₂)) s w
  have hKA : (2 * ((2 * K : ℕ) : ℝ) + 1) ≤ A * R := by rw [hA]; exact hs.K_le
  have hKA' : ((2 * K : ℕ) : ℝ) ≤ A * R := by
    have : (0 : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by positivity
    linarith
  -- small variation between the ball and the central cube
  have hpairs := sum_amp_pairs_le (X := latticeBall d (R * r₁)) (Z := ctrCube d b) hTS s hw
    (K := 2 * K) (fun x hx z hz => sub_mem_cube (hXK hx) (hZK hz))
    fun x hx z hz y hy => near_box_mem hR h0.le h20.le hβ0.le hβ2 hs.b_le hx hz hy
  have hbound : (2 * ((2 * K : ℕ) : ℝ) + 1) ^ d *
      (2 * (d * ((2 * K : ℕ) : ℝ)) ^ 2 * regE (latticeBall d (R * r₂)) s w) ≤
      R ^ d * (A ^ d * (2 * (d * A) ^ 2) * η) := by
    calc _ ≤ (A * R) ^ d * (2 * (d * (A * R)) ^ 2 * regE (latticeBall d (R * r₂)) s w) := by gcongr
      _ = R ^ d * (A ^ d * (2 * (d * A) ^ 2) * (R ^ 2 * regE (latticeBall d (R * r₂)) s w)) := by
          rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  obtain ⟨z, hz, hcol⟩ := exists_small_column _ _ _ (c := (β * R) ^ d) (by positivity)
    (hs.card_cube hR hβ0) (by positivity) (hpairs.trans hbound)
  have hcol' : ∑ x ∈ latticeBall d (R * r₁), (√(siteProb w x) - √(siteProb w z)) ^ 2 ≤ C₁ * η := by
    refine hcol.trans (le_of_eq ?_)
    rw [hC₁, mul_pow β R d]
    have : R ^ d ≠ 0 := by positivity
    field_simp
  refine ⟨√(siteProb w z), Real.sqrt_nonneg _, ?_⟩
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg hXS fun u _ _ => siteProb_nonneg ψ u
  rw [sum_siteProb hψ, hn1] at hsub
  have hmain := amp_core (X := latticeBall d (R * r₁)) (p := fun x => √(siteProb w x))
    (f := fun x => √(siteProb ψ x)) (a := a) (φ' := fun x => φ (latPt R x)) (m := m / 2)
    (Φ := Φ + 1) (Q := (β * R) ^ d) (A := A ^ d / β ^ d) (fun x _ => by
      rw [siteProb_scale hψw, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (ha0 x).le])
    hη0 hη1 (by positivity) hC10 (by positivity) (fun x hx => by
      have h3 := abs_le.mp (haφ x (hXD hx))
      have h4 := hmφ (latPt R x) (by
        rw [mem_closedBall_zero_iff]; exact ((mem_latticeBall_iff hR h0.le).mp hx).le)
      linarith) (fun x hx => by
      have h3 := abs_le.mp (haφ x (hXD hx))
      have h4 := hΦφ (latPt R x)
      linarith) (fun x hx => haφ x (hXD hx)) hcol' (by
      simpa only [Real.sq_sqrt (siteProb_nonneg ψ _)] using hsub)
    ((hs.card_cube hR hβ0).trans (by
      exact_mod_cast Finset.card_le_card (hs.cube_sub_ball hR h0 hβ3)))
    ((hs.card_le hXK).trans (le_of_eq (by rw [← hA, mul_pow, mul_pow]; field_simp)))
  rw [← hC₂] at hmain
  exact hmain.trans hηε

/-- The vacancy profile. -/
theorem density_close (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) {φ : Space d → ℝ} (hφ : IsGroundMode r φ)
    {η : ℝ} (hη : 0 < η) :
    EvD d r fun _ k R _ ψ =>
      ∑ x ∈ ctrCube d k, |siteProb ψ x - φ (latPt R x) ^ 2 / R ^ d| ≤ η := by
  obtain ⟨κ, hκ0, hκ1, hκη⟩ : ∃ κ : ℝ, 0 < κ ∧ 2 * κ ≤ 1 ∧ 34 * κ ≤ η :=
    ⟨min (1 / 2) (η / 34), by positivity, by linarith [min_le_left (1 / 2) (η / 34)],
      by linarith [min_le_right (1 / 2) (η / 34)]⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 4 * r + 9 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨r₀, hr0, hr0r, hshell⟩ := shell_small hd hr hκ0
  obtain ⟨r₀', hr0', hsmall⟩ := mode_small_near hr hφ (τ := √(κ / A ^ d)) (by positivity)
  obtain ⟨r₁, hr1, hr1r⟩ := exists_between (max_lt hr0r hr0')
  have h01 : r₀ < r₁ := (le_max_left _ _).trans_lt hr1
  have h01' : r₀' < r₁ := (le_max_right _ _).trans_lt hr1
  have h1 : 0 < r₁ := hr0.trans h01
  have hmode : ∀ᶠ R : ℝ in atTop,
      |(∑ x ∈ latticeBall d (R * r), φ (latPt R x) ^ 2) / R ^ d - 1| ≤ κ := by
    have := (tendsto_mode_sum hr hφ).eventually (Metric.closedBall_mem_nhds 1 hκ0)
    exact this.mono fun R h => by simpa [Real.dist_eq] using h
  refine ((((EvD.basic (d := d) r one_pos).and hshell).and
    (amp_close hr hφ h1 hr1r (ε := (2 * κ) ^ 2) (by positivity))).and
    (EvD.of_eventually (hmode.and (exists_sizes (β := 1) hr one_pos)))).mono ?_
  rintro n k R s ψ ⟨⟨⟨⟨hk, ⟨hψ, hn1, -⟩, -⟩, hsh⟩, α₀, hα0, hα⟩, hmR, hR1, b, K, hs⟩
  have hR : 0 < R := by linarith
  have hRd : 0 < R ^ d := by positivity
  have hsR : 0 < √(R ^ d) := by positivity
  have hsR2 : √(R ^ d) ^ 2 = R ^ d := Real.sq_sqrt hRd.le
  have hXS : latticeBall d (R * r₁) ⊆ ctrCube d k :=
    latticeBall_subset_ctrCube (by positivity) (by nlinarith)
  have hDS : latticeBall d (R * r) ⊆ ctrCube d k :=
    latticeBall_subset_ctrCube (by positivity) (by nlinarith)
  have hXD : latticeBall d (R * r₁) ⊆ latticeBall d (R * r) :=
    latticeBall_mono (by positivity) (by gcongr)
  -- mass outside the smaller ball
  have hout : ∑ x ∈ ctrCube d k \ latticeBall d (R * r₁), siteProb ψ x ≤ κ := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ => siteProb_nonneg ψ u).trans hsh
    exact Finset.sdiff_subset_sdiff subset_rfl (latticeBall_mono (by positivity) (by gcongr))
  have hout0 : 0 ≤ ∑ x ∈ ctrCube d k \ latticeBall d (R * r₁), siteProb ψ x :=
    Finset.sum_nonneg fun u _ => siteProb_nonneg ψ u
  have htot : ∑ x ∈ ctrCube d k \ latticeBall d (R * r₁), siteProb ψ x +
      ∑ x ∈ latticeBall d (R * r₁), siteProb ψ x = 1 := by
    rw [Finset.sum_sdiff hXS, sum_siteProb hψ, hn1]
  have hzero : ∀ x ∉ latticeBall d (R * r), φ (latPt R x) = 0 := fun x hx =>
    hφ.2.2.1 _ fun h => hx ((mem_latticeBall_iff hR hr.le).mpr (by simpa using h))
  -- the mode outside the smaller ball
  have hmout : ∑ x ∈ ctrCube d k \ latticeBall d (R * r₁), φ (latPt R x) ^ 2 / R ^ d ≤ κ := by
    have e1 : ∑ x ∈ ctrCube d k \ latticeBall d (R * r₁), φ (latPt R x) ^ 2 / R ^ d =
        ∑ x ∈ latticeBall d (R * r) \ latticeBall d (R * r₁), φ (latPt R x) ^ 2 / R ^ d := by
      refine (Finset.sum_subset (Finset.sdiff_subset_sdiff hDS subset_rfl) fun x hx hx' => ?_).symm
      rw [hzero x fun h => hx' (Finset.mem_sdiff.mpr ⟨h, (Finset.mem_sdiff.mp hx).2⟩)]
      simp
    rw [e1]
    calc _ ≤ ∑ _x ∈ latticeBall d (R * r) \ latticeBall d (R * r₁), κ / A ^ d / R ^ d := by
          refine Finset.sum_le_sum fun x hx => ?_
          have h2 : r₁ ≤ ‖latPt R x‖ := by
            have := (Finset.mem_sdiff.mp hx).2
            rwa [mem_latticeBall_iff hR h1.le, not_lt] at this
          have h3 := hsmall _ (h01'.le.trans h2)
          have h4 := pow_le_pow_left₀ (mode_nonneg hφ (latPt R x)) h3 2
          rw [Real.sq_sqrt (by positivity)] at h4
          gcongr
      _ ≤ (A * R) ^ d * (κ / A ^ d / R ^ d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have := hs.card_le (Finset.sdiff_subset.trans (hs.ball_sub (d := d) hR hr.le le_rfl) :
            latticeBall d (R * r) \ latticeBall d (R * r₁) ⊆ ctrCube d K)
          rw [← hA] at this
          gcongr
      _ = κ := by rw [mul_pow]; field_simp
  have hmout0 : 0 ≤ ∑ x ∈ ctrCube d k \ latticeBall d (R * r₁), φ (latPt R x) ^ 2 / R ^ d :=
    Finset.sum_nonneg fun u _ => by positivity
  have hmtot : ∑ x ∈ ctrCube d k \ latticeBall d (R * r₁), φ (latPt R x) ^ 2 / R ^ d +
      ∑ x ∈ latticeBall d (R * r₁), φ (latPt R x) ^ 2 / R ^ d =
        (∑ x ∈ latticeBall d (R * r), φ (latPt R x) ^ 2) / R ^ d := by
    rw [Finset.sum_sdiff hXS, Finset.sum_div]
    refine (Finset.sum_subset hDS fun x _ hx' => ?_).symm
    rw [hzero x hx']; simp
  have hmR' := abs_le.mp hmR
  -- inside
  have hin : ∑ x ∈ latticeBall d (R * r₁), |siteProb ψ x - φ (latPt R x) ^ 2 / R ^ d| ≤
      16 * (2 * κ) := by
    have h2 := sum_abs_sq_sub_le (latticeBall d (R * r₁)) (fun x => √(siteProb ψ x))
      (fun x => φ (latPt R x) / √(R ^ d)) (α := α₀ * √(R ^ d)) (ε := 2 * κ) (by positivity)
      (by positivity) hκ1 ?_ ?_ ?_
    · simpa only [Real.sq_sqrt (siteProb_nonneg ψ _), div_pow, hsR2] using h2
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) hα
      congr 2
      field_simp
    · simp only [Real.sq_sqrt (siteProb_nonneg ψ _)]
      rw [abs_le]; constructor <;> linarith
    · simp only [div_pow, hsR2]
      rw [abs_le]; constructor <;> linarith
  -- outside
  have hou : ∑ x ∈ ctrCube d k \ latticeBall d (R * r₁), |siteProb ψ x - φ (latPt R x) ^ 2 / R ^ d| ≤
      κ + κ := by
    refine le_trans (Finset.sum_le_sum fun x _ => ?_)
      ((le_of_eq Finset.sum_add_distrib).trans (add_le_add hout hmout))
    have h2 := siteProb_nonneg ψ x
    have h3 : 0 ≤ φ (latPt R x) ^ 2 / R ^ d := by positivity
    rw [abs_le]; constructor <;> linarith
  rw [← Finset.sum_sdiff hXS]
  linarith

end HubbardCoexistence.Phys.Droplet
