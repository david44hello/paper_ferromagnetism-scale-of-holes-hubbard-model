-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Boxes
public import HubbardCoexistence.Phys.FreeDomain.Interp
public import HubbardCoexistence.Phys.FreeDomain.Domain
import Mathlib

/-! # The free-domain bound on the lattice (Section 6.2) -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators
open MeasureTheory

/-- `min_{r > 0} (λ_1(B_r) + a |B_r|)` for a general density `a`. -/
def ballConst (d : ℕ) (a : ℝ) : ℝ :=
  sInf ((fun r : ℝ => dirichletEig 1 (Metric.ball (0 : Space d) r) +
    a * (volume (Metric.ball (0 : Space d) r)).toReal) '' Set.Ioi 0)

/-- Sites within sup-distance two of `B`. -/
def thicken {d : ℕ} (B : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  B.biUnion fun x => Fintype.piFinset fun j => Finset.Icc (x j - 2) (x j + 2)

/-- Dirichlet eigenvalues of balls scale like `r^{-2}`, are finite and positive, and the minimum
defining `ballConst` is positive and attained. -/
theorem ball_scaling (d : ℕ) (hd : 1 ≤ d) (k : ℕ) (hk : 1 ≤ k) (r : ℝ) (hr : 0 < r) :
    dirichletEig k (Metric.ball (0 : Space d) r) =
      dirichletEig k (Metric.ball (0 : Space d) 1) / r ^ 2 :=
  FreeDomain.eig_ball_scaling k r hr

theorem ball_eig_pos (d : ℕ) (hd : 1 ≤ d) (k : ℕ) (hk : 1 ≤ k) :
    0 < dirichletEig k (Metric.ball (0 : Space d) 1) :=
  FreeDomain.eig_unit_ball_pos hd k hk

/-- The ball energy as an explicit function of the radius. -/
private theorem ball_energy_eq (d : ℕ) (hd : 1 ≤ d) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    dirichletEig 1 (Metric.ball (0 : Space d) r) +
        a * (volume (Metric.ball (0 : Space d) r)).toReal =
      dirichletEig 1 (Metric.ball (0 : Space d) 1) / r ^ 2 +
        a * (volume (Metric.ball (0 : Space d) 1)).toReal * r ^ d := by
  rw [ball_scaling d hd 1 le_rfl r hr, FreeDomain.volume_ball_toReal hd hr.le]
  ring

theorem ballConst_attained (d : ℕ) (hd : 1 ≤ d) (a : ℝ) (ha : 0 < a) :
    0 < ballConst d a ∧ ∃ r : ℝ, 0 < r ∧
      dirichletEig 1 (Metric.ball (0 : Space d) r) +
        a * (volume (Metric.ball (0 : Space d) r)).toReal = ballConst d a := by
  have hl := ball_eig_pos d hd 1 le_rfl
  have hv := FreeDomain.volume_unit_ball_pos (d := d)
  obtain ⟨r, hr, hmin⟩ := FreeDomain.scalar_min hl (mul_pos ha hv) hd
  have hC : dirichletEig 1 (Metric.ball (0 : Space d) r) +
      a * (volume (Metric.ball (0 : Space d) r)).toReal = ballConst d a := by
    unfold ballConst
    symm
    apply IsLeast.csInf_eq
    refine ⟨⟨r, hr, rfl⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [ball_energy_eq d hd a hr, ball_energy_eq d hd a hs]
    exact hmin s hs
  refine ⟨?_, r, hr, hC⟩
  rw [← hC, ball_energy_eq d hd a hr]
  positivity

private theorem ballConst_le (d : ℕ) (hd : 1 ≤ d) (a : ℝ) (ha : 0 < a) {r : ℝ} (hr : 0 < r) :
    ballConst d a ≤ dirichletEig 1 (Metric.ball (0 : Space d) r) +
      a * (volume (Metric.ball (0 : Space d) r)).toReal := by
  refine csInf_le ⟨0, ?_⟩ ⟨r, hr, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  exact add_nonneg (FreeDomain.dirichletEig_nonneg le_rfl _)
    (mul_nonneg ha.le ENNReal.toReal_nonneg)

/-- The ball constant for a ball of radius `r` seen on the scale `R`. -/
private theorem ballConst_le_scaled (d : ℕ) (hd : 1 ≤ d) (a : ℝ) (ha : 0 < a) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) :
    ballConst d a ≤ R ^ 2 * dirichletEig 1 (Metric.ball (0 : Space d) r) +
      a * ((volume (Metric.ball (0 : Space d) r)).toReal / R ^ d) := by
  refine (ballConst_le d hd a ha (div_pos hr hR)).trans (le_of_eq ?_)
  rw [ball_scaling d hd 1 le_rfl _ (div_pos hr hR), ball_scaling d hd 1 le_rfl r hr,
    FreeDomain.volume_ball_toReal hd (div_pos hr hR).le, FreeDomain.volume_ball_toReal hd hr.le,
    div_pow, div_pow]
  field_simp

/-- Last step: absorb the mass defect `θ` and the volume defect `ν`. -/
private theorem absorb {C L E b θ ν η m : ℝ} (hL : 0 ≤ L) (hE : 0 ≤ E) (hb : 0 ≤ b) (hC : 0 < C)
    (hθ : 0 ≤ θ) (hν : 0 ≤ ν) (hm : 1 - θ ≤ m) (h1 : L * m ≤ E) (h2 : C ≤ L + b + ν)
    (h3 : ν ≤ η / 2) (h4 : C * θ ≤ η / 2) : C - η ≤ E + b := by
  have h5 : L * (1 - θ) ≤ E := (mul_le_mul_of_nonneg_left hm hL).trans h1
  rcases le_total L C with h | h
  · have := mul_le_mul_of_nonneg_right h hθ
    nlinarith
  · rcases le_total θ 1 with h6 | h6
    · have := mul_le_mul_of_nonneg_right h (sub_nonneg.2 h6)
      nlinarith
    · nlinarith

/-- Choice of the truncation height and of the tolerances. -/
private theorem choose_params {C a K η : ℝ} (hC : 0 < C) (ha : 0 < a) (hK : 0 ≤ K) (hη : 0 < η) :
    ∃ θ t ε R₀ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ C * θ ≤ η / 2 ∧ 0 < t ∧ t ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
      1 ≤ R₀ ∧ t * (5 + 4 * (C / a)) ≤ θ / 3 ∧ ε ≤ θ / 3 ∧ a * (ε + 4 * ε / t ^ 2) ≤ η / 2 ∧
      K * C ≤ θ / 3 * R₀ := by
  have hθ : 0 < min (1 / 2) (η / (2 * C)) := lt_min (by norm_num) (by positivity)
  set θ := min (1 / 2) (η / (2 * C)) with hθd
  have hCa : 0 < C / a := by positivity
  have ht : 0 < θ / 3 / (5 + 4 * (C / a)) := by positivity
  set t := θ / 3 / (5 + 4 * (C / a)) with htd
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have ht5 : t * (5 + 4 * (C / a)) = θ / 3 := by rw [htd]; field_simp
  have hq : 0 < η / 2 / (a * (1 + 4 / t ^ 2)) := by positivity
  refine ⟨θ, t, min (θ / 3) (η / 2 / (a * (1 + 4 / t ^ 2))), 3 * (K * C) / θ + 1, hθ, hθ1, ?_, ht,
    ?_, lt_min (by positivity) hq, ?_, ?_, ht5.le, min_le_left _ _, ?_, ?_⟩
  · have := min_le_right (1 / 2) (η / (2 * C))
    rw [← hθd, le_div_iff₀ (by positivity)] at this
    linarith
  · nlinarith [mul_pos ht hCa]
  · exact (min_le_left _ _).trans (by linarith)
  · have : 0 ≤ 3 * (K * C) / θ := by positivity
    linarith
  · have h1 := min_le_right (θ / 3) (η / 2 / (a * (1 + 4 / t ^ 2)))
    rw [le_div_iff₀ (by positivity)] at h1
    calc _ = min (θ / 3) (η / 2 / (a * (1 + 4 / t ^ 2))) * (a * (1 + 4 / t ^ 2)) := by ring
      _ ≤ _ := h1
  · have : θ / 3 * (3 * (K * C) / θ + 1) = K * C + θ / 3 := by field_simp
    rw [this]; linarith

private theorem mem_thicken {d : ℕ} {B : Finset (Fin d → ℤ)} {y z : Fin d → ℤ} (hy : y ∈ B)
    (h : ∀ j, |z j - y j| ≤ 2) : z ∈ thicken B := by
  unfold thicken
  rw [Finset.mem_biUnion]
  refine ⟨y, hy, Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 ?_⟩
  have := abs_le.1 (h j)
  constructor <;> linarith [this.1, this.2]

/-- The mass left after truncation, in units of `R^d`. -/
private theorem mass_defect {C a θ t ε μ b' : ℝ} (hθ1 : θ ≤ 1 / 2) (ht : 0 < t)
    (ht1 : t ≤ 1) (hε1 : ε ≤ 1) (h1 : t * (5 + 4 * (C / a)) ≤ θ / 3)
    (h2 : ε ≤ θ / 3) (hμ : 1 - θ / 3 ≤ μ) (hb : b' ≤ C / a + ε) :
    1 - θ ≤ (1 - t) * (μ - ε) - 4 * t * b' := by
  have h3 : (1 - t) * (1 - θ / 3 - θ / 3) ≤ (1 - t) * (μ - ε) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h4 : t * b' ≤ t * (C / a + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.le
  nlinarith [mul_nonneg ht.le (by linarith : (0 : ℝ) ≤ 1 / 2 - θ)]

/-- Lattice form of the free-domain inequality with leakage. A unit lattice function almost supported in
a finite set `B` with small surface costs at least the ball constant, on the scale `R`. The only outside
input is the Faber--Krahn inequality. -/
theorem lattice_free_domain (d : ℕ) (hd : 1 ≤ d) (hFK : FaberKrahn d) (a : ℝ) (ha : 0 < a) :
    ∀ η : ℝ, 0 < η → ∃ ε R₀ : ℝ, 0 < ε ∧ 0 < R₀ ∧
      ∀ (R : ℝ) (v : (Fin d → ℤ) →₀ ℝ) (B : Finset (Fin d → ℤ)), R₀ ≤ R →
        (∑ x ∈ v.support, v x ^ 2) = 1 → (∑ x ∈ v.support \ B, v x ^ 2) ≤ ε →
        ((thicken B).card : ℝ) ≤ B.card + ε * R ^ d →
        ballConst d a - η ≤ R ^ 2 * latEnergy v + a * B.card / R ^ d := by
  intro η hη
  obtain ⟨hC, -⟩ := ballConst_attained d hd a ha
  obtain ⟨K, hK, hmass⟩ := FreeDomain.interp_mass_ge d
  obtain ⟨θ, t, ε, R₀, hθ, hθ1, hCθ, ht, ht1, hε, hε1, hR₀, hp1, hp2, hp3, hp4⟩ :=
    choose_params hC ha hK hη
  refine ⟨ε, R₀, hε, by linarith, fun R v B hR hv hleak hthick => ?_⟩
  set C := ballConst d a
  have hR1 : 1 ≤ R := hR₀.trans hR
  have hR0 : 0 < R := by linarith
  have hRd : 0 < R ^ d := by positivity
  have hE0 := FreeDomain.latEnergy_nonneg v
  set E := latEnergy v
  have hRE : 0 ≤ R ^ 2 * E := by positivity
  have hb0 : 0 ≤ a * B.card / R ^ d := by positivity
  -- large energy or large volume: nothing to prove
  by_cases hbig1 : C ≤ R ^ 2 * E
  · linarith
  by_cases hbig2 : C ≤ a * B.card / R ^ d
  · linarith
  push Not at hbig1 hbig2
  set b : ℝ := B.card / R ^ d with hb
  have hab : a * B.card / R ^ d = a * b := by rw [hb]; ring
  rw [hab] at hbig2 hb0 ⊢
  have hbC : b ≤ C / a := by rw [le_div_iff₀ ha]; linarith
  set b' : ℝ := (thicken B).card / R ^ d with hb'
  have hb'b : b' ≤ b + ε := by
    rw [hb', div_le_iff₀ hRd, add_mul, hb, div_mul_cancel₀ _ hRd.ne']
    exact hthick
  -- the interpolation has almost full mass
  have hμ : 1 - θ / 3 ≤ l2Mass (FreeDomain.interp v) := by
    have h1 := hmass v
    rw [hv] at h1
    have h2 : K * E ≤ θ / 3 := by
      have h3 : K * (R ^ 2 * E) ≤ K * C := mul_le_mul_of_nonneg_left hbig1.le hK
      have h4 : θ / 3 * R₀ ≤ θ / 3 * R ^ 2 := by
        have : R₀ ≤ R ^ 2 := hR.trans (by nlinarith)
        gcongr
      have h5 : K * E * R ^ 2 ≤ θ / 3 * R ^ 2 := by linarith
      exact le_of_mul_le_mul_right h5 (by positivity)
    linarith
  set μ := l2Mass (FreeDomain.interp v)
  have hm := mass_defect hθ1 ht ht1 hε1 hp1 hp2 hμ (hb'b.trans (by linarith))
  -- the truncated domain
  have hU := FreeDomain.interp_contDiff v
  have hUc := FreeDomain.interp_hasCompactSupport v
  have hPv := FreeDomain.cellUnion_volume (thicken B)
  have hPt : volume (FreeDomain.cellUnion (thicken B)) ≠ ⊤ :=
    (hPv.trans_lt (ENNReal.natCast_lt_top _)).ne
  have hPr : (volume (FreeDomain.cellUnion (thicken B))).toReal ≤ (thicken B).card := by
    simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hPv
  have hout := (FreeDomain.interp_outside v (B := B) (B' := thicken B)
    fun y hy z h => mem_thicken hy h).trans hleak
  have hρ : Real.sqrt (R ^ d) ^ 2 = R ^ d := Real.sq_sqrt hRd.le
  have hmeq : (1 - t) * Real.sqrt (R ^ d) ^ 2 * (μ - ε) - 4 * t * (thicken B).card =
      R ^ d * ((1 - t) * (μ - ε) - 4 * t * b') := by
    rw [hρ, hb']; field_simp
  obtain ⟨r, hr, hrv, hrE⟩ := FreeDomain.domain_bound hd hFK hU hUc (ρ := Real.sqrt (R ^ d))
    (p := (thicken B).card) (l := ε) ht ht1 (FreeDomain.cellUnion_measurable _) hPt hPr hout
    (by rw [hmeq]; exact mul_pos hRd (by linarith))
  rw [hmeq, hρ] at hrE
  rw [hρ] at hrv
  have hlam := FreeDomain.dirichletEig_nonneg (d := d) le_rfl (Metric.ball (0 : Space d) r)
  set lam := dirichletEig 1 (Metric.ball (0 : Space d) r)
  set m := (1 - t) * (μ - ε) - 4 * t * b'
  have hlE : lam * m ≤ E := by
    have h1 : R ^ d * (lam * m) ≤ R ^ d * E := by
      calc _ = lam * (R ^ d * m) := by ring
        _ ≤ _ := hrE
        _ ≤ _ := mul_le_mul_of_nonneg_left (FreeDomain.interp_energy_le v) hRd.le
    exact le_of_mul_le_mul_left h1 hRd
  have hvol : (volume (Metric.ball (0 : Space d) r)).toReal / R ^ d ≤ b + (ε + 4 * ε / t ^ 2) := by
    calc _ ≤ ((thicken B).card + 4 * R ^ d * ε / t ^ 2) / R ^ d := by gcongr
      _ = b' + 4 * ε / t ^ 2 := by rw [hb']; field_simp
      _ ≤ _ := by linarith
  have hscaled := ballConst_le_scaled d hd a ha hr hR0
  refine absorb (L := R ^ 2 * lam) (ν := a * (ε + 4 * ε / t ^ 2)) (θ := θ) (m := m)
    (by positivity) hRE hb0 hC hθ.le (by positivity) hm ?_ ?_ hp3 hCθ
  · calc _ = R ^ 2 * (lam * m) := by ring
      _ ≤ _ := by gcongr
  · have := mul_le_mul_of_nonneg_left hvol ha.le
    linarith

end HubbardCoexistence.Phys
