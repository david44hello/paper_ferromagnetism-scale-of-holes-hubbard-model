-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.DropletState
public import HubbardCoexistence.Phys.DropletKinetic
import Mathlib

/-!
# Stability of the one-vacancy energy in a cube (Proposition 6.2)

The lower bound `one_hole_box` at the length scale `t R` bounds the combination
`t^(d+2) κ + E` of the scaled kinetic cost `κ` and the scaled exchange cost `E` of an ensemble. A ratio
`t < 1` gives the upper bound for `κ` in `DropletKinetic`; a ratio `t > 1` gives the lower bound here. The
sum `κ + E` is almost the one-hole constant, so `E` is then almost the exchange share of the optimal ball.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators
open MeasureTheory

namespace OneHoleStability

open DropletKinetic

/-- Scaled kinetic cost of a one-vacancy ensemble. -/
def kinCost {d k : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (R : ℝ)
    (s : SignRule {x // x ∈ ctrCube d k}) (ψ : TJConf {x // x ∈ ctrCube d k} → H) : ℝ :=
  R ^ 2 * (qf (tjHopMat s (regionGraph (ctrCube d k))) ψ + 2 * d)

/-- Scaled exchange cost of an ensemble. -/
def exCost {d k : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (R : ℝ)
    (ψ : TJConf {x // x ∈ ctrCube d k} → H) : ℝ :=
  (exMax (regionGraph (ctrCube d k)) - qf (exchangeMat (regionGraph (ctrCube d k))) ψ) / R ^ d

lemma exCost_eq {d : ℕ} {R : ℝ} (hR : 0 < R) (Y : ℝ) : R ^ 2 * ((R ^ (d + 2))⁻¹ * Y) = Y / R ^ d := by
  rw [pow_add]
  field_simp

section Cube

variable {d k : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The scaled energy excess is at least the sum of the two costs. -/
lemma cost_le {R : ℝ} (hR : 0 < R) (s : SignRule {x // x ∈ ctrCube d k})
    (ψ : TJConf {x // x ∈ ctrCube d k} → H) :
    kinCost R s ψ + exCost R ψ ≤
      R ^ 2 * (qf (tjMat s (regionGraph (ctrCube d k)) (R ^ (d + 2))⁻¹) ψ -
        eTJ (regionGraph (ctrCube d k)) (R ^ (d + 2))⁻¹ 0 + 2 * d) := by
  unfold kinCost exCost
  rw [← exCost_eq hR, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (by linarith [le_excess s (regionGraph (ctrCube d k)) (R ^ (d + 2))⁻¹ ψ]) (sq_nonneg R)

/-- The energy excess of the cube at the scale `t R`, bounded by the two costs at the scale `R`. -/
lemma le_cost {t R : ℝ} (ht : 0 < t) (hR : 0 < R) (s : SignRule {x // x ∈ ctrCube d k})
    {ψ : TJConf {x // x ∈ ctrCube d k} → H} (hψ : SuppOn (fun η => (holes η).card = 1) ψ)
    (h1 : nsq ψ = 1) :
    t ^ d * ((t * R) ^ 2 *
        openExcess (latBox (0 : Fin d → ℤ) fun _ => 2 * k + 1) ((t * R) ^ (d + 2))⁻¹) ≤
      t ^ (d + 2) * kinCost R s ψ + exCost R ψ := by
  have hup := excess_le s (regionGraph (ctrCube d k)) (J := ((t * R) ^ (d + 2))⁻¹) (by positivity) hψ h1
  unfold openExcess kinCost exCost
  rw [← eTJ_ctrCube, ← eTJ_ctrCube, ← exCost_eq hR, pow_add t d 2, ← rescale ht hR]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

end Cube

/-- The lower bound for the two costs at a fixed ratio `t ≤ 2` of the scales. -/
lemma cost_lower (d : ℕ) (hd : 2 ≤ d) (hFK : FaberKrahn d) (M : ℕ) {t : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧
      ∀ (n k : ℕ) (R : ℝ) (s : SignRule {x // x ∈ ctrCube d k})
        (ψ : TJConf {x // x ∈ ctrCube d k} → EuclideanSpace ℝ (Fin n)),
        R₀ ≤ R → R ≤ k → (k : ℝ) ≤ M * R → SuppOn (fun η => (holes η).card = 1) ψ → nsq ψ = 1 →
        t ^ d * (oneHoleConst d - η) ≤ t ^ (d + 2) * kinCost R s ψ + exCost R ψ := by
  obtain ⟨R₁, hR₁, hbox⟩ := one_hole_box d hd hFK ⌈(2 * M + 1) / t⌉₊ η hη
  refine ⟨max 1 (R₁ / t), le_max_left _ _, fun n k R s ψ hR hk hkM hψ h1 => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have htR : R₁ ≤ t * R := by
    have := (le_max_right _ _).trans hR
    rwa [div_le_iff₀ ht0, mul_comm] at this
  have hm1 : t * R ≤ ((2 * k + 1 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hm2 : ((2 * k + 1 : ℕ) : ℝ) ≤ (⌈(2 * M + 1) / t⌉₊ : ℕ) * (t * R) := by
    have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil ((2 * (M : ℝ) + 1) / t)) (mul_pos ht0 hR0).le
    have h3 : (2 * (M : ℝ) + 1) / t * (t * R) = (2 * M + 1) * R := by field_simp
    rw [h3] at h2
    push_cast
    linarith
  exact (mul_le_mul_of_nonneg_left (hbox (t * R) (2 * k + 1) htR hm1 hm2) (by positivity)).trans
    (le_cost ht0 hR0 s hψ h1)

/-- The two bounds of `cost_lower` with a ratio above one: the kinetic cost is almost the eigenvalue. -/
lemma two_scales_lower {κ E C lam T q δ : ℝ} (hq : 1 < q) (hT : 1 ≤ T) (h1 : κ + E ≤ C + δ)
    (h2 : T * (C - δ) ≤ T * q * κ + E) (h3 : (C - lam) * (1 - T) ≤ lam / q - lam) :
    lam / q - (1 + T) * δ / (T * q - 1) ≤ κ := by
  have hpos : 0 < T * q - 1 := by nlinarith
  have e1 : lam / q * (T * q) = lam * T := by field_simp
  have h4 : lam / q * (T * q - 1) - (1 + T) * δ ≤ κ * (T * q - 1) := by nlinarith
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpos]
  linarith

/-- A ratio of scales above one that changes the eigenvalue by at most `η`. -/
lemma exists_ratio {lam η : ℝ} (hl : 0 < lam) (hη : 0 < η) :
    ∃ t : ℝ, 1 < t ∧ t ≤ 2 ∧ lam - η ≤ lam / t ^ 2 := by
  have hm : 0 < min 1 (η / lam) := lt_min one_pos (by positivity)
  have ht2 : Real.sqrt (1 + min 1 (η / lam)) ^ 2 = 1 + min 1 (η / lam) := Real.sq_sqrt (by linarith)
  have hle : min 1 (η / lam) ≤ 1 := min_le_left _ _
  refine ⟨Real.sqrt (1 + min 1 (η / lam)), ?_, ?_, ?_⟩
  · rw [Real.lt_sqrt zero_le_one]
    linarith
  · rw [Real.sqrt_le_left (by norm_num)]
    linarith
  · have h1 : lam * min 1 (η / lam) ≤ η := by
      have := mul_le_mul_of_nonneg_left (min_le_right 1 (η / lam)) hl.le
      rwa [mul_div_cancel₀ _ hl.ne'] at this
    rw [ht2, le_div_iff₀ (by linarith)]
    nlinarith

/-- A one-vacancy ensemble with almost the optimal energy has at least almost the kinetic energy of the
ground mode of the optimal ball. -/
lemma kinetic_lower (d : ℕ) (hd : 2 ≤ d) (hFK : FaberKrahn d) (r : ℝ) (hr : 0 < r)
    (hopt : dropletEnergy d r = oneHoleConst d) (M : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ 1 ≤ R₀ ∧
      ∀ (n k : ℕ) (R : ℝ) (s : SignRule {x // x ∈ ctrCube d k})
        (ψ : TJConf {x // x ∈ ctrCube d k} → EuclideanSpace ℝ (Fin n)),
        R₀ ≤ R → R ≤ k → (k : ℝ) ≤ M * R → SuppOn (fun η => (holes η).card = 1) ψ → nsq ψ = 1 →
        kinCost R s ψ + exCost R ψ ≤ oneHoleConst d + δ →
        dirichletEig 1 (Metric.ball (0 : Space d) r) - η ≤ kinCost R s ψ := by
  obtain ⟨t, ht1, ht2, hlt⟩ := exists_ratio (eig_pos (by omega : 1 ≤ d) hr) (half_pos hη)
  have ht0 : 0 < t := by linarith
  have hT : 1 ≤ t ^ d := one_le_pow₀ ht1.le
  have hq : 1 < t ^ 2 := one_lt_pow₀ ht1 two_ne_zero
  have hgap : 0 < t ^ d * t ^ 2 - 1 := by nlinarith
  set δ : ℝ := η / 2 * (t ^ d * t ^ 2 - 1) / (1 + t ^ d) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨R₀, hR₀, hlow⟩ := cost_lower d hd hFK M ht0 ht2 hδ
  refine ⟨δ, R₀, hδ, hR₀, fun n k R s ψ hR hk hkM hψ h1 hen => ?_⟩
  have h2 := hlow n k R s ψ hR hk hkM hψ h1
  rw [pow_add] at h2
  have h3 := two_scales_lower hq hT hen h2 (exchange_share (by omega) hr ht0 hopt)
  have h4 : (1 + t ^ d) * δ / (t ^ d * t ^ 2 - 1) = η / 2 := by
    rw [hδdef]
    field_simp
  rw [h4] at h3
  linarith

end OneHoleStability

open OneHoleStability

/-- A one-vacancy ensemble on a cube with almost minimal energy and its vacancy in the optimal ball has the
vacancy density of the ground mode, and its kinetic and exchange costs are almost those of the ball. -/
theorem one_hole_stability (d : ℕ) (hd : 2 ≤ d) (hFK : FaberKrahn d) (r : ℝ) (hr : 0 < r)
    (hopt : dropletEnergy d r = oneHoleConst d) (φ : Space d → ℝ) (hφ : IsGroundMode r φ) (M : ℕ)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧
      ∀ (n k : ℕ) (R : ℝ) (s : SignRule {x // x ∈ ctrCube d k})
        (ψ : TJConf {x // x ∈ ctrCube d k} → EuclideanSpace ℝ (Fin n)),
        R₀ ≤ R → (r + 1) * R ≤ k → (k : ℝ) ≤ M * R → IsDropletState R r δ ψ →
        R ^ 2 * (qf (tjMat s (regionGraph (ctrCube d k)) (R ^ (d + 2))⁻¹) ψ -
            eTJ (regionGraph (ctrCube d k)) (R ^ (d + 2))⁻¹ 0 + 2 * d) ≤ oneHoleConst d + δ →
        ∑ x ∈ ctrCube d k, |cubeProb ψ x -
            φ (WithLp.toLp 2 fun j => (x j : ℝ) / R) ^ 2 / R ^ d| ≤ η ∧
          |R ^ 2 * (qf (tjHopMat s (regionGraph (ctrCube d k))) ψ + 2 * d) -
              dirichletEig 1 (Metric.ball (0 : Space d) r)| ≤ η ∧
          |(exMax (regionGraph (ctrCube d k)) - qf (exchangeMat (regionGraph (ctrCube d k))) ψ) / R ^ d -
              exchangeDensity d * (volume (Metric.ball (0 : Space d) r)).toReal| ≤ η := by
  have hη2 : 0 < η / 2 := half_pos hη
  obtain ⟨δ₁, R₁, hδ₁, -, hstate⟩ := droplet_state d hd r hr φ hφ M η hη
  obtain ⟨δ₂, R₂, hδ₂, -, hkin⟩ :=
    droplet_kinetic d hd hFK r hr hopt M (min δ₁ (η / 2)) (lt_min hδ₁ hη2)
  obtain ⟨δ₃, R₃, hδ₃, -, hlow⟩ := kinetic_lower d hd hFK r hr hopt M (η / 2) hη2
  obtain ⟨R₄, hR₄, hsum⟩ := cost_lower d hd hFK M one_pos one_le_two hη2
  refine ⟨min (min δ₁ δ₂) (min δ₃ (η / 2)), max (max R₁ R₂) (max R₃ R₄), by positivity,
    lt_max_of_lt_right (lt_max_of_lt_right (one_pos.trans_le hR₄)),
    fun n k R s ψ hR hk hkM hψ hen => ?_⟩
  have m1 : min (min δ₁ δ₂) (min δ₃ (η / 2)) ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : min (min δ₁ δ₂) (min δ₃ (η / 2)) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : min (min δ₁ δ₂) (min δ₃ (η / 2)) ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have m4 : min (min δ₁ δ₂) (min δ₃ (η / 2)) ≤ η / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have g1 : R₁ ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have g2 : R₂ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have g3 : R₃ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have g4 : R₄ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hR0 : 0 < R := by linarith
  have hRk : R ≤ k := by nlinarith
  obtain ⟨hsupp, hnorm, hvac⟩ := hψ
  have k1 := hkin n k R s ψ g2 hk hkM ⟨hsupp, hnorm, hvac.trans m2⟩ (hen.trans (by linarith))
  have hcost := (cost_le hR0 s ψ).trans hen
  have k2 := hlow n k R s ψ g3 hRk hkM hsupp hnorm (hcost.trans (by linarith))
  have k3 := hsum n k R s ψ g4 hRk hkM hsupp hnorm
  rw [one_pow, one_pow, one_mul, one_mul] at k3
  refine ⟨(hstate n k R s ψ g1 hk hkM ⟨hsupp, hnorm, hvac.trans m1⟩
    (k1.trans (by linarith [min_le_left δ₁ (η / 2)]))).1, ?_, ?_⟩
  · have := min_le_right δ₁ (η / 2)
    unfold kinCost at k2
    rw [abs_le]
    constructor <;> linarith
  · have := min_le_right δ₁ (η / 2)
    rw [← hopt] at hcost k3
    unfold dropletEnergy kinCost exCost at hcost k3
    unfold kinCost at k2
    rw [abs_le]
    constructor <;> linarith

end HubbardCoexistence.Phys
