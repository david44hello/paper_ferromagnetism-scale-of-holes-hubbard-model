-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Droplet
public import HubbardCoexistence.Phys.OneHoleBox
import HubbardCoexistence.Phys.BallTrial.Region
import HubbardCoexistence.Phys.OneHoleBox.State
import HubbardCoexistence.Phys.TorusBox
import Mathlib

/-!
# The kinetic energy of an optimal droplet

The lower bound for the one-vacancy energy holds at every length scale. Used at the scale `t R` with `t`
slightly below one, that is, at the slightly larger coupling `J / t^(d+2)`, it bounds the exchange
part of the energy from below by almost its share in the optimal droplet energy. What is left for
the kinetic part is almost the first eigenvalue of the ball. This is a virial argument: neither the
position of the vacancy nor the shape of the droplet is needed.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace DropletKinetic

/-! ### The droplet energy under dilations -/

/-- The first eigenvalue of a ball is positive. -/
lemma eig_pos {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    0 < dirichletEig 1 (Metric.ball (0 : Space d) r) := by
  rw [ball_scaling d hd 1 le_rfl r hr]
  exact div_pos (ball_eig_pos d hd 1 le_rfl) (by positivity)

lemma eig_dilate {d : ℕ} (hd : 1 ≤ d) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    dirichletEig 1 (Metric.ball (0 : Space d) (t * r)) =
      dirichletEig 1 (Metric.ball (0 : Space d) r) / t ^ 2 := by
  rw [ball_scaling d hd 1 le_rfl r hr, ball_scaling d hd 1 le_rfl (t * r) (by positivity)]
  field_simp

lemma volume_dilate {d : ℕ} {r t : ℝ} (ht : 0 < t) :
    (volume (Metric.ball (0 : Space d) (t * r))).toReal =
      t ^ d * (volume (Metric.ball (0 : Space d) r)).toReal := by
  rw [Measure.addHaar_ball_mul_of_pos volume (0 : Space d) ht r, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]

lemma oneHoleConst_le {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) : oneHoleConst d ≤ dropletEnergy d r := by
  refine csInf_le ⟨0, ?_⟩ ⟨r, hr, rfl⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  exact add_nonneg (eig_pos hd hρ).le
    (mul_nonneg (exchange_density_tendsto d hd).2.le ENNReal.toReal_nonneg)

/-- The optimal ball compared with its dilation by `t`. -/
lemma exchange_share {d : ℕ} (hd : 1 ≤ d) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hopt : dropletEnergy d r = oneHoleConst d) :
    (oneHoleConst d - dirichletEig 1 (Metric.ball (0 : Space d) r)) * (1 - t ^ d) ≤
      dirichletEig 1 (Metric.ball (0 : Space d) r) / t ^ 2 -
        dirichletEig 1 (Metric.ball (0 : Space d) r) := by
  have h := oneHoleConst_le hd (mul_pos ht hr)
  rw [← hopt] at h ⊢
  unfold dropletEnergy at h ⊢
  rw [eig_dilate hd hr ht, volume_dilate ht] at h
  linarith

/-! ### The two energy bounds -/

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma qf_tjMat (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) (ψ : TJConf V → H) :
    qf (tjMat s G J) ψ = qf (tjHopMat s G) ψ - J * qf (exchangeMat G) ψ := by
  unfold tjMat
  rw [qf_sub_mat, qf_mul_mat]

/-- The one-vacancy excess of an ensemble is at least the excess of the graph, for any sign rule. -/
lemma excess_le (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] {J : ℝ} (hJ : 0 ≤ J)
    {ψ : TJConf V → H} (hψ : SuppOn (fun η => (holes η).card = 1) ψ) (h1 : nsq ψ = 1) :
    eTJ G J 1 - eTJ G J 0 ≤
      qf (tjHopMat s G) ψ + J * (exMax G - qf (exchangeMat G) ψ) := by
  have h2 := bot_mul_nsq_le (tjMat s G J) _ hψ
  rw [h1, mul_one, qf_tjMat, bot_tjMat_sign s (stdSign V)] at h2
  have h3 := BallTrial.neg_exMax_le G hJ
  unfold eTJ at h3 ⊢
  linarith

lemma le_excess (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) (ψ : TJConf V → H) :
    qf (tjHopMat s G) ψ + J * (exMax G - qf (exchangeMat G) ψ) ≤
      qf (tjMat s G J) ψ - eTJ G J 0 := by
  have h3 := OneHole.eTJ_zero_le G J
  rw [qf_tjMat]
  linarith

end Graph

/-- The centred cube is a translate of the cube with one corner at the origin. -/
lemma mem_ctrCube_iff {d k : ℕ} (x : Fin d → ℤ) :
    x ∈ ctrCube d k ↔ (fun j => x j + k) ∈ latBox (0 : Fin d → ℤ) fun _ => 2 * k + 1 := by
  unfold ctrCube latBox
  simp only [Fintype.mem_piFinset, Finset.mem_Ico, Pi.zero_apply]
  refine forall_congr' fun j => ?_
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma eTJ_ctrCube (d k : ℕ) (J : ℝ) (m : ℕ) :
    eTJ (regionGraph (ctrCube d k)) J m =
      eTJ (regionGraph (latBox (0 : Fin d → ℤ) fun _ => 2 * k + 1)) J m := by
  let e : {x // x ∈ ctrCube d k} ≃ {x // x ∈ latBox (0 : Fin d → ℤ) fun _ => 2 * k + 1} :=
    (Equiv.addRight (fun _ : Fin d => (k : ℤ))).subtypeEquiv fun x => mem_ctrCube_iff x
  refine TorusBox.eTJ_congr e _ _ (fun x y => ?_) J m
  change (∃ j, y.1 = x.1 + Pi.single j 1 ∨ x.1 = y.1 + Pi.single j 1) ↔
    ∃ j, y.1 + (fun _ => (k : ℤ)) = x.1 + (fun _ => (k : ℤ)) + Pi.single j 1 ∨
      x.1 + (fun _ => (k : ℤ)) = y.1 + (fun _ => (k : ℤ)) + Pi.single j 1
  refine exists_congr fun j => or_congr ?_ ?_ <;>
    rw [add_right_comm, add_left_inj]

/-! ### Two scales -/

/-- The energy `κ + E` is almost optimal, the energy at the smaller scale is not below the optimum, and
the exchange share is controlled: then `κ` is almost the eigenvalue `lam`. -/
lemma two_scales {κ E C lam T q δ : ℝ} (hT0 : 0 < T) (hT1 : T < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hδ : 0 ≤ δ) (h1 : κ + E ≤ C + δ) (h2 : T * (C - δ) ≤ T * q * κ + E)
    (h3 : (C - lam) * (1 - T) ≤ lam / q - lam) : κ ≤ lam / q + 2 * δ / (1 - T * q) := by
  have hTq : T * q < 1 := by nlinarith
  have hpos : 0 < 1 - T * q := by linarith
  have e1 : lam / q * (T * q) = lam * T := by field_simp
  have h4 : κ * (1 - T * q) ≤ lam / q * (1 - T * q) + 2 * δ := by nlinarith
  rw [← sub_le_iff_le_add', le_div_iff₀ hpos]
  linarith

/-- The energy at scale `t R`, in terms of the energies at scale `R`. -/
lemma rescale {d : ℕ} {t R : ℝ} (ht : 0 < t) (hR : 0 < R) (k Y : ℝ) :
    t ^ d * ((t * R) ^ 2 * (k + ((t * R) ^ (d + 2))⁻¹ * Y)) =
      t ^ d * t ^ 2 * (R ^ 2 * k) + R ^ 2 * ((R ^ (d + 2))⁻¹ * Y) := by
  rw [mul_pow t R (d + 2), pow_add t d 2]
  field_simp

end DropletKinetic

open DropletKinetic

/-- A one-vacancy ensemble with almost the optimal energy and its vacancy in the optimal ball has almost
the kinetic energy of the ground mode. -/
theorem droplet_kinetic (d : ℕ) (hd : 2 ≤ d) (hFK : FaberKrahn d) (r : ℝ) (hr : 0 < r)
    (hopt : dropletEnergy d r = oneHoleConst d) (M : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧
      ∀ (n k : ℕ) (R : ℝ) (s : SignRule {x // x ∈ ctrCube d k})
        (ψ : TJConf {x // x ∈ ctrCube d k} → EuclideanSpace ℝ (Fin n)),
        R₀ ≤ R → (r + 1) * R ≤ k → (k : ℝ) ≤ M * R → IsDropletState R r δ ψ →
        R ^ 2 * (qf (tjMat s (regionGraph (ctrCube d k)) (R ^ (d + 2))⁻¹) ψ -
            eTJ (regionGraph (ctrCube d k)) (R ^ (d + 2))⁻¹ 0 + 2 * d) ≤ oneHoleConst d + δ →
        R ^ 2 * (qf (tjHopMat s (regionGraph (ctrCube d k))) ψ + 2 * d) ≤
          dirichletEig 1 (Metric.ball (0 : Space d) r) + η := by
  have hd1 : 1 ≤ d := by omega
  set lam := dirichletEig 1 (Metric.ball (0 : Space d) r) with hlam
  have hlam0 : 0 < lam := eig_pos hd1 hr
  -- the ratio of the two scales
  set t : ℝ := Real.sqrt (lam / (lam + η / 2)) with htdef
  have hq0 : 0 < lam / (lam + η / 2) := by positivity
  have ht2 : t ^ 2 = lam / (lam + η / 2) := Real.sq_sqrt hq0.le
  have hq1 : lam / (lam + η / 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have ht0 : 0 < t := Real.sqrt_pos.mpr hq0
  have ht1 : t < 1 := by nlinarith
  have hT0 : 0 < t ^ d := pow_pos ht0 d
  have hT1 : t ^ d < 1 := pow_lt_one₀ ht0.le ht1 (by omega)
  have hlt : lam / t ^ 2 = lam + η / 2 := by
    rw [ht2]
    field_simp
  have hgap : 0 < 1 - t ^ d * t ^ 2 := by
    have : t ^ 2 < 1 := ht2 ▸ hq1
    nlinarith
  set δ : ℝ := η / 4 * (1 - t ^ d * t ^ 2) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨R₁, hR₁, hbox⟩ := one_hole_box d hd hFK ⌈(2 * M + 1) / t⌉₊ δ hδ
  refine ⟨δ, max 1 (R₁ / t), hδ, lt_max_of_lt_left one_pos, fun n k R s ψ hR hk hkM hψ hen => ?_⟩
  obtain ⟨hsupp, hnorm, -⟩ := hψ
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have htR : R₁ ≤ t * R := by
    have := (le_max_right _ _).trans hR
    rwa [div_le_iff₀ ht0, mul_comm] at this
  have htR0 : 0 < t * R := by positivity
  have hRk : R ≤ k := by nlinarith
  have hm1 : t * R ≤ ((2 * k + 1 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hm2 : ((2 * k + 1 : ℕ) : ℝ) ≤ (⌈(2 * M + 1) / t⌉₊ : ℕ) * (t * R) := by
    have h1 : (2 * (M : ℝ) + 1) / t ≤ (⌈(2 * (M : ℝ) + 1) / t⌉₊ : ℕ) := Nat.le_ceil _
    have h2 := mul_le_mul_of_nonneg_right h1 htR0.le
    have h3 : (2 * (M : ℝ) + 1) / t * (t * R) = (2 * M + 1) * R := by field_simp
    rw [h3] at h2
    push_cast
    linarith
  -- the energy at the smaller scale
  have hlow := hbox (t * R) (2 * k + 1) htR hm1 hm2
  unfold openExcess at hlow
  rw [← eTJ_ctrCube, ← eTJ_ctrCube] at hlow
  have hup := excess_le s (regionGraph (ctrCube d k)) (J := ((t * R) ^ (d + 2))⁻¹) (by positivity) hsupp
    hnorm
  have hat := le_excess s (regionGraph (ctrCube d k)) (R ^ (d + 2))⁻¹ ψ
  set hop := qf (tjHopMat s (regionGraph (ctrCube d k))) ψ
  set Y := exMax (regionGraph (ctrCube d k)) - qf (exchangeMat (regionGraph (ctrCube d k))) ψ
  have h1 : R ^ 2 * (hop + 2 * d) + R ^ 2 * ((R ^ (d + 2))⁻¹ * Y) ≤ oneHoleConst d + δ := by
    refine le_trans ?_ hen
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg R)
  have h2 : t ^ d * (oneHoleConst d - δ) ≤
      t ^ d * t ^ 2 * (R ^ 2 * (hop + 2 * d)) + R ^ 2 * ((R ^ (d + 2))⁻¹ * Y) := by
    rw [← rescale ht0 hR0]
    refine mul_le_mul_of_nonneg_left (le_trans hlow ?_) hT0.le
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have h3 := two_scales hT0 hT1 (by positivity) (ht2 ▸ hq1) hδ.le h1 h2
    (exchange_share hd1 hr ht0 hopt)
  refine h3.trans (le_of_eq ?_)
  rw [← hlam, hlt, hδdef]
  field_simp
  ring

end HubbardCoexistence.Phys
