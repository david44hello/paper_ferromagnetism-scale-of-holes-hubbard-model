-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Defs
public import HubbardFerro.Excess.LatticeJ
public import HubbardFerro.Total.Section3
public import HubbardFerro.Total.RetainedExcess
public import HubbardFerro.Holes.TraceNorm
public import HubbardFerro.Holes.CARAndDPP
public import HubbardFerro.Spins.Section43
public import HubbardFerro.Hubbard.Section44
public import HubbardFerro.Sec45.EveryDistance
public import HubbardCoexistence.Phys.LocalGauge
public import HubbardCoexistence.Phys.Bridge
public import HubbardCoexistence.Phys.PhaseMeasure
public import HubbardCoexistence.Phys.PhaseMeasure.Abstract
public import HubbardCoexistence.Phys.PhaseMeasure.Hopping
public import HubbardCoexistence.Phys.PhaseMeasure.Cells
public import HubbardCoexistence.Phys.PhaseMeasure.Window
public import HubbardCoexistence.Phys.PhaseCells
public import HubbardCoexistence.Phys.OpenPlaquette
public import HubbardCoexistence.Phys.DropletKinetic
public import HubbardPlane.Main.States
public import HubbardPlane.Limit.PairTerm
public import HubbardTexture.Main.States
public import HubbardDoping.Main.Bridge
public import HubbardDoping.Main.Infinite

import all HubbardFerro.Typical.Section41Front

/-!
# Section 4.1 Middle Helpers (Coupled Retained-Excess and Typical Windows Core)
-/

@[expose] public section

noncomputable section

namespace HubbardFerro.Assembly

open Filter Topology MeasureTheory HubbardCoexistence HubbardDoping
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ENNReal


/-! ## Module 4B: Coupled Retained-Excess Bound (2D & 3D) -/

section CoupledExcess

open HubbardDoping.Spin HubbardDoping.Body
open HubbardTexture (TorMom IsProj)
open scoped Matrix ComplexConjugate

/-- Unified complex-conjugated cell spinor `cbar` on `(ℤ / Lℤ)^d`. -/
private def cbarD {d L : ℕ} [NeZero L] (l : ℕ) (v : Site d L)
    (ω : Site d L → Label (Site d L)) (x : Site d L) (i : Fin 2) : ℂ :=
  conj (dirVec (ω (cellIdx l v x)).1 i)

/-- Unified chart `c + u` from `ℤ^d` to `(ℤ / Lℤ)^d`. -/
private def torChD {d L : ℕ} (c : Site d L) (u : Fin d → ℤ) : Site d L :=
  fun j => c j + ((u j : ℤ) : ZMod L)

/-- Unified integer box `∏ [0, m_j)` in `ℤ^d`. -/
private def boxZD {d : ℕ} (m : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j => Finset.Ico (0 : ℤ) (m j : ℤ)

/-- Unified flipped-site predicate `x ∈ (ω (cellIdx l v x)).2`. -/
private def FlippedD {d L : ℕ} [NeZero L] (l : ℕ) (v : Site d L)
    (ω : Site d L → Label (Site d L)) (x : Site d L) : Prop :=
  x ∈ (ω (cellIdx l v x)).2

private lemma dirVec_norm_sq_sum (z : Dir) : ∑ i : Fin 2, ‖dirVec z i‖ ^ 2 = 1 := by
  have h := dirVec_unit z
  have e : ip (dirVec z) (dirVec z) = ((∑ i : Fin 2, ‖dirVec z i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
    push_cast; ring
  rw [e] at h
  exact_mod_cast h

private lemma cbarD_norm_sq {d L : ℕ} [NeZero L] (l : ℕ) (v : Site d L)
    (ω : Site d L → Label (Site d L)) (x : Site d L) :
    ∑ i : Fin 2, ‖cbarD l v ω x i‖ ^ 2 = 1 := by
  have h : ∀ i : Fin 2, ‖cbarD l v ω x i‖ ^ 2 = ‖dirVec (ω (cellIdx l v x)).1 i‖ ^ 2 := fun i => by
    unfold cbarD; rw [Complex.norm_conj]
  simp_rw [h]
  exact dirVec_norm_sq_sum _

private lemma cbarD_ip {d L : ℕ} [NeZero L] (l : ℕ) (v : Site d L)
    (ω : Site d L → Label (Site d L)) (x : Site d L) :
    ip (cbarD l v ω x) (cbarD l v ω x) = 1 := by
  have h := cbarD_norm_sq l v ω x
  have e : ip (cbarD l v ω x) (cbarD l v ω x) = ((∑ i : Fin 2, ‖cbarD l v ω x i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
    push_cast; ring
  rw [e, h, Complex.ofReal_one]

private lemma torChD_inj {d L : ℕ} (c : Site d L) (m : Fin d → ℕ) (hm : ∀ j, m j ≤ L)
    {u u' : Fin d → ℤ} (hu : u ∈ boxZD m) (hu' : u' ∈ boxZD m) (h : torChD c u = torChD c u') :
    u = u' := by
  funext j
  have h1 : c j + ((u j : ℤ) : ZMod L) = c j + ((u' j : ℤ) : ZMod L) := congrFun h j
  have h3 : u j % (L : ℤ) = u' j % (L : ℤ) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).1 (add_left_cancel h1)
  have h4 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hu j)
  have h5 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hu' j)
  have h6 := hm j
  rwa [Int.emod_eq_of_lt h4.1 (by omega), Int.emod_eq_of_lt h5.1 (by omega)] at h3

/-- Gram matrix `Γ((x,a),(y,b)) = ∑_i ψ_i(x)_a * conj(ψ_i(y)_b)` on `Ω × Fin 2`. -/
private def gramMat {d N : ℕ} (Ω : Finset (Fin d → ℤ))
    (ψ : Fin N → (Fin d → ℤ) → Fin 2 → ℂ) :
    Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ :=
  Matrix.of fun ⟨x, a⟩ ⟨y, b⟩ => ∑ i : Fin N, ψ i x.1 a * star (ψ i y.1 b)

private lemma rankOneProj_eq_chiP (χ : Fin 2 → ℂ) : rankOneProj χ = HubbardPlane.chiP χ := by
  ext i j; rfl

private lemma rankOneProj_isProj {χ : Fin 2 → ℂ} (hχ : ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) :
    IsProj (rankOneProj χ) ∧ (rankOneProj χ).trace = 1 := by
  have hip : ip χ χ = 1 := by
    have e : ip χ χ = ((∑ i : Fin 2, ‖χ i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
      push_cast; ring
    rw [e, hχ, Complex.ofReal_one]
  rw [rankOneProj_eq_chiP]
  exact HubbardPlane.chiP_proj hip

private lemma gramMat_trace_re {d N : ℕ} (Ω : Finset (Fin d → ℤ))
    (ψ : Fin N → (Fin d → ℤ) → Fin 2 → ℂ) :
    (gramMat Ω ψ).trace.re = ∑ i : Fin N, ∑ x ∈ Ω, HubbardPlane.sq2 (ψ i x) := by
  rw [Matrix.trace, Fintype.sum_prod_type, Complex.re_sum]
  simp_rw [Complex.re_sum]
  have h1 : ∀ x : ↥Ω, (∑ a : Fin 2, (gramMat Ω ψ (x, a) (x, a)).re) =
      ∑ i : Fin N, HubbardPlane.sq2 (ψ i x.1) := fun x => by
    simp only [gramMat, Matrix.of_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold HubbardPlane.sq2
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [Matrix.diag_apply, h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_coe_sort Ω fun x => HubbardPlane.sq2 (ψ i x)

private lemma gramMat_admissible {d N : ℕ} (Ω : Finset (Fin d → ℤ))
    (χ : (Fin d → ℤ) → Fin 2 → ℂ) (ψ : Fin N → (Fin d → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x ∈ Ω, ∑ a : Fin 2, ‖χ x a‖ ^ 2 = 1)
    (hcarry : ∀ i x, x ∈ Ω → rankOneProj (χ x) *ᵥ ψ i x = ψ i x)
    (hpauli : ∀ φ : (Fin d → ℤ) → Fin 2 → ℂ,
      ∑ i : Fin N, ‖∑ x ∈ Ω, star (φ x) ⬝ᵥ ψ i x‖ ^ 2 ≤ ∑ x ∈ Ω, HubbardPlane.sq2 (φ x)) :
    IsAdmissibleGamma Ω χ (gramMat Ω ψ) := by
  let A : Matrix (↥Ω × Fin 2) (Fin N) ℂ := Matrix.of fun p i => ψ i p.1.1 p.2
  have hΓ_eq : gramMat Ω ψ = A * Aᴴ := by
    ext ⟨x, a⟩ ⟨y, b⟩
    simp [gramMat, A, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hΓ_psd : (gramMat Ω ψ).PosSemidef := by
    rw [hΓ_eq]
    simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Aᴴ
  have hP_herm : (projMat Ω χ).IsHermitian := by
    ext ⟨x, a⟩ ⟨y, b⟩
    simp only [Matrix.conjTranspose_apply, projMat, Matrix.of_apply, rankOneProj]
    by_cases h : y = x
    · subst h; simp [star_mul', star_star, mul_comm]
    · simp [h, Ne.symm h]
  have hsub_herm : (projMat Ω χ - gramMat Ω ψ).IsHermitian := hP_herm.sub hΓ_psd.isHermitian
  refine ⟨hΓ_psd, Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsub_herm, fun v => ?_⟩⟩
  let φ : (Fin d → ℤ) → Fin 2 → ℂ := fun x =>
    if hx : x ∈ Ω then rankOneProj (χ x) *ᵥ (fun a => v (⟨x, hx⟩, a)) else 0
  have hPv : star v ⬝ᵥ (projMat Ω χ) *ᵥ v = ((∑ x ∈ Ω, HubbardPlane.sq2 (φ x) : ℝ) : ℂ) := by
    have hmul : ∀ (x : ↥Ω) (a : Fin 2), ((projMat Ω χ) *ᵥ v) (x, a) = φ x.1 a := fun x a => by
      simp only [Matrix.mulVec, dotProduct, projMat, Matrix.of_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp only [↓reduceIte, φ, dite_eq_left x.2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · intro y _ hyx; simp [Ne.symm hyx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [dotProduct, Fintype.sum_prod_type, ← Finset.sum_coe_sort Ω, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hp := (rankOneProj_isProj (hχ x.1 x.2)).1
    have h1 : ∑ a : Fin 2, star v (x, a) * ((projMat Ω χ) *ᵥ v) (x, a) =
        star (fun a => v (x, a)) ⬝ᵥ rankOneProj (χ x.1) *ᵥ (fun a => v (x, a)) := by
      simp only [dotProduct, Pi.star_apply, hmul, φ, dite_eq_left x.2]
    have h2 : star (fun a => v (x, a)) ⬝ᵥ rankOneProj (χ x.1) *ᵥ (fun a => v (x, a)) =
        star (φ x.1) ⬝ᵥ φ x.1 := by
      have h3 : rankOneProj (χ x.1) *ᵥ (rankOneProj (χ x.1) *ᵥ (fun a => v (x, a))) =
          rankOneProj (χ x.1) *ᵥ (fun a => v (x, a)) := by rw [Matrix.mulVec_mulVec, hp.2]
      calc star (fun a => v (x, a)) ⬝ᵥ rankOneProj (χ x.1) *ᵥ (fun a => v (x, a))
          = star (fun a => v (x, a)) ⬝ᵥ rankOneProj (χ x.1) *ᵥ
              (rankOneProj (χ x.1) *ᵥ (fun a => v (x, a))) := by rw [h3]
        _ = star (rankOneProj (χ x.1) *ᵥ (fun a => v (x, a))) ⬝ᵥ
              (rankOneProj (χ x.1) *ᵥ (fun a => v (x, a))) := by
              rw [Matrix.star_mulVec, hp.1, Matrix.dotProduct_mulVec]
        _ = star (φ x.1) ⬝ᵥ φ x.1 := by simp [φ, x.2]
    rw [h1, h2]
    simp only [dotProduct, HubbardPlane.sq2, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      Complex.ofReal_sum, Complex.ofReal_pow]
  have hΓv : star v ⬝ᵥ (gramMat Ω ψ) *ᵥ v =
      ((∑ i : Fin N, ‖∑ x ∈ Ω, star (φ x) ⬝ᵥ ψ i x‖ ^ 2 : ℝ) : ℂ) := by
    have hinner : ∀ i : Fin N,
        (∑ x ∈ Ω, star (φ x) ⬝ᵥ ψ i x) = ∑ p : ↥Ω × Fin 2, star (v p) * ψ i p.1.1 p.2 := fun i => by
      rw [← Finset.sum_coe_sort Ω, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hp := (rankOneProj_isProj (hχ x.1 x.2)).1
      calc star (φ x.1) ⬝ᵥ ψ i x.1
          = star (rankOneProj (χ x.1) *ᵥ (fun a => v (x, a))) ⬝ᵥ ψ i x.1 := by simp [φ, x.2]
        _ = star (fun a => v (x, a)) ⬝ᵥ rankOneProj (χ x.1) *ᵥ ψ i x.1 := by
            rw [Matrix.star_mulVec, hp.1, Matrix.dotProduct_mulVec]
        _ = star (fun a => v (x, a)) ⬝ᵥ ψ i x.1 := by rw [hcarry i x.1 x.2]
        _ = ∑ a : Fin 2, star (v (x, a)) * ψ i x.1 a := rfl
    have hnorm : ∀ i : Fin N, ((‖∑ x ∈ Ω, star (φ x) ⬝ᵥ ψ i x‖ ^ 2 : ℝ) : ℂ) =
        (∑ p : ↥Ω × Fin 2, star (v p) * ψ i p.1.1 p.2) *
          (∑ q : ↥Ω × Fin 2, star (ψ i q.1.1 q.2) * v q) := fun i => by
      rw [hinner i, Complex.ofReal_pow, ← Complex.mul_conj']
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
    rw [Complex.ofReal_sum]
    simp_rw [hnorm]
    calc star v ⬝ᵥ (gramMat Ω ψ) *ᵥ v
        = ∑ p : ↥Ω × Fin 2, ∑ q : ↥Ω × Fin 2, ∑ i : Fin N,
            star (v p) * (ψ i p.1.1 p.2 * star (ψ i q.1.1 q.2)) * v q := by
          simp only [dotProduct, Matrix.mulVec, gramMat, Matrix.of_apply, Pi.star_apply,
            Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = ∑ i : Fin N, ∑ p : ↥Ω × Fin 2, ∑ q : ↥Ω × Fin 2,
            (star (v p) * ψ i p.1.1 p.2) * (star (ψ i q.1.1 q.2) * v q) := by
          rw [Finset.sum_comm]
          trans ∑ q : ↥Ω × Fin 2, ∑ i : Fin N, ∑ p : ↥Ω × Fin 2,
              (star (v p) * ψ i p.1.1 p.2) * (star (ψ i q.1.1 q.2) * v q)
          · refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin N, (∑ p : ↥Ω × Fin 2, star (v p) * ψ i p.1.1 p.2) *
            (∑ q : ↥Ω × Fin 2, star (ψ i q.1.1 q.2) * v q) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul_sum]
  rw [Matrix.sub_mulVec, dotProduct_sub, hPv, hΓv, ← Complex.ofReal_sub, Complex.le_def]
  exact ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; linarith [hpauli φ],
    by simp only [Complex.zero_im, Complex.ofReal_im]⟩

/-- Single-shift position-space evaluation of `momTrace (‖e^{ik·p} - 1‖^2) Ω (gramMat Ω ψ)`. -/
private lemma momTrace_shift_gramMat (d : Dim) {N : ℕ}
    (Ω : Finset (Fin d.toNat → ℤ)) (ψ : Fin N → (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (h0 : ∀ i x, x ∉ Ω → ψ i x = 0) (k : Fin d.toNat → ℤ) :
    momTrace (fun p : TorMom d.toNat => ‖(UnitAddTorus.mFourier k p : ℂ) - 1‖ ^ 2) Ω (gramMat Ω ψ) =
      ∑ i : Fin N, ∑' x : Fin d.toNat → ℤ, HubbardPlane.sq2 (ψ i (x + k) - ψ i x) := by
    have hnorm : ∀ p : TorMom d.toNat,
        ((‖(UnitAddTorus.mFourier k p : ℂ) - 1‖ ^ 2 : ℝ) : ℂ) =
          2 - UnitAddTorus.mFourier k p - UnitAddTorus.mFourier (-k) p := fun p => by
      have h1 : (UnitAddTorus.mFourier k p : ℂ) * UnitAddTorus.mFourier (-k) p = 1 := by
        rw [← UnitAddTorus.mFourier_add, add_neg_cancel, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply]
      rw [Complex.sq_norm, ← Complex.mul_conj, map_sub, map_one, ← UnitAddTorus.mFourier_neg]
      linear_combination h1
    have hpt : ∀ p : TorMom d.toNat,
        ‖(UnitAddTorus.mFourier k p : ℂ) - 1‖ ^ 2 *
          (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ b : Fin 2,
            UnitAddTorus.mFourier (y.1 - x.1) p * gramMat Ω ψ (x, b) (y, b)).re =
        (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ b : Fin 2,
          ((2 : ℂ) * UnitAddTorus.mFourier (y.1 - x.1) p -
            UnitAddTorus.mFourier (y.1 - x.1 + k) p -
            UnitAddTorus.mFourier (y.1 - x.1 + (-k)) p) * gramMat Ω ψ (x, b) (y, b)).re := by
      intro p
      rw [← Complex.re_ofReal_mul, hnorm p, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_add]
      ring
    have hint_c : Integrable (fun p : TorMom d.toNat =>
        ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ b : Fin 2,
          ((2 : ℂ) * UnitAddTorus.mFourier (y.1 - x.1) p -
            UnitAddTorus.mFourier (y.1 - x.1 + k) p -
            UnitAddTorus.mFourier (y.1 - x.1 + (-k)) p) * gramMat Ω ψ (x, b) (y, b)) volume := by
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y _ =>
        continuous_finset_sum _ fun b _ => ?_
      exact (((continuous_const.mul (UnitAddTorus.mFourier _).continuous).sub
        (UnitAddTorus.mFourier _).continuous).sub (UnitAddTorus.mFourier _).continuous).mul
        continuous_const
    have hcont_mF : ∀ m : Fin d.toNat → ℤ,
        Integrable (fun p : TorMom d.toNat => (UnitAddTorus.mFourier m p : ℂ)) volume := fun m =>
      (UnitAddTorus.mFourier m).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_eval :
        (∫ p : TorMom d.toNat, ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ b : Fin 2,
          ((2 : ℂ) * UnitAddTorus.mFourier (y.1 - x.1) p -
            UnitAddTorus.mFourier (y.1 - x.1 + k) p -
            UnitAddTorus.mFourier (y.1 - x.1 + (-k)) p) * gramMat Ω ψ (x, b) (y, b)) =
        ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ b : Fin 2,
          ((if y.1 = x.1 then (2 : ℂ) else 0) -
            (if y.1 + k = x.1 then (1 : ℂ) else 0) -
            (if y.1 = x.1 + k then (1 : ℂ) else 0)) * gramMat Ω ψ (x, b) (y, b) := by
      have hint_term : ∀ (x y : ↥Ω) (b : Fin 2), Integrable (fun p : TorMom d.toNat =>
          ((2 : ℂ) * UnitAddTorus.mFourier (y.1 - x.1) p -
            UnitAddTorus.mFourier (y.1 - x.1 + k) p -
            UnitAddTorus.mFourier (y.1 - x.1 + (-k)) p) * gramMat Ω ψ (x, b) (y, b)) volume :=
        fun x y b => (((hcont_mF _).const_mul _).sub (hcont_mF _)).sub (hcont_mF _) |>.mul_const _
      rw [integral_finset_sum _ (fun x _ => integrable_finset_sum _ fun y _ =>
        integrable_finset_sum _ fun b _ => hint_term x y b)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finset_sum _ (fun y _ => integrable_finset_sum _ fun b _ => hint_term x y b)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [integral_finset_sum _ (fun b _ => hint_term x y b)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_mul_const]
      congr 1
      have hsub1 := integral_sub
        (f := fun p : TorMom d.toNat => (2 : ℂ) * UnitAddTorus.mFourier (y.1 - x.1) p - UnitAddTorus.mFourier (y.1 - x.1 + k) p)
        (g := fun p : TorMom d.toNat => (UnitAddTorus.mFourier (y.1 - x.1 + (-k)) p : ℂ))
        (((hcont_mF _).const_mul _).sub (hcont_mF _)) (hcont_mF _)
      have hsub2 := integral_sub
        (f := fun p : TorMom d.toNat => (2 : ℂ) * UnitAddTorus.mFourier (y.1 - x.1) p)
        (g := fun p : TorMom d.toNat => (UnitAddTorus.mFourier (y.1 - x.1 + k) p : ℂ))
        ((hcont_mF _).const_mul _) (hcont_mF _)
      rw [hsub1, hsub2, integral_const_mul, mF_int_ite, mF_int_ite, mF_int_ite]
      have h1 : (y.1 - x.1 = 0) ↔ y.1 = x.1 := sub_eq_zero
      have h2 : (y.1 - x.1 + k = 0) ↔ y.1 + k = x.1 := by
        constructor <;> intro h
        · calc y.1 + k = (y.1 - x.1 + k) + x.1 := by abel
            _ = x.1 := by rw [h, zero_add]
        · calc y.1 - x.1 + k = (y.1 + k) - x.1 := by abel
            _ = 0 := by rw [h, sub_self]
      have h3 : (y.1 - x.1 + (-k) = 0) ↔ y.1 = x.1 + k := by
        constructor <;> intro h
        · calc y.1 = (y.1 - x.1 + (-k)) + (x.1 + k) := by abel
            _ = x.1 + k := by rw [h, zero_add]
        · calc y.1 - x.1 + (-k) = y.1 - (x.1 + k) := by abel
            _ = 0 := by rw [h, sub_self]
      simp only [h1, h2, h3]
      split_ifs <;> ring
    unfold momTrace
    simp_rw [hpt]
    have hre_c := Complex.reCLM.integral_comp_comm hint_c
    have hre_eq : (∫ p : TorMom d.toNat, (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ b : Fin 2,
          ((2 : ℂ) * UnitAddTorus.mFourier (y.1 - x.1) p -
            UnitAddTorus.mFourier (y.1 - x.1 + k) p -
            UnitAddTorus.mFourier (y.1 - x.1 + (-k)) p) * gramMat Ω ψ (x, b) (y, b)).re) =
        (∫ p : TorMom d.toNat, ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ b : Fin 2,
          ((2 : ℂ) * UnitAddTorus.mFourier (y.1 - x.1) p -
            UnitAddTorus.mFourier (y.1 - x.1 + k) p -
            UnitAddTorus.mFourier (y.1 - x.1 + (-k)) p) * gramMat Ω ψ (x, b) (y, b)).re := hre_c
    rw [hre_eq, hint_eval, Complex.re_sum]
    -- Expand gramMat and match with `∑_i ∑'_x sq2(ψ_i(x+k) - ψ_i(x))`
    have hsum_i : ∀ i : Fin N,
        (∑' x : Fin d.toNat → ℤ, HubbardPlane.sq2 (ψ i (x + k) - ψ i x)) =
          2 * ∑ x ∈ Ω, HubbardPlane.sq2 (ψ i x) -
            ∑ x ∈ Ω, (star (ψ i x) ⬝ᵥ ψ i (x + k)).re -
            ∑ x ∈ Ω, (star (ψ i x) ⬝ᵥ ψ i (x - k)).re := by
      intro i
      have sN : HasSum (fun x => HubbardPlane.sq2 (ψ i x)) (∑ x ∈ Ω, HubbardPlane.sq2 (ψ i x)) :=
        hasSum_sum_of_ne_finset_zero fun x hx => by simp [h0 i x hx, HubbardPlane.sq2]
      have sN' : HasSum (fun x => HubbardPlane.sq2 (ψ i (x + k))) (∑ x ∈ Ω, HubbardPlane.sq2 (ψ i x)) :=
        ((Equiv.addRight k).hasSum_iff (f := fun y => HubbardPlane.sq2 (ψ i y))).mpr sN
      have sC : HasSum (fun x => (star (ψ i x) ⬝ᵥ ψ i (x + k)).re)
          (∑ x ∈ Ω, (star (ψ i x) ⬝ᵥ ψ i (x + k)).re) :=
        hasSum_sum_of_ne_finset_zero fun x hx => by simp [h0 i x hx]
      have sC' : HasSum (fun x => (star (ψ i x) ⬝ᵥ ψ i (x - k)).re)
          (∑ x ∈ Ω, (star (ψ i x) ⬝ᵥ ψ i (x - k)).re) :=
        hasSum_sum_of_ne_finset_zero fun x hx => by simp [h0 i x hx]
      have eC : ∑ x ∈ Ω, (star (ψ i x) ⬝ᵥ ψ i (x - k)).re =
          ∑ x ∈ Ω, (star (ψ i x) ⬝ᵥ ψ i (x + k)).re := by
        have h1 := ((Equiv.addRight k).hasSum_iff (f := fun y => (star (ψ i y) ⬝ᵥ ψ i (y - k)).re)).mpr sC'
        have e : (fun y => (star (ψ i y) ⬝ᵥ ψ i (y - k)).re) ∘ (Equiv.addRight k) =
            fun x => (star (ψ i x) ⬝ᵥ ψ i (x + k)).re := by
          funext x
          simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right]
          exact HubbardPlane.dot_re_symm _ _
        rw [e] at h1
        exact h1.unique sC
      have hsq : (fun x => HubbardPlane.sq2 (ψ i (x + k) - ψ i x)) =
          fun x => HubbardPlane.sq2 (ψ i (x + k)) + HubbardPlane.sq2 (ψ i x) -
            2 * (star (ψ i x) ⬝ᵥ ψ i (x + k)).re := funext fun x => HubbardPlane.sq2_sub _ _
      rw [hsq, ((sN'.add sN).sub (sC.mul_left 2)).tsum_eq, eC]; ring
    simp_rw [hsum_i]
    have hlhs :
        ∑ x : ↥Ω, (∑ y : ↥Ω, ∑ b : Fin 2,
          ((if y.1 = x.1 then (2 : ℂ) else 0) -
            (if y.1 + k = x.1 then (1 : ℂ) else 0) -
            (if y.1 = x.1 + k then (1 : ℂ) else 0)) * gramMat Ω ψ (x, b) (y, b)).re =
        ∑ i : Fin N, (2 * ∑ x ∈ Ω, HubbardPlane.sq2 (ψ i x) -
          ∑ x ∈ Ω, (star (ψ i x) ⬝ᵥ ψ i (x + k)).re -
          ∑ x ∈ Ω, (star (ψ i x) ⬝ᵥ ψ i (x - k)).re) := by
      simp_rw [Complex.re_sum, gramMat, Matrix.of_apply, Finset.mul_sum, Complex.re_sum]
      rw [Finset.sum_comm]
      have hcomm1 : ∀ x : ↥Ω,
          (∑ y : ↥Ω, ∑ b : Fin 2, ∑ i : Fin N,
            (((if y.1 = x.1 then (2 : ℂ) else 0) - (if y.1 + k = x.1 then (1 : ℂ) else 0) -
              (if y.1 = x.1 + k then (1 : ℂ) else 0)) * (ψ i x.1 b * star (ψ i y.1 b))).re) =
          ∑ i : Fin N, ∑ y : ↥Ω, ∑ b : Fin 2,
            (((if y.1 = x.1 then (2 : ℂ) else 0) - (if y.1 + k = x.1 then (1 : ℂ) else 0) -
              (if y.1 = x.1 + k then (1 : ℂ) else 0)) * (ψ i x.1 b * star (ψ i y.1 b))).re := fun x => by
        trans ∑ y : ↥Ω, ∑ i : Fin N, ∑ b : Fin 2,
            (((if y.1 = x.1 then (2 : ℂ) else 0) - (if y.1 + k = x.1 then (1 : ℂ) else 0) -
              (if y.1 = x.1 + k then (1 : ℂ) else 0)) * (ψ i x.1 b * star (ψ i y.1 b))).re
        · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
        · exact Finset.sum_comm
      rw [Finset.sum_comm]
      simp_rw [hcomm1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcoe1 : (∑ x ∈ Ω, HubbardPlane.sq2 (ψ i x)) = ∑ x : ↥Ω, HubbardPlane.sq2 (ψ i x.1) :=
        (Finset.sum_coe_sort Ω (fun x => HubbardPlane.sq2 (ψ i x))).symm
      have hcoe2 : (∑ x ∈ Ω, (star (ψ i x) ⬝ᵥ ψ i (x + k)).re) =
          ∑ x : ↥Ω, (star (ψ i x.1) ⬝ᵥ ψ i (x.1 + k)).re :=
        (Finset.sum_coe_sort Ω (fun x => (star (ψ i x) ⬝ᵥ ψ i (x + k)).re)).symm
      have hcoe3 : (∑ x ∈ Ω, (star (ψ i x) ⬝ᵥ ψ i (x - k)).re) =
          ∑ x : ↥Ω, (star (ψ i x.1) ⬝ᵥ ψ i (x.1 - k)).re :=
        (Finset.sum_coe_sort Ω (fun x => (star (ψ i x) ⬝ᵥ ψ i (x - k)).re)).symm
      rw [(Finset.sum_coe_sort Ω (fun x => 2 * HubbardPlane.sq2 (ψ i x))).symm]
      rw [hcoe2, hcoe3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsplit : ∀ y : ↥Ω,
          (∑ b : Fin 2, (((if y.1 = x.1 then (2 : ℂ) else 0) - (if y.1 + k = x.1 then (1 : ℂ) else 0) -
              (if y.1 = x.1 + k then (1 : ℂ) else 0)) * (ψ i x.1 b * star (ψ i y.1 b))).re) =
          (if y.1 = x.1 then 2 * HubbardPlane.sq2 (ψ i x.1) else 0) -
          (if y.1 = x.1 - k then (star (ψ i x.1) ⬝ᵥ ψ i (x.1 - k)).re else 0) -
          (if y.1 = x.1 + k then (star (ψ i x.1) ⬝ᵥ ψ i (x.1 + k)).re else 0) := fun y => by
        have hyk : (y.1 + k = x.1) ↔ y.1 = x.1 - k := eq_sub_iff_add_eq.symm
        have hite_yk : (if y.1 + k = x.1 then (1 : ℂ) else 0) = (if y.1 = x.1 - k then (1 : ℂ) else 0) :=
          if_congr hyk rfl rfl
        rw [hite_yk]
        have hdot : ∀ z : Fin d.toNat → ℤ,
            (∑ b : Fin 2, (ψ i x.1 b * star (ψ i z b)).re) = (star (ψ i x.1) ⬝ᵥ ψ i z).re := fun z => by
          rw [← Complex.re_sum, HubbardPlane.dot_re_symm]
          congr 1
          simp only [dotProduct, Pi.star_apply]
          refine Finset.sum_congr rfl fun b _ => mul_comm _ _
        simp_rw [sub_mul, Complex.sub_re, Finset.sum_sub_distrib]
        congr 1
        · congr 1
          · by_cases h : y.1 = x.1
            · rw [if_pos h, if_pos h, h]
              have : ∀ b : Fin 2, ((2 : ℂ) * (ψ i x.1 b * star (ψ i x.1 b))).re = 2 * ‖ψ i x.1 b‖ ^ 2 := fun b => by
                rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_ofNat,
                  ← Complex.ofReal_mul, Complex.ofReal_re]
              simp_rw [this, ← Finset.mul_sum]; rfl
            · simp [h]
          · by_cases h : y.1 = x.1 - k
            · rw [if_pos h, if_pos h, h]
              simpa only [one_mul] using hdot (x.1 - k)
            · simp [h]
        · by_cases h : y.1 = x.1 + k
          · rw [if_pos h, if_pos h, h]
            simpa only [one_mul] using hdot (x.1 + k)
          · simp [h]
      simp_rw [hsplit, Finset.sum_sub_distrib]
      have hs1 : (∑ y : ↥Ω, if y.1 = x.1 then 2 * HubbardPlane.sq2 (ψ i x.1) else 0) =
          2 * HubbardPlane.sq2 (ψ i x.1) := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hyx; rw [if_neg (fun h => hyx (Subtype.ext h))]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      have hs2 : (∑ y : ↥Ω, if y.1 = x.1 - k then (star (ψ i x.1) ⬝ᵥ ψ i (x.1 - k)).re else 0) =
          (star (ψ i x.1) ⬝ᵥ ψ i (x.1 - k)).re := by
        by_cases hm : x.1 - k ∈ Ω
        · rw [Finset.sum_eq_single ⟨x.1 - k, hm⟩]
          · simp
          · intro y _ hy; rw [if_neg (fun h => hy (Subtype.ext h))]
          · intro hx; exact absurd (Finset.mem_univ _) hx
        · rw [h0 i (x.1 - k) hm, dotProduct_zero, Complex.zero_re]
          refine Finset.sum_eq_zero fun y _ => if_neg fun h => hm (by rw [← h]; exact y.2)
      have hs3 : (∑ y : ↥Ω, if y.1 = x.1 + k then (star (ψ i x.1) ⬝ᵥ ψ i (x.1 + k)).re else 0) =
          (star (ψ i x.1) ⬝ᵥ ψ i (x.1 + k)).re := by
        by_cases hm : x.1 + k ∈ Ω
        · rw [Finset.sum_eq_single ⟨x.1 + k, hm⟩]
          · simp
          · intro y _ hy; rw [if_neg (fun h => hy (Subtype.ext h))]
          · intro hx; exact absurd (Finset.mem_univ _) hx
        · rw [h0 i (x.1 + k) hm, dotProduct_zero, Complex.zero_re]
          refine Finset.sum_eq_zero fun y _ => if_neg fun h => hm (by rw [← h]; exact y.2)
      rw [hs1, hs2, hs3]; ring
    exact hlhs

private lemma momTrace_finset_sum {d : ℕ} {α : Type*} (S : Finset α)
    (f : α → TorMom d → ℝ) (hf : ∀ a ∈ S, Continuous (f a))
    (Ω : Finset (Fin d → ℤ)) (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    momTrace (fun p => ∑ a ∈ S, f a p) Ω Γ = ∑ a ∈ S, momTrace (f a) Ω Γ := by
  have hker : Continuous fun p : TorMom d =>
      (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ b : Fin 2, UnitAddTorus.mFourier (y.1 - x.1) p * Γ (x, b) (y, b)).re :=
    Complex.continuous_re.comp (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      continuous_finsetSum _ fun b _ => (UnitAddTorus.mFourier _).continuous.mul continuous_const)
  unfold momTrace
  simp_rw [Finset.sum_mul]
  exact integral_finsetSum S fun a ha =>
    ((hf a ha).mul hker).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma momTrace_const_mul {d : ℕ} (r : ℝ) (f : TorMom d → ℝ)
    (Ω : Finset (Fin d → ℤ)) (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    momTrace (fun p => r * f p) Ω Γ = r * momTrace f Ω Γ := by
  unfold momTrace
  simp_rw [mul_assoc]
  exact integral_const_mul r _

private lemma momTrace_scaleAvg {d : ℕ} (n₀ s₀ : ℕ) (f : ℕ → TorMom d → ℝ)
    (hf : ∀ s, Continuous (f s)) (Ω : Finset (Fin d → ℤ))
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    momTrace (fun p => scaleAvg n₀ s₀ fun s => f s p) Ω Γ =
      scaleAvg n₀ s₀ fun s => momTrace (f s) Ω Γ := by
  unfold scaleAvg
  rw [momTrace_const_mul]
  congr 1
  rw [momTrace_finset_sum (Finset.range n₀)
    (fun i p => 1 / ((2 : ℝ) ^ i * s₀) * ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), f s p)
    (fun i _ => continuous_const.mul (continuous_finsetSum _ fun s _ => hf s))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [momTrace_const_mul]
  congr 1
  exact momTrace_finset_sum _ _ (fun s _ => hf s) Ω Γ

/-- Position-space evaluation of `momTrace (multiW d n₀ s₀) Ω (gramMat Ω ψ)`. -/
private lemma momTrace_multiW_gramMat (d : Dim) (n₀ s₀ : ℕ) {N : ℕ}
    (Ω : Finset (Fin d.toNat → ℤ)) (ψ : Fin N → (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (h0 : ∀ i x, x ∉ Ω → ψ i x = 0) :
    momTrace (multiW d n₀ s₀) Ω (gramMat Ω ψ) =
      ∑ a : Fin d.toNat, scaleAvg n₀ s₀ fun s =>
        (1 / (s : ℝ) ^ 2) * ∑ i : Fin N,
          ∑' x : Fin d.toNat → ℤ, HubbardPlane.sq2 (ψ i (x + Pi.single a (s : ℤ)) - ψ i x) := by
  have hcont_s : ∀ (a : Fin d.toNat) (s : ℕ),
      Continuous fun p : TorMom d.toNat =>
        ‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) p : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2 := fun a s =>
    (((UnitAddTorus.mFourier _).continuous.sub continuous_const).norm.pow 2).div_const _
  have hcont_a : ∀ a : Fin d.toNat,
      Continuous fun p : TorMom d.toNat => scaleAvg n₀ s₀ fun s =>
        ‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) p : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2 := fun a =>
    continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_finsetSum _ fun s _ => hcont_s a s))
  unfold multiW
  rw [momTrace_finset_sum _ _ (fun a _ => hcont_a a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [momTrace_scaleAvg n₀ s₀ _ (hcont_s a)]
  refine congrArg (scaleAvg n₀ s₀) (funext fun s => ?_)
  have hdiv : (fun p : TorMom d.toNat => ‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) p : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2) =
      fun p => (1 / (s : ℝ) ^ 2) * ‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) p : ℂ) - 1‖ ^ 2 := by
    funext p; ring
  rw [hdiv, momTrace_const_mul, momTrace_shift_gramMat d Ω ψ h0]

private lemma trace_mul_gramMat_block {d N : ℕ} (Ω : Finset (Fin d → ℤ))
    (ψ : Fin N → (Fin d → ℤ) → Fin 2 → ℂ) (x : ↥Ω) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (A * Matrix.of fun r c : Fin 2 => gramMat Ω ψ (x, r) (x, c)).trace.re =
      ∑ i : Fin N, (star (ψ i x.1) ⬝ᵥ A *ᵥ ψ i x.1).re := by
  rw [Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, gramMat,
    Finset.mul_sum]
  have hswap : (∑ r : Fin 2, (∑ c : Fin 2, ∑ i : Fin N, A r c * (ψ i x.1 c * star (ψ i x.1 r))).re) =
      ∑ i : Fin N, ∑ r : Fin 2, ∑ c : Fin 2, (star (ψ i x.1 r) * (A r c * ψ i x.1 c)).re := by
    simp_rw [Complex.re_sum]
    trans ∑ r : Fin 2, ∑ i : Fin N, ∑ c : Fin 2, (star (ψ i x.1 r) * (A r c * ψ i x.1 c)).re
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by congr 1; ring
    · exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]

private lemma turnW_site_gramMat {d N : ℕ} (Ω : Finset (Fin d → ℤ))
    (ψ : Fin N → (Fin d → ℤ) → Fin 2 → ℂ) (x : ↥Ω) (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M₁ - M₂) *
      Matrix.of fun r c : Fin 2 => gramMat Ω ψ (x, r) (x, c)).trace.re =
    ∑ i : Fin N, (2 * HubbardPlane.sq2 (ψ i x.1) -
      (star (ψ i x.1) ⬝ᵥ M₁ *ᵥ ψ i x.1).re - (star (ψ i x.1) ⬝ᵥ M₂ *ᵥ ψ i x.1).re) := by
  rw [trace_mul_gramMat_block Ω ψ x]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, Complex.sub_re]
  have h2 : ((2 : ℂ) * (star (ψ i x.1) ⬝ᵥ ψ i x.1)).re = 2 * HubbardPlane.sq2 (ψ i x.1) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, HubbardPlane.dot_self_re]
  rw [h2]

private lemma sum_coe_comm {α : Type*} {N : ℕ} (Ω : Finset α) (F : Fin N → α → ℝ) :
    (∑ x : ↥Ω, ∑ i : Fin N, F i x.1) = ∑ i : Fin N, ∑ x ∈ Ω, F i x := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_coe_sort Ω (F i)

/-- 2D unfolded form of `turnW` for an arbitrary matrix `Γ`. -/
private lemma turnW_eq_d2 (n₀ s₀ : ℕ) (Ω : Finset (Fin 2 → ℤ))
    (χ : (Fin 2 → ℤ) → Fin 2 → ℂ) (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    turnW .d2 n₀ s₀ Ω χ Γ =
      (1 / 4 : ℝ) * ∑ a : Fin 2, scaleAvg n₀ s₀ fun s =>
        (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ω,
          (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            HubbardPlane.signN (if x.1 + Pi.single a (s : ℤ) ∈ Ω then rankOneProj (χ (x.1 + Pi.single a (s : ℤ))) else 0) -
            HubbardPlane.signN (if x.1 - Pi.single a (s : ℤ) ∈ Ω then rankOneProj (χ (x.1 - Pi.single a (s : ℤ))) else 0)) *
            Matrix.of fun r c : Fin 2 => Γ (x, r) (x, c)).trace.re := by
  have hne : Dim.d2 ≠ Dim.d3 := by decide
  unfold turnW
  simp only [ite_eq_right hne]
  rfl

/-- 3D unfolded form of `turnW` for an arbitrary matrix `Γ`. -/
private lemma turnW_eq_d3 (n₀ s₀ : ℕ) (Ω : Finset (Fin 3 → ℤ))
    (χ : (Fin 3 → ℤ) → Fin 2 → ℂ) (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    turnW .d3 n₀ s₀ Ω χ Γ =
      (1 / 2 : ℝ) * ∑ a : Fin 3, scaleAvg n₀ s₀ fun s =>
        (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ω,
          (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            (if x.1 + Pi.single a (s : ℤ) ∈ Ω then rankOneProj (χ (x.1 + Pi.single a (s : ℤ))) else 0) -
            (if x.1 - Pi.single a (s : ℤ) ∈ Ω then rankOneProj (χ (x.1 - Pi.single a (s : ℤ))) else 0)) *
            Matrix.of fun r c : Fin 2 => Γ (x, r) (x, c)).trace.re := by
  unfold turnW
  simp only [↓reduceIte]
  rfl

private lemma turnW_inner_gramMat {d N : ℕ}
    (Ω : Finset (Fin d → ℤ)) (ψ : Fin N → (Fin d → ℤ) → Fin 2 → ℂ)
    (M₁ M₂ : (Fin d → ℤ) → Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ x : ↥Ω, (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M₁ x.1 - M₂ x.1) *
      Matrix.of fun r c : Fin 2 => gramMat Ω ψ (x, r) (x, c)).trace.re) =
    ∑ i : Fin N, ∑ x ∈ Ω, (2 * HubbardPlane.sq2 (ψ i x) -
      (star (ψ i x) ⬝ᵥ M₁ x *ᵥ ψ i x).re - (star (ψ i x) ⬝ᵥ M₂ x *ᵥ ψ i x).re) := by
  have h1 : ∀ x : ↥Ω, (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M₁ x.1 - M₂ x.1) *
        Matrix.of fun r c : Fin 2 => gramMat Ω ψ (x, r) (x, c)).trace.re =
      ∑ i : Fin N, (2 * HubbardPlane.sq2 (ψ i x.1) -
        (star (ψ i x.1) ⬝ᵥ M₁ x.1 *ᵥ ψ i x.1).re - (star (ψ i x.1) ⬝ᵥ M₂ x.1 *ᵥ ψ i x.1).re) :=
    fun x => turnW_site_gramMat Ω ψ x (M₁ x.1) (M₂ x.1)
  simp_rw [h1]
  exact sum_coe_comm Ω (fun i x => 2 * HubbardPlane.sq2 (ψ i x) -
    (star (ψ i x) ⬝ᵥ M₁ x *ᵥ ψ i x).re - (star (ψ i x) ⬝ᵥ M₂ x *ᵥ ψ i x).re)

/-- Unified position-space evaluation of `turnW` on `gramMat Ω ψ`. -/
private lemma turnW_gramMat (d : Dim) (n₀ s₀ : ℕ) {N : ℕ}
    (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (ψ : Fin N → (Fin d.toNat → ℤ) → Fin 2 → ℂ) :
    let Psite (z : Fin d.toNat → ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
      if z ∈ Ω then rankOneProj (χ z) else 0
    let Msite (z : Fin d.toNat → ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
      if d = .d3 then Psite z else HubbardPlane.signN (Psite z)
    let coeff : ℝ := if d = .d3 then 1 / 2 else 1 / 4
    turnW d n₀ s₀ Ω χ (gramMat Ω ψ) =
      coeff * ∑ a : Fin d.toNat, scaleAvg n₀ s₀ fun s =>
        (1 / (s : ℝ) ^ 2) * ∑ i : Fin N, ∑ x ∈ Ω,
          (2 * HubbardPlane.sq2 (ψ i x) -
            (star (ψ i x) ⬝ᵥ Msite (x + Pi.single a (s : ℤ)) *ᵥ ψ i x).re -
            (star (ψ i x) ⬝ᵥ Msite (x - Pi.single a (s : ℤ)) *ᵥ ψ i x).re) := by
  cases d
  · dsimp only [Dim.toNat] at Ω χ ψ ⊢
    have hne : Dim.d2 ≠ Dim.d3 := by decide
    simp only [ite_eq_right hne]
    refine (turnW_eq_d2 n₀ s₀ Ω χ (gramMat Ω ψ)).trans ?_
    refine congrArg ((1 / 4 : ℝ) * ·) (Finset.sum_congr rfl fun a _ =>
      congrArg (scaleAvg n₀ s₀) (funext fun s => congrArg ((1 / (s : ℝ) ^ 2) * ·) ?_))
    refine (Finset.sum_congr rfl fun x _ => turnW_site_gramMat Ω ψ x _ _).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_attach Ω, Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : x.1 + Pi.single a (s : ℤ) ∈ Ω <;> by_cases h2 : x.1 - Pi.single a (s : ℤ) ∈ Ω <;>
      simp only [ite_eq_left, ite_eq_right, h1, h2, not_false_eq_true] <;>
      split_ifs <;> first | rfl | contradiction
  · dsimp only [Dim.toNat] at Ω χ ψ ⊢
    simp only [↓reduceIte]
    refine (turnW_eq_d3 n₀ s₀ Ω χ (gramMat Ω ψ)).trans ?_
    refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun a _ =>
      congrArg (scaleAvg n₀ s₀) (funext fun s => congrArg ((1 / (s : ℝ) ^ 2) * ·) ?_))
    refine (Finset.sum_congr rfl fun x _ => turnW_site_gramMat Ω ψ x _ _).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_attach Ω, Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : x.1 + Pi.single a (s : ℤ) ∈ Ω <;> by_cases h2 : x.1 - Pi.single a (s : ℤ) ∈ Ω <;>
      simp only [ite_eq_left, ite_eq_right, h1, h2, not_false_eq_true] <;>
      split_ifs <;> first | rfl | contradiction

/-- **2D position-space comparison:** `formQ .d2 0.534 ≤ ∑_i latQbar δ n₀ s₀ P (ψ i)`. -/
private lemma formQ_le_latQbar_d2 {N : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 8)
    (n₀ s₀ : ℕ) (Ω : Finset (Fin 2 → ℤ)) (χ : (Fin 2 → ℤ) → Fin 2 → ℂ)
    (ψ : Fin N → (Fin 2 → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x, ∑ a : Fin 2, ‖χ x a‖ ^ 2 = 1)
    (h0 : ∀ i x, x ∉ Ω → ψ i x = 0)
    (hcarry : ∀ i x, rankOneProj (χ x) *ᵥ ψ i x = ψ i x) :
    formQ .d2 (thetaVal .d2) n₀ s₀ Ω χ (gramMat Ω ψ) ≤
      ∑ i : Fin N, HubbardPlane.latQbar δ n₀ s₀ (fun x => rankOneProj (χ x)) (ψ i) := by
  let P : (Fin 2 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ := fun x => rankOneProj (χ x)
  have hP : ∀ x, IsProj (P x) ∧ (P x).trace = 1 := fun x => rankOneProj_isProj (hχ x)
  have hterm : ∀ (i : Fin N) (k x : Fin 2 → ℤ),
      HubbardPlane.sq2 (ψ i (x + k) - ψ i x) -
        HubbardPlane.theta0 / 4 * (HubbardPlane.sq2 (ψ i x) + HubbardPlane.sq2 (ψ i (x + k)) -
          HubbardPlane.formN (HubbardPlane.cutP Ω P x) (ψ i (x + k)) -
          HubbardPlane.formN (HubbardPlane.cutP Ω P (x + k)) (ψ i x)) ≤
        HubbardPlane.formXY δ (P x) (P (x + k)) (ψ i (x + k) - ψ i x) := by
    intro i k x
    by_cases hx : x ∈ Ω <;> by_cases hy : x + k ∈ Ω
    · rw [HubbardPlane.cutP_in P hx, HubbardPlane.cutP_in P hy]
      exact HubbardPlane.pair_both δ (hP x).1 (hP (x + k)).1 (hP x).2 (hP (x + k)).2
        (hcarry i x) (hcarry i (x + k))
    · rw [h0 i _ hy, HubbardPlane.cutP_out P hy, HubbardPlane.formN_vec_zero,
        HubbardPlane.formN_zero, zero_sub, HubbardPlane.sq2_neg, HubbardPlane.sq2_zero]
      have h := (HubbardPlane.pair_one hδ hδ1 (hP x).1 (hP (x + k)).1 (hP x).2 (hcarry i x)).1
      have h1 : HubbardPlane.formXY δ (P x) (P (x + k)) (-ψ i x) =
          HubbardPlane.formXY δ (P x) (P (x + k)) (ψ i x) := by
        simp only [HubbardPlane.formXY, Matrix.mulVec_neg, HubbardPlane.sq2_neg]
      rw [h1]; linarith
    · rw [h0 i _ hx, HubbardPlane.cutP_out P hx, HubbardPlane.formN_vec_zero,
        HubbardPlane.formN_zero, sub_zero, HubbardPlane.sq2_zero]
      have h := (HubbardPlane.pair_one hδ hδ1 (hP (x + k)).1 (hP x).1 (hP (x + k)).2 (hcarry i (x + k))).2
      linarith
    · rw [h0 i _ hx, h0 i _ hy, sub_zero, HubbardPlane.sq2_zero, HubbardPlane.formXY_zero,
        HubbardPlane.formN_vec_zero, HubbardPlane.formN_vec_zero]
      simp
  have hshift : ∀ (i : Fin N) (k : Fin 2 → ℤ),
      (∑' x : Fin 2 → ℤ, HubbardPlane.sq2 (ψ i (x + k) - ψ i x)) -
        HubbardPlane.theta0 / 4 * ∑ x ∈ Ω, (2 * HubbardPlane.sq2 (ψ i x) -
          HubbardPlane.formN (HubbardPlane.cutP Ω P (x + k)) (ψ i x) -
          HubbardPlane.formN (HubbardPlane.cutP Ω P (x - k)) (ψ i x)) ≤
        ∑' x : Fin 2 → ℤ, HubbardPlane.formXY δ (P x) (P (x + k)) (ψ i (x + k) - ψ i x) := by
    intro i k
    have sD : Summable fun x => HubbardPlane.sq2 (ψ i (x + k) - ψ i x) := by
      refine summable_of_ne_finset_zero (s := Ω ∪ Ω.image fun y => y - k) fun x hx => ?_
      rw [Finset.mem_union, not_or, Finset.mem_image] at hx
      rw [h0 i x hx.1, h0 i (x + k) (fun h => hx.2 ⟨x + k, h, by abel⟩), sub_zero, HubbardPlane.sq2_zero]
    have sN : HasSum (fun x => HubbardPlane.sq2 (ψ i x)) (∑ x ∈ Ω, HubbardPlane.sq2 (ψ i x)) :=
      hasSum_sum_of_ne_finset_zero fun x hx => by simp [h0 i x hx, HubbardPlane.sq2]
    have sN' : HasSum (fun x => HubbardPlane.sq2 (ψ i (x + k))) (∑ x ∈ Ω, HubbardPlane.sq2 (ψ i x)) :=
      ((Equiv.addRight k).hasSum_iff (f := fun y => HubbardPlane.sq2 (ψ i y))).mpr sN
    have sA : HasSum (fun x => HubbardPlane.formN (HubbardPlane.cutP Ω P (x + k)) (ψ i x))
        (∑ x ∈ Ω, HubbardPlane.formN (HubbardPlane.cutP Ω P (x + k)) (ψ i x)) :=
      hasSum_sum_of_ne_finset_zero fun x hx => by rw [h0 i x hx, HubbardPlane.formN_vec_zero]
    have sB0 : HasSum (fun y => HubbardPlane.formN (HubbardPlane.cutP Ω P (y - k)) (ψ i y))
        (∑ y ∈ Ω, HubbardPlane.formN (HubbardPlane.cutP Ω P (y - k)) (ψ i y)) :=
      hasSum_sum_of_ne_finset_zero fun y hy => by rw [h0 i y hy, HubbardPlane.formN_vec_zero]
    have sB : HasSum (fun x => HubbardPlane.formN (HubbardPlane.cutP Ω P x) (ψ i (x + k)))
        (∑ y ∈ Ω, HubbardPlane.formN (HubbardPlane.cutP Ω P (y - k)) (ψ i y)) := by
      have h1 := ((Equiv.addRight k).hasSum_iff
        (f := fun y => HubbardPlane.formN (HubbardPlane.cutP Ω P (y - k)) (ψ i y))).mpr sB0
      have e : (fun y => HubbardPlane.formN (HubbardPlane.cutP Ω P (y - k)) (ψ i y)) ∘ (Equiv.addRight k) =
          fun x => HubbardPlane.formN (HubbardPlane.cutP Ω P x) (ψ i (x + k)) := by
        funext x; simp [add_sub_cancel_right]
      rwa [e] at h1
    have sR : Summable fun x => HubbardPlane.formXY δ (P x) (P (x + k)) (ψ i (x + k) - ψ i x) := by
      refine summable_of_ne_finset_zero (s := Ω ∪ Ω.image fun y => y - k) fun x hx => ?_
      rw [Finset.mem_union, not_or, Finset.mem_image] at hx
      rw [h0 i x hx.1, h0 i (x + k) (fun h => hx.2 ⟨x + k, h, by abel⟩), sub_zero, HubbardPlane.formXY_zero]
    have hs := sD.hasSum.sub ((((sN.add sN').sub sB).sub sA).mul_left (HubbardPlane.theta0 / 4))
    have hle := hasSum_le (fun x => hterm i k x) hs sR.hasSum
    have hsum_eq : ∑ x ∈ Ω, (2 * HubbardPlane.sq2 (ψ i x) -
          HubbardPlane.formN (HubbardPlane.cutP Ω P (x + k)) (ψ i x) -
          HubbardPlane.formN (HubbardPlane.cutP Ω P (x - k)) (ψ i x)) =
        (∑ x ∈ Ω, HubbardPlane.sq2 (ψ i x) + ∑ x ∈ Ω, HubbardPlane.sq2 (ψ i x) -
          ∑ y ∈ Ω, HubbardPlane.formN (HubbardPlane.cutP Ω P (y - k)) (ψ i y) -
          ∑ x ∈ Ω, HubbardPlane.formN (HubbardPlane.cutP Ω P (x + k)) (ψ i x)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [hsum_eq]; exact hle
  -- Combine with `momTrace_multiW_gramMat` and `turnW_gramMat`
  have hmom := momTrace_multiW_gramMat .d2 n₀ s₀ Ω ψ h0
  have hturn := turnW_gramMat .d2 n₀ s₀ Ω χ ψ
  dsimp only at hturn
  have hne_d23 : Dim.d2 ≠ Dim.d3 := by decide
  simp only [ite_eq_right hne_d23] at hturn
  have hform_eq : formQ .d2 (thetaVal .d2) n₀ s₀ Ω χ (gramMat Ω ψ) =
      (∑ a : Fin 2, scaleAvg n₀ s₀ fun s => (1 / (s : ℝ) ^ 2) * ∑ i : Fin N,
        ∑' x : Fin 2 → ℤ, HubbardPlane.sq2 (ψ i (x + Pi.single a (s : ℤ)) - ψ i x)) -
      thetaVal .d2 * ((1 / 4 : ℝ) *
        ∑ a : Fin 2, scaleAvg n₀ s₀ fun s => (1 / (s : ℝ) ^ 2) * ∑ i : Fin N, ∑ x ∈ Ω,
          (2 * HubbardPlane.sq2 (ψ i x) -
            (star (ψ i x) ⬝ᵥ HubbardPlane.signN (HubbardPlane.cutP Ω P (x + Pi.single a (s : ℤ))) *ᵥ ψ i x).re -
            (star (ψ i x) ⬝ᵥ HubbardPlane.signN (HubbardPlane.cutP Ω P (x - Pi.single a (s : ℤ))) *ᵥ ψ i x).re)) :=
    congrArg₂ (· - ·) hmom (congrArg (thetaVal .d2 * ·) hturn)
  refine (le_of_eq hform_eq).trans ?_
  have hθ : thetaVal .d2 = HubbardPlane.theta0 := rfl
  rw [hθ]
  have hlat : ∑ i : Fin N, HubbardPlane.latQbar δ n₀ s₀ P (ψ i) =
      ∑ a : Fin 2, scaleAvg n₀ s₀ fun s => (1 / (s : ℝ) ^ 2) * ∑ i : Fin N,
        ∑' x : Fin 2 → ℤ, HubbardPlane.formXY δ (P x) (P (x + Pi.single a (s : ℤ)))
          (ψ i (x + Pi.single a (s : ℤ)) - ψ i x) := by
    unfold HubbardPlane.latQbar
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold HubbardPlane.scaleAvg scaleAvg
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold HubbardPlane.latQ HubbardPlane.stepZ
    dsimp only
    rw [← Finset.mul_sum]
  rw [hlat, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  unfold scaleAvg
  rw [← mul_assoc, mul_comm (HubbardPlane.theta0 * (1 / 4)), mul_assoc, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_assoc, mul_comm (HubbardPlane.theta0 * (1 / 4)), mul_assoc, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← mul_assoc, mul_comm (HubbardPlane.theta0 * (1 / 4)), mul_assoc, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hform : ∀ z, (star (ψ i z) ⬝ᵥ HubbardPlane.signN (HubbardPlane.cutP Ω P (z + Pi.single a (s : ℤ))) *ᵥ ψ i z).re =
      HubbardPlane.formN (HubbardPlane.cutP Ω P (z + Pi.single a (s : ℤ))) (ψ i z) := fun _ => rfl
  have hform' : ∀ z, (star (ψ i z) ⬝ᵥ HubbardPlane.signN (HubbardPlane.cutP Ω P (z - Pi.single a (s : ℤ))) *ᵥ ψ i z).re =
      HubbardPlane.formN (HubbardPlane.cutP Ω P (z - Pi.single a (s : ℤ))) (ψ i z) := fun _ => rfl
  simp_rw [hform, hform']
  have hs := hshift i (Pi.single a (s : ℤ))
  linarith

/-- **3D position-space exact identity:** `formQ .d3 0.347 = ∑_i latQbar n₀ s₀ (cutP Ω P) (ψ i)`. -/
private lemma formQ_eq_latQbar_d3 {N : ℕ} (n₀ s₀ : ℕ)
    (Ω : Finset (Fin 3 → ℤ)) (χ : (Fin 3 → ℤ) → Fin 2 → ℂ)
    (ψ : Fin N → (Fin 3 → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x ∈ Ω, ∑ a : Fin 2, ‖χ x a‖ ^ 2 = 1)
    (h0 : ∀ i x, x ∉ Ω → ψ i x = 0)
    (hcarry : ∀ i x, x ∈ Ω → rankOneProj (χ x) *ᵥ ψ i x = ψ i x) :
    formQ .d3 (thetaVal .d3) n₀ s₀ Ω χ (gramMat Ω ψ) =
      ∑ i : Fin N, HubbardTexture.latQbar n₀ s₀ (fun x => if x ∈ Ω then rankOneProj (χ x) else 0) (ψ i) := by
  let P : (Fin 3 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ := fun x => if x ∈ Ω then rankOneProj (χ x) else 0
  have hproj : ∀ x, IsProj (P x) := fun x => by
    dsimp [P]; split_ifs with hx
    · exact (rankOneProj_isProj (hχ x hx)).1
    · exact ⟨by simp, by simp⟩
  have hcarryP : ∀ i x, P x *ᵥ ψ i x = ψ i x := fun i x => by
    dsimp [P]; split_ifs with hx
    · exact hcarry i x hx
    · rw [h0 i x hx, Matrix.mulVec_zero]
  have hshift : ∀ (i : Fin N) (k : Fin 3 → ℤ),
      (∑' x : Fin 3 → ℤ, HubbardPlane.sq2 (ψ i (x + k) - ψ i x)) -
        HubbardTexture.theta0 / 2 * ∑ x ∈ Ω, (2 * HubbardPlane.sq2 (ψ i x) -
          (star (ψ i x) ⬝ᵥ P (x + k) *ᵥ ψ i x).re -
          (star (ψ i x) ⬝ᵥ P (x - k) *ᵥ ψ i x).re) =
        (1 / 2 : ℝ) * ∑' x : Fin 3 → ℤ,
          (HubbardTexture.formP (P x) (ψ i (x + k) - ψ i x) +
            HubbardTexture.formP (P (x + k)) (ψ i (x + k) - ψ i x)) := by
    intro i k
    have hpt : ∀ x : Fin 3 → ℤ,
        (1 / 2 : ℝ) * (HubbardTexture.formP (P x) (ψ i (x + k) - ψ i x) +
          HubbardTexture.formP (P (x + k)) (ψ i (x + k) - ψ i x)) =
        HubbardPlane.sq2 (ψ i (x + k) - ψ i x) -
          HubbardTexture.theta0 / 2 *
            (HubbardPlane.sq2 (ψ i x) + HubbardPlane.sq2 (ψ i (x + k)) -
              HubbardPlane.sq2 (P x *ᵥ ψ i (x + k)) - HubbardPlane.sq2 (P (x + k) *ᵥ ψ i x)) := by
      intro x
      have h1 : HubbardPlane.sq2 (P x *ᵥ (ψ i (x + k) - ψ i x)) =
          HubbardPlane.sq2 (P x *ᵥ ψ i (x + k)) + HubbardPlane.sq2 (ψ i x) -
            2 * (star (ψ i x) ⬝ᵥ ψ i (x + k)).re := by
        rw [Matrix.mulVec_sub, hcarryP i x, HubbardPlane.sq2_sub,
          HubbardPlane.dot_adj (hproj x).1 (ψ i x) (ψ i (x + k)), hcarryP i x]
      have h2 : HubbardPlane.sq2 (P (x + k) *ᵥ (ψ i (x + k) - ψ i x)) =
          HubbardPlane.sq2 (ψ i (x + k)) + HubbardPlane.sq2 (P (x + k) *ᵥ ψ i x) -
            2 * (star (ψ i x) ⬝ᵥ ψ i (x + k)).re := by
        rw [Matrix.mulVec_sub, hcarryP i (x + k), HubbardPlane.sq2_sub,
          HubbardPlane.dot_re_symm (P (x + k) *ᵥ ψ i x) (ψ i (x + k)),
          HubbardPlane.dot_adj (hproj (x + k)).1 (ψ i (x + k)) (ψ i x), hcarryP i (x + k),
          HubbardPlane.dot_re_symm]
      have h3 : HubbardPlane.sq2 (ψ i (x + k) - ψ i x) =
          HubbardPlane.sq2 (ψ i (x + k)) + HubbardPlane.sq2 (ψ i x) -
            2 * (star (ψ i x) ⬝ᵥ ψ i (x + k)).re := HubbardPlane.sq2_sub _ _
      have hα : HubbardTexture.alpha0 = 1 - HubbardTexture.theta0 := by
        unfold HubbardTexture.alpha0 HubbardTexture.theta0; norm_num
      unfold HubbardTexture.formP
      change (1 / 2 : ℝ) * ((HubbardTexture.alpha0 * HubbardPlane.sq2 (ψ i (x + k) - ψ i x) +
          HubbardTexture.theta0 * HubbardPlane.sq2 (P x *ᵥ (ψ i (x + k) - ψ i x))) +
        (HubbardTexture.alpha0 * HubbardPlane.sq2 (ψ i (x + k) - ψ i x) +
          HubbardTexture.theta0 * HubbardPlane.sq2 (P (x + k) *ᵥ (ψ i (x + k) - ψ i x)))) = _
      rw [h1, h2, h3, hα]; ring
    have sD : Summable fun x => HubbardPlane.sq2 (ψ i (x + k) - ψ i x) := by
      refine summable_of_ne_finset_zero (s := Ω ∪ Ω.image fun y => y - k) fun x hx => ?_
      rw [Finset.mem_union, not_or, Finset.mem_image] at hx
      rw [h0 i x hx.1, h0 i (x + k) (fun h => hx.2 ⟨x + k, h, by abel⟩), sub_zero, HubbardPlane.sq2_zero]
    have sN : HasSum (fun x => HubbardPlane.sq2 (ψ i x)) (∑ x ∈ Ω, HubbardPlane.sq2 (ψ i x)) :=
      hasSum_sum_of_ne_finset_zero fun x hx => by simp [h0 i x hx, HubbardPlane.sq2]
    have sN' : HasSum (fun x => HubbardPlane.sq2 (ψ i (x + k))) (∑ x ∈ Ω, HubbardPlane.sq2 (ψ i x)) :=
      ((Equiv.addRight k).hasSum_iff (f := fun y => HubbardPlane.sq2 (ψ i y))).mpr sN
    have sA : HasSum (fun x => HubbardPlane.sq2 (P (x + k) *ᵥ ψ i x))
        (∑ x ∈ Ω, (star (ψ i x) ⬝ᵥ P (x + k) *ᵥ ψ i x).re) := by
      have heq : (fun x => HubbardPlane.sq2 (P (x + k) *ᵥ ψ i x)) =
          fun x => (star (ψ i x) ⬝ᵥ P (x + k) *ᵥ ψ i x).re := funext fun x =>
        (HubbardPlane.dot_proj_re (hproj (x + k)) (ψ i x)).symm
      rw [heq]
      exact hasSum_sum_of_ne_finset_zero fun x hx => by simp [h0 i x hx]
    have sB0 : HasSum (fun y => (star (ψ i y) ⬝ᵥ P (y - k) *ᵥ ψ i y).re)
        (∑ y ∈ Ω, (star (ψ i y) ⬝ᵥ P (y - k) *ᵥ ψ i y).re) :=
      hasSum_sum_of_ne_finset_zero fun y hy => by simp [h0 i y hy]
    have sB : HasSum (fun x => HubbardPlane.sq2 (P x *ᵥ ψ i (x + k)))
        (∑ y ∈ Ω, (star (ψ i y) ⬝ᵥ P (y - k) *ᵥ ψ i y).re) := by
      have h1 := ((Equiv.addRight k).hasSum_iff
        (f := fun y => (star (ψ i y) ⬝ᵥ P (y - k) *ᵥ ψ i y).re)).mpr sB0
      have e : (fun y => (star (ψ i y) ⬝ᵥ P (y - k) *ᵥ ψ i y).re) ∘ (Equiv.addRight k) =
          fun x => HubbardPlane.sq2 (P x *ᵥ ψ i (x + k)) := by
        funext x; simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right]
        exact HubbardPlane.dot_proj_re (hproj x) (ψ i (x + k))
      rwa [e] at h1
    rw [← tsum_mul_left]
    simp_rw [hpt]
    have hs := sD.hasSum.sub ((((sN.add sN').sub sB).sub sA).mul_left (HubbardTexture.theta0 / 2))
    rw [hs.tsum_eq]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hmom := momTrace_multiW_gramMat .d3 n₀ s₀ Ω ψ h0
  have hturn := turnW_gramMat .d3 n₀ s₀ Ω χ ψ
  dsimp only at hturn
  simp only [↓reduceIte] at hturn
  have hform_eq : formQ .d3 (thetaVal .d3) n₀ s₀ Ω χ (gramMat Ω ψ) =
      (∑ a : Fin 3, scaleAvg n₀ s₀ fun s => (1 / (s : ℝ) ^ 2) * ∑ i : Fin N,
        ∑' x : Fin 3 → ℤ, HubbardPlane.sq2 (ψ i (x + Pi.single a (s : ℤ)) - ψ i x)) -
      thetaVal .d3 * ((1 / 2 : ℝ) *
        ∑ a : Fin 3, scaleAvg n₀ s₀ fun s => (1 / (s : ℝ) ^ 2) * ∑ i : Fin N, ∑ x ∈ Ω,
          (2 * HubbardPlane.sq2 (ψ i x) -
            (star (ψ i x) ⬝ᵥ P (x + Pi.single a (s : ℤ)) *ᵥ ψ i x).re -
            (star (ψ i x) ⬝ᵥ P (x - Pi.single a (s : ℤ)) *ᵥ ψ i x).re)) :=
    congrArg₂ (· - ·) hmom (congrArg (thetaVal .d3 * ·) hturn)
  refine hform_eq.trans ?_
  have hθ : thetaVal .d3 = HubbardTexture.theta0 := rfl
  rw [hθ]
  have hlat : ∑ i : Fin N, HubbardTexture.latQbar n₀ s₀ P (ψ i) =
      ∑ a : Fin 3, scaleAvg n₀ s₀ fun s => (1 / (s : ℝ) ^ 2) * ∑ i : Fin N,
        (1 / 2 : ℝ) * ∑' x : Fin 3 → ℤ,
          (HubbardTexture.formP (P x) (ψ i (x + Pi.single a (s : ℤ)) - ψ i x) +
            HubbardTexture.formP (P (x + Pi.single a (s : ℤ))) (ψ i (x + Pi.single a (s : ℤ)) - ψ i x)) := by
    unfold HubbardTexture.latQbar
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold HubbardTexture.scaleAvg scaleAvg
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold HubbardTexture.latQ HubbardTexture.stepZ
    dsimp only
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
    congr 1; ring
  rw [hlat, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold scaleAvg
  rw [← mul_assoc, mul_comm (HubbardTexture.theta0 * (1 / 2)), mul_assoc, ← mul_sub]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, mul_comm (HubbardTexture.theta0 * (1 / 2)), mul_assoc, ← mul_sub]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_assoc, mul_comm (HubbardTexture.theta0 * (1 / 2)), mul_assoc, ← mul_sub]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs := hshift i (Pi.single a (s : ℤ))
  linarith

/-- **Dual-weighted torus box cover:** simultaneously controls both the total torus overlap
`∑ |Q_α| ≤ (1 + 2 δ) N` AND the `Ω`-overlap `∑ |Ω ∩ Q_α| ≤ (1 + 2 δ) |Ω|`. -/
private lemma dual_windows (d : Dim) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (ε : ℝ) (L : ℕ) [NeZero L] (Ω : Finset (Site d.toNat L)),
        0 < ε → ε ≤ 1 → C₁ / ε ≤ (L : ℝ) →
        ∃ (nW M : ℕ) (c : Fin nW → Site d.toNat L) (m : Fin nW → Fin d.toNat → ℕ)
          (z : Fin nW → Site d.toNat L → ℝ),
          2 * M + 2 ≤ L ∧ (∀ α j, m α j ≤ M) ∧
          (∀ α x, z α x ≠ 0 →
            ∃ u : Fin d.toNat → ℕ, (∀ j, 1 ≤ u j ∧ u j + 1 < m α j) ∧ x = torPt (c α) u) ∧
          (∀ x, ∑ α, z α x ^ 2 = 1) ∧
          (∀ x a, ∑ α, (z α (x + Pi.single a 1) - z α x) ^ 2 ≤ δ * ε ^ 2) ∧
          (∑ α, ((boxPts (m α)).card : ℝ)) ≤ (1 + 2 * δ) * (torusSites d L : ℝ) ∧
          (∑ α, (((boxPts (m α)).filter fun u => torPt (c α) u ∈ Ω).card : ℝ)) ≤
            (1 + 2 * δ) * (Ω.card : ℝ) := by
  have hd1 : 1 ≤ d.toNat := by cases d <;> decide
  obtain ⟨C₁, hC₁, hwin⟩ := HubbardDoping.Body.windows d.toNat hd1 δ hδ hδ1
  refine ⟨C₁, hC₁, fun ε L _ Ω hε hε1 hL => ?_⟩
  have hNpos : (0 : ℝ) < (torusSites d L : ℝ) := by
    unfold torusSites; exact_mod_cast pow_pos (NeZero.pos L) d.toNat
  have hcard_univ : (Fintype.card (Site d.toNat L) : ℝ) = (torusSites d L : ℝ) := by
    have hnat : Fintype.card (Site d.toNat L) = torusSites d L := by
      unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact_mod_cast hnat
  let W : Site d.toNat L → ℝ := fun x =>
    (torusSites d L : ℝ)⁻¹ + if Ω.card = 0 then 0 else if x ∈ Ω then (Ω.card : ℝ)⁻¹ else 0
  have hWnn : ∀ x, 0 ≤ W x := fun x => by
    dsimp only [W]; split_ifs <;> positivity
  obtain ⟨nW, M, c, m, z, hML, hm, hsupp, hsq, hdiff, hcov⟩ := hwin ε L W hε hε1 hL hWnn
  -- Every site `x` lies in at least one box `Q_α`
  have hcover_pt : ∀ x : Site d.toNat L,
      (1 : ℝ) ≤ ∑ α : Fin nW, ∑ u ∈ boxPts (m α), if torPt (c α) u = x then (1 : ℝ) else 0 := by
    intro x
    have hex : ∃ α : Fin nW, z α x ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 := hsq x
      simp [hall] at h0
    obtain ⟨α, hα⟩ := hex
    obtain ⟨u, hu, hxu⟩ := hsupp α x hα
    have hu_mem : u ∈ boxPts (m α) := Fintype.mem_piFinset.mpr fun j =>
      Finset.mem_range.mpr (by have := (hu j).2; omega)
    have hinner : (1 : ℝ) ≤ ∑ v ∈ boxPts (m α), if torPt (c α) v = x then (1 : ℝ) else 0 := by
      calc (1 : ℝ) = if torPt (c α) u = x then (1 : ℝ) else 0 := (if_pos hxu.symm).symm
        _ ≤ ∑ v ∈ boxPts (m α), if torPt (c α) v = x then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun v => if torPt (c α) v = x then (1 : ℝ) else 0)
              (fun v _ => by split_ifs <;> norm_num) hu_mem
    exact hinner.trans (Finset.single_le_sum
      (f := fun β : Fin nW => ∑ v ∈ boxPts (m β), if torPt (c β) v = x then (1 : ℝ) else 0)
      (fun β _ => Finset.sum_nonneg fun v _ => by split_ifs <;> norm_num) (Finset.mem_univ α))
  -- Lower bounds: `∑ |Q_α| ≥ N` and `∑ |Ω ∩ Q_α| ≥ |Ω|`
  have hQ_ge : (torusSites d L : ℝ) ≤ ∑ α : Fin nW, ((boxPts (m α)).card : ℝ) := by
    have h1 : (torusSites d L : ℝ) = ∑ _x : Site d.toNat L, (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_univ]
    have h2 : ∑ x : Site d.toNat L, ∑ α : Fin nW, ∑ u ∈ boxPts (m α),
          (if torPt (c α) u = x then (1 : ℝ) else 0) =
        ∑ α : Fin nW, ((boxPts (m α)).card : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      simp [Finset.sum_const]
    rw [h1, ← h2]
    exact Finset.sum_le_sum fun x _ => hcover_pt x
  have hΩ_ge : (Ω.card : ℝ) ≤
      ∑ α : Fin nW, (((boxPts (m α)).filter fun u => torPt (c α) u ∈ Ω).card : ℝ) := by
    have h1 : (Ω.card : ℝ) = ∑ _x ∈ Ω, (1 : ℝ) := by simp
    have h2 : ∑ x ∈ Ω, ∑ α : Fin nW, ∑ u ∈ boxPts (m α),
          (if torPt (c α) u = x then (1 : ℝ) else 0) =
        ∑ α : Fin nW, (((boxPts (m α)).filter fun u => torPt (c α) u ∈ Ω).card : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : torPt (c α) u ∈ Ω <;> simp [hu]
    rw [h1, ← h2]
    exact Finset.sum_le_sum fun x _ => hcover_pt x
  refine ⟨nW, M, c, m, z, hML, hm, hsupp, hsq, hdiff, ?_, ?_⟩
  · by_cases hΩ0 : Ω.card = 0
    · have hW_eq : ∀ x, W x = (torusSites d L : ℝ)⁻¹ := fun x => by simp [W, hΩ0]
      simp_rw [hW_eq, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard_univ] at hcov
      rw [mul_inv_cancel₀ hNpos.ne', mul_one, ← Finset.sum_mul] at hcov
      have hle := (mul_inv_le_iff₀ hNpos).mp hcov
      nlinarith
    · have hΩpos : (0 : ℝ) < (Ω.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hΩ0)
      have hWsum : ∑ x : Site d.toNat L, W x = 2 := by
        simp only [W, hΩ0, ↓reduceIte]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_univ,
          mul_inv_cancel₀ hNpos.ne', Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_inv_cancel₀ hΩpos.ne']; ring
      have hLHS : ∑ α : Fin nW, ∑ u ∈ boxPts (m α), W (torPt (c α) u) =
          (∑ α : Fin nW, ((boxPts (m α)).card : ℝ)) * (torusSites d L : ℝ)⁻¹ +
          (∑ α : Fin nW, (((boxPts (m α)).filter fun u => torPt (c α) u ∈ Ω).card : ℝ)) *
            (Ω.card : ℝ)⁻¹ := by
        simp only [W, hΩ0, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.sum_mul]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
      rw [hWsum, hLHS] at hcov
      have hΩ_ge1 : (1 : ℝ) ≤
          (∑ α : Fin nW, (((boxPts (m α)).filter fun u => torPt (c α) u ∈ Ω).card : ℝ)) *
            (Ω.card : ℝ)⁻¹ := by
        rwa [le_mul_inv_iff₀ hΩpos, one_mul]
      have hQ_le1 : (∑ α : Fin nW, ((boxPts (m α)).card : ℝ)) * (torusSites d L : ℝ)⁻¹ ≤ 1 + 2 * δ := by
        linarith
      exact (mul_inv_le_iff₀ hNpos).mp hQ_le1
  · by_cases hΩ0 : Ω.card = 0
    · have hΩe : Ω = ∅ := Finset.card_eq_zero.mp hΩ0
      simp [hΩe]
    · have hΩpos : (0 : ℝ) < (Ω.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hΩ0)
      have hWsum : ∑ x : Site d.toNat L, W x = 2 := by
        simp only [W, hΩ0, ↓reduceIte]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_univ,
          mul_inv_cancel₀ hNpos.ne', Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_inv_cancel₀ hΩpos.ne']; ring
      have hLHS : ∑ α : Fin nW, ∑ u ∈ boxPts (m α), W (torPt (c α) u) =
          (∑ α : Fin nW, ((boxPts (m α)).card : ℝ)) * (torusSites d L : ℝ)⁻¹ +
          (∑ α : Fin nW, (((boxPts (m α)).filter fun u => torPt (c α) u ∈ Ω).card : ℝ)) *
            (Ω.card : ℝ)⁻¹ := by
        simp only [W, hΩ0, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.sum_mul]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
      rw [hWsum, hLHS] at hcov
      have hQ_ge1 : (1 : ℝ) ≤
          (∑ α : Fin nW, ((boxPts (m α)).card : ℝ)) * (torusSites d L : ℝ)⁻¹ := by
        rwa [le_mul_inv_iff₀ hNpos, one_mul]
      have hΩ_le1 : (∑ α : Fin nW, (((boxPts (m α)).filter fun u => torPt (c α) u ∈ Ω).card : ℝ)) *
            (Ω.card : ℝ)⁻¹ ≤ 1 + 2 * δ := by
        linarith
      exact (mul_inv_le_iff₀ hΩpos).mp hΩ_le1

/-- Lifted active window `Ω_α = {u ∈ boxZD (m α) | torChD (c α) u ∈ Ω}`. -/
private def winOmega {d L : ℕ} (Ω : Finset (Site d L)) (c : Site d L) (m : Fin d → ℕ) :
    Finset (Fin d → ℤ) :=
  (boxZD m).filter fun u => torChD c u ∈ Ω

private lemma mem_winOmega {d L : ℕ} {Ω : Finset (Site d L)} {c : Site d L} {m : Fin d → ℕ}
    {u : Fin d → ℤ} : u ∈ winOmega Ω c m ↔ u ∈ boxZD m ∧ torChD c u ∈ Ω := by
  unfold winOmega
  rw [Finset.mem_filter]

private lemma card_winOmega_eq_filter_boxPts {d L : ℕ} (Ω : Finset (Site d L))
    (c : Site d L) (m : Fin d → ℕ) :
    ((winOmega Ω c m).card : ℝ) = (((boxPts m).filter fun u => torPt c u ∈ Ω).card : ℝ) := by
  have hnat : (winOmega Ω c m).card = ((boxPts m).filter fun u => torPt c u ∈ Ω).card := by
    refine Finset.card_bij' (fun (u : Fin d → ℤ) _ j => (u j).toNat)
      (fun (u : Fin d → ℕ) _ j => (u j : ℤ)) ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨hu1, hu2⟩ := mem_winOmega.mp hu
      have h1 : ∀ j, 0 ≤ u j ∧ u j < (m j : ℤ) := fun j => Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hu1 j)
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
        Finset.mem_range.mpr (by have := h1 j; omega), ?_⟩
      have hpt : torPt c (fun j => (u j).toNat) = torChD c u := by
        funext j; simp only [torPt, torChD]
        congr 1; rw [← Int.cast_natCast, Int.toNat_of_nonneg (h1 j).1]
      rwa [hpt]
    · intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
      refine mem_winOmega.mpr ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr
        ⟨by positivity, by exact_mod_cast Finset.mem_range.mp (Fintype.mem_piFinset.mp hu1 j)⟩, ?_⟩
      have hch : torChD c (fun j => (u j : ℤ)) = torPt c u := by
        funext j; simp [torPt, torChD]
      rwa [hch]
    · intro u hu
      have h1 := (mem_winOmega.mp hu).1
      funext j
      exact Int.toNat_of_nonneg (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp h1 j)).1
    · intro u _
      funext j; simp
  exact_mod_cast hnat

/-- Un-normalized window 1-RDM `Γ̃_{ω,α} = S_ω • Γ_{ω,α}` directly from label amplitudes `ampl`. -/
private def rawGamma (d : Dim) (L : ℕ) [NeZero L] (l : ℕ) (v : Site d.toNat L)
    (sg : Site d.toNat L → Site d.toNat L → ℝ)
    (f : Finset (Site d.toNat L) → Cfg (Site d.toNat L) → ℂ)
    (Ω : Finset (Site d.toNat L)) (c : Site d.toNat L) (m : Fin d.toNat → ℕ)
    (z : Site d.toNat L → ℝ) (ω : Site d.toNat L → Label (Site d.toNat L)) :
    Matrix (↥(winOmega Ω c m) × Fin 2) (↥(winOmega Ω c m) × Fin 2) ℂ :=
  let Fω : Finset (Site d.toNat L) → ℂ := fun X => ampl (cellIdx l v) X ω (f X)
  Matrix.of fun ⟨u, a⟩ ⟨u', b⟩ =>
    let x := torChD c u.1
    let y := torChD c u'.1
    (z x : ℂ) * (z y : ℂ) * cbarD l v ω x a * star (cbarD l v ω y b) *
      ∑ Y : Finset (Site d.toNat L), amp sg Fω Y x * star (amp sg Fω Y y)

/-- Label weight `S_ω = ∑_X ‖ampl (cellIdx l v) X ω (f X)‖^2`. -/
private def labelWeight {d L : ℕ} [NeZero L] (l : ℕ) (v : Site d L)
    (f : Finset (Site d L) → Cfg (Site d L) → ℂ)
    (ω : Site d L → Label (Site d L)) : ℝ :=
  ∑ X : Finset (Site d L), ‖ampl (cellIdx l v) X ω (f X)‖ ^ 2

/-- Normalized admissible window 1-RDM `Γ_{ω,α} = S_ω⁻¹ • Γ̃_{ω,α}` (zero if `S_ω = 0`). -/
private def normGamma (d : Dim) (L : ℕ) [NeZero L] (l : ℕ) (v : Site d.toNat L)
    (sg : Site d.toNat L → Site d.toNat L → ℝ)
    (f : Finset (Site d.toNat L) → Cfg (Site d.toNat L) → ℂ)
    (Ω : Finset (Site d.toNat L)) (c : Site d.toNat L) (m : Fin d.toNat → ℕ)
    (z : Site d.toNat L → ℝ) (ω : Site d.toNat L → Label (Site d.toNat L)) :
    Matrix (↥(winOmega Ω c m) × Fin 2) (↥(winOmega Ω c m) × Fin 2) ℂ :=
  if labelWeight l v f ω = 0 then 0
  else ((labelWeight l v f ω)⁻¹ : ℂ) • rawGamma d L l v sg f Ω c m z ω

private lemma rawGamma_eq_smul_normGamma (d : Dim) (L : ℕ) [NeZero L] (l : ℕ) (v : Site d.toNat L)
    (sg : Site d.toNat L → Site d.toNat L → ℝ)
    (f : Finset (Site d.toNat L) → Cfg (Site d.toNat L) → ℂ)
    (Ω : Finset (Site d.toNat L)) (c : Site d.toNat L) (m : Fin d.toNat → ℕ)
    (z : Site d.toNat L → ℝ) (ω : Site d.toNat L → Label (Site d.toNat L)) :
    rawGamma d L l v sg f Ω c m z ω =
      (labelWeight l v f ω : ℂ) • normGamma d L l v sg f Ω c m z ω := by
  unfold normGamma
  by_cases hS : labelWeight l v f ω = 0
  · rw [if_pos hS, hS, Complex.ofReal_zero, zero_smul]
    have hF0 : ∀ X, ampl (cellIdx l v) X ω (f X) = 0 := fun X => by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun X _ => sq_nonneg ‖ampl (cellIdx l v) X ω (f X)‖)).1
        hS X (Finset.mem_univ X)
      simpa using h
    have ha0 : ∀ Y x, amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y x = 0 := fun Y x => by
      unfold amp; split_ifs
      · rfl
      · dsimp only; rw [hF0, smul_zero]
    ext ⟨u, a⟩ ⟨u', b⟩
    simp [rawGamma, ha0]
  · rw [if_neg hS, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hS), one_smul]

private lemma normGamma_eq_gramMat (d : Dim) (L : ℕ) [NeZero L] (l : ℕ) (v : Site d.toNat L)
    (sg : Site d.toNat L → Site d.toNat L → ℝ)
    (f : Finset (Site d.toNat L) → Cfg (Site d.toNat L) → ℂ)
    (Ω : Finset (Site d.toNat L)) (c : Site d.toNat L) (m : Fin d.toNat → ℕ)
    (z : Site d.toNat L → ℝ) (ω : Site d.toNat L → Label (Site d.toNat L)) :
    let e := (Fintype.equivFin (Finset (Site d.toNat L))).symm
    let r : ℝ := if labelWeight l v f ω = 0 then 0 else (Real.sqrt (labelWeight l v f ω))⁻¹
    let Fω : Finset (Site d.toNat L) → ℂ := fun X => (r : ℂ) * ampl (cellIdx l v) X ω (f X)
    let ψ : Fin (Fintype.card (Finset (Site d.toNat L))) → (Fin d.toNat → ℤ) → Fin 2 → ℂ :=
      fun i u => if u ∈ winOmega Ω c m then
        fun a => (z (torChD c u) : ℂ) * cbarD l v ω (torChD c u) a * amp sg Fω (e i) (torChD c u)
      else 0
    normGamma d L l v sg f Ω c m z ω = gramMat (winOmega Ω c m) ψ := by
  intro e r Fω ψ
  have hS0 : 0 ≤ labelWeight l v f ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hamp : ∀ Y x, amp sg Fω Y x = (r : ℂ) * amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y x := by
    intro Y x; unfold amp Fω; split_ifs
    · ring
    · simp only [smul_eq_mul]; ring
  ext ⟨u, a⟩ ⟨u', b⟩
  simp only [gramMat, Matrix.of_apply, ψ, u.2, u'.2, ↓reduceIte]
  rw [Equiv.sum_comp e fun Y =>
    ((z (torChD c u.1) : ℂ) * cbarD l v ω (torChD c u.1) a * amp sg Fω Y (torChD c u.1)) *
      star ((z (torChD c u'.1) : ℂ) * cbarD l v ω (torChD c u'.1) b * amp sg Fω Y (torChD c u'.1))]
  unfold normGamma
  by_cases hS : labelWeight l v f ω = 0
  · rw [if_pos hS]
    have hr0 : r = 0 := if_pos hS
    simp [hr0, hamp]
  · rw [if_neg hS]
    have hr_sq : ((r : ℂ) * star (r : ℂ)) = ((labelWeight l v f ω : ℝ)⁻¹ : ℂ) := by
      simp only [r, if_neg hS, Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal,
        ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hS0]
    simp only [rawGamma, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [hamp, hamp, star_mul', star_mul', star_mul', Complex.star_def, Complex.conj_ofReal]
    have hrr : (r : ℂ) * (starRingEnd ℂ) (r : ℂ) = ((labelWeight l v f ω : ℝ) : ℂ)⁻¹ := by
      simpa [Complex.star_def, Complex.ofReal_inv] using hr_sq
    linear_combination
      ((z (torChD c u.1) : ℂ) * (z (torChD c u'.1) : ℂ) *
        cbarD l v ω (torChD c u.1) a * (starRingEnd ℂ) (cbarD l v ω (torChD c u'.1) b) *
        amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y (torChD c u.1) *
        (starRingEnd ℂ) (amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y (torChD c u'.1))) * hrr.symm

private lemma normGamma_admissible (d : Dim) (L : ℕ) [NeZero L] (l : ℕ) (v : Site d.toNat L)
    (sg : Site d.toNat L → Site d.toNat L → ℝ) (hsg : IsSignRule sg)
    (f : Finset (Site d.toNat L) → Cfg (Site d.toNat L) → ℂ)
    (Ω : Finset (Site d.toNat L)) (c : Site d.toNat L) (m : Fin d.toNat → ℕ)
    (hm : ∀ j, m j ≤ L) (z : Site d.toNat L → ℝ) (hz : ∀ x, |z x| ≤ 1)
    (ω : Site d.toNat L → Label (Site d.toNat L)) :
    IsAdmissibleGamma (winOmega Ω c m) (fun u => cbarD l v ω (torChD c u))
      (normGamma d L l v sg f Ω c m z ω) := by
  rw [normGamma_eq_gramMat]
  let e := (Fintype.equivFin (Finset (Site d.toNat L))).symm
  let r : ℝ := if labelWeight l v f ω = 0 then 0 else (Real.sqrt (labelWeight l v f ω))⁻¹
  let Fω : Finset (Site d.toNat L) → ℂ := fun X => (r : ℂ) * ampl (cellIdx l v) X ω (f X)
  refine gramMat_admissible _ _ _ (fun u _ => cbarD_norm_sq l v ω (torChD c u)) (fun i u hu => ?_) (fun φ => ?_)
  · simp only [if_pos hu]
    funext a
    simp only [rankOneProj, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two]
    have hunit : ∑ b : Fin 2, star (cbarD l v ω (torChD c u) b) * cbarD l v ω (torChD c u) b = 1 := by
      simpa [ip, dotProduct, Pi.star_apply] using cbarD_ip l v ω (torChD c u)
    rw [Fin.sum_univ_two] at hunit
    linear_combination
      (cbarD l v ω (torChD c u) a * (z (torChD c u) : ℂ) * amp sg Fω (e i) (torChD c u)) * hunit
  · have hF_le : ∑ X, ‖Fω X‖ ^ 2 ≤ 1 := by
      dsimp only [Fω, r]
      by_cases hS : labelWeight l v f ω = 0
      · simp [hS]
      · rw [if_neg hS]
        have hSpos : 0 < labelWeight l v f ω :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hS)
        refine le_of_eq ?_
        calc ∑ X, ‖((Real.sqrt (labelWeight l v f ω))⁻¹ : ℝ) * ampl (cellIdx l v) X ω (f X)‖ ^ 2
            = (Real.sqrt (labelWeight l v f ω))⁻¹ ^ 2 * labelWeight l v f ω := by
              unfold labelWeight; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun X _ => ?_
              rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          _ = 1 := by rw [inv_pow, Real.sq_sqrt hSpos.le, inv_mul_cancel₀ hSpos.ne']
    have hsum_e : ∑ i : Fin (Fintype.card (Finset (Site d.toNat L))),
        ‖∑ u ∈ winOmega Ω c m, star (φ u) ⬝ᵥ
          (if u ∈ winOmega Ω c m then
            fun a => (z (torChD c u) : ℂ) * cbarD l v ω (torChD c u) a * amp sg Fω (e i) (torChD c u)
          else 0)‖ ^ 2 =
        ∑ Y : Finset (Site d.toNat L),
          ‖∑ u : ↥(winOmega Ω c m),
            ((z (torChD c u.1) : ℂ) * ip (φ u.1) (cbarD l v ω (torChD c u.1))) *
              amp sg Fω Y (torChD c u.1)‖ ^ 2 := by
      rw [Equiv.sum_comp e (fun Y => ‖∑ u ∈ winOmega Ω c m, star (φ u) ⬝ᵥ
          (if u ∈ winOmega Ω c m then
            fun a => (z (torChD c u) : ℂ) * cbarD l v ω (torChD c u) a * amp sg Fω Y (torChD c u)
          else 0)‖ ^ 2)]
      refine Finset.sum_congr rfl fun Y _ => ?_
      congr 2
      rw [← Finset.sum_coe_sort (winOmega Ω c m) (fun u => star (φ u) ⬝ᵥ
          (if u ∈ winOmega Ω c m then
            fun a => (z (torChD c u) : ℂ) * cbarD l v ω (torChD c u) a * amp sg Fω Y (torChD c u)
          else 0))]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [u.2, ↓reduceIte, ip, dotProduct, Fin.sum_univ_two, Pi.star_apply]; ring
    rw [hsum_e]
    have hinj : Function.Injective (fun u : ↥(winOmega Ω c m) => torChD c u.1) := fun u u' h =>
      Subtype.ext (torChD_inj c m hm (mem_winOmega.mp u.2).1 (mem_winOmega.mp u'.2).1 h)
    let coeff : ↥(winOmega Ω c m) → ℂ := fun u =>
      (z (torChD c u.1) : ℂ) * ip (φ u.1) (cbarD l v ω (torChD c u.1))
    let b : Site d.toNat L → ℂ := Function.extend (fun u : ↥(winOmega Ω c m) => torChD c u.1) coeff 0
    have hpb : ∑ Y : Finset (Site d.toNat L), ‖∑ u : ↥(winOmega Ω c m), coeff u * amp sg Fω Y (torChD c u.1)‖ ^ 2 ≤
        (∑ u : ↥(winOmega Ω c m), ‖coeff u‖ ^ 2) * ∑ X, ‖Fω X‖ ^ 2 := by
      have h1 : ∀ Y, ∑ u : ↥(winOmega Ω c m), coeff u * amp sg Fω Y (torChD c u.1) =
          ∑ x, b x * amp sg Fω Y x := fun Y =>
        Fintype.sum_of_injective (fun u : ↥(winOmega Ω c m) => torChD c u.1) hinj
          (fun u => coeff u * amp sg Fω Y (torChD c u.1)) (fun x => b x * amp sg Fω Y x)
          (fun x hx => by simp [b, Function.extend_apply' _ _ _ hx])
          (fun u => by simp [b, hinj.extend_apply])
      have h2 : ∑ u : ↥(winOmega Ω c m), ‖coeff u‖ ^ 2 = ∑ x, ‖b x‖ ^ 2 :=
        Fintype.sum_of_injective (fun u : ↥(winOmega Ω c m) => torChD c u.1) hinj
          (fun u => ‖coeff u‖ ^ 2) (fun x => ‖b x‖ ^ 2)
          (fun x hx => by simp [b, Function.extend_apply' _ _ _ hx])
          (fun u => by simp [b, hinj.extend_apply])
      simp_rw [h1]; rw [h2]
      exact pauli_bound sg hsg.1 hsg.2 Fω b
    refine hpb.trans ((mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ => sq_nonneg _) hF_le).trans ?_)
    rw [← Finset.sum_coe_sort (winOmega Ω c m) (fun u => HubbardPlane.sq2 (φ u))]
    refine Finset.sum_le_sum fun u _ => ?_
    dsimp only [coeff]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    have hz2 : |z (torChD c u.1)| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (hz _)
    have hcs : ‖ip (φ u.1) (cbarD l v ω (torChD c u.1))‖ ^ 2 ≤ HubbardPlane.sq2 (φ u.1) := by
      have hsq : ‖ip (φ u.1) (cbarD l v ω (torChD c u.1))‖ ^ 2 +
          ‖φ u.1 0 * cbarD l v ω (torChD c u.1) 1 - φ u.1 1 * cbarD l v ω (torChD c u.1) 0‖ ^ 2 =
          HubbardPlane.sq2 (φ u.1) * HubbardPlane.sq2 (cbarD l v ω (torChD c u.1)) := by
        simp only [HubbardPlane.sq2, ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
          Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
      have hc1 : HubbardPlane.sq2 (cbarD l v ω (torChD c u.1)) = 1 := cbarD_norm_sq l v ω (torChD c u.1)
      rw [hc1, mul_one] at hsq
      linarith [sq_nonneg ‖φ u.1 0 * cbarD l v ω (torChD c u.1) 1 - φ u.1 1 * cbarD l v ω (torChD c u.1) 0‖]
    exact (mul_le_of_le_one_left (sq_nonneg _) hz2).trans hcs

open Classical in
private lemma normGamma_vanishes_flipped (d : Dim) (L : ℕ) [NeZero L] (l : ℕ) (v : Site d.toNat L)
    (sg : Site d.toNat L → Site d.toNat L → ℝ)
    (f : Finset (Site d.toNat L) → Cfg (Site d.toNat L) → ℂ)
    (Ω : Finset (Site d.toNat L)) (c : Site d.toNat L) (m : Fin d.toNat → ℕ)
    (z : Site d.toNat L → ℝ) (ω : Site d.toNat L → Label (Site d.toNat L)) :
    VanishesOn ((winOmega Ω c m).filter fun u => FlippedD l v ω (torChD c u))
      (normGamma d L l v sg f Ω c m z ω) := by
  intro u hu u' a b
  have hfl : FlippedD l v ω (torChD c u.1) := (Finset.mem_filter.mp hu).2
  have hamp0 : ∀ Y, amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y (torChD c u.1) = 0 := by
    intro Y
    unfold amp
    split_ifs with hmem
    · rfl
    · have hbad : ¬ (ω (cellIdx l v (torChD c u.1))).2 ⊆
          cellSites (cellIdx l v) (insert (torChD c u.1) Y) (cellIdx l v (torChD c u.1)) := fun hsub =>
        (Finset.mem_filter.mp (hsub hfl)).2.2 (Finset.mem_insert_self _ _)
      have hampl0 : ampl (cellIdx l v) (insert (torChD c u.1) Y) ω (f (insert (torChD c u.1) Y)) = 0 := by
        unfold ampl
        refine Finset.sum_eq_zero fun σ _ => ?_
        have hvec : cellVec (cellSites (cellIdx l v) (insert (torChD c u.1) Y) (cellIdx l v (torChD c u.1)))
            (ω (cellIdx l v (torChD c u.1))) σ = 0 := by simp [cellVec, hbad]
        have hprod : (∏ i, cellVec (cellSites (cellIdx l v) (insert (torChD c u.1) Y) i) (ω i) σ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (cellIdx l v (torChD c u.1))) hvec
        simp [hprod]
      dsimp only
      rw [hampl0, smul_zero]
  unfold normGamma rawGamma
  split_ifs <;> simp [hamp0]

private lemma momTrace_smul_real {d : ℕ} (f : TorMom d → ℝ) (Ω : Finset (Fin d → ℤ))
    (r : ℝ) (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    momTrace f Ω ((r : ℂ) • Γ) = r * momTrace f Ω Γ := by
  unfold momTrace
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  have hsum : (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
      UnitAddTorus.mFourier (y.1 - x.1) p * ((r : ℂ) • Γ) (x, i) (y, i)) =
      (r : ℂ) * (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        UnitAddTorus.mFourier (y.1 - x.1) p * Γ (x, i) (y, i)) := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, Complex.re_ofReal_mul]; ring

private lemma turnW_smul_real (d : Dim) (n₀ s₀ : ℕ) (Ω : Finset (Fin d.toNat → ℤ))
    (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ) (r : ℝ) (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    turnW d n₀ s₀ Ω χ ((r : ℂ) • Γ) = r * turnW d n₀ s₀ Ω χ Γ := by
  unfold turnW scaleAvg
  dsimp only
  rw [mul_left_comm r]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm r]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm r]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_left_comm r]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hM : (Matrix.of fun p q : Fin 2 => ((r : ℂ) • Γ) (x, p) (x, q)) =
      (r : ℂ) • Matrix.of fun p q : Fin 2 => Γ (x, p) (x, q) := by ext p q; simp
  rw [hM, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

private lemma scaled_excessX_eq_raw (d : Dim) (L : ℕ) [NeZero L] (n₀ s₀ l : ℕ) (μ : ℝ)
    (v : Site d.toNat L) (sg : Site d.toNat L → Site d.toNat L → ℝ)
    (f : Finset (Site d.toNat L) → Cfg (Site d.toNat L) → ℂ)
    (Ω : Finset (Site d.toNat L)) (c : Site d.toNat L) (m : Fin d.toNat → ℕ)
    (z : Site d.toNat L → ℝ) (ω : Site d.toNat L → Label (Site d.toNat L)) :
    labelWeight l v f ω *
      excessX d n₀ s₀ μ (winOmega Ω c m) (fun u => cbarD l v ω (torChD c u))
        (normGamma d L l v sg f Ω c m z ω) =
    formQ d (thetaVal d) n₀ s₀ (winOmega Ω c m) (fun u => cbarD l v ω (torChD c u))
      (rawGamma d L l v sg f Ω c m z ω) -
    μ * (rawGamma d L l v sg f Ω c m z ω).trace.re +
    labelWeight l v f ω * ((winOmega Ω c m).card : ℝ) * ∫ p : TorMom d.toNat, negPartE d n₀ s₀ μ p := by
  unfold excessX formQ
  rw [rawGamma_eq_smul_normGamma, momTrace_smul_real, turnW_smul_real,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  ring

private lemma measurable_cbarD {d L : ℕ} [NeZero L] (l : ℕ) (v : Site d L) (x : Site d L) (a : Fin 2) :
    Measurable fun ω : Site d L → Label (Site d L) => cbarD l v ω x a := by
  unfold cbarD
  exact Complex.continuous_conj.measurable.comp
    ((continuous_apply a).measurable.comp
      (measurable_dirVec.comp (measurable_fst.comp (measurable_pi_apply (cellIdx l v x)))))

private lemma norm_cbarD_le_one {d L : ℕ} [NeZero L] (l : ℕ) (v : Site d L)
    (ω : Site d L → Label (Site d L)) (x : Site d L) (a : Fin 2) :
    ‖cbarD l v ω x a‖ ≤ 1 := by
  have h := cbarD_norm_sq l v ω x
  have h1 : ‖cbarD l v ω x a‖ ^ 2 ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun b : Fin 2 => ‖cbarD l v ω x b‖ ^ 2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ a)
  nlinarith [norm_nonneg (cbarD l v ω x a)]

private lemma measurable_cellVec_entry' {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (σ : Cfg V) :
    Measurable fun p : Label V => cellVec A p σ := by
  intro s hs
  have hpre : (fun p : Label V => cellVec A p σ) ⁻¹' s =
      ⋃ B : Finset V, ((fun z : Dir => cellVec A (z, B) σ) ⁻¹' s) ×ˢ {B} := by
    ext ⟨z, B⟩; simp
  rw [hpre]
  refine MeasurableSet.iUnion fun B => MeasurableSet.prod ?_ (by trivial)
  have hslice : Measurable fun z : Dir => cellVec A (z, B) σ := by
    by_cases h : B ⊆ A ∧ 2 * B.card ≤ A.card
    · have heq : (fun z : Dir => cellVec A (z, B) σ) = fun z =>
          ((Real.sqrt ((A.card - 2 * B.card : ℕ) + 1) : ℝ) : ℂ) *
            ∑ κ : Cfg V, spinProj A (A.card - 2 * B.card) σ κ * prodVec A (dirVec z) B κ := by
        funext z; simp [cellVec, h, Matrix.mulVec, dotProduct]
      rw [heq]
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun κ _ =>
        measurable_const.mul (Finset.measurable_prod A fun y _ => ?_))
      unfold flipVec
      split_ifs
      · unfold perp; generalize κ y = a; fin_cases a
        · exact (Complex.continuous_conj.measurable.comp ((continuous_apply (1 : Fin 2)).measurable.comp
            measurable_dirVec)).neg
        · exact Complex.continuous_conj.measurable.comp ((continuous_apply (0 : Fin 2)).measurable.comp
            measurable_dirVec)
      · exact (continuous_apply (κ y)).measurable.comp measurable_dirVec
    · have heq : (fun z : Dir => cellVec A (z, B) σ) = fun _ => 0 := by funext z; simp [cellVec, h]
      rw [heq]; exact measurable_const
  exact hslice hs

private lemma measurable_ampl' {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ) :
    Measurable fun ω : ι → Label V => ampl cell X ω Ψ := by
  unfold ampl
  refine Finset.measurable_sum _ fun σ _ => Measurable.mul ?_ measurable_const
  refine Complex.continuous_conj.measurable.comp ?_
  exact Finset.measurable_prod _ fun i _ => (measurable_cellVec_entry' _ σ).comp (measurable_pi_apply i)

private lemma integrable_rawGamma_entry (d : Dim) (L : ℕ) [NeZero L] (l : ℕ) (v : Site d.toNat L)
    (sg : Site d.toNat L → Site d.toNat L → ℝ)
    (f : Finset (Site d.toNat L) → Cfg (Site d.toNat L) → ℂ) (hf : ∀ X, Dummy X (f X))
    (Ω : Finset (Site d.toNat L)) (c : Site d.toNat L) (m : Fin d.toNat → ℕ)
    (z : Site d.toNat L → ℝ) (p q : ↥(winOmega Ω c m) × Fin 2) :
    Integrable (fun ω => rawGamma d L l v sg f Ω c m z ω p q)
      (allMeasure (Site d.toNat L) (Site d.toNat L)) := by
  let x := torChD c p.1.1
  let y := torChD c q.1.1
  have hmeas_amp : ∀ Y (w : Site d.toNat L),
      Measurable fun ω : Site d.toNat L → Label (Site d.toNat L) =>
        amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y w := fun Y w => by
    unfold amp; split_ifs
    · exact measurable_const
    · simp only [smul_eq_mul]
      exact measurable_const.mul (measurable_ampl' (cellIdx l v) (insert w Y) (f (insert w Y)))
  have hmeas : Measurable fun ω => rawGamma d L l v sg f Ω c m z ω p q := by
    unfold rawGamma
    refine (((measurable_const.mul (measurable_cbarD l v x p.2)).mul
      (Complex.continuous_conj.measurable.comp (measurable_cbarD l v y q.2))).mul ?_)
    exact Finset.measurable_sum Finset.univ fun Y _ =>
      (hmeas_amp Y x).mul (Complex.continuous_conj.measurable.comp (hmeas_amp Y y))
  have hint_dom : Integrable (fun ω => |z x| * |z y| *
      ∑ Y : Finset (Site d.toNat L),
        ((1 / 2 : ℝ) * ‖amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y x‖ ^ 2 +
         (1 / 2 : ℝ) * ‖amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y y‖ ^ 2))
      (allMeasure (Site d.toNat L) (Site d.toNat L)) := by
    refine Integrable.const_mul (integrable_finset_sum _ fun Y _ => ?_) _
    have hi : ∀ w : Site d.toNat L, Integrable (fun ω =>
        ‖amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y w‖ ^ 2)
        (allMeasure (Site d.toNat L) (Site d.toNat L)) := fun w => by
      unfold amp; split_ifs with hw
      · simp
      · have hnorm : ∀ ω, ‖((∏ r ∈ Y, sg r w : ℝ) : ℂ) • ampl (cellIdx l v) (insert w Y) ω (f (insert w Y))‖ ^ 2 =
            (∏ r ∈ Y, sg r w) ^ 2 * ‖ampl (cellIdx l v) (insert w Y) ω (f (insert w Y))‖ ^ 2 := fun ω => by
          rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        simp_rw [hnorm]
        exact (HubbardDoping.Body.integral_ampl (cellIdx l v) (insert w Y) (f (insert w Y)) (hf _)).1.const_mul _
    exact ((hi x).const_mul _).add ((hi y).const_mul _)
  refine hint_dom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  unfold rawGamma
  simp only [Matrix.of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
  have h1 : |z x| * |z y| * ‖cbarD l v ω x p.2‖ * ‖cbarD l v ω y q.2‖ ≤ |z x| * |z y| := by
    have ha := norm_cbarD_le_one l v ω x p.2
    have hb := norm_cbarD_le_one l v ω y q.2
    have hxy : 0 ≤ |z x| * |z y| := by positivity
    calc |z x| * |z y| * ‖cbarD l v ω x p.2‖ * ‖cbarD l v ω y q.2‖
        ≤ |z x| * |z y| * 1 * 1 := by gcongr
      _ = |z x| * |z y| := by ring
  have h2 : ‖∑ Y : Finset (Site d.toNat L),
        amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y x *
          star (amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y y)‖ ≤
      ∑ Y : Finset (Site d.toNat L),
        ((1 / 2 : ℝ) * ‖amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y x‖ ^ 2 +
         (1 / 2 : ℝ) * ‖amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y y‖ ^ 2) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun Y _ => ?_)
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y x‖ -
      ‖amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y y‖)]
  exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

private lemma integrable_scaled_excessX (d : Dim) (L : ℕ) [NeZero L] (n₀ s₀ l : ℕ) (μ : ℝ)
    (v : Site d.toNat L) (sg : Site d.toNat L → Site d.toNat L → ℝ)
    (f : Finset (Site d.toNat L) → Cfg (Site d.toNat L) → ℂ) (hf : ∀ X, Dummy X (f X))
    (Ω : Finset (Site d.toNat L)) (c : Site d.toNat L) (m : Fin d.toNat → ℕ)
    (z : Site d.toNat L → ℝ) :
    Integrable (fun ω => labelWeight l v f ω *
      excessX d n₀ s₀ μ (winOmega Ω c m) (fun u => cbarD l v ω (torChD c u))
        (normGamma d L l v sg f Ω c m z ω))
      (allMeasure (Site d.toNat L) (Site d.toNat L)) := by
  simp_rw [scaled_excessX_eq_raw]
  let μall := allMeasure (Site d.toNat L) (Site d.toNat L)
  have hint_ent := integrable_rawGamma_entry d L l v sg f hf Ω c m z
  -- 1. `momTrace (multiW d n₀ s₀)` is a finite linear combination of `rawGamma` entries
  have hint_mom : Integrable (fun ω => momTrace (multiW d n₀ s₀) (winOmega Ω c m)
      (rawGamma d L l v sg f Ω c m z ω)) μall := by
    have heq : ∀ ω, momTrace (multiW d n₀ s₀) (winOmega Ω c m) (rawGamma d L l v sg f Ω c m z ω) =
        ∑ x : ↥(winOmega Ω c m), ∑ y : ↥(winOmega Ω c m), ∑ a : Fin 2,
          ((∫ p : TorMom d.toNat, ((multiW d n₀ s₀ p : ℝ) : ℂ) * UnitAddTorus.mFourier (y.1 - x.1) p) *
            rawGamma d L l v sg f Ω c m z ω (x, a) (y, a)).re := by
      intro ω
      unfold momTrace
      have hc : ∀ (x y : ↥(winOmega Ω c m)),
          Integrable (fun p : TorMom d.toNat =>
            ((multiW d n₀ s₀ p : ℝ) : ℂ) * UnitAddTorus.mFourier (y.1 - x.1) p) volume := fun x y => by
        refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
        refine Complex.continuous_ofReal.comp ?_ |>.mul (UnitAddTorus.mFourier _).continuous
        unfold multiW scaleAvg
        exact continuous_finset_sum _ fun a _ => continuous_const.mul <|
          continuous_finset_sum _ fun i _ => continuous_const.mul <|
            continuous_finset_sum _ fun s _ =>
              (((UnitAddTorus.mFourier _).continuous.sub continuous_const).norm.pow 2).div_const _
      have hint_all : Integrable (fun p : TorMom d.toNat =>
          ∑ x : ↥(winOmega Ω c m), ∑ y : ↥(winOmega Ω c m), ∑ a : Fin 2,
            (((multiW d n₀ s₀ p : ℝ) : ℂ) * UnitAddTorus.mFourier (y.1 - x.1) p) *
              rawGamma d L l v sg f Ω c m z ω (x, a) (y, a)) volume :=
        integrable_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ =>
          integrable_finset_sum _ fun a _ => (hc x y).mul_const _
      have hpt : ∀ p : TorMom d.toNat,
          multiW d n₀ s₀ p * (∑ x : ↥(winOmega Ω c m), ∑ y : ↥(winOmega Ω c m), ∑ a : Fin 2,
            UnitAddTorus.mFourier (y.1 - x.1) p * rawGamma d L l v sg f Ω c m z ω (x, a) (y, a)).re =
          (∑ x : ↥(winOmega Ω c m), ∑ y : ↥(winOmega Ω c m), ∑ a : Fin 2,
            (((multiW d n₀ s₀ p : ℝ) : ℂ) * UnitAddTorus.mFourier (y.1 - x.1) p) *
              rawGamma d L l v sg f Ω c m z ω (x, a) (y, a)).re := fun p => by
        rw [← Complex.re_ofReal_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      simp_rw [hpt]
      have hre_all : (∫ p : TorMom d.toNat, (∑ x : ↥(winOmega Ω c m), ∑ y : ↥(winOmega Ω c m), ∑ a : Fin 2,
          (((multiW d n₀ s₀ p : ℝ) : ℂ) * UnitAddTorus.mFourier (y.1 - x.1) p) *
            rawGamma d L l v sg f Ω c m z ω (x, a) (y, a)).re) =
        (∫ p : TorMom d.toNat, ∑ x : ↥(winOmega Ω c m), ∑ y : ↥(winOmega Ω c m), ∑ a : Fin 2,
          (((multiW d n₀ s₀ p : ℝ) : ℂ) * UnitAddTorus.mFourier (y.1 - x.1) p) *
            rawGamma d L l v sg f Ω c m z ω (x, a) (y, a)).re :=
        Complex.reCLM.integral_comp_comm hint_all
      rw [hre_all, integral_finset_sum _ (fun x _ => integrable_finset_sum _ fun y _ =>
          integrable_finset_sum _ fun a _ => (hc x y).mul_const _), Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finset_sum _ (fun y _ => integrable_finset_sum _ fun a _ => (hc x y).mul_const _),
        Complex.re_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [integral_finset_sum _ (fun a _ => (hc x y).mul_const _), Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => by rw [integral_mul_const]
    simp_rw [heq]
    refine integrable_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ =>
      integrable_finset_sum _ fun a _ => ?_
    exact Complex.reCLM.integrable_comp ((hint_ent (x, a) (y, a)).const_mul _)
  -- 2. `turnW` is a finite linear combination of bounded measurable functions times `rawGamma` entries
  have hint_turn : Integrable (fun ω => turnW d n₀ s₀ (winOmega Ω c m)
      (fun u => cbarD l v ω (torChD c u)) (rawGamma d L l v sg f Ω c m z ω)) μall := by
    have hM_mb : ∀ (u : Fin d.toNat → ℤ) (r c' : Fin 2),
        Measurable (fun ω : Site d.toNat L → Label (Site d.toNat L) =>
          (if d = .d3 then (if u ∈ winOmega Ω c m then rankOneProj (cbarD l v ω (torChD c u)) else 0)
           else HubbardPlane.signN (if u ∈ winOmega Ω c m then rankOneProj (cbarD l v ω (torChD c u)) else 0)) r c') ∧
        ∀ ω, ‖(if d = .d3 then (if u ∈ winOmega Ω c m then rankOneProj (cbarD l v ω (torChD c u)) else 0)
           else HubbardPlane.signN (if u ∈ winOmega Ω c m then rankOneProj (cbarD l v ω (torChD c u)) else 0)) r c'‖ ≤ 4 := by
      intro u r c'
      have hP_m : ∀ i j : Fin 2, Measurable fun ω => rankOneProj (cbarD l v ω (torChD c u)) i j := fun i j =>
        (measurable_cbarD l v (torChD c u) i).mul
          (Complex.continuous_conj.measurable.comp (measurable_cbarD l v (torChD c u) j))
      have hP_b : ∀ ω (i j : Fin 2), ‖rankOneProj (cbarD l v ω (torChD c u)) i j‖ ≤ 1 := fun ω i j => by
        simp only [rankOneProj, Matrix.of_apply, norm_mul, norm_star]
        exact mul_le_one₀ (norm_cbarD_le_one l v ω _ i) (norm_nonneg _) (norm_cbarD_le_one l v ω _ j)
      by_cases hu : u ∈ winOmega Ω c m
      · simp only [if_pos hu]
        by_cases hd : d = .d3
        · simp only [if_pos hd]
          exact ⟨hP_m r c', fun ω => (hP_b ω r c').trans (by norm_num)⟩
        · simp only [if_neg hd]
          unfold HubbardPlane.signN
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
            Fin.sum_univ_two]
          refine ⟨(measurable_const.mul (hP_m r c')).sub (((hP_m 0 0).add (hP_m 1 1)).mul measurable_const), fun ω => ?_⟩
          have h1 : ‖(2 : ℂ) * rankOneProj (cbarD l v ω (torChD c u)) r c'‖ ≤ 2 := by
            rw [norm_mul, Complex.norm_ofNat]; linarith [hP_b ω r c']
          have h2 : ‖(rankOneProj (cbarD l v ω (torChD c u)) 0 0 +
              rankOneProj (cbarD l v ω (torChD c u)) 1 1) * (1 : Matrix (Fin 2) (Fin 2) ℂ) r c'‖ ≤ 2 := by
            rw [norm_mul]
            have ho : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) r c'‖ ≤ 1 := by
              by_cases hrc : r = c'
              · subst hrc; simp
              · simp [hrc]
            have hs : ‖rankOneProj (cbarD l v ω (torChD c u)) 0 0 +
                rankOneProj (cbarD l v ω (torChD c u)) 1 1‖ ≤ 2 :=
              (norm_add_le _ _).trans (by linarith [hP_b ω 0 0, hP_b ω 1 1])
            exact (mul_le_mul hs ho (norm_nonneg _) (by norm_num)).trans (by norm_num)
          exact (norm_sub_le _ _).trans (by linarith)
      · have h0 : ∀ ω, (if d = .d3 then (if u ∈ winOmega Ω c m then rankOneProj (cbarD l v ω (torChD c u)) else 0)
            else HubbardPlane.signN (if u ∈ winOmega Ω c m then rankOneProj (cbarD l v ω (torChD c u)) else 0)) r c' = 0 := by
          intro ω
          rw [ite_eq_right hu]
          by_cases hd : d = .d3
          · rw [ite_eq_left hd]; rfl
          · rw [ite_eq_right hd]
            change HubbardPlane.signN 0 r c' = 0
            simp [HubbardPlane.signN]
        simp_rw [h0]
        exact ⟨measurable_const, fun _ => by simp⟩
    unfold turnW scaleAvg
    refine Integrable.const_mul (integrable_finset_sum _ fun a _ =>
      Integrable.const_mul (integrable_finset_sum _ fun j _ =>
        Integrable.const_mul (integrable_finset_sum _ fun s _ =>
          Integrable.const_mul (integrable_finset_sum _ fun x _ => ?_) _) _) _) _
    have hexp : ∀ ω, (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (if d = .d3 then (if x.1 + Pi.single a (s : ℤ) ∈ winOmega Ω c m then
              rankOneProj (cbarD l v ω (torChD c (x.1 + Pi.single a (s : ℤ)))) else 0)
            else HubbardPlane.signN (if x.1 + Pi.single a (s : ℤ) ∈ winOmega Ω c m then
              rankOneProj (cbarD l v ω (torChD c (x.1 + Pi.single a (s : ℤ)))) else 0)) -
          (if d = .d3 then (if x.1 - Pi.single a (s : ℤ) ∈ winOmega Ω c m then
              rankOneProj (cbarD l v ω (torChD c (x.1 - Pi.single a (s : ℤ)))) else 0)
            else HubbardPlane.signN (if x.1 - Pi.single a (s : ℤ) ∈ winOmega Ω c m then
              rankOneProj (cbarD l v ω (torChD c (x.1 - Pi.single a (s : ℤ)))) else 0))) *
          Matrix.of fun r c' => rawGamma d L l v sg f Ω c m z ω (x, r) (x, c')).trace.re =
        ∑ r : Fin 2, ∑ c' : Fin 2, (((2 : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) r c' -
          (if d = .d3 then (if x.1 + Pi.single a (s : ℤ) ∈ winOmega Ω c m then
              rankOneProj (cbarD l v ω (torChD c (x.1 + Pi.single a (s : ℤ)))) else 0)
            else HubbardPlane.signN (if x.1 + Pi.single a (s : ℤ) ∈ winOmega Ω c m then
              rankOneProj (cbarD l v ω (torChD c (x.1 + Pi.single a (s : ℤ)))) else 0)) r c' -
          (if d = .d3 then (if x.1 - Pi.single a (s : ℤ) ∈ winOmega Ω c m then
              rankOneProj (cbarD l v ω (torChD c (x.1 - Pi.single a (s : ℤ)))) else 0)
            else HubbardPlane.signN (if x.1 - Pi.single a (s : ℤ) ∈ winOmega Ω c m then
              rankOneProj (cbarD l v ω (torChD c (x.1 - Pi.single a (s : ℤ)))) else 0)) r c') *
          rawGamma d L l v sg f Ω c m z ω (x, c') (x, r)).re := fun ω => by
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Complex.re_sum]
    simp_rw [hexp]
    refine integrable_finset_sum _ fun r _ => integrable_finset_sum _ fun c' _ => ?_
    refine Complex.reCLM.integrable_comp ?_
    have hm1 := hM_mb (x.1 + Pi.single a (s : ℤ)) r c'
    have hm2 := hM_mb (x.1 - Pi.single a (s : ℤ)) r c'
    refine ((hint_ent (x, c') (x, r)).norm.const_mul 10).mono' ?_ (Eventually.of_forall fun ω => ?_)
    · exact (((measurable_const.sub hm1.1).sub hm2.1).aestronglyMeasurable).mul
        (hint_ent (x, c') (x, r)).aestronglyMeasurable
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have ho : ‖(2 : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) r c'‖ ≤ 2 := by
        rw [norm_mul, Complex.norm_ofNat]
        by_cases hrc : r = c'
        · subst hrc; simp
        · simp [hrc]
      have hsub := norm_sub_le ((2 : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) r c')
        ((if d = .d3 then (if x.1 + Pi.single a (s : ℤ) ∈ winOmega Ω c m then
            rankOneProj (cbarD l v ω (torChD c (x.1 + Pi.single a (s : ℤ)))) else 0)
          else HubbardPlane.signN (if x.1 + Pi.single a (s : ℤ) ∈ winOmega Ω c m then
            rankOneProj (cbarD l v ω (torChD c (x.1 + Pi.single a (s : ℤ)))) else 0)) r c')
      exact (norm_sub_le _ _).trans (by linarith [hsub, hm1.2 ω, hm2.2 ω])
  -- 3. `trace` and `labelWeight`
  have hint_tr : Integrable (fun ω => (rawGamma d L l v sg f Ω c m z ω).trace.re) μall := by
    have htr : ∀ ω, (rawGamma d L l v sg f Ω c m z ω).trace.re =
        ∑ p : ↥(winOmega Ω c m) × Fin 2, (rawGamma d L l v sg f Ω c m z ω p p).re := fun ω => by
      rw [Matrix.trace, Complex.re_sum]; rfl
    simp_rw [htr]
    exact integrable_finset_sum _ fun p _ => Complex.reCLM.integrable_comp (hint_ent p p)
  have hint_S : Integrable (fun ω => labelWeight l v f ω) μall :=
    integrable_finset_sum _ fun X _ => (HubbardDoping.Body.integral_ampl _ _ _ (hf X)).1
  exact ((hint_mom.sub (hint_turn.const_mul _)).sub (hint_tr.const_mul _)).add
    ((hint_S.mul_const _).mul_const _)

/-- Helper to choose dyadic base scale `s₀` from `η` and `μ`. -/
private lemma choose_scale_s0 (n₀ : ℕ) {η μ : ℝ} (hη : 0 < η) (hμ : 0 < μ)
    (h : Real.sqrt μ * 2 ^ n₀ ≤ η) :
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧ η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) ∧ Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η := by
  have hq : 0 < Real.sqrt μ * 2 ^ n₀ := by positivity
  set q := Real.sqrt μ * 2 ^ n₀ with hqdef
  have h1 : 1 ≤ η / q := (one_le_div hq).2 h
  have hs : 1 ≤ ⌊η / q⌋₊ := Nat.le_floor (by simpa using h1)
  have h2 : ((⌊η / q⌋₊ : ℕ) : ℝ) ≤ η / q := Nat.floor_le (by positivity)
  have h3 : η / q < (⌊η / q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs' : (1 : ℝ) ≤ (⌊η / q⌋₊ : ℝ) := by exact_mod_cast hs
  have e : ∀ t : ℝ, Real.sqrt μ * (2 ^ n₀ * t) = q * t := fun t => by rw [hqdef]; ring
  refine ⟨⌊η / q⌋₊, hs, ?_, ?_⟩
  · rw [e]
    have h4 : η < q * ((⌊η / q⌋₊ : ℝ) + 1) := by rw [div_lt_iff₀ hq] at h3; linarith
    nlinarith
  · rw [e]; rw [le_div_iff₀ hq] at h2; linarith

set_option maxHeartbeats 1600000 in
/-- **2D Coupled Retained-Excess Bound** (retaining `∫ S_ω ∑_α excessX(Γ_{ω,α}) dω` on the exact
`allMeasure` with dual-weighted box cover and small cell scale `l * ε ≤ ζ`). -/
private lemma coupled_retained_excess_2D (ζ c_min c_max : ℝ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hcmin : 0 < c_min) (hcmax : c_min ≤ c_max)
    (η_bound : ℕ → ℝ) (hηb : ∀ k, 0 < η_bound k)
    (μ_bound : ℕ → ℝ → ℝ) (hμb : ∀ k r, 0 < r → 0 < μ_bound k r) :
    ∃ (n₀ : ℕ) (η_scale ε₀ C₁ Q₀ : ℝ),
      1 ≤ n₀ ∧ 0 < η_scale ∧ η_scale ≤ η_bound n₀ ∧
      0 < ε₀ ∧ c_max * ε₀ ^ 2 ≤ μ_bound n₀ η_scale ∧
      0 < C₁ ∧ 0 < Q₀ ∧
      ∀ (ε μ : ℝ) (L : ℕ) [NeZero L] (Ω : Finset (Site 2 L))
        (sg : Site 2 L → Site 2 L → ℝ) (f : Finset (Site 2 L) → Cfg (Site 2 L) → ℂ),
        0 < ε → ε ≤ ε₀ → C₁ / ε ≤ (L : ℝ) →
        c_min * ε ^ 2 ≤ μ → μ ≤ c_max * ε ^ 2 →
        IsSignRule sg → (∀ X, Dummy X (f X)) →
        ∃ (s₀ l : ℕ) (v : Site 2 L)
          (nW M : ℕ) (c : Fin nW → Site 2 L) (m : Fin nW → Fin 2 → ℕ)
          (z : Fin nW → Site 2 L → ℝ),
          1 ≤ s₀ ∧ η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ∧
          Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η_scale ∧
          1 ≤ l ∧ 10 * l ≤ L ∧ (l : ℝ) * ε ≤ ζ ∧
          2 * M + 2 ≤ L ∧ (∀ α j, m α j ≤ M) ∧
          (∀ α x, z α x ≠ 0 →
            ∃ u : Fin 2 → ℕ, (∀ j, 1 ≤ u j ∧ u j + 1 < m α j) ∧ x = torPt (c α) u) ∧
          (∀ x, ∑ α, z α x ^ 2 = 1) ∧
          (∀ x a, ∑ α, (z α (x + Pi.single a 1) - z α x) ^ 2 ≤ ζ * ε ^ 2) ∧
          (∑ α, ((boxPts (m α)).card : ℝ)) ≤ (1 + ζ) * (torusSites .d2 L : ℝ) ∧
          (∑ α, (((boxPts (m α)).filter fun u => torPt (c α) u ∈ Ω).card : ℝ)) ≤
            (1 + ζ) * (Ω.card : ℝ) ∧
          Integrable (fun ω => labelWeight l v f ω *
            ∑ α : Fin nW, excessX .d2 n₀ s₀ μ (winOmega Ω (c α) (m α))
              (fun u => cbarD l v ω (torChD (c α) u))
              (normGamma .d2 L l v sg f Ω (c α) (m α) (z α) ω))
            (allMeasure (Site 2 L) (Site 2 L)) ∧
          μ * holeSum sg f - (1 + ζ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) *
              (∑ X, sqn (f X)) - ζ * ε ^ 2 * holeSum sg f +
            (∫ ω, labelWeight l v f ω *
              ∑ α : Fin nW, excessX .d2 n₀ s₀ μ (winOmega Ω (c α) (m α))
                (fun u => cbarD l v ω (torChD (c α) u))
                (normGamma .d2 L l v sg f Ω (c α) (m α) (z α) ω)
              ∂allMeasure (Site 2 L) (Site 2 L)) ≤
          (1 + ζ) * kinSum sg f +
            Q₀ * ε ^ 2 * ∑ Y : Finset (Site 2 L), ∑ x ∈ Ωᶜ, sqn (amp sg f Y x) := by
  obtain ⟨K, hK, hone⟩ := HubbardPlane.one_body
  obtain ⟨C₂, hC₂, hbrack⟩ := HubbardPlane.bracket_average (HubbardDoping.loopBound 2 le_rfl)
    (HubbardDoping.twoHoleBound 2 le_rfl)
  have hK0 : 0 < K := by linarith
  have hC₂0 : 0 < C₂ := by linarith
  let M₀ : ℝ := max c_max 1
  have hM₀1 : 1 ≤ M₀ := le_max_right _ _
  have hM₀0 : 0 < M₀ := by linarith
  -- Choose small `δ` so all error coefficients are ≤ `ζ`
  let Ktot : ℝ := 40 * (K + 1) * (C₂ + 1)
  have hKtot : 1 ≤ Ktot := by dsimp [Ktot]; nlinarith
  let δ : ℝ := min (min (ζ / Ktot) (1 / (10 * Ktot))) (min (1 / 16) (c_min / 2))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδK : δ < 1 / K := by
    have h1 : δ ≤ 1 / (10 * Ktot) := (min_le_left _ _).trans (min_le_right _ _)
    refine h1.trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) hK0]; dsimp [Ktot]; nlinarith
  have hδC₂ : δ < 1 / C₂ := by
    have h1 : δ ≤ 1 / (10 * Ktot) := (min_le_left _ _).trans (min_le_right _ _)
    refine h1.trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) hC₂0]; dsimp [Ktot]; nlinarith
  have hδ8 : δ < 1 / 8 := by
    have : δ ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hδcmin : δ ≤ c_min := by
    have : δ ≤ c_min / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hδζ : Ktot * δ ≤ ζ := by
    have h1 : δ ≤ ζ / Ktot := (min_le_left _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀' (by linarith : 0 < Ktot)] at h1
  obtain ⟨n₀, hn₀, hone⟩ := hone δ hδ hδK
  -- Choose `η_scale` small enough for `fermi_rho_and_negE_asymp`, `η_bound n₀`, and `l * ε ≤ ζ`
  obtain ⟨η_f, hηf, hnegE⟩ := Excess.fermi_rho_and_negE_asymp .d2 n₀ hn₀ (ε := δ) hδ
  let η : ℝ := min (min η_f (η_bound n₀)) (min 1 (ζ * Real.sqrt c_min / δ ^ 4))
  have hη : 0 < η := lt_min (lt_min hηf (hηb n₀)) (lt_min one_pos (by positivity))
  have hηf' : η ≤ η_f := (min_le_left _ _).trans (min_le_left _ _)
  have hηb' : η ≤ η_bound n₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hηl : η * δ ^ 4 ≤ ζ * Real.sqrt c_min := by
    have h1 : η ≤ ζ * Real.sqrt c_min / δ ^ 4 := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at h1
  obtain ⟨μ_f, hμf, hnegE⟩ := hnegE η hη hηf'
  let A : ℝ := 4 * (2 ^ n₀) ^ 2 * M₀ / η ^ 2
  have hA1 : 1 ≤ A := by
    have hp1 : (1 : ℝ) ≤ (2 ^ n₀) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hη2 : η ^ 2 ≤ 1 := pow_le_one₀ hη.le hη1
    dsimp [A]; rw [le_div_iff₀ (by positivity)]; nlinarith
  obtain ⟨b, D₁, hb, hD₁, hone⟩ := hone A hA1
  have hD₁0 : 0 < D₁ := by linarith
  -- Dual window cover with `δ_w := δ / 4`
  obtain ⟨C_w, hCw, hwin⟩ := dual_windows .d2 (δ / 4) (by positivity) (by linarith)
  let D : ℝ := max (2 * D₁ + C_w + 8 * η / Real.sqrt c_min) 10
  have hD1 : 1 ≤ D := le_trans (by norm_num) (le_max_right _ _)
  have hD0 : 0 < D := by linarith
  let c_s : ℝ := η / (2 * Real.sqrt M₀ * 2 ^ n₀)
  have hcs : 0 < c_s := by dsimp [c_s]; positivity
  obtain ⟨κ, ε_b, C_b, hκ, hκδ, hεb, hCb, hbrack⟩ := hbrack δ hδ hδC₂ b D c_s hb hD1 hcs
  let μ_lim : ℝ := min μ_f (μ_bound n₀ η)
  have hμlim : 0 < μ_lim := lt_min hμf (hμb n₀ η hη)
  let ε₀ : ℝ := min (min (min 1 ε_b) (1 / D₁))
    (min (η / (Real.sqrt M₀ * 2 ^ n₀)) (Real.sqrt (μ_lim / M₀)))
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  let C₁ : ℝ := max (max D C_b) (max C_w (8 * η / Real.sqrt c_min))
  have hC₁ : 0 < C₁ := lt_of_lt_of_le hD0 ((le_max_left _ _).trans (le_max_left _ _))
  let Q₀ : ℝ := (1 + 1 / δ) * (8 * A) + M₀
  have hQ₀ : 0 < Q₀ := by dsimp [Q₀]; positivity
  have hcmax_ε₀ : c_max * ε₀ ^ 2 ≤ μ_bound n₀ η := by
    have h1 : ε₀ ≤ Real.sqrt (μ_lim / M₀) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ε₀ ^ 2 ≤ μ_lim / M₀ := by
      calc ε₀ ^ 2 ≤ (Real.sqrt (μ_lim / M₀)) ^ 2 := pow_le_pow_left₀ hε₀.le h1 2
        _ = μ_lim / M₀ := Real.sq_sqrt (by positivity)
    have h3 : M₀ * ε₀ ^ 2 ≤ μ_lim := (le_div_iff₀' hM₀0).mp h2
    have h4 : c_max ≤ M₀ := le_max_left _ _
    exact ((mul_le_mul_of_nonneg_right h4 (sq_nonneg _)).trans h3).trans (min_le_right _ _)
  refine ⟨n₀, η, ε₀, C₁, Q₀, hn₀, hη, hηb', hε₀, hcmax_ε₀, hC₁, hQ₀, ?_⟩
  intro ε μ L _ Ω sg f hε hεle hL hμlo hμhi hsg hf
  have hε1 : ε ≤ 1 := hεle.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hεb' : ε ≤ ε_b := hεle.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hεD₁ : ε ≤ 1 / D₁ := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεη : ε * (Real.sqrt M₀ * 2 ^ n₀) ≤ η :=
    (le_div_iff₀ (by positivity)).mp (hεle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμM : μ ≤ M₀ * ε ^ 2 := hμhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hμlim' : μ ≤ μ_lim := by
    have h1 : ε ≤ Real.sqrt (μ_lim / M₀) := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : ε ^ 2 ≤ μ_lim / M₀ := by
      calc ε ^ 2 ≤ (Real.sqrt (μ_lim / M₀)) ^ 2 := pow_le_pow_left₀ hε.le h1 2
        _ = μ_lim / M₀ := Real.sq_sqrt (by positivity)
    exact hμM.trans ((le_div_iff₀' hM₀0).mp h2)
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμlo
  have hsμ_hi : Real.sqrt μ ≤ Real.sqrt M₀ * ε := by
    calc Real.sqrt μ ≤ Real.sqrt (M₀ * ε ^ 2) := Real.sqrt_le_sqrt hμM
      _ = Real.sqrt M₀ * ε := by rw [Real.sqrt_mul hM₀0.le, Real.sqrt_sq hε.le]
  have hsμ_lo : Real.sqrt c_min * ε ≤ Real.sqrt μ := by
    calc Real.sqrt c_min * ε = Real.sqrt (c_min * ε ^ 2) := by rw [Real.sqrt_mul hcmin.le, Real.sqrt_sq hε.le]
      _ ≤ Real.sqrt μ := Real.sqrt_le_sqrt hμlo
  obtain ⟨s₀, hs₀, hs1, hs2⟩ := choose_scale_s0 n₀ hη hμ0 (by
    have := mul_le_mul_of_nonneg_right hsμ_hi (by positivity : (0 : ℝ) ≤ 2 ^ n₀)
    linarith)
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast hs₀
  have hcs_le : c_s / ε ≤ (s₀ : ℝ) := by
    have h1 : η / 2 ≤ Real.sqrt M₀ * ε * (2 ^ n₀ * (s₀ : ℝ)) :=
      hs1.trans (mul_le_mul_of_nonneg_right hsμ_hi (by positivity))
    dsimp [c_s]; rw [div_div, div_le_iff₀ (by positivity)]
    have h2 : (s₀ : ℝ) * (2 * Real.sqrt M₀ * 2 ^ n₀ * ε) = 2 * (Real.sqrt M₀ * ε * (2 ^ n₀ * (s₀ : ℝ))) := by ring
    linarith
  have hsA : 1 / (s₀ : ℝ) ^ 2 ≤ A * ε ^ 2 := by
    have h1 : (η / 2) ^ 2 ≤ (Real.sqrt μ * (2 ^ n₀ * s₀)) ^ 2 := pow_le_pow_left₀ (by positivity) hs1 2
    rw [mul_pow, Real.sq_sqrt hμ0.le, mul_pow] at h1
    have h2 : μ * ((2 ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2) ≤ M₀ * ε ^ 2 * ((2 ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hμM (by positivity)
    rw [div_le_iff₀ (by positivity)]; dsimp [A]
    have h3 : 4 * (2 ^ n₀) ^ 2 * M₀ / η ^ 2 * ε ^ 2 * (s₀ : ℝ) ^ 2 =
        4 * (M₀ * ε ^ 2 * ((2 ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2)) / η ^ 2 := by ring
    rw [h3, le_div_iff₀ (by positivity)]; linarith
  have hL3 : 2 ^ (n₀ + 3) * s₀ ≤ L := by
    have h1 : (2 : ℝ) ^ (n₀ + 3) * s₀ ≤ 8 * η / (Real.sqrt c_min * ε) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : Real.sqrt c_min * ε * (2 ^ n₀ * (s₀ : ℝ)) ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) :=
        mul_le_mul_of_nonneg_right hsμ_lo (by positivity)
      have h3 : (2 : ℝ) ^ (n₀ + 3) * (s₀ : ℝ) * (Real.sqrt c_min * ε) =
          8 * (Real.sqrt c_min * ε * (2 ^ n₀ * (s₀ : ℝ))) := by rw [pow_add]; ring
      linarith
    have h4 : 8 * η / (Real.sqrt c_min * ε) ≤ (L : ℝ) := by
      rw [← div_div]
      exact (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hε.le).trans hL
    exact_mod_cast h1.trans h4
  have hL2 : 2 ^ (n₀ + 2) * s₀ ≤ L :=
    (Nat.mul_le_mul_right s₀ (Nat.pow_le_pow_right (by norm_num) (by omega))).trans hL3
  have hD₁ε2 : D₁ * ε ^ 2 ≤ 1 := by
    have h1 : D₁ * ε ≤ 1 := by rwa [le_div_iff₀ hD₁0, mul_comm] at hεD₁
    calc D₁ * ε ^ 2 = (D₁ * ε) * ε := by ring
      _ ≤ 1 * 1 := mul_le_mul h1 hε1 hε.le zero_le_one
      _ = 1 := one_mul 1
  -- Invoke `bracket_average` and `dual_windows`
  obtain ⟨l, v, w, β₁, hlD, hlL, hls₀, hwl, hw, hβ₁, hβ₁s, hIA, hIB, hIC, hEA, hEB, hEC⟩ :=
    hbrack ε L sg f s₀ hε hεb' ((div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hε.le).trans hL)
      hcs_le hsg hf
  obtain ⟨nW, M, c, m, z, hML, hm, hsupp, hsq, hdiff, hQcov, hΩcov⟩ :=
    hwin ε L Ω hε hε1 ((div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hε.le).trans hL)
  dsimp only [Dim.toNat] at c m z hm hsupp hsq hdiff hQcov hΩcov
  have hl1 : 1 ≤ l := by
    have : (1 : ℝ) ≤ (l : ℝ) := hD1.trans hlD
    exact_mod_cast this
  have h10l : 10 * l ≤ L := by
    have h10 : (10 : ℝ) ≤ D := le_max_right _ _
    have : (10 : ℝ) * (l : ℝ) ≤ (L : ℝ) := (mul_le_mul_of_nonneg_right h10 (Nat.cast_nonneg l)).trans hlL
    exact_mod_cast this
  have hlε : (l : ℝ) * ε ≤ ζ := by
    have h1 : (l : ℝ) ≤ (s₀ : ℝ) * δ ^ 4 := (div_le_iff₀ (by positivity)).mp hls₀
    have h2 : (s₀ : ℝ) * (Real.sqrt c_min * ε) ≤ η := by
      have h3 : Real.sqrt c_min * ε * (2 ^ n₀ * (s₀ : ℝ)) ≤ η :=
        (mul_le_mul_of_nonneg_right hsμ_lo (by positivity)).trans hs2
      have h4 : (1 : ℝ) ≤ 2 ^ n₀ := one_le_pow₀ (by norm_num)
      have h5 : Real.sqrt c_min * ε * (s₀ : ℝ) ≤ Real.sqrt c_min * ε * (2 ^ n₀ * (s₀ : ℝ)) := by
        nlinarith [mul_nonneg (by positivity : 0 ≤ Real.sqrt c_min * ε) (Nat.cast_nonneg (α := ℝ) s₀)]
      linarith
    have h3 : (l : ℝ) * ε * Real.sqrt c_min ≤ δ ^ 4 * η := by
      calc (l : ℝ) * ε * Real.sqrt c_min ≤ ((s₀ : ℝ) * δ ^ 4) * ε * Real.sqrt c_min := by gcongr
        _ = δ ^ 4 * ((s₀ : ℝ) * (Real.sqrt c_min * ε)) := by ring
        _ ≤ δ ^ 4 * η := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (l : ℝ) * ε * Real.sqrt c_min ≤ ζ * Real.sqrt c_min := by linarith
    exact le_of_mul_le_mul_right h4 (Real.sqrt_pos.mpr hcmin)
  have hnegE_bd : (∫ p : TorMom 2, negPartE .d2 n₀ s₀ μ p) ≤
      (1 + δ) * (fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2)) := by
    have h := (hnegE μ s₀ hμ0 (hμlim'.trans (min_le_left _ _)) hs₀ hs1 hs2).2
    have h' : (∫ p : TorMom 2, negPartE .d2 n₀ s₀ μ p) - fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) ≤
        δ * (fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2)) := (abs_le.mp h).2
    linarith
  -- Pointwise-in-`ω` retained-excess bound
  have hpoint : ∀ ω : Site 2 L → Label (Site 2 L),
      μ * (∑ Y : Finset (Site 2 L), ∑ x, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) -
        (1 + ζ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) * labelWeight l v f ω -
        ((1 + δ) * (K * δ) + δ / 2) * ε ^ 2 *
          (∑ Y : Finset (Site 2 L), ∑ x, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) +
        labelWeight l v f ω * ∑ α : Fin nW,
          excessX .d2 n₀ s₀ μ (winOmega Ω (c α) (m α))
            (fun u => cbarD l v ω (torChD (c α) u))
            (normGamma .d2 L l v sg f Ω (c α) (m α) (z α) ω) ≤
      ((1 + δ) * (1 + K * δ)) * HubbardPlane.energyA b l v δ κ sg f ω +
        ((1 + δ) * (K * δ)) * HubbardPlane.energyB b l v κ w β₁ sg f ω +
        ((1 + δ) * D₁) * HubbardPlane.energyC l s₀ v κ sg f ω +
        Q₀ * ε ^ 2 * ∑ Y : Finset (Site 2 L), ∑ x ∈ Ωᶜ, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2 := by
    intro ω
    let Fω : Finset (Site 2 L) → ℂ := fun X => ampl (cellIdx l v) X ω (f X)
    have hamp : ∀ Y x, amp sg Fω Y x = HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x := fun Y x => by
      unfold HubbardDoping.Body.amplAt amp Fω
      by_cases hx : x ∈ Y
      · simp [hx, ampl]
      · simp only [if_neg hx, smul_eq_mul, ampl, Pi.smul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ => by ring
    let G : Finset (Site 2 L) → Site 2 L → Fin 2 → ℂ := fun Y x =>
      if x ∈ Ω then fun i => cbarD l v ω x i * amp sg Fω Y x else 0
    have hwin_Q : ∀ α : Fin nW,
        formQ .d2 (thetaVal .d2) n₀ s₀ (winOmega Ω (c α) (m α))
          (fun u => cbarD l v ω (torChD (c α) u))
          (rawGamma .d2 L l v sg f Ω (c α) (m α) (z α) ω) ≤
        ∑ Y : Finset (Site 2 L),
          HubbardPlane.torQbar δ n₀ s₀ (cbarD l v ω) (fun x => (z α x : ℂ) • G Y x) := by
      intro α
      let e := (Fintype.equivFin (Finset (Site 2 L))).symm
      have hmem_box : ∀ u : Fin 2 → ℤ, u ∈ boxZD (m α) ↔ ∀ j : Fin 2, 0 ≤ u j ∧ u j < (m α j : ℤ) := fun u => by
        unfold boxZD; rw [Fintype.mem_piFinset]; simp only [Finset.mem_Ico]
      let ψ : Fin (Fintype.card (Finset (Site 2 L))) → (Fin 2 → ℤ) → Fin 2 → ℂ := fun i u =>
        if ∀ j : Fin 2, 0 ≤ u j ∧ u j < (m α j : ℤ) then
          (z α (torChD (c α) u) : ℂ) • G (e i) (torChD (c α) u) else 0
      have hraw_eq : rawGamma .d2 L l v sg f Ω (c α) (m α) (z α) ω = gramMat (winOmega Ω (c α) (m α)) ψ := by
        ext ⟨u, a⟩ ⟨u', b⟩
        have hu1 : ∀ j : Fin 2, 0 ≤ u.1 j ∧ u.1 j < (m α j : ℤ) := (hmem_box u.1).mp (mem_winOmega.mp u.2).1
        have hu2 : torChD (c α) u.1 ∈ Ω := (mem_winOmega.mp u.2).2
        have hu'1 : ∀ j : Fin 2, 0 ≤ u'.1 j ∧ u'.1 j < (m α j : ℤ) := (hmem_box u'.1).mp (mem_winOmega.mp u'.2).1
        have hu'2 : torChD (c α) u'.1 ∈ Ω := (mem_winOmega.mp u'.2).2
        have hψu : ∀ i, ψ i u.1 a = (z α (torChD (c α) u.1) : ℂ) * (cbarD l v ω (torChD (c α) u.1) a * amp sg Fω (e i) (torChD (c α) u.1)) := fun i => by
          dsimp only [ψ, G]; rw [ite_eq_left hu1, ite_eq_left hu2]; rfl
        have hψu' : ∀ i, ψ i u'.1 b = (z α (torChD (c α) u'.1) : ℂ) * (cbarD l v ω (torChD (c α) u'.1) b * amp sg Fω (e i) (torChD (c α) u'.1)) := fun i => by
          dsimp only [ψ, G]; rw [ite_eq_left hu'1, ite_eq_left hu'2]; rfl
        change (z α (torChD (c α) u.1) : ℂ) * (z α (torChD (c α) u'.1) : ℂ) *
          cbarD l v ω (torChD (c α) u.1) a * star (cbarD l v ω (torChD (c α) u'.1) b) *
          (∑ Y : Finset (Site 2 L), amp sg Fω Y (torChD (c α) u.1) * star (amp sg Fω Y (torChD (c α) u'.1))) =
          ∑ i, ψ i u.1 a * star (ψ i u'.1 b)
        simp_rw [hψu, hψu']
        rw [Equiv.sum_comp e (fun Y =>
          (z α (torChD (c α) u.1) : ℂ) * (cbarD l v ω (torChD (c α) u.1) a * amp sg Fω Y (torChD (c α) u.1)) *
            star ((z α (torChD (c α) u'.1) : ℂ) * (cbarD l v ω (torChD (c α) u'.1) b * amp sg Fω Y (torChD (c α) u'.1)))),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [star_mul', star_mul', Complex.star_def, Complex.conj_ofReal]; ring
      rw [hraw_eq]
      have hψ0 : ∀ i u, u ∉ winOmega Ω (c α) (m α) → ψ i u = 0 := fun i u hu => by
        dsimp only [ψ, G]
        split_ifs with h1 h2
        · exact absurd (mem_winOmega.mpr ⟨(hmem_box u).mpr h1, h2⟩) hu
        · exact smul_zero _
        · rfl
      have hψc : ∀ i u, rankOneProj (cbarD l v ω (torChD (c α) u)) *ᵥ ψ i u = ψ i u := fun i u => by
        dsimp only [ψ, G]
        split_ifs with h1 h2
        · funext a
          simp only [rankOneProj, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
            Fin.sum_univ_two]
          have hunit : ∑ b : Fin 2, star (cbarD l v ω (torChD (c α) u) b) * cbarD l v ω (torChD (c α) u) b = 1 := by
            simpa [ip, dotProduct, Pi.star_apply] using cbarD_ip l v ω (torChD (c α) u)
          rw [Fin.sum_univ_two] at hunit
          linear_combination (cbarD l v ω (torChD (c α) u) a * (z α (torChD (c α) u) : ℂ) *
            amp sg Fω (e i) (torChD (c α) u)) * hunit
        · simp
        · simp
      have hle1 := formQ_le_latQbar_d2 hδ hδ8 n₀ s₀ (winOmega Ω (c α) (m α))
        (fun u => cbarD l v ω (torChD (c α) u)) ψ (fun u => cbarD_norm_sq l v ω _) hψ0 hψc
      refine hle1.trans ?_
      have hψ_box : ∀ i, ψ i = fun u => if u ∈ HubbardPlane.boxZ (m α) then
          (z α (torChD (c α) u) : ℂ) • G (e i) (torChD (c α) u) else 0 := fun i => by
        funext u; dsimp only [ψ]
        have hiff : (∀ j : Fin 2, 0 ≤ u j ∧ u j < (m α j : ℤ)) ↔ u ∈ HubbardPlane.boxZ (m α) := (hmem_box u).symm
        by_cases h : ∀ j : Fin 2, 0 ≤ u j ∧ u j < (m α j : ℤ)
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
      simp_rw [hψ_box]
      rw [Equiv.sum_comp e fun Y => HubbardPlane.latQbar δ n₀ s₀
        (fun u => rankOneProj (cbarD l v ω (torChD (c α) u)))
        (fun u => if u ∈ HubbardPlane.boxZ (m α) then (z α (torChD (c α) u) : ℂ) • G Y (torChD (c α) u) else 0)]
      refine Finset.sum_le_sum fun Y _ => ?_
      refine Finset.sum_le_sum fun a _ => HubbardTexture.scaleAvg_mono n₀ s₀ fun s _ hs => ?_
      have hp2 : 4 * (2 ^ n₀ * s₀) ≤ L := by
        have : 2 ^ (n₀ + 2) * s₀ = 4 * (2 ^ n₀ * s₀) := by rw [pow_add]; ring
        omega
      refine HubbardPlane.latQ_le_torQ δ (c α) (m α) M (hm α) (cbarD l v ω)
        (fun x => (z α x : ℂ) • G Y x) (cbarD_ip l v ω) (fun x hx => ?_) a s (by omega)
      obtain ⟨u, hu, hxu⟩ := hsupp α x (fun hz0 => hx (by simp [hz0]))
      refine ⟨fun j => (u j : ℤ), Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr
        ⟨by positivity, by have := (hu j).2; omega⟩, ?_⟩
      rw [hxu]; funext j; simp [torPt, HubbardPlane.torCh]
    have htr_sum : ∑ α : Fin nW, (rawGamma .d2 L l v sg f Ω (c α) (m α) (z α) ω).trace.re =
        ∑ Y : Finset (Site 2 L), ∑ x ∈ Ω, ‖amp sg Fω Y x‖ ^ 2 := by
      have htr_α : ∀ α : Fin nW, (rawGamma .d2 L l v sg f Ω (c α) (m α) (z α) ω).trace.re =
          ∑ Y : Finset (Site 2 L), ∑ x ∈ Ω, z α x ^ 2 * ‖amp sg Fω Y x‖ ^ 2 := fun α => by
        have h1 : ∀ u : ↥(winOmega Ω (c α) (m α)),
            (∑ a : Fin 2, rawGamma .d2 L l v sg f Ω (c α) (m α) (z α) ω (u, a) (u, a)).re =
            ∑ Y : Finset (Site 2 L), z α (torChD (c α) u.1) ^ 2 * ‖amp sg Fω Y (torChD (c α) u.1)‖ ^ 2 := fun u => by
          have hcb : ∑ a : Fin 2, (z α (torChD (c α) u.1) : ℂ) * (z α (torChD (c α) u.1) : ℂ) *
              cbarD l v ω (torChD (c α) u.1) a * star (cbarD l v ω (torChD (c α) u.1) a) =
              ((z α (torChD (c α) u.1) ^ 2 : ℝ) : ℂ) := by
            have hnorm := cbarD_norm_sq l v ω (torChD (c α) u.1)
            calc ∑ a : Fin 2, (z α (torChD (c α) u.1) : ℂ) * (z α (torChD (c α) u.1) : ℂ) *
                    cbarD l v ω (torChD (c α) u.1) a * star (cbarD l v ω (torChD (c α) u.1) a)
                = ((z α (torChD (c α) u.1) ^ 2 : ℝ) : ℂ) *
                    ∑ a : Fin 2, ((‖cbarD l v ω (torChD (c α) u.1) a‖ ^ 2 : ℝ) : ℂ) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  have hc : cbarD l v ω (torChD (c α) u.1) a * star (cbarD l v ω (torChD (c α) u.1) a) =
                      ((‖cbarD l v ω (torChD (c α) u.1) a‖ ^ 2 : ℝ) : ℂ) := by
                    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
                  rw [mul_assoc, hc, Complex.ofReal_pow (z α (torChD (c α) u.1)) 2]; ring
              _ = ((z α (torChD (c α) u.1) ^ 2 : ℝ) : ℂ) := by
                  rw [← Complex.ofReal_sum, hnorm, Complex.ofReal_one, mul_one]
          change (∑ a : Fin 2, ((z α (torChD (c α) u.1) : ℂ) * (z α (torChD (c α) u.1) : ℂ) *
            cbarD l v ω (torChD (c α) u.1) a * star (cbarD l v ω (torChD (c α) u.1) a)) *
            (∑ Y : Finset (Site 2 L), amp sg Fω Y (torChD (c α) u.1) *
              star (amp sg Fω Y (torChD (c α) u.1)))).re = _
          rw [← Finset.sum_mul, hcb, Finset.mul_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
        have htr_rw : (rawGamma .d2 L l v sg f Ω (c α) (m α) (z α) ω).trace.re =
            ∑ u : ↥(winOmega Ω (c α) (m α)),
              ∑ Y : Finset (Site 2 L), z α (torChD (c α) u.1) ^ 2 * ‖amp sg Fω Y (torChD (c α) u.1)‖ ^ 2 := by
          rw [Matrix.trace, Fintype.sum_prod_type, Complex.re_sum]
          exact Finset.sum_congr rfl fun u _ => h1 u
        refine htr_rw.trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_coe_sort (winOmega Ω (c α) (m α))
          (fun u => z α (torChD (c α) u) ^ 2 * ‖amp sg Fω Y (torChD (c α) u)‖ ^ 2)]
        have hinj : ∀ u ∈ winOmega Ω (c α) (m α), ∀ u' ∈ winOmega Ω (c α) (m α),
            torChD (c α) u = torChD (c α) u' → u = u' := fun u hu u' hu' h =>
          torChD_inj (c α) (m α) (fun j => (hm α j).trans (by omega))
            (mem_winOmega.mp hu).1 (mem_winOmega.mp hu').1 h
        rw [← Finset.sum_image (f := fun x : Site 2 L => z α x ^ 2 * ‖amp sg Fω Y x‖ ^ 2) hinj]
        refine Finset.sum_subset (fun x hx => by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
          exact (mem_winOmega.mp hu).2) (fun x hx hnx => ?_)
        by_contra hne
        obtain ⟨u, hu, hxu⟩ := hsupp α x (fun h0 => hne (by simp [h0]))
        have huZ : (fun j => (u j : ℤ)) ∈ boxZD (m α) := Fintype.mem_piFinset.mpr fun j =>
          Finset.mem_Ico.mpr ⟨by positivity, by have := (hu j).2; omega⟩
        have hch : torChD (c α) (fun j => (u j : ℤ)) = x := by
          rw [hxu]; funext j; simp [torPt, torChD]
        exact hnx (Finset.mem_image.mpr ⟨_, mem_winOmega.mpr ⟨huZ, hch.symm ▸ hx⟩, hch⟩)
      simp_rw [htr_α]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, hsq x, one_mul]
    have hcard_sum : ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ) ≤ (1 + δ / 2) * (Ω.card : ℝ) := by
      simp_rw [card_winOmega_eq_filter_boxPts]
      have hΩcov' : ∑ α : Fin nW, (((boxPts (m α)).filter fun u => torPt (c α) u ∈ Ω).card : ℝ) ≤
          (1 + 2 * (δ / 4)) * (Ω.card : ℝ) := hΩcov
      linarith only [hΩcov']
    have hims : ∑ α : Fin nW, ∑ Y : Finset (Site 2 L),
          HubbardPlane.torQbar δ n₀ s₀ (cbarD l v ω) (fun x => (z α x : ℂ) • G Y x) ≤
        ∑ Y : Finset (Site 2 L), HubbardPlane.torQbar δ n₀ s₀ (cbarD l v ω) (G Y) +
          (δ / 2) * ε ^ 2 * ∑ Y : Finset (Site 2 L), ∑ x, ‖amp sg Fω Y x‖ ^ 2 := by
      have hsq2_G : ∀ Y, ∑ x, HubbardPlane.sq2 (G Y x) ≤ ∑ x, ‖amp sg Fω Y x‖ ^ 2 := fun Y => by
        refine Finset.sum_le_sum fun x _ => ?_
        dsimp only [G]; split_ifs
        · simp only [HubbardPlane.sq2, norm_mul, mul_pow, ← Finset.sum_mul, cbarD_norm_sq, one_mul, le_refl]
        · simp [HubbardPlane.sq2]
      have hstep_z : ∀ (a : Fin 2) (s : ℕ) (x : Site 2 L),
          ∑ α : Fin nW, (z α (x + Pi.single a (s : ZMod L)) - z α x) ^ 2 ≤ (s : ℝ) ^ 2 * (δ / 4 * ε ^ 2) := by
        intro a s x
        have h1 : ∀ α, (z α (x + Pi.single a (s : ZMod L)) - z α x) ^ 2 ≤
            s * ∑ i ∈ Finset.range s,
              (z α (x + Pi.single a (i : ZMod L) + Pi.single a 1) - z α (x + Pi.single a (i : ZMod L))) ^ 2 := by
          intro α
          have h2 : z α (x + Pi.single a (s : ZMod L)) - z α x =
              ∑ i ∈ Finset.range s,
                (z α (x + Pi.single a (i : ZMod L) + Pi.single a 1) - z α (x + Pi.single a (i : ZMod L))) := by
            have h3 := Finset.sum_range_sub (fun i : ℕ => z α (x + Pi.single a (i : ZMod L))) s
            have hst : ∀ i : ℕ, (x + Pi.single a ((i + 1 : ℕ) : ZMod L) : Site 2 L) =
                x + Pi.single a (i : ZMod L) + Pi.single a 1 := fun i => by
              rw [add_assoc, ← Pi.single_add]; push_cast; rfl
            simp only [hst] at h3; rw [h3]; simp
          rw [h2]
          simpa [Finset.card_range] using sq_sum_le_card_mul_sum_sq (s := Finset.range s)
            (f := fun i : ℕ => z α (x + Pi.single a (i : ZMod L) + Pi.single a 1) -
              z α (x + Pi.single a (i : ZMod L)))
        refine (Finset.sum_le_sum fun α _ => h1 α).trans ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        calc (s : ℝ) * ∑ i ∈ Finset.range s, ∑ α,
              (z α (x + Pi.single a (i : ZMod L) + Pi.single a 1) - z α (x + Pi.single a (i : ZMod L))) ^ 2
            ≤ (s : ℝ) * ∑ _i ∈ Finset.range s, (δ / 4 * ε ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hdiff _ a) (Nat.cast_nonneg s)
          _ = (s : ℝ) ^ 2 * (δ / 4 * ε ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hims_Y : ∀ Y, ∑ α : Fin nW,
            HubbardPlane.torQbar δ n₀ s₀ (cbarD l v ω) (fun x => (z α x : ℂ) • G Y x) ≤
          HubbardPlane.torQbar δ n₀ s₀ (cbarD l v ω) (G Y) +
            (δ / 2) * ε ^ 2 * ∑ x, HubbardPlane.sq2 (G Y x) := by
        intro Y
        have hims_a : ∀ (a : Fin 2) (s : ℕ), 1 ≤ s →
            ∑ α : Fin nW, HubbardPlane.torQ δ (cbarD l v ω) (fun x => (z α x : ℂ) • G Y x) a s ≤
            HubbardPlane.torQ δ (cbarD l v ω) (G Y) a s + (δ / 4 * ε ^ 2) * ∑ x, HubbardPlane.sq2 (G Y x) := by
          intro a s hs
          have hs0' : (0 : ℝ) < s := by exact_mod_cast hs
          let S : Site 2 L := Pi.single a (s : ZMod L)
          unfold HubbardPlane.torQ
          rw [← Finset.mul_sum, Finset.sum_comm]
          have hsum_x : ∑ x : Site 2 L, ∑ α : Fin nW,
                HubbardPlane.formXY δ (HubbardPlane.chiP (cbarD l v ω x))
                  (HubbardPlane.chiP (cbarD l v ω (x + S)))
                  ((z α (x + S) : ℂ) • G Y (x + S) - (z α x : ℂ) • G Y x) ≤
              ∑ x : Site 2 L, HubbardPlane.formXY δ (HubbardPlane.chiP (cbarD l v ω x))
                (HubbardPlane.chiP (cbarD l v ω (x + S))) (G Y (x + S) - G Y x) +
                (s : ℝ) ^ 2 * (δ / 4 * ε ^ 2) * ∑ x, HubbardPlane.sq2 (G Y x) := by
            have hshiftS : ∑ x : Site 2 L, HubbardPlane.sq2 (G Y (x + S)) = ∑ x, HubbardPlane.sq2 (G Y x) :=
              Equiv.sum_comp (Equiv.addRight S) (fun x => HubbardPlane.sq2 (G Y x))
            have h4 : (s : ℝ) ^ 2 * (δ / 4 * ε ^ 2) * ∑ x, HubbardPlane.sq2 (G Y x) =
                ∑ x : Site 2 L, (s : ℝ) ^ 2 * (δ / 4 * ε ^ 2) / 2 *
                  (HubbardPlane.sq2 (G Y (x + S)) + HubbardPlane.sq2 (G Y x)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, hshiftS]; ring
            rw [h4, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun x _ => ?_
            let q := HubbardPlane.formXY δ (HubbardPlane.chiP (cbarD l v ω x))
              (HubbardPlane.chiP (cbarD l v ω (x + S)))
            let u' := G Y (x + S); let u := G Y x
            let B := (q (u' + u) - q (u' - u)) / 4
            have hpar := HubbardPlane.formXY_parallelogram δ (HubbardPlane.chiP (cbarD l v ω x))
              (HubbardPlane.chiP (cbarD l v ω (x + S))) u' u
            have hbu' := (HubbardPlane.formXY_bounds δ (cbarD_ip l v ω x) (cbarD_ip l v ω (x + S)) u').2
            have hbu := (HubbardPlane.formXY_bounds δ (cbarD_ip l v ω x) (cbarD_ip l v ω (x + S)) u).2
            have hq_nn : 0 ≤ q (u' - u) :=
              le_trans (mul_nonneg (by norm_num [HubbardPlane.alpha0]) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                (HubbardPlane.formXY_bounds δ (cbarD_ip l v ω x) (cbarD_ip l v ω (x + S)) (u' - u)).1
            have hB : B ≤ (HubbardPlane.sq2 u' + HubbardPlane.sq2 u) / 2 := by dsimp [B]; linarith
            have hq_rc : ∀ r' r : ℝ, q ((r' : ℂ) • u' - (r : ℂ) • u) =
                r' ^ 2 * q u' + r ^ 2 * q u - 2 * r' * r * B := fun r' r => by
              have hsq_rc : ∀ (w' w : Fin 2 → ℂ),
                  HubbardPlane.sq2 ((r' : ℂ) • w' - (r : ℂ) • w) =
                    r' ^ 2 * HubbardPlane.sq2 w' + r ^ 2 * HubbardPlane.sq2 w -
                      2 * r' * r * ((HubbardPlane.sq2 (w' + w) - HubbardPlane.sq2 (w' - w)) / 4) := fun w' w => by
                simp only [HubbardPlane.sq2, Fin.sum_univ_two, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
                  Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                  Complex.ofReal_im]; ring
              dsimp only [q, B, HubbardPlane.formXY]
              split_ifs
              · simp_rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
                rw [hsq_rc u' u, hsq_rc _ _, hsq_rc _ _]; ring
              · exact hsq_rc u' u
            have hcomb : ∑ α : Fin nW, q ((z α (x + S) : ℂ) • u' - (z α x : ℂ) • u) =
                q (u' - u) + B * ∑ α : Fin nW, (z α (x + S) - z α x) ^ 2 := by
              simp_rw [hq_rc]
              have h1 : ∑ α : Fin nW, (z α (x + S) ^ 2 * q u' + z α x ^ 2 * q u - 2 * z α (x + S) * z α x * B) =
                  (∑ α, z α (x + S) ^ 2) * q u' + (∑ α, z α x ^ 2) * q u - 2 * B * ∑ α, z α (x + S) * z α x := by
                rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
                  Finset.mul_sum]
                congr 1; refine Finset.sum_congr rfl fun α _ => by ring
              have h2 : ∑ α : Fin nW, (z α (x + S) - z α x) ^ 2 = 2 - 2 * ∑ α, z α (x + S) * z α x := by
                have h3 : ∑ α : Fin nW, (z α (x + S) - z α x) ^ 2 =
                    ∑ α, (z α (x + S) ^ 2 + z α x ^ 2 - 2 * (z α (x + S) * z α x)) :=
                  Finset.sum_congr rfl fun α _ => by ring
                rw [h3, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsq _, hsq _]; ring
              rw [h1, hsq _, hsq _, h2]; dsimp [B]; linarith
            rw [hcomb]
            have hnn1 : 0 ≤ ∑ α : Fin nW, (z α (x + S) - z α x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hnn2 : 0 ≤ (HubbardPlane.sq2 u' + HubbardPlane.sq2 u) / 2 := by
              have : 0 ≤ HubbardPlane.sq2 u' := Finset.sum_nonneg fun _ _ => sq_nonneg _
              have : 0 ≤ HubbardPlane.sq2 u := Finset.sum_nonneg fun _ _ => sq_nonneg _
              linarith
            have hd := hstep_z a s x
            nlinarith only [hB, hnn1, hnn2, hd]
          refine (mul_le_mul_of_nonneg_left hsum_x (by positivity)).trans (le_of_eq ?_)
          rw [mul_add]; congr 1
          rw [← mul_assoc, ← mul_assoc, one_div_mul_cancel (pow_ne_zero 2 hs0'.ne'), one_mul]
        unfold HubbardPlane.torQbar
        rw [Finset.sum_comm]
        have hsc : ∀ a : Fin 2, ∑ α : Fin nW,
              HubbardTexture.scaleAvg n₀ s₀ (HubbardPlane.torQ δ (cbarD l v ω) (fun x => (z α x : ℂ) • G Y x) a) ≤
            HubbardTexture.scaleAvg n₀ s₀ (HubbardPlane.torQ δ (cbarD l v ω) (G Y) a) +
              (δ / 4 * ε ^ 2) * ∑ x, HubbardPlane.sq2 (G Y x) := fun a => by
          have h1 := HubbardTexture.scaleAvg_affine n₀ s₀ hn₀ hs₀ (HubbardPlane.torQ δ (cbarD l v ω) (G Y) a) 1
            ((δ / 4 * ε ^ 2) * ∑ x, HubbardPlane.sq2 (G Y x))
          rw [one_mul] at h1; rw [← h1, ← HubbardTexture.scaleAvg_sum]
          refine HubbardTexture.scaleAvg_mono n₀ s₀ fun s hs _ => by
            rw [one_mul]; exact hims_a a s (hs₀.trans hs)
        refine (Finset.sum_le_sum fun a _ => hsc a).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        refine le_of_eq ?_
        show (∑ a : Fin 2, HubbardPlane.scaleAvg n₀ s₀ (HubbardPlane.torQ δ (cbarD l v ω) (G Y) a)) +
          ((2 : ℕ) : ℝ) * ((δ / 4 * ε ^ 2) * ∑ x, HubbardPlane.sq2 (G Y x)) =
          (∑ a : Fin 2, HubbardPlane.scaleAvg n₀ s₀ (HubbardPlane.torQ δ (cbarD l v ω) (G Y) a)) +
          (δ / 2) * ε ^ 2 * ∑ x, HubbardPlane.sq2 (G Y x)
        push_cast; ring
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun Y _ => (hims_Y Y).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hsq2_G Y) (by positivity)))).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcut : ∀ Y, HubbardPlane.torQbar δ n₀ s₀ (cbarD l v ω) (G Y) ≤
        (1 + δ) * HubbardPlane.torQbar δ n₀ s₀ (cbarD l v ω) (fun x i => cbarD l v ω x i * amp sg Fω Y x) +
          (1 + 1 / δ) * (8 / (s₀ : ℝ) ^ 2) * ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2 := by
      intro Y
      have h1 := HubbardPlane.torQbar_add_le δ n₀ s₀ hn₀ hs₀ (cbarD l v ω)
        (fun x i => cbarD l v ω x i * amp sg Fω Y x)
        (fun x => if x ∈ Ω then 0 else fun i => cbarD l v ω x i * (-amp sg Fω Y x))
        (cbarD_ip l v ω) hδ
      have h2 : (fun x => (fun i => cbarD l v ω x i * amp sg Fω Y x) +
          (if x ∈ Ω then 0 else fun i => cbarD l v ω x i * (-amp sg Fω Y x))) = G Y := by
        funext x i; dsimp [G]; by_cases hx : x ∈ Ω <;> simp [hx]
      have h3 : ∑ x, HubbardPlane.sq2 (if x ∈ Ω then 0 else fun i => cbarD l v ω x i * (-amp sg Fω Y x)) =
          ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ Ω)]
        have e1 : ∑ x ∈ Finset.univ.filter (fun x => x ∈ Ω),
            HubbardPlane.sq2 (if x ∈ Ω then 0 else fun i => cbarD l v ω x i * (-amp sg Fω Y x)) = 0 :=
          Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2, HubbardPlane.sq2]
        rw [e1, zero_add]
        refine Finset.sum_congr (by ext x; simp) fun x hx => ?_
        have hx' : x ∉ Ω := by simpa using hx
        rw [if_neg hx']
        simp only [HubbardPlane.sq2, norm_mul, mul_pow, norm_neg, ← Finset.sum_mul, cbarD_norm_sq, one_mul]
      rw [h2, h3] at h1; exact h1
    have hflip : ∀ Y x, HubbardPlane.Flipped l v ω x → amp sg Fω Y x = 0 := fun Y x hx => by
      rw [hamp Y x]
      unfold HubbardDoping.Body.amplAt ampl
      have hbad : ¬ (ω (cellIdx l v x)).2 ⊆ cellSites (cellIdx l v) (insert x Y) (cellIdx l v x) :=
        fun hsub => (Finset.mem_filter.mp (hsub hx)).2.2 (Finset.mem_insert_self _ _)
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hvec : cellVec (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x)) (ω (cellIdx l v x)) σ = 0 := by
        simp [cellVec, hbad]
      have hprod : (∏ i, cellVec (cellSites (cellIdx l v) (insert x Y) i) (ω i) σ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (cellIdx l v x)) hvec
      simp [hprod]
    have hD₁D : D₁ ≤ D := by
      have : (0 : ℝ) < C_w + 8 * η / Real.sqrt c_min := by positivity
      exact (by linarith : D₁ ≤ 2 * D₁ + C_w + 8 * η / Real.sqrt c_min).trans (le_max_left _ _)
    have hone_Y : ∀ Y,
        HubbardPlane.torQbar δ n₀ s₀ (cbarD l v ω) (fun x i => cbarD l v ω x i * amp sg Fω Y x) ≤
        (1 + K * δ) * (HubbardPlane.freeE l v ω (amp sg Fω Y) -
            (1 - δ) * HubbardPlane.kap0 * HubbardPlane.dipE b l v Y ω (amp sg Fω Y) +
            HubbardPlane.alpha0 * HubbardPlane.jumpSum κ l v Y ω (amp sg Fω Y)
              (HubbardPlane.nAmp l v Y (amp sg f Y) ω)) +
          K * δ * (w * HubbardPlane.weakSum κ l v Y ω (amp sg Fω Y) +
            β₁ * HubbardPlane.markSum b κ l v Y ω (amp sg Fω Y) +
            ε ^ 2 * ∑ x, ‖amp sg Fω Y x‖ ^ 2) +
          D₁ * (HubbardPlane.rawSize l v Y ω (HubbardPlane.nAmp l v Y (amp sg f Y) ω) / ((s₀ : ℝ) * l) +
            HubbardPlane.rawFree l v Y ω (HubbardPlane.nAmp l v Y (amp sg f Y) ω) +
            HubbardPlane.rawWeak κ l v Y ω (HubbardPlane.nAmp l v Y (amp sg f Y) ω) / l) := fun Y =>
      (hone ε κ w β₁ s₀ l L v Y ω (amp sg Fω Y) (HubbardPlane.nAmp l v Y (amp sg f Y) ω)
        hε hD₁ε2 hs₀ hsA hL3 hκ hκδ (hD₁D.trans hlD)
        ((mul_le_mul_of_nonneg_right hD₁D (Nat.cast_nonneg l)).trans hlL)
        hls₀ hwl hw hβ₁ hβ₁s (hflip Y)
        (fun I x hx => HubbardPlane.nAmp_flipped l v Y (amp sg f Y) ω I x hx)).2
    have hS0 : 0 ≤ labelWeight l v f ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum_ex : labelWeight l v f ω * ∑ α : Fin nW,
          excessX .d2 n₀ s₀ μ (winOmega Ω (c α) (m α))
            (fun u => cbarD l v ω (torChD (c α) u))
            (normGamma .d2 L l v sg f Ω (c α) (m α) (z α) ω) =
        ∑ α : Fin nW, formQ .d2 (thetaVal .d2) n₀ s₀ (winOmega Ω (c α) (m α))
            (fun u => cbarD l v ω (torChD (c α) u))
            (rawGamma .d2 L l v sg f Ω (c α) (m α) (z α) ω) -
          μ * (∑ Y, ∑ x ∈ Ω, ‖amp sg Fω Y x‖ ^ 2) +
          labelWeight l v f ω * (∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) *
            ∫ p : TorMom 2, negPartE .d2 n₀ s₀ μ p := by
      have hα : ∀ α : Fin nW, labelWeight l v f ω *
          excessX .d2 n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
            (normGamma .d2 L l v sg f Ω (c α) (m α) (z α) ω) =
          formQ .d2 (thetaVal .d2) n₀ s₀ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
            (rawGamma .d2 L l v sg f Ω (c α) (m α) (z α) ω) -
          μ * (rawGamma .d2 L l v sg f Ω (c α) (m α) (z α) ω).trace.re +
          labelWeight l v f ω * ((winOmega Ω (c α) (m α)).card : ℝ) *
            ∫ p : TorMom 2, negPartE .d2 n₀ s₀ μ p := fun α =>
        scaled_excessX_eq_raw .d2 L n₀ s₀ l μ v sg f Ω (c α) (m α) (z α) ω
      rw [Finset.mul_sum, Finset.sum_congr rfl fun α _ => hα α,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, htr_sum,
        ← Finset.sum_mul, ← Finset.mul_sum]
    have hneg_nn : 0 ≤ ∫ p : TorMom 2, negPartE .d2 n₀ s₀ μ p :=
      integral_nonneg fun p => le_max_left _ _
    have hvol_bd : labelWeight l v f ω * (∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) *
          (∫ p : TorMom 2, negPartE .d2 n₀ s₀ μ p) ≤
        (1 + ζ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) * labelWeight l v f ω := by
      have h1 : (1 + δ / 2) * (1 + δ) ≤ 1 + ζ := by
        have h2 : (2 : ℝ) ≤ Ktot := by dsimp [Ktot]; nlinarith only [hK, hC₂]
        nlinarith only [hδζ, h2, hδ, hδ1]
      calc labelWeight l v f ω * (∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) *
              (∫ p : TorMom 2, negPartE .d2 n₀ s₀ μ p)
          ≤ labelWeight l v f ω * ((1 + δ / 2) * (Ω.card : ℝ)) *
              ((1 + δ) * (fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcard_sum hS0) hnegE_bd hneg_nn
              (mul_nonneg hS0 (mul_nonneg (by linarith only [hδ]) (Nat.cast_nonneg _)))
        _ = ((1 + δ / 2) * (1 + δ)) * (fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) * labelWeight l v f ω) := by ring
        _ ≤ (1 + ζ) * (fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) * labelWeight l v f ω) := by
            refine mul_le_mul_of_nonneg_right h1 ?_
            exact mul_nonneg (mul_nonneg (mul_nonneg (by simp only [fermiL1, unitBallVol, Dim.toReal]; positivity)
              (Real.rpow_nonneg hμ0.le _)) (Nat.cast_nonneg _)) hS0
        _ = _ := by ring
    have hcut_sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset (Site 2 L)))) fun Y _ => hcut Y
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hcut_sum
    have hone_sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset (Site 2 L)))) fun Y _ => hone_Y Y
    have hA_eq : (∑ Y : Finset (Site 2 L), (HubbardPlane.freeE l v ω (amp sg Fω Y) -
        (1 - δ) * HubbardPlane.kap0 * HubbardPlane.dipE b l v Y ω (amp sg Fω Y) +
        HubbardPlane.alpha0 * HubbardPlane.jumpSum κ l v Y ω (amp sg Fω Y)
          (HubbardPlane.nAmp l v Y (amp sg f Y) ω))) = HubbardPlane.energyA b l v δ κ sg f ω := by
      unfold HubbardPlane.energyA; refine Finset.sum_congr rfl fun Y _ => ?_
      have : amp sg Fω Y = HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω := funext (hamp Y); rw [this]
    have hB_eq : (∑ Y : Finset (Site 2 L), (w * HubbardPlane.weakSum κ l v Y ω (amp sg Fω Y) +
        β₁ * HubbardPlane.markSum b κ l v Y ω (amp sg Fω Y))) =
        HubbardPlane.energyB b l v κ w β₁ sg f ω := by
      unfold HubbardPlane.energyB; refine Finset.sum_congr rfl fun Y _ => ?_
      have : amp sg Fω Y = HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω := funext (hamp Y); rw [this]
    have hC_eq : (∑ Y : Finset (Site 2 L),
        (HubbardPlane.rawSize l v Y ω (HubbardPlane.nAmp l v Y (amp sg f Y) ω) / ((s₀ : ℝ) * l) +
          HubbardPlane.rawFree l v Y ω (HubbardPlane.nAmp l v Y (amp sg f Y) ω) +
          HubbardPlane.rawWeak κ l v Y ω (HubbardPlane.nAmp l v Y (amp sg f Y) ω) / l)) =
        HubbardPlane.energyC l s₀ v κ sg f ω := rfl
    have hfull : ∑ Y : Finset (Site 2 L),
          HubbardPlane.torQbar δ n₀ s₀ (cbarD l v ω) (fun x i => cbarD l v ω x i * amp sg Fω Y x) ≤
        (1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω +
          K * δ * HubbardPlane.energyB b l v κ w β₁ sg f ω +
          K * δ * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg Fω Y x‖ ^ 2) +
          D₁ * HubbardPlane.energyC l s₀ v κ sg f ω := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, hA_eq, hC_eq] at hone_sum
      have hsplitB : ∑ Y : Finset (Site 2 L), (w * HubbardPlane.weakSum κ l v Y ω (amp sg Fω Y) +
          β₁ * HubbardPlane.markSum b κ l v Y ω (amp sg Fω Y) + ε ^ 2 * ∑ x, ‖amp sg Fω Y x‖ ^ 2) =
          HubbardPlane.energyB b l v κ w β₁ sg f ω + ε ^ 2 * ∑ Y, ∑ x, ‖amp sg Fω Y x‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hB_eq]
      rw [hsplitB] at hone_sum; linarith
    have hQ_all : ∑ α : Fin nW, formQ .d2 (thetaVal .d2) n₀ s₀ (winOmega Ω (c α) (m α))
          (fun u => cbarD l v ω (torChD (c α) u))
          (rawGamma .d2 L l v sg f Ω (c α) (m α) (z α) ω) ≤
        (1 + δ) * ((1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω +
            K * δ * HubbardPlane.energyB b l v κ w β₁ sg f ω +
            K * δ * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg Fω Y x‖ ^ 2) +
            D₁ * HubbardPlane.energyC l s₀ v κ sg f ω) +
          (1 + 1 / δ) * (8 / (s₀ : ℝ) ^ 2) * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2) +
          (δ / 2) * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg Fω Y x‖ ^ 2) := by
      have h1 := (Finset.sum_le_sum fun α _ => hwin_Q α).trans hims
      have h2 := mul_le_mul_of_nonneg_left hfull (by linarith only [hδ] : (0 : ℝ) ≤ 1 + δ)
      linarith only [h1, h2, hcut_sum]
    have hsplit : ∑ Y, ∑ x, ‖amp sg Fω Y x‖ ^ 2 =
        (∑ Y, ∑ x ∈ Ω, ‖amp sg Fω Y x‖ ^ 2) + ∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun Y _ => (Finset.sum_add_sum_compl Ω _).symm
    have hTc_nn : 0 ≤ ∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hDT : (1 + 1 / δ) * (8 / (s₀ : ℝ) ^ 2) + μ ≤ Q₀ * ε ^ 2 := by
      have h1 : 8 / (s₀ : ℝ) ^ 2 ≤ 8 * (A * ε ^ 2) := by
        rw [show 8 / (s₀ : ℝ) ^ 2 = 8 * (1 / (s₀ : ℝ) ^ 2) by ring]; linarith only [hsA]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 + 1 / δ)
      dsimp [Q₀]; linarith only [h2, hμM]
    have hTc_le := mul_le_mul_of_nonneg_right hDT hTc_nn
    have hQ_all' : ∑ α : Fin nW, formQ .d2 (thetaVal .d2) n₀ s₀ (winOmega Ω (c α) (m α))
          (fun u => cbarD l v ω (torChD (c α) u))
          (rawGamma .d2 L l v sg f Ω (c α) (m α) (z α) ω) ≤
        ((1 + δ) * (1 + K * δ)) * HubbardPlane.energyA b l v δ κ sg f ω +
          ((1 + δ) * (K * δ)) * HubbardPlane.energyB b l v κ w β₁ sg f ω +
          ((1 + δ) * D₁) * HubbardPlane.energyC l s₀ v κ sg f ω +
          ((1 + δ) * (K * δ) + δ / 2) * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg Fω Y x‖ ^ 2) +
          (1 + 1 / δ) * (8 / (s₀ : ℝ) ^ 2) * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2) :=
      hQ_all.trans (le_of_eq (by ring))
    have hM_eq : (∑ Y : Finset (Site 2 L), ∑ x, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) =
        ∑ Y : Finset (Site 2 L), ∑ x, ‖amp sg Fω Y x‖ ^ 2 :=
      Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun x _ => by rw [hamp]
    have hMc_eq : (∑ Y : Finset (Site 2 L), ∑ x ∈ Ωᶜ, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) =
        ∑ Y : Finset (Site 2 L), ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2 :=
      Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun x _ => by rw [hamp]
    have hsplit_μ : μ * (∑ Y, ∑ x, ‖amp sg Fω Y x‖ ^ 2) =
        μ * (∑ Y, ∑ x ∈ Ω, ‖amp sg Fω Y x‖ ^ 2) + μ * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2) := by
      rw [hsplit, mul_add]
    have hTc_le' : (1 + 1 / δ) * (8 / (s₀ : ℝ) ^ 2) * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2) +
        μ * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2) ≤ Q₀ * ε ^ 2 * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2) := by
      have hring : ((1 + 1 / δ) * (8 / (s₀ : ℝ) ^ 2) + μ) * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2) =
          (1 + 1 / δ) * (8 / (s₀ : ℝ) ^ 2) * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2) +
            μ * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2) := by ring
      linarith only [hTc_le, hring]
    rw [hM_eq, hMc_eq, hsum_ex]
    linarith only [hQ_all', hvol_bd, hsplit_μ, hTc_le']
  -- Integrate `hpoint` over `ω` against `allMeasure (Site 2 L) (Site 2 L)`
  let μall := allMeasure (Site 2 L) (Site 2 L)
  have hint_ex : Integrable (fun ω => labelWeight l v f ω *
      ∑ α : Fin nW, excessX .d2 n₀ s₀ μ (winOmega Ω (c α) (m α))
        (fun u => cbarD l v ω (torChD (c α) u))
        (normGamma .d2 L l v sg f Ω (c α) (m α) (z α) ω)) μall := by
    simp_rw [Finset.mul_sum]
    exact integrable_finset_sum _ fun α _ =>
      integrable_scaled_excessX .d2 L n₀ s₀ l μ v sg f hf Ω (c α) (m α) (z α)
  have hdummy_amp : ∀ Y x, Dummy (insert x Y) (amp sg f Y x) := fun Y x σ hσ => by
    unfold amp; split_ifs with hx
    · rfl
    · simp only [Pi.smul_apply, hf (insert x Y) σ hσ, smul_zero]
  have hint_mass : Integrable (fun ω => ∑ Y : Finset (Site 2 L), ∑ x,
      ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) μall ∧
      (∫ ω, ∑ Y : Finset (Site 2 L), ∑ x, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2 ∂μall) =
      holeSum sg f := by
    have hi : ∀ Y x, Integrable (fun ω => ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) μall ∧
        (∫ ω, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2 ∂μall) = sqn (amp sg f Y x) := fun Y x =>
      HubbardDoping.Body.integral_ampl (cellIdx l v) (insert x Y) (amp sg f Y x) (hdummy_amp Y x)
    refine ⟨integrable_finset_sum _ fun Y _ => integrable_finset_sum _ fun x _ => (hi Y x).1, ?_⟩
    rw [integral_finset_sum _ (fun Y _ => integrable_finset_sum _ fun x _ => (hi Y x).1)]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [integral_finset_sum _ (fun x _ => (hi Y x).1)]
    exact Finset.sum_congr rfl fun x _ => (hi Y x).2
  have hint_tail : Integrable (fun ω => ∑ Y : Finset (Site 2 L), ∑ x ∈ Ωᶜ,
      ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) μall ∧
      (∫ ω, ∑ Y : Finset (Site 2 L), ∑ x ∈ Ωᶜ, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2 ∂μall) =
      ∑ Y : Finset (Site 2 L), ∑ x ∈ Ωᶜ, sqn (amp sg f Y x) := by
    have hi : ∀ Y x, Integrable (fun ω => ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) μall ∧
        (∫ ω, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2 ∂μall) = sqn (amp sg f Y x) := fun Y x =>
      HubbardDoping.Body.integral_ampl (cellIdx l v) (insert x Y) (amp sg f Y x) (hdummy_amp Y x)
    refine ⟨integrable_finset_sum _ fun Y _ => integrable_finset_sum _ fun x _ => (hi Y x).1, ?_⟩
    rw [integral_finset_sum _ (fun Y _ => integrable_finset_sum _ fun x _ => (hi Y x).1)]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [integral_finset_sum _ (fun x _ => (hi Y x).1)]
    exact Finset.sum_congr rfl fun x _ => (hi Y x).2
  have hint_norm : Integrable (fun ω => labelWeight l v f ω) μall ∧
      (∫ ω, labelWeight l v f ω ∂μall) = ∑ X : Finset (Site 2 L), sqn (f X) := by
    have hi : ∀ X, Integrable (fun ω => ‖ampl (cellIdx l v) X ω (f X)‖ ^ 2) μall ∧
        (∫ ω, ‖ampl (cellIdx l v) X ω (f X)‖ ^ 2 ∂μall) = sqn (f X) := fun X =>
      HubbardDoping.Body.integral_ampl (cellIdx l v) X (f X) (hf X)
    refine ⟨integrable_finset_sum _ fun X _ => (hi X).1, ?_⟩
    unfold labelWeight
    rw [integral_finset_sum _ (fun X _ => (hi X).1)]
    exact Finset.sum_congr rfl fun X _ => (hi X).2
  have hint_lhs1 : Integrable (fun ω =>
      μ * (∑ Y : Finset (Site 2 L), ∑ x, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) -
      (1 + ζ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) * labelWeight l v f ω) μall :=
    (hint_mass.1.const_mul _).sub (hint_norm.1.const_mul _)
  have hint_lhs2 : Integrable (fun ω =>
      (μ * (∑ Y : Finset (Site 2 L), ∑ x, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) -
      (1 + ζ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) * labelWeight l v f ω) -
      ((1 + δ) * (K * δ) + δ / 2) * ε ^ 2 *
        (∑ Y : Finset (Site 2 L), ∑ x, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2)) μall :=
    hint_lhs1.sub (hint_mass.1.const_mul _)
  have hint_lhs : Integrable (fun ω =>
      μ * (∑ Y : Finset (Site 2 L), ∑ x, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) -
      (1 + ζ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) * labelWeight l v f ω -
      ((1 + δ) * (K * δ) + δ / 2) * ε ^ 2 *
        (∑ Y : Finset (Site 2 L), ∑ x, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) +
      labelWeight l v f ω * ∑ α : Fin nW,
        excessX .d2 n₀ s₀ μ (winOmega Ω (c α) (m α))
          (fun u => cbarD l v ω (torChD (c α) u))
          (normGamma .d2 L l v sg f Ω (c α) (m α) (z α) ω)) μall :=
    hint_lhs2.add hint_ex
  have hint_rhs1 : Integrable (fun ω =>
      ((1 + δ) * (1 + K * δ)) * HubbardPlane.energyA b l v δ κ sg f ω +
      ((1 + δ) * (K * δ)) * HubbardPlane.energyB b l v κ w β₁ sg f ω) μall :=
    (hIA.const_mul _).add (hIB.const_mul _)
  have hint_rhs2 : Integrable (fun ω =>
      (((1 + δ) * (1 + K * δ)) * HubbardPlane.energyA b l v δ κ sg f ω +
      ((1 + δ) * (K * δ)) * HubbardPlane.energyB b l v κ w β₁ sg f ω) +
      ((1 + δ) * D₁) * HubbardPlane.energyC l s₀ v κ sg f ω) μall :=
    hint_rhs1.add (hIC.const_mul _)
  have hint_rhs : Integrable (fun ω =>
      ((1 + δ) * (1 + K * δ)) * HubbardPlane.energyA b l v δ κ sg f ω +
      ((1 + δ) * (K * δ)) * HubbardPlane.energyB b l v κ w β₁ sg f ω +
      ((1 + δ) * D₁) * HubbardPlane.energyC l s₀ v κ sg f ω +
      Q₀ * ε ^ 2 * ∑ Y : Finset (Site 2 L), ∑ x ∈ Ωᶜ, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) μall :=
    hint_rhs2.add (hint_tail.1.const_mul _)
  have hint_mono := integral_mono hint_lhs hint_rhs hpoint
  rw [integral_add hint_lhs2 hint_ex, integral_sub hint_lhs1 (hint_mass.1.const_mul _),
    integral_sub (hint_mass.1.const_mul _) (hint_norm.1.const_mul _),
    integral_add hint_rhs2 (hint_tail.1.const_mul _), integral_add hint_rhs1 (hIC.const_mul _),
    integral_add (hIA.const_mul _) (hIB.const_mul _)] at hint_mono
  simp only [integral_const_mul] at hint_mono
  rw [hint_mass.2, hint_norm.2, hint_tail.2] at hint_mono
  -- Bound the three RHS integrals using `hEA`, `hEB`, `hEC`
  have hRHS1 : ((1 + δ) * (1 + K * δ)) * (∫ ω, HubbardPlane.energyA b l v δ κ sg f ω ∂μall) ≤
      ((1 + δ) * (1 + K * δ)) * ((1 + C₂ * δ) * kinSum sg f + C₂ * δ * ε ^ 2 * holeSum sg f) :=
    mul_le_mul_of_nonneg_left hEA (by positivity)
  have hRHS2 : ((1 + δ) * (K * δ)) * (∫ ω, HubbardPlane.energyB b l v κ w β₁ sg f ω ∂μall) ≤
      ((1 + δ) * K) * (C₂ * δ * (kinSum sg f + ε ^ 2 * holeSum sg f)) := by
    calc ((1 + δ) * (K * δ)) * (∫ ω, HubbardPlane.energyB b l v κ w β₁ sg f ω ∂μall)
        = ((1 + δ) * K) * (δ * ∫ ω, HubbardPlane.energyB b l v κ w β₁ sg f ω ∂μall) := by ring
      _ ≤ ((1 + δ) * K) * (C₂ * δ * (kinSum sg f + ε ^ 2 * holeSum sg f)) :=
          mul_le_mul_of_nonneg_left hEB (by positivity)
  have hEC_int_nn : 0 ≤ ∫ ω, HubbardPlane.energyC l s₀ v κ sg f ω ∂μall := by
    refine integral_nonneg fun ω => Finset.sum_nonneg fun _ _ => add_nonneg (add_nonneg
      (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
      (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity))
  have hD₁_le_D : (1 + δ) * D₁ ≤ D := by
    have h1 : (1 + δ) * D₁ ≤ 2 * D₁ := mul_le_mul_of_nonneg_right (by linarith) hD₁0.le
    have h2 : (0 : ℝ) < C_w + 8 * η / Real.sqrt c_min := by positivity
    exact (by linarith : (1 + δ) * D₁ ≤ 2 * D₁ + C_w + 8 * η / Real.sqrt c_min).trans (le_max_left _ _)
  have hRHS3 : ((1 + δ) * D₁) * (∫ ω, HubbardPlane.energyC l s₀ v κ sg f ω ∂μall) ≤
      C₂ * δ * (kinSum sg f + ε ^ 2 * holeSum sg f) :=
    (mul_le_mul_of_nonneg_right hD₁_le_D hEC_int_nn).trans hEC
  have hkin_nn : 0 ≤ kinSum sg f :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hhole_nn : 0 ≤ holeSum sg f :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hδK1 : K * δ ≤ 1 := by
    have h1 : δ ≤ 1 / (10 * Ktot) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : K ≤ Ktot := by dsimp [Ktot]; nlinarith only [hK, hC₂]
    have h3 : (10 * Ktot) * δ ≤ 1 := (le_div_iff₀' (by linarith only [hKtot])).mp h1
    nlinarith only [h2, h3, hδ, hKtot]
  have hδC₂1 : C₂ * δ ≤ 1 := by
    have h1 : δ ≤ 1 / (10 * Ktot) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : C₂ ≤ Ktot := by dsimp [Ktot]; nlinarith only [hK, hC₂]
    have h3 : (10 * Ktot) * δ ≤ 1 := (le_div_iff₀' (by linarith only [hKtot])).mp h1
    nlinarith only [h2, h3, hδ, hKtot]
  have hδ2 : δ * δ ≤ δ := mul_le_of_le_one_left hδ.le hδ1
  have hKtot_exp : Ktot * δ = 40 * (K * C₂ * δ) + 40 * (K * δ) + 40 * (C₂ * δ) + 40 * δ := by
    dsimp [Ktot]; ring
  have hcoeff_K : (1 + δ) * (1 + K * δ) * (1 + C₂ * δ) + (1 + δ) * K * (C₂ * δ) + C₂ * δ ≤ 1 + ζ := by
    have h1 : (1 + δ) * (1 + K * δ) * (1 + C₂ * δ) + (1 + δ) * K * (C₂ * δ) + C₂ * δ ≤
        1 + Ktot * δ := by
      have h2 : (K * δ) * (C₂ * δ) ≤ K * C₂ * δ := by
        calc (K * δ) * (C₂ * δ) = (K * C₂) * (δ * δ) := by ring
          _ ≤ (K * C₂) * δ := mul_le_mul_of_nonneg_left hδ2 (by positivity)
      have h3 : δ * (K * δ) ≤ K * δ := by
        calc δ * (K * δ) = K * (δ * δ) := by ring
          _ ≤ K * δ := mul_le_mul_of_nonneg_left hδ2 (by positivity)
      have h4 : δ * (C₂ * δ) ≤ C₂ * δ := by
        calc δ * (C₂ * δ) = C₂ * (δ * δ) := by ring
          _ ≤ C₂ * δ := mul_le_mul_of_nonneg_left hδ2 (by positivity)
      have h5 : δ * (K * δ) * (C₂ * δ) ≤ K * C₂ * δ := by
        calc δ * (K * δ) * (C₂ * δ) = δ * ((K * δ) * (C₂ * δ)) := by ring
          _ ≤ 1 * (K * C₂ * δ) := mul_le_mul hδ1 h2 (by positivity) zero_le_one
          _ = K * C₂ * δ := one_mul _
      have hexp : (1 + δ) * (1 + K * δ) * (1 + C₂ * δ) + (1 + δ) * K * (C₂ * δ) + C₂ * δ =
          1 + δ + K * δ + 2 * C₂ * δ + K * C₂ * δ +
          δ * (K * δ) + δ * (C₂ * δ) + 2 * (K * δ) * (C₂ * δ) + δ * (K * δ) * (C₂ * δ) := by ring
      have hKC2 : 0 ≤ K * C₂ * δ := by positivity
      have hKδ : 0 ≤ K * δ := by positivity
      have hC2δ : 0 ≤ C₂ * δ := by positivity
      rw [hexp, hKtot_exp]; linarith only [h2, h3, h4, h5, hKC2, hKδ, hC2δ, hδ]
    linarith only [h1, hδζ]
  have hcoeff_H : ((1 + δ) * (K * δ) + δ / 2) +
      ((1 + δ) * (1 + K * δ) * (C₂ * δ) + (1 + δ) * K * (C₂ * δ) + C₂ * δ) ≤ ζ := by
    have h1 : ((1 + δ) * (K * δ) + δ / 2) +
        ((1 + δ) * (1 + K * δ) * (C₂ * δ) + (1 + δ) * K * (C₂ * δ) + C₂ * δ) ≤ Ktot * δ := by
      have h2 : (1 + δ) * (1 + K * δ) ≤ 4 := by nlinarith only [hδ, hδ1, hδK1]
      have h2' : (1 + δ) * (1 + K * δ) * (C₂ * δ) ≤ 4 * (C₂ * δ) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have h3 : (1 + δ) * (K * δ) ≤ 2 * (K * δ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hδ1]) (by positivity)
      have h4 : (1 + δ) * K * (C₂ * δ) ≤ 2 * (K * C₂ * δ) := by
        calc (1 + δ) * K * (C₂ * δ) = (1 + δ) * (K * C₂ * δ) := by ring
          _ ≤ 2 * (K * C₂ * δ) := mul_le_mul_of_nonneg_right (by linarith only [hδ1]) (by positivity)
      have hKC2 : 0 ≤ K * C₂ * δ := by positivity
      have hKδ : 0 ≤ K * δ := by positivity
      have hC2δ : 0 ≤ C₂ * δ := by positivity
      rw [hKtot_exp]; linarith only [h2', h3, h4, hKC2, hKδ, hC2δ, hδ]
    linarith only [h1, hδζ]
  have hfinal : μ * holeSum sg f - (1 + ζ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) *
        (∑ X, sqn (f X)) - ζ * ε ^ 2 * holeSum sg f +
      (∫ ω, labelWeight l v f ω * ∑ α : Fin nW,
        excessX .d2 n₀ s₀ μ (winOmega Ω (c α) (m α))
          (fun u => cbarD l v ω (torChD (c α) u))
          (normGamma .d2 L l v sg f Ω (c α) (m α) (z α) ω) ∂μall) ≤
      (1 + ζ) * kinSum sg f + Q₀ * ε ^ 2 * ∑ Y : Finset (Site 2 L), ∑ x ∈ Ωᶜ, sqn (amp sg f Y x) := by
    have hK_le := mul_le_mul_of_nonneg_right hcoeff_K hkin_nn
    have hH_le := mul_le_mul_of_nonneg_right hcoeff_H (mul_nonneg (sq_nonneg ε) hhole_nn)
    linarith only [hint_mono, hRHS1, hRHS2, hRHS3, hK_le, hH_le]
  have hδ_le : δ ≤ ζ := by nlinarith only [hδζ, hKtot, hδ]
  have hδ4_le : δ / 4 ≤ ζ := by linarith only [hδ_le, hδ]
  have hδ2_le : 1 + 2 * (δ / 4) ≤ 1 + ζ := by linarith only [hδ_le, hδ]
  refine ⟨s₀, l, v, nW, M, c, m, z, hs₀, hs1, hs2, hl1, h10l, hlε, hML, hm, hsupp, hsq,
    fun x a => (hdiff x a).trans (mul_le_mul_of_nonneg_right hδ4_le (sq_nonneg ε)),
    hQcov.trans (mul_le_mul_of_nonneg_right hδ2_le (Nat.cast_nonneg _)),
    hΩcov.trans (mul_le_mul_of_nonneg_right hδ2_le (Nat.cast_nonneg _)),
    hint_ex, hfinal⟩

set_option maxHeartbeats 1600000 in
/-- **3D Coupled Retained-Excess Bound** (retaining `∫ S_ω ∑_α excessX(Γ_{ω,α}) dω` on the exact
`allMeasure` with dual-weighted box cover and small cell scale `l * ε ≤ ζ`). -/
private lemma coupled_retained_excess_3D (ζ c_min c_max : ℝ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hcmin : 0 < c_min) (hcmax : c_min ≤ c_max)
    (η_bound : ℕ → ℝ) (hηb : ∀ k, 0 < η_bound k)
    (μ_bound : ℕ → ℝ → ℝ) (hμb : ∀ k r, 0 < r → 0 < μ_bound k r) :
    ∃ (n₀ : ℕ) (η_scale ε₀ C₁ Q₀ : ℝ),
      1 ≤ n₀ ∧ 0 < η_scale ∧ η_scale ≤ η_bound n₀ ∧
      0 < ε₀ ∧ c_max * ε₀ ^ 2 ≤ μ_bound n₀ η_scale ∧
      0 < C₁ ∧ 0 < Q₀ ∧
      ∀ (ε μ : ℝ) (L : ℕ) [NeZero L] (Ω : Finset (Site 3 L))
        (sg : Site 3 L → Site 3 L → ℝ) (f : Finset (Site 3 L) → Cfg (Site 3 L) → ℂ),
        0 < ε → ε ≤ ε₀ → C₁ / ε ≤ (L : ℝ) →
        c_min * ε ^ 2 ≤ μ → μ ≤ c_max * ε ^ 2 →
        IsSignRule sg → (∀ X, Dummy X (f X)) →
        ∃ (s₀ l : ℕ) (v : Site 3 L)
          (nW M : ℕ) (c : Fin nW → Site 3 L) (m : Fin nW → Fin 3 → ℕ)
          (z : Fin nW → Site 3 L → ℝ),
          1 ≤ s₀ ∧ η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ∧
          Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η_scale ∧
          1 ≤ l ∧ 10 * l ≤ L ∧ (l : ℝ) * ε ≤ ζ ∧
          2 * M + 2 ≤ L ∧ (∀ α j, m α j ≤ M) ∧
          (∀ α x, z α x ≠ 0 →
            ∃ u : Fin 3 → ℕ, (∀ j, 1 ≤ u j ∧ u j + 1 < m α j) ∧ x = torPt (c α) u) ∧
          (∀ x, ∑ α, z α x ^ 2 = 1) ∧
          (∀ x a, ∑ α, (z α (x + Pi.single a 1) - z α x) ^ 2 ≤ ζ * ε ^ 2) ∧
          (∑ α, ((boxPts (m α)).card : ℝ)) ≤ (1 + ζ) * (torusSites .d3 L : ℝ) ∧
          (∑ α, (((boxPts (m α)).filter fun u => torPt (c α) u ∈ Ω).card : ℝ)) ≤
            (1 + ζ) * (Ω.card : ℝ) ∧
          Integrable (fun ω => labelWeight l v f ω *
            ∑ α : Fin nW, excessX .d3 n₀ s₀ μ (winOmega Ω (c α) (m α))
              (fun u => cbarD l v ω (torChD (c α) u))
              (normGamma .d3 L l v sg f Ω (c α) (m α) (z α) ω))
            (allMeasure (Site 3 L) (Site 3 L)) ∧
          μ * holeSum sg f - (1 + ζ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) *
              (∑ X, sqn (f X)) - ζ * ε ^ 2 * holeSum sg f +
            (∫ ω, labelWeight l v f ω *
              ∑ α : Fin nW, excessX .d3 n₀ s₀ μ (winOmega Ω (c α) (m α))
                (fun u => cbarD l v ω (torChD (c α) u))
                (normGamma .d3 L l v sg f Ω (c α) (m α) (z α) ω)
              ∂allMeasure (Site 3 L) (Site 3 L)) ≤
          (1 + ζ) * kinSum sg f +
            Q₀ * ε ^ 2 * ∑ Y : Finset (Site 3 L), ∑ x ∈ Ωᶜ, sqn (amp sg f Y x) := by
  obtain ⟨K, hK, hone⟩ := HubbardTexture.one_body
  obtain ⟨Cb, hCb, hbrack⟩ := HubbardTexture.bracket_average (HubbardDoping.loopBound 3 (by decide))
    (HubbardDoping.twoHoleBound 3 (by decide))
  have hK0 : 0 < K := by linarith
  have hCb0 : 0 < Cb := by linarith
  let Cbr : ℝ := 2 * Cb + 1
  have hCbr1 : 1 ≤ Cbr := by dsimp [Cbr]; linarith
  let M₀ : ℝ := max c_max 1
  have hM₀1 : 1 ≤ M₀ := le_max_right _ _
  have hM₀0 : 0 < M₀ := by linarith
  let Ktot : ℝ := 40 * (K + 1) * (Cbr + 1)
  have hKtot : 1 ≤ Ktot := by dsimp [Ktot]; nlinarith
  let δ : ℝ := min (min (ζ / Ktot) (1 / (10 * Ktot))) (min (1 / 16) (c_min / 2))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδK : δ < 1 / K := by
    have h1 : δ ≤ 1 / (10 * Ktot) := (min_le_left _ _).trans (min_le_right _ _)
    refine h1.trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) hK0]; dsimp [Ktot]; nlinarith
  have hδCb : δ < 1 / Cb := by
    have h1 : δ ≤ 1 / (10 * Ktot) := (min_le_left _ _).trans (min_le_right _ _)
    refine h1.trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) hCb0]; dsimp [Ktot, Cbr]; nlinarith
  have hδ1 : δ ≤ 1 := by
    have : δ ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hδζ : Ktot * δ ≤ ζ := by
    have h1 : δ ≤ ζ / Ktot := (min_le_left _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀' (by linarith : 0 < Ktot)] at h1
  obtain ⟨n₀, hn₀, hone⟩ := hone δ hδ hδK
  obtain ⟨η_f, hηf, hnegE⟩ := Excess.fermi_rho_and_negE_asymp .d3 n₀ hn₀ (ε := δ) hδ
  let η : ℝ := min (min η_f (η_bound n₀)) 1
  have hη : 0 < η := lt_min (lt_min hηf (hηb n₀)) one_pos
  have hηf' : η ≤ η_f := (min_le_left _ _).trans (min_le_left _ _)
  have hηb' : η ≤ η_bound n₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hη1 : η ≤ 1 := min_le_right _ _
  obtain ⟨μ_f, hμf, hnegE⟩ := hnegE η hη hηf'
  let A : ℝ := 4 * (2 ^ n₀) ^ 2 * M₀ / η ^ 2
  have hA1 : 1 ≤ A := by
    have hp1 : (1 : ℝ) ≤ (2 ^ n₀) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hη2 : η ^ 2 ≤ 1 := pow_le_one₀ hη.le hη1
    dsimp [A]; rw [le_div_iff₀ (by positivity)]; nlinarith
  obtain ⟨b, Cw, hb, hCw, κ₀, hκ₀, hone⟩ := hone A hA1
  obtain ⟨κ_b, hκb, hbrack⟩ := hbrack δ hδ hδCb b hb
  let κ : ℝ := min κ₀ (min κ_b (min 1 (δ / Cw)))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκ0' : κ ≤ κ₀ := min_le_left _ _
  have hκb' : κ ≤ κ_b := (min_le_right _ _).trans (min_le_left _ _)
  have hκ1 : κ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκw : Cw * κ ^ 2 ≤ δ := by
    have h1 : κ ≤ δ / Cw := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : Cw * κ ≤ δ := by have := (le_div_iff₀ hCw).mp h1; linarith
    have h3 : κ ^ 2 ≤ κ := by nlinarith
    exact (mul_le_mul_of_nonneg_left h3 hCw.le).trans h2
  obtain ⟨ε₁, C₂, hε₁, hC₂, hone⟩ := hone κ hκ hκ0'
  obtain ⟨l₀, C', hC', hbrack⟩ := hbrack κ hκ hκb'
  -- Choose `D₂ := max (max C₂ (1 / ζ)) 10` so `l * ε ≤ ζ` AND `10 * l ≤ L` AND `C₂ * ε * l ≤ 1`!
  let D₂ : ℝ := max (max C₂ (1 / ζ)) 10
  have hD₂ : 0 < D₂ := by dsimp [D₂]; positivity
  have hC₂_D₂ : C₂ ≤ D₂ := (le_max_left _ _).trans (le_max_left _ _)
  have hζ_D₂ : 1 / ζ ≤ D₂ := (le_max_right _ _).trans (le_max_left _ _)
  have h10_D₂ : 10 ≤ D₂ := le_max_right _ _
  let A' : ℝ := max C' 1
  have hA'1 : 1 ≤ A' := le_max_right _ _
  have hC'A' : C' ≤ A' := le_max_left _ _
  have hA'0 : 0 < A' := by linarith
  obtain ⟨ε_s, C_s, hεs, hCs, hscale⟩ := HubbardTexture.scale_choice (D₂ * A' + D₂ + Cb + 2 * A') δ
    (max (max D₂ (l₀ : ℝ)) (max (4 * Cw) (8 * (b : ℝ) + 4))) (by positivity) hδ
  obtain ⟨C_w, hCw_win, hwin⟩ := dual_windows .d3 (δ / 4) (by positivity) (by linarith)
  let μ_lim : ℝ := min μ_f (μ_bound n₀ η)
  have hμlim : 0 < μ_lim := lt_min hμf (hμb n₀ η hη)
  let ε₀ : ℝ := min (min (min 1 ε₁) ε_s)
    (min (η / (Real.sqrt M₀ * 2 ^ n₀)) (Real.sqrt (μ_lim / M₀)))
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  let C₁ : ℝ := max (max C_s C_w) (4 * η / Real.sqrt c_min)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le hCs ((le_max_left _ _).trans (le_max_left _ _))
  let Q₀ : ℝ := 12 * (1 + 1 / δ) * A + M₀
  have hQ₀ : 0 < Q₀ := by dsimp [Q₀]; positivity
  have hcmax_ε₀ : c_max * ε₀ ^ 2 ≤ μ_bound n₀ η := by
    have h1 : ε₀ ≤ Real.sqrt (μ_lim / M₀) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ε₀ ^ 2 ≤ μ_lim / M₀ := by
      calc ε₀ ^ 2 ≤ (Real.sqrt (μ_lim / M₀)) ^ 2 := pow_le_pow_left₀ hε₀.le h1 2
        _ = μ_lim / M₀ := Real.sq_sqrt (by positivity)
    have h3 : M₀ * ε₀ ^ 2 ≤ μ_lim := (le_div_iff₀' hM₀0).mp h2
    exact ((mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans h3).trans (min_le_right _ _)
  refine ⟨n₀, η, ε₀, C₁, Q₀, hn₀, hη, hηb', hε₀, hcmax_ε₀, hC₁, hQ₀, ?_⟩
  intro ε μ L _ Ω sg f hε hεle hL hμlo hμhi hsg hf
  have hε1 : ε ≤ 1 := hεle.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hε₁' : ε ≤ ε₁ := hεle.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hεs' : ε ≤ ε_s := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεη : ε * (Real.sqrt M₀ * 2 ^ n₀) ≤ η :=
    (le_div_iff₀ (by positivity)).mp (hεle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμM : μ ≤ M₀ * ε ^ 2 := hμhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hμlim' : μ ≤ μ_lim := by
    have h1 : ε ≤ Real.sqrt (μ_lim / M₀) := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : ε ^ 2 ≤ μ_lim / M₀ := by
      calc ε ^ 2 ≤ (Real.sqrt (μ_lim / M₀)) ^ 2 := pow_le_pow_left₀ hε.le h1 2
        _ = μ_lim / M₀ := Real.sq_sqrt (by positivity)
    exact hμM.trans ((le_div_iff₀' hM₀0).mp h2)
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμlo
  have hsμ_hi : Real.sqrt μ ≤ Real.sqrt M₀ * ε := by
    calc Real.sqrt μ ≤ Real.sqrt (M₀ * ε ^ 2) := Real.sqrt_le_sqrt hμM
      _ = Real.sqrt M₀ * ε := by rw [Real.sqrt_mul hM₀0.le, Real.sqrt_sq hε.le]
  have hsμ_lo : Real.sqrt c_min * ε ≤ Real.sqrt μ := by
    calc Real.sqrt c_min * ε = Real.sqrt (c_min * ε ^ 2) := by rw [Real.sqrt_mul hcmin.le, Real.sqrt_sq hε.le]
      _ ≤ Real.sqrt μ := Real.sqrt_le_sqrt hμlo
  obtain ⟨s₀, hs₀, hs1, hs2⟩ := choose_scale_s0 n₀ hη hμ0 (by
    have := mul_le_mul_of_nonneg_right hsμ_hi (by positivity : (0 : ℝ) ≤ 2 ^ n₀)
    linarith)
  have hsA : 1 / (s₀ : ℝ) ^ 2 ≤ A * ε ^ 2 := by
    have h1 : (η / 2) ^ 2 ≤ (Real.sqrt μ * (2 ^ n₀ * s₀)) ^ 2 := pow_le_pow_left₀ (by positivity) hs1 2
    rw [mul_pow, Real.sq_sqrt hμ0.le, mul_pow] at h1
    have h2 : μ * ((2 ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2) ≤ M₀ * ε ^ 2 * ((2 ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hμM (by positivity)
    rw [div_le_iff₀ (by positivity)]; dsimp [A]
    have h3 : 4 * (2 ^ n₀) ^ 2 * M₀ / η ^ 2 * ε ^ 2 * (s₀ : ℝ) ^ 2 =
        4 * (M₀ * ε ^ 2 * ((2 ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2)) / η ^ 2 := by ring
    rw [h3, le_div_iff₀ (by positivity)]; linarith
  have hL2 : 2 ^ (n₀ + 2) * s₀ ≤ L := by
    have h1 : (2 : ℝ) ^ (n₀ + 2) * s₀ ≤ 4 * η / (Real.sqrt c_min * ε) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : Real.sqrt c_min * ε * (2 ^ n₀ * (s₀ : ℝ)) ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) :=
        mul_le_mul_of_nonneg_right hsμ_lo (by positivity)
      have h3 : (2 : ℝ) ^ (n₀ + 2) * (s₀ : ℝ) * (Real.sqrt c_min * ε) =
          4 * (Real.sqrt c_min * ε * (2 ^ n₀ * (s₀ : ℝ))) := by rw [pow_add]; ring
      linarith
    have h4 : 4 * η / (Real.sqrt c_min * ε) ≤ (L : ℝ) := by
      rw [← div_div]
      exact (div_le_div_of_nonneg_right (le_max_right _ _) hε.le).trans hL
    exact_mod_cast h1.trans h4
  -- Choose `l, v, w, β₁` using `hscale` and `hbrack`
  obtain ⟨l, hl1, hl0, s1, s2, s3, HL⟩ := hscale ε hε hεs'
  obtain ⟨t1, t2⟩ := HL L ((div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hε.le).trans hL)
  have hl_r : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hlp : (0 : ℝ) < l := by linarith
  have hq1 : D₂ ≤ l := (le_max_left _ _).trans ((le_max_left _ _).trans hl0)
  have hq2 : (l₀ : ℝ) ≤ l := (le_max_right _ _).trans ((le_max_left _ _).trans hl0)
  have hq3 : 4 * Cw ≤ l := (le_max_left _ _).trans ((le_max_right _ _).trans hl0)
  have hq4 : 8 * (b : ℝ) + 4 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans t2)
  have hp1 : D₂ * l ≤ L := le_trans (mul_le_mul_of_nonneg_right
    (by linarith [show 0 ≤ D₂ * A' + Cb + 2 * A' by positivity]) hlp.le) t1
  have hp2 : Cb * l ≤ L := le_trans (mul_le_mul_of_nonneg_right
    (by linarith [show 0 ≤ D₂ * A' + D₂ + 2 * A' by positivity]) hlp.le) t1
  obtain ⟨v, hbrack_v⟩ := hbrack L l sg f (by exact_mod_cast hq2) hp2 (by exact_mod_cast hq4) hsg hf
  let w : ℝ := Cw / l
  let β₁ : ℝ := δ / (A' * (l : ℝ) ^ 2)
  have hw0 : 0 < w := by dsimp [w]; positivity
  have hw1 : w ≤ 1 / 4 := by dsimp [w]; rw [div_le_iff₀ hlp]; linarith
  have hβ0 : 0 < β₁ := by dsimp [β₁]; positivity
  have hβ1 : β₁ ≤ 1 := by
    dsimp [β₁]; rw [div_le_one (by positivity)]
    have : 1 ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl_r; nlinarith
  obtain ⟨hIB, hEB_raw⟩ := hbrack_v w β₁ hw0.le hw1 hβ0.le
  have hkin_nn : 0 ≤ kinSum sg f :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hhole_nn : 0 ≤ holeSum sg f :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEB : (∫ ω, HubbardTexture.labelBracket b l v δ κ w β₁ sg f ω ∂allMeasure _ _) ≤
      (1 + Cbr * δ) * kinSum sg f + Cbr * δ * ε ^ 2 * holeSum sg f := by
    refine hEB_raw.trans ?_
    have e1 : Cb * w * κ ^ 2 * l * kinSum sg f ≤ Cb * δ * kinSum sg f := by
      have h1 : Cb * w * κ ^ 2 * l = Cb * (Cw * κ ^ 2) := by dsimp [w]; field_simp
      rw [h1]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκw hCb0.le) hkin_nn
    have e2 : C' * β₁ * (l : ℝ) ^ 2 * kinSum sg f ≤ δ * kinSum sg f := by
      refine mul_le_mul_of_nonneg_right ?_ hkin_nn
      have h1 : C' * β₁ * (l : ℝ) ^ 2 = C' / A' * δ := by dsimp [β₁]; field_simp
      rw [h1]; exact mul_le_of_le_one_left hδ.le ((div_le_one hA'0).mpr hC'A')
    have e3 : C' * (1 / (l : ℝ) ^ 5 + β₁ / (l : ℝ) ^ 6) ≤ δ * ε ^ 2 := by
      have h5 : 0 < (l : ℝ) ^ 5 := by positivity
      have h1 : β₁ / (l : ℝ) ^ 6 ≤ 1 / (l : ℝ) ^ 5 :=
        div_le_div₀ zero_le_one hβ1 h5 (pow_le_pow_right₀ hl_r (by norm_num))
      have h2 : C' * (1 / (l : ℝ) ^ 5 + β₁ / (l : ℝ) ^ 6) ≤ A' * (2 * (1 / (l : ℝ) ^ 5)) :=
        mul_le_mul hC'A' (by linarith) (by positivity) hA'0.le
      refine h2.trans (le_trans ?_ s3)
      rw [show A' * (2 * (1 / (l : ℝ) ^ 5)) = 2 * A' / (l : ℝ) ^ 5 by ring]
      exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ D₂ * A' + D₂ + Cb by positivity]) h5.le
    have e4 := mul_le_mul_of_nonneg_right e3 hhole_nn
    have e5 : 0 ≤ Cb * δ * ε ^ 2 * holeSum sg f := by positivity
    dsimp [Cbr]; linarith
  have h10l : 10 * l ≤ L := by
    have : (10 : ℝ) * l ≤ L := (mul_le_mul_of_nonneg_right h10_D₂ hlp.le).trans hp1
    exact_mod_cast this
  have hD₂εl : D₂ * ε * l ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [show 0 ≤ D₂ * A' + Cb + 2 * A' by positivity]) hε.le) hlp.le).trans s2
  have hlε : (l : ℝ) * ε ≤ ζ := by
    have h1 : (1 / ζ) * ε * (l : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hζ_D₂ hε.le) hlp.le).trans hD₂εl
    have h2 : (l : ℝ) * ε / ζ ≤ 1 := by linarith [show (1 / ζ) * ε * (l : ℝ) = (l : ℝ) * ε / ζ by ring]
    exact (div_le_one hζ).mp h2
  have hC₂l : C₂ ≤ l := hC₂_D₂.trans hq1
  have hC₂lL : C₂ * l ≤ L := (mul_le_mul_of_nonneg_right hC₂_D₂ hlp.le).trans hp1
  have hC₂εl : C₂ * ε * l ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂_D₂ hε.le) hlp.le).trans hD₂εl
  have hC₂εβ : C₂ * ε ≤ β₁ := by
    dsimp [β₁]; rw [le_div_iff₀ (by positivity)]
    have h1 : C₂ * A' ≤ D₂ * A' + D₂ + Cb + 2 * A' := by
      have : C₂ * A' ≤ D₂ * A' := mul_le_mul_of_nonneg_right hC₂_D₂ hA'0.le
      linarith [show 0 ≤ D₂ + Cb + 2 * A' by positivity]
    calc C₂ * ε * (A' * (l : ℝ) ^ 2) = (C₂ * A') * (ε * (l : ℝ) ^ 2) := by ring
      _ ≤ (D₂ * A' + D₂ + Cb + 2 * A') * (ε * (l : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (D₂ * A' + D₂ + Cb + 2 * A') * ε * (l : ℝ) ^ 2 := by ring
      _ ≤ δ := s1
  have hwl : Cw ≤ w * l := by dsimp [w]; rw [div_mul_cancel₀ _ hlp.ne']
  -- Dual window cover
  obtain ⟨nW, M, c, m, z, hML, hm, hsupp, hsq, hdiff, hQcov, hΩcov⟩ :=
    hwin ε L Ω hε hε1 ((div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hε.le).trans hL)
  dsimp only [Dim.toNat] at c m z hm hsupp hsq hdiff hQcov hΩcov
  have hnegE_bd : (∫ p : TorMom 3, negPartE .d3 n₀ s₀ μ p) ≤
      (1 + δ) * (fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2)) := by
    have h := (hnegE μ s₀ hμ0 (hμlim'.trans (min_le_left _ _)) hs₀ hs1 hs2).2
    have h' : (∫ p : TorMom 3, negPartE .d3 n₀ s₀ μ p) - fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) ≤
        δ * (fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2)) := (abs_le.mp h).2
    linarith
  -- Pointwise-in-`ω` retained-excess bound
  have hpoint : ∀ ω : Site 3 L → Label (Site 3 L),
      μ * (∑ Y : Finset (Site 3 L), ∑ x, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) -
        (1 + ζ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) * labelWeight l v f ω -
        ((1 + δ) * (K * δ) + 3 * δ / 4) * ε ^ 2 *
          (∑ Y : Finset (Site 3 L), ∑ x, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) +
        labelWeight l v f ω * ∑ α : Fin nW,
          excessX .d3 n₀ s₀ μ (winOmega Ω (c α) (m α))
            (fun u => cbarD l v ω (torChD (c α) u))
            (normGamma .d3 L l v sg f Ω (c α) (m α) (z α) ω) ≤
      ((1 + δ) * (1 + K * δ)) * HubbardTexture.labelBracket b l v δ κ w β₁ sg f ω +
        Q₀ * ε ^ 2 * ∑ Y : Finset (Site 3 L), ∑ x ∈ Ωᶜ, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2 := by
    intro ω
    let Fω : Finset (Site 3 L) → ℂ := fun X => ampl (cellIdx l v) X ω (f X)
    have hamp : ∀ Y x, amp sg Fω Y x = HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x := fun Y x => by
      unfold HubbardDoping.Body.amplAt amp Fω
      by_cases hx : x ∈ Y
      · simp [hx, ampl]
      · simp only [if_neg hx, smul_eq_mul, ampl, Pi.smul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ => by ring
    let G : Finset (Site 3 L) → Site 3 L → Fin 2 → ℂ := fun Y x =>
      if x ∈ Ω then fun i => cbarD l v ω x i * amp sg Fω Y x else 0
    -- Step A: For each window `α`, `formQ (rawGamma) ≤ ∑_Y torQbar (z α • G Y)`
    have hwin_Q : ∀ α : Fin nW,
        formQ .d3 (thetaVal .d3) n₀ s₀ (winOmega Ω (c α) (m α))
          (fun u => cbarD l v ω (torChD (c α) u))
          (rawGamma .d3 L l v sg f Ω (c α) (m α) (z α) ω) ≤
        ∑ Y : Finset (Site 3 L),
          HubbardTexture.torQbar n₀ s₀ (cbarD l v ω) (fun x => (z α x : ℂ) • G Y x) := by
      intro α
      let e := (Fintype.equivFin (Finset (Site 3 L))).symm
      have hmem_box : ∀ u : Fin 3 → ℤ, u ∈ boxZD (m α) ↔ ∀ j : Fin 3, 0 ≤ u j ∧ u j < (m α j : ℤ) := fun u => by
        unfold boxZD; rw [Fintype.mem_piFinset]; simp only [Finset.mem_Ico]
      let ψ : Fin (Fintype.card (Finset (Site 3 L))) → (Fin 3 → ℤ) → Fin 2 → ℂ := fun i u =>
        if ∀ j : Fin 3, 0 ≤ u j ∧ u j < (m α j : ℤ) then
          (z α (torChD (c α) u) : ℂ) • G (e i) (torChD (c α) u) else 0
      have hraw_eq : rawGamma .d3 L l v sg f Ω (c α) (m α) (z α) ω = gramMat (winOmega Ω (c α) (m α)) ψ := by
        ext ⟨u, a⟩ ⟨u', b⟩
        have hu1 : ∀ j : Fin 3, 0 ≤ u.1 j ∧ u.1 j < (m α j : ℤ) := (hmem_box u.1).mp (mem_winOmega.mp u.2).1
        have hu2 : torChD (c α) u.1 ∈ Ω := (mem_winOmega.mp u.2).2
        have hu'1 : ∀ j : Fin 3, 0 ≤ u'.1 j ∧ u'.1 j < (m α j : ℤ) := (hmem_box u'.1).mp (mem_winOmega.mp u'.2).1
        have hu'2 : torChD (c α) u'.1 ∈ Ω := (mem_winOmega.mp u'.2).2
        have hψu : ∀ i, ψ i u.1 a = (z α (torChD (c α) u.1) : ℂ) * (cbarD l v ω (torChD (c α) u.1) a * amp sg Fω (e i) (torChD (c α) u.1)) := fun i => by
          dsimp only [ψ, G]; rw [ite_eq_left hu1, ite_eq_left hu2]; rfl
        have hψu' : ∀ i, ψ i u'.1 b = (z α (torChD (c α) u'.1) : ℂ) * (cbarD l v ω (torChD (c α) u'.1) b * amp sg Fω (e i) (torChD (c α) u'.1)) := fun i => by
          dsimp only [ψ, G]; rw [ite_eq_left hu'1, ite_eq_left hu'2]; rfl
        change (z α (torChD (c α) u.1) : ℂ) * (z α (torChD (c α) u'.1) : ℂ) *
          cbarD l v ω (torChD (c α) u.1) a * star (cbarD l v ω (torChD (c α) u'.1) b) *
          (∑ Y : Finset (Site 3 L), amp sg Fω Y (torChD (c α) u.1) * star (amp sg Fω Y (torChD (c α) u'.1))) =
          ∑ i, ψ i u.1 a * star (ψ i u'.1 b)
        simp_rw [hψu, hψu']
        rw [Equiv.sum_comp e (fun Y =>
          (z α (torChD (c α) u.1) : ℂ) * (cbarD l v ω (torChD (c α) u.1) a * amp sg Fω Y (torChD (c α) u.1)) *
            star ((z α (torChD (c α) u'.1) : ℂ) * (cbarD l v ω (torChD (c α) u'.1) b * amp sg Fω Y (torChD (c α) u'.1)))),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [star_mul', star_mul', Complex.star_def, Complex.conj_ofReal]; ring
      rw [hraw_eq]
      have hψ0 : ∀ i u, u ∉ winOmega Ω (c α) (m α) → ψ i u = 0 := fun i u hu => by
        dsimp only [ψ, G]
        split_ifs with h1 h2
        · exact absurd (mem_winOmega.mpr ⟨(hmem_box u).mpr h1, h2⟩) hu
        · exact smul_zero _
        · rfl
      have hψc : ∀ i u, u ∈ winOmega Ω (c α) (m α) →
          rankOneProj (cbarD l v ω (torChD (c α) u)) *ᵥ ψ i u = ψ i u := fun i u hu => by
        have h1 : ∀ j : Fin 3, 0 ≤ u j ∧ u j < (m α j : ℤ) := (hmem_box u).mp (mem_winOmega.mp hu).1
        have h2 : torChD (c α) u ∈ Ω := (mem_winOmega.mp hu).2
        dsimp only [ψ, G]; rw [ite_eq_left h1, ite_eq_left h2]
        funext a
        simp only [rankOneProj, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
          Fin.sum_univ_two]
        have hunit : ∑ b : Fin 2, star (cbarD l v ω (torChD (c α) u) b) * cbarD l v ω (torChD (c α) u) b = 1 := by
          simpa [ip, dotProduct, Pi.star_apply] using cbarD_ip l v ω (torChD (c α) u)
        rw [Fin.sum_univ_two] at hunit
        linear_combination (cbarD l v ω (torChD (c α) u) a * (z α (torChD (c α) u) : ℂ) *
          amp sg Fω (e i) (torChD (c α) u)) * hunit
      have hfq := formQ_eq_latQbar_d3 n₀ s₀ (winOmega Ω (c α) (m α))
        (fun u => cbarD l v ω (torChD (c α) u)) ψ (fun u _ => cbarD_norm_sq l v ω _) hψ0 hψc
      refine (le_of_eq hfq).trans ?_
      have hψ_box : ∀ i, ψ i = fun u => if u ∈ HubbardTexture.boxZ (m α) then
          (z α (torChD (c α) u) : ℂ) • G (e i) (torChD (c α) u) else 0 := fun i => by
        funext u; dsimp only [ψ]
        have hiff : (∀ j : Fin 3, 0 ≤ u j ∧ u j < (m α j : ℤ)) ↔ u ∈ HubbardTexture.boxZ (m α) := (hmem_box u).symm
        by_cases h : ∀ j : Fin 3, 0 ≤ u j ∧ u j < (m α j : ℤ)
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
      simp_rw [hψ_box]
      rw [Equiv.sum_comp e fun Y => HubbardTexture.latQbar n₀ s₀
        (fun u => if u ∈ winOmega Ω (c α) (m α) then rankOneProj (cbarD l v ω (torChD (c α) u)) else 0)
        (fun u => if u ∈ HubbardTexture.boxZ (m α) then (z α (torChD (c α) u) : ℂ) • G Y (torChD (c α) u) else 0)]
      refine Finset.sum_le_sum fun Y _ => ?_
      refine Finset.sum_le_sum fun a _ => HubbardTexture.scaleAvg_mono n₀ s₀ fun s _ hs => ?_
      have hp2 : 4 * (2 ^ n₀ * s₀) ≤ L := by
        have : 2 ^ (n₀ + 2) * s₀ = 4 * (2 ^ n₀ * s₀) := by rw [pow_add]; ring
        omega
      refine HubbardTexture.latQ_le_torQ (c α) (m α) M (hm α) (cbarD l v ω)
        (fun x => (z α x : ℂ) • G Y x)
        (fun u => if u ∈ winOmega Ω (c α) (m α) then rankOneProj (cbarD l v ω (torChD (c α) u)) else 0)
        (fun u w => ?_) (fun x hx => ?_) a s (by omega)
      · split_ifs
        · unfold HubbardTexture.formP HubbardTexture.formA
          have hmv : rankOneProj (cbarD l v ω (torChD (c α) u)) *ᵥ w =
              fun i => ip (cbarD l v ω (torChD (c α) u)) w * cbarD l v ω (torChD (c α) u) i := by
            funext i; simp only [rankOneProj, Matrix.mulVec, dotProduct, Matrix.of_apply, ip,
              Fin.sum_univ_two, Pi.star_apply]; ring
          rw [hmv]
          have hsq : HubbardTexture.sq2 (fun i => ip (cbarD l v ω (torChD (c α) u)) w *
              cbarD l v ω (torChD (c α) u) i) = ‖ip (cbarD l v ω (torChD (c α) u)) w‖ ^ 2 := by
            simp only [HubbardTexture.sq2, norm_mul, mul_pow, ← Finset.mul_sum, cbarD_norm_sq, mul_one]
          rw [hsq]; exact le_rfl
        · unfold HubbardTexture.formP
          have h0 : HubbardTexture.sq2 ((0 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) = 0 := by simp [HubbardTexture.sq2]
          rw [h0, mul_zero, add_zero]
          exact HubbardTexture.alpha_sq2_le _ _
      · obtain ⟨u, hu, hxu⟩ := hsupp α x (fun hz0 => hx (by simp [hz0]))
        refine ⟨fun j => (u j : ℤ), Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr
          ⟨by positivity, by have := (hu j).2; omega⟩, ?_⟩
        rw [hxu]; funext j; simp [torPt, HubbardTexture.torCh]
    have htr_sum : ∑ α : Fin nW, (rawGamma .d3 L l v sg f Ω (c α) (m α) (z α) ω).trace.re =
        ∑ Y : Finset (Site 3 L), ∑ x ∈ Ω, ‖amp sg Fω Y x‖ ^ 2 := by
      have htr_α : ∀ α : Fin nW, (rawGamma .d3 L l v sg f Ω (c α) (m α) (z α) ω).trace.re =
          ∑ Y : Finset (Site 3 L), ∑ x ∈ Ω, z α x ^ 2 * ‖amp sg Fω Y x‖ ^ 2 := fun α => by
        have h1 : ∀ u : ↥(winOmega Ω (c α) (m α)),
            (∑ a : Fin 2, rawGamma .d3 L l v sg f Ω (c α) (m α) (z α) ω (u, a) (u, a)).re =
            ∑ Y : Finset (Site 3 L), z α (torChD (c α) u.1) ^ 2 * ‖amp sg Fω Y (torChD (c α) u.1)‖ ^ 2 := fun u => by
          have hcb : ∑ a : Fin 2, (z α (torChD (c α) u.1) : ℂ) * (z α (torChD (c α) u.1) : ℂ) *
              cbarD l v ω (torChD (c α) u.1) a * star (cbarD l v ω (torChD (c α) u.1) a) =
              ((z α (torChD (c α) u.1) ^ 2 : ℝ) : ℂ) := by
            have hnorm := cbarD_norm_sq l v ω (torChD (c α) u.1)
            calc ∑ a : Fin 2, (z α (torChD (c α) u.1) : ℂ) * (z α (torChD (c α) u.1) : ℂ) *
                    cbarD l v ω (torChD (c α) u.1) a * star (cbarD l v ω (torChD (c α) u.1) a)
                = ((z α (torChD (c α) u.1) ^ 2 : ℝ) : ℂ) *
                    ∑ a : Fin 2, ((‖cbarD l v ω (torChD (c α) u.1) a‖ ^ 2 : ℝ) : ℂ) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  have hc : cbarD l v ω (torChD (c α) u.1) a * star (cbarD l v ω (torChD (c α) u.1) a) =
                      ((‖cbarD l v ω (torChD (c α) u.1) a‖ ^ 2 : ℝ) : ℂ) := by
                    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
                  rw [mul_assoc, hc, Complex.ofReal_pow (z α (torChD (c α) u.1)) 2]; ring
              _ = ((z α (torChD (c α) u.1) ^ 2 : ℝ) : ℂ) := by
                  rw [← Complex.ofReal_sum, hnorm, Complex.ofReal_one, mul_one]
          change (∑ a : Fin 2, ((z α (torChD (c α) u.1) : ℂ) * (z α (torChD (c α) u.1) : ℂ) *
            cbarD l v ω (torChD (c α) u.1) a * star (cbarD l v ω (torChD (c α) u.1) a)) *
            (∑ Y : Finset (Site 3 L), amp sg Fω Y (torChD (c α) u.1) *
              star (amp sg Fω Y (torChD (c α) u.1)))).re = _
          rw [← Finset.sum_mul, hcb, Finset.mul_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
        have htr_rw : (rawGamma .d3 L l v sg f Ω (c α) (m α) (z α) ω).trace.re =
            ∑ u : ↥(winOmega Ω (c α) (m α)),
              ∑ Y : Finset (Site 3 L), z α (torChD (c α) u.1) ^ 2 * ‖amp sg Fω Y (torChD (c α) u.1)‖ ^ 2 := by
          rw [Matrix.trace, Fintype.sum_prod_type, Complex.re_sum]
          exact Finset.sum_congr rfl fun u _ => h1 u
        refine htr_rw.trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_coe_sort (winOmega Ω (c α) (m α))
          (fun u => z α (torChD (c α) u) ^ 2 * ‖amp sg Fω Y (torChD (c α) u)‖ ^ 2)]
        have hinj : ∀ u ∈ winOmega Ω (c α) (m α), ∀ u' ∈ winOmega Ω (c α) (m α),
            torChD (c α) u = torChD (c α) u' → u = u' := fun u hu u' hu' h =>
          torChD_inj (c α) (m α) (fun j => (hm α j).trans (by omega))
            (mem_winOmega.mp hu).1 (mem_winOmega.mp hu').1 h
        rw [← Finset.sum_image (f := fun x : Site 3 L => z α x ^ 2 * ‖amp sg Fω Y x‖ ^ 2) hinj]
        refine Finset.sum_subset (fun x hx => by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
          exact (mem_winOmega.mp hu).2) (fun x hx hnx => ?_)
        by_contra hne
        obtain ⟨u, hu, hxu⟩ := hsupp α x (fun h0 => hne (by simp [h0]))
        have huZ : (fun j => (u j : ℤ)) ∈ boxZD (m α) := Fintype.mem_piFinset.mpr fun j =>
          Finset.mem_Ico.mpr ⟨by positivity, by have := (hu j).2; omega⟩
        have hch : torChD (c α) (fun j => (u j : ℤ)) = x := by
          rw [hxu]; funext j; simp [torPt, torChD]
        exact hnx (Finset.mem_image.mpr ⟨_, mem_winOmega.mpr ⟨huZ, hch.symm ▸ hx⟩, hch⟩)
      simp_rw [htr_α]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, hsq x, one_mul]
    have hcard_sum : ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ) ≤ (1 + δ / 2) * (Ω.card : ℝ) := by
      simp_rw [card_winOmega_eq_filter_boxPts]
      have hΩcov' : ∑ α : Fin nW, (((boxPts (m α)).filter fun u => torPt (c α) u ∈ Ω).card : ℝ) ≤
          (1 + 2 * (δ / 4)) * (Ω.card : ℝ) := hΩcov
      linarith only [hΩcov']
    have hims : ∑ α : Fin nW, ∑ Y : Finset (Site 3 L),
          HubbardTexture.torQbar n₀ s₀ (cbarD l v ω) (fun x => (z α x : ℂ) • G Y x) ≤
        ∑ Y : Finset (Site 3 L), HubbardTexture.torQbar n₀ s₀ (cbarD l v ω) (G Y) +
          (3 * δ / 4) * ε ^ 2 * ∑ Y : Finset (Site 3 L), ∑ x, ‖amp sg Fω Y x‖ ^ 2 := by
      have hsq2_G : ∀ Y, ∑ x, HubbardTexture.sq2 (G Y x) ≤ ∑ x, ‖amp sg Fω Y x‖ ^ 2 := fun Y => by
        refine Finset.sum_le_sum fun x _ => ?_
        dsimp only [G]; split_ifs
        · simp only [HubbardTexture.sq2, norm_mul, mul_pow, ← Finset.sum_mul, cbarD_norm_sq, one_mul, le_refl]
        · simp [HubbardTexture.sq2]
      have hims_Y : ∀ Y, ∑ α : Fin nW,
            HubbardTexture.torQbar n₀ s₀ (cbarD l v ω) (fun x => (z α x : ℂ) • G Y x) ≤
          HubbardTexture.torQbar n₀ s₀ (cbarD l v ω) (G Y) +
            (3 * δ / 4) * ε ^ 2 * ∑ x, HubbardTexture.sq2 (G Y x) := fun Y => by
        unfold HubbardTexture.torQbar
        rw [Finset.sum_comm]
        have hsc : ∀ a : Fin 3, ∑ α : Fin nW,
              HubbardTexture.scaleAvg n₀ s₀ (HubbardTexture.torQ (cbarD l v ω) (fun x => (z α x : ℂ) • G Y x) a) ≤
            HubbardTexture.scaleAvg n₀ s₀ (HubbardTexture.torQ (cbarD l v ω) (G Y) a) +
              (δ / 4 * ε ^ 2) * ∑ x, HubbardTexture.sq2 (G Y x) := fun a => by
          have h1 := HubbardTexture.scaleAvg_affine n₀ s₀ hn₀ hs₀ (HubbardTexture.torQ (cbarD l v ω) (G Y) a) 1
            ((δ / 4 * ε ^ 2) * ∑ x, HubbardTexture.sq2 (G Y x))
          rw [one_mul] at h1; rw [← h1, ← HubbardTexture.scaleAvg_sum]
          refine HubbardTexture.scaleAvg_mono n₀ s₀ fun s hs _ => by
            rw [one_mul]
            exact HubbardTexture.window_ims (cbarD l v ω) (G Y) (cbarD_ip l v ω) z hsq hdiff a s (hs₀.trans hs)
        refine (Finset.sum_le_sum fun a _ => hsc a).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; refine le_of_eq ?_; ring
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun Y _ => (hims_Y Y).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hsq2_G Y) (by positivity)))).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcut : ∀ Y, HubbardTexture.torQbar n₀ s₀ (cbarD l v ω) (G Y) ≤
        (1 + δ) * HubbardTexture.torQbar n₀ s₀ (cbarD l v ω) (fun x i => cbarD l v ω x i * amp sg Fω Y x) +
          12 * (1 + 1 / δ) * (1 / (s₀ : ℝ) ^ 2) * ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2 := by
      intro Y
      have h1 : HubbardTexture.torQbar n₀ s₀ (cbarD l v ω) (G Y) ≤
          (1 + δ) * HubbardTexture.torQbar n₀ s₀ (cbarD l v ω) (fun x i => cbarD l v ω x i * amp sg Fω Y x) +
            3 * ((1 + 1 / δ) * (4 / (s₀ : ℝ) ^ 2) *
              ∑ x, HubbardTexture.sq2 (if x ∈ Ω then 0 else fun i => cbarD l v ω x i * (-amp sg Fω Y x))) := by
        have hadd : (fun x => (fun i => cbarD l v ω x i * amp sg Fω Y x) +
            (if x ∈ Ω then 0 else fun i => cbarD l v ω x i * (-amp sg Fω Y x))) = G Y := by
          funext x i; dsimp [G]; by_cases hx : x ∈ Ω <;> simp [hx]
        rw [← hadd]
        unfold HubbardTexture.torQbar
        refine (Finset.sum_le_sum fun a _ =>
          HubbardTexture.avg_add_le n₀ s₀ hn₀ hs₀ (cbarD l v ω) _ _ (cbarD_ip l v ω) a hδ).trans (le_of_eq ?_)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; push_cast; ring
      have h3 : ∑ x, HubbardTexture.sq2 (if x ∈ Ω then 0 else fun i => cbarD l v ω x i * (-amp sg Fω Y x)) =
          ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ Ω)]
        have e1 : ∑ x ∈ Finset.univ.filter (fun x => x ∈ Ω),
            HubbardTexture.sq2 (if x ∈ Ω then 0 else fun i => cbarD l v ω x i * (-amp sg Fω Y x)) = 0 :=
          Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2, HubbardTexture.sq2]
        rw [e1, zero_add]
        refine Finset.sum_congr (by ext x; simp) fun x hx => ?_
        have hx' : x ∉ Ω := by simpa using hx
        rw [if_neg hx']
        simp only [HubbardTexture.sq2, norm_mul, mul_pow, norm_neg, ← Finset.sum_mul, cbarD_norm_sq, one_mul]
      rw [h3] at h1; refine h1.trans (le_of_eq ?_); ring
    have hflip : ∀ Y x, HubbardTexture.Flipped l v ω x → amp sg Fω Y x = 0 := fun Y x hx => by
      rw [hamp Y x]
      unfold HubbardDoping.Body.amplAt ampl
      have hbad : ¬ (ω (cellIdx l v x)).2 ⊆ cellSites (cellIdx l v) (insert x Y) (cellIdx l v x) :=
        fun hsub => (Finset.mem_filter.mp (hsub hx)).2.2 (Finset.mem_insert_self _ _)
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hvec : cellVec (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x)) (ω (cellIdx l v x)) σ = 0 := by
        simp [cellVec, hbad]
      have hprod : (∏ i, cellVec (cellSites (cellIdx l v) (insert x Y) i) (ω i) σ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (cellIdx l v x)) hvec
      simp [hprod]
    have hone_Y : ∀ Y,
        HubbardTexture.torQbar n₀ s₀ (cbarD l v ω) (fun x i => cbarD l v ω x i * amp sg Fω Y x) ≤
        (1 + K * δ) * HubbardTexture.bracket b κ δ w β₁ l v Y ω (amp sg Fω Y) +
          K * δ * ε ^ 2 * ∑ x, ‖amp sg Fω Y x‖ ^ 2 := fun Y =>
      (hone ε w β₁ s₀ l L v Y ω (amp sg Fω Y) hε hε₁' hs₀ hsA hL2 hC₂l hC₂lL hw0 (by linarith)
        hwl hC₂εl hC₂εβ (hflip Y)).2
    have hS0 : 0 ≤ labelWeight l v f ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum_ex : labelWeight l v f ω * ∑ α : Fin nW,
          excessX .d3 n₀ s₀ μ (winOmega Ω (c α) (m α))
            (fun u => cbarD l v ω (torChD (c α) u))
            (normGamma .d3 L l v sg f Ω (c α) (m α) (z α) ω) =
        ∑ α : Fin nW, formQ .d3 (thetaVal .d3) n₀ s₀ (winOmega Ω (c α) (m α))
            (fun u => cbarD l v ω (torChD (c α) u))
            (rawGamma .d3 L l v sg f Ω (c α) (m α) (z α) ω) -
          μ * (∑ Y, ∑ x ∈ Ω, ‖amp sg Fω Y x‖ ^ 2) +
          labelWeight l v f ω * (∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) *
            ∫ p : TorMom 3, negPartE .d3 n₀ s₀ μ p := by
      have hα : ∀ α : Fin nW, labelWeight l v f ω *
          excessX .d3 n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
            (normGamma .d3 L l v sg f Ω (c α) (m α) (z α) ω) =
          formQ .d3 (thetaVal .d3) n₀ s₀ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
            (rawGamma .d3 L l v sg f Ω (c α) (m α) (z α) ω) -
          μ * (rawGamma .d3 L l v sg f Ω (c α) (m α) (z α) ω).trace.re +
          labelWeight l v f ω * ((winOmega Ω (c α) (m α)).card : ℝ) *
            ∫ p : TorMom 3, negPartE .d3 n₀ s₀ μ p := fun α =>
        scaled_excessX_eq_raw .d3 L n₀ s₀ l μ v sg f Ω (c α) (m α) (z α) ω
      rw [Finset.mul_sum, Finset.sum_congr rfl fun α _ => hα α,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, htr_sum,
        ← Finset.sum_mul, ← Finset.mul_sum]
    have hneg_nn : 0 ≤ ∫ p : TorMom 3, negPartE .d3 n₀ s₀ μ p :=
      integral_nonneg fun p => le_max_left _ _
    have hvol_bd : labelWeight l v f ω * (∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) *
          (∫ p : TorMom 3, negPartE .d3 n₀ s₀ μ p) ≤
        (1 + ζ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) * labelWeight l v f ω := by
      have h1 : (1 + δ / 2) * (1 + δ) ≤ 1 + ζ := by
        have h2 : (2 : ℝ) ≤ Ktot := by dsimp [Ktot]; nlinarith only [hK, hCbr1]
        nlinarith only [hδζ, h2, hδ, hδ1]
      calc labelWeight l v f ω * (∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) *
              (∫ p : TorMom 3, negPartE .d3 n₀ s₀ μ p)
          ≤ labelWeight l v f ω * ((1 + δ / 2) * (Ω.card : ℝ)) *
              ((1 + δ) * (fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcard_sum hS0) hnegE_bd hneg_nn
              (mul_nonneg hS0 (mul_nonneg (by linarith only [hδ]) (Nat.cast_nonneg _)))
        _ = ((1 + δ / 2) * (1 + δ)) * (fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) * labelWeight l v f ω) := by ring
        _ ≤ (1 + ζ) * (fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) * labelWeight l v f ω) := by
            refine mul_le_mul_of_nonneg_right h1 ?_
            exact mul_nonneg (mul_nonneg (mul_nonneg (by simp only [fermiL1, unitBallVol, Dim.toReal]; positivity)
              (Real.rpow_nonneg hμ0.le _)) (Nat.cast_nonneg _)) hS0
        _ = _ := by ring
    have hcut_sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset (Site 3 L)))) fun Y _ => hcut Y
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hcut_sum
    have hone_sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset (Site 3 L)))) fun Y _ => hone_Y Y
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hone_sum
    have hbr_eq : ∑ Y : Finset (Site 3 L), HubbardTexture.bracket b κ δ w β₁ l v Y ω (amp sg Fω Y) =
        HubbardTexture.labelBracket b l v δ κ w β₁ sg f ω := by
      unfold HubbardTexture.labelBracket; refine Finset.sum_congr rfl fun Y _ => ?_
      have : amp sg Fω Y = HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω := funext (hamp Y)
      rw [this]; rfl
    rw [hbr_eq] at hone_sum
    have hQ_all : ∑ α : Fin nW, formQ .d3 (thetaVal .d3) n₀ s₀ (winOmega Ω (c α) (m α))
          (fun u => cbarD l v ω (torChD (c α) u))
          (rawGamma .d3 L l v sg f Ω (c α) (m α) (z α) ω) ≤
        (1 + δ) * ((1 + K * δ) * HubbardTexture.labelBracket b l v δ κ w β₁ sg f ω +
            K * δ * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg Fω Y x‖ ^ 2)) +
          12 * (1 + 1 / δ) * (1 / (s₀ : ℝ) ^ 2) * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2) +
          (3 * δ / 4) * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg Fω Y x‖ ^ 2) := by
      have h1 := (Finset.sum_le_sum fun α _ => hwin_Q α).trans hims
      have h2 := mul_le_mul_of_nonneg_left hone_sum (by linarith only [hδ] : (0 : ℝ) ≤ 1 + δ)
      linarith only [h1, h2, hcut_sum]
    have hsplit : ∑ Y, ∑ x, ‖amp sg Fω Y x‖ ^ 2 =
        (∑ Y, ∑ x ∈ Ω, ‖amp sg Fω Y x‖ ^ 2) + ∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun Y _ => (Finset.sum_add_sum_compl Ω _).symm
    have hTc_nn : 0 ≤ ∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hDT : 12 * (1 + 1 / δ) * (1 / (s₀ : ℝ) ^ 2) + μ ≤ Q₀ * ε ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsA (by positivity : (0 : ℝ) ≤ 12 * (1 + 1 / δ))
      dsimp [Q₀]; linarith only [h1, hμM]
    have hTc_le := mul_le_mul_of_nonneg_right hDT hTc_nn
    have hQ_all' : ∑ α : Fin nW, formQ .d3 (thetaVal .d3) n₀ s₀ (winOmega Ω (c α) (m α))
          (fun u => cbarD l v ω (torChD (c α) u))
          (rawGamma .d3 L l v sg f Ω (c α) (m α) (z α) ω) ≤
        ((1 + δ) * (1 + K * δ)) * HubbardTexture.labelBracket b l v δ κ w β₁ sg f ω +
          ((1 + δ) * (K * δ) + 3 * δ / 4) * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg Fω Y x‖ ^ 2) +
          12 * (1 + 1 / δ) * (1 / (s₀ : ℝ) ^ 2) * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2) :=
      hQ_all.trans (le_of_eq (by ring))
    have hM_eq : (∑ Y : Finset (Site 3 L), ∑ x, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) =
        ∑ Y : Finset (Site 3 L), ∑ x, ‖amp sg Fω Y x‖ ^ 2 :=
      Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun x _ => by rw [hamp]
    have hMc_eq : (∑ Y : Finset (Site 3 L), ∑ x ∈ Ωᶜ, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) =
        ∑ Y : Finset (Site 3 L), ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2 :=
      Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun x _ => by rw [hamp]
    have hsplit_μ : μ * (∑ Y, ∑ x, ‖amp sg Fω Y x‖ ^ 2) =
        μ * (∑ Y, ∑ x ∈ Ω, ‖amp sg Fω Y x‖ ^ 2) + μ * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2) := by
      rw [hsplit, mul_add]
    have hTc_le' : 12 * (1 + 1 / δ) * (1 / (s₀ : ℝ) ^ 2) * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2) +
        μ * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2) ≤ Q₀ * ε ^ 2 * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2) := by
      have hring : (12 * (1 + 1 / δ) * (1 / (s₀ : ℝ) ^ 2) + μ) * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2) =
          12 * (1 + 1 / δ) * (1 / (s₀ : ℝ) ^ 2) * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2) +
            μ * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg Fω Y x‖ ^ 2) := by ring
      linarith only [hTc_le, hring]
    rw [hM_eq, hMc_eq, hsum_ex]
    linarith only [hQ_all', hvol_bd, hsplit_μ, hTc_le']
  -- Integrate `hpoint` over `ω` against `allMeasure (Site 3 L) (Site 3 L)`
  let μall := allMeasure (Site 3 L) (Site 3 L)
  have hint_ex : Integrable (fun ω => labelWeight l v f ω *
      ∑ α : Fin nW, excessX .d3 n₀ s₀ μ (winOmega Ω (c α) (m α))
        (fun u => cbarD l v ω (torChD (c α) u))
        (normGamma .d3 L l v sg f Ω (c α) (m α) (z α) ω)) μall := by
    simp_rw [Finset.mul_sum]
    exact integrable_finset_sum _ fun α _ =>
      integrable_scaled_excessX .d3 L n₀ s₀ l μ v sg f hf Ω (c α) (m α) (z α)
  have hdummy_amp : ∀ Y x, Dummy (insert x Y) (amp sg f Y x) := fun Y x σ hσ => by
    unfold amp; split_ifs with hx
    · rfl
    · simp only [Pi.smul_apply, hf (insert x Y) σ hσ, smul_zero]
  have hint_mass : Integrable (fun ω => ∑ Y : Finset (Site 3 L), ∑ x,
      ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) μall ∧
      (∫ ω, ∑ Y : Finset (Site 3 L), ∑ x, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2 ∂μall) =
      holeSum sg f := by
    have hi : ∀ Y x, Integrable (fun ω => ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) μall ∧
        (∫ ω, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2 ∂μall) = sqn (amp sg f Y x) := fun Y x =>
      HubbardDoping.Body.integral_ampl (cellIdx l v) (insert x Y) (amp sg f Y x) (hdummy_amp Y x)
    refine ⟨integrable_finset_sum _ fun Y _ => integrable_finset_sum _ fun x _ => (hi Y x).1, ?_⟩
    rw [integral_finset_sum _ (fun Y _ => integrable_finset_sum _ fun x _ => (hi Y x).1)]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [integral_finset_sum _ (fun x _ => (hi Y x).1)]
    exact Finset.sum_congr rfl fun x _ => (hi Y x).2
  have hint_tail : Integrable (fun ω => ∑ Y : Finset (Site 3 L), ∑ x ∈ Ωᶜ,
      ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) μall ∧
      (∫ ω, ∑ Y : Finset (Site 3 L), ∑ x ∈ Ωᶜ, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2 ∂μall) =
      ∑ Y : Finset (Site 3 L), ∑ x ∈ Ωᶜ, sqn (amp sg f Y x) := by
    have hi : ∀ Y x, Integrable (fun ω => ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) μall ∧
        (∫ ω, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2 ∂μall) = sqn (amp sg f Y x) := fun Y x =>
      HubbardDoping.Body.integral_ampl (cellIdx l v) (insert x Y) (amp sg f Y x) (hdummy_amp Y x)
    refine ⟨integrable_finset_sum _ fun Y _ => integrable_finset_sum _ fun x _ => (hi Y x).1, ?_⟩
    rw [integral_finset_sum _ (fun Y _ => integrable_finset_sum _ fun x _ => (hi Y x).1)]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [integral_finset_sum _ (fun x _ => (hi Y x).1)]
    exact Finset.sum_congr rfl fun x _ => (hi Y x).2
  have hint_norm : Integrable (fun ω => labelWeight l v f ω) μall ∧
      (∫ ω, labelWeight l v f ω ∂μall) = ∑ X : Finset (Site 3 L), sqn (f X) := by
    have hi : ∀ X, Integrable (fun ω => ‖ampl (cellIdx l v) X ω (f X)‖ ^ 2) μall ∧
        (∫ ω, ‖ampl (cellIdx l v) X ω (f X)‖ ^ 2 ∂μall) = sqn (f X) := fun X =>
      HubbardDoping.Body.integral_ampl (cellIdx l v) X (f X) (hf X)
    refine ⟨integrable_finset_sum _ fun X _ => (hi X).1, ?_⟩
    unfold labelWeight
    rw [integral_finset_sum _ (fun X _ => (hi X).1)]
    exact Finset.sum_congr rfl fun X _ => (hi X).2
  have hint_lhs1 : Integrable (fun ω =>
      μ * (∑ Y : Finset (Site 3 L), ∑ x, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) -
      (1 + ζ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) * labelWeight l v f ω) μall :=
    (hint_mass.1.const_mul _).sub (hint_norm.1.const_mul _)
  have hint_lhs2 : Integrable (fun ω =>
      (μ * (∑ Y : Finset (Site 3 L), ∑ x, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) -
      (1 + ζ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) * labelWeight l v f ω) -
      ((1 + δ) * (K * δ) + 3 * δ / 4) * ε ^ 2 *
        (∑ Y : Finset (Site 3 L), ∑ x, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2)) μall :=
    hint_lhs1.sub (hint_mass.1.const_mul _)
  have hint_lhs : Integrable (fun ω =>
      μ * (∑ Y : Finset (Site 3 L), ∑ x, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) -
      (1 + ζ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) * labelWeight l v f ω -
      ((1 + δ) * (K * δ) + 3 * δ / 4) * ε ^ 2 *
        (∑ Y : Finset (Site 3 L), ∑ x, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) +
      labelWeight l v f ω * ∑ α : Fin nW,
        excessX .d3 n₀ s₀ μ (winOmega Ω (c α) (m α))
          (fun u => cbarD l v ω (torChD (c α) u))
          (normGamma .d3 L l v sg f Ω (c α) (m α) (z α) ω)) μall :=
    hint_lhs2.add hint_ex
  have hint_rhs : Integrable (fun ω =>
      ((1 + δ) * (1 + K * δ)) * HubbardTexture.labelBracket b l v δ κ w β₁ sg f ω +
      Q₀ * ε ^ 2 * ∑ Y : Finset (Site 3 L), ∑ x ∈ Ωᶜ, ‖HubbardDoping.Body.amplAt l v Y (amp sg f Y) ω x‖ ^ 2) μall :=
    (hIB.const_mul _).add (hint_tail.1.const_mul _)
  have hint_mono := integral_mono hint_lhs hint_rhs hpoint
  rw [integral_add hint_lhs2 hint_ex, integral_sub hint_lhs1 (hint_mass.1.const_mul _),
    integral_sub (hint_mass.1.const_mul _) (hint_norm.1.const_mul _),
    integral_add (hIB.const_mul _) (hint_tail.1.const_mul _)] at hint_mono
  simp only [integral_const_mul] at hint_mono
  rw [hint_mass.2, hint_norm.2, hint_tail.2] at hint_mono
  have hRHS1 := mul_le_mul_of_nonneg_left hEB (by positivity : (0 : ℝ) ≤ (1 + δ) * (1 + K * δ))
  have hδK1 : K * δ ≤ 1 := by
    have h1 : δ ≤ 1 / (10 * Ktot) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : K ≤ Ktot := by dsimp [Ktot]; nlinarith only [hK, hCbr1]
    have h3 : (10 * Ktot) * δ ≤ 1 := (le_div_iff₀' (by linarith only [hKtot])).mp h1
    nlinarith only [h2, h3, hδ, hKtot]
  have hδCbr1 : Cbr * δ ≤ 1 := by
    have h1 : δ ≤ 1 / (10 * Ktot) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : Cbr ≤ Ktot := by dsimp [Ktot]; nlinarith only [hK, hCbr1]
    have h3 : (10 * Ktot) * δ ≤ 1 := (le_div_iff₀' (by linarith only [hKtot])).mp h1
    nlinarith only [h2, h3, hδ, hKtot]
  have hδ2 : δ * δ ≤ δ := mul_le_of_le_one_left hδ.le hδ1
  have hKtot_exp : Ktot * δ = 40 * (K * Cbr * δ) + 40 * (K * δ) + 40 * (Cbr * δ) + 40 * δ := by
    dsimp [Ktot]; ring
  have hcoeff_K : (1 + δ) * (1 + K * δ) * (1 + Cbr * δ) ≤ 1 + ζ := by
    have h1 : (1 + δ) * (1 + K * δ) * (1 + Cbr * δ) ≤ 1 + Ktot * δ := by
      have h2 : (K * δ) * (Cbr * δ) ≤ K * Cbr * δ := by
        calc (K * δ) * (Cbr * δ) = (K * Cbr) * (δ * δ) := by ring
          _ ≤ (K * Cbr) * δ := mul_le_mul_of_nonneg_left hδ2 (by positivity)
      have h3 : δ * (K * δ) ≤ K * δ := by
        calc δ * (K * δ) = K * (δ * δ) := by ring
          _ ≤ K * δ := mul_le_mul_of_nonneg_left hδ2 (by positivity)
      have h4 : δ * (Cbr * δ) ≤ Cbr * δ := by
        calc δ * (Cbr * δ) = Cbr * (δ * δ) := by ring
          _ ≤ Cbr * δ := mul_le_mul_of_nonneg_left hδ2 (by positivity)
      have h5 : δ * (K * δ) * (Cbr * δ) ≤ K * Cbr * δ := by
        calc δ * (K * δ) * (Cbr * δ) = δ * ((K * δ) * (Cbr * δ)) := by ring
          _ ≤ 1 * (K * Cbr * δ) := mul_le_mul hδ1 h2 (by positivity) zero_le_one
          _ = K * Cbr * δ := one_mul _
      have hexp : (1 + δ) * (1 + K * δ) * (1 + Cbr * δ) =
          1 + δ + K * δ + Cbr * δ +
          δ * (K * δ) + δ * (Cbr * δ) + (K * δ) * (Cbr * δ) + δ * (K * δ) * (Cbr * δ) := by ring
      have hKCbr : 0 ≤ K * Cbr * δ := by positivity
      have hKδ : 0 ≤ K * δ := by positivity
      have hCbrδ : 0 ≤ Cbr * δ := by positivity
      rw [hexp, hKtot_exp]; linarith only [h2, h3, h4, h5, hKCbr, hKδ, hCbrδ, hδ]
    linarith only [h1, hδζ]
  have hcoeff_H : ((1 + δ) * (K * δ) + 3 * δ / 4) + (1 + δ) * (1 + K * δ) * (Cbr * δ) ≤ ζ := by
    have h1 : ((1 + δ) * (K * δ) + 3 * δ / 4) + (1 + δ) * (1 + K * δ) * (Cbr * δ) ≤ Ktot * δ := by
      have h2 : (1 + δ) * (1 + K * δ) ≤ 4 := by nlinarith only [hδ, hδ1, hδK1]
      have h2' : (1 + δ) * (1 + K * δ) * (Cbr * δ) ≤ 4 * (Cbr * δ) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have h3 : (1 + δ) * (K * δ) ≤ 2 * (K * δ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hδ1]) (by positivity)
      have hKCbr : 0 ≤ K * Cbr * δ := by positivity
      have hKδ : 0 ≤ K * δ := by positivity
      have hCbrδ : 0 ≤ Cbr * δ := by positivity
      rw [hKtot_exp]; linarith only [h2', h3, hKCbr, hKδ, hCbrδ, hδ]
    linarith only [h1, hδζ]
  have hfinal : μ * holeSum sg f - (1 + ζ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) *
        (∑ X, sqn (f X)) - ζ * ε ^ 2 * holeSum sg f +
      (∫ ω, labelWeight l v f ω * ∑ α : Fin nW,
        excessX .d3 n₀ s₀ μ (winOmega Ω (c α) (m α))
          (fun u => cbarD l v ω (torChD (c α) u))
          (normGamma .d3 L l v sg f Ω (c α) (m α) (z α) ω) ∂μall) ≤
      (1 + ζ) * kinSum sg f + Q₀ * ε ^ 2 * ∑ Y : Finset (Site 3 L), ∑ x ∈ Ωᶜ, sqn (amp sg f Y x) := by
    have hK_le := mul_le_mul_of_nonneg_right hcoeff_K hkin_nn
    have hH_le := mul_le_mul_of_nonneg_right hcoeff_H (mul_nonneg (sq_nonneg ε) hhole_nn)
    linarith only [hint_mono, hRHS1, hK_le, hH_le]
  have hδ_le : δ ≤ ζ := by nlinarith only [hδζ, hKtot, hδ]
  have hδ4_le : δ / 4 ≤ ζ := by linarith only [hδ_le, hδ]
  have hδ2_le : 1 + 2 * (δ / 4) ≤ 1 + ζ := by linarith only [hδ_le, hδ]
  refine ⟨s₀, l, v, nW, M, c, m, z, hs₀, hs1, hs2, hl1, h10l, hlε, hML, hm, hsupp, hsq,
    fun x a => (hdiff x a).trans (mul_le_mul_of_nonneg_right hδ4_le (sq_nonneg ε)),
    hQcov.trans (mul_le_mul_of_nonneg_right hδ2_le (Nat.cast_nonneg _)),
    hΩcov.trans (mul_le_mul_of_nonneg_right hδ2_le (Nat.cast_nonneg _)),
    hint_ex, hfinal⟩

/-- **Unified Coupled Retained-Excess Bound (`d = 2` or `d = 3`).** -/
private lemma coupled_retained_excess (d : Dim) (ζ c_min c_max : ℝ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hcmin : 0 < c_min) (hcmax : c_min ≤ c_max)
    (η_bound : ℕ → ℝ) (hηb : ∀ k, 0 < η_bound k)
    (μ_bound : ℕ → ℝ → ℝ) (hμb : ∀ k r, 0 < r → 0 < μ_bound k r) :
    ∃ (n₀ : ℕ) (η_scale ε₀ C₁ Q₀ : ℝ),
      1 ≤ n₀ ∧ 0 < η_scale ∧ η_scale ≤ η_bound n₀ ∧
      0 < ε₀ ∧ c_max * ε₀ ^ 2 ≤ μ_bound n₀ η_scale ∧
      0 < C₁ ∧ 0 < Q₀ ∧
      ∀ (ε μ : ℝ) (L : ℕ) [NeZero L] (Ω : Finset (Site d.toNat L))
        (sg : Site d.toNat L → Site d.toNat L → ℝ) (f : Finset (Site d.toNat L) → Cfg (Site d.toNat L) → ℂ),
        0 < ε → ε ≤ ε₀ → C₁ / ε ≤ (L : ℝ) →
        c_min * ε ^ 2 ≤ μ → μ ≤ c_max * ε ^ 2 →
        IsSignRule sg → (∀ X, Dummy X (f X)) →
        ∃ (s₀ l : ℕ) (v : Site d.toNat L)
          (nW M : ℕ) (c : Fin nW → Site d.toNat L) (m : Fin nW → Fin d.toNat → ℕ)
          (z : Fin nW → Site d.toNat L → ℝ),
          1 ≤ s₀ ∧ η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ∧
          Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η_scale ∧
          1 ≤ l ∧ 10 * l ≤ L ∧ (l : ℝ) * ε ≤ ζ ∧
          2 * M + 2 ≤ L ∧ (∀ α j, m α j ≤ M) ∧
          (∀ α x, z α x ≠ 0 →
            ∃ u : Fin d.toNat → ℕ, (∀ j, 1 ≤ u j ∧ u j + 1 < m α j) ∧ x = torPt (c α) u) ∧
          (∀ x, ∑ α, z α x ^ 2 = 1) ∧
          (∀ x a, ∑ α, (z α (x + Pi.single a 1) - z α x) ^ 2 ≤ ζ * ε ^ 2) ∧
          (∑ α, ((boxPts (m α)).card : ℝ)) ≤ (1 + ζ) * (torusSites d L : ℝ) ∧
          (∑ α, (((boxPts (m α)).filter fun u => torPt (c α) u ∈ Ω).card : ℝ)) ≤
            (1 + ζ) * (Ω.card : ℝ) ∧
          Integrable (fun ω => labelWeight l v f ω *
            ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
              (fun u => cbarD l v ω (torChD (c α) u))
              (normGamma d L l v sg f Ω (c α) (m α) (z α) ω))
            (allMeasure (Site d.toNat L) (Site d.toNat L)) ∧
          μ * holeSum sg f - (1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω.card : ℝ) *
              (∑ X, sqn (f X)) - ζ * ε ^ 2 * holeSum sg f +
            (∫ ω, labelWeight l v f ω *
              ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
                (fun u => cbarD l v ω (torChD (c α) u))
                (normGamma d L l v sg f Ω (c α) (m α) (z α) ω)
              ∂allMeasure (Site d.toNat L) (Site d.toNat L)) ≤
          (1 + ζ) * kinSum sg f +
            Q₀ * ε ^ 2 * ∑ Y : Finset (Site d.toNat L), ∑ x ∈ Ωᶜ, sqn (amp sg f Y x) := by
  cases d with
  | d2 => exact coupled_retained_excess_2D ζ c_min c_max hζ hζ1 hcmin hcmax η_bound hηb μ_bound hμb
  | d3 => exact coupled_retained_excess_3D ζ c_min c_max hζ hζ1 hcmin hcmax η_bound hηb μ_bound hμb

end CoupledExcess

/-! ## Module 5A: Pure-`TJConf` Local-Gauge Bridge for Box Spins & Hole Process Laws -/

section TJBridge

open HubbardCoexistence.Phys HubbardCoexistence.Phys.LocalGauge
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
open HubbardDoping.Spin
open scoped Matrix

/-- Pure-`TJConf` squared total spin `∑_X ∑_a ⟨holeVec φ X, (S^a_{W\X})^2 holeVec φ X⟩`. -/
private def tjBoxSpinSq {V : Type} [Fintype V] [DecidableEq V]
    (W : Finset V) (φ : TJConf V → ℂ) : ℝ :=
  ∑ X : Finset V, ∑ a : Fin 3,
    HubbardDoping.Spin.quad (spinA (W \ X) a * spinA (W \ X) a) (holeVec φ X)

/-- Pure-`TJConf` event-`A` squared total spin (restricted to configurations with a hole in `W`). -/
private def tjEventASpinSq {V : Type} [Fintype V] [DecidableEq V]
    (W : Finset V) (φ : TJConf V → ℂ) : ℝ :=
  tjBoxSpinSq W (fun η => if (holes η ∩ W).Nonempty then φ η else 0)

/-- Pure-`TJConf` event-`A` probability (`W` contains at least one hole). -/
private def tjEventAProb {V : Type} [Fintype V] [DecidableEq V]
    (W : Finset V) (φ : TJConf V → ℂ) : ℝ :=
  ∑ η : TJConf V, if (holes η ∩ W).Nonempty then ‖φ η‖ ^ 2 else 0

private lemma holeVec_mul_ind {V : Type} [Fintype V] [DecidableEq V]
    (c : Finset V → ℝ) (φ : TJConf V → ℂ) (X : Finset V) :
    holeVec (fun η => (c (holes η) : ℂ) * φ η) X = (c X : ℂ) • holeVec φ X := by
  funext σ
  simp only [holeVec_eq, Pi.smul_apply, smul_eq_mul, holes_mkConf]
  split_ifs <;> simp

private lemma spinOp_mem_projectedSpace {V : Type} [Fintype V] [DecidableEq V]
    (a : Fin 3) (x : V) {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ projectedSpace V) :
    spinOp a x ψ ∈ projectedSpace V := by
  intro S hS
  have hca : ∀ (s t : Fin 2), ¬NoDouble S →
      (create (x, s) * annihilate (x, t)) ψ S =
        if s = t ∧ (x, 0) ∈ S ∧ (x, 1) ∈ S then ψ S else 0 := by
    intro s t hnd
    have hcases : ((x, (0 : Fin 2)) ∈ S ∧ (x, (1 : Fin 2)) ∈ S) ∨
        ∃ y : V, y ≠ x ∧ (y, (0 : Fin 2)) ∈ S ∧ (y, (1 : Fin 2)) ∈ S := by
      unfold NoDouble at hnd; push Not at hnd
      obtain ⟨y, hy⟩ := hnd
      by_cases hyx : y = x
      · subst hyx; exact Or.inl hy
      · exact Or.inr ⟨y, hyx, hy⟩
    by_cases hst : s = t
    · subst hst
      rw [create_annihilate_self_apply]
      rcases hcases with ⟨h0, h1⟩ | ⟨y, hyx, hy0, hy1⟩
      · have hs : (x, s) ∈ S := by fin_cases s <;> assumption
        simp [hs, h0, h1]
      · by_cases h01 : (x, (0 : Fin 2)) ∈ S ∧ (x, (1 : Fin 2)) ∈ S
        · have hs : (x, s) ∈ S := by fin_cases s <;> [exact h01.1; exact h01.2]
          simp [hs, h01.1, h01.2]
        · have hψS : ψ S = 0 := hψ S hnd
          simp [h01, hψS]
    · have hne : ((x, s) : V × Fin 2) ≠ (x, t) := fun h => hst (Prod.ext_iff.mp h).2
      rw [create_annihilate_apply hne]
      simp only [hst, false_and, ↓reduceIte]
      rcases hcases with ⟨h0, h1⟩ | ⟨y, hyx, hy0, hy1⟩
      · have ht : (x, t) ∈ S := by fin_cases t <;> assumption
        simp [ht]
      · split_ifs with h1
        · have hnd' : ¬NoDouble (hopTo (x, t) (x, s) S) := by
            unfold NoDouble; push Not
            refine ⟨y, ?_, ?_⟩ <;> simp [hopTo, hy0, hy1, hyx]
          rw [hψ _ hnd', mul_zero]
        · rfl
  unfold spinOp
  simp only [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, end_sum_apply, hca _ _ hS]
  by_cases h01 : (x, (0 : Fin 2)) ∈ S ∧ (x, (1 : Fin 2)) ∈ S
  · fin_cases a <;> simp [pauli, h01, Fin.sum_univ_two] <;> ring
  · simp [h01]

private lemma boxSpinComp_mem_projectedSpace {V : Type} [Fintype V] [DecidableEq V]
    (W : Finset V) (a : Fin 3) {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ projectedSpace V) :
    boxSpinComp W a ψ ∈ projectedSpace V := by
  unfold boxSpinComp
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun x _ => spinOp_mem_projectedSpace a x hψ

private lemma hasHoleOp_mem_projectedSpace {V : Type} [Fintype V] [DecidableEq V]
    (W : Finset V) {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ projectedSpace V) :
    hasHoleOp W ψ ∈ projectedSpace V := by
  intro S hS
  change (if ∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then ψ S else 0) = 0
  rw [hψ S hS]; split_ifs <;> rfl

private lemma gauged_create_annihilate_eq_spinUnit {V : Type} [Fintype V] [DecidableEq V]
    (g : TJConf V → ℝ) (x : V) (s t : Fin 2) (ψ : Fock (V × Fin 2)) (η : TJConf V) :
    gauged g ((create (x, s) * annihilate (x, t)) ψ) η = gauged g (spinUnit x s t ψ) η := by
  unfold gauged; congr 1
  rw [spinUnit_apply]
  by_cases hst : s = t
  · subst hst
    rw [create_annihilate_self_apply, hopAmp_self]
    by_cases hs : (x, s) ∈ emb η
    · have h1s : (x, 1 - s) ∉ emb η := by
        rw [mem_emb] at hs ⊢; rw [hs, Option.some.injEq]
        fin_cases s <;> decide
      rw [ite_eq_left hs, ite_eq_left ⟨hs, h1s⟩, hopTo_self hs, Complex.ofReal_one, one_mul]
    · simp [hs]
  · have hne : ((x, s) : V × Fin 2) ≠ (x, t) := fun h => hst (Prod.ext_iff.mp h).2
    have ht : t = 1 - s := by fin_cases s <;> fin_cases t <;> first | rfl | exact absurd rfl hst
    subst ht
    rw [create_annihilate_apply hne]

private lemma gauged_spinOp {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : TJConf V → ℝ} (hg : IsLocalGauge G g)
    (a : Fin 3) (x : V) (ψ : Fock (V × Fin 2)) (η : TJConf V) :
    gauged g (spinOp a x ψ) η =
      if η x = none then 0 else
        ∑ τ : Fin 2, ((1 / 2 : ℂ) * sigma a ((η x).getD 0) τ) *
          gauged g ψ (Function.update η x (some τ)) := by
  have hlin : gauged g (spinOp a x ψ) η =
      (1 / 2 : ℂ) * ∑ s : Fin 2, ∑ t : Fin 2,
        sigma a s t * gauged g ((create (x, s) * annihilate (x, t)) ψ) η := by
    unfold gauged spinOp
    simp only [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, end_sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    have hp : pauli a = sigma a := rfl
    rw [hp]; ring
  rw [hlin]
  simp_rw [gauged_create_annihilate_eq_spinUnit, gauged_spinUnit hg]
  cases hη : η x with
  | none =>
    simp
  | some s₀ =>
    simp only [reduceCtorEq, ↓reduceIte, Option.getD_some, Finset.mul_sum]
    rw [Finset.sum_eq_single s₀]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun t _ => by ring
    · intro s _ hs; simp [hs.symm]
    · intro h; exact absurd (Finset.mem_univ s₀) h

private lemma holeVec_gauged_boxSpinComp {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : TJConf V → ℝ} (hg : IsLocalGauge G g)
    (W : Finset V) (a : Fin 3) (ψ : Fock (V × Fin 2)) (X : Finset V) :
    holeVec (gauged g (boxSpinComp W a ψ)) X =
      spinA (W \ X) a *ᵥ holeVec (gauged g ψ) X := by
  funext σ
  have hsite : ∀ x ∈ W \ X, (siteOp x ((1 / 2 : ℂ) • sigma a) *ᵥ holeVec (gauged g ψ) X) σ =
      if ∀ z ∈ X, σ z = 0 then
        ∑ t : Fin 2, ((1 / 2 : ℂ) * sigma a (σ x) t) *
          gauged g ψ (Function.update (mkConf X σ) x (some t)) else 0 := fun x hx => by
    have hxX : x ∉ X := (Finset.mem_sdiff.mp hx).2
    simp only [Matrix.mulVec, dotProduct, siteOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hsplit : ∑ τ : Cfg V, (if ∀ y, y ≠ x → σ y = τ y then (1 / 2 : ℂ) * sigma a (σ x) (τ x) else 0) *
          holeVec (gauged g ψ) X τ =
        ∑ t : Fin 2, ((1 / 2 : ℂ) * sigma a (σ x) t) *
          holeVec (gauged g ψ) X (Function.update σ x t) := by
      have hsub : Finset.univ.filter (fun τ : Cfg V => ∀ y, y ≠ x → σ y = τ y) =
          Finset.univ.image (fun t : Fin 2 => Function.update σ x t) := by
        ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h; refine ⟨τ x, ?_⟩; funext y
          by_cases hyx : y = x
          · subst hyx; simp
          · rw [Function.update_of_ne hyx, h y hyx]
        · rintro ⟨t, rfl⟩ y hyx; rw [Function.update_of_ne hyx]
      have hpush : ∀ τ : Cfg V,
          (if ∀ y, y ≠ x → σ y = τ y then (1 / 2 : ℂ) * sigma a (σ x) (τ x) else 0) *
            holeVec (gauged g ψ) X τ =
          if ∀ y, y ≠ x → σ y = τ y then
            (1 / 2 : ℂ) * sigma a (σ x) (τ x) * holeVec (gauged g ψ) X τ else 0 := fun τ => by
        split_ifs <;> simp
      simp_rw [hpush]
      rw [← Finset.sum_filter, hsub, Finset.sum_image]
      · refine Finset.sum_congr rfl fun t _ => by simp
      · intro t₁ _ t₂ _ heq
        have := congrFun heq x; simpa using this
    rw [hsplit]
    by_cases hσ : ∀ z ∈ X, σ z = 0
    · rw [ite_eq_left hσ]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hσ' : ∀ z ∈ X, Function.update σ x t z = 0 := fun z hz => by
        rw [Function.update_of_ne (fun hzx : z = x => hxX (hzx ▸ hz))]; exact hσ z hz
      rw [holeVec_eq, ite_eq_left hσ']
      congr 2; funext z
      by_cases hzx : z = x
      · subst hzx; simp [mkConf, hxX]
      · simp [mkConf, Function.update_of_ne hzx]
    · rw [ite_eq_right hσ]
      refine Finset.sum_eq_zero fun t _ => ?_
      have hσ' : ¬∀ z ∈ X, Function.update σ x t z = 0 := fun h => hσ fun z hz => by
        have := h z hz; rwa [Function.update_of_ne (fun hzx : z = x => hxX (hzx ▸ hz))] at this
      rw [holeVec_eq, ite_eq_right hσ', mul_zero]
  unfold spinA
  rw [Matrix.sum_mulVec, Finset.sum_apply, Finset.sum_congr rfl fun x hx => hsite x hx]
  rw [holeVec_eq]
  by_cases hσ : ∀ z ∈ X, σ z = 0
  · rw [ite_eq_left hσ]
    simp_rw [ite_eq_left hσ]
    have hbox : gauged g (boxSpinComp W a ψ) (mkConf X σ) =
        ∑ x ∈ W, gauged g (spinOp a x ψ) (mkConf X σ) := by
      unfold gauged boxSpinComp
      rw [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
    rw [hbox]
    simp_rw [gauged_spinOp hg]
    have hflip_if : ∀ x : V,
        (if mkConf X σ x = none then (0 : ℂ) else
          ∑ τ : Fin 2, ((1 / 2 : ℂ) * sigma a ((mkConf X σ x).getD 0) τ) *
            gauged g ψ (Function.update (mkConf X σ) x (some τ))) =
        if mkConf X σ x ≠ none then
          ∑ τ : Fin 2, ((1 / 2 : ℂ) * sigma a ((mkConf X σ x).getD 0) τ) *
            gauged g ψ (Function.update (mkConf X σ) x (some τ)) else 0 := fun x => by
      by_cases h : mkConf X σ x = none <;> simp [h]
    simp_rw [hflip_if]
    rw [← Finset.sum_filter]
    have hfilt : W.filter (fun x => ¬mkConf X σ x = none) = W \ X := by
      ext x; simp [mkConf]
    rw [hfilt]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxX : x ∉ X := (Finset.mem_sdiff.mp hx).2
    simp [mkConf, hxX]
  · rw [ite_eq_right hσ]
    exact (Finset.sum_eq_zero fun x _ => ite_eq_right hσ).symm

private lemma spinA_isHermitian {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (a : Fin 3) : (spinA A a)ᴴ = spinA A a := by
  have hsig : (sigma a)ᴴ = sigma a := by
    fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [sigma, Matrix.conjTranspose_apply]
  unfold spinA
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ext σ τ
  simp only [Matrix.conjTranspose_apply, siteOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hiff : (∀ y, y ≠ x → τ y = σ y) ↔ (∀ y, y ≠ x → σ y = τ y) :=
    ⟨fun h y hy => (h y hy).symm, fun h y hy => (h y hy).symm⟩
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, star_mul',
      show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by norm_num]
    have h1 := congrFun (congrFun hsig (σ x)) (τ x)
    simpa [Matrix.conjTranspose_apply] using congrArg ((1 / 2 : ℂ) * ·) h1
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, star_zero]

private lemma sqn_spinA_mulVec {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (a : Fin 3) (f : Cfg V → ℂ) :
    sqn (spinA A a *ᵥ f) = HubbardDoping.Spin.quad (spinA A a * spinA A a) f := by
  unfold sqn HubbardDoping.Spin.quad
  have h1 : ((∑ τ : Cfg V, ‖(spinA A a *ᵥ f) τ‖ ^ 2 : ℝ) : ℂ) =
      star f ⬝ᵥ (spinA A a * spinA A a) *ᵥ f := by
    calc ((∑ τ : Cfg V, ‖(spinA A a *ᵥ f) τ‖ ^ 2 : ℝ) : ℂ)
        = ∑ τ : Cfg V, star ((spinA A a *ᵥ f) τ) * (spinA A a *ᵥ f) τ := by
          push_cast; refine Finset.sum_congr rfl fun τ _ => (Complex.conj_mul' _).symm
      _ = star (spinA A a *ᵥ f) ⬝ᵥ (spinA A a *ᵥ f) := rfl
      _ = (star f ᵥ* (spinA A a)ᴴ) ⬝ᵥ (spinA A a *ᵥ f) := by
          rw [Matrix.star_mulVec]
      _ = star f ⬝ᵥ (spinA A a *ᵥ (spinA A a *ᵥ f)) := by
          rw [spinA_isHermitian, ← Matrix.dotProduct_mulVec]
      _ = star f ⬝ᵥ (spinA A a * spinA A a) *ᵥ f := by
          rw [Matrix.mulVec_mulVec]
  exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re h1)

private lemma expect_boxSpinSq_eq_tj {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : TJConf V → ℝ} (hg : IsLocalGauge G g)
    (W : Finset V) {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ projectedSpace V) :
    expect (boxSpinSq W) ψ = tjBoxSpinSq W (gauged g ψ) := by
  have hadj_spin : ∀ (a : Fin 3) (x : V), LinearMap.adjoint (spinOp a x) = spinOp a x := fun a x => by
    have hca : ∀ (s t : Fin 2),
        LinearMap.adjoint (create (x, s) * annihilate (x, t) : Module.End ℂ (Fock (V × Fin 2))) =
          create (x, t) * annihilate (x, s) := fun s t => by
      have hcre : ∀ i : V × Fin 2, create i = modeCre (Pi.single i (1 : ℂ)) := fun i => by
        unfold modeCre; rw [Finset.sum_eq_single i] <;> simp (config := { contextual := true }) [Pi.single_eq_of_ne]
      have hann : ∀ i : V × Fin 2, annihilate i = modeAnn (Pi.single i (1 : ℂ)) := fun i => by
        unfold modeAnn; rw [Finset.sum_eq_single i] <;> simp (config := { contextual := true }) [Pi.single_eq_of_ne]
      rw [end_adjoint_mul, hcre, hann, modeAnn_eq_adjoint_modeCre, modeCre_eq_adjoint_modeAnn,
        ← hcre, ← hann]
    unfold spinOp
    rw [map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [end_adjoint_smul, hca]
    congr 1
    fin_cases a <;> fin_cases s <;> fin_cases t <;> simp [pauli]
  have hsym : ∀ a : Fin 3, (boxSpinComp W a).IsSymmetric := fun a => by
    unfold boxSpinComp
    intro u v
    simp only [LinearMap.sum_apply, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← LinearMap.adjoint_inner_right, hadj_spin]
  unfold expect boxSpinSq
  rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]
  have hcomp : ∀ a : Fin 3, (⟪ψ, (boxSpinComp W a * boxSpinComp W a) ψ⟫_ℂ).re =
      ∑ X : Finset V, HubbardDoping.Spin.quad (spinA (W \ X) a * spinA (W \ X) a) (holeVec (gauged g ψ) X) := fun a => by
    rw [Module.End.mul_apply, ← hsym a ψ (boxSpinComp W a ψ),
      show (⟪boxSpinComp W a ψ, boxSpinComp W a ψ⟫_ℂ).re = ‖boxSpinComp W a ψ‖ ^ 2 by
        simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (boxSpinComp W a ψ),
      ← nsq_gauged hg.sq_one (boxSpinComp_mem_projectedSpace W a hψ),
      ← sum_sqn_holeVec]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [holeVec_gauged_boxSpinComp hg W a ψ X, sqn_spinA_mulVec]
  simp_rw [hcomp]
  exact Finset.sum_comm

private lemma gauged_hasHoleOp {V : Type} [Fintype V] [DecidableEq V]
    (g : TJConf V → ℝ) (W : Finset V) (ψ : Fock (V × Fin 2)) (η : TJConf V) :
    gauged g (hasHoleOp W ψ) η = if (holes η ∩ W).Nonempty then gauged g ψ η else 0 := by
  unfold gauged
  change (g η : ℂ) * (if ∃ x ∈ W, (x, (0 : Fin 2)) ∉ emb η ∧ (x, (1 : Fin 2)) ∉ emb η then ψ (emb η) else 0) = _
  have hiff : (∃ x ∈ W, (x, (0 : Fin 2)) ∉ emb η ∧ (x, (1 : Fin 2)) ∉ emb η) ↔ (holes η ∩ W).Nonempty := by
    simp only [Finset.Nonempty, Finset.mem_inter, mem_holes, mem_emb]
    constructor
    · rintro ⟨x, hxW, h0, h1⟩
      refine ⟨x, ?_, hxW⟩
      cases hη : η x with
      | none => rfl
      | some s => fin_cases s <;> [exact absurd hη h0; exact absurd hη h1]
    · rintro ⟨x, hη, hxW⟩
      exact ⟨x, hxW, by simp [hη], by simp [hη]⟩
  by_cases h : (holes η ∩ W).Nonempty
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, mul_zero]

private lemma expect_eventASpinSq_eq_tj {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : TJConf V → ℝ} (hg : IsLocalGauge G g)
    (W : Finset V) {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ projectedSpace V) :
    expect (hasHoleOp W * boxSpinSq W) ψ = tjEventASpinSq W (gauged g ψ) := by
  have hP_sym : (hasHoleOp W).IsSymmetric := fun u v => by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    change inner ℂ (if ∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then u S else 0) (v S) =
      inner ℂ (u S) (if ∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then v S else 0)
    split_ifs <;> simp
  have hP_sq : hasHoleOp W * hasHoleOp W = hasHoleOp W := by
    ext χ S
    change (if ∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then
      (if ∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then χ S else 0) else 0) =
      (if ∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then χ S else 0)
    split_ifs <;> rfl
  have hP_comm := Spins.hasHoleOp_comm_boxSpinSq W
  have heq : expect (hasHoleOp W * boxSpinSq W) ψ = expect (boxSpinSq W) (hasHoleOp W ψ) := by
    unfold expect; congr 1
    calc ⟪ψ, (hasHoleOp W * boxSpinSq W) ψ⟫_ℂ
        = ⟪ψ, (hasHoleOp W * hasHoleOp W * boxSpinSq W) ψ⟫_ℂ := by rw [hP_sq]
      _ = ⟪ψ, (hasHoleOp W * (boxSpinSq W * hasHoleOp W)) ψ⟫_ℂ := by
          rw [mul_assoc, hP_comm]
      _ = ⟪hasHoleOp W ψ, boxSpinSq W (hasHoleOp W ψ)⟫_ℂ := by
          rw [Module.End.mul_apply, ← hP_sym ψ, Module.End.mul_apply]
  rw [heq, expect_boxSpinSq_eq_tj hg W (hasHoleOp_mem_projectedSpace W hψ)]
  unfold tjEventASpinSq
  congr 1; funext η; exact gauged_hasHoleOp g W ψ η

private lemma expect_hasHoleOp_eq_tj {V : Type} [Fintype V] [DecidableEq V]
    {g : TJConf V → ℝ} (hg : ∀ η, g η * g η = 1)
    (W : Finset V) {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ projectedSpace V) :
    expect (hasHoleOp W) ψ = tjEventAProb W (gauged g ψ) := by
  unfold expect tjEventAProb
  rw [inner_eq_gauged hg hψ, Complex.re_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [gauged_hasHoleOp]
  by_cases h : (holes η ∩ W).Nonempty
  · rw [ite_eq_left h, ite_eq_left h, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, Complex.zero_re]

private lemma holeSetProb_pureOp_eq_tj {V : Type} [Fintype V] [DecidableEq V]
    {g : TJConf V → ℝ} (hg : ∀ η, g η * g η = 1)
    {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ projectedSpace V) (X : Finset V) :
    holeSetProb (pureOp ψ) X = sqn (holeVec (gauged g ψ) X) := by
  have hbp : ∀ S : Finset (V × Fin 2), basisProb (pureOp ψ) S = ‖ψ S‖ ^ 2 := fun S => by
    unfold basisProb pureOp
    change (⟪EuclideanSpace.single S (1 : ℂ), ⟪ψ, EuclideanSpace.single S (1 : ℂ)⟫_ℂ • ψ⟫_ℂ).re = _
    simp only [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left,
      inner_smul_right, map_one, one_mul, mul_one]
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  unfold holeSetProb
  simp_rw [hbp]
  have hsum_X : (∑ Y : Finset V, if Y = X then sqn (holeVec (gauged g ψ) Y) else 0) =
      sqn (holeVec (gauged g ψ) X) := by simp
  rw [← hsum_X, sum_sets (gauged g ψ) (fun Y => Y = X)]
  symm
  refine Fintype.sum_of_injective emb emb_injective _ _ (fun S hS => ?_) (fun η => ?_)
  · have h0 : ψ S = 0 := hψ S fun hd => hS (exists_emb_of_noDouble hd)
    simp [h0]
  · have hholes : (Finset.univ.filter fun y : V => (y, (0 : Fin 2)) ∉ emb η ∧ (y, (1 : Fin 2)) ∉ emb η) =
        holes η := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_holes, mem_emb]
      cases hη : η y with
      | none => simp
      | some s => fin_cases s <;> simp
    rw [hholes]
    by_cases h : holes η = X
    · rw [ite_eq_left h, ite_eq_left h]
      unfold gauged
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq (g η), hg η, one_mul]
    · rw [ite_eq_right h, ite_eq_right h]

private lemma sum_siteOp_sq_self {V : Type} [Fintype V] [DecidableEq V] (x : V) (f : Cfg V → ℂ) :
    ∑ a : Fin 3, HubbardDoping.Spin.quad (siteOp x ((1 / 2 : ℂ) • sigma a) * siteOp x ((1 / 2 : ℂ) • sigma a)) f =
      (3 / 4 : ℝ) * sqn f := by
  have hop : (∑ a : Fin 3, siteOp x ((1 / 2 : ℂ) • sigma a) * siteOp x ((1 / 2 : ℂ) • sigma a)) =
      (3 / 4 : ℂ) • (1 : Op V) := by
    ext σ τ
    have hmul : ∀ a : Fin 3, (siteOp x ((1 / 2 : ℂ) • sigma a) * siteOp x ((1 / 2 : ℂ) • sigma a)) σ τ =
        if σ = τ then (1 / 4 : ℂ) else 0 := fun a => by
      simp only [Matrix.mul_apply, siteOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hother : ∀ y, y ≠ x → σ y = τ y
      · have hsub : ∀ κ : Cfg V,
            (if ∀ y, y ≠ x → σ y = κ y then (1 / 2 : ℂ) * sigma a (σ x) (κ x) else 0) *
            (if ∀ y, y ≠ x → κ y = τ y then (1 / 2 : ℂ) * sigma a (κ x) (τ x) else 0) =
            if κ = Function.update σ x (κ x) then
              ((1 / 2 : ℂ) * sigma a (σ x) (κ x)) * ((1 / 2 : ℂ) * sigma a (κ x) (τ x)) else 0 := fun κ => by
          by_cases hk : ∀ y, y ≠ x → σ y = κ y
          · have hk2 : ∀ y, y ≠ x → κ y = τ y := fun y hy => (hk y hy).symm.trans (hother y hy)
            have hk3 : κ = Function.update σ x (κ x) := by
              funext y; by_cases hyx : y = x
              · subst hyx; simp
              · rw [Function.update_of_ne hyx, hk y hyx]
            rw [ite_eq_left hk, ite_eq_left hk2, ite_eq_left hk3]
          · have hk3 : κ ≠ Function.update σ x (κ x) := fun h => hk fun y hy => by
              rw [h, Function.update_of_ne hy]
            rw [ite_eq_right hk, ite_eq_right hk3, zero_mul]
        simp_rw [hsub]
        have hsum2 : ∑ κ : Cfg V, (if κ = Function.update σ x (κ x) then
              ((1 / 2 : ℂ) * sigma a (σ x) (κ x)) * ((1 / 2 : ℂ) * sigma a (κ x) (τ x)) else 0) =
            ∑ t : Fin 2, ((1 / 2 : ℂ) * sigma a (σ x) t) * ((1 / 2 : ℂ) * sigma a t (τ x)) := by
          rw [← Finset.sum_filter]
          have hflt : Finset.univ.filter (fun κ : Cfg V => κ = Function.update σ x (κ x)) =
              Finset.univ.image (fun t : Fin 2 => Function.update σ x t) := by
            ext κ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro h; exact ⟨κ x, h.symm⟩
            · rintro ⟨t, rfl⟩; simp
          rw [hflt, Finset.sum_image]
          · refine Finset.sum_congr rfl fun t _ => by simp
          · intro t₁ _ t₂ _ heq; have := congrFun heq x; simpa using this
        rw [hsum2]
        have heq_iff : (σ = τ) ↔ σ x = τ x :=
          ⟨fun h => congrFun h x, fun h => funext fun y => if hy : y = x then hy ▸ h else hother y hy⟩
        rw [Fin.sum_univ_two]
        fin_cases a <;> generalize σ x = s at heq_iff ⊢ <;> generalize τ x = t at heq_iff ⊢ <;>
          fin_cases s <;> fin_cases t <;>
          simp [sigma, heq_iff] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
      · have hne : σ ≠ τ := fun h => hother fun y _ => congrFun h y
        rw [ite_eq_right hne]
        refine Finset.sum_eq_zero fun κ _ => ?_
        by_cases hk : ∀ y, y ≠ x → σ y = κ y
        · have hk2 : ¬∀ y, y ≠ x → κ y = τ y := fun h => hother fun y hy => (hk y hy).trans (h y hy)
          rw [ite_eq_right hk2, mul_zero]
        · rw [ite_eq_right hk, zero_mul]
    simp only [Matrix.sum_apply, hmul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> norm_num
  have hsum : ∑ a : Fin 3, star f ⬝ᵥ (siteOp x ((1 / 2 : ℂ) • sigma a) * siteOp x ((1 / 2 : ℂ) • sigma a)) *ᵥ f =
      star f ⬝ᵥ (∑ a : Fin 3, siteOp x ((1 / 2 : ℂ) • sigma a) * siteOp x ((1 / 2 : ℂ) • sigma a)) *ᵥ f := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
  unfold HubbardDoping.Spin.quad
  rw [← Complex.re_sum, hsum, hop,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  congr 1; unfold sqn
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma sum_siteOp_pair_eq {V : Type} [Fintype V] [DecidableEq V]
    {x y : V} (hxy : x ≠ y) (f : Cfg V → ℂ) :
    ∑ a : Fin 3, HubbardDoping.Spin.quad (siteOp x ((1 / 2 : ℂ) • sigma a) * siteOp y ((1 / 2 : ℂ) • sigma a)) f =
      (1 / 4 : ℝ) * sqn f - pairE x y f := by
  have hop : (∑ a : Fin 3, siteOp x ((1 / 2 : ℂ) • sigma a) * siteOp y ((1 / 2 : ℂ) • sigma a)) =
      (1 / 4 : ℂ) • (1 : Op V) - pairOp x y := by
    ext σ τ
    have hmul : ∀ a : Fin 3, (siteOp x ((1 / 2 : ℂ) • sigma a) * siteOp y ((1 / 2 : ℂ) • sigma a)) σ τ =
        if ∀ z, z ≠ x → z ≠ y → σ z = τ z then
          ((1 / 2 : ℂ) * sigma a (σ x) (τ x)) * ((1 / 2 : ℂ) * sigma a (σ y) (τ y)) else 0 := fun a => by
      simp only [Matrix.mul_apply, siteOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hother : ∀ z, z ≠ x → z ≠ y → σ z = τ z
      · rw [ite_eq_left hother]
        let κ₀ : Cfg V := Function.update σ x (τ x)
        rw [Finset.sum_eq_single κ₀]
        · have h1 : ∀ z, z ≠ x → σ z = κ₀ z := fun z hz => by simp [κ₀, Function.update_of_ne hz]
          have h2 : ∀ z, z ≠ y → κ₀ z = τ z := fun z hz => by
            by_cases hzx : z = x
            · subst hzx; simp [κ₀]
            · dsimp only [κ₀]; rw [Function.update_of_ne hzx]; exact hother z hzx hz
          rw [ite_eq_left h1, ite_eq_left h2]
          simp [κ₀, Function.update_of_ne hxy.symm]
        · intro κ _ hne
          by_cases h1 : ∀ z, z ≠ x → σ z = κ z
          · by_cases h2 : ∀ z, z ≠ y → κ z = τ z
            · exfalso; apply hne; funext z
              by_cases hzx : z = x
              · subst hzx; simp [κ₀, h2 z hxy]
              · simp [κ₀, Function.update_of_ne hzx, (h1 z hzx).symm]
            · rw [ite_eq_right h2, mul_zero]
          · rw [ite_eq_right h1, zero_mul]
        · intro h; exact absurd (Finset.mem_univ κ₀) h
      · rw [ite_eq_right hother]
        refine Finset.sum_eq_zero fun κ _ => ?_
        by_cases h1 : ∀ z, z ≠ x → σ z = κ z
        · have h2 : ¬∀ z, z ≠ y → κ z = τ z := fun h => hother fun z hzx hzy =>
            (h1 z hzx).trans (h z hzy)
          rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
    simp only [Matrix.sum_apply, hmul, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      pairOp, Matrix.of_apply, smul_eq_mul]
    by_cases hother : ∀ z, z ≠ x → z ≠ y → σ z = τ z
    · simp only [ite_eq_left hother]
      have heq_iff : (σ = τ) ↔ (σ x = τ x ∧ σ y = τ y) :=
        ⟨fun h => ⟨congrFun h x, congrFun h y⟩, fun ⟨h1, h2⟩ => funext fun z =>
          if hzx : z = x then hzx ▸ h1 else if hzy : z = y then hzy ▸ h2 else hother z hzx hzy⟩
      have hsw_iff : (σ = swapCfg x y τ) ↔ (σ x = τ y ∧ σ y = τ x) := by
        constructor
        · intro h
          have h1 := congrFun h x; have h2 := congrFun h y
          simp only [swapCfg, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1 h2
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; funext z
          simp only [swapCfg, Function.comp_apply]
          by_cases hzx : z = x
          · subst hzx; simpa using h1
          · by_cases hzy : z = y
            · subst hzy; simpa using h2
            · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]; exact hother z hzx hzy
      rw [Fin.sum_univ_three]
      generalize σ x = sx at heq_iff hsw_iff ⊢; generalize τ x = tx at heq_iff hsw_iff ⊢
      generalize σ y = sy at heq_iff hsw_iff ⊢; generalize τ y = ty at heq_iff hsw_iff ⊢
      fin_cases sx <;> fin_cases tx <;> fin_cases sy <;> fin_cases ty <;>
        simp [sigma, heq_iff, hsw_iff] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
    · simp only [ite_eq_right hother, Finset.sum_const_zero]
      have hne1 : σ ≠ τ := fun h => hother fun z _ _ => congrFun h z
      have hne2 : σ ≠ swapCfg x y τ := fun h => hother fun z hzx hzy => by
        have := congrFun h z; simpa [swapCfg, Equiv.swap_apply_of_ne_of_ne hzx hzy] using this
      simp [hne1, hne2]
  have hpair : HubbardDoping.Spin.quad (pairOp x y) f = pairE x y f := by
    unfold HubbardDoping.Spin.quad pairOp pairE
    rw [dotProduct, Complex.re_sum]
    have hsw : ∀ σ : Cfg V, (star (f σ) * (pairOp x y *ᵥ f) σ).re =
        (‖f σ‖ ^ 2 - (star (f σ) * f (swapCfg x y σ)).re) / 2 := fun σ => by
      have hmv : (pairOp x y *ᵥ f) σ = (f σ - f (swapCfg x y σ)) / 2 := by
        simp only [Matrix.mulVec, dotProduct, pairOp, Matrix.of_apply, sub_div, sub_mul,
          Finset.sum_sub_distrib]
        have h1 : ∑ τ : Cfg V, (if σ = τ then (1 : ℂ) / 2 * f τ else 0) = (1 : ℂ) / 2 * f σ := by
          rw [Finset.sum_eq_single σ] <;> simp (config := { contextual := true }) [eq_comm]
        have h2 : ∑ τ : Cfg V, (if σ = swapCfg x y τ then (1 : ℂ) / 2 * f τ else 0) =
            (1 : ℂ) / 2 * f (swapCfg x y σ) := by
          rw [Finset.sum_eq_single (swapCfg x y σ)]
          · rw [swapCfg_swapCfg, ite_eq_left rfl]
          · intro τ _ hne; rw [ite_eq_right]; intro h
            exact hne (by rw [← swapCfg_swapCfg x y τ, ← h])
          · intro h; exact absurd (Finset.mem_univ _) h
        have hs1 : (∑ τ : Cfg V, (if σ = τ then (1 : ℂ) else 0) / 2 * f τ) = (1 : ℂ) / 2 * f σ := by
          rw [← h1]; refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
        have hs2 : (∑ τ : Cfg V, (if σ = swapCfg x y τ then (1 : ℂ) else 0) / 2 * f τ) =
            (1 : ℂ) / 2 * f (swapCfg x y σ) := by
          rw [← h2]; refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
        rw [hs1, hs2]; ring
      rw [hmv, ← mul_div_assoc, mul_sub, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re,
        Complex.sub_re, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hsum_eq : ∑ σ : Cfg V, (star (f σ) * (pairOp x y *ᵥ f) σ).re =
        ∑ σ : Cfg V, (‖f σ‖ ^ 2 - (star (f σ) * f (swapCfg x y σ)).re) / 2 :=
      Finset.sum_congr rfl fun σ _ => hsw σ
    have hnorm_sw : ∑ σ : Cfg V, ‖f (swapCfg x y σ)‖ ^ 2 = ∑ σ : Cfg V, ‖f σ‖ ^ 2 :=
      sum_swapCfg x y (fun σ => ‖f σ‖ ^ 2)
    have hsq_sub : ∀ σ : Cfg V, ‖f σ - f (swapCfg x y σ)‖ ^ 2 =
        ‖f σ‖ ^ 2 + ‖f (swapCfg x y σ)‖ ^ 2 - 2 * (star (f σ) * f (swapCfg x y σ)).re := fun σ => by
      rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm]
      congr 1; simp [Complex.mul_re]
    rw [show ∑ σ : Cfg V, (star f σ * ((Matrix.of fun σ τ : Cfg V =>
        ((if σ = τ then (1 : ℂ) else 0) - (if σ = swapCfg x y τ then (1 : ℂ) else 0)) / 2) *ᵥ f) σ).re =
        ∑ σ : Cfg V, (star (f σ) * (pairOp x y *ᵥ f) σ).re from rfl, hsum_eq]
    simp_rw [hsq_sub, sub_div, add_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_div, ← Finset.mul_sum]
    rw [hnorm_sw]; ring
  have hsum : ∑ a : Fin 3, star f ⬝ᵥ (siteOp x ((1 / 2 : ℂ) • sigma a) * siteOp y ((1 / 2 : ℂ) • sigma a)) *ᵥ f =
      star f ⬝ᵥ (∑ a : Fin 3, siteOp x ((1 / 2 : ℂ) • sigma a) * siteOp y ((1 / 2 : ℂ) • sigma a)) *ᵥ f := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
  unfold HubbardDoping.Spin.quad
  rw [← Complex.re_sum, hsum, hop,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, Complex.sub_re, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  have hsqn : (star f ⬝ᵥ f).re = sqn f := by
    unfold sqn; rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hsqn, ← hpair]; rfl

private lemma sing_inner_eq_sum_pairE {V : Type} [Fintype V] [DecidableEq V]
    {x y : V} (hxy : x ≠ y) (φ : TJConf V → ℂ) :
    (⟪sing x y (WithLp.toLp 2 φ), WithLp.toLp 2 φ⟫_ℂ).re =
      ∑ X : Finset V, if x ∉ X ∧ y ∉ X then pairE x y (holeVec φ X) else 0 := by
  have h1 : (⟪sing x y (WithLp.toLp 2 φ), WithLp.toLp 2 φ⟫_ℂ).re =
      ∑ η : TJConf V, if η x ≠ none ∧ η y ≠ none then ‖φ η - φ (swapAt x y η)‖ ^ 2 / 4 else 0 := by
    rw [PiLp.inner_apply, Complex.re_sum]
    have hsw_sum : ∑ η : TJConf V, (if η x ≠ none ∧ η y ≠ none then ‖φ (swapAt x y η)‖ ^ 2 else 0) =
        ∑ η : TJConf V, (if η x ≠ none ∧ η y ≠ none then ‖φ η‖ ^ 2 else 0) := by
      have hinvol : Function.Involutive (swapAt x y : TJConf V → TJConf V) := fun η => by
        funext z; simp [swapAt]
      refine (Finset.sum_congr rfl fun η _ => ?_).trans
        (Equiv.sum_comp hinvol.toPerm (fun η => if η x ≠ none ∧ η y ≠ none then ‖φ η‖ ^ 2 else 0))
      change (if η x ≠ none ∧ η y ≠ none then ‖φ (swapAt x y η)‖ ^ 2 else 0) =
        if swapAt x y η x ≠ none ∧ swapAt x y η y ≠ none then ‖φ (swapAt x y η)‖ ^ 2 else 0
      simp [swapAt, and_comm]
    have hterm : ∀ η : TJConf V, (⟪sing x y (WithLp.toLp 2 φ) η, (WithLp.toLp 2 φ) η⟫_ℂ).re =
        if η x ≠ none ∧ η y ≠ none then
          (‖φ η‖ ^ 2 - (star (φ (swapAt x y η)) * φ η).re) / 2 else 0 := fun η => by
      rw [RCLike.inner_apply, mul_comm]
      change (star (sing x y (WithLp.toLp 2 φ) η) * φ η).re = _
      rw [sing_apply]
      by_cases h : η x ≠ none ∧ η y ≠ none
      · rw [ite_eq_left h, ite_eq_left h, star_div₀, star_sub, show star (2 : ℂ) = (2 : ℂ) by norm_num,
          div_mul_eq_mul_div, sub_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re,
          Complex.sub_re, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      · rw [ite_eq_right h, ite_eq_right h, star_zero, zero_mul, Complex.zero_re]
    simp_rw [hterm]
    have hsq_sub : ∀ η : TJConf V, ‖φ η - φ (swapAt x y η)‖ ^ 2 =
        ‖φ η‖ ^ 2 + ‖φ (swapAt x y η)‖ ^ 2 - 2 * (star (φ (swapAt x y η)) * φ η).re := fun η => by
      rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm]
      congr 1; simp [Complex.mul_re, Complex.star_def]; ring
    have hre_eq : ∑ η : TJConf V, (if η x ≠ none ∧ η y ≠ none then ‖φ η - φ (swapAt x y η)‖ ^ 2 / 4 else 0) =
        ∑ η : TJConf V, (if η x ≠ none ∧ η y ≠ none then ‖φ η‖ ^ 2 / 4 else 0) +
        ∑ η : TJConf V, (if η x ≠ none ∧ η y ≠ none then ‖φ (swapAt x y η)‖ ^ 2 / 4 else 0) -
        ∑ η : TJConf V, (if η x ≠ none ∧ η y ≠ none then (star (φ (swapAt x y η)) * φ η).re / 2 else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun η _ => ?_
      by_cases h : η x ≠ none ∧ η y ≠ none
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h, hsq_sub]; ring
      · simp [h]
    rw [hre_eq]
    have hdiv4 : ∀ (g : TJConf V → ℝ),
        ∑ η : TJConf V, (if η x ≠ none ∧ η y ≠ none then g η / 4 else 0) =
        (∑ η : TJConf V, if η x ≠ none ∧ η y ≠ none then g η else 0) / 4 := fun g => by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun η _ => by split_ifs <;> ring
    rw [hdiv4 (fun η => ‖φ (swapAt x y η)‖ ^ 2), hsw_sum, ← hdiv4 (fun η => ‖φ η‖ ^ 2)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun η _ => by split_ifs <;> ring
  rw [h1, sum_conf]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases hxyX : x ∉ X ∧ y ∉ X
  · rw [ite_eq_left hxyX]
    unfold pairE
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : ∀ z ∈ X, σ z = 0
    · rw [ite_eq_left hσ, ite_eq_left ⟨by simp [mkConf, hxyX.1], by simp [mkConf, hxyX.2]⟩,
        holeVec_eq, ite_eq_left hσ, holeVec_swap φ (swap_mem_of_notMem hxyX.1 hxyX.2), ite_eq_left hσ]
    · rw [ite_eq_right hσ, holeVec_eq, ite_eq_right hσ,
        holeVec_swap φ (swap_mem_of_notMem hxyX.1 hxyX.2), ite_eq_right hσ, sub_self, norm_zero,
        zero_pow two_ne_zero, zero_div]
  · rw [ite_eq_right hxyX]
    refine Finset.sum_eq_zero fun σ _ => ?_
    by_cases hσ : ∀ z ∈ X, σ z = 0
    · rw [ite_eq_left hσ, ite_eq_right]
      intro ⟨h1, h2⟩; exact hxyX ⟨by simpa [mkConf] using h1, by simpa [mkConf] using h2⟩
    · rw [ite_eq_right hσ]

private lemma tjBoxSpinSq_eq_sing {V : Type} [Fintype V] [DecidableEq V]
    (W : Finset V) (φ : TJConf V → ℂ) :
    tjBoxSpinSq W φ =
      (3 / 4 : ℝ) * ∑ x ∈ W, (nsq φ - vacProb x φ) +
      (1 / 4 : ℝ) * ∑ x ∈ W, ∑ y ∈ W.erase x,
        (∑ η : TJConf V, if η x ≠ none ∧ η y ≠ none then ‖φ η‖ ^ 2 else 0) -
      ∑ x ∈ W, ∑ y ∈ W.erase x, (⟪sing x y (WithLp.toLp 2 φ), WithLp.toLp 2 φ⟫_ℂ).re := by
  have hX : ∀ X : Finset V,
      ∑ a : Fin 3, HubbardDoping.Spin.quad (spinA (W \ X) a * spinA (W \ X) a) (holeVec φ X) =
      (3 / 4 : ℝ) * ∑ x ∈ W, (if x ∉ X then sqn (holeVec φ X) else 0) +
      (1 / 4 : ℝ) * ∑ x ∈ W, ∑ y ∈ W.erase x, (if x ∉ X ∧ y ∉ X then sqn (holeVec φ X) else 0) -
      ∑ x ∈ W, ∑ y ∈ W.erase x, if x ∉ X ∧ y ∉ X then pairE x y (holeVec φ X) else 0 := fun X => by
    have hexp : ∀ a : Fin 3,
        HubbardDoping.Spin.quad (spinA (W \ X) a * spinA (W \ X) a) (holeVec φ X) =
        ∑ x ∈ W \ X, ∑ y ∈ W \ X,
          HubbardDoping.Spin.quad (siteOp x ((1 / 2 : ℂ) • sigma a) * siteOp y ((1 / 2 : ℂ) • sigma a))
            (holeVec φ X) := fun a => by
      unfold HubbardDoping.Spin.quad spinA
      simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ x ∈ W \ X,
        ∑ a : Fin 3, ∑ y ∈ W \ X,
          HubbardDoping.Spin.quad (siteOp x ((1 / 2 : ℂ) • sigma a) * siteOp y ((1 / 2 : ℂ) • sigma a))
            (holeVec φ X) =
        (3 / 4 : ℝ) * sqn (holeVec φ X) +
        ∑ y ∈ (W \ X).erase x, ((1 / 4 : ℝ) * sqn (holeVec φ X) - pairE x y (holeVec φ X)) := fun x hx => by
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ hx, sum_siteOp_sq_self]
      congr 1
      refine Finset.sum_congr rfl fun y hy => sum_siteOp_pair_eq (Finset.ne_of_mem_erase hy).symm _
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    simp_rw [Finset.sum_sub_distrib]
    rw [← add_sub_assoc]
    have hs1 : ∑ x ∈ W \ X, (3 / 4 : ℝ) * sqn (holeVec φ X) =
        (3 / 4 : ℝ) * ∑ x ∈ W, if x ∉ X then sqn (holeVec φ X) else 0 := by
      rw [← Finset.mul_sum]; congr 1
      rw [← Finset.sum_filter]; refine Finset.sum_congr (by ext x; simp) fun _ _ => rfl
    have hs2 : ∑ x ∈ W \ X, ∑ _y ∈ (W \ X).erase x, (1 / 4 : ℝ) * sqn (holeVec φ X) =
        (1 / 4 : ℝ) * ∑ x ∈ W, ∑ y ∈ W.erase x, if x ∉ X ∧ y ∉ X then sqn (holeVec φ X) else 0 := by
      simp_rw [← Finset.mul_sum]; congr 1
      rw [show W \ X = W.filter (fun x => x ∉ X) by ext x; simp, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∉ X
      · rw [ite_eq_left hx, show (W.filter fun x => x ∉ X).erase x = (W.erase x).filter (fun y => y ∉ X) by ext y; simp; tauto,
          Finset.sum_filter]
        exact Finset.sum_congr rfl fun y _ => by simp [hx]
      · rw [ite_eq_right hx]; symm; exact Finset.sum_eq_zero fun y _ => by simp [hx]
    have hs3 : ∑ x ∈ W \ X, ∑ y ∈ (W \ X).erase x, pairE x y (holeVec φ X) =
        ∑ x ∈ W, ∑ y ∈ W.erase x, if x ∉ X ∧ y ∉ X then pairE x y (holeVec φ X) else 0 := by
      rw [show W \ X = W.filter (fun x => x ∉ X) by ext x; simp, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∉ X
      · rw [ite_eq_left hx, show (W.filter fun x => x ∉ X).erase x = (W.erase x).filter (fun y => y ∉ X) by ext y; simp; tauto,
          Finset.sum_filter]
        exact Finset.sum_congr rfl fun y _ => by simp [hx]
      · rw [ite_eq_right hx]; symm; exact Finset.sum_eq_zero fun y _ => by simp [hx]
    rw [hs1, hs2, hs3]
  unfold tjBoxSpinSq
  simp_rw [hX, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · congr 1
    · congr 1
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [sum_sets φ (fun X => x ∉ X)]
      have h1 : nsq φ - vacProb x φ = ∑ η : TJConf V, if x ∉ holes η then ‖φ η‖ ^ 2 else 0 := by
        unfold nsq vacProb; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun η _ => by
          by_cases h : η x = none <;> simp [mem_holes, h]
      exact h1.symm
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [sum_sets φ (fun X => x ∉ X ∧ y ∉ X)]
      refine Finset.sum_congr rfl fun η _ => by simp [mem_holes]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => (sing_inner_eq_sum_pairE (Finset.ne_of_mem_erase hy).symm φ).symm

private lemma tjBoxSpinSq_bounds {V : Type} [Fintype V] [DecidableEq V]
    (W : Finset V) (φ : TJConf V → ℂ) :
    0 ≤ tjBoxSpinSq W φ ∧
    tjBoxSpinSq W φ ≤ ((W.card : ℝ) / 2) * ((W.card : ℝ) / 2 + 1) * nsq φ := by
  constructor
  · unfold tjBoxSpinSq
    refine Finset.sum_nonneg fun X _ => Finset.sum_nonneg fun a _ => ?_
    rw [← sqn_spinA_mulVec]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rw [tjBoxSpinSq_eq_sing]
    have hnsq : 0 ≤ nsq φ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ∑ x ∈ W, (nsq φ - vacProb x φ) ≤ (W.card : ℝ) * nsq φ := by
      calc _ ≤ ∑ _x ∈ W, nsq φ := Finset.sum_le_sum fun x _ => by
            have : 0 ≤ vacProb x φ := by unfold vacProb; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
            linarith
        _ = (W.card : ℝ) * nsq φ := by simp
    have h2 : ∑ x ∈ W, ∑ y ∈ W.erase x,
          (∑ η : TJConf V, if η x ≠ none ∧ η y ≠ none then ‖φ η‖ ^ 2 else 0) ≤
        (W.card : ℝ) * ((W.card : ℝ) - 1) * nsq φ := by
      by_cases hW : W.card = 0
      · have hWe : W = ∅ := Finset.card_eq_zero.mp hW; simp [hWe]
      · have hW1 : 1 ≤ W.card := Nat.one_le_iff_ne_zero.mpr hW
        calc _ ≤ ∑ x ∈ W, ∑ _y ∈ W.erase x, nsq φ := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
              Finset.sum_le_sum fun η _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
          _ = ∑ x ∈ W, ((W.erase x).card : ℝ) * nsq φ := Finset.sum_congr rfl fun x _ => by simp
          _ = ∑ _x ∈ W, ((W.card : ℝ) - 1) * nsq φ := Finset.sum_congr rfl fun x hx => by
              rw [Finset.card_erase_of_mem hx, Nat.cast_sub hW1, Nat.cast_one]
          _ = (W.card : ℝ) * ((W.card : ℝ) - 1) * nsq φ := by simp [mul_assoc]
    have h3 : 0 ≤ ∑ x ∈ W, ∑ y ∈ W.erase x, (⟪sing x y (WithLp.toLp 2 φ), WithLp.toLp 2 φ⟫_ℂ).re := by
      refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y hy => ?_
      rw [sing_inner_eq_sum_pairE (Finset.ne_of_mem_erase hy).symm φ]
      refine Finset.sum_nonneg fun X _ => ?_
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => by positivity
      · exact le_rfl
    linarith

private lemma tjBoxSpinSq_split_eventA {V : Type} [Fintype V] [DecidableEq V]
    (W : Finset V) (φ : TJConf V → ℂ) :
    tjBoxSpinSq W φ = tjEventASpinSq W φ +
      tjBoxSpinSq W (fun η => if (holes η ∩ W).Nonempty then 0 else φ η) := by
  unfold tjEventASpinSq tjBoxSpinSq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  have h1 : holeVec (fun η => if (holes η ∩ W).Nonempty then φ η else 0) X =
      if (X ∩ W).Nonempty then holeVec φ X else 0 := by
    funext σ; by_cases hW : (X ∩ W).Nonempty
    · rw [ite_eq_left hW, holeVec_eq, holeVec_eq]
      by_cases hσ : ∀ z ∈ X, σ z = 0 <;> simp [hσ, holes_mkConf, hW]
    · rw [ite_eq_right hW, holeVec_eq, Pi.zero_apply]
      by_cases hσ : ∀ z ∈ X, σ z = 0 <;> simp [hσ, holes_mkConf, hW]
  have h2 : holeVec (fun η => if (holes η ∩ W).Nonempty then 0 else φ η) X =
      if (X ∩ W).Nonempty then 0 else holeVec φ X := by
    funext σ; by_cases hW : (X ∩ W).Nonempty
    · rw [ite_eq_left hW, holeVec_eq, Pi.zero_apply]
      by_cases hσ : ∀ z ∈ X, σ z = 0 <;> simp [hσ, holes_mkConf, hW]
    · rw [ite_eq_right hW, holeVec_eq, holeVec_eq]
      by_cases hσ : ∀ z ∈ X, σ z = 0 <;> simp [hσ, holes_mkConf, hW]
  rw [h1, h2]
  by_cases hXW : (X ∩ W).Nonempty
  · rw [ite_eq_left hXW, ite_eq_left hXW]
    have hz : ∑ a : Fin 3, HubbardDoping.Spin.quad (spinA (W \ X) a * spinA (W \ X) a) 0 = 0 := by
      simp [HubbardDoping.Spin.quad]
    rw [hz, add_zero]
  · rw [ite_eq_right hXW, ite_eq_right hXW]
    have hz : ∑ a : Fin 3, HubbardDoping.Spin.quad (spinA (W \ X) a * spinA (W \ X) a) 0 = 0 := by
      simp [HubbardDoping.Spin.quad]
    rw [hz, zero_add]

private lemma tjBoxSpinSq_sub_subset_le {V : Type} [Fintype V] [DecidableEq V]
    {W W' : Finset V} (hsub : W' ⊆ W) (φ : TJConf V → ℂ) :
    |tjBoxSpinSq W φ - tjBoxSpinSq W' φ| ≤ 2 * (W.card : ℝ) * ((W \ W').card : ℝ) * nsq φ := by
  have hnsq : 0 ≤ nsq φ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpair_bd : ∀ (x y : V), x ≠ y →
      |(1 / 4 : ℝ) * (∑ η : TJConf V, if η x ≠ none ∧ η y ≠ none then ‖φ η‖ ^ 2 else 0) -
        (⟪sing x y (WithLp.toLp 2 φ), WithLp.toLp 2 φ⟫_ℂ).re| ≤ nsq φ := fun x y hxy => by
    have h0 : 0 ≤ ∑ η : TJConf V, if η x ≠ none ∧ η y ≠ none then ‖φ η‖ ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have h1 : (∑ η : TJConf V, if η x ≠ none ∧ η y ≠ none then ‖φ η‖ ^ 2 else 0) ≤ nsq φ :=
      Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
    have hs0 : 0 ≤ (⟪sing x y (WithLp.toLp 2 φ), WithLp.toLp 2 φ⟫_ℂ).re := by
      rw [sing_inner_eq_sum_pairE hxy φ]
      refine Finset.sum_nonneg fun _ _ => ?_
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => by positivity
      · exact le_rfl
    have hs1 : (⟪sing x y (WithLp.toLp 2 φ), WithLp.toLp 2 φ⟫_ℂ).re ≤ nsq φ := by
      calc (⟪sing x y (WithLp.toLp 2 φ), WithLp.toLp 2 φ⟫_ℂ).re
          ≤ ‖⟪sing x y (WithLp.toLp 2 φ), WithLp.toLp 2 φ⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖sing x y (WithLp.toLp 2 φ)‖ * ‖WithLp.toLp 2 φ‖ := norm_inner_le_norm _ _
        _ ≤ (1 * ‖WithLp.toLp 2 φ‖) * ‖WithLp.toLp 2 φ‖ :=
            mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (norm_sing_le x y) (norm_nonneg _))) (norm_nonneg _)
        _ = nsq φ := by rw [one_mul, ← sq, norm_sq_eq]; rfl
    rw [abs_le]; constructor <;> linarith
  let fpair : V → V → ℝ := fun x y =>
    if x = y then (3 / 4 : ℝ) * (nsq φ - vacProb x φ)
    else (1 / 4 : ℝ) * (∑ η : TJConf V, if η x ≠ none ∧ η y ≠ none then ‖φ η‖ ^ 2 else 0) -
      (⟪sing x y (WithLp.toLp 2 φ), WithLp.toLp 2 φ⟫_ℂ).re
  have hrep : ∀ U : Finset V, tjBoxSpinSq U φ = ∑ x ∈ U, ∑ y ∈ U, fpair x y := fun U => by
    rw [tjBoxSpinSq_eq_sing]
    have hsplit : ∑ x ∈ U, ∑ y ∈ U, fpair x y =
        (∑ x ∈ U, fpair x x) + ∑ x ∈ U, ∑ y ∈ U.erase x, fpair x y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => (Finset.add_sum_erase U (fpair x) hx).symm
    rw [hsplit]
    have hdiag : ∑ x ∈ U, fpair x x = (3 / 4 : ℝ) * ∑ x ∈ U, (nsq φ - vacProb x φ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by simp [fpair]
    have hoff : ∑ x ∈ U, ∑ y ∈ U.erase x, fpair x y =
        (1 / 4 : ℝ) * ∑ x ∈ U, ∑ y ∈ U.erase x, (∑ η : TJConf V, if η x ≠ none ∧ η y ≠ none then ‖φ η‖ ^ 2 else 0) -
        ∑ x ∈ U, ∑ y ∈ U.erase x, (⟪sing x y (WithLp.toLp 2 φ), WithLp.toLp 2 φ⟫_ℂ).re := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y hy => by simp [fpair, (Finset.ne_of_mem_erase hy).symm]
    rw [hdiag, hoff]; ring
  have hfbd : ∀ x y : V, |fpair x y| ≤ nsq φ := fun x y => by
    dsimp only [fpair]; by_cases h : x = y
    · rw [ite_eq_left h]
      have hv0 : 0 ≤ vacProb x φ := by unfold vacProb; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have hv1 : vacProb x φ ≤ nsq φ := by unfold vacProb nsq; exact Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
      rw [abs_of_nonneg (by linarith)]; linarith
    · rw [ite_eq_right h]; exact hpair_bd x y h
  rw [hrep W, hrep W']
  let D := W \ W'
  have hdisj : Disjoint W' D := Finset.disjoint_left.mpr fun x hx hD => (Finset.mem_sdiff.mp hD).2 hx
  have hunion : W' ∪ D = W := Finset.union_sdiff_of_subset hsub
  have hdiff : (∑ x ∈ W, ∑ y ∈ W, fpair x y) - (∑ x ∈ W', ∑ y ∈ W', fpair x y) =
      (∑ x ∈ W', ∑ y ∈ D, fpair x y) + (∑ x ∈ D, ∑ y ∈ W', fpair x y) + (∑ x ∈ D, ∑ y ∈ D, fpair x y) := by
    rw [← hunion, Finset.sum_union hdisj]
    simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
    ring
  rw [hdiff]
  have hblk : ∀ (A B : Finset V), |∑ x ∈ A, ∑ y ∈ B, fpair x y| ≤ (A.card : ℝ) * (B.card : ℝ) * nsq φ := fun A B =>
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun x _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => hfbd x y)).trans (le_of_eq (by simp [mul_assoc]))
  have hcard : (W'.card : ℝ) + (D.card : ℝ) = (W.card : ℝ) := by
    have : W'.card + D.card = W.card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact_mod_cast this
  have htri : |(∑ x ∈ W', ∑ y ∈ D, fpair x y) + (∑ x ∈ D, ∑ y ∈ W', fpair x y) + (∑ x ∈ D, ∑ y ∈ D, fpair x y)| ≤
      |∑ x ∈ W', ∑ y ∈ D, fpair x y| + |∑ x ∈ D, ∑ y ∈ W', fpair x y| + |∑ x ∈ D, ∑ y ∈ D, fpair x y| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hW'0 : (0 : ℝ) ≤ (W'.card : ℝ) := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg _
  change _ ≤ 2 * (W.card : ℝ) * (D.card : ℝ) * nsq φ
  have h1 := hblk W' D; have h2 := hblk D W'; have h3 := hblk D D
  have hquad : ((W'.card : ℝ) * (D.card : ℝ) + (D.card : ℝ) * (W'.card : ℝ) + (D.card : ℝ) * (D.card : ℝ)) ≤
      2 * (W.card : ℝ) * (D.card : ℝ) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hquad hnsq
  linarith

private lemma tj_ensemble_of_state (d : Dim) (L : ℕ) [NeZero L] (hL : IsEvenTorusSize L)
    (h : ℕ) (hh : h ≤ torusSites d L)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    (hrange : LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) :
    ∃ (K : ℕ) (Φ : Fin K → TJConf (Site d.toNat L) → ℂ),
      (∀ k, SuppOn (fun η => (holes η).card = h) (Φ k)) ∧
      (∑ k, nsq (Φ k)) = 1 ∧
      (∀ J : ℝ, stateExpect (tJOp (torusGraph d.toNat L) J) ρ =
        ∑ k, qf (tjMat (stdSign _) (torusGraph d.toNat L) J) (Φ k)) ∧
      (∀ X : Finset (Site d.toNat L), holeSetProb ρ X = ∑ k, sqn (holeVec (Φ k) X)) ∧
      (∀ W : Finset (Site d.toNat L), stateExpect (boxSpinSq W) ρ = ∑ k, tjBoxSpinSq W (Φ k)) ∧
      (∀ W : Finset (Site d.toNat L), stateExpect (hasHoleOp W * boxSpinSq W) ρ =
        ∑ k, tjEventASpinSq W (Φ k)) ∧
      (∀ W : Finset (Site d.toNat L), stateExpect (hasHoleOp W) ρ = ∑ k, tjEventAProb W (Φ k)) := by
  let G := torusGraph d.toNat L
  have hbip := torus_bipartite d.toNat L hL.2
  obtain ⟨g, hg⟩ := exists_localGauge G hbip
  have hcard : Fintype.card (Site d.toNat L) = torusSites d L := by
    unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  haveI : FiniteDimensional ℂ (Fock (Site d.toNat L × Fin 2)) := inferInstance
  let b := hpos.isSymmetric.eigenvectorBasis rfl
  let ev : Fin (Module.finrank ℂ (Fock (Site d.toNat L × Fin 2))) → ℝ := hpos.isSymmetric.eigenvalues rfl
  have hev_nn : ∀ k, 0 ≤ ev k := fun k => by
    have h1 := hpos.re_inner_nonneg_right (b k)
    have h2 : ρ (b k) = (ev k : ℂ) • b k := hpos.isSymmetric.apply_eigenvectorBasis rfl k
    rw [h2, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k] at h1
    simpa using h1
  have hρ_eq : ρ = ∑ k, (ev k : ℂ) • pureOp (b k) := by
    apply LinearMap.ext; intro v
    have hv : v = ∑ k, ⟪b k, v⟫_ℂ • b k := (b.sum_repr' v).symm
    conv_lhs => rw [hv]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hpos.isSymmetric.apply_eigenvectorBasis rfl k]
    change ⟪b k, v⟫_ℂ • (ev k : ℂ) • b k = (ev k : ℂ) • (⟪b k, v⟫_ℂ • b k)
    exact smul_comm _ _ _
  have hmem : ∀ k, ev k ≠ 0 → b k ∈ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) := fun k hk => by
    have h1 : ρ (b k) = (ev k : ℂ) • b k := hpos.isSymmetric.apply_eigenvectorBasis rfl k
    have h2 : (ev k : ℂ) • b k ∈ LinearMap.range ρ := ⟨b k, h1⟩
    have h3 := hrange h2
    have h4 := Submodule.smul_mem _ ((ev k : ℂ)⁻¹) h3
    rwa [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hk), one_smul] at h4
  let ψ : Fin (Module.finrank ℂ (Fock (Site d.toNat L × Fin 2))) → Fock (Site d.toNat L × Fin 2) :=
    fun k => if ev k = 0 then 0 else (Real.sqrt (ev k) : ℂ) • b k
  have hψ_mem : ∀ k, ψ k ∈ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) := fun k => by
    dsimp only [ψ]; split_ifs with hk
    · exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (hmem k hk)
  have hρ_ψ : ρ = ∑ k, pureOp (ψ k) := by
    rw [hρ_eq]; refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [ψ]; split_ifs with hk
    · apply LinearMap.ext; intro v; simp [hk, pureOp]
    · apply LinearMap.ext; intro v
      change (ev k : ℂ) • (⟪b k, v⟫_ℂ • b k) =
        ⟪(Real.sqrt (ev k) : ℂ) • b k, v⟫_ℂ • ((Real.sqrt (ev k) : ℂ) • b k)
      rw [inner_smul_left, Complex.conj_ofReal, smul_smul, smul_smul]
      congr 1
      calc (ev k : ℂ) * ⟪b k, v⟫_ℂ = ((Real.sqrt (ev k) * Real.sqrt (ev k) : ℝ) : ℂ) * ⟪b k, v⟫_ℂ := by
            rw [Real.mul_self_sqrt (hev_nn k)]
        _ = (Real.sqrt (ev k) : ℂ) * ⟪b k, v⟫_ℂ * (Real.sqrt (ev k) : ℂ) := by push_cast; ring
  have hexp_sum : ∀ A : Module.End ℂ (Fock (Site d.toNat L × Fin 2)),
      stateExpect A ρ = ∑ k, expect A (ψ k) := fun A => by
    unfold stateExpect expect
    rw [hρ_ψ, Finset.mul_sum, map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [trace_pureOp]
  let Φ := fun k => gauged g (ψ k)
  refine ⟨_, Φ, fun k => suppOn_gauged (hcard ▸ hh) (hcard ▸ (Submodule.mem_inf.mp (hψ_mem k)).2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hexp_sum 1
    simp only [stateExpect, one_mul, htr, Complex.one_re] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [nsq_gauged hg.sq_one (Submodule.mem_inf.mp (hψ_mem k)).1]
    unfold expect; rw [Module.End.one_apply]
    simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) (ψ k)).symm
  · intro J
    rw [hexp_sum]
    exact Finset.sum_congr rfl fun k _ => expect_tJOp hg.toIsVacancyGauge J (Submodule.mem_inf.mp (hψ_mem k)).1
  · intro X
    have hbp : ∀ S : Finset (Site d.toNat L × Fin 2), basisProb ρ S = ∑ k, basisProb (pureOp (ψ k)) S := fun S => by
      unfold basisProb; rw [hρ_ψ, LinearMap.sum_apply, inner_sum, Complex.re_sum]
    unfold holeSetProb; simp_rw [hbp]
    have hsw : (∑ S : Finset (Site d.toNat L × Fin 2),
        if (Finset.univ.filter fun y : Site d.toNat L => (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S) = X
        then ∑ k, basisProb (pureOp (ψ k)) S else 0) =
        ∑ k, holeSetProb (pureOp (ψ k)) X := by
      have hite : ∀ S : Finset (Site d.toNat L × Fin 2),
          (if (Finset.univ.filter fun y : Site d.toNat L => (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S) = X
          then ∑ k, basisProb (pureOp (ψ k)) S else 0) =
          ∑ k, if (Finset.univ.filter fun y : Site d.toNat L => (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S) = X
            then basisProb (pureOp (ψ k)) S else 0 := fun S => by split_ifs <;> simp
      simp_rw [hite]; rw [Finset.sum_comm]; rfl
    rw [hsw]
    exact Finset.sum_congr rfl fun k _ => holeSetProb_pureOp_eq_tj hg.sq_one (Submodule.mem_inf.mp (hψ_mem k)).1 X
  · intro W; rw [hexp_sum]
    exact Finset.sum_congr rfl fun k _ => expect_boxSpinSq_eq_tj hg W (Submodule.mem_inf.mp (hψ_mem k)).1
  · intro W; rw [hexp_sum]
    exact Finset.sum_congr rfl fun k _ => expect_eventASpinSq_eq_tj hg W (Submodule.mem_inf.mp (hψ_mem k)).1
  · intro W; rw [hexp_sum]
    exact Finset.sum_congr rfl fun k _ => expect_hasHoleOp_eq_tj hg.sq_one W (Submodule.mem_inf.mp (hψ_mem k)).1

end TJBridge

/-! ## Module 5B (Part 1): Matrix Trace-Norm Helpers, Good-Site Cover, and Uniform DPP Bound -/

section TypicalWindowsCore

open HubbardCoexistence.Phys HubbardDoping.Spin HubbardDoping.Body
open HubbardTexture (TorMom)
open scoped Matrix

private lemma matTraceNorm_eq_sum_abs_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    Holes.matTraceNorm A = ∑ i : n, |hA.eigenvalues i| := by
  let U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  let d : n → ℝ := hA.eigenvalues
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hA_spec : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA.spectral_theorem
  let sgn : n → ℝ := fun i => if 0 ≤ d i then 1 else -1
  let S : Matrix n n ℂ := U * Matrix.diagonal (fun i => (sgn i : ℂ)) * Uᴴ
  have hS_unit : Sᴴ * S = 1 := by
    have hD_h : (Matrix.diagonal fun i : n => (sgn i : ℂ))ᴴ = Matrix.diagonal fun i => (sgn i : ℂ) := by
      ext i j; by_cases h : i = j <;> simp [Matrix.conjTranspose_apply, h, eq_comm]
    have hD2 : Matrix.diagonal (fun i : n => (sgn i : ℂ)) * Matrix.diagonal (fun i : n => (sgn i : ℂ)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j
      by_cases h : i = j
      · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, sgn]; split_ifs <;> norm_num
      · simp [h]
    have hSh : Sᴴ = S := by
      dsimp only [S]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_h, Matrix.mul_assoc]
    calc Sᴴ * S = U * Matrix.diagonal (fun i => (sgn i : ℂ)) * ((Uᴴ * U) * Matrix.diagonal (fun i => (sgn i : ℂ))) * Uᴴ := by
          rw [hSh]; dsimp only [S]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (sgn i : ℂ)) * Matrix.diagonal (fun i => (sgn i : ℂ))) * Uᴴ := by
          rw [hU_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hD2, Matrix.mul_one]
          simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hSA_eq : S * A = U * Matrix.diagonal (fun i => ((|d i| : ℝ) : ℂ)) * Uᴴ := by
    have hD : Matrix.diagonal (fun i : n => (sgn i : ℂ)) * Matrix.diagonal (fun i : n => (d i : ℂ)) =
        Matrix.diagonal (fun i : n => ((|d i| : ℝ) : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; dsimp only [sgn]
      split_ifs with h
      · rw [abs_of_nonneg h]; push_cast; ring
      · rw [abs_of_neg (not_le.mp h)]; push_cast; ring
    calc S * A = U * (Matrix.diagonal (fun i => (sgn i : ℂ)) *
          ((Uᴴ * U) * (Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ))) := by
          dsimp only [S]; rw [hA_spec]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (sgn i : ℂ)) * Matrix.diagonal (fun i => (d i : ℂ))) * Uᴴ := by
          rw [hU_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((|d i| : ℝ) : ℂ)) * Uᴴ := by rw [hD]
  have hSA_psd : (S * A).PosSemidef := by
    rw [hSA_eq]
    have hD_psd : (Matrix.diagonal fun i : n => ((|d i| : ℝ) : ℂ)).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]; intro i
      exact Complex.le_def.mpr ⟨by simp, by simp⟩
    exact hD_psd.mul_mul_conjTranspose_same U
  have hAA : (S * A)ᴴ * (S * A) = Aᴴ * A := by
    calc (S * A)ᴴ * (S * A) = Aᴴ * (Sᴴ * S) * A := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Aᴴ * A := by rw [hS_unit, Matrix.mul_one]
  have hnorm_eq : Holes.matTraceNorm A = Holes.matTraceNorm (S * A) := by
    unfold Holes.matTraceNorm; congr 1; ext i; congr 2; exact hAA.symm
  rw [hnorm_eq, Holes.matTraceNorm_of_posSemidef hSA_psd, hSA_eq, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, hU_mul, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  simp [d]

private lemma re_trace_proj_mul_le_matTraceNorm {n : Type*} [Fintype n] [DecidableEq n]
    {A P : Matrix n n ℂ} (hA : A.IsHermitian) (hPh : Pᴴ = P) (hPp : P * P = P) :
    |(P * A).trace.re| ≤ Holes.matTraceNorm A := by
  let U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  let d : n → ℝ := hA.eigenvalues
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hA_spec : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA.spectral_theorem
  have hP_psd : P.PosSemidef := by
    rw [show P = Pᴴ * P by rw [hPh, hPp]]; exact Matrix.posSemidef_conjTranspose_mul_self P
  have h1P_psd : (1 - P).PosSemidef := by
    have h1 : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPp]; abel
    rw [← h1]; exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  have hQ_psd : (Uᴴ * P * U).PosSemidef := hP_psd.conjTranspose_mul_mul_same U
  have h1Q_psd : (1 - Uᴴ * P * U).PosSemidef := by
    have heq : 1 - Uᴴ * P * U = Uᴴ * (1 - P) * U := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_mul]
    rw [heq]; exact h1P_psd.conjTranspose_mul_mul_same U
  have hdiag_bd : ∀ i : n, 0 ≤ ((Uᴴ * P * U) i i).re ∧ ((Uᴴ * P * U) i i).re ≤ 1 := fun i => by
    have h0 := hQ_psd.re_dotProduct_nonneg (Pi.single i (1 : ℂ))
    have h1 := h1Q_psd.re_dotProduct_nonneg (Pi.single i (1 : ℂ))
    have heval : ∀ M : Matrix n n ℂ, star (Pi.single i (1 : ℂ)) ⬝ᵥ M *ᵥ Pi.single i (1 : ℂ) = M i i := fun M => by
      rw [Matrix.mulVec_single, dotProduct, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [heval] at h0 h1
    simp only [RCLike.re_to_complex, Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re,
      Complex.one_re] at h0 h1
    exact ⟨h0, by linarith⟩
  have htr : (P * A).trace.re = ∑ i : n, ((Uᴴ * P * U) i i).re * d i := by
    have h1 : (P * A).trace = ((Uᴴ * P * U) * Matrix.diagonal (fun i => (d i : ℂ))).trace := by
      conv_lhs => rw [hA_spec]
      rw [show P * (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) =
        (P * U * Matrix.diagonal (fun i => (d i : ℂ))) * Uᴴ by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_mul_ofReal]
  rw [htr, matTraceNorm_eq_sum_abs_eigenvalues hA]
  calc |∑ i : n, ((Uᴴ * P * U) i i).re * d i|
      ≤ ∑ i : n, |((Uᴴ * P * U) i i).re * d i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : n, |d i| := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (hdiag_bd i).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hdiag_bd i).2

private lemma traceNorm_diag_mul_psd_sub {W : Type*} [Fintype W] [DecidableEq W]
    (γ : Matrix W W ℂ) (hγ : γ.PosSemidef) (d : W → ℝ) (hd : ∀ y, 0 ≤ d y ∧ d y ≤ 1) :
    let B : Matrix W W ℂ := Matrix.diagonal fun y => ((1 - d y : ℝ) : ℂ)
    Holes.matTraceNorm (γ - B * γ * B) ≤
      2 * Real.sqrt γ.trace.re * Real.sqrt (∑ y : W, d y ^ 2 * (γ y y).re) := by
  intro B
  let D : Matrix W W ℂ := Matrix.diagonal fun y => (d y : ℂ)
  have hBD : B + D = 1 := by
    ext i j; by_cases h : i = j
    · subst h; simp [B, D]
    · simp [B, D, h]
  have hsplit : γ - B * γ * B = D * γ + B * γ * D := by
    have h1 : B = 1 - D := eq_sub_of_add_eq hBD
    rw [h1]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
  -- Spectral square root `R` of `γ`
  let U : Matrix W W ℂ := (hγ.isHermitian.eigenvectorUnitary : Matrix W W ℂ)
  let ev := hγ.isHermitian.eigenvalues
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hγ.isHermitian.eigenvectorUnitary
  let Ds : Matrix W W ℂ := Matrix.diagonal fun i => (Real.sqrt (ev i) : ℂ)
  let R : Matrix W W ℂ := U * Ds * Uᴴ
  have hRh : Rᴴ = R := by
    have hDh : Dsᴴ = Ds := by ext i j; by_cases h : i = j <;> simp [Ds, Matrix.conjTranspose_apply, h, eq_comm]
    dsimp only [R]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDh, Matrix.mul_assoc]
  have hRR : R * R = γ := by
    have hDs2 : Ds * Ds = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
      simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hγ.eigenvalues_nonneg i)]
    calc R * R = U * Ds * ((Uᴴ * U) * Ds) * Uᴴ := by dsimp only [R]; simp only [Matrix.mul_assoc]
      _ = U * (Ds * Ds) * Uᴴ := by rw [hU_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = γ := by
        rw [hDs2]
        simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hγ.isHermitian.spectral_theorem.symm
  have hHS_diag : ∀ (a : W → ℝ),
      Holes.matHSSq (Matrix.diagonal (fun y => (a y : ℂ)) * R) = ∑ y : W, a y ^ 2 * (γ y y).re := fun a => by
    let M := Matrix.diagonal (fun y => (a y : ℂ))
    have hMh : Mᴴ = M := by ext i j; by_cases h : i = j <;> simp [M, Matrix.conjTranspose_apply, h, eq_comm]
    have h1 : Holes.matHSSq (M * R) = ((M * R)ᴴ * (M * R)).trace.re := by
      unfold Holes.matHSSq; rw [Matrix.trace, Complex.re_sum]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1, Matrix.conjTranspose_mul, hRh, hMh]
    have h2 : (R * M * (M * R)).trace = (M * M * (R * R)).trace := by
      rw [show R * M * (M * R) = R * (M * M * R) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [h2, hRR]
    have hMM : M * M = Matrix.diagonal fun y => ((a y ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext y; push_cast; ring
    rw [hMM, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul]
  have hHS_R : Holes.matHS R = Real.sqrt γ.trace.re := by
    have h1 := hHS_diag (fun _ => 1)
    have hM1 : Matrix.diagonal (fun _ : W => ((1 : ℝ) : ℂ)) = 1 := by
      ext i j; by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [hM1, Matrix.one_mul] at h1
    unfold Holes.matHS; rw [h1, Matrix.trace, Complex.re_sum]
    congr 1; exact Finset.sum_congr rfl fun y _ => by simp
  have hHS_DR : Holes.matHS (D * R) = Real.sqrt (∑ y : W, d y ^ 2 * (γ y y).re) := by
    unfold Holes.matHS; rw [hHS_diag d]
  have hHS_RD : Holes.matHS (R * D) = Real.sqrt (∑ y : W, d y ^ 2 * (γ y y).re) := by
    have hDh : Dᴴ = D := by ext i j; by_cases h : i = j <;> simp [D, Matrix.conjTranspose_apply, h, eq_comm]
    have hct : (R * D)ᴴ = D * R := by rw [Matrix.conjTranspose_mul, hDh, hRh]
    have hsq : Holes.matHSSq (R * D) = Holes.matHSSq (D * R) := by
      rw [← hct]; unfold Holes.matHSSq; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [Matrix.conjTranspose_apply]
    unfold Holes.matHS; rw [hsq, hHS_diag d]
  have hdiag_nn : ∀ y : W, 0 ≤ (γ y y).re := fun y => by
    have h := hγ.re_dotProduct_nonneg (Pi.single y (1 : ℂ))
    have hv : star (Pi.single y (1 : ℂ)) ⬝ᵥ γ *ᵥ Pi.single y (1 : ℂ) = γ y y := by
      rw [Matrix.mulVec_single, dotProduct, Finset.sum_eq_single y]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ y) h
    simpa only [RCLike.re_to_complex, hv] using h
  have hHS_BR : Holes.matHS (B * R) ≤ Real.sqrt γ.trace.re := by
    unfold Holes.matHS; refine Real.sqrt_le_sqrt ?_
    rw [hHS_diag (fun y => 1 - d y), Matrix.trace, Complex.re_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have hle1 : (1 - d y) ^ 2 ≤ 1 := by nlinarith [hd y]
    simpa using mul_le_mul_of_nonneg_right hle1 (hdiag_nn y)
  rw [hsplit]
  calc Holes.matTraceNorm (D * γ + B * γ * D)
      ≤ Holes.matTraceNorm (D * γ) + Holes.matTraceNorm (B * γ * D) := Holes.matTraceNorm_add_le _ _
    _ = Holes.matTraceNorm ((D * R) * R) + Holes.matTraceNorm ((B * R) * (R * D)) := by
        rw [← hRR]; simp only [Matrix.mul_assoc]
    _ ≤ Holes.matHS (D * R) * Holes.matHS R + Holes.matHS (B * R) * Holes.matHS (R * D) :=
        add_le_add (Holes.matTraceNorm_mul_le_hs _ _) (Holes.matTraceNorm_mul_le_hs _ _)
    _ ≤ Real.sqrt (∑ y : W, d y ^ 2 * (γ y y).re) * Real.sqrt γ.trace.re +
        Real.sqrt γ.trace.re * Real.sqrt (∑ y : W, d y ^ 2 * (γ y y).re) := by
        rw [hHS_DR, hHS_R, hHS_RD]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hHS_BR (Real.sqrt_nonneg _))
    _ = 2 * Real.sqrt γ.trace.re * Real.sqrt (∑ y : W, d y ^ 2 * (γ y y).re) := by ring

/-- **Hook D-4 from `dual_windows`:** Sites lying in a unique box `boxPts (m α)` have `z α x ^ 2 = 1`,
the complement has cardinality `≤ ζ * N`, and `|z α y - z α x| ≤ d (ℓ R / 2 + 1) √ζ ε` on `W_ℓ(x)`. -/
private lemma good_sites_cover_props (d : Dim) (L : ℕ) [NeZero L]
    {ζ ε : ℝ} (hζ : 0 < ζ) (hε : 0 < ε)
    {nW : ℕ} (c : Fin nW → Site d.toNat L) (m : Fin nW → Fin d.toNat → ℕ)
    (z : Fin nW → Site d.toNat L → ℝ)
    (hsupp : ∀ α x, z α x ≠ 0 →
      ∃ u : Fin d.toNat → ℕ, (∀ j, 1 ≤ u j ∧ u j + 1 < m α j) ∧ x = torPt (c α) u)
    (hsq : ∀ x, ∑ α, z α x ^ 2 = 1)
    (hdiff : ∀ x a, ∑ α, (z α (x + Pi.single a 1) - z α x) ^ 2 ≤ ζ * ε ^ 2)
    (hQcov : (∑ α, ((boxPts (m α)).card : ℝ)) ≤ (1 + ζ) * (torusSites d L : ℝ)) :
    let inBox (α : Fin nW) (x : Site d.toNat L) : Prop := ∃ u ∈ boxPts (m α), x = torPt (c α) u
    let good : Finset (Site d.toNat L) := Finset.univ.filter fun x =>
      (Finset.univ.filter fun α => inBox α x).card = 1
    ((goodᶜ).card : ℝ) ≤ ζ * (torusSites d L : ℝ) ∧
    (∀ x ∈ good, ∃ α : Fin nW, z α x ^ 2 = 1 ∧ (∀ β, β ≠ α → z β x = 0)) ∧
    (∀ (α : Fin nW) (x y : Site d.toNat L) (s : ℝ), 0 ≤ s →
      (∀ j : Fin d.toNat, |(torusCoord (y j - x j) : ℝ)| ≤ s) →
      |z α y - z α x| ≤ d.toReal * s * (Real.sqrt ζ * ε)) := by
  intro inBox good
  have hcnt_ge1 : ∀ x : Site d.toNat L, 1 ≤ (Finset.univ.filter fun α => inBox α x).card := fun x => by
    by_contra h0
    have hemp : (Finset.univ.filter fun α => inBox α x) = ∅ := Finset.card_eq_zero.mp (by omega)
    have hzero : ∀ α : Fin nW, z α x = 0 := fun α => by
      by_contra hne
      obtain ⟨u, hu, hxu⟩ := hsupp α x hne
      have hu_mem : u ∈ boxPts (m α) := Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr (by have := hu j; omega)
      have hα : α ∈ Finset.univ.filter fun β => inBox β x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu_mem, hxu⟩
      rw [hemp] at hα; exact Finset.notMem_empty _ hα
    have h1 := hsq x
    simp [hzero] at h1
  have hsum_cnt : ∑ x : Site d.toNat L, ((Finset.univ.filter fun α => inBox α x).card : ℝ) ≤
      ∑ α : Fin nW, ((boxPts (m α)).card : ℝ) := by
    have h1 : ∑ x : Site d.toNat L, ((Finset.univ.filter fun α => inBox α x).card : ℝ) =
        ∑ α : Fin nW, ((Finset.univ.filter fun x : Site d.toNat L => inBox α x).card : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_comm
    rw [h1]
    refine Finset.sum_le_sum fun α _ => ?_
    have hsub : (Finset.univ.filter fun x : Site d.toNat L => inBox α x) ⊆ (boxPts (m α)).image (torPt (c α)) := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_image_of_mem _ hu
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcard_N : ((Finset.univ : Finset (Site d.toNat L)).card : ℝ) = (torusSites d L : ℝ) := by
    have hnat : (Finset.univ : Finset (Site d.toNat L)).card = torusSites d L := by
      rw [Finset.card_univ]; unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact_mod_cast hnat
  refine ⟨?_, ?_, ?_⟩
  · have hge2 : ∀ x ∈ goodᶜ, (1 : ℝ) ≤ ((Finset.univ.filter fun α => inBox α x).card : ℝ) - 1 := fun x hx => by
      have hne1 : (Finset.univ.filter fun α => inBox α x).card ≠ 1 := by
        simpa [good] using hx
      have hge1 := hcnt_ge1 x
      have h2 : (2 : ℝ) ≤ ((Finset.univ.filter fun α => inBox α x).card : ℝ) := by exact_mod_cast (by omega : 2 ≤ _)
      linarith
    calc ((goodᶜ).card : ℝ) = ∑ _x ∈ goodᶜ, (1 : ℝ) := by simp
      _ ≤ ∑ x ∈ goodᶜ, (((Finset.univ.filter fun α => inBox α x).card : ℝ) - 1) :=
          Finset.sum_le_sum hge2
      _ ≤ ∑ x : Site d.toNat L, (((Finset.univ.filter fun α => inBox α x).card : ℝ) - 1) :=
          Finset.sum_le_univ_sum_of_nonneg fun x => by
            have : (1 : ℝ) ≤ ((Finset.univ.filter fun α => inBox α x).card : ℝ) := by exact_mod_cast hcnt_ge1 x
            linarith
      _ = (∑ x : Site d.toNat L, ((Finset.univ.filter fun α => inBox α x).card : ℝ)) - (torusSites d L : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_N]
      _ ≤ (1 + ζ) * (torusSites d L : ℝ) - (torusSites d L : ℝ) := by linarith [hsum_cnt.trans hQcov]
      _ = ζ * (torusSites d L : ℝ) := by ring
  · intro x hx
    have hcard1 : (Finset.univ.filter fun α => inBox α x).card = 1 := (Finset.mem_filter.mp hx).2
    obtain ⟨α, hαeq⟩ := Finset.card_eq_one.mp hcard1
    have hother : ∀ β, β ≠ α → z β x = 0 := fun β hβα => by
      by_contra hne
      obtain ⟨u, hu, hxu⟩ := hsupp β x hne
      have hu_mem : u ∈ boxPts (m β) := Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr (by have := hu j; omega)
      have hmem : β ∈ Finset.univ.filter fun γ => inBox γ x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu_mem, hxu⟩
      rw [hαeq, Finset.mem_singleton] at hmem; exact hβα hmem
    refine ⟨α, ?_, hother⟩
    have h1 := hsq x
    rw [Finset.sum_eq_single α] at h1
    · exact h1
    · intro β _ hβα; rw [hother β hβα, zero_pow two_ne_zero]
    · intro h; exact absurd (Finset.mem_univ α) h
  · intro α x y s hs hbd
    have hstep1 : ∀ (w : Site d.toNat L) (a : Fin d.toNat),
        |z α (w + Pi.single a 1) - z α w| ≤ Real.sqrt ζ * ε := fun w a => by
      have hsq_le : (z α (w + Pi.single a 1) - z α w) ^ 2 ≤ (Real.sqrt ζ * ε) ^ 2 := by
        calc (z α (w + Pi.single a 1) - z α w) ^ 2
            ≤ ∑ β : Fin nW, (z β (w + Pi.single a 1) - z β w) ^ 2 :=
              Finset.single_le_sum (f := fun β : Fin nW => (z β (w + Pi.single a 1) - z β w) ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ α)
          _ ≤ ζ * ε ^ 2 := hdiff w a
          _ = (Real.sqrt ζ * ε) ^ 2 := by rw [mul_pow, Real.sq_sqrt hζ.le]
      exact abs_le_of_sq_le_sq hsq_le (by positivity)
    have hstep_nat : ∀ (w : Site d.toNat L) (a : Fin d.toNat) (k : ℕ),
        |z α (w + Pi.single a (k : ZMod L)) - z α w| ≤ (k : ℝ) * (Real.sqrt ζ * ε) := by
      intro w a k; induction k with
      | zero => simp
      | succ k ih =>
        have hadd : w + Pi.single a (((k + 1 : ℕ) : ZMod L)) =
            (w + Pi.single a (k : ZMod L)) + Pi.single a 1 := by
          rw [add_assoc, ← Pi.single_add]; push_cast; rfl
        rw [hadd]
        have htri : |z α ((w + Pi.single a (k : ZMod L)) + Pi.single a 1) - z α w| ≤
            |z α ((w + Pi.single a (k : ZMod L)) + Pi.single a 1) - z α (w + Pi.single a (k : ZMod L))| +
            |z α (w + Pi.single a (k : ZMod L)) - z α w| := abs_sub_le _ _ _
        have h1 := hstep1 (w + Pi.single a (k : ZMod L)) a
        push_cast; linarith
    have hstep_int : ∀ (w : Site d.toNat L) (a : Fin d.toNat) (k : ℤ),
        |z α (w + Pi.single a (k : ZMod L)) - z α w| ≤ |(k : ℝ)| * (Real.sqrt ζ * ε) := by
      intro w a k
      rcases Int.natAbs_eq k with hk | hk
      · have hk' : (k : ZMod L) = (k.natAbs : ZMod L) := by
          conv_lhs => rw [hk]
          simp
        have hkr : |(k : ℝ)| = (k.natAbs : ℝ) := by
          conv_lhs => rw [hk]
          simp
        rw [hk', hkr]; exact hstep_nat w a k.natAbs
      · have hsub : w = (w + Pi.single a (k : ZMod L)) + Pi.single a (k.natAbs : ZMod L) := by
          rw [add_assoc, ← Pi.single_add]
          have hk' : (k : ZMod L) = -((k.natAbs : ℕ) : ZMod L) := by
            conv_lhs => rw [hk]
            simp
          have h0 : (k : ZMod L) + (k.natAbs : ZMod L) = 0 := by rw [hk']; ring
          rw [h0, Pi.single_zero, add_zero]
        have hkr : |(k : ℝ)| = (k.natAbs : ℝ) := by
          conv_lhs => rw [hk]
          rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        rw [hkr, abs_sub_comm]
        nth_rw 1 [hsub]
        exact hstep_nat (w + Pi.single a (k : ZMod L)) a k.natAbs
    -- Telescoping over coordinates `0, ..., d.toNat`
    let stepV (r : ℕ) : Site d.toNat L := fun j =>
      if j.1 < r then y j else x j
    have hstep0 : stepV 0 = x := by funext j; simp [stepV]
    have hstepD : stepV d.toNat = y := by funext j; simp [stepV, j.2]
    have htel : ∀ r : ℕ, r ≤ d.toNat →
        |z α (stepV r) - z α x| ≤ (r : ℝ) * s * (Real.sqrt ζ * ε) := by
      intro r; induction r with
      | zero => intro _; rw [hstep0, sub_self, abs_zero]; simp
      | succ r ih =>
        intro hr
        let a : Fin d.toNat := ⟨r, hr⟩
        have hnext : stepV (r + 1) = stepV r + Pi.single a ((torusCoord (y a - x a) : ℤ) : ZMod L) := by
          funext j; simp only [stepV, Pi.add_apply]
          by_cases hja : j = a
          · subst hja
            simp only [a, Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, Pi.single_eq_same,
              torusCoord_cast]
            ring
          · have hjne : j.1 ≠ r := fun h => hja (Fin.ext h)
            have hiff : (j.1 < r + 1) ↔ (j.1 < r) := by omega
            simp only [Pi.single_eq_of_ne hja, add_zero, hiff]
        have htri : |z α (stepV (r + 1)) - z α x| ≤
            |z α (stepV (r + 1)) - z α (stepV r)| + |z α (stepV r) - z α x| := abs_sub_le _ _ _
        have h1 : |z α (stepV (r + 1)) - z α (stepV r)| ≤ s * (Real.sqrt ζ * ε) := by
          rw [hnext]
          exact (hstep_int (stepV r) a _).trans (mul_le_mul_of_nonneg_right (hbd a) (by positivity))
        have h2 := ih (by omega)
        push_cast; linarith
    have hfinal := htel d.toNat le_rfl
    rw [hstepD] at hfinal
    have hd_eq : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
    rwa [hd_eq] at hfinal

/-- **Uniform quantitative wrapper around `qfPointLaw_fermi_tendsto_dpp`:**
For any fixed bounded continuous `F` and tolerance `ε > 0`, there exist `δ_ρ, R₀, M₀ > 0` such that
whenever `R ≥ R₀`, `L ≥ M₀ R`, and `|R^d ρ_F - ϱ(m)| ≤ δ_ρ`, the lattice Fermi-sea `qfPointLaw`
expectation of `F` is within `ε` of `∫ F dμ_dpp`. -/
private lemma qfPointLaw_uniform_dpp (d : Dim) (m ℓ : ℝ) (hm : 0 < m) (hℓ : 0 < ℓ)
    (μ_dpp : ProbabilityMeasure (PointConfig d.toNat ℓ)) (hμ_dpp : IsDeterminantalProcess d m ℓ μ_dpp)
    (F : BoundedContinuousFunction (PointConfig d.toNat ℓ) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ_ρ R₀ M₀ : ℝ), 0 < δ_ρ ∧ 0 < R₀ ∧ 0 < M₀ ∧
      ∀ (L : ℕ) [NeZero L] (R : ℝ) (hR : 0 < R) (n₀ s₀ : ℕ),
        1 ≤ n₀ → 1 ≤ s₀ → R₀ ≤ R → M₀ * R ≤ (L : ℝ) →
        |R ^ d.toNat * fermiRho d n₀ s₀ (m * R ^ (-2 : ℤ)) - fermiDensity d m| ≤ δ_ρ →
        |∫ ξ, F ξ ∂(qfPointLaw d L R ℓ hR
            (fermiMat d L R ℓ n₀ s₀ (m * R ^ (-2 : ℤ)))
            (fermiMat_posSemidef_and_le_one d L R ℓ n₀ s₀ (m * R ^ (-2 : ℤ))).1
            (fermiMat_posSemidef_and_le_one d L R ℓ n₀ s₀ (m * R ^ (-2 : ℤ))).2 : Measure _) -
          ∫ ξ, F ξ ∂(μ_dpp : Measure _)| ≤ ε := by
  by_contra hnot
  push Not at hnot
  have hseq : ∀ k : ℕ, ∃ (L : ℕ) (_ : NeZero L) (R : ℝ) (hR : 0 < R) (n₀ s₀ : ℕ),
      1 ≤ n₀ ∧ 1 ≤ s₀ ∧ ((k : ℝ) + 1) ≤ R ∧ ((k : ℝ) + 1) * R ≤ (L : ℝ) ∧
      |R ^ d.toNat * fermiRho d n₀ s₀ (m * R ^ (-2 : ℤ)) - fermiDensity d m| ≤ 1 / ((k : ℝ) + 1) ∧
      ε < |∫ ξ, F ξ ∂(qfPointLaw d L R ℓ hR
          (fermiMat d L R ℓ n₀ s₀ (m * R ^ (-2 : ℤ)))
          (fermiMat_posSemidef_and_le_one d L R ℓ n₀ s₀ (m * R ^ (-2 : ℤ))).1
          (fermiMat_posSemidef_and_le_one d L R ℓ n₀ s₀ (m * R ^ (-2 : ℤ))).2 : Measure _) -
        ∫ ξ, F ξ ∂(μ_dpp : Measure _)| := fun k => by
    obtain ⟨L, hLnz, R, hR, n₀, s₀, hn, hs, hRge, hLge, hrho, hbad⟩ :=
      hnot (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((k : ℝ) + 1) (by positivity) (by positivity) (by positivity)
    exact ⟨L, hLnz, R, hR, n₀, s₀, hn, hs, hRge, hLge, hrho, hbad⟩
  choose LSeq hLnzSeq RSeq hRposSeq n₀Seq s₀Seq hnSeq hsSeq hRge hLge hrhoSeq hbadSeq using hseq
  letI : ∀ k, NeZero (LSeq k) := hLnzSeq
  have hR_top : Tendsto RSeq atTop atTop :=
    Filter.tendsto_atTop_mono hRge (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hLR_top : Tendsto (fun k => (LSeq k : ℝ) / RSeq k) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k => (le_div_iff₀ (hRposSeq k)).mpr (hLge k))
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hrho_lim : Tendsto (fun k => (RSeq k) ^ d.toNat * fermiRho d (n₀Seq k) (s₀Seq k) (m * (RSeq k) ^ (-2 : ℤ)))
      atTop (𝓝 (fermiDensity d m)) := by
    have hdiff : Tendsto (fun k => (RSeq k) ^ d.toNat * fermiRho d (n₀Seq k) (s₀Seq k) (m * (RSeq k) ^ (-2 : ℤ)) -
        fermiDensity d m) atTop (𝓝 0) :=
      squeeze_zero_norm (a := fun k : ℕ => 1 / ((k : ℝ) + 1))
        (fun k => by simpa [Real.norm_eq_abs] using hrhoSeq k)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using hdiff.add (tendsto_const_nhds (x := fermiDensity d m))
  have htend := qfPointLaw_fermi_tendsto_dpp d m ℓ hm hℓ μ_dpp hμ_dpp LSeq RSeq hRposSeq n₀Seq s₀Seq
    hnSeq hsSeq hR_top hLR_top hrho_lim
  have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) F
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hint ε hε
  have hk' := hk k le_rfl
  rw [Real.dist_eq] at hk'
  exact not_lt_of_ge hk'.le (hbadSeq k)

/-- Fourier kernel `F_hat(z) = ∫_{TorMom d} e^{i z·p} F(p) dp`. -/
private def fermiHat (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) (z : Fin d.toNat → ℤ) : ℂ :=
  ∫ p : TorMom d.toNat, (UnitAddTorus.mFourier z p : ℂ) * ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)

/-- Matrix `FP ((w, c), (u, a)) = F_hat(w - u) * rankOneProj (χ u) c a` on `Ω_α × Fin 2`. -/
private def fermiProjMat (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ)
    (Ω_α : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ) :
    Matrix (↥Ω_α × Fin 2) (↥Ω_α × Fin 2) ℂ :=
  Matrix.of fun ⟨w, c⟩ ⟨u, a⟩ => fermiHat d n₀ s₀ μ (w.1 - u.1) * rankOneProj (χ u.1) c a

/-- Column-wise momentum-space `L^2` error `‖(Γ - F P) e_u‖_2^2`. -/
private def colErrSq (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ)
    (Ω_α : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (Γ : Matrix (↥Ω_α × Fin 2) (↥Ω_α × Fin 2) ℂ) (u : ↥Ω_α) : ℝ :=
  ∑ a : Fin 2, ∑ c : Fin 2, ∫ p : TorMom d.toNat,
    ‖(∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * Γ (v, c) (u, a)) -
      ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) * (UnitAddTorus.mFourier (-u.1) p : ℂ) *
        rankOneProj (χ u.1) c a‖ ^ 2

private lemma fermiInd_sq (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) (p : TorMom d.toNat) :
    fermiInd d n₀ s₀ μ p * fermiInd d n₀ s₀ μ p = fermiInd d n₀ s₀ μ p := by
  unfold fermiInd; split_ifs <;> norm_num

private lemma star_mFourier {d : ℕ} (k : Fin d → ℤ) (p : TorMom d) :
    star (UnitAddTorus.mFourier k p : ℂ) = (UnitAddTorus.mFourier (-k) p : ℂ) := by
  rw [Complex.star_def, ← UnitAddTorus.mFourier_neg]

private lemma fermiInd_mul_one_sub (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) (p : TorMom d.toNat) :
    fermiInd d n₀ s₀ μ p * (1 - fermiInd d n₀ s₀ μ p) = 0 := by
  unfold fermiInd; split_ifs <;> norm_num

private lemma hsDistSq_parseval_bounds (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ)
    (Ω_α : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ u ∈ Ω_α, ∑ a : Fin 2, ‖χ u a‖ ^ 2 = 1)
    (Γ : Matrix (↥Ω_α × Fin 2) (↥Ω_α × Fin 2) ℂ) (hΓ : IsAdmissibleGamma Ω_α χ Γ) :
    (∀ u : ↥Ω_α, 0 ≤ colErrSq d n₀ s₀ μ Ω_α χ Γ u) ∧
    (∑ u : ↥Ω_α, colErrSq d n₀ s₀ μ Ω_α χ Γ u = hsDistSq d n₀ s₀ μ Ω_α χ Γ) ∧
    (∀ u : ↥Ω_α, ∑ w : ↥Ω_α, ∑ c : Fin 2, ∑ a : Fin 2,
        ‖Γ (w, c) (u, a) - fermiProjMat d n₀ s₀ μ Ω_α χ (w, c) (u, a)‖ ^ 2 ≤
      colErrSq d n₀ s₀ μ Ω_α χ Γ u) ∧
    (∀ u : ↥Ω_α, ∑ a : Fin 2, (Γ (u, a) (u, a)).re ≤
      ∑ a : Fin 2, ((Γ - Γ * Γ) (u, a) (u, a)).re +
        2 * colErrSq d n₀ s₀ μ Ω_α χ Γ u + 2 * fermiRho d n₀ s₀ μ) := by
  have hF_meas : Measurable (fermiInd d n₀ s₀ μ) := fermiInd_measurable d n₀ s₀ μ
  have hF_bd : ∀ p, 0 ≤ fermiInd d n₀ s₀ μ p ∧ fermiInd d n₀ s₀ μ p ≤ 1 := fermiInd_bounds d n₀ s₀ μ
  have hΓh : Γᴴ = Γ := hΓ.1.isHermitian.eq
  have hΓ_sym : ∀ (x y : ↥Ω_α) (i j : Fin 2), Γ (y, j) (x, i) = star (Γ (x, i) (y, j)) := fun x y i j => by
    have := congrFun (congrFun hΓh (y, j)) (x, i); simpa [Matrix.conjTranspose_apply] using this.symm
  -- Helper: integrability of bounded measurable functions on `TorMom d.toNat`
  have hint_bd : ∀ (g : TorMom d.toNat → ℂ) (C : ℝ), Measurable g → (∀ p, ‖g p‖ ≤ C) →
      Integrable g volume := fun g C hgm hgb =>
    (integrable_const C).mono' hgm.aestronglyMeasurable (Eventually.of_forall hgb)
  have hint_bdR : ∀ (g : TorMom d.toNat → ℝ) (C : ℝ), Measurable g → (∀ p, ‖g p‖ ≤ C) →
      Integrable g volume := fun g C hgm hgb =>
    (integrable_const C).mono' hgm.aestronglyMeasurable (Eventually.of_forall hgb)
  -- For any matrix `M` on `Ω_α × Fin 2` with `Mᴴ = M`, `∑_{u,a,c} ‖∑_v e^{-iv·p} M(v,c)(u,a)‖^2 = Re ∑_{x,y,c} e^{i(y-x)·p} (M*M)(x,c)(y,c)`
  have hparseval_pt : ∀ (M : Matrix (↥Ω_α × Fin 2) (↥Ω_α × Fin 2) ℂ), Mᴴ = M → ∀ p : TorMom d.toNat,
      (∑ u : ↥Ω_α, ∑ a : Fin 2, ∑ c : Fin 2,
        ‖∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * M (v, c) (u, a)‖ ^ 2) =
      (∑ x : ↥Ω_α, ∑ y : ↥Ω_α, ∑ c : Fin 2,
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (M * M) (x, c) (y, c)).re := by
    intro M hMh p
    have hMsym : ∀ (x y : ↥Ω_α) (i j : Fin 2), M (y, j) (x, i) = star (M (x, i) (y, j)) := fun x y i j => by
      have := congrFun (congrFun hMh (y, j)) (x, i); simpa [Matrix.conjTranspose_apply] using this.symm
    have hnorm : ∀ (u : ↥Ω_α) (a c : Fin 2),
        ‖∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * M (v, c) (u, a)‖ ^ 2 =
        (∑ x : ↥Ω_α, ∑ y : ↥Ω_α, (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) *
          (M (x, c) (u, a) * M (u, a) (y, c))).re := fun u a c => by
      have hc : ((‖∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * M (v, c) (u, a)‖ ^ 2 : ℝ) : ℂ) =
          ∑ x : ↥Ω_α, ∑ y : ↥Ω_α, (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) *
            (M (x, c) (u, a) * M (u, a) (y, c)) := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, ← Complex.star_def, ← hMsym y u c a, star_mFourier, neg_neg,
          ← mul_assoc, mul_right_comm (UnitAddTorus.mFourier (-x.1) p : ℂ), ← UnitAddTorus.mFourier_add,
          show -x.1 + y.1 = y.1 - x.1 by abel]
        ring
      exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re hc)
    simp_rw [hnorm, ← Complex.re_sum]
    congr 1
    trans ∑ x : ↥Ω_α, ∑ y : ↥Ω_α, ∑ c : Fin 2,
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) *
          ∑ u : ↥Ω_α, ∑ a : Fin 2, M (x, c) (u, a) * M (u, a) (y, c)
    · simp_rw [Finset.mul_sum]
      let T : ↥Ω_α → Fin 2 → Fin 2 → ↥Ω_α → ↥Ω_α → ℂ := fun u a c x y =>
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (M (x, c) (u, a) * M (u, a) (y, c))
      change ∑ u, ∑ a, ∑ c, ∑ x, ∑ y, T u a c x y = ∑ x, ∑ y, ∑ c, ∑ u, ∑ a, T u a c x y
      calc ∑ u, ∑ a, ∑ c, ∑ x, ∑ y, T u a c x y
          = ∑ u, ∑ a, ∑ x, ∑ y, ∑ c, T u a c x y := Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun a _ =>
                (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)).trans
                  (Finset.sum_congr rfl fun x _ => Finset.sum_comm)
        _ = ∑ u, ∑ x, ∑ y, ∑ c, ∑ a, T u a c x y := Finset.sum_congr rfl fun u _ =>
              (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)).trans
                (Finset.sum_congr rfl fun x _ => (Finset.sum_comm).trans
                  (Finset.sum_congr rfl fun y _ => Finset.sum_comm))
        _ = ∑ x, ∑ y, ∑ c, ∑ u, ∑ a, T u a c x y :=
              (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)).trans
                (Finset.sum_congr rfl fun x _ => (Finset.sum_comm).trans
                  (Finset.sum_congr rfl fun y _ => Finset.sum_comm))
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c _ => ?_
      congr 1; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  -- Part 1: nonnegativity of `colErrSq`
  have h1 : ∀ u : ↥Ω_α, 0 ≤ colErrSq d n₀ s₀ μ Ω_α χ Γ u := fun u =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => integral_nonneg fun _ => sq_nonneg _
  -- Integrability of each `‖g_{u,a,c}(p)‖^2`
  have hmeas_g : ∀ (u : ↥Ω_α) (a c : Fin 2), Measurable fun p : TorMom d.toNat =>
      (∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * Γ (v, c) (u, a)) -
        ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) * (UnitAddTorus.mFourier (-u.1) p : ℂ) *
          rankOneProj (χ u.1) c a := fun u a c =>
    (Finset.measurable_sum _ fun v _ => (UnitAddTorus.mFourier _).continuous.measurable.mul measurable_const).sub
      (((Complex.continuous_ofReal.measurable.comp hF_meas).mul (UnitAddTorus.mFourier _).continuous.measurable).mul measurable_const)
  have hbd_g : ∀ (u : ↥Ω_α) (a c : Fin 2), ∃ C : ℝ, ∀ p : TorMom d.toNat,
      ‖(∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * Γ (v, c) (u, a)) -
        ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) * (UnitAddTorus.mFourier (-u.1) p : ℂ) *
          rankOneProj (χ u.1) c a‖ ≤ C := fun u a c =>
    ⟨(∑ v : ↥Ω_α, ‖Γ (v, c) (u, a)‖) + ‖rankOneProj (χ u.1) c a‖, fun p => by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
        rw [norm_mul, mF_norm', one_mul]
      · rw [norm_mul, norm_mul, mF_norm', mul_one, Complex.norm_real, Real.norm_of_nonneg (hF_bd p).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hF_bd p).2⟩
  have hint_g2 : ∀ (u : ↥Ω_α) (a c : Fin 2), Integrable (fun p : TorMom d.toNat =>
      ‖(∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * Γ (v, c) (u, a)) -
        ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) * (UnitAddTorus.mFourier (-u.1) p : ℂ) *
          rankOneProj (χ u.1) c a‖ ^ 2) volume := fun u a c => by
    obtain ⟨C, hC⟩ := hbd_g u a c
    exact hint_bdR _ (max 0 C ^ 2) ((hmeas_g u a c).norm.pow_const 2) fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hC p).trans (le_max_right 0 C)) 2
  -- Part 2: `∑ u, colErrSq u = hsDistSq`
  have h2 : ∑ u : ↥Ω_α, colErrSq d n₀ s₀ μ Ω_α χ Γ u = hsDistSq d n₀ s₀ μ Ω_α χ Γ := by
    unfold colErrSq
    have hpt_eq : ∀ p : TorMom d.toNat,
        (∑ u : ↥Ω_α, ∑ a : Fin 2, ∑ c : Fin 2,
          ‖(∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * Γ (v, c) (u, a)) -
            ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) * (UnitAddTorus.mFourier (-u.1) p : ℂ) *
              rankOneProj (χ u.1) c a‖ ^ 2) =
        (1 - fermiInd d n₀ s₀ μ p) *
          (∑ x : ↥Ω_α, ∑ y : ↥Ω_α, ∑ c : Fin 2,
            (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (Γ * Γ) (x, c) (y, c)).re +
        fermiInd d n₀ s₀ μ p *
          (∑ x : ↥Ω_α, ∑ y : ↥Ω_α, ∑ c : Fin 2,
            (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) *
              ((projMat Ω_α χ - Γ) * (projMat Ω_α χ - Γ)) (x, c) (y, c)).re := fun p => by
      have hPh : (projMat Ω_α χ - Γ)ᴴ = projMat Ω_α χ - Γ := by
        rw [Matrix.conjTranspose_sub, hΓh]; congr 1
        ext ⟨x, i⟩ ⟨y, j⟩
        simp only [Matrix.conjTranspose_apply, projMat, Matrix.of_apply, rankOneProj]
        by_cases hxy : y = x
        · subst hxy; simp [star_mul', mul_comm]
        · simp [hxy, Ne.symm hxy]
      unfold fermiInd; split_ifs with hlt
      · simp only [sub_self, zero_mul, zero_add, one_mul, Complex.ofReal_one]
        rw [← hparseval_pt (projMat Ω_α χ - Γ) hPh p]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        have hsub : (∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * (projMat Ω_α χ - Γ) (v, c) (u, a)) =
            -((∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * Γ (v, c) (u, a)) -
              (UnitAddTorus.mFourier (-u.1) p : ℂ) * rankOneProj (χ u.1) c a) := by
          have hPsum : ∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * projMat Ω_α χ (v, c) (u, a) =
              (UnitAddTorus.mFourier (-u.1) p : ℂ) * rankOneProj (χ u.1) c a := by
            rw [Finset.sum_eq_single u]
            · simp [projMat]
            · intro v _ hvu; simp [projMat, hvu]
            · intro h; exact absurd (Finset.mem_univ u) h
          simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, hPsum]; ring
        rw [hsub, norm_neg]
      · simp only [sub_zero, one_mul, zero_mul, add_zero, Complex.ofReal_zero, sub_zero]
        exact hparseval_pt Γ hΓh p
    have hker_int : ∀ (M : Matrix (↥Ω_α × Fin 2) (↥Ω_α × Fin 2) ℂ) (f : TorMom d.toNat → ℝ),
        Measurable f → (∀ p, |f p| ≤ 1) →
        Integrable (fun p : TorMom d.toNat => f p *
          (∑ x : ↥Ω_α, ∑ y : ↥Ω_α, ∑ c : Fin 2,
            (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * M (x, c) (y, c)).re) volume := fun M f hfm hfb => by
      have hc : Continuous fun p : TorMom d.toNat =>
          (∑ x : ↥Ω_α, ∑ y : ↥Ω_α, ∑ c : Fin 2,
            (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * M (x, c) (y, c)).re :=
        Complex.continuous_re.comp (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
          continuous_finsetSum _ fun _ _ => (UnitAddTorus.mFourier _).continuous.mul continuous_const)
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      exact hint_bdR _ (max 0 C) (hfm.mul hc.measurable) fun p => by
        rw [norm_mul, Real.norm_eq_abs]
        exact (mul_le_mul (hfb p) ((hC p (Set.mem_univ p)).trans (le_max_right 0 C))
          (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hsum_eq : (∫ p : TorMom d.toNat, ∑ u : ↥Ω_α, ∑ a : Fin 2, ∑ c : Fin 2,
          ‖(∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * Γ (v, c) (u, a)) -
            ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) * (UnitAddTorus.mFourier (-u.1) p : ℂ) *
              rankOneProj (χ u.1) c a‖ ^ 2) =
        ∑ u : ↥Ω_α, ∑ a : Fin 2, ∑ c : Fin 2, ∫ p : TorMom d.toNat,
          ‖(∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * Γ (v, c) (u, a)) -
            ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) * (UnitAddTorus.mFourier (-u.1) p : ℂ) *
              rankOneProj (χ u.1) c a‖ ^ 2 := by
      rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun a _ =>
        integrable_finsetSum _ fun c _ => hint_g2 u a c]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun c _ => hint_g2 u a c]
      refine Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun c _ => hint_g2 u a c
    rw [← hsum_eq]
    simp_rw [hpt_eq]
    rw [integral_add
      (hker_int (Γ * Γ) (fun p => 1 - fermiInd d n₀ s₀ μ p) (measurable_const.sub hF_meas)
        (fun p => by rw [abs_of_nonneg (by linarith [(hF_bd p).2])]; linarith [(hF_bd p).1]))
      (hker_int ((projMat Ω_α χ - Γ) * (projMat Ω_α χ - Γ)) (fermiInd d n₀ s₀ μ) hF_meas
        (fun p => by rw [abs_of_nonneg (hF_bd p).1]; exact (hF_bd p).2))]
    rfl
  -- Part 3: Bessel inequality for `(w, c, a)` entries
  have h3 : ∀ u : ↥Ω_α, ∑ w : ↥Ω_α, ∑ c : Fin 2, ∑ a : Fin 2,
      ‖Γ (w, c) (u, a) - fermiProjMat d n₀ s₀ μ Ω_α χ (w, c) (u, a)‖ ^ 2 ≤
      colErrSq d n₀ s₀ μ Ω_α χ Γ u := by
    intro u
    unfold colErrSq
    have hcomm : (∑ w : ↥Ω_α, ∑ c : Fin 2, ∑ a : Fin 2,
          ‖Γ (w, c) (u, a) - fermiProjMat d n₀ s₀ μ Ω_α χ (w, c) (u, a)‖ ^ 2) =
        ∑ a : Fin 2, ∑ c : Fin 2, ∑ w : ↥Ω_α,
          ‖Γ (w, c) (u, a) - fermiProjMat d n₀ s₀ μ Ω_α χ (w, c) (u, a)‖ ^ 2 := by
      trans ∑ c : Fin 2, ∑ w : ↥Ω_α, ∑ a : Fin 2,
          ‖Γ (w, c) (u, a) - fermiProjMat d n₀ s₀ μ Ω_α χ (w, c) (u, a)‖ ^ 2
      · exact Finset.sum_comm
      · trans ∑ c : Fin 2, ∑ a : Fin 2, ∑ w : ↥Ω_α,
            ‖Γ (w, c) (u, a) - fermiProjMat d n₀ s₀ μ Ω_α χ (w, c) (u, a)‖ ^ 2
        · exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
        · exact Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => ?_
    let g : TorMom d.toNat → ℂ := fun p =>
      (∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * Γ (v, c) (u, a)) -
        ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) * (UnitAddTorus.mFourier (-u.1) p : ℂ) *
          rankOneProj (χ u.1) c a
    let coeff (w : ↥Ω_α) : ℂ := Γ (w, c) (u, a) - fermiProjMat d n₀ s₀ μ Ω_α χ (w, c) (u, a)
    have hcoeff_int : ∀ w : ↥Ω_α, ∫ p : TorMom d.toNat, (UnitAddTorus.mFourier w.1 p : ℂ) * g p = coeff w := fun w => by
      have hi1 : Integrable (fun p : TorMom d.toNat => ∑ v : ↥Ω_α,
          (UnitAddTorus.mFourier (w.1 - v.1) p : ℂ) * Γ (v, c) (u, a)) volume :=
        integrable_finsetSum _ fun v _ =>
          ((UnitAddTorus.mFourier _).continuous.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun p : TorMom d.toNat =>
          (UnitAddTorus.mFourier (w.1 - u.1) p : ℂ) * ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) *
            rankOneProj (χ u.1) c a) volume :=
        hint_bd _ ‖rankOneProj (χ u.1) c a‖
          (((UnitAddTorus.mFourier _).continuous.measurable.mul
            (Complex.continuous_ofReal.measurable.comp hF_meas)).mul measurable_const) fun p => by
          rw [norm_mul, norm_mul, mF_norm', one_mul, Complex.norm_real, Real.norm_of_nonneg (hF_bd p).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hF_bd p).2
      have hpt : ∀ p : TorMom d.toNat, (UnitAddTorus.mFourier w.1 p : ℂ) * g p =
          (∑ v : ↥Ω_α, (UnitAddTorus.mFourier (w.1 - v.1) p : ℂ) * Γ (v, c) (u, a)) -
          (UnitAddTorus.mFourier (w.1 - u.1) p : ℂ) * ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) *
            rankOneProj (χ u.1) c a := fun p => by
        dsimp only [g]; rw [mul_sub, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun v _ => ?_
          rw [← mul_assoc, ← UnitAddTorus.mFourier_add, sub_eq_add_neg]
        · rw [show (UnitAddTorus.mFourier (w.1 - u.1) p : ℂ) =
              (UnitAddTorus.mFourier w.1 p : ℂ) * (UnitAddTorus.mFourier (-u.1) p : ℂ) by
              rw [← UnitAddTorus.mFourier_add, sub_eq_add_neg]]; ring
      simp_rw [hpt]
      have hi_each : ∀ v : ↥Ω_α, Integrable (fun p : TorMom d.toNat =>
          (UnitAddTorus.mFourier (w.1 - v.1) p : ℂ) * Γ (v, c) (u, a)) volume := fun v =>
        ((UnitAddTorus.mFourier (w.1 - v.1)).continuous.mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_sub hi1 hi2, integral_finsetSum _ fun v _ => hi_each v, integral_mul_const]
      have hs1 : ∑ v : ↥Ω_α, (∫ p : TorMom d.toNat, (UnitAddTorus.mFourier (w.1 - v.1) p : ℂ) * Γ (v, c) (u, a)) =
          Γ (w, c) (u, a) := by
        have hterm : ∀ v : ↥Ω_α, (∫ p : TorMom d.toNat, (UnitAddTorus.mFourier (w.1 - v.1) p : ℂ) * Γ (v, c) (u, a)) =
            if v = w then Γ (w, c) (u, a) else 0 := fun v => by
          rw [integral_mul_const, mF_int_ite]
          by_cases hvw : v = w
          · subst hvw; simp
          · have hne : w.1 - v.1 ≠ 0 := fun h => hvw (Subtype.ext (sub_eq_zero.mp h).symm)
            simp [hne, hvw]
        simp_rw [hterm]; simp
      rw [hs1]; rfl
    -- Bessel inequality `0 ≤ ∫ ‖g - ∑ w, coeff w * mFourier(-w.1)‖^2 = ∫ ‖g‖^2 - ∑ w, ‖coeff w‖^2`
    let proj : TorMom d.toNat → ℂ := fun p => ∑ w : ↥Ω_α, coeff w * (UnitAddTorus.mFourier (-w.1) p : ℂ)
    have hproj_cont : Continuous proj :=
      continuous_finsetSum _ fun _ _ => continuous_const.mul (UnitAddTorus.mFourier _).continuous
    have hnn : 0 ≤ ∫ p : TorMom d.toNat, ‖g p - proj p‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hnorm_exp : ∀ p : TorMom d.toNat, ‖g p - proj p‖ ^ 2 =
        ‖g p‖ ^ 2 - 2 * (star (proj p) * g p).re + ‖proj p‖ ^ 2 := fun p => by
      rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm]
      congr 1; simp [Complex.mul_re]; ring
    have hcross_int : (∫ p : TorMom d.toNat, (star (proj p) * g p).re) = ∑ w : ↥Ω_α, ‖coeff w‖ ^ 2 := by
      have hpt : ∀ p : TorMom d.toNat, star (proj p) * g p =
          ∑ w : ↥Ω_α, star (coeff w) * ((UnitAddTorus.mFourier w.1 p : ℂ) * g p) := fun p => by
        dsimp only [proj]; rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [star_mul', star_mFourier, neg_neg]; ring
      obtain ⟨Cg, hCg⟩ := hbd_g u a c
      have hint_w : ∀ w : ↥Ω_α, Integrable (fun p : TorMom d.toNat =>
          star (coeff w) * ((UnitAddTorus.mFourier w.1 p : ℂ) * g p)) volume := fun w =>
        hint_bd _ (‖coeff w‖ * max 0 Cg)
          (measurable_const.mul ((UnitAddTorus.mFourier _).continuous.measurable.mul (hmeas_g u a c))) fun p => by
          rw [norm_mul, norm_mul, norm_star, mF_norm', one_mul]
          exact mul_le_mul_of_nonneg_left ((hCg p).trans (le_max_right 0 Cg)) (norm_nonneg _)
      have hre := Complex.reCLM.integral_comp_comm (integrable_finsetSum Finset.univ fun w _ => hint_w w)
      have hre' : (∫ p : TorMom d.toNat, (star (proj p) * g p).re) =
          (∫ p : TorMom d.toNat, ∑ w : ↥Ω_α, star (coeff w) * ((UnitAddTorus.mFourier w.1 p : ℂ) * g p)).re := by
        simp_rw [hpt]; exact hre
      rw [hre', integral_finsetSum _ fun w _ => hint_w w, Complex.re_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [integral_const_mul, hcoeff_int w, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hproj_sq : (∫ p : TorMom d.toNat, ‖proj p‖ ^ 2) = ∑ w : ↥Ω_α, ‖coeff w‖ ^ 2 := by
      have hpt : ∀ p : TorMom d.toNat, ‖proj p‖ ^ 2 =
          (∑ w : ↥Ω_α, ∑ w' : ↥Ω_α, (UnitAddTorus.mFourier (w'.1 - w.1) p : ℂ) * (coeff w * star (coeff w'))).re := fun p => by
        have hc : ((‖proj p‖ ^ 2 : ℝ) : ℂ) = ∑ w : ↥Ω_α, ∑ w' : ↥Ω_α,
            (UnitAddTorus.mFourier (w'.1 - w.1) p : ℂ) * (coeff w * star (coeff w')) := by
          dsimp only [proj]; rw [Complex.ofReal_pow, ← Complex.mul_conj', Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w' _ => ?_
          rw [map_mul, ← Complex.star_def, star_mFourier, neg_neg,
            show (UnitAddTorus.mFourier (w'.1 - w.1) p : ℂ) =
              (UnitAddTorus.mFourier (-w.1) p : ℂ) * (UnitAddTorus.mFourier w'.1 p : ℂ) by
              rw [← UnitAddTorus.mFourier_add]; congr 1; abel]
          ring
        exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re hc)
      have hint_p : ∀ (w w' : ↥Ω_α), Integrable (fun p : TorMom d.toNat =>
          (UnitAddTorus.mFourier (w'.1 - w.1) p : ℂ) * (coeff w * star (coeff w'))) volume := fun w w' =>
        ((UnitAddTorus.mFourier _).continuous.mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simp_rw [hpt]
      have hre := Complex.reCLM.integral_comp_comm (integrable_finsetSum Finset.univ fun w _ =>
        integrable_finsetSum Finset.univ fun w' _ => hint_p w w')
      rw [show (∫ p : TorMom d.toNat, (∑ w : ↥Ω_α, ∑ w' : ↥Ω_α,
          (UnitAddTorus.mFourier (w'.1 - w.1) p : ℂ) * (coeff w * star (coeff w'))).re) =
          (∫ p : TorMom d.toNat, ∑ w : ↥Ω_α, ∑ w' : ↥Ω_α,
          (UnitAddTorus.mFourier (w'.1 - w.1) p : ℂ) * (coeff w * star (coeff w'))).re from hre]
      rw [integral_finsetSum _ fun w _ => integrable_finsetSum _ fun w' _ => hint_p w w', Complex.re_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [integral_finsetSum _ fun w' _ => hint_p w w', Complex.re_sum]
      rw [Finset.sum_eq_single w]
      · rw [sub_self, integral_mul_const, mF_int_ite, ite_eq_left rfl, one_mul,
          Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      · intro w' _ hne
        rw [integral_mul_const, mF_int_ite, ite_eq_right (fun h => hne (Subtype.ext (sub_eq_zero.mp h))),
          zero_mul, Complex.zero_re]
      · intro h; exact absurd (Finset.mem_univ w) h
    have hint_cross : Integrable (fun p : TorMom d.toNat => 2 * (star (proj p) * g p).re) volume := by
      obtain ⟨Cg, hCg⟩ := hbd_g u a c
      obtain ⟨Cp, hCp⟩ := isCompact_univ.exists_bound_of_continuousOn hproj_cont.continuousOn
      exact hint_bdR _ (2 * (max 0 Cp * max 0 Cg))
        (measurable_const.mul (Complex.continuous_re.measurable.comp
          ((Complex.continuous_conj.measurable.comp hproj_cont.measurable).mul (hmeas_g u a c)))) fun p => by
        rw [norm_mul, Real.norm_ofNat, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) zero_le_two
        rw [norm_mul, norm_star]
        exact mul_le_mul ((hCp p (Set.mem_univ p)).trans (le_max_right 0 Cp))
          ((hCg p).trans (le_max_right 0 Cg)) (norm_nonneg _) (le_max_left 0 Cp)
    have hint_psq : Integrable (fun p : TorMom d.toNat => ‖proj p‖ ^ 2) volume :=
      (hproj_cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [hnorm_exp] at hnn
    have hadd_int : (∫ p : TorMom d.toNat, ‖g p‖ ^ 2 - 2 * (star (proj p) * g p).re + ‖proj p‖ ^ 2) =
        (∫ p : TorMom d.toNat, ‖g p‖ ^ 2) - 2 * (∫ p : TorMom d.toNat, (star (proj p) * g p).re) +
          (∫ p : TorMom d.toNat, ‖proj p‖ ^ 2) := by
      have h1 := integral_add ((hint_g2 u a c).sub hint_cross) hint_psq
      have h2 := integral_sub (hint_g2 u a c) hint_cross
      rw [integral_const_mul] at h2
      have h2' : (∫ p : TorMom d.toNat, ((fun p => ‖g p‖ ^ 2) - (fun p => 2 * (star (proj p) * g p).re)) p) =
          (∫ p : TorMom d.toNat, ‖g p‖ ^ 2) - 2 * (∫ p : TorMom d.toNat, (star (proj p) * g p).re) := h2
      change (∫ p, ((fun p => ‖g p‖ ^ 2) - (fun p => 2 * (star (proj p) * g p).re)) p + ‖proj p‖ ^ 2) = _
      rw [h1, h2']
    rw [hadd_int, hcross_int, hproj_sq] at hnn
    linarith
  -- Part 4: `∑ a, (Γ(u,a)(u,a)).re ≤ ∑ a, ((Γ - Γ^2)(u,a)(u,a)).re + 2 * colErrSq u + 2 * fermiRho`
  have h4 : ∀ u : ↥Ω_α, ∑ a : Fin 2, (Γ (u, a) (u, a)).re ≤
      ∑ a : Fin 2, ((Γ - Γ * Γ) (u, a) (u, a)).re +
        2 * colErrSq d n₀ s₀ μ Ω_α χ Γ u + 2 * fermiRho d n₀ s₀ μ := by
    intro u
    have hsplit : ∑ a : Fin 2, (Γ (u, a) (u, a)).re =
        ∑ a : Fin 2, ((Γ - Γ * Γ) (u, a) (u, a)).re + ∑ a : Fin 2, ((Γ * Γ) (u, a) (u, a)).re := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by simp [Matrix.sub_apply]
    rw [hsplit]
    have hgg : ∀ a : Fin 2, ((Γ * Γ) (u, a) (u, a)).re =
        ∑ c : Fin 2, ∫ p : TorMom d.toNat,
          ‖∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * Γ (v, c) (u, a)‖ ^ 2 := fun a => by
      have h1 : ((Γ * Γ) (u, a) (u, a)).re = ∑ c : Fin 2, ∑ v : ↥Ω_α, ‖Γ (v, c) (u, a)‖ ^ 2 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Complex.re_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hΓ_sym v u c a, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [h1]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hpt : ∀ p : TorMom d.toNat, ‖∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * Γ (v, c) (u, a)‖ ^ 2 =
          (∑ v : ↥Ω_α, ∑ v' : ↥Ω_α, (UnitAddTorus.mFourier (v'.1 - v.1) p : ℂ) *
            (Γ (v, c) (u, a) * star (Γ (v', c) (u, a)))).re := fun p => by
        have hc : ((‖∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * Γ (v, c) (u, a)‖ ^ 2 : ℝ) : ℂ) =
            ∑ v : ↥Ω_α, ∑ v' : ↥Ω_α, (UnitAddTorus.mFourier (v'.1 - v.1) p : ℂ) *
              (Γ (v, c) (u, a) * star (Γ (v', c) (u, a))) := by
          rw [Complex.ofReal_pow, ← Complex.mul_conj', Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v' _ => ?_
          rw [map_mul, ← Complex.star_def, star_mFourier, neg_neg,
            show (UnitAddTorus.mFourier (v'.1 - v.1) p : ℂ) =
              (UnitAddTorus.mFourier (-v.1) p : ℂ) * (UnitAddTorus.mFourier v'.1 p : ℂ) by
              rw [← UnitAddTorus.mFourier_add]; congr 1; abel]
          ring
        exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re hc)
      have hint_v : ∀ v v' : ↥Ω_α, Integrable (fun p : TorMom d.toNat =>
          (UnitAddTorus.mFourier (v'.1 - v.1) p : ℂ) * (Γ (v, c) (u, a) * star (Γ (v', c) (u, a)))) volume := fun _ _ =>
        ((UnitAddTorus.mFourier _).continuous.mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simp_rw [hpt]
      have hre := Complex.reCLM.integral_comp_comm (integrable_finsetSum Finset.univ fun v _ =>
        integrable_finsetSum Finset.univ fun v' _ => hint_v v v')
      rw [show (∫ p : TorMom d.toNat, (∑ v : ↥Ω_α, ∑ v' : ↥Ω_α,
          (UnitAddTorus.mFourier (v'.1 - v.1) p : ℂ) * (Γ (v, c) (u, a) * star (Γ (v', c) (u, a)))).re) =
          (∫ p : TorMom d.toNat, ∑ v : ↥Ω_α, ∑ v' : ↥Ω_α,
          (UnitAddTorus.mFourier (v'.1 - v.1) p : ℂ) * (Γ (v, c) (u, a) * star (Γ (v', c) (u, a)))).re from hre]
      rw [integral_finsetSum _ fun v _ => integrable_finsetSum _ fun v' _ => hint_v v v', Complex.re_sum]
      symm
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [integral_finsetSum _ fun v' _ => hint_v v v', Complex.re_sum, Finset.sum_eq_single v]
      · rw [sub_self, integral_mul_const, mF_int_ite, ite_eq_left rfl, one_mul,
          Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      · intro v' _ hne
        rw [integral_mul_const, mF_int_ite, ite_eq_right (fun h => hne (Subtype.ext (sub_eq_zero.mp h))),
          zero_mul, Complex.zero_re]
      · intro h; exact absurd (Finset.mem_univ v) h
    have hle_pt : ∀ (a c : Fin 2) (p : TorMom d.toNat),
        ‖∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * Γ (v, c) (u, a)‖ ^ 2 ≤
        2 * ‖(∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * Γ (v, c) (u, a)) -
            ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) * (UnitAddTorus.mFourier (-u.1) p : ℂ) *
              rankOneProj (χ u.1) c a‖ ^ 2 +
        2 * (fermiInd d n₀ s₀ μ p * ‖rankOneProj (χ u.1) c a‖ ^ 2) := fun a c p => by
      set x := ∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * Γ (v, c) (u, a)
      set y := ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) * (UnitAddTorus.mFourier (-u.1) p : ℂ) * rankOneProj (χ u.1) c a
      have hy : ‖y‖ ^ 2 = fermiInd d n₀ s₀ μ p * ‖rankOneProj (χ u.1) c a‖ ^ 2 := by
        dsimp only [y]
        rw [norm_mul, norm_mul, mF_norm', mul_one, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (hF_bd p).1, sq, fermiInd_sq]
      have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
      have hsq : ‖x‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
        nlinarith [sq_nonneg (‖x - y‖ - ‖y‖), norm_nonneg x, norm_nonneg (x - y), norm_nonneg y]
      rwa [hy] at hsq
    have hPnorm : ∑ a : Fin 2, ∑ c : Fin 2, ‖rankOneProj (χ u.1) c a‖ ^ 2 = 1 := by
      simp only [rankOneProj, Matrix.of_apply, norm_mul, norm_star, mul_pow, ← Finset.sum_mul,
        hχ u.1 u.2, one_mul]
    have hsum_gg : ∑ a : Fin 2, ((Γ * Γ) (u, a) (u, a)).re ≤
        2 * colErrSq d n₀ s₀ μ Ω_α χ Γ u + 2 * fermiRho d n₀ s₀ μ := by
      simp_rw [hgg]
      have hle_ac : ∀ a c : Fin 2,
          (∫ p : TorMom d.toNat, ‖∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * Γ (v, c) (u, a)‖ ^ 2) ≤
          2 * (∫ p : TorMom d.toNat,
            ‖(∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * Γ (v, c) (u, a)) -
              ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) * (UnitAddTorus.mFourier (-u.1) p : ℂ) *
                rankOneProj (χ u.1) c a‖ ^ 2) +
          2 * (fermiRho d n₀ s₀ μ * ‖rankOneProj (χ u.1) c a‖ ^ 2) := fun a c => by
        have hintL : Integrable (fun p : TorMom d.toNat =>
            ‖∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * Γ (v, c) (u, a)‖ ^ 2) volume :=
          ((continuous_finsetSum _ fun _ _ => (UnitAddTorus.mFourier _).continuous.mul continuous_const).norm.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hintR2 : Integrable (fun p : TorMom d.toNat =>
            2 * (fermiInd d n₀ s₀ μ p * ‖rankOneProj (χ u.1) c a‖ ^ 2)) volume :=
          hint_bdR _ (2 * ‖rankOneProj (χ u.1) c a‖ ^ 2)
            (measurable_const.mul (hF_meas.mul measurable_const)) fun p => by
            rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (mul_nonneg (hF_bd p).1 (sq_nonneg _)))]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (hF_bd p).2) zero_le_two
        refine (integral_mono hintL (((hint_g2 u a c).const_mul 2).add hintR2) (hle_pt a c)).trans (le_of_eq ?_)
        have hadd := integral_add ((hint_g2 u a c).const_mul 2) hintR2
        rw [integral_const_mul, integral_const_mul, integral_mul_const] at hadd
        exact hadd
      calc ∑ a : Fin 2, ∑ c : Fin 2, ∫ p : TorMom d.toNat,
              ‖∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * Γ (v, c) (u, a)‖ ^ 2
          ≤ ∑ a : Fin 2, ∑ c : Fin 2, (2 * (∫ p : TorMom d.toNat,
              ‖(∑ v : ↥Ω_α, (UnitAddTorus.mFourier (-v.1) p : ℂ) * Γ (v, c) (u, a)) -
                ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) * (UnitAddTorus.mFourier (-u.1) p : ℂ) *
                  rankOneProj (χ u.1) c a‖ ^ 2) +
            2 * (fermiRho d n₀ s₀ μ * ‖rankOneProj (χ u.1) c a‖ ^ 2)) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => hle_ac a c
        _ = 2 * colErrSq d n₀ s₀ μ Ω_α χ Γ u +
            2 * fermiRho d n₀ s₀ μ * ∑ a : Fin 2, ∑ c : Fin 2, ‖rankOneProj (χ u.1) c a‖ ^ 2 := by
            unfold colErrSq; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        _ = 2 * colErrSq d n₀ s₀ μ Ω_α χ Γ u + 2 * fermiRho d n₀ s₀ μ := by rw [hPnorm, mul_one]
    linarith
  exact ⟨h1, h2, h3, h4⟩

section
attribute [local instance] instMeasureSpaceUnitAddCircle
private lemma hasSum_mFourier_sq_inst {d : ℕ} (v : (Fin d → UnitAddCircle) → ℂ) (hv : MemLp v 2 volume) :
    HasSum (fun z : Fin d → ℤ => ‖∫ p, (UnitAddTorus.mFourier z p : ℂ) * v p‖ ^ 2)
      (∫ p, ‖v p‖ ^ 2) := by
  let F : Lp ℂ 2 (volume : Measure (Fin d → UnitAddCircle)) := hv.toLp v
  have hF : ∀ᵐ p, F p = v p := hv.coeFn_toLp
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff F
  have e1 : ∫ p, ‖F p‖ ^ 2 = ∫ p, ‖v p‖ ^ 2 := by
    refine integral_congr_ae ?_; filter_upwards [hF] with p hp; rw [hp]
  have e2 : ∀ z : Fin d → ℤ, UnitAddTorus.mFourierCoeff F (-z) =
      ∫ p, (UnitAddTorus.mFourier z p : ℂ) * v p := fun z => by
    rw [UnitAddTorus.mFourierCoeff, neg_neg]
    refine integral_congr_ae ?_; filter_upwards [hF] with p hp; rw [hp, smul_eq_mul]
  have h3 := (Equiv.neg (Fin d → ℤ)).hasSum_iff.mpr h
  rw [e1] at h3
  convert h3 using 1
  funext z; rw [Function.comp_apply, Equiv.neg_apply, e2 z]
end

/-- **Parseval identity for `fermiHat` on `TorMom d`:** `∑'_z ‖fermiHat z‖^2 = fermiRho`. -/
private lemma hasSum_fermiHat_sq (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) :
    HasSum (fun z : Fin d.toNat → ℤ => ‖fermiHat d n₀ s₀ μ z‖ ^ 2) (fermiRho d n₀ s₀ μ) := by
  have hms : (AddCircle.measureSpace 1 : MeasureSpace UnitAddCircle) = instMeasureSpaceUnitAddCircle := by
    have h : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle :=
      (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).trans (by rw [ENNReal.ofReal_one, one_smul])
    exact congrArg (fun μ : Measure UnitAddCircle => (⟨μ⟩ : MeasureSpace UnitAddCircle)) h
  have hF_meas := fermiInd_measurable d n₀ s₀ μ
  have hF_bd := fermiInd_bounds d n₀ s₀ μ
  let u : TorMom d.toNat → ℂ := fun p => ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)
  have hu_norm : ∀ p, ‖u p‖ ^ 2 = fermiInd d n₀ s₀ μ p := fun p => by
    dsimp only [u]
    rw [Complex.norm_real, Real.norm_of_nonneg (hF_bd p).1, sq, fermiInd_sq]
  have hu_int : Integrable (fun p : TorMom d.toNat => ‖u p‖ ^ 2) volume := by
    simp_rw [hu_norm]
    exact (integrable_const (1 : ℝ)).mono' hF_meas.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (hF_bd p).1]; exact (hF_bd p).2)
  have hu_L2 : MemLp u 2 volume :=
    (memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.measurable.comp hF_meas).aestronglyMeasurable).mpr hu_int
  have hgen : ∀ (I : MeasureSpace UnitAddCircle), I = instMeasureSpaceUnitAddCircle →
      letI := I
      ∀ (v : (Fin d.toNat → UnitAddCircle) → ℂ), MemLp v 2 volume →
        HasSum (fun z : Fin d.toNat → ℤ => ‖∫ p, (UnitAddTorus.mFourier z p : ℂ) * v p‖ ^ 2)
          (∫ p, ‖v p‖ ^ 2) := by
    intro I hI; subst hI; exact hasSum_mFourier_sq_inst
  have hres := hgen (AddCircle.measureSpace 1) hms u hu_L2
  have heq : (∫ p : TorMom d.toNat, ‖u p‖ ^ 2) = fermiRho d n₀ s₀ μ := by
    simp_rw [hu_norm]; rfl
  rwa [heq] at hres

set_option maxHeartbeats 800000 in
/-- **Window trace-norm comparison `P_W Γ P_Wᴴ` vs `F_W` (Section 4.2, eqs. (4.3)–(4.4)):**
Combines `P_W (Γ - Γ^2) P_Wᴴ`, `‖(P_W Γ)(P_W Γ)ᴴ - Y Yᴴ‖₁`, and PSD `F_W - Y Yᴴ` tail + alignment bound. -/
private lemma traceNorm_window_gamma_sub_fermiMat (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ)
    (Ω_α : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ u ∈ Ω_α, ∑ a : Fin 2, ‖χ u a‖ ^ 2 = 1)
    (Γ : Matrix (↥Ω_α × Fin 2) (↥Ω_α × Fin 2) ℂ) (hΓ : IsAdmissibleGamma Ω_α χ Γ)
    {W : Type} [Fintype W] [DecidableEq W]
    (pos : W → (Fin d.toNat → ℤ)) (hpos_inj : Function.Injective pos) (u₀ : ↥Ω_α)
    (r_cut : ℝ) (S_near : Finset (Fin d.toNat → ℤ))
    (hnear : ∀ (y : W) (v : Fin d.toNat → ℤ),
      (∑ j : Fin d.toNat, ((pos y j - v j : ℤ) : ℝ) ^ 2 < r_cut ^ 2) → v - u₀.1 ∈ S_near) :
    let P_W : Matrix W (↥Ω_α × Fin 2) ℂ :=
      Matrix.of fun y ⟨w, c⟩ => if w.1 = pos y then star (χ u₀.1 c) else 0
    let F_W : Matrix W W ℂ := Matrix.of fun y y' => fermiHat d n₀ s₀ μ (pos y - pos y')
    let FP := fermiProjMat d n₀ s₀ μ Ω_α χ
    let Y : Matrix W (↥Ω_α × Fin 2) ℂ := P_W * FP
    Holes.matTraceNorm (P_W * Γ * P_Wᴴ - Y * Yᴴ) ≤
      (P_W * (Γ - Γ * Γ) * P_Wᴴ).trace.re +
        (Real.sqrt (P_W * Γ * P_Wᴴ).trace.re + Real.sqrt ((Fintype.card W : ℝ) * fermiRho d n₀ s₀ μ)) *
          Real.sqrt (∑ y : W, ∑ w : ↥Ω_α, if w.1 = pos y then
            ∑ u : ↥Ω_α, ∑ c : Fin 2, ∑ a : Fin 2, ‖Γ (w, c) (u, a) - FP (w, c) (u, a)‖ ^ 2 else 0) ∧
    Holes.matTraceNorm (F_W - Y * Yᴴ) ≤
      2 * Real.sqrt ((Fintype.card W : ℝ) * fermiRho d n₀ s₀ μ) *
          Real.sqrt ((Finset.univ.filter fun y : W => pos y ∉ Ω_α).card * fermiRho d n₀ s₀ μ) +
        (Finset.univ.filter fun y : W => pos y ∉ Ω_α).card * fermiRho d n₀ s₀ μ +
      (Fintype.card W : ℝ) * (∑' z : Fin d.toNat → ℤ,
        if r_cut ^ 2 ≤ ∑ j : Fin d.toNat, ((z j : ℤ) : ℝ) ^ 2 then ‖fermiHat d n₀ s₀ μ z‖ ^ 2 else 0) +
      fermiRho d n₀ s₀ μ * ∑ Δ ∈ S_near, ∑ a : Fin 3,
        (magField Ω_α χ (u₀.1 + Δ) a - magField Ω_α χ u₀.1 a) ^ 2 := by
  intro P_W F_W FP Y
  have hF_meas := fermiInd_measurable d n₀ s₀ μ
  have hF_bd := fermiInd_bounds d n₀ s₀ μ
  have hρ_nn : 0 ≤ fermiRho d n₀ s₀ μ := integral_nonneg fun p => (hF_bd p).1
  -- Step 1: `Γ - Γ * Γ` is PSD (from `0 ≤ Γ ≤ projMat Ω_α χ ≤ 1`)
  have h1Γ_psd : (1 - Γ).PosSemidef := by
    have hP_h : (projMat Ω_α χ)ᴴ = projMat Ω_α χ := by
      ext ⟨x, i⟩ ⟨y, j⟩
      simp only [Matrix.conjTranspose_apply, projMat, Matrix.of_apply, rankOneProj]
      by_cases hxy : y = x
      · subst hxy; simp [star_mul', mul_comm]
      · simp [hxy, Ne.symm hxy]
    have hP_sq : projMat Ω_α χ * projMat Ω_α χ = projMat Ω_α χ := by
      ext ⟨x, i⟩ ⟨y, j⟩
      simp only [Matrix.mul_apply, projMat, Matrix.of_apply, rankOneProj, Fintype.sum_prod_type]
      by_cases hxy : x = y
      · subst hxy
        rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte]
          have hunit : ∑ b : Fin 2, star (χ x.1 b) * χ x.1 b = 1 := by
            have h1 := hχ x.1 x.2
            have h2 : ∑ b : Fin 2, star (χ x.1 b) * χ x.1 b = ((∑ b : Fin 2, ‖χ x.1 b‖ ^ 2 : ℝ) : ℂ) := by
              push_cast; refine Finset.sum_congr rfl fun b _ => by rw [Complex.star_def, Complex.conj_mul']
            rw [h2, h1, Complex.ofReal_one]
          calc ∑ b : Fin 2, χ x.1 i * star (χ x.1 b) * (χ x.1 b * star (χ x.1 j))
              = χ x.1 i * star (χ x.1 j) * ∑ b : Fin 2, star (χ x.1 b) * χ x.1 b := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
            _ = χ x.1 i * star (χ x.1 j) := by rw [hunit, mul_one]
        · intro z _ hzx; simp [hzx.symm]
        · intro h; exact absurd (Finset.mem_univ x) h
      · simp only [hxy, ↓reduceIte]
        refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases hxz : x = z
        · subst hxz; simp [hxy]
        · simp [hxz]
    have h1P : (1 - projMat Ω_α χ).PosSemidef := by
      have h1 : (1 - projMat Ω_α χ)ᴴ * (1 - projMat Ω_α χ) = 1 - projMat Ω_α χ := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_h]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP_sq]; abel
      rw [← h1]; exact Matrix.posSemidef_conjTranspose_mul_self (1 - projMat Ω_α χ)
    have heq : 1 - Γ = (1 - projMat Ω_α χ) + (projMat Ω_α χ - Γ) := by abel
    rw [heq]; exact h1P.add hΓ.2
  have hΓsub_psd : (Γ - Γ * Γ).PosSemidef := by
    have heq : Γ - Γ * Γ = Γ * (1 - Γ) * Γ + (1 - Γ) * Γ * (1 - Γ) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]; abel
    rw [heq]
    have h1 : (Γ * (1 - Γ) * Γ).PosSemidef := by
      have h := h1Γ_psd.conjTranspose_mul_mul_same Γ; rwa [hΓ.1.isHermitian.eq] at h
    have h2 : ((1 - Γ) * Γ * (1 - Γ)).PosSemidef := by
      have h := hΓ.1.conjTranspose_mul_mul_same (1 - Γ); rwa [h1Γ_psd.isHermitian.eq] at h
    exact h1.add h2
  -- Step 2: Entry formula for `Y` and `Y * Yᴴ`
  have hY_apply : ∀ (y : W) (u : ↥Ω_α) (a : Fin 2),
      Y y (u, a) = if pos y ∈ Ω_α then
        (star (χ u₀.1) ⬝ᵥ χ u.1) * fermiHat d n₀ s₀ μ (pos y - u.1) * star (χ u.1 a) else 0 := fun y u a => by
    dsimp only [Y, P_W, FP, fermiProjMat]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hmem : pos y ∈ Ω_α
    · rw [ite_eq_left hmem, Finset.sum_eq_single ⟨pos y, hmem⟩]
      · simp only [Matrix.of_apply, ↓reduceIte, rankOneProj, dotProduct, Pi.star_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => by ring
      · intro w _ hne; refine Finset.sum_eq_zero fun c _ => ?_
        have hw : w.1 ≠ pos y := fun h => hne (Subtype.ext h)
        simp [hw]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hmem]
      refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun c _ => ?_
      have hw : w.1 ≠ pos y := fun h => hmem (h ▸ w.2)
      simp [hw]
  have hYYh_apply : ∀ (y y' : W), (Y * Yᴴ) y y' =
      if pos y ∈ Ω_α ∧ pos y' ∈ Ω_α then
        ∑ u : ↥Ω_α, ((‖star (χ u₀.1) ⬝ᵥ χ u.1‖ ^ 2 : ℝ) : ℂ) *
          fermiHat d n₀ s₀ μ (pos y - u.1) * star (fermiHat d n₀ s₀ μ (pos y' - u.1)) else 0 := fun y y' => by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Matrix.conjTranspose_apply, hY_apply]
    by_cases h : pos y ∈ Ω_α ∧ pos y' ∈ Ω_α
    · rw [ite_eq_left h]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [h.1, h.2, ↓reduceIte]
      have hunit : ∑ a : Fin 2, star (χ u.1 a) * χ u.1 a = 1 := by
        have h1 := hχ u.1 u.2
        have h2 : ∑ a : Fin 2, star (χ u.1 a) * χ u.1 a = ((∑ a : Fin 2, ‖χ u.1 a‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; refine Finset.sum_congr rfl fun a _ => by rw [Complex.star_def, Complex.conj_mul']
        rw [h2, h1, Complex.ofReal_one]
      have hdot : (star (χ u₀.1) ⬝ᵥ χ u.1) * star (star (χ u₀.1) ⬝ᵥ χ u.1) =
          ((‖star (χ u₀.1) ⬝ᵥ χ u.1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      calc ∑ a : Fin 2, ((star (χ u₀.1) ⬝ᵥ χ u.1) * fermiHat d n₀ s₀ μ (pos y - u.1) * star (χ u.1 a)) *
              star ((star (χ u₀.1) ⬝ᵥ χ u.1) * fermiHat d n₀ s₀ μ (pos y' - u.1) * star (χ u.1 a))
          = ((star (χ u₀.1) ⬝ᵥ χ u.1) * star (star (χ u₀.1) ⬝ᵥ χ u.1)) *
              fermiHat d n₀ s₀ μ (pos y - u.1) * star (fermiHat d n₀ s₀ μ (pos y' - u.1)) *
              ∑ a : Fin 2, star (χ u.1 a) * χ u.1 a := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [star_mul', star_mul', star_star]; ring
        _ = ((‖star (χ u₀.1) ⬝ᵥ χ u.1‖ ^ 2 : ℝ) : ℂ) *
              fermiHat d n₀ s₀ μ (pos y - u.1) * star (fermiHat d n₀ s₀ μ (pos y' - u.1)) := by
            rw [hdot, hunit, mul_one]
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun a _ => ?_
      by_cases hy : pos y ∈ Ω_α
      · have hy' : pos y' ∉ Ω_α := fun hy' => h ⟨hy, hy'⟩
        simp [hy, hy']
      · simp [hy]
  -- Step 3: `F_W` is PSD, and `F_W_res` (restricted to `S_W := {y | pos y ∈ Ω_α}`) satisfies `F_W_res - Y * Yᴴ ≥ 0`!
  have hFW_h : F_Wᴴ = F_W := by
    ext y y'; simp only [Matrix.conjTranspose_apply, F_W, Matrix.of_apply, fermiHat]
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only; rw [map_mul, Complex.conj_ofReal, ← UnitAddTorus.mFourier_neg, neg_sub]
  have hFW_quad : ∀ w : W → ℂ, star w ⬝ᵥ F_W *ᵥ w =
      ((∫ p : TorMom d.toNat, ‖((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) *
        ∑ y : W, star (w y) * (UnitAddTorus.mFourier (pos y) p : ℂ)‖ ^ 2 : ℝ) : ℂ) := fun w => by
    have h1 : ∀ p : TorMom d.toNat, ((‖((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) *
          ∑ y : W, star (w y) * (UnitAddTorus.mFourier (pos y) p : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ y : W, ∑ y' : W, star (w y) * w y' *
          ((UnitAddTorus.mFourier (pos y - pos y') p : ℂ) * ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)) := fun p => by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (hF_bd p).1, sq, fermiInd_sq,
        Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [map_mul, ← Complex.star_def, star_star, star_mFourier,
        show (UnitAddTorus.mFourier (pos y - pos y') p : ℂ) =
          (UnitAddTorus.mFourier (pos y) p : ℂ) * (UnitAddTorus.mFourier (-pos y') p : ℂ) by
          rw [← UnitAddTorus.mFourier_add, sub_eq_add_neg]]
      ring
    have hint_yy : ∀ y y' : W, Integrable (fun p : TorMom d.toNat =>
        star (w y) * w y' * ((UnitAddTorus.mFourier (pos y - pos y') p : ℂ) *
          ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ))) volume := fun y y' =>
      (integrable_const (‖star (w y) * w y'‖)).mono'
        ((measurable_const.mul ((UnitAddTorus.mFourier _).continuous.measurable.mul
          (Complex.continuous_ofReal.measurable.comp hF_meas))).aestronglyMeasurable)
        (Eventually.of_forall fun p => by
          rw [norm_mul (star (w y) * w y'), norm_mul (UnitAddTorus.mFourier _ p : ℂ), mF_norm',
            one_mul, Complex.norm_real, Real.norm_of_nonneg (hF_bd p).1]
          exact mul_le_of_le_one_right (norm_nonneg _) (hF_bd p).2)
    have hofR : ((∫ p : TorMom d.toNat, ‖((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) *
          ∑ y : W, star (w y) * (UnitAddTorus.mFourier (pos y) p : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        ∫ p : TorMom d.toNat, ((‖((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) *
          ∑ y : W, star (w y) * (UnitAddTorus.mFourier (pos y) p : ℂ)‖ ^ 2 : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ)).symm
    rw [hofR]
    simp_rw [h1]
    rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun y' _ => hint_yy y y']
    simp only [dotProduct, Matrix.mulVec, F_W, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_finsetSum _ fun y' _ => hint_yy y y']
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [integral_const_mul]
    change star (w y) * (fermiHat d n₀ s₀ μ (pos y - pos y') * w y') =
      star (w y) * w y' * fermiHat d n₀ s₀ μ (pos y - pos y')
    ring
  have hFW_psd : F_W.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hFW_h, fun w => ?_⟩
    rw [hFW_quad w]
    exact Complex.le_def.mpr ⟨by simpa using integral_nonneg fun _ => sq_nonneg _, by simp⟩
  let S_W : Finset W := Finset.univ.filter fun y => pos y ∈ Ω_α
  let F_W_res : Matrix W W ℂ := Matrix.of fun y y' => if y ∈ S_W ∧ y' ∈ S_W then F_W y y' else 0
  have hFW_diag : ∀ y : W, (F_W y y).re = fermiRho d n₀ s₀ μ := fun y => by
    simp only [F_W, Matrix.of_apply, sub_self, fermiHat, mF_zero', one_mul]
    have hofR : (∫ p : TorMom d.toNat, ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)) =
        ((∫ p : TorMom d.toNat, fermiInd d n₀ s₀ μ p : ℝ) : ℂ) := integral_ofReal (𝕜 := ℂ)
    rw [hofR, Complex.ofReal_re]; rfl
  have hFW_tr : F_W.trace.re = (Fintype.card W : ℝ) * fermiRho d n₀ s₀ μ := by
    rw [Matrix.trace, Complex.re_sum]
    simp_rw [Matrix.diag_apply, hFW_diag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hFW_sub_res : Holes.matTraceNorm (F_W - F_W_res) ≤
      2 * Real.sqrt ((Fintype.card W : ℝ) * fermiRho d n₀ s₀ μ) *
        Real.sqrt ((Finset.univ.filter fun y : W => pos y ∉ Ω_α).card * fermiRho d n₀ s₀ μ) +
      (Finset.univ.filter fun y : W => pos y ∉ Ω_α).card * fermiRho d n₀ s₀ μ := by
    have h := Holes.traceNorm_sub_restrict_le F_W hFW_psd S_W
    have hcompl : S_Wᶜ = Finset.univ.filter fun y : W => pos y ∉ Ω_α := by ext y; simp [S_W]
    have htrOut : (∑ y ∈ S_Wᶜ, (F_W y y).re) =
        ((Finset.univ.filter fun y : W => pos y ∉ Ω_α).card : ℝ) * fermiRho d n₀ s₀ μ := by
      rw [hcompl]; simp_rw [hFW_diag, Finset.sum_const, nsmul_eq_mul]
    rwa [hFW_tr, htrOut] at h
  -- Step 4: `(F_W_res - Y * Yᴴ).PosSemidef` via Bessel's inequality!
  have hdot_le1 : ∀ u : ↥Ω_α, ‖star (χ u₀.1) ⬝ᵥ χ u.1‖ ^ 2 ≤ 1 := fun u => by
    obtain ⟨_, v, _, hv0, hv1, huv, _⟩ := Holes.gauge_phase_bound (χ u₀.1) (χ u.1) (hχ u₀.1 u₀.2) (hχ u.1 u.2)
    have hnorm : ‖star (χ u₀.1) ⬝ᵥ χ u.1‖ = v := by
      have h1 := congrArg norm huv
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv0] at h1
      rwa [show ‖_‖ = 1 from by assumption, one_mul] at h1
    rw [hnorm]; nlinarith
  have hres_sub_psd : (F_W_res - Y * Yᴴ).PosSemidef := by
    have hres_h : F_W_resᴴ = F_W_res := by
      ext y y'; simp only [Matrix.conjTranspose_apply, F_W_res, Matrix.of_apply]
      by_cases h : y ∈ S_W ∧ y' ∈ S_W
      · rw [ite_eq_left ⟨h.2, h.1⟩, ite_eq_left h]
        have := congrFun (congrFun hFW_h y) y'; simpa [Matrix.conjTranspose_apply] using this
      · have h' : ¬(y' ∈ S_W ∧ y ∈ S_W) := fun h1 => h ⟨h1.2, h1.1⟩
        rw [ite_eq_right h', ite_eq_right h, star_zero]
    have hYYh_h : (Y * Yᴴ)ᴴ = Y * Yᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsHermitian.sub hres_h hYYh_h, fun w => ?_⟩
    let wΩ : W → ℂ := fun y => if pos y ∈ Ω_α then w y else 0
    have hres_quad : star w ⬝ᵥ F_W_res *ᵥ w = star wΩ ⬝ᵥ F_W *ᵥ wΩ := by
      simp only [dotProduct, Matrix.mulVec, F_W_res, Matrix.of_apply, Pi.star_apply, wΩ, S_W,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
      by_cases hy : pos y ∈ Ω_α <;> by_cases hy' : pos y' ∈ Ω_α <;> simp [hy, hy']
    let g_wΩ : TorMom d.toNat → ℂ := fun p =>
      ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) * ∑ y : W, star (wΩ y) * (UnitAddTorus.mFourier (pos y) p : ℂ)
    have hres_eq : star w ⬝ᵥ F_W_res *ᵥ w = ((∫ p : TorMom d.toNat, ‖g_wΩ p‖ ^ 2 : ℝ) : ℂ) := by
      rw [hres_quad, hFW_quad wΩ]
    have hYYh_eq : star w ⬝ᵥ (Y * Yᴴ) *ᵥ w =
        ((∑ u : ↥Ω_α, ‖star (χ u₀.1) ⬝ᵥ χ u.1‖ ^ 2 *
          ‖∫ p : TorMom d.toNat, (UnitAddTorus.mFourier (-u.1) p : ℂ) * g_wΩ p‖ ^ 2 : ℝ) : ℂ) := by
      have hc_u : ∀ u : ↥Ω_α,
          (∫ p : TorMom d.toNat, (UnitAddTorus.mFourier (-u.1) p : ℂ) * g_wΩ p) =
          ∑ y : W, star (wΩ y) * fermiHat d n₀ s₀ μ (pos y - u.1) := fun u => by
        have hpt : ∀ p, (UnitAddTorus.mFourier (-u.1) p : ℂ) * g_wΩ p =
            ∑ y : W, star (wΩ y) * ((UnitAddTorus.mFourier (pos y - u.1) p : ℂ) * ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)) := fun p => by
          dsimp only [g_wΩ]; rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [show (UnitAddTorus.mFourier (pos y - u.1) p : ℂ) =
              (UnitAddTorus.mFourier (-u.1) p : ℂ) * (UnitAddTorus.mFourier (pos y) p : ℂ) by
              rw [← UnitAddTorus.mFourier_add]; congr 1; abel]; ring
        have hi : ∀ y : W, Integrable (fun p : TorMom d.toNat =>
            star (wΩ y) * ((UnitAddTorus.mFourier (pos y - u.1) p : ℂ) * ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ))) volume := fun y =>
          (integrable_const ‖wΩ y‖).mono'
            ((measurable_const.mul ((UnitAddTorus.mFourier _).continuous.measurable.mul
              (Complex.continuous_ofReal.measurable.comp hF_meas))).aestronglyMeasurable)
            (Eventually.of_forall fun p => by
              rw [norm_mul, norm_mul, norm_star, mF_norm', one_mul, Complex.norm_real, Real.norm_of_nonneg (hF_bd p).1]
              exact mul_le_of_le_one_right (norm_nonneg _) (hF_bd p).2)
        simp_rw [hpt]; rw [integral_finsetSum _ fun y _ => hi y]
        refine Finset.sum_congr rfl fun y _ => by rw [integral_const_mul]; rfl
      simp_rw [hc_u]
      have hlhs_exp : star w ⬝ᵥ (Y * Yᴴ) *ᵥ w =
          ∑ y : W, ∑ y' : W, star (w y) *
            ((if pos y ∈ Ω_α ∧ pos y' ∈ Ω_α then
              ∑ u : ↥Ω_α, ((‖star (χ u₀.1) ⬝ᵥ χ u.1‖ ^ 2 : ℝ) : ℂ) *
                fermiHat d n₀ s₀ μ (pos y - u.1) * star (fermiHat d n₀ s₀ μ (pos y' - u.1)) else 0) * w y') := by
        rw [dotProduct]; refine Finset.sum_congr rfl fun y _ => ?_
        rw [Pi.star_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y' _ => by rw [hYYh_apply]
      rw [hlhs_exp]
      have hswap : (∑ y : W, ∑ y' : W, star (w y) *
            ((if pos y ∈ Ω_α ∧ pos y' ∈ Ω_α then
              ∑ u : ↥Ω_α, ((‖star (χ u₀.1) ⬝ᵥ χ u.1‖ ^ 2 : ℝ) : ℂ) *
                fermiHat d n₀ s₀ μ (pos y - u.1) * star (fermiHat d n₀ s₀ μ (pos y' - u.1)) else 0) * w y')) =
          ∑ u : ↥Ω_α, ((‖star (χ u₀.1) ⬝ᵥ χ u.1‖ ^ 2 : ℝ) : ℂ) *
            ((∑ y : W, star (wΩ y) * fermiHat d n₀ s₀ μ (pos y - u.1)) *
              star (∑ y' : W, star (wΩ y') * fermiHat d n₀ s₀ μ (pos y' - u.1))) := by
        trans ∑ y : W, ∑ y' : W, ∑ u : ↥Ω_α,
            ((‖star (χ u₀.1) ⬝ᵥ χ u.1‖ ^ 2 : ℝ) : ℂ) *
              ((star (wΩ y) * fermiHat d n₀ s₀ μ (pos y - u.1)) *
                star (star (wΩ y') * fermiHat d n₀ s₀ μ (pos y' - u.1)))
        · refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
          by_cases h : pos y ∈ Ω_α ∧ pos y' ∈ Ω_α
          · rw [ite_eq_left h, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            have hwy : wΩ y = w y := ite_eq_left h.1
            have hwy' : wΩ y' = w y' := ite_eq_left h.2
            rw [hwy, hwy', star_mul', star_star]; ring
          · have h0 : wΩ y = 0 ∨ wΩ y' = 0 := by
              by_cases hy : pos y ∈ Ω_α
              · exact Or.inr (ite_eq_right fun hy' => h ⟨hy, hy'⟩)
              · exact Or.inl (ite_eq_right hy)
            rw [ite_eq_right h, zero_mul, mul_zero]; symm
            refine Finset.sum_eq_zero fun u _ => ?_
            rcases h0 with hy0 | hy0 <;> simp [hy0]
        · rw [Finset.sum_comm]
          have h1 : ∀ y' : W, ∑ y : W, ∑ u : ↥Ω_α,
                ((‖star (χ u₀.1) ⬝ᵥ χ u.1‖ ^ 2 : ℝ) : ℂ) *
                  ((star (wΩ y) * fermiHat d n₀ s₀ μ (pos y - u.1)) *
                    star (star (wΩ y') * fermiHat d n₀ s₀ μ (pos y' - u.1))) =
              ∑ u : ↥Ω_α, ∑ y : W,
                ((‖star (χ u₀.1) ⬝ᵥ χ u.1‖ ^ 2 : ℝ) : ℂ) *
                  ((star (wΩ y) * fermiHat d n₀ s₀ μ (pos y - u.1)) *
                    star (star (wΩ y') * fermiHat d n₀ s₀ μ (pos y' - u.1))) := fun _ => Finset.sum_comm
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [star_sum, Finset.mul_sum, Finset.mul_sum]
      rw [hswap, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Complex.ofReal_mul]; congr 1
      rw [Complex.ofReal_pow, ← Complex.mul_conj', Complex.star_def]
    -- Bessel inequality on `g_wΩ`
    let cu (u : ↥Ω_α) : ℂ := ∫ p : TorMom d.toNat, (UnitAddTorus.mFourier (-u.1) p : ℂ) * g_wΩ p
    let pr : TorMom d.toNat → ℂ := fun p => ∑ u : ↥Ω_α, cu u * (UnitAddTorus.mFourier u.1 p : ℂ)
    have hgw_meas : Measurable g_wΩ :=
      (Complex.continuous_ofReal.measurable.comp hF_meas).mul
        (Finset.measurable_sum _ fun _ _ => measurable_const.mul (UnitAddTorus.mFourier _).continuous.measurable)
    have hgw_bd : ∀ p, ‖g_wΩ p‖ ≤ ∑ y : W, ‖wΩ y‖ := fun p => by
      dsimp only [g_wΩ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hF_bd p).1]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hF_bd p).2).trans ((norm_sum_le _ _).trans ?_)
      exact Finset.sum_le_sum fun y _ => by rw [norm_mul, norm_star, mF_norm', mul_one]
    have hpr_cont : Continuous pr :=
      continuous_finsetSum _ fun _ _ => continuous_const.mul (UnitAddTorus.mFourier _).continuous
    have hbessel : ∑ u : ↥Ω_α, ‖cu u‖ ^ 2 ≤ ∫ p : TorMom d.toNat, ‖g_wΩ p‖ ^ 2 := by
      have hnn : 0 ≤ ∫ p : TorMom d.toNat, ‖g_wΩ p - pr p‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have hexp : ∀ p, ‖g_wΩ p - pr p‖ ^ 2 = ‖g_wΩ p‖ ^ 2 - 2 * (star (pr p) * g_wΩ p).re + ‖pr p‖ ^ 2 := fun p => by
        rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm]
        congr 1; simp [Complex.mul_re]; ring
      have hint_g : Integrable (fun p : TorMom d.toNat => ‖g_wΩ p‖ ^ 2) volume :=
        (integrable_const ((∑ y : W, ‖wΩ y‖) ^ 2)).mono' (hgw_meas.norm.pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun p => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hgw_bd p) 2)
      have hint_pr : Integrable (fun p : TorMom d.toNat => ‖pr p‖ ^ 2) volume :=
        (hpr_cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      obtain ⟨Cpr, hCpr⟩ := isCompact_univ.exists_bound_of_continuousOn hpr_cont.continuousOn
      have hint_cr : Integrable (fun p : TorMom d.toNat => 2 * (star (pr p) * g_wΩ p).re) volume :=
        (integrable_const (2 * (max 0 Cpr * ∑ y : W, ‖wΩ y‖))).mono'
          (measurable_const.mul (Complex.continuous_re.measurable.comp
            ((Complex.continuous_conj.measurable.comp hpr_cont.measurable).mul hgw_meas))).aestronglyMeasurable
          (Eventually.of_forall fun p => by
            rw [norm_mul, Real.norm_ofNat, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) zero_le_two
            rw [norm_mul, norm_star]
            exact mul_le_mul ((hCpr p (Set.mem_univ p)).trans (le_max_right 0 Cpr)) (hgw_bd p)
              (norm_nonneg _) (le_max_left 0 Cpr))
      have hcr : (∫ p : TorMom d.toNat, (star (pr p) * g_wΩ p).re) = ∑ u : ↥Ω_α, ‖cu u‖ ^ 2 := by
        have hpt : ∀ p, star (pr p) * g_wΩ p =
            ∑ u : ↥Ω_α, star (cu u) * ((UnitAddTorus.mFourier (-u.1) p : ℂ) * g_wΩ p) := fun p => by
          dsimp only [pr]; rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => by rw [star_mul', star_mFourier]; ring
        have hu_int : ∀ u : ↥Ω_α, Integrable (fun p : TorMom d.toNat =>
            star (cu u) * ((UnitAddTorus.mFourier (-u.1) p : ℂ) * g_wΩ p)) volume := fun u =>
          (integrable_const (‖cu u‖ * ∑ y : W, ‖wΩ y‖)).mono'
            (measurable_const.mul ((UnitAddTorus.mFourier _).continuous.measurable.mul hgw_meas)).aestronglyMeasurable
            (Eventually.of_forall fun p => by
              rw [norm_mul, norm_mul, norm_star, mF_norm', one_mul]
              exact mul_le_mul_of_nonneg_left (hgw_bd p) (norm_nonneg _))
        have hre := Complex.reCLM.integral_comp_comm (integrable_finsetSum Finset.univ fun u _ => hu_int u)
        rw [show (∫ p : TorMom d.toNat, (star (pr p) * g_wΩ p).re) =
            (∫ p : TorMom d.toNat, ∑ u : ↥Ω_α, star (cu u) * ((UnitAddTorus.mFourier (-u.1) p : ℂ) * g_wΩ p)).re by
          simp_rw [hpt]; exact hre]
        rw [integral_finsetSum _ fun u _ => hu_int u, Complex.re_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [integral_const_mul]
        change (star (cu u) * cu u).re = ‖cu u‖ ^ 2
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hpr_sq : (∫ p : TorMom d.toNat, ‖pr p‖ ^ 2) = ∑ u : ↥Ω_α, ‖cu u‖ ^ 2 := by
        have hpt : ∀ p, ‖pr p‖ ^ 2 = (∑ u : ↥Ω_α, ∑ u' : ↥Ω_α,
            (UnitAddTorus.mFourier (u.1 - u'.1) p : ℂ) * (cu u * star (cu u'))).re := fun p => by
          have hc : ((‖pr p‖ ^ 2 : ℝ) : ℂ) = ∑ u : ↥Ω_α, ∑ u' : ↥Ω_α,
              (UnitAddTorus.mFourier (u.1 - u'.1) p : ℂ) * (cu u * star (cu u')) := by
            dsimp only [pr]; rw [Complex.ofReal_pow, ← Complex.mul_conj', Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u' _ => ?_
            rw [map_mul, ← Complex.star_def, star_mFourier,
              show (UnitAddTorus.mFourier (u.1 - u'.1) p : ℂ) =
                (UnitAddTorus.mFourier u.1 p : ℂ) * (UnitAddTorus.mFourier (-u'.1) p : ℂ) by
                rw [← UnitAddTorus.mFourier_add, sub_eq_add_neg]]
            ring
          exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re hc)
        have hi : ∀ u u' : ↥Ω_α, Integrable (fun p : TorMom d.toNat =>
            (UnitAddTorus.mFourier (u.1 - u'.1) p : ℂ) * (cu u * star (cu u'))) volume := fun _ _ =>
          ((UnitAddTorus.mFourier _).continuous.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        simp_rw [hpt]
        have hre := Complex.reCLM.integral_comp_comm (integrable_finsetSum Finset.univ fun u _ =>
          integrable_finsetSum Finset.univ fun u' _ => hi u u')
        rw [show (∫ p : TorMom d.toNat, (∑ u : ↥Ω_α, ∑ u' : ↥Ω_α,
            (UnitAddTorus.mFourier (u.1 - u'.1) p : ℂ) * (cu u * star (cu u'))).re) =
            (∫ p : TorMom d.toNat, ∑ u : ↥Ω_α, ∑ u' : ↥Ω_α,
            (UnitAddTorus.mFourier (u.1 - u'.1) p : ℂ) * (cu u * star (cu u'))).re from hre]
        rw [integral_finsetSum Finset.univ fun u _ => integrable_finsetSum Finset.univ fun u' _ => hi u u', Complex.re_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [integral_finsetSum Finset.univ fun u' _ => hi u u', Complex.re_sum, Finset.sum_eq_single u]
        · rw [sub_self, integral_mul_const, mF_int_ite, ite_eq_left rfl, one_mul,
            Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
        · intro u' _ hne
          rw [integral_mul_const, mF_int_ite, ite_eq_right (fun h => hne (Subtype.ext (sub_eq_zero.mp h).symm)),
            zero_mul, Complex.zero_re]
        · intro h; exact absurd (Finset.mem_univ u) h
      simp_rw [hexp] at hnn
      have hadd_int : (∫ p : TorMom d.toNat, ‖g_wΩ p‖ ^ 2 - 2 * (star (pr p) * g_wΩ p).re + ‖pr p‖ ^ 2) =
          (∫ p : TorMom d.toNat, ‖g_wΩ p‖ ^ 2) - 2 * (∫ p : TorMom d.toNat, (star (pr p) * g_wΩ p).re) +
            (∫ p : TorMom d.toNat, ‖pr p‖ ^ 2) := by
        have h1 := integral_add (hint_g.sub hint_cr) hint_pr
        have h2 := integral_sub hint_g hint_cr
        rw [integral_const_mul] at h2
        have h2' : (∫ p : TorMom d.toNat, ((fun p => ‖g_wΩ p‖ ^ 2) - (fun p => 2 * (star (pr p) * g_wΩ p).re)) p) =
            (∫ p : TorMom d.toNat, ‖g_wΩ p‖ ^ 2) - 2 * (∫ p : TorMom d.toNat, (star (pr p) * g_wΩ p).re) := h2
        change (∫ p, ((fun p => ‖g_wΩ p‖ ^ 2) - (fun p => 2 * (star (pr p) * g_wΩ p).re)) p + ‖pr p‖ ^ 2) = _
        rw [h1, h2']
      rw [hadd_int, hcr, hpr_sq] at hnn
      linarith
    rw [Matrix.sub_mulVec, dotProduct_sub, hres_eq, hYYh_eq, ← Complex.ofReal_sub]
    refine Complex.le_def.mpr ⟨?_, by rw [Complex.zero_im, Complex.ofReal_im]⟩
    simp only [Complex.zero_re, Complex.ofReal_re, sub_nonneg]
    calc ∑ u : ↥Ω_α, ‖star (χ u₀.1) ⬝ᵥ χ u.1‖ ^ 2 * ‖cu u‖ ^ 2
        ≤ ∑ u : ↥Ω_α, 1 * ‖cu u‖ ^ 2 := Finset.sum_le_sum fun u _ =>
            mul_le_mul_of_nonneg_right (hdot_le1 u) (sq_nonneg _)
      _ = ∑ u : ↥Ω_α, ‖cu u‖ ^ 2 := by simp
      _ ≤ ∫ p : TorMom d.toNat, ‖g_wΩ p‖ ^ 2 := hbessel
  -- Step 5: Bound `Holes.matTraceNorm (F_W_res - Y * Yᴴ) = (F_W_res - Y * Yᴴ).trace.re`
  have hbloch_norm : ∑ a : Fin 3, (blochVec (χ u₀.1) a) ^ 2 = 1 := by
    have hnorm := hχ u₀.1 u₀.2
    have h0 : Complex.normSq (χ u₀.1 0) + Complex.normSq (χ u₀.1 1) = 1 := by
      simpa [Fin.sum_univ_two, Complex.sq_norm] using hnorm
    rw [Fin.sum_univ_three]
    simp only [blochVec, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.head_cons, Matrix.tail_cons, Complex.star_def,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
    simp only [Complex.normSq_apply] at h0
    nlinarith [sq_nonneg ((χ u₀.1 0).re ^ 2 + (χ u₀.1 0).im ^ 2 + (χ u₀.1 1).re ^ 2 + (χ u₀.1 1).im ^ 2 - 1)]
  have hmag_bound : ∀ v : Fin d.toNat → ℤ,
      (1 - if v ∈ Ω_α then ‖star (χ u₀.1) ⬝ᵥ χ v‖ ^ 2 else 0) ≤
        ∑ a : Fin 3, (magField Ω_α χ v a - magField Ω_α χ u₀.1 a) ^ 2 := fun v => by
    by_cases hv : v ∈ Ω_α
    · rw [ite_eq_left hv]
      obtain ⟨_, r, hu, hr0, hr1, hur, hbd⟩ := Holes.gauge_phase_bound (χ u₀.1) (χ v) (hχ u₀.1 u₀.2) (hχ v hv)
      have hnorm : ‖star (χ u₀.1) ⬝ᵥ χ v‖ = r := by
        have h1 := congrArg norm hur
        rw [norm_mul, hu, one_mul, Complex.norm_real, Real.norm_of_nonneg hr0] at h1; exact h1
      rw [hnorm]
      have hmag : ∀ a : Fin 3, magField Ω_α χ v a - magField Ω_α χ u₀.1 a =
          blochVec (χ v) a - blochVec (χ u₀.1) a := fun a => by simp [magField, hv, u₀.2]
      simp_rw [hmag]
      have h2 : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
      linarith
    · rw [ite_eq_right hv, sub_zero]
      have hmag : ∀ a : Fin 3, (magField Ω_α χ v a - magField Ω_α χ u₀.1 a) ^ 2 =
          (blochVec (χ u₀.1) a) ^ 2 := fun a => by simp [magField, hv, u₀.2]
      simp_rw [hmag, hbloch_norm]; exact le_rfl
  have hres_tr_bd : Holes.matTraceNorm (F_W_res - Y * Yᴴ) ≤
      (Fintype.card W : ℝ) * (∑' z : Fin d.toNat → ℤ,
        if r_cut ^ 2 ≤ ∑ j : Fin d.toNat, ((z j : ℤ) : ℝ) ^ 2 then ‖fermiHat d n₀ s₀ μ z‖ ^ 2 else 0) +
      fermiRho d n₀ s₀ μ * ∑ Δ ∈ S_near, ∑ a : Fin 3,
        (magField Ω_α χ (u₀.1 + Δ) a - magField Ω_α χ u₀.1 a) ^ 2 := by
    rw [Holes.matTraceNorm_of_posSemidef hres_sub_psd, Matrix.trace_sub, Complex.sub_re]
    have htr_res : F_W_res.trace.re = ∑ y ∈ S_W, fermiRho d n₀ s₀ μ := by
      rw [Matrix.trace, Complex.re_sum]
      have h1 : ∀ y : W, (F_W_res.diag y).re = if y ∈ S_W then fermiRho d n₀ s₀ μ else 0 := fun y => by
        simp only [Matrix.diag_apply, F_W_res, Matrix.of_apply, and_self]
        split_ifs
        · exact hFW_diag y
        · simp
      simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
    have htr_YYh : (Y * Yᴴ).trace.re = ∑ y ∈ S_W, ∑ u : ↥Ω_α,
        ‖star (χ u₀.1) ⬝ᵥ χ u.1‖ ^ 2 * ‖fermiHat d n₀ s₀ μ (pos y - u.1)‖ ^ 2 := by
      rw [Matrix.trace, Complex.re_sum]
      have h1 : ∀ y : W, ((Y * Yᴴ).diag y).re = if y ∈ S_W then
          ∑ u : ↥Ω_α, ‖star (χ u₀.1) ⬝ᵥ χ u.1‖ ^ 2 * ‖fermiHat d n₀ s₀ μ (pos y - u.1)‖ ^ 2 else 0 := fun y => by
        simp only [Matrix.diag_apply, hYYh_apply, and_self, S_W, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs
        · rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
        · simp
      simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
    rw [htr_res, htr_YYh, ← Finset.sum_sub_distrib]
    have hpar_y : ∀ y : W, HasSum (fun v : Fin d.toNat → ℤ => ‖fermiHat d n₀ s₀ μ (pos y - v)‖ ^ 2)
        (fermiRho d n₀ s₀ μ) := fun y => by
      let e : (Fin d.toNat → ℤ) ≃ (Fin d.toNat → ℤ) :=
        { toFun := fun v => pos y - v, invFun := fun z => pos y - z,
          left_inv := fun v => by funext j; simp, right_inv := fun z => by funext j; simp }
      exact e.hasSum_iff.mpr (hasSum_fermiHat_sq d n₀ s₀ μ)
    let wv (v : Fin d.toNat → ℤ) : ℝ := 1 - if v ∈ Ω_α then ‖star (χ u₀.1) ⬝ᵥ χ v‖ ^ 2 else 0
    have hwv_bd : ∀ v, 0 ≤ wv v ∧ wv v ≤ 1 := fun v => by
      dsimp only [wv]; split_ifs with hv
      · exact ⟨by linarith [hdot_le1 ⟨v, hv⟩], by linarith [sq_nonneg ‖star (χ u₀.1) ⬝ᵥ χ v‖]⟩
      · norm_num
    have hterm_y : ∀ y ∈ S_W,
        fermiRho d n₀ s₀ μ - ∑ u : ↥Ω_α, ‖star (χ u₀.1) ⬝ᵥ χ u.1‖ ^ 2 * ‖fermiHat d n₀ s₀ μ (pos y - u.1)‖ ^ 2 ≤
        (∑' z : Fin d.toNat → ℤ,
          if r_cut ^ 2 ≤ ∑ j : Fin d.toNat, ((z j : ℤ) : ℝ) ^ 2 then ‖fermiHat d n₀ s₀ μ z‖ ^ 2 else 0) +
        ∑ Δ ∈ S_near, wv (u₀.1 + Δ) * ‖fermiHat d n₀ s₀ μ (pos y - (u₀.1 + Δ))‖ ^ 2 := by
      intro y _
      have hs_all := (hpar_y y).summable
      have hs_tail : Summable (fun v : Fin d.toNat → ℤ =>
          if r_cut ^ 2 ≤ ∑ j : Fin d.toNat, ((pos y j - v j : ℤ) : ℝ) ^ 2 then
            ‖fermiHat d n₀ s₀ μ (pos y - v)‖ ^ 2 else 0) :=
        Summable.of_nonneg_of_le (fun v => by split_ifs <;> positivity)
          (fun v => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]) hs_all
      have hs_wv : Summable (fun v : Fin d.toNat → ℤ => wv v * ‖fermiHat d n₀ s₀ μ (pos y - v)‖ ^ 2) :=
        Summable.of_nonneg_of_le (fun v => mul_nonneg (hwv_bd v).1 (sq_nonneg _))
          (fun v => mul_le_of_le_one_left (sq_nonneg _) (hwv_bd v).2) hs_all
      have hs_sub : HasSum (fun v : Fin d.toNat → ℤ =>
          (if v ∈ Ω_α then ‖star (χ u₀.1) ⬝ᵥ χ v‖ ^ 2 else 0) * ‖fermiHat d n₀ s₀ μ (pos y - v)‖ ^ 2)
          (∑ u : ↥Ω_α, ‖star (χ u₀.1) ⬝ᵥ χ u.1‖ ^ 2 * ‖fermiHat d n₀ s₀ μ (pos y - u.1)‖ ^ 2) := by
        have hsum_eq : (∑ v ∈ Ω_α, (if v ∈ Ω_α then ‖star (χ u₀.1) ⬝ᵥ χ v‖ ^ 2 else 0) *
              ‖fermiHat d n₀ s₀ μ (pos y - v)‖ ^ 2) =
            ∑ u : ↥Ω_α, ‖star (χ u₀.1) ⬝ᵥ χ u.1‖ ^ 2 * ‖fermiHat d n₀ s₀ μ (pos y - u.1)‖ ^ 2 := by
          rw [Finset.sum_coe_sort Ω_α (fun v => ‖star (χ u₀.1) ⬝ᵥ χ v‖ ^ 2 * ‖fermiHat d n₀ s₀ μ (pos y - v)‖ ^ 2)]
          exact Finset.sum_congr rfl fun v hv => by simp [hv]
        rw [← hsum_eq]
        exact hasSum_sum_of_ne_finset_zero fun v hv => by simp [hv]
      have hdiff_has : HasSum (fun v : Fin d.toNat → ℤ => wv v * ‖fermiHat d n₀ s₀ μ (pos y - v)‖ ^ 2)
          (fermiRho d n₀ s₀ μ - ∑ u : ↥Ω_α, ‖star (χ u₀.1) ⬝ᵥ χ u.1‖ ^ 2 * ‖fermiHat d n₀ s₀ μ (pos y - u.1)‖ ^ 2) := by
        have h := (hpar_y y).sub hs_sub
        have hfn : (fun v : Fin d.toNat → ℤ => ‖fermiHat d n₀ s₀ μ (pos y - v)‖ ^ 2 -
            (if v ∈ Ω_α then ‖star (χ u₀.1) ⬝ᵥ χ v‖ ^ 2 else 0) * ‖fermiHat d n₀ s₀ μ (pos y - v)‖ ^ 2) =
            fun v => wv v * ‖fermiHat d n₀ s₀ μ (pos y - v)‖ ^ 2 := by
          funext v; dsimp only [wv]; ring
        rwa [hfn] at h
      rw [← hdiff_has.tsum_eq]
      let B_near : Finset (Fin d.toNat → ℤ) := S_near.image fun Δ => u₀.1 + Δ
      have hpt_le : ∀ v : Fin d.toNat → ℤ,
          wv v * ‖fermiHat d n₀ s₀ μ (pos y - v)‖ ^ 2 ≤
          (if r_cut ^ 2 ≤ ∑ j : Fin d.toNat, ((pos y j - v j : ℤ) : ℝ) ^ 2 then
            ‖fermiHat d n₀ s₀ μ (pos y - v)‖ ^ 2 else 0) +
          (if v ∈ B_near then wv v * ‖fermiHat d n₀ s₀ μ (pos y - v)‖ ^ 2 else 0) := fun v => by
        by_cases hfar : r_cut ^ 2 ≤ ∑ j : Fin d.toNat, ((pos y j - v j : ℤ) : ℝ) ^ 2
        · rw [ite_eq_left hfar]
          have h1 : wv v * ‖fermiHat d n₀ s₀ μ (pos y - v)‖ ^ 2 ≤ ‖fermiHat d n₀ s₀ μ (pos y - v)‖ ^ 2 :=
            mul_le_of_le_one_left (sq_nonneg _) (hwv_bd v).2
          have h2 : 0 ≤ if v ∈ B_near then wv v * ‖fermiHat d n₀ s₀ μ (pos y - v)‖ ^ 2 else 0 := by
            split_ifs; exact mul_nonneg (hwv_bd v).1 (sq_nonneg _); exact le_rfl
          linarith
        · have hvB : v ∈ B_near := Finset.mem_image.mpr ⟨v - u₀.1, hnear y v (lt_of_not_ge hfar), by abel⟩
          rw [ite_eq_right hfar, ite_eq_left hvB, zero_add]
      have hs_near : HasSum (fun v : Fin d.toNat → ℤ =>
          if v ∈ B_near then wv v * ‖fermiHat d n₀ s₀ μ (pos y - v)‖ ^ 2 else 0)
          (∑ Δ ∈ S_near, wv (u₀.1 + Δ) * ‖fermiHat d n₀ s₀ μ (pos y - (u₀.1 + Δ))‖ ^ 2) := by
        have hsum_eq : (∑ v ∈ B_near, if v ∈ B_near then wv v * ‖fermiHat d n₀ s₀ μ (pos y - v)‖ ^ 2 else 0) =
            ∑ Δ ∈ S_near, wv (u₀.1 + Δ) * ‖fermiHat d n₀ s₀ μ (pos y - (u₀.1 + Δ))‖ ^ 2 := by
          rw [Finset.sum_image (fun Δ₁ _ Δ₂ _ h => add_left_cancel h)]
          exact Finset.sum_congr rfl fun Δ hΔ => ite_eq_left (Finset.mem_image_of_mem _ hΔ)
        rw [← hsum_eq]
        exact hasSum_sum_of_ne_finset_zero fun v hv => by simp [hv]
      have htsum_le := Summable.tsum_le_tsum hpt_le hs_wv (hs_tail.add hs_near.summable)
      rw [Summable.tsum_add hs_tail hs_near.summable, hs_near.tsum_eq] at htsum_le
      have htail_eq : (∑' v : Fin d.toNat → ℤ,
            if r_cut ^ 2 ≤ ∑ j : Fin d.toNat, ((pos y j - v j : ℤ) : ℝ) ^ 2 then
              ‖fermiHat d n₀ s₀ μ (pos y - v)‖ ^ 2 else 0) =
          ∑' z : Fin d.toNat → ℤ,
            if r_cut ^ 2 ≤ ∑ j : Fin d.toNat, ((z j : ℤ) : ℝ) ^ 2 then ‖fermiHat d n₀ s₀ μ z‖ ^ 2 else 0 := by
        let e : (Fin d.toNat → ℤ) ≃ (Fin d.toNat → ℤ) :=
          { toFun := fun v => pos y - v, invFun := fun z => pos y - z,
            left_inv := fun v => by funext j; simp, right_inv := fun z => by funext j; simp }
        exact e.tsum_eq (fun z => if r_cut ^ 2 ≤ ∑ j : Fin d.toNat, ((z j : ℤ) : ℝ) ^ 2 then
          ‖fermiHat d n₀ s₀ μ z‖ ^ 2 else 0)
      rwa [htail_eq] at htsum_le
    calc ∑ y ∈ S_W, (fermiRho d n₀ s₀ μ -
            ∑ u : ↥Ω_α, ‖star (χ u₀.1) ⬝ᵥ χ u.1‖ ^ 2 * ‖fermiHat d n₀ s₀ μ (pos y - u.1)‖ ^ 2)
        ≤ ∑ _y ∈ S_W, (∑' z : Fin d.toNat → ℤ,
            if r_cut ^ 2 ≤ ∑ j : Fin d.toNat, ((z j : ℤ) : ℝ) ^ 2 then ‖fermiHat d n₀ s₀ μ z‖ ^ 2 else 0) +
          ∑ y ∈ S_W, ∑ Δ ∈ S_near, wv (u₀.1 + Δ) * ‖fermiHat d n₀ s₀ μ (pos y - (u₀.1 + Δ))‖ ^ 2 := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hterm_y
      _ ≤ (Fintype.card W : ℝ) * (∑' z : Fin d.toNat → ℤ,
            if r_cut ^ 2 ≤ ∑ j : Fin d.toNat, ((z j : ℤ) : ℝ) ^ 2 then ‖fermiHat d n₀ s₀ μ z‖ ^ 2 else 0) +
          fermiRho d n₀ s₀ μ * ∑ Δ ∈ S_near, ∑ a : Fin 3,
            (magField Ω_α χ (u₀.1 + Δ) a - magField Ω_α χ u₀.1 a) ^ 2 := by
          refine add_le_add ?_ ?_
          · rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (tsum_nonneg fun _ => by split_ifs <;> positivity)
            exact_mod_cast (Finset.card_le_univ S_W)
          · rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_le_sum fun Δ _ => ?_
            rw [← Finset.mul_sum]
            have hsum_y : ∑ y ∈ S_W, ‖fermiHat d n₀ s₀ μ (pos y - (u₀.1 + Δ))‖ ^ 2 ≤ fermiRho d n₀ s₀ μ := by
              have hinj : Function.Injective (fun y : W => pos y - (u₀.1 + Δ)) :=
                fun y₁ y₂ h => hpos_inj (sub_left_inj.mp h)
              rw [← Finset.sum_image (f := fun z : Fin d.toNat → ℤ => ‖fermiHat d n₀ s₀ μ z‖ ^ 2)
                (fun y₁ _ y₂ _ h => hinj h), ← (hasSum_fermiHat_sq d n₀ s₀ μ).tsum_eq]
              exact Summable.sum_le_tsum _ (fun _ _ => sq_nonneg _) (hasSum_fermiHat_sq d n₀ s₀ μ).summable
            calc wv (u₀.1 + Δ) * ∑ y ∈ S_W, ‖fermiHat d n₀ s₀ μ (pos y - (u₀.1 + Δ))‖ ^ 2
                ≤ wv (u₀.1 + Δ) * fermiRho d n₀ s₀ μ := mul_le_mul_of_nonneg_left hsum_y (hwv_bd _).1
              _ = fermiRho d n₀ s₀ μ * wv (u₀.1 + Δ) := mul_comm _ _
              _ ≤ fermiRho d n₀ s₀ μ * ∑ a : Fin 3, (magField Ω_α χ (u₀.1 + Δ) a - magField Ω_α χ u₀.1 a) ^ 2 :=
                  mul_le_mul_of_nonneg_left (hmag_bound (u₀.1 + Δ)) hρ_nn
  -- Step 6: Assemble both conclusions!
  refine ⟨?_, ?_⟩
  · have hsplit : P_W * Γ * P_Wᴴ - Y * Yᴴ =
        P_W * (Γ - Γ * Γ) * P_Wᴴ + ((P_W * Γ) * (P_W * Γ)ᴴ - Y * Yᴴ) := by
      have h1 : (P_W * Γ)ᴴ = Γ * P_Wᴴ := by rw [Matrix.conjTranspose_mul, hΓ.1.isHermitian.eq]
      rw [h1, Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]; abel
    have hPW_psd : (P_W * (Γ - Γ * Γ) * P_Wᴴ).PosSemidef := hΓsub_psd.mul_mul_conjTranspose_same P_W
    have hHS_PG : Holes.matHS (P_W * Γ) ≤ Real.sqrt (P_W * Γ * P_Wᴴ).trace.re := by
      unfold Holes.matHS; refine Real.sqrt_le_sqrt ?_
      have h1 : Holes.matHSSq (P_W * Γ) = (P_W * (Γ * Γ) * P_Wᴴ).trace.re := by
        unfold Holes.matHSSq
        have htr : ((P_W * Γ) * (P_W * Γ)ᴴ).trace.re = ∑ y : W, ∑ p : ↥Ω_α × Fin 2, ‖(P_W * Γ) y p‖ ^ 2 := by
          rw [Matrix.trace, Complex.re_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [← htr, Matrix.conjTranspose_mul, hΓ.1.isHermitian.eq]; simp only [Matrix.mul_assoc]
      have hnn : 0 ≤ (P_W * (Γ - Γ * Γ) * P_Wᴴ).trace.re := by
        rw [← Holes.matTraceNorm_of_posSemidef hPW_psd]
        exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      have hsub : (P_W * (Γ - Γ * Γ) * P_Wᴴ).trace.re = (P_W * Γ * P_Wᴴ).trace.re - (P_W * (Γ * Γ) * P_Wᴴ).trace.re := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
      linarith
    have hHS_Y : Holes.matHS Y ≤ Real.sqrt ((Fintype.card W : ℝ) * fermiRho d n₀ s₀ μ) := by
      unfold Holes.matHS; refine Real.sqrt_le_sqrt ?_
      have h1 : Holes.matHSSq Y = (Y * Yᴴ).trace.re := by
        unfold Holes.matHSSq; rw [Matrix.trace, Complex.re_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hnn : 0 ≤ (F_W_res - Y * Yᴴ).trace.re := by
        rw [← Holes.matTraceNorm_of_posSemidef hres_sub_psd]
        exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      have htr_res_le : F_W_res.trace.re ≤ (Fintype.card W : ℝ) * fermiRho d n₀ s₀ μ := by
        rw [Matrix.trace, Complex.re_sum]
        calc ∑ y : W, (F_W_res.diag y).re
            ≤ ∑ _y : W, fermiRho d n₀ s₀ μ := Finset.sum_le_sum fun y _ => by
              simp only [Matrix.diag_apply, F_W_res, Matrix.of_apply, and_self]
              split_ifs
              · rw [hFW_diag y]
              · simp [hρ_nn]
          _ = (Fintype.card W : ℝ) * fermiRho d n₀ s₀ μ := by simp
      rw [Matrix.trace_sub, Complex.sub_re] at hnn
      linarith
    have hHS_diff : Holes.matHS (P_W * Γ - Y) ≤
        Real.sqrt (∑ y : W, ∑ w : ↥Ω_α, if w.1 = pos y then
          ∑ u : ↥Ω_α, ∑ c : Fin 2, ∑ a : Fin 2, ‖Γ (w, c) (u, a) - FP (w, c) (u, a)‖ ^ 2 else 0) := by
      unfold Holes.matHS; refine Real.sqrt_le_sqrt ?_
      have hsub : P_W * Γ - Y = P_W * (Γ - FP) := by dsimp only [Y]; rw [Matrix.mul_sub]
      rw [hsub]; unfold Holes.matHSSq
      refine Finset.sum_le_sum fun y _ => ?_
      rw [Fintype.sum_prod_type]
      by_cases hmem : pos y ∈ Ω_α
      · have hrhs_eq : (∑ w : ↥Ω_α, if w.1 = pos y then
              ∑ u : ↥Ω_α, ∑ c : Fin 2, ∑ a : Fin 2, ‖Γ (w, c) (u, a) - FP (w, c) (u, a)‖ ^ 2 else 0) =
            ∑ u : ↥Ω_α, ∑ c : Fin 2, ∑ a : Fin 2,
              ‖Γ (⟨pos y, hmem⟩, c) (u, a) - FP (⟨pos y, hmem⟩, c) (u, a)‖ ^ 2 := by
          rw [Finset.sum_eq_single ⟨pos y, hmem⟩]
          · exact ite_eq_left rfl
          · intro w _ hne; exact ite_eq_right fun h => hne (Subtype.ext h)
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hrhs_eq]
        trans ∑ u : ↥Ω_α, ∑ a : Fin 2, ∑ c : Fin 2, ‖Γ (⟨pos y, hmem⟩, c) (u, a) - FP (⟨pos y, hmem⟩, c) (u, a)‖ ^ 2
        · refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun a _ => ?_
          have hent : (P_W * (Γ - FP)) y (u, a) =
              ∑ c : Fin 2, star (χ u₀.1 c) * (Γ (⟨pos y, hmem⟩, c) (u, a) - FP (⟨pos y, hmem⟩, c) (u, a)) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single ⟨pos y, hmem⟩]
            · simp [P_W]
            · intro w _ hne; refine Finset.sum_eq_zero fun c _ => ?_
              have hw : w.1 ≠ pos y := fun h => hne (Subtype.ext h)
              simp [P_W, hw]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hent]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2))
            (fun c => ‖χ u₀.1 c‖) (fun c => ‖Γ (⟨pos y, hmem⟩, c) (u, a) - FP (⟨pos y, hmem⟩, c) (u, a)‖)
          have hnorm_sum : ‖∑ c : Fin 2, star (χ u₀.1 c) * (Γ (⟨pos y, hmem⟩, c) (u, a) - FP (⟨pos y, hmem⟩, c) (u, a))‖ ≤
              ∑ c : Fin 2, ‖χ u₀.1 c‖ * ‖Γ (⟨pos y, hmem⟩, c) (u, a) - FP (⟨pos y, hmem⟩, c) (u, a)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => by rw [norm_mul, norm_star])
          calc ‖∑ c : Fin 2, star (χ u₀.1 c) * (Γ (⟨pos y, hmem⟩, c) (u, a) - FP (⟨pos y, hmem⟩, c) (u, a))‖ ^ 2
              ≤ (∑ c : Fin 2, ‖χ u₀.1 c‖ * ‖Γ (⟨pos y, hmem⟩, c) (u, a) - FP (⟨pos y, hmem⟩, c) (u, a)‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
            _ ≤ (∑ c : Fin 2, ‖χ u₀.1 c‖ ^ 2) *
                ∑ c : Fin 2, ‖Γ (⟨pos y, hmem⟩, c) (u, a) - FP (⟨pos y, hmem⟩, c) (u, a)‖ ^ 2 := hcs
            _ = ∑ c : Fin 2, ‖Γ (⟨pos y, hmem⟩, c) (u, a) - FP (⟨pos y, hmem⟩, c) (u, a)‖ ^ 2 := by
                rw [hχ u₀.1 u₀.2, one_mul]
        · refine Finset.sum_le_sum fun u _ => le_of_eq Finset.sum_comm
      · have h0 : ∀ (u : ↥Ω_α) (a : Fin 2), (P_W * (Γ - FP)) y (u, a) = 0 := fun u a => by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun c _ => ?_
          have hw : w.1 ≠ pos y := fun h => hmem (h ▸ w.2)
          simp [P_W, hw]
        simp_rw [h0, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
        exact Finset.sum_nonneg fun w _ => by
          split_ifs
          · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          · exact le_rfl
    rw [hsplit]
    calc Holes.matTraceNorm (P_W * (Γ - Γ * Γ) * P_Wᴴ + ((P_W * Γ) * (P_W * Γ)ᴴ - Y * Yᴴ))
        ≤ Holes.matTraceNorm (P_W * (Γ - Γ * Γ) * P_Wᴴ) +
            Holes.matTraceNorm ((P_W * Γ) * (P_W * Γ)ᴴ - Y * Yᴴ) := Holes.matTraceNorm_add_le _ _
      _ ≤ (P_W * (Γ - Γ * Γ) * P_Wᴴ).trace.re +
            (Holes.matHS (P_W * Γ) + Holes.matHS Y) * Holes.matHS (P_W * Γ - Y) := by
          rw [Holes.matTraceNorm_of_posSemidef hPW_psd]
          exact add_le_add le_rfl (Holes.traceNorm_gram_sub_le (P_W * Γ) Y)
      _ ≤ _ := add_le_add le_rfl (mul_le_mul (add_le_add hHS_PG hHS_Y) hHS_diff
          (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  · have htri : F_W - Y * Yᴴ = (F_W - F_W_res) + (F_W_res - Y * Yᴴ) := by abel
    rw [htri]
    exact (Holes.matTraceNorm_add_le _ _).trans (by linarith [hFW_sub_res, hres_tr_bd])

end TypicalWindowsCore

end HubbardFerro.Assembly
