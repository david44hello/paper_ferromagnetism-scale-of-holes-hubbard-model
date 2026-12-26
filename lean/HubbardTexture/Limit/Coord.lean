-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Pair.Lattice

/-! # Coordinates on the torus, in units of `μ^{1/2}`

The point `t` of the torus `(ℝ/ℤ)³` stands for the momentum `2π t`. We use the coordinates `x = 2π t / √μ` with `t` in
`(-1/2, 1/2]³`. -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open MeasureTheory
open scoped ENNReal

/-- The coordinates `x = 2π t / √μ`. -/
def tx (μ : ℝ) (t : TorMom 3) : Mom 3 :=
  WithLp.toLp 2 fun a => 2 * Real.pi / Real.sqrt μ * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) t).1 a

/-- The range of the coordinates. -/
def boxS (μ : ℝ) : Set (Mom 3) := {x | ∀ a, x a ∈ Set.Ioc (-(Real.pi / Real.sqrt μ)) (Real.pi / Real.sqrt μ)}

private theorem c_pos {μ : ℝ} (hμ : 0 < μ) : 0 < 2 * Real.pi / Real.sqrt μ :=
  div_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.mpr hμ)

private theorem c_half (μ : ℝ) : 2 * Real.pi / Real.sqrt μ * (1 / 2) = Real.pi / Real.sqrt μ := by
  ring

private theorem scale_mem {c h r : ℝ} (hc : 0 < c) (he : c * (1 / 2) = h) (hr : r ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) :
    c * r ∈ Set.Ioc (-h) h := by
  have h1 : -1 / 2 < r := hr.1
  have h2 : r ≤ 1 / 2 := hr.2
  have h3 : 0 < c * (r + 1 / 2) := mul_pos hc (by linarith)
  have h4 : 0 ≤ c * (1 / 2 - r) := mul_nonneg hc.le (by linarith)
  refine Set.mem_Ioc.mpr ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

private theorem scale_inv {c h r : ℝ} (hc : 0 < c) (he : c * (1 / 2) = h) (hr : c * r ∈ Set.Ioc (-h) h) :
    r ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
  have h1 : -h < c * r := hr.1
  have h2 : c * r ≤ h := hr.2
  refine Set.mem_Ioc.mpr ⟨?_, ?_⟩
  · by_contra hh
    have h3 : r ≤ -1 / 2 := not_lt.mp hh
    have h4 : 0 ≤ c * (-1 / 2 - r) := mul_nonneg hc.le (by linarith)
    nlinarith
  · by_contra hh
    have h3 : 1 / 2 < r := not_le.mp hh
    have h4 : 0 < c * (r - 1 / 2) := mul_pos hc (by linarith)
    nlinarith

private theorem scale_cancel {s p : ℝ} (hs : s ≠ 0) (hp : p ≠ 0) (r : ℝ) : s / (2 * p) * (2 * p / s * r) = r := by
  rw [← inv_div (2 * p) s]
  exact inv_mul_cancel_left₀ (div_ne_zero (mul_ne_zero two_ne_zero hp) hs) r

private theorem tx_apply (μ : ℝ) (t : TorMom 3) (a : Fin 3) :
    tx μ t a = 2 * Real.pi / Real.sqrt μ * (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (t a)).1 := by
  rfl

/-- Every coordinate comes from a representative in `(-1/2, 1/2]`. -/
private theorem tx_rep (μ : ℝ) (t : TorMom 3) (a : Fin 3) :
    ∃ r : ℝ, r ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) ∧ (r : UnitAddCircle) = t a ∧
      tx μ t a = 2 * Real.pi / Real.sqrt μ * r := by
  have h := Set.mem_Ioc.mp (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (t a)).2
  refine ⟨(AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (t a)).1, Set.mem_Ioc.mpr ⟨h.1, ?_⟩, ?_, tx_apply μ t a⟩
  · have h2 := h.2
    linarith
  · exact AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (-1 / 2 : ℝ))

/-- The representative in `(-1/2, 1/2]` is unique. -/
private theorem tx_eq_of_rep (μ : ℝ) (t : TorMom 3) (a : Fin 3) {x : ℝ} (hx : x ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2))
    (h : (x : UnitAddCircle) = t a) : tx μ t a = 2 * Real.pi / Real.sqrt μ * x := by
  have hx1 : -1 / 2 < x := hx.1
  have hx2 : x ≤ 1 / 2 := hx.2
  have hx' : x ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := Set.mem_Ioc.mpr ⟨hx1, by linarith⟩
  have e : (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (t a)).1 = x := by
    rw [← h]
    exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq hx')
  rw [tx_apply, e]

private theorem abs_tx {μ : ℝ} (hμ : 0 < μ) (t : TorMom 3) (a : Fin 3) :
    |tx μ t a| = 2 * Real.pi / Real.sqrt μ * ‖t a‖ := by
  obtain ⟨r, hr, hc, hx⟩ := tx_rep μ t a
  have hr1 : -1 / 2 < r := hr.1
  have hr2 : r ≤ 1 / 2 := hr.2
  have hn : ‖(r : UnitAddCircle)‖ = |r| := by
    refine (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr ?_
    rw [abs_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hx, ← hc, hn, abs_mul, abs_of_pos (c_pos hμ)]

private theorem norm_le_of_abs_le (x y : Mom 3) (h : ∀ a, |x a| ≤ |y a|) : ‖x‖ ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq x, EuclideanSpace.norm_eq y]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h a) 2

private theorem abs_apply_le_norm (x : Mom 3) (a : Fin 3) : |x a| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le x a

/-- The representative in `(-1/2, 1/2]` is a measurable function on the circle. -/
private theorem measurable_rep :
    Measurable fun u : UnitAddCircle => (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) u).1 := by
  have h0 : Measurable fun u : UnitAddCircle => AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) u :=
    (AddCircle.measurableEquivIoc (1 : ℝ) (-1 / 2 : ℝ)).measurable
  exact measurable_subtype_coe.comp h0

theorem measurable_tx (μ : ℝ) : Measurable (tx μ) := by
  have h : Measurable fun (t : TorMom 3) (a : Fin 3) =>
      2 * Real.pi / Real.sqrt μ * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) t).1 a := by
    refine measurable_pi_iff.mpr fun a => ?_
    have h1 : Measurable fun t : TorMom 3 => (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (t a)).1 :=
      measurable_rep.comp (measurable_pi_apply a)
    exact h1.const_mul (2 * Real.pi / Real.sqrt μ)
  exact (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp h

theorem measurableSet_boxS (μ : ℝ) : MeasurableSet (boxS μ) := by
  have e : boxS μ = ⋂ a : Fin 3, (fun x : Mom 3 => x a) ⁻¹'
      Set.Ioc (-(Real.pi / Real.sqrt μ)) (Real.pi / Real.sqrt μ) := by
    ext x
    rw [Set.mem_iInter]
    exact Iff.rfl
  rw [e]
  refine MeasurableSet.iInter fun a => ?_
  have hm : Measurable fun x : Mom 3 => x a :=
    (measurable_pi_apply a).comp (WithLp.measurable_ofLp 2 (Fin 3 → ℝ))
  exact hm measurableSet_Ioc

theorem tx_mem_boxS {μ : ℝ} (hμ : 0 < μ) (t : TorMom 3) : tx μ t ∈ boxS μ := by
  show ∀ a : Fin 3, tx μ t a ∈ Set.Ioc (-(Real.pi / Real.sqrt μ)) (Real.pi / Real.sqrt μ)
  intro a
  obtain ⟨r, hr, -, hx⟩ := tx_rep μ t a
  rw [hx]
  exact scale_mem (c_pos hμ) (c_half μ) hr

/-- The coordinate of `t` is a representative of `t`. -/
theorem coe_tx {μ : ℝ} (hμ : 0 < μ) (t : TorMom 3) (a : Fin 3) :
    ((Real.sqrt μ / (2 * Real.pi) * tx μ t a : ℝ) : UnitAddCircle) = t a := by
  obtain ⟨r, -, hc, hx⟩ := tx_rep μ t a
  have e : Real.sqrt μ / (2 * Real.pi) * tx μ t a = r := by
    rw [hx]
    exact scale_cancel (Real.sqrt_pos.mpr hμ).ne' Real.pi_ne_zero r
  rw [e]
  exact hc

/-- The unit box `(-1/2, 1/2]³`, with its projection to the torus, carries the invariant measure. -/
private theorem torus_mk :
    Measure.map (fun (x : Fin 3 → ℝ) (i : Fin 3) => ((x i : ℝ) : UnitAddCircle))
      ((volume : Measure (Fin 3 → ℝ)).restrict
        (Set.univ.pi fun _ : Fin 3 => Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1))) = (volume : Measure (TorMom 3)) := by
  have h := (measurePreserving_pi
    (fun _ : Fin 3 => (volume : Measure ℝ).restrict (Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)))
    (fun _ : Fin 3 => (volume : Measure UnitAddCircle))
    (f := fun _ (x : ℝ) => (x : UnitAddCircle))
    (fun _ => AddCircle.measurePreserving_mk (1 : ℝ) (-1 / 2 : ℝ))).map_eq
  have e : (volume : Measure (Fin 3 → ℝ)).restrict
      (Set.univ.pi fun _ : Fin 3 => Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)) =
      Measure.pi fun _ : Fin 3 => (volume : Measure ℝ).restrict (Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)) :=
    Measure.restrict_pi_pi (fun _ : Fin 3 => (volume : Measure ℝ))
      (fun _ : Fin 3 => Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1))
  rw [e]
  exact h

private theorem smul_toLp_apply (c : ℝ) (x : Fin 3 → ℝ) (a : Fin 3) :
    (c • WithLp.toLp 2 x : Mom 3) a = c * x a := by
  rfl

private theorem measurable_smul_toLp (c : ℝ) : Measurable fun x : Fin 3 → ℝ => (c • WithLp.toLp 2 x : Mom 3) :=
  (measurable_const_smul c : Measurable fun y : Mom 3 => c • y).comp (WithLp.measurable_toLp 2 (Fin 3 → ℝ))

private theorem map_smul_toLp {c : ℝ} (hc : c ≠ 0) :
    Measure.map (fun x : Fin 3 → ℝ => (c • WithLp.toLp 2 x : Mom 3)) volume =
      ENNReal.ofReal |(c ^ Module.finrank ℝ (Mom 3))⁻¹| • (volume : Measure (Mom 3)) := by
  have h1 : Measure.map (fun x : Fin 3 → ℝ => (c • WithLp.toLp 2 x : Mom 3)) volume =
      Measure.map (fun y : Mom 3 => c • y) (Measure.map (@WithLp.toLp 2 (Fin 3 → ℝ)) volume) :=
    (Measure.map_map (measurable_const_smul c : Measurable fun y : Mom 3 => c • y)
      (WithLp.measurable_toLp 2 (Fin 3 → ℝ))).symm
  have h2 : Measure.map (@WithLp.toLp 2 (Fin 3 → ℝ)) volume = (volume : Measure (Mom 3)) :=
    (PiLp.volume_preserving_toLp (Fin 3)).map_eq
  rw [h1, h2]
  exact Measure.map_addHaar_smul (volume : Measure (Mom 3)) hc

private theorem box_preimage {μ : ℝ} (hμ : 0 < μ) :
    (Set.univ.pi fun _ : Fin 3 => Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)) =
      (fun x : Fin 3 → ℝ => ((2 * Real.pi / Real.sqrt μ) • WithLp.toLp 2 x : Mom 3)) ⁻¹' boxS μ := by
  have e : (-1 / 2 + 1 : ℝ) = 1 / 2 := by norm_num
  rw [e]
  ext x
  constructor
  · intro h
    show ∀ a : Fin 3, ((2 * Real.pi / Real.sqrt μ) • WithLp.toLp 2 x : Mom 3) a ∈
      Set.Ioc (-(Real.pi / Real.sqrt μ)) (Real.pi / Real.sqrt μ)
    intro a
    rw [smul_toLp_apply]
    exact scale_mem (c_pos hμ) (c_half μ) (h a (Set.mem_univ a))
  · intro h a _
    have h' : ∀ a : Fin 3, ((2 * Real.pi / Real.sqrt μ) • WithLp.toLp 2 x : Mom 3) a ∈
      Set.Ioc (-(Real.pi / Real.sqrt μ)) (Real.pi / Real.sqrt μ) := h
    have h1 := h' a
    rw [smul_toLp_apply] at h1
    exact scale_inv (c_pos hμ) (c_half μ) h1

private theorem const_eq {μ : ℝ} (hμ : 0 < μ) :
    |((2 * Real.pi / Real.sqrt μ) ^ Module.finrank ℝ (Mom 3))⁻¹| = μ ^ (3 / 2 : ℝ) * ((2 * Real.pi) ^ 3)⁻¹ := by
  have h3 : Module.finrank ℝ (Mom 3) = 3 := finrank_euclideanSpace_fin
  have hs : μ ^ (3 / 2 : ℝ) = Real.sqrt μ ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hμ.le]
    norm_num
  rw [h3, hs, abs_of_pos (inv_pos.mpr (pow_pos (c_pos hμ) 3)), div_pow, inv_div, div_eq_mul_inv]

/-- On the unit box, `tx` of the class of `x` is `(2π / √μ) x`. -/
private theorem tx_mk (μ : ℝ) (x : Fin 3 → ℝ)
    (hx : x ∈ Set.univ.pi fun _ : Fin 3 => Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)) :
    tx μ (fun i => ((x i : ℝ) : UnitAddCircle)) = ((2 * Real.pi / Real.sqrt μ) • WithLp.toLp 2 x : Mom 3) := by
  refine PiLp.ext fun a => ?_
  have hxa : x a ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := hx a (Set.mem_univ a)
  have h1 : -1 / 2 < x a := hxa.1
  have h2 : x a ≤ -1 / 2 + 1 := hxa.2
  exact (tx_eq_of_rep μ (fun i => ((x i : ℝ) : UnitAddCircle)) a (x := x a)
    (Set.mem_Ioc.mpr ⟨h1, by linarith⟩) rfl).trans (smul_toLp_apply _ x a).symm

/-- The projection `ℝ³ → (ℝ/ℤ)³` is measurable. -/
private theorem measurable_mk3 :
    Measurable fun (x : Fin 3 → ℝ) (i : Fin 3) => ((x i : ℝ) : UnitAddCircle) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have h1 : Measurable fun r : ℝ => (r : UnitAddCircle) := AddCircle.measurable_mk'
  have h2 : Measurable fun x : Fin 3 → ℝ => x i := measurable_pi_apply i
  exact h1.comp h2

/-- The invariant probability measure in these coordinates. -/
theorem map_tx {μ : ℝ} (hμ : 0 < μ) :
    Measure.map (tx μ) (volume : Measure (TorMom 3)) =
      ENNReal.ofReal (μ ^ (3 / 2 : ℝ)) • (momMeasure 3).restrict (boxS μ) := by
  have hbox : MeasurableSet (Set.univ.pi fun _ : Fin 3 => Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hmk : Measurable fun (x : Fin 3 → ℝ) (i : Fin 3) => ((x i : ℝ) : UnitAddCircle) := measurable_mk3
  have h1 : (fun x : Fin 3 → ℝ => tx μ (fun i => ((x i : ℝ) : UnitAddCircle)))
      =ᵐ[(volume : Measure (Fin 3 → ℝ)).restrict
        (Set.univ.pi fun _ : Fin 3 => Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1))]
      fun x => ((2 * Real.pi / Real.sqrt μ) • WithLp.toLp 2 x : Mom 3) :=
    Set.EqOn.aeEq_restrict (fun x hx => tx_mk μ x hx) hbox
  have h2 : Measure.map (tx μ) (volume : Measure (TorMom 3)) =
      Measure.map (fun x : Fin 3 → ℝ => tx μ (fun i => ((x i : ℝ) : UnitAddCircle)))
        ((volume : Measure (Fin 3 → ℝ)).restrict
          (Set.univ.pi fun _ : Fin 3 => Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1))) :=
    (congrArg (Measure.map (tx μ)) torus_mk).symm.trans (Measure.map_map (measurable_tx μ) hmk)
  rw [h2, Measure.map_congr h1, box_preimage hμ,
    ← Measure.restrict_map (measurable_smul_toLp _) (measurableSet_boxS μ), map_smul_toLp (c_pos hμ).ne',
    const_eq hμ, ENNReal.ofReal_mul (Real.rpow_nonneg hμ.le _), momMeasure, Measure.restrict_smul,
    Measure.restrict_smul, smul_smul]

/-- The coordinates are additive as long as the sum stays inside of the box. -/
theorem tx_add_of_lt {μ : ℝ} (hμ : 0 < μ) (t k : TorMom 3) (h : ‖tx μ t + tx μ k‖ < Real.pi / Real.sqrt μ) :
    tx μ (t + k) = tx μ t + tx μ k := by
  refine PiLp.ext fun a => ?_
  obtain ⟨r, -, hr, hx⟩ := tx_rep μ t a
  obtain ⟨s, -, hs, hy⟩ := tx_rep μ k a
  have hadd : (tx μ t + tx μ k) a = 2 * Real.pi / Real.sqrt μ * (r + s) := by
    rw [PiLp.add_apply, hx, hy]
    ring
  have hle : |2 * Real.pi / Real.sqrt μ * (r + s)| < Real.pi / Real.sqrt μ := by
    rw [← hadd]
    exact (abs_apply_le_norm _ a).trans_lt h
  have hm : r + s ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) :=
    scale_inv (c_pos hμ) (c_half μ) (Set.mem_Ioc.mpr ⟨(abs_lt.mp hle).1, (abs_lt.mp hle).2.le⟩)
  have hcl : ((r + s : ℝ) : UnitAddCircle) = (t + k) a := by
    show ((r + s : ℝ) : UnitAddCircle) = t a + k a
    rw [← hr, ← hs]
    exact AddCircle.coe_add (1 : ℝ) r s
  exact (tx_eq_of_rep μ (t + k) a hm hcl).trans hadd.symm

theorem norm_tx_neg {μ : ℝ} (hμ : 0 < μ) (t : TorMom 3) : ‖tx μ (-t)‖ = ‖tx μ t‖ := by
  have h : ∀ a, |tx μ (-t) a| = |tx μ t a| := by
    intro a
    have e : ‖(-t) a‖ = ‖t a‖ := norm_neg (t a)
    rw [abs_tx hμ (-t) a, abs_tx hμ t a, e]
  exact le_antisymm (norm_le_of_abs_le _ _ fun a => (h a).le) (norm_le_of_abs_le _ _ fun a => (h a).ge)

/-- The vector of the absolute values of the coordinates. -/
private theorem norm_abs_le (x : Mom 3) : ‖(WithLp.toLp 2 fun a => |x a| : Mom 3)‖ ≤ ‖x‖ :=
  norm_le_of_abs_le _ _ fun a => (abs_abs (x a)).le

theorem norm_tx_add_le {μ : ℝ} (hμ : 0 < μ) (t k : TorMom 3) : ‖tx μ (t + k)‖ ≤ ‖tx μ t‖ + ‖tx μ k‖ := by
  have h1 : ‖tx μ (t + k)‖ ≤
      ‖(WithLp.toLp 2 fun a => |tx μ t a| : Mom 3) + (WithLp.toLp 2 fun a => |tx μ k a| : Mom 3)‖ := by
    refine norm_le_of_abs_le _ _ fun a => ?_
    have e : ((WithLp.toLp 2 fun a => |tx μ t a| : Mom 3) + (WithLp.toLp 2 fun a => |tx μ k a| : Mom 3)) a =
        |tx μ t a| + |tx μ k a| := rfl
    have hn : ‖(t + k) a‖ ≤ ‖t a‖ + ‖k a‖ := norm_add_le (t a) (k a)
    rw [e, abs_of_nonneg (add_nonneg (abs_nonneg (tx μ t a)) (abs_nonneg (tx μ k a))), abs_tx hμ (t + k) a,
      abs_tx hμ t a, abs_tx hμ k a, ← mul_add]
    exact mul_le_mul_of_nonneg_left hn (c_pos hμ).le
  exact h1.trans ((norm_add_le _ _).trans (add_le_add (norm_abs_le (tx μ t)) (norm_abs_le (tx μ k))))

/-- Inside of the open box the coordinates are odd. -/
private theorem tx_neg_of_lt {μ : ℝ} (hμ : 0 < μ) (k : TorMom 3) (h : ‖tx μ k‖ < Real.pi / Real.sqrt μ) :
    tx μ (-k) = -tx μ k := by
  refine PiLp.ext fun a => ?_
  obtain ⟨s, -, hs, hx⟩ := tx_rep μ k a
  have hle : |2 * Real.pi / Real.sqrt μ * s| < Real.pi / Real.sqrt μ := by
    rw [← hx]
    exact (abs_apply_le_norm _ a).trans_lt h
  have hb := abs_lt.mp hle
  have hm : -s ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
    refine scale_inv (c_pos hμ) (c_half μ) ?_
    rw [mul_neg]
    exact Set.mem_Ioc.mpr ⟨neg_lt_neg hb.2, (neg_lt.mp hb.1).le⟩
  have hcl : ((-s : ℝ) : UnitAddCircle) = (-k) a := by
    show ((-s : ℝ) : UnitAddCircle) = -k a
    rw [← hs]
    exact AddCircle.coe_neg (1 : ℝ)
  have hneg : (-tx μ k) a = 2 * Real.pi / Real.sqrt μ * (-s) := by
    rw [PiLp.neg_apply, hx, mul_neg]
  exact (tx_eq_of_rep μ (-k) a hm hcl).trans hneg.symm

/-- If one of the points `t`, `t + k` is close to the origin and `k` is not too large, then the coordinates are additive. -/
theorem tx_add_of_near {μ : ℝ} (hμ : 0 < μ) (t k : TorMom 3) {R S : ℝ} (hk : ‖tx μ k‖ ≤ S)
    (h : ‖tx μ t‖ ≤ R ∨ ‖tx μ (t + k)‖ ≤ R) (hRS : R + S < Real.pi / Real.sqrt μ) :
    tx μ (t + k) = tx μ t + tx μ k := by
  rcases h with h | h
  · exact tx_add_of_lt hμ t k ((norm_add_le _ _).trans_lt (by linarith))
  · have hR : 0 ≤ R := (norm_nonneg _).trans h
    have hneg : tx μ (-k) = -tx μ k := tx_neg_of_lt hμ k (by linarith)
    have h3 : ‖tx μ (t + k) + tx μ (-k)‖ < Real.pi / Real.sqrt μ := by
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_tx_neg hμ k]
      linarith
    have h4 := tx_add_of_lt hμ (t + k) (-k) h3
    rw [add_neg_cancel_right, hneg] at h4
    rw [h4]
    exact (neg_add_cancel_right _ _).symm

end HubbardTexture
