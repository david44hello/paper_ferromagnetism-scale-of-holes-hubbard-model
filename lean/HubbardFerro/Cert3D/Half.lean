-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.Radial

/-! # The symmetry `|p| ↔ |p + K|` -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set
open scoped ENNReal

private theorem sgn2_comm (i j : Bool) : sgn2 i j = sgn2 j i := by
  cases i <;> cases j <;> rfl

private theorem nSide_swap (i j : Bool) (A B k : ℝ) : nSide i j A B k = nSide j i B A k := by
  unfold nSide
  rw [sgn2_comm i j]
  ring

private theorem uSide_swap (i j : Bool) (A B k : ℝ) : uSide i j A B k = uSide j i B A k := by
  unfold uSide
  rw [nSide_swap i j A B k]
  ring

private theorem bSide_swap (i j : Bool) (A B k : ℝ) : bSide i j A B k = bSide j i B A k := by
  unfold bSide
  rw [nSide_swap i j A B k, Bool.and_comm i j, add_comm (mSide i A) (mSide j B)]

private theorem phiSide_swap (i j : Bool) (A B k : ℝ) : phiSide i j A B k = phiSide j i B A k := by
  unfold phiSide
  rw [bSide_swap i j A B k, uSide_swap i j A B k]

theorem phi_swap (A B k : ℝ) : phi A B k = phi B A k := by
  unfold phi
  exact phiSide_swap _ _ A B k

/-- The diagonal of the plane is a null set. -/
private theorem volume_diag : volume {z : ℝ × ℝ | z.1 = z.2} = 0 := by
  rw [Measure.volume_eq_prod, Measure.measure_prod_null (measurableSet_eq_fun measurable_fst measurable_snd)]
  refine Filter.Eventually.of_forall fun x => ?_
  have h : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {x} := by
    ext y
    exact ⟨fun h1 => Eq.symm h1, fun h1 => Eq.symm h1⟩
  change volume (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2}) = 0
  rw [h]
  exact measure_singleton x

/-- The swap carries the part `B < A` of a symmetric set to the part `A < B`. -/
private theorem swap_preimage (S : Set (ℝ × ℝ)) (hs : ∀ z ∈ S, z.swap ∈ S) :
    Prod.swap ⁻¹' (S ∩ {z : ℝ × ℝ | z.1 < z.2}) = S \ {z : ℝ × ℝ | z.1 ≤ z.2} := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : z.swap.swap ∈ S := hs _ h1
    rw [Prod.swap_swap] at h3
    have h4 : z.2 < z.1 := h2
    exact ⟨h3, fun h5 => absurd h4 (not_lt.mpr h5)⟩
  · rintro ⟨h1, h2⟩
    have h3 : z.2 < z.1 := not_le.mp h2
    exact ⟨hs z h1, h3⟩

private theorem lintegral_swap_half (S : Set (ℝ × ℝ)) (hs : ∀ z ∈ S, z.swap ∈ S) (f : ℝ × ℝ → ℝ≥0∞)
    (hf : ∀ z, f z.swap = f z) :
    ∫⁻ z in S \ {z : ℝ × ℝ | z.1 ≤ z.2}, f z = ∫⁻ z in S ∩ {z : ℝ × ℝ | z.1 < z.2}, f z := by
  have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := Measure.measurePreserving_swap
  have hemb : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).measurableEmbedding
  have h := hmp.setLIntegral_comp_preimage_emb hemb f (S ∩ {z : ℝ × ℝ | z.1 < z.2})
  rw [swap_preimage S hs] at h
  exact (lintegral_congr fun z => (hf z).symm).trans h

private theorem lintegral_lt_eq_le (S : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ z in S ∩ {z : ℝ × ℝ | z.1 < z.2}, f z = ∫⁻ z in S ∩ {z : ℝ × ℝ | z.1 ≤ z.2}, f z := by
  refine setLIntegral_congr (ae_eq_set.mpr ⟨measure_mono_null ?_ volume_diag, measure_mono_null ?_ volume_diag⟩)
  · rintro z ⟨⟨h1, h2⟩, h3⟩
    have h4 : z.1 < z.2 := h2
    exact (h3 ⟨h1, h4.le⟩).elim
  · rintro z ⟨⟨h1, h2⟩, h3⟩
    have h4 : z.1 ≤ z.2 := h2
    exact le_antisymm h4 (not_lt.mp fun h5 => h3 ⟨h1, h5⟩)

/-- The integral of a symmetric function over a symmetric set is twice the integral over the half `A ≤ B`. -/
theorem lintegral_half (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hs : ∀ z ∈ S, z.swap ∈ S) (f : ℝ × ℝ → ℝ≥0∞)
    (hf : ∀ z, f z.swap = f z) :
    ∫⁻ z in S, f z = 2 * ∫⁻ z in S ∩ {z | z.1 ≤ z.2}, f z := by
  have hle : MeasurableSet {z : ℝ × ℝ | z.1 ≤ z.2} := measurableSet_le measurable_fst measurable_snd
  have h := lintegral_inter_add_sdiff (μ := volume) f S hle
  rw [lintegral_swap_half S hs f hf, lintegral_lt_eq_le S f] at h
  rw [← h, two_mul]

end HubbardFerro.Cert3D
