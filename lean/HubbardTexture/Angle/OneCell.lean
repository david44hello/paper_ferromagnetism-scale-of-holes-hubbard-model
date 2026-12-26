-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Spin.Wall
public import HubbardDoping.Spin.OneCell
public import HubbardDoping.Spin.Moments
public import HubbardDoping.Spin.Weights
public import HubbardDoping.Spin.Addition
public import HubbardTexture.Angle.Parts

/-! # One more spin in a cell (the estimates in the proof of Lemma 6.1)

`A` are the spins of a cell without the spin at `s`. The vectors of the cell `A ∪ {s}` are compared with the products of the
vectors of `A` and a spin at `s` in the direction `χ`, or in the opposite direction. -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin
open MeasureTheory Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `b_{χ,B} ⊗ χ_s` for a set `B` of flipped sites of `A`. -/
def alignVec (A : Finset V) (s : V) (p : Label V) (σ : Cfg V) : ℂ := cellVec A p σ * dirVec p.1 (σ s)

/-- `b_{χ,B} ⊗ χ_s^⊥`. -/
def flippedVec (A : Finset V) (s : V) (p : Label V) (σ : Cfg V) : ℂ := cellVec A p σ * perp (dirVec p.1) (σ s)

/-- For one label: the two products have together the weight of `b_{χ,B}`. -/
theorem partNorm_align_flipped (A : Finset V) (s : V) (hs : s ∉ A) (p : Label V) (Ψ : Cfg V → ℂ) :
    partNorm (insert s A) (alignVec A s p) Ψ + partNorm (insert s A) (flippedVec A s p) Ψ =
      partNorm A (cellVec A p) Ψ := by
  obtain ⟨Φ, h0, h1⟩ := partNorm_factor A (cellVec A p) Ψ
  have hd : Disjoint {s} A := Finset.disjoint_singleton_left.mpr hs
  have hu : insert s A = A ∪ {s} := by
    rw [Finset.insert_eq, Finset.union_comm]
  have hb (b : Fin 2 → ℂ) : ∀ σ τ : Cfg V, (∀ y ∈ ({s} : Finset V), σ y = τ y) → b (σ s) = b (τ s) :=
    fun σ τ h => by rw [h s (Finset.mem_singleton_self s)]
  have h2 := h1 {s} (fun σ => dirVec p.1 (σ s)) hd (hb _)
  have h3 := h1 {s} (fun σ => perp (dirVec p.1) (σ s)) hd (hb _)
  rw [← h0, ← partNorm_site_resolution s p.1 Φ, ← h2, ← h3, hu]
  rfl

theorem measurable_alignVec (A : Finset V) (s : V) (σ : Cfg V) : Measurable fun p : Label V => alignVec A s p σ :=
  (measurable_cellVec_label A σ).mul (measurable_dirVec_label (σ s))

theorem measurable_flippedVec (A : Finset V) (s : V) (σ : Cfg V) : Measurable fun p : Label V => flippedVec A s p σ :=
  (measurable_cellVec_label A σ).mul (measurable_perp_label (σ s))

theorem alignVec_congr (A : Finset V) (s : V) (p : Label V) (σ τ : Cfg V) (h : ∀ y ∈ insert s A, σ y = τ y) :
    alignVec A s p σ = alignVec A s p τ := by
  unfold alignVec
  rw [cellVec_congr A p σ τ fun y hy => h y (Finset.mem_insert_of_mem hy), h s (Finset.mem_insert_self s A)]

theorem flippedVec_congr (A : Finset V) (s : V) (p : Label V) (σ τ : Cfg V) (h : ∀ y ∈ insert s A, σ y = τ y) :
    flippedVec A s p σ = flippedVec A s p τ := by
  unfold flippedVec
  rw [cellVec_congr A p σ τ fun y hy => h y (Finset.mem_insert_of_mem hy), h s (Finset.mem_insert_self s A)]

/-- The products `b_{χ,B} ⊗ χ_s` and `b_{χ,B} ⊗ χ_s^⊥` together resolve the identity. -/
theorem product_resolution (A : Finset V) (s : V) (hs : s ∉ A) (Ψ : Cfg V → ℂ) :
    Integrable (fun p : Label V => partNorm (insert s A) (alignVec A s p) Ψ) (labelMeasure V) ∧
    Integrable (fun p : Label V => partNorm (insert s A) (flippedVec A s p) Ψ) (labelMeasure V) ∧
    ∫ p : Label V, partNorm (insert s A) (alignVec A s p) Ψ ∂labelMeasure V +
      ∫ p : Label V, partNorm (insert s A) (flippedVec A s p) Ψ ∂labelMeasure V = sqn Ψ := by
  have hc := (integrable_partNorm_cellVec A Ψ).2
  have hm1 := measurable_partNorm_fun (insert s A) (alignVec A s) (measurable_alignVec A s) Ψ
  have hm2 := measurable_partNorm_fun (insert s A) (flippedVec A s) (measurable_flippedVec A s) Ψ
  have hsum := fun p : Label V => partNorm_align_flipped A s hs p Ψ
  have h1 : Integrable (fun p : Label V => partNorm (insert s A) (alignVec A s p) Ψ) (labelMeasure V) := by
    refine hc.mono' hm1.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (partNorm_nn _ _ _), ← hsum p]
    exact le_add_of_nonneg_right (partNorm_nn _ _ _)
  have h2 : Integrable (fun p : Label V => partNorm (insert s A) (flippedVec A s p) Ψ) (labelMeasure V) := by
    refine hc.mono' hm2.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (partNorm_nn _ _ _), ← hsum p]
    exact le_add_of_nonneg_left (partNorm_nn _ _ _)
  refine ⟨h1, h2, ?_⟩
  rw [← integral_add h1 h2, ← lemma_3_1_resolution A Ψ]
  exact integral_congr_ae (Filter.Eventually.of_forall hsum)

end HubbardTexture
