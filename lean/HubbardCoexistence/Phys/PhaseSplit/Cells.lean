-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseSplit.Volumes
import Mathlib

/-! # Section 8: sorting the cells by their readings -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Split

open scoped BigOperators

open Classical in
/-- Small errors give a two-phase ensemble, the low cells being those with a reading at most half the
maximal density. -/
theorem isPhaseSplit_of {D L n : ℕ} [NeZero L] (l : ℕ) {η τ e δ T V : ℝ}
    (ha : 0 < exchangeDensity D) (Ψ : Fin n → TJConf (Site D L) → ℂ)
    (r : Fin n → (Fin D → Fin (L + 1)) → ℝ) (hr : ∀ ω i, 0 ≤ r ω i) (hn : ∑ ω, nsq (Ψ ω) = 1)
    (hτ : 0 ≤ τ) (hτη : 14 * τ ≤ η) (he : 0 ≤ e) (heτ : e ≤ τ)
    (hvac : ∑ ω, ∑ x, vacProb x (Ψ ω) ≤ η * (L : ℝ) ^ D)
    (hcell : ∀ ω i, 0 ≤ cellSinglets l i (Ψ ω) ∧
      cellSinglets l i (Ψ ω) ≤ (exchangeDensity D + e) * cellVol l Ψ ω i)
    (hA : defA (exchangeDensity D) (cellVol l Ψ) (fun ω i => cellSinglets l i (Ψ ω)) (SmallCell l δ Ψ) ≤
      5 * τ * (L : ℝ) ^ D)
    (hB : readB (cellVol l Ψ) r (SmallCell l δ Ψ) (MixedCell l δ Ψ) ≤ 2 * τ * (L : ℝ) ^ D)
    (hC : volC (cellVol l Ψ) (MixedCell l δ Ψ) ≤ τ * (L : ℝ) ^ D)
    (hC' : exchangeDensity D * volC (cellVol l Ψ) (MixedCell l δ Ψ) ≤ τ * (L : ℝ) ^ D)
    (hR : errR (cellVol l Ψ) (fun ω i => cellSinglets l i (Ψ ω)) r ≤ τ * (L : ℝ) ^ D)
    (hAll : dsum (fun ω i => exchangeDensity D * cellVol l Ψ ω i - cellSinglets l i (Ψ ω)) ≤
      T * (L : ℝ) ^ D)
    (hV : V * (L : ℝ) ^ D ≤ ∑ ω, ((Finset.univ.filter fun x : Site D L =>
        δ * Real.sqrt (nsq (Ψ ω)) < vacAmp (Ψ ω) x).card : ℝ) * nsq (Ψ ω)) :
    ∃ (low : Fin n → Finset (Fin D → Fin (L + 1))) (p : ℝ), IsPhaseSplit D L l η p Ψ low ∧
      exchangeDensity D / 2 * p ≤ T + 2 * τ ∧ V ≤ p + (4 / exchangeDensity D + 1) * τ := by
  set a := exchangeDensity D with hadef
  set N : ℝ := (L : ℝ) ^ D with hNdef
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hN : 0 < N := by positivity
  have ht := cellVol_nonneg l Ψ
  have htot : dsum (cellVol l Ψ) = N := dsum_cellVol l Ψ hn
  have heN : e * N ≤ τ * N := by gcongr
  have hτN : 14 * τ * N ≤ η * N := by gcongr
  have hτN0 : 0 ≤ τ * N := by positivity
  have h1 := low_singlets_le (A := SmallCell l δ Ψ) (C := MixedCell l δ Ψ) ha he ht hr
    (fun ω i => (hcell ω i).2)
  have h2 := high_singlets_le (A := SmallCell l δ Ψ) (C := MixedCell l δ Ψ) ha he ht hr
    (fun ω i => (hcell ω i).1) (fun ω i => (hcell ω i).2)
  have h3 := low_volume_le (r := r) he ht (fun ω i => (hcell ω i).2)
  have h4 := large_volume_le (A := SmallCell l δ Ψ) (C := MixedCell l δ Ψ) ha ht hr
  rw [htot] at h1 h2 h3
  have h5 := large_sites l δ Ψ
  set vol := dsum fun ω i => if r ω i ≤ a / 2 then cellVol l Ψ ω i else 0 with hvol
  have hlowvol : (∑ ω, ∑ x : Site D L,
      if torCell l x ∈ Finset.univ.filter fun i => r ω i ≤ a / 2 then nsq (Ψ ω) else 0) = vol := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [sum_site_cell_const l fun i => if i ∈ Finset.univ.filter fun i => r ω i ≤ a / 2 then
      nsq (Ψ ω) else 0]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold cellVol
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp
  refine ⟨fun ω => Finset.univ.filter fun i => r ω i ≤ a / 2, vol / N,
    ⟨hn, hvac, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hlowvol, ← hNdef, div_mul_cancel₀ _ hN.ne']
  · have e1 : (∑ ω, ∑ i ∈ Finset.univ.filter (fun i => r ω i ≤ a / 2), cellSinglets l i (Ψ ω)) =
        dsum fun ω i => if r ω i ≤ a / 2 then cellSinglets l i (Ψ ω) else 0 :=
      Finset.sum_congr rfl fun ω _ => by rw [Finset.sum_filter]
    rw [e1]
    linarith
  · have e1 : (∑ ω, ∑ i ∈ (Finset.univ.filter (fun i => r ω i ≤ a / 2))ᶜ,
        (a * cellCard D L l i * nsq (Ψ ω) - cellSinglets l i (Ψ ω))) =
        dsum fun ω i => if r ω i ≤ a / 2 then 0 else a * cellVol l Ψ ω i - cellSinglets l i (Ψ ω) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.compl_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = if r ω i ≤ a / 2 then 0 else a * cellVol l Ψ ω i - cellSinglets l i (Ψ ω)
      rw [ite_not]
      unfold cellVol
      split_ifs
      · rfl
      · ring
    rw [e1]
    refine h2.trans ?_
    linarith
  · rw [← mul_div_assoc, div_le_iff₀ hN]
    linarith
  · have h6 : 2 / a * readB (cellVol l Ψ) r (SmallCell l δ Ψ) (MixedCell l δ Ψ) ≤
        2 / a * (2 * τ * N) := by gcongr
    have h7 : V * N ≤ vol + 2 / a * (2 * τ * N) + τ * N := by linarith
    have h8 : V * N ≤ (vol / N + (4 / a + 1) * τ) * N := by
      refine h7.trans (le_of_eq ?_)
      field_simp
      ring
    exact le_of_mul_le_mul_right h8 hN

end HubbardCoexistence.Phys.Split
