-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseCells
public import HubbardCoexistence.Phys.PhaseMeasure
public import HubbardCoexistence.Phys.PhaseCutoff
public import HubbardCoexistence.Phys.PhaseVolume
public import HubbardCoexistence.Phys.TheoremTwo
public import HubbardCoexistence.Phys.PhaseSplit.Measured
public import HubbardCoexistence.Phys.PhaseSplit.Energy
public import HubbardCoexistence.Phys.PhaseSplit.Cells
public import HubbardCoexistence.Phys.PhaseSplit.Final
public import HubbardCoexistence.Phys.PhaseSplit.Scale
import Mathlib

/-! # Two phases with positive volume fractions (Section 8) -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators
open Split

/-- An almost minimizing ensemble at scaled hole density `c` splits into two kinds of cells. In total over
the cells and the members, the first kind has almost no singlets and the second kind almost the maximal number. -/
theorem phase_split (d : Dim) : ∃ c₀ cl Ch : ℝ, 0 < c₀ ∧ 0 < cl ∧ 0 < Ch ∧ Ch * c₀ < 1 ∧
    ∀ c η : ℝ, 0 < c → c < c₀ → 0 < η → ∃ R₀ M₀ δ₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧ 0 < δ₀ ∧
      ∀ (L : ℕ) [NeZero L] (U : ℝ) (h n : ℕ) (Φ : Fin n → TJConf (Site d.toNat L) → ℂ) (k : Fin n → ℕ),
        IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ L →
        h ≤ torusSites d L → |holeDensity d L h * polaronR d U ^ d.toReal - c| ≤ δ₀ →
        (∀ ω, SuppOn (fun η => (holes η).card = h + k ω) (Φ ω)) → ∑ ω, nsq (Φ ω) = 1 →
        (∑ ω, qf (tjMat (stdSign _) (torusGraph d.toNat L) (exchangeJ U)) (Φ ω)) ≤
          ∑ ω, eTJ (torusGraph d.toNat L) (exchangeJ U) (h + k ω) * nsq (Φ ω) +
            δ₀ * exchangeJ U * (L : ℝ) ^ d.toNat →
        (∑ ω, (qf (tjMat (stdSign _) (torusGraph d.toNat L) (exchangeJ U)) (Φ ω) +
            2 * d.toNat * k ω * nsq (Φ ω))) ≤
          eTJ (torusGraph d.toNat L) (exchangeJ U) h + δ₀ * exchangeJ U * (L : ℝ) ^ d.toNat →
        (∑ ω, k ω * nsq (Φ ω)) ≤ δ₀ * h →
        ∃ (l n' : ℕ) (Ψ : Fin n' → TJConf (Site d.toNat L) → ℂ)
          (low : Fin n' → Finset (Fin d.toNat → Fin (L + 1))) (p : ℝ),
          1 / η ≤ l ∧ (l : ℝ) ≤ η * L ∧ cl * c ≤ p ∧ p ≤ Ch * c ∧
          IsPhaseSplit d.toNat L l η p Ψ low ∧
          ∀ (x : Site d.toNat L) (W : Window d.toNat) (σ τ : W → Fin 2),
            (Function.Injective fun i : W => toTorus L i.1) → (W.card : ℝ) ≤ 1 / η →
            ‖∑ ω, windowMat (Ψ ω) x W σ τ - ∑ ω, windowMat (Φ ω) x W σ τ‖ ≤ η := by
  have hD : 2 ≤ d.toNat := by cases d <;> norm_num [Dim.toNat]
  have hD1 : 1 ≤ d.toNat := by omega
  have hD23 : d.toNat = 2 ∨ d.toNat = 3 := by cases d <;> simp [Dim.toNat]
  obtain ⟨-, ha⟩ := exchange_density_tendsto d.toNat hD1
  obtain ⟨c₁, hc₁, Hcell⟩ := cellSinglets_le d.toNat hD1
  obtain ⟨c₂, hc₂, Hsum⟩ := sum_cellSinglets d.toNat
  obtain ⟨c₃, hc₃, Hmax⟩ := torus_exMax d.toNat hD1
  obtain ⟨c₄, hc₄, Hmix⟩ := mixed_cells d.toNat
  obtain ⟨c₅, hc₅, Hmeas⟩ := measured_ensemble d.toNat hD
  obtain ⟨c₆, hc₆, Hsmall⟩ := small_cells d.toNat hD
  obtain ⟨c₇, hc₇, Hvol⟩ := volume_sum d.toNat hD
  obtain ⟨R₈, M₈, c₈, hR₈, hM₈, hc₈, Hground⟩ := ground_upper d
  obtain ⟨b, hb, hb1, hbg⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ 40 * (c₇ * c₈) * b ≤ 1 := by
    refine ⟨min 1 (1 / (40 * (c₇ * c₈))), by positivity, min_le_left _ _, ?_⟩
    calc 40 * (c₇ * c₈) * min 1 (1 / (40 * (c₇ * c₈))) ≤ 40 * (c₇ * c₈) * (1 / (40 * (c₇ * c₈))) := by
          gcongr; exact min_le_right _ _
      _ = 1 := by field_simp
  have hcl : 0 < (b / 2) ^ d.toNat / (8 * c₇) := by positivity
  refine ⟨min (1 / 4) (exchangeDensity d.toNat / (8 * c₈)), (b / 2) ^ d.toNat / (8 * c₇),
    4 * c₈ / exchangeDensity d.toNat, by positivity, hcl, by positivity, ?_, ?_⟩
  · calc 4 * c₈ / exchangeDensity d.toNat * min (1 / 4) (exchangeDensity d.toNat / (8 * c₈))
        ≤ 4 * c₈ / exchangeDensity d.toNat * (exchangeDensity d.toNat / (8 * c₈)) := by
          gcongr; exact min_le_right _ _
      _ = 1 / 2 := by field_simp; norm_num
      _ < 1 := by norm_num
  intro c η hc hcc hη
  have hc4 : c ≤ 1 / 4 := hcc.le.trans (min_le_left _ _)
  obtain ⟨τ, ε₀, θ, σ, δ₀, K, q, hp⟩ :=
    exists_params (c₇ := c₇) (exchangeDensity d.toNat) c₁ c₂ c₃ c₄ c₅ c₆ hc hη hc₈ hcl
  have hσ := hp.σ_pos
  have hσ1 : σ ≤ 1 := by linarith [hp.σ_one]
  obtain ⟨R₁, hR₁, Hscale⟩ := exists_scale d.toNat hD23 hσ hσ1
  refine ⟨max (max R₈ R₁) (max (1 / σ) (2 / b)), max M₈ 100, δ₀,
    lt_of_lt_of_le hR₈ ((le_max_left _ _).trans (le_max_left _ _)),
    lt_of_lt_of_le hM₈ (le_max_left _ _), hp.δ_pos, ?_⟩
  intro L _ U h n Φ k hL hU hR hLR hhN hdens hsupp hn hE1 hE2 hk
  -- scales
  have hRp := polaronR_pos d hU
  have hJ := exchangeJ_pos hU
  have hJR := exchangeJ_mul d hU
  have hL3 : 3 ≤ L := by have := hL.1; omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL100 : 100 * polaronR d U ≤ L := le_trans (by gcongr; exact le_max_right _ _) hLR
  have hL8 : M₈ * polaronR d U ≤ L := le_trans (by gcongr; exact le_max_left _ _) hLR
  have hN : (0 : ℝ) < (L : ℝ) ^ d.toNat := by positivity
  have hdens' : |(h : ℝ) * polaronR d U ^ d.toNat / (L : ℝ) ^ d.toNat - c| ≤ δ₀ := by
    have e : holeDensity d L h * polaronR d U ^ d.toReal =
        (h : ℝ) * polaronR d U ^ d.toNat / (L : ℝ) ^ d.toNat := by
      unfold holeDensity torusSites
      rw [toReal_eq, Real.rpow_natCast]; push_cast; ring
    rwa [e] at hdens
  have hg := fun hh hd => Hground L U c h hL hU
    (((le_max_left _ _).trans (le_max_left _ _)).trans hR) hL8 hh hhN hc (by linarith only [hc4]) hd
  clear hLR hL8 hdens
  generalize exchangeJ U = J at *
  generalize polaronR d U = R at *
  have hR1 : R₁ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hσR : 1 ≤ σ * R := by
    rw [← div_le_iff₀' hσ]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hbR : 2 ≤ b * R := by
    rw [← div_le_iff₀' hb]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hRL : R ≤ L := by linarith only [hL100, hRp]
  obtain ⟨N, hNdef⟩ : ∃ N, N = (L : ℝ) ^ d.toNat := ⟨_, rfl⟩
  rw [← hNdef] at hN hdens' hE1 hE2 hg
  have hP : 0 < J * N := by positivity
  have hPN : J * N * (R ^ d.toNat * R ^ 2) = N := by
    calc J * N * (R ^ d.toNat * R ^ 2) = J * (R ^ d.toNat * R ^ 2) * N := by ring
      _ = N := by rw [hJR, one_mul]
  have hNR : ∀ x : ℝ, 0 < x → 1 / x ≤ σ → N / x ≤ σ * N := fun x _ hx' => by
    rw [div_eq_mul_one_div, mul_comm]; gcongr
  -- the given ensemble
  obtain ⟨hh1, hh2, hh, hhR⟩ := hole_count hc (by linarith only [hp.δ_c]) hN hRp hPN hdens'
  obtain ⟨hKΦ, hXΦ, hk0, hHt⟩ := ensemble_facts hL3 hJ hsupp hn (hg hh hh2) hE2
  obtain ⟨hHt1, hHt2⟩ := vac_count hk0 (Nat.cast_nonneg h) (by linarith only [hp.δ_one]) hk hhR
  rw [← hHt] at hHt1 hHt2
  -- cells and measurement
  obtain ⟨l, hl1, hlσ, hs1, hs2, hlR⟩ := Hscale R hR1
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hlR' : (l : ℝ) ≤ R := hlR.trans (mul_le_of_le_one_left hRp.le hσ1)
  have hl100 : 100 * l ≤ L := by
    have : (100 : ℝ) * l ≤ L := by linarith only [hL100, hlR']
    exact_mod_cast this
  have hlL : l ≤ L := by omega
  obtain ⟨n', Ψ, H', r, m1, m2, m3, m4, m5, m6, m7, m8⟩ :=
    Hmeas L l q n (stdSign _) Φ (fun ω => h + k ω) hl1 hl100 hp.q_one hsupp hn
  have hnΨ : ∑ ω, nsq (Ψ ω) = 1 := by
    have := m3 fun _ => 1
    simpa [hn] using this
  have hHΨ := m3 fun x => (x : ℝ)
  have hEΨ := m3 fun x => eTJ (torusGraph d.toNat L) J x
  obtain ⟨hKΦ2, hKΨ, hKK⟩ := final_kin hp hc hP.le hl1 hs1 hKΦ hHt2 (m4 θ hp.θ_pos)
  have hKΨ0 : 0 ≤ ∑ ω, kin (stdSign _) (torusGraph d.toNat L) (Ψ ω) :=
    Finset.sum_nonneg fun ω _ => kin_nonneg _ _
  -- exchange sums
  have hSΨ : ∑ ω, ∑ i, cellSinglets l i (Ψ ω) ≤
      ∑ ω, qf (exchangeMat (torusGraph d.toNat L)) (Ψ ω) :=
    Finset.sum_le_sum fun ω _ => (Hsum L l (Ψ ω) hL3 hl1 hlL).1
  have hSΦ : ∑ ω, qf (exchangeMat (torusGraph d.toNat L)) (Φ ω) ≤
      ∑ ω, ∑ i, cellSinglets l i (Ψ ω) + c₂ * N / l := by
    rw [m5]
    refine (Finset.sum_le_sum fun ω _ => (Hsum L l (Φ ω) hL3 hl1 hlL).2).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hn, mul_one, hNdef]
  have hNl := hNR l hl0 hlσ
  have hSΦ' : ∑ ω, qf (exchangeMat (torusGraph d.toNat L)) (Φ ω) ≤
      ∑ ω, ∑ i, cellSinglets l i (Ψ ω) + c₂ * σ * N := by
    refine hSΦ.trans ?_
    have : c₂ * (N / l) ≤ c₂ * (σ * N) := by gcongr
    rw [mul_div_assoc]; linarith only [this]
  -- excess energy after the measurement
  have hX := excess_transfer hJ.le hSΨ hSΦ' hKK
    (sum_qf_tj hL3 (stdSign _) J hsupp) ((sum_qf_tj hL3 (stdSign _) J m1).trans (by rw [hHΨ])) hE1
  rw [← hEΨ, ← Finset.sum_sub_distrib] at hX
  -- the three kinds of cells
  obtain ⟨ε, hε, hε2, hδ, hδ1, hδ2⟩ := threshold (D := d.toNat) hRp hp.ε_pos hp.ε_one K
  obtain ⟨q₂, hq₂, hm1, hm2⟩ := macro_side hl1 hlR'
  have hq4 : 4 * (l * q₂) ≤ L := by
    have : (4 : ℝ) * ((l * q₂ : ℕ) : ℝ) ≤ L := by linarith only [hm2, hL100, hRp]
    exact_mod_cast this
  have hA := Hsmall L l q₂ K n' J ε (stdSign _) Ψ H' hL3 hl1 hq₂ hq4 hp.K_one hJ.le hε m1 hnΨ
  rw [← hNdef] at hA
  have hA' := final_small hp hRp hN.le hc₆ hc₈ hc hJ hJR hm1 hm2 hε2 hX hKΨ hNl hA
  have hB' := final_leak hp hl1 hD1 hRp hN.le hPN hc hc₅ hc₈ hs2 hδ1 hKΦ2 hHt2
    (large_cells l hδ Ψ r m2) m7
  obtain ⟨hC1, hC2⟩ := final_mixed hp hRp hN.le hPN hc hc₄ hc₈ ha hs2 hδ1 hKΨ
    (Hmix L l n' _ (stdSign _) Ψ hL3 hl1 hlL hδ)
  have hE' : errR (cellVol l Ψ) (fun ω i => cellSinglets l i (Ψ ω)) r ≤ τ * N := by
    refine le_trans m6 ?_
    rw [← hNdef]
    exact mul_le_mul_of_nonneg_right hp.q_read hN.le
  have hcell : ∀ ω i, 0 ≤ cellSinglets l i (Ψ ω) ∧
      cellSinglets l i (Ψ ω) ≤ (exchangeDensity d.toNat + c₁ / l) * cellVol l Ψ ω i := fun ω i => by
    obtain ⟨g1, g2⟩ := Hcell L l i (Ψ ω) hL3 hl1 hlL
    refine ⟨g1, g2.trans (le_of_eq ?_)⟩
    unfold cellVol
    ring
  have he : c₁ / l ≤ τ := by
    refine le_trans ?_ hp.σ_cell
    rw [div_eq_mul_one_div]; gcongr
  have hall : dsum (fun ω i => exchangeDensity d.toNat * cellVol l Ψ ω i - cellSinglets l i (Ψ ω)) ≤
      (c₈ * c + 2 * τ) * N := by
    have hLσ : 1 / (L : ℝ) ≤ σ := by
      rw [div_le_iff₀ hLpos]
      exact hσR.trans (by gcongr)
    have hmax := Hmax L hL3
    rw [← hNdef] at hmax
    rw [dsum_deficit l _ Ψ hnΨ, ← hNdef]
    exact final_all hp hN.le hc₂ hc₃ hNl (hNR L hLpos hLσ) hXΦ hmax hSΦ
  have hvac : ∑ ω, ∑ x, vacProb x (Ψ ω) ≤ η * N := by
    simp_rw [fun ω => sum_vacProb _ (m1 ω)]
    exact hHΨ.trans_le (final_vac hp hc hN.le hσR hRp hD1 hPN hP.le hHt2)
  have hlarge : 2 * ((b / 2) ^ d.toNat / (8 * c₇)) * c * N ≤
      ∑ ω, ((Finset.univ.filter fun x : Site d.toNat L =>
        ε * Real.exp (-K) * Real.sqrt (nsq (Ψ ω)) < vacAmp (Ψ ω) x).card : ℝ) * nsq (Ψ ω) := by
    obtain ⟨m, f1, f2, f3, f4⟩ := box_side hb1 hRp hbR hRL
    refine volume_bound hRp hN.le hP.le hPN hb hb1 hbg hc₇ hc hc₈ (m := m) f3 f4
      (Finset.sum_nonneg fun ω _ => mul_nonneg (Nat.cast_nonneg _) (nsq_nonneg _)) hδ2 hp.ε_vol
      (H := ∑ ω, (H' ω : ℝ) * nsq (Ψ ω)) ?_ hKΨ0 hKΨ ?_
    · rw [hHΨ]
      exact hh1.trans (by gcongr)
    · have := Hvol L m n' _ (stdSign _) Ψ H' hL3 f1 f2 hδ.le m1 hnΨ
      rwa [← hNdef] at this
  subst hNdef
  obtain ⟨low, p, hsplit, hp1, hp2⟩ := isPhaseSplit_of l ha Ψ r m2 hnΨ hp.τ_pos.le hp.τ_η
    (by positivity) he hvac hcell hA' hB' hC1 hC2 hE' hall hlarge
  have hση : σ ≤ η := by linarith only [hp.σ_η]
  refine ⟨l, n', Ψ, low, p, ?_, ?_, ?_, ?_, hsplit, fun x W σ' τ' hW hWc => ?_⟩
  · rw [div_le_iff₀ hη]
    rw [div_le_iff₀ hl0] at hlσ
    refine hlσ.trans ?_
    rw [mul_comm]; gcongr
  · exact hlR.trans (by gcongr)
  · linarith only [hp.τ_cl, hp2]
  · have h1 : exchangeDensity d.toNat / 2 * p ≤ 2 * (c₈ * c) := by linarith only [hp.τ_c, hp1]
    calc p = 2 / exchangeDensity d.toNat * (exchangeDensity d.toNat / 2 * p) := by field_simp
      _ ≤ 2 / exchangeDensity d.toNat * (2 * (c₈ * c)) := by gcongr
      _ = 4 * c₈ / exchangeDensity d.toNat * c := by ring
  · exact (m8 x W σ' τ' hW).trans (final_window hp hη hc₅ hl1 hD1 hlσ hWc)

end HubbardCoexistence.Phys
