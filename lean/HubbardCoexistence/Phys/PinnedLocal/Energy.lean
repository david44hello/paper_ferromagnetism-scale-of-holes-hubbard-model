-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PinnedLocal.Expect
public import HubbardCoexistence.Phys.PinnedLocal.Upper
import HubbardCoexistence.Phys.Scales
import Mathlib

/-! # A pinned ground vector has its vacancy in the ball and almost the optimal energy -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Pinned

open scoped BigOperators InnerProductSpace
open HubbardCoexistence.Proofs

section Ground

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma mem_sector_iff (h1 : 1 ≤ Fintype.card V) (ψ : Fock (V × Fin 2)) :
    ψ ∈ projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - 1) ↔
      ∀ S, (∀ η : TJConf V, (holes η).card = 1 → emb η ≠ S) → ψ S = 0 := by
  rw [Submodule.mem_inf]
  constructor
  · rintro ⟨h1, h2⟩ S hS
    by_cases hd : NoDouble S
    · obtain ⟨η, rfl⟩ := exists_emb_of_noDouble hd
      refine h2 _ fun hc => hS η ?_ rfl
      have := card_emb η
      omega
    · exact h1 S hd
  · intro h0
    constructor
    · intro S hd
      refine h0 S ?_
      rintro η _ rfl
      exact hd (noDouble_emb η)
    · intro S hc
      refine h0 S ?_
      rintro η hη rfl
      have := card_emb η
      omega

lemma suppOn_gst (h1 : 1 ≤ Fintype.card V) (g : TJConf V → ℝ) {ψ : Fock (V × Fin 2)}
    (hψ : ψ ∈ projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - 1)) :
    SuppOn (fun η => (holes η).card = 1) (gst g ψ) := fun η hη => by
  have : ψ (emb η) = 0 := (mem_sector_iff h1 ψ).mp hψ _ fun η' h' he => hη (emb_injective he ▸ h')
  simp [gst, this]

/-- A vacancy confined to `D` is a trial state for the pinned Hamiltonian. -/
lemma groundEnergy_pinned_le (G : SimpleGraph V) [DecidableRel G.Adj] (hb : Bipartite G) (J c : ℝ)
    (D : Finset V) (h1 : 1 ≤ Fintype.card V)
    (hne : ∃ η : TJConf V, (holes η).card = 1 ∧ ∀ x ∈ holes η, x ∈ D) :
    groundEnergy (tJOp G J + (c : ℂ) • deficitOp D)
        (projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - 1)) ≤
      bot (tjMat (stdSign V) G J) (fun η => (holes η).card = 1 ∧ ∀ x ∈ holes η, x ∈ D) + c := by
  obtain ⟨g, hg⟩ := exists_fullGauge G hb
  let cnt : TJConf V → ℝ := fun η => ∑ x ∈ D, if η x = none then 1 else 0
  let M : TJConf V → TJConf V → ℝ := fun η' η =>
    tjMat (stdSign V) G J η' η + if η' = η then c * cnt η else 0
  have hM : groundEnergy (tJOp G J + (c : ℂ) • deficitOp D)
      (projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - 1)) =
        bot M fun η => (holes η).card = 1 := by
    refine groundEnergy_eq_bot emb emb_injective g hg.sq_one (mem_sector_iff h1) ?_
    intro ψ hψ η' _
    rw [LinearMap.add_apply, PiLp.add_apply, tJOp_apply hg.toIsVacancyGauge J (Submodule.mem_inf.mp hψ).1]
    have hd : ((c : ℂ) • deficitOp D : Module.End ℂ (Fock (V × Fin 2))) ψ (emb η') =
        ((c * cnt η' : ℝ) : ℂ) * ψ (emb η') := by
      rw [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]
      unfold deficitOp
      rw [end_sum_apply]
      simp_rw [deficit_apply_emb]
      rw [← Finset.sum_mul]
      simp only [cnt]
      push_cast
      ring
    have hs : ∑ η, ((g η' * g η * M η' η : ℝ) : ℂ) * ψ (emb η) =
        ∑ η, ((g η' * g η * tjMat (stdSign V) G J η' η : ℝ) : ℂ) * ψ (emb η) +
          ∑ η, if η' = η then ((c * cnt η' : ℝ) : ℂ) * ψ (emb η') else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun η _ => ?_
      by_cases he : η' = η
      · subst he
        simp only [M, ite_true]
        rw [mul_add, hg.sq_one, one_mul, one_mul, Complex.ofReal_add, add_mul]
      · simp [M, he]
    rw [hs, hd, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  rw [hM]
  obtain ⟨χ, k1, k2, k3⟩ := exists_minimizer (tjMat (stdSign V) G J) hne
  have hχ : SuppOn (fun η => (holes η).card = 1) χ := fun η hη => k1 η fun h => hη h.1
  have h4 := bot_mul_nsq_le_real M _ hχ
  rw [k2, mul_one] at h4
  refine h4.trans (le_of_eq ?_)
  have e1 : qf M χ = qf (tjMat (stdSign V) G J) χ +
      qf (fun η' η => if η' = η then c * cnt η else 0) χ := qf_add_mat _ _ χ
  have e2 : qf (fun η' η => if η' = η then c * cnt η else 0) χ = ∑ η, c * cnt η * ‖χ η‖ ^ 2 := by
    rw [← qf_diag (fun η => c * cnt η) χ]
  rw [e1, k3, e2]
  congr 1
  calc ∑ η, c * cnt η * ‖χ η‖ ^ 2 = ∑ η, c * ‖χ η‖ ^ 2 := by
        refine Finset.sum_congr rfl fun η _ => ?_
        by_cases h : (holes η).card = 1 ∧ ∀ x ∈ holes η, x ∈ D
        · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h.1
          have hxD : x ∈ D := h.2 x (by rw [hx]; exact Finset.mem_singleton_self x)
          have hy : ∀ y, η y = none ↔ y = x := fun y => by
            rw [← mem_holes, hx, Finset.mem_singleton]
          have : cnt η = 1 := by
            simp only [cnt, hy]
            rw [Finset.sum_ite_eq', ite_eq_left hxD]
          rw [this, mul_one]
        · rw [k1 η h]; simp
    _ = c := by rw [← Finset.mul_sum]; change c * nsq χ = c; rw [k2, mul_one]

end Ground

/-- What the energy of a pinned ground vector says about its gauged amplitudes. -/
theorem pinned_data (d : Dim) (hFK : FaberKrahn d.toNat) (r : ℝ) (hr : 0 < r)
    (hopt : dropletEnergy d.toNat r = oneHoleConst d.toNat) (lam ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ M₀ : ℝ, 1 ≤ R₀ ∧ 0 < M₀ ∧
      ∀ (L : ℕ) [NeZero L] (U : ℝ) (ψ : Fock (Site d.toNat L × Fin 2)),
        IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ L →
        IsPinnedGround d L U .tJ r lam ψ →
        ψ ∈ projectedSpace (Site d.toNat L) ∧
        ∃ g, IsFullGauge (torusGraph d.toNat L) g ∧
          SuppOn (fun η => (holes η).card = 1) (gst g ψ) ∧ nsq (gst g ψ) = 1 ∧
          oneHoleConst d.toNat - ε ≤ polaronR d U ^ 2 * (eTJ (torusGraph d.toNat L) (4 / U) 1 -
            eTJ (torusGraph d.toNat L) (4 / U) 0 + 2 * d.toNat) ∧
          polaronR d U ^ 2 * (qf (tjMat (stdSign _) (torusGraph d.toNat L) (4 / U)) (gst g ψ) -
            eTJ (torusGraph d.toNat L) (4 / U) 0 + 2 * d.toNat) +
              lam * (1 - ∑ x ∈ pinRegion d L U r, vacProb x (gst g ψ)) ≤ oneHoleConst d.toNat + ε := by
  obtain ⟨R₁, M₁, hR₁, hM₁, hlow⟩ := one_hole_lower d hFK ε hε
  obtain ⟨R₂, M₂, hR₂, hM₂, hup⟩ := confined_upper d r ε hr hε
  refine ⟨max R₁ R₂, max M₁ M₂, hR₁.trans (le_max_left _ _), lt_max_of_lt_left hM₁, ?_⟩
  intro L _ U ψ hL hU hR hLR hψ
  have hRpos : 0 < polaronR d U := by linarith [(le_max_left R₁ R₂).trans hR]
  have h1 := hlow L U hL hU ((le_max_left _ _).trans hR)
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hRpos.le).trans hLR)
  obtain ⟨hne, h2⟩ := hup L U hL hU ((le_max_right _ _).trans hR)
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hRpos.le).trans hLR)
  have hsites := two_le_sites d hL
  rw [torusY_eq d L hL U 1 (by omega)] at h1
  rw [hopt] at h2
  set R := polaronR d U with hRdef
  set G := torusGraph d.toNat L with hG
  have hb : Bipartite G := torus_bipartite _ _ hL.2
  have hcard : Fintype.card (Site d.toNat L) = torusSites d L := card_site _ _
  have hc1 : 1 ≤ Fintype.card (Site d.toNat L) := by rw [hcard]; omega
  obtain ⟨hmem, hnorm, hE⟩ := hψ
  rw [← hcard] at hmem hE
  obtain ⟨g, hg⟩ := exists_fullGauge G hb
  have hproj : ψ ∈ projectedSpace (Site d.toNat L) := (Submodule.mem_inf.mp hmem).1
  have hn : nsq (gst g ψ) = 1 := by rw [nsq_gst hg.sq_one hproj, hnorm, one_pow]
  refine ⟨hproj, g, hg, suppOn_gst hc1 g hmem, hn, ?_, ?_⟩
  · simp only [Nat.cast_one, mul_one] at h1
    exact h1
  · have hup2 := groundEnergy_pinned_le G hb (4 / U) (-(lam / R ^ 2)) (pinRegion d L U r) hc1 hne
    have hE' : qf (tjMat (stdSign _) G (4 / U)) (gst g ψ) -
        lam / R ^ 2 * ∑ x ∈ pinRegion d L U r, vacProb x (gst g ψ) =
        groundEnergy (tJOp G (4 / U) + ((-(lam / R ^ 2) : ℝ) : ℂ) • deficitOp (pinRegion d L U r))
          (projectedSpace _ ⊓ electronSector _ (Fintype.card (Site d.toNat L) - 1)) := by
      rw [← expect_tJ hg.toIsVacancyGauge hproj, ← expect_deficit hg.sq_one hproj]
      refine Eq.trans ?_ hE
      unfold pinOp exchangeJ
      rw [expect_add, expect_smul]
      ring
    rw [← hE'] at hup2
    set E := qf (tjMat (stdSign _) G (4 / U)) (gst g ψ)
    set Q := ∑ x ∈ pinRegion d L U r, vacProb x (gst g ψ)
    set F := eTJ G (4 / U) 0
    set B := bot (tjMat (stdSign _) G (4 / U)) (fun η => (holes η).card = 1 ∧
      ∀ x ∈ holes η, x ∈ pinRegion d L U r)
    have h3 : R ^ 2 * (B - F + 2 * d.toNat) ≤ oneHoleConst d.toNat + ε := h2
    have hR2 : 0 < R ^ 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_left hup2 hR2.le
    have e1 : R ^ 2 * (E - lam / R ^ 2 * Q) = R ^ 2 * E - lam * Q := by field_simp
    have e2 : R ^ 2 * (B + -(lam / R ^ 2)) = R ^ 2 * B - lam := by field_simp; ring
    rw [e1, e2] at h4
    linarith

end HubbardCoexistence.Phys.Pinned
