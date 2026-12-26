-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PinnedLocal
public import HubbardCoexistence.Phys.PinnedHubbard.Cube
import Mathlib

/-! # Pinned Hubbard ground vectors (Sections 7.1 and 7.2)

The proof is split into the files of the folder `PinnedHubbard`.
1. `Hops`, `Energy`: a weighted Schur test for hops, the bound `O(n / U^2)` for two or more defects near the
   pinned region, and the localization error.
2. `Cutoff`, `Split`, `Local`, `State`: the cutoff of the net deficit, the energy inside and outside the cube,
   the rotation inside the cube, and the resulting one-vacancy ensemble.
3. `Observables`, `Spin`, `Singlet`, `Assemble`: vacancies, net deficits and the total spin.
4. `Trial`, `Geometry`, `Numbers`, `Scale`, `Cube`: the trial state, the cube in the torus and the errors in `R`.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open Pin in
/-- From the ensemble with the exterior as register to the statement for a Euclidean register. -/
theorem hasDroplet_of_data (d : Dim) (L : ℕ) [NeZero L] {U r δ : ℝ} {k : ℕ} (hL : 2 * k + 1 + 2 ≤ L)
    (hρ : 0 < polaronR d U * r) (hk : polaronR d U * r ≤ k) (hU : 0 < U)
    {ψ : Fock (Site d.toNat L × Fin 2)} {Y er ε τ q : ℝ}
    {u : TJConf (Cube d.toNat k) → EuclideanSpace ℝ (Reg (Outer d.toNat L k))}
    (h : DropletData (cubeSplit hL) (regionGraph (ctrCube d.toNat k))
      (ballIn d.toNat k (polaronR d U * r)) U Y er ε τ q ψ u)
    (hout : ε + q + 3 * τ ≤ δ)
    (hen : polaronR d U ^ 2 * (Y + 4 * er - eTJ (regionGraph (ctrCube d.toNat k)) (4 / U) 0 +
      2 * d.toNat) ≤ oneHoleConst d.toNat + δ)
    (hobs : q + 3 * τ ≤ δ)
    (hspin : 24 * τ + 1 / ((ballIn d.toNat k (polaronR d U * r)).card : ℝ) ≤ δ) :
    HasDroplet d L U r δ k ψ := by
  classical
  let f := Fintype.equivFin (Reg (Outer d.toNat L k))
  let I : EuclideanSpace ℝ (Reg (Outer d.toNat L k)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin _) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f
  have hprob : ∀ x : Cube d.toNat k, cubeProb (fun η => I (u η)) x.1 = vacProb x u := fun x => by
    unfold cubeProb
    rw [dite_eq_left x.2]
    exact vacProb_isom I x u
  have hJ := exchangeJ_eq_inv_pow d hU
  refine ⟨_, fun η => I (u η), stdSign _, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro η hη
    simp only
    rw [h.supp η hη, map_zero]
  · rw [nsq_isom, h.norm]
  · refine le_trans (le_of_eq ?_) (h.outside.trans hout)
    symm
    refine Finset.sum_bij (fun x _ => x.1) ?_ (fun x _ y _ hxy => Subtype.ext hxy) ?_ ?_
    · intro x hx
      rw [Finset.mem_sdiff]
      refine ⟨x.2, fun hb => ?_⟩
      exact Finset.mem_compl.mp hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    · intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
      exact ⟨⟨x, h1⟩, Finset.mem_compl.mpr fun hb => h2 (Finset.mem_filter.mp hb).2, rfl⟩
    · intro x _; exact (hprob x).symm
  · rw [qf_isom, ← hJ]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hen
    linarith [h.energy]
  · refine le_trans (le_of_eq ?_) (h.vac.trans hobs)
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun x _ => by rw [hprob]; rfl
  · refine le_trans (le_of_eq ?_) (h.net.trans hobs)
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun x _ => by rw [hprob]; rfl
  · have h1 : pinRegion d L U r = (ballIn d.toNat k (polaronR d U * r)).map (inlEmb (cubeSplit hL)) :=
      (map_ballIn hL hρ hk).symm
    have h2 : (pinRegion d L U r).card = (ballIn d.toNat k (polaronR d U * r)).card := by
      rw [h1, Finset.card_map]
    have h3 : pairSinglets (polaronR d U * r) (fun η => I (u η)) =
        ∑ x ∈ ballIn d.toNat k (polaronR d U * r), ∑ y ∈ ballIn d.toNat k (polaronR d U * r),
          if x = y then 0 else singletIn x y (fun _ => True) u := by
      unfold pairSinglets ballIn
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_filter]
      by_cases hx : x.1 ∈ latticeBall d.toNat (polaronR d U * r)
      · rw [ite_eq_left hx]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y.1 ∈ latticeBall d.toNat (polaronR d U * r)
        · by_cases hxy : x = y
          · simp [hxy]
          · rw [ite_eq_left ⟨hxy, hx, hy⟩, ite_eq_left hy, ite_eq_right hxy]
            exact singletIn_isom I x y u
        · rw [ite_eq_right fun h => hy h.2.2, ite_eq_right hy]
      · rw [ite_eq_right hx]
        exact Finset.sum_eq_zero fun y _ => ite_eq_right fun h => hx h.2.1
    rw [h2, h3, ← card_ballIn hρ hk, h1]
    exact h.spin.trans hspin

open Pin in
set_option maxHeartbeats 800000 in
/-- Hubbard model. -/
theorem pinned_local_hubbard (d : Dim) (hFK : FaberKrahn d.toNat) (r : ℝ) (hr : 0 < r)
    (hopt : dropletEnergy d.toNat r = oneHoleConst d.toNat) (lam : ℝ) (hlam : 0 < lam) (M : ℕ)
    (hM : r + 3 ≤ M) (δ : ℝ) (hδ : 0 < δ) :
    ∃ R₀ M₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧
      ∀ (L : ℕ) [NeZero L] (U : ℝ) (ψ : Fock (Site d.toNat L × Fin 2)) (k : ℕ),
        IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ L →
        (r + 2) * polaronR d U ≤ k → (k : ℝ) ≤ M * polaronR d U →
        IsPinnedGround d L U .hubbard r lam ψ → HasDroplet d L U r δ k ψ := by
  have hM3 : (3 : ℝ) ≤ M := by linarith
  -- constants
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℕ, Δ = 2 * d.toNat := ⟨_, rfl⟩
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (3 * (M : ℝ)) ^ d.toNat / 4 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = 4 * d.toNat * A := ⟨_, rfl⟩
  have hA'0 : 0 ≤ A' := by rw [hA']; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2048 * ((Δ : ℝ) + 1) ^ 2 * A := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hC0 : 0 ≤ Rot.rotC Δ := by unfold Rot.rotC; positivity
  obtain ⟨τ, hτ, hτ1, hτδ⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ ≤ δ / 48 :=
    ⟨min 1 (δ / 48), lt_min one_pos (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ τ ^ 2 / 24 ∧ ε ≤ δ / (400 * ((Δ : ℝ) + 1)) ∧
      ε ≤ δ / 4 :=
    ⟨min (τ ^ 2 / 24) (min (δ / (400 * ((Δ : ℝ) + 1))) (δ / 4)),
      lt_min (by positivity) (lt_min (by positivity) (by positivity)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ε₂, hε₂, hε₂1, hε₂2⟩ : ∃ ε₂ : ℝ, 0 < ε₂ ∧ ε₂ ≤ ε * lam / 2 ∧ ε₂ ≤ δ / 4 :=
    ⟨min (ε * lam / 2) (δ / 4), lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ₁, hδ₁def⟩ : ∃ δ₁ : ℝ, δ₁ = δ / (128 * (A' + 1)) := ⟨_, rfl⟩
  have hδ₁ : 0 < δ₁ := by rw [hδ₁def]; positivity
  obtain ⟨R₁, M₁, hR₁, hM₁, hone⟩ := one_hole_asymptotic d hFK ε₂ hε₂
  obtain ⟨R₂, hR₂, hup⟩ := pinned_upper d r ε₂ hr hε₂
  obtain ⟨U₃, C₃, hU₃, hC₃, hsplit⟩ := cube_split d
  obtain ⟨C₄, hC₄, hfill⟩ := tj_fill Δ
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 12 * Δ * (A + 2 * Q) + lam * Q + 2 * Δ * Q / δ₁ + Rot.rotC Δ * (1 + A) :=
    ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨R₃, hR₃, hlarge⟩ := large_U_of_large_R d (max U₃ (64 * ((Δ : ℝ) + 1) +
    1024 * ((Δ : ℝ) + 1) ^ 2 * A + 4 * (2 * Rot.rotC Δ + 3 * Δ) + 4 * (C₄ + 1) + 4))
  have p1 : 0 ≤ 32 * B / δ := by positivity
  have p2 : 0 ≤ 24 * (3 * Q + (4 * Δ * A) ^ 2) / τ ^ 2 := by positivity
  have p3 : 0 ≤ 8 * Q / δ := by positivity
  have p4 : 0 ≤ 2 * R₂ / δ := by positivity
  have p5 : 0 ≤ 8 * C₃ * A / δ := by positivity
  have p6 : 0 ≤ 2 * C₃ * A := by positivity
  have p7 : 0 ≤ 2 * |oneHoleConst d.toNat + ε₂| := by positivity
  have z1 : 0 ≤ 1024 * ((Δ : ℝ) + 1) ^ 2 * A := by positivity
  refine ⟨max (max R₁ R₂) (max R₃ (2 + lam + 32 * B / δ + 24 * (3 * Q + (4 * Δ * A) ^ 2) / τ ^ 2 +
      8 * Q / δ + 2 * R₂ / δ + 2 * δ₁ + 8 * C₃ * A / δ + 2 * C₃ * A +
      2 * |oneHoleConst d.toNat + ε₂|)), max M₁ (2 * M + 3),
    lt_of_lt_of_le hR₁ ((le_max_left _ _).trans (le_max_left _ _)),
    lt_of_lt_of_le hM₁ (le_max_left _ _), ?_⟩
  intro L _ U ψ k hL hU hR hLR hk1 hk2 hψ
  have hRR1 : R₁ ≤ polaronR d U := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hRR2 : R₂ ≤ polaronR d U := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hRR3 : R₃ ≤ polaronR d U := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hRR4 := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hUl := hlarge U hU hRR3
  have r0 : 2 ≤ polaronR d U := by linarith
  have r1 : lam ≤ polaronR d U := by linarith
  have r2 : 32 * B / δ ≤ polaronR d U := by linarith
  have r3 : 24 * (3 * Q + (4 * Δ * A) ^ 2) / τ ^ 2 ≤ polaronR d U := by linarith
  have r4 : 8 * Q / δ ≤ polaronR d U := by linarith
  have r5 : 2 * R₂ / δ ≤ polaronR d U := by linarith
  have r6 : 2 * δ₁ ≤ polaronR d U := by linarith
  have r7 : 8 * C₃ * A / δ ≤ polaronR d U := by linarith
  have r8 : 2 * C₃ * A ≤ polaronR d U := by linarith
  have r9 : 2 * |oneHoleConst d.toNat + ε₂| ≤ polaronR d U := by linarith
  have u0 := (le_max_right _ _).trans hUl
  have uU₃ : U₃ ≤ U := (le_max_left _ _).trans hUl
  have u1 : 64 * ((Δ : ℝ) + 1) ≤ U := by linarith
  have u2 : 1024 * ((Δ : ℝ) + 1) ^ 2 * A ≤ U := by linarith
  have u3 : 4 * (2 * Rot.rotC Δ + 3 * Δ) ≤ U := by linarith
  have u4 : 4 * (C₄ + 1) ≤ U := by linarith
  have u5 : 4 ≤ U := by linarith
  clear p1 p2 p3 p4 p5 p6 p7 z1 hR hRR4 hUl u0 hlarge hB0 hQ0
  have hUeq := U_eq d hU
  obtain ⟨hψs, hψ1, hψE⟩ := hψ
  have hupE := hup L U (lam / polaronR d U ^ 2) k hL hU hRR2
  have honeE := (abs_lt.mp (hone L U hL hU hRR1
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hLR)).1).1
  have hLR' : (2 * (M : ℝ) + 3) * polaronR d U ≤ L :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hLR
  have hnA := cube_volume d hU (by linarith) (by linarith : (1 : ℝ) ≤ M) hk2
  rw [← hA] at hnA
  have hmass := pinned_mass d (D := pinRegion d L U r) (ε₂ := ε₂) (C₁ := oneHoleConst d.toNat)
    (by linarith : 0 < polaronR d U) hlam hψs hψ1 (by linarith)
  clear hone hup hLR
  set R := polaronR d U with hRdef
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hRsq : R ≤ R ^ 2 := le_self_pow₀ hR1 (by norm_num)
  have hR2pos : 0 < R ^ 2 := pow_pos hR0 2
  have hR3U : R ^ 3 ≤ U := by
    have h1 : R ^ 3 ≤ R ^ (d.toNat + 2) :=
      pow_le_pow_right₀ hR1 (by have := dim_two_le d; omega)
    have h0 : 0 ≤ R ^ (d.toNat + 2) := (pow_pos hR0 _).le
    linarith
  have hRU : R ≤ U := (le_self_pow₀ hR1 (by norm_num)).trans hR3U
  have hrR : (r + 2) * R = R * r + 2 * R := by ring
  have hRr : 0 < R * r := mul_pos hR0 hr
  have hRrk : R * r ≤ k := by linarith
  have hLsize : 2 * k + 1 + 2 ≤ L := by
    have h2 : (2 * k + 1 + 2 : ℝ) ≤ L := by
      have : (2 * (M : ℝ) + 3) * R = 2 * (M * R) + 3 * R := by ring
      linarith
    exact_mod_cast h2
  obtain ⟨-, hupE, hballcard⟩ := hupE hLsize hRrk
  have hcs := cube_boundary (d := d.toNat) hLsize hR0 (by linarith) hnA
  rw [← hA'] at hcs
  have hE₀split := hsplit L U k hL uU₃ hLsize
  have hcardC : 1 ≤ Fintype.card (Cube d.toNat k) := by
    rw [card_cube]; exact Nat.one_le_pow _ _ (by omega)
  have hn0 : (0 : ℝ) ≤ Fintype.card (Cube d.toNat k) := Nat.cast_nonneg _
  obtain ⟨-, hqQ⟩ := q_bounds (D₀ := (Δ : ℝ) + 1) hA0 hR1 hRU hnA
  rw [← hQ] at hqQ
  -- graphs
  have hdeg : DegLe (torusGraph d.toNat L) Δ := by rw [hΔ]; exact torus_degLe d.toNat L
  have hbip := torus_bipartite d.toNat L hL.2
  have h₁ := cubeSplit_adj_inl (d := d.toNat) hLsize
  have h₂ := cubeSplit_adj_inr (d := d.toNat) hLsize
  have hdeg₁ : DegLe (regionGraph (ctrCube d.toNat k)) Δ := induced_degLe _ h₁ hdeg
  have hbip₁ : Bipartite (regionGraph (ctrCube d.toNat k)) := induced_bipartite _ h₁ hbip
  have hDmap : (ballIn d.toNat k (R * r)).map (inlEmb (cubeSplit hLsize)) = pinRegion d L U r :=
    map_ballIn hLsize hRr hRrk
  have hR₂pos : 0 < R₂ := by linarith
  have hDR : 1 / R₂ * R ≤ (ballIn d.toNat k (R * r)).card := by
    rw [card_ballIn hRr hRrk]; exact hballcard
  have hDpos : (0 : ℝ) < (ballIn d.toNat k (R * r)).card := lt_of_lt_of_le (by positivity) hDR
  have hD1 : 1 ≤ (ballIn d.toNat k (R * r)).card := by exact_mod_cast hDpos
  have hl0 : 0 ≤ lam / R ^ 2 := by positivity
  have hl1 : lam / R ^ 2 ≤ 1 := by rw [div_le_one hR2pos]; linarith
  have hψE' : expect (hubbardOp (torusGraph d.toNat L) U +
      ((-(lam / R ^ 2) : ℝ) : ℂ) • deficitOp (pinRegion d L U r)) ψ =
      groundEnergy (hubbardOp (torusGraph d.toNat L) U +
        ((-(lam / R ^ 2) : ℝ) : ℂ) • deficitOp (pinRegion d L U r))
        (electronSector (Site d.toNat L × Fin 2) (torusSites d L - 1)) := hψE
  rw [hopt, ← hψE'] at hupE
  have hQ1 : 1 - ε ≤ expect (deficitOp (pinRegion d L U r)) ψ := by
    refine le_trans ?_ (hmass hupE)
    have : 2 * ε₂ / lam ≤ ε := by rw [div_le_iff₀ hlam]; linarith
    linarith
  -- the target energy
  have hF₀ := eTJ_zero_nonpos (regionGraph (ctrCube d.toNat k)) (4 / U)
  obtain ⟨y1, y2, hY1⟩ := target_le_one (dn := 2 * (d.toNat : ℝ)) hA0 hC₃ hR1 hRU hn0 hnA hF₀
    (by positivity) r8 r9
  have hEY : expect (hubbardOp (torusGraph d.toNat L) U +
      ((-(lam / R ^ 2) : ℝ) : ℂ) • deficitOp (pinRegion d L U r)) ψ ≤
      eFree (subGraph (torusGraph d.toNat L) fun a => ¬BallTrial.InRegion L (ctrCube d.toNat k) a) U +
        U / 2 + (eTJ (regionGraph (ctrCube d.toNat k)) (4 / U) 0 +
          C₃ * Fintype.card (Cube d.toNat k) / U ^ 2 - 2 * d.toNat +
            (oneHoleConst d.toNat + ε₂) / R ^ 2) - lam / R ^ 2 := by
    have b1 := (le_div_iff₀ hR2pos).mpr ((mul_comm _ _).trans_le hupE)
    linarith
  have hYT : eTJ (regionGraph (ctrCube d.toNat k)) (4 / U) 0 +
      C₃ * Fintype.card (Cube d.toNat k) / U ^ 2 - 2 * d.toNat + (oneHoleConst d.toNat + ε₂) / R ^ 2 ≤
      eTJ (regionGraph (ctrCube d.toNat k)) (4 / U) 1 + U / 4 := by
    have b1 := hfill _ (regionGraph (ctrCube d.toNat k)) (4 / U) 0 hdeg₁ (by positivity)
      (by rw [div_le_one hU]; exact u5) (by simpa using hcardC)
    rw [zero_add] at b1
    have b2 : (0 : ℝ) ≤ 2 * d.toNat := by positivity
    linarith
  have hprofile := torus_profile (d := d.toNat) hLsize hr r0 hk1
    ((ballIn d.toNat k (R * r)).map (inlEmb (cubeSplit hLsize))) (fun z => by
      rw [map_ballIn hLsize hRr hRrk, Finset.mem_image])
  obtain ⟨g1, g2, g3, g4⟩ := coupling_conditions hR1 hR3U hn0 hnA hC0 u2 u3 hδ₁ r6
  have hτ2 := close_error hΔ0 hA0 hR1 hU hn0 hnA hqQ hε1 hτ r3
  obtain ⟨u, hu⟩ := exists_droplet (cubeSplit hLsize) hdeg hdeg₁ hbip₁ h₁ h₂ u1 g1 g2 hcardC hD1 hprofile
    hl0 hl1 (κ := δ₁ * R / U) (K := U / (4 * δ₁ * R)) (by positivity) g3 g4 hψ1 hψs
    (by rw [hDmap]; exact hψE') (by rw [hDmap]; exact hEY) hYT hY1 (by rw [hDmap]; exact hQ1) le_rfl
    hτ hτ1 hτ2
  -- the errors
  have herr := ensErr_bound (Δ := Δ) (ε := ε) hA0 hR1 hR3U hn0 hnA hcs hC0 hlam.le hδ₁
  rw [← hQ, ← hB] at herr
  have hen := energy_error (C₁ := oneHoleConst d.toNat) (dn := 2 * (d.toNat : ℝ))
    (F₀ := eTJ (regionGraph (ctrCube d.toNat k)) (4 / U) 0) hΔ0 hA'0 hA0 hC₃ hR1 hRU hnA hδ hε2 hε₂2
    hδ₁def r2 r7 rfl herr
  have hqδ : 2048 * ((Δ : ℝ) + 1) ^ 2 * Fintype.card (Cube d.toNat k) / U ^ 2 ≤ δ / 8 := by
    refine hqQ.trans ?_
    rw [div_le_iff₀ hR0]; rw [div_le_iff₀ hδ] at r4; linarith
  have hcardD : 1 / ((ballIn d.toNat k (R * r)).card : ℝ) ≤ δ / 2 := by
    have c1 := one_div_le_one_div_of_le (by positivity) hDR
    have c2 : 1 / (1 / R₂ * R) = R₂ / R := by field_simp
    have c3 : R₂ / R ≤ δ / 2 := by
      rw [div_le_iff₀ hR0]; rw [div_le_iff₀ hδ] at r5; linarith
    linarith
  exact hasDroplet_of_data d L hLsize hRr hRrk hU hu (by linarith) hen (by linarith) (by linarith)

end HubbardCoexistence.Phys
