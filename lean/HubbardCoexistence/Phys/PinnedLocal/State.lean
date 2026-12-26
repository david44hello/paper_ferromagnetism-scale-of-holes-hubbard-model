-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PinnedLocal.Register
public import HubbardCoexistence.Phys.PinnedLocal.Close
public import HubbardCoexistence.Phys.PinnedLocal.Torus
public import HubbardCoexistence.Phys.TorusBox
import Mathlib

/-! # The droplet ensemble on the cube -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Pinned

open scoped BigOperators InnerProductSpace
open BallTrial (InRegion regionEquiv regionEquiv_adj)

section Cube

variable {d L k : ℕ} [NeZero L]

/-- The torus as the cube and its exterior. -/
def cubeSplit (hL : 2 * k + 1 + 2 ≤ L) :
    {x // x ∈ ctrCube d k} ⊕ {a : Site d L // ¬InRegion L (ctrCube d k) a} ≃ Site d L :=
  (Equiv.sumCongr (regionEquiv (c := fun _ => -(k : ℤ)) hL Finset.Subset.rfl) (Equiv.refl _)).trans
    (Equiv.sumCompl (InRegion L (ctrCube d k)))

omit [NeZero L] in
lemma cubeSplit_inl (hL : 2 * k + 1 + 2 ≤ L) (x : {x // x ∈ ctrCube d k}) :
    cubeSplit (L := L) hL (Sum.inl x) = toTorus L x.1 := rfl

omit [NeZero L] in
lemma cubeSplit_inr (hL : 2 * k + 1 + 2 ≤ L) (a : {a : Site d L // ¬InRegion L (ctrCube d k) a}) :
    cubeSplit hL (Sum.inr a) = a.1 := rfl

lemma eTJ_region (hL : 2 * k + 1 + 2 ≤ L) (J : ℝ) (m : ℕ) :
    eTJ (regionGraph (ctrCube d k)) J m =
      eTJ (subGraph (torusGraph d L) (InRegion L (ctrCube d k))) J m :=
  TorusBox.eTJ_congr (regionEquiv (c := fun _ => -(k : ℤ)) hL Finset.Subset.rfl) _ _
    (fun x y => (regionEquiv_adj (c := fun _ => -(k : ℤ)) hL Finset.Subset.rfl x y).symm) J m

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma pairSinglets_eq (hL : 2 * k + 1 + 2 ≤ L) {ρ : ℝ} (hB : latticeBall d ρ ⊆ ctrCube d k)
    (χ : TJConf (Site d L) → H) :
    pairSinglets ρ (reg (cubeSplit hL) χ) = pairSum ((latticeBall d ρ).image (toTorus L)) χ := by
  have hinj := toTorus_injOn_cube (d := d) hL
  have hinjB := hinj.mono (Finset.coe_subset.mpr hB)
  let F : Site d L → Site d L → ℝ := fun a b => singletIn a b (fun _ => True) χ
  let f : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun x y =>
    if x ≠ y ∧ x ∈ latticeBall d ρ ∧ y ∈ latticeBall d ρ then F (toTorus L x) (toTorus L y) else 0
  have h1 : pairSinglets ρ (reg (cubeSplit hL) χ) = ∑ x ∈ ctrCube d k, ∑ y ∈ ctrCube d k, f x y := by
    unfold pairSinglets
    rw [← Finset.sum_coe_sort (ctrCube d k)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_coe_sort (ctrCube d k)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [singletIn_reg]
    refine if_congr ?_ rfl rfl
    rw [ne_eq, ne_eq, Subtype.ext_iff]
  rw [h1, pairSum_eq, Finset.sum_image hinjB, ← Finset.sum_subset hB]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_image hinjB, ← Finset.sum_subset hB]
    · refine Finset.sum_congr rfl fun y hy => if_congr ?_ rfl rfl
      exact ⟨fun h he => h.1 (hinjB hx hy he), fun h => ⟨fun he => h (by rw [he]), hx, hy⟩⟩
    · exact fun y _ hy => ite_eq_right fun h => hy h.2.2
  · exact fun x _ hx => Finset.sum_eq_zero fun y _ => ite_eq_right fun h => hx h.2.1

/-- Localize the vacancy of `φ` near the ball of radius `ρ`, normalize, and cut out the cube. The missing
probability `β` of the localized state is at most the probability `γ` of a vacancy outside the ball. -/
theorem cube_state (hL : 2 * k + 1 + 2 ≤ L) {J ρ w : ℝ} (hJ : 0 ≤ J) (hρ : 0 < ρ) (hw : 0 < w)
    (hk : ρ + w + 2 ≤ k) (φ : TJConf (Site d L) → ℂ)
    (hφ : SuppOn (fun η => (holes η).card = 1) φ) (hn : nsq φ = 1)
    (hhalf : 1 - ∑ x ∈ (latticeBall d ρ).image (toTorus L), vacProb x φ ≤ 1 / 2) :
    let D := (latticeBall d ρ).image (toTorus L)
    let γ := 1 - ∑ x ∈ D, vacProb x φ
    let G := torusGraph d L
    let S := ctrCube d k
    ∃ (n : ℕ) (u : TJConf {x // x ∈ S} → EuclideanSpace ℝ (Fin n)) (β : ℝ),
      SuppOn (fun η => (holes η).card = 1) u ∧ nsq u = 1 ∧ 0 ≤ β ∧ β ≤ γ ∧
      ∑ x ∈ S \ latticeBall d ρ, cubeProb u x ≤ γ ∧
      ∑ x ∈ S, |vacProb (toTorus L x) φ - cubeProb u x| ≤ 2 * γ ∧
      |pairSum D φ - pairSinglets ρ u| ≤ (D.card : ℝ) ^ 2 * (2 * γ) ∧
      (1 - β) * (qf (tjMat (stdSign _) (regionGraph S) J) u - eTJ (regionGraph S) J 0 -
          J * cutSize G (InRegion L S)) ≤
        qf (tjMat (stdSign _) G J) φ + d * (4 / w ^ 2) * γ - eTJ G J 1 * β - eTJ G J 0 * (1 - β) := by
  intro D γ G S
  have hBS : latticeBall d ρ ⊆ S := ball_subset_cube hρ.le (by linarith)
  let θ : Site d L → ℝ := fun a => ramp (ρ + 1) w (supN a)
  have hD0 : ∀ a, a ∈ D → θ a = 0 := fun a ha =>
    ramp_eq_zero hw ((supN_ball hρ ha).trans (by linarith))
  have hD1 : ∀ a b, G.Adj a b → a ∈ D → θ b = 0 := fun a b hab ha => by
    refine ramp_eq_zero hw ?_
    have h1 := supN_ball hρ ha
    have h2 := (abs_le.mp (supN_step_abs hab)).1
    linarith
  have hloc := localize_one (stdSign _) G (torus_degLe d L) J θ (fun a => a ∈ D)
    (ε := 4 / w ^ 2) (by positivity) (fun a b hab => ramp_step hw (supN_step_abs hab)) hD0 hD1 φ hφ
  rw [sum_out D φ hφ, hn] at hloc
  set φc : TJConf (Site d L) → ℂ := fun η => Real.cos (ang θ η) • φ η with hφc
  set φs : TJConf (Site d L) → ℂ := fun η => Real.sin (ang θ η) • φ η with hφs
  set β := nsq φs with hβ
  have hβ0 : 0 ≤ β := nsq_nonneg _
  have hcs : nsq φc = 1 - β := by
    have := nsq_cos_sin (ang θ) φ
    rw [hn] at this
    linarith
  have hβγ : β ≤ γ := by
    have : γ = ∑ η, if ∀ x ∈ holes η, x ∉ D then ‖φ η‖ ^ 2 else 0 := by
      rw [sum_out D φ hφ, hn]
    rw [this]
    refine Finset.sum_le_sum fun η _ => ?_
    change ‖Real.sin (ang θ η) • φ η‖ ^ 2 ≤ _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    split_ifs with h
    · nlinarith [Real.sin_sq_le_one (ang θ η), sq_nonneg ‖φ η‖]
    · by_cases h1 : (holes η).card = 1
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
        simp only [hx, Finset.mem_singleton, forall_eq, not_not] at h
        rw [ang_of_holes hx, hD0 x h]; simp
      · simp [hφ η h1]
  have hγ : γ ≤ 1 / 2 := hhalf
  have hpos : 0 < 1 - β := by linarith
  set c := (Real.sqrt (1 - β))⁻¹ with hc
  have hcc : c ^ 2 * (1 - β) = 1 := by
    rw [hc, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  let f : TJConf (Site d L) → ℝ := fun η => c * Real.cos (ang θ η)
  let χ : TJConf (Site d L) → ℂ := fun η => f η • φ η
  have hχc : χ = fun η => c • φc η := by
    funext η
    change (c * Real.cos (ang θ η)) • φ η = c • Real.cos (ang θ η) • φ η
    rw [mul_smul]
  have hχn : nsq χ = 1 := by rw [hχc, nsq_smul, hcs, hcc]
  let I : Site d L → Prop := fun a => (supN a : ℝ) < ρ + 1 + w
  have hχs : SuppOn (fun η => (holes η).card = 1 ∧ ∀ x ∈ holes η, I x) χ := by
    intro η hη
    change (c * Real.cos (ang θ η)) • φ η = 0
    by_cases h1 : (holes η).card = 1
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      have hI : ¬I x := fun h => hη ⟨h1, by simpa [hx] using h⟩
      rw [ang_of_holes hx, show θ x = Real.pi / 2 from ramp_eq_top hw (not_lt.mp hI),
        Real.cos_pi_div_two, mul_zero, zero_smul]
    · rw [hφ η h1, smul_zero]
  have hχ1 : SuppOn (fun η => (holes η).card = 1) χ := fun η hη => hχs η fun h => hη h.1
  have hIp : ∀ a, I a → InRegion L S a := fun a ha => inRegion_of_supN (by
    have h1 : (supN a : ℝ) < ρ + 1 + w := ha
    have : (supN a : ℝ) ≤ k := by linarith
    exact_mod_cast this)
  have hsep : ∀ a b, I a → G.Adj a b → InRegion L S b := fun a b ha hab => inRegion_of_supN (by
    have h1 : (supN a : ℝ) < ρ + 1 + w := ha
    have h2 := (abs_le.mp (supN_step_abs hab)).1
    have : (supN b : ℝ) ≤ k := by linarith
    exact_mod_cast this)
  let e := cubeSplit (d := d) (L := L) hL
  have hp₂ : ∀ b, ¬InRegion L S (e (Sum.inr b)) := fun b => b.2
  have hcut := cut_energy e (G := G) (G₁ := regionGraph S)
    (G₂ := subGraph G fun a => ¬InRegion L S a) hJ (InRegion L S)
    (fun a => Finset.mem_image_of_mem _ a.2) hp₂
    (fun x y => regionEquiv_adj (c := fun _ => -(k : ℤ)) hL Finset.Subset.rfl x y)
    (fun x y => Iff.rfl) I hIp hsep (stdSign _) (stdSign _) hχs
  rw [hχn, mul_one, mul_one] at hcut
  -- total variation
  have htv : ∑ η, |1 - f η ^ 2| * ‖φ η‖ ^ 2 ≤ 2 * γ := by
    have := tv_le φ (fun η => Real.cos (ang θ η)) (fun η => Real.cos_sq_le_one _) hn hcs hcc hβ0
    linarith
  let T := (stdOrthonormalBasis ℝ
    (PiLp 2 fun _ : TJConf {a : Site d L // ¬InRegion L S a} => ℂ)).repr
  have hprob : ∀ x ∈ S, cubeProb (fun η => T (reg e χ η)) x = vacProb (toTorus L x) χ := by
    intro x hx
    unfold cubeProb
    rw [dite_eq_left hx, vacProb_isometry, vacProb_reg]
    rfl
  refine ⟨_, fun η => T (reg e χ η), β, ?_, ?_, hβ0, hβγ, ?_, ?_, ?_, ?_⟩
  · intro η hη
    change T (reg e χ η) = 0
    rw [suppOn_reg e (InRegion L S) hp₂ I hIp hχs η hη, map_zero]
  · rw [nsq_isometry, nsq_reg, hχn]
  · rw [Finset.sum_congr rfl fun x hx => hprob x (Finset.mem_sdiff.mp hx).1]
    have h1 := sum_cube_sdiff_le hL hBS (fun a => vacProb a χ) fun a =>
      Finset.sum_nonneg fun η _ => by split_ifs <;> positivity
    rw [sum_vacProb χ hχ1, hχn] at h1
    have h2 : ∑ a ∈ D, vacProb a φ ≤ ∑ a ∈ D, vacProb a χ := by
      refine Finset.sum_le_sum fun a ha => ?_
      rw [vacProb_smul]
      refine Finset.sum_le_sum fun η _ => ?_
      split_ifs with h
      · by_cases h1 : (holes η).card = 1
        · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
          have hax : a = x := by
            rw [← Finset.mem_singleton, ← hx]
            exact Localize.mem_holes.mpr h
          have hf1 : f η ^ 2 = c ^ 2 := by
            change (c * Real.cos (ang θ η)) ^ 2 = _
            rw [ang_of_holes hx, ← hax, hD0 a ha, Real.cos_zero, mul_one]
          have hc1 : 1 ≤ c ^ 2 := by nlinarith [sq_nonneg c]
          rw [hf1]
          nlinarith [sq_nonneg ‖φ η‖]
        · simp [hφ η h1]
      · exact le_rfl
    change _ ≤ 1 - ∑ a ∈ D, vacProb a φ
    linarith
  · rw [Finset.sum_congr rfl fun x hx => by rw [hprob x hx]]
    exact ((sum_cube_le hL (fun a => |vacProb a φ - vacProb a χ|) fun a => abs_nonneg _).trans
      (vac_close φ hφ f)).trans htv
  · have h1 : pairSinglets ρ (fun η => T (reg e χ η)) = pairSum D χ := by
      rw [← pairSinglets_eq hL hBS χ]
      unfold pairSinglets
      simp only [singletIn_isometry]
      rfl
    rw [h1]
    refine (pairSum_close D φ f fun η η' h => ?_).trans
      (mul_le_mul_of_nonneg_left htv (by positivity))
    change c * Real.cos (ang θ η) = c * Real.cos (ang θ η')
    unfold ang
    rw [h]
  · rw [qf_isometry]
    have hsplit := tj_split_upper G (InRegion L S) J hJ 0 0 (Nat.zero_le _) (Nat.zero_le _)
    rw [Nat.add_zero, ← eTJ_region hL J 0] at hsplit
    have hs1 : eTJ G J 1 * β ≤ qf (tjMat (stdSign _) G J) φs :=
      bot_mul_nsq_le (tjMat (stdSign _) G J) (fun η => (holes η).card = 1) fun η hη => by
        change Real.sin (ang θ η) • φ η = 0
        rw [hφ η hη, smul_zero]
    have hqχ : (1 - β) * qf (tjMat (stdSign _) G J) χ = qf (tjMat (stdSign _) G J) φc := by
      rw [hχc, qf_smul, ← mul_assoc, mul_comm (1 - β), hcc, one_mul]
    have h3 : qf (tjMat (stdSign _) (regionGraph S) J) (reg e χ) - eTJ (regionGraph S) J 0 -
        J * cutSize G (InRegion L S) ≤ qf (tjMat (stdSign _) G J) χ - eTJ G J 0 := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hpos.le
    rw [mul_sub (1 - β) (qf (tjMat (stdSign _) G J) χ), hqχ] at h4
    have h5 : 1 / 2 * (((2 * d : ℕ) : ℝ) * (4 / w ^ 2) * γ) = d * (4 / w ^ 2) * γ := by
      push_cast; ring
    change _ ≤ _ + 1 / 2 * (((2 * d : ℕ) : ℝ) * (4 / w ^ 2) * γ) at hloc
    rw [h5] at hloc
    linarith

end Cube

end HubbardCoexistence.Phys.Pinned
