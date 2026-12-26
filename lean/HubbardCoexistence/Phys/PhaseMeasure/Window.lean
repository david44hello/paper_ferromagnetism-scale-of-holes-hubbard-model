-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseDefs
public import HubbardCoexistence.Phys.Measurement.Spin
import Mathlib

/-! # Window matrices as expectations of contractions -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.PhaseMeasure

open scoped BigOperators InnerProductSpace ComplexConjugate
open Measurement

variable {d L : ℕ} [NeZero L]

/-- The sites of the translated window. -/
def winSites (x : Site d L) (W : Window d) : Finset (Site d L) := W.image fun v => x + toTorus L v

omit [NeZero L] in
lemma mem_winSites {x y : Site d L} {W : Window d} :
    y ∈ winSites x W ↔ ∃ i : W, x + toTorus L i.1 = y := by
  simp [winSites]

omit [NeZero L] in
lemma placeWindow_out {x y : Site d L} {W : Window d} (τ : W → Fin 2) (η : TJConf (Site d L))
    (hy : y ∉ winSites x W) : placeWindow x W τ η y = η y := by
  unfold placeWindow
  exact dite_eq_right fun h => hy (mem_winSites.mpr h)

omit [NeZero L] in
lemma placeWindow_in {x y : Site d L} {W : Window d} (τ : W → Fin 2) (η η' : TJConf (Site d L))
    (hy : y ∈ winSites x W) : placeWindow x W τ η y = placeWindow x W τ η' y := by
  have h := mem_winSites.mp hy
  unfold placeWindow
  rw [dite_eq_left h, dite_eq_left h]

omit [NeZero L] in
/-- Writing on the window commutes with exchanges outside. -/
lemma placeWindow_swap {x u v : Site d L} {W : Window d} (τ : W → Fin 2) (η : TJConf (Site d L))
    (hu : u ∉ winSites x W) (hv : v ∉ winSites x W) :
    placeWindow x W τ (swapAt u v η) = swapAt u v (placeWindow x W τ η) := by
  funext z
  by_cases h1 : z = u
  · subst h1; rw [placeWindow_out _ _ hu, sw_left, sw_left, placeWindow_out _ _ hv]
  by_cases h2 : z = v
  · subst h2; rw [placeWindow_out _ _ hv, sw_right, sw_right, placeWindow_out _ _ hu]
  rw [sw_other h1 h2]
  by_cases hz : z ∈ winSites x W
  · exact placeWindow_in _ _ _ hz
  · rw [placeWindow_out _ _ hz, placeWindow_out _ _ hz, sw_other h1 h2]

/-- The spins on the window are `σ`. -/
def Reads (x : Site d L) (W : Window d) (σ : W → Fin 2) (η : TJConf (Site d L)) : Prop :=
  ∀ i : W, η (x + toTorus L i.1) = some (σ i)

omit [NeZero L] in
lemma reads_swap {x u v : Site d L} {W : Window d} (σ : W → Fin 2) (η : TJConf (Site d L))
    (hu : u ∉ winSites x W) (hv : v ∉ winSites x W) :
    Reads x W σ (swapAt u v η) ↔ Reads x W σ η := by
  refine forall_congr' fun i => ?_
  have hi : x + toTorus L i.1 ∈ winSites x W := mem_winSites.mpr ⟨i, rfl⟩
  have h1 : x + toTorus L i.1 ≠ u := fun e => hu (by rw [← e]; exact hi)
  have h2 : x + toTorus L i.1 ≠ v := fun e => hv (by rw [← e]; exact hi)
  rw [sw_other h1 h2]

omit [NeZero L] in
lemma placeWindow_injOn {x : Site d L} {W : Window d} (σ τ : W → Fin 2) {η η' : TJConf (Site d L)}
    (h1 : Reads x W σ η) (h2 : Reads x W σ η') (h : placeWindow x W τ η = placeWindow x W τ η') :
    η = η' := by
  funext y
  by_cases hy : y ∈ winSites x W
  · obtain ⟨i, rfl⟩ := mem_winSites.mp hy
    rw [h1 i, h2 i]
  · have := congrFun h y
    rwa [placeWindow_out _ _ hy, placeWindow_out _ _ hy] at this

open Classical in
/-- The partial isometry that turns the spins `τ` on the window into `σ`. -/
def flipOp (x : Site d L) (W : Window d) (σ τ : W → Fin 2) :
    Amp (Site d L) →L[ℂ] Amp (Site d L) := LinearMap.toContinuousLinearMap
  { toFun := fun φ => WithLp.toLp 2 fun η => if Reads x W σ η then φ (placeWindow x W τ η) else 0
    map_add' := fun φ χ => by ext η; by_cases h : Reads x W σ η <;> simp [h]
    map_smul' := fun c φ => by ext η; by_cases h : Reads x W σ η <;> simp [h] }

open Classical in
lemma flipOp_apply (x : Site d L) (W : Window d) (σ τ : W → Fin 2) (φ : Amp (Site d L))
    (η : TJConf (Site d L)) :
    flipOp x W σ τ φ η = if Reads x W σ η then φ (placeWindow x W τ η) else 0 := rfl

lemma windowMat_eq (x : Site d L) (W : Window d) (σ τ : W → Fin 2) (φ : Amp (Site d L)) :
    windowMat (fun η => φ η) x W σ τ = ⟪flipOp x W σ τ φ, φ⟫_ℂ := by
  classical
  rw [PiLp.inner_apply]
  unfold windowMat
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [flipOp_apply, RCLike.inner_apply]
  by_cases h : Reads x W σ η
  · rw [ite_eq_left h]
    exact (ite_eq_left h).trans (mul_comm _ _)
  · rw [ite_eq_right h, map_zero, mul_zero]
    exact ite_eq_right h

lemma norm_flipOp_le (x : Site d L) (W : Window d) (σ τ : W → Fin 2) : ‖flipOp x W σ τ‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq, norm_sq_eq]
  have e : ∀ η, ‖flipOp x W σ τ φ η‖ ^ 2 =
      if Reads x W σ η then ‖φ (placeWindow x W τ η)‖ ^ 2 else 0 := by
    intro η
    rw [flipOp_apply]
    split_ifs <;> simp
  simp_rw [e]
  rw [← Finset.sum_filter, ← Finset.sum_image (f := fun η => ‖φ η‖ ^ 2)
    (g := placeWindow x W τ) fun η h1 η' h2 h =>
      placeWindow_injOn σ τ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity

lemma flipOp_comm_sing {x u v : Site d L} {W : Window d} (σ τ : W → Fin 2)
    (hu : u ∉ winSites x W) (hv : v ∉ winSites x W) :
    Commute (flipOp x W σ τ) (sing u v) := by
  classical
  ext φ η
  change flipOp x W σ τ (sing u v φ) η = sing u v (flipOp x W σ τ φ) η
  rw [flipOp_apply, sing_apply, sing_apply, flipOp_apply, flipOp_apply, placeWindow_out _ _ hu,
    placeWindow_out _ _ hv, placeWindow_swap _ _ hu hv]
  simp only [reads_swap σ η hu hv]
  split_ifs <;> simp

/-- The bonds away from the window. -/
def awayWt (T : Finset (Site d L)) (w : Site d L → Site d L → ℝ) (u v : Site d L) : ℝ :=
  if u ∈ T ∨ v ∈ T then 0 else w u v

lemma flipOp_comm_away (x : Site d L) (W : Window d) (σ τ : W → Fin 2)
    (w : Site d L → Site d L → ℝ) :
    Commute (flipOp x W σ τ) (exOp (awayWt (winSites x W) w)) := by
  refine Commute.sum_right _ _ _ fun u _ => Commute.sum_right _ _ _ fun v _ => ?_
  by_cases h : u ∈ winSites x W ∨ v ∈ winSites x W
  · have e : (awayWt (winSites x W) w u v : ℂ) •
        (sing u v : Amp (Site d L) →L[ℂ] Amp (Site d L)) = 0 := by
      unfold awayWt
      rw [ite_eq_left h, Complex.ofReal_zero]; ext φ η; exact zero_mul _
    rw [e]; exact Commute.zero_right _
  · push Not at h
    exact (flipOp_comm_sing σ τ h.1 h.2).smul_right _

/-- Only the bonds at the window are removed. -/
lemma norm_sub_away_le (G : SimpleGraph (Site d L)) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : DegLe G Δ)
    {w : Site d L → Site d L → ℝ} {K : ℝ} (hK : 0 ≤ K) (h0 : ∀ u v, 0 ≤ w u v)
    (h1 : ∀ u v, w u v ≤ K) (h2 : ∀ u v, ¬G.Adj u v → w u v = 0) (T : Finset (Site d L)) :
    ‖exOp w - exOp (awayWt T w)‖ ≤ 2 * T.card * (Δ * K) := by
  refine (norm_exOp_sub_le _ _).trans ?_
  have hrow : ∀ u, ∑ v, w u v ≤ Δ * K := by
    intro u
    calc ∑ v, w u v ≤ ∑ v, if G.Adj u v then K else 0 := by
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with h
          · exact h1 u v
          · exact (h2 u v h).le
      _ = ((Finset.univ.filter fun v => G.Adj u v).card : ℝ) * K := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ Δ * K := mul_le_mul_of_nonneg_right (by exact_mod_cast hΔ u) hK
  have hcol : ∀ v, ∑ u, w u v ≤ Δ * K := by
    intro v
    calc ∑ u, w u v ≤ ∑ u, if G.Adj v u then K else 0 := by
          refine Finset.sum_le_sum fun u _ => ?_
          split_ifs with h
          · exact h1 u v
          · exact (h2 u v fun e => h e.symm).le
      _ = ((Finset.univ.filter fun u => G.Adj v u).card : ℝ) * K := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ Δ * K := mul_le_mul_of_nonneg_right (by exact_mod_cast hΔ v) hK
  have e1 : ∀ u v, |w u v - awayWt T w u v| ≤
      (if u ∈ T then w u v else 0) + if v ∈ T then w u v else 0 := by
    intro u v
    unfold awayWt
    by_cases a : u ∈ T <;> by_cases b : v ∈ T <;> simp [a, b, h0, abs_of_nonneg]
  calc ∑ u, ∑ v, |w u v - awayWt T w u v|
      ≤ ∑ u, ∑ v, ((if u ∈ T then w u v else 0) + if v ∈ T then w u v else 0) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => e1 u v
    _ = (∑ u ∈ T, ∑ v, w u v) + ∑ v ∈ T, ∑ u, w u v := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
          rw [Finset.sum_eq_zero (s := Finset.univ.filter fun u => u ∉ T) fun u hu =>
            Finset.sum_eq_zero fun v _ => ite_eq_right (Finset.mem_filter.mp hu).2, add_zero,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v _ => ite_eq_left hu
        · rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
          rw [Finset.sum_eq_zero (s := Finset.univ.filter fun u => u ∉ T) fun u hu =>
            Finset.sum_eq_zero fun v _ => ite_eq_right (Finset.mem_filter.mp hu).2, add_zero,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v _ => ite_eq_left hu
    _ ≤ (∑ _u ∈ T, (Δ * K : ℝ)) + ∑ _v ∈ T, (Δ * K : ℝ) :=
        add_le_add (Finset.sum_le_sum fun u _ => hrow u) (Finset.sum_le_sum fun v _ => hcol v)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end HubbardCoexistence.Phys.PhaseMeasure
