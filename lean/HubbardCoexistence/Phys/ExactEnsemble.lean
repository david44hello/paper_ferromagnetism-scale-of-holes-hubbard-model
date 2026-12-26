-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseDefs
public import HubbardCoexistence.Phys.Compare.Fill
public import HubbardCoexistence.Phys.PhaseMeasure.Window
import HubbardCoexistence.Phys.Exclusion
import HubbardCoexistence.Phys.Crossover.Bonds
import HubbardCoexistence.Phys.PhaseLimit.Torus
import HubbardCoexistence.Phys.Bridge
import HubbardCoexistence.Phys.TheoremTwo
import HubbardCoexistence.Phys.HubLocal
import HubbardCoexistence.Phys.MixedStates
import Mathlib

/-!
# Ensembles with an exact number of vacancies

A projected vector with `h + k` vacancies is turned into an ensemble with exactly `h` vacancies: the additional
vacancies are filled one after another, each time averaging over the filled vacancy. Every filling keeps the
singlets, raises the kinetic energy by at most `2 d`, and changes the spin matrix of a window, summed over all
translations, by at most the number of its sites.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

namespace ExactEnsemble

open Compare
open scoped BigOperators InnerProductSpace

section Fill

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The vector `φ` with the vacancy `i` filled by an up spin, not normalized. -/
def fillAt (s : SignRule V) (φ : TJConf V → H) (i : V) : TJConf V → H :=
  push (fun η => fillMap (η, i)) fun η => fillCoef s (η, i) • φ η

lemma sum_qf_fillAt (s : SignRule V) (A : TJConf V → TJConf V → ℝ) (φ : TJConf V → H) :
    ∑ i, qf A (fillAt s φ i) = qf (fun η' η => ∑ i, fillCoef s (η', i) * fillCoef s (η, i) *
      A (fillMap (η', i)) (fillMap (η, i))) φ := by
  rw [qf_sum_mat]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold fillAt
  rw [qf_push]
  unfold qf
  refine Finset.sum_congr rfl fun η' _ => Finset.sum_congr rfl fun η _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

lemma suppOn_fillAt (s : SignRule V) {r : ℕ} {φ : TJConf V → H}
    (hφ : SuppOn (fun η => (holes η).card = r + 1) φ) (i : V) :
    SuppOn (fun η => (holes η).card = r) (fillAt s φ i) := by
  refine suppOn_push fun η h => ?_
  have h1 : η i = none := by
    by_contra hi; exact h (by simp [fillCoef, hi])
  have h2 : (holes η).card = r + 1 := by
    by_contra hc; exact h (by simp [hφ η hc])
  unfold fillMap
  rw [holes_update, Finset.card_erase_of_mem (by simpa using h1), h2]
  rfl

lemma nsq_fillAt (s : SignRule V) (φ : TJConf V → H) (i : V) :
    nsq (fillAt s φ i) = ∑ η, if η i = none then ‖φ η‖ ^ 2 else 0 := by
  unfold fillAt
  rw [nsq_push]
  · unfold nsq
    refine Finset.sum_congr rfl fun η _ => ?_
    beta_reduce
    by_cases h : η i = none
    · have h1 : fillCoef s (η, i) = fillGauge s i η := ite_eq_left h
      rw [ite_eq_left h, h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq (fillGauge s i η),
        fillGauge_sq, one_mul]
    · have h1 : fillCoef s (η, i) = 0 := ite_eq_right h
      rw [ite_eq_right h, h1, zero_smul, norm_zero, sq, mul_zero]
  · intro η' η hne he
    by_cases h1 : η' i = none
    · by_cases h2 : η i = none
      · exact absurd ((update_inj_of_none h2 h1).mp he) hne
      · simp [fillCoef, h2]
    · simp [fillCoef, h1]

lemma sum_nsq_fillAt (s : SignRule V) {r : ℕ} {φ : TJConf V → H}
    (hφ : SuppOn (fun η => (holes η).card = r) φ) : ∑ i, nsq (fillAt s φ i) = r * nsq φ := by
  simp_rw [nsq_fillAt]
  rw [Finset.sum_comm, nsq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases h : (holes η).card = r
  · rw [← h]; rfl
  · simp [hφ η h]

lemma sum_hop_fillAt (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    {φ : TJConf V → H} (hφ : SuppOn (fun η => (holes η).card = r + 1) φ) :
    ∑ i, qf (tjHopMat s G) (fillAt s φ i) = r * qf (tjHopMat s G) φ := by
  rw [sum_qf_fillAt, ← qf_mul_mat]
  exact qf_congr_supp hφ fun η' η _ hη => fill_hop_sum s G η' η hη

lemma sum_singlet_fillAt (s : SignRule V) (x y : V) {r : ℕ} {φ : TJConf V → H}
    (hφ : SuppOn (fun η => (holes η).card = r) φ) :
    r * qf (singletMat x y) φ ≤ ∑ i, qf (singletMat x y) (fillAt s φ i) := by
  have h1 : r * qf (singletMat x y) φ =
      ∑ i, if ¬(i = x ∨ i = y) then qf (singletMat x y) (fillAt s φ i) else 0 := by
    have h2 : ∀ i, (if ¬(i = x ∨ i = y) then qf (singletMat x y) (fillAt s φ i) else 0) =
        qf (fun η' η => if ¬(i = x ∨ i = y) then fillCoef s (η', i) * fillCoef s (η, i) *
          singletMat x y (fillMap (η', i)) (fillMap (η, i)) else 0) φ := by
      intro i
      split_ifs with h
      · simp [qf]
      · unfold fillAt
        rw [qf_push]
        unfold qf
        refine Finset.sum_congr rfl fun η' _ => Finset.sum_congr rfl fun η _ => ?_
        rw [real_inner_smul_left, real_inner_smul_right]
        ring
    simp_rw [h2]
    rw [← qf_sum_mat, ← qf_mul_mat]
    refine (qf_congr_supp hφ fun η' η _ hη => ?_).symm
    rw [fill_singlet_sum, hη]
  rw [h1]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · exact qf_singletMat_nonneg x y _
  · exact le_rfl

lemma sum_exchange_fillAt (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    {φ : TJConf V → H} (hφ : SuppOn (fun η => (holes η).card = r) φ) :
    r * qf (exchangeMat G) φ ≤ ∑ i, qf (exchangeMat G) (fillAt s φ i) := by
  rw [Compare.qf_exchangeMat, Finset.sum_congr rfl fun i _ => Compare.qf_exchangeMat G (fillAt s φ i),
    ← Finset.mul_sum, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs
  · exact sum_singlet_fillAt s x y hφ
  · simp

lemma neg_le_hop (s : SignRule V) {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ)
    {r : ℕ} {φ : TJConf V → H} (hφ : SuppOn (fun η => (holes η).card = r) φ) :
    -(Δ * r * nsq φ) ≤ qf (tjHopMat s G) φ := by
  have h1 := kinetic_sos s G φ
  have h2 := Crossover.kin_nonneg s G φ
  have h3 : ∑ η, (∑ x ∈ holes η, ((Finset.univ.filter fun y => G.Adj x y).card : ℝ)) * ‖φ η‖ ^ 2 ≤
      Δ * r * nsq φ := by
    unfold nsq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun η _ => ?_
    by_cases h : (holes η).card = r
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc _ ≤ ∑ _x ∈ holes η, (Δ : ℝ) := Finset.sum_le_sum fun x _ => by exact_mod_cast hG x
        _ = Δ * r := by rw [Finset.sum_const, nsmul_eq_mul, h, mul_comm]
    · simp [hφ η h]
  linarith

/-- One filling raises the energy by at most the degree. -/
lemma sum_tj_fillAt (s : SignRule V) {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hG : DegLe G Δ) {J : ℝ} (hJ : 0 ≤ J) {r : ℕ} {φ : TJConf V → H}
    (hφ : SuppOn (fun η => (holes η).card = r + 1) φ) :
    ∑ i, qf (tjMat s G J) (fillAt s φ i) ≤ (r + 1) * (qf (tjMat s G J) φ + Δ * nsq φ) := by
  simp_rw [qf_tjMat]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_hop_fillAt s G hφ]
  have h1 := mul_le_mul_of_nonneg_left (sum_exchange_fillAt s G hφ) hJ
  have h2 := neg_le_hop s hG hφ
  push_cast at h1 h2
  linarith

lemma fillAt_apply (s : SignRule V) (φ : TJConf V → H) (i : V) (η : TJConf V) :
    fillAt s φ i η = if η i = some 0 then
      fillGauge s i (Function.update η i none) • φ (Function.update η i none) else 0 := by
  unfold fillAt push
  split_ifs with h
  · rw [Finset.sum_eq_single (Function.update η i none)]
    · rw [ite_eq_left (by simp [fillMap, ← h])]
      simp [fillCoef]
    · intro ζ _ hζ
      split_ifs with h1
      · have h2 : ζ i ≠ none := by
          intro h3
          refine hζ ?_
          rw [← h1]
          simp [fillMap, ← h3]
        simp [fillCoef, h2]
      · rfl
    · simp
  · refine Finset.sum_eq_zero fun ζ _ => ite_eq_right ?_
    rintro rfl
    exact h (by simp [fillMap])

end Fill

section Window

open PhaseMeasure

variable {d L : ℕ} [NeZero L]

lemma windowMat_smul (c : ℝ) (φ : TJConf (Site d L) → ℂ) (x : Site d L) (W : Window d)
    (σ τ : W → Fin 2) :
    windowMat (fun η => c • φ η) x W σ τ = ((c ^ 2 : ℝ) : ℂ) * windowMat φ x W σ τ := by
  rw [windowMat, windowMat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs
  · rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  · rw [mul_zero]

omit [NeZero L] in
lemma placeWindow_update {x i : Site d L} {W : Window d} (hi : i ∉ winSites x W) (τ : W → Fin 2)
    (η : TJConf (Site d L)) (a : Option (Fin 2)) :
    placeWindow x W τ (Function.update η i a) = Function.update (placeWindow x W τ η) i a := by
  funext z
  by_cases hz : z ∈ winSites x W
  · have hzi : z ≠ i := fun e => hi (e ▸ hz)
    rw [Function.update_of_ne hzi]
    exact placeWindow_in _ _ _ hz
  · rw [placeWindow_out _ _ hz]
    by_cases hzi : z = i
    · subst hzi; simp
    · rw [Function.update_of_ne hzi, Function.update_of_ne hzi, placeWindow_out _ _ hz]

omit [NeZero L] in
lemma reads_update {x i : Site d L} {W : Window d} (hi : i ∉ winSites x W) (σ : W → Fin 2)
    (η : TJConf (Site d L)) (a : Option (Fin 2)) :
    Reads x W σ (Function.update η i a) ↔ Reads x W σ η := by
  refine forall_congr' fun j => ?_
  have hj : x + toTorus L j.1 ≠ i := fun e => hi (mem_winSites.mpr ⟨j, e⟩)
  rw [Function.update_of_ne hj]

omit [NeZero L] in
lemma notMem_of_reads {x i : Site d L} {W : Window d} {σ : W → Fin 2} {η : TJConf (Site d L)}
    (h : Reads x W σ η) (hi : η i = none) : i ∉ winSites x W := by
  intro h1
  obtain ⟨j, rfl⟩ := mem_winSites.mp h1
  have := h j
  rw [hi] at this
  exact absurd this (by simp)

lemma holes_placeWindow {x : Site d L} {W : Window d} {σ : W → Fin 2} (τ : W → Fin 2)
    {η : TJConf (Site d L)} (h : Reads x W σ η) : holes (placeWindow x W τ η) = holes η := by
  ext z
  rw [mem_holes, mem_holes]
  by_cases hz : z ∈ winSites x W
  · obtain ⟨j, hj⟩ := mem_winSites.mp hz
    have h1 : η z ≠ none := fun e => notMem_of_reads h e hz
    have h2 : placeWindow x W τ η z ≠ none := by
      unfold placeWindow
      rw [dite_eq_left ⟨j, hj⟩]
      simp
    simp [h1, h2]
  · rw [placeWindow_out _ _ hz]

open Classical in
lemma windowMat_reads (φ : TJConf (Site d L) → ℂ) (x : Site d L) (W : Window d) (σ τ : W → Fin 2) :
    windowMat φ x W σ τ =
      ∑ η, if Reads x W σ η then starRingEnd ℂ (φ (placeWindow x W τ η)) * φ η else 0 := by
  unfold windowMat
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases h : Reads x W σ η
  · rw [ite_eq_left h]; exact ite_eq_left h
  · rw [ite_eq_right h]; exact ite_eq_right h

open Classical in
/-- Filling a vacancy outside the window. -/
lemma windowMat_fillAt (s : SignRule (Site d L)) (φ : TJConf (Site d L) → ℂ) {x i : Site d L}
    {W : Window d} (hi : i ∉ winSites x W) (σ τ : W → Fin 2) :
    windowMat (fillAt s φ i) x W σ τ = ∑ η, if η i = none then
      (if Reads x W σ η then starRingEnd ℂ (φ (placeWindow x W τ η)) * φ η else 0) else 0 := by
  rw [windowMat_reads, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun η : TJConf (Site d L) => η i = some 0), Finset.sum_eq_zero
    (s := Finset.univ.filter fun η : TJConf (Site d L) => ¬η i = some 0), add_zero,
    ← Finset.sum_filter (fun η : TJConf (Site d L) => η i = none)]
  · refine Finset.sum_nbij' (fun η => Function.update η i none) (fun η => Function.update η i (some 0))
      ?_ ?_ ?_ ?_ ?_
    · intro η _; simp
    · intro η _; simp
    · intro η hη
      have h : η i = some 0 := (Finset.mem_filter.mp hη).2
      simp [← h]
    · intro η hη
      have h : η i = none := (Finset.mem_filter.mp hη).2
      simp [← h]
    · intro η hη
      have h : η i = some 0 := (Finset.mem_filter.mp hη).2
      have h1 : placeWindow x W τ η i = some 0 := by rw [placeWindow_out _ _ hi, h]
      by_cases hr : Reads x W σ η
      · have hr' : Reads x W σ (Function.update η i none) := (reads_update hi σ η none).mpr hr
        rw [ite_eq_left hr, ite_eq_left hr', fillAt_apply, fillAt_apply, ite_eq_left h, ite_eq_left h1,
          ← placeWindow_update hi]
        have h2 : fillGauge s i (placeWindow x W τ (Function.update η i none)) =
            fillGauge s i (Function.update η i none) := by
          unfold fillGauge; rw [holes_placeWindow τ hr']
        have h3 : ((fillGauge s i (Function.update η i none) : ℝ) : ℂ) *
            (fillGauge s i (Function.update η i none) : ℝ) = 1 := by
          rw [← Complex.ofReal_mul, fillGauge_sq, Complex.ofReal_one]
        rw [h2, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
        linear_combination (starRingEnd ℂ (φ (placeWindow x W τ (Function.update η i none))) *
          φ (Function.update η i none)) * h3
      · rw [ite_eq_right hr, ite_eq_right fun h' => hr ((reads_update hi σ η none).mp h')]
  · intro η hη
    have h : ¬η i = some 0 := (Finset.mem_filter.mp hη).2
    rw [fillAt_apply s φ i η, ite_eq_right h, mul_zero, ite_self]

/-- The fillings outside the window reproduce its spin matrix. -/
lemma sum_windowMat_out (s : SignRule (Site d L)) {r : ℕ} {φ : TJConf (Site d L) → ℂ}
    (hφ : SuppOn (fun η => (holes η).card = r) φ) (x : Site d L) (W : Window d) (σ τ : W → Fin 2) :
    ∑ i, (if i ∈ winSites x W then 0 else windowMat (fillAt s φ i) x W σ τ) =
      r * windowMat φ x W σ τ := by
  classical
  have h1 : ∀ i, (if i ∈ winSites x W then 0 else windowMat (fillAt s φ i) x W σ τ) =
      ∑ η, if η i = none then
        (if Reads x W σ η then starRingEnd ℂ (φ (placeWindow x W τ η)) * φ η else 0) else 0 := by
    intro i
    split_ifs with hi
    · symm
      refine Finset.sum_eq_zero fun η _ => ?_
      by_cases h : η i = none
      · rw [ite_eq_left h, ite_eq_right fun hr => notMem_of_reads hr h hi]
      · rw [ite_eq_right h]
    · exact windowMat_fillAt s φ hi σ τ
  simp_rw [h1]
  rw [Finset.sum_comm, windowMat_reads, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases h : (holes η).card = r
  · rw [← h]; rfl
  · simp [hφ η h]

/-- Averaged over the translations, the fillings inside the window have the weight `|W|`. -/
lemma sum_winSites (W : Window d) (hW : Function.Injective fun i : W => toTorus L i.1)
    (f : Site d L → ℝ) : ∑ x, ∑ i ∈ winSites x W, f i = W.card * ∑ i, f i := by
  have h1 : ∀ x : Site d L, ∑ i ∈ winSites x W, f i = ∑ v ∈ W, f (x + toTorus L v) := by
    intro x
    unfold winSites
    refine Finset.sum_image fun a ha b hb hab => ?_
    have := hW (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) (add_left_cancel hab)
    exact congrArg Subtype.val this
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ v ∈ W, ∑ x : Site d L, f (x + toTorus L v) = ∑ i, f i := fun v _ =>
    Fintype.sum_equiv (Equiv.addRight (toTorus L v)) _ _ fun _ => rfl
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]

lemma norm_sum_windowMat_sub_le (s : SignRule (Site d L)) {r : ℕ} {φ : TJConf (Site d L) → ℂ}
    (hφ : SuppOn (fun η => (holes η).card = r) φ) (W : Window d) (σ τ : W → Fin 2)
    (hW : Function.Injective fun i : W => toTorus L i.1) :
    ‖∑ x, ∑ i, windowMat (fillAt s φ i) x W σ τ - r * ∑ x, windowMat φ x W σ τ‖ ≤
      W.card * (r * nsq φ) := by
  have h1 : ∑ x, ∑ i, windowMat (fillAt s φ i) x W σ τ - r * ∑ x, windowMat φ x W σ τ =
      ∑ x, ∑ i ∈ winSites x W, windowMat (fillAt s φ i) x W σ τ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sum_windowMat_out s hφ x W σ τ, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ winSites x W),
      Finset.sum_eq_zero (s := Finset.univ.filter fun i => i ∉ winSites x W) fun i hi => by
        rw [ite_eq_right (Finset.mem_filter.mp hi).2, sub_self], add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi, sub_zero]
  rw [h1, ← sum_nsq_fillAt s hφ, ← sum_winSites W hW]
  exact norm_sum_le_of_le _ fun x _ => norm_sum_le_of_le _ fun i _ =>
    PhaseLimit.norm_windowMat_le hW _ x σ τ

end Window

section Iterate

variable {d L : ℕ} [NeZero L]

/-- The ensemble with one vacancy filled. -/
def fillOne (s : SignRule (Site d L)) (r : ℕ) (φ : TJConf (Site d L) → ℂ) (i : Site d L) :
    TJConf (Site d L) → ℂ := fun η => (Real.sqrt (r + 1))⁻¹ • fillAt s φ i η

lemma weight_mul (r : ℕ) : (Real.sqrt (r + 1))⁻¹ ^ 2 * ((r : ℝ) + 1) = 1 := by
  have h : (0 : ℝ) < r + 1 := by positivity
  rw [inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

variable (s : SignRule (Site d L)) {r : ℕ} {φ : TJConf (Site d L) → ℂ}

lemma suppOn_fillOne (hφ : SuppOn (fun η => (holes η).card = r + 1) φ) (i : Site d L) :
    SuppOn (fun η => (holes η).card = r) (fillOne s r φ i) := fun η hη => by
  unfold fillOne
  rw [suppOn_fillAt s hφ i η hη, smul_zero]

lemma sum_nsq_fillOne (hφ : SuppOn (fun η => (holes η).card = r + 1) φ) :
    ∑ i, nsq (fillOne s r φ i) = nsq φ := by
  unfold fillOne
  simp_rw [nsq_smul]
  rw [← Finset.mul_sum, sum_nsq_fillAt s hφ]
  push_cast
  rw [← mul_assoc, weight_mul, one_mul]

lemma sum_tj_fillOne {J : ℝ} (hJ : 0 ≤ J) (hφ : SuppOn (fun η => (holes η).card = r + 1) φ) :
    ∑ i, qf (tjMat s (torusGraph d L) J) (fillOne s r φ i) ≤
      qf (tjMat s (torusGraph d L) J) φ + 2 * d * nsq φ := by
  unfold fillOne
  simp_rw [qf_smul]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_tj_fillAt s (torus_degLe d L) hJ hφ) (sq_nonneg _)).trans ?_
  rw [← mul_assoc, weight_mul, one_mul]
  push_cast
  exact le_rfl

lemma norm_window_fillOne (hφ : SuppOn (fun η => (holes η).card = r + 1) φ) (W : Window d)
    (σ τ : W → Fin 2) (hW : Function.Injective fun i : W => toTorus L i.1) :
    ‖∑ i, ∑ x, windowMat (fillOne s r φ i) x W σ τ - ∑ x, windowMat φ x W σ τ‖ ≤ W.card * nsq φ := by
  set c : ℝ := (Real.sqrt (r + 1))⁻¹ ^ 2 with hc
  have hcr : c * ((r : ℝ) + 1) = 1 := weight_mul r
  have hcr' : (c : ℂ) * (((r + 1 : ℕ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    push_cast
    exact_mod_cast hcr
  have h1 : ∑ i, ∑ x, windowMat (fillOne s r φ i) x W σ τ - ∑ x, windowMat φ x W σ τ =
      (c : ℂ) * (∑ x, ∑ i, windowMat (fillAt s φ i) x W σ τ -
        ((r + 1 : ℕ) : ℂ) * ∑ x, windowMat φ x W σ τ) := by
    unfold fillOne
    simp_rw [windowMat_smul, ← hc, ← Finset.mul_sum]
    rw [mul_sub, ← mul_assoc, hcr', one_mul, Finset.sum_comm]
  have h2 := norm_sum_windowMat_sub_le s hφ W σ τ hW
  have hc0 : 0 ≤ c := sq_nonneg _
  rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
  refine (mul_le_mul_of_nonneg_left h2 hc0).trans (le_of_eq ?_)
  push_cast
  linear_combination (W.card * nsq φ) * hcr

/-- All additional vacancies are filled, one after another. -/
theorem fill_many {J : ℝ} (hJ : 0 ≤ J) (h : ℕ) : ∀ (k : ℕ) (φ : TJConf (Site d L) → ℂ),
    SuppOn (fun η => (holes η).card = h + k) φ →
    ∃ (ι : Type) (_ : Fintype ι) (Ψ : ι → TJConf (Site d L) → ℂ),
      (∀ a, SuppOn (fun η => (holes η).card = h) (Ψ a)) ∧ ∑ a, nsq (Ψ a) = nsq φ ∧
      ∑ a, qf (tjMat s (torusGraph d L) J) (Ψ a) ≤
        qf (tjMat s (torusGraph d L) J) φ + 2 * d * k * nsq φ ∧
      ∀ (W : Window d) (σ τ : W → Fin 2), (Function.Injective fun i : W => toTorus L i.1) →
        ‖∑ a, ∑ x, windowMat (Ψ a) x W σ τ - ∑ x, windowMat φ x W σ τ‖ ≤ k * W.card * nsq φ := by
  intro k
  induction k with
  | zero =>
    intro φ hφ
    refine ⟨Unit, inferInstance, fun _ => φ, fun _ => hφ, by simp, by simp, ?_⟩
    intro W σ τ _
    simp
  | succ k ih =>
    intro φ hφ
    have hφ' : SuppOn (fun η => (holes η).card = (h + k) + 1) φ := hφ
    choose ι hι Ψ h1 h2 h3 h4 using fun i => ih (fillOne s (h + k) φ i) (suppOn_fillOne s hφ' i)
    have e1 := sum_nsq_fillOne s hφ'
    refine ⟨Σ i, ι i, inferInstance, fun a => Ψ a.1 a.2, fun a => h1 a.1 a.2, ?_, ?_, ?_⟩
    · rw [Fintype.sum_sigma]
      simp only [h2]
      exact e1
    · rw [Fintype.sum_sigma]
      refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, e1]
      have := sum_tj_fillOne s hJ hφ'
      push_cast
      linarith
    · intro W σ τ hW
      rw [Fintype.sum_sigma]
      have e2 := norm_window_fillOne s hφ' W σ τ hW
      have e3 : ‖∑ i, ∑ a, ∑ x, windowMat (Ψ i a) x W σ τ -
          ∑ i, ∑ x, windowMat (fillOne s (h + k) φ i) x W σ τ‖ ≤ k * W.card * nsq φ := by
        rw [← Finset.sum_sub_distrib, ← e1, Finset.mul_sum]
        exact norm_sum_le_of_le _ fun i _ => h4 i W σ τ hW
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add e3 e2).trans (le_of_eq ?_))
      push_cast
      ring

end Iterate

/-- An ensemble with few additional vacancies gives one with exactly `h` vacancies. -/
theorem exact_of_hasEnsemble {d : Dim} {L : ℕ} [NeZero L] {U C : ℝ} {h : ℕ} (hC : 0 < C) (hU : 1 ≤ U)
    (hh : h ≤ torusSites d L) {fam : LocalFamily d.toNat} (hE : HasEnsemble d L U h C fam) :
    ∃ (n : ℕ) (Φ : Fin n → TJConf (Site d.toNat L) → ℂ),
      (∀ ω, SuppOn (fun η => (holes η).card = h) (Φ ω)) ∧ ∑ ω, nsq (Φ ω) = 1 ∧
      (∑ ω, qf (tjMat (stdSign _) (torusGraph d.toNat L) (exchangeJ U)) (Φ ω)) ≤
        eTJ (torusGraph d.toNat L) (exchangeJ U) h + C * ((torusSites d L : ℝ) / U ^ 2 + h / U) ∧
      ∀ (W : Window d.toNat) (σ τ : W → Fin 2), (Function.Injective fun x : W => toTorus L x.1) →
        ‖fam W σ τ - ((L : ℂ) ^ d.toNat)⁻¹ * ∑ x, ∑ ω, windowMat (Φ ω) x W σ τ‖ ≤
          3 * C * W.card / U := by
  obtain ⟨m, Φ, k, hsupp, hnorm, -, hen, hk, hwin⟩ := hE
  have hU0 : 0 < U := by linarith
  have hJ : 0 ≤ exchangeJ U := by unfold exchangeJ; positivity
  choose ι hι Ψ h1 h2 h3 h4 using fun ω => fill_many (stdSign (Site d.toNat L)) hJ h (k ω) (Φ ω) (hsupp ω)
  let e : Fin (Fintype.card (Σ ω, ι ω)) ≃ Σ ω, ι ω := (Fintype.equivFin _).symm
  refine ⟨_, fun a => Ψ (e a).1 (e a).2, fun a => h1 _ _, ?_, ?_, ?_⟩
  · rw [e.sum_comp fun p => nsq (Ψ p.1 p.2), Fintype.sum_sigma]
    simp only [h2]
    exact hnorm
  · rw [e.sum_comp fun p => qf _ (Ψ p.1 p.2), Fintype.sum_sigma]
    exact (Finset.sum_le_sum fun ω _ => h3 ω).trans hen
  · intro W σ τ hW
    have hN : (0 : ℝ) < torusSites d L := by
      have : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
      unfold torusSites
      exact_mod_cast pow_pos this _
    have hNL : (L : ℝ) ^ d.toNat = torusSites d L := by unfold torusSites; push_cast; rfl
    have e1 : ∀ x, ∑ a, windowMat (Ψ (e a).1 (e a).2) x W σ τ =
        ∑ ω, ∑ a, windowMat (Ψ ω a) x W σ τ := fun x => by
      rw [e.sum_comp fun p => windowMat (Ψ p.1 p.2) x W σ τ, Fintype.sum_sigma]
    have e2 : ∑ x, ∑ ω, ∑ a, windowMat (Ψ ω a) x W σ τ = ∑ ω, ∑ a, ∑ x, windowMat (Ψ ω a) x W σ τ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ω _ => Finset.sum_comm
    have e3 : ∑ x, ∑ ω, windowMat (Φ ω) x W σ τ = ∑ ω, ∑ x, windowMat (Φ ω) x W σ τ := Finset.sum_comm
    have h5 : ‖∑ x, ∑ ω, windowMat (Φ ω) x W σ τ - ∑ ω, ∑ a, ∑ x, windowMat (Ψ ω a) x W σ τ‖ ≤
        W.card * (C * ((torusSites d L : ℝ) / U ^ 2 + h / U)) := by
      rw [e3, ← Finset.sum_sub_distrib]
      refine (norm_sum_le_of_le _ fun ω _ => (norm_sub_rev _ _).trans_le (h4 ω W σ τ hW)).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg W.card))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring
    have h6 : (torusSites d L : ℝ) / U ^ 2 + h / U ≤ 2 * torusSites d L / U := by
      have a1 : (torusSites d L : ℝ) / U ^ 2 ≤ torusSites d L / U :=
        div_le_div_of_nonneg_left hN.le hU0 (by nlinarith)
      have a2 : (h : ℝ) / U ≤ torusSites d L / U :=
        div_le_div_of_nonneg_right (by exact_mod_cast hh) hU0.le
      calc _ ≤ (torusSites d L : ℝ) / U + torusSites d L / U := add_le_add a1 a2
        _ = _ := by ring
    have h7 : ‖((L : ℂ) ^ d.toNat)⁻¹ * ∑ x, ∑ ω, windowMat (Φ ω) x W σ τ -
        ((L : ℂ) ^ d.toNat)⁻¹ * ∑ ω, ∑ a, ∑ x, windowMat (Ψ ω a) x W σ τ‖ ≤ 2 * C * W.card / U := by
      rw [← mul_sub, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, hNL]
      calc _ ≤ (torusSites d L : ℝ)⁻¹ * (W.card * (C * (2 * torusSites d L / U))) :=
            mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h6 hC.le) (Nat.cast_nonneg _))) (by positivity)
        _ = _ := by field_simp
    simp_rw [e1]
    rw [e2]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (hwin W σ τ hW) h7).trans (le_of_eq ?_))
    ring

end ExactEnsemble

open ExactEnsemble in
/-- Ground states of the Hubbard model are close to projected ensembles with exactly `h` vacancies and almost
minimal energy. -/
theorem ground_exact_ensemble (d : Dim) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ) (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
      IsEvenTorusSize L → U₀ ≤ U → h ≤ torusSites d L → IsTorusGround d L .hubbard U h ρ →
      ∃ (n : ℕ) (Φ : Fin n → TJConf (Site d.toNat L) → ℂ),
        (∀ ω, SuppOn (fun η => (holes η).card = h) (Φ ω)) ∧ ∑ ω, nsq (Φ ω) = 1 ∧
        (∑ ω, qf (tjMat (stdSign _) (torusGraph d.toNat L) (exchangeJ U)) (Φ ω)) ≤
          torusF d L U h + C * ((torusSites d L : ℝ) / U ^ 2 + h / U) ∧
        ∀ (W : Window d.toNat) (σ τ : W → Fin 2), (Function.Injective fun x : W => toTorus L x.1) →
          ‖torusFamily ρ W σ τ -
              ((L : ℂ) ^ d.toNat)⁻¹ * ∑ x, ∑ ω, windowMat (Φ ω) x W σ τ‖ ≤ C * W.card / U := by
  obtain ⟨U₁, C, hU₁, hC, hens⟩ := hub_ground_ensemble d
  refine ⟨max U₁ 1, 3 * C, lt_max_of_lt_left hU₁, by positivity, ?_⟩
  intro L _ U h ρ hL hU hh hρ
  have hU1 : 1 ≤ U := (le_max_right _ _).trans hU
  have hU0 : 0 < U := by linarith
  obtain ⟨n, w, ψ, hw0, hw1, hψ, rfl⟩ := ground_state_mixture _ _ ρ hρ
  have hE : HasEnsemble d L U h C (torusFamily (∑ i, (w i : ℂ) • pureOp (ψ i))) :=
    hasEnsemble_mixture w hw0 hw1 _ fun i => hens L U h (ψ i) hL ((le_max_left _ _).trans hU) hh (hψ i)
  obtain ⟨m, Φ, h1, h2, h3, h4⟩ := exact_of_hasEnsemble hC hU1 hh hE
  refine ⟨m, Φ, h1, h2, h3.trans ?_, h4⟩
  rw [torusF_eq d L hL U h hh]
  have : (0 : ℝ) ≤ (torusSites d L : ℝ) / U ^ 2 + h / U := by positivity
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) this) _

end HubbardCoexistence.Phys
