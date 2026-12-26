-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.DropletState.Transfer
public import HubbardCoexistence.Phys.DropletState.Mode
public import HubbardCoexistence.Phys.DropletState.Count
import Mathlib

/-!
# Small transport cost after division by the mode, and small mass near the boundary
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Droplet

open scoped BigOperators Topology
open MeasureTheory Filter Modes Plaquette

variable {d : ℕ}

/-- Values of one-vacancy ensembles. -/
abbrev Val (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- A property of droplet ensembles that holds for all large `R` when the leakage and the excess of the
kinetic energy are small. -/
def EvD (d : ℕ) (r : ℝ) (Q : (n k : ℕ) → ℝ → SignRule {x // x ∈ ctrCube d k} →
    (TJConf {x // x ∈ ctrCube d k} → Val n) → Prop) : Prop :=
  ∃ δ R₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧ ∀ (n k : ℕ) (R : ℝ) (s : SignRule {x // x ∈ ctrCube d k})
    (ψ : TJConf {x // x ∈ ctrCube d k} → Val n),
    R₀ ≤ R → (r + 1) * R ≤ k → IsDropletState R r δ ψ →
    R ^ 2 * (qf (tjHopMat s (regionGraph (ctrCube d k))) ψ + 2 * d) ≤
      dirichletEig 1 (Metric.ball (0 : Space d) r) + δ → Q n k R s ψ

lemma EvD.mono {r : ℝ} {Q Q' : (n k : ℕ) → ℝ → SignRule {x // x ∈ ctrCube d k} →
    (TJConf {x // x ∈ ctrCube d k} → Val n) → Prop} (h : EvD d r Q)
    (hQ : ∀ n k R s ψ, Q n k R s ψ → Q' n k R s ψ) : EvD d r Q' := by
  obtain ⟨δ, R₀, h1, h2, h3⟩ := h
  exact ⟨δ, R₀, h1, h2, fun n k R s ψ a b c e => hQ _ _ _ _ _ (h3 n k R s ψ a b c e)⟩

lemma EvD.and {r : ℝ} {Q Q' : (n k : ℕ) → ℝ → SignRule {x // x ∈ ctrCube d k} →
    (TJConf {x // x ∈ ctrCube d k} → Val n) → Prop} (h : EvD d r Q) (h' : EvD d r Q') :
    EvD d r fun n k R s ψ => Q n k R s ψ ∧ Q' n k R s ψ := by
  obtain ⟨δ, R₀, h1, h2, h3⟩ := h
  obtain ⟨δ', R₀', h1', h2', h3'⟩ := h'
  refine ⟨min δ δ', max R₀ R₀', lt_min h1 h1', lt_max_of_lt_left h2, fun n k R s ψ a b c e => ⟨?_, ?_⟩⟩
  · exact h3 n k R s ψ ((le_max_left _ _).trans a) b ⟨c.1, c.2.1, c.2.2.trans (min_le_left _ _)⟩
      (e.trans (by gcongr; exact min_le_left _ _))
  · exact h3' n k R s ψ ((le_max_right _ _).trans a) b ⟨c.1, c.2.1, c.2.2.trans (min_le_right _ _)⟩
      (e.trans (by gcongr; exact min_le_right _ _))

lemma EvD.of_eventually {r : ℝ} {P : ℝ → Prop} (h : ∀ᶠ R in atTop, P R) :
    EvD d r fun _ _ R _ _ => P R := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp h
  exact ⟨1, max R₀ 1, one_pos, lt_max_of_lt_right one_pos, fun n k R s ψ a _ _ _ =>
    hR₀ R ((le_max_left _ _).trans a)⟩

/-- The defining properties, with a prescribed tolerance. -/
lemma EvD.basic (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    EvD d r fun _ k R s ψ => (r + 1) * R ≤ k ∧ IsDropletState R r δ ψ ∧
      R ^ 2 * (qf (tjHopMat s (regionGraph (ctrCube d k))) ψ + 2 * d) ≤
        dirichletEig 1 (Metric.ball (0 : Space d) r) + δ :=
  ⟨δ, 1, hδ, one_pos, fun _ _ _ _ _ _ b c e => ⟨b, c, e⟩⟩

/-! ### Sums over a region -/

section Region

variable {S : Finset (Fin d → ℤ)}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
lemma siteProb_coe (ψ : TJConf {x // x ∈ S} → H) (x : {x // x ∈ S}) :
    siteProb ψ x.1 = vacProb x ψ := by
  rw [siteProb, dite_eq_left x.2]

omit [InnerProductSpace ℝ H] in
lemma sum_mul_vacProb (c : (Fin d → ℤ) → ℝ) (ψ : TJConf {x // x ∈ S} → H) :
    ∑ x : {x // x ∈ S}, c x.1 * vacProb x ψ = ∑ x ∈ S, c x * siteProb ψ x := by
  rw [← Finset.sum_coe_sort S fun x => c x * siteProb ψ x]
  exact Finset.sum_congr rfl fun x _ => by rw [siteProb_coe]

omit [InnerProductSpace ℝ H] in
lemma sum_siteProb {ψ : TJConf {x // x ∈ S} → H} (hψ : OneVac ψ) :
    ∑ x ∈ S, siteProb ψ x = nsq ψ := by
  rw [← sum_vacProb hψ]
  have := sum_mul_vacProb (fun _ => 1) ψ
  simpa using this.symm

lemma regE_le {T : Finset (Fin d → ℤ)} (hTS : T ⊆ S) (s : SignRule {x // x ∈ S})
    (w : TJConf {x // x ∈ S} → H) {F : {x // x ∈ S} → {x // x ∈ S} → ℝ} {c : ℝ}
    (hF : ∀ x y, 0 ≤ F x y) (hc : ∀ x y : {x // x ∈ S}, x.1 ∈ T → y.1 ∈ T → c * ordCost s x y w ≤ F x y) :
    c * regE T s w ≤ ∑ x, ∑ y, if (regionGraph S).Adj x y then F x y else 0 := by
  have hsub : ∀ f : (Fin d → ℤ) → ℝ, ∑ y ∈ T, f y = ∑ x : {x // x ∈ S}, if x.1 ∈ T then f x.1 else 0 := by
    intro f
    rw [Finset.sum_coe_sort S fun x => if x ∈ T then f x else 0, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hTS]
  unfold regE
  rw [hsub, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with hx
  · rw [hsub, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : y.1 ∈ T
    · rw [ite_eq_left hy]
      by_cases hadj : (regionGraph S).Adj x y
      · have hadj' : (latGraph d).Adj x.1 y.1 := hadj
        rw [ite_eq_left hadj, ite_eq_left hadj', stepAt, dite_eq_left ⟨x.2, y.2⟩]
        exact hc x y hx hy
      · have hadj' : ¬(latGraph d).Adj x.1 y.1 := hadj
        rw [ite_eq_right hadj, ite_eq_right hadj', mul_zero]
    · rw [ite_eq_right hy, mul_zero]
      split_ifs
      · exact hF x y
      · exact le_rfl
  · rw [mul_zero]
    refine Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · exact hF x y
    · exact le_rfl

omit [InnerProductSpace ℝ H] in
lemma nsq_nonneg' (ψ : TJConf {x // x ∈ S} → H) : 0 ≤ nsq ψ :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- The kinetic form of the whole region. -/
lemma regE_self_le (s : SignRule {x // x ∈ S}) {ψ : TJConf {x // x ∈ S} → H} (hψ : OneVac ψ)
    (h1 : nsq ψ = 1) : regE S s ψ ≤ qf (tjHopMat s (regionGraph S)) ψ + 2 * d := by
  have h2 := kinetic_jacobi s hψ h1 (g := fun _ => 1) fun _ => one_pos
  have h3 : divHole (fun _ : {x // x ∈ S} => (1 : ℝ)) ψ = ψ := by
    funext η
    by_cases h : (holes η).card = 1
    · simp [divHole, h]
    · rw [divHole, hψ η h, smul_zero]
  have h4 : ∀ x : Fin d → ℤ, latLap (fun _ => 1) x = 0 := fun x =>
    Finset.sum_eq_zero fun j _ => by norm_num
  rw [h3] at h2
  simp only [h4, zero_div, zero_mul, Finset.sum_const_zero, add_zero, one_mul] at h2
  have h5 := regE_le subset_rfl s ψ (c := 1) (F := fun x y => ordCost s x y ψ)
    (fun x y => ordCost_nonneg ..) fun x y _ _ => by rw [one_mul]
  rw [one_mul] at h5
  exact h5.trans h2

end Region

/-! ### Transport after division by the mode -/

lemma latPt_single (R : ℝ) (x : Fin d → ℤ) (j : Fin d) :
    latPt R (x + Pi.single j 1) = latPt R x + R⁻¹ • unitV j := by
  ext i
  by_cases h : i = j
  · subst h; simp [add_div]
  · simp [h]

lemma latPt_sub (R : ℝ) (x : Fin d → ℤ) (j : Fin d) :
    latPt R (x - Pi.single j 1) = latPt R x - R⁻¹ • unitV j := by
  have := latPt_single R (x - Pi.single j 1) j
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

end HubbardCoexistence.Phys.Droplet
