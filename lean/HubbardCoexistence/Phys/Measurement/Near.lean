-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Plaquette
public import HubbardCoexistence.Phys.Exclusion
public import HubbardCoexistence.Phys.Bridge
public import HubbardCoexistence.Phys.Boxes
import HubbardCoexistence.Phys.CubeTrial.Polarized
import Mathlib

/-! # Lemma 3.1 on an open cube

The state is extended to a large torus by up spins outside the cube. The hopping form and the singlet
expectations inside the cube do not change, so the torus estimate applies.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Measurement

open scoped BigOperators InnerProductSpace

section Extend

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {f : V → W}

/-- Up spins outside the image. -/
def extConf (f : V → W) (η : TJConf V) : TJConf W := Function.extend f η fun _ => some 0

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
lemma extConf_apply (hf : Function.Injective f) (η : TJConf V) (x : V) : extConf f η (f x) = η x :=
  hf.extend_apply _ _ _

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
lemma extConf_out (η : TJConf V) {z : W} (hz : z ∉ Set.range f) : extConf f η z = some 0 :=
  Function.extend_apply' _ _ _ hz

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
lemma extConf_inj (hf : Function.Injective f) : Function.Injective (extConf f) := fun η η' h => by
  funext x
  rw [← extConf_apply hf η, h, extConf_apply hf]

omit [Fintype V] [Fintype W] in
lemma extConf_swap (hf : Function.Injective f) (η : TJConf V) (x y : V) :
    swapAt (f x) (f y) (extConf f η) = extConf f (swapAt x y η) := by
  funext z
  by_cases hz : z ∈ Set.range f
  · obtain ⟨u, rfl⟩ := hz
    rw [extConf_apply hf]
    unfold swapAt
    rw [Function.comp_apply, Function.comp_apply, hf.swap_apply, extConf_apply hf]
  · rw [extConf_out _ hz]
    unfold swapAt
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (fun e => hz ⟨x, e.symm⟩)
      (fun e => hz ⟨y, e.symm⟩), extConf_out _ hz]

/-- The extended state. -/
def extState (f : V → W) (ψ : TJConf V → ℝ) : TJConf W → ℝ := Function.extend (extConf f) ψ 0

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
lemma extState_apply (hf : Function.Injective f) (ψ : TJConf V → ℝ) (η : TJConf V) :
    extState f ψ (extConf f η) = ψ η := (extConf_inj hf).extend_apply _ _ _

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
lemma extState_out (ψ : TJConf V → ℝ) {ζ : TJConf W} (hz : ζ ∉ Set.range (extConf f)) :
    extState f ψ ζ = 0 := Function.extend_apply' _ _ _ hz

omit [DecidableEq V] [DecidableEq W] in
lemma holes_ext_card (hf : Function.Injective f) (η : TJConf V) :
    (holes (extConf f η)).card = (holes η).card := by
  have : holes (extConf f η) = (holes η).map ⟨f, hf⟩ := by
    ext z
    simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro h
      by_cases hz : z ∈ Set.range f
      · obtain ⟨u, rfl⟩ := hz
        exact ⟨u, by rwa [extConf_apply hf] at h, rfl⟩
      · rw [extConf_out _ hz] at h; exact absurd h (by simp)
    · rintro ⟨u, h, rfl⟩
      rwa [extConf_apply hf]
  rw [this, Finset.card_map]

lemma sum_extState (hf : Function.Injective f) (F : TJConf V → ℝ) (F' : TJConf W → ℝ)
    (h0 : ∀ ζ, ζ ∉ Set.range (extConf f) → F' ζ = 0) (h1 : ∀ η, F η = F' (extConf f η)) :
    ∑ ζ, F' ζ = ∑ η, F η :=
  (Fintype.sum_of_injective (extConf f) (extConf_inj hf) F F' h0 h1).symm

lemma nsq_extState (hf : Function.Injective f) (ψ : TJConf V → ℝ) :
    nsq (extState f ψ) = nsq ψ := by
  refine sum_extState hf _ _ (fun ζ hζ => ?_) fun η => ?_
  · rw [extState_out ψ hζ]; simp
  · rw [extState_apply hf]

lemma supp_extState (hf : Function.Injective f) {ψ : TJConf V → ℝ} {h : ℕ}
    (hψ : SuppOn (fun η => (holes η).card = h) ψ) :
    SuppOn (fun ζ => (holes ζ).card = h) (extState f ψ) := by
  intro ζ hζ
  by_cases hr : ζ ∈ Set.range (extConf f)
  · obtain ⟨η, rfl⟩ := hr
    rw [extState_apply hf]
    exact hψ η fun e => hζ (by simpa only [holes_ext_card hf] using e)
  · exact extState_out ψ hr

lemma holeSign_one' (s : SignRule V) {x y : V} {η : TJConf V} (hx : η x = none)
    (h : (holes η).card = 1) : holeSign s x y η = 1 := by
  have hm : x ∈ holes η := by simp [holes, hx]
  have : (holes η).erase x = ∅ := by
    rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hm, h]
  unfold holeSign
  rw [this, Finset.prod_empty]

/-- The hopping form does not see the outside. -/
lemma qf_hop_extState (hf : Function.Injective f) (G : SimpleGraph V) [DecidableRel G.Adj]
    (G' : SimpleGraph W) [DecidableRel G'.Adj] (hG : ∀ x y, G'.Adj (f x) (f y) ↔ G.Adj x y)
    (s : SignRule V) (s' : SignRule W) {ψ : TJConf V → ℝ}
    (hψ : SuppOn (fun η => (holes η).card = 1) ψ) :
    qf (tjHopMat s' G') (extState f ψ) = qf (tjHopMat s G) ψ := by
  rw [CubeTrial.qf_tjHopMat_eq, CubeTrial.qf_tjHopMat_eq]
  congr 1
  refine sum_extState hf _ _ (fun ζ hζ => ?_) fun η => ?_
  · refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    rw [extState_out ψ hζ]; simp
  by_cases hη : (holes η).card = 1
  swap
  · rw [extState_apply hf, hψ η hη]; simp
  refine Fintype.sum_of_injective f hf _ _ (fun z hz => ?_) fun x => ?_
  · refine Finset.sum_eq_zero fun y _ => ite_eq_right fun h => ?_
    rw [extConf_out _ hz] at h
    exact absurd h.2.1 (by simp)
  refine Fintype.sum_of_injective f hf _ _ (fun z hz => ?_) fun y => ?_
  · by_cases hc : G'.Adj (f x) z ∧ extConf f η (f x) = none ∧ extConf f η z ≠ none
    · rw [ite_eq_left hc, extState_out ψ, inner_zero_left, mul_zero]
      rintro ⟨η', h'⟩
      have h1 := congrFun h' z
      rw [extConf_out _ hz] at h1
      have h2 : swapAt (f x) z (extConf f η) z = extConf f η (f x) := by simp [swapAt]
      rw [h2, hc.2.1] at h1
      exact absurd h1 (by simp)
    · exact ite_eq_right hc
  · simp only [hG, extConf_apply hf, extConf_swap hf, extState_apply hf]
    by_cases hc : G.Adj x y ∧ η x = none ∧ η y ≠ none
    · rw [ite_eq_left hc, ite_eq_left hc, holeSign_one' s hc.2.1 hη,
        holeSign_one' s' (by rw [extConf_apply hf]; exact hc.2.1) (by rw [holes_ext_card hf]; exact hη)]
    · rw [ite_eq_right hc, ite_eq_right hc]

lemma singletIn_extState (hf : Function.Injective f) (ψ : TJConf V → ℝ) (x u v : V) :
    singletIn (f u) (f v) (fun ζ : TJConf W => ζ (f x) = none) (extState f ψ) =
      singletIn u v (fun η => η x = none) ψ := by
  refine sum_extState hf _ _ (fun ζ hζ => ?_) fun η => ?_
  · have h1 : swapAt (f u) (f v) ζ ∉ Set.range (extConf f) := by
      rintro ⟨η, h⟩
      refine hζ ⟨swapAt u v η, ?_⟩
      rw [← extConf_swap hf, h]
      funext z; simp [swapAt]
    rw [extState_out ψ hζ, extState_out ψ h1]; simp
  · simp only [extConf_apply hf, extConf_swap hf, extState_apply hf]

end Extend

/-! ### The cube inside the torus -/

section Cube

variable {d m : ℕ}

/-- The cube `[0, m)^d`. -/
abbrev Cube (d m : ℕ) : Type := {x // x ∈ latBox (0 : Fin d → ℤ) fun _ => m}

lemma cube_mem (x : Cube d m) (j : Fin d) : 0 ≤ x.1 j ∧ x.1 j < m := by
  have := Fintype.mem_piFinset.mp x.2 j
  rw [Finset.mem_Ico] at this
  simpa using this

/-- Reduction modulo `L`. -/
def toTor (d m L : ℕ) (x : Cube d m) : Site d L := fun j => (x.1 j : ZMod L)

lemma cast_eq_of_small {L : ℕ} {p q : ℤ} (h : (p : ZMod L) = q) (hd : |p - q| < L) : p = q := by
  have h1 : (L : ℤ) ∣ p - q := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [h, sub_self]
  have := Int.eq_zero_of_abs_lt_dvd h1 hd
  omega

lemma toTor_inj {L : ℕ} (hL : m + 2 ≤ L) : Function.Injective (toTor d m L) := by
  intro x y h
  refine Subtype.ext (funext fun j => ?_)
  refine cast_eq_of_small (congrFun h j) ?_
  have a := cube_mem x j
  have b := cube_mem y j
  rw [abs_lt]; omega

lemma toTor_step {L : ℕ} (hL : m + 2 ≤ L) (x y : Cube d m) (j : Fin d) :
    toTor d m L y = toTor d m L x + Pi.single j 1 ↔ y.1 = x.1 + Pi.single j 1 := by
  constructor
  · intro h
    funext k
    have h1 := congrFun h k
    have h2 : ((y.1 k : ℤ) : ZMod L) = ((x.1 k + (Pi.single j 1 : Fin d → ℤ) k : ℤ) : ZMod L) := by
      push_cast
      have h3 : (((Pi.single j 1 : Fin d → ℤ) k : ℤ) : ZMod L) = (Pi.single j 1 : Fin d → ZMod L) k := by
        by_cases hk : k = j
        · subst hk; simp
        · simp [hk]
      rw [h3]; exact h1
    refine cast_eq_of_small h2 ?_
    have a := cube_mem x k
    have b := cube_mem y k
    have c : (Pi.single j 1 : Fin d → ℤ) k = 0 ∨ (Pi.single j 1 : Fin d → ℤ) k = 1 := by
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    rw [Pi.add_apply, abs_lt]; omega
  · intro h
    funext k
    unfold toTor
    rw [h, Pi.add_apply, Pi.add_apply]
    push_cast
    congr 1
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]

lemma toTor_adj {L : ℕ} (hL : m + 2 ≤ L) (x y : Cube d m) :
    (torusGraph d L).Adj (toTor d m L x) (toTor d m L y) ↔
      (regionGraph (latBox (0 : Fin d → ℤ) fun _ => m)).Adj x y := by
  change (toTor d m L x ≠ toTor d m L y ∧ ∃ j : Fin d, _ ∨ _) ↔ ∃ j : Fin d, _ ∨ _
  simp only [toTor_step hL]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun e => ?_, h⟩
    have := toTor_inj hL e
    subst this
    exact (latGraph d).loopless.irrefl x.1 h

open Classical in
/-- Lemma 3.1 on the open cube, every missing neighbour costing one unit. -/
theorem near_bound (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (m b : ℕ) (s : SignRule (Cube d m)) (ψ : TJConf (Cube d m) → ℝ), 1 ≤ b →
      SuppOn (fun η => (holes η).card = 1) ψ →
      ∑ x : Cube d m, ∑ u : Cube d m, ∑ v : Cube d m,
          (if (regionGraph (latBox (0 : Fin d → ℤ) fun _ => m)).Adj u v ∧
              (∀ j, |u.1 j - x.1 j| ≤ b) ∧ (∀ j, |v.1 j - x.1 j| ≤ b) then
            singletIn u v (fun η => η x = none) ψ else 0) ≤
        C * (b : ℝ) ^ (d + 2) *
          (qf (tjHopMat s (regionGraph (latBox (0 : Fin d → ℤ) fun _ => m))) ψ + 2 * d * nsq ψ) := by
  obtain ⟨C, hC, hmain⟩ := plaquette_transport (H := ℝ) d hd
  refine ⟨C, hC, fun m b s ψ hb hψ => ?_⟩
  set L : ℕ := 20 * (b + 2) + m + 2 with hL
  have hL0 : NeZero L := ⟨by omega⟩
  have hLm : m + 2 ≤ L := by omega
  set f := toTor d m L with hf
  have hinj : Function.Injective f := toTor_inj hLm
  have h1 := hmain L (stdSign (Site d L)) b (extState f ψ) hb (by omega)
  have hkin : kin (stdSign (Site d L)) (torusGraph d L) (extState f ψ) =
      qf (tjHopMat s (regionGraph (latBox (0 : Fin d → ℤ) fun _ => m))) ψ + 2 * d * nsq ψ := by
    rw [← kinetic_sos, qf_hop_extState hinj _ (torusGraph d L) (toTor_adj hLm) s _ hψ]
    congr 1
    rw [← nsq_extState hinj]
    unfold nsq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    by_cases hz : (holes ζ).card = 1
    · simp_rw [torus_degree d L (by omega)]
      rw [Finset.sum_const, hz, one_smul]
      push_cast; ring
    · rw [supp_extState hinj hψ ζ hz]; simp
  rw [hkin] at h1
  refine le_trans ?_ h1
  have hnn : ∀ (i j x : Site d L), 0 ≤ singletIn i j (fun η => η x = none) (extState f ψ) :=
    fun i j x => Finset.sum_nonneg fun η _ => by split_ifs <;> positivity
  have drop : ∀ (F : Site d L → ℝ), (∀ z, 0 ≤ F z) → ∑ x, F (f x) ≤ ∑ z, F z := by
    intro F hF
    rw [← Finset.sum_image (f := F) (s := Finset.univ) (g := f) fun a _ b _ h => hinj h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => hF z
  have t0 : ∀ x i j : Site d L, 0 ≤ (if (torusGraph d L).Adj i j ∧ Near b x i ∧ Near b x j then
      singletIn i j (fun η => η x = none) (extState f ψ) else 0) := by
    intro x i j; split_ifs
    · exact hnn _ _ _
    · exact le_rfl
  refine le_trans (Finset.sum_le_sum fun x _ => ?_)
    (drop _ fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => t0 x i j)
  refine le_trans (Finset.sum_le_sum fun u _ => ?_)
    (drop _ fun i => Finset.sum_nonneg fun j _ => t0 (f x) i j)
  refine le_trans (Finset.sum_le_sum fun v _ => ?_) (drop _ fun j => t0 (f x) (f u) j)
  have near : ∀ y : Cube d m, (∀ j, |y.1 j - x.1 j| ≤ b) → Near b (f x) (f y) := by
    intro y hy
    refine ⟨fun j => y.1 j - x.1 j, hy, ?_⟩
    funext j
    simp [hf, toTor]
  by_cases hc : (regionGraph (latBox (0 : Fin d → ℤ) fun _ => m)).Adj u v ∧
      (∀ j, |u.1 j - x.1 j| ≤ b) ∧ (∀ j, |v.1 j - x.1 j| ≤ b)
  · rw [ite_eq_left hc, ite_eq_left ⟨(toTor_adj hLm u v).mpr hc.1, near u hc.2.1, near v hc.2.2⟩,
      singletIn_extState hinj]
  · rw [ite_eq_right hc]; exact t0 _ _ _

end Cube

end HubbardCoexistence.Phys.Measurement
