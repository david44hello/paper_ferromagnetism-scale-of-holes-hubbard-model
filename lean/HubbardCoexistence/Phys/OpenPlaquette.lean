-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Measurement.Near
import HubbardCoexistence.Phys.CubeTrial.Polarized
import Mathlib

/-! # Lemma 3.1 with an explicit constant, on the torus and on every finite set of sites

The torus estimate holds with a constant that depends on the dimension only. For a finite set of lattice
sites the state is extended to a large torus by up spins outside the set, and the sign rule is extended as
well. The hopping form and the singlet expectations do not change, so the torus estimate applies. Any
number of vacancies is allowed.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.OpenPlaquette

open scoped BigOperators InnerProductSpace
open Plaquette Measurement

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### The torus -/

/-- The constant of Lemma 3.1. -/
def plaqConst (d : ℕ) : ℝ := 3 ^ d * (2 * d * (3 * (4 * (d + 2)) ^ 2))

lemma plaqConst_pos {d : ℕ} (hd : 2 ≤ d) : 0 < plaqConst d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  unfold plaqConst
  positivity

section Torus

variable {d L : ℕ} [NeZero L]

open Classical in
/-- The sum over bonds near the vacancy, written with the offsets from the vacancy. -/
lemma sum_near_eq_sum_offsets (b : ℕ) (F : Site d L → Site d L → Site d L → ℝ) :
    ∑ x : Site d L, ∑ i : Site d L, ∑ j : Site d L,
        (if (torusGraph d L).Adj i j ∧ Near b x i ∧ Near b x j then F x i j else 0) =
      ∑ v : Site d L, ∑ w : Site d L, if (torusGraph d L).Adj v w ∧ Close b v ∧ Close b w then
        ∑ x : Site d L, F x (x + v) (x + w) else 0 := by
  have e : ∀ x : Site d L, ∑ i : Site d L, ∑ j : Site d L,
        (if (torusGraph d L).Adj i j ∧ Near b x i ∧ Near b x j then F x i j else 0) =
      ∑ v : Site d L, ∑ w : Site d L,
        if (torusGraph d L).Adj v w ∧ Close b v ∧ Close b w then F x (x + v) (x + w) else 0 := by
    intro x
    rw [← Equiv.sum_comp (Equiv.addLeft x)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Equiv.sum_comp (Equiv.addLeft x)]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Equiv.coe_addLeft, adj_add_iff, near_add_iff]
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · rfl
  · simp

/-- The powers of `b` in the constant. -/
lemma offsets_const_le {b : ℕ} (hb : 1 ≤ b) {K : ℝ} (hK : 0 ≤ K) :
    (2 * b + 1 : ℝ) ^ d * (2 * d * (3 * (loopLen d b : ℝ) ^ 2 * K)) ≤
      plaqConst d * (b : ℝ) ^ (d + 2) * K := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hlen : (loopLen d b : ℝ) ≤ 4 * (d + 2) * b := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    unfold loopLen
    push_cast
    nlinarith
  calc (2 * b + 1 : ℝ) ^ d * (2 * d * (3 * (loopLen d b : ℝ) ^ 2 * K))
      ≤ (3 * b : ℝ) ^ d * (2 * d * (3 * (4 * (d + 2) * b) ^ 2 * K)) := by
        gcongr
        linarith
    _ = _ := by rw [plaqConst, mul_pow, pow_add]; ring

open Classical in
/-- Lemma 3.1 on the torus with an explicit constant. The inner sums run over ordered bonds. -/
theorem torus_transport (hd : 2 ≤ d) (s : SignRule (Site d L)) {b : ℕ} (ψ : TJConf (Site d L) → H)
    (hb : 1 ≤ b) (hL : 20 * (b + 2) ≤ L) :
    ∑ x : Site d L, ∑ i : Site d L, ∑ j : Site d L,
        (if (torusGraph d L).Adj i j ∧ Near b x i ∧ Near b x j then
          singletIn i j (fun η => η x = none) ψ else 0) ≤
      plaqConst d * (b : ℝ) ^ (d + 2) * kin s (torusGraph d L) ψ := by
  have hk := Plaquette.kin_nonneg s ψ
  have hK : 0 ≤ 3 * (loopLen d b : ℝ) ^ 2 * kin s (torusGraph d L) ψ := by positivity
  rw [sum_near_eq_sum_offsets b fun x i j => singletIn i j (fun η => η x = none) ψ]
  refine le_trans ?_ ((sum_offsets_le (d := d) (L := L) b hK).trans (offsets_const_le hb hk))
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
  split_ifs with h
  · exact sum_singletIn_offset_le hd hL s ψ h.1 h.2.1 h.2.2
  · exact le_rfl

end Torus

/-! ### Extension of signs and states -/

section Extend

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {f : V → W}

open Classical in
/-- A sign rule on `V` extended along a map, which is injective in all uses. Pairs that leave the image take the signs of a fixed
enumeration. -/
def extSign (f : V → W) (s : SignRule V) : SignRule W where
  sgn k i := if h : (∃ a, f a = k) ∧ ∃ a, f a = i then s.sgn h.1.choose h.2.choose
    else (stdSign W).sgn k i
  sq_one k i := by
    split_ifs
    · exact s.sq_one _ _
    · exact (stdSign W).sq_one _ _
  anti k i hki := by
    by_cases h : (∃ a, f a = k) ∧ ∃ a, f a = i
    · rw [dite_eq_left h, dite_eq_left h.symm]
      exact s.anti _ _ fun e => hki (h.1.choose_spec.symm.trans ((congrArg f e).trans h.2.choose_spec))
    · rw [dite_eq_right h, dite_eq_right fun h' => h h'.symm]
      exact (stdSign W).anti _ _ hki

omit [DecidableEq V] in
lemma extSign_apply (hf : Function.Injective f) (s : SignRule V) (x y : V) :
    (extSign f s).sgn (f x) (f y) = s.sgn x y := by
  have h : (∃ a, f a = f x) ∧ ∃ a, f a = f y := ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
  have e : (extSign f s).sgn (f x) (f y) = s.sgn h.1.choose h.2.choose := dite_eq_left h
  rw [e, hf h.1.choose_spec, hf h.2.choose_spec]

omit [DecidableEq V] [DecidableEq W] in
lemma holes_ext (hf : Function.Injective f) (η : TJConf V) :
    holes (extConf f η) = (holes η).map ⟨f, hf⟩ := by
  ext z
  simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · intro h
    by_cases hz : z ∈ Set.range f
    · obtain ⟨u, rfl⟩ := hz
      exact ⟨u, by rwa [extConf_apply hf] at h, rfl⟩
    · rw [extConf_out _ hz] at h
      exact absurd h (by simp)
  · rintro ⟨u, h, rfl⟩
    rwa [extConf_apply hf]

lemma holeSign_ext (hf : Function.Injective f) (s : SignRule V) (x y : V) (η : TJConf V) :
    holeSign (extSign f s) (f x) (f y) (extConf f η) = holeSign s x y η := by
  have h : (holes (extConf f η)).erase (f x) = ((holes η).erase x).map ⟨f, hf⟩ := by
    rw [holes_ext hf, Finset.map_erase]; rfl
  unfold holeSign
  rw [h, Finset.prod_map]
  refine Finset.prod_congr rfl fun z _ => ?_
  rw [Function.Embedding.coeFn_mk, extSign_apply hf, extSign_apply hf]

/-- The state with up spins outside the image. -/
def extVec (f : V → W) (ψ : TJConf V → H) : TJConf W → H := Function.extend (extConf f) ψ 0

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [InnerProductSpace ℝ H] in
lemma extVec_apply (hf : Function.Injective f) (ψ : TJConf V → H) (η : TJConf V) :
    extVec f ψ (extConf f η) = ψ η := (extConf_inj hf).extend_apply _ _ _

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [InnerProductSpace ℝ H] in
lemma extVec_out (ψ : TJConf V → H) {ζ : TJConf W} (hz : ζ ∉ Set.range (extConf f)) :
    extVec f ψ ζ = 0 := Function.extend_apply' _ _ _ hz

omit [InnerProductSpace ℝ H] in
lemma nsq_extVec (hf : Function.Injective f) (ψ : TJConf V → H) : nsq (extVec f ψ) = nsq ψ := by
  refine sum_extState hf _ _ (fun ζ hζ => ?_) fun η => ?_
  · rw [extVec_out ψ hζ]; simp
  · rw [extVec_apply hf]

omit [DecidableEq V] [DecidableEq W] [InnerProductSpace ℝ H] in
lemma supp_extVec (hf : Function.Injective f) {ψ : TJConf V → H} {h : ℕ}
    (hψ : SuppOn (fun η => (holes η).card = h) ψ) :
    SuppOn (fun ζ => (holes ζ).card = h) (extVec f ψ) := by
  intro ζ hζ
  by_cases hr : ζ ∈ Set.range (extConf f)
  · obtain ⟨η, rfl⟩ := hr
    rw [extVec_apply hf]
    exact hψ η fun e => hζ (by simpa only [holes_ext_card hf] using e)
  · exact extVec_out ψ hr

/-- The hopping form does not see the outside: a vacancy that leaves the image gives a configuration on which
the extended state vanishes. -/
lemma qf_hop_extVec (hf : Function.Injective f) (G : SimpleGraph V) [DecidableRel G.Adj]
    (G' : SimpleGraph W) [DecidableRel G'.Adj] (hG : ∀ x y, G'.Adj (f x) (f y) ↔ G.Adj x y)
    (s : SignRule V) (ψ : TJConf V → H) :
    qf (tjHopMat (extSign f s) G') (extVec f ψ) = qf (tjHopMat s G) ψ := by
  rw [CubeTrial.qf_tjHopMat_eq, CubeTrial.qf_tjHopMat_eq]
  congr 1
  refine sum_extState hf _ _ (fun ζ hζ => ?_) fun η => ?_
  · refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    rw [extVec_out ψ hζ]; simp
  refine Fintype.sum_of_injective f hf _ _ (fun z hz => ?_) fun x => ?_
  · refine Finset.sum_eq_zero fun y _ => ite_eq_right fun h => ?_
    rw [extConf_out _ hz] at h
    exact absurd h.2.1 (by simp)
  refine Fintype.sum_of_injective f hf _ _ (fun z hz => ?_) fun y => ?_
  · by_cases hc : G'.Adj (f x) z ∧ extConf f η (f x) = none ∧ extConf f η z ≠ none
    · rw [ite_eq_left hc, extVec_out ψ, inner_zero_left, mul_zero]
      rintro ⟨η', h'⟩
      have h1 := congrFun h' z
      rw [extConf_out _ hz] at h1
      have h2 : swapAt (f x) z (extConf f η) z = extConf f η (f x) := by simp [swapAt]
      rw [h2, hc.2.1] at h1
      exact absurd h1 (by simp)
    · exact ite_eq_right hc
  · simp only [hG, extConf_apply hf, extConf_swap hf, extVec_apply hf, holeSign_ext hf]

omit [InnerProductSpace ℝ H] in
lemma singletIn_extVec (hf : Function.Injective f) (ψ : TJConf V → H) (x u v : V) :
    singletIn (f u) (f v) (fun ζ : TJConf W => ζ (f x) = none) (extVec f ψ) =
      singletIn u v (fun η => η x = none) ψ := by
  refine sum_extState hf _ _ (fun ζ hζ => ?_) fun η => ?_
  · have h1 : swapAt (f u) (f v) ζ ∉ Set.range (extConf f) := by
      rintro ⟨η, h⟩
      refine hζ ⟨swapAt u v η, ?_⟩
      rw [← extConf_swap hf, h]
      funext z; simp [swapAt]
    rw [extVec_out ψ hζ, extVec_out ψ h1]; simp
  · simp only [extConf_apply hf, extConf_swap hf, extVec_apply hf]

end Extend

/-! ### A finite set of sites inside a large torus -/

section Region

variable {d : ℕ}

/-- A finite set of lattice sites lies in a cube about the origin. -/
lemma exists_coord_bound (S : Finset (Fin d → ℤ)) : ∃ m : ℕ, ∀ x ∈ S, ∀ j, |x j| ≤ m := by
  refine ⟨S.sup fun x => Finset.univ.sup fun j => (x j).natAbs, fun x hx j => ?_⟩
  have h1 : (x j).natAbs ≤ Finset.univ.sup fun j => (x j).natAbs :=
    Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ j)
  have h2 := h1.trans (Finset.le_sup (f := fun x : Fin d → ℤ => Finset.univ.sup fun j => (x j).natAbs) hx)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h2

variable {S : Finset (Fin d → ℤ)} {m L : ℕ}

/-- Reduction modulo `L` on `S`. -/
def regTor (S : Finset (Fin d → ℤ)) (L : ℕ) (x : {x // x ∈ S}) : Site d L := Plaquette.toTorus x.1

lemma regTor_inj (hS : ∀ x ∈ S, ∀ j, |x j| ≤ (m : ℤ)) (hL : 2 * m + 2 ≤ L) :
    Function.Injective (regTor S L) := by
  intro x y h
  refine Subtype.ext (funext fun j => coord_eq_of_toTorus_eq h ?_)
  have a := abs_le.mp (hS x.1 x.2 j)
  have b := abs_le.mp (hS y.1 y.2 j)
  rw [abs_lt]; omega

lemma regTor_step (hS : ∀ x ∈ S, ∀ j, |x j| ≤ (m : ℤ)) (hL : 2 * m + 2 ≤ L) (x y : {x // x ∈ S})
    (j : Fin d) : regTor S L y = regTor S L x + Pi.single j 1 ↔ y.1 = x.1 + Pi.single j 1 := by
  unfold regTor
  rw [← toTorus_add_single]
  refine ⟨fun h => funext fun k => coord_eq_of_toTorus_eq h ?_, fun h => by rw [h]⟩
  have a := abs_le.mp (hS x.1 x.2 k)
  have b := abs_le.mp (hS y.1 y.2 k)
  have c : (Pi.single j 1 : Fin d → ℤ) k = 0 ∨ (Pi.single j 1 : Fin d → ℤ) k = 1 := by
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  rw [Pi.add_apply, abs_lt]; omega

lemma regTor_adj (hS : ∀ x ∈ S, ∀ j, |x j| ≤ (m : ℤ)) (hL : 2 * m + 2 ≤ L) (x y : {x // x ∈ S}) :
    (torusGraph d L).Adj (regTor S L x) (regTor S L y) ↔ (regionGraph S).Adj x y := by
  change (regTor S L x ≠ regTor S L y ∧ ∃ j : Fin d, _ ∨ _) ↔ ∃ j : Fin d, _ ∨ _
  simp only [regTor_step hS hL]
  refine ⟨fun h => h.2, fun h => ⟨fun e => ?_, h⟩⟩
  have := regTor_inj hS hL e
  subst this
  exact (latGraph d).loopless.irrefl x.1 h

lemma regTor_near {b : ℕ} {x y : {x // x ∈ S}} (h : ∀ k, |y.1 k - x.1 k| ≤ b) :
    Near b (regTor S L x) (regTor S L y) := by
  refine ⟨fun k => y.1 k - x.1 k, h, ?_⟩
  funext k
  simp [regTor, Plaquette.toTorus]

/-- The kinetic form on the torus of a state with exactly `h` vacancies. -/
lemma kin_eq_of_supp [NeZero L] (hL : 3 ≤ L) (s : SignRule (Site d L)) {h : ℕ}
    {φ : TJConf (Site d L) → H} (hφ : SuppOn (fun η => (holes η).card = h) φ) :
    kin s (torusGraph d L) φ = qf (tjHopMat s (torusGraph d L)) φ + 2 * d * h * nsq φ := by
  rw [← kinetic_sos]
  congr 1
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  by_cases hz : (holes ζ).card = h
  · simp_rw [torus_degree d L hL]
    rw [Finset.sum_const, hz, nsmul_eq_mul]
    push_cast; ring
  · rw [hφ ζ hz]; simp

/-- A sum over the image of an injective map is at most the full sum. -/
lemma sum_comp_le {V W : Type*} [Fintype V] [Fintype W] {f : V → W} (hf : Function.Injective f)
    {F : W → ℝ} (hF : ∀ z, 0 ≤ F z) : ∑ x, F (f x) ≤ ∑ z, F z := by
  classical
  rw [← Finset.sum_image (f := F) (s := Finset.univ) (g := f) fun a _ b _ h => hf h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => hF z

/-- Lemma 3.1 on a finite set of lattice sites with any number of vacancies, every missing neighbour of a
vacancy costing one unit. -/
theorem region_transport (hd : 2 ≤ d) (S : Finset (Fin d → ℤ)) (s : SignRule {x // x ∈ S}) {b h : ℕ}
    (ψ : TJConf {x // x ∈ S} → H) (hb : 1 ≤ b) (hψ : SuppOn (fun η => (holes η).card = h) ψ) :
    ∑ x : {x // x ∈ S}, ∑ i : {x // x ∈ S}, ∑ j : {x // x ∈ S},
        (if (regionGraph S).Adj i j ∧ (∀ k, |i.1 k - x.1 k| ≤ b) ∧ (∀ k, |j.1 k - x.1 k| ≤ b) then
          singletIn i j (fun η => η x = none) ψ else 0) ≤
      plaqConst d * (b : ℝ) ^ (d + 2) *
        (qf (tjHopMat s (regionGraph S)) ψ + 2 * d * h * nsq ψ) := by
  classical
  obtain ⟨m, hS⟩ := exists_coord_bound S
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = 20 * (b + 2) + 2 * m + 2 := ⟨_, rfl⟩
  have hL0 : NeZero L := ⟨by omega⟩
  have hLm : 2 * m + 2 ≤ L := by omega
  have hinj : Function.Injective (regTor S L) := regTor_inj hS hLm
  have main := torus_transport hd (extSign (regTor S L) s) (extVec (regTor S L) ψ) hb (by omega)
  rw [kin_eq_of_supp (by omega) _ (supp_extVec hinj hψ),
    qf_hop_extVec hinj _ (torusGraph d L) (regTor_adj hS hLm), nsq_extVec hinj] at main
  refine le_trans ?_ main
  have t0 : ∀ x i j : Site d L, 0 ≤ (if (torusGraph d L).Adj i j ∧ Near b x i ∧ Near b x j then
      singletIn i j (fun η => η x = none) (extVec (regTor S L) ψ) else 0) := by
    intro x i j
    split_ifs
    · exact Finset.sum_nonneg fun η _ => by split_ifs <;> positivity
    · exact le_rfl
  refine le_trans (Finset.sum_le_sum fun x _ => ?_)
    (sum_comp_le hinj fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => t0 x i j)
  refine le_trans (Finset.sum_le_sum fun u _ => ?_)
    (sum_comp_le hinj fun i => Finset.sum_nonneg fun j _ => t0 _ i j)
  refine le_trans (Finset.sum_le_sum fun v _ => ?_) (sum_comp_le hinj fun j => t0 _ _ j)
  by_cases hc : (regionGraph S).Adj u v ∧ (∀ k, |u.1 k - x.1 k| ≤ b) ∧ (∀ k, |v.1 k - x.1 k| ≤ b)
  · rw [ite_eq_left hc,
      ite_eq_left ⟨(regTor_adj hS hLm u v).mpr hc.1, regTor_near hc.2.1, regTor_near hc.2.2⟩,
      singletIn_extVec hinj]
  · rw [ite_eq_right hc]
    exact t0 _ _ _

end Region

end HubbardCoexistence.Phys.OpenPlaquette
