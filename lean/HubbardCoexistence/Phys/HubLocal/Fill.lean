-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.HubLocal.Window
public import HubbardCoexistence.Phys.LocalGauge
public import HubbardCoexistence.Phys.Compare.Density
import Mathlib

/-!
# Window operators after the defects are filled

Every empty site becomes a vacancy, every doubly occupied site a single up spin, and the register keeps the
doubly occupied sites. A change of one spin on a singly occupied site is a change of one spin of the filled
configuration, with the sign of the local gauge.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.HubLocal

open Compare
open scoped BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The filled configuration. -/
def fillC (c : TagConf V) : TJConf V := tagFill (markAll c)

/-- The register. -/
def regC (c : TagConf V) : Conf V := tagReg (markAll c)

/-- The sign of the filling map. -/
def sgnC (g : TJConf V → ℝ) (c : TagConf V) : ℝ := pullSign (stdSign (V × Fin 2)) g (markAll c)

lemma markAll_ext {c d : TagConf V} (h1 : fillC c = fillC d) (h2 : regC c = regC d) : c.2 = d.2 := by
  have h : markAll c = markAll d := tagConf_ext h1 h2
  have h' : (markAll c).2 = (markAll d).2 := congrArg Prod.snd h
  exact h'

lemma conf_ext {c d : TagConf V} (h0 : c.1 = d.1) (h1 : fillC c = fillC d) (h2 : regC c = regC d) :
    c = d := Prod.ext h0 (markAll_ext h1 h2)

lemma holes_fillC (c : TagConf V) : holes (fillC c) = empties c.2 := holes_tagFill _

lemma mem_regC {c : TagConf V} {z : V} {ρ : Fin 2} : (z, ρ) ∈ regC c ↔ ρ = 1 ∧ z ∈ doubSet c.2 := by
  have h1 : (z, ρ) ∈ regC c ↔ ¬(tagFill (markAll c) z = some ρ ↔ (z, ρ) ∈ c.2) := mem_tagReg
  rw [h1, mem_doubSet 0]
  unfold tagFill markAll
  simp only [mem_empties 0]
  by_cases h2 : (z, (0 : Fin 2)) ∈ c.2 <;> by_cases h3 : (z, (1 : Fin 2)) ∈ c.2 <;>
    fin_cases ρ <;> simp [h2, h3]

lemma card_regC (c : TagConf V) : (regC c).card = doublons c.2 := by
  have h : regC c = (doubSet c.2).image fun z => (z, (1 : Fin 2)) := by
    ext ⟨z, ρ⟩
    rw [mem_regC]
    simp only [Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨z, h, rfl, rfl⟩
    · rintro ⟨_, h, rfl, rfl⟩; exact ⟨rfl, h⟩
  rw [h, Finset.card_image_of_injective _ fun a b h => (Prod.ext_iff.mp h).1]
  rfl

lemma single_iff {c : TagConf V} {z : V} {σ : Fin 2} :
    Single z σ c.2 ↔ fillC c z = some σ ∧ ∀ ρ, (z, ρ) ∉ regC c := by
  constructor
  · intro h
    exact tagFill_single (c := markAll c) (fun h' => ((mem_empties σ).mp h').1 h.1) h.1 h.2
  · rintro ⟨h1, h2⟩
    refine ⟨(mem_of_notMem_tagReg (c := markAll c) (h2 σ)).mpr h1, fun h => ?_⟩
    have h3 := (mem_of_notMem_tagReg (c := markAll c) (h2 (1 - σ))).mp h
    have h4 : some σ = some (1 - σ) := h1.symm.trans h3
    exact fin2_ne σ (Option.some.inj h4).symm

lemma emb_update {η : TJConf V} {z : V} {τ σ : Fin 2} (h : η z = some σ) :
    emb (Function.update η z (some τ)) = hopTo (z, τ) (z, σ) (emb η) := by
  ext ⟨w, ρ⟩
  rw [Compare.mem_emb, Rot.mem_hopTo, Compare.mem_emb]
  by_cases hw : w = z
  · subst hw
    simp only [Function.update_self, Prod.mk.injEq, true_and, h, Option.some.injEq, ne_eq]
    constructor
    · intro h'; exact Or.inl h'.symm
    · rintro (h' | ⟨h1, h2⟩)
      · exact h'.symm
      · exact absurd h2.symm h1
  · simp [hw]

lemma flip_step {c : TagConf V} {z : V} {τ σ : Fin 2} (h : Single z σ c.2) :
    fillC (flipMap z τ σ c) = Function.update (fillC c) z (some τ) ∧
      regC (flipMap z τ σ c) = regC c := by
  obtain ⟨h1, h2⟩ := single_iff.mp h
  refine fill_reg_of_build (c := markAll c) (c' := markAll (flipMap z τ σ c)) ?_ ?_ fun w => ?_
  · ext w
    change w ∈ empties (hopTo (z, τ) (z, σ) c.2) ↔ _
    rw [Compare.mem_holes]
    by_cases hw : w = z
    · subst hw
      have h3 := single_flip (τ := τ) h
      simp only [Function.update_self, reduceCtorEq, iff_false]
      exact fun h4 => ((mem_empties τ).mp h4).1 h3.1
    · rw [Function.update_of_ne hw, ← Compare.mem_holes, holes_fillC, mem_empties 0, mem_empties 0]
      simp [Rot.mem_hopTo, hw]
  · change hopTo (z, τ) (z, σ) c.2 = _
    have h3 : hopTo (z, τ) (z, σ) (symmDiff (emb (fillC c)) (regC c)) =
        symmDiff (hopTo (z, τ) (z, σ) (emb (fillC c))) (regC c) := hopTo_symmDiff (h2 τ) (h2 σ)
    have h4 : c.2 = symmDiff (emb (fillC c)) (regC c) := snd_eq (markAll c)
    rw [emb_update h1]
    conv_lhs => rw [h4]
    exact h3
  · by_cases hw : w = z
    · subst hw; exact Or.inr h2
    · exact Or.inl (Function.update_of_ne hw _ _)

variable {G : SimpleGraph V} {g : TJConf V → ℝ}

lemma vacGauge_of_local (hg : IsLocalGauge G g) : VacGauge (stdSign (V × Fin 2)) (stdSign V) G g :=
  ⟨hg.sq_one, hg.hop, hg.exchange⟩

lemma sgnC_sq (hg : IsLocalGauge G g) (c : TagConf V) : sgnC g c * sgnC g c = 1 :=
  pullSign_sq (vacGauge_of_local hg) _

lemma abs_sgnC (hg : IsLocalGauge G g) (c : TagConf V) : |sgnC g c| = 1 := by
  rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, sq, sgnC_sq hg, one_pow]

lemma amp_step (hg : IsLocalGauge G g) {c : TagConf V} {z : V} {τ σ : Fin 2} (h : Single z σ c.2) :
    hopAmp (stdSign (V × Fin 2)) (z, τ) (z, σ) c.2 = sgnC g (flipMap z τ σ c) * sgnC g c := by
  by_cases hτ : τ = σ
  · subst hτ
    have : flipMap z τ τ c = c := Prod.ext rfl (hopTo_self h.1)
    rw [this, hopAmp_self, sgnC_sq hg]
  obtain ⟨h1, h2⟩ := single_iff.mp h
  obtain ⟨h3, h4⟩ := flip_step (τ := τ) h
  have e : symmDiff c.2 (regC c) = emb (fillC c) := by
    have := snd_eq (markAll c)
    change c.2 = symmDiff (emb (fillC c)) (regC c) at this
    conv_lhs => rw [this]
    rw [symmDiff_symmDiff_cancel_right]
  rw [hopAmp_flip (stdSign (V × Fin 2)) (T := regC c) h.1 (h.notMem hτ) (h2 σ), e,
    hg.spin z (fillC c) τ σ h1 (Ne.symm hτ)]
  change _ = (g (fillC (flipMap z τ σ c)) * flipGauge (stdSign (V × Fin 2)) (regC (flipMap z τ σ c))
    (hopTo (z, τ) (z, σ) c.2)) * (g (fillC c) * flipGauge (stdSign (V × Fin 2)) (regC c) c.2)
  rw [h3, h4]
  ring

/-! ### Products -/

section Products

variable {ι : Type*} (z : ι → V) (τ σ : ι → Fin 2)

/-- Change the spins at all sites of the list. -/
def winF (l : List ι) (c : TagConf V) : TagConf V := l.foldr (fun i d => flipMap (z i) (τ i) (σ i) d) c

omit [Fintype V] in
lemma winF_fst (l : List ι) (c : TagConf V) : (winF z τ σ l c).1 = c.1 := by
  induction l with
  | nil => rfl
  | cons i l ih => exact ih

omit [Fintype V] in
lemma winF_single {l : List ι} {c : TagConf V} {w : V} (hw : ∀ i ∈ l, w ≠ z i) (ρ : Fin 2) :
    Single w ρ (winF z τ σ l c).2 ↔ Single w ρ c.2 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h1 := hw i List.mem_cons_self
    refine Iff.trans ?_ (ih fun j hj => hw j (List.mem_cons_of_mem _ hj))
    exact single_hopTo_of_ne h1 h1

lemma winF_spec {l : List ι} (hl : (l.map z).Nodup) {c : TagConf V}
    (hc : ∀ i ∈ l, Single (z i) (σ i) c.2) :
    regC (winF z τ σ l c) = regC c ∧ (∀ i ∈ l, fillC (winF z τ σ l c) (z i) = some (τ i)) ∧
      ∀ w, (∀ i ∈ l, w ≠ z i) → fillC (winF z τ σ l c) w = fillC c w := by
  induction l with
  | nil => exact ⟨rfl, by simp, fun _ _ => rfl⟩
  | cons i l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    obtain ⟨h1, h2, h3⟩ := ih hl.2 fun j hj => hc j (List.mem_cons_of_mem _ hj)
    have hi : ∀ j ∈ l, z i ≠ z j := fun j hj h => hl.1 (h ▸ List.mem_map_of_mem hj)
    have hs : Single (z i) (σ i) (winF z τ σ l c).2 :=
      (winF_single z τ σ hi _).mpr (hc i List.mem_cons_self)
    obtain ⟨h4, h5⟩ := flip_step (τ := τ i) hs
    have e : winF z τ σ (i :: l) c = flipMap (z i) (τ i) (σ i) (winF z τ σ l c) := rfl
    rw [e, h4, h5]
    refine ⟨h1, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · simp
      · rw [Function.update_of_ne (hi j hj).symm, h2 j hj]
    · intro w hw
      rw [Function.update_of_ne (hw i List.mem_cons_self), h3 w fun j hj => hw j (List.mem_cons_of_mem _ hj)]

lemma winM_eq (hg : IsLocalGauge G g) {l : List ι} (hl : (l.map z).Nodup) :
    winM (stdSign (V × Fin 2)) z τ σ l = Rot.pm (fun c => ∀ i ∈ l, Single (z i) (σ i) c.2)
      (winF z τ σ l) fun c => sgnC g (winF z τ σ l c) * sgnC g c := by
  induction l with
  | nil =>
    ext c' c
    rw [Rot.pm_apply]
    simp only [winM, List.map_nil, List.prod_nil, List.not_mem_nil, false_implies, implies_true, true_and,
      winF, List.foldr_nil, sgnC_sq hg, Matrix.one_apply]
  | cons i l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    have hi : ∀ j ∈ l, z i ≠ z j := fun j hj h => hl.1 (h ▸ List.mem_map_of_mem hj)
    have e : winM (stdSign (V × Fin 2)) z τ σ (i :: l) =
        siteM (stdSign (V × Fin 2)) (z i) (τ i) (σ i) * winM (stdSign (V × Fin 2)) z τ σ l := by
      simp [winM]
    rw [e, ih hl.2, siteM, Rot.pm_mul]
    refine Rot.pm_congr (fun c => ?_) (fun c _ => rfl) fun c hc => ?_
    · rw [winF_single z τ σ hi, List.forall_mem_cons, and_comm]
    · rw [amp_step hg hc.2]
      change sgnC g (winF z τ σ (i :: l) c) * sgnC g (winF z τ σ l c) *
        (sgnC g (winF z τ σ l c) * sgnC g c) = _
      linear_combination (sgnC g (winF z τ σ (i :: l) c) * sgnC g c) * sgnC_sq hg (winF z τ σ l c)

end Products

end HubbardCoexistence.Phys.HubLocal
