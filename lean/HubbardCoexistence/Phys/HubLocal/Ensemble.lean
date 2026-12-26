-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.HubLocal.Form
public import HubbardCoexistence.Phys.HubLocal.Fill
import Mathlib

/-!
# The projected ensemble of a vector on tagged configurations

One projected vector for every value of the register. Forms of the ensemble are forms of the original
vector, and the window matrices of the ensemble are matrix elements of the window operators up to the
probability of a doubly occupied site in the window.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.HubLocal

open Compare
open scoped BigOperators InnerProductSpace

/-! ### Pushforward of complex vectors -/

section Push

variable {κ κ' : Type*} [Fintype κ] [Fintype κ'] [DecidableEq κ']

lemma sum_mul_push (a : κ' → ℂ) (f : κ → κ') (v : κ → ℂ) :
    ∑ η, a η * push f v η = ∑ c, a (f c) * v c := by
  unfold push
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (f c)]
  · simp
  · intro η _ hη; simp [Ne.symm hη]
  · simp

omit [Fintype κ'] in
lemma conj_push (f : κ → κ') (v : κ → ℂ) (η : κ') :
    starRingEnd ℂ (push f v η) = push f (fun c => starRingEnd ℂ (v c)) η := by
  unfold push
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

lemma cf_push (A : Matrix κ' κ' ℝ) (f : κ → κ') (v : κ → ℂ) :
    cf A (push f v) = ∑ c', ∑ c, (A (f c') (f c) : ℂ) * (starRingEnd ℂ (v c') * v c) := by
  have h1 : cf A (push f v) = ∑ η', (∑ c, (A η' (f c) : ℂ) * v c) * push f (fun c => starRingEnd ℂ (v c)) η' := by
    unfold cf
    refine Finset.sum_congr rfl fun η' _ => ?_
    rw [← sum_mul_push (fun η => (A η' η : ℂ)) f v, ← conj_push, Finset.sum_mul]
    exact Finset.sum_congr rfl fun η _ => by ring
  rw [h1, sum_mul_push (fun η' => ∑ c, (A η' (f c) : ℂ) * v c) f]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

end Push

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The ensemble -/

/-- The projected vector for the value `T` of the register. -/
def ens (g : TJConf V → ℝ) (X : TagConf V → ℂ) (T : Conf V) : TJConf V → ℂ :=
  push fillC fun c => if regC c = T then (sgnC g c : ℂ) * X c else 0

/-- Pullback of a matrix on projected configurations. -/
def pullM (g : TJConf V → ℝ) (A : Matrix (TJConf V) (TJConf V) ℝ) : Matrix (TagConf V) (TagConf V) ℝ :=
  fun c' c => if regC c' = regC c then sgnC g c' * sgnC g c * A (fillC c') (fillC c) else 0

lemma sum_cf_ens (g : TJConf V → ℝ) (A : Matrix (TJConf V) (TJConf V) ℝ) (X : TagConf V → ℂ) :
    ∑ T, cf A (ens g X T) = cf (pullM g A) X := by
  unfold ens
  simp_rw [cf_push]
  unfold cf
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (regC c')]
  · unfold pullM
    by_cases h : regC c' = regC c
    · rw [ite_eq_left rfl, ite_eq_left h.symm, ite_eq_left h]
      rw [map_mul, Complex.conj_ofReal]
      push_cast; ring
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
      simp
  · intro T _ hT
    rw [ite_eq_right (Ne.symm hT)]; simp
  · simp

lemma sum_qf_ens (g : TJConf V → ℝ) (A : TJConf V → TJConf V → ℝ) (X : TagConf V → ℂ) :
    ∑ T, qf A (ens g X T) = qf (pullM g A) (reV X) + qf (pullM g A) (imV X) := by
  have h1 := congrArg Complex.re (sum_cf_ens g A X)
  rw [Complex.re_sum] at h1
  have h2 : ∀ T, (cf (A : Matrix _ _ ℝ) (ens g X T)).re = qf A (ens g X T) := fun T => cf_re _ _
  have h3 : (cf (pullM g A) X).re = qf (pullM g A) X := cf_re _ _
  rw [Finset.sum_congr rfl fun T _ => h2 T, h3] at h1
  exact h1.trans (qf_reim _ _)

variable {G : SimpleGraph V} {g : TJConf V → ℝ}

lemma ens_support {X : TagConf V → ℂ} {T : Conf V} {η : TJConf V} (h : ens g X T η ≠ 0) :
    ∃ c, fillC c = η ∧ regC c = T ∧ X c ≠ 0 := by
  by_contra hn
  push Not at hn
  apply h
  unfold ens push
  refine Finset.sum_eq_zero fun c _ => ?_
  change (if fillC c = η then (if regC c = T then (sgnC g c : ℂ) * X c else 0) else 0) = 0
  split_ifs with h1 h2
  · rw [hn c h1 h2, mul_zero]
  · rfl
  · rfl

/-- Weights of the ensemble. -/
lemma sum_weight_ens (hg : IsLocalGauge G g) (w : TJConf V → ℝ) {X : TagConf V → ℂ}
    (hX : SuppOn (fun c => c.1 = ∅) X) :
    ∑ T, ∑ η, w η * ‖ens g X T η‖ ^ 2 = ∑ c, w (fillC c) * ‖X c‖ ^ 2 := by
  have h1 : ∀ T, ∑ η, w η * ‖ens g X T η‖ ^ 2 =
      qf (fun η' η => if η' = η then w η else 0) (ens g X T) := fun T => (qf_diag w _).symm
  have h2 : ∀ c, w (fillC c) * ‖X c‖ ^ 2 = w (fillC c) * reV X c ^ 2 + w (fillC c) * imV X c ^ 2 := by
    intro c
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [reV, imV]
    ring
  have h3 : ∀ χ : TagConf V → ℝ, SuppOn (fun c => c.1 = ∅) χ →
      qf (pullM g fun η' η => if η' = η then w η else 0) χ = ∑ c, w (fillC c) * χ c ^ 2 := by
    intro χ hχ
    have : qf (pullM g fun η' η => if η' = η then w η else 0) χ =
        qf (fun c' c => if c' = c then w (fillC c) else 0) χ := by
      refine qf_congr_supp hχ fun c' c hc' hc => ?_
      unfold pullM
      beta_reduce
      by_cases h : c' = c
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, sgnC_sq hg, one_mul]
      · rw [ite_eq_right h]
        by_cases h4 : regC c' = regC c
        · have h5 : fillC c' ≠ fillC c := fun h5 => h (conf_ext (hc'.trans hc.symm) h5 h4)
          rw [ite_eq_left h4, ite_eq_right h5, mul_zero]
        · rw [ite_eq_right h4]
    rw [this, qf_diag fun c => w (fillC c)]
    simp only [Real.norm_eq_abs, sq_abs]
  simp_rw [h1, h2]
  rw [sum_qf_ens, h3 _ fun c hc => by simp [reV, hX c hc], h3 _ fun c hc => by simp [imV, hX c hc],
    Finset.sum_add_distrib]

/-! ### Window matrices -/

section Windows

variable {ι : Type*} (z : ι → V) (τ σ : ι → Fin 2)

/-- Matrix of the operator that replaces the spins `σ` at the sites `z` through the map `pl`. -/
def placeM (σ : ι → Fin 2) (pl : TJConf V → TJConf V) : Matrix (TJConf V) (TJConf V) ℝ := by
  classical
  exact fun η' η => if (∀ i, η (z i) = some (σ i)) ∧ η' = pl η then 1 else 0

/-- The part of the pulled back window matrix with a doubly occupied site in the window. -/
def errM (g : TJConf V → ℝ) (pl : TJConf V → TJConf V) : Matrix (TagConf V) (TagConf V) ℝ := by
  classical
  exact fun c' c => if c'.1 = ∅ ∧ c.1 = ∅ ∧ ∃ i, z i ∈ doubSet c.2 then pullM g (placeM z σ pl) c' c else 0

variable {z τ σ} {pl : TJConf V → TJConf V}

lemma errM_pos {c' c : TagConf V} (h : c'.1 = ∅ ∧ c.1 = ∅ ∧ ∃ i, z i ∈ doubSet c.2) :
    errM z σ g pl c' c = pullM g (placeM z σ pl) c' c := by
  unfold errM; exact ite_eq_left h

lemma errM_neg {c' c : TagConf V} (h : ¬(c'.1 = ∅ ∧ c.1 = ∅ ∧ ∃ i, z i ∈ doubSet c.2)) :
    errM z σ g pl c' c = 0 := by
  unfold errM; exact ite_eq_right h

lemma pullM_placeM_of {c' c : TagConf V} (h1 : regC c' = regC c) (h2 : ∀ i, fillC c (z i) = some (σ i))
    (h3 : fillC c' = pl (fillC c)) : pullM g (placeM z σ pl) c' c = sgnC g c' * sgnC g c := by
  unfold pullM placeM
  rw [ite_eq_left h1, ite_eq_left ⟨h2, h3⟩, mul_one]

lemma pullM_placeM_ne_zero {c' c : TagConf V} (h : pullM g (placeM z σ pl) c' c ≠ 0) :
    regC c' = regC c ∧ (∀ i, fillC c (z i) = some (σ i)) ∧ fillC c' = pl (fillC c) := by
  classical
  unfold pullM placeM at h
  by_cases h1 : regC c' = regC c
  · rw [ite_eq_left h1] at h
    by_cases h2 : (∀ i, fillC c (z i) = some (σ i)) ∧ fillC c' = pl (fillC c)
    · exact ⟨h1, h2⟩
    · rw [ite_eq_right h2, mul_zero] at h
      exact absurd rfl h
  · rw [ite_eq_right h1] at h
    exact absurd rfl h

lemma pullM_place (hg : IsLocalGauge G g) (hz : Function.Injective z) {l : List ι} (hl : l.Nodup)
    (hall : ∀ i, i ∈ l) (hpl1 : ∀ η i, pl η (z i) = some (τ i))
    (hpl2 : ∀ η w, (∀ i, w ≠ z i) → pl η w = η w) {c' c : TagConf V} (hc' : c'.1 = ∅) (hc : c.1 = ∅) :
    winM (stdSign (V × Fin 2)) z τ σ l c' c =
      pullM g (placeM z σ pl) c' c - errM z σ g pl c' c := by
  have hW : winM (stdSign (V × Fin 2)) z τ σ l c' c =
      if (∀ i ∈ l, Single (z i) (σ i) c.2) ∧ c' = winF z τ σ l c then
        sgnC g (winF z τ σ l c) * sgnC g c else 0 := by
    rw [winM_eq z τ σ hg (List.Nodup.map hz hl), Rot.pm_apply]
  rw [hW]
  by_cases hD : ∃ i, z i ∈ doubSet c.2
  · rw [errM_pos ⟨hc', hc, hD⟩, sub_self]
    refine ite_eq_right ?_
    rintro ⟨h, _⟩
    obtain ⟨i, hi⟩ := hD
    exact (h i (hall i)).2 ((mem_doubSet (σ i)).mp hi).2
  rw [errM_neg fun h => hD h.2.2, sub_zero]
  have hreg : ∀ i ρ, (z i, ρ) ∉ regC c := fun i ρ h => hD ⟨i, (mem_regC.mp h).2⟩
  have hcond : (∀ i ∈ l, Single (z i) (σ i) c.2) ↔ ∀ i, fillC c (z i) = some (σ i) :=
    ⟨fun h i => (single_iff.mp (h i (hall i))).1, fun h i _ => single_iff.mpr ⟨h i, hreg i⟩⟩
  have hspec : (∀ i ∈ l, Single (z i) (σ i) c.2) →
      regC (winF z τ σ l c) = regC c ∧ fillC (winF z τ σ l c) = pl (fillC c) := by
    intro h
    obtain ⟨h1, h2, h3⟩ := winF_spec z τ σ (List.Nodup.map hz hl) h
    refine ⟨h1, funext fun w => ?_⟩
    by_cases hw : ∃ i, w = z i
    · obtain ⟨i, rfl⟩ := hw
      rw [h2 i (hall i), hpl1]
    · push Not at hw
      rw [h3 w fun i _ => hw i, hpl2 _ w hw]
  by_cases h : (∀ i ∈ l, Single (z i) (σ i) c.2) ∧ c' = winF z τ σ l c
  · obtain ⟨h1, h2⟩ := hspec h.1
    rw [ite_eq_left h, ← h.2]
    rw [← h.2] at h1 h2
    exact (pullM_placeM_of h1 (hcond.mp h.1) h2).symm
  · rw [ite_eq_right h]
    by_contra h0
    obtain ⟨h1, h2, h3⟩ := pullM_placeM_ne_zero (Ne.symm h0)
    have h4 := hcond.mpr h2
    obtain ⟨h5, h6⟩ := hspec h4
    exact h ⟨h4, conf_ext (hc'.trans (hc.symm.trans (winF_fst z τ σ l c).symm)) (h3.trans h6.symm)
      (h1.trans h5.symm)⟩

lemma errM_ne_zero {c' c : TagConf V} (h : errM z σ g pl c' c ≠ 0) :
    (c'.1 = ∅ ∧ c.1 = ∅ ∧ ∃ i, z i ∈ doubSet c.2) ∧ regC c' = regC c ∧
      (∀ i, fillC c (z i) = some (σ i)) ∧ fillC c' = pl (fillC c) := by
  by_cases h1 : c'.1 = ∅ ∧ c.1 = ∅ ∧ ∃ i, z i ∈ doubSet c.2
  · rw [errM_pos h1] at h
    exact ⟨h1, pullM_placeM_ne_zero h⟩
  · exact absurd (errM_neg h1) h

lemma abs_errM_le (hg : IsLocalGauge G g) (c' c : TagConf V) : |errM z σ g pl c' c| ≤ 1 := by
  by_cases h : errM z σ g pl c' c = 0
  · rw [h, abs_zero]; exact zero_le_one
  · obtain ⟨h1, h2, h3, h4⟩ := errM_ne_zero h
    rw [errM_pos h1, pullM_placeM_of h2 h3 h4, abs_mul, abs_sgnC hg, abs_sgnC hg, one_mul]

open Classical in
lemma norm_cf_errM_le (hg : IsLocalGauge G g) (hpl2 : ∀ η w, (∀ i, w ≠ z i) → pl η w = η w)
    (X : TagConf V → ℂ) :
    ‖cf (errM z σ g pl) X‖ ≤ ∑ c, if (∃ i, z i ∈ doubSet c.2) then ‖X c‖ ^ 2 else 0 := by
  have hD : ∀ {c' c : TagConf V}, regC c' = regC c → doubSet c'.2 = doubSet c.2 := by
    intro c' c h
    ext w
    have h1 := mem_regC (c := c') (z := w) (ρ := 1)
    have h2 := mem_regC (c := c) (z := w) (ρ := 1)
    rw [h] at h1
    simpa using h1.symm.trans h2
  refine norm_cf_le_of_injective _ _ (abs_errM_le hg) ?_ ?_ ?_ X
  · intro c' c h
    obtain ⟨⟨_, _, h1⟩, h2, _⟩ := errM_ne_zero h
    exact ⟨by rw [hD h2]; exact h1, h1⟩
  · intro c' c d h h'
    obtain ⟨⟨_, h1, _⟩, h2, h3, h4⟩ := errM_ne_zero h
    obtain ⟨⟨_, h1', _⟩, h2', h3', h4'⟩ := errM_ne_zero h'
    refine conf_ext (h1.trans h1'.symm) ?_ (h2.symm.trans h2')
    funext w
    by_cases hw : ∃ i, w = z i
    · obtain ⟨i, rfl⟩ := hw
      rw [h3, h3']
    · push Not at hw
      rw [← hpl2 (fillC c) w hw, ← hpl2 (fillC d) w hw, ← h4, ← h4']
  · intro c' d c h h'
    obtain ⟨⟨h1, _, _⟩, h2, _, h4⟩ := errM_ne_zero h
    obtain ⟨⟨h1', _, _⟩, h2', _, h4'⟩ := errM_ne_zero h'
    exact conf_ext (h1.trans h1'.symm) (h4.trans h4'.symm) (h2.trans h2'.symm)

open Classical in
/-- The window matrix elements of a vector without marks and of its projected ensemble. -/
theorem norm_window_sub_le (hg : IsLocalGauge G g) (hz : Function.Injective z) {l : List ι}
    (hl : l.Nodup) (hall : ∀ i, i ∈ l) (hpl1 : ∀ η i, pl η (z i) = some (τ i))
    (hpl2 : ∀ η w, (∀ i, w ≠ z i) → pl η w = η w) {X : TagConf V → ℂ}
    (hX : SuppOn (fun c => c.1 = ∅) X) :
    ‖cf (winM (stdSign (V × Fin 2)) z τ σ l) X - ∑ T, cf (placeM z σ pl) (ens g X T)‖ ≤
      ∑ c, if (∃ i, z i ∈ doubSet c.2) then ‖X c‖ ^ 2 else 0 := by
  have h1 : cf (winM (stdSign (V × Fin 2)) z τ σ l) X =
      cf (pullM g (placeM z σ pl) - errM z σ g pl) X :=
    cf_congr_supp hX fun c' c hc' hc => pullM_place hg hz hl hall hpl1 hpl2 hc' hc
  rw [h1, cf_sub, sum_cf_ens, sub_sub_cancel_left, norm_neg]
  exact norm_cf_errM_le hg hpl2 X

end Windows

end HubbardCoexistence.Phys.HubLocal
