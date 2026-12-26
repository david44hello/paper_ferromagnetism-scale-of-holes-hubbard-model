-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Body.TorQ
public import HubbardTexture.Limit.Defs

/-! # A box of the torus as a subset of `ℤ³` -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin (ip)

variable {L : ℕ} [NeZero L]

/-- The point `c + v` of the torus for `v ∈ ℤ³`. -/
def torCh (c : T3 L) (v : Z3) : T3 L := fun j => c j + ((v j : ℤ) : ZMod L)

/-- The integer points of the box `∏ [0, m_j)`. -/
def boxZ (m : Fin 3 → ℕ) : Finset Z3 := Fintype.piFinset fun j => Finset.Ico (0 : ℤ) (m j : ℤ)

private lemma eq_of_cast {L : ℕ} {p q : ℤ} (h : (p : ZMod L) = q) (h1 : p - q < L) (h2 : q - p < L) : p = q := by
  have h3 : (L : ℤ) ∣ q - p := (ZMod.intCast_eq_intCast_iff_dvd_sub p q L).1 h
  have h4 := Int.eq_zero_of_abs_lt_dvd h3 (abs_lt.2 ⟨by omega, by omega⟩)
  omega

private lemma stepZ_apply (s : ℕ) (a j : Fin 3) : stepZ s a j = if j = a then (s : ℤ) else 0 := by
  simp [stepZ, Pi.single_apply]

omit [NeZero L] in
private lemma torCh_step (c : T3 L) (v : Z3) (s : ℕ) (a : Fin 3) :
    torCh c (v + stepZ s a) = torCh c v + Pi.single a (s : ZMod L) := by
  funext j
  by_cases hj : j = a
  · subst hj
    simp [torCh, stepZ, add_assoc]
  · simp [torCh, stepZ, hj]

private lemma mem_boxZ {m : Fin 3 → ℕ} {v : Z3} : v ∈ boxZ m ↔ ∀ j, 0 ≤ v j ∧ v j < m j := by
  simp [boxZ, Fintype.mem_piFinset]

omit [NeZero L] in
private lemma torCh_eq {c : T3 L} {v v' : Z3} (h : torCh c v = torCh c v') (h1 : ∀ j, v j - v' j < L)
    (h2 : ∀ j, v' j - v j < L) : v = v' := by
  funext j
  have h3 : c j + ((v j : ℤ) : ZMod L) = c j + ((v' j : ℤ) : ZMod L) := congrFun h j
  exact eq_of_cast (add_left_cancel h3) (h1 j) (h2 j)

private lemma formP_zero (P : Matrix (Fin 2) (Fin 2) ℂ) : formP P 0 = 0 := by simp [formP, sq2]

open Classical in
/-- A window of the torus as a subset of `ℤ³`. -/
theorem latQ_le_torQ (c : T3 L) (m : Fin 3 → ℕ) (M : ℕ) (hm : ∀ j, m j ≤ M) (χ G : T3 L → Fin 2 → ℂ)
    (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ) (hP : ∀ v u, formP (P v) u ≤ formA (χ (torCh c v)) u)
    (hG : ∀ x, G x ≠ 0 → ∃ v ∈ boxZ m, x = torCh c v) (a : Fin 3) (s : ℕ) (hs : M + s ≤ L) :
    latQ P (fun v => if v ∈ boxZ m then G (torCh c v) else 0) a s ≤ torQ χ G a s := by
  obtain ⟨F, hF⟩ : ∃ F : Z3 → Fin 2 → ℂ, F = fun v => if v ∈ boxZ m then G (torCh c v) else 0 := ⟨_, rfl⟩
  have hFin : ∀ v, v ∈ boxZ m → F v = G (torCh c v) := fun v hv => by rw [hF]; exact ite_eq_left hv
  have hFout : ∀ v, v ∉ boxZ m → F v = 0 := fun v hv => by rw [hF]; exact ite_eq_right hv
  rw [← hF]
  obtain ⟨S, hS⟩ : ∃ S : Z3, S = stepZ s a := ⟨_, rfl⟩
  have hSj : ∀ j, 0 ≤ S j ∧ S j ≤ s := by
    intro j
    rw [hS, stepZ_apply]
    split_ifs <;> omega
  have hmj : ∀ j, (m j : ℤ) ≤ M := fun j => by exact_mod_cast hm j
  have hML : (M : ℤ) + s ≤ L := by exact_mod_cast hs
  obtain ⟨T, hT⟩ : ∃ T : Finset Z3, T = boxZ m ∪ (boxZ m).image fun v => v - S := ⟨_, rfl⟩
  have memT : ∀ v, v ∈ T ↔ v ∈ boxZ m ∨ v + S ∈ boxZ m := by
    intro v
    rw [hT, Finset.mem_union, Finset.mem_image]
    refine or_congr Iff.rfl ⟨?_, fun h => ⟨v + S, h, add_sub_cancel_right v S⟩⟩
    rintro ⟨w, hw, rfl⟩
    rwa [sub_add_cancel]
  -- the coordinates of the points of `T`
  have hTj : ∀ v ∈ T, ∀ j, -S j ≤ v j ∧ v j < m j := by
    intro v hv j
    rcases (memT v).1 hv with h | h
    · have h1 := mem_boxZ.1 h j
      have h2 := hSj j
      omega
    · have h1 := mem_boxZ.1 h j
      rw [Pi.add_apply] at h1
      have h2 := hSj j
      omega
  have hF1 : ∀ v ∈ T, F v = G (torCh c v) := by
    intro v hv
    by_cases hvb : v ∈ boxZ m
    · exact hFin v hvb
    · rw [hFout v hvb]
      by_contra hne
      obtain ⟨v', hv', he⟩ := hG (torCh c v) fun h => hne h.symm
      refine hvb ?_
      have : v = v' := torCh_eq he (fun j => ?_) fun j => ?_
      · rw [this]; exact hv'
      · have h1 := hTj v hv j
        have h2 := mem_boxZ.1 hv' j
        have h3 := hmj j
        omega
      · have h1 := hTj v hv j
        have h2 := mem_boxZ.1 hv' j
        have h3 := hmj j
        have h4 := hSj j
        omega
  have hF2 : ∀ v ∈ T, F (v + S) = G (torCh c (v + S)) := by
    intro v hv
    by_cases hvb : v + S ∈ boxZ m
    · exact hFin _ hvb
    · rw [hFout _ hvb]
      by_contra hne
      obtain ⟨v', hv', he⟩ := hG (torCh c (v + S)) fun h => hne h.symm
      refine hvb ?_
      have : v + S = v' := torCh_eq he (fun j => ?_) fun j => ?_
      · rw [this]; exact hv'
      · have h1 := hTj v hv j
        have h2 := mem_boxZ.1 hv' j
        have h3 := hmj j
        have h4 := hSj j
        rw [Pi.add_apply]
        omega
      · have h1 := hTj v hv j
        have h2 := mem_boxZ.1 hv' j
        have h3 := hmj j
        have h4 := hSj j
        rw [Pi.add_apply]
        omega
  have hinj : ∀ v ∈ T, ∀ v' ∈ T, torCh c v = torCh c v' → v = v' := by
    intro v hv v' hv' he
    refine torCh_eq he (fun j => ?_) fun j => ?_
    all_goals
      have h1 := hTj v hv j
      have h2 := hTj v' hv' j
      have h3 := hmj j
      have h4 := hSj j
      omega
  unfold latQ torQ
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← hS, tsum_eq_sum (s := T) (fun v hv => by
    have h1 : v ∉ boxZ m := fun h => hv ((memT v).2 (Or.inl h))
    have h2 : v + S ∉ boxZ m := fun h => hv ((memT v).2 (Or.inr h))
    rw [hFout _ h1, hFout _ h2, sub_zero, formP_zero, formP_zero, add_zero])]
  obtain ⟨g, hg⟩ : ∃ g : T3 L → ℝ, ∀ x, g x = formA (χ x) (G (x + Pi.single a (s : ZMod L)) - G x) +
    formA (χ (x + Pi.single a (s : ZMod L))) (G (x + Pi.single a (s : ZMod L)) - G x) := ⟨_, fun _ => rfl⟩
  have hg0 : ∀ x, 0 ≤ g x := fun x => by rw [hg]; exact add_nonneg (formA_nonneg _ _) (formA_nonneg _ _)
  simp only [← hg]
  calc _ ≤ ∑ v ∈ T, g (torCh c v) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have h1 : torCh c (v + S) = torCh c v + Pi.single a (s : ZMod L) := by rw [hS]; exact torCh_step c v s a
        rw [hF1 v hv, hF2 v hv, hg, h1]
        refine add_le_add (hP _ _) ?_
        rw [← h1]
        exact hP _ _
    _ = ∑ x ∈ T.image (torCh c), g x := (Finset.sum_image fun v hv v' hv' h => hinj v hv v' hv' h).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hg0 x

end HubbardTexture
