-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Kinetic
public import HubbardCoexistence.Phys.Gauge.Signs
public import HubbardCoexistence.Phys.Gauge.Vacancy
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Changes of sign rule and the vacancy gauge -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any two sign rules differ by a diagonal gauge transformation. -/
theorem hopAmp_gauge {ι : Type*} [Fintype ι] [DecidableEq ι] (s s' : SignRule ι) :
    ∃ g : Finset ι → ℝ, (∀ S, g S * g S = 1) ∧
      ∀ a b S, b ∈ S → a ∉ S → hopAmp s' a b S = g (hopTo a b S) * g S * hopAmp s a b S :=
  exists_hopGauge s s'

/-- The same for vacancy signs. -/
theorem holeSign_gauge (s s' : SignRule V) :
    ∃ g : TJConf V → ℝ, (∀ η, g η * g η = 1) ∧ (∀ η η', holes η = holes η' → g η = g η') ∧
      ∀ x y η, η x = none → η y ≠ none →
        holeSign s' x y η = g (swapAt x y η) * g η * holeSign s x y η := by
  obtain ⟨g, hg, hhop⟩ := exists_hopGauge s s'
  refine ⟨fun η => g (holes η), fun η => hg _, fun η η' h => congrArg g h, fun x y η hx hy => ?_⟩
  change _ = g (holes (swapAt x y η)) * g (holes η) * _
  rw [holeSign_eq_hopAmp, holeSign_eq_hopAmp, holes_swapAt_hop hx hy]
  exact hhop y x _ ((mem_holes _ _).mpr hx) fun h => hy ((mem_holes _ _).mp h)

/-- The vacancy gauge of Section 2 on a bipartite graph. -/
theorem vacancy_gauge (G : SimpleGraph V) [DecidableRel G.Adj] (hb : Bipartite G)
    (s : SignRule (V × Fin 2)) (s' : SignRule V) :
    ∃ g : TJConf V → ℝ, (∀ η, g η * g η = 1) ∧
      (∀ x y η σ, G.Adj x y → η x = none → η y = some σ →
        hopAmp s (x, σ) (y, σ) (emb η) = g (swapAt x y η) * g η * holeSign s' x y η) ∧
      (∀ x y η σ τ, G.Adj x y → η x = some τ → η y = some σ → τ ≠ σ →
        hopAmp s (y, τ) (x, τ) (hopTo (x, σ) (y, σ) (emb η)) * hopAmp s (x, σ) (y, σ) (emb η) =
          -(g (swapAt x y η) * g η)) :=
  exists_vacancyGauge G hb s s'

/-! ### Symmetry of the matrices -/

section Symmetry

omit [Fintype V] in
/-- One hop term of the Hubbard matrix read backwards. -/
theorem hopTerm_reverse (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]
    (S' S : Conf V) (x y : V) (σ : Fin 2) :
    (if G.Adj x y ∧ (y, σ) ∈ S ∧ (x, σ) ∉ S ∧ S' = hopTo (x, σ) (y, σ) S
      then hopAmp s (x, σ) (y, σ) S else 0) =
    if G.Adj y x ∧ (x, σ) ∈ S' ∧ (y, σ) ∉ S' ∧ S = hopTo (y, σ) (x, σ) S'
      then hopAmp s (y, σ) (x, σ) S' else 0 := by
  by_cases hadj : G.Adj x y
  · have hne : ((x, σ) : V × Fin 2) ≠ (y, σ) := fun h => G.ne_of_adj hadj (Prod.ext_iff.mp h).1
    have hrev := hop_reverse_iff hne S S'
    by_cases h : (y, σ) ∈ S ∧ (x, σ) ∉ S ∧ S' = hopTo (x, σ) (y, σ) S
    · rw [ite_eq_left ⟨hadj, h⟩, ite_eq_left ⟨hadj.symm, hrev.mp h⟩, h.2.2, hopAmp_reverse s h.2.1]
    · rw [ite_eq_right fun h' => h h'.2, ite_eq_right fun h' => h (hrev.mpr h'.2)]
  · rw [ite_eq_right fun h' => hadj h'.1, ite_eq_right fun h' => hadj h'.1.symm]

theorem hubMat_symm (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    (S' S : Conf V) : hubMat s G U S' S = hubMat s G U S S' := by
  unfold hubMat
  congr 1
  · by_cases h : S' = S
    · subst h; rfl
    · simp [h, Ne.symm h]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun σ _ => hopTerm_reverse s G S' S x y σ

omit [Fintype V] in
/-- A mark move read backwards, on configurations whose marks are empty sites. -/
theorem tagMove_reverse {x y : V} {σ : Fin 2} {Y' Y : Finset V} {S : Conf V}
    (hY : ∀ z ∈ Y, ∀ ρ : Fin 2, (z, ρ) ∉ S) (hy : (y, σ) ∈ S) (h : TagMove x y σ Y' Y S) :
    TagMove y x σ Y Y' (hopTo (x, σ) (y, σ) S) := by
  have hyY : y ∉ Y := fun h' => hY y h' σ hy
  rcases h with ⟨hx, rfl⟩ | ⟨hx, hy', rfl⟩
  · exact Or.inl ⟨hyY, rfl⟩
  · refine Or.inr ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
    · have h1 : (1 - σ : Fin 2) ≠ σ := (by decide : ∀ ρ : Fin 2, 1 - ρ ≠ ρ) σ
      simp [hopTo, h1, hY x hx]
    · rw [Finset.erase_insert fun h' => hyY (Finset.mem_of_mem_erase h'), Finset.insert_erase hx]

/-- The tagged matrix is symmetric on configurations whose marks are empty sites. -/
theorem tagMat_symm (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    {c' c : TagConf V} (hc' : ∀ z ∈ c'.1, ∀ ρ : Fin 2, (z, ρ) ∉ c'.2)
    (hc : ∀ z ∈ c.1, ∀ ρ : Fin 2, (z, ρ) ∉ c.2) : tagMat s G U c' c = tagMat s G U c c' := by
  unfold tagMat
  congr 1
  · by_cases h : c' = c
    · subst h; rfl
    · simp [h, Ne.symm h]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun σ _ => ?_
    by_cases hadj : G.Adj x y
    swap
    · rw [ite_eq_right fun h' => hadj h'.1, ite_eq_right fun h' => hadj h'.1.symm]
    have hne : ((x, σ) : V × Fin 2) ≠ (y, σ) := fun h => G.ne_of_adj hadj (Prod.ext_iff.mp h).1
    have hrev := hop_reverse_iff hne c.2 c'.2
    by_cases h : ((y, σ) ∈ c.2 ∧ (x, σ) ∉ c.2 ∧ c'.2 = hopTo (x, σ) (y, σ) c.2) ∧
        TagMove x y σ c'.1 c.1 c.2
    · obtain ⟨h1, h2⟩ := h
      have h3 := hrev.mp h1
      have h4 : TagMove y x σ c.1 c'.1 c'.2 := by
        rw [h1.2.2]; exact tagMove_reverse hc h1.1 h2
      rw [ite_eq_left ⟨hadj, h1.1, h1.2.1, h1.2.2, h2⟩,
        ite_eq_left ⟨hadj.symm, h3.1, h3.2.1, h3.2.2, h4⟩, h1.2.2, hopAmp_reverse s h1.2.1]
    · rw [ite_eq_right fun h' => h ⟨⟨h'.2.1, h'.2.2.1, h'.2.2.2.1⟩, h'.2.2.2.2⟩, ite_eq_right]
      rintro ⟨_, h1, h2, h3, h4⟩
      have h5 := hrev.mpr ⟨h1, h2, h3⟩
      refine h ⟨h5, ?_⟩
      have h6 := tagMove_reverse hc' h1 h4
      rwa [← h3] at h6

theorem holeSign_swapAt (s : SignRule V) {x y : V} {η : TJConf V} (hx : η x = none)
    (hy : η y ≠ none) : holeSign s y x (swapAt x y η) = holeSign s x y η := by
  rw [holeSign_eq_hopAmp, holeSign_eq_hopAmp, holes_swapAt_hop hx hy]
  exact hopAmp_reverse s fun h => hy ((mem_holes _ _).mp h)

theorem tjHopMat_symm (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] (η' η : TJConf V) :
    tjHopMat s G η' η = tjHopMat s G η η' := by
  unfold tjHopMat
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  have key : ∀ (x y : V) (η η' : TJConf V),
      G.Adj x y ∧ η x = none ∧ η y ≠ none ∧ η' = swapAt x y η →
      G.Adj y x ∧ η' y = none ∧ η' x ≠ none ∧ η = swapAt y x η' := by
    rintro x y η _ ⟨h1, h2, h3, rfl⟩
    exact ⟨h1.symm, by rwa [swapAt_right], by rwa [swapAt_left],
      by rw [swapAt_comm y x, swapAt_swapAt]⟩
  by_cases h : G.Adj x y ∧ η x = none ∧ η y ≠ none ∧ η' = swapAt x y η
  · rw [ite_eq_left h, ite_eq_left (key x y η η' h), h.2.2.2, holeSign_swapAt s h.2.1 h.2.2.1]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (key y x η' η h')]

theorem singletMat_symm (x y : V) (η' η : TJConf V) :
    singletMat x y η' η = singletMat x y η η' := by
  unfold singletMat
  have e1 : (η' = η) = (η = η') := propext eq_comm
  have e2 : (η' = swapAt x y η) = (η = swapAt x y η') := propext (eq_swapAt_iff x y η η')
  by_cases h : η' = η ∨ η' = swapAt x y η
  · have h3 : (η x ≠ none ∧ η y ≠ none) = (η' x ≠ none ∧ η' y ≠ none) := by
      rcases h with rfl | rfl
      · rfl
      · rw [swapAt_left, swapAt_right]; exact propext and_comm
    simp only [e1, e2, h3]
  · rw [not_or] at h
    have h4 := h.2
    rw [e2] at h4
    simp [h.1, Ne.symm h.1, h.2, h4]

theorem exchangeMat_symm (G : SimpleGraph V) [DecidableRel G.Adj] (η' η : TJConf V) :
    exchangeMat G η' η = exchangeMat G η η' := by
  unfold exchangeMat
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [singletMat_symm x y η' η]

theorem tjMat_symm (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ)
    (η' η : TJConf V) : tjMat s G J η' η = tjMat s G J η η' := by
  unfold tjMat
  rw [tjHopMat_symm, exchangeMat_symm]

end Symmetry

/-! ### The bottoms do not depend on the sign rule -/

/-- Gauge covariance of the Hubbard matrix. -/
theorem hubMat_gauge {s s' : SignRule (V × Fin 2)} {g : Conf V → ℝ} (hg : ∀ S, g S * g S = 1)
    (hhop : ∀ a b S, b ∈ S → a ∉ S → hopAmp s' a b S = g (hopTo a b S) * g S * hopAmp s a b S)
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (S' S : Conf V) :
    hubMat s' G U S' S = g S' * g S * hubMat s G U S' S := by
  unfold hubMat
  rw [mul_sub]
  congr 1
  · split_ifs with h
    · subst h; rw [hg, one_mul]
    · rw [mul_zero]
  · simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · rw [hhop _ _ _ h.2.1 h.2.2.1, h.2.2.2]
    · rw [mul_zero]

theorem bot_hubMat_sign (s s' : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : ℝ) (P : Conf V → Prop) : bot (hubMat s G U) P = bot (hubMat s' G U) P := by
  obtain ⟨g, hg, hhop⟩ := hopAmp_gauge s s'
  exact bot_congr (Equiv.refl _) g hg (fun _ => Iff.rfl) fun S' S _ _ =>
    hubMat_gauge hg hhop G U S' S

theorem bot_tagMat_sign (s s' : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : ℝ) (P : TagConf V → Prop) : bot (tagMat s G U) P = bot (tagMat s' G U) P := by
  obtain ⟨g, hg, hhop⟩ := hopAmp_gauge s s'
  refine bot_congr (Equiv.refl _) (fun c => g c.2) (fun c => hg _) (fun _ => Iff.rfl)
    fun c' c _ _ => ?_
  change tagMat s' G U c' c = g c'.2 * g c.2 * tagMat s G U c' c
  unfold tagMat
  rw [mul_sub]
  congr 1
  · split_ifs with h
    · subst h; rw [hg, one_mul]
    · rw [mul_zero]
  · simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · rw [hhop _ _ _ h.2.1 h.2.2.1, h.2.2.2.1]
    · rw [mul_zero]

theorem bot_tjMat_sign (s s' : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : ℝ) (P : TJConf V → Prop) : bot (tjMat s G J) P = bot (tjMat s' G J) P := by
  obtain ⟨g, hg, hgh, hhop⟩ := holeSign_gauge s s'
  refine bot_congr (Equiv.refl _) g hg (fun _ => Iff.rfl) fun η' η _ _ => ?_
  change tjMat s' G J η' η = g η' * g η * tjMat s G J η' η
  have h1 : tjHopMat s' G η' η = g η' * g η * tjHopMat s G η' η := by
    unfold tjHopMat
    rw [mul_neg]
    congr 1
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · rw [hhop _ _ _ h.2.1 h.2.2.1, h.2.2.2]
    · rw [mul_zero]
  have h2 : ∀ x y, singletMat x y η' η = g η' * g η * singletMat x y η' η := by
    intro x y
    by_cases h : (η x ≠ none ∧ η y ≠ none) ∧ (η' = η ∨ η' = swapAt x y η)
    · have h3 : g η' = g η := by
        rcases h.2 with rfl | rfl
        · rfl
        · exact hgh _ _ (holes_swapAt_exchange h.1.1 h.1.2)
      rw [h3, hg, one_mul]
    · have h3 : singletMat x y η' η = 0 := by
        unfold singletMat
        split_ifs with h4 h5 h6 h7
        · exact absurd ⟨h4, Or.inl h5⟩ h
        · exact absurd ⟨h4, Or.inl h5⟩ h
        · exact absurd ⟨h4, Or.inr h7⟩ h
        · norm_num
        · rfl
      rw [h3, mul_zero]
  have h3 : exchangeMat G η' η = g η' * g η * exchangeMat G η' η := by
    unfold exchangeMat
    rw [mul_left_comm]
    congr 1
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · exact h2 x y
    · rw [mul_zero]
  unfold tjMat
  rw [h1]
  linear_combination (-J) * h3

/-! ### Relabelling and particle--hole symmetry -/

/-- Pull a sign rule back along an equivalence. -/
def comapSign {ι ι' : Type*} (f : ι ≃ ι') (s : SignRule ι') : SignRule ι where
  sgn k i := s.sgn (f k) (f i)
  sq_one _ _ := s.sq_one _ _
  anti _ _ h := s.anti _ _ fun h' => h (f.injective h')

theorem hopTo_map {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] (f : ι ≃ ι') (a b : ι)
    (S : Finset ι) : (hopTo a b S).map f.toEmbedding = hopTo (f a) (f b) (S.map f.toEmbedding) := by
  unfold hopTo
  rw [Finset.map_insert, Finset.map_erase]
  rfl

theorem hopAmp_map {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] (f : ι ≃ ι') (s : SignRule ι')
    (a b : ι) (S : Finset ι) :
    hopAmp s (f a) (f b) (S.map f.toEmbedding) = hopAmp (comapSign f s) a b S := by
  unfold hopAmp
  rw [show f b = f.toEmbedding b from rfl, ← Finset.map_erase, Finset.prod_map]
  rfl

theorem mem_defectSet (S : Conf V) (x : V) :
    x ∈ Finset.univ.filter (fun x => IsDefect S x) ↔ IsDefect S x := by simp

/-- Relabelling the sites. -/
theorem eHub_congr {V' : Type*} [Fintype V'] [DecidableEq V'] (e : V ≃ V') (G : SimpleGraph V)
    [DecidableRel G.Adj] (G' : SimpleGraph V') [DecidableRel G'.Adj]
    (h : ∀ x y, G.Adj x y ↔ G'.Adj (e x) (e y)) (U : ℝ) (n : ℕ) : eHub G U n = eHub G' U n := by
  let f : V × Fin 2 ≃ V' × Fin 2 := e.prodCongr (Equiv.refl _)
  unfold eHub
  rw [bot_hubMat_sign (stdSign (V × Fin 2)) (comapSign f (stdSign (V' × Fin 2)))]
  refine bot_congr f.finsetCongr (fun _ => 1) (fun _ => one_mul 1) (fun S => ?_)
    fun S' S _ _ => ?_
  · simp [Equiv.finsetCongr]
  · rw [one_mul, one_mul]
    have hmem : ∀ (x : V) (σ : Fin 2) (S : Conf V),
        (e x, σ) ∈ S.map f.toEmbedding ↔ (x, σ) ∈ S := fun x σ S => by
      rw [show ((e x, σ) : V' × Fin 2) = f.toEmbedding (x, σ) from rfl, Finset.mem_map']
    have hdef : ∀ x : V, IsDefect (S.map f.toEmbedding) (e x) ↔ IsDefect S x := fun x => by
      unfold IsDefect; rw [hmem, hmem]
    change hubMat _ G' U (S'.map f.toEmbedding) (S.map f.toEmbedding) = _
    unfold hubMat
    congr 1
    · have h1 : defects (S.map f.toEmbedding) = defects S := by
        unfold defects
        symm
        refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
        · intro x hx
          rw [mem_defectSet] at hx ⊢
          exact (hdef x).mpr hx
        · intro x' hx'
          obtain ⟨x, rfl⟩ := e.surjective x'
          refine ⟨x, ?_, rfl⟩
          rw [mem_defectSet] at hx' ⊢
          exact (hdef x).mp hx'
      rw [h1]
      simp only [Finset.map_inj]
    · rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun σ _ => ?_
      have h2 : hopTo (e x, σ) (e y, σ) (S.map f.toEmbedding) =
          (hopTo (x, σ) (y, σ) S).map f.toEmbedding := (hopTo_map f (x, σ) (y, σ) S).symm
      have h3 : hopAmp (stdSign (V' × Fin 2)) (e x, σ) (e y, σ) (S.map f.toEmbedding) =
          hopAmp (comapSign f (stdSign (V' × Fin 2))) (x, σ) (y, σ) S :=
        hopAmp_map f _ (x, σ) (y, σ) S
      simp only [← h x y, hmem, h2, h3, Finset.map_inj]

theorem hopTo_compl {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    (S : Finset ι) : hopTo b a Sᶜ = (hopTo a b S)ᶜ := by
  ext k
  simp only [hopTo, Finset.mem_insert, Finset.mem_erase, Finset.mem_compl]
  by_cases hka : k = a
  · subst hka; simp [hab]
  · by_cases hkb : k = b
    · subst hkb; simp [hka]
    · simp [hka, hkb]

theorem defects_compl (S : Conf V) : defects Sᶜ = defects S := by
  unfold defects
  congr 1
  ext x
  rw [mem_defectSet, mem_defectSet]
  simp [IsDefect, not_iff_not]

/-- Particle--hole symmetry on a bipartite graph. -/
theorem eHub_particle_hole (G : SimpleGraph V) [DecidableRel G.Adj] (hb : Bipartite G) (U : ℝ)
    (k : ℕ) (hk : k ≤ Fintype.card V) :
    eHub G U (Fintype.card V + k) = eHub G U (Fintype.card V - k) := by
  obtain ⟨ε, hε⟩ := hb
  set s := stdSign (V × Fin 2)
  let w : V × Fin 2 → ℝ := fun p => colSign s p * colourSign ε p.1
  have hw : ∀ p, w p * w p = 1 := fun p => by
    linear_combination (colourSign ε p.1 * colourSign ε p.1) * colSign_mul_self s p +
      colourSign_mul_self ε p.1
  have hcard : Fintype.card (V × Fin 2) = Fintype.card V * 2 := by simp
  refine bot_congr (Function.Involutive.toPerm compl compl_involutive) (fun S => ∏ p ∈ S, w p)
    (fun S => prod_mul_self_eq_one S w hw) (fun S => ?_) fun S' S _ _ => ?_
  · change _ ↔ Sᶜ.card = _
    have h1 := Finset.card_le_univ S
    rw [Finset.card_compl, hcard]
    rw [hcard] at h1
    omega
  · change hubMat s G U S'ᶜ Sᶜ = (∏ p ∈ S', w p) * (∏ p ∈ S, w p) * hubMat s G U S' S
    unfold hubMat
    rw [mul_sub]
    congr 1
    · rw [defects_compl]
      simp only [compl_inj_iff]
      split_ifs with h
      · subst h; rw [prod_mul_self_eq_one _ w hw, one_mul]
      · rw [mul_zero]
    · rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun σ _ => ?_
      by_cases hadj : G.Adj x y
      swap
      · rw [ite_eq_right fun h' => hadj h'.1.symm, ite_eq_right fun h' => hadj h'.1, mul_zero]
      have hne : ((x, σ) : V × Fin 2) ≠ (y, σ) := fun h => G.ne_of_adj hadj (Prod.ext_iff.mp h).1
      by_cases h : (y, σ) ∈ S ∧ (x, σ) ∉ S ∧ S' = hopTo (x, σ) (y, σ) S
      · obtain ⟨hy, hx, rfl⟩ := h
        rw [ite_eq_left ⟨hadj.symm, Finset.mem_compl.mpr hx, fun h' => Finset.mem_compl.mp h' hy,
          (hopTo_compl hne S).symm⟩, ite_eq_left ⟨hadj, hy, hx, rfl⟩, prod_hopTo_mul w hw hy hx]
        have h1 := hopAmp_compl s hy hx
        have h2 := hopAmp_mul_self s (x, σ) (y, σ) S
        have h3 := colourSign_mul_of_ne (hε x y hadj)
        change _ = colSign s (x, σ) * colourSign ε x * (colSign s (y, σ) * colourSign ε y) * _
        linear_combination (-hopAmp s (y, σ) (x, σ) Sᶜ) * h2 + hopAmp s (x, σ) (y, σ) S * h1 -
          (hopAmp s (x, σ) (y, σ) S * colSign s (x, σ) * colSign s (y, σ)) * h3
      · rw [ite_eq_right, ite_eq_right fun h' => h h'.2, mul_zero]
        rintro ⟨_, h1, h2, h3⟩
        refine h ⟨by simpa using h2, Finset.mem_compl.mp h1, ?_⟩
        rw [hopTo_compl hne] at h3
        exact compl_injective h3

/-! ### No marks -/

/-- Bottoms on a sector that is the image of an injection. -/
theorem bot_congr_injective {κ κ' : Type*} [Fintype κ] [Fintype κ'] (e : κ → κ')
    (he : Function.Injective e) {A : κ → κ → ℝ} {A' : κ' → κ' → ℝ} {P : κ → Prop} {P' : κ' → Prop}
    (hP : ∀ s, P s ↔ P' (e s)) (hsurj : ∀ s', P' s' → ∃ s, e s = s')
    (hA : ∀ s t, P s → P t → A' (e s) (e t) = A s t) : bot A P = bot A' P' := by
  have hqf : ∀ ψ' : κ' → ℝ, SuppOn P' ψ' → qf A (fun s => ψ' (e s)) = qf A' ψ' := by
    intro ψ' h0
    have hout : ∀ s', s' ∉ Set.range e → ψ' s' = 0 := fun s' hs' =>
      h0 s' fun h => hs' (hsurj s' h)
    unfold qf
    refine Fintype.sum_of_injective e he _ _ (fun s' hs' => by simp [hout s' hs']) fun s => ?_
    refine Fintype.sum_of_injective e he _ _ (fun s' hs' => by simp [hout s' hs']) fun t => ?_
    by_cases hs : P s
    · by_cases ht : P t
      · rw [hA s t hs ht]
      · simp [h0 (e t) fun h => ht ((hP t).mpr h)]
    · simp [h0 (e s) fun h => hs ((hP s).mpr h)]
  have hnsq : ∀ ψ' : κ' → ℝ, SuppOn P' ψ' → nsq (fun s => ψ' (e s)) = nsq ψ' := by
    intro ψ' h0
    exact Fintype.sum_of_injective e he _ _
      (fun s' hs' => by simp [h0 s' fun h => hs' (hsurj s' h)]) fun s => rfl
  unfold bot
  congr 1
  ext r
  constructor
  · rintro ⟨ψ, h1, h2, rfl⟩
    have hext : (fun s => Function.extend e ψ 0 (e s)) = ψ := by
      funext s; exact he.extend_apply ψ 0 s
    have h3 : SuppOn P' (Function.extend e ψ 0) := by
      intro s' hs'
      by_cases h : ∃ s, e s = s'
      · obtain ⟨s, rfl⟩ := h
        rw [he.extend_apply]
        exact h1 s fun h => hs' ((hP s).mp h)
      · exact Function.extend_apply' ψ (0 : κ' → ℝ) s' h
    exact ⟨_, h3, by rw [← hnsq _ h3, hext, h2], by rw [← hqf _ h3, hext]⟩
  · rintro ⟨ψ', h1, h2, rfl⟩
    exact ⟨_, fun s hs => h1 (e s) fun h => hs ((hP s).mpr h), by rw [hnsq _ h1, h2],
      (hqf _ h1).symm⟩

/-- No marks: the tagged bottom is the unrestricted Hubbard bottom. -/
theorem eTag_zero (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) : eTag G U 0 = eFree G U := by
  symm
  refine bot_congr_injective (fun S : Conf V => ((∅ : Finset V), S))
    (fun S T h => (Prod.ext_iff.mp h).2) (fun S => ?_) (fun c hc => ?_) fun S' S _ _ => ?_
  · simp [TagValid]
  · exact ⟨c.2, Prod.ext (Finset.card_eq_zero.mp hc.1).symm rfl⟩
  · simp [tagMat, hubMat, TagMove]

end HubbardCoexistence.Phys
