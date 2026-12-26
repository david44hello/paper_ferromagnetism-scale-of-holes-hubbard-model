-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseDefs
public import HubbardCoexistence.Phys.Bridge
public import HubbardCoexistence.Phys.TheoremTwo
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local spin matrices in the occupation basis; the projected model -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vacancy gauge in which a change of the spin on one occupied site carries no sign. -/
structure IsLocalGauge (G : SimpleGraph V) (g : TJConf V → ℝ) : Prop extends IsVacancyGauge G g where
  spin : ∀ x η σ τ, η x = some τ → τ ≠ σ →
    hopAmp (stdSign (V × Fin 2)) (x, σ) (x, τ) (emb η) = g (Function.update η x (some σ)) * g η

namespace LocalGauge

/-! ### One spin on an occupied site -/

/-- A new spin on an occupied site, seen on the occupation set. -/
theorem emb_update {x : V} {η : TJConf V} (σ : Fin 2) {τ : Fin 2} (hx : η x = some τ) :
    emb (Function.update η x (some σ)) = hopTo (x, σ) (x, τ) (emb η) := by
  ext ⟨z, ρ⟩
  rw [mem_emb]
  simp only [hopTo, Finset.mem_insert, Finset.mem_erase, mem_emb, ne_eq, Prod.mk.injEq]
  by_cases hz : z = x
  · subst hz
    simp only [Function.update_self, Option.some.injEq, true_and, hx]
    constructor
    · rintro rfl; exact Or.inl rfl
    · rintro (h | ⟨h1, h2⟩)
      · exact h.symm
      · exact absurd h2.symm h1
  · simp [hz]

theorem holes_update {x : V} {η : TJConf V} (σ : Fin 2) (hx : η x ≠ none) :
    holes (Function.update η x (some σ)) = holes η := by
  ext z
  rw [mem_holes, mem_holes]
  by_cases hz : z = x
  · subst hz; simp [hx]
  · rw [Function.update_of_ne hz]

/-- For the lifted rule a change of spin on one site has amplitude `1`: every other electron contributes
the square of a sign. -/
theorem hopAmp_liftSign_spin (t : SignRule V) {x : V} {η : TJConf V} (σ : Fin 2) {τ : Fin 2}
    (hx : η x = some τ) : hopAmp (liftSign t) (x, σ) (x, τ) (emb η) = 1 := by
  unfold hopAmp
  refine Finset.prod_eq_one ?_
  rintro ⟨z, ρ⟩ h
  rw [Finset.mem_erase, mem_emb] at h
  have hzx : z ≠ x := by
    rintro rfl
    rw [hx] at h
    exact h.1 (by simpa [eq_comm] using h.2)
  simp only [liftSign, hzx, ite_false]
  exact t.sq_one z x

end LocalGauge

open LocalGauge in
/-- Such a gauge exists on every bipartite graph. -/
theorem exists_localGauge (G : SimpleGraph V) [DecidableRel G.Adj] (hb : Bipartite G) :
    ∃ g : TJConf V → ℝ, IsLocalGauge G g := by
  obtain ⟨ε, hε⟩ := hb
  let s := stdSign (V × Fin 2)
  let s' := stdSign V
  obtain ⟨gF, hgF, hhop⟩ := exists_hopGauge (liftSign s') s
  let w : V → ℝ := fun z => colSign s' z * colourSign ε z
  have hw : ∀ z, w z * w z = 1 := fun z => by
    linear_combination (colourSign ε z * colourSign ε z) * colSign_mul_self s' z +
      colourSign_mul_self ε z
  let gV : Finset V → ℝ := fun T => ∏ z ∈ T, w z
  have hgV : ∀ T, gV T * gV T = 1 := fun T => prod_mul_self_eq_one T w hw
  refine ⟨fun η => gF (emb η) * gV (holes η), ⟨fun η => ?_, ?_, ?_⟩, ?_⟩
  · linear_combination (gV (holes η) * gV (holes η)) * hgF (emb η) + hgV (holes η)
  · intro x y η σ hadj hx hy
    have hxS : (x, σ) ∉ emb η := by simp [mem_emb, hx]
    have hyS : (y, σ) ∈ emb η := by simp [mem_emb, hy]
    have hxh : x ∈ holes η := by simp [mem_holes, hx]
    have hyh : y ∉ holes η := by simp [mem_holes, hy]
    have h1 : gV (holes (swapAt x y η)) * gV (holes η) = w y * w x := by
      rw [holes_swapAt_hop hx (by simp [hy])]
      exact prod_hopTo_mul w hw hxh hyh
    have h2 : hopAmp s' x y (holes η)ᶜ * holeSign s' x y η = -(colSign s' y * colSign s' x) := by
      rw [holeSign_eq_hopAmp]
      exact hopAmp_compl s' hxh hyh
    have h3 : holeSign s' x y η * holeSign s' x y η = 1 := by
      rw [holeSign_eq_hopAmp]; exact hopAmp_mul_self _ _ _ _
    have h4 : hopAmp s' x y (holes η)ᶜ =
        gV (holes (swapAt x y η)) * gV (holes η) * holeSign s' x y η := by
      have h5 := colourSign_mul_of_ne (hε x y hadj)
      rw [h1]
      change _ = colSign s' y * colourSign ε y * (colSign s' x * colourSign ε x) * _
      linear_combination (-hopAmp s' x y (holes η)ᶜ) * h3 + holeSign s' x y η * h2 -
        (holeSign s' x y η * colSign s' y * colSign s' x) * h5
    change _ = gF (emb (swapAt x y η)) * gV (holes (swapAt x y η)) * (gF (emb η) * gV (holes η)) * _
    rw [hhop _ _ _ hyS hxS, hopAmp_liftSign s' hx hy, emb_swapAt_hop hx hy, h4]
    ring
  · intro x y η σ τ hadj hx hy hτσ
    have hxy : x ≠ y := G.ne_of_adj hadj
    have hxS : (x, σ) ∉ emb η := by simpa [mem_emb, hx] using hτσ
    have hyS : (y, σ) ∈ emb η := by simp [mem_emb, hy]
    have hxS' : (x, τ) ∈ hopTo (x, σ) (y, σ) (emb η) := by
      simp [hopTo, mem_emb, hx, hxy]
    have hyS' : (y, τ) ∉ hopTo (x, σ) (y, σ) (emb η) := by
      simp [hopTo, mem_emb, hy, hxy.symm, hτσ, hτσ.symm]
    have h1 := hopAmp_liftSign_exchange s' hxy hx hy hτσ
    change _ = -(gF (emb (swapAt x y η)) * gV (holes (swapAt x y η)) * (gF (emb η) * gV (holes η)))
    rw [hhop _ _ _ hyS hxS, hhop _ _ _ hxS' hyS', emb_swapAt_exchange hxy hx hy hτσ,
      holes_swapAt_exchange (by simp [hx]) (by simp [hy])]
    have h2 := hgF (hopTo (x, σ) (y, σ) (emb η))
    have h3 := hgV (holes η)
    set A := gF (hopTo (y, τ) (x, τ) (hopTo (x, σ) (y, σ) (emb η)))
    set B := gF (hopTo (x, σ) (y, σ) (emb η))
    set C := gF (emb η)
    linear_combination (A * C * (B * B)) * h1 - (A * C) * h2 + (A * C) * h3
  · intro x η σ τ hx hτσ
    have hxS : (x, τ) ∈ emb η := by simp [mem_emb, hx]
    have hxS' : (x, σ) ∉ emb η := by simpa [mem_emb, hx] using hτσ
    change _ = gF (emb (Function.update η x (some σ))) * gV (holes (Function.update η x (some σ))) *
      (gF (emb η) * gV (holes η))
    rw [hhop _ _ _ hxS hxS', hopAmp_liftSign_spin s' σ hx, emb_update σ hx,
      holes_update σ (by simp [hx])]
    linear_combination (-(gF (hopTo (x, σ) (x, τ) (emb η)) * gF (emb η))) * hgV (holes η)

namespace LocalGauge

/-! ### The spin matrix units in the occupation basis -/

theorem hopTo_self {ι : Type*} [DecidableEq ι] {a : ι} {S : Finset ι} (ha : a ∈ S) :
    hopTo a a S = S := Finset.insert_erase ha

theorem hopAmp_self {ι : Type*} [DecidableEq ι] (s : SignRule ι) (a : ι) (S : Finset ι) :
    hopAmp s a a S = 1 := Finset.prod_eq_one fun k _ => s.sq_one k a

/-- `|s⟩⟨t|` at the site `x` in the occupation basis. For `s = t` the amplitude is `1` and the
configuration does not change (`hopAmp_self`, `hopTo_self`). -/
theorem spinUnit_apply (x : V) (s t : Fin 2) (ψ : Fock (V × Fin 2)) (S : Conf V) :
    spinUnit x s t ψ S = if (x, s) ∈ S ∧ (x, 1 - s) ∉ S then
      (hopAmp (stdSign (V × Fin 2)) (x, t) (x, s) S : ℂ) * ψ (hopTo (x, t) (x, s) S) else 0 := by
  have hocc : siteOcc S x = (if (x, s) ∈ S then 1 else 0) + if (x, 1 - s) ∈ S then 1 else 0 := by
    unfold siteOcc
    rw [Fin.sum_univ_two]
    fin_cases s
    · rfl
    · exact add_comm _ _
  unfold spinUnit
  rw [Module.End.mul_apply, singleOp_apply, hocc]
  by_cases hst : s = t
  · subst hst
    rw [create_annihilate_self_apply, hopAmp_self]
    by_cases h1 : (x, s) ∈ S
    · rw [hopTo_self h1]
      by_cases h2 : (x, 1 - s) ∈ S
      · simp only [h1, h2, ite_true, not_true_eq_false, and_false, ite_false]; ring
      · simp only [h1, h2, ite_true, not_false_eq_true, and_true, ite_false, Complex.ofReal_one]; ring
    · simp [h1]
  · have hne : ((x, s) : V × Fin 2) ≠ (x, t) := fun h => hst (Prod.ext_iff.mp h).2
    have ht : t = 1 - s := (by decide : ∀ a b : Fin 2, a ≠ b → b = 1 - a) s t hst
    rw [create_annihilate_apply hne]
    subst ht
    by_cases h : (x, s) ∈ S ∧ (x, 1 - s) ∉ S
    · simp only [h.1, h.2, ite_true, not_false_eq_true, and_true, ite_false]; ring
    · rw [ite_eq_right h, mul_zero]

/-- Gauged amplitudes of a Fock vector on the projected configurations. -/
def gauged (g : TJConf V → ℝ) (ψ : Fock (V × Fin 2)) : TJConf V → ℂ := fun η => (g η : ℂ) * ψ (emb η)

variable {G : SimpleGraph V} {g : TJConf V → ℝ}

/-- In a local gauge a spin matrix unit writes the new spin without a sign. -/
theorem gauged_spinUnit (hg : IsLocalGauge G g) (x : V) (s t : Fin 2) (ψ : Fock (V × Fin 2))
    (η : TJConf V) : gauged g (spinUnit x s t ψ) η =
      if η x = some s then gauged g ψ (Function.update η x (some t)) else 0 := by
  unfold gauged
  rw [spinUnit_apply]
  by_cases hx : η x = some s
  · have h1 : (x, s) ∈ emb η := (mem_emb _ _ _).mpr hx
    have h2 : (x, 1 - s) ∉ emb η := by
      rw [mem_emb, hx, Option.some.injEq]
      exact (by decide : ∀ ρ : Fin 2, ¬ρ = 1 - ρ) s
    rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left hx]
    by_cases hst : s = t
    · subst hst
      rw [hopTo_self h1, hopAmp_self, ← hx, Function.update_eq_self, Complex.ofReal_one, one_mul]
    · rw [hg.spin x η t s hx hst, emb_update t hx]
      have h3 : (g η : ℂ) * g η = 1 := by rw [← Complex.ofReal_mul, hg.sq_one, Complex.ofReal_one]
      push_cast
      linear_combination
        (g (Function.update η x (some t)) * ψ (hopTo (x, t) (x, s) (emb η)) : ℂ) * h3
  · rw [ite_eq_right fun h => hx ((mem_emb _ _ _).mp h.1), ite_eq_right hx, mul_zero]

/-- A product of spin matrix units at different sites: `ζ` is `η` with all the new spins written. -/
theorem gauged_prod (hg : IsLocalGauge G g) {α : Type*} (y : α → V) (hy : Function.Injective y)
    (a b : α → Fin 2) (ψ : Fock (V × Fin 2)) (l : List α) (hl : l.Nodup) (η ζ : TJConf V)
    (h1 : ∀ i ∈ l, ζ (y i) = some (b i)) (h2 : ∀ z, (∀ i ∈ l, y i ≠ z) → ζ z = η z) :
    gauged g ((l.map fun i => spinUnit (y i) (a i) (b i)).prod ψ) η =
      if ∀ i ∈ l, η (y i) = some (a i) then gauged g ψ ζ else 0 := by
  induction l generalizing η with
  | nil =>
    have : ζ = η := funext fun z => h2 z (by simp)
    simp [this]
  | cons i l ih =>
    have hi : i ∉ l := (List.nodup_cons.mp hl).1
    have hne : ∀ j ∈ l, y j ≠ y i := fun j hj h => hi (hy h ▸ hj)
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, gauged_spinUnit hg,
      ih (List.nodup_cons.mp hl).2 (Function.update η (y i) (some (b i)))
        (fun j hj => h1 j (List.mem_cons_of_mem _ hj)) ?_]
    · have h3 : (∀ j ∈ l, Function.update η (y i) (some (b i)) (y j) = some (a j)) ↔
          ∀ j ∈ l, η (y j) = some (a j) :=
        forall₂_congr fun j hj => by rw [Function.update_of_ne (hne j hj)]
      simp only [h3, List.forall_mem_cons, ite_and]
    · intro z hz
      by_cases hzi : z = y i
      · subst hzi
        rw [Function.update_self]
        exact h1 i List.mem_cons_self
      · rw [Function.update_of_ne hzi]
        exact h2 z (List.forall_mem_cons.mpr ⟨Ne.symm hzi, hz⟩)

/-! ### Windows -/

section Windows

variable {d L : ℕ}

theorem placeWindow_mem (x : Site d L) {W : Window d}
    (hW : Function.Injective fun i : W => toTorus L i.1) (τ : W → Fin 2) (η : TJConf (Site d L))
    (i : W) : placeWindow x W τ η (x + toTorus L i.1) = some (τ i) := by
  classical
  have h : ∃ j : W, x + toTorus L j.1 = x + toTorus L i.1 := ⟨i, rfl⟩
  have h1 : h.choose = i := hW (add_left_cancel h.choose_spec)
  unfold placeWindow
  rw [dite_eq_left h, h1]

theorem placeWindow_notMem (x : Site d L) {W : Window d} (τ : W → Fin 2) (η : TJConf (Site d L))
    {z : Site d L} (hz : ∀ i : W, x + toTorus L i.1 ≠ z) : placeWindow x W τ η z = η z := by
  classical
  unfold placeWindow
  exact dite_eq_right fun h => hz h.choose h.choose_spec

/-- Writing `σ` on a window that carried `σ` before undoes any change of the window. -/
theorem placeWindow_placeWindow (x : Site d L) {W : Window d}
    (hW : Function.Injective fun i : W => toTorus L i.1) {σ : W → Fin 2} (τ : W → Fin 2)
    {η : TJConf (Site d L)} (hη : ∀ i : W, η (x + toTorus L i.1) = some (σ i)) :
    placeWindow x W σ (placeWindow x W τ η) = η := by
  funext z
  by_cases hz : ∃ i : W, x + toTorus L i.1 = z
  · obtain ⟨i, rfl⟩ := hz
    rw [placeWindow_mem x hW, hη]
  · have hz' : ∀ i : W, x + toTorus L i.1 ≠ z := fun i h => hz ⟨i, h⟩
    rw [placeWindow_notMem x _ _ hz', placeWindow_notMem x _ _ hz']

variable [NeZero L]

/-- The window matrix as a sum over the configurations of the other index. -/
theorem windowMat_eq (φ : TJConf (Site d L) → ℂ) (x : Site d L) {W : Window d}
    (hW : Function.Injective fun i : W => toTorus L i.1) (σ τ : W → Fin 2) :
    windowMat φ x W σ τ = ∑ η, if ∀ i : W, η (x + toTorus L i.1) = some (τ i) then
      starRingEnd ℂ (φ η) * φ (placeWindow x W σ η) else 0 := by
  unfold windowMat
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (placeWindow x W τ) (placeWindow x W σ) ?_ ?_ ?_ ?_ ?_
  · intro η _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, placeWindow_mem x hW τ η⟩
  · intro η _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, placeWindow_mem x hW σ η⟩
  · intro η hη
    exact placeWindow_placeWindow x hW τ (Finset.mem_filter.mp hη).2
  · intro η hη
    exact placeWindow_placeWindow x hW σ (Finset.mem_filter.mp hη).2
  · intro η hη
    rw [placeWindow_placeWindow x hW τ (Finset.mem_filter.mp hη).2]

end Windows

/-! ### Pure states -/

theorem trace_pureOp {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Module.End ℂ (Fock ι))
    (ψ : Fock ι) : LinearMap.trace ℂ (Fock ι) (B * pureOp ψ) = ⟪ψ, B ψ⟫_ℂ := by
  have h : B * pureOp ψ = (innerₛₗ ℂ ψ).smulRight (B ψ) := by
    ext1 χ
    exact map_smul B _ _
  rw [h, LinearMap.trace_smulRight]
  rfl

/-- Inner products with a projected vector in gauged amplitudes. -/
theorem inner_eq_gauged (hg : ∀ η, g η * g η = 1) {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ projectedSpace V)
    (χ : Fock (V × Fin 2)) : ⟪ψ, χ⟫_ℂ = ∑ η, starRingEnd ℂ (gauged g ψ η) * gauged g χ η := by
  rw [PiLp.inner_apply]
  symm
  refine Fintype.sum_of_injective emb emb_injective _ _ (fun S hS => ?_) fun η => ?_
  · have : ψ S = 0 := hψ S fun hd => hS (exists_emb_of_noDouble hd)
    simp [this]
  · have h3 : (g η : ℂ) * g η = 1 := by rw [← Complex.ofReal_mul, hg, Complex.ofReal_one]
    simp only [gauged, map_mul, Complex.conj_ofReal, RCLike.inner_apply]
    linear_combination (starRingEnd ℂ (ψ (emb η)) * χ (emb η)) * h3

theorem nsq_gauged (hg : ∀ η, g η * g η = 1) {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ projectedSpace V) :
    nsq (gauged g ψ) = ‖ψ‖ ^ 2 := by
  have h := inner_eq_gauged hg hψ ψ
  rw [inner_self_eq_norm_sq_to_K] at h
  have h1 : ((nsq (gauged g ψ) : ℝ) : ℂ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    unfold nsq
    push_cast
    refine Eq.trans ?_ h.symm
    exact Finset.sum_congr rfl fun η _ => (Complex.conj_mul' _).symm
  exact Complex.ofReal_injective h1

/-- The energy of a projected vector is the form of the projected matrix in gauged amplitudes. -/
theorem expect_tJOp [DecidableRel G.Adj] (hg : IsVacancyGauge G g) (J : ℝ) {ψ : Fock (V × Fin 2)}
    (hψ : ψ ∈ projectedSpace V) :
    expect (tJOp G J) ψ = qf (tjMat (stdSign V) G J) (gauged g ψ) := by
  unfold expect qf
  rw [inner_eq_gauged hg.sq_one hψ, Complex.re_sum]
  refine Finset.sum_congr rfl fun η' _ => ?_
  have h1 : gauged g (tJOp G J ψ) η' =
      ∑ η, ((tjMat (stdSign V) G J η' η : ℝ) : ℂ) * gauged g ψ η := by
    have h3 : (g η' : ℂ) * g η' = 1 := by
      rw [← Complex.ofReal_mul, hg.sq_one, Complex.ofReal_one]
    unfold gauged
    rw [tJOp_apply hg J hψ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    push_cast
    linear_combination ((g η : ℂ) * tjMat (stdSign V) G J η' η * ψ (emb η)) * h3
  rw [h1, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [mul_left_comm, Complex.re_ofReal_mul, Complex.inner, mul_comm (starRingEnd ℂ _)]

/-- Projected vectors with `|V| - h` electrons have `h` vacancies. -/
theorem suppOn_gauged {ψ : Fock (V × Fin 2)} {h : ℕ} (hh : h ≤ Fintype.card V)
    (hψ : ψ ∈ electronSector (V × Fin 2) (Fintype.card V - h)) :
    SuppOn (fun η => (holes η).card = h) (gauged g ψ) := by
  intro η hη
  have h1 : ψ (emb η) = 0 := hψ _ fun hc => hη (by have := card_emb η; omega)
  simp [gauged, h1]

section Torus

variable {d L : ℕ} [NeZero L]

/-- The averaged spin matrices of a projected vector are its window matrices in gauged amplitudes. -/
theorem torusFamily_pureOp {G : SimpleGraph (Site d L)} {g : TJConf (Site d L) → ℝ}
    (hg : IsLocalGauge G g) {ψ : Fock (Site d L × Fin 2)} (hψ : ψ ∈ projectedSpace (Site d L))
    {W : Window d} (hW : Function.Injective fun i : W => toTorus L i.1) (σ τ : W → Fin 2) :
    torusFamily (pureOp ψ) W σ τ =
      ((L : ℂ) ^ d)⁻¹ * ∑ x, windowMat (gauged g ψ) x W σ τ := by
  unfold torusFamily
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [trace_pureOp, inner_eq_gauged hg.sq_one hψ, windowMat_eq _ x hW]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [gauged_prod hg (fun i : W => x + toTorus L i.1) (fun i j h => hW (add_left_cancel h)) τ σ ψ
    W.attach.toList (Finset.nodup_toList _) η (placeWindow x W σ η)
    (fun i _ => placeWindow_mem x hW σ η i)
    (fun z hz => placeWindow_notMem x σ η fun i => hz i (by simp))]
  simp only [Finset.mem_toList, Finset.mem_attach, true_imp_iff, mul_ite, mul_zero]

end Torus

end LocalGauge

open LocalGauge in
/-- Ground vectors of the projected model are ensembles with exactly `h` vacancies. -/
theorem tj_ground_ensemble (d : Dim) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ) (ψ : Fock (Site d.toNat L × Fin 2)),
      IsEvenTorusSize L → U₀ ≤ U → h ≤ torusSites d L →
      IsGroundVector (tJOp (torusGraph d.toNat L) (exchangeJ U))
        (projectedSpace _ ⊓ electronSector _ (torusSites d L - h)) ψ →
      HasEnsemble d L U h C (torusFamily (pureOp ψ)) := by
  refine ⟨1, 1, one_pos, one_pos, ?_⟩
  intro L _ U h ψ hL hU hh hψ
  have hU0 : 0 < U := lt_of_lt_of_le one_pos hU
  have hcard : Fintype.card (Site d.toNat L) = torusSites d L := card_site _ _
  have hbip := torus_bipartite d.toNat L hL.2
  obtain ⟨g, hg⟩ := exists_localGauge (torusGraph d.toNat L) hbip
  obtain ⟨hK, hn, hE⟩ := hψ
  have hP := (Submodule.mem_inf.mp hK).1
  have hN := (Submodule.mem_inf.mp hK).2
  have hnsq : nsq (gauged g ψ) = 1 := by rw [nsq_gauged hg.sq_one hP, hn, one_pow]
  have hen : qf (tjMat (stdSign _) (torusGraph d.toNat L) (exchangeJ U)) (gauged g ψ) =
      eTJ (torusGraph d.toNat L) (exchangeJ U) h := by
    rw [← expect_tJOp hg.toIsVacancyGauge _ hP, hE, ← tJEnergy_eq _ hbip _ h (hcard ▸ hh), hcard]
    rfl
  have herr : 0 ≤ (1 : ℝ) * ((torusSites d L : ℝ) / U ^ 2 + h / U) := by positivity
  refine ⟨1, fun _ => gauged g ψ, fun _ => 0, fun _ => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact suppOn_gauged (hcard ▸ hh) (hcard ▸ hN)
  · simp [hnsq]
  · simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul, hnsq, hen,
      mul_one, add_zero]
    exact le_add_of_nonneg_right herr
  · simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul, hnsq, hen,
      mul_one, Nat.cast_zero, mul_zero, add_zero]
    exact le_add_of_nonneg_right herr
  · simpa using herr
  · intro W σ τ hW
    rw [torusFamily_pureOp hg hP hW]
    simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul, sub_self,
      norm_zero]
    positivity

end HubbardCoexistence.Phys
