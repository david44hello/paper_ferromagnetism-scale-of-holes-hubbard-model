-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Defs
public import Mathlib.Analysis.MeanInequalities

/-!
# Section 4.5: Every distance (from Theorem 1.2(ii) to Theorem 1.1)

Proves the three-site spin-swap inequality `‖P_{uw} ψ‖ ≤ 2 ‖P_{uv} ψ‖ + ‖P_{vw} ψ‖`,
the translation-averaged Minkowski triangle inequality
`a(y)^{1/2} ≤ 2 a(z)^{1/2} + a(y - z)^{1/2} + √3 δ^{1/2}`,
extraction of the box average of `a(y)` from `E⟨S_W^2⟩ / (|W|/2)^2 → 1`,
and the uniform pigeonhole step giving `sup_{0 < |y| ≤ ℓ δ^{-1/d}} |1/4 - (1/N) ∑_x ⟨S_x · S_{x+y}⟩| → 0`.
-/

@[expose] public section

noncomputable section

namespace HubbardFerro.Sec45

open Filter Topology HubbardCoexistence
open scoped BigOperators InnerProductSpace Matrix ComplexOrder

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Translation-averaged singlet expectation `a(y) = (1 / N) ∑_{x ∈ Λ} ⟨P_{x, x+y}⟩`. -/
def avgSinglet {d : Dim} {L : ℕ} [NeZero L]
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) (y : Site d.toNat L) : ℝ :=
  ((torusSites d L : ℝ))⁻¹ * ∑ x : Site d.toNat L, stateExpect (singletOp x (x + y)) ρ

/-! ### Coordinates of the operators -/

section Coord

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma add_ap (ψ χ : Fock ι) (S : Finset ι) : (ψ + χ) S = ψ S + χ S := rfl

private lemma sub_ap (ψ χ : Fock ι) (S : Finset ι) : (ψ - χ) S = ψ S - χ S := rfl

private lemma smul_ap (z : ℂ) (ψ : Fock ι) (S : Finset ι) : (z • ψ) S = z * ψ S := rfl

private lemma sum_ap {α : Type*} (s : Finset α) (f : α → Fock ι) (S : Finset ι) :
    (∑ a ∈ s, f a) S = ∑ a ∈ s, f a S := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_ap, ih]

private lemma annihilate_ap (i : ι) (ψ : Fock ι) (S : Finset ι) :
    (annihilate i ψ) S = if i ∈ S then 0 else (jwSign i S : ℂ) * ψ (insert i S) := rfl

private lemma create_ap (i : ι) (ψ : Fock ι) (S : Finset ι) :
    (create i ψ) S = if i ∈ S then (jwSign i (S.erase i) : ℂ) * ψ (S.erase i) else 0 := by
  have h : (create i ψ) S = ⟪EuclideanSpace.single S (1 : ℂ), create i ψ⟫_ℂ := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  have key : ∀ T : Finset ι,
      ⟪(annihilate i (EuclideanSpace.single S (1 : ℂ))) T, ψ T⟫_ℂ =
        if i ∈ S ∧ T = S.erase i then (jwSign i T : ℂ) * ψ T else 0 := by
    intro T
    have hsi : (EuclideanSpace.single S (1 : ℂ) : Fock ι) (insert i T) =
        if insert i T = S then (1 : ℂ) else 0 := by
      first
        | exact PiLp.single_apply ..
        | simp [Pi.single_apply]
    rw [RCLike.inner_apply', annihilate_ap]
    by_cases hT : i ∈ T
    · rw [if_pos hT, map_zero, zero_mul, if_neg]
      rintro ⟨_, rfl⟩
      exact Finset.notMem_erase i S hT
    · rw [if_neg hT, hsi]
      by_cases hS : insert i T = S
      · subst hS
        rw [if_pos rfl, if_pos ⟨Finset.mem_insert_self i T, (Finset.erase_insert hT).symm⟩,
          mul_one, Complex.conj_ofReal]
      · rw [if_neg hS, mul_zero, map_zero, zero_mul, if_neg]
        rintro ⟨h1, rfl⟩
        exact hS (Finset.insert_erase h1)
  rw [h]
  unfold create
  rw [LinearMap.adjoint_inner_right, PiLp.inner_apply, Finset.sum_congr rfl fun T _ => key T]
  by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi]

private lemma orbSign_sq (k i : ι) : orbSign k i * orbSign k i = 1 := by
  unfold orbSign; split_ifs <;> norm_num

private lemma orbSign_symm {k i : ι} (h : k ≠ i) : orbSign i k = -orbSign k i := by
  unfold orbSign
  have h0 : Fintype.equivFin ι k ≠ Fintype.equivFin ι i :=
    fun h' => h ((Fintype.equivFin ι).injective h')
  rcases lt_or_gt_of_ne h0 with h1 | h1
  · rw [if_pos h1, if_neg (not_lt.mpr h1.le)]; norm_num
  · rw [if_neg (not_lt.mpr h1.le), if_pos h1]

private lemma jwSign_sq (i : ι) (S : Finset ι) : jwSign i S * jwSign i S = 1 := by
  unfold jwSign
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k _ => orbSign_sq k i

private lemma num_ap (i : ι) (ψ : Fock ι) (S : Finset ι) :
    ((create i * annihilate i) ψ) S = if i ∈ S then ψ S else 0 := by
  rw [Module.End.mul_apply, create_ap]
  split_ifs with h
  · rw [annihilate_ap, if_neg (Finset.notMem_erase i S), Finset.insert_erase h, ← mul_assoc,
      ← Complex.ofReal_mul, jwSign_sq, Complex.ofReal_one, one_mul]
  · rfl

end Coord

/-! ### A choice of signs that turns spin flips into plain flips -/

private def gp (k l : V × Fin 2) : ℝ :=
  if Fintype.equivFin V k.1 < Fintype.equivFin V l.1 then orbSign k l else 1

private def gauge (S : Finset (V × Fin 2)) : ℝ := ∏ k ∈ S, ∏ l ∈ S, gp k l

private lemma gp_sq (k l : V × Fin 2) : gp k l * gp k l = 1 := by
  unfold gp; split_ifs
  · exact orbSign_sq k l
  · norm_num

private lemma gauge_sq (S : Finset (V × Fin 2)) : gauge S * gauge S = 1 := by
  unfold gauge
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun l _ => gp_sq k l

private lemma gauge_insert {i : V × Fin 2} {T : Finset (V × Fin 2)} (hi : i ∉ T) :
    gauge (insert i T) = (∏ k ∈ T, gp i k * gp k i) * gauge T := by
  have h1 : gp i i = 1 := by unfold gp; rw [if_neg (lt_irrefl _)]
  unfold gauge
  rw [Finset.prod_insert hi, Finset.prod_insert hi, h1, one_mul,
    Finset.prod_congr rfl fun k _ => Finset.prod_insert (f := fun l => gp k l) hi,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_assoc]

private lemma gp_pair {i k : V × Fin 2} (h : k.1 ≠ i.1) :
    gp i k * gp k i =
      orbSign k i * if Fintype.equivFin V k.1 < Fintype.equivFin V i.1 then 1 else -1 := by
  have h0 : Fintype.equivFin V k.1 ≠ Fintype.equivFin V i.1 :=
    fun h' => h ((Fintype.equivFin V).injective h')
  have hki : k ≠ i := fun h' => h (congrArg Prod.fst h')
  unfold gp
  rcases lt_or_gt_of_ne h0 with h1 | h1
  · rw [if_neg (not_lt.mpr h1.le), if_pos h1, if_pos h1]; ring
  · rw [if_pos h1, if_neg (not_lt.mpr h1.le), if_neg (not_lt.mpr h1.le), orbSign_symm hki]; ring

private lemma gauge_mul {x : V} (σ τ : Fin 2) {T : Finset (V × Fin 2)} (hT : ∀ k ∈ T, k.1 ≠ x) :
    gauge (insert (x, σ) T) * gauge (insert (x, τ) T) = jwSign (x, σ) T * jwSign (x, τ) T := by
  have hs : ∀ ρ : Fin 2, (x, ρ) ∉ T := fun ρ h => hT _ h rfl
  rw [gauge_insert (hs σ), gauge_insert (hs τ)]
  have e : ∀ ρ : Fin 2, (∏ k ∈ T, gp (x, ρ) k * gp k (x, ρ)) = jwSign (x, ρ) T *
      ∏ k ∈ T, if Fintype.equivFin V k.1 < Fintype.equivFin V x then (1 : ℝ) else -1 := by
    intro ρ
    unfold jwSign
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k hk => gp_pair (i := (x, ρ)) (hT k hk)
  have c : (∏ k ∈ T, if Fintype.equivFin V k.1 < Fintype.equivFin V x then (1 : ℝ) else -1) *
      (∏ k ∈ T, if Fintype.equivFin V k.1 < Fintype.equivFin V x then (1 : ℝ) else -1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k _ => ?_
    split_ifs <;> norm_num
  rw [e σ, e τ]
  have g := gauge_sq T
  generalize (∏ k ∈ T, if Fintype.equivFin V k.1 < Fintype.equivFin V x then (1 : ℝ) else -1) = c0 at c ⊢
  calc jwSign (x, σ) T * c0 * gauge T * (jwSign (x, τ) T * c0 * gauge T)
      = jwSign (x, σ) T * jwSign (x, τ) T * (c0 * c0) * (gauge T * gauge T) := by ring
    _ = _ := by rw [c, g]; ring

/-- Site `x` is singly occupied. -/
private abbrev sg (x : V) (S : Finset (V × Fin 2)) : Prop :=
  ¬((x, (0 : Fin 2)) ∈ S ↔ (x, (1 : Fin 2)) ∈ S)

/-- Exchange the occupations of the two orbitals at `x`. -/
private def fl (x : V) (S : Finset (V × Fin 2)) : Finset (V × Fin 2) :=
  Finset.univ.filter fun p => if p.1 = x then p ∉ S else p ∈ S

/-- Exchange the occupations of the sites `x` and `y`. -/
private def sw (x y : V) (S : Finset (V × Fin 2)) : Finset (V × Fin 2) :=
  Finset.univ.filter fun p => (Equiv.swap x y p.1, p.2) ∈ S

private lemma mem_fl_self (x : V) (s : Fin 2) (S : Finset (V × Fin 2)) :
    (x, s) ∈ fl x S ↔ (x, s) ∉ S := by simp [fl]

private lemma mem_fl_of_ne {x y : V} (h : y ≠ x) (s : Fin 2) (S : Finset (V × Fin 2)) :
    (y, s) ∈ fl x S ↔ (y, s) ∈ S := by simp [fl, h]

private lemma mem_sw (x y : V) (p : V × Fin 2) (S : Finset (V × Fin 2)) :
    p ∈ sw x y S ↔ (Equiv.swap x y p.1, p.2) ∈ S := by simp [sw]

private lemma sg_sw (x y p : V) (S : Finset (V × Fin 2)) :
    sg p (sw x y S) ↔ sg (Equiv.swap x y p) S := by simp only [sg, mem_sw]

private lemma sw_sw (x y : V) (S : Finset (V × Fin 2)) : sw x y (sw x y S) = S := by
  ext p; simp [mem_sw]

private lemma fl_fl (x : V) (S : Finset (V × Fin 2)) : fl x (fl x S) = S := by
  ext ⟨y, s⟩
  by_cases h : y = x
  · subst h; rw [mem_fl_self, mem_fl_self, not_not]
  · rw [mem_fl_of_ne h, mem_fl_of_ne h]

private lemma sw_braid {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (S : Finset (V × Fin 2)) : sw u v (sw v w (sw u v S)) = sw u w S := by
  have h := Equiv.swap_mul_swap_mul_swap (x := w) (y := v) (z := u) hvw.symm huw.symm
  rw [Equiv.swap_comm v u, Equiv.swap_comm w v] at h
  ext p
  rw [mem_sw, mem_sw, mem_sw, mem_sw, ← h]
  rfl

private lemma sum_sw {M : Type*} [AddCommMonoid M] (x y : V) (f : Finset (V × Fin 2) → M) :
    ∑ S, f (sw x y S) = ∑ S, f S :=
  Equiv.sum_comp (Function.Involutive.toPerm (sw x y) (sw_sw x y)) f

private lemma fin2_cases {σ τ : Fin 2} (h : σ ≠ τ) (ρ : Fin 2) : ρ = σ ∨ ρ = τ := by
  revert σ τ ρ; decide

private lemma hop_ap (x : V) {σ τ : Fin 2} (h : σ ≠ τ) (ψ : Fock (V × Fin 2))
    (S : Finset (V × Fin 2)) :
    ((create (x, σ) * annihilate (x, τ)) ψ) S =
      if (x, σ) ∈ S ∧ (x, τ) ∉ S then
        ((gauge S : ℂ) * (gauge (fl x S) : ℂ)) * ψ (fl x S) else 0 := by
  have hne : ((x, τ) : V × Fin 2) ≠ (x, σ) := fun e => h (congrArg Prod.snd e).symm
  rw [Module.End.mul_apply, create_ap]
  by_cases h1 : (x, σ) ∈ S
  · rw [if_pos h1, annihilate_ap]
    by_cases h2 : (x, τ) ∈ S
    · rw [if_pos (Finset.mem_erase.mpr ⟨hne, h2⟩), mul_zero, if_neg (fun e => e.2 h2)]
    · rw [if_neg (fun e => h2 (Finset.mem_of_mem_erase e)), if_pos ⟨h1, h2⟩]
      have hT : ∀ k ∈ S.erase (x, σ), k.1 ≠ x := by
        rintro ⟨y, ρ⟩ hk rfl
        rcases fin2_cases h ρ with rfl | rfl
        · exact Finset.notMem_erase _ _ hk
        · exact h2 (Finset.mem_of_mem_erase hk)
      have hfl : insert (x, τ) (S.erase (x, σ)) = fl x S := by
        ext ⟨y, ρ⟩
        by_cases hy : y = x
        · subst hy
          rw [mem_fl_self]
          rcases fin2_cases h ρ with rfl | rfl
          · simp [h1, h]
          · simp [h2]
        · rw [mem_fl_of_ne hy]
          simp [hy]
      have g := gauge_mul σ τ hT
      rw [Finset.insert_erase h1, hfl] at g
      rw [hfl, ← mul_assoc, ← Complex.ofReal_mul, ← g, Complex.ofReal_mul]
  · rw [if_neg h1, if_neg (fun e => h1 e.1)]

private lemma spin0_ap (x : V) (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    (spinOp 0 x ψ) S =
      if sg x S then 1 / 2 * (((gauge S : ℂ) * (gauge (fl x S) : ℂ)) * ψ (fl x S)) else 0 := by
  simp only [spinOp, Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply, add_ap, smul_ap,
    num_ap, hop_ap x (show (0 : Fin 2) ≠ 1 by decide), hop_ap x (show (1 : Fin 2) ≠ 0 by decide)]
  by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S <;>
    simp [pauli, h0, h1]

private lemma spin1_ap (x : V) (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    (spinOp 1 x ψ) S =
      if sg x S then (if (x, (0 : Fin 2)) ∈ S then -Complex.I / 2 else Complex.I / 2) *
        (((gauge S : ℂ) * (gauge (fl x S) : ℂ)) * ψ (fl x S)) else 0 := by
  simp only [spinOp, Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply, add_ap, smul_ap,
    num_ap, hop_ap x (show (0 : Fin 2) ≠ 1 by decide), hop_ap x (show (1 : Fin 2) ≠ 0 by decide)]
  by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S <;>
    simp [pauli, h0, h1]

private lemma spin2_ap (x : V) (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    (spinOp 2 x ψ) S =
      if sg x S then (if (x, (0 : Fin 2)) ∈ S then 1 / 2 else -1 / 2) * ψ S else 0 := by
  simp only [spinOp, Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply, add_ap, smul_ap,
    num_ap, hop_ap x (show (0 : Fin 2) ≠ 1 by decide), hop_ap x (show (1 : Fin 2) ≠ 0 by decide)]
  by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S <;>
    simp [pauli, h0, h1] <;> ring

private lemma gauge_sqC (S : Finset (V × Fin 2)) : (gauge S : ℂ) * (gauge S : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, gauge_sq, Complex.ofReal_one]

private lemma sg_fl_self (x : V) (S : Finset (V × Fin 2)) : sg x (fl x S) ↔ sg x S := by
  simp only [sg, mem_fl_self]; tauto

private lemma sg_fl_of_ne {x y : V} (h : y ≠ x) (S : Finset (V × Fin 2)) :
    sg y (fl x S) ↔ sg y S := by
  simp only [sg, mem_fl_of_ne h]
private lemma spinDot_ap (x y : V) (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    ((∑ a : Fin 3, spinOp a x * spinOp a y) ψ) S =
      (spinOp 0 x (spinOp 0 y ψ)) S + (spinOp 1 x (spinOp 1 y ψ)) S
        + (spinOp 2 x (spinOp 2 y ψ)) S := by
  rw [Fin.sum_univ_three]; rfl

/-- `S_x · S_x = 3/4` on singly occupied sites. -/
private lemma spinDot_self (x : V) (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    ((∑ a : Fin 3, spinOp a x * spinOp a x) ψ) S = if sg x S then 3 / 4 * ψ S else 0 := by
  rw [spinDot_ap]
  simp only [spin0_ap, spin1_ap, spin2_ap, sg_fl_self, fl_fl, mem_fl_self]
  by_cases h : sg x S
  · simp only [if_pos h]
    have g1 := gauge_sqC S
    have g2 := gauge_sqC (fl x S)
    have hI := Complex.I_mul_I
    generalize (gauge S : ℂ) = a at *
    generalize (gauge (fl x S) : ℂ) = b at *
    have e : a * b * (b * a) = 1 := by
      calc a * b * (b * a) = (a * a) * (b * b) := by ring
        _ = 1 := by rw [g1, g2, one_mul]
    by_cases h0 : (x, (0 : Fin 2)) ∈ S
    · simp only [h0, not_true_eq_false, if_true, if_false]
      linear_combination (1 / 4 * ψ S - Complex.I * Complex.I / 4 * ψ S) * e - ψ S / 4 * hI
    · simp only [h0, not_false_eq_true, if_true, if_false]
      linear_combination (1 / 4 * ψ S - Complex.I * Complex.I / 4 * ψ S) * e - ψ S / 4 * hI
  · simp only [if_neg h, add_zero]

private lemma sw_eq_self {x y : V} {S : Finset (V × Fin 2)}
    (h0 : (x, (0 : Fin 2)) ∈ S ↔ (y, (0 : Fin 2)) ∈ S)
    (h1 : (x, (1 : Fin 2)) ∈ S ↔ (y, (1 : Fin 2)) ∈ S) : sw x y S = S := by
  ext ⟨z, s⟩
  rw [mem_sw]
  have hs : ∀ s : Fin 2, (x, s) ∈ S ↔ (y, s) ∈ S := by
    intro s; rcases fin2_cases (show (0 : Fin 2) ≠ 1 by decide) s with rfl | rfl <;> assumption
  simp only [Equiv.swap_apply_def]
  split_ifs with h2 h3
  · rw [h2, hs]
  · rw [h3, hs]
  · rfl

private lemma sw_eq_fl {x y : V} (hxy : x ≠ y) {S : Finset (V × Fin 2)}
    (h0 : (x, (0 : Fin 2)) ∈ S ↔ (y, (0 : Fin 2)) ∉ S)
    (h1 : (x, (1 : Fin 2)) ∈ S ↔ (y, (1 : Fin 2)) ∉ S) : fl y (fl x S) = sw x y S := by
  ext ⟨z, s⟩
  rw [mem_sw]
  have hs : ∀ s : Fin 2, (x, s) ∈ S ↔ (y, s) ∉ S := by
    intro s; rcases fin2_cases (show (0 : Fin 2) ≠ 1 by decide) s with rfl | rfl <;> assumption
  simp only [Equiv.swap_apply_def]
  split_ifs with h2 h3
  · subst h2; rw [mem_fl_of_ne hxy, mem_fl_self, hs, not_not]
  · subst h3; rw [mem_fl_self, mem_fl_of_ne h2, hs]
  · rw [mem_fl_of_ne h3, mem_fl_of_ne h2]

private lemma site_ap (x : V) (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    (siteNumber x ψ) S = (if (x, (0 : Fin 2)) ∈ S then ψ S else 0) +
      if (x, (1 : Fin 2)) ∈ S then ψ S else 0 := by
  simp only [siteNumber, Fin.sum_univ_two, LinearMap.add_apply, add_ap, num_ap]

private lemma single_ap (x : V) (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    (singleOp x ψ) S = if sg x S then ψ S else 0 := by
  have h2 : (2 : Module.End ℂ (Fock (V × Fin 2))) = 1 + 1 := one_add_one_eq_two.symm
  have h3 : ((2 - siteNumber x : Module.End ℂ (Fock (V × Fin 2))) ψ) S
      = ψ S + ψ S - (siteNumber x ψ) S := by
    rw [h2]; rfl
  rw [singleOp, Module.End.mul_apply, site_ap, h3, site_ap]
  by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S <;>
    simp [h0, h1]

private lemma single2_ap (x y : V) (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    ((singleOp x * singleOp y) ψ) S = if sg x S ∧ sg y S then ψ S else 0 := by
  rw [Module.End.mul_apply, single_ap, single_ap]
  by_cases h0 : sg x S
  · by_cases h1 : sg y S
    · rw [if_pos h0, if_pos h1, if_pos ⟨h0, h1⟩]
    · rw [if_pos h0, if_neg h1, if_neg (fun e => h1 e.2)]
  · rw [if_neg h0, if_neg (fun e => h0 e.1)]

/-- The vector in the chosen signs. -/
private def gv (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) : ℂ := (gauge S : ℂ) * ψ S

private lemma spinDot_ne {x y : V} (hxy : x ≠ y) (ψ : Fock (V × Fin 2))
    (S : Finset (V × Fin 2)) :
    ((∑ a : Fin 3, spinOp a x * spinOp a y) ψ) S =
      if sg x S ∧ sg y S then
        1 / 4 * ψ S - (gauge S : ℂ) * ((gv ψ S - gv ψ (sw x y S)) / 2) else 0 := by
  rw [spinDot_ap]
  simp only [spin0_ap, spin1_ap, spin2_ap, sg_fl_of_ne hxy.symm, mem_fl_of_ne hxy.symm]
  by_cases hx : sg x S
  · by_cases hy : sg y S
    · simp only [if_pos hx, if_pos hy, if_pos (And.intro hx hy), gv]
      have g1 := gauge_sqC S
      have g2 := gauge_sqC (fl x S)
      have hI := Complex.I_mul_I
      by_cases h : (x, (0 : Fin 2)) ∈ S ↔ (y, (0 : Fin 2)) ∈ S
      · have h' : (x, (1 : Fin 2)) ∈ S ↔ (y, (1 : Fin 2)) ∈ S := by
          simp only [sg] at hx hy; tauto
        rw [sw_eq_self h h']
        by_cases h0 : (y, (0 : Fin 2)) ∈ S
        · simp only [h.mpr h0, h0, if_true]
          linear_combination (1 / 4 * (gauge S : ℂ) * (gauge (fl x S) : ℂ) * (gauge (fl x S) : ℂ)
            * (gauge (fl y (fl x S)) : ℂ) * ψ (fl y (fl x S))) * hI
        · have hn : (x, (0 : Fin 2)) ∉ S := fun e => h0 (h.mp e)
          simp only [hn, h0, if_false]
          linear_combination (1 / 4 * (gauge S : ℂ) * (gauge (fl x S) : ℂ) * (gauge (fl x S) : ℂ)
            * (gauge (fl y (fl x S)) : ℂ) * ψ (fl y (fl x S))) * hI
      · have h0' : (x, (0 : Fin 2)) ∈ S ↔ (y, (0 : Fin 2)) ∉ S := by tauto
        have h1' : (x, (1 : Fin 2)) ∈ S ↔ (y, (1 : Fin 2)) ∉ S := by
          simp only [sg] at hx hy; tauto
        rw [sw_eq_fl hxy h0' h1']
        by_cases h0 : (y, (0 : Fin 2)) ∈ S
        · have hn : (x, (0 : Fin 2)) ∉ S := fun e => h0'.mp e h0
          simp only [hn, h0, if_true, if_false]
          linear_combination (-1 / 4 * (gauge S : ℂ) * (gauge (fl x S) : ℂ) * (gauge (fl x S) : ℂ)
            * (gauge (sw x y S) : ℂ) * ψ (sw x y S)) * hI
            + (1 / 2 * (gauge S : ℂ) * (gauge (sw x y S) : ℂ) * ψ (sw x y S)) * g2
            + (1 / 2 * ψ S) * g1
        · simp only [h0'.mpr h0, h0, if_true, if_false]
          linear_combination (-1 / 4 * (gauge S : ℂ) * (gauge (fl x S) : ℂ) * (gauge (fl x S) : ℂ)
            * (gauge (sw x y S) : ℂ) * ψ (sw x y S)) * hI
            + (1 / 2 * (gauge S : ℂ) * (gauge (sw x y S) : ℂ) * ψ (sw x y S)) * g2
            + (1 / 2 * ψ S) * g1
    · simp only [if_neg hy, mul_zero, ite_self, add_zero, if_neg (fun e : sg x S ∧ sg y S => hy e.2)]
  · simp only [if_neg hx, add_zero, if_neg (fun e : sg x S ∧ sg y S => hx e.1)]

private lemma singlet_ap {x y : V} (hxy : x ≠ y) (ψ : Fock (V × Fin 2))
    (S : Finset (V × Fin 2)) :
    (singletOp x y ψ) S =
      if sg x S ∧ sg y S then (gauge S : ℂ) * ((gv ψ S - gv ψ (sw x y S)) / 2) else 0 := by
  have h : (singletOp x y ψ) S = 1 / 4 * ((singleOp x * singleOp y) ψ) S
      - ((∑ a : Fin 3, spinOp a x * spinOp a y) ψ) S := rfl
  rw [h, single2_ap, spinDot_ne hxy]
  split_ifs <;> ring

private lemma norm_gauge (S : Finset (V × Fin 2)) : ‖(gauge S : ℂ)‖ = 1 := by
  have h : ‖(gauge S : ℂ)‖ * ‖(gauge S : ℂ)‖ = 1 := by rw [← norm_mul, gauge_sqC, norm_one]
  nlinarith [norm_nonneg (gauge S : ℂ)]

private lemma norm_gv (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) : ‖gv ψ S‖ = ‖ψ S‖ := by
  rw [gv, norm_mul, norm_gauge, one_mul]

/-- Size of the coordinates of `P_{xy} ψ`. -/
private def pn (x y : V) (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) : ℝ :=
  ‖(singletOp x y ψ) S‖

private lemma pn_nonneg (x y : V) (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    0 ≤ pn x y ψ S := norm_nonneg _

private lemma pn_eq {x y : V} (hxy : x ≠ y) (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    pn x y ψ S = if sg x S ∧ sg y S then ‖(gv ψ S - gv ψ (sw x y S)) / 2‖ else 0 := by
  rw [pn, singlet_ap hxy]
  split_ifs
  · rw [norm_mul, norm_gauge, one_mul]
  · exact norm_zero

private lemma sg_sw_both (x y : V) (S : Finset (V × Fin 2)) :
    (sg x (sw x y S) ∧ sg y (sw x y S)) ↔ (sg x S ∧ sg y S) := by
  rw [sg_sw, sg_sw, Equiv.swap_apply_left, Equiv.swap_apply_right, and_comm]

private lemma re_id (a b g : ℂ) (hg : g * g = 1) (hg' : starRingEnd ℂ g = g) :
    (starRingEnd ℂ a * (g * ((g * a - b) / 2))).re
      = ‖(g * a - b) / 2‖ ^ 2 + (‖g * a‖ ^ 2 - ‖b‖ ^ 2) / 4 := by
  have h1 : starRingEnd ℂ a * (g * ((g * a - b) / 2)) =
      starRingEnd ℂ (g * a) * ((g * a - b) / 2) := by
    rw [map_mul, hg']; ring
  rw [h1]
  generalize g * a = c
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  have h2 : (c - b) / 2 = ((1 / 2 : ℝ) : ℂ) * (c - b) := by push_cast; ring
  rw [h2]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
  ring

/-- `⟨ψ, P ψ⟩ = ‖P ψ‖²`. -/
private lemma singlet_quad {x y : V} (hxy : x ≠ y) (ψ : Fock (V × Fin 2)) :
    ∑ S, (starRingEnd ℂ (ψ S) * (singletOp x y ψ) S).re = ∑ S, pn x y ψ S ^ 2 := by
  have key : ∀ S, (starRingEnd ℂ (ψ S) * (singletOp x y ψ) S).re = pn x y ψ S ^ 2 +
      ((if sg x S ∧ sg y S then ‖gv ψ S‖ ^ 2 / 4 else 0) -
        (if sg x (sw x y S) ∧ sg y (sw x y S) then ‖gv ψ (sw x y S)‖ ^ 2 / 4 else 0)) := by
    intro S
    rw [pn_eq hxy, singlet_ap hxy]
    simp only [sg_sw_both]
    by_cases h : sg x S ∧ sg y S
    · simp only [if_pos h]
      have := re_id (ψ S) (gv ψ (sw x y S)) (gauge S : ℂ) (gauge_sqC S) (Complex.conj_ofReal _)
      rw [← gv] at this
      rw [this]; ring
    · simp only [if_neg h]; simp
  rw [Finset.sum_congr rfl fun S _ => key S, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_sw x y (fun S => if sg x S ∧ sg y S then ‖gv ψ S‖ ^ 2 / 4 else 0), sub_self, add_zero]

/-- The three-site identity `(u w) = (u v)(v w)(u v)` in coordinates. -/
private lemma pn_tri {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    pn u w ψ S ≤ pn u v ψ S + pn v w ψ (sw u v S) + pn u v ψ (sw v w (sw u v S))
      + if sg v S then 0 else pn u w ψ S := by
  have n1 := pn_nonneg u v ψ S
  have n2 := pn_nonneg v w ψ (sw u v S)
  have n3 := pn_nonneg u v ψ (sw v w (sw u v S))
  by_cases hv : sg v S
  · rw [if_pos hv, add_zero]
    by_cases h : sg u S ∧ sg w S
    · have e1 : pn u v ψ S = ‖(gv ψ S - gv ψ (sw u v S)) / 2‖ := by
        rw [pn_eq huv, if_pos ⟨h.1, hv⟩]
      have e2 : pn v w ψ (sw u v S) = ‖(gv ψ (sw u v S) - gv ψ (sw v w (sw u v S))) / 2‖ := by
        rw [pn_eq hvw, if_pos]
        rw [sg_sw, sg_sw, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm]
        exact h
      have e3 : pn u v ψ (sw v w (sw u v S)) =
          ‖(gv ψ (sw v w (sw u v S)) - gv ψ (sw u w S)) / 2‖ := by
        rw [pn_eq huv, sw_braid huv hvw huw, if_pos]
        rw [sg_sw, sg_sw, sg_sw, sg_sw, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne huv huw, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm]
        exact ⟨hv, h.2⟩
      rw [e1, e2, e3, pn_eq huw, if_pos h]
      calc ‖(gv ψ S - gv ψ (sw u w S)) / 2‖
          = ‖(gv ψ S - gv ψ (sw u v S)) / 2 + (gv ψ (sw u v S) - gv ψ (sw v w (sw u v S))) / 2
              + (gv ψ (sw v w (sw u v S)) - gv ψ (sw u w S)) / 2‖ := by congr 1; ring
        _ ≤ _ := norm_add₃_le
    · rw [pn_eq huw, if_neg h]; linarith
  · rw [if_neg hv]; linarith

/-- The part with an empty site `v` in the middle. -/
private lemma pn_hole {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (ψ : Fock (V × Fin 2)) :
    ∑ S, (if sg v S then 0 else pn u w ψ S) ^ 2 ≤ ∑ S, if sg v S then 0 else ‖ψ S‖ ^ 2 := by
  have key : ∀ S, (if sg v S then 0 else pn u w ψ S) ^ 2 ≤
      1 / 2 * (if sg v S then 0 else ‖ψ S‖ ^ 2) +
        1 / 2 * (if sg v (sw u w S) then 0 else ‖ψ (sw u w S)‖ ^ 2) := by
    intro S
    have hs : sg v (sw u w S) ↔ sg v S := by
      rw [sg_sw, Equiv.swap_apply_of_ne_of_ne huv.symm hvw]
    simp only [hs]
    by_cases hv : sg v S
    · simp only [if_pos hv]; norm_num
    · simp only [if_neg hv]
      rw [pn_eq huw]
      by_cases h : sg u S ∧ sg w S
      · rw [if_pos h]
        have t : ‖(gv ψ S - gv ψ (sw u w S)) / 2‖ ≤ (‖ψ S‖ + ‖ψ (sw u w S)‖) / 2 := by
          rw [norm_div, ← norm_gv ψ S, ← norm_gv ψ (sw u w S)]
          have := norm_sub_le (gv ψ S) (gv ψ (sw u w S))
          have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [h2]; linarith
        have t0 := norm_nonneg ((gv ψ S - gv ψ (sw u w S)) / 2)
        nlinarith [sq_nonneg (‖ψ S‖ - ‖ψ (sw u w S)‖)]
      · rw [if_neg h, zero_pow two_ne_zero]; positivity
  refine (Finset.sum_le_sum fun S _ => key S).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_sw u w (fun S => if sg v S then 0 else ‖ψ S‖ ^ 2)]
  ring

/-! ### Minkowski -/

private lemma mink {α : Type*} (s : Finset α) (f g : α → ℝ) :
    √(∑ i ∈ s, (f i + g i) ^ 2) ≤ √(∑ i ∈ s, f i ^ 2) + √(∑ i ∈ s, g i ^ 2) := by
  have hf : 0 ≤ ∑ i ∈ s, f i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hg : 0 ≤ ∑ i ∈ s, g i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have h1 : ∑ i ∈ s, f i * g i ≤ √(∑ i ∈ s, f i ^ 2) * √(∑ i ∈ s, g i ^ 2) := by
    rw [← Real.sqrt_mul hf]
    exact (le_abs_self _).trans (Real.abs_le_sqrt cs)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have e : ∑ i ∈ s, (f i + g i) ^ 2 =
      ∑ i ∈ s, f i ^ 2 + 2 * ∑ i ∈ s, f i * g i + ∑ i ∈ s, g i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  nlinarith [Real.sq_sqrt hf, Real.sq_sqrt hg]

private lemma mink4 {α : Type*} [Fintype α] (f a b c g : α → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ a i + b i + c i + g i) :
    √(∑ i, f i ^ 2) ≤ √(∑ i, a i ^ 2) + √(∑ i, b i ^ 2) + √(∑ i, c i ^ 2) + √(∑ i, g i ^ 2) := by
  have h1 : √(∑ i, f i ^ 2) ≤ √(∑ i, (a i + b i + c i + g i) ^ 2) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hf i) (h i) 2)
  have h2 := mink Finset.univ (fun i => a i + b i + c i) g
  have h3 := mink Finset.univ (fun i => a i + b i) c
  have h4 := mink Finset.univ a b
  linarith
/-! ### States as sums of vectors -/

private lemma inner_ap {ι : Type*} [Fintype ι] [DecidableEq ι] (χ ω : Fock ι) :
    ⟪χ, ω⟫_ℂ = ∑ S, starRingEnd ℂ (χ S) * ω S := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun S _ => RCLike.inner_apply' _ _

private lemma state_decomp {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Module.End ℂ (Fock ι)}
    (hpos : ρ.IsPositive) :
    ∃ (n : ℕ) (φ : Fin n → Fock ι), (∀ k, φ k ∈ LinearMap.range ρ) ∧
      ∀ A : Module.End ℂ (Fock ι), stateExpect A ρ =
        ∑ k, ∑ S, (starRingEnd ℂ (φ k S) * (A (φ k)) S).re := by
  obtain ⟨n, b, l, hl, hb⟩ : ∃ (n : ℕ) (b : OrthonormalBasis (Fin n) ℂ (Fock ι)) (l : Fin n → ℝ),
      (∀ k, 0 ≤ l k) ∧ ∀ k, ρ (b k) = (l k : ℂ) • b k :=
    ⟨_, hpos.isSymmetric.eigenvectorBasis rfl, hpos.isSymmetric.eigenvalues rfl,
      fun k => hpos.nonneg_eigenvalues rfl k,
      fun k => hpos.isSymmetric.apply_eigenvectorBasis rfl k⟩
  refine ⟨n, fun k => ((√(l k) : ℝ) : ℂ) • b k, fun k => ?_, fun A => ?_⟩
  · by_cases h : l k = 0
    · refine ⟨0, ?_⟩
      rw [map_zero]
      show (0 : Fock ι) = ((√(l k) : ℝ) : ℂ) • b k
      rw [h, Real.sqrt_zero, Complex.ofReal_zero, zero_smul]
    · refine ⟨((√(l k) * (l k)⁻¹ : ℝ) : ℂ) • b k, ?_⟩
      rw [map_smul, hb, smul_smul, ← Complex.ofReal_mul, mul_assoc, inv_mul_cancel₀ h, mul_one]
  · unfold stateExpect
    rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Module.End.mul_apply, hb, map_smul, inner_smul_right, inner_ap, Finset.mul_sum,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hq : ((√(l k) : ℝ) : ℂ) * ((√(l k) : ℝ) : ℂ) = (l k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hl k)]
    have e1 : (((√(l k) : ℝ) : ℂ) • b k) S = ((√(l k) : ℝ) : ℂ) * (b k) S := rfl
    have e2 : (A (((√(l k) : ℝ) : ℂ) • b k)) S = ((√(l k) : ℝ) : ℂ) * (A (b k)) S := by
      rw [map_smul]; rfl
    show _ = (starRingEnd ℂ ((((√(l k) : ℝ) : ℂ) • b k) S) *
      (A (((√(l k) : ℝ) : ℂ) • b k)) S).re
    rw [e1, e2, map_mul, Complex.conj_ofReal, ← hq]
    congr 1
    ring

private lemma norm_singlet (x y : V) (ψ : Fock (V × Fin 2)) :
    ‖singletOp x y ψ‖ = √(∑ S, pn x y ψ S ^ 2) := EuclideanSpace.norm_eq _

/-- The vectors that describe a state with `h` holes. -/
private structure Dec (ρ : Module.End ℂ (Fock (V × Fin 2))) (h n : ℕ)
    (φ : Fin n → Fock (V × Fin 2)) : Prop where
  ex : ∀ A : Module.End ℂ (Fock (V × Fin 2)), stateExpect A ρ =
    ∑ k, ∑ S, (starRingEnd ℂ (φ k S) * (A (φ k)) S).re
  one : ∑ k, ∑ S, ‖φ k S‖ ^ 2 = 1
  hole : ∀ k S, φ k S ≠ 0 → ∑ x : V, (if sg x S then (0 : ℝ) else 1) = h

private lemma hole_count {S : Finset (V × Fin 2)} {h : ℕ} (hS : NoDouble S)
    (hc : S.card = Fintype.card V - h) (hh : h ≤ Fintype.card V) :
    ∑ x : V, (if sg x S then (0 : ℝ) else 1) = h := by
  have e1 : (S.card : ℝ) = ∑ x : V, if sg x S then (1 : ℝ) else 0 := by
    have e2 : (S.card : ℝ) = ∑ p : V × Fin 2, if p ∈ S then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [e2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fin.sum_univ_two]
    have hx := hS x
    by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S
    · exact absurd ⟨h0, h1⟩ hx
    all_goals simp [h0, h1]
  have e3 : ∑ x : V, (if sg x S then (0 : ℝ) else 1) + ∑ x : V, (if sg x S then (1 : ℝ) else 0)
      = Fintype.card V := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl
      (fun x _ => show (if sg x S then (0 : ℝ) else 1) + (if sg x S then (1 : ℝ) else 0) = 1 by
        split_ifs <;> norm_num), Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
  rw [← e1, hc, Nat.cast_sub hh] at e3
  linarith

private lemma one_ap (ψ : Fock (V × Fin 2)) (S : Finset (V × Fin 2)) :
    ((1 : Module.End ℂ (Fock (V × Fin 2))) ψ) S = ψ S := rfl

private lemma conj_self_re (z : ℂ) : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]

private lemma dec_of_state {ρ : Module.End ℂ (Fock (V × Fin 2))} {h : ℕ}
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    (hrange : LinearMap.range ρ ≤ projectedSpace V ⊓
      electronSector (V × Fin 2) (Fintype.card V - h)) (hh : h ≤ Fintype.card V) :
    ∃ (n : ℕ) (φ : Fin n → Fock (V × Fin 2)), Dec ρ h n φ := by
  obtain ⟨n, φ, hr, hA⟩ := state_decomp hpos
  refine ⟨n, φ, hA, ?_, ?_⟩
  · have h1 := hA 1
    unfold stateExpect at h1
    rw [one_mul, htr, Complex.one_re] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun S _ => ?_
    rw [one_ap, conj_self_re]
  · intro k S hS
    have hm := Submodule.mem_inf.mp (hrange (hr k))
    have h1 : ∀ S : Finset (V × Fin 2), ¬NoDouble S → φ k S = 0 := hm.1
    have h2 : ∀ S : Finset (V × Fin 2), S.card ≠ Fintype.card V - h → φ k S = 0 := hm.2
    exact hole_count (not_not.mp fun e => hS (h1 S e)) (not_not.mp fun e => hS (h2 S e)) hh

private lemma dec_mass {ρ : Module.End ℂ (Fock (V × Fin 2))} {h n : ℕ}
    {φ : Fin n → Fock (V × Fin 2)} (D : Dec ρ h n φ) :
    ∑ x : V, ∑ k, ∑ S, (if sg x S then 0 else ‖φ k S‖ ^ 2) = h := by
  rw [Finset.sum_comm]
  have e : ∀ k, ∑ x : V, ∑ S, (if sg x S then 0 else ‖φ k S‖ ^ 2) =
      ∑ S, (h : ℝ) * ‖φ k S‖ ^ 2 := by
    intro k
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : φ k S = 0
    · simp [hS]
    · rw [← D.hole k S hS, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
  rw [Finset.sum_congr rfl fun k _ => e k]
  simp_rw [← Finset.mul_sum]
  rw [D.one, mul_one]

private lemma singlet_ex {ρ : Module.End ℂ (Fock (V × Fin 2))} {n : ℕ}
    {φ : Fin n → Fock (V × Fin 2)}
    (ex : ∀ A : Module.End ℂ (Fock (V × Fin 2)), stateExpect A ρ =
      ∑ k, ∑ S, (starRingEnd ℂ (φ k S) * (A (φ k)) S).re) {x y : V} (hxy : x ≠ y) :
    stateExpect (singletOp x y) ρ = ∑ k, ∑ S, pn x y (φ k) S ^ 2 := by
  rw [ex]
  exact Finset.sum_congr rfl fun k _ => singlet_quad hxy (φ k)

private lemma singlet_ex_nonneg {ρ : Module.End ℂ (Fock (V × Fin 2))} (hpos : ρ.IsPositive)
    {x y : V} (hxy : x ≠ y) : 0 ≤ stateExpect (singletOp x y) ρ := by
  obtain ⟨n, φ, _, hA⟩ := state_decomp hpos
  rw [singlet_ex hA hxy]
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun S _ => sq_nonneg _

private lemma dot_add {ρ : Module.End ℂ (Fock (V × Fin 2))} {h n : ℕ}
    {φ : Fin n → Fock (V × Fin 2)} (D : Dec ρ h n φ) (x y : V) :
    stateExpect (spinDotOp x y) ρ + stateExpect (singletOp x y) ρ =
      ∑ k, ∑ S, (if sg x S ∧ sg y S then ‖φ k S‖ ^ 2 / 4 else 0) := by
  rw [D.ex, D.ex, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  have e : (singletOp x y (φ k)) S = 1 / 4 * ((singleOp x * singleOp y) (φ k)) S
      - (spinDotOp x y (φ k)) S := rfl
  rw [← Complex.add_re, ← mul_add, e, add_sub_cancel, single2_ap]
  split_ifs
  · have : starRingEnd ℂ (φ k S) * (1 / 4 * φ k S) =
        ((1 / 4 : ℝ) : ℂ) * (starRingEnd ℂ (φ k S) * φ k S) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, conj_self_re]; ring
  · simp

private lemma dot_add_le {ρ : Module.End ℂ (Fock (V × Fin 2))} {h n : ℕ}
    {φ : Fin n → Fock (V × Fin 2)} (D : Dec ρ h n φ) (x y : V) :
    stateExpect (spinDotOp x y) ρ + stateExpect (singletOp x y) ρ ≤ 1 / 4 := by
  have e : (1 / 4 : ℝ) = ∑ k, ∑ S, ‖φ k S‖ ^ 2 / 4 := by
    simp_rw [← Finset.sum_div]
    rw [D.one]
  rw [dot_add D, e]
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun S _ => ?_
  split_ifs
  · exact le_rfl
  · positivity

private lemma dot_add_ge {ρ : Module.End ℂ (Fock (V × Fin 2))} {h n : ℕ}
    {φ : Fin n → Fock (V × Fin 2)} (D : Dec ρ h n φ) (x y : V) :
    1 / 4 - (∑ k, ∑ S, (if sg x S then 0 else ‖φ k S‖ ^ 2) +
        ∑ k, ∑ S, (if sg y S then 0 else ‖φ k S‖ ^ 2)) ≤
      stateExpect (spinDotOp x y) ρ + stateExpect (singletOp x y) ρ := by
  have e : (1 / 4 : ℝ) = ∑ k, ∑ S, ‖φ k S‖ ^ 2 / 4 := by
    simp_rw [← Finset.sum_div]
    rw [D.one]
  rw [dot_add D, e, sub_le_iff_le_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  have := sq_nonneg ‖φ k S‖
  split_ifs <;> first | linarith | (exfalso; tauto)

private lemma card_site (d : Dim) (L : ℕ) [NeZero L] :
    Fintype.card (Site d.toNat L) = torusSites d L := by
  unfold Site torusSites
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma sites_pos (d : Dim) (L : ℕ) [NeZero L] : (0 : ℝ) < (torusSites d L : ℝ) := by
  rw [← card_site]
  exact Nat.cast_pos.mpr Fintype.card_pos

private lemma dec_torus {d : Dim} {L h : ℕ} [NeZero L]
    {ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))}
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    (hrange : LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - h))
    (hh : h ≤ torusSites d L) :
    ∃ (n : ℕ) (φ : Fin n → Fock (Site d.toNat L × Fin 2)), Dec ρ h n φ := by
  rw [← card_site] at hrange hh
  exact dec_of_state hpos htr hrange hh

private lemma ne_shift {G : Type*} [AddCommGroup G] {y : G} (hy : y ≠ 0) (x : G) : x ≠ x + y :=
  fun h => hy (by simpa using h)

/-- On the projected space with `h` holes (hole density `δ = h / N`), for `y ≠ 0`,
`|(1/4 - avgSpinDot ρ y) - avgSinglet ρ y| ≤ 2 δ` (actually `0 ≤ (1/4 - avgSpinDot) - avgSinglet ≤ δ/2`,
since `1/4 - S_x · S_y - P_{xy} = (1/4)(1 - n_x n_y)` on the projected space!). -/
theorem avgSpinDot_sub_avgSinglet {d : Dim} {L h : ℕ} [NeZero L]
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    (hrange : LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - h))
    (hh : h ≤ torusSites d L) (y : Site d.toNat L) (hy : y ≠ 0) :
    |((1 / 4 : ℝ) - avgSpinDot ρ y) - avgSinglet ρ y| ≤ 2 * holeDensity d L h := by
  obtain ⟨n, φ, D⟩ := dec_torus hpos htr hrange hh
  have hN := sites_pos d L
  have hm := dec_mass D
  have hm2 : ∑ x : Site d.toNat L, ∑ k, ∑ S, (if sg (x + y) S then 0 else ‖φ k S‖ ^ 2) = h := by
    rw [← hm]
    exact Equiv.sum_comp (Equiv.addRight y)
      (fun x => ∑ k, ∑ S, (if sg x S then 0 else ‖φ k S‖ ^ 2))
  have hc : ∑ _x : Site d.toNat L, (1 / 4 : ℝ) = torusSites d L * (1 / 4) := by
    rw [Finset.sum_const, Finset.card_univ, card_site, nsmul_eq_mul]
  have up : ∑ x : Site d.toNat L, (stateExpect (spinDotOp x (x + y)) ρ +
      stateExpect (singletOp x (x + y)) ρ) ≤ torusSites d L * (1 / 4) := by
    rw [← hc]
    exact Finset.sum_le_sum fun x _ => dot_add_le D x (x + y)
  have lo : torusSites d L * (1 / 4) - 2 * h ≤ ∑ x : Site d.toNat L,
      (stateExpect (spinDotOp x (x + y)) ρ + stateExpect (singletOp x (x + y)) ρ) := by
    have := Finset.sum_le_sum fun (x : Site d.toNat L) (_ : x ∈ Finset.univ) =>
      dot_add_ge D x (x + y)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hm, hm2, hc] at this
    linarith
  rw [Finset.sum_add_distrib] at up lo
  unfold avgSpinDot avgSinglet holeDensity
  generalize ∑ x : Site d.toNat L, stateExpect (spinDotOp x (x + y)) ρ = a at *
  generalize ∑ x : Site d.toNat L, stateExpect (singletOp x (x + y)) ρ = b at *
  have e : (1 / 4 : ℝ) - (torusSites d L : ℝ)⁻¹ * a - (torusSites d L : ℝ)⁻¹ * b =
      (torusSites d L * (1 / 4) - (a + b)) / torusSites d L := by
    field_simp
    ring
  rw [e, abs_le, ← mul_div_assoc, ← neg_div]
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  exact ⟨div_le_div_of_nonneg_right (by linarith) hN.le,
    div_le_div_of_nonneg_right (by linarith) hN.le⟩

/-- For every site `x`, `singletOp x (x + y)` is positive semidefinite for `y ≠ 0`, so `0 ≤ avgSinglet ρ y`. -/
theorem avgSinglet_nonneg {d : Dim} {L : ℕ} [NeZero L]
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) (hpos : ρ.IsPositive)
    (y : Site d.toNat L) (hy : y ≠ 0) :
    0 ≤ avgSinglet ρ y := by
  unfold avgSinglet
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun x _ => singlet_ex_nonneg hpos (ne_shift hy x))

/-- **Three-site spin-swap bound (Section 4.5).**
For any three distinct sites `u, v, w ∈ V` and any vector `ψ ∈ projectedSpace V` whose support has
all three sites `u, v, w` singly occupied, `‖P_{uw} ψ‖ ≤ 2 ‖P_{uv} ψ‖ + ‖P_{vw} ψ‖`. -/
theorem three_site_singlet_norm_le {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (ψ : Fock (V × Fin 2)) (hproj : ψ ∈ projectedSpace V)
    (hsing : singleOp u ψ = ψ ∧ singleOp v ψ = ψ ∧ singleOp w ψ = ψ) :
    ‖singletOp u w ψ‖ ≤ 2 * ‖singletOp u v ψ‖ + ‖singletOp v w ψ‖ := by
  have hz : ∀ S, ¬sg v S → ψ S = 0 := by
    intro S hS
    have h : (singleOp v ψ) S = ψ S := by rw [hsing.2.1]
    rw [single_ap, if_neg hS] at h
    exact h.symm
  have T := mink4 (pn u w ψ) (pn u v ψ) (fun S => pn v w ψ (sw u v S))
    (fun S => pn u v ψ (sw v w (sw u v S))) (fun S => if sg v S then 0 else pn u w ψ S)
    (pn_nonneg u w ψ) (pn_tri huv hvw huw ψ)
  have g0 : ∑ S, (if sg v S then 0 else pn u w ψ S) ^ 2 ≤ 0 := by
    refine (pn_hole huv hvw huw ψ).trans (le_of_eq (Finset.sum_eq_zero fun S _ => ?_))
    split_ifs with h
    · rfl
    · rw [hz S h, norm_zero]; norm_num
  rw [sum_sw u v (fun S => pn v w ψ S ^ 2), sum_sw u v (fun S => pn u v ψ (sw v w S) ^ 2),
    sum_sw v w (fun S => pn u v ψ S ^ 2), Real.sqrt_eq_zero_of_nonpos g0] at T
  rw [norm_singlet, norm_singlet, norm_singlet]
  linarith

/-- **Minkowski triangle inequality for `a(y)^{1/2}` (Section 4.5).**
For any projected `h`-hole state `ρ` on `(ℤ / Lℤ)^d` with `h ≤ N`, and any `y, z ∈ Λ` with
`y ≠ 0`, `z ≠ 0`, `z ≠ y`,
`Real.sqrt (avgSinglet ρ y) ≤ 2 * Real.sqrt (avgSinglet ρ z) + Real.sqrt (avgSinglet ρ (y - z)) + Real.sqrt 3 * Real.sqrt (holeDensity d L h)`. -/
theorem avgSinglet_sqrt_triangle {d : Dim} {L h : ℕ} [NeZero L]
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    (hrange : LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - h))
    (hh : h ≤ torusSites d L) (y z : Site d.toNat L) (hy : y ≠ 0) (hz : z ≠ 0) (hyz : z ≠ y) :
    Real.sqrt (avgSinglet ρ y) ≤
      2 * Real.sqrt (avgSinglet ρ z) + Real.sqrt (avgSinglet ρ (y - z)) +
        Real.sqrt 3 * Real.sqrt (holeDensity d L h) := by
  obtain ⟨n, φ, D⟩ := dec_torus hpos htr hrange hh
  have hN := sites_pos d L
  have hN' : (0 : ℝ) ≤ (torusSites d L : ℝ)⁻¹ := inv_nonneg.mpr hN.le
  have form : ∀ y' : Site d.toNat L, y' ≠ 0 → avgSinglet ρ y' =
      (torusSites d L : ℝ)⁻¹ * ∑ x, ∑ k, ∑ S, pn x (x + y') (φ k) S ^ 2 := by
    intro y' hy'
    unfold avgSinglet
    rw [Finset.sum_congr rfl fun x _ => singlet_ex D.ex (ne_shift hy' x)]
  have n1 : ∀ x : Site d.toNat L, x + z ≠ x + y := fun x e => hyz (add_left_cancel e)
  have T := mink4 (α := Site d.toNat L × Fin n × Finset (Site d.toNat L × Fin 2))
    (fun i => pn i.1 (i.1 + y) (φ i.2.1) i.2.2)
    (fun i => pn i.1 (i.1 + z) (φ i.2.1) i.2.2)
    (fun i => pn (i.1 + z) (i.1 + y) (φ i.2.1) (sw i.1 (i.1 + z) i.2.2))
    (fun i => pn i.1 (i.1 + z) (φ i.2.1) (sw (i.1 + z) (i.1 + y) (sw i.1 (i.1 + z) i.2.2)))
    (fun i => if sg (i.1 + z) i.2.2 then 0 else pn i.1 (i.1 + y) (φ i.2.1) i.2.2)
    (fun i => pn_nonneg _ _ _ _)
    (fun i => pn_tri (ne_shift hz i.1) (n1 i.1) (ne_shift hy i.1) (φ i.2.1) i.2.2)
  simp only [Fintype.sum_prod_type] at T
  have e2 : ∑ x : Site d.toNat L, ∑ k, ∑ S, pn (x + z) (x + y) (φ k) (sw x (x + z) S) ^ 2 =
      ∑ x : Site d.toNat L, ∑ k, ∑ S, pn x (x + (y - z)) (φ k) S ^ 2 := by
    rw [← Equiv.sum_comp (Equiv.addRight z)
      (fun x : Site d.toNat L => ∑ k, ∑ S, pn x (x + (y - z)) (φ k) S ^ 2)]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
    rw [sum_sw x (x + z) (fun S => pn (x + z) (x + y) (φ k) S ^ 2), Equiv.coe_addRight,
      show x + z + (y - z) = x + y by abel]
  have e3 : ∑ x : Site d.toNat L, ∑ k, ∑ S,
      pn x (x + z) (φ k) (sw (x + z) (x + y) (sw x (x + z) S)) ^ 2 =
      ∑ x : Site d.toNat L, ∑ k, ∑ S, pn x (x + z) (φ k) S ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
    rw [sum_sw x (x + z) (fun S => pn x (x + z) (φ k) (sw (x + z) (x + y) S) ^ 2),
      sum_sw (x + z) (x + y) (fun S => pn x (x + z) (φ k) S ^ 2)]
  have e4 : ∑ x : Site d.toNat L, ∑ k, ∑ S,
      (if sg (x + z) S then 0 else pn x (x + y) (φ k) S) ^ 2 ≤ h := by
    rw [← dec_mass D, ← Equiv.sum_comp (Equiv.addRight z)
      (fun x : Site d.toNat L => ∑ k, ∑ S, (if sg x S then 0 else ‖φ k S‖ ^ 2))]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun k _ =>
      pn_hole (ne_shift hz x) (n1 x) (ne_shift hy x) (φ k)
  rw [e2, e3] at T
  have T4 := Real.sqrt_le_sqrt e4
  have hd : holeDensity d L h = (torusSites d L : ℝ)⁻¹ * h := by
    unfold holeDensity; rw [div_eq_inv_mul]
  rw [form y hy, form z hz, form (y - z) (sub_ne_zero.mpr hyz.symm), hd, Real.sqrt_mul hN',
    Real.sqrt_mul hN', Real.sqrt_mul hN', Real.sqrt_mul hN']
  have s3 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.mpr (by norm_num)
  have p := Real.sqrt_nonneg ((torusSites d L : ℝ)⁻¹)
  have p' := mul_nonneg p (Real.sqrt_nonneg (h : ℝ))
  have q := mul_le_mul_of_nonneg_left (T.trans (by linarith only [T4] :
    _ ≤ √(∑ x : Site d.toNat L, ∑ k, ∑ S, pn x (x + z) (φ k) S ^ 2)
      + √(∑ x : Site d.toNat L, ∑ k, ∑ S, pn x (x + (y - z)) (φ k) S ^ 2)
      + √(∑ x : Site d.toNat L, ∑ k, ∑ S, pn x (x + z) (φ k) S ^ 2) + √(h : ℝ))) p
  nlinarith [mul_le_mul_of_nonneg_right s3 p']

/-! ### Coordinates on the torus -/

private lemma coord_cast {L : ℕ} [NeZero L] (a : ZMod L) : ((torusCoord a : ℤ) : ZMod L) = a := by
  unfold torusCoord
  split_ifs
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_self, sub_zero]

private lemma coord_abs {L : ℕ} [NeZero L] (a : ZMod L) :
    ((min a.val (L - a.val) : ℕ) : ℤ) = |torusCoord a| := by
  have h := ZMod.val_lt a
  unfold torusCoord
  split_ifs with h2
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_nonpos (by omega)]; omega

/-- The coordinate is the shortest integer representative. -/
private lemma coord_min {L : ℕ} [NeZero L] {a : ZMod L} {n : ℤ} (h : (n : ZMod L) = a) :
    |torusCoord a| ≤ |n| := by
  rw [← coord_abs]
  have hv := ZMod.val_lt a
  have h1 : ((a.val : ℤ) : ZMod L) = (n : ZMod L) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, h]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).mp h1
  rcases le_or_gt 0 k with h0 | h0
  · have h3 : 0 ≤ (L : ℤ) * k := mul_nonneg (by omega) h0
    have h4 := le_abs_self n
    omega
  · have h3 : (L : ℤ) * k ≤ -(L : ℤ) := by nlinarith [(Int.natCast_nonneg L)]
    have h4 := neg_le_abs n
    omega

private lemma coord_minR {L : ℕ} [NeZero L] {a : ZMod L} {n : ℤ} (h : (n : ZMod L) = a) :
    |(torusCoord a : ℝ)| ≤ |(n : ℝ)| := by
  exact_mod_cast coord_min h

private lemma coord_add {L : ℕ} [NeZero L] (a b : ZMod L) :
    |(torusCoord (a + b) : ℝ)| ≤ |(torusCoord a : ℝ)| + |(torusCoord b : ℝ)| := by
  have h := coord_minR (a := a + b) (n := torusCoord a + torusCoord b)
    (by rw [Int.cast_add, coord_cast, coord_cast])
  rw [Int.cast_add] at h
  exact h.trans (abs_add_le _ _)

private lemma coord_sub {L : ℕ} [NeZero L] (a b : ZMod L) :
    |(torusCoord (a - b) : ℝ)| ≤ |(torusCoord a : ℝ)| + |(torusCoord b : ℝ)| := by
  have h := coord_minR (a := a - b) (n := torusCoord a - torusCoord b)
    (by rw [Int.cast_sub, coord_cast, coord_cast])
  rw [Int.cast_sub] at h
  exact h.trans (abs_sub _ _)

/-- The interval of side `2 s` around `0`. -/
private def ivl (L : ℕ) [NeZero L] (s : ℝ) : Finset (ZMod L) :=
  Finset.univ.filter fun a => |(torusCoord a : ℝ)| ≤ s

private lemma ivl_le (L : ℕ) [NeZero L] {s : ℝ} (hs : 0 ≤ s) :
    ((ivl L s).card : ℝ) ≤ 2 * s + 1 := by
  have h1 : (ivl L s).card ≤ (Finset.Icc (-⌊s⌋) ⌊s⌋).card := by
    refine Finset.card_le_card_of_injOn (fun a => torusCoord a) (fun a ha => ?_)
      (fun a _ b _ hab => ?_)
    · have h2 := abs_le.mp (Finset.mem_filter.mp ha).2
      refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr h2.2⟩)
      have h3 : -torusCoord a ≤ ⌊s⌋ := Int.le_floor.mpr (by push_cast; linarith [h2.1])
      show -⌊s⌋ ≤ torusCoord a
      omega
    · rw [← coord_cast a, ← coord_cast b]
      exact congrArg _ hab
  have h0 : 0 ≤ ⌊s⌋ := Int.floor_nonneg.mpr hs
  rw [Int.card_Icc] at h1
  have h2 : ((ivl L s).card : ℤ) ≤ 2 * ⌊s⌋ + 1 := by omega
  have h3 : ((ivl L s).card : ℝ) ≤ 2 * (⌊s⌋ : ℝ) + 1 := by exact_mod_cast h2
  linarith [Int.floor_le s]

private lemma ivl_ge (L : ℕ) [NeZero L] {s : ℝ} (hs : 0 ≤ s) (hL : s < L) :
    s ≤ ((ivl L s).card : ℝ) := by
  have h1 : (Finset.range (⌊s⌋₊ + 1)).card ≤ (ivl L s).card := by
    have hf : ⌊s⌋₊ < L := (Nat.floor_lt hs).mpr hL
    refine Finset.card_le_card_of_injOn (fun n => (n : ZMod L)) (fun n hn => ?_)
      (fun a ha b hb hab => ?_)
    · have hn' := Finset.mem_range.mp (Finset.mem_coe.mp hn)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have h2 := coord_minR (a := (n : ZMod L)) (n := (n : ℤ)) (Int.cast_natCast n)
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] at h2
      have h3 : (n : ℝ) ≤ (⌊s⌋₊ : ℝ) := by exact_mod_cast (by omega : n ≤ ⌊s⌋₊)
      exact h2.trans (h3.trans (Nat.floor_le hs))
    · have ha' := Finset.mem_range.mp (Finset.mem_coe.mp ha)
      have hb' := Finset.mem_range.mp (Finset.mem_coe.mp hb)
      have h2 : ((a : ZMod L)).val = ((b : ZMod L)).val := congrArg ZMod.val hab
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h2
  rw [Finset.card_range] at h1
  have h2 : ((⌊s⌋₊ : ℝ) + 1) ≤ (ivl L s).card := by exact_mod_cast h1
  linarith [Nat.lt_floor_add_one s]

/-- The cube of side `2 s` around `0`. -/
private def tcube (d L : ℕ) [NeZero L] (s : ℝ) : Finset (Site d L) :=
  Fintype.piFinset fun _ : Fin d => ivl L s

private lemma mem_tcube {d L : ℕ} [NeZero L] {s : ℝ} {y : Site d L} :
    y ∈ tcube d L s ↔ ∀ j, |(torusCoord (y j) : ℝ)| ≤ s := by
  rw [tcube, Fintype.mem_piFinset]
  simp only [ivl, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma card_tcube (d L : ℕ) [NeZero L] (s : ℝ) :
    ((tcube d L s).card : ℝ) = ((ivl L s).card : ℝ) ^ d := by
  rw [tcube, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow]

/-- The square of the distance to `0`. -/
private def nsq {d L : ℕ} (y : Site d L) : ℝ := ∑ j, |(torusCoord (y j) : ℝ)| ^ 2

private lemma nsq_pos {d L : ℕ} [NeZero L] {y : Site d L} (hy : y ≠ 0) : 0 < nsq y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ j, ?_⟩
  have h : torusCoord (y j) ≠ 0 := by
    intro h
    have h2 := coord_cast (y j)
    rw [h, Int.cast_zero] at h2
    exact hj h2.symm
  have h2 : (torusCoord (y j) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h
  positivity

private lemma nsq_zero {d L : ℕ} [NeZero L] : nsq (0 : Site d L) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have h := coord_minR (L := L) (a := (0 : Site d L) j) (n := 0) Int.cast_zero
  rw [Int.cast_zero, abs_zero] at h
  rw [le_antisymm h (abs_nonneg _)]
  norm_num

private lemma nsq_cube {d L : ℕ} [NeZero L] {s : ℝ} (hd : d ≤ 3) (hs : 0 ≤ s) {y : Site d L}
    (hy : y ∈ tcube d L s) : nsq y ≤ 3 * s ^ 2 := by
  have h1 : nsq y ≤ ∑ _j : Fin d, s ^ 2 :=
    Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (abs_nonneg _) (mem_tcube.mp hy j) 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 : (d : ℝ) ≤ 3 := by exact_mod_cast hd
  nlinarith [sq_nonneg s]

private lemma cube_of_nsq {d L : ℕ} [NeZero L] {s : ℝ} (hs : 0 ≤ s) {y : Site d L}
    (hy : nsq y ≤ s ^ 2) : y ∈ tcube d L s := by
  refine mem_tcube.mpr fun j => ?_
  have h1 : |(torusCoord (y j) : ℝ)| ^ 2 ≤ nsq y :=
    Finset.single_le_sum (f := fun j => |(torusCoord (y j) : ℝ)| ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact le_of_sq_le_sq (h1.trans hy) hs

private lemma nsq_sub {d L : ℕ} [NeZero L] (y z : Site d L) :
    nsq (y - z) ≤ 2 * nsq y + 2 * nsq z := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := coord_sub (y j) (z j)
  have h0 := abs_nonneg (torusCoord ((y - z) j) : ℝ)
  have h1 := pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (|(torusCoord (y j) : ℝ)| - |(torusCoord (z j) : ℝ)|)]

/-- The punctured ball in the squared distance. -/
private def pball (d L : ℕ) [NeZero L] (r : ℝ) : Finset (Site d L) :=
  Finset.univ.filter fun y => 0 < nsq y ∧ nsq y ≤ (2 * r) ^ 2

private lemma mem_pball {d L : ℕ} [NeZero L] {r : ℝ} {y : Site d L} :
    y ∈ pball d L r ↔ y ≠ 0 ∧ nsq y ≤ (2 * r) ^ 2 := by
  rw [pball, Finset.mem_filter]
  refine ⟨fun h => ⟨fun e => ?_, h.2.2⟩, fun h => ⟨Finset.mem_univ _, nsq_pos h.1, h.2⟩⟩
  have := h.2.1
  rw [e, nsq_zero] at this
  exact lt_irrefl _ this

/-- Sizes of the big box, the small box and the ball. -/
private lemma box_sizes {d L : ℕ} [NeZero L] (hd2 : 2 ≤ d) (hd : d ≤ 3) {r : ℝ} (hr : 4 ≤ r)
    (hL : r < L) :
    0 < ((tcube d L r).card : ℝ) ∧ 0 < ((pball d L r).card : ℝ) ∧
    2 * r ≤ ((tcube d L (3 * r)).card : ℝ) ∧
    ((tcube d L (3 * r)).card : ℝ) ^ 2 ≤
      (2 * 49 ^ d) * (((tcube d L r).card : ℝ) * ((pball d L r).card : ℝ)) := by
  have h0 : (0 : ℝ) ≤ r := by linarith
  have h1 := ivl_ge L h0 hL
  have h2 := ivl_le L (show 0 ≤ 3 * r by linarith)
  have hm : (tcube d L r).card ≤ (tcube d L (3 * r)).card :=
    Finset.card_le_card fun y hy => mem_tcube.mpr fun j => (mem_tcube.mp hy j).trans (by linarith)
  have hm' : ((tcube d L r).card : ℝ) ≤ (tcube d L (3 * r)).card := by exact_mod_cast hm
  have hb : (tcube d L r).card ≤ (pball d L r).card + 1 := by
    have h3 : tcube d L r ⊆ insert 0 (pball d L r) := by
      intro y hy
      by_cases e : y = 0
      · exact Finset.mem_insert.mpr (Or.inl e)
      · refine Finset.mem_insert.mpr (Or.inr (mem_pball.mpr ⟨e, ?_⟩))
        have := nsq_cube hd h0 hy
        nlinarith [sq_nonneg r]
    exact (Finset.card_le_card h3).trans (Finset.card_insert_le _ _)
  have hb' : ((tcube d L r).card : ℝ) ≤ (pball d L r).card + 1 := by exact_mod_cast hb
  have hq : 2 * r ≤ ((tcube d L r).card : ℝ) := by
    rw [card_tcube]
    have h4 : (1 : ℝ) ≤ (ivl L r).card := by linarith
    calc 2 * r ≤ ((ivl L r).card : ℝ) ^ 2 := by nlinarith
      _ ≤ _ := pow_le_pow_right₀ h4 hd2
  have hM : ((tcube d L (3 * r)).card : ℝ) ≤ 7 ^ d * (tcube d L r).card := by
    rw [card_tcube, card_tcube, ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) d
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have e : ((49 : ℝ)) ^ d = 7 ^ d * 7 ^ d := by rw [← mul_pow]; norm_num
  have h7 : (0 : ℝ) < 7 ^ d := by positivity
  rw [e]
  generalize ((tcube d L r).card : ℝ) = q at *
  generalize ((tcube d L (3 * r)).card : ℝ) = m at *
  generalize ((pball d L r).card : ℝ) = b at *
  generalize (7 : ℝ) ^ d = c at *
  have hq0 : 0 ≤ q := by linarith
  calc m ^ 2 ≤ (c * q) ^ 2 := pow_le_pow_left₀ (by linarith) hM 2
    _ = c * c * (q * q) := by ring
    _ ≤ c * c * (q * (2 * b)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hq0) ?_
        positivity
    _ = _ := by ring

/-- Pigeonhole: a good intermediate point. -/
private lemma pigeon {d L : ℕ} [NeZero L] (hd2 : 2 ≤ d) (hd : d ≤ 3) {r : ℝ} (hr : 4 ≤ r)
    (hL : r < L) (a : Site d L → ℝ) {η : ℝ} (hη : 0 < η) (ha : ∀ y, y ≠ 0 → 0 ≤ a y)
    (hav : ((pball d L r).card : ℝ)⁻¹ * ∑ y ∈ pball d L r, a y ≤ η / 8000)
    (y : Site d L) (hy : nsq y ≤ r ^ 2) :
    ∃ z, z ≠ 0 ∧ z ≠ y ∧ a z ≤ η ∧ a (y - z) ≤ η := by
  classical
  have hr2 : (0 : ℝ) ≤ r / 2 := by linarith
  have s1 := ivl_ge L hr2 (by linarith : r / 2 < L)
  have s2 := ivl_le L (show 0 ≤ 2 * r by linarith)
  have hB0 := (box_sizes hd2 hd hr hL).2.1
  let Z := (pball d L r).filter fun z => η < a z
  have hZ : (Z.card : ℝ) * η ≤ ((pball d L r).card : ℝ) * (η / 8000) := by
    have h1 : (Z.card : ℝ) * η ≤ ∑ y ∈ pball d L r, a y := by
      calc (Z.card : ℝ) * η = ∑ _z ∈ Z, η := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ Z, a z := Finset.sum_le_sum fun z hz => (Finset.mem_filter.mp hz).2.le
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun z hz _ => ha z (mem_pball.mp hz).1
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hav hB0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hB0.ne', one_mul] at h2
  have hZ' : (Z.card : ℝ) * 8000 ≤ (pball d L r).card := by
    have h1 : ((Z.card : ℝ) * 8000 - (pball d L r).card) * η ≤ 0 := by linarith
    have h2 := nonpos_of_mul_nonpos_left h1 hη
    linarith
  have hBc : ((pball d L r).card : ℝ) ≤ 1000 * (tcube d L (r / 2)).card := by
    have h1 : (pball d L r).card ≤ (tcube d L (2 * r)).card :=
      Finset.card_le_card fun z hz => cube_of_nsq (by linarith) (mem_pball.mp hz).2
    have h2 : ((pball d L r).card : ℝ) ≤ (tcube d L (2 * r)).card := by exact_mod_cast h1
    have h3 : ((tcube d L (2 * r)).card : ℝ) ≤ 10 ^ d * (tcube d L (r / 2)).card := by
      rw [card_tcube, card_tcube, ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) d
    have h4 : (10 : ℝ) ^ d ≤ 10 ^ 3 := pow_le_pow_right₀ (by norm_num) hd
    have h5 : (0 : ℝ) ≤ (tcube d L (r / 2)).card := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h4 h5]
  have hC4 : (4 : ℝ) ≤ (tcube d L (r / 2)).card := by
    rw [card_tcube]
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd2
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) d
  let bad := ({0, y} : Finset (Site d L)) ∪ (Z ∪ Z.image fun z => y - z)
  have hbad : bad.card ≤ 2 + (Z.card + Z.card) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_two
      ((Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl Finset.card_image_le)))
  have hlt : bad.card < (tcube d L (r / 2)).card := by
    have h1 : ((2 + (Z.card + Z.card) : ℕ) : ℝ) < (tcube d L (r / 2)).card := by
      push_cast; linarith
    exact lt_of_le_of_lt hbad (by exact_mod_cast h1)
  obtain ⟨z, hz, hzb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [bad, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or,
    Finset.mem_image, not_exists, not_and] at hzb
  obtain ⟨⟨z0, zy⟩, z1, z2⟩ := hzb
  have hzn := nsq_cube hd hr2 hz
  have hr' : 0 ≤ r ^ 2 := sq_nonneg r
  refine ⟨z, z0, zy, ?_, ?_⟩
  · by_contra h
    exact z1 (Finset.mem_filter.mpr ⟨mem_pball.mpr ⟨z0, by nlinarith⟩, not_le.mp h⟩)
  · by_contra h
    refine z2 (y - z) (Finset.mem_filter.mpr
      ⟨mem_pball.mpr ⟨sub_ne_zero.mpr (Ne.symm zy), ?_⟩, not_le.mp h⟩) (sub_sub_cancel y z)
    have := nsq_sub y z
    nlinarith

private lemma sum_shift_le {G : Type*} [AddCommGroup G] {f : G → ℝ} (hf : ∀ g, 0 ≤ f g)
    (A B : Finset G) (x : G) (h : ∀ a ∈ A, x + a ∈ B) : ∑ a ∈ A, f (x + a) ≤ ∑ b ∈ B, f b := by
  classical
  rw [← Finset.sum_image (f := f) (g := fun a => x + a) (fun a _ b _ e => add_left_cancel e)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun g _ _ => hf g
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  exact h a ha

/-- Every shift `y ∈ B` occurs at least `|Q|` times in each box. -/
private lemma box_sum {G : Type*} [AddCommGroup G] [Fintype G] {F : G → G → ℝ}
    (hF : ∀ u v, 0 ≤ F u v) (Q B : Finset G) (W : G → Finset G)
    (h1 : ∀ x, ∀ q ∈ Q, x + q ∈ W x) (h2 : ∀ x, ∀ q ∈ Q, ∀ y ∈ B, x + q + y ∈ W x) :
    (Q.card : ℝ) * ∑ y ∈ B, ∑ x, F x (x + y) ≤ ∑ x, ∑ u ∈ W x, ∑ v ∈ W x, F u v := by
  have e : (Q.card : ℝ) * ∑ y ∈ B, ∑ x, F x (x + y) =
      ∑ x, ∑ q ∈ Q, ∑ y ∈ B, F (x + q) (x + q + y) := by
    calc (Q.card : ℝ) * ∑ y ∈ B, ∑ x, F x (x + y)
        = ∑ _q ∈ Q, ∑ y ∈ B, ∑ x, F x (x + y) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ q ∈ Q, ∑ x, ∑ y ∈ B, F (x + q) (x + q + y) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_comm]
          exact (Equiv.sum_comp (Equiv.addRight q) (fun x => ∑ y ∈ B, F x (x + y))).symm
      _ = _ := Finset.sum_comm
  rw [e]
  refine Finset.sum_le_sum fun x _ => ?_
  refine le_trans (Finset.sum_le_sum fun q hq =>
    sum_shift_le (hF (x + q)) B (W x) (x + q) (h2 x q hq)) ?_
  exact sum_shift_le (f := fun u => ∑ v ∈ W x, F u v)
    (fun u => Finset.sum_nonneg fun v _ => hF u v) Q (W x) x (h1 x)

/-- The arithmetic at the end of the box bound. -/
private lemma box_arith {m q b s t r K : ℝ} (hq : 0 < q) (hb : 0 < b) (hr : 0 < r)
    (hm : 2 * r ≤ m) (hK : 0 < K) (hs : 0 ≤ s) (hmK : m ^ 2 ≤ K * (q * b))
    (h : q * s ≤ m ^ 2 / 4 * t + m / 2) : b⁻¹ * s ≤ K * (t + 1 / r) := by
  have hm0 : 0 < m := by linarith
  have hm2 : 0 < m ^ 2 := by positivity
  have e : m ^ 2 / 4 * t + m / 2 = m ^ 2 * (t / 4 + 1 / m / 2) := by
    field_simp
  rw [e] at h
  have h4 : 0 ≤ t / 4 + 1 / m / 2 :=
    nonneg_of_mul_nonneg_right ((mul_nonneg hq.le hs).trans h) hm2
  have h5 := h.trans (mul_le_mul_of_nonneg_right hmK h4)
  have h6 : s ≤ K * b * (t / 4 + 1 / m / 2) := by
    refine le_of_mul_le_mul_left ?_ hq
    calc q * s ≤ _ := h5
      _ = _ := by ring
  have h7 : t / 4 + 1 / m / 2 ≤ t + 1 / r := by
    have h8 : 2 * (1 / m) ≤ 1 / r := by
      rw [mul_one_div, div_le_div_iff₀ hm0 hr]
      linarith
    linarith
  rw [inv_mul_le_iff₀ hb]
  calc s ≤ _ := h6
    _ ≤ K * b * (t + 1 / r) := mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = _ := by ring

private lemma dim_two_le (d : Dim) : 2 ≤ d.toNat := by cases d <;> decide

private lemma dim_le_three (d : Dim) : d.toNat ≤ 3 := by cases d <;> decide

private lemma window_card (d : Dim) (L : ℕ) [NeZero L] (R' ℓ : ℝ) (x : Site d.toNat L) :
    (windowBox d L R' (6 * ℓ) x).card = (tcube d.toNat L (3 * (ℓ * R'))).card := by
  refine Finset.card_nbij' (fun y => y - x) (fun y => y + x) (fun y hy => ?_) (fun y hy => ?_)
    (fun y _ => sub_add_cancel y x) (fun y _ => add_sub_cancel_right y x)
  · refine Finset.mem_coe.mpr (mem_tcube.mpr fun j => ?_)
    have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2 j
    show |(torusCoord (y j - x j) : ℝ)| ≤ _
    linarith
  · refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩)
    have h := mem_tcube.mp (Finset.mem_coe.mp hy) j
    show |(torusCoord ((y + x) j - x j) : ℝ)| ≤ _
    rw [Pi.add_apply, add_sub_cancel_right]
    linarith

private lemma avg_arith {N m A : ℝ} (hN : 0 < N) (hm : 0 < m) :
    N⁻¹ * (N * (m ^ 2 / 4 + m / 2) - A) =
      m ^ 2 / 4 * (1 - N⁻¹ * (A / ((1 / 2 : ℝ) * m) ^ 2)) + m / 2 := by
  have e : m ^ 2 / 4 * (A / ((1 / 2 : ℝ) * m) ^ 2) = A := by
    field_simp
    try ring
  have e1 : N⁻¹ * N = 1 := inv_mul_cancel₀ hN.ne'
  linear_combination (m ^ 2 / 4 + m / 2) * e1 + N⁻¹ * e

/-- The box bound for real numbers `E x` and `F u v`. -/
private lemma box_main (d : Dim) {ℓ R' : ℝ} {L : ℕ} [NeZero L] (hr : 4 ≤ ℓ * R')
    (hL : 6 * ℓ * R' + 4 ≤ (L : ℝ)) (E : Site d.toNat L → ℝ)
    (F : Site d.toNat L → Site d.toNat L → ℝ) (hF : ∀ u v, 0 ≤ F u v)
    (h : ∀ x, E x + ∑ u ∈ windowBox d L R' (6 * ℓ) x, ∑ v ∈ windowBox d L R' (6 * ℓ) x, F u v ≤
      ((windowBox d L R' (6 * ℓ) x).card : ℝ) ^ 2 / 4
        + ((windowBox d L R' (6 * ℓ) x).card : ℝ) / 2) :
    ((pball d.toNat L (ℓ * R')).card : ℝ)⁻¹ * ∑ y ∈ pball d.toNat L (ℓ * R'),
        (torusSites d L : ℝ)⁻¹ * ∑ x, F x (x + y) ≤
      (2 * 49 ^ d.toNat) * ((1 - (torusSites d L : ℝ)⁻¹ * ∑ x,
        E x / ((1 / 2 : ℝ) * ((windowBox d L R' (6 * ℓ) x).card : ℝ)) ^ 2) + 1 / (ℓ * R')) := by
  have hN := sites_pos d L
  obtain ⟨hq, hb, hm, hK⟩ := box_sizes (L := L) (dim_two_le d) (dim_le_three d) hr (by linarith)
  have hs := box_sum hF (tcube d.toNat L (ℓ * R')) (pball d.toNat L (ℓ * R'))
    (windowBox d L R' (6 * ℓ))
    (fun x q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
      have h1 := mem_tcube.mp hq j
      rw [Pi.add_apply, add_sub_cancel_left]
      linarith⟩)
    (fun x q hq y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
      have h1 := mem_tcube.mp hq j
      have h2 := mem_tcube.mp (cube_of_nsq (by linarith) (mem_pball.mp hy).2) j
      have h3 := coord_add (q j) (y j)
      rw [Pi.add_apply, Pi.add_apply, add_assoc, add_sub_cancel_left]
      linarith⟩)
  simp only [window_card] at h ⊢
  have hsum := Finset.sum_le_sum fun (x : Site d.toNat L) (_ : x ∈ Finset.univ) => h x
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_site, nsmul_eq_mul] at hsum
  have hS : 0 ≤ ∑ y ∈ pball d.toNat L (ℓ * R'), ∑ x, F x (x + y) :=
    Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ => hF _ _
  rw [← Finset.mul_sum, ← Finset.sum_div]
  generalize ∑ y ∈ pball d.toNat L (ℓ * R'), ∑ x, F x (x + y) = s at *
  have hm0 : (0 : ℝ) < (tcube d.toNat L (3 * (ℓ * R'))).card := by linarith
  refine box_arith hq hb (by linarith) hm (by positivity)
    (mul_nonneg (inv_nonneg.mpr hN.le) hS) hK ?_
  have hfin := hs.trans (le_sub_iff_add_le'.mpr hsum)
  have h1 := mul_le_mul_of_nonneg_left hfin (inv_nonneg.mpr hN.le)
  refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
  · ring
  · exact avg_arith hN hm0

private lemma coord_absR {L : ℕ} [NeZero L] (a : ZMod L) :
    ((min a.val (L - a.val) : ℕ) : ℝ) = |(torusCoord a : ℝ)| := by
  rw [← Int.cast_abs, ← coord_abs, Int.cast_natCast]

private lemma ev_of_liminf {u : ℕ → ℝ} {c : ℝ} (h : (1 : ℝ) ≤ Filter.liminf u Filter.atTop)
    (hc : c < 1) : ∀ᶠ n in Filter.atTop, c < u n := by
  rw [Filter.liminf_eq] at h
  have hne : {a | ∀ᶠ n in Filter.atTop, a ≤ u n}.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro e
    rw [e, Real.sSup_empty] at h
    linarith
  obtain ⟨a, ha, hca⟩ := exists_lt_of_lt_csSup hne (lt_of_lt_of_le hc h)
  have ha' : ∀ᶠ n in Filter.atTop, a ≤ u n := ha
  exact ha'.mono fun n hn => lt_of_lt_of_le hca hn

/-! ### The box spin -/

private lemma ex_sum {ι α : Type*} [Fintype ι] [DecidableEq ι] (s : Finset α)
    (f : α → Module.End ℂ (Fock ι)) (ρ : Module.End ℂ (Fock ι)) :
    stateExpect (∑ a ∈ s, f a) ρ = ∑ a ∈ s, stateExpect (f a) ρ := by
  unfold stateExpect
  rw [Finset.sum_mul, map_sum, Complex.re_sum]

private lemma boxSpinSq_eq (W : Finset V) :
    boxSpinSq W = ∑ u ∈ W, ∑ v ∈ W, spinDotOp u v := by
  unfold boxSpinSq boxSpinComp spinDotOp
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_comm

private lemma dot_self_le {ρ : Module.End ℂ (Fock (V × Fin 2))} {h n : ℕ}
    {φ : Fin n → Fock (V × Fin 2)} (D : Dec ρ h n φ) (x : V) :
    stateExpect (spinDotOp x x) ρ ≤ 3 / 4 := by
  have e : (3 / 4 : ℝ) = ∑ k, ∑ S, 3 / 4 * ‖φ k S‖ ^ 2 := by
    simp_rw [← Finset.mul_sum]
    rw [D.one, mul_one]
  rw [D.ex, e]
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun S _ => ?_
  have e2 : (spinDotOp x x (φ k)) S = if sg x S then 3 / 4 * φ k S else 0 :=
    spinDot_self x (φ k) S
  rw [e2]
  by_cases hs : sg x S
  · rw [if_pos hs]
    have e3 : starRingEnd ℂ (φ k S) * (3 / 4 * φ k S) =
        ((3 / 4 : ℝ) : ℂ) * (starRingEnd ℂ (φ k S) * φ k S) := by push_cast; ring
    exact le_of_eq (by rw [e3, Complex.re_ofReal_mul, conj_self_re])
  · rw [if_neg hs, mul_zero, Complex.zero_re]
    positivity

/-- The singlet expectation of a pair, zero on the diagonal. -/
private def pairF (ρ : Module.End ℂ (Fock (V × Fin 2))) (u v : V) : ℝ :=
  if u = v then 0 else stateExpect (singletOp u v) ρ

private lemma pairF_nonneg {ρ : Module.End ℂ (Fock (V × Fin 2))} (hpos : ρ.IsPositive)
    (u v : V) : 0 ≤ pairF ρ u v := by
  unfold pairF
  split_ifs with h
  · exact le_rfl
  · exact singlet_ex_nonneg hpos h

private lemma boxSpin_le {ρ : Module.End ℂ (Fock (V × Fin 2))} {h n : ℕ}
    {φ : Fin n → Fock (V × Fin 2)} (D : Dec ρ h n φ) (W : Finset V) :
    stateExpect (boxSpinSq W) ρ + ∑ u ∈ W, ∑ v ∈ W, pairF ρ u v ≤
      (W.card : ℝ) ^ 2 / 4 + (W.card : ℝ) / 2 := by
  have key : ∀ u v : V, stateExpect (spinDotOp u v) ρ + pairF ρ u v ≤
      (1 / 4 : ℝ) + if u = v then 1 / 2 else 0 := by
    intro u v
    unfold pairF
    by_cases h : u = v
    · subst h
      rw [if_pos rfl, if_pos rfl]
      linarith [dot_self_le D u]
    · rw [if_neg h, if_neg h]
      linarith [dot_add_le D u v]
  have e : ∑ u ∈ W, ∑ v ∈ W, ((1 / 4 : ℝ) + if u = v then 1 / 2 else 0) =
      (W.card : ℝ) ^ 2 / 4 + (W.card : ℝ) / 2 := by
    rw [Finset.sum_congr rfl fun u hu => show
        ∑ v ∈ W, ((1 / 4 : ℝ) + if u = v then 1 / 2 else 0) = (W.card : ℝ) * (1 / 4) + 1 / 2 by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq, if_pos hu],
      Finset.sum_const, nsmul_eq_mul]
    ring
  rw [boxSpinSq_eq, ex_sum, Finset.sum_congr rfl fun u _ => ex_sum W (fun v => spinDotOp u v) ρ,
    ← Finset.sum_add_distrib, ← e]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ => key u v

/-! ### The ball in the distance of the torus -/

private lemma tdist_eq {d L : ℕ} [NeZero L] (y : Site d L) : torusDist y = √(nsq y) := by
  unfold torusDist nsq
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ => by rw [coord_absR])

private lemma tdist_pos {d L : ℕ} [NeZero L] {y : Site d L} : 0 < torusDist y ↔ 0 < nsq y := by
  rw [tdist_eq, Real.sqrt_pos]

private lemma tdist_le {d L : ℕ} [NeZero L] {y : Site d L} {s : ℝ} (hs : 0 ≤ s) :
    torusDist y ≤ s ↔ nsq y ≤ s ^ 2 := by
  rw [tdist_eq, Real.sqrt_le_iff]
  exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩

private lemma pball_eq {d L : ℕ} [NeZero L] {ℓ R' : ℝ} (hr : 0 ≤ ℓ * R') :
    (Finset.univ.filter fun y : Site d L => 0 < torusDist y ∧ torusDist y ≤ 2 * ℓ * R') =
      pball d L (ℓ * R') := by
  ext y
  rw [pball, Finset.mem_filter, Finset.mem_filter, tdist_pos, mul_assoc,
    tdist_le (mul_nonneg two_pos.le hr)]

/-- **Box-average singlet bound from `avgBoxSpinNorm` (Section 4.5).**
For any projected `h`-hole state `ρ` and box `W = windowBox d L R' (6 * ℓ) 0` (with `6 * ℓ * R' < L`),
the average of `avgSinglet ρ y` over `0 < |y| ≤ 2 * ℓ * R'` is controlled by
`(1 - avgBoxSpinNorm d L R' (6 * ℓ) ρ) + C / |W| + 2 * δ`. -/
theorem ball_avg_singlet_le_of_boxSpin (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L h : ℕ) [NeZero L] (R' : ℝ) (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
        0 < R' → 6 * ℓ * R' + 4 ≤ (L : ℝ) → 4 ≤ ℓ * R' → h ≤ torusSites d L →
        ρ.IsPositive → LinearMap.trace ℂ _ ρ = 1 →
        LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
          electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
        let B := Finset.univ.filter fun y : Site d.toNat L => 0 < torusDist y ∧ torusDist y ≤ 2 * ℓ * R'
        (B.card : ℝ)⁻¹ * ∑ y ∈ B, avgSinglet ρ y ≤
          C * ((1 - avgBoxSpinNorm d L R' (6 * ℓ) ρ) + 1 / (ℓ * R') + holeDensity d L h) := by
  refine ⟨2 * 49 ^ d.toNat, by positivity, ?_⟩
  intro L h _ R' ρ hR hL hr hh hpos htr hrange
  obtain ⟨n, φ, D⟩ := dec_torus hpos htr hrange hh
  have hr0 : (0 : ℝ) ≤ ℓ * R' := by linarith
  show ((Finset.univ.filter fun y : Site d.toNat L =>
      0 < torusDist y ∧ torusDist y ≤ 2 * ℓ * R').card : ℝ)⁻¹ *
    ∑ y ∈ (Finset.univ.filter fun y : Site d.toNat L =>
      0 < torusDist y ∧ torusDist y ≤ 2 * ℓ * R'), avgSinglet ρ y ≤ _
  rw [pball_eq hr0]
  have hδ : 0 ≤ holeDensity d L h := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have M := box_main d hr hL (fun x => stateExpect (boxSpinSq (windowBox d L R' (6 * ℓ) x)) ρ)
    (pairF ρ) (pairF_nonneg hpos) (fun x => boxSpin_le D _)
  have e : ∑ y ∈ pball d.toNat L (ℓ * R'), avgSinglet ρ y = ∑ y ∈ pball d.toNat L (ℓ * R'),
      (torusSites d L : ℝ)⁻¹ * ∑ x, pairF ρ x (x + y) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    unfold avgSinglet pairF
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    rw [if_neg (ne_shift (mem_pball.mp hy).1 x)]
  rw [e]
  refine M.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold avgBoxSpinNorm
  exact le_add_of_nonneg_right hδ

/-- The bound at one fixed size. -/
private lemma fixed_size (d : Dim) {ℓ C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (H : ∀ (L h : ℕ) [NeZero L] (R' : ℝ) (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
        0 < R' → 6 * ℓ * R' + 4 ≤ (L : ℝ) → 4 ≤ ℓ * R' → h ≤ torusSites d L →
        ρ.IsPositive → LinearMap.trace ℂ _ ρ = 1 →
        LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
          electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
        let B := Finset.univ.filter fun y : Site d.toNat L => 0 < torusDist y ∧ torusDist y ≤ 2 * ℓ * R'
        (B.card : ℝ)⁻¹ * ∑ y ∈ B, avgSinglet ρ y ≤
          C * ((1 - avgBoxSpinNorm d L R' (6 * ℓ) ρ) + 1 / (ℓ * R') + holeDensity d L h))
    {L h : ℕ} [NeZero L] {R' : ℝ} (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hR : 0 < R') (hL : 6 * ℓ * R' + 4 ≤ (L : ℝ)) (hr : 4 ≤ ℓ * R') (hh : h ≤ torusSites d L)
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    (hrange : LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - h))
    (h1 : 1 - ε / 27 / 8000 / (3 * C) < avgBoxSpinNorm d L R' (6 * ℓ) ρ)
    (h2 : 1 / (ℓ * R') ≤ ε / 27 / 8000 / (3 * C))
    (h3 : holeDensity d L h ≤ ε / 27 / 8000 / (3 * C)) (h4 : holeDensity d L h ≤ ε / 27)
    (y : Site d.toNat L) (hy0 : 0 < torusDist y) (hy : torusDist y ≤ ℓ * R') :
    |(1 / 4 : ℝ) - avgSpinDot ρ y| ≤ ε := by
  have hr0 : (0 : ℝ) ≤ ℓ * R' := by linarith
  have hη : 0 < ε / 27 := by positivity
  have hB := H L h R' ρ hR hL hr hh hpos htr hrange
  have hB' : ((pball d.toNat L (ℓ * R')).card : ℝ)⁻¹ * ∑ y ∈ pball d.toNat L (ℓ * R'),
      avgSinglet ρ y ≤ ε / 27 / 8000 := by
    rw [← pball_eq hr0]
    refine le_trans hB ?_
    have e : C * (3 * (ε / 27 / 8000 / (3 * C))) = ε / 27 / 8000 := by
      field_simp
    calc _ ≤ C * (3 * (ε / 27 / 8000 / (3 * C))) :=
          mul_le_mul_of_nonneg_left (by linarith) hC.le
      _ = _ := e
  have hyn : y ≠ 0 := by
    intro e
    rw [tdist_pos, e, nsq_zero] at hy0
    exact lt_irrefl _ hy0
  obtain ⟨z, z0, zy, az, ayz⟩ := pigeon (dim_two_le d) (dim_le_three d) hr (by linarith)
    (avgSinglet ρ) hη (avgSinglet_nonneg ρ hpos) hB' y ((tdist_le hr0).mp hy)
  have T := avgSinglet_sqrt_triangle ρ hpos htr hrange hh y z hyn z0 zy
  have b := avgSpinDot_sub_avgSinglet ρ hpos htr hrange hh y hyn
  have ha := avgSinglet_nonneg ρ hpos y hyn
  have s1 := Real.sqrt_le_sqrt az
  have s2 := Real.sqrt_le_sqrt ayz
  have s3 := Real.sqrt_le_sqrt h4
  have s4 : √(3 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have s5 : √(3 : ℝ) * √(holeDensity d L h) ≤ 2 * √(ε / 27) :=
    mul_le_mul s4 s3 (Real.sqrt_nonneg _) (by norm_num)
  have s6 := Real.sqrt_nonneg (ε / 27)
  have s7 : √(avgSinglet ρ y) ≤ 5 * √(ε / 27) := by linarith
  have s8 : avgSinglet ρ y ≤ 25 * (ε / 27) := by
    have q1 := pow_le_pow_left₀ (Real.sqrt_nonneg (avgSinglet ρ y)) s7 2
    rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hη.le] at q1
    linarith
  have b' := abs_le.mp b
  exact abs_le.mpr ⟨by linarith [b'.1], by linarith [b'.2]⟩

private lemma scale_arith {x ℓ l κ : ℝ} (hx : 0 < x) (hℓ : 0 < ℓ) (h1 : x < ℓ / 4)
    (h2 : x < ℓ * κ) (h3 : x < 1 / 4) (h4 : 6 * ℓ + 1 ≤ l * x) :
    6 * ℓ * x⁻¹ + 4 ≤ l ∧ 4 ≤ ℓ * x⁻¹ ∧ 1 / (ℓ * x⁻¹) ≤ κ := by
  refine ⟨?_, ?_, ?_⟩
  · have h5 : 6 * ℓ / x ≤ l - 4 := by rw [div_le_iff₀ hx]; linarith
    rw [div_eq_mul_inv] at h5
    linarith
  · rw [← div_eq_mul_inv, le_div_iff₀ hx]; linarith
  · rw [one_div, mul_inv, inv_inv, inv_mul_le_iff₀ hℓ]; exact h2.le

/-- **Main Section 4.5 theorem (uniform convergence for projected states).**
If along a sequence of projected `h`-hole states `ρ_n` with `δ_n → 0` and `L_n δ_n^{1/d} → ∞`,
we have `liminf avgBoxSpinNorm d (L n) R'_n (6 * ℓ) (ρ n) ≥ 1` (with `R'_n = δ_n^{-1/d}`),
then `|1/4 - avgSpinDot (ρ n) y| → 0` uniformly for all `0 < |y| ≤ ℓ δ_n^{-1/d}`. -/
theorem uniform_ferro_of_boxSpin (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (hpos : ∀ n, (ρ n).IsPositive) (htr : ∀ n, LinearMap.trace ℂ _ (ρ n) = 1)
    (hrange : ∀ n, LinearMap.range (ρ n) ≤ projectedSpace (Site d.toNat (L n)) ⊓
      electronSector (Site d.toNat (L n) × Fin 2) (torusSites d (L n) - h n))
    (hδ : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 0))
    (hLδ : Tendsto (fun n => (L n : ℝ) * (holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal)) atTop atTop)
    (hbox : (1 : ℝ) ≤ Filter.liminf (fun n =>
      avgBoxSpinNorm d (L n) ((holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) (6 * ℓ) (ρ n)) atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ y : Site d.toNat (L n), 0 < torusDist y →
        torusDist y ≤ ℓ * (holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal) →
        |(1 / 4 : ℝ) - avgSpinDot (ρ n) y| ≤ ε := by
  intro ε hε
  obtain ⟨C, hC, H⟩ := ball_avg_singlet_le_of_boxSpin d ℓ hℓ
  have hκ : 0 < ε / 27 / 8000 / (3 * C) := by positivity
  have hd : 0 < (1 : ℝ) / d.toReal := by
    cases d <;> norm_num [Dim.toReal]
  have hx : Tendsto (fun n => (holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal)) atTop (𝓝 0) := by
    have := hδ.rpow_const (p := (1 : ℝ) / d.toReal) (Or.inr hd.le)
    rwa [Real.zero_rpow hd.ne'] at this
  have ev1 := ev_of_liminf hbox (show 1 - ε / 27 / 8000 / (3 * C) < 1 by linarith)
  have ev2 := (tendsto_order.1 hδ).2 _ hκ
  have ev3 := (tendsto_order.1 hδ).2 (ε / 27) (by positivity)
  have ev4 := (tendsto_order.1 hx).2 (ℓ / 4) (by positivity)
  have ev5 := (tendsto_order.1 hx).2 _ (mul_pos hℓ hκ)
  have ev6 := (tendsto_order.1 hx).2 (1 / 4) (by norm_num)
  have ev7 := hLδ.eventually (eventually_ge_atTop (6 * ℓ + 1))
  filter_upwards [ev1, ev2, ev3, ev4, ev5, ev6, ev7] with n h1 h2 h3 h4 h5 h6 h7 y hy0 hy
  have hδ0 : 0 < holeDensity d (L n) (h n) :=
    div_pos (Nat.cast_pos.mpr (hh n).1) (sites_pos d (L n))
  have hx0 := Real.rpow_pos_of_pos hδ0 ((1 : ℝ) / d.toReal)
  have hR : (holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal) =
      ((holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal))⁻¹ := by
    rw [neg_div, Real.rpow_neg hδ0.le]
  rw [hR] at h1 hy
  obtain ⟨g1, g2, g3⟩ := scale_arith hx0 hℓ h4 h5 h6 h7
  exact fixed_size d hC hε H (ρ n) (inv_pos.mpr hx0) g1 g2 (hh n).2 (hpos n) (htr n) (hrange n)
    h1 g3 h2.le h3.le y hy0 hy

end HubbardFerro.Sec45
