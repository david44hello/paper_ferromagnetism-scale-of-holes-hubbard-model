-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.LocalGauge
public import HubbardCoexistence.Phys.Compare
public import HubbardCoexistence.Phys.Rotation
import HubbardCoexistence.Phys.HubLocal.Energy
import Mathlib

/-! # Ground vectors of the Hubbard model as projected ensembles (Section 8) -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators

namespace HubLocal

variable {d L : ℕ} [NeZero L]

/-- Sites of the translated window. -/
private def winSite (x : Site d L) (W : Window d) (i : W) : Site d L := x + toTorus L i.1

omit [NeZero L] in
private lemma winSite_injective (x : Site d L) {W : Window d}
    (hW : Function.Injective fun i : W => toTorus L i.1) : Function.Injective (winSite x W) :=
  fun _ _ h => hW (add_left_cancel h)

omit [NeZero L] in
private lemma placeWindow_at (x : Site d L) {W : Window d}
    (hW : Function.Injective fun i : W => toTorus L i.1) (τ : W → Fin 2) (η : TJConf (Site d L)) (i : W) :
    placeWindow x W τ η (winSite x W i) = some (τ i) := by
  have h : ∃ j : W, x + toTorus L j.1 = winSite x W i := ⟨i, rfl⟩
  unfold placeWindow
  rw [dite_eq_left h]
  exact congrArg (fun j => some (τ j)) (winSite_injective x hW h.choose_spec)

omit [NeZero L] in
private lemma placeWindow_off (x : Site d L) (W : Window d) (τ : W → Fin 2) (η : TJConf (Site d L))
    (w : Site d L) (hw : ∀ i, w ≠ winSite x W i) : placeWindow x W τ η w = η w := by
  have h : ¬∃ j : W, x + toTorus L j.1 = w := fun ⟨j, hj⟩ => hw j hj.symm
  unfold placeWindow
  rw [dite_eq_right h]

private lemma windowMat_eq (φ : TJConf (Site d L) → ℂ) (x : Site d L) (W : Window d) (σ τ : W → Fin 2) :
    windowMat φ x W σ τ = cf (placeM (winSite x W) σ (placeWindow x W τ)) φ := by
  classical
  unfold windowMat cf placeM
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.sum_eq_single (placeWindow x W τ η)]
  · by_cases h : ∀ i : W, η (x + toTorus L i.1) = some (σ i)
    · have h' : (∀ i : W, η (winSite x W i) = some (σ i)) ∧
          placeWindow x W τ η = placeWindow x W τ η := ⟨h, rfl⟩
      rw [ite_eq_left h, ite_eq_left h', Complex.ofReal_one, one_mul]
    · have h' : ¬((∀ i : W, η (winSite x W i) = some (σ i)) ∧
          placeWindow x W τ η = placeWindow x W τ η) := fun h' => h h'.1
      rw [ite_eq_right h, ite_eq_right h', Complex.ofReal_zero, zero_mul]
  · intro η' _ hη'
    have h' : ¬((∀ i : W, η (winSite x W i) = some (σ i)) ∧ η' = placeWindow x W τ η) :=
      fun h' => hη' h'.2
    rw [ite_eq_right h', Complex.ofReal_zero, zero_mul]
  · simp

private lemma torusFamily_eq (ψ : Fock (Site d L × Fin 2)) (W : Window d) (σ τ : W → Fin 2) :
    torusFamily (pureOp ψ) W σ τ = ((L : ℂ) ^ d)⁻¹ * ∑ x : Site d L,
      cf (winM (stdSign (Site d L × Fin 2)) (winSite x W) τ σ W.attach.toList) (lift ψ) := by
  unfold torusFamily
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [trace_pureOp, ← inner_prod_spinUnit]
  rfl

open Classical in
/-- Doubly occupied sites in the translates of a window. -/
private lemma sum_window_le (W : Window d) (X : TagConf (Site d L) → ℂ) :
    ∑ x : Site d L, ∑ c, (if (∃ i, winSite x W i ∈ Compare.doubSet c.2) then ‖X c‖ ^ 2 else 0) ≤
      W.card * ∑ c, (doublons c.2 : ℝ) * ‖X c‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have h1 : ∀ x : Site d L, (if (∃ i, winSite x W i ∈ Compare.doubSet c.2) then ‖X c‖ ^ 2 else 0) ≤
      ∑ i : W, if winSite x W i ∈ Compare.doubSet c.2 then ‖X c‖ ^ 2 else 0 := by
    intro x
    have h0 : ∀ i ∈ (Finset.univ : Finset W),
        0 ≤ if winSite x W i ∈ Compare.doubSet c.2 then ‖X c‖ ^ 2 else 0 := fun i _ => by
      split_ifs <;> positivity
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum h0 (Finset.mem_univ i))
      rw [ite_eq_left hi]
    · exact Finset.sum_nonneg h0
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ i : W, ∑ x : Site d L, (if winSite x W i ∈ Compare.doubSet c.2 then ‖X c‖ ^ 2 else 0) =
      (doublons c.2 : ℝ) * ‖X c‖ ^ 2 := by
    intro i
    have h3 := Equiv.sum_comp (Equiv.addRight (toTorus L i.1))
      fun y : Site d L => if y ∈ Compare.doubSet c.2 then ‖X c‖ ^ 2 else 0
    refine Eq.trans h3 ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_coe]

/-- The averaged spin matrices of a vector and of its projected ensemble. -/
private lemma family_sub_le {G : SimpleGraph (Site d L)} [DecidableRel G.Adj]
    {g : TJConf (Site d L) → ℝ} (hg : IsLocalGauge G g) {Δ : ℕ} (hG : DegLe G Δ) {U err : ℝ} (hU : 0 < U)
    {h : ℕ} {ψ : Fock (Site d L × Fin 2)} {X : TagConf (Site d L) → ℂ} (hX : IsPull g G Δ U h err ψ X)
    (W : Window d) (σ τ : W → Fin 2) (hW : Function.Injective fun i : W => toTorus L i.1) :
    ‖torusFamily (pureOp ψ) W σ τ -
        ((L : ℂ) ^ d)⁻¹ * ∑ x, ∑ T, windowMat (ens g X T) x W σ τ‖ ≤
      32 * Δ * W.card / U + W.card * (err / (L : ℝ) ^ d) := by
  classical
  have hL : (0 : ℝ) < (L : ℝ) ^ d := by
    have : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  let l := W.attach.toList
  have hlen : l.length = W.card := by simp [l]
  let D : Site d L → ℝ := fun x =>
    ∑ c, if (∃ i, winSite x W i ∈ Compare.doubSet c.2) then ‖X c‖ ^ 2 else 0
  have hx : ∀ x : Site d L,
      ‖cf (winM (stdSign (Site d L × Fin 2)) (winSite x W) τ σ l) (lift ψ) -
        ∑ T, windowMat (ens g X T) x W σ τ‖ ≤ 32 * Δ * W.card / U + D x := by
    intro x
    have h1 := norm_window_sub_le hg (winSite_injective x hW) (l := l) (τ := τ) (σ := σ)
      (pl := placeWindow x W τ) (Finset.nodup_toList _)
      (fun i => Finset.mem_toList.mpr (Finset.mem_attach W i)) (fun η i => placeWindow_at x hW τ η i)
      (fun η w hw => placeWindow_off x W τ η w hw) hX.marks
    have h2 : ‖cf (winM (stdSign (Site d L × Fin 2)) (winSite x W) τ σ l) (lift ψ) -
        cf (winM (stdSign (Site d L × Fin 2)) (winSite x W) τ σ l) X‖ ≤ 32 * Δ * W.card / U := by
      rw [cf_rot _ G U _ hX.re_eq hX.im_eq, ← cf_sub]
      refine (norm_cf_le _ X).trans ?_
      have h3 := cexp_winM_le hG (stdSign (Site d L × Fin 2)) (winSite x W) τ σ l hU
      rw [hlen] at h3
      rw [hX.norm, mul_one]
      calc _ ≤ 2 * (16 * Δ * W.card / U) := mul_le_mul_of_nonneg_left h3 zero_le_two
        _ = _ := by ring
    have h4 : (∑ c, if (∃ i, winSite x W i ∈ Compare.doubSet c.2) then ‖X c‖ ^ 2 else 0) = D x := by
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> rfl
    simp_rw [windowMat_eq]
    refine le_trans ?_ (add_le_add h2 (h1.trans (le_of_eq (by convert h4))))
    refine le_trans (le_of_eq (congrArg norm ?_)) (norm_add_le _ _)
    ring
  have hcard : (Fintype.card (Site d L) : ℝ) = (L : ℝ) ^ d := by simp
  rw [torusFamily_eq, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, norm_pow,
    Complex.norm_natCast]
  have hD : ∑ x, D x ≤ W.card * err :=
    (sum_window_le W X).trans (mul_le_mul_of_nonneg_left (hX.dbl ▸ hX.few) (Nat.cast_nonneg _))
  calc _ ≤ ((L : ℝ) ^ d)⁻¹ * ∑ x : Site d L, (32 * Δ * W.card / U + D x) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => hx x))
          (by positivity)
    _ ≤ ((L : ℝ) ^ d)⁻¹ * ((L : ℝ) ^ d * (32 * Δ * W.card / U) + W.card * err) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
        exact add_le_add_right hD _
    _ = _ := by field_simp

/-- Conclusion for one torus. -/
private lemma hasEnsemble_of_pull (d : Dim) {L : ℕ} [NeZero L] {U : ℝ} (hU : 1 ≤ U) {h : ℕ}
    (hh : h ≤ torusSites d L) {C₀ : ℝ} (hC₀ : 0 < C₀) {ψ : Fock (Site d.toNat L × Fin 2)}
    {g : TJConf (Site d.toNat L) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat L) g)
    {X : TagConf (Site d.toNat L) → ℂ}
    (hX : IsPull g (torusGraph d.toNat L) (2 * d.toNat) U h
      (C₀ * ((torusSites d L : ℝ) / U ^ 2 + h / U)) ψ X) :
    HasEnsemble d L U h (64 * d.toNat + 2 * C₀) (torusFamily (pureOp ψ)) := by
  have hU0 : 0 < U := by linarith
  have hN : (0 : ℝ) < torusSites d L := by
    have : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    unfold torusSites
    push_cast
    positivity
  have hE0 : 0 ≤ (torusSites d L : ℝ) / U ^ 2 + h / U := by positivity
  have herr : C₀ * ((torusSites d L : ℝ) / U ^ 2 + h / U) ≤
      (64 * d.toNat + 2 * C₀) * ((torusSites d L : ℝ) / U ^ 2 + h / U) := by
    refine mul_le_mul_of_nonneg_right ?_ hE0
    have : (0 : ℝ) ≤ d.toNat := Nat.cast_nonneg _
    linarith
  let e := (Fintype.equivFin (Conf (Site d.toNat L))).symm
  refine ⟨_, fun ω => ens g X (e ω), fun ω => (e ω).card, fun ω => hX.supp (e ω), ?_, ?_, ?_, ?_, ?_⟩
  · exact (e.sum_comp fun T => nsq (ens g X T)).trans hX.total
  · have h1 := e.sum_comp fun T => qf (tjMat (stdSign _) (torusGraph d.toNat L) (4 / U)) (ens g X T)
    have h2 := e.sum_comp fun T : Conf (Site d.toNat L) =>
      eTJ (torusGraph d.toNat L) (4 / U) (h + T.card) * nsq (ens g X T)
    unfold exchangeJ
    rw [h1, h2]
    exact hX.low.trans (add_le_add_right herr _)
  · have h1 := e.sum_comp fun T : Conf (Site d.toNat L) =>
      qf (tjMat (stdSign _) (torusGraph d.toNat L) (4 / U)) (ens g X T) +
        2 * d.toNat * T.card * nsq (ens g X T)
    unfold exchangeJ
    rw [h1]
    refine le_trans (le_of_eq ?_) (hX.high.trans (add_le_add_right herr _))
    exact Finset.sum_congr rfl fun T _ => by push_cast; ring
  · have h1 := e.sum_comp fun T : Conf (Site d.toNat L) => (T.card : ℝ) * nsq (ens g X T)
    rw [h1]
    exact hX.few.trans herr
  · intro W σ τ hW
    have h1 := family_sub_le hg (torus_degLe d.toNat L) hU0 hX W σ τ hW
    have h2 : ∀ x, ∑ ω, windowMat (ens g X (e ω)) x W σ τ = ∑ T, windowMat (ens g X T) x W σ τ :=
      fun x => e.sum_comp fun T => windowMat (ens g X T) x W σ τ
    simp_rw [h2]
    refine h1.trans ?_
    have h3 : (L : ℝ) ^ d.toNat = torusSites d L := by unfold torusSites; push_cast; rfl
    have h4 : C₀ * ((torusSites d L : ℝ) / U ^ 2 + h / U) / (L : ℝ) ^ d.toNat ≤ 2 * C₀ / U := by
      rw [h3, div_le_iff₀ hN]
      have h5 : (torusSites d L : ℝ) / U ^ 2 ≤ torusSites d L / U :=
        div_le_div_of_nonneg_left hN.le hU0 (by nlinarith)
      have h6 : (h : ℝ) / U ≤ torusSites d L / U :=
        div_le_div_of_nonneg_right (by exact_mod_cast hh) hU0.le
      calc _ ≤ C₀ * ((torusSites d L : ℝ) / U + torusSites d L / U) :=
            mul_le_mul_of_nonneg_left (add_le_add h5 h6) hC₀.le
        _ = _ := by ring
    calc _ ≤ 32 * ((2 * d.toNat : ℕ) : ℝ) * W.card / U + W.card * (2 * C₀ / U) :=
          add_le_add_right (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)) _
      _ = _ := by push_cast; ring

end HubLocal

open HubLocal in
/-- Ground vectors of the Hubbard model are close to projected ensembles with few additional vacancies. -/
theorem hub_ground_ensemble (d : Dim) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ) (ψ : Fock (Site d.toNat L × Fin 2)),
      IsEvenTorusSize L → U₀ ≤ U → h ≤ torusSites d L →
      IsGroundVector (hubbardOp (torusGraph d.toNat L) U)
        (electronSector _ (torusSites d L - h)) ψ →
      HasEnsemble d L U h C (torusFamily (pureOp ψ)) := by
  obtain ⟨U₁, C₁, hU₁, hC₁, hdens⟩ := density_hub (2 * d.toNat)
  set Δ := 2 * d.toNat with hΔ
  set C := Rot.rotC Δ with hC
  have hC0 : 0 < C := by rw [hC]; unfold Rot.rotC; positivity
  refine ⟨U₁ + 1 + 2 * (3 * Δ + 1 + 2 * C), 64 * d.toNat + 2 * (C + C₁), by positivity, by positivity, ?_⟩
  intro L _ U h ψ hL hU hh hψ
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  have hU1 : U₁ ≤ U := by linarith
  have hU2 : 1 ≤ U := by linarith
  have hU0 : 0 < U := by linarith
  have hUC : 3 * Δ + 1 + 2 * (C / U) ≤ 7 * U / 8 := by
    have : C / U ≤ C := div_le_self hC0.le hU2
    linarith
  have hcard : Fintype.card (Site d.toNat L) = torusSites d L := by simp [torusSites]
  have hb := torus_bipartite d.toNat L hL.2
  have hdeg := torus_degLe d.toNat L
  obtain ⟨g, hg⟩ := exists_localGauge (torusGraph d.toNat L) hb
  obtain ⟨hψ1, hψ2, hψ3⟩ := hψ
  have hE : expect (hubbardOp (torusGraph d.toNat L) U) ψ =
      eHub (torusGraph d.toNat L) U (torusSites d L - h) :=
    hψ3.trans (hubbardEnergy_eq _ _ _)
  have hup := (abs_le.mp (hdens (Site d.toNat L) (torusGraph d.toNat L) U h hdeg hb hU1
    (by rw [hcard]; exact hh))).2
  rw [hcard, ← hE] at hup
  rw [← hcard] at hψ1
  obtain ⟨X, hX⟩ := exists_pull hg hdeg hU2 hUC (h := h) (by rw [hcard]; exact hh)
    (B := C₁ * ((torusSites d L : ℝ) / U ^ 2 + h / U)) hψ1 hψ2 (by linarith)
  refine hasEnsemble_of_pull d hU2 hh (add_pos hC0 hC₁) hg (X := X) ?_
  have e : (C + C₁) * ((torusSites d L : ℝ) / U ^ 2 + h / U) =
      Rot.rotC Δ / U * h + Rot.rotC Δ * Fintype.card (Site d.toNat L) / U ^ 2 +
        C₁ * ((torusSites d L : ℝ) / U ^ 2 + h / U) := by
    rw [hcard, ← hC]; ring
  rw [e]
  exact hX

end HubbardCoexistence.Phys
