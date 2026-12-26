-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.WindingHierarchy
import Mathlib

/-!
# Words of marks and designated pairs, and their weights

A word is a list of letters; a letter is a mark or a designated pair `(doublon, vacancy)`. The pairs
that follow a mark, up to the next mark, form the chain of that mark.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Wind

open scoped BigOperators

/-- The properties of the kernel of `exists_kernel`. -/
structure Ker {V : Type*} [Fintype V] (G : SimpleGraph V) (C : ℝ) (K : V → V → ℝ) : Prop where
  one_le : 1 ≤ C
  pos : ∀ a b, 0 < K a b
  symm : ∀ a b, K a b = K b a
  sum_le : ∀ a, ∑ z, K a z ≤ C
  conv_le : ∀ a b, ∑ z, K a z * K z b ≤ C * K a b
  shift : ∀ a a' b, G.Adj a a' → K a' b ≤ C * K a b
  adj : ∀ a b, G.Adj a b → 1 ≤ C * K a b

/-- Letters: a mark, or a pair `(doublon, vacancy)`. -/
abbrev Lett (V : Type*) : Type _ := V ⊕ (V × V)

variable {V : Type*}

/-- Kernel from the last site of the previous letter; zero at the start of a word. -/
def lk (K : V → V → ℝ) : Option V → V → ℝ
  | none, _ => 0
  | some u, z => K u z

/-- Weight of a word read after the site `u`. -/
def wt (K : V → V → ℝ) : Option V → List (Lett V) → ℝ
  | _, [] => 1
  | _, Sum.inl y :: l => wt K (some y) l
  | u, Sum.inr p :: l => lk K u p.1 / K p.1 p.2 * wt K (some p.2) l

@[simp] lemma lk_some (K : V → V → ℝ) (u z : V) : lk K (some u) z = K u z := rfl
@[simp] lemma wt_nil (K : V → V → ℝ) (u : Option V) : wt K u [] = 1 := by simp [wt]
@[simp] lemma wt_inl (K : V → V → ℝ) (u : Option V) (y : V) (l : List (Lett V)) :
    wt K u (Sum.inl y :: l) = wt K (some y) l := by simp [wt]
@[simp] lemma wt_inr (K : V → V → ℝ) (u : Option V) (p : V × V) (l : List (Lett V)) :
    wt K u (Sum.inr p :: l) = lk K u p.1 / K p.1 p.2 * wt K (some p.2) l := by simp [wt]

section Pos

variable {K : V → V → ℝ} (hK : ∀ a b, 0 < K a b)
include hK

lemma lk_nonneg (u : Option V) (z : V) : 0 ≤ lk K u z := by
  cases u with
  | none => simp [lk]
  | some u => exact (hK u z).le

lemma wt_nonneg (l : List (Lett V)) : ∀ u, 0 ≤ wt K u l := by
  induction l with
  | nil => intro u; simp
  | cons c l ih =>
    intro u
    rcases c with y | p
    · simpa using ih _
    · simpa using mul_nonneg (div_nonneg (lk_nonneg hK _ _) (hK _ _).le) (ih _)

lemma wt_some_pos (l : List (Lett V)) : ∀ u, 0 < wt K (some u) l := by
  induction l with
  | nil => intro u; simp
  | cons c l ih =>
    intro u
    rcases c with y | p
    · simpa using ih _
    · simpa [lk] using mul_pos (div_pos (hK _ _) (hK _ _)) (ih _)

/-- Comparison of the ends of two words gives comparison of the words. -/
lemma wt_append_le {D : ℝ} {t t' : List (Lett V)} (h : ∀ u, wt K u t ≤ D * wt K u t')
    (l : List (Lett V)) : ∀ u, wt K u (l ++ t) ≤ D * wt K u (l ++ t') := by
  induction l with
  | nil => simpa using h
  | cons c l ih =>
    intro u
    rcases c with y | p
    · simpa using ih _
    · simp only [List.cons_append, wt_inr]
      calc _ ≤ lk K u p.1 / K p.1 p.2 * (D * wt K (some p.2) (l ++ t')) :=
            mul_le_mul_of_nonneg_left (ih _) (div_nonneg (lk_nonneg hK _ _) (hK _ _).le)
        _ = _ := by ring

end Pos

/-- Exact version of `wt_append_le`. -/
lemma wt_append_eq (K : V → V → ℝ) {D : ℝ} {t t' : List (Lett V)}
    (h : ∀ u, wt K u t = D * wt K u t') (l : List (Lett V)) :
    ∀ u, wt K u (l ++ t) = D * wt K u (l ++ t') := by
  induction l with
  | nil => simpa using h
  | cons c l ih =>
    intro u
    rcases c with y | p
    · simpa using ih _
    · simp only [List.cons_append, wt_inr, ih]; ring

/-! ### Active marks -/

variable [DecidableEq V]

/-- Marks that are followed by a pair. -/
def act : List (Lett V) → Finset V
  | [] => ∅
  | [Sum.inl _] => ∅
  | Sum.inl y :: Sum.inr _ :: l => insert y (act l)
  | Sum.inl _ :: Sum.inl y :: l => act (Sum.inl y :: l)
  | Sum.inr _ :: l => act l

lemma act_decomp : ∀ (l : List (Lett V)) (y : V), y ∈ act l →
    ∃ l₁ p l₂, l = l₁ ++ Sum.inl y :: Sum.inr p :: l₂
  | [], y, h => by simp [act] at h
  | [Sum.inl _], y, h => by simp [act] at h
  | Sum.inl y' :: Sum.inr p :: l, y, h => by
    simp only [act, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact ⟨[], p, l, rfl⟩
    · obtain ⟨l₁, q, l₂, rfl⟩ := act_decomp l y h
      exact ⟨Sum.inl y' :: Sum.inr p :: l₁, q, l₂, rfl⟩
  | Sum.inl y' :: Sum.inl y'' :: l, y, h => by
    simp only [act] at h
    obtain ⟨l₁, q, l₂, e⟩ := act_decomp (Sum.inl y'' :: l) y h
    exact ⟨Sum.inl y' :: l₁, q, l₂, by rw [e]; rfl⟩
  | Sum.inr p :: l, y, h => by
    simp only [act] at h
    obtain ⟨l₁, q, l₂, rfl⟩ := act_decomp l y h
    exact ⟨Sum.inr p :: l₁, q, l₂, rfl⟩

lemma act_mem {l : List (Lett V)} {y : V} (h : y ∈ act l) : Sum.inl y ∈ l := by
  obtain ⟨l₁, p, l₂, rfl⟩ := act_decomp l y h
  simp

lemma act_card : ∀ l : List (Lett V), (act l).card ≤ l.countP (Sum.isRight ·)
  | [] => by simp [act]
  | [Sum.inl _] => by simp [act]
  | Sum.inl y' :: Sum.inr p :: l => by
    have := act_card l
    have h2 := Finset.card_insert_le y' (act l)
    simp only [act, List.countP_cons, Sum.isRight_inl, Sum.isRight_inr]
    simp; omega
  | Sum.inl y' :: Sum.inl y'' :: l => by
    have := act_card (Sum.inl y'' :: l)
    simpa [act, List.countP_cons] using this
  | Sum.inr p :: l => by
    have := act_card l
    simp only [act, List.countP_cons, Sum.isRight_inr]
    simp; omega

lemma act_map (f : V → V) : ∀ l : List (Lett V),
    act (l.map (Sum.map f id)) = (act l).image f
  | [] => by simp [act]
  | [Sum.inl _] => by simp [act]
  | Sum.inl y' :: Sum.inr p :: l => by
    simp [act, act_map f l, Finset.image_insert]
  | Sum.inl y' :: Sum.inl y'' :: l => by
    have := act_map f (Sum.inl y'' :: l)
    simpa [act] using this
  | Sum.inr p :: l => by simp [act, act_map f l]

/-- Inactive marks do not enter the weight. -/
lemma wt_map (K : V → V → ℝ) (f : V → V) : ∀ (l : List (Lett V)) (u : Option V),
    (∀ y ∈ act l, f y = y) → wt K u (l.map (Sum.map f id)) = wt K u l
  | [], u, _ => by simp
  | [Sum.inl _], u, _ => by simp
  | Sum.inl y' :: Sum.inr p :: l, u, h => by
    have h1 : f y' = y' := h y' (by simp [act])
    have h2 := wt_map K f l (some p.2) fun y hy => h y (by simp [act, hy])
    simp [h1, h2]
  | Sum.inl y' :: Sum.inl y'' :: l, u, h => by
    have := wt_map K f (Sum.inl y'' :: l) (some (f y')) fun y hy => h y (by simpa [act] using hy)
    simpa using this
  | Sum.inr p :: l, u, h => by
    have h2 := wt_map K f l (some p.2) fun y hy => h y (by simpa [act] using hy)
    simp [h2]

/-! ### Kernel estimates for single letters -/

section Kernel

variable [Fintype V] {G : SimpleGraph V} {C : ℝ} {K : V → V → ℝ}

omit [DecidableEq V] in
lemma Ker.C_pos (k : Ker G C K) : 0 < C := lt_of_lt_of_le one_pos k.one_le

omit [DecidableEq V] in
lemma Ker.inv_le (k : Ker G C K) {a b : V} (h : G.Adj a b) : (K a b)⁻¹ ≤ C := by
  rw [inv_le_iff_one_le_mul₀ (k.pos a b)]
  exact k.adj a b h

omit [DecidableEq V] in
lemma Ker.lk_shift (k : Ker G C K) {a a' : V} (h : G.Adj a a') (u : Option V) :
    lk K u a' ≤ C * lk K u a := by
  cases u with
  | none => simp [lk]
  | some u => simpa [lk, k.symm u] using k.shift a a' u h

omit [DecidableEq V] in
/-- Moving the site from which a word is read. -/
lemma Ker.wt_shift (k : Ker G C K) {a a' : V} (h : G.Adj a a') (l : List (Lett V)) :
    wt K (some a') l ≤ C * wt K (some a) l := by
  rcases l with _ | ⟨y | p, l⟩
  · simpa using k.one_le
  · have := wt_nonneg k.pos l (some y)
    simp only [wt_inl]
    nlinarith [k.one_le]
  · simp only [wt_inr, lk]
    have h1 := k.shift a a' p.1 h
    have h2 := wt_nonneg k.pos l (some p.2)
    have h3 := (inv_pos.mpr (k.pos p.1 p.2)).le
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc _ ≤ (C * K a p.1) * (K p.1 p.2)⁻¹ * wt K (some p.2) l := by gcongr
      _ = _ := by ring

omit [DecidableEq V] in
lemma Ker.inv_shift (k : Ker G C K) {a a' b : V} (h : G.Adj a a') :
    (K a b)⁻¹ ≤ C * (K a' b)⁻¹ := by
  rw [inv_le_iff_one_le_mul₀ (k.pos a b)]
  have h1 := k.shift a a' b h
  have h2 := k.pos a' b
  calc (1 : ℝ) = K a' b * (K a' b)⁻¹ := by field_simp
    _ ≤ (C * K a b) * (K a' b)⁻¹ := by gcongr
    _ = _ := by ring

omit [DecidableEq V] in
/-- Moving a vacancy of a pair along a bond. -/
lemma Ker.wt_vac (k : Ker G C K) {z b a : V} (h : G.Adj a b) (l : List (Lett V)) (u : Option V) :
    wt K u (Sum.inr (z, b) :: l) ≤ C ^ 2 * wt K u (Sum.inr (z, a) :: l) := by
  simp only [wt_inr, div_eq_mul_inv]
  have h1 := k.wt_shift h l
  have h2 : (K z b)⁻¹ ≤ C * (K z a)⁻¹ := by
    rw [k.symm z b, k.symm z a]; exact k.inv_shift h.symm
  have h3 := wt_nonneg k.pos l (some b)
  have h4 := lk_nonneg k.pos u z
  have h5 := (inv_pos.mpr (k.pos z a)).le
  have h6 := k.C_pos.le
  calc _ ≤ lk K u z * (C * (K z a)⁻¹) * (C * wt K (some a) l) := by gcongr
    _ = _ := by ring

omit [DecidableEq V] in
/-- Moving a doublon of a pair along a bond. -/
lemma Ker.wt_dbl (k : Ker G C K) {x b a : V} (h : G.Adj a b) (l : List (Lett V)) (u : Option V) :
    wt K u (Sum.inr (a, x) :: l) ≤ C ^ 2 * wt K u (Sum.inr (b, x) :: l) := by
  simp only [wt_inr, div_eq_mul_inv]
  have h1 := k.lk_shift h.symm u
  have h2 : (K a x)⁻¹ ≤ C * (K b x)⁻¹ := k.inv_shift h
  have h3 := wt_nonneg k.pos l (some x)
  have h4 := lk_nonneg k.pos u b
  have h5 := (inv_pos.mpr (k.pos b x)).le
  have h6 := k.C_pos.le
  have h7 := (inv_pos.mpr (k.pos a x)).le
  calc _ ≤ (C * lk K u b) * (C * (K b x)⁻¹) * wt K (some x) l := by gcongr
    _ = _ := by ring

omit [DecidableEq V] in
/-- Moving an active mark along a bond. -/
lemma Ker.wt_mark (k : Ker G C K) {b a : V} (h : G.Adj a b) (l : List (Lett V)) (u : Option V) :
    wt K u (Sum.inl b :: l) ≤ C * wt K u (Sum.inl a :: l) := by
  simpa using k.wt_shift h l

omit [DecidableEq V] in
/-- Exact weight of joining a mark to a pair behind it. -/
lemma Ker.wt_merge_mark (k : Ker G C K) (a b x : V) (l : List (Lett V)) (u : Option V) :
    wt K u (Sum.inl x :: l) * (K a b / K b x) = wt K u (Sum.inl a :: Sum.inr (b, x) :: l) := by
  simp [lk]; ring

omit [DecidableEq V] in
/-- Exact weight of joining two consecutive pairs. -/
lemma Ker.wt_merge_pair (k : Ker G C K) (z a b x : V) (l : List (Lett V)) (u : Option V) :
    wt K u (Sum.inr (z, x) :: l) * (K z x * K a b / (K z a * K b x)) =
      wt K u (Sum.inr (z, a) :: Sum.inr (b, x) :: l) := by
  have h1 := (k.pos z x).ne'
  have h2 := (k.pos z a).ne'
  have h3 := (k.pos b x).ne'
  simp only [wt_inr, lk]
  field_simp

end Kernel

/-! ### Sums over an inserted pair -/

section Insert

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {C : ℝ} {K : V → V → ℝ} {Δ : ℕ}

omit [DecidableEq V] in
lemma sum_nbr_le (hG : DegLe G Δ) {f : V → V → ℝ} {g : V → ℝ} (hg : ∀ a, 0 ≤ g a)
    (h : ∀ a b, G.Adj a b → f a b ≤ g a) :
    ∑ a, ∑ b, (if G.Adj a b then f a b else 0) ≤ Δ * ∑ a, g a := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_filter]
  calc _ ≤ ∑ b ∈ Finset.univ.filter (fun b => G.Adj a b), g a :=
        Finset.sum_le_sum fun b hb => h a b (Finset.mem_filter.mp hb).2
    _ = (Finset.univ.filter fun b => G.Adj a b).card * g a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Δ * g a := by
        refine mul_le_mul_of_nonneg_right ?_ (hg a)
        exact_mod_cast hG a

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma Ker.sum_lk (k : Ker G C K) (u : Option V) : ∑ a, lk K u a ≤ C := by
  cases u with
  | none => simpa [lk] using k.C_pos.le
  | some u => exact k.sum_le u

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma Ker.sum_lk_conv (k : Ker G C K) (u : Option V) (z : V) :
    ∑ a, lk K u a * K a z ≤ C * lk K u z := by
  cases u with
  | none => simp [lk]
  | some u => exact k.conv_le u z

omit [DecidableEq V] in
/-- Inserting a new pair at a fixed place costs a bounded factor after summation. -/
lemma Ker.sum_insert (k : Ker G C K) (hG : DegLe G Δ) :
    ∀ (l : List (Lett V)) (i : ℕ) (u : Option V), i ≤ l.length →
      ∑ a, ∑ b, (if G.Adj a b then wt K u (l.insertIdx i (Sum.inr (a, b))) else 0) ≤
        Δ * C ^ 3 * wt K u l := by
  have hC := k.one_le
  have hC0 := k.C_pos
  have hbase : ∀ u, ∑ a, ∑ b, (if G.Adj a b then lk K u a / K a b else 0) ≤ Δ * C ^ 3 := by
    intro u
    refine (sum_nbr_le hG (g := fun a => lk K u a * C)
      (fun a => mul_nonneg (lk_nonneg k.pos _ _) hC0.le) fun a b hab => ?_).trans ?_
    · rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (k.inv_le hab) (lk_nonneg k.pos _ _)
    · rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have := k.sum_lk u
      nlinarith [mul_le_mul_of_nonneg_right this hC0.le, mul_le_mul_of_nonneg_left hC (sq_nonneg C)]
  intro l
  induction l with
  | nil =>
    intro i u hi
    obtain rfl : i = 0 := by simpa using hi
    simpa using hbase u
  | cons c l ih =>
    intro i u hi
    rcases i with _ | i
    · simp only [List.insertIdx_zero]
      rcases c with y | p
      · have := mul_le_mul_of_nonneg_right (hbase u) (wt_nonneg k.pos l (some y))
        rw [Finset.sum_mul] at this
        simp_rw [Finset.sum_mul, ite_mul, zero_mul] at this
        simpa using this
      · have hw := wt_nonneg k.pos l (some p.2)
        have hi := (inv_pos.mpr (k.pos p.1 p.2)).le
        refine (sum_nbr_le hG
          (g := fun a => (lk K u a * K a p.1) * (C ^ 2 * (K p.1 p.2)⁻¹ * wt K (some p.2) l))
          (fun a => ?_) fun a b hab => ?_).trans ?_
        · have h1 := lk_nonneg k.pos u a
          have h2 := (k.pos a p.1).le
          positivity
        · simp only [wt_inr, lk_some, div_eq_mul_inv]
          have h1 := lk_nonneg k.pos u a
          have h2 := (k.pos b p.1).le
          have h3 := k.shift a b p.1 hab
          have h4 := k.inv_le hab
          have h5 := (inv_pos.mpr (k.pos a b)).le
          calc _ ≤ lk K u a * C * ((C * K a p.1) * (K p.1 p.2)⁻¹ * wt K (some p.2) l) := by gcongr
            _ = _ := by ring
        · rw [← Finset.sum_mul]
          calc _ ≤ (Δ : ℝ) * ((C * lk K u p.1) * (C ^ 2 * (K p.1 p.2)⁻¹ * wt K (some p.2) l)) := by
                refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                exact mul_le_mul_of_nonneg_right (k.sum_lk_conv u p.1) (by positivity)
            _ = _ := by simp only [wt_inr, div_eq_mul_inv]; ring
    · have hi' : i ≤ l.length := by simpa using hi
      rcases c with y | p
      · simpa [List.insertIdx_succ_cons] using ih i (some y) hi'
      · have := mul_le_mul_of_nonneg_left (ih i (some p.2) hi')
          (div_nonneg (lk_nonneg k.pos u p.1) (k.pos p.1 p.2).le)
        simp_rw [Finset.mul_sum, mul_ite, mul_zero] at this
        simp only [List.insertIdx_succ_cons, wt_inr]
        refine this.trans (le_of_eq ?_)
        ring

end Insert

end HubbardCoexistence.Phys.Wind
