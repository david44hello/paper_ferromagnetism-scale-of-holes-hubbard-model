-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.SoundNode

/-! # What the computed values at the corners of a rectangle mean -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open Set Cert

/-- The value at a corner, for any numbers. -/
theorem corner_val {same both : Bool} {P Q s S M k E : ℕ} (h : corner same both P Q s S M k E (1000 * E) < big) :
    let np : ℝ := P + (bif same then (k : ℝ) else s) * Q
    let nm : ℝ := (bif same then (s : ℝ) else k) * Q
    0 < S + nm - np - E ∧
      (|bif both then 1000 * np + M - 1000 * nm else 1000 * nm + M - 1000 * np| + 1000 * E) ^ 2
        / (1000 * (S + nm - np - E)) ≤ (corner same both P Q s S M k E (1000 * E) : ℝ) := by
  intro np nm
  set Np : ℕ := P + (bif same then k else s) * Q with hNp
  set Nm : ℕ := (bif same then s else k) * Q with hNm
  have e1 : (Np : ℝ) = np := by simp only [hNp, np]; cases same <;> push_cast <;> rfl
  have e2 : (Nm : ℝ) = nm := by simp only [hNm, nm]; cases same <;> push_cast <;> rfl
  have hc : corner same both P Q s S M k E (1000 * E)
      = bif Nat.blt 0 (S + Nm - (Np + E)) then
        (bif both then Cert.dist (1000 * Np + M) (1000 * Nm) + 1000 * E
          else Cert.dist (1000 * Nm + M) (1000 * Np) + 1000 * E) ^ 2 / (1000 * (S + Nm - (Np + E))) + 1 else big := rfl
  rcases hb : Nat.blt 0 (S + Nm - (Np + E)) with _ | _
  · rw [hc, hb] at h; simp at h
  · have hD : 0 < S + Nm - (Np + E) := by simpa [Nat.blt_eq] using hb
    have hle : Np + E ≤ S + Nm := by omega
    have hDr : ((S + Nm - (Np + E) : ℕ) : ℝ) = S + nm - np - E := by
      rw [Nat.cast_sub hle]; push_cast; rw [e1, e2]; ring
    have hDp : (0 : ℝ) < S + nm - np - E := by rw [← hDr]; exact_mod_cast hD
    refine ⟨hDp, ?_⟩
    rw [hc, hb]; simp only [Bool.cond_true]
    have h1 := div_le_floor ((bif both then Cert.dist (1000 * Np + M) (1000 * Nm) + 1000 * E
          else Cert.dist (1000 * Nm + M) (1000 * Np) + 1000 * E) ^ 2) (1000 * (S + Nm - (Np + E)))
    rw [Nat.cast_add, Nat.cast_one]
    refine le_trans (le_of_eq ?_) h1
    rw [Nat.cast_mul, hDr]
    congr 1
    cases both
    · simp only [Bool.cond_false]; push_cast [dist_cast]; rw [e1, e2]
    · simp only [Bool.cond_true]; push_cast [dist_cast]; rw [e1, e2]

theorem dist_side {i : Bool} {a : ℕ} (h : SideOK i a) :
    (Cert.dist a 4294967296 : ℝ) = bif i then oR - a else a - oR := by
  rw [dist_cast, oR_cast]
  cases i
  · have : oR ≤ (a : ℝ) := by simpa [SideOK] using h
    rw [Bool.cond_false, abs_of_nonneg (by linarith)]
  · have : (a : ℝ) ≤ oR := by simpa [SideOK] using h
    rw [Bool.cond_true, abs_of_nonpos (by linarith)]; ring

/-- `2 (e_- + e'_-) + θ k` in the units of the computation. In the certificate `c = O²`. -/
def mG (c : ℕ) (i j : Bool) (e f k : ℕ) : ℕ :=
  bif i then (bif j then 348 * k * c else 2000 * e * c + 348 * k * c)
  else (bif j then 2000 * f * c + 348 * k * c else 348 * k * c)

/-- The value at a corner of a rectangle. -/
def cornerG (c : ℕ) (i j : Bool) (a y b v e f k E : ℕ) : ℕ :=
  corner (bif i then j else !j) (i && j) (a * y * y + b * v * v) (y * v) (a + b) ((e + f) * c) (mG c i j e f k) k E (1000 * E)

theorem mG_cast {c : ℕ} (hc : (c : ℝ) = oR ^ 2) (i j : Bool) {a b e f k : ℕ}
    (he : (e : ℝ) = bif i then oR - a else a - oR) (hf : (f : ℝ) = bif j then oR - b else b - oR) :
    (mG c i j e f k : ℝ) = bif i && j then 348 * k * oR ^ 2
      else 1000 * (2 * ((bif i then oR - (a : ℝ) else 0) + (bif j then oR - (b : ℝ) else 0)) * oR ^ 2) + 348 * k * oR ^ 2 := by
  cases i <;> cases j <;> simp only [mG, Bool.and_self, Bool.and_false, Bool.false_and, Bool.and_true, Bool.cond_true,
        Bool.cond_false] at he hf ⊢ <;> push_cast <;> rw [hc] <;> (try rw [he]) <;> (try rw [hf]) <;> ring

theorem cornerG_spec {c : ℕ} (hc : (c : ℝ) = oR ^ 2) (i j : Bool) {a y b v e f k E : ℕ}
    (he : (e : ℝ) = bif i then oR - a else a - oR) (hf : (f : ℝ) = bif j then oR - b else b - oR)
    (h : cornerG c i j a y b v e f k E < big) :
    CornerOK i j a y b v k E ((cornerG c i j a y b v e f k E : ℝ) / 1000) := by
  unfold cornerG at h ⊢
  obtain ⟨h1, h2⟩ := corner_val h
  have hM := mG_cast hc i j (k := k) he hf
  have hS : (((e + f) * c : ℕ) : ℝ) = sR i j a b := by
    rw [Nat.cast_mul, Nat.cast_add, he, hf, hc, sR]
  have hN : (((a * y * y + b * v * v : ℕ) : ℝ)
        + (bif (bif i then j else !j) then (k : ℝ) else ((a + b : ℕ) : ℝ)) * ((y * v : ℕ) : ℝ))
      - (bif (bif i then j else !j) then ((a + b : ℕ) : ℝ) else (k : ℝ)) * ((y * v : ℕ) : ℝ)
      = nR (sgn2 i j) a b y v k := by
    cases i <;> cases j <;> simp [sgn2, nR] <;> ring
  set np : ℝ := ((a * y * y + b * v * v : ℕ) : ℝ)
        + (bif (bif i then j else !j) then (k : ℝ) else ((a + b : ℕ) : ℝ)) * ((y * v : ℕ) : ℝ) with hnp
  set nm : ℝ := (bif (bif i then j else !j) then ((a + b : ℕ) : ℝ) else (k : ℝ)) * ((y * v : ℕ) : ℝ) with hnm
  rw [hS] at h1 h2
  have hu : sR i j a b + nm - np - E = sR i j a b - nR (sgn2 i j) a b y v k - E := by rw [← hN]; ring
  have hB : (bif i && j then 1000 * np + (mG c i j e f k : ℝ) - 1000 * nm
      else 1000 * nm + (mG c i j e f k : ℝ) - 1000 * np)
      = 1000 * bR i j a b k (nR (sgn2 i j) a b y v k) := by
    rw [← hN, hM]
    cases i <;> cases j <;>
      simp only [bR, theta0, Bool.and_self, Bool.and_false, Bool.false_and, Bool.and_true, Bool.cond_true,
        Bool.cond_false] <;> ring
  rw [hu] at h1 h2
  rw [hB] at h2
  refine ⟨h1, ?_⟩
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans (le_of_eq ?_) h2
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
  generalize sR i j a b - nR (sgn2 i j) a b y v k - E = D at h1 ⊢
  have := h1.ne'
  field_simp

theorem CornerOK.mono {i j : Bool} {a y b v k E t t' : ℝ} (h : CornerOK i j a y b v k E t) (ht : t ≤ t') :
    CornerOK i j a y b v k E t' := ⟨h.1, le_trans h.2 ht⟩

theorem CornerOK.nonneg {i j : Bool} {a y b v k E t : ℝ} (h : CornerOK i j a y b v k E t) : 0 ≤ t :=
  le_trans (div_nonneg (sq_nonneg _) h.1.le) h.2

/-- The four corners in the form in which they are computed. -/
abbrev cornersOf (op : ℕ → ℕ → ℕ) (i j : Bool) (a₀ a₁ y₀ y₁ b₀ b₁ v₀ v₁ k E : ℕ) : ℕ :=
  corners op i j a₀ a₁ y₀ y₁ (Cert.dist a₀ 4294967296) (Cert.dist a₁ 4294967296) (Nat.mul (Nat.mul a₀ y₀) y₀)
    (Nat.mul (Nat.mul a₁ y₁) y₁) b₀ b₁ v₀ v₁ (Cert.dist b₀ 4294967296) (Cert.dist b₁ 4294967296) (Nat.mul (Nat.mul b₀ v₀) v₀)
    (Nat.mul (Nat.mul b₁ v₁) v₁) k E

theorem corners_eq (op : ℕ → ℕ → ℕ) (i j : Bool) (a₀ a₁ y₀ y₁ e₀ e₁ b₀ b₁ v₀ v₁ f₀ f₁ k E : ℕ) :
    corners op i j a₀ a₁ y₀ y₁ e₀ e₁ (Nat.mul (Nat.mul a₀ y₀) y₀) (Nat.mul (Nat.mul a₁ y₁) y₁) b₀ b₁ v₀ v₁ f₀ f₁
        (Nat.mul (Nat.mul b₀ v₀) v₀) (Nat.mul (Nat.mul b₁ v₁) v₁) k E
      = op (op (cornerG (Nat.pow 2 64) i j a₀ y₀ b₀ v₀ e₀ f₀ k E) (cornerG (Nat.pow 2 64) i j a₀ y₀ b₁ v₁ e₀ f₁ k E))
        (op (cornerG (Nat.pow 2 64) i j a₁ y₁ b₀ v₀ e₁ f₀ k E) (cornerG (Nat.pow 2 64) i j a₁ y₁ b₁ v₁ e₁ f₁ k E)) := by
  unfold corners cornerG mG
  generalize Nat.pow 2 64 = c
  rfl

theorem c64 : ((Nat.pow 2 64 : ℕ) : ℝ) = oR ^ 2 := by
  have h : Nat.pow 2 64 = 18446744073709551616 := by decide
  rw [h]; unfold oR; norm_num

theorem corners_add_spec {i j : Bool} {a₀ a₁ y₀ y₁ b₀ b₁ v₀ v₁ k E : ℕ} (h₀ : SideOK i a₀) (h₁ : SideOK i a₁)
    (g₀ : SideOK j b₀) (g₁ : SideOK j b₁) (h : cornersOf Nat.add i j a₀ a₁ y₀ y₁ b₀ b₁ v₀ v₁ k E < big) :
    ∃ t₀₀ t₀₁ t₁₀ t₁₁ : ℝ, CornerOK i j a₀ y₀ b₀ v₀ k E t₀₀ ∧ CornerOK i j a₀ y₀ b₁ v₁ k E t₀₁ ∧
      CornerOK i j a₁ y₁ b₀ v₀ k E t₁₀ ∧ CornerOK i j a₁ y₁ b₁ v₁ k E t₁₁ ∧
      t₀₀ + t₀₁ + t₁₀ + t₁₁ = (cornersOf Nat.add i j a₀ a₁ y₀ y₁ b₀ b₁ v₀ v₁ k E : ℝ) / 1000 := by
  have p₀ := dist_side h₀
  have p₁ := dist_side h₁
  have q₀ := dist_side g₀
  have q₁ := dist_side g₁
  unfold cornersOf at h ⊢
  rw [corners_eq] at h ⊢
  generalize Cert.dist a₀ 4294967296 = e₀ at *
  generalize Cert.dist a₁ 4294967296 = e₁ at *
  generalize Cert.dist b₀ 4294967296 = f₀ at *
  generalize Cert.dist b₁ 4294967296 = f₁ at *
  have hc := c64
  generalize Nat.pow 2 64 = c at *
  simp only [Nat.add_eq] at h ⊢
  refine ⟨_, _, _, _, cornerG_spec hc i j p₀ q₀ (by omega), cornerG_spec hc i j p₀ q₁ (by omega),
    cornerG_spec hc i j p₁ q₀ (by omega), cornerG_spec hc i j p₁ q₁ (by omega), ?_⟩
  push_cast; ring

theorem corners_mx_spec {i j : Bool} {a₀ a₁ y₀ y₁ b₀ b₁ v₀ v₁ k E : ℕ} (h₀ : SideOK i a₀) (h₁ : SideOK i a₁)
    (g₀ : SideOK j b₀) (g₁ : SideOK j b₁) (h : cornersOf mx i j a₀ a₁ y₀ y₁ b₀ b₁ v₀ v₁ k E < big) {T : ℝ}
    (hT : (cornersOf mx i j a₀ a₁ y₀ y₁ b₀ b₁ v₀ v₁ k E : ℝ) / 1000 ≤ T) :
    CornerOK i j a₀ y₀ b₀ v₀ k E T ∧ CornerOK i j a₀ y₀ b₁ v₁ k E T ∧
      CornerOK i j a₁ y₁ b₀ v₀ k E T ∧ CornerOK i j a₁ y₁ b₁ v₁ k E T := by
  have p₀ := dist_side h₀
  have p₁ := dist_side h₁
  have q₀ := dist_side g₀
  have q₁ := dist_side g₁
  unfold cornersOf at h hT
  rw [corners_eq] at h hT
  generalize Cert.dist a₀ 4294967296 = e₀ at *
  generalize Cert.dist a₁ 4294967296 = e₁ at *
  generalize Cert.dist b₀ 4294967296 = f₀ at *
  generalize Cert.dist b₁ 4294967296 = f₁ at *
  have hc := c64
  generalize Nat.pow 2 64 = c at *
  simp only [mx_eq] at h hT
  set c₀₀ := cornerG c i j a₀ y₀ b₀ v₀ e₀ f₀ k E with e₀₀
  set c₀₁ := cornerG c i j a₀ y₀ b₁ v₁ e₀ f₁ k E with e₀₁
  set c₁₀ := cornerG c i j a₁ y₁ b₀ v₀ e₁ f₀ k E with e₁₀
  set c₁₁ := cornerG c i j a₁ y₁ b₁ v₁ e₁ f₁ k E with e₁₁
  have key : ∀ c : ℕ, c ≤ max (max c₀₀ c₀₁) (max c₁₀ c₁₁) → c < big ∧ (c : ℝ) / 1000 ≤ T := by
    intro c hc
    refine ⟨lt_of_le_of_lt hc h, le_trans ?_ hT⟩
    have : (c : ℝ) ≤ ((max (max c₀₀ c₀₁) (max c₁₀ c₁₁) : ℕ) : ℝ) := by exact_mod_cast hc
    gcongr
  have k₁ := key c₀₀ (le_trans (le_max_left _ _) (le_max_left _ _))
  have k₂ := key c₀₁ (le_trans (le_max_right _ _) (le_max_left _ _))
  have k₃ := key c₁₀ (le_trans (le_max_left _ _) (le_max_right _ _))
  have k₄ := key c₁₁ (le_trans (le_max_right _ _) (le_max_right _ _))
  exact ⟨(cornerG_spec hc i j p₀ q₀ k₁.1).mono k₁.2, (cornerG_spec hc i j p₀ q₁ k₂.1).mono k₂.2,
    (cornerG_spec hc i j p₁ q₀ k₃.1).mono k₃.2, (cornerG_spec hc i j p₁ q₁ k₄.1).mono k₄.2⟩

end HubbardFerro.Cert3D
