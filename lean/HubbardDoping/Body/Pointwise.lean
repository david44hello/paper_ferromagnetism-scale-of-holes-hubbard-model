-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Body.Windows
public import HubbardDoping.Body.Pauli
public import HubbardDoping.Line.Cycle
public import HubbardDoping.Trace.Final

/-! # The lower bound for one label

For a fixed label the state is an antisymmetric function of the positions of the holes, given by a function `F` on finite
sets and a sign rule. The bonds in every direction are free, weak or dropped, in a way that may depend on the positions
`Y` of the other holes. -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Body

open scoped BigOperators
open Classical

/-- The bound of Corollary 6.2 as a function of the potential. -/
def potBound (d L : ℕ) [NeZero L] (σ : ℝ) (P : Tor d L → ℝ) : ℝ :=
  2 / (3 * Real.sqrt 3) * σ ^ (-(1 / 2) : ℝ) * ltConst (3 / 2) d * ∑ x, (max 0 (P x + σ)) ^ (((3 : ℝ) + d) / 2)

/-- Bonds `(x, x + e_a)` are named by `(a, x)`. The weak bonds on every line parallel to the direction `a` have mutual
distance at least `l`. -/
def LineSeparated {d L : ℕ} (l : ℕ) (weak : Fin d → Tor d L → Prop) : Prop :=
  ∀ a x (i : ℕ), i < l → weak a x → weak a (x + (i : ZMod L) • Pi.single a 1) →
    (i : ZMod L) • (Pi.single a 1 : Tor d L) = 0

local macro "ps":tactic=>`(tactic|positivity)
private lemma mL {a b c:ℝ}(h:b<=c) (k:0<=a):a*b<=a*c:=mul_le_mul_of_nonneg_left h k
private lemma mR {a b c:ℝ}(h:b<=c) (k:0<=a):b*a<=c*a:=mul_le_mul_of_nonneg_right h k
private lemma sN {ι:Type*}{s:Finset ι}{f:ι->ℝ}(h:∀ x ∈ s,0<=f x):0<=∑ x ∈ s,f x:=Finset.sum_nonneg h
private lemma sQ (a:ℝ):0<=a^2:=sq_nonneg a
private lemma lE {a b:ℝ}(h:a=b):a<=b:=h.le
section Aux
open Finset Function
local notation:max "§" x:max => ‖x‖ ^ 2
local notation:max "ė" a:max => Pi.single a 1
variable {d L:ℕ} [NeZero L]
local notation "Ť" => Tor d L
local notation "Ĉ" => Tor d L → ℂ
local notation "Ř" => Tor d L → ℝ
local notation "Ğ" => Fin d → Tor d L → ℂ
local notation "Ž" => Fin d → ℤ
local notation "Ň" => Fin d → ℕ
private def kin (w β:ℝ) (W D:Fin d->Ť->Prop) (p:Ğ) (G:Ĉ):ℝ :=(∑ a,∑ x,(if W a x then w else if D a x then 0 else 1)*‖G (x+ė a)-p a x*G x‖^2)+β*(∑ x,if ∃ a,D a x ∨ D a (x-ė a) then ‖G x‖^2 else 0)
private def kE (K:ℝ) (p:Ğ) (G:Ĉ) (h:Ğ):ℝ := ∑ a,(∑ x,§(h a (x+ė a)-p a x*h a x)+K*∑ x,§(G x-h a x))
omit [NeZero L] in
private lemma ua (y:Ť) (a:Fin d) (n c:ZMod L):(update y a n+Pi.single a c:Ť)=update y a (n+c):=by
  funext j
  by_cases hj:j=a <;> simp [hj]
omit [NeZero L] in
private lemma ub (y:Ť) (a:Fin d) (n c:ZMod L):(update y a n-Pi.single a c:Ť)=update y a (n-c):=by
  funext j
  by_cases hj:j=a <;> simp [hj]
omit [NeZero L] in
private lemma us (a:Fin d) (c:ZMod L):c • (ė a:Ť)=Pi.single a c:=by
  funext j
  by_cases hj:j=a <;> simp [hj]
private lemma su (a:Fin d) (f:Ř):∑ y:Ť,∑ n:ZMod L,f (update y a n)=(L:ℝ)*∑ x,f x:=by
  have hi:Involutive (fun q:Ť × ZMod L=>((update q.1 a q.2:Ť),q.1 a)):=by
    rintro ⟨y,n⟩
    simp
  have h1:∑ q:Ť × ZMod L,f (update q.1 a q.2)=∑ q:Ť × ZMod L,f q.1 :=Fintype.sum_equiv hi.toPerm _ _ (fun q=>rfl)
  simp only [Fintype.sum_prod_type] at h1
  rw [h1,mul_sum]
  refine sum_congr rfl fun y _=> ?_
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
private lemma wg {ι:Type*} [Fintype ι] [DecidableEq ι] (W D:ι->Prop) (w:ℝ) (X:ι->ℝ):∑ n ∈ (univ.filter W ∪ univ.filter D)ᶜ,X n+w*∑ n ∈ univ.filter W,X n = ∑ n,(if W n then w else if D n then 0 else 1)*X n:=by
  have e:(univ.filter W ∪ univ.filter D)ᶜ=univ.filter (fun n=>¬ W n ∧ ¬ D n):=by
    ext n
    simp
  rw [e,mul_sum,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun n _=> ?_
  by_cases hW:W n <;> by_cases hD:D n <;> simp [hW,hD]
private lemma ld:∃ A:ℝ,1<=A ∧ ∀ (d L:ℕ) [NeZero L] (a:Fin d) (p G:Tor d L->ℂ) (W D:Tor d L->Prop) (l:ℕ) (t w β K:ℝ),(∀ x,‖p x‖ = 1)->2<=l->4*l<=L->0<t->t<1/8->0<w->w<=1->0<β->0<K->(∀ x,¬(W x ∧ D x))->(∀ x (i:ℕ),i<l->W x->W (x+(i:ZMod L) • (ė a:Tor d L))->(i:ZMod L) • (ė a:Tor d L)=0)->A/t^2<=w*l->K*(l:ℝ)^2<=1->A/t^2*Real.sqrt K<=β->∃ h:Tor d L->ℂ,∑ x,§(h (x+ė a)-p x*h x)+K*∑ x,§(G x-h x)<=(1+A*t)*(∑ x,(if W x then w else if D x then 0 else 1)*§(G (x+ė a)-p x*G x)+β*∑ x,if D x ∨ D (x-ė a) then §(G x) else 0):=by
  obtain ⟨A,hA,H⟩:=Line.line_cycle
  refine ⟨A,hA,?_⟩
  intro d L _ a p G W D l t w β K hp hl hlL ht ht8 hw hw1 hβ hK hWD hsep h1 h2 h3
  obtain ⟨ω,hω⟩ :∃ ω:Tor d L->ℝ,∀ x,ω x=(if W x then w else if D x then 0 else 1):=⟨_,fun _=>rfl⟩
  obtain ⟨χ,hχ⟩ :∃ χ:Tor d L->ℝ,∀ x,χ x=(if D x ∨ D (x-ė a) then §(G x) else 0):=⟨_,fun _=>rfl⟩
  have hdif:∀ (q g:ZMod L->ℂ) (n:ZMod L),Line.dif q g n=g (n+1)-q n*g n:=fun _ _ _=>rfl
  have key:∀ y:Tor d L,∃ h:ZMod L->ℂ, ∑ n,§(h (n+1)-p (update y a n)*h n)+K*∑ n,§(G (update y a n)-h n)<=(1+A*t)*(∑ n,ω (update y a n)*§(G (update y a (n+1))-p (update y a n)*G (update y a n))+β*∑ n,χ (update y a n)):=by
    intro y
    have hj:Disjoint (univ.filter fun n:ZMod L=>W (update y a n)) (univ.filter fun n:ZMod L=>D (update y a n)):=by
      rw [Finset.disjoint_left]
      intro n hn hn'
      simp only [mem_filter,mem_univ,true_and] at hn hn'
      exact hWD _ ⟨hn,hn'⟩
    have hsep':Line.Separated l (univ.filter fun n:ZMod L=>W (update y a n)):=by
      intro m hm n hn i hi hnm
      simp only [mem_filter,mem_univ,true_and] at hm hn
      have h4:=hsep (update y a m) i hi hm (by
        rw [us,ua,← hnm]
        exact hn)
      rw [us] at h4
      have h0:=congrFun h4 a
      rw [Pi.single_eq_same,Pi.zero_apply] at h0
      rw [hnm,h0,add_zero]
    obtain ⟨h,hh⟩:=H L ℂ (fun n=>p (update y a n)) (fun n=>G (update y a n)) (univ.filter fun n:ZMod L=>W (update y a n)) (univ.filter fun n:ZMod L=>D (update y a n)) l t w β K (fun n=>hp _) hl hlL ht ht8 hw hw1 hβ hK hj hsep' h1 h2 h3
    refine ⟨h,?_⟩
    rw [wg] at hh
    simp only [hdif] at hh
    have e2:∑ n,χ (update y a n) = ∑ n ∈ Line.ends (univ.filter fun n:ZMod L=>D (update y a n)),§(G (update y a n)):=by
      rw [Line.ends,sum_filter]
      refine sum_congr rfl fun n _=> ?_
      rw [hχ]
      refine if_congr ?_ rfl rfl
      simp only [mem_filter,mem_univ,true_and,ub]
    rw [e2]
    simp only [hω]
    exact hh
  choose Hf hHf using key
  obtain ⟨h,hh⟩ :∃ h:Tor d L->ℂ,∀ y n,h (update y a n)=Hf (update y a 0) n :=⟨fun x=>Hf (update x a 0) (x a),fun y n=>by simp⟩
  obtain ⟨F1,hF1⟩ :∃ F1:Tor d L->ℝ,∀ x,F1 x=§(h (x+ė a)-p x*h x):=⟨_,fun _=>rfl⟩
  obtain ⟨F2,hF2⟩ :∃ F2:Tor d L->ℝ,∀ x,F2 x=§(G x-h x):=⟨_,fun _=>rfl⟩
  obtain ⟨F3,hF3⟩ :∃ F3:Tor d L->ℝ,∀ x,F3 x=ω x*§(G (x+ė a)-p x*G x):=⟨_,fun _=>rfl⟩
  have hy:∀ y:Tor d L,∑ n:ZMod L,F1 (update y a n)+K*∑ n:ZMod L,F2 (update y a n)<=(1+A*t)*(∑ n:ZMod L,F3 (update y a n)+β*∑ n:ZMod L,χ (update y a n)):=by
    intro y
    have h4:=hHf (update y a 0)
    simp only [update_idem] at h4
    simp only [hF1,hF2,hF3,ua,hh]
    exact h4
  have hsum:=sum_le_sum (s:=(univ:Finset (Tor d L))) (fun y _=>hy y)
  simp only [sum_add_distrib,← mul_sum] at hsum
  rw [su,su,su,su] at hsum
  have hL:(0:ℝ)<L:=Nat.cast_pos.2 (NeZero.pos L)
  have hfin:∑ x,F1 x+K*∑ x,F2 x<=(1+A*t)*(∑ x,F3 x+β*∑ x,χ x):=by
    refine le_of_mul_le_mul_left ?_ hL
    linarith [hsum]
  simp only [hF1,hF2,hF3,hω,hχ] at hfin
  exact ⟨h,hfin⟩
private lemma lines:∃ A:ℝ,1<=A ∧ ∀ (d L:ℕ) [NeZero L] (_:1<=d) (p:Fin d->Tor d L->ℂ) (G:Tor d L->ℂ) (W D:Fin d->Tor d L->Prop) (l:ℕ) (t w β K:ℝ),(∀ a x,‖p a x‖ = 1)->2<=l->4*l<=L->0<t->t<1/8->0<w->w<=1->0<β->0<K->(∀ a x,¬(W a x ∧ D a x))->LineSeparated l W->A/t^2<=w*l->K*(l:ℝ)^2<=1->A/t^2*Real.sqrt K<=β/d->∃ h:Fin d->Tor d L->ℂ,kE K p G h<=(1+A*t)*kin w β W D p G:=by
  obtain ⟨A,hA,H⟩:=ld
  refine ⟨A,hA,?_⟩
  intro d L _ hd p G W D l t w β K hp hl hlL ht ht8 hw hw1 hβ hK hWD hsep h1 h2 h3
  have hd0:(0:ℝ)<d:=Nat.cast_pos.2 hd
  have hA':0<A:=by linarith
  have hβd:0<β/d:=div_pos hβ hd0
  have hall:=fun a=>H d L a (p a) G (W a) (D a) l t w (β/d) K (hp a) hl hlL ht ht8 hw hw1 hβd hK (hWD a) (fun x i=>hsep a x i) h1 h2 h3
  choose h hh using hall
  refine ⟨h,(sum_le_sum fun a _=>hh a).trans ?_⟩
  rw [← mul_sum,sum_add_distrib]
  refine mL (add_le_add le_rfl ?_) (by ps)
  calc ∑ a,β/d*∑ x,(if D a x ∨ D a (x-ė a) then §(G x) else 0)<=∑ _a:Fin d,β/d*∑ x,(if ∃ a,D a x ∨ D a (x-ė a) then §(G x) else 0):=by
        refine sum_le_sum fun a _=>mL (sum_le_sum fun x _=> ?_) hβd.le
        by_cases h4:D a x ∨ D a (x-ė a)
        · have h5:∃ a,D a x ∨ D a (x-ė a):=⟨a,h4⟩
          exact lE (by rw [ite_eq_left h4,ite_eq_left h5])
        · rw [ite_eq_right h4]
          split_ifs <;> ps
    _ = β*∑ x,(if ∃ a,D a x ∨ D a (x-ė a) then §(G x) else 0):=by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,show (d:ℝ)*(β/d)=β by field_simp]
private lemma nsq (z:ℂ): §z=z.re^2+z.im^2:=by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring
private lemma ims {n:ℕ} (u v:Fin n->ℝ) (hu:∑ s,u s^2=1) (hv:∑ s,v s^2=1) (k:ℝ) (hk:∑ s,(u s-v s)^2<=k) (A B:ℂ):∑ s,§((u s:ℂ)*A-(v s:ℂ)*B)<=§(A-B)+k/2*(§A+§B):=by
  obtain ⟨R,hR⟩ :∃ R:ℝ,R=A.re*B.re+A.im*B.im:=⟨_,rfl⟩
  have ht:∀ s,§((u s:ℂ)*A-(v s:ℂ)*B) = u s^2*(§A-R)+v s^2*(§B-R)+(u s-v s)^2*R:=by
    intro s
    rw [hR]
    simp only [nsq,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hAB: §(A-B)=§A+§B-2*R:=by
    rw [hR]
    simp only [nsq,Complex.sub_re,Complex.sub_im]
    ring
  have hR2:R<=(§A+§B)/2:=by
    have h0:0<=§(A-B):=sQ _
    linarith
  have h1:=mL hR2 (sN fun s (_:s ∈ univ)=>sQ (u s-v s))
  have h2:=mR hk (by ps:0<=(§A+§B)/2)
  rw [sum_congr rfl fun s _=>ht s,sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← sum_mul,hu,hv]
  linarith
private lemma sh (a:Fin d) (f:Ř):∑ x:Ť,f (x+ė a)=∑ x:Ť,f x:=Equiv.sum_comp (Equiv.addRight (ė a:Ť)) f
private lemma im {n:ℕ} (k:ℝ) (z:Fin n->Ř) (hz1:∀ x,∑ s,z s x^2=1) (hz2:∀ x a,∑ s,(z s (x+ė a)-z s x)^2<=k) (a:Fin d) (p:Ĉ) (hp:∀ x,‖p x‖ = 1) (h:Ĉ):∑ s,∑ x,§((z s (x+ė a):ℂ)*h (x+ė a)-p x*((z s x:ℂ)*h x))<=∑ x,§(h (x+ė a)-p x*h x)+k*∑ x,§(h x):=by
  have t:∀ x,∑ s,§((z s (x+ė a):ℂ)*h (x+ė a)-p x*((z s x:ℂ)*h x)) ≤ §(h (x+ė a)-p x*h x)+k/2*(§(h (x+ė a))+§(h x)):=by
    intro x
    have h1:=ims (fun s=>z s (x+ė a)) (fun s=>z s x) (hz1 _) (hz1 _) k (hz2 x a) (h (x+ė a)) (p x*h x)
    have e: §(p x*h x)=§(h x):=by rw [norm_mul,hp,one_mul]
    rw [e] at h1
    refine le_trans (lE (sum_congr rfl fun s _=> ?_)) h1
    have e2:p x*((z s x:ℂ)*h x)=(z s x:ℂ)*(p x*h x):=by ring
    rw [e2]
  have shift:∑ x,§(h (x+ė a))=∑ x,§(h x) :=sh a (fun x=>§(h x))
  rw [sum_comm]
  refine (sum_le_sum fun x _=>t x).trans (lE ?_)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,shift]
  ring
private lemma fs {n:ℕ} (K k:ℝ) (z:Fin n->Ř) (hz1:∀ x,∑ s,z s x^2=1) (hz2:∀ x a,∑ s,(z s (x+ė a)-z s x)^2<=k) (p:Ğ) (hp:∀ a x,‖p a x‖ = 1) (P:Ř) (G:Ĉ) (h:Ğ):∑ s,(∑ a,(∑ x,§((z s (x+ė a):ℂ)*h a (x+ė a)-p a x*((z s x:ℂ)*h a x))+K*∑ x,z s x^2*§(G x-h a x)) - ∑ x,P x*(z s x^2*§(G x)))<=kE K p G h+k*∑ a,∑ x,§(h a x) - ∑ x,P x*§(G x):=by
  have hq:∀ f:Ř,∑ s,∑ x,z s x^2*f x=∑ x,f x:=by
    intro f
    rw [sum_comm]
    refine sum_congr rfl fun x _=> ?_
    rw [← sum_mul,hz1,one_mul]
  have hP:∑ x,P x*§(G x)=∑ s,∑ x,P x*(z s x^2*§(G x)):=by
    rw [← hq (fun x=>P x*§(G x))]
    exact sum_congr rfl fun s _=>sum_congr rfl fun x _=>by ring
  rw [sum_sub_distrib]
  refine sub_le_sub ?_ (lE hP)
  rw [kE,sum_comm,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _=> ?_
  rw [sum_add_distrib,← mul_sum,hq (fun x=>§(G x-h a x))]
  linarith [im k z hz1 hz2 a (p a) (hp a) (h a)]
private def ch (c:Ť) (v:Ž):Ť:=fun j=>c j+((v j:ℤ):ZMod L)
private def bx (m:Ň):Finset (Ž):=Fintype.piFinset fun j=>Ico (0:ℤ) (m j:ℤ)
private def lc (c:Ť) (m:Ň) (z:Ř) (G:Ĉ) (v: ↥(bx m)):ℂ :=(z (ch c v.1):ℂ)*G (ch c v.1)
private def qf (K:ℝ) (ph:Fin d->(Ž)->Circle) (m:Ň) (V: ↥(bx m)->ℝ) (u: ↥(bx m)->ℂ):ℝ:=(star u ⬝ᵥ (boxMatrix K ph (bx m) V).mulVec u).re
private lemma mem_bx {m:Ň} {v:Ž}:v ∈ bx m ↔ ∀ j,0<=v j ∧ v j< m j:=by
  simp [bx]
private lemma mem_pts {m v:Ň}:v ∈ boxPts m ↔ ∀ j,v j< m j:=by simp [boxPts]
omit [NeZero L] in
private lemma tq (c:Ť) (v:Ň):torPt c v=ch c (fun j=>(v j:ℤ)):=by
  funext j
  simp [torPt,ch]
omit [NeZero L] in
private lemma ch_add (c:Ť) (v:Ž) (a:Fin d):ch c (v+ė a)=ch c v+ė a:=by
  funext j
  by_cases hj:j=a
  · subst hj; simp [ch,add_assoc]
  · simp [ch,hj]
omit [NeZero L] in
private lemma ch_inj (c:Ť) {v v':Ž} (hv:∀ j,0<=v j ∧ v j<L) (hv':∀ j,0<=v' j ∧ v' j<L) (h:ch c v=ch c v'):v=v':=by
  funext j
  have h1:c j+((v j:ℤ):ZMod L)=c j+((v' j:ℤ):ZMod L):=congrFun h j
  have h3:v j % (L:ℤ)=v' j % (L:ℤ):=(ZMod.intCast_eq_intCast_iff _ _ _).1 (add_left_cancel h1)
  rwa [Int.emod_eq_of_lt (hv j).1 (hv j).2,Int.emod_eq_of_lt (hv' j).1 (hv' j).2] at h3
omit [NeZero L] in
private lemma bx_inj (c:Ť) (m:Ň) (hm:∀ j,m j<L) {v v':Ž} (hv:v ∈ bx m) (hv':v' ∈ bx m) (h:ch c v=ch c v'):v=v':=by
  refine ch_inj c (fun j=> ?_) (fun j=> ?_) h
  · have h1:=mem_bx.1 hv j
    have h2:=hm j
    omega
  · have h1:=mem_bx.1 hv' j
    have h2:=hm j
    omega
omit [NeZero L] in
private lemma si (c:Ť) (m:Ň) (hm:∀ j,m j<L) (f:Ř):∑ v ∈ bx m,f (ch c v)=∑ x ∈ (bx m).image (ch c),f x:=by
  refine (sum_image ?_).symm
  intro v hv v' hv' h
  exact bx_inj c m hm (by simpa using hv) (by simpa using hv') h
private lemma sl (c:Ť) (m:Ň) (hm:∀ j,m j<L) (f:Ř) (hf:∀ x,0<=f x):∑ v ∈ bx m,f (ch c v)<=∑ x,f x:=by
  rw [si c m hm f]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _=>hf x)
private lemma se (c:Ť) (m:Ň) (hm:∀ j,m j<L) (f:Ř) (hf:∀ x,f x ≠ 0->∃ v ∈ bx m,ch c v=x):∑ v ∈ bx m,f (ch c v)=∑ x,f x:=by
  rw [si c m hm f]
  refine sum_subset (subset_univ _) (fun x _ hx=> ?_)
  by_contra hne
  exact hx (mem_image.2 (hf x hne))
omit [NeZero L] in
private lemma sp (c:Ť) (m:Ň) (f:Ř):∑ v ∈ bx m,f (ch c v)=∑ v ∈ boxPts m,f (torPt c v):=by
  refine (sum_nbij' (fun (v:Ň) (j:Fin d)=>(v j:ℤ)) (fun (v:Ž) (j:Fin d)=>(v j).toNat) ?_ ?_ ?_ ?_ ?_).symm
  · refine fun v hv=>mem_bx.2 fun j=> ?_
    have h1:=mem_pts.1 hv j
    show (0:ℤ)<=(v j:ℤ) ∧ (v j:ℤ)<(m j:ℤ)
    omega
  · refine fun v hv=>mem_pts.2 fun j=> ?_
    have h1:=mem_bx.1 hv j
    show (v j).toNat< m j
    omega
  · intro v _
    funext j
    simp
  · intro v hv
    funext j
    have h1:=mem_bx.1 hv j
    show (((v j).toNat:ℕ):ℤ)=v j
    omega
  · intro v _
    rw [tq]
private lemma ec (w:ℂ) (hw: ‖w‖ = 1):∃ z:Circle,(z:ℂ)=w:=by
  refine ⟨Circle.exp (Complex.arg w),?_⟩
  have h1:=Complex.norm_mul_exp_arg_mul_I w
  rw [hw,Complex.ofReal_one,one_mul] at h1
  rw [Circle.coe_exp]
  exact h1
private lemma wf (K:ℝ) (hK:0<K) (c:Ť) (m:Ň) (hm:∀ j,m j+1<L) (z:Ř) (hz:∀ x,z x ≠ 0->∃ v:Ň,(∀ j,1<=v j ∧ v j+1< m j) ∧ x=torPt c v) (p:Ğ) (ph:Fin d->(Ž)->Circle) (hph:∀ a v,(ph a v:ℂ)=p a (ch c v)) (P:Ř) (G:Ĉ) (h:Ğ):qf K ph m (fun v=>P (ch c v.1)) (lc c m z G)<=∑ a,(∑ x,§((z (x+ė a):ℂ)*h a (x+ė a)-p a x*((z x:ℂ)*h a x))+K*∑ x,z x^2*§(G x-h a x)) - ∑ x,P x*(z x^2*§(G x)):=by
  have hmL:∀ j,m j<L:=fun j=>by
    have h1:=hm j
    omega
  have hint:∀ v:Ž,(∀ j,0<=v j ∧ v j<=m j)->z (ch c v) ≠ 0->∀ j,1<=v j ∧ v j+1< m j:=by
    intro v hv hne j
    obtain ⟨v',hv',hx⟩:=hz _ hne
    have hEq:v=fun j=>(v' j:ℤ):=by
      refine ch_inj c (fun i=> ?_) (fun i=> ?_) (hx.trans (tq c v'))
      · have h1:=hv i
        have h2:=hmL i
        omega
      · have h1:=hv' i
        have h2:=hmL i
        show (0:ℤ)<=(v' i:ℤ) ∧ (v' i:ℤ)<(L:ℤ)
        omega
    have h1:v j=(v' j:ℤ):=congrFun hEq j
    have h2:=hv' j
    omega
  obtain ⟨k,hk1,hk2⟩ :∃ k:Fin d->(Ž)->ℂ, (∀ a v,v ∈ bx m->k a v=(z (ch c v):ℂ)*h a (ch c v)) ∧ (∀ a v,v ∉ bx m->k a v=0) :=⟨fun a v=>if v ∈ bx m then (z (ch c v):ℂ)*h a (ch c v) else 0, fun a v hv=>ite_eq_left hv,fun a v hv=>ite_eq_right hv⟩
  have hk3:∀ a v,k a v ≠ 0->∀ j,1<=v j ∧ v j+1< m j:=by
    intro a v hne
    by_cases hv:v ∈ bx m
    · refine hint v (fun j=> ?_) fun h0=>hne (by rw [hk1 a v hv,h0]; simp)
      have h1:=mem_bx.1 hv j
      omega
    · exact absurd (hk2 a v hv) hne
  have hk4:∀ (a:Fin d) (v:Ž),(∀ j,0<=v j ∧ v j<=m j)->k a v=(z (ch c v):ℂ)*h a (ch c v):=by
    intro a v hv
    by_cases hmem:v ∈ bx m
    · exact hk1 a v hmem
    · have h0:z (ch c v)=0:=by
        by_contra hne
        refine hmem (mem_bx.2 fun j=> ?_)
        have h1:=hint v hv hne j
        omega
      rw [hk2 a v hmem,h0]
      simp
  have hs:∀ (v:Ž) (a j:Fin d),(v+(ė a:Ž)) j=v j+(if j=a then 1 else 0):=by
    intro v a j
    simp [Pi.single_apply]
  have hu:∀ a,support (k a) ⊆ (↑(bx m):Set (Ž)):=by
    intro a v hv
    by_contra hn
    exact hv (hk2 a v fun h1=>hn (mem_coe.2 h1))
  refine (Trace.box_form_le K hK ph (bx m) (fun v=>P (ch c v.1)) (lc c m z G) k hu).trans ?_
  have hn:∀ (r:ℝ) (z:ℂ),§((r:ℂ)*z)=r^2*§z:=by
    intro r z
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine sub_le_sub (sum_le_sum fun a _=>add_le_add ?_ (mL ?_ hK.le)) (lE ?_)
  · have ht:∑' v:Ž,§(k a (v+ė a)-(ph a v:ℂ)*k a v) = ∑ v ∈ bx m,§(k a (v+ė a)-(ph a v:ℂ)*k a v):=by
      refine tsum_eq_sum ?_
      intro v hv
      have h0:k a (v+ė a)=0:=by
        by_contra hne
        refine hv (mem_bx.2 fun j=> ?_)
        have h2:=hk3 a (v+ė a) hne j
        rw [hs v a j] at h2
        split_ifs at h2 <;> omega
      rw [h0,hk2 a v hv]
      simp
    rw [ht]
    refine le_trans (lE (sum_congr rfl fun v hv=> ?_)) (sl c m hmL (fun x=>§((z (x+ė a):ℂ)*h a (x+ė a)-p a x*((z x:ℂ)*h a x))) (fun x=>sQ _))
    have h1:∀ j,0<=(v+(ė a:Ž)) j ∧ (v+(ė a:Ž)) j<=m j:=by
      intro j
      have h2:=mem_bx.1 hv j
      rw [hs v a j]
      split_ifs <;> omega
    rw [hk4 a _ h1,hk1 a v hv,hph,ch_add]
  · refine le_trans (lE ?_) (sl c m hmL (fun x=>z x^2*§(G x-h a x)) (fun x=>by ps))
    refine (sum_congr rfl fun v _=> ?_).trans (sum_coe_sort (bx m) (fun v=>z (ch c v)^2*§(G (ch c v)-h a (ch c v))))
    rw [lc,hk1 a v.1 v.2,← mul_sub,hn]
  · have h1:∑ v ∈ bx m,P (ch c v)*(z (ch c v)^2*§(G (ch c v)))=∑ x,P x*(z x^2*§(G x)):=by
      refine se c m hmL (fun x=>P x*(z x^2*§(G x))) fun x hx=> ?_
      obtain ⟨v,hv,hxv⟩:=hz x fun h0=>hx (by simp [h0])
      refine ⟨fun j=>(v j:ℤ),mem_bx.2 fun j=> ?_,by rw [hxv,tq]⟩
      have h1:=hv j
      show (0:ℤ)<=(v j:ℤ) ∧ (v j:ℤ)<(m j:ℤ)
      omega
    rw [← h1]
    refine ((sum_congr rfl fun v _=> ?_).trans (sum_coe_sort (bx m) (fun v=>P (ch c v)*(z (ch c v)^2*§(G (ch c v)))))).symm
    rw [lc,hn]
private lemma pg {V N:Type*} [Fintype V] [DecidableEq V] [Fintype N] (sg:V->V->ℝ) (hsq:∀ z x,sg z x*sg z x=1) (ha:∀ z x,z ≠ x->sg x z = -sg z x) (F:Finset V->ℂ) (g:N->V) (hg:Injective g) (z:V->ℝ) (hz:∀ x,|z x| ≤ 1) (c:N->ℂ):∑ Y:Finset V,§(∑ v,(starRingEnd ℂ) (c v)*((z (g v):ℂ)*amp sg F Y (g v)))<=(∑ X:Finset V,§(F X))*∑ v,§(c v):=by
  obtain ⟨b,hb1,hb2⟩ :∃ b:V->ℂ,(∀ v,b (g v)=(starRingEnd ℂ) (c v)*(z (g v):ℂ)) ∧ ∀ x,x ∉ Set.range g->b x=0 :=⟨Function.extend g (fun v=>(starRingEnd ℂ) (c v)*(z (g v):ℂ)) (fun _=>0), fun v=>hg.extend_apply _ _ v,fun x hx=>Function.extend_apply' _ _ _ hx⟩
  have e1:∀ Y:Finset V,∑ v,(starRingEnd ℂ) (c v)*((z (g v):ℂ)*amp sg F Y (g v)) = ∑ x,b x*amp sg F Y x:=fun Y => Fintype.sum_of_injective g hg _ _ (fun x hx=>by rw [hb2 x hx,zero_mul]) (fun v=>by rw [hb1,mul_assoc])
  have e2:∑ v,§((starRingEnd ℂ) (c v)*(z (g v):ℂ))=∑ x,§(b x) :=Fintype.sum_of_injective g hg _ _ (fun x hx=>by rw [hb2 x hx]; simp) (fun v=>by rw [hb1])
  have e3:∑ x,§(b x)<=∑ v,§(c v):=by
    rw [← e2]
    refine sum_le_sum fun v _=> ?_
    have h1: ‖(starRingEnd ℂ) (c v)‖ = ‖c v‖:=by simp
    rw [norm_mul,mul_pow,h1,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (sQ _) (pow_le_one₀ (abs_nonneg _) (hz _))
  simp only [e1]
  refine (pauli_bound sg hsq ha F b).trans ?_
  rw [mul_comm]
  exact mL e3 (sN fun X _=>sQ _)
private lemma wt (K:ℝ) (c:Ť) (m:Ň) (hm:∀ j,m j<L) (z:Ř) (hz:∀ x,|z x| ≤ 1) (ph:Fin d->(Ž)->Circle) (V: ↥(bx m)->ℝ) (sg:Ť->Ř) (hsq:∀ z x,sg z x*sg z x=1) (ha:∀ z x,z ≠ x->sg x z = -sg z x) (F:Finset (Ť)->ℂ): -((∑ X,§(F X))*Trace.negMoment 1 (Trace.boxMatrix_isHermitian K ph (bx m) V))<=∑ Y:Finset (Ť),qf K ph m V (lc c m z (amp sg F Y)) :=Trace.trace_ge_neg (Trace.boxMatrix_isHermitian K ph (bx m) V) (∑ X,§(F X)) (fun Y:Finset (Ť)=>lc c m z (amp sg F Y)) fun c' => pg sg hsq ha F (fun v: ↥(bx m)=>ch c v.1) (fun v v' h=>Subtype.ext (bx_inj c m hm v.2 v'.2 h)) z hz c'
private lemma lw {n:ℕ} (B X K:ℝ) (S q:Fin n->ℝ) (hB:0<=B) (hX:0<=X) (hS:∑ s,S s<=K) (h:∀ s,-(B*(X*S s))<=q s): -(B*(X*K))<=∑ s,q s:=by
  have h1:∑ s,-(B*(X*S s))<=∑ s,q s:=sum_le_sum fun s _=>h s
  rw [sum_neg_distrib,← mul_sum,← mul_sum] at h1
  linarith [mL (mL hS hX) hB]
private lemma up1 {ι:Type*} [Fintype ι] (s Q N R:ι->ℝ) (u v:ℝ) (h:∀ Y,s Y<=u*Q Y+v*N Y-R Y):∑ Y,s Y<=u*∑ Y,Q Y+v*∑ Y,N Y - ∑ Y,R Y:=by
  refine (sum_le_sum fun Y _=>h Y).trans (lE ?_)
  rw [sum_sub_distrib,sum_add_distrib,mul_sum,mul_sum]
private lemma h_sq (G:Ĉ) (h:Ğ):∑ a,∑ x,§(h a x)<=2*(d:ℝ)*∑ x,§(G x)+2*∑ a,∑ x,§(G x-h a x):=by
  have h1:∀ a,∑ x,§(h a x)<=2*∑ x,§(G x)+2*∑ x,§(G x-h a x):=by
    intro a
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x _=> ?_
    simp only [nsq,Complex.sub_re,Complex.sub_im]
    nlinarith [sQ (2*(G x).re-(h a x).re),sQ (2*(G x).im-(h a x).im)]
  refine (sum_le_sum fun a _=>h1 a).trans (lE ?_)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  ring
private lemma a_1 (t A K e E B H Q N R D s:ℝ) (ht:0<t) (ht1:t<=1) (hA:0<A) (he:0<=e) (heK:e<=K) (hB:0<=B) (h1:K*B<=E) (h2:E<=(1+A*t)*Q) (h3:H<=2*D*N+2*B) (h4:s<=E+t*e*H-R):s<=(1+(2+3*A)*t)*Q+2*D*t*e*N-R:=by
  have a1:e*B<=E:=(mR heK hB).trans h1
  have a2:0<=E:=(mul_nonneg he hB).trans a1
  have a0:0<1+A*t:=by ps
  have a3:0<=Q:=by
    by_contra hq
    linarith [mul_neg_of_pos_of_neg a0 (lt_of_not_ge hq)]
  have a4:t*e*H<=t*e*(2*D*N+2*B):=mL h3 (by ps)
  have a5:t*(e*B)<=t*E:=mL a1 ht.le
  have a6:(1+2*t)*E<=(1+2*t)*((1+A*t)*Q):=mL h2 (by ps)
  have a8:t*t<=t:=by nlinarith
  have a7:A*Q*(t*t)<=A*Q*t:=mL a8 (by ps)
  linarith
private lemma a_2 (t C C' A D μ e N R Q U p B:ℝ) (ht:0<t) (ht1:t<=1) (hC':0<C') (hA:0<A) (hD:0<=D) (hC:C=8+(2*C'+1)+(2+3*A)+2*D) (hμ:0<μ) (he:0<=e) (hN:0<=N) (hQ:0<=Q) (hU:U=μ*N-R) (hU0:0<=U) (hp:0<=p) (hB:0<=B) (h: -(B*((1+C'*t)*(1+t)*p))<=(1+(2+3*A)*t)*Q+2*D*t*e*N-R):μ*(1-C*t)*N-C*t*e*N-(1+C*t)*p*B<=(1+C*t)*(Q+U):=by
  have hCpos:0<C:=by linarith
  have a8:t*t<=t:=by nlinarith
  have h1:C'*(t*t)<=C'*t:=mL a8 hC'.le
  have h2:(2*C'+1)*t<=C*t:=mR (by linarith) ht.le
  have h3:(2+3*A)*t<=C*t:=mR (by linarith) ht.le
  have s1:(1+C'*t)*(1+t)*(p*B)<=(1+C*t)*(p*B) :=mR (by linarith) (by ps)
  have s2:(1+(2+3*A)*t)*Q<=(1+C*t)*Q:=mR (by linarith) hQ
  have s3:2*D*(t*e*N)<=C*(t*e*N):=mR (by linarith) (by ps)
  have s4:0<=μ*(C*t)*N:=by ps
  have s5:0<=C*t*U:=by ps
  linarith
private lemma t_1 {T:ℝ} (h:0<=T):T<=(1+T)^2:=by nlinarith [sQ T]
private lemma t_2 {T C:ℝ} (h:1<=T) (h1:T<=C):T<=C^2:=h1.trans (le_self_pow₀ (h.trans h1) two_ne_zero)
private lemma l0 (d:ℕ):0<=ltConst (3/2) d:=by
  unfold ltConst
  exact div_nonneg (Real.Gamma_pos_of_pos (by norm_num)).le (mul_nonneg (Real.rpow_nonneg (by ps) _) (Real.Gamma_pos_of_pos (by ps)).le)
end Aux
/-- The lower bound for one label. `C` depends only on `d`; `δ` is small, and then `ε` is small. -/
theorem pointwise_bound (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ δ M₀ : ℝ, 0 < δ → δ < 1 / C → 1 ≤ M₀ →
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (ε μ σ w β : ℝ) (l L : ℕ) [NeZero L] (P : Tor d L → ℝ)
      (sg : Tor d L → Tor d L → ℝ) (F : Finset (Tor d L) → ℂ) (π : Fin d → Tor d L → ℂ)
      (weak dropped : Finset (Tor d L) → Fin d → Tor d L → Prop),
      0 < ε → ε ≤ 1 → C₁ / ε ≤ L → 2 ≤ l → 4 * l ≤ L → 0 < μ → 0 < σ → μ + σ ≤ M₀ * ε ^ 2 → (∀ x, P x ≤ μ) →
      C₂ * ε ^ 2 ≤ 1 → 0 < w → w ≤ 1 → C₂ ≤ w * l → C₂ * ε * l ≤ 1 → C₂ * ε ≤ β →
      (∀ z x, sg z x * sg z x = 1) → (∀ z x, z ≠ x → sg x z = -sg z x) → (∀ a x, ‖π a x‖ = 1) →
      (∀ Y, LineSeparated l (weak Y)) → (∀ Y a x, ¬(weak Y a x ∧ dropped Y a x)) →
      μ * (1 - C * δ) * ∑ Y, ∑ x, ‖amp sg F Y x‖ ^ 2 - C * δ * ε ^ 2 * ∑ Y, ∑ x, ‖amp sg F Y x‖ ^ 2 -
          (1 + C * δ) * potBound d L σ P * ∑ X, ‖F X‖ ^ 2 ≤
        (1 + C * δ) * ∑ Y, ((∑ a, ∑ x, (if weak Y a x then w else if dropped Y a x then 0 else 1) *
            ‖amp sg F Y (x + Pi.single a 1) - π a x * amp sg F Y x‖ ^ 2) +
          β * (∑ x, if ∃ a, dropped Y a x ∨ dropped Y a (x - Pi.single a 1) then ‖amp sg F Y x‖ ^ 2 else 0) +
          ∑ x, (μ - P x) * ‖amp sg F Y x‖ ^ 2) := by
  obtain ⟨A,hA1,hl1⟩:=lines
  obtain ⟨C',c,hC',hc,hneg⟩:=Trace.box_negMoment_le d (Trace.traceBound d)
  have hA:0<A:=by linarith
  have hd0:(0:ℝ)<d:=Nat.cast_pos.2 hd
  obtain ⟨C,hC⟩ :∃ C:ℝ,C=8+(2*C'+1)+(2+3*A)+2*(d:ℝ):=⟨_,rfl⟩
  have hCpos:0<C:=by linarith
  refine ⟨C,hCpos,?_⟩
  intro δ M₀ hδ hδC hM₀
  have hδ8:δ<1/8:=by
    have h1:δ*C<1:=(lt_div_iff₀ hCpos).1 hδC
    have h2:δ*8<=δ*C:=mL (by linarith) hδ.le
    linarith
  have hδ1:δ<=1:=by linarith
  obtain ⟨b,hb,hbc,hb1⟩ :∃ b:ℝ,0<b ∧ b<=c ∧ b<=1 :=⟨min c 1,lt_min hc one_pos,min_le_left _ _,min_le_right _ _⟩
  obtain ⟨C₁,hC₁,hwin⟩:=windows d hd δ hδ hδ1
  have hcd:0<b*δ^2:=by ps
  have hcd1:b*δ^2<=1:=(mR hb1 (by ps)).trans (by rw [one_mul]; exact pow_le_one₀ hδ.le hδ1)
  obtain ⟨T,hT⟩ :∃ T:ℝ,T=M₀/(b*δ^2):=⟨_,rfl⟩
  have hT0:0<T:=by rw [hT]; exact div_pos (by linarith) hcd
  have hT1:T*(b*δ^2)=M₀:=by
    rw [hT]
    field_simp
  have hT2:1<=T:=by linarith [mL hcd1 hT0.le]
  obtain ⟨S,hS⟩ :∃ S:ℝ,S=A/δ^2:=⟨_,rfl⟩
  have hS0:0<S:=by rw [hS]; exact div_pos hA (by ps)
  obtain ⟨C₂,hC₂⟩ :∃ C₂:ℝ,C₂=1+T+S+d*(S*(1+T)):=⟨_,rfl⟩
  have hST:0<d*(S*(1+T)):=by ps
  have hC20:0<C₂:=by linarith
  refine ⟨C₁,C₂,hC₁,hC20,?_⟩
  intro ε μ σ w β l L _ P sg F π weak dropped hε hε1 hL hl hlL hμ hσ hμσ hP h1 hw hw1 h2 h3 h4 hsq ha hπ hsep hwd
  have hC2T:T<=C₂:=by linarith
  have hε2:0<ε^2:=by ps
  have hβ:0<β:=lt_of_lt_of_le (by ps) h4
  obtain ⟨K,hK⟩ :∃ K:ℝ,K=T*ε^2:=⟨_,rfl⟩
  have hεK:ε^2<=K:=by rw [hK]; exact le_mul_of_one_le_left hε2.le hT2
  have hK0:0<K:=by linarith
  have hqeq:M₀*ε^2=b*δ^2*K:=by
    rw [hK,← hT1]
    ring
  have hK1:K<=1:=by rw [hK]; exact (mR hC2T hε2.le).trans h1
  have hcc:b*δ^2<=c*δ^2:=mR hbc (by ps)
  have hq1:M₀*ε^2<=c*δ^2:=by rw [hqeq]; exact (mul_le_of_le_one_right hcd.le hK1).trans hcc
  have hq2:M₀*ε^2<=c*δ^2*K:=by rw [hqeq]; exact mR hcc hK0.le
  have hKl:K*(l:ℝ)^2<=1:=by
    have g1:(C₂*ε*l)^2<=1:=pow_le_one₀ (by ps) h3
    have g3:=mR (t_2 hT2 hC2T) (by ps:0<=ε^2*(l:ℝ)^2)
    rw [hK]
    linarith
  have hsqrt:Real.sqrt K<=(1+T)*ε:=by
    refine Real.sqrt_le_iff.2 ⟨by ps,?_⟩
    have g3:=mR (t_1 hT0.le) hε2.le
    rw [hK]
    linarith
  have hβd:A/δ^2*Real.sqrt K<=β/d:=by
    rw [← hS,le_div_iff₀ hd0]
    have g1:=mR (mL hsqrt hS0.le) hd0.le
    have g2:=mR (by linarith:d*(S*(1+T))<=C₂) hε.le
    linarith
  have hwl:A/δ^2<=w*l:=by linarith
  obtain ⟨W,hW⟩ :∃ W:Tor d L->ℝ,∀ x,W x=(max 0 (P x+σ))^(((3:ℝ)+d)/2):=⟨_,fun _=>rfl⟩
  have hW0:∀ x,0<=W x:=fun x=>by
    rw [hW]
    exact Real.rpow_nonneg (le_max_left _ _) _
  obtain ⟨n,M,c₀,m,z,hLM,hm,hu,hz1,hz2,hcov⟩:=hwin ε L W hε hε1 hL hW0
  have hmL:∀ s j,m s j+1<L:=fun s j=>by
    have g1:=hm s j
    omega
  have hzabs:∀ s x,|z s x| ≤ 1:=by
    intro s x
    have g1:z s x^2<=∑ s',z s' x^2 :=Finset.single_le_sum (f:=fun s'=>z s' x^2) (fun s' _=>sQ _) (Finset.mem_univ s)
    rw [hz1] at g1
    exact (sq_le_one_iff_abs_le_one _).1 g1
  have hline:=fun Y:Finset (Tor d L)=>hl1 d L hd π (amp sg F Y) (weak Y) (dropped Y) l δ w β K hπ hl hlL hδ hδ8 hw hw1 hβ hK0 (hwd Y) (hsep Y) hwl hKl hβd
  choose h hh using hline
  have hf:=fun (s:Fin n) (a:Fin d) (v:Fin d->ℤ)=>ec _ (hπ a (ch (c₀ s) v))
  choose ph hph using hf
  have hQ0:∀ Y,0<=kin w β (weak Y) (dropped Y) π (amp sg F Y):=by
    intro Y
    refine add_nonneg (sN fun a _=>sN fun x _=>mul_nonneg ?_ (sQ _)) (mul_nonneg hβ.le (sN fun x _=> ?_))
    · split_ifs <;> first | exact hw.le | norm_num
    · split_ifs <;> ps
  obtain ⟨q,hq⟩ :∃ q:Fin n->Finset (Tor d L)->ℝ,∀ s Y,q s Y = qf K (ph s) (m s) (fun v=>P (ch (c₀ s) v.1)) (lc (c₀ s) (m s) (z s) (amp sg F Y)):=⟨_,fun _ _=>rfl⟩
  have up:∀ Y,∑ s,q s Y<=(1+(2+3*A)*δ)*kin w β (weak Y) (dropped Y) π (amp sg F Y)+2*(d:ℝ)*δ*ε^2*(∑ x,‖amp sg F Y x‖^2) - ∑ x,P x*‖amp sg F Y x‖^2:=by
    intro Y
    have g1:∑ s,q s Y<=kE K π (amp sg F Y) (h Y)+δ*ε^2*∑ a,∑ x,‖h Y a x‖^2 - ∑ x,P x*‖amp sg F Y x‖^2:=by
      refine (Finset.sum_le_sum fun s _=> ?_).trans (fs K (δ*ε^2) z hz1 hz2 π hπ P (amp sg F Y) (h Y))
      rw [hq]
      exact wf K hK0 (c₀ s) (m s) (hmL s) (z s) (hu s) π (ph s) (hph s) P (amp sg F Y) (h Y)
    have g3:K*∑ a,∑ x,‖amp sg F Y x-h Y a x‖^2<=kE K π (amp sg F Y) (h Y):=by
      rw [kE,Finset.mul_sum]
      exact Finset.sum_le_sum fun a _=>le_add_of_nonneg_left (sN fun x _=>sQ _)
    exact a_1 δ A K (ε^2) _ _ _ _ _ _ (d:ℝ) _ hδ hδ1 hA hε2.le hεK (sN fun a _=>sN fun x _=>sQ _) g3 (hh Y) (h_sq (amp sg F Y) (h Y)) g1
  have hUP:=up1 _ _ _ _ _ _ up
  have hBF:0<=∑ X,‖F X‖^2:=sN fun X _=>sQ _
  have hX:0<=(1+C'*δ)*(2/(3*Real.sqrt 3))*σ^(-(1/2):ℝ)*ltConst (3/2) d :=mul_nonneg (by ps) (l0 d)
  have lo:∀ s,-((∑ X,‖F X‖^2)*((1+C'*δ)*(2/(3*Real.sqrt 3))*σ^(-(1/2):ℝ) * ltConst (3/2) d*∑ v ∈ boxPts (m s),W (torPt (c₀ s) v)))<=∑ Y,q s Y:=by
    intro s
    have g1:=wt K (c₀ s) (m s) (fun j=>(Nat.lt_succ_self _).trans (hmL s j)) (z s) (hzabs s) (ph s) (fun v=>P (ch (c₀ s) v.1)) sg hsq ha F
    have g2:=hneg δ K (M₀*ε^2) σ (ph s) (bx (m s)) (fun v=>P (ch (c₀ s) v.1)) hδ hδ8 hK0 (by linarith) hq1 hq2 hσ (fun v=>by linarith [hP (ch (c₀ s) v.1)])
    have g4:∑ v: ↥(bx (m s)),(max 0 (P (ch (c₀ s) v.1)+σ))^(((3:ℝ)+d)/2) = ∑ v ∈ boxPts (m s),W (torPt (c₀ s) v) :=(Finset.sum_congr rfl fun v _=>(hW _).symm).trans ((Finset.sum_coe_sort (bx (m s)) (fun v=>W (ch (c₀ s) v))).trans (sp (c₀ s) (m s) W))
    rw [g4] at g2
    simp only [hq]
    exact (neg_le_neg (mL g2 hBF)).trans g1
  have hLO:=lw _ _ _ (fun s=>∑ v ∈ boxPts (m s),W (torPt (c₀ s) v)) (fun s=>∑ Y,q s Y) hBF hX hcov lo
  have hpot:potBound d L σ P = 2/(3*Real.sqrt 3)*σ^(-(1/2):ℝ)*ltConst (3/2) d*∑ x,W x:=by
    unfold potBound
    simp only [hW]
  have hpot0:0<=potBound d L σ P:=by
    rw [hpot]
    exact mul_nonneg (mul_nonneg (by ps) (l0 d)) (sN fun x _=>hW0 x)
  have hU:∑ Y,∑ x,(μ-P x)*‖amp sg F Y x‖^2 = μ*∑ Y,∑ x,‖amp sg F Y x‖^2 - ∑ Y,∑ x,P x*‖amp sg F Y x‖^2:=by
    simp only [sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_add_distrib]
  refine a_2 δ C C' A d μ (ε^2) _ _ _ _ _ _ hδ hδ1 hC' hA hd0.le hC hμ hε2.le (sN fun Y _=>sN fun x _=>sQ _) (sN fun Y _=>hQ0 Y) hU (sN fun Y _=>sN fun x _ => mul_nonneg (sub_nonneg.2 (hP x)) (sQ _)) hpot0 hBF (le_trans (lE ?_) (hLO.trans (Finset.sum_comm.le.trans hUP)))
  rw [hpot]
  ring
end HubbardDoping.Body
