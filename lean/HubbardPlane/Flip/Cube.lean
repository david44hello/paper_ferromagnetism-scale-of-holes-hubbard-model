-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Flip.Dipole

/-! # Lemma 4.2 for one cube -/

@[expose] public section

noncomputable section

namespace HubbardPlane

/-- The cube of radius `b` around `0`. -/
def box (b : ℕ) : Finset Z2 := Finset.Icc (fun _ => -(b : ℤ)) (fun _ => (b : ℤ))

open Classical in
/-- The energy on all bonds of the cube. -/
def boxE (b : ℕ) (β : Z2 → ℂ) : ℝ := ∑ a, ∑ x ∈ box b, if x + ez a ∈ box b then ‖β (x + ez a) - β x‖ ^ 2 else 0

open Classical in
/-- The energy on the bonds of the cube that do not touch `0`. -/
def boxE' (b : ℕ) (β : Z2 → ℂ) : ℝ :=
  ∑ a, ∑ x ∈ box b, if x + ez a ∈ box b ∧ x ≠ 0 ∧ x + ez a ≠ 0 then ‖β (x + ez a) - β x‖ ^ 2 else 0

local macro "ps":tactic=>`(tactic|positivity)
local macro "sf":tactic=>`(tactic|(split_ifs<;>positivity))
local notation:max "§" x:max=>‖x‖^2
local notation "Ĉ"=>Z2->ℂ
open Finset Function Lean.Parser.Command
open scoped Classical
local notation "Ŵ" b:max=>({x:Z2//x∈box b}->ℂ)
local macro "lm" n:ident s:declSig v:declVal:command=>`(private theorem $n:ident $s $v)
variable (b:ℕ)
lm mL {a b c:ℝ}(h:b<=c)(k:0<=a):a*b<=a*c:=mul_le_mul_of_nonneg_left h k
lm mR {a b c:ℝ}(h:b<=c)(k:0<=a):b*a<=c*a:=mul_le_mul_of_nonneg_right h k
lm sN {ι:Type*}{s:Finset ι}{f:ι->ℝ}(h:∀ x∈s,0<=f x):0<=∑ x∈s,f x:=Finset.sum_nonneg h
lm sC {ι:Type*}{s:Finset ι}{f g:ι->ℝ}(h:∀ x∈s,f x=g x):∑ x∈s,f x=∑ x∈s,g x:=Finset.sum_congr rfl h
lm s2 {M:Type*} [AddCommMonoid M] (f:Fin 2->M):∑ i,f i=f 0+f 1:=Fin.sum_univ_two f
lm sQ (a:ℝ):0<=a^2:=sq_nonneg a
lm je (a:Fin 2):a=0∨a=1:=by omega
lm jz (x:Z2):(x+ez 0) 0=x 0+1∧(x+ez 0) 1=x 1∧(x+ez 1) 0=x 0∧(x+ez 1) 1=x 1+1∧(x-ez 0) 0=x 0-1∧(x-ez 0) 1=x 1∧(x-ez 1) 0=x 0∧(x-ez 1) 1=x 1-1∧(ez 0) 0=1∧(ez 0) 1=0∧(ez 1) 0=0∧(ez 1) 1=1∧(-ez 0) 0=-1∧(-ez 0) 1=0∧(-ez 1) 0=0∧(-ez 1) 1=-1∧(0:Z2) 0=0∧(0:Z2) 1=0:=by
 simp [ez]
lm ka (x:Z2)(n:ℕ):(x+n • ez 0) 0=x 0+(n:ℤ)∧(x+n • ez 0) 1=x 1:=by
 simp [ez]
lm kj (p:Fin 2->Prop):(∀ a,p a)↔p 0∧p 1:=
 ⟨fun h=>⟨h 0,h 1⟩,fun h a=>by obtain rfl|rfl:=je a;exacts [h.1,h.2]⟩
lm jy (x:Z2):x∈box b↔-(b:ℤ)<=x 0∧x 0<=b∧-(b:ℤ)<=x 1∧x 1<=b:=by
 simp only [box,Finset.mem_Icc,Pi.le_def,kj]
 omega
private def ja (x:Z2):Prop:=-(b:ℤ)<x 0∧x 0<b∧-(b:ℤ)<x 1∧x 1<b
private def jf (p x:Z2):ℤ:=max (x 0-p 0) (p 0-x 0)+max (x 1-p 1) (p 1-x 1)
local macro "go" x:term:max a:term:max:tactic=>`(tactic|(
 have:=jz $x
 try simp only [jy,ja,jf] at*
 rcases je $a with h|h<;>(try subst h)<;>omega))
lm jl (x:Z2):(∀ j,|x j|<(b:ℤ))↔ja b x:=by
 simp only [kj,abs_lt,ja,and_assoc]
lm kq (x:Z2):(∃ j,(b:ℤ)<=|x j|)↔¬ja b x:=by
 simp only [←jl,not_forall,not_lt]
lm kb (x:Z2)(h:ja b x):x∈box b:=by go x 0
lm kd (x:Z2)(h:x∉box b):¬ja b x:=fun h'=>h (kb b x h')
lm ke (u:Ĉ)(hu:∀ x,¬ja b x->u x=0)(x:Z2)(a:Fin 2)
  (h:x∉box b∨x+ez a∉box b):u x=0∧u (x+ez a)=0:=
 ⟨hu _ (by clear hu;go x a),hu _ (by clear hu;go x a)⟩
lm kw (hb:1<=b):ja b 0:=by go 0 0
lm kt:(0:Z2)∈box b:=by go 0 0
lm jm (x:Z2)(h:x 0≠0∨x 1≠0):x≠0:=by
 rintro rfl
 simp at h
lm jw (a:Fin 2):ez a≠0:=jm _ (by go 0 a)
lm jx (a:Fin 2):-ez a≠0:=neg_ne_zero.mpr (jw a)
lm qo (hb:1<=b)(a:Fin 2):ez a∈box b∧-ez a∈box b:=by go 0 a
lm jk (z:ℂ):§z=z.re^2+z.im^2:=by
 rw [Complex.sq_norm,Complex.normSq_apply]
 ring
lm qu (z:ℂ)(h:§z<=0):z=0:=by
 rw [jk] at h
 apply Complex.ext<;>simp<;>nlinarith [sQ z.re,sQ z.im]
lm kr (x y ε:ℝ)(hε:0<ε):(x+y)^2<=(1+ε)*x^2+(1+1/ε)*y^2:=by
 have hh:0<=(ε*x-y)^2/ε:=div_nonneg (sQ _) hε.le
 have yg:(ε*x-y)^2/ε=ε*x^2+(1/ε)*y^2-2*x*y:=by
  field_simp
  ring
 rw [yg] at hh
 linarith [add_sq x y]
lm kf (z w:ℂ)(ε:ℝ)(hε:0<ε):§(z+w)<=(1+ε)*§z+(1+1/ε)*§w:=by
 rw [jk,jk,jk,Complex.add_re,Complex.add_im]
 have h1:=kr z.re w.re ε hε
 have h2:=kr z.im w.im ε hε
 linarith
lm ju (z w:ℂ):§(z+w)<=2*§z+2*§w:=by
 have h:=kf z w 1 one_pos
 norm_num at h
 linarith
private def jc (z w:ℂ):ℝ:=z.re*w.re+z.im*w.im
local macro "cs" l:(Lean.Parser.Tactic.location)?:tactic=>`(tactic|simp only [jk,jc,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,add_sub_cancel_right] $(l)?)
lm jn (w:ℂ):jc 0 w=0:=by simp [jc]
lm ql (m m' u u':ℂ):§((m'+u')-(m+u))=§(m'-m)+§(u'-u)+2*jc (u'-u) (m'-m):=by
 cs
 ring
lm ji (f:Z2->ℝ)(S:Finset Z2)(v:Z2)(h:∀ x,x∉S->x+v∉S->f x=0):HasFiniteSupport f:=by
 refine (S∪S.image fun x=>x-v).finite_toSet.subset fun x hx=>?_
 by_contra hn
 simp only [Finset.mem_coe,mem_union,not_or] at hn
 exact hx (h x hn.1 fun hv=>hn.2 (mem_image.mpr ⟨x+v,hv,add_sub_cancel_right x v⟩))
lm qe (f:Z2->ℝ)(v:Z2):∑ᶠ x,f (x+v)=∑ᶠ x,f x:=
 finsum_comp_equiv (Equiv.addRight v) (f:=f)
lm km (f:Z2->ℝ)(S:Finset Z2)(h:∀ x,x∉S->f x=0):∑ᶠ x,f x=∑ x∈S,f x:=by
 exact finsum_eq_sum_of_support_subset f fun x hx=>by by_contra hn;exact hx (h x hn)
lm qn (φ ψ:Ĉ)(S:Finset Z2)(hφ:∀ x,x∉S->φ x=0)(e:Z2):∑ᶠ x,jc (φ (x+e)-φ x) (ψ (x+e)-ψ x)=∑ᶠ x,jc (φ x) (2*ψ x-(ψ (x+e)+ψ (x-e))):=by
 let F:Z2->ℝ:=fun x=>jc (φ x) (ψ x-ψ (x-e))
 let G:Z2->ℝ:=fun x=>jc (φ x) (ψ (x+e)-ψ x)
 have hF:=ji F S 0 fun x hx _=>by simp only [F,hφ x hx,jn]
 have hG:=ji G S 0 fun x hx _=>by simp only [G,hφ x hx,jn]
 have hF':=ji (fun x=>F (x+e)) S e fun x _ hx=>by simp only [F,hφ _ hx,jn]
 calc
  _=∑ᶠ x,(F (x+e)-G x):=by
   refine finsum_congr fun x=>?_
   simp only [F,G]
   cs
   ring
  _=∑ᶠ x,(F x-G x):=by
   rw [finsum_sub_distrib hF' hG,finsum_sub_distrib hF hG,qe F e]
  _=_:=by
   refine finsum_congr fun x=>?_
   simp only [F,G]
   cs
   ring
private def jg (ψ:Ĉ)(x:Z2):Prop:=4*ψ x=∑ a,(ψ (x+ez a)+ψ (x-ez a))
lm kg (φ ψ:Ĉ)(S:Finset Z2)(hφ:∀ x,x∉S->φ x=0)
  (h:∀ x,φ x=0∨jg ψ x):∑ a,∑ᶠ x,jc (φ (x+ez a)-φ x) (ψ (x+ez a)-ψ x)=0:=by
 have x1:=fun a=>ji (fun x=>jc (φ x) (2*ψ x-(ψ (x+ez a)+ψ (x-ez a)))) S 0 fun x hx _=>by simp only [hφ x hx,jn]
 simp_rw [fun a=>qn φ ψ S hφ (ez a)]
 rw [s2,←finsum_add_distrib (x1 0) (x1 1)]
 have h0:∀ x,jc (φ x) (2*ψ x-(ψ (x+ez 0)+ψ (x-ez 0)))+jc (φ x) (2*ψ x-(ψ (x+ez 1)+ψ (x-ez 1)))=0:=by
  intro x
  rcases h x with hx|hx
  ·simp only [hx,jn,add_zero]
  ·unfold jg at hx
   rw [s2] at hx
   have h1:=congrArg Complex.re hx
   have h2:=congrArg Complex.im hx
   cs at*
   linear_combination (φ x).re*h1+(φ x).im*h2
 exact finsum_eq_zero_of_forall_eq_zero h0
lm zc (f:ℕ->ℂ)(n:ℕ):§(∑ k∈range n,f k)<=(n:ℝ)*∑ k∈range n,§(f k):=by
 refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
 have h:=sq_sum_le_card_mul_sum_sq (s:=range n) (f:=fun k=>‖f k‖)
 rwa [Finset.card_range] at h
lm ku (w:Ĉ)(S:Finset Z2)(hw:∀ x,x∉S->w x=0)(n:ℕ)(x:Z2)
  (hn:w (x+n • ez 0)=0):§(w x)<=(n:ℝ)*∑ᶠ y,§(w (y+ez 0)-w y):=by
 let F:Z2->ℝ:=fun y=>§(w (y+ez 0)-w y)
 have h1:=zc (fun k=>w (x+(k+1) • ez 0)-w (x+k • ez 0)) n
 rw [Finset.sum_range_sub (fun k=>w (x+k • ez 0)) n,hn] at h1
 rw [zero_nsmul,add_zero,zero_sub,norm_neg] at h1
 refine h1.trans (mL ?_ (Nat.cast_nonneg n))
 let T:Finset Z2:=(range n).image fun k=>x+k • ez 0
 let U:Finset Z2:=S∪S.image fun y=>y-ez 0
 have hU:∀ y,y∉U∪T->F y=0:=by
  intro y hy
  simp only [U,mem_union,not_or] at hy
  have h3:y+ez 0∉S:=fun hv=>
   hy.1.2 (mem_image.mpr ⟨y+ez 0,hv,add_sub_cancel_right y _⟩)
  simp only [F,hw y hy.1.1,hw _ h3,sub_zero]
  simp [jk]
 have x3:∀ k∈range n,∀ l∈range n,x+k • ez 0=x+l • ez 0->k=l:=by
  intro k _ l _ yc
  have h4:=congrFun yc 0
  rw [(ka x k).1,(ka x l).1] at h4
  omega
 calc
  ∑ k∈range n,§(w (x+(k+1) • ez 0)-w (x+k • ez 0))=∑ k∈range n,F (x+k • ez 0):=by
   refine sC fun k _=>?_
   simp only [F,add_nsmul,one_nsmul,add_assoc]
  _=∑ y∈T,F y:=(sum_image (f:=F) x3).symm
  _<=∑ y∈U∪T,F y:=
   sum_le_sum_of_subset_of_nonneg subset_union_right fun y _ _=>sQ _
  _=∑ᶠ y,F y:=(km F _ hU).symm
private def jd (R:ℤ)(p x:Z2):ℤ:=max 0 (R-jf p x)
lm kk (R:ℤ)(p x:Z2)(a:Fin 2):-1<=jd R p (x+ez a)-jd R p x∧jd R p (x+ez a)-jd R p x<=1∧(jd R p x≠0∨jd R p (x+ez a)≠0->jf p x<=R∧jf p (x+ez a)<=R)∧(jd R p x≠0->jf p x<R):=by
 unfold jd
 go x a
lm qy (S:Finset Z2)(e:Z2)(F I v:Z2->ℝ)
  (h:∀ x,x∉S->x+e∉S->F x=0∧I x=0)(hv:∀ x,x∉S->v x=0)
  (hl:∀ x,F x<=I x+(v x+v (x+e))):∑ᶠ x,F x<=∑ᶠ x,I x+2*∑ x∈S,v x:=by
 have f2:=ji I S e fun x h1 h2=>(h x h1 h2).2
 have f3:=ji v S 0 fun x h1 _=>hv x h1
 have f4:=ji (fun x=>v (x+e)) S e fun x _ h2=>hv _ h2
 have f5:=ji (fun x=>v x+v (x+e)) S e fun x h1 h2=>by simp only [hv x h1,hv _ h2,add_zero]
 have k:=finsum_le_finsum (ji F S e fun x h1 h2=>(h x h1 h2).1)
  (ji _ S e fun x h1 h2=>by simp only [(h x h1 h2).2,hv x h1,hv _ h2,add_zero]) hl
 rw [finsum_add_distrib f2 f5,finsum_add_distrib f3 f4,qe v e,km v S hv] at k
 linarith
lm qw (s t:ℝ)(u v:ℂ):§((t:ℂ)*v-(s:ℂ)*u)=jc (((t^2:ℝ):ℂ)*v-((s^2:ℝ):ℂ)*u) (v-u)+(t-s)^2*jc u v:=by
 cs
 ring
lm qi (u v:ℂ):jc u v<=(§u+§v)/2:=by
 simp only [jk,jc]
 nlinarith [sQ (u.re-v.re),sQ (u.im-v.im)]
lm qt (u:Ĉ)(p:Z2)(R:ℕ)(hR:1<=R)(S:Finset Z2)
  (hS:∀ x,jf p x<=R->x∈S)
  (hu:∀ x,jf p x<R->jg u x):§(u p)<=2/(R:ℝ)*∑ x∈S,§(u x):=by
 let N:Z2->ℝ:=fun x=>((jd R p x:ℤ):ℝ)
 let w:Ĉ:=fun x=>(N x:ℂ)*u x
 let φ:Ĉ:=fun x=>((N x^2:ℝ):ℂ)*u x
 let v:Z2->ℝ:=fun x=>if x∈S then §(u x)/2 else 0
 have hz:∀ x,jd R p x=0->w x=0∧φ x=0:=fun x h=>by simp [w,φ,N,h]
 have xl:∀ x,x∉S->w x=0∧φ x=0:=fun x hx=>hz x (by
  by_contra h
  exact hx (hS x ((kk R p x 0).2.2.1 (.inl h)).1))
 have xx:∀ x,0<=v x:=by
  intro x
  simp only [v]
  sf
 have xv:=kg φ u S (fun x hx=>(xl x hx).2) fun x=>(em (jd R p x=0)).elim
  (fun h=>.inl (hz x h).2) fun h=>.inr (hu x ((kk R p x 0).2.2.2 h))
 let W:Fin 2->ℝ:=fun a=>∑ᶠ x,§(w (x+ez a)-w x)
 have xz:∀ a,W a<=(∑ᶠ x,jc (φ (x+ez a)-φ x) (u (x+ez a)-u x))+2*∑ x∈S,v x:=by
  intro a
  refine qy S (ez a) _ _ v (fun x h1 h2=>?_) (fun x hx=>if_neg hx) fun x=>?_
  ·simp [xl x h1,xl _ h2,jn]
  refine (qw (N x) (N (x+ez a)) (u x) (u (x+ez a))).le.trans (add_le_add le_rfl ?_)
  obtain ⟨h8,h9,h,-⟩:=kk R p x a
  by_cases h3:jd R p x=0∧jd R p (x+ez a)=0
  ·simp only [N,h3.1,h3.2,sub_self]
   linarith [xx x,xx (x+ez a)]
  ·have h5:=h (by omega)
   have h6:v x=§(u x)/2:=if_pos (hS x h5.1)
   have h7:v (x+ez a)=§(u (x+ez a))/2:=if_pos (hS _ h5.2)
   rw [h6,h7,←add_div]
   have h8:(-1:ℝ)<=N (x+ez a)-N x:=by simp only [N];exact_mod_cast h8
   have h9:N (x+ez a)-N x<=(1:ℝ):=by simp only [N];exact_mod_cast h9
   refine (mL (qi _ _) (sQ _)).trans
    ((mR (by nlinarith) (by ps)).trans (one_mul _).le)
 have yp:0<=W 1:=finsum_nonneg fun x=>sQ _
 have hW:W 0<=2*∑ x∈S,§(u x):=by
  have h0:=xz 0
  have h1:=xz 1
  have h2:∑ x∈S,v x=(∑ x∈S,§(u x))/2:=by
   rw [Finset.sum_div]
   exact sC fun x hx=>if_pos hx
  rw [s2] at xv
  linarith
 have x4:w (p+R • ez 0)=0:=by
  refine (hz _ ?_).1
  have:=ka p R
  unfold jd jf
  omega
 have hl:=ku w S (fun x hx=>(xl x hx).1) R p x4
 have x8:§(w p)=(R:ℝ)^2*§(u p):=by
  have h1:N p=R:=by
   have h2:jd R p p=R:=by
    unfold jd jf
    omega
   simp only [N,h2,Int.cast_natCast]
  simp only [w,h1,jk,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring
 have xd:(0:ℝ)<R:=by exact_mod_cast (show 0<R by omega)
 have h5:=hl.trans (mL hW xd.le)
 rw [x8] at h5
 rw [div_mul_eq_mul_div,le_div_iff₀ xd]
 refine le_of_mul_le_mul_left ?_ xd
 linarith
lm jp (u:Ĉ):0<=boxE b u∧0<=boxE' b u:=by
 unfold boxE boxE'
 constructor<;>exact sN fun a _=>sN fun x _=>by sf
lm qa (a:Fin 2)(f:Z2->ℝ)(h:∀ x,x∉box b∨x+ez a∉box b->f x=0):∑ᶠ x,f x=∑ x∈box b,if x+ez a∈box b then f x else 0:=by
 rw [km f (box b) fun x hx=>h x (.inl hx)]
 refine sC fun x _=>?_
 split_ifs with h'
 ·rfl
 ·exact h x (.inr h')
lm kp (M u:Ĉ)(hM:∀ x,ja b x->jg M x)
  (hu:∀ x,¬ja b x->u x=0):boxE b (fun x=>M x+u x)=boxE b M+boxE b u:=by
 have h:=kg u M (box b) (fun x hx=>hu x (kd b x hx))
  (fun x=>(em (ja b x)).elim (fun hx=>.inr (hM x hx)) fun hx=>.inl (hu x hx))
 simp_rw [fun a=>qa b a (fun x=>jc (u (x+ez a)-u x) (M (x+ez a)-M x)) fun x hx=>by
  simp only [ke b u hu x a hx,sub_zero,jn]] at h
 rw [←add_zero (_+_),←mul_zero 2,←h]
 unfold boxE
 simp only [mul_sum,←sum_add_distrib]
 refine sC fun a _=>sC fun x _=>?_
 split_ifs
 ·exact ql _ _ _ _
 ·ring
lm ks (u:Ĉ)(hu:∀ x,¬ja b x->u x=0):∑ x∈box b,§(u x)<=((box b).card:ℝ)*((2*b:ℕ):ℝ)*boxE b u:=by
 have h1:∑ᶠ y,§(u (y+ez 0)-u y)<=boxE b u:=by
  rw [qa b 0 (fun y=>§(u (y+ez 0)-u y)) fun x hx=>by simp [ke b u hu x 0 hx]]
  unfold boxE
  rw [s2]
  refine le_add_of_nonneg_right (sN fun x _=>?_)
  sf
 rw [mul_assoc,←nsmul_eq_mul]
 refine Finset.sum_le_card_nsmul _ _ _ fun x hx=>(ku u (box b) (fun y hy=>hu y (kd b y hy))
  (2*b) x (hu _ ?_)).trans (mL h1 (Nat.cast_nonneg _))
 have:=ka x (2*b)
 rw [jy] at hx
 unfold ja
 omega
lm kv (u:Ĉ)(hu:∀ x,¬ja b x->u x=0)
  (hh:∀ x,ja b x->jg u x)(x:Z2):u x=0:=by
 have h:=kp b u (fun x=>-u x) hh fun x hx=>by rw [hu x hx,neg_zero]
 have h1:boxE b (fun x=>u x+-u x)=0:=by simp [boxE]
 have h2:boxE b u=0:=by linarith [(jp b u).1,(jp b fun x=>-u x).1]
 have h3:=ks b u hu
 rw [h2,mul_zero] at h3
 by_cases hx:x∈box b
 ·exact qu _ ((Finset.single_le_sum (f:=fun x=>§(u x)) (fun y _=>sQ _) hx).trans h3)
 ·exact hu x (kd b x hx)
private def jr:Ŵ b →ₗ[ℂ] (Ĉ) where
 toFun w x:=if h:x∈box b then w ⟨x,h⟩ else 0
 map_add' u v:=by funext x;by_cases h:x∈box b<;>simp [h]
 map_smul' c u:=by funext x;by_cases h:x∈box b<;>simp [h]
private def jt:(Ĉ) →ₗ[ℂ] (Ĉ) where
 toFun u x:=4*u x - ∑ a,(u (x+ez a)+u (x-ez a))
 map_add' u v:=by
  funext x
  simp only [Pi.add_apply,s2]
  ring
 map_smul' c u:=by
  funext x
  simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,s2]
  ring
private def jq:Ŵ b →ₗ[ℂ] Ŵ b where
 toFun w i:=if ja b i.1 then jt (jr b w) i.1 else w i
 map_add' u v:=by funext i;by_cases h:ja b i.1<;>simp [h]
 map_smul' c u:=by funext i;by_cases h:ja b i.1<;>simp [h]
private def jj:(Ĉ) →ₗ[ℂ] Ŵ b where
 toFun β i:=if ja b i.1 then -(jt β i.1) else 0
 map_add' u v:=by funext i;by_cases h:ja b i.1<;>simp [h,add_comm]
 map_smul' c u:=by funext i;by_cases h:ja b i.1<;>simp [h]
lm ko (w:{x:Z2//x∈box b}->ℂ)(x:Z2)(h:x∈box b):jr b w x=w ⟨x,h⟩:=dif_pos h
lm qc (w:{x:Z2//x∈box b}->ℂ)(x:Z2)(h:x∉box b):jr b w x=0:=dif_neg h
lm jv (w:{x:Z2//x∈box b}->ℂ)(i:{x:Z2//x∈box b})
  (h:ja b i.1):jq b w i=jt (jr b w) i.1:=if_pos h
lm qb (w:{x:Z2//x∈box b}->ℂ)(i:{x:Z2//x∈box b})
  (h:¬ja b i.1):jq b w i=w i:=if_neg h
lm kz:Injective (jq b):=by
 intro w w' h
 have h0:jq b (w-w')=0:=by rw [map_sub,h,sub_self]
 have h1:∀ x,jr b (w-w') x=0:=by
  apply kv b
  ·intro x hx
   by_cases hb:x∈box b
   ·rw [ko b _ x hb,←qb b (w-w') ⟨x,hb⟩ hx,h0]
    rfl
   ·exact qc b _ x hb
  ·intro x hx
   have h2:=jv b (w-w') ⟨x,kb b x hx⟩ hx
   rw [h0] at h2
   exact sub_eq_zero.mp h2.symm
 funext i
 have h2:=h1 i.1
 rw [ko b _ i.1 i.2] at h2
 exact sub_eq_zero.mp h2
/-- The discrete harmonic extension: a linear map that does not change `β` on the surface of the cube and outside, and whose values are
the means of the values at the four neighbours inside. -/
theorem harmonic_extension (b : ℕ) (hb : 1 ≤ b) : ∃ M : (Z2 → ℂ) →ₗ[ℂ] (Z2 → ℂ),
    (∀ β x, (∃ j, (b : ℤ) ≤ |x j|) → M β x = β x) ∧
      (∀ β x, (∀ j, |x j| < (b : ℤ)) → 4 * M β x = ∑ a, (M β (x + ez a) + M β (x - ez a))) ∧
      ∀ β γ, (∀ x, x ≠ 0 → β x = γ x) → M β = M γ := by
 have x6:Bijective (jq b):=
  ⟨kz b,LinearMap.injective_iff_surjective.mp (kz b)⟩
 let T:=LinearEquiv.ofBijective (jq b) x6
 let M:(Ĉ) →ₗ[ℂ] (Ĉ):=
  LinearMap.id+(jr b).comp ((T.symm:_ →ₗ[ℂ] _).comp (jj b))
 have hM:∀ β,M β=β+jr b (T.symm (jj b β)):=fun β=>rfl
 have hT:∀ β,jq b (T.symm (jj b β))=jj b β:=fun β=>T.apply_symm_apply (jj b β)
 have h1:∀ β x,¬ja b x->M β x=β x:=by
  intro β x hx
  rw [hM,Pi.add_apply]
  by_cases hb:x∈box b
  ·rw [ko b _ x hb,←qb b (T.symm (jj b β)) ⟨x,hb⟩ hx,hT]
   have h5:jj b β ⟨x,hb⟩=0:=if_neg hx
   rw [h5,add_zero]
  ·rw [qc b _ x hb,add_zero]
 have h2:∀ β x,ja b x->jg (M β) x:=by
  intro β x hx
  have h3:=jv b (T.symm (jj b β)) ⟨x,kb b x hx⟩ hx
  rw [hT] at h3
  have h4:jj b β ⟨x,kb b x hx⟩=-(jt β x):=if_pos hx
  rw [h4] at h3
  have h5:jt (M β) x=0:=by
   rw [hM,map_add,Pi.add_apply,←h3,add_neg_cancel]
  exact sub_eq_zero.mp h5
 refine ⟨M,fun β x hx=>h1 β x ((kq b x).1 hx),fun β x hx=>h2 β x ((jl b x).1 hx),?_⟩
 intro β γ h
 have h3:∀ x,M (β-γ) x=0:=by
  apply kv b _ _ (h2 (β-γ))
  intro x hx
  rw [h1 _ x hx,Pi.sub_apply,h x,sub_self]
  rintro rfl
  exact hx (kw b hb)
 have h4:M β-M γ=0:=by
  rw [←map_sub]
  exact funext h3
 exact sub_eq_zero.mp h4
private def jb (u:Ĉ):ℝ:=∑ a,(§(u (ez a)-u 0)+§(u 0-u (-ez a)))
lm qf (u:Ĉ):0<=jb u:=by
 unfold jb
 exact sN fun a _=>add_nonneg (sQ _) (sQ _)
lm kn (hb:1<=b)(u:Ĉ):boxE b u=boxE' b u+jb u:=by
 have h0:=kt b
 unfold boxE boxE' jb
 rw [←sum_add_distrib]
 refine sC fun a _=>?_
 obtain ⟨hp,hm⟩:=qo b hb a
 have hn:=jx a
 trans ∑ x∈box b,((if x+ez a∈box b∧x≠0∧x+ez a≠0 then §(u (x+ez a)-u x) else 0)+(if x=0 then §(u (ez a)-u 0) else 0)+(if x=-ez a then §(u 0-u (-ez a)) else 0))
 ·refine sC fun x _=>?_
  by_cases xb:x=0
  ·subst x
   simp [h0,hp,jw a,hn.symm]
  ·by_cases xy:x=-ez a
   ·subst x
    simp [h0,hn]
   ·have hs:x+ez a≠0:=fun h=>xy (eq_neg_of_add_eq_zero_left h)
    simp [xb,xy,hs]
 ·rw [sum_add_distrib,sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq',if_pos h0,if_pos hm,add_assoc]
lm qg (u v:Ĉ)(h:∀ x,x≠0->u x=v x):boxE' b u=boxE' b v:=by
 unfold boxE'
 refine sC fun a _=>sC fun x _=>?_
 split_ifs with hc
 ·rw [h x hc.2.1,h (x+ez a) hc.2.2]
 ·rfl
lm ky (F:Fin 2->Z2->ℝ)(s:Finset Z2)(h:∀ c z,0<=F c z)(a:Fin 2)(x:Z2)
  (hx:x∈s):F a x<=∑ c,∑ z∈s,F c z:=
 (Finset.single_le_sum (f:=F a) (fun z _=>h a z) hx).trans
  (Finset.single_le_sum (f:=fun c=>∑ z∈s,F c z) (fun c _=>sN fun z _=>h c z)
   (mem_univ a))
lm js (g:Ĉ)(a:Fin 2)(x y:Z2)(hy:x+ez a=y)
  (h1:x∈box b)(h2:y∈box b)(h3:x≠0)(h4:y≠0):§(g y-g x)<=boxE' b g:=by
 subst hy
 refine le_trans (le_of_eq (if_pos ⟨h2,h3,h4⟩).symm) (ky (fun c z=>
  if z+ez c∈box b∧z≠0∧z+ez c≠0 then §(g (z+ez c)-g z) else 0) (box b)
  (fun c z=>?_) a x h1)
 sf
lm kx (a b c d m:ℝ)(h:4*m=a+b+c+d):(a-m)^2+(b-m)^2+(c-m)^2+(d-m)^2<=(a-c)^2+(a-d)^2+(b-c)^2+(b-d)^2:=by
 obtain rfl:m=(a+b+c+d)/4:=by linarith
 nlinarith [sQ (a+b-2*c),sQ (a+b-2*d),sQ (c+d-2*a),sQ (c+d-2*b)]
lm qj (a b c d m:ℂ)(h:4*m=a+b+c+d):§(a-m)+§(b-m)+§(c-m)+§(d-m)<=§(a-c)+§(a-d)+§(b-c)+§(b-d):=by
 have h1:=congrArg Complex.re h
 have h2:=congrArg Complex.im h
 cs at*
 linarith [kx _ _ _ _ m.re (by linarith:_=a.re+b.re+c.re+d.re),kx _ _ _ _ m.im (by linarith:_=a.im+b.im+c.im+d.im)]
lm qx (u v w:ℂ)(G:ℝ)(h1:§(u-w)<=G)(h2:§(w-v)<=G):§(u-v)<=4*G:=by
 have h:=ju (u-w) (w-v)
 rw [sub_add_sub_cancel] at h
 linarith
lm jo (u v:ℂ):§(u-v)=§(v-u):=by
 cs
 ring
lm qz (hb:1<=b)(g:Ĉ)
  (h0:g 0=(g (ez 0)+g (-ez 0)+g (ez 1)+g (-ez 1))/4):jb g<=16*boxE' b g:=by
 have K:∀ a c p q,a≠c->(p=ez a∨p=-ez a)->(q=ez c∨q=-ez c)->§(g (p+q)-g p)<=boxE' b g:=by
  intro a c p q h hp hq
  have m:(p+q∈box b∧p+q≠0)∧p∈box b∧p≠0:=by
   have e0:(p+q) 0=p 0+q 0:=rfl
   have e1:(p+q) 1=p 1+q 1:=rfl
   have:=jz 0
   refine ⟨⟨(jy _ _).2 ?_,jm _ ?_⟩,(jy _ _).2 ?_,jm _ ?_⟩<;>
   ·clear h0
    rcases hp with rfl|rfl<;>rcases hq with rfl|rfl<;>obtain rfl|rfl:=je a<;>
     obtain rfl|rfl:=je c<;>first|exact absurd rfl h|omega
  rcases hq with rfl|rfl
  ·exact js b g c p _ rfl m.2.1 m.1.1 m.2.2 m.1.2
  ·rw [jo]
   exact js b g c _ p (neg_add_cancel_right p _) m.1.1 m.2.1 m.1.2 m.2.2
 have T:∀ p q,(p=ez 0∨p=-ez 0)->(q=ez 1∨q=-ez 1)->§(g p-g q)<=4*boxE' b g:=
  fun p q hp hq=>qx _ _ (g (p+q)) _
   (by rw [jo];exact K 0 1 p q (by decide) hp hq)
   (by rw [add_comm];exact K 1 0 q p (by decide) hq hp)
 have h5:=qj (g (ez 0)) (g (-ez 0)) (g (ez 1)) (g (-ez 1)) (g 0) (by rw [h0];ring)
 unfold jb
 rw [s2,jo (g 0),jo (g 0)]
 linarith [T _ _ (.inl rfl) (.inl rfl),T _ _ (.inl rfl) (.inr rfl),T _ _ (.inr rfl) (.inl rfl),T _ _ (.inr rfl) (.inr rfl)]
lm qk (hb:2<=b)(M:Ĉ)(hM:∀ x,ja b x->jg M x):jb M<=8/(b:ℝ)*boxE b M:=by
 have xp:(2:ℝ)<=b:=by exact_mod_cast hb
 have hR:(((b-1:ℕ):ℕ):ℤ)=(b:ℤ)-1:=by omega
 have yi:(((b-1:ℕ):ℕ):ℝ)=(b:ℝ)-1:=by
  rw [Nat.cast_sub (by omega),Nat.cast_one]
 let S:Fin 2->Finset Z2:=fun a=>(box b).filter fun x=>x+ez a∈box b
 let E:Fin 2->ℝ:=fun a=>∑ x∈box b,if x+ez a∈box b then §(M (x+ez a)-M x) else 0
 have xk:∀ a,0<=E a:=fun a=>sN fun x _=>by sf
 have xt:∀ a x,ja b x->ja b (x+ez a)->jg (fun y=>M (y+ez a)-M y) x:=by
  intro a x h1 h2
  have h3:=hM x h1
  have h4:=hM _ h2
  unfold jg at h3 h4 ⊢
  rw [s2] at h3 h4 ⊢
  beta_reduce
  rw [add_right_comm x (ez 0) (ez a),add_right_comm x (ez 1) (ez a),sub_add_eq_add_sub x (ez 0) (ez a),sub_add_eq_add_sub x (ez 1) (ez a)]
  linear_combination h4-h3
 have xf:∀ a p,(p=0∨p=-ez a)->§(M (p+ez a)-M p)<=4/(b:ℝ)*E a:=by
  intro a p hp
  have h:=qt (fun y=>M (y+ez a)-M y) p (b-1) (by omega) (S a) ?_ ?_
  ·have h1:∑ x∈S a,§(M (x+ez a)-M x)=E a:=sum_filter _ _
   rw [h1,yi] at h
   refine h.trans (mR ?_ (xk a))
   rw [div_le_div_iff₀ (by linarith) (by linarith)]
   linarith
  ·intro x hx
   rw [hR] at hx
   simp only [S,mem_filter]
   clear*- hx hp
   rcases hp with rfl|rfl<;>go x a
  ·intro x hx
   rw [hR] at hx
   refine xt a x ?_ ?_<;>clear*- hx hp<;>rcases hp with rfl|rfl<;>go x a
 calc
  jb M<=∑ a,(4/(b:ℝ)*E a+4/(b:ℝ)*E a):=by
   refine sum_le_sum fun a _=>add_le_add ?_ ?_
   ·have h:=xf a 0 (.inl rfl)
    rwa [zero_add] at h
   ·have h:=xf a (-ez a) (.inr rfl)
    rwa [neg_add_cancel] at h
  _=8/(b:ℝ)*∑ a,E a:=by
   rw [mul_sum]
   refine sC fun a _=>?_
   ring
lm za (M g:Ĉ)(η:ℝ)(hη:0<η):jb (fun x=>M x+g x)<=(1+η)*jb g+(1+1/η)*jb M:=by
 unfold jb
 rw [mul_sum,mul_sum,←sum_add_distrib]
 refine sum_le_sum fun a _=>?_
 have h1:=kf (g (ez a)-g 0) (M (ez a)-M 0) η hη
 have h2:=kf (g 0-g (-ez a)) (M 0-M (-ez a)) η hη
 have e1:M (ez a)+g (ez a)-(M 0+g 0)=g (ez a)-g 0+(M (ez a)-M 0):=by ring
 have e2:M 0+g 0-(M (-ez a)+g (-ez a))=g 0-g (-ez a)+(M 0-M (-ez a)):=by ring
 rw [e1,e2]
 linarith
lm zb (u:Ĉ)(hu:∀ x,¬ja b x->u x=0):(∑' x,∑ a,if x≠0∧x+ez a≠0 then §(u (x+ez a)-u x) else 0)=boxE' b u:=by
 refine (tsum_eq_sum (s:=box b) fun x hx=>?_).trans ?_
 ·exact sum_eq_zero fun a _=>by simp [ke b u hu x a (.inl hx)]
 rw [sum_comm]
 unfold boxE'
 refine sC fun a _=>sC fun x _=>?_
 by_cases hs:x+ez a∈box b
 ·simp only [hs,true_and]
 ·simp [ke b u hu x a (.inr hs)]
lm kl (u:Ĉ)(hu:∀ x,¬ja b x->u x=0):kap0*∑ a,§(u (ez a)-u (-ez a))<=boxE' b u:=by
 rw [←zb b u hu]
 apply lemma_4_1
 refine (box b).finite_toSet.subset ?_
 intro x hx
 by_contra hn
 exact hx (hu x (kd b x hn))
lm qm (β M g:Ĉ)(hg:∀ x,¬ja b x->g x=0)
  (xa:∀ x,x≠0->g x=β x-M x)(ε:ℝ)(hε:0<ε):kap0*∑ a,§(β (ez a)-β (-ez a))<=(1+ε)*boxE' b g+(1+1/ε)*(2*jb M):=by
 have ya:(0:ℝ)<=kap0:=by norm_num [kap0]
 have yf:kap0<=1:=by norm_num [kap0]
 have hs:∑ a,§(β (ez a)-β (-ez a))<=(1+ε)*∑ a,§(g (ez a)-g (-ez a))+(1+1/ε)*(2*jb M):=by
  unfold jb
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun a _=>?_
  rw [show β (ez a)-β (-ez a)=g (ez a)-g (-ez a)+((M (ez a)-M 0)+(M 0-M (-ez a))) by
   rw [xa _ (jw a),xa _ (jx a)];ring]
  exact (kf _ _ ε hε).trans (add_le_add le_rfl (mL
   ((ju _ _).trans (mul_add _ _ _).ge) (by ps)))
 linarith [mR yf (mul_nonneg (by ps:(0:ℝ)<=1+1/ε) (by linarith [qf M]:0<=2*jb M)),mL hs ya,mL (kl b g hg) (by ps:(0:ℝ)<=1+ε)]
lm qd (M:Ĉ)(a:Fin 2)(x:Z2)(h1:x∈box b)
  (h2:x+ez a∈box b):§(M (x+ez a)-M x)<=boxE b M:=by
 refine le_trans (le_of_eq (if_pos h2).symm) (ky (fun c z=>
  if z+ez c∈box b then §(M (z+ez c)-M z) else 0) (box b) (fun c z=>?_) a x h1)
 sf
lm qp (M:Ĉ)(n:ℕ):∀ x,x∈box b->jf 0 x<=(n:ℤ)->§(M x-M 0)<=4^n*boxE b M:=by
 have hE:=(jp b M).1
 have xb:∀ n:ℕ,∀ x:Z2,x 0=0∧x 1=0->§(M x-M 0)<=4^n*boxE b M:=by
  intro n x h
  rw [show x=0 from funext ((kj fun a=>x a=(0:Z2) a).2 h)]
  simpa using by ps
 induction n with
 |zero=>exact fun x _ hn=>xb 0 x (by clear*- hn;go 0 0)
 |succ n ih=>
   intro x hx hn
   have key:∀ a y,(x=y+ez a∨y=x+ez a)->y∈box b∧jf 0 y<=(n:ℤ)->§(M x-M 0)<=4^(n+1)*boxE b M:=by
    intro a y h hy
    have h1:=ih y hy.1 hy.2
    have ys:§(M x-M y)<=boxE b M:=by
     rcases h with rfl|rfl
     ·exact qd b M a y hy.1 hx
     ·rw [jo]
      exact qd b M a x hx hy.1
    have h2:=ju (M x-M y) (M y-M 0)
    rw [sub_add_sub_cancel] at h2
    have h4:=mR (one_le_pow₀ (by norm_num):(1:ℝ)<=4^n) hE
    rw [pow_succ (4:ℝ) n]
    linarith
   rcases (by omega:0<x 0∨x 0<0∨0<x 1∨x 1<0∨(x 0=0∧x 1=0)) with h|h|h|h|h
   ·exact key 0 (x-ez 0) (.inl (sub_add_cancel _ _).symm) (by go x 0)
   ·exact key 0 (x+ez 0) (.inr rfl) (by go x 0)
   ·exact key 1 (x-ez 1) (.inl (sub_add_cancel _ _).symm) (by go x 0)
   ·exact key 1 (x+ez 1) (.inr rfl) (by go x 0)
   ·exact xb _ x h
lm qs:4*(b:ℝ)^2<=((box b).card:ℝ):=by
 have h:(box b).card=(2*b+1)*(2*b+1):=by
  rw [box,Pi.card_Icc]
  have h1:(Finset.Icc (-(b:ℤ)) (b:ℤ)).card=2*b+1:=by
   rw [Int.card_Icc]
   omega
  simp only [h1,prod_const,Finset.card_univ,Fintype.card_fin]
  ring
 rw [h]
 push_cast
 nlinarith [(Nat.cast_nonneg b:(0:ℝ)<=b)]
lm qv (hb:1<=b)(M:Ĉ):§(M 0)<=2*4^(2*b)*boxE b M+1/(2*(b:ℝ)^2)*∑ x∈box b,§(M x):=by
 have xp:(1:ℝ)<=b:=by exact_mod_cast hb
 have hE:=(jp b M).1
 set K:ℝ:=2*4^(2*b)*boxE b M with hK
 set V:ℝ:=∑ x∈box b,§(M x)
 have yu:0<=V:=sN fun x _=>sQ _
 have h1:((box b).card:ℝ)*§(M 0)<=((box b).card:ℝ)*K+2*V:=by
  calc
   _=∑ _x∈box b,§(M 0):=by rw [sum_const,nsmul_eq_mul]
   _<=∑ x∈box b,(K+2*§(M x)):=by
    refine sum_le_sum fun x hx=>?_
    have h3:=qp b M (2*b) x hx (by clear*- hx;go x 0)
    have h4:=ju (M 0-M x) (M x)
    rw [sub_add_cancel,jo] at h4
    rw [hK]
    linarith
   _=_:=by rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
 have hc:=qs b
 rw [one_div_mul_eq_div,←sub_le_iff_le_add',le_div_iff₀ (by ps)]
 rcases le_total (§(M 0)) K with h|h
 ·nlinarith [mul_nonneg (sub_nonneg.2 h) (sQ (b:ℝ))]
 ·nlinarith [mL hc (sub_nonneg.2 h)]
private def kc:ℝ:=68*(((box b).card:ℝ)*((2*b:ℕ):ℝ))+8*4^(2*b)
lm qr (U V Γ m0 mS E B P K q:ℝ)(xo:0<=U)(hK:0<=K)
  (hq:q<=1)(xj:E<=2*B)(xg:Γ<=P*(34*B))
  (hU:U<=Γ+m0)(xs:m0<=2*K*E+mS)(h1:mS<=q/4*(2*U+2*V)):U<=q*V+(68*P+8*K)*B:=by
 have h2:q*U<=1*U:=mR hq xo
 have h4:K*E<=K*(2*B):=mL xj hK
 linarith
lm ki (δ:ℝ)(hδ:0<δ)(hδ1:δ<1/8)(b:ℕ)(hb:2<=b)
  (xc:33280/δ^2<=(b:ℝ))(β M g:Ĉ)(hβ:β 0=0)
  (xa:∀ x,x≠0->g x=β x-M x)
  (xg:∑ x∈box b,§(g x)<=((box b).card:ℝ)*((2*b:ℕ):ℝ)*(34*boxE' b β))
  (xj:boxE b M<=2*boxE' b β):∑ x∈box b,§(M x-β x)<=δ/b*∑ x∈box b,§(β x)+kc b*boxE' b β:=by
 have xp:(2:ℝ)<=b:=by exact_mod_cast hb
 have xe:(0:ℝ)<b:=by linarith
 have xs:=qv b (by omega) M
 have xo:0<=∑ x∈box b,§(M x-β x):=sN fun x _=>sQ _
 have hU:(∑ x∈box b,§(M x-β x))<=(∑ x∈box b,§(g x))+§(M 0):=by
  calc
   (∑ x∈box b,§(M x-β x))<=∑ x∈box b,(§(g x)+if x=0 then §(M 0) else 0):=by
    refine sum_le_sum fun x _=>?_
    by_cases hx:x=0
    ·subst hx
     rw [hβ,sub_zero,if_pos rfl]
     linarith [sQ ‖g 0‖]
    ·rw [if_neg hx,add_zero,xa x hx,jo]
   _=_:=by rw [sum_add_distrib,Finset.sum_ite_eq',if_pos (kt b)]
 have xu:∑ x∈box b,§(M x)<=2*(∑ x∈box b,§(M x-β x))+2*(∑ x∈box b,§(β x)):=by
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun x _=>?_
  have h:=ju (M x-β x) (β x)
  rwa [sub_add_cancel] at h
 have x5:1/(2*(b:ℝ)^2)<=δ/b/4:=by
  have h1:2<=δ*(b:ℝ):=by
   rw [div_le_iff₀ (by ps)] at xc
   have h2:δ^2*b<=δ*b*1:=by nlinarith [mul_pos hδ xe]
   nlinarith
  rw [div_div,div_le_div_iff₀ (by ps) (by ps)]
  nlinarith
 have x9:δ/b<=1:=by
  rw [div_le_one xe]
  linarith
 have h1:1/(2*(b:ℝ)^2)*∑ x∈box b,§(M x)<=δ/b/4*(2*(∑ x∈box b,§(M x-β x))+2*(∑ x∈box b,§(β x))):=
  mul_le_mul x5 xu (sN fun x _=>sQ _) (by ps)
 exact qr _ _ _ _ _ _ _ _ _ _ xo (by ps) x9 xj xg hU xs h1
lm qq (δ:ℝ)(hδ:0<δ)(hδ1:δ<1/8)(b:ℕ)(hb:2<=b)
  (xc:33280/δ^2<=(b:ℝ))(β M:Ĉ)(hβ:β 0=0)
  (ye:∀ x,¬ja b x->M x=β x)(hM:∀ x,ja b x->jg M x):(1-δ)*boxE b M+(1-δ)*kap0*∑ a,§(β (ez a)-β (-ez a))<=boxE' b β∧∑ x∈box b,§(M x-β x)<=δ/b*∑ x∈box b,§(β x)+kc b*boxE' b β:=by
 have xp:(2:ℝ)<=b:=by exact_mod_cast hb
 have xe:(0:ℝ)<b:=by linarith
 let c:ℂ:=((β (ez 0)-M (ez 0))+(β (-ez 0)-M (-ez 0))+(β (ez 1)-M (ez 1))+(β (-ez 1)-M (-ez 1)))/4
 let g:Ĉ:=fun x=>if x=0 then c else β x-M x
 have xa:∀ x,x≠0->g x=β x-M x:=fun x hx=>if_neg hx
 have yn:g 0=(g (ez 0)+g (-ez 0)+g (ez 1)+g (-ez 1))/4:=by
  rw [xa _ (jw 0),xa _ (jw 1),xa _ (jx 0),xa _ (jx 1)]
  exact if_pos rfl
 have xq:∀ x,¬ja b x->g x=0:=by
  intro x hx
  have xb:x≠0:=by
   rintro rfl
   exact hx (kw b (by omega))
  rw [xa x xb,ye x hx,sub_self]
 have xw:=kp b M g hM xq
 rw [kn b (by omega) (fun x=>M x+g x),kn b (by omega) g,qg b (fun x=>M x+g x) β (fun x hx=>by rw [xa x hx];ring)] at xw
 have yo:=qz b (by omega) g yn
 have xr:=qk b hb M hM
 have x2:=qf M
 have xk:=(jp b M).1
 have yj:=(jp b g).2
 have yt:=(jp b β).2
 have xi:=ks b g xq
 rw [kn b (by omega) g] at xi
 set E:ℝ:=boxE b M
 set G:ℝ:=boxE' b g
 set B:ℝ:=boxE' b β
 set D:ℝ:=kap0*∑ a,§(β (ez a)-β (-ez a)) with hD
 have hε:0<δ/8:=by ps
 have hη:0<δ/128:=by ps
 have x7:=za M g (δ/128) hη
 have xn:D<=(1+δ/8)*G+(1+1/(δ/8))*(2*jb M):=
  qm b β M g xq xa (δ/8) hε
 have xm:130/δ*jb M<=δ/16*E*(1/2):=by
  have h1:130/δ*(8/(b:ℝ))<=δ/32:=by
   rw [div_le_iff₀ (by ps)] at xc
   rw [div_mul_div_comm,div_le_div_iff₀ (by ps) (by norm_num)]
   nlinarith
  calc
   _<=130/δ*(8/(b:ℝ)*E):=mL xr (by ps)
   _=130/δ*(8/(b:ℝ))*E:=by ring
   _<=δ/32*E:=mR h1 xk
   _=_:=by ring
 have k:∀ c d:ℝ,0<=d->c+d<=130->(d+c/δ)*jb M<=δ/16*E*(1/2):=by
  intro c d hd h
  refine le_trans (mR ?_ x2) xm
  rw [le_div_iff₀ hδ,add_mul,div_mul_cancel₀ _ hδ.ne']
  nlinarith
 have yr:=k 128 1 (by norm_num) (by norm_num)
 have yq:=k 16 2 (by norm_num) (by norm_num)
 rw [one_div_div] at x7 xn
 have e:(1+8/δ)*(2*jb M)=(2+16/δ)*jb M:=by ring
 rw [e] at xn
 have yv:δ/128*jb g<=δ/8*G:=by
  have h:=mL yo hη.le
  linarith
 have ym:0<=δ*E:=mul_nonneg hδ.le xk
 have yk:0<=δ*G:=mul_nonneg hδ.le yj
 have yl:(1-δ/32)*E+(1-δ/8)*G<=B:=by
  linarith
 have yb:D<=(1+δ/8)*G+δ/32*E:=by linarith
 have xj:E<=2*B:=by nlinarith
 have yw:G<=2*B:=by nlinarith
 constructor
 ·have h1:(1-δ)*D<=(1-δ)*((1+δ/8)*G+δ/32*E):=
   mL yb (by linarith)
  rw [mul_assoc (1-δ) kap0,←hD]
  nlinarith [mul_nonneg hδ.le ym,mul_nonneg hδ.le yk]
 ·exact ki δ hδ hδ1 b hb xc β M g hβ xa (xi.trans (mL (by linarith) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))) xj
/-- **Lemma 4.2** for one cube, with a linear map `M`. `M β` agrees with `β` on the surface of the cube and outside. -/
theorem cube_lemma (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1 / 8) : ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∃ Cb : ℝ, 0 < Cb ∧
    ∃ M : (Z2 → ℂ) →ₗ[ℂ] (Z2 → ℂ), (∀ β x, (∃ j, (b : ℤ) ≤ |x j|) → M β x = β x) ∧ ∀ β : Z2 → ℂ, β 0 = 0 →
      (1 - δ) * boxE b (M β) + (1 - δ) * kap0 * ∑ a, ‖β (ez a) - β (-ez a)‖ ^ 2 ≤ boxE' b β ∧
      ∑ x ∈ box b, ‖M β x - β x‖ ^ 2 ≤ δ / b * ∑ x ∈ box b, ‖β x‖ ^ 2 + Cb * boxE' b β := by
 obtain ⟨n,hn⟩:=exists_nat_ge (33280/δ^2)
 refine ⟨n+2,fun b hb=>?_⟩
 have xc:33280/δ^2<=(b:ℝ):=hn.trans (by exact_mod_cast (show n<=b by omega))
 obtain ⟨M,x0,yd,-⟩:=harmonic_extension b (by omega)
 refine ⟨kc b,by unfold kc;ps,M,x0,?_⟩
 intro β hβ
 exact qq δ hδ hδ1 b (by omega) xc β (M β) hβ
  (fun x hx=>x0 β x ((kq b x).2 hx)) (fun x hx=>yd β x ((jl b x).2 hx))
end HubbardPlane
