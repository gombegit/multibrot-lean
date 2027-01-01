/-
Kernel-checkable generic variable-time shrinking stub core.
This module has only Mathlib dependencies; the source Conc adapter
uses these actual formulas. It does not assume a geometric class
or a complex dynamical theorem.
-/
module
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
@[expose] public section
noncomputable section
open Set Topology Function unitInterval
namespace GeneralMultibrot.ActualPrimitiveShrinkingStubsCore
set_option maxHeartbeats 3700000
structure Piece {S:Type*}[TopologicalSpace S] where
  a:C(I,S)
  l:I
  r:I
  lpos:0<(l:ℝ)
  rlt:(r:ℝ)<1
  lr:l<r
def low {S:Type*}[TopologicalSpace S](p:Piece (S:=S))(s:I):I:=
  ⟨(1-(s:ℝ))*(p.l:ℝ),mul_nonneg (sub_nonneg.2 s.property.2) p.l.property.1,by
    nlinarith [mul_le_of_le_one_right (sub_nonneg.2 s.property.2) p.l.property.2,s.property.1]⟩
def high {S:Type*}[TopologicalSpace S](p:Piece (S:=S))(s:I):I:=
  ⟨(1-(s:ℝ))*(p.r:ℝ)+(s:ℝ),add_nonneg
    (mul_nonneg (sub_nonneg.2 s.property.2) p.r.property.1) s.property.1,by
    nlinarith [mul_le_of_le_one_right (sub_nonneg.2 s.property.2) p.r.property.2]⟩
lemma high_ge {S:Type*}[TopologicalSpace S](p:Piece (S:=S))(s:I):p.r≤high p s:=by
  change (p.r:ℝ)≤(1-(s:ℝ))*(p.r:ℝ)+(s:ℝ)
  nlinarith [mul_nonneg s.property.1 (sub_nonneg.2 p.r.property.2)]
def Proper {S:Type*}[TopologicalSpace S](F:Set S)(a:C(I,S)):Prop:=
  a 0∈F∧a 1∈F∧∀t:I,t≠0→t≠1→a t∉F

variable {X:Type*}[TopologicalSpace X]{F F':Set X}
variable (first last:Piece (S:=X))(H:C(I×I,X))
def alpha(s:I):ℝ:=(1-(s:ℝ))/3
lemma alpha_nonneg(s:I):0≤alpha s:=by unfold alpha;linarith [s.property.2]
lemma alpha_small(s:I):alpha s≤1/3:=by unfold alpha;linarith [s.property.1]
lemma alpha_gap(s:I):0<1-2*alpha s:=by linarith [alpha_small s]
def LP(t:I):I:=projIcc 0 1 zero_le_one (3*(first.l:ℝ)*(t:ℝ))
def RP(t:I):I:=projIcc 0 1 zero_le_one (1-3*(1-(last.r:ℝ))*(1-(t:ℝ)))
def MP(s t:I):I:=projIcc 0 1 zero_le_one (((t:ℝ)-alpha s)/(1-2*alpha s))

def G(z:I×I):X:=if (z.2:ℝ)≤alpha z.1 then first.a (LP first z.2) else
  if (z.2:ℝ)≤1-alpha z.1 then H (z.1,MP z.1 z.2) else last.a (RP last z.2)

lemma LP_val {t:I}(h:(t:ℝ)≤1/3):(LP first t:ℝ)=3*(first.l:ℝ)*(t:ℝ):=by
  unfold LP
  rw [projIcc_of_mem]
  constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) first.l.property.1) t.property.1
  · have hp:3*(t:ℝ)≤1:=by linarith
    nlinarith [mul_le_of_le_one_right first.l.property.1 hp,first.l.property.2]
lemma RP_val {t:I}(h:2/3≤(t:ℝ)):(RP last t:ℝ)=1-3*(1-(last.r:ℝ))*(1-(t:ℝ)):=by
  unfold RP
  rw [projIcc_of_mem]
  have hp:0≤1-(last.r:ℝ):=sub_nonneg.2 last.r.property.2
  have hq:0≤1-(t:ℝ):=sub_nonneg.2 t.property.2
  have hr:3*(1-(t:ℝ))≤1:=by linarith
  constructor
  · nlinarith [mul_le_of_le_one_right hp hr,last.r.property.1]
  · nlinarith [mul_nonneg hp hq]
lemma MP_val {s t:I}(h:alpha s≤(t:ℝ)∧(t:ℝ)≤1-alpha s):
    (MP s t:ℝ)=((t:ℝ)-alpha s)/(1-2*alpha s):=by
  unfold MP
  rw [projIcc_of_mem]
  exact ⟨div_nonneg (sub_nonneg.2 h.1) (alpha_gap s).le,
    (div_le_one (alpha_gap s)).2 (by linarith [h.2])⟩

lemma LP_cut(s t:I)(ht:(t:ℝ)=alpha s):LP first t=low first s:=by
  apply Subtype.ext
  rw [LP_val first (ht.trans_le (alpha_small s)),ht]
  change 3*(first.l:ℝ)*alpha s=(1-(s:ℝ))*(first.l:ℝ)
  unfold alpha
  ring
lemma RP_cut(s t:I)(ht:(t:ℝ)=1-alpha s):RP last t=high last s:=by
  apply Subtype.ext
  have h:2/3≤(t:ℝ):=by rw [ht];linarith [alpha_small s]
  rw [RP_val last h,ht]
  change 1-3*(1-(last.r:ℝ))*(1-(1-alpha s))=(1-(s:ℝ))*(last.r:ℝ)+(s:ℝ)
  unfold alpha
  ring
lemma MP_cutL(s t:I)(ht:(t:ℝ)=alpha s):MP s t=0:=by
  apply Subtype.ext
  have hh:alpha s≤(t:ℝ)∧(t:ℝ)≤1-alpha s:=⟨ht.ge,by rw [ht];linarith [alpha_small s]⟩
  rw [MP_val hh,ht,sub_self,zero_div]
  rfl
lemma MP_cutR(s t:I)(ht:(t:ℝ)=1-alpha s):MP s t=1:=by
  apply Subtype.ext
  have hh:alpha s≤(t:ℝ)∧(t:ℝ)≤1-alpha s:=⟨by rw [ht];linarith [alpha_small s],ht.le⟩
  rw [MP_val hh,ht,show 1-alpha s-alpha s=1-2*alpha s by ring,div_self (alpha_gap s).ne']
  rfl

variable (hL:∀s:I,H (s,0)=first.a (low first s))
variable (hR:∀s:I,H (s,1)=last.a (high last s))

include hL hR in
lemma G_cont:Continuous (G first last H):=by
  have ha:Continuous alpha:=by unfold alpha;fun_prop
  have hMid:Continuous (fun z:I×I=>MP z.1 z.2):=by
    unfold MP
    apply continuous_projIcc.comp
    exact ((continuous_subtype_val.comp continuous_snd).sub (ha.comp continuous_fst)).div
      (continuous_const.sub (continuous_const.mul (ha.comp continuous_fst))) (fun z=>(alpha_gap z.1).ne')
  have hLC:Continuous (fun z:I×I=>first.a (LP first z.2)):=by
    apply first.a.continuous.comp
    unfold LP
    exact continuous_projIcc.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  have hRC:Continuous (fun z:I×I=>last.a (RP last z.2)):=by
    apply last.a.continuous.comp
    unfold RP
    apply continuous_projIcc.comp
    fun_prop
  unfold G
  refine Continuous.if_le hLC
    (Continuous.if_le (H.continuous.comp (continuous_fst.prodMk hMid)) hRC
      (continuous_subtype_val.comp continuous_snd) (continuous_const.sub (ha.comp continuous_fst)) ?_)
    (continuous_subtype_val.comp continuous_snd) (ha.comp continuous_fst) ?_
  · rintro ⟨s,t⟩ he
    rw [MP_cutR s t he,RP_cut last s t he,hR]
  · rintro ⟨s,t⟩ he
    have hh:(t:ℝ)≤1-alpha s:=by rw [he];linarith [alpha_small s]
    rw [if_pos hh,MP_cutL s t he,LP_cut first s t he,hL]

include hL hR in
lemma G_final(t:I):G first last H (1,t)=H (1,t):=by
  have ha:alpha 1=0:=by norm_num [alpha]
  unfold G
  by_cases ht:(t:ℝ)≤alpha 1
  · rw [if_pos ht]
    have ht':(t:ℝ)≤0:=by simpa [ha] using ht
    have ht0:t=0:=Subtype.ext (le_antisymm ht' t.property.1)
    subst t
    rw [LP_cut first 1 0 (by simpa using ha.symm),hL]
  · rw [if_neg ht,if_pos (show (t:ℝ)≤1-alpha 1 by rw [ha,sub_zero];exact t.property.2)]
    have he:MP 1 t=t:=by
      apply Subtype.ext
      rw [MP_val ⟨by rw[ha];exact t.property.1,by rw[ha,sub_zero];exact t.property.2⟩,ha]
      ring
    rw [he]

variable (hF:F⊆F')(hP:Proper F' first.a)(hQ:Proper F' last.a)
variable (hF0:first.a 0∈F)(hF1:last.a 1∈F)
variable (hMid:∀s t:I,t≠0→t≠1→H (s,t)∉F)
include hL hR hF hP hQ hF0 hF1 hMid in
lemma G_proper(s:I):Proper F ((⟨G first last H,G_cont first last H hL hR⟩:C(I×I,X)).curry s):=by
  refine ⟨?_,?_,?_⟩
  · change G first last H (s,0)∈F
    unfold G
    rw [if_pos (show ((0:I):ℝ)≤alpha s from alpha_nonneg s)]
    have he:LP first 0=0:=by apply Subtype.ext;simp [LP]
    rw [he];exact hF0
  · change G first last H (s,1)∈F
    unfold G
    rw [if_neg (show ¬((1:I):ℝ)≤alpha s by change ¬(1:ℝ)≤alpha s;linarith [alpha_small s])]
    by_cases h:((1:I):ℝ)≤1-alpha s
    · have hs:s=1:=by apply Subtype.ext;change (s:ℝ)=1;change (1:ℝ)≤1-(1-(s:ℝ))/3 at h;linarith [s.property.2]
      subst s
      rw [if_pos h,MP_cutR 1 1 (by norm_num [alpha]),hR]
      rw [show high last 1=1 from Subtype.ext (by simp [high])];exact hF1
    · rw [if_neg h]
      have he:RP last 1=1:=by apply Subtype.ext;simp [RP]
      rw [he];exact hF1
  · intro t ht0 ht1
    change G first last H (s,t)∉F
    have h0:0<(t:ℝ):=lt_of_le_of_ne t.property.1 (fun he=>ht0 (Subtype.ext he.symm))
    have h1:(t:ℝ)<1:=lt_of_le_of_ne t.property.2 (fun he=>ht1 (Subtype.ext he))
    unfold G
    by_cases hL':(t:ℝ)≤alpha s
    · rw [if_pos hL']
      have he:=LP_val first (hL'.trans (alpha_small s))
      have hLo:LP first t≠0:=by
        intro he0
        have he':(LP first t:ℝ)=0:=congrArg Subtype.val he0
        rw [he] at he'
        exact (mul_pos (mul_pos (by norm_num) first.lpos) h0).ne' he'
      have hHi:LP first t≠1:=by
        intro he1
        have he':(LP first t:ℝ)=1:=congrArg Subtype.val he1
        rw [he] at he'
        have hp:3*(t:ℝ)≤1:=by linarith [alpha_small s]
        have hl:(first.l:ℝ)<1:=(show (first.l:ℝ)<(first.r:ℝ) from first.lr).trans first.rlt
        nlinarith [mul_le_of_le_one_right first.l.property.1 hp,hl]
      exact fun heF=>hP.2.2 _ hLo hHi (hF heF)
    · rw [if_neg hL']
      by_cases hR':(t:ℝ)≤1-alpha s
      · rw [if_pos hR']
        have hMP0:MP s t≠0:=by
          intro he
          have hh:=congrArg Subtype.val he
          rw [MP_val ⟨(lt_of_not_ge hL').le,hR'⟩] at hh
          exact (div_pos (sub_pos.2 (lt_of_not_ge hL')) (alpha_gap s)).ne' hh
        by_cases hMP1:MP s t=1
        · rw [hMP1,hR]
          have htEq:(t:ℝ)=1-alpha s:=by
            have hh:=congrArg Subtype.val hMP1
            rw [MP_val ⟨(lt_of_not_ge hL').le,hR'⟩] at hh
            have he:((t:ℝ)-alpha s)/(1-2*alpha s)=1:=hh
            have hEq:((t:ℝ)-alpha s)=1-2*alpha s:=by simpa using (div_eq_iff (alpha_gap s).ne').1 he
            linarith
          have hs:(s:ℝ)<1:=by unfold alpha at htEq;linarith
          have hU0:0<(high last s:ℝ):=last.lpos.trans_le (last.lr.le.trans (high_ge last s))
          have hU1:(high last s:ℝ)<1:=by
            change (1-(s:ℝ))*(last.r:ℝ)+(s:ℝ)<1
            nlinarith [mul_pos (sub_pos.2 hs) (sub_pos.2 last.rlt)]
          exact fun he=>hQ.2.2 _ (fun h=>hU0.ne' (congrArg Subtype.val h)) (fun h=>hU1.ne (congrArg Subtype.val h)) (hF he)
        · exact hMid s _ hMP0 hMP1
      · rw [if_neg hR']
        have ht2:2/3≤(t:ℝ):=by linarith [alpha_small s]
        have he:=RP_val last ht2
        have hR0:0<(RP last t:ℝ):=by
          rw [he]
          have hp:0≤1-(last.r:ℝ):=sub_nonneg.2 last.r.property.2
          have hq:3*(1-(t:ℝ))≤1:=by linarith
          have hr:0<(last.r:ℝ):=last.lpos.trans (show (last.l:ℝ)<(last.r:ℝ) from last.lr)
          nlinarith [mul_le_of_le_one_right hp hq]
        have hR1:(RP last t:ℝ)<1:=by
          rw[he]
          nlinarith [mul_pos (sub_pos.2 last.rlt) (sub_pos.2 h1)]
        exact fun h=>hQ.2.2 _ (fun h=>hR0.ne' (congrArg Subtype.val h)) (fun h=>hR1.ne (congrArg Subtype.val h)) (hF h)


end GeneralMultibrot.ActualPrimitiveShrinkingStubsCore
#print axioms GeneralMultibrot.ActualPrimitiveShrinkingStubsCore.G_cont
#print axioms GeneralMultibrot.ActualPrimitiveShrinkingStubsCore.G_final
#print axioms GeneralMultibrot.ActualPrimitiveShrinkingStubsCore.G_proper
