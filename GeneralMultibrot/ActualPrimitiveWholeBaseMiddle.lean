/- The whole physical original base leaf and its actually trimmed
compact center representative have the same proper class. The
reparameterization matches the literal retained raw interval to
the middle third and fixes the two true ideal ends. The terminal
parts removed by first-return truncation lie in their same broad
center collars; exact shared-middle compact homotopy then applies.
Source-only under guard; no assumption that first return is whole. -/
module
public import GeneralMultibrot.ActualPrimitiveSharedMiddleCompactClass
public import GeneralMultibrot.ActualPrimitiveCompactTrivialEquivalence
public import GeneralMultibrot.ActualPrimitiveAttachedClassRecovery
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitiveCompactTrivialEquivalence
open GeneralMultibrot.ActualPrimitiveSharedMiddleCompactClass
open GeneralMultibrot.ActualPrimitiveClosedCompactDeform (opened)
open GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
namespace GeneralMultibrot.ActualPrimitiveWholeBaseMiddle
set_option maxHeartbeats 5000000
variable (l r:ℝ)(hl:0<l)(hlr:l<r)(hr:r<1)
def time(x:ℝ):ℝ:=if x≤1/3 then 3*x*l else if x≤2/3 then l+(3*x-1)*(r-l) else r+(3*x-2)*(1-r)
theorem time_cont:Continuous (time l r):=by
  unfold time
  refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_)
    continuous_id continuous_const ?_
  · intro x h;rw[h];ring
  · intro x h;rw[h,if_pos (by norm_num : (1:ℝ)/3≤2/3)];ring
include hl hlr hr in
theorem time_mem(x:J):time l r x∈Ioo (0:ℝ) 1:=by
  unfold time
  split
  next h =>
    constructor
    · exact mul_pos (mul_pos (by norm_num) x.property.1) hl
    · have hs:3*(x:ℝ)≤1:=by linarith
      have h':3*(x:ℝ)*l≤l:=by nlinarith [mul_le_mul_of_nonneg_right hs hl.le]
      linarith
  next h =>
    split
    next h' =>
      have h0:0≤3*(x:ℝ)-1:=by linarith
      have h1:3*(x:ℝ)-1≤1:=by linarith
      constructor
      · linarith [mul_nonneg h0 (sub_pos.2 hlr).le]
      · nlinarith [mul_le_mul_of_nonneg_right h1 (sub_pos.2 hlr).le]
    next h' =>
      have h0:0≤3*(x:ℝ)-2:=by linarith
      have h1:3*(x:ℝ)-2<1:=by linarith[x.property.2]
      constructor
      · linarith [mul_nonneg h0 (sub_pos.2 hr).le]
      · nlinarith [mul_lt_mul_of_pos_right h1 (sub_pos.2 hr)]
def reparam(t:J):J:=⟨time l r t,time_mem l r hl hlr hr t⟩
theorem reparam_cont:Continuous (reparam l r hl hlr hr):=
  ((time_cont l r).comp continuous_subtype_val).subtype_mk _
theorem time_middle(u:I₀):time l r (middleAt u)=l+(u:ℝ)*(r-l):=by
  unfold time
  by_cases h:(u:ℝ)=0
  · simp [middleAt,h]
  · have h0:¬(middleAt u:ℝ)≤1/3:=by change ¬(1+(u:ℝ))/3≤1/3;have hU:0<(u:ℝ):=lt_of_le_of_ne u.property.1 (Ne.symm h);linarith
    have h1:(middleAt u:ℝ)≤2/3:=by change (1+(u:ℝ))/3≤2/3;linarith[u.property.2]
    rw[if_neg h0,if_pos h1]
    change l+(3*((1+(u:ℝ))/3)-1)*(r-l)=_
    ring
include hl in
theorem time_low(t:J)(ht:(t:ℝ)≤1/3):time l r t≤l:=by
  rw[time,if_pos ht]
  nlinarith [mul_le_mul_of_nonneg_right (show 3*(t:ℝ)≤1 by linarith) hl.le]
include hr in
theorem time_high(t:J)(ht:2/3≤(t:ℝ)):r≤time l r t:=by
  unfold time
  rw[if_neg (by linarith : ¬(t:ℝ)≤1/3)]
  by_cases h:(t:ℝ)≤2/3
  · have he:(t:ℝ)=2/3:=le_antisymm h ht
    rw[if_pos h,he];linarith
  · rw[if_neg h]
    linarith[mul_nonneg (show 0≤3*(t:ℝ)-2 by linarith) (sub_pos.2 hr).le]
theorem time_end_low (ε:ℝ)(hε:0<ε):
    ∃δ>0,∀t:J,(t:ℝ)<δ→time l r t<ε:=by
  have ht:time l r 0=0:=by norm_num[time]
  obtain ⟨δ,hδ,hD⟩:=Metric.continuousAt_iff.1 ((time_cont l r).continuousAt (x:=0)) ε hε
  refine ⟨δ,hδ,fun t ht'=>?_⟩
  have hh:=hD (x:=(t:ℝ)) (by rw[Real.dist_eq,sub_zero,abs_of_pos t.property.1];exact ht')
  rw[ht,Real.dist_eq,sub_zero] at hh
  exact (le_abs_self _).trans_lt hh
theorem time_end_high (ε:ℝ)(hε:0<ε):
    ∃δ>0,∀t:J,1-δ<(t:ℝ)→1-ε<time l r t:=by
  have ht:time l r 1=1:=by norm_num[time]
  obtain ⟨δ,hδ,hD⟩:=Metric.continuousAt_iff.1 ((time_cont l r).continuousAt (x:=1)) ε hε
  refine ⟨δ,hδ,fun t ht'=>?_⟩
  have hh:=hD (x:=(t:ℝ)) (by rw[Real.dist_eq,abs_of_neg (sub_neg.2 t.property.2)];linarith)
  rw[ht,Real.dist_eq,abs_lt] at hh
  linarith[hh.1]

section reparameterization
variable {X:Type}[TopologicalSpace X][T2Space X][CompactlyCoherentSpace X]
variable (β:J→X)(hβ:IsProperMap β)
include hβ in
theorem actual_reparam_proper_class:PHom β (β∘reparam l r hl hlr hr):=by
  let R:I₀×J→J:=fun z=>⟨(1-(z.1:ℝ))*(z.2:ℝ)+(z.1:ℝ)*time l r z.2,by
    have ht:=time_mem l r hl hlr hr z.2
    have ha:=z.1.property.1
    have hb:=z.1.property.2
    constructor
    · by_cases hs:(z.1:ℝ)=1
      · simpa[hs] using ht.1
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 (lt_of_le_of_ne hb hs)) z.2.property.1) (mul_nonneg ha ht.1.le)
    · have hu:=z.2.property.2
      by_cases hs:(z.1:ℝ)=1
      · simpa[hs] using ht.2
      · nlinarith only[mul_lt_mul_of_pos_left hu (sub_pos.2 (lt_of_le_of_ne hb hs)),mul_le_mul_of_nonneg_left ht.2.le ha]⟩
  have hR:Continuous R:=by
    unfold R
    apply Continuous.subtype_mk
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul ((time_cont l r).comp (continuous_subtype_val.comp continuous_snd)))
  let C:=β∘R
  have hc:Continuous C:=hβ.continuous.comp hR
  have hp:IsProperMap C:=by
    apply actual_uniform_proper C hc
    intro A hA
    let β₀:I₀×J→X:=β∘Prod.snd
    have hβ₀:IsProperMap β₀:=hβ.comp isProperMap_snd_of_compactSpace
    obtain ⟨ε,hε,hA'⟩:=proper_avoids_uniform β₀ hβ₀ hA
    obtain ⟨δ,hδ,hL⟩:=time_end_low l r ε hε
    obtain ⟨η,hη,hH⟩:=time_end_high l r ε hε
    let u:=min ε (min δ η)
    refine ⟨u,lt_min hε (lt_min hδ hη),fun s t ht=>?_⟩
    apply hA' 0 (R (s,t))
    rcases ht with ht|ht
    · have hT:(t:ℝ)<ε:=ht.trans_le (min_le_left _ _)
      have hS:=hL t (ht.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      left
      change (1-(s:ℝ))*(t:ℝ)+(s:ℝ)*time l r t<ε
      by_cases hs:(s:ℝ)=1
      · simpa[hs] using hS
      · nlinarith only[mul_lt_mul_of_pos_left hT (sub_pos.2 (lt_of_le_of_ne s.property.2 hs)),
          mul_le_mul_of_nonneg_left hS.le s.property.1]
    · have hT:1-ε<(t:ℝ):=lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) 1) ht
      have hS:=hH t (lt_of_le_of_lt (sub_le_sub_left ((min_le_right _ _).trans (min_le_right _ _)) 1) ht)
      right
      change 1-ε<(1-(s:ℝ))*(t:ℝ)+(s:ℝ)*time l r t
      by_cases hs:(s:ℝ)=1
      · simpa[hs] using hS
      · nlinarith only[mul_lt_mul_of_pos_left hT (sub_pos.2 (lt_of_le_of_ne s.property.2 hs)),
          mul_le_mul_of_nonneg_left hS.le s.property.1]
  exact ⟨C,hp,fun t=>congrArg β (Subtype.ext (by simp[R])),fun t=>congrArg β (Subtype.ext (by simp[R,reparam]))⟩

end reparameterization

section
variable {ι:Type*}(E:ι→ℂ≃ₜℂ)(B:ι→ℝ)(hB:∀i,1<B i)(hDis:Pairwise (Disjoint on broad E B))
variable (i j:ι)(β: J→ext E)(hβ:IsProperMap β)
variable (a:C(I₀,ℂ))(ha:Proper (⋃k,disk E k) a)
variable (ha0:a 0∈disk E i)(ha1:a 1∈disk E j)
variable (hTailL:∀t:I₀,(t:ℝ)≤1/3→a t∈broad E B i)
variable (hTailR:∀t:I₀,2/3≤(t:ℝ)→a t∈broad E B j)
variable (hBetaL:∀t:J,(t:ℝ)≤l→(β t:ℂ)∈broad E B i)
variable (hBetaR:∀t:J,r≤(t:ℝ)→(β t:ℂ)∈broad E B j)
variable (hLow:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E β i t‖<1+ε)
variable (hHigh:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E β j t‖<1+ε)
variable (hMiddle:∀u:I₀,a (clos (middleAt u))=(β ⟨l+(u:ℝ)*(r-l),by
      have h:=mul_nonneg u.property.1 (sub_pos.2 hlr).le;linarith,
    by have h:=mul_le_mul_of_nonneg_right u.property.2 (sub_pos.2 hlr).le;linarith⟩:ℂ))
include hB hDis hβ ha0 ha1 hTailL hTailR hBetaL hBetaR hLow hHigh hMiddle in
theorem actual_whole_base_compact_class:PHom β (actualGap E a ha):=by
  let β' :=β∘reparam l r hl hlr hr
  let u:J:=⟨1/3,by norm_num,by norm_num⟩
  let v:J:=⟨2/3,by norm_num,by norm_num⟩
  have huv:(u:ℝ)<v:=by norm_num[u,v]
  have hLo:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E β' i t‖<1+ε:=by
    intro ε hε;obtain ⟨d,hd,hD⟩:=hLow ε hε
    obtain ⟨τ,hτ,hT⟩:=time_end_low l r d hd
    exact ⟨τ,hτ,fun t ht=>hD (reparam l r hl hlr hr t) (hT _ ht)⟩
  have hHi:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E β' j t‖<1+ε:=by
    intro ε hε;obtain ⟨d,hd,hD⟩:=hHigh ε hε
    obtain ⟨τ,hτ,hT⟩:=time_end_high l r d hd
    refine ⟨τ,hτ,fun t ht=>?_⟩
    have hh:=hT (revJ t) (by change 1-τ<1-(t:ℝ);linarith)
    have h':(revJ (reparam l r hl hlr hr (revJ t)):ℝ)<d:=by change 1-time l r (revJ t)<d;linarith
    simpa [qR,β'] using hD (revJ (reparam l r hl hlr hr (revJ t))) h'
  have hSame(t:J)(ht:(t:ℝ)∈Icc (u:ℝ) (v:ℝ)):a (clos t)=(β' t:ℂ):=by
    have ht₀:(1:ℝ)/3≤(t:ℝ):=ht.1
    have ht₁:(t:ℝ)≤(2:ℝ)/3:=ht.2
    let s:I₀:=⟨3*(t:ℝ)-1,by linarith[ht₀],by linarith[ht₁]⟩
    have he:middleAt s=t:=Subtype.ext (by change (1+(3*(t:ℝ)-1))/3=t;ring)
    rw[←he,hMiddle]
    congr 2
    apply Subtype.ext
    exact (time_middle l r s).symm
  have hP:=actual_open_same_middle_compact E B hB hDis i j u v huv a ha.2.2
      (actual_compact_start_norm E a ha i ha0) (actual_compact_finish_norm E a ha j ha1) hTailL hTailR β'
      (hβ.continuous.comp (reparam_cont l r hl hlr hr)) (fun t ht=>hBetaL _ (time_low l r hl t ht))
      (fun t ht=>hBetaR _ (time_high l r hr t ht)) hLo hHi hSame
  have he:opened E a ha.2.2=actualGap E a ha:=by funext t;apply Subtype.ext;rfl
  rw[he] at hP
  exact phom_trans (actual_reparam_proper_class l r hl hlr hr β hβ) hP
end
end GeneralMultibrot.ActualPrimitiveWholeBaseMiddle
