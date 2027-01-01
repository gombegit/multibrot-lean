/- True old filled class of a compact path is determined by its
literal finite middle and the two specified physical disk ends,
provided the two tails stay in the respective disjoint broad
collars. This applies to arbitrary continuous proper paths after
actual weak compactification, not just embedded geodesics. -/
module
public import GeneralMultibrot.ActualPrimitiveMiddleProperClass
public import GeneralMultibrot.ActualPrimitiveCompactKahnClass
@[expose] public section
noncomputable section
open Set Topology Metric Function
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery
open GeneralMultibrot.ActualPrimitiveClosedCompactDeform
open GeneralMultibrot.ActualPrimitiveCompactCapFamily
open GeneralMultibrot.ActualPrimitiveCorrectedMiddleCap
open GeneralMultibrot.ActualPrimitiveWeakRepresentative
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitiveCompactClassBothWays
open GeneralMultibrot.ActualPrimitiveMiddleProperClass
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
namespace GeneralMultibrot.ActualPrimitiveSharedMiddleCompactClass
set_option maxHeartbeats 3300000
variable {ι:Type*}(E:ι→ℂ≃ₜℂ)(B:ι→ℝ)(hB:∀k,1<B k)
variable (hDis:Pairwise (Disjoint on broad E B))(i j:ι)(l r:J)(hlr:(l:ℝ)<r)
variable (a b:C(I₀,ℂ))(ha:∀t:I₀,t≠0→t≠1→a t∈ext E)
variable (hb:∀t:I₀,t≠0→t≠1→b t∈ext E)
variable (ha0:‖(E i).symm (a 0)‖=1)(ha1:‖(E j).symm (a 1)‖=1)
variable (hb0:‖(E i).symm (b 0)‖=1)(hb1:‖(E j).symm (b 1)‖=1)
variable (haL:∀t:I₀,(t:ℝ)≤l→a t∈broad E B i)(haR:∀t:I₀,(r:ℝ)≤t→a t∈broad E B j)
variable (hbL:∀t:I₀,(t:ℝ)≤l→b t∈broad E B i)(hbR:∀t:I₀,(r:ℝ)≤t→b t∈broad E B j)
variable (hSame:∀t:I₀,(t:ℝ)∈Icc (l:ℝ) (r:ℝ)→a t=b t)

include hSame in
theorem actual_same_middle_cap:
    referenceCap E i j l r hlr a ha=referenceCap E i j l r hlr b hb:=by
  have hL:opened E a ha l=opened E b hb l:=Subtype.ext (hSame _ ⟨le_rfl,hlr.le⟩)
  have hR:opened E a ha r=opened E b hb r:=Subtype.ext (hSame _ ⟨hlr.le,le_rfl⟩)
  ext t
  change cap E (fun z:I₀×J=>opened E a ha z.2) i j l r hlr (1,t)=
    cap E (fun z:I₀×J=>opened E b hb z.2) i j l r hlr (1,t)
  by_cases ht:(t:ℝ)≤l
  · simp only [cap,if_pos ht,capLeft,hL]
  · by_cases hr:(t:ℝ)≤r
    · have hT:(t:ℝ)∈Icc (l:ℝ) (r:ℝ):=⟨(not_le.1 ht).le,hr⟩
      exact (reference_middle E i j l r hlr a ha t hT).trans
        ((hSame _ hT).trans (reference_middle E i j l r hlr b hb t hT).symm)
    · simp only [cap,if_neg ht,if_neg hr,capRight,hR]

include hlr ha hb hB hDis ha0 ha1 hb0 hb1 haL haR hbL hbR hSame in
theorem actual_same_middle_compact_hom:CompactHom E a b:=by
  obtain ⟨A,hA0,hA1,hAP⟩:=actual_closed_deform E a i j l r hlr ha0 ha1 ha B hB hDis haL haR
  obtain ⟨Z,hZ0,hZ1,hZP⟩:=actual_closed_deform E b i j l r hlr hb0 hb1 hb B hB hDis hbL hbR
  let c:=referenceCap E i j l r hlr a ha
  have hA:CompactHom E a c:=(compactHom_iff E).2 ⟨A,hA0,hA1,hAP⟩
  have hZ:CompactHom E b c:=by
    have hC:=actual_same_middle_cap E i j l r hlr a b ha hb hSame
    let d:=referenceCap E i j l r hlr b hb
    have hZ':CompactHom E b d:=(compactHom_iff E).2 ⟨Z,hZ0,hZ1,hZP⟩
    have he:d=c:=hC.symm
    rw [←he]
    exact hZ'
  exact ContinuousMap.HomotopicWith.trans hA (ContinuousMap.HomotopicWith.symm hZ)

section
variable (β:J→ext E)(hβ:Continuous β)
variable (hβL:∀t:J,(t:ℝ)≤l→(β t:ℂ)∈broad E B i)
variable (hβR:∀t:J,(r:ℝ)≤t→(β t:ℂ)∈broad E B j)
variable (hLow:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E β i t‖<1+ε)
variable (hHigh:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E β j t‖<1+ε)
variable (hSameβ:∀t:J,(t:ℝ)∈Icc (l:ℝ) (r:ℝ)→a (clos t)=(β t:ℂ))

include hlr hB hDis ha0 ha1 haL haR hβ hβL hβR hLow hHigh hSameβ in
theorem actual_open_same_middle_compact:
    PHom β (opened E a ha):=by
  obtain ⟨Q⟩:=actual_weak_compact_representative E B β i j l r hlr.le hB hDis hβ hβL hβR hLow hHigh
  have hβQ:PHom β (opened E Q.compact Q.interior):=
    ⟨Q.H,Q.proper,Q.startHom,fun t=>Subtype.ext (Q.finishHom t)⟩
  have hM(t:I₀)(ht:(t:ℝ)∈Icc (l:ℝ) (r:ℝ)):a t=Q.compact t:=by
    let v:J:=⟨t,l.property.1.trans_le ht.1,ht.2.trans_lt r.property.2⟩
    have hEq:clos v=t:=Subtype.ext rfl
    rw [←hEq,hSameβ v ht,Q.exactRaw v ht]
  have hComp:=actual_same_middle_compact_hom E B hB hDis i j l r hlr
    a Q.compact ha Q.interior ha0 ha1
    (rep_norm_start E B i j l r Q) (rep_norm_finish E B i j l r Q)
    haL haR Q.startBroad Q.finishBroad hM
  obtain ⟨H,hH,h0,h1⟩:=actual_compact_to_open_class E a Q.compact hComp
  have hAQ:PHom (opened E a ha) (opened E Q.compact Q.interior):=
    ⟨H,hH,fun t=>Subtype.ext (h0 t),fun t=>Subtype.ext (h1 t)⟩
  exact phom_trans hβQ (phom_symm hAQ)
end
end GeneralMultibrot.ActualPrimitiveSharedMiddleCompactClass
#print axioms GeneralMultibrot.ActualPrimitiveSharedMiddleCompactClass.actual_open_same_middle_compact
