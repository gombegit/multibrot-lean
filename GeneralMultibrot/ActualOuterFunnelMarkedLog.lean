/- The actual outer funnel's full strip has winding +1 about each
omitted point of the normalized child family: compare its exact
negative parent-ring generator with the marked parent logarithm.
All translates have their genuine positive outer orientation. -/
module
public import GeneralMultibrot.ActualParentOuterFunnelFactor
public import GeneralMultibrot.ActualRingMarkedLog
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.BoundedLocalBranches
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1700000

theorem actual_outer_funnel_marked_log {K Y U:Set ℂ}{N:Filter ℂ}{P:ℂ→ℂ}{h:ℝ}
    (A:RingCoordinates U K)(B:AF Y N P h){a:ℂ}(ha:a∈K)(haY:a∉Y)
    {Λ:ℂ→ℂ}(hΛd:DifferentiableOn ℂ Λ (S A.h))(hΛm:MapsTo Λ (S A.h) (S h))
    (hΛe:∀z∈S A.h,P (Λ z)=A.P z)(hΛp:∀z∈S A.h,Λ (z+1)=Λ z-1):
    ∃l:ℂ→ℂ,DifferentiableOn ℂ l (S h)∧(∀z∈S h,exp (l z)=P z-a)∧
      (∀z∈S h,l (z+1)=l z+2*π*I):=by
  obtain ⟨L,hLd,hLe,hLp⟩:=actual_ring_marked_log (show U\K⊆Kᶜ from fun z hz=>hz.2)
    A.exteriorPair A.chart ha
  obtain ⟨l,ld,le⟩:=holomorphic_log (isOpen_S _)
    ((convex_S _).isSimplyConnected ⟨(h/2:ℝ)*I,by simp[S,B.h_pos]⟩)
    (B.diff.sub_const a) (fun z hz=>sub_ne_zero.2 (fun he=>haY (he ▸ B.maps hz)))
  let z₀:ℂ:=(A.h/2:ℝ)*I
  have hz₀:z₀∈S A.h:=by simp[z₀,S,A.chart.af.h_pos]
  have hz₁:z₀+1∈S A.h:=by simpa only[Int.cast_one] using add_mem hz₀ (1:ℤ)
  have H:=log_unique (convex_S _).isPreconnected (ld.comp hΛd hΛm).continuousOn hLd.continuousOn
    (fun z hz=>by change exp (l (Λ z))=exp (L z);rw[le _ (hΛm hz),hΛe _ hz,hLe _ hz]) hz₀ hz₁
  change l (Λ (z₀+1))-l (Λ z₀)=L (z₀+1)-L z₀ at H
  rw[hΛp z₀ hz₀,hLp z₀ hz₀] at H
  let w₀:=Λ (z₀+1)
  have hw₀:w₀∈S h:=hΛm hz₁
  have hW:w₀+1=Λ z₀:=by dsimp[w₀];rw[hΛp z₀ hz₀];ring
  have hp₀:l (w₀+1)=l w₀+2*π*I:=by dsimp[w₀];rw[hΛp z₀ hz₀];rw[sub_add_cancel];linear_combination -H
  have hShift:MapsTo (fun z:ℂ=>z+1) (S h) (S h):=fun z hz=>by simpa only[Int.cast_one] using add_mem hz (1:ℤ)
  refine ⟨l,ld,le,?_⟩
  intro z hz
  have h:=log_unique (convex_S _).isPreconnected (L₁:=fun z=>l (z+1)) (L₂:=l) (ld.comp (by fun_prop) hShift).continuousOn ld.continuousOn
    (fun z hz=>by rw[le _ (hShift hz),le _ hz,B.period _ hz]) hw₀ hz
  change l (z+1)-l (w₀+1)=l z-l w₀ at h
  rw[hp₀] at h
  linear_combination h

end GeneralMultibrot.ActualNormalizedFilledEnd
