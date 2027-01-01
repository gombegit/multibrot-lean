/-  The two actual depth references are pinned to one physical
target section. Equality uses the genuine analytic AF lifting
uniqueness on the SAME physical star Ω, and the reference point
is the literal one already fixed before measurement. -/
module
public import GeneralMultibrot.ActualB13H4CommonSelectedStarCenterPin
public import GeneralMultibrot.ActualDLH4ActualCommonTwoBetaRefsHostSections
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1100000

theorem actual_H4_transport_center_pin_to_common_target_section
    {ι κ:Type*}{X Y Ω:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys X N P h)(HT:Sys Y N' Q k)(a:Arc P h)(b:Arc Q k)
    {F:ℂ→ℂ}(C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    {L L':ℂ→ℂ}(hΩ:IsPreconnected Ω)
    (Lc:ContinuousOn L Ω)(L'c:ContinuousOn L' Ω)
    (Lm:MapsTo L Ω (S (k b.e)))(L'm:MapsTo L' Ω (S (k b.e)))
    (Le:∀w∈Ω,Q b.e (L w)=w)(L'e:∀w∈Ω,Q b.e (L' w)=w)
    {u w z:ℂ}(hu:u∈Ω)(hw:w∈Ω)
    (hPoint:L u=L' u)(hPin:P a.e (C.R (L' w))=z):
    EqOn L L' Ω∧P a.e (C.R (L w))=z:=by
  have hEq:EqOn L L' Ω:=fun w hw=>(HT.af b.e).uniq hΩ Lc L'c Lm
    (fun q hq=>(Le q hq).trans ((L'e q hq).symm)) hu hPoint w hw
  exact ⟨hEq,by rw[hEq hw,hPin]⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
