/- All genuine eventually periodic landed ray marks are outside
the ENTIRE positive orbit at a repelling-infinite parameter.
The preperiodic relation is derived from actual ray images and
landing uniqueness. -/
module
public import GeneralMultibrot.ActualB13PostcriticalAvoidanceCore
public import GeneralMultibrot.ActualRayReturnOrder
public import GeneralMultibrot.ActualLandingPhasePeriod
@[expose] public section
noncomputable section
open Set Filter Topology Function
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualLandingPhasePeriod
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1700000

theorem actual_eventual_landed_ray_avoids_full_orbit {d m n:ℕ}(hd:2≤d)(hn:0<n)
    {c u z:ℂ}(hc:c∈RepellingInfinite d)(hu:‖u‖=1)
    (hPer:(u^(d^m))^(d^n)=u^(d^m))
    (hRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 z)):
    z∉positivePostcritical d c:=by
  have hRayM:=image_ray_lands hd (globalChart d hd) hc.1 hu m hRay
  have hUN:‖u^(d^m)‖=1:=by simp[hu]
  have hRayN:=image_ray_lands hd (globalChart d hd) hc.1 hUN n hRayM
  rw[hPer] at hRayN
  have hFix:(criticalIter d c)^[n] ((criticalIter d c)^[m] z)=(criticalIter d c)^[m] z:=
    tendsto_nhds_unique hRayN hRayM
  simpa using actual_preperiodic_forward_avoids_postcritical hc hn hFix 0

end GeneralMultibrot.ActualNormalizedFilledEnd
