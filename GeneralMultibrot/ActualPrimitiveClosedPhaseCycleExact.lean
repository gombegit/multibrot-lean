/- Compact closures of the actual eventually-periodic physical angle
families. Exact single-step angular images and the full critical
root preimage survive closure without assuming any global landing
map or local connectivity. -/
module
public import GeneralMultibrot.ActualPrimitivePhaseAngledCycle
public import Mathlib.Analysis.Complex.OpenMapping
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualPrimitivePhaseAngledCycle
namespace GeneralMultibrot.ActualPrimitiveClosedPhaseCycleExact
set_option maxHeartbeats 1300000

theorem actual_closed_eventual_angles_compact {d:ℕ}(hd:2≤d)
    {c:ℂ}(K:Set ℂ):IsCompact (closure (actualEventualAnglesAt (c:=c) hd K)):=by
  apply (isCompact_sphere (0:ℂ) 1).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_sphere
  intro u hu
  rw[mem_sphere,dist_zero_right]
  exact hu.1

theorem actual_closed_eventual_angle_step {d:ℕ}(hd:2≤d)
    {c:ℂ}(hc:c∈multibrotSet d)(K:Set ℂ):
    (fun u:ℂ=>u^d) ''closure (actualEventualAnglesAt (c:=c) hd K)=
      closure (actualEventualAnglesAt (c:=c) hd ((criticalIter d c) ''K)):=by
  rw[←actual_eventual_angle_single_step_image hd hc K]
  have hC:Continuous (fun u:ℂ=>u^d):=by fun_prop
  apply (image_closure_subset_closure_image hC).antisymm
  exact closure_minimal (image_mono subset_closure)
    ((actual_closed_eventual_angles_compact hd K).image hC).isClosed

theorem actual_degree_power_open {d:ℕ}(hd:2≤d):IsOpenMap (fun u:ℂ=>u^d):=by
  have hD:Differentiable ℂ (fun u:ℂ=>u^d):=by fun_prop
  rcases AnalyticOnNhd.is_constant_or_isOpenMap (g:=fun u:ℂ=>u^d)
      (fun x _=>hD.analyticAt x) with ⟨w,hw⟩|h
  · exfalso
    have hEq:((0:ℂ)^d)=((1:ℂ)^d):=(hw 0).trans (hw 1).symm
    simp [zero_pow (by omega:d≠0)] at hEq
  · exact h

theorem actual_closed_critical_full_root_step {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c:ℂ}(hc:c∈multibrotSet d)(T:TrackedReturn d hd c p):
    (fun u:ℂ=>u^d) ⁻¹'closure (actualEventualAnglesAt (c:=c) hd
      ((criticalIter d c) ''littleFill T.L))=
      closure (actualEventualAnglesAt (c:=c) hd (littleFill T.L)):=by
  rw[(actual_degree_power_open hd).preimage_closure_eq_closure_preimage
    (by fun_prop:Continuous (fun u:ℂ=>u^d)),
    actual_critical_angle_full_root_step hd hp hc T]

end GeneralMultibrot.ActualPrimitiveClosedPhaseCycleExact
