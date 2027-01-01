/- Direct adapter into the actual fixed-center compact graph provider.
Only the genuine primitive closure geometry of the named center is input;
no own-copy membership or universal corrected-height premise is used. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
public import GeneralMultibrot.ActualPrimitiveOriginalGenuineLinkedCorridorFrameProvider
public import GeneralMultibrot.ActualPrimitiveDegreeOnlyLinkedProjection
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
open GeneralMultibrot.ActualPrimitiveOriginalGenuineLinkedCorridorFrameProvider
open GeneralMultibrot.ActualPrimitiveDegreeOnlyLinkedProjection
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.CenterContactDynamics
namespace GeneralMultibrot.ActualPrimitiveFixedCenterGenuineLinkedProvider
set_option autoImplicit false

theorem actual_fixed_center_frame_provider_of_primitive_basin_closures {d n:ℕ}(hd:2≤d)
    {a:ℂ}(hDis:∀i:ℕ,i<n+1→∀j:ℕ,j<n+1→i≠j→Disjoint
      (closure (CenterPrimitiveHull.U d a i)) (closure (CenterPrimitiveHull.U d a j))):
    FixedCenterFrameProvider d n a:=by
  obtain ⟨b,B,C,ρ,hb,hB,hC,hρ,hρ1,hFrame⟩:=actual_uniform_original_genuine_linked_corridor_frames hd
  refine ⟨b,B,C,ρ,hb,hB,hC,hρ,hρ1,?_⟩
  intro b' B' C' ρ' hb' hB' hC' hρ' Ymodel hp c σ hσ hc R hSep hLink m hm H βH hH hH0 hHmap U hU hKU hHconj hHhy
  exact hFrame hb' hB' hC' hρ' hp hσ hc R hSep hLink hDis hm H βH hH hH0 hHmap hU hKU hHconj hHhy

/-- A true separated connected return of the actual defining center
also supplies all required closure geometry. This does not identify
arbitrary recovered model centers with the named center. -/
theorem actual_fixed_center_frame_provider_of_separated_center_return {d n:ℕ}(hd:2≤d)
    {a:ℂ}(ha:IsCenter d a (n+1))(R:MarkedReturnData d (n+1) a)
    (hSep:∀i<n+1,∀j<n+1,i≠j→Disjoint
      ((criticalIter d a)^[i] ''littleFill R.L) ((criticalIter d a)^[j] ''littleFill R.L)):
    FixedCenterFrameProvider d n a:=
  actual_fixed_center_frame_provider_of_primitive_basin_closures hd
    (actual_primitive_center_phase_disjoint_from_return hd ha R.L R.zero hSep)

end GeneralMultibrot.ActualPrimitiveFixedCenterGenuineLinkedProvider
