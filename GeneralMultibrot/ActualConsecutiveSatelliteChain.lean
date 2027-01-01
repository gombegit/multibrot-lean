/-
Composition of actual narrow-copy nesting, actual attracting parent
capture, and unique exact-period center. This is the physical
consecutive-stage link, not a pair of unrelated hyperbolic centers
chosen in overlapping wakes. Connectedness of the later true
survivor locus remains explicit.
-/
module
public import GeneralMultibrot.ActualConsecutiveParentComponentCopy
public import GeneralMultibrot.ActualNarrowCopyUniqueCenter
public import GeneralMultibrot.ActualStageFromPhysicalReturnStrong
public import GeneralMultibrot.ActualSatelliteCenterNarrowMembership

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualSatelliteCopyNestingStrong
open GeneralMultibrot.ActualConsecutiveParentComponentCopy
open GeneralMultibrot.ActualNarrowCopyUniqueCenter
open GeneralMultibrot.ActualStageFromPhysicalReturnStrong
open GeneralMultibrot.ActualSatelliteCenterNarrowMembership
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.ActualConsecutiveSatelliteChain
set_option maxHeartbeats 1600000

theorem actual_consecutive_satellite_parent_is_old_center {d p q s:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a w:ℂ}(P:Stage hd E a p q)(C:Stage hd E a (p*q) s)
    (hConn:IsConnected C.copy)(hw:IsCenter d w (p*q))
    (hwr:C.r∈closure (connectedComponentIn (hyperbolicLocus d) w)):
    w=P.center:=by
  have hInc:=actual_consecutive_parent_component_inside_copy hd E hE P C hConn hw hwr
  exact actual_narrow_copy_center_unique hd E hE P hw (hInc (mem_connectedComponentIn (hw.hasAttractingCycle hd)))

theorem actual_consecutive_satellite_links_from_parent_center {d p q s:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a w:ℂ}(P:Stage hd E a p q)(C:Stage hd E a (p*q) s)
    (hConn:IsConnected C.copy)(hL:Link d (p*q) s w C.center)
    (hwr:C.r∈closure (connectedComponentIn (hyperbolicLocus d) w)):
    Link d (p*q) s P.center C.center:=by
  have he:=actual_consecutive_satellite_parent_is_old_center hd E hE P C hConn hL.ha hwr
  simpa only [he] using hL


theorem actual_consecutive_satellite_link_and_root {d p q s:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a w:ℂ}(P:Stage hd E a p q)(C:Stage hd E a (p*q) s)
    (hConn:IsConnected C.copy)(hL:Link d (p*q) s w C.center)
    (hwr:C.r∈closure (connectedComponentIn (hyperbolicLocus d) w)):
    Link d (p*q) s P.center C.center∧
      C.r∈closure (connectedComponentIn (hyperbolicLocus d) P.center):=by
  have he:=actual_consecutive_satellite_parent_is_old_center hd E hE P C hConn hL.ha hwr
  exact ⟨he ▸ hL,he ▸ hwr⟩

end GeneralMultibrot.ActualConsecutiveSatelliteChain
