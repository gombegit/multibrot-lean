/- Exact adapter for the literal return witnesses of the Weak corridor.
Only the connectedness principle (McMullen 6.13) remains an explicit
separate premise. The degree and critical normal form are those of the
actual MarkedReturnData, not additional assumed hypotheses. -/
module
public import GeneralMultibrot.ActualPrimitiveSameReturnCoreIntersection
public import GeneralMultibrot.ActualGRLocalReturnShrink
@[expose] public section
open Set GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPrimitiveSameReturnCoreIntersection
namespace GeneralMultibrot.ActualPrimitiveMarkedSameCore
theorem actual_marked_same_core_of_connected_intersection {d n:ℕ}
    (hd:2≤d)(hn:0<n){c:ℂ}(R₁ R₂:MarkedReturnData d n c)
    (hConn:IsPreconnected (littleFill R₁.L ∩ littleFill R₂.L)) :
    littleFill R₁.L=littleFill R₂.L :=
  actual_same_return_core_of_connected_intersection hd hn R₁.L R₂.L
    R₁.component R₂.component R₁.connected R₂.connected R₁.bounded R₂.bounded
    R₁.full R₂.full R₁.skip R₂.skip R₁.zero R₂.zero hConn
end GeneralMultibrot.ActualPrimitiveMarkedSameCore
