/-
Exact standard-form side excursion through the true finite-degree
return, preserving its original physical prefix-subcurve measure
even after reversing orientation.
-/
module
public import GeneralMultibrot.ActualDLStandardSideExtraction
public import GeneralMultibrot.ActualDLGlobalReturnRingCover
public import GeneralMultibrot.ActualDLReturnArcLift

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLWaveArcAssembly
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1000000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_standard_side_return_arc {U K T V Q:Set ℂ}
    {A:RingCoordinates U K}{B:RingCoordinates U T}{C:RingCoordinates V Q}
    {RA:ReflectedOrdinaryEnd A.theta A.P A.h}{J:ℂ→ℂ}
    {m:ℕ}{r:ℕ→ℝ}{γ:Curve Ipar ℂ}(W:StandardSideWitness A B RA J (m:=m) r γ)
    {f:ℂ→ℂ}{D s:ℕ}(hD:0<D)(hDs:(D:ℝ)≤2^s)(H:ActualWaveReturnCover B C f D)
    {a c:ℝ}(hac:a<c){j:ℤ}
    (hCal:∀z∈Ioo a c,∃w∈Ioo (r W.i+W.n) (r (W.i+1)+W.n),H.ν (W.b w)=z+(j:ℝ)):
    ∃δ:Curve Ipar ℂ,Subcurve γ δ∧
      Nonempty (ArcLift (shiftProj_diff (B.chart.af.diff.comp H.Rd H.Rm) j) a c s δ):=by
  obtain ⟨δ,hSub,hArc⟩:=actual_return_arc_lift_from_crossing W.gd W.gm W.gSimple W.arc
    hD hDs H.Fd H.Rd H.Fm H.Rm H.FR H.RF H.Fp H.νm H.νL hac hCal
  exact ⟨δ,actual_subcurve_chain W.gSub hSub,hArc⟩

end GeneralMultibrot.ActualDLRealAttachment
