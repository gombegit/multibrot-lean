/- Select the finite same-class atlas for the entire type of bounded
genuine frames, not a chosen sequence. Hence it is already fixed
before original samples, weak boundaries or recovered frame limits. -/
module
public import GeneralMultibrot.ActualPrimitiveCommonCopyCorridorJetAtlasOperatingRadius
public import GeneralMultibrot.ActualPrimitiveCommonCopyCorridorJetAtlas
public import GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
public import GeneralMultibrot.ActualPrimitiveCommonCopyCorridorFrameAtlas
public import GeneralMultibrot.ActualPrimitiveCorridorFrameData
public import GeneralMultibrot.ActualPrimitiveRecoveredFrameBoundsInherited
public import GeneralMultibrot.ActualPrimitivePhysicalFrameAdapter
public import GeneralMultibrot.ActualPrimitiveOriginalMarkedFrameHybrid
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas GeneralMultibrot.ActualPrimitiveCommonCopyCorridorFrameAtlas
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveDegreeOnlyRecoveredFrameLimit GeneralMultibrot.ActualPrimitiveRecoveredFrameBoundsInherited
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits GeneralMultibrot.ActualPrimitiveCommonCopyCorridorJetAtlas
open GeneralMultibrot.ActualPrimitiveCommonCopyCorridorJetAtlasOperatingRadius
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetRadiusShrink
namespace GeneralMultibrot.ActualPrimitiveUniversalCopyCorridorJetAtlasOperatingRadius
set_option maxHeartbeats 2800000

theorem actual_universal_copy_local_corridor_jet_atlas_operating_radius {d:ℕ}(hd:2≤d)
    {b B C ρ:ℝ}(hb:0<b)(hB:0<B)(hC:0≤C)(hρ:0≤ρ)(hρ1:ρ<1)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀u∈Y,u∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d u b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    (floor:ℝ)(y:ℂ)(hy0:y≠0)(Good:CopyCorridorRoomChart d hd→Prop)
    (hRadius:∀X:CopyCorridorRoomChart d hd,X.a=y→
      (deriv X.frame.source.φ 0)^d=X.frame.ω*deriv X.frame.target.φ 0→∃r:ℝ,∃hr:0<r,∃hle:r≤X.model.R,Good (shrinkCopyCorridorChart X r hr hle)):
    ∃ε>0,∃S:Finset {X:JetChart d hd//X.a=y∧floor<X.cap∧Good X.toCopyCorridorRoomChart},∀j:CorridorFrame d Y b B C ρ,dist j.a y<ε→
      ∃X∈S,JetCorridorFits j.L X.val:=by
  exact actual_common_copy_corridor_finite_jet_frame_atlas_operating_radius hd hb hB hC hρ hρ1 floor
    (fun j:CorridorFrame d Y b B C ρ=>j.L) (fun j=>j.zero) (fun j=>j.fLo) (fun j=>j.fHi)
    (fun j=>j.gLo) (fun j=>j.gHi) (fun j=>j.critical) (fun j=>j.nest) (fun j=>j.jet)
    hY hYM hClass (fun j=>j.label) (fun j=>j.J) (fun j=>j.β) (fun j=>j.qc) (fun j=>j.center)
    (fun j=>j.img) (fun j=>j.O) (fun j=>j.Oopen) (fun j=>j.core) (fun j=>j.conj) (fun j=>j.ae) y hy0 Good hRadius


end GeneralMultibrot.ActualPrimitiveUniversalCopyCorridorJetAtlasOperatingRadius
