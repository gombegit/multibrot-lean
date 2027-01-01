/- The selected CellSystem characteristic gap belongs to its
SAME actual physical Stage (not independently chosen angles).
The actual lower-period critical-value anchor is unique in
the same exact filled return; the Stage characteristic sector
and the CellSystem critical-value gap contain the same c.
True sector exclusion and NextGap force the exact two
endpoints up to one integer, including valence two. -/
module
public import GeneralMultibrot.ActualB13StageUniqueLowerAnchor
public import GeneralMultibrot.ActualCriticalGapAncestor
public import GeneralMultibrot.ActualPhaseANestedRefinement
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCriticalGapAncestor GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_cell_gap_same_physical_stage {d p q:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c:ℂ}(S:Stage hd E c p q)(L:LittleReturn d c (p*q))
    (hFill:littleFill L=stageZeroSurvivor S c){H:ℝ}{X:Set ℂ}
    (C:CellSystem hd c H L X):
    C.y=S.x∧∃k:ℤ,C.A=S.A+k∧C.B=S.B+k:=by
  have hy:=actual_cell_value_anchor_of_same_stage hd E hE S L hFill C
  refine ⟨hy,?_⟩
  have hG:NextGap (landingAngles d hd c S.x) C.A C.B:=hy ▸ C.gap
  have hCrit:c∈gapSector hd c S.x C.A C.B:=by
    rw[←hy]
    exact C.valueIn
  obtain ⟨x,hx,hxR,hxA,hxB,_,hC,hEx,hAvoid⟩:=S.mark hE S.aM S.aWake
  have he:x=S.x:=tendsto_nhds_unique hxA S.aLeft
  subst x
  obtain ⟨l,hL,hR⟩:=actual_critical_gap_angle_contains hd S.aM S.AB S.B1
    hG.2.2.1 C.gapWidth S.aLeft S.aRight hG.1 hG.2.1 hC hCrit
    (hAvoid 0 C.A (by simpa[orbitPoint] using hG.1)) (hAvoid 0 C.B (by simpa[orbitPoint] using hG.2.1))
    (fun j=>hEx 0 _ (by simpa[orbitPoint] using landingAngles_add_int hG.1 j))
    (fun j=>hEx 0 _ (by simpa[orbitPoint] using landingAngles_add_int hG.2.1 j))
  have hG':NextGap (landingAngles d hd c S.x) (C.A+l) (C.B+l):=
    nextGap_shift (fun _ ha n=>landingAngles_add_int ha n) hG l
  have hA:C.A+(l:ℝ)=S.A:=by
    apply le_antisymm hL
    by_contra! h
    exact hG'.2.2.2.2 S.A S.aLeft ⟨h,S.AB.trans_le hR⟩
  have hB:C.B+(l:ℝ)=S.B:=by
    apply le_antisymm ?_ hR
    by_contra! h
    exact hG'.2.2.2.2 S.B S.aRight ⟨hL.trans_lt S.AB,h⟩
  exact ⟨-l,by push_cast;linarith,by push_cast;linarith⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
