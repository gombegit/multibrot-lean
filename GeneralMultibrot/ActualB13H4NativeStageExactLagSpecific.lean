/- Actual selected earlier native stage, indexed by the same
LagSpecific near hole (not by a newly labelled fine component).
The whole near original flower in both selected fine components
and their true disjointness force literal equality of indices. -/
module
public import GeneralMultibrot.ActualB13H4LagSpecific
public import GeneralMultibrot.ActualB13H4SelectedNativeStagePacket
public import GeneralMultibrot.ActualB13H4SelectedOriginalPhaseExact
public import GeneralMultibrot.ActualB13SelectedRecordPrimaryFineGap
public import GeneralMultibrot.ActualB13H4SelectedReferenceInputs
public import GeneralMultibrot.ActualPhaseAGlobalStarWidths
public import GeneralMultibrot.ActualFineIslandComponentChain
public import GeneralMultibrot.ActualPeriodicPhysicalEndTower
public import GeneralMultibrot.ActualPhaseAFinePeriodicDegree
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex unitInterval
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLUniformPhysicalRegistrySize GeneralMultibrot.ActualDLContextFatBundle
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualALRetainedTransverseMass
open GeneralMultibrot.ActualPhaseAGlobalStarWidths (flowerComplement)
open GeneralMultibrot.ActualFineIslandComponentChain (actual_cycle_iterate_maps)
open GeneralMultibrot.ActualPeriodicPhysicalEndTower (actual_full_cycle_iterate_return)
open GeneralMultibrot.ActualPhaseAFinePeriodicDegree (actual_finRotate_full_cycle)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option autoImplicit false
set_option maxHeartbeats 5200000

variable {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    {X:ActualRecordPhysicalProfile T M}{j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}
    (Sel:ActualFixedLagSelectedRecord X j i Par)
local notation "R" => Sel.selection
local notation "p" => towerPeriod 1 Sel.T'.relative (i+1)
local notation "l" => Par.S*p
local notation "k" => Sel.selection.selected.k
local notation "TL" => transverse Sel.selection.selected.Ret k
variable [NeZero (towerPeriod 1 Sel.T'.relative (i+1))]
variable (s:ℕ)(ht:s*(towerPeriod 1 Sel.T'.relative (i+1))≤(Par.S*(towerPeriod 1 Sel.T'.relative (i+1))))
    (Tst:ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s*(towerPeriod 1 Sel.T'.relative (i+1))) ht (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x s)
    (Gap:∀x:(transverse Sel.selection.selected.Ret Sel.selection.selected.k),ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s*(towerPeriod 1 Sel.T'.relative (i+1))) ht (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x Tst
        ⟨((Sel.selection.selected.k),x.val),((Sel.selection).selected.sub x.property).1.1⟩)
    (Ls:ActualH4LagSpecific Sel s ht Tst Gap)
local notation "Gp" => X.G (j+i)
local notation "Gn" => X.G (j+i+1)
local notation "Ga" => X.G (j+i+2)
local notation "t" => towerPeriod 1 T.q (j+i+2)*s
local notation "f" => (criticalIter d c)^[t]
local notation "W" => max (actualShiftedModelWidth M (j+i)+actualShiftedModelWidth M j) (actualShiftedModelWidth M (j+i+2))
local notation "knear" => Sel.selection.selected.Ref.ref.Dmod.arc.e
local notation "Kb" => relativeCoarsePhysical Sel.A Sel.Rel
local notation "Ephys" => Tst.S.P.D Ls.lo

structure ActualH4NativeStageExact where
  phase:Fin (towerPeriod 1 T.q (j+i+2))
  phaseExact:phase.val=(Sel.Rel.packet.r knear).val
  baseEq:Kb knear=actualFlower (Gn).R.L phase
  parent:Fin (towerPeriod 1 T.q (j+i+1))
  parentIn:actualFlower (Gn).R.L phase⊆actualFlower (Gp).R.L parent
  root: f ((criticalIter d c)^[parent.val] (Gp).y)∈actualFlower (Gp).R.L parent
  Aprev:FilledEnd (f⁻¹'flowerComplement (Gp).R.L 1)
    (connectedComponentIn (f⁻¹'actualFlower (Gp).R.L parent) ((criticalIter d c)^[parent.val] (Gp).y))
  Ret:MarkedReturn Aprev (X.marked (j+i) parent) f (d^(s*T.q (j+i+1)))
  fineIndex:Tst.S.P.index Ls.lo=knear
  baseIn:Kb knear⊆Ephys
  fineIn:Ephys⊆connectedComponentIn (f⁻¹'actualFlower (Gp).R.L parent) ((criticalIter d c)^[parent.val] (Gp).y)
  fineEq:Ephys=connectedComponentIn (f⁻¹'actualFlower (Gn).R.L phase) ((criticalIter d c)^[phase.val] (Gn).y)
  fineCompact:IsCompact Ephys
  fineConn:IsPreconnected Ephys
  fineFilter:physicalF (Sel.A.time.A (s*p)).D (actualSewnFineHole Sel.A Sel.Rel (s*p) Tst.S) (some Ls.lo)=
    𝓝ˢ ((Sel.A.time.A (s*p)).H ''Ephys)
  old:RingCoordinates Aprev.D (Aprev.H ''actualFlower (Gn).R.L phase)
  oldBound:old.h⁻¹≤(degreeMax d b:ℝ)*W
  prevBound:((X.marked (j+i) parent).h)⁻¹≤W
  nextBound:((X.marked (j+i+2) (Ga).center).h)⁻¹≤W
  new:RingCoordinates Aprev.D (Aprev.H ''Ephys)
  retNative:NativeReturnData (d:=d) («t»:=t) (e:=d^s) (c:=c) Aprev new old
  Pal:CoherentDoubleSewnPalette (Sel.A.time.A (s*p)) Aprev
    (f⁻¹'{z:ℂ|greenPotential d c z<1}) (f⁻¹'(⋃r,actualFlower (Gp).R.L r))

namespace ActualH4NativeStageExact
def B (St:ActualH4NativeStageExact Sel s ht Tst Gap Ls):Set ℂ:=
  connectedComponentIn (f⁻¹'actualFlower (Gp).R.L St.parent) ((criticalIter d c)^[St.parent.val] (Gp).y)
theorem capEq (St:ActualH4NativeStageExact Sel s ht Tst Gap Ls):
    St.B=connectedComponentIn (f⁻¹'actualFlower (Gp).R.L St.parent) ((criticalIter d c)^[St.parent.val] (Gp).y):=rfl
end ActualH4NativeStageExact

theorem actual_H4_native_stage_exact_lag_specific
    (hED:∀z,E.chart z=parameterPhi d hd z)(hc:c∈RepellingInfinite d)(hb:∀n,T.q n≤b)
    (hδ:0<δ)(hδ':δ<1)(hs:s≤10*b)(hShort:s≤4*T.q (j+i+2)+10):
    Nonempty (ActualH4NativeStageExact Sel s ht Tst Gap Ls):=by
  classical
  obtain ⟨phase,hBaseEq,parent,hParent,Aprev,Ret,ν,hIdx,hBase,hIn,hE,hEc,hEp,hN,
    Aold,hOld,hPrev,hNext,Anew,NR,⟨Pal⟩⟩:=
    actual_H4_selected_native_stage_packet X hED hc hb Sel s hs hShort Tst.S knear
  obtain ⟨lo,hi,hLo,hHi,hRotLo,hRotHi,hLabels⟩:=
    actual_selected_record_primary_fine_gaps Sel (s*p) ht Tst Gap
  obtain ⟨hNon,_⟩:=actual_H4_selected_reference_inputs Sel hδ hδ' (s*p)
  obtain ⟨x,hx⟩:=hNon
  let xx:TL:=⟨x,hx⟩
  have hLoEq:lo=Ls.lo:=((hLabels xx).1.symm.trans (Ls.labels xx).1)
  have hBaseLo:Kb knear⊆Tst.S.P.D Ls.lo:=hLoEq ▸ hLo
  obtain ⟨u,hu⟩:=(Sel.Rel.marked.coarse.nontrivial knear).nonempty
  have hνEq:ν=Ls.lo:=by
    by_contra hne
    exact disjoint_left.1 (Tst.S.P.disjoint hne) (hBase hu) (hBaseLo hu)
  subst ν
  have hPhase:=actual_H4_selected_original_phase_exact Sel knear phase hBaseEq
  let B:=connectedComponentIn (f⁻¹'actualFlower (Gp).R.L parent) ((criticalIter d c)^[parent.val] (Gp).y)
  have hTime:t=(s*T.q (j+i+1))*towerPeriod 1 T.q (j+i+1):=by
    rw[show j+i+2=(j+i+1)+1 by omega,towerPeriod];ring
  have hRoot:f ((criticalIter d c)^[parent.val] (Gp).y)∈actualFlower (Gp).R.L parent:=by
    let n:=towerPeriod 1 T.q (j+i+1)
    let m:=s*T.q (j+i+1)
    have hPhaseR:((finRotate n:Fin n→Fin n)^[t]) parent=parent:=by
      rw[hTime]
      exact actual_full_cycle_iterate_return (finRotate n) (actual_finRotate_full_cycle (Gp).per.1) m parent
    have hMap:MapsTo f (actualFlower (Gp).R.L parent) (actualFlower (Gp).R.L parent):=by
      simpa only[hPhaseR] using actual_cycle_iterate_maps (finRotate n) (actualFlower (Gp).R.L) (Gp).maps t parent
    exact hMap ((Gp).anchor parent)
  exact ⟨⟨phase,hPhase,hBaseEq,parent,hBaseEq ▸ hParent,hRoot,Aprev,Ret,hIdx,hBase,hIn,hE,
    hEc,hEp,hN,Aold,hOld,hPrev,hNext,Anew,NR,Pal⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
