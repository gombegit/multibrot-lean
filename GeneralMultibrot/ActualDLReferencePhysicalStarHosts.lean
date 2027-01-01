/- Actual standard star intersects an old physical host in exactly
its single genuine annular sector. Consequence needed by the
selected-star reference lift: no arbitrary disconnected host
intersection premise in the physical geometry. -/
module
public import GeneralMultibrot.ActualPhaseAStarPathClassification
public import GeneralMultibrot.ActualDLReferenceStarConnectors

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAFlowerAnnulus
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualCutCellSetup
open GeneralMultibrot.ActualPhaseAStarPathClassification GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.ActualAnnularOrderedGateCuts
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000

/-- Exact star-host intersection with its actual marked sector. -/
theorem actual_H4_star_host_sector_exact {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{X:Set ℂ}
    {Lold:LittleReturn d c p}{Lnew:LittleReturn d c (p*q)}
    (St:CellSystem hd c H Lold X)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (St.sample i)) (actualFlower Lnew i) H)
    {x:↥X}{i:Fin p}{j:Fin (B i).m}(hj:((B i).b j:ℂ)=x.1):
    actualStarDisk St B x∩(cell d hd c X H (St.sample i)\actualFlower Lnew i)=(B i).sector j:=by
  ext z
  constructor
  · intro hz
    obtain ⟨k,hk,hz'⟩:=actual_star_point_host_sector St B hz.1 hz.2.1
    have he:k=j:=(B i).b.injective (Subtype.ext (hk.trans hj.symm))
    exact he ▸ hz'
  · intro hz
    refine ⟨Or.inr (mem_iUnion₂.2 ⟨i,j,mem_iUnion.2 ⟨hj,hz⟩⟩),?_⟩
    obtain ⟨w,hw,rfl⟩:=hz
    exact (B i).ann.maps hw.1

/-- The single true host-star intersection is simply connected
and therefore preconnected, as required for exact sheet matching. -/
theorem actual_H4_star_host_preconnected {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{X:Set ℂ}
    {Lold:LittleReturn d c p}{Lnew:LittleReturn d c (p*q)}
    (St:CellSystem hd c H Lold X)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (St.sample i)) (actualFlower Lnew i) H)
    {x:↥X}{i:Fin p}{j:Fin (B i).m}(hj:((B i).b j:ℂ)=x.1):
    IsPreconnected (actualStarDisk St B x∩(cell d hd c X H (St.sample i)\actualFlower Lnew i)):=by
  rw [actual_H4_star_host_sector_exact St B hj]
  exact ((B i).sectorSC j).isPathConnected.isConnected.isPreconnected

end GeneralMultibrot.ActualDLRealAttachment
