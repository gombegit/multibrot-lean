/- Genuine domain exclusions for the selected actual H4 target
and source. These are literally their physical marked systems;
the removed coarse and fine holes, base cap disjointness and
start compactness are all obtained before any native winding
comparison. -/
module
public import GeneralMultibrot.ActualB13H4SelectedPrimaryIndexUnique
public import GeneralMultibrot.ActualALConcreteDepthModelRoutes
public import GeneralMultibrot.ParameterRaysCore
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_selected_H4_domain_exclusions
    {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    {X:ActualRecordPhysicalProfile T M}{j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}
    (Sel:ActualFixedLagSelectedRecord X j i Par)
    (t:ℕ)(D:RelativeFineTimeData Sel.A Sel.Rel t)
    (k:Fin (towerPeriod 1 Sel.T'.relative (i+1)))(ν:Fin D.P.m):
    let T₀:=Sel.A.time.A 0
    let R₀:=Sel.A.time.A t
    let Bbase:=relativeCoarsePhysical Sel.A Sel.Rel k
    let Ephys:=D.P.D ν
    let YT:=physicalDomain T₀.D (fun l=>T₀.H ''relativeCoarsePhysical Sel.A Sel.Rel l)
    let YS:=actualSewnFineDomain Sel.A Sel.Rel t D
    Bbase⊆(X.G j).K 0∧IsCompact Bbase∧
    Disjoint ((X.G j).Y {z:ℂ|greenPotential d c z<1} 0) ((X.G j).K 0)∧
    YT⊆T₀.D\T₀.H ''Bbase∧YS⊆R₀.D\R₀.H ''Ephys:=by
  dsimp only
  refine ⟨Sel.Rel.marked.coarseSub k,Sel.Rel.marked.coarse.compact k,?_,?_,?_⟩
  · exact actual_depth_exterior_disjoint (G:=X.G j) (V:={z:ℂ|greenPotential d c z<1}) 0
  · intro z hz
    exact ⟨hz.1,fun hzB=>hz.2 (mem_iUnion.2 ⟨k,hzB⟩)⟩
  · intro z hz
    exact ⟨hz.1,fun hzE=>hz.2 (mem_iUnion.2 ⟨ν,hzE⟩)⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
