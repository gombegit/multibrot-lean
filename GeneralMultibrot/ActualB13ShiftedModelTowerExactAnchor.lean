/-  Transfer exact same-cell anchor equalities from chosen AL
states into the shifted metric tower. No additional choice of
a physical CellSystem is made. -/
module
public import GeneralMultibrot.ActualB13ShiftedModelTower
public import GeneralMultibrot.ActualALBoundedModelCellTowerExactAnchor
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3900000

theorem actual_metric_tower_from_same_AL_stages_exact_anchor {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (T:BoundedTower hd E c b)(hE:∀z,E.chart z=parameterPhi d hd z)
    (S:∀n,ControlledStage T n)(A:∀n,CellStateAt S 1 n)
    (hBase:(A 0).X={(A 0).y})
    (hY:∀n,(A n).cell.y=(A n).y)
    (hNext:∀n,(A (n+1)).X=(A n).X∪range
      (fun i:Fin (towerPeriod 1 T.relative (n+1))=>(criticalIter d c)^[i.val] (A (n+1)).y))
    {B:ℝ}
    (M:∀n,MarkedSystem {z:ℂ|greenPotential d c z<1}
      (actualFlower (p:=towerPeriod 1 T.relative (n+1)) (q:=T.relative (n+1)) (S (n+1)).P.L))
    (hWidth:∀n,((M n).h (some ⟨towerPeriod 1 T.relative (n+1)-1,
      by have h:0<towerPeriod 1 T.relative (n+1):=(A (n+1)).per.1;omega⟩))⁻¹≤B):
    ∃V:Tower hd c b B,
      V.p₀=T.relative 0∧V.q=(fun n=>T.relative (n+1))∧V.X₀=(A 0).X∧
      V.X₀={(V.cell 0).y}∧
      (∀n,V.y n=(V.cell (n+1)).y)∧
      (∀n,V.y n=(A (n+1)).y)∧
      (∀n,littleFill (V.L n)=T.zero n)∧
      (∀n,HEq (V.cell n) (A n).cell)∧
      ∃hp:∀n,V.p n=towerPeriod 1 T.relative (n+1),
        (∀n i,V.K n i=actualFlower (p:=towerPeriod 1 T.relative (n+1)) (q:=T.relative (n+1))
          (S (n+1)).P.L (Fin.cast (hp n) i))∧
        (∀n i,V.P n (V.idx n i)=(M n).P (some (Fin.cast (hp n) i)))∧
        (∀n i,V.h n (V.idx n i)=(M n).h (some (Fin.cast (hp n) i))):=by
  obtain ⟨V,hP,hq,hX,hy,hFill,hC,hCell,hrest⟩:=actual_metric_tower_from_same_AL_stages_with_cell_anchors T hE S A hNext M hWidth
  have hCeq(n:ℕ):(V.cell n).y=(A n).y:=(hCell n).trans (hY n)
  exact ⟨V,hP,hq,hX,hX.trans (hBase.trans (congrArg (fun y:ℂ=>({y}:Set ℂ)) (hCeq 0).symm)),
    fun n=>(hy n).trans (hCeq (n+1)).symm,hy,hFill,hC,hrest⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
