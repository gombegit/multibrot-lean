/- Exact physical AL stage and complete marked registry at every
admissible relative depth of the same normalized bounded model.
All phase and mark geometry comes from its actual coherent
physical CellSystem tower, not separately chosen state data. -/
module
public import GeneralMultibrot.ActualALBoundedModelCellTower
public import GeneralMultibrot.ActualALStageRegistry
@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualALStageFineSetup
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualALStageRegistry
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
noncomputable section
namespace GeneralMultibrot.ActualALModelStageRegistry
set_option maxHeartbeats 2600000

theorem actual_model_stage_fine_setup {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (T:BoundedTower hd E c b)(hE:∀c,E.chart c=parameterPhi d hd c)
    (hc:c∈RepellingInfinite d){H:ℝ}(hH:0<H)
    (S:∀i,ControlledStage T i)(A:∀i,CellStateAt S H i)
    (hX:∀i,(A (i+1)).X=(A i).X∪range
      (fun j:Fin (towerPeriod 1 T.relative (i+1))=>(criticalIter d c)^[j.val] (A (i+1)).y))
    (i:ℕ)(hp:3≤towerPeriod 1 T.relative (i+1)):
    let p:=towerPeriod 1 T.relative (i+1)
    let q:=T.relative (i+1)
    let L:LittleReturn d c (p*q):=(S (i+1)).P.L
    ∃N:CellSystem hd c H L ((A i).X∪range
      (fun j:Fin p=>(criticalIter d c)^[j.val] (A (i+1)).y)),
      Nonempty (StageStep hd c H L N.y ⟨p-1,by dsimp[p];omega⟩):=by
  intro p q L
  let Lold:LittleReturn d c p:=(S i).P.L
  let N:CellSystem hd c H L ((A i).X∪range
      (fun j:Fin p=>(criticalIter d c)^[j.val] (A (i+1)).y)):=(hX i) ▸ (A (i+1)).cell
  have hSub:littleFill L⊆littleFill Lold:=by
    change littleFill (S (i+1)).P.L⊆littleFill (S i).P.L
    rw[(S (i+1)).fill,(S i).fill];exact T.zero_nested hE (Nat.le_succ i)
  exact ⟨N,actual_AL_stage_fine_setup hd (T.bound (i+1)).1 hp hc (A (i+1)).per hH
    Lold L (S i).geom (S (i+1)).geom (A i).cell N hSub⟩

end GeneralMultibrot.ActualALModelStageRegistry
