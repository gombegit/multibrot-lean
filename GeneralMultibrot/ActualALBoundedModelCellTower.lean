/- Every stage of a genuine bounded normalized satellite model
has its exact complete recursive physical CellSystem. The
actual stage zero survivor supplies a marked return; its own
true controlled local model transports the next actual child,
and the checked Phase A state base/step then constructs all
cells and old marked stars, without a separate state premise. -/
module
public import GeneralMultibrot.ActualGRArbitraryBaseTower
public import GeneralMultibrot.ActualPhaseAStateBase
public import GeneralMultibrot.ActualPhaseAStateStep
public import GeneralMultibrot.ActualGRForwardNestedReturn
@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryBaseTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualGRStageSemicontinuity GeneralMultibrot.ActualGRStageZeroAnchors
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualGRLocalControlledReturn
open GeneralMultibrot.ActualGRForwardNestedReturn GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAStateBase GeneralMultibrot.ActualPhaseAStateStep
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualALBoundedModelCellTower
set_option maxHeartbeats 3300000

structure ControlledStage {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (T:BoundedTower hd E c b)(i:ℕ) where
  P:MarkedReturnData d (towerPeriod 1 T.relative (i+1)) c
  fill:littleFill P.L=T.zero i
  a:ℂ
  J:ℂ≃ₜℂ
  hybrid:HybridGeom (a:=a) P.L J P.L.U
  divider:ℂ
  divMem:divider∈littleFill P.L
  divPer:ExactPeriodicPoint d c divider (towerPeriod 1 T.relative i)
  A:ℝ
  B:ℝ
  A_mem:A∈landingAngles d hd c divider
  B_mem:B∈landingAngles d hd c divider
  distinct:phaseAngle A≠phaseAngle B
  fixed:(phaseAngle A)^(d^(towerPeriod 1 T.relative (i+1)))=phaseAngle A
  minimal:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→towerPeriod 1 T.relative (i+1)≤j

def ControlledStage.geom {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {T:BoundedTower hd E c b}{i:ℕ}(A:ControlledStage T i):ReturnGeom A.P.L:=
  ⟨A.P.component,A.P.connected,A.P.bounded,A.P.full,A.P.skip,A.P.zero⟩

theorem actual_controlled_stage {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (T:BoundedTower hd E c b)(hE:∀c,E.chart c=parameterPhi d hd c)(i:ℕ):
    Nonempty (ControlledStage T i):=by
  have hp:∀i,T.period i=towerPeriod 1 T.relative i:=by
    intro i
    induction i with
    | zero=>exact T.first
    | succ i ih=>rw[T.next i,ih,towerPeriod]
  let S:Stage hd E c (towerPeriod 1 T.relative i) (T.relative i):=hp i ▸ T.S i
  obtain ⟨R,hR,x,hx,hPer,A,B,hA,hB,hNe,hAP,hAM⟩:=actual_stage_zero_return_divider hd E hE S
  have hFill:littleFill R.L=T.zero i:=hR.trans (stage_cast_parent_survivor_eq (hp i) (T.S i))
  have hPos:0<towerPeriod 1 T.relative (i+1):=by rw[←hp];exact T.period_pos _
  obtain ⟨Δ,hΔ,⟨G⟩⟩:=actual_pointwise_global_return hd hPos R
  let P:=G.R
  have hGeom:HybridGeom (a:=G.a) P.L G.J P.L.U:=⟨G.aM,G.zero,G.J.continuous.continuousOn,
    G.J.injective.injOn,fun W hW _=>G.J.isOpenMap _ hW,P.L.Uopen,littleFill_subset_U P.L,subset_rfl,
    G.conjugacy,by rw[G.fillEq];exact G.fillImage⟩
  exact ⟨⟨P,G.fillEq.trans hFill,G.a,G.J,hGeom,x,G.fillEq.symm▸hx,hPer,A,B,hA,hB,hNe,hAP,hAM⟩⟩

structure CellStateAt {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {T:BoundedTower hd E c b}(S:∀i,ControlledStage T i)(H:ℝ)(i:ℕ) where
  X:Set ℂ
  y:ℂ
  per:ExactPeriodicPoint d c y (towerPeriod 1 T.relative i)
  cell:CellSystem hd c H (S i).P.L X

theorem actual_cell_state_base {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {T:BoundedTower hd E c b}(hc:c∈RepellingInfinite d){H:ℝ}(hH:0<H)
    (S:∀i,ControlledStage T i):
    ∃A:CellStateAt S H 0,A.X={A.y}:=by
  let R:=S 0
  obtain ⟨y,hy,⟨C⟩⟩:=actual_phaseA_state_base_aux hd (T.bound 0).1 hc R.divPer hH R.P.L R.geom R.divMem
    R.A_mem R.B_mem R.distinct R.fixed R.minimal
  exact ⟨⟨{y},y,hy,C⟩,rfl⟩

theorem actual_cell_state_succ {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {T:BoundedTower hd E c b}(hE:∀c,E.chart c=parameterPhi d hd c)
    (hc:c∈RepellingInfinite d){H:ℝ}(hH:0<H)
    (S:∀i,ControlledStage T i)(i:ℕ)(A:CellStateAt S H i):
    ∃B:CellStateAt S H (i+1),
      B.X=A.X∪range (fun j:Fin (towerPeriod 1 T.relative (i+1))=>(criticalIter d c)^[j.val] B.y):=by
  let old:=S i
  let child:=S (i+1)
  let p:=towerPeriod 1 T.relative (i+1)
  let q:=T.relative (i+1)
  have hSub:littleFill child.P.L⊆littleFill old.P.L:=by
    rw[child.fill,old.fill];exact T.zero_nested hE (Nat.le_succ i)
  have hp:0<p:=child.divPer.1
  have hq:2≤q:=(T.bound (i+1)).1
  obtain ⟨R,hR⟩:=actual_forward_nested_little_return hd hp (show 0<q by omega)
    old.P child.P hSub old.J old.hybrid.zero old.hybrid.conj
  obtain ⟨y,hy,⟨B⟩⟩:=actual_phaseA_state_step hd hq hc child.divPer hH old.P.L child.P.L R.L
    old.geom child.geom A.cell hSub child.divMem old.hybrid hR.symm child.A_mem child.B_mem child.distinct child.fixed child.minimal
  exact ⟨⟨_,y,hy,B⟩,rfl⟩

/-- All exact physical Stage states in one chosen coherent tower;
the old marks are the literal union of previous actual stars. -/
theorem actual_bounded_model_cell_tower {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (T:BoundedTower hd E c b)(hE:∀c,E.chart c=parameterPhi d hd c)
    (hc:c∈RepellingInfinite d){H:ℝ}(hH:0<H):
    ∃S:∀i,ControlledStage T i,∃A:∀i,CellStateAt S H i,
      (A 0).X={(A 0).y} ∧ ∀i,(A (i+1)).X=(A i).X∪range
        (fun j:Fin (towerPeriod 1 T.relative (i+1))=>(criticalIter d c)^[j.val] (A (i+1)).y):=by
  classical
  let S:∀i,ControlledStage T i:=fun i=>Classical.choice (actual_controlled_stage T hE i)
  let base:=Classical.choose (actual_cell_state_base hc hH S)
  let next:(i:ℕ)→CellStateAt S H i→CellStateAt S H (i+1):=
    fun i A=>Classical.choose (actual_cell_state_succ hE hc hH S i A)
  let A:(i:ℕ)→CellStateAt S H i:=fun i=>Nat.rec base next i
  refine ⟨S,A,?_,fun i=>?_⟩
  · exact Classical.choose_spec (actual_cell_state_base hc hH S)
  · exact Classical.choose_spec (actual_cell_state_succ hE hc hH S i (A i))

end GeneralMultibrot.ActualALBoundedModelCellTower
