/-  The literal coherent shifted marked width family satisfies the
global inner lower scale at every sufficiently late record (n≥1).
The first possible period-two system remains genuine but needs no
three-or-more-phase estimate. -/
module
public import GeneralMultibrot.ActualB13GlobalRecordLowerScales
public import GeneralMultibrot.ActualB13CoherentShiftedMarkedSystems
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualALBoundedModelCellTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

theorem actual_shifted_record_global_lower_scales {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (T:BoundedTower hd E c b)(hE:∀z,E.chart z=parameterPhi d hd z)(hc:c∈RepellingInfinite d)
    (S:∀n,ControlledStage T n)(A:∀n,CellStateAt S 1 n)
    (hNext:∀n,(A (n+1)).X=(A n).X∪range
      (fun i:Fin (towerPeriod 1 T.relative (n+1))=>(criticalIter d c)^[i.val] (A (n+1)).y))
    (M:∀n,ShiftedModelMarkedSystem S n)(n:ℕ)(hn:0<n):
    ∀i:Fin (towerPeriod 1 T.relative (n+1)),
      actualShiftedModelWidth M n/(d:ℝ)≤((M n).h (some i))⁻¹:=by
  let p:=towerPeriod 1 T.relative (n+1)
  let q:=T.relative (n+1)
  have hp:3≤p:=by
    obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
    dsimp[p]
    rw[towerPeriod]
    have h₁:2≤towerPeriod 1 T.relative (m+1):=actual_shifted_model_period_two T m
    have h₂:2≤T.relative (m+1):=(T.bound (m+1)).1
    exact (show 3≤2*2 by norm_num).trans (Nat.mul_le_mul h₁ h₂)
  have hq:2≤q:=(T.bound (n+1)).1
  let N:CellSystem hd c 1 (S (n+1)).P.L
      ((A n).X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] (A (n+1)).y)):=
    (hNext n) ▸ (A (n+1)).cell
  have hSub:littleFill (S (n+1)).P.L⊆littleFill (S n).P.L:=by
    rw[(S (n+1)).fill,(S n).fill]
    exact T.zero_nested hE (Nat.le_succ n)
  exact actual_global_record_all_widths_ge_central_div_d hd hp hq hc (A (n+1)).per
    (S n).P.L (S (n+1)).P.L (S n).geom (S (n+1)).geom (A n).cell N hSub (M n)

end GeneralMultibrot.ActualNormalizedFilledEnd
