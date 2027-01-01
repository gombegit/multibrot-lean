/-  Coherent actual MarkedSystem for EVERY shifted AL model stage
k=n+1, including the possible first period two. The same selected
systems are retained for GR, the AL/H4 record geometry, and B13
metric tower construction. No width or arbitrary independent M
selection is an input. -/
module
public import GeneralMultibrot.ActualB13ShiftedModelTowerExactAnchor
public import GeneralMultibrot.ActualALPhysicalMarkedEndSystem
public import GeneralMultibrot.ActualPhaseAFlowerAnnulus
public import GeneralMultibrot.UnboundedEquipotentialRiemann
public import GeneralMultibrot.ActualGRPhaseAAlignment
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualALBoundedModelCellTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseAFlowerAnnulus GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.UnboundedEquipotentialRiemann GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualGRStageSemicontinuity GeneralMultibrot.ActualGRPhaseAAlignment
open GeneralMultibrot.ActualGRExponentialPeripheralWidth
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5000000

theorem actual_shifted_model_period_two {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (T:BoundedTower hd E c b)(n:ℕ):2≤towerPeriod 1 T.relative (n+1):=by
  induction n with
  | zero=>simpa[towerPeriod] using (T.bound 0).1
  | succ n ih=>
    rw[towerPeriod]
    exact ih.trans (Nat.le_mul_of_pos_right _ (by have:2≤T.relative (n+1):=(T.bound (n+1)).1;omega))

abbrev ShiftedModelMarkedSystem {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {T:BoundedTower hd E c b}(S:∀n,ControlledStage T n)(n:ℕ):=
  MarkedSystem {z:ℂ|greenPotential d c z<1}
    (actualFlower (p:=towerPeriod 1 T.relative (n+1)) (q:=T.relative (n+1)) (S (n+1)).P.L)

theorem actual_shifted_model_marked_system {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (T:BoundedTower hd E c b)(hE:∀z,E.chart z=parameterPhi d hd z)(hc:c∈RepellingInfinite d)
    (S:∀n,ControlledStage T n)(A:∀n,CellStateAt S 1 n)
    (hNext:∀n,(A (n+1)).X=(A n).X∪range
      (fun i:Fin (towerPeriod 1 T.relative (n+1))=>(criticalIter d c)^[i.val] (A (n+1)).y))
    (n:ℕ):Nonempty (ShiftedModelMarkedSystem S n):=by
  classical
  let p:=towerPeriod 1 T.relative (n+1)
  let q:=T.relative (n+1)
  let K:=actualFlower (p:=p) (q:=q) (S (n+1)).P.L
  let X:=(A n).X
  let y:=(A (n+1)).y
  let N:CellSystem hd c 1 (S (n+1)).P.L
      (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)):=(hNext n) ▸ (A (n+1)).cell
  have hp:2≤p:=actual_shifted_model_period_two T n
  have hq:2≤q:=(T.bound (n+1)).1
  have hSub:littleFill (S (n+1)).P.L⊆littleFill (S n).P.L:=by
    rw[(S (n+1)).fill,(S n).fill]
    exact T.zero_nested hE (Nat.le_succ n)
  have hGeo(i:Fin p):=actual_state_next_flowers hd hq hc (A (n+1)).per one_pos
    (S n).P.L (S (n+1)).P.L (S n).geom (S (n+1)).geom (A n).cell N hSub i
  have hFull(i:Fin p):=actual_state_next_flower_full hd hq hc (A (n+1)).per
    (S n).P.L (S (n+1)).P.L (S n).geom (S (n+1)).geom (A n).cell N hSub i
  have hGlob(i:Fin p):K i⊆filledJuliaSet d c:=by
    intro z hz
    obtain ⟨j,w,hw,rfl⟩:=mem_iUnion.1 hz
    have hK:w∈filledJuliaSet d c:=littleCycle_subset_filled (Nat.mul_pos (by omega) (by omega)) (S (n+1)).P.L
      (mem_littleCycle.2 ⟨0,Nat.mul_pos (by omega : 0<p) (by omega : 0<q),w,hw,by simp⟩)
    have hf:MapsTo (criticalIter d c) (filledJuliaSet d c) (filledJuliaSet d c):=fun z hz=>by
      rwa[←preimage_filledJuliaSet hd c] at hz
    exact (hf.iterate _) hK
  obtain ⟨hU,hUs,hUb⟩:=actual_green_sublevel_properties hd hc.1 (show (0:ℝ)<1 from one_pos)
  have hK:PhysicalHoles {z:ℂ|greenPotential d c z<1} K:=
    ⟨hp,hU,fun i=>(hGeo i).1,
      fun i z hz=>by change greenPotential d c z<1;rw[greenPotential_zero_of_mem_filled hd (hGlob i hz)];exact one_pos,
      fun i j hne=>((A n).cell.disjoint hne).mono (hGeo i).2.2.2.2.2.2 (hGeo j).2.2.2.2.2.2⟩
  exact actual_AL_physical_marked_end_system hK hUb hUs
    (fun i=>(hGeo i).2.1) (fun i=>(hFull i).1) (fun i=>(hFull i).2)

noncomputable def actualChooseShiftedModelMarkedSystems {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (T:BoundedTower hd E c b)(hE:∀z,E.chart z=parameterPhi d hd z)(hc:c∈RepellingInfinite d)
    (S:∀n,ControlledStage T n)(A:∀n,CellStateAt S 1 n)
    (hNext:∀n,(A (n+1)).X=(A n).X∪range
      (fun i:Fin (towerPeriod 1 T.relative (n+1))=>(criticalIter d c)^[i.val] (A (n+1)).y)):
    ∀n,ShiftedModelMarkedSystem S n:=
  fun n=>Classical.choice (actual_shifted_model_marked_system T hE hc S A hNext n)

def actualShiftedModelCentralIndex {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (T:BoundedTower hd E c b)(n:ℕ):Fin (towerPeriod 1 T.relative (n+1)):=
  ⟨towerPeriod 1 T.relative (n+1)-1,by have:=actual_shifted_model_period_two T n;omega⟩

def actualShiftedModelWidth {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {T:BoundedTower hd E c b}{S:∀n,ControlledStage T n}
    (M:∀n,ShiftedModelMarkedSystem S n)(n:ℕ):ℝ:=
  ((M n).h (some (actualShiftedModelCentralIndex T n)))⁻¹

theorem actual_shifted_model_width_nonnegative {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {T:BoundedTower hd E c b}{S:∀n,ControlledStage T n}(M:∀n,ShiftedModelMarkedSystem S n)(n:ℕ):
    0≤actualShiftedModelWidth M n:=
  (inv_pos.mpr ((M n).Uend (actualShiftedModelCentralIndex T n)).af.h_pos).le

end GeneralMultibrot.ActualNormalizedFilledEnd
