/- The six physical source/target/earlier sets of the chosen
actual native stage packet have a genuine common bounded
ambient ball. All auxiliary one-hole rings for the projected
square are chosen within it, preserving the existing actual
Aprev/NativeReturn pair. No boundedness or whole-host
containment of an arbitrary marked canonical strip is assumed. -/
module
public import GeneralMultibrot.ActualB13H4SelectedNativeStagePacket
public import GeneralMultibrot.ActualDLH4CommonAmbientRings
public import GeneralMultibrot.ActualALConcreteDepthModelRoutes
public import GeneralMultibrot.UnboundedEquipotentialRiemann
public import GeneralMultibrot.ParameterRaysCore
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric Bornology
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualFineIslandComponentChain GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.UnboundedEquipotentialRiemann GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_H4_selected_common_ambient_from_stage
    {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    {X:ActualRecordPhysicalProfile T M}{j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}
    (Sel:ActualFixedLagSelectedRecord X j i Par)(hc:c∈RepellingInfinite d)
    (s:ℕ)(Fine:RelativeFineTimeData Sel.A Sel.Rel (s*towerPeriod 1 Sel.T'.relative (i+1)))
    (k:Fin (towerPeriod 1 Sel.T'.relative (i+1)))(ν:Fin Fine.P.m)
    (r:Fin (towerPeriod 1 T.q (j+i+1)))
    (Aprev:let Gp:=X.G (j+i)
      let F:= (criticalIter d c)^[towerPeriod 1 T.q (j+i+2)*s]
      FilledEnd (F⁻¹'flowerComplement Gp.R.L 1)
        (connectedComponentIn (F⁻¹'actualFlower Gp.R.L r) ((criticalIter d c)^[r.val] Gp.y)))
    (hEB:Fine.P.D ν⊆connectedComponentIn
      (((criticalIter d c)^[towerPeriod 1 T.q (j+i+2)*s])⁻¹'actualFlower (X.G (j+i)).R.L r)
      ((criticalIter d c)^[r.val] (X.G (j+i)).y)):
    let tLag:=s*towerPeriod 1 Sel.T'.relative (i+1)
    let Gp:=X.G (j+i)
    let F:=(criticalIter d c)^[towerPeriod 1 T.q (j+i+2)*s]
    let L₀:={z:ℂ|greenPotential d c z<1}
    let YR:=(X.G j).Y L₀ tLag
    let KR:=(X.G j).K tLag
    let YT:=(X.G j).Y L₀ 0
    let KT:=(X.G j).K 0
    let YA:=F⁻¹'flowerComplement Gp.R.L 1
    let KA:=connectedComponentIn (F⁻¹'actualFlower Gp.R.L r) ((criticalIter d c)^[r.val] Gp.y)
    let B:=relativeCoarsePhysical Sel.A Sel.Rel k
    let Ephys:=Fine.P.D ν
    Disjoint YR KR∧Disjoint YT KT∧Disjoint YA KA∧
    ∃V:Set ℂ,YR⊆V∧KR⊆V∧YT⊆V∧KT⊆V∧YA⊆V∧KA⊆V∧
      Nonempty (RingCoordinates V B)∧Nonempty (RingCoordinates V Ephys)∧
      Nonempty (RingCoordinates (Sel.A.time.A 0).D ((Sel.A.time.A 0).H ''B))∧
      Nonempty (RingCoordinates (Sel.A.time.A tLag).D ((Sel.A.time.A tLag).H ''Ephys)):=by
  classical
  dsimp only
  let tLag:=s*towerPeriod 1 Sel.T'.relative (i+1)
  let V:={z:ℂ|greenPotential d c z<1}
  let G:=X.G j
  let Gp:=X.G (j+i)
  let t:=towerPeriod 1 T.q (j+i+2)*s
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  let KA:=connectedComponentIn (F⁻¹'actualFlower Gp.R.L r) ((criticalIter d c)^[r.val] Gp.y)
  have hVb:Bornology.IsBounded V:=(actual_green_sublevel_properties hd hc.1 (show (0:ℝ)<1 by norm_num)).2.2
  have hYb(n:ℕ):Bornology.IsBounded (G.Y V n):=
    (iterate_preimage_bounded hd c _ hVb).subset (preimage_mono diff_subset)
  have hYAb:Bornology.IsBounded (F⁻¹'flowerComplement Gp.R.L 1):=by
    have hSub:flowerComplement Gp.R.L 1⊆V:=by
      intro z hz
      simpa[flowerComplement,outer,V,not_le] using hz.1
    exact (iterate_preimage_bounded hd c t hVb).subset (preimage_mono hSub)
  have hx:= (actual_selected_native_earlier_original_time X j i s r).2.1
  have hKA:Bornology.IsBounded KA:=
    (actual_inverse_component_compact_full hd c (Gp.compact r) (Gp.full r) hx).1.isBounded
  have hDisA:Disjoint (F⁻¹'flowerComplement Gp.R.L 1) KA:=by
    refine disjoint_left.2 ?_
    intro z hz hzK
    have he : z ∈ F ⁻¹' actualFlower Gp.R.L r := connectedComponentIn_subset _ _ hzK
    exact hz.2 (mem_iUnion.2 ⟨r,he⟩)
  refine ⟨actual_depth_exterior_disjoint (G:=G) (V:=V) tLag,
    actual_depth_exterior_disjoint (G:=G) (V:=V) 0,hDisA,?_⟩
  exact actual_H4_common_ambient_rings (Sel.A.time.A tLag) (Sel.A.time.A 0) Aprev
    (hYb tLag) (G.K_geometry tLag).1.isBounded (hYb 0) (G.K_geometry 0).1.isBounded
    hYAb hKA (Sel.Rel.marked.coarseSub k) (Fine.P.sub ν)
    (Sel.Rel.marked.coarse.compact k) (Sel.Rel.marked.coarse.conn k)
    (Sel.Rel.marked.coarse.full k) (Sel.Rel.marked.coarse.nontrivial k)
    (Fine.P.compact ν) (Fine.P.conn ν) (Fine.P.full ν) (Fine.P.nontrivial ν)

end GeneralMultibrot.ActualNormalizedFilledEnd
