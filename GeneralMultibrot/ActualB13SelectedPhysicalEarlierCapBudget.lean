/-  Exact earlier original phase, true double-sewn cap and fixed
degree-only ring budget for BOTH selected short and long tests.
The previous and next marked systems come from X, with their
original actual global record widths. In particular we retain the
SHARP relative degree d^(s*q_prev); replacing it by d^(10*b²)
can exceed the genuine registry degreeMax for small b. -/
module
public import GeneralMultibrot.ActualB13CompleteRecordAtFixedLag
public import GeneralMultibrot.ActualDLRelativeSelectedEarlier
public import GeneralMultibrot.ActualDLSourcePrefixReservoir
public import GeneralMultibrot.ActualDLFiniteGeometryCohort
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLSourcePrefixReservoir
open GeneralMultibrot.ActualDLUniformPhysicalRegistrySize GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualFineIslandComponentChain GeneralMultibrot.ActualPhaseAFinePeriodicDegree
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualALNoncircularConstants GeneralMultibrot.ActualALStageBushDynamics
open GeneralMultibrot.ActualPeriodicPhysicalFullTower (MarkedReturn)
open GeneralMultibrot.ActualPhaseAGlobalStarWidths (flowerComplement)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4700000

theorem actual_selected_physical_earlier_cap_budget {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    (X:ActualRecordPhysicalProfile T M)(hED:∀z,E.chart z=parameterPhi d hd z)
    (hc:c∈RepellingInfinite d)(hb:∀k,T.q k≤b)
    {j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}(Sel:ActualFixedLagSelectedRecord X j i Par)
    (s:ℕ)(hs:s≤10*b)(hShort:s≤4*T.q (j+i+2)+10)
    (Fine:RelativeFineTimeData Sel.A Sel.Rel (s*towerPeriod 1 Sel.T'.relative (i+1)))
    (k:Fin (towerPeriod 1 Sel.T'.relative (i+1))):
    let W:=max (actualShiftedModelWidth M (j+i)+actualShiftedModelWidth M j)
      (actualShiftedModelWidth M (j+i+2))
    let Gp:=X.G (j+i)
    let Gn:=X.G (j+i+1)
    let Ga:=X.G (j+i+2)
    let t:=s*T.q (j+i+1)*towerPeriod 1 T.q (j+i+1)
    let F:=(criticalIter d c)^[t]
    let Bbase:=actualFlower Sel.Rel.packet.Child.L (Sel.Rel.packet.r k)
    let oldV:=F⁻¹'{z:ℂ|greenPotential d c z<1}
    let L:=F⁻¹'(⋃r,actualFlower Gp.R.L r)
    ∃k':Fin (towerPeriod 1 T.q (j+i+2)),Bbase=actualFlower Gn.R.L k'∧
      ∃r:Fin (towerPeriod 1 T.q (j+i+1)),Bbase⊆actualFlower Gp.R.L r∧
      let B:=connectedComponentIn (F⁻¹'actualFlower Gp.R.L r) ((criticalIter d c)^[r.val] Gp.y)
      ∃Aprev:FilledEnd (F⁻¹'flowerComplement Gp.R.L 1) B,
        Nonempty (MarkedReturn Aprev (X.marked (j+i) r) F (d^(s*T.q (j+i+1))))∧
        Bbase⊆B∧
        (∃l:Fin Fine.P.m,Fine.P.index l=k∧Bbase⊆Fine.P.D l∧Fine.P.D l⊆B)∧
        ∃Ring:RingCoordinates Aprev.D (Aprev.H ''Bbase),
          Ring.h⁻¹≤(degreeMax d b:ℝ)*W∧
          ((X.marked (j+i) r).h)⁻¹≤W∧
          ((X.marked (j+i+2) Ga.center).h)⁻¹≤W∧
          Nonempty (CoherentDoubleSewnPalette (Sel.A.time.A (s*towerPeriod 1 Sel.T'.relative (i+1))) Aprev oldV L):=by
  classical
  dsimp only
  let w:=actualShiftedModelWidth M
  let W:=max (w (j+i)+w j) (w (j+i+2))
  let Gp:=X.G (j+i)
  let Gn:=X.G (j+i+1)
  let Ga:=X.G (j+i+2)
  let t:=s*T.q (j+i+1)*towerPeriod 1 T.q (j+i+1)
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  let Bbase:=actualFlower Sel.Rel.packet.Child.L (Sel.Rel.packet.r k)
  have hW:0≤W:=(actual_shifted_model_width_nonnegative M (j+i+2)).trans (le_max_right _ _)
  have hPrev(k':Fin (towerPeriod 1 T.q (j+i+1))):((X.marked (j+i) k').h)⁻¹≤W:=by
    rw[X.sameMark]
    exact (X.upper _ k').trans ((le_add_of_nonneg_right (actual_shifted_model_width_nonnegative M j)).trans (le_max_left _ _))
  have hNext(k':Fin (towerPeriod 1 T.q (j+i+3))):((X.marked (j+i+2) k').h)⁻¹≤W:=by
    rw[X.sameMark]
    exact (X.upper _ k').trans (le_max_right _ _)
  obtain ⟨k',hEq,r,hParent,Aprev,⟨Ret⟩,hB,hFine,Ring,_,hPal⟩:=
    actual_DL_relative_selected_earlier_context Sel.A Sel.Rel rfl Gp Gn hED hc.1 s hs hb Fine k
      (X.marked (j+i)) hW (hPrev Gp.center)
  let B:=connectedComponentIn (F⁻¹'actualFlower Gp.R.L r) ((criticalIter d c)^[r.val] Gp.y)
  let n:=towerPeriod 1 T.q (j+i+1)
  let m:=s*T.q (j+i+1)
  have hPhase:((finRotate n:Fin n→Fin n)^[t]) r=r:=
    GeneralMultibrot.ActualPeriodicPhysicalEndTower.actual_full_cycle_iterate_return (finRotate n) (actual_finRotate_full_cycle Gp.per.1) m r
  have hMap:MapsTo F (actualFlower Gp.R.L r) (actualFlower Gp.R.L r):=by
    simpa only[hPhase] using actual_cycle_iterate_maps (finRotate n) (actualFlower Gp.R.L) Gp.maps t r
  have hAnchor:F ((criticalIter d c)^[r.val] Gp.y)∈actualFlower Gp.R.L r:=hMap (Gp.anchor r)
  have hPK:actualFlower Gp.R.L r⊆B:=(Gp.conn r).subset_connectedComponentIn (Gp.anchor r) hMap
  have hComp:=actual_inverse_component_compact_full hd c (Gp.compact r) (Gp.full r) hAnchor
  have hCV:Disjoint (flowerComplement Gp.R.L 1) (criticalValueSet d c t):=by
    rw[disjoint_left]
    intro z hz hcv
    have hz':z∈{z:ℂ|greenPotential d c z<1}\⋃r,actualFlower Gp.R.L r:=by
      simpa[flowerComplement,outer,not_le] using hz
    exact hz'.2 (actual_stage_cyclic_critical_values Gp t hcv)
  have hSharp:=actual_source_prefix_reservoir hd c Aprev (X.marked (j+i) r) Ret
    hComp.2.1.isPreconnected hComp.2.2 ((Gp.nontrivial r).mono hPK)
    (Gp.conn r) (Gp.full r) (Gp.nontrivial r) hCV hB
      (Sel.Rel.marked.coarse.nontrivial k).nonempty Ring (hPrev r)
  have hb0:0<b:=by have:2≤U.relative 0:=(U.bound 0).1;have:= (U.bound 0).2;omega
  have hTime:=actual_uniform_relative_time_bound hb0 (hb (j+i+1)) (hb (j+i+2)) (hb (j+i+3)) hShort
  have hDegree: d^(s*T.q (j+i+1))≤degreeMax d b:=
    (actual_relative_dyadic_bound (show 0<d by omega) hTime.1).1
  have hDegreeR:((d^(s*T.q (j+i+1)):ℕ):ℝ)≤(degreeMax d b:ℝ):=by exact_mod_cast hDegree
  have hRing:=hSharp.trans (mul_le_mul_of_nonneg_right hDegreeR hW)
  exact ⟨k',hEq,r,hParent,Aprev,⟨Ret⟩,hB,hFine,Ring,hRing,hPrev r,hNext Ga.center,hPal⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
