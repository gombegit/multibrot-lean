/- Actual one-island-per-region reconstruction. Repeated genuine
inverse host components retain exactly one connected compact inverse
of the same periodic flower, even through the critical branch. The
only critical-entry input is proved below from actual critical orbit
containment in the entire disjoint flower family. Source pending check. -/
module
public import GeneralMultibrot.ActualALModelRegionOneIslandCore
public import GeneralMultibrot.ActualDLReferenceWholePhaseSaturation
public import GeneralMultibrot.CanonicalPhysicalDomainTopology
public import GeneralMultibrot.ActualPhaseAFlowerGrowth

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualOldCellInverseIsland GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualALModelRegionOneIsland
set_option maxHeartbeats 3000000

/-- For the actual Phase A host and the entire true successor flower,
critical-orbit containment is a theorem, not an additional hypothesis.
Thus every true normalized inverse host contains exactly one full
actual inverse flower at every finite depth. -/
theorem actual_AL_model_region_one_island {d p q:ℕ}(hd:2≤d)(hq:2≤q){a y:ℂ}
    (ha:a∈RepellingInfinite d)(hy:ExactPeriodicPoint d a y p){H:ℝ}(hH:0<H){X:Set ℂ}
    (Lold:LittleReturn d a p)(Lnew:LittleReturn d a (p*q))
    (O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (S:CellSystem hd a H Lold X)
    (N:CellSystem hd a H Lnew (X∪range (fun i:Fin p=>(criticalIter d a)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)(i:Fin p):
    ∀(t:ℕ)(x:ℂ),((criticalIter d a)^[t]) x∈cell d hd a X H (S.sample i)→
      let U:=connectedComponentIn (((criticalIter d a)^[t])⁻¹'cell d hd a X H (S.sample i)) x
      let P:=U∩((criticalIter d a)^[t])⁻¹'actualFlower Lnew i
      ∃w∈P,IsCompact P∧IsConnected P∧P=connectedComponentIn (((criticalIter d a)^[t])⁻¹'actualFlower Lnew i) w:=by
  let V:=cell d hd a X H (S.sample i)
  let B:=actualFlower Lnew i
  have hGeo:=actual_state_next_flowers hd hq ha hy hH Lold Lnew O G S N hSub
  have hBc:IsConnected B:=⟨⟨(criticalIter d a)^[i.val] N.y,(hGeo i).2.2.1⟩,(hGeo i).2.1⟩
  have hBV:B⊆V:=(hGeo i).2.2.2.2.2.2
  have hCrit:∀r:ℕ,0<r→criticalOrbit d a r∈V→criticalOrbit d a r∈B:=by
    intro r hr h
    obtain ⟨j,hj⟩:=mem_iUnion.1 (actual_positive_critical_in_flower_union hy.1 (by omega) Lnew G hd r hr)
    by_cases he:j=i
    · simpa[he] using hj
    · exact (disjoint_left.1 (S.disjoint he) ((hGeo j).2.2.2.2.2.2 hj) h).elim
  exact actual_model_region_one_island hd a (S.jordan i).isOpen isPreconnected_connectedComponentIn
    (S.jordan i).isBounded (GeneralMultibrot.CanonicalFullContinuum.bounded_simplyConnected_full (S.jordan i).isOpen
      (S.jordan i).isSimplyConnected (S.jordan i).isBounded) (hGeo i).1 hBc hBV hCrit

end GeneralMultibrot.ActualALModelRegionOneIsland
