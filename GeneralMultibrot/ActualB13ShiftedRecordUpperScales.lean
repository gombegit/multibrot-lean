/-  Degree-independent upper-scale inequalities for the SAME literal
shifted marked systems retained from the controlled AL stages. All
inner phases are at most the central width, not merely twice it.
The actual outer width has the uniform Green-collar bound 4π.
Neither inequality assumes the lower critical-wrap estimate. -/
module
public import GeneralMultibrot.ActualB13CoherentShiftedMarkedSystems
public import GeneralMultibrot.ActualPrimitiveOuterWidth
public import GeneralMultibrot.ActualGRAllPhasePeripheralWidth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualALBoundedModelCellTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualGRAllPhasePeripheralWidth
open GeneralMultibrot.ActualPrimitiveOuterWidth
open GeneralMultibrot.ActualPhaseANestedRefinement (CellSystem)
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4000000

theorem actual_shifted_record_upper_scales {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (T:BoundedTower hd E c b)(hE:∀z,E.chart z=parameterPhi d hd z)(hc:c∈RepellingInfinite d)
    (S:∀n,ControlledStage T n)(A:∀n,CellStateAt S 1 n)
    (hNext:∀n,(A (n+1)).X=(A n).X∪range
      (fun i:Fin (towerPeriod 1 T.relative (n+1))=>(criticalIter d c)^[i.val] (A (n+1)).y))
    (M:∀n,ShiftedModelMarkedSystem S n)(n:ℕ):
    (∀i:Fin (towerPeriod 1 T.relative (n+1)),((M n).h (some i))⁻¹≤actualShiftedModelWidth M n)∧
      ((M n).h none)⁻¹≤4*Real.pi:=by
  let p:=towerPeriod 1 T.relative (n+1)
  let q:=T.relative (n+1)
  let K:=actualFlower (p:=p) (q:=q) (S (n+1)).P.L
  let X:=(A n).X
  let y:=(A (n+1)).y
  let N:CellSystem hd c 1 (S (n+1)).P.L
      (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)):=(hNext n) ▸ (A (n+1)).cell
  have hq:2≤q:=(T.bound (n+1)).1
  have hSub:littleFill (S (n+1)).P.L⊆littleFill (S n).P.L:=by
    rw[(S (n+1)).fill,(S n).fill]
    exact T.zero_nested hE (Nat.le_succ n)
  have hDom:physicalDomain {z:ℂ|greenPotential d c z<1} K=flowerComplement (S (n+1)).P.L 1:=by
    unfold physicalDomain flowerComplement
    ext z
    simp[ActualOldStarCells.outer,not_le,K,p]
  have hEnds(i:Fin p):UniversalEnd (flowerComplement (S (n+1)).P.L 1) (𝓝ˢ (K i))
      ((M n).θ i) ((M n).P (some i)) ((M n).h (some i)):=by
    rw[←hDom]
    exact (M n).Uend i
  have hIn:=actual_PhaseA_all_widths_le_last hd hq hc (A (n+1)).per (S n).P.L (S (n+1)).P.L
    (S n).geom (S (n+1)).geom (A n).cell N hSub hEnds
  have hGlob(i:Fin p):K i⊆filledJuliaSet d c:=by
    intro z hz
    obtain ⟨j,w,hw,rfl⟩:=mem_iUnion.1 hz
    have hK:w∈filledJuliaSet d c:=littleCycle_subset_filled (Nat.mul_pos
      (by have:=actual_shifted_model_period_two T n;omega) (by omega)) (S (n+1)).P.L
      (mem_littleCycle.2 ⟨0,Nat.mul_pos (by have:=actual_shifted_model_period_two T n;omega) (by omega),w,hw,by simp⟩)
    have hf:MapsTo (criticalIter d c) (filledJuliaSet d c) (filledJuliaSet d c):=fun z hz=>by
      rwa[←preimage_filledJuliaSet hd c] at hz
    exact (hf.iterate _) hK
  have hOnto:∀t>0,∃O∈outerF {z:ℂ|greenPotential d c z<1},
      O∩physicalDomain {z:ℂ|greenPotential d c z<1} K⊆(M n).P none '' GeneralMultibrot.CanonicalQuadCore.S (min t ((M n).h none)) :=by
    intro t ht
    obtain ⟨C,hC,hCc,hNear⟩:=(M n).exhaust.outer (min t ((M n).h none)) (lt_min ht ((M n).S.pos none))
    exact ⟨Cᶜ,⟨C,hC,hCc,subset_rfl⟩,fun z hz=>hNear ⟨hz.2,hz.1⟩⟩
  have hOuter:=actual_primitive_outer_height hd hc.1 hGlob ((M n).S.af none) hOnto
  refine ⟨?_,?_⟩
  · intro i
    simpa only[actualShiftedModelWidth,actualShiftedModelCentralIndex] using hIn i
  · have h:=inv_le_inv₀ ((M n).S.pos none) (show 0<1/(4*Real.pi:ℝ) by positivity)
    have hO:=h.2 hOuter
    simpa only[one_div,inv_inv] using hO

end GeneralMultibrot.ActualNormalizedFilledEnd
