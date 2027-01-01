/- The literal old CellSystem host, not a schematic sector, gives
a genuine analytic section of the chosen next filled peripheral
chart. This supplies the common physical normalization for all
true ray sheets in that host. -/
module
public import GeneralMultibrot.ActualFilledHostSection
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerAnnulus GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPhaseAGlobalStarWidths GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.UnboundedEquipotentialRiemann
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_phase_A_host_section {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){X:Set ℂ}
    (L:LittleReturn d c p)(M:LittleReturn d c (p*q))(gL:ReturnGeom L)(gM:ReturnGeom M)
    (St:CellSystem hd c 1 L X)
    (N:CellSystem hd c 1 M (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill M⊆littleFill L)(i:Fin p)
    (B:FilledEnd (flowerComplement M 1) (actualFlower M i)){b:ℂ}(D:DiskCoordinates B.D b):
    let Ω:=cell d hd c X 1 (St.sample i)
    let K:=actualFlower M i
    ∃g:ℂ→ℂ,DifferentiableOn ℂ g Ω∧InjOn g Ω∧MapsTo g Ω (ball 0 1)∧
      (∀z∈Ω,B.Q (D.φ (g z))=z)∧
      MapsTo g (Ω\K) (ball (0:ℂ) 1\D.ψ '' B.C)∧
      ∃W:Set ℂ,IsOpen W∧K⊆W∧W⊆Ω∧W⊆B.V∧
        ∀z∈W,g z=D.ψ (B.H z):=by
  intro Ω K
  have hGeo:=actual_state_next_flowers hd hq hc hy (show (0:ℝ)<1 by norm_num) L M gL gM St N hSub
  have hFull:=actual_state_next_flower_full hd hq hc hy L M gL gM St N hSub
  have hFree:Ω\K⊆flowerComplement M 1:=by
    intro z hz
    have hΩcut:z∈(truncatedCuts d hd c X 1)ᶜ:=connectedComponentIn_subset _ _ hz.1
    refine ⟨fun he=>hΩcut (Or.inr he),?_⟩
    intro h
    obtain ⟨j,hj⟩:=mem_iUnion.1 h
    by_cases hij:i=j
    · apply hz.2
      change z∈actualFlower M i
      rw[hij];exact hj
    · exact disjoint_left.1 (St.disjoint hij) hz.1 ((hGeo j).2.2.2.2.2.2 hj)
  have hYK:flowerComplement M 1⊆Kᶜ:=fun z hz hK=>hz.2 (mem_iUnion.2 ⟨i,hK⟩)
  have hYb:IsBounded (flowerComplement M 1):=by
    have hVprop:=actual_green_sublevel_properties hd hc.1 (show (0:ℝ)<1 by norm_num)
    exact hVprop.2.2.subset (fun z hz=>by simpa[outer] using hz.1)
  exact actual_filled_host_section B (St.jordan i).isOpen (St.jordan i).isSimplyConnected
    (St.jordan i).isBounded (hGeo i).1 (hGeo i).2.1 (hFull i).1 (hFull i).2
    (hGeo i).2.2.2.2.2.2 hFree hYK hYb D

end GeneralMultibrot.ActualNormalizedFilledEnd
