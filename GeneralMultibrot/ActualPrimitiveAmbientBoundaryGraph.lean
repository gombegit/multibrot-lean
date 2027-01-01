/- Actual ambient narrow-copy boundary (away from the root and a
multiplier-one marked return) forces a sewn boundary label. The
exterior approximants come from the complement of the literal raw
survivor in the same open physical wake. -/
module
public import GeneralMultibrot.ActualPrimitiveGraphBoundaryOfSewn
public import GeneralMultibrot.ActualPrimitivePortraitTwoPhases
public import GeneralMultibrot.ActualWakeRepellingGap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPrimitiveRawExteriorSewnSequence GeneralMultibrot.ActualPrimitiveFixedRootSewnSequence
open GeneralMultibrot.ActualPrimitiveFullWakeNarrowReturn GeneralMultibrot.ActualPrimitiveNarrowConnected
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualWakeRepellingGap GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualParameterCensus GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualPrimitivePhysicalBoundarySewnLabel
open GeneralMultibrot.ActualPrimitiveGraphBoundaryOfSewn
open GeneralMultibrot.ActualPrimitiveDHNormalizedCoefficientGraph
open GeneralMultibrot.ActualNarrowPuzzleRegion (narrowPuzzle)
open GeneralMultibrot.UnramifiedRaySwitch (PeriodicLanded)
namespace GeneralMultibrot.ActualPrimitiveAmbientBoundaryGraph
set_option maxHeartbeats 4000000

theorem actual_primitive_ambient_boundary_graph {d p:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x rRoot:ℂ}(ha:a∈multibrotSet d)(hx:ExactPeriodicPoint d a x p)
    (hRep:1<‖cycleMultiplier d a x p‖)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hBP:(phaseAngle B)^(d^p)=phaseAngle B)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p≤j)
    (hMin:∀j:ℕ,∀α β,α∈landingAngles d hd a (orbitPoint d a x j)→
      β∈landingAngles d hd a (orbitPoint d a x j)→α<β→β<α+1→B-A≤β-α)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd a (orbitPoint d a x j),α∉Ioo A B)
    (hrA:PeriodicLanded E rRoot (phaseAngle A))(hrB:PeriodicLanded E rRoot (phaseAngle B))
    (haW:a∈Wake E A B rRoot (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=actualClosedParameterRay E A rRoot∪actualClosedParameterRay E B rRoot
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d p⊆repellingColandingLocus d hd p (phaseAngle A) (phaseAngle B))
    (hRoot:∃N:ℕ,0<N∧∃b:ℂ,orbitPoint d rRoot b N=b∧cycleMultiplier d rRoot b N=1)
    {c₀ q₀ b₀:ℂ}(hc₀:c₀∈frontier (actualNarrowCopy hd E p A B rRoot))
    (hcNe:c₀≠rRoot)(hcPar:c₀∉parabolicReturnParameters d p)
    (R₀:MarkedReturnData d p c₀)
    (hq₀:q₀∈criticalIter d c₀ ''littleFill R₀.L)
    (hqA:A∈landingAngles d hd c₀ q₀)
    (hFill:littleFill R₀.L={z:ℂ|∀j:ℕ,((criticalIter d c₀)^[p*j+1]) z∈closure
      (narrowPuzzle hd c₀ p A B)})
    (hGraph:coefficientGraph (p:=p) hd A B c₀ b₀)
    (D₁:DiskCoordinates R₀.L.U 0)(D₂:DiskCoordinates R₀.L.V (orbitPoint d c₀ 0 p))
    {ω:ℂ}(hω:‖ω‖=1)
    (hPow:∀w∈ball (0:ℂ) 1,D₂.ψ (orbitPoint d c₀ (D₁.φ w) p)=ω*w^d)
    {s r ρ₀ ρ:ℝ}(hs:s∈Ioo (0:ℝ) 1)(hr:1<r)(hsr:s*r<1)
    (hρ:ρ₀<ρ)(hρ0:0<ρ)(hρs:ρ<s^d)
    (hBound:∀w∈closure R₀.L.U,‖D₂.ψ w‖≤ρ₀):
    b₀∈frontier (multibrotSet d):=by
  have hp:0<p:=hx.1
  obtain ⟨hN,_⟩:=actual_primitive_narrow_copy_connected hd E hE ha hx hRep hAB hB1 hA hB
    hAP hBP hAM hMin hEx hrA hrB haW hW hRoot
  have hcN:c₀∈actualNarrowCopy hd E p A B rRoot:=by
    simpa only [hN.isClosed.closure_eq] using frontier_subset_closure hc₀
  have hcW:c₀∈Wake E A B rRoot (parameterStrip E (1,(A+B)/2)):=(hcN.2.resolve_left hcNe).1
  obtain ⟨q,hqPer,hqRep,hqAL,_,_,_,_,_⟩:=actual_wake_primitive_characteristic_full hd E hE
    ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx hrA hrB haW hW hcN.1 hcW
  have he:q=q₀:=tendsto_nhds_unique hqAL hqA
  obtain ⟨k,«λ»,α,Q₀,hk,hk1,hα,hαPow,hBd⟩:=actual_primitive_ambient_boundary_sewn_label hd E hE
    ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx hrA hrB haW hW hRoot hc₀ hcNe hcPar
    R₀ hq₀ hqA D₁ D₂ hω hPow hs hr hsr hρ hρ0 hρs hBound
  exact actual_graph_boundary_of_same_shrunken_sewn hd hp hcN.1 R₀ hAP hq₀
    (he ▸ hqPer) (he ▸ hqRep) hqA hFill hGraph D₁ D₂ hω hPow hs hr hsr hρ hρ0 hρs hBound
    hα Q₀ hBd

end GeneralMultibrot.ActualPrimitiveAmbientBoundaryGraph
