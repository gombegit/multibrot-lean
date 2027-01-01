/- Actual normalized DH coefficient graph is injective on its
repelling-infinite physical parameters (one physical parameter on
the Multibrot frontier), from the literal original primitive wake
and actual raw survivor. No global tuning or indistinguishability. -/
module
public import GeneralMultibrot.ActualPrimitiveRawMarkedModelInjective
public import GeneralMultibrot.ActualPrimitiveDHNormalizedCoefficientGraph
public import GeneralMultibrot.ActualPrimitiveDHMarkedReturnBridge
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualPrimitiveDHAttachedLocus GeneralMultibrot.ActualPrimitiveDHMarkedReturnBridge
open GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique GeneralMultibrot.ActualPrimitiveDHNormalizedCoefficientGraph
open GeneralMultibrot.ActualPrimitiveRawMarkedModelInjective
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
open GeneralMultibrot.ActualParameterShiftedModel (parameterStrip)
open GeneralMultibrot.UnramifiedRaySwitch (PeriodicLanded)
open GeneralMultibrot.ActualSatelliteClosedLimb (Wake)
namespace GeneralMultibrot.ActualPrimitiveDHGraphMarkedInjective
set_option maxHeartbeats 3800000

theorem actual_DH_graph_marked_injective {d p:ℕ}(hd:2≤d)(hp:2≤p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x r:ℂ}(ha:a∈multibrotSet d)(hx:ExactPeriodicPoint d a x p)
    (hRep:1<‖cycleMultiplier d a x p‖)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)(hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)(hBP:(phaseAngle B)^(d^p)=phaseAngle B)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p≤j)
    (hMin:∀j:ℕ,∀α β,α∈landingAngles d hd a (orbitPoint d a x j)→
      β∈landingAngles d hd a (orbitPoint d a x j)→α<β→β<α+1→B-A≤β-α)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd a (orbitPoint d a x j),α∉Ioo A B)
    (hrA:PeriodicLanded E r (phaseAngle A))(hrB:PeriodicLanded E r (phaseAngle B))
    (haW:a∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d p⊆repellingColandingLocus d hd p (phaseAngle A) (phaseAngle B))
    {c b t:ℂ}(hc:c∈RepellingInfinite d)(hb:b∈multibrotSet d)
    (hcB:c∈frontier (multibrotSet d))
    (hcT:c∈actualDHAttached (p:=p) hd a x A B)
    (hbT:b∈actualDHAttached (p:=p) hd a x A B)
    (hcGraph:coefficientGraph (p:=p) hd A B c t)
    (hbGraph:coefficientGraph (p:=p) hd A B b t):c=b:=by
  obtain ⟨y,hy,hRepY,hAY,hBY,hSameY,R,hYR,hDis,hFill,hDegree,hLocalModel⟩:=
    actual_DH_literal_survivor_marked_return hd hp E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx hrA hrB haW hW c hcT
  obtain ⟨v,hv,hRepV,hAV,hBV,hSameV,S,hVS,hDis',hFill',hDegree',hLocalModel'⟩:=
    actual_DH_literal_survivor_marked_return hd hp E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx hrA hrB haW hW b hbT
  obtain ⟨M⟩:=actual_DH_global_marked_model_exists hd hy.1 hc.1 R hYR hAY hAP
  obtain ⟨N⟩:=actual_DH_global_marked_model_exists hd hv.1 hb S hVS hAV hAP
  have hcModel:coefficientGraph (p:=p) hd A B c M.a:=⟨y,hRepY,hAY,R,hYR,hFill,M,rfl⟩
  have hbModel:coefficientGraph (p:=p) hd A B b N.a:=⟨v,hRepV,hAV,S,hVS,hFill',N,rfl⟩
  have hEqual:M.a=N.a:=(coefficientGraph_singleValued hd hy.1 hcModel hcGraph).trans
    (coefficientGraph_singleValued hd hv.1 hbGraph hbModel)
  exact actual_raw_equal_normalized_model_marked_injective hd hy.1 hc hb hcB hAB hB1 hAY hBY hAV hBV hAP hBP hy hv hRepV
    (fun j=>(hSameY j).symm.trans (hSameV j)) R S hFill hFill' hYR hVS hDis hDis' M N hEqual

end GeneralMultibrot.ActualPrimitiveDHGraphMarkedInjective
