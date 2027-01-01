/- Actual normalized DH coefficient graph on the entire literal punctured locus,
not a free assignment of local model labels. -/
module
public import GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique
public import GeneralMultibrot.ActualPrimitiveNarrowCopyUniqueCenter
public import GeneralMultibrot.ActualPrimitiveDHAttachedDegree
public import GeneralMultibrot.ActualPrimitiveNormalizedExternalMark
public import GeneralMultibrot.ActualPrimitiveExactCentralRawSurvivor
public import GeneralMultibrot.ActualPrimitiveAllCopyReturns
public import GeneralMultibrot.ActualRegularAttachmentSides
public import GeneralMultibrot.ActualPrimitiveCharacteristicZeroSeparation
public import GeneralMultibrot.ActualCharacteristicParameterWakeGeneral
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualPrimitiveAllCopyReturns
open GeneralMultibrot.ActualPrimitivePortraitTwoPhases GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualWakeNarrowCopyReturn
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualNarrowSampleComponent
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualRegularAttachmentSides
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualSatelliteClosedLimb GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPrimitiveCharacteristicZeroSeparation GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualCharacteristicParameterWakeGeneral
open GeneralMultibrot.ActualPrimitiveDHAttachedLocus GeneralMultibrot.ActualPrimitiveDHAttachedDegree
open GeneralMultibrot.ActualPrimitiveNormalizedExternalMark GeneralMultibrot.ActualPrimitiveExactCentralRawSurvivor
open MeasureTheory
open GeneralMultibrot.ActualPrimitiveDHMarkedReturnBridge GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique
open GeneralMultibrot.ActualPrimitiveNarrowCopyUniqueCenter
namespace GeneralMultibrot.ActualPrimitiveDHNormalizedCoefficientGraph
set_option maxHeartbeats 3500000


def coefficientGraph {d p:ℕ}(hd:2≤d)(A B:ℝ)(c a:ℂ):Prop:=
  ∃y:ℂ,1<‖cycleMultiplier d c y p‖∧A∈landingAngles d hd c y∧
  ∃R:MarkedReturnData d p c,
    y∈criticalIter d c ''littleFill R.L∧
    littleFill R.L={z:ℂ|∀j:ℕ,((criticalIter d c)^[p*j+1]) z∈closure (narrowPuzzle hd c p A B)}∧
    ∃M:GlobalMarkedModel (y:=y) hd R A,M.a=a

/-- Any two witnesses refer to the literal same physical raw survivor
and same ray; no choices of chart, return collar, or characteristic
representative can affect the coefficient. -/
theorem coefficientGraph_singleValued {d p:ℕ}(hd:2≤d)(hp:0<p){A B:ℝ}{c a b:ℂ}
    (ha:coefficientGraph (p:=p) hd A B c a)(hb:coefficientGraph (p:=p) hd A B c b):a=b:=by
  obtain ⟨y,hRep,hA,R,hy,hFill,M,rfl⟩:=ha
  obtain ⟨v,_,hAv,S,_,hFill',N,rfl⟩:=hb
  exact (actual_DH_same_raw_fill_models_unique hd hp R S hy hRep hA hAv
    (hFill.trans hFill'.symm) M N).1

theorem actual_DH_coefficient_graph_total_singleValued {d p:ℕ}(hd:2≤d)(hp:2≤p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x r:ℂ}(ha:a∈multibrotSet d)(hx:ExactPeriodicPoint d a x p)
    (hRep:1 < ‖cycleMultiplier d a x p‖)
    {A B:ℝ}(hAB:A < B)(hB1:B < A+1)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hBP:(phaseAngle B)^(d^p)=phaseAngle B)
    (hAM:∀j:ℕ,0 < j→(phaseAngle A)^(d^j)=phaseAngle A→p≤j)
    (hMin:∀j:ℕ,∀α β,α∈landingAngles d hd a (orbitPoint d a x j)→
      β∈landingAngles d hd a (orbitPoint d a x j)→α < β→β < α+1→B-A≤β-α)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd a (orbitPoint d a x j),α∉Ioo A B)
    (hrA:PeriodicLanded E r (phaseAngle A))(hrB:PeriodicLanded E r (phaseAngle B))
    (haW:a∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d p⊆repellingColandingLocus d hd p (phaseAngle A) (phaseAngle B)):
    ∀c∈actualDHAttached (p:=p) hd a x A B,
      ∃!b:ℂ,coefficientGraph (p:=p) hd A B c b:=by
  intro c hc
  obtain ⟨y,hy,hRepY,hyA,hyB,hSame,R,hYR,hDis,hFill,hDegree,hModel⟩:=
    actual_DH_literal_survivor_marked_return hd hp E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx
      hrA hrB haW hW c hc
  have hcN:c∈actualNarrowCopy hd E p A B r\{r}:=
    (actual_DH_attached_in_wake_eq_narrow_puncture hd hp E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx
      hrA hrB haW hW) ▸ hc
  obtain ⟨M⟩:=actual_DH_global_marked_model_exists hd hy.1 hcN.1.1 R hYR hyA hAP
  have hM:coefficientGraph (p:=p) hd A B c M.a:=⟨y,hRepY,hyA,R,hYR,hFill,M,rfl⟩
  exact ⟨M.a,hM,fun b hb=>coefficientGraph_singleValued hd hy.1 hb hM⟩

/-- Membership of the output in the TRUE degree-d Multibrot set
is part of the actual normalized witness. -/
theorem coefficientGraph_target_mem {d p:ℕ}(hd:2≤d){A B:ℝ}{c a:ℂ}
    (h:coefficientGraph (p:=p) hd A B c a):a∈multibrotSet d:=by
  obtain ⟨y,hRep,hA,R,hy,hFill,M,rfl⟩:=h
  exact M.aM


/-- Zero of the normalized coefficient is exactly the actual
defining-period center. The exclusion of smaller periods uses literal
skip of every earlier physical critical return. -/
theorem coefficientGraph_zero_iff_center {d p:ℕ}(hd:2≤d)(hp:0<p)
    {A B:ℝ}{c a:ℂ}(h:coefficientGraph (p:=p) hd A B c a):
    a=0↔IsCenter d c p:=by
  obtain ⟨y,hRep,hA,R,hy,hFill,M,rfl⟩:=h
  let F:ℂ→ℂ:=(criticalIter d c)^[p]
  have hF0:F 0∈littleFill R.L:=littleFill_return_invariant R.L R.zero
  have hKV:littleFill R.L⊆R.L.V:=
    (littleFill_subset_U R.L).trans (subset_closure.trans R.L.closureIn)
  have hConj:M.J (F 0)=M.a:=by
    have he:=M.conjugacy 0 (M.fillV0 R.zero)
    rw[M.J0,criticalIter_zero (by omega:d>0)] at he
    exact he
  have hEq:M.a=0↔F 0=0:=by
    constructor
    · intro he
      apply M.Ji (hKV hF0) (hKV R.zero)
      rw[hConj,he,M.J0]
    · intro he
      rw[←hConj,he,M.J0]
  rw[hEq]
  constructor
  · intro hFix
    have hPer:IsPeriodicPt (criticalIter d c) p 0:=hFix
    have hPos:=hPer.minimalPeriod_pos hp
    have hLe:=hPer.minimalPeriod_le hp
    refine ⟨hp,le_antisymm hLe (le_of_not_gt ?_)⟩
    intro hLt
    exact R.skip 0 (littleFill_subset_U R.L R.zero) _ hPos hLt
      (Function.iterate_minimalPeriod (f:=criticalIter d c) (x:=0))
  · intro hCent
    exact hCent.periodic.2

theorem actual_DH_coefficient_graph_zero_fiber {d p:ℕ}(hd:2≤d)(hp:2≤p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x r:ℂ}(ha:a∈multibrotSet d)(hx:ExactPeriodicPoint d a x p)
    (hRep:1 < ‖cycleMultiplier d a x p‖)
    {A B:ℝ}(hAB:A < B)(hB1:B < A+1)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hBP:(phaseAngle B)^(d^p)=phaseAngle B)
    (hAM:∀j:ℕ,0 < j→(phaseAngle A)^(d^j)=phaseAngle A→p≤j)
    (hMin:∀j:ℕ,∀α β,α∈landingAngles d hd a (orbitPoint d a x j)→
      β∈landingAngles d hd a (orbitPoint d a x j)→α < β→β < α+1→B-A≤β-α)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd a (orbitPoint d a x j),α∉Ioo A B)
    (hrA:PeriodicLanded E r (phaseAngle A))(hrB:PeriodicLanded E r (phaseAngle B))
    (haW:a∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d p⊆repellingColandingLocus d hd p (phaseAngle A) (phaseAngle B))
    (hPar:r∈parabolicReturnParameters d p)
    {b:ℂ}(hb:IsCenter d b p)(hrb:r∈closure (connectedComponentIn (hyperbolicLocus d) b)):
    ∀c∈actualDHAttached (p:=p) hd a x A B,
      ∀w:ℂ,coefficientGraph (p:=p) hd A B c w→(w=0↔c=b):=by
  intro c hc w hw
  have hcN:c∈actualNarrowCopy hd E p A B r\{r}:=
    (actual_DH_attached_in_wake_eq_narrow_puncture hd hp E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx
      hrA hrB haW hW) ▸ hc
  rw[coefficientGraph_zero_iff_center hd (by omega:0<p) hw]
  constructor
  · intro hCenter
    exact actual_primitive_narrow_copy_center_unique hd hp E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx
      hrA hrB hPar haW hW hb hrb hCenter hcN.1
  · rintro rfl
    exact hb

end GeneralMultibrot.ActualPrimitiveDHNormalizedCoefficientGraph
