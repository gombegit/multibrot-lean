/- Exact same-center seed on a connected, genuinely punctured primitive copy.
The only explicit connectivity dependency is discharged using the finite-cut
retention + Schleicher actual wake decomposition route, not MLC. -/
module
public import GeneralMultibrot.ActualPrimitiveExactCoreLinked
public import GeneralMultibrot.ActualPrimitivePuncturedCopyConnected
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveExactCoreLinked GeneralMultibrot.ActualPrimitiveExactCentralRawSurvivor
open GeneralMultibrot.ActualPrimitivePortraitTwoPhases GeneralMultibrot.ActualPrimitiveNarrowConnected
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.PreperiodicParameterLanding GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.UnramifiedRaySwitch (PeriodicLanded)
open GeneralMultibrot.ActualCFreeGapPullback (gapSector)
open GeneralMultibrot.ActualParameterSectorSeparation (actualClosedParameterRay)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.ActualSatelliteClosedLimb (Wake)
namespace GeneralMultibrot.ActualPrimitiveOffrootSeed
set_option maxHeartbeats 3500000

theorem actual_punctured_primitive_copy_core_link {d p:ℕ}(hd:2≤d)(hp:2≤p)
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
    (haN:a∈actualNarrowCopy hd E p A B r\{r})(haCenter:IsCenter d a p)
    (hConn:IsPreconnected (actualNarrowCopy hd E p A B r\{r})):
    ∀c∈actualNarrowCopy hd E p A B r,c≠r→
      ∃R:MarkedReturnData d p c,
        littleFill R.L={z:ℂ|∀j:ℕ,((criticalIter d c)^[p*j+1]) z∈closure (narrowPuzzle hd c p A B)}∧
        (∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L) ((criticalIter d c)^[j] ''littleFill R.L))∧
        ∀V:Set ℂ,IsOpen V→littleFill R.L⊆V→Linked d p c V a:=by
  let T:=actualNarrowCopy hd E p A B r\{r}
  have hTM:T⊆multibrotSet d:=fun c hc=>hc.1.1
  have hWake(c:T):(c:ℂ)∈Wake E A B r (parameterStrip E (1,(A+B)/2)):=
    (c.2.1.2.resolve_left fun he=>c.2.2 he).1
  have hMark(c:T):∃Y:ℂ,ExactPeriodicPoint d c Y p∧1<‖cycleMultiplier d c Y p‖∧
      A∈landingAngles d hd c Y∧B∈landingAngles d hd c Y∧
      (∀j:ℕ,landingAngles d hd a (orbitPoint d a x j)=landingAngles d hd c (orbitPoint d c Y j))∧
      (c:ℂ)∈gapSector hd c Y A B∧
      (∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c Y j),α∉Ioo A B)∧
      (∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c Y j),Disjoint
        (actualClosedRay hd c α (orbitPoint d c Y j)) (gapSector hd c Y A B)):=
    GeneralMultibrot.ActualPrimitiveFullWakeNarrowReturn.actual_wake_primitive_characteristic_full hd E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx hrA hrB haW hW
      (hTM c.2) (hWake c)
  choose Y hYP hYR hYA hYB hSame hYU hYEx hYAv using hMark
  have hR(c:T):∃R:MarkedReturnData d p c,
      littleFill R.L={z:ℂ|∀j:ℕ,((criticalIter d c)^[p*j+1]) z∈closure (narrowPuzzle hd c p A B)}∧
      (∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L) ((criticalIter d c)^[j] ''littleFill R.L)):=by
    obtain ⟨y,hy,hyr,hya,hyb,hs,R,hY,hC,hD,hEq⟩:=
      actual_wake_primitive_narrow_copy_exact_central_raw_returns hd hp E hE ha hx hRep hAB hB1 hA hB
        hAP hBP hAM hMin hEx hrA hrB haW hW c c.2.1 (fun he=>c.2.2 he)
    exact ⟨R,hEq,hD⟩
  choose R hRRaw hRDis using hR
  have hPer(c:T):PeriodicPointOfPeriod d c (Y c) p∧1<‖cycleMultiplier d c (Y c) p‖:=
    ⟨⟨(hYP c).1,(hYP c).periodic.2⟩,hYR c⟩
  have hLink:=actual_primitive_raw_family_link hd hp hTM hConn hAB hB1 hAP hBP hAM hPer hYA hYB hYU
    hYEx hYAv R hRDis hRRaw ⟨a,haN⟩ haCenter
  intro c hc hne
  let u:T:=⟨c,hc,fun he=>hne he⟩
  exact ⟨R u,hRRaw u,hRDis u,hLink u⟩

end GeneralMultibrot.ActualPrimitiveOffrootSeed
