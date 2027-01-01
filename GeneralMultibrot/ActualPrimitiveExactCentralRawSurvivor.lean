/- Genuine all-copy primitive return classification. The full-period
characteristic divider is excluded from every different physical phase,
using exact ray-side separation and the actual intermediate noncritical
return homeomorphism. No tuning, parameter rigidity, or uniform bounds
are assumed. -/
module
public import GeneralMultibrot.ActualPrimitiveAllCopyReturns
public import GeneralMultibrot.ActualPrimitivePortraitTwoPhases
public import GeneralMultibrot.ActualMarkedReturnPhaseSeparation
public import GeneralMultibrot.ActualRawStripRelativeFiber
public import GeneralMultibrot.ActualGRLocalReturnShrink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualRawStripRelativeFiber GeneralMultibrot.ActualMarkedReturnPhaseSeparation
open GeneralMultibrot.ActualPrimitiveFullWakeNarrowReturn GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualNarrowCopyReturn GeneralMultibrot.ActualCharacteristicOrbitSurvivors
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.PreperiodicParameterLanding GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualNarrowSampleComponent GeneralMultibrot.ActualWakeNarrowCopyReturn
open GeneralMultibrot.ActualPrimitiveAllCopyReturns
namespace GeneralMultibrot.ActualPrimitiveExactCentralRawSurvivor
set_option maxHeartbeats 2700000

/-- Every point of the literal compact narrow primitive copy other
than its attaching root has a genuine globally disjoint phase return.
The root is treated subsequently by compact-continuity, not assumed
to have the same repelling portrait. -/
theorem actual_wake_primitive_narrow_copy_exact_central_raw_returns {d p:ℕ}(hd:2≤d)(hp:2≤p)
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
    ∀c∈actualNarrowCopy hd E p A B r,c≠r→
      ∃ y:ℂ,ExactPeriodicPoint d c y p∧1 < ‖cycleMultiplier d c y p‖∧
      A∈landingAngles d hd c y∧B∈landingAngles d hd c y∧
      (∀j:ℕ,landingAngles d hd a (orbitPoint d a x j)=landingAngles d hd c (orbitPoint d c y j))∧
      ∃ R:MarkedReturnData d p c,
        y∈criticalIter d c ''littleFill R.L∧c∈criticalIter d c ''littleFill R.L∧
        (∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L) ((criticalIter d c)^[j] ''littleFill R.L))∧
        littleFill R.L={z:ℂ|∀j:ℕ,((criticalIter d c)^[p*j+1]) z∈closure (narrowPuzzle hd c p A B)}:=by
  have hn:0 < p:=hx.1
  intro c hc hne
  obtain ⟨hcM,hcW,hOrb⟩:c∈multibrotSet d∧c∈Wake E A B r (parameterStrip E (1,(A+B)/2))∧
      (∀k:ℕ,criticalOrbit d c (p*k+1)∈closure (narrowPuzzle hd c p A B)):=⟨hc.1,hc.2.resolve_left hne⟩
  obtain ⟨y,hy,hyRep,hyA,hyB,hSame,hcS,hyEx,hyAvoid⟩:=
    actual_wake_primitive_characteristic_full hd E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx
      hrA hrB haW hW hcM hcW
  have hFix:(criticalIter d c)^[p] y=y:=hy.periodic.2
  have hRepN:1 < ‖cycleMultiplier d c y p‖:=hyRep
  let t:=narrowSample hd c p A B
  let F:=(criticalIter d c)^[p]
  let W:=connectedComponentIn (F⁻¹' (sectorBelow hd c A B 1 y)) t
  have ht: F t∈sectorBelow hd c A B 1 y:=actual_narrow_sample_in_raw_source hd hcM hAB hB1 hyA hyB hAP
  have hCon:y∈closure W:=actual_narrow_sample_contacts_mark hd hcM hAB hB1 one_pos hyA hyB hAP (a:=t)
    (mem_connectedComponentIn ht)
  have hEq:narrowPuzzle hd c p A B=W:=actual_narrow_puzzle_eq_raw_component hd hcM hAB hB1 hyA hyB hAP
  have hRec(k:ℕ):F^[k] c∈closure W:=by
    have he:F^[k] c=criticalOrbit d c (p*k+1):=by
      change ((criticalIter d c)^[p])^[k] c=(criticalIter d c)^[p*k+1] 0
      rw [←iterate_mul,iterate_succ_apply,criticalIter_zero (by omega:d>0)]
    rw [he,←hEq]
    exact hOrb k
  obtain ⟨L,hLU,hLc,hLb,hLf,hSkip,h0,hyL,hcL,hC,hC',hSide,hFull,hRet,hSep,hPer⟩:=
    actual_marked_return_separated_phases hd hn hcM hAB hB1 one_pos hyA hyB hAP hAM hFix hRepN
      hcS hyEx hyAvoid hCon hRec
  let R:MarkedReturnData d p c:=⟨L,hLU,hLc,hLb,hLf,hSkip,h0⟩
  have hDis:=actual_primitive_marked_phases_disjoint hd hp hcM hy R hyA hyB hyAvoid hSide hSep
  have hEqFill:littleFill L={z:ℂ|∀j:ℕ,((criticalIter d c)^[p*j+1]) z∈closure (narrowPuzzle hd c p A B)}:=by
    rw[hFull]
    ext z
    change criticalIter d c z∈criticalIter d c '' littleFill L ↔ _
    have hK:criticalIter d c '' littleFill L={u:ℂ|∀j:ℕ,F^[j] u∈closure W}:=hRet
    rw[hK]
    simp only[mem_setOf_eq,←hEq]
    constructor <;> intro hz j
    · have hj:=hz j
      rwa[←iterate_mul,←iterate_succ_apply] at hj
    · have hj:=hz j
      rwa[iterate_succ_apply,iterate_mul] at hj
  exact ⟨y,hy,hyRep,hyA,hyB,hSame,R,hyL,hcL,hDis,hEqFill⟩

end GeneralMultibrot.ActualPrimitiveExactCentralRawSurvivor
