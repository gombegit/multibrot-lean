/-
Full genuine satellite copy return without excluding any interior
parabolic-return parameters. The marked repelling branch and both
co-landing phases extend over the whole actual open wake (separate
fixed-height maximum-modulus proof). Actual source sample survivor
locus then gives the real LittleReturn everywhere off its attachment.
-/
module
public import GeneralMultibrot.ActualFullWakeNarrowReturn
public import GeneralMultibrot.ActualMarkedReturnPhaseSeparation
public import GeneralMultibrot.ActualWakeNarrowCopyReturn

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualWakeFullMarkBranch GeneralMultibrot.ActualWakeHyperbolicSupport
open GeneralMultibrot.ActualWakeSatelliteCharacteristic GeneralMultibrot.ActualWakeNarrowCopyReturn
open GeneralMultibrot.ActualNarrowCopyReturn GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualNarrowSampleComponent
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.ParameterRaysCore GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFullWakeNarrowReturn GeneralMultibrot.ActualMarkedReturnPhaseSeparation
namespace GeneralMultibrot.ActualFullWakeSeparatedReturn
set_option maxHeartbeats 2200000

theorem actual_wake_narrow_copy_separated_returns {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x r:ℂ}(ha:a∈multibrotSet d)(hx:ExactPeriodicPoint d a x p)
    (hRep:1<‖cycleMultiplier d a x p‖)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hBP:(phaseAngle B)^(d^(p*q))=phaseAngle B)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)
    (hMin:∀j:ℕ,∀α β,α∈landingAngles d hd a (orbitPoint d a x j)→
      β∈landingAngles d hd a (orbitPoint d a x j)→α<β→β<α+1→B-A≤β-α)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd a (orbitPoint d a x j),α∉Ioo A B)
    (hrA:PeriodicLanded E r (phaseAngle A))(hrB:PeriodicLanded E r (phaseAngle B))
    (haW:a∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d (p*q)⊆repellingColandingLocus d hd (p*q) (phaseAngle A) (phaseAngle B)):
    ∀c∈actualNarrowCopy hd E (p*q) A B r, c≠r→
      ∃ y:ℂ,ExactPeriodicPoint d c y p∧1<‖cycleMultiplier d c y p‖∧
      A∈landingAngles d hd c y∧B∈landingAngles d hd c y∧
      (∀j:ℕ,landingAngles d hd a (orbitPoint d a x j)=landingAngles d hd c (orbitPoint d c y j))∧
      c∈gapSector hd c y A B∧
      ∃ L:LittleReturn d c (p*q),
        L.U=connectedComponentIn (((criticalIter d c)^[p*q])⁻¹' L.V) 0∧
        IsPreconnected L.V∧Bornology.IsBounded L.V∧IsPreconnected L.Vᶜ∧
        (∀z∈L.U,∀ i:ℕ,0 < i→i<p*q→(criticalIter d c)^[i] z≠0)∧
        (0:ℂ)∈littleFill L∧y∈criticalIter d c '' littleFill L∧
        c∈criticalIter d c '' littleFill L∧
        IsPreconnected (criticalIter d c '' littleFill L)∧
        IsPreconnected ((criticalIter d c '' littleFill L)\{y})∧
        (criticalIter d c '' littleFill L)⊆closure (gapSector hd c y A B)∧
        (criticalIter d c '' littleFill L = {z : ℂ | ∀ j : ℕ, ((criticalIter d c)^[p*q])^[j] z ∈ closure (narrowPuzzle hd c (p*q) A B)}) ∧
        (∀ i : ℕ, 0 < i → i < p*q →
          (criticalIter d c '' littleFill L) ∩ ((criticalIter d c)^[i] '' (criticalIter d c '' littleFill L))⊆{y})∧
        (∀ z∈criticalIter d c '' littleFill L,∀ i : ℕ,0 < i → i < p*q → orbitPoint d c z i=z→z=y):=by
  have hn:0<p*q:=Nat.mul_pos hx.1 (by omega)
  intro c hc hne
  obtain ⟨hcM,hcW,hOrb⟩:c∈multibrotSet d∧c∈Wake E A B r (parameterStrip E (1,(A+B)/2))∧
      (∀k:ℕ,criticalOrbit d c (p*q*k+1)∈closure (narrowPuzzle hd c (p*q) A B)):=⟨hc.1,hc.2.resolve_left hne⟩
  obtain ⟨y,hy,hyRep,hyA,hyB,hSame,hcS,hyEx,hyAvoid⟩:=
    actual_wake_satellite_characteristic_full hd hq E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx
      hrA hrB haW hW hcM hcW
  have hFix:(criticalIter d c)^[p*q] y=y:=(show IsPeriodicPt (criticalIter d c) p y from hy.periodic.2).mul_const q
  have hRepN:1<‖cycleMultiplier d c y (p*q)‖:=by
    rw [cycleMultiplier_multiple hy.periodic,norm_pow]
    exact one_lt_pow₀ hyRep (by omega:q≠0)
  let t:=narrowSample hd c (p*q) A B
  let F:=(criticalIter d c)^[p*q]
  let W:=connectedComponentIn (F⁻¹' (sectorBelow hd c A B 1 y)) t
  have ht: F t∈sectorBelow hd c A B 1 y:=actual_narrow_sample_in_raw_source hd hcM hAB hB1 hyA hyB hAP
  have hCon:y∈closure W:=actual_narrow_sample_contacts_mark hd hcM hAB hB1 one_pos hyA hyB hAP (a:=t)
    (mem_connectedComponentIn ht)
  have hEq:narrowPuzzle hd c (p*q) A B=W:=actual_narrow_puzzle_eq_raw_component hd hcM hAB hB1 hyA hyB hAP
  have hRec(k:ℕ):F^[k] c∈closure W:=by
    have he:F^[k] c=criticalOrbit d c (p*q*k+1):=by
      change ((criticalIter d c)^[p*q])^[k] c=(criticalIter d c)^[p*q*k+1] 0
      rw [←iterate_mul,iterate_succ_apply,criticalIter_zero (by omega:d>0)]
    rw [he,←hEq]
    exact hOrb k
  obtain ⟨L,hLU,hLc,hLb,hLf,hSkip,h0,hyL,hcL,hC,hC',hSide,_,hExact,hSep,hUnique⟩:=
    actual_marked_return_separated_phases hd hn hcM hAB hB1 one_pos hyA hyB hAP hAM
      hFix hRepN hcS hyEx hyAvoid hCon hRec
  have hExactN:(criticalIter d c '' littleFill L)=
      {z : ℂ | ∀ j : ℕ, ((criticalIter d c)^[p*q])^[j] z ∈ closure (narrowPuzzle hd c (p*q) A B)}:=by
    rw [hEq]
    exact hExact
  exact ⟨y,hy,hyRep,hyA,hyB,hSame,hcS,L,hLU,hLc,hLb,hLf,hSkip,h0,hyL,hcL,hC,hC',hSide,hExactN,hSep,hUnique⟩


end GeneralMultibrot.ActualFullWakeSeparatedReturn
