/-
Private degree-general Multibrot. The actual candidate small-copy
locus is root plus all genuine narrow-return survivor parameters in
the physical characteristic wake. This is not the entire wake.
Membership of a finite-cut indistinguishable repelling pair follows
from actual common marked dynamics and finite critical itineraries;
source nested LittleReturns enter this locus.
-/
module
public import GeneralMultibrot.ActualStageFromPhysicalReturn
public import GeneralMultibrot.ActualNarrowCopyLocus
public import GeneralMultibrot.ActualNarrowPuzzlePhaseTransport
public import GeneralMultibrot.ActualRepellingInfiniteRawSatelliteMarks
public import GeneralMultibrot.ActualPairedSatellitePortraitLink

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualNarrowSampleComponent
open GeneralMultibrot.ActualNarrowPuzzlePhaseTransport GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualRawPhaseCapture GeneralMultibrot.ActualHybridMarkedAccess
open GeneralMultibrot.ActualRepellingInfiniteRawSatelliteMarks
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualCharacteristicParameterWakeGeneral GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualPairedSatellitePortraitLink GeneralMultibrot.ActualSatellitePortraitWakeRoot
open GeneralMultibrot.ActualCharacteristicSector GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualCharacteristicCenterRealization GeneralMultibrot.UnboundedActualDelayChain
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualOldGateArc
noncomputable section
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualSatelliteCopyStage
namespace GeneralMultibrot.ActualStageFromPhysicalReturnStrong
set_option maxHeartbeats 2200000
theorem actual_paired_satellite_stage_from_physical_return_with_parent_closure {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b x:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (hx:ExactPeriodicPoint d a x p)
    (L:LittleReturn d a (p*q))(hU:L.U=connectedComponentIn (((criticalIter d a)^[p*q])⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:Bornology.IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀ i : ℕ, 0 < i → i < p*q → (criticalIter d a)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L)(hxK:x∈littleFill L)
    {θ φ:ℝ}(hθ:θ∈landingAngles d hd a x)(hφ:φ∈landingAngles d hd a x)
    (hne:phaseAngle θ≠phaseAngle φ)
    (hPer:(phaseAngle θ)^(d^(p*q))=phaseAngle θ)
    (hMin:∀j:ℕ,0<j→(phaseAngle θ)^(d^j)=phaseAngle θ→p*q≤j):
    ∃ u:ℂ,∃ S:Stage hd E a p q,Link d p q u S.center∧S.r∈closure (connectedComponentIn (hyperbolicLocus d) u)∧b∈S.copy∧
      ∃ i<p,S.x=orbitPoint d a x i∧
        S.x∈criticalIter d a '' littleFill L:=by
  have hn:0<p*q:=Nat.mul_pos hx.1 (by omega)
  have hRep:1<‖cycleMultiplier d a x p‖:=ha.2.1 x p hx.periodic
  obtain ⟨i,hi,A,B,_,_,hAB,hB1,hA,hB,hAP,hBP,hAM,hFix,hRepN,hcU,hSm,hEx,hAvoid⟩:=
    actual_repelling_characteristic_sector hd ha.1 hx hRep hn hθ hφ hne hPer hMin
  let y:=orbitPoint d a x i
  have hy:ExactPeriodicPoint d a y p:=exact_periodic_shift hx i
  have hyNe:y≠0:=by
    intro h
    have hμ0:(cycleMultiplier d a y p)=0:=(cycleMultiplier_eq_zero_iff hd a y p).2
      ⟨0,hx.1,by simpa using h⟩
    have hm:=ha.2.1 y p hy.periodic
    rw [hμ0,norm_zero] at hm;linarith
  have hShort:B-A<1/2:=(shortest_actual_gap_lt_inv_degree hd ha.1 hyNe hAB hB1 hA hB
    (fun α β hα hβ hlt h1=>hSm 0 α β (by simpa using hα) (by simpa using hβ) hlt h1)).trans_le
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd))
  have hyC:y∈criticalIter d a '' littleFill L:=actual_global_characteristic_mark_in_little_value_phase
    hd ha.1 hx hn L hU hVb hVf hSkip h0 hxK hi hA hB hcU hAvoid
  have hRec:=actual_satellite_return_implies_narrow_recurrence hd hn ha L hU hVc hVb hVf hSkip h0 hyC
    hAB hB1 hA hB hAP hFix hcU
  obtain ⟨r,hrM,hrP,hrA,hrB,haW,hAll⟩:=
    actual_shortest_portrait_parameter_wake_general hd E hE ha.1 hAB hB1 hn hA hB hAP hBP hFix hRepN hSm
      (fun j α hα=>(hEx j α hα).1)
  have hAL:PeriodicLanded E r (phaseAngle A):=⟨norm_phaseAngle A,⟨p*q,hn,hAP⟩,hrA⟩
  have hBL:PeriodicLanded E r (phaseAngle B):=⟨norm_phaseAngle B,⟨p*q,hn,hBP⟩,hrB⟩
  obtain ⟨u,v,z,hLink,hz,hPrim,hru,hrv,_,_,_⟩:=
    actual_satellite_portrait_parameter_link hd hq E hE ha hy hAB hShort hA hAP hAM hrP hAL hBL haW hAll
  obtain ⟨haC,hbC⟩:=actual_paired_narrow_copy_mem hd hn E ha hb hCut hAB hB1 hAP hBP hrP hAL hBL haW hRec.2
  let S:Stage hd E a p q:=
    ⟨y,A,B,r,z,v,hq,ha.1,hy,ha.2.1 y p hy.periodic,hAB,hShort,hA,hB,hAP,hBP,hAM,
      hSm,(fun j α hα=>(hEx j α hα).1),hAL,hBL,haW,hAll,hz,hPrim,hLink.hb,hrv,haC⟩
  exact ⟨u,S,hLink,hru,hbC,i,hi,rfl,hyC⟩


end GeneralMultibrot.ActualStageFromPhysicalReturnStrong
