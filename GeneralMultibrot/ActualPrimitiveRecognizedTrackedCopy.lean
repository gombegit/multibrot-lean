/- Actual common primitive copy from a tracked little return and
a full-absolute-period TWO-ray portrait at a point of that return.
Characteristic rotation, the critical-value marked phase, recurrence,
parameter wake, unique defining primitive center and true copy
membership of BOTH parameters are derived. The only missing
recognition datum is the actual two-ray portrait itself. -/
module
public import GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
public import GeneralMultibrot.ActualPrimitivePortraitCenter
public import GeneralMultibrot.ActualPrimitivePortraitTwoPhases
public import GeneralMultibrot.ActualNarrowCopyLocus
public import GeneralMultibrot.ActualRepellingInfiniteRawSatelliteMarks
public import GeneralMultibrot.MultiplierChartGlobal
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy GeneralMultibrot.ActualPrimitivePortraitCenter
open GeneralMultibrot.ActualPrimitiveNarrowConnected GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualCharacteristicSector GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualCharacteristicParameterWakeGeneral GeneralMultibrot.ActualRepellingInfiniteRawSatelliteMarks
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.ActualShortestPortraitSector (exact_periodic_shift)
open GeneralMultibrot.UnramifiedRaySwitch (PeriodicLanded)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4800000

structure ActualRecognizedTrackedPrimitiveCopy {d p:ℕ}(hd:2≤d)(a b:ℂ) where
  center:ℂ
  centerExact:IsCenter d center p
  W:PrimitiveCopyMember (p:=p) hd center
  hA:a∈actualNarrowCopy hd W.E p W.A W.B W.r
  hB:b∈actualNarrowCopy hd W.E p W.A W.B W.r
  compact:IsCompact (actualNarrowCopy hd W.E p W.A W.B W.r)
  connected:IsConnected (actualNarrowCopy hd W.E p W.A W.B W.r)

theorem actual_recognized_tracked_primitive_copy {d p:ℕ}(hd:2≤d)(hp:2≤p)
    (E:ExteriorData d)(hE:∀z,E.chart z=parameterPhi d hd z)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (T:TrackedReturn d hd a p){x:ℂ}(hx:x∈littleFill T.L)(hxP:ExactPeriodicPoint d a x p)
    {θ θ':ℝ}(hθ:θ∈landingAngles d hd a x)(hθ':θ'∈landingAngles d hd a x)
    (hne:phaseAngle θ≠phaseAngle θ')(hPer:(phaseAngle θ)^(d^p)=phaseAngle θ):
    Nonempty (ActualRecognizedTrackedPrimitiveCopy (p:=p) hd a b):=by
  classical
  have hp0:0<p:=by omega
  have hMin:∀j:ℕ,0<j→(phaseAngle θ)^(d^j)=phaseAngle θ→p≤j:=by
    intro j hj hfix
    have e:=image_ray_lands hd (globalChart d hd) ha.1 (norm_phaseAngle θ) j hθ
    rw[hfix] at e
    have hJ:orbitPoint d a x j=x:=tendsto_nhds_unique e hθ
    obtain ⟨q,hq⟩:=(show IsPeriodicPt (criticalIter d a) j x from hJ).minimalPeriod_dvd
    rw[hxP.2] at hq
    exact Nat.le_of_dvd hj ⟨q,hq⟩
  have hRep:1<‖cycleMultiplier d a x p‖:=ha.2.1 x p hxP.periodic
  obtain ⟨i,hi,A,B,_,_,hAB,hB1,hA,hB,hAP,hBP,hAM,hFix,hRep',hcU,hSm,hEx,hNo⟩:=
    actual_repelling_characteristic_sector hd ha.1 hxP hRep hp0 hθ hθ' hne hPer hMin
  let y:=orbitPoint d a x i
  have hy:ExactPeriodicPoint d a y p:=exact_periodic_shift hxP i
  have hyNe:y≠0:=by
    intro he
    have hμ0:cycleMultiplier d a y p=0:=(cycleMultiplier_eq_zero_iff hd a y p).2
      ⟨0,hp0,by simpa using he⟩
    rw[hμ0,norm_zero] at hRep'
    linarith
  have hShort:B-A<1/2:=(shortest_actual_gap_lt_inv_degree hd ha.1 hyNe hAB hB1 hA hB
      (fun α β hα hβ hl hr=>hSm 0 α β (by simpa using hα) (by simpa using hβ) hl hr)).trans_le
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd))
  have hyC:y∈criticalIter d a ''littleFill T.L:=actual_global_characteristic_mark_in_little_value_phase
    hd ha.1 hxP hp0 T.L T.hU T.hVb T.hVf T.hSkip T.h0 hx hi hA hB hcU hNo
  have hRec:=actual_satellite_return_implies_narrow_recurrence hd hp0 ha T.L T.hU T.hVc T.hVb T.hVf T.hSkip T.h0 hyC
    hAB hB1 hA hB hAP hFix hcU
  obtain ⟨r,hrM,hrP,hrA,hrB,haW,hAll⟩:=
    actual_shortest_portrait_parameter_wake_general hd E hE ha.1 hAB hB1 hp0 hA hB hAP hBP hFix hRep' hSm
      (fun j α hα=>(hEx j α hα).1)
  have hAL:PeriodicLanded E r (phaseAngle A):=⟨norm_phaseAngle A,⟨p,hp0,hAP⟩,hrA⟩
  have hBL:PeriodicLanded E r (phaseAngle B):=⟨norm_phaseAngle B,⟨p,hp0,hBP⟩,hrB⟩
  have haNo:a∉parabolicReturnParameters d p:=by
    intro h
    obtain ⟨z,hz,hμ⟩:=h
    have e:=ha.2.1 z p hz
    rw[hμ,norm_one] at e
    exact (lt_irrefl _ e)
  obtain ⟨center,hCenter,_,_,hCenterMem,_⟩:=actual_primitive_portrait_parameter_center hd hp E hE
    ha.1 hy haNo hAB hShort hA hAP hAM hrP hAL hBL haW hAll
  obtain ⟨haC,hbC⟩:=actual_paired_narrow_copy_mem hd hp0 E ha hb hCut hAB hB1 hAP hBP hrP hAL hBL haW hRec.2
  have hRoot:∃N:ℕ,0<N∧∃z:ℂ,orbitPoint d r z N=z∧cycleMultiplier d r z N=1:=by
    obtain ⟨z,hz,hμ⟩:=hrP
    exact ⟨p,hp0,z,hz.2,hμ⟩
  obtain ⟨hN,hNc⟩:=actual_primitive_narrow_copy_connected hd E hE ha.1 hy hRep' hAB hB1 hA hB hAP hBP hAM hSm
    (fun j α hα=>(hEx j α hα).1) hAL hBL haW hAll hRoot
  let W:PrimitiveCopyMember (p:=p) hd center:=
    ⟨E,hE,a,y,r,ha.1,hy,hRep',A,B,hAB,hB1,hA,hB,hAP,hBP,hAM,hSm,
      (fun j α hα=>(hEx j α hα).1),hAL,hBL,hrP,haW,hAll,hCenterMem⟩
  exact ⟨⟨center,hCenter,W,haC,hbC,hN,hNc⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
