/- Actual shared relative charts using the genuinely globally
normalized straightening witnesses. The existing common-part
construction is preserved, rather than guessing new chart labels. -/
module
public import GeneralMultibrot.ActualSharedRelativeChartSelection
public import GeneralMultibrot.ActualAKLSGlobalHybridChart

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCommonInitialPortrait GeneralMultibrot.ActualCommonSatelliteInitialChoice
open GeneralMultibrot.ActualCommonRayPairOrbitTransfer GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.ActualPeriodicLandingSurvivorTransfer GeneralMultibrot.ActualInitialSatelliteSurvivorData
open GeneralMultibrot.ActualSatelliteMarkedIntersections GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
open GeneralMultibrot.ActualHybridChildSurvivorCharacterization
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualIntrinsicDividerCharacteristic GeneralMultibrot.ActualHybridIntrinsicDivider
open GeneralMultibrot.ActualLiftSatelliteModelSurvivors GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualPairedSatelliteLift GeneralMultibrot.ActualSuppliedChartCommonCharacteristic
open GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualRelativeSlitGraph
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRelativeProtectedMarkPiece GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSGlobalHybridChart
open Bornology
namespace GeneralMultibrot.ActualAKLSSharedNormalizedCharts
set_option maxHeartbeats 4000000

theorem actual_shared_relative_charts_of_supplied_models {d n:ℕ} (hd:2≤d)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    (Sfull:StrongPairedReturn d hd a b n)
    (Ca0:ModelChart Sfull.base.left)(Cb0:ModelChart Sfull.base.right):
    ∃C:SharedRelativeCharts Sfull,C.Ca=Ca0∧C.Cb=Cb0:=by
  classical
  let S:=Sfull.base
  let La:=S.left.L
  let Lb:=S.right.L
  obtain ⟨a',ha',Ja,Va,hJa0,hJac,hJai,hVao,hKaVa,hVaU,hConja,hImga,hOpena⟩:=Ca0
  obtain ⟨b',hb',Jb,Vb,hJb0,hJbc,hJbi,hVbo,hKbVb,hVbU,hConjb,hImgb,hOpenb⟩:=Cb0
  obtain ⟨x,hxK,hx,hJx,hDiv⟩:=actual_tracked_return_has_intrinsic_divider hd S.hn ha ha' S.left
    hJac hJai hVao hKaVa hVaU hConja hImga
  have hAvoidA:=actual_return_orbit_avoids_periodic ha hx.periodic
  obtain ⟨q,hq,Ha,A,B,P,Q,hBij,hPhase,hG,hB1,hAP,hAM,hCrit,hPQ,hQ1,hEnds,hSel,ha'S,hRep,Pper,Pmin,hRec,hOpp⟩:=
    actual_intrinsic_divider_selects_characteristic hd S.hn ha.1 ha'.1 La S.left.h0 hxK
      hx (ha.2.1 x n hx.periodic) hJa0 hJac hJai hOpena hImga hVao hKaVa hVaU hConja hJx hDiv hAvoidA
  have hnq:0<n*q:=Nat.mul_pos S.hn (by omega)
  have hA:phaseAngle A∈eventualPhaseSet d 0 (n*q):=⟨norm_phaseAngle A,by simpa using hAP⟩
  have hBP:(phaseAngle B)^(d^(n*q))=phaseAngle B:=
    periodic_anchor_forces_every_landing_phase hd ha.1 hx (norm_ne_zero_iff.1 ((zero_lt_one.trans (ha.2.1 x n hx.periodic)).ne'))
      hnq (norm_phaseAngle A) (norm_phaseAngle B) hG.1 hG.2.1 hAP
  have hB:phaseAngle B∈eventualPhaseSet d 0 (n*q):=⟨norm_phaseAngle B,by simpa using hBP⟩
  obtain ⟨y,hAb,hBb⟩:ActualColand d hd b (phaseAngle A) (phaseAngle B):=
    (actual_eventual_lamination_of_indistinguishable hd hnq hA hB ha hb hCut).1 ⟨x,hG.1,hG.2.1⟩
  obtain ⟨hy,hPortrait,hFull,_⟩:=actual_common_full_periodic_portrait hd hnq ha hb hCut hx hA hG.1 hAb
  have hyK:y∈littleFill Lb:=S.higherMarkTransfer hnq le_rfl hA hx hG.1 hAb hxK
  have hG':NextGap (landingAngles d hd b y) A B:=hPortrait ▸ hG
  have hSide(j:ℕ):((criticalIter d a)^[n])^[j] 0∈gapSector hd a x A B↔
    ((criticalIter d b)^[n])^[j] 0∈gapSector hd b y A B:=
    actual_shared_ray_pair_returnOrbit_side hd hnq ha hb hCut hG.2.2.1 hB1 hG.1 hG.2.1 hG'.1 hG'.2.1 hA hB n j
  have hCritB:(criticalIter d b)^[n] 0∈gapSector hd b y A B:=by
    have h:=hSide 1
    simpa only [iterate_one] using h.1 (by simpa only [iterate_one] using hCrit)
  have hA1:phaseAngle (A+1)=phaseAngle A:=by simpa using phaseAngle_add_int A 1
  have hA1a:A+1∈landingAngles d hd a x:=by simpa using landingAngles_add_int hG.1 1
  have hA1b:A+1∈landingAngles d hd b y:=by simpa using landingAngles_add_int hG'.1 1
  have hA1E:phaseAngle (A+1)∈eventualPhaseSet d 0 (n*q):=hA1.symm ▸ hA
  have hOppB:((criticalIter d b)^[n])^[q] 0∈gapSector hd b y B (A+1):=
    (actual_shared_ray_pair_returnOrbit_side hd hnq ha hb hCut hB1 (by linarith [hG.2.2.1]:A+1<B+1)
      hG.2.1 hA1a hG'.2.1 hA1b hB hA1E n q).1 hOpp
  have hAvoidB:=actual_return_orbit_avoids_periodic hb hy.periodic
  obtain ⟨Hb,P',Q',hBij',hCard',hPhase',hPQ',hQ1',hEnds',hSel',hb'S,hRep',Pper',Pmin',hRec',hOpp'⟩:=
    actual_supplied_chart_common_characteristic hd S.hn hq hb.1 hb'.1 Lb S.right.h0 hyK
      hy (hb.2.1 y n hy.periodic) hJb0 hJbc hJbi hOpenb hImgb hVbo hKbVb hVbU hConjb
      hG' hB1 hAP hAM hCritB hOppB hAvoidB

  let Ca:ModelChart Sfull.base.left:=⟨a',ha',Ja,Va,hJa0,hJac,hJai,hVao,hKaVa,hVaU,hConja,hImga,hOpena⟩
  let Cb:ModelChart Sfull.base.right:=⟨b',hb',Jb,Vb,hJb0,hJbc,hJbi,hVbo,hKbVb,hVbU,hConjb,hImgb,hOpenb⟩
  have hΘ:actualLandedPhases d hd a x=actualLandedPhases d hd b y:=by
    ext u
    constructor
    · intro hu
      obtain ⟨t,ht⟩:=exists_real_angle hu.1
      have he:t∈landingAngles d hd a x:=by
        change Tendsto (rayPt _ a (phaseAngle t)) _ _
        rw [ht];exact hu.2
      have hB:t∈landingAngles d hd b y:=hPortrait ▸ he
      refine ⟨hu.1,?_⟩
      change Tendsto (rayPt _ b u) _ _
      rw [←ht];exact hB
    · intro hu
      obtain ⟨t,ht⟩:=exists_real_angle hu.1
      have he:t∈landingAngles d hd b y:=by
        change Tendsto (rayPt _ b (phaseAngle t)) _ _
        rw [ht];exact hu.2
      have hB:t∈landingAngles d hd a x:=hPortrait.symm ▸ he
      refine ⟨hu.1,?_⟩
      change Tendsto (rayPt _ a u) _ _
      rw [←ht];exact hB
  have hPer(u:ℂ)(hu:u∈actualLandedPhases d hd a x):u^(d^(n*q))=u:=by simpa using (hFull hu).2
  have hNe:=ActualCharacteristicGapWidth.phaseAngle_ne_of_strict_turn hG.2.2.1 hB1
  have hTwo:∃u∈actualLandedPhases d hd a x,∃v∈actualLandedPhases d hd a x,u≠v:=
    ⟨phaseAngle A,⟨norm_phaseAngle A,hG.1⟩,phaseAngle B,⟨norm_phaseAngle B,hG.2.1⟩,hNe⟩
  have hModPerA:ExactPeriodicPoint d Ca.a (Ca.J x) 1:=by
    apply exact_fixed
    change criticalIter d a' (Ja x)=Ja x
    have e:(criticalIter d a)^[n] x=x:=hx.periodic.2
    rw [←hConja x (hKaVa hxK),e]
  have hModPerB:ExactPeriodicPoint d Cb.a (Cb.J y) 1:=by
    apply exact_fixed
    change criticalIter d b' (Jb y)=Jb y
    have e:(criticalIter d b)^[n] y=y:=hy.periodic.2
    rw [←hConjb y (hKbVb hyK),e]
  have hDivB:∃u∈actualLandedPhases d hd Cb.a (Cb.J y),∃v∈actualLandedPhases d hd Cb.a (Cb.J y),u≠v:=
    ⟨Hb (phaseAngle A),hBij'.mapsTo ⟨norm_phaseAngle A,hG'.1⟩,Hb (phaseAngle B),hBij'.mapsTo ⟨norm_phaseAngle B,hG'.2.1⟩,
      (fun e=>hNe (hBij'.injOn ⟨norm_phaseAngle A,hG'.1⟩ ⟨norm_phaseAngle B,hG'.2.1⟩ e))⟩

  exact ⟨⟨Ca,Cb,x,y,q,hq,hxK,hyK,hx,hy,hModPerA,hModPerB,hDiv,hDivB,hΘ,hPer,hTwo,Ha,Hb,hBij,hBij',
    fun u hu=>(hPhase u hu).2,fun u hu=>(hPhase' u hu).2⟩,rfl,rfl⟩

/-- The actual shared relative marking tableau can be based on
global QC charts with rigorously normalized exterior slopes. -/
theorem actual_shared_global_normalized_charts_exists {d n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (S:StrongPairedReturn d hd a b n):
    ∃C:SharedRelativeCharts S,
      ∃bA bB:NoWanderingDomains.BeltramiCoeff,∃α β:ℂ,
      NoWanderingDomains.IsQCAnalytic C.Ca.J bA∧NoWanderingDomains.IsQCAnalytic C.Cb.J bB∧
      α≠0∧β≠0∧Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α)∧
      Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β):=by
  obtain ⟨Ca,bA,α,hCa,hα,hαInf⟩:=actual_global_normalized_model_chart_exists hd S.base.hn ha S.base.left
  obtain ⟨Cb,bB,β,hCb,hβ,hβInf⟩:=actual_global_normalized_model_chart_exists hd S.base.hn hb S.base.right
  obtain ⟨C,hC1,hC2⟩:=actual_shared_relative_charts_of_supplied_models hd ha hb hCut S Ca Cb
  exact ⟨C,bA,bB,α,β,hC1.symm ▸ hCa,hC2.symm ▸ hCb,hα,hβ,hC1.symm ▸ hαInf,hC2.symm ▸ hβInf⟩

end GeneralMultibrot.ActualAKLSSharedNormalizedCharts
