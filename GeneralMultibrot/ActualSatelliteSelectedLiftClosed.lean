/- Retain the actual selected satellite lift AND its literal physical closed characteristic-sector inclusion. The closed inclusion is obtained from the same model child, not an independently chosen old/new pair. -/
module
public import GeneralMultibrot.ActualPairedSatelliteState
public import GeneralMultibrot.ActualIntrinsicDividerCharacteristic
public import GeneralMultibrot.ActualPairedSatelliteLift
public import GeneralMultibrot.ActualInverseSectorEveryVertex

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
open GeneralMultibrot.ActualDividingFixedPoint
open GeneralMultibrot.ActualPairedSatelliteLift GeneralMultibrot.ActualInverseSectorEveryVertex
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink (physicalStrip_eq_angle_ray)
namespace GeneralMultibrot.ActualSatelliteSelectedLiftClosed
set_option maxHeartbeats 3000000

theorem actual_lift_selected_tracked_satellite_closed {d n q:ℕ} (hd:2≤d) (hn:0<n) (hq:2≤q)
    {c a x:ℂ} (hc:c∈RepellingInfinite d) (ha:a∈RepellingInfinite d)
    (T:TrackedReturn d hd c n) (hx:x∈littleFill T.L) (hPer:ExactPeriodicPoint d c x n)
    {J:ℂ→ℂ} {V0:Set ℂ} (hJ0:J 0=0)
    (hJc:ContinuousOn J T.L.V) (hJi:InjOn J T.L.V)
    (hVo:IsOpen V0) (hKV:littleFill T.L⊆V0) (hVU:V0⊆T.L.U)
    (hOpen:∀W:Set ℂ,IsOpen W→W⊆T.L.V→IsOpen (J '' W))
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill T.L=filledJuliaSet d a)
    {A B P Q:ℝ} (hG:NextGap (landingAngles d hd c x) A B) (hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^(n*q))=phaseAngle A)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→n*q≤j)
    (hPQ:NextGap (landingAngles d hd a (J x)) P Q) (hQ1:Q<P+1)
    (hSel:J '' (littleFill T.L∩gapSector hd c x A B)=filledJuliaSet d a∩gapSector hd a (J x) P Q)
    (hPP:(phaseAngle P)^(d^q)=phaseAngle P)
    (hPM:∀j:ℕ,0<j→(phaseAngle P)^(d^j)=phaseAngle P→q≤j)
    (hOrb:∀j:ℕ,((criticalIter d a)^[q])^[j] a∈gapSector hd a (J x) P Q) :
    ∃N:TrackedReturn d hd c (n*q),
      littleFill N.L⊆littleFill T.L∧x∈littleFill N.L∧
      (((criticalIter d c)^[n]) '' littleFill N.L)⊆closure (gapSector hd c x A B)∧
      (∀z∈littleFill T.L,(∀j:ℕ,orbitPoint d c z (n+n*q*j)≠x)→
        (z∈littleFill N.L↔∀j:ℕ,orbitPoint d c z (n+n*q*j)∈gapSector hd c x A B)) :=by
  have hModFix:criticalIter d a (J x)=J x:=by
    have hF:(criticalIter d c)^[n] x=x:=hPer.periodic.2
    rw [←hConj x (hKV hx),hF]
  have hModPer:ExactPeriodicPoint d a (J x) 1:=exact_fixed hModFix
  obtain ⟨M,N,hMU,hMC,hMB,hMF,hMS,hM0,hX,hA,hInc,hExact,hSurv,
    hNU0,hNV0,hNU',hNV',hNU,hNC,hNB,hNF,hNS,hN0,hNest,hNImg⟩:=
    actual_lift_satellite_model_with_survivors hd hn hq ha T.L T.h0 hJ0 hJc hJi hVo hKV hVU hOpen hConj hImg
      T.hSkip hModPer hPQ hQ1 hPP hPM hOrb
  have hxM:J x∈littleFill M:=by
    rw [hExact]
    change criticalIter d a (J x)∈criticalIter d a '' littleFill M
    rwa [hModFix]
  have hKVL:littleFill T.L⊆T.L.V:=(littleFill_subset_U T.L).trans (subset_closure.trans T.L.closureIn)
  have hMem(z:ℂ)(hz:z∈littleFill T.L):z∈littleFill N↔J z∈littleFill M:=by
    constructor
    · intro h
      exact hNImg ▸ (mem_image_of_mem J h)
    · intro h
      have hm:J z∈J '' littleFill N:=hNImg.symm ▸ h
      obtain ⟨w,hw,he⟩:=hm
      exact hJi (hKVL (hNest hw)) (hKVL hz) he ▸ hw
  have hxN: x∈littleFill N:=(hMem x hx).2 hxM
  have hMNew:=actual_nested_satellite_marked_intersections hd hq hc.1 hPer (hc.2.1 x n hPer.periodic)
    T.L T.hU T.hVc T.hVb T.h0 T.hMarks N hNU hNC hNB hNF hNS hN0 hxN hNest hG.1 hAP hAM
  let Tnew:TrackedReturn d hd c (n*q):=⟨N,hNU,hNC,hNB,hNF,hNS,hN0,hMNew⟩
  have hClosed:((criticalIter d c)^[n]) '' littleFill N⊆closure (gapSector hd c x A B):=by
    rintro y ⟨z,hz,rfl⟩
    let F:ℂ→ℂ:=(criticalIter d c)^[n]
    have hzOld:z∈littleFill T.L:=hNest hz
    have hyOld:F z∈littleFill T.L:=littleFill_return_invariant T.L hzOld
    have hJz:J z∈littleFill M:=(hMem z hzOld).1 hz
    have hJy:J (F z)∈criticalIter d a '' littleFill M:=by
      rw[hConj z (hKV hzOld)]
      exact mem_image_of_mem _ hJz
    have hJyCl:J (F z)∈closure (gapSector hd a (J x) P Q):=hInc hJy
    have hJyK:J (F z)∈filledJuliaSet d a:=hImg ▸ mem_image_of_mem J hyOld
    have hPL:Tendsto (fun t=>physicalStrip hd a (t,P)) (𝓝[>]0) (𝓝 (J x)):=by
      simp only [physicalStrip_eq_angle_ray]; exact hPQ.1
    have hQL:Tendsto (fun t=>physicalStrip hd a (t,Q)) (𝓝[>]0) (𝓝 (J x)):=by
      simp only [physicalStrip_eq_angle_ray]; exact hPQ.2.1
    have hLine:=actual_closed_pair_line hd ha.1 hPL hQL
    rcases CutTopology.closure_comp hLine.1 _ hJyCl with hIn|hCut
    · have hYImg:J (F z)∈J '' (littleFill T.L∩gapSector hd c x A B):=
        hSel.symm ▸ ⟨hJyK,hIn⟩
      obtain ⟨w,hw,he⟩:=hYImg
      have he':w=F z:=hJi (hKVL hw.1) (hKVL hyOld) he
      exact subset_closure (show F z ∈ gapSector hd c x A B from he' ▸ hw.2)
    · have he:J (F z)=J x:=mem_singleton_iff.mp (hLine.2 ▸ (show J (F z)∈filledJuliaSet d a∩
          (actualClosedRay hd a P (J x)∪actualClosedRay hd a Q (J x)) from ⟨hJyK,hCut⟩))
      have he':F z=x:=hJi (hKVL hyOld) (hKVL hx) he
      rw[show ((criticalIter d c)^[n]) z=F z from rfl,he']
      exact pair_landing_in_sector_closure hd hc.1 hG.2.2.1 hB1 hG.1 hG.2.1
  refine ⟨Tnew,hNest,hxN,hClosed,?_⟩
  intro z hz hAvoid
  have hIter(j:ℕ):(((criticalIter d c)^[n])^[q])^[j] ((criticalIter d c)^[n] z)=orbitPoint d c z (n+n*q*j):=by
    rw [←iterate_mul,←iterate_mul,orbitPoint,Nat.add_comm,iterate_add_apply,Nat.mul_assoc]
  have hAvoid':∀j:ℕ,(((criticalIter d c)^[n])^[q])^[j] ((criticalIter d c)^[n] z)≠x:=by
    intro j
    rw [hIter]
    exact hAvoid j
  have e:=actual_hybrid_child_survivor_characterization hd (by omega:0<q) ha.1 T.L M hJi hKV hVU hConj hImg
    hx hPQ.2.2.1 hQ1 hPQ.1 hPQ.2.1 hSel hInc hExact hSurv hz hAvoid'
  simpa only [hIter] using (hMem z hz).trans e

end GeneralMultibrot.ActualSatelliteSelectedLiftClosed
