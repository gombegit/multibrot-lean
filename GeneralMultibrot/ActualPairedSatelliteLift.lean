/-
Lift an actual selected satellite model return through the old chart,
then package genuine next tracked return and exact all old-point
survivor-side criterion. This is the recursive analytic/geometric
interface independent of the other parameter.
-/
module
public import GeneralMultibrot.ActualPairedSatelliteState
public import GeneralMultibrot.ActualIntrinsicDividerCharacteristic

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
namespace GeneralMultibrot.ActualPairedSatelliteLift
set_option maxHeartbeats 3000000

/-- An actual normalized model has a dividing fixed point; its
physical preimage in the old true little fill is a noncritical mark
of EXACT old global period using the tracked intersection invariant. -/
theorem actual_tracked_return_has_intrinsic_divider {d n:ℕ} (hd:2≤d) (hn:0<n)
    {c a:ℂ} (hc:c∈RepellingInfinite d) (ha:a∈RepellingInfinite d)
    (T:TrackedReturn d hd c n)
    {J:ℂ→ℂ} {V0:Set ℂ}
    (hJc:ContinuousOn J T.L.V) (hJi:InjOn J T.L.V)
    (hVo:IsOpen V0) (hKV:littleFill T.L⊆V0) (hVU:V0⊆T.L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill T.L=filledJuliaSet d a) :
    ∃x∈littleFill T.L,ExactPeriodicPoint d c x n∧J x≠0∧
      (∃v∈actualLandedPhases d hd a (J x),∃w∈actualLandedPhases d hd a (J x),v≠w) :=by
  obtain ⟨b,hb,hRb,u,hu,hPer,hNe,huL⟩:=actual_dividing_fixed_point_exists hd ha.1
    (fun z hz=>ha.2.1 z 1 ⟨one_pos,hz⟩)
  have hB:criticalIter d a b=b:=hb
  have hBK:b∈filledJuliaSet d a:=by
    obtain ⟨r,hr,huP⟩:=hPer
    have hE:u∈eventualPhaseSet d 0 r:=⟨hu,by simpa using huP⟩
    have he:=actual_eventual_landingPoint_in_filled hd hr ha.1 hE
    rwa [landingPoint_eq huL] at he
  obtain ⟨x,hx,hxJ⟩:∃x∈littleFill T.L,J x=b:=by
    have e:b∈J '' littleFill T.L:=hImg.symm ▸ hBK
    exact e
  have hKVL:littleFill T.L⊆T.L.V:=(littleFill_subset_U T.L).trans (subset_closure.trans T.L.closureIn)
  have hFx:(criticalIter d c)^[n] x=x:=by
    apply hJi (hKVL (littleFill_return_invariant T.L hx)) (hKVL hx)
    rw [hConj x (hKV hx),hxJ,hB]
  have hJx:J x≠0:=by
    rw [hxJ]
    intro he
    have hh:=ha.2.2 (show criticalOrbit d a 1=criticalOrbit d a 0 by
      rw [criticalOrbit_one_of_pos (by omega : 0<d),criticalOrbit_zero];simpa [he,criticalIter,zero_pow (by omega : d≠0)] using hB)
    omega
  have hDiv:∃v∈actualLandedPhases d hd a (J x),∃w∈actualLandedPhases d hd a (J x),v≠w:=by
    have hUdu:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a (u^d)) (𝓝[>] 0) (𝓝 b):=by
      have he:=image_ray_lands hd (globalChart d hd) ha.1 hu 1 huL
      rwa [pow_one,hb] at he
    rw [hxJ]
    exact ⟨u,⟨hu,huL⟩,u^d,⟨by simp [norm_pow,hu],hUdu⟩,hNe.symm⟩
  exact ⟨x,hx,actual_intrinsic_divider_exact_global_period hd hn hc.1 ha.1 T.L hJc hJi hVo hKV hVU hConj hImg
    hx hFx hJx hDiv T.hMarks,hJx,hDiv⟩

/-- Exact lifted next true tracked return, including common physical
divider in the child and exact survivor membership for all old
points avoiding that divider. -/
theorem actual_lift_selected_tracked_satellite {d n q:ℕ} (hd:2≤d) (hn:0<n) (hq:2≤q)
    {c a x:ℂ} (hc:c∈RepellingInfinite d) (ha:a∈RepellingInfinite d)
    (T:TrackedReturn d hd c n) (hx:x∈littleFill T.L) (hPer:ExactPeriodicPoint d c x n)
    {J:ℂ→ℂ} {V0:Set ℂ} (hJ0:J 0=0)
    (hJc:ContinuousOn J T.L.V) (hJi:InjOn J T.L.V)
    (hVo:IsOpen V0) (hKV:littleFill T.L⊆V0) (hVU:V0⊆T.L.U)
    (hOpen:∀W:Set ℂ,IsOpen W→W⊆T.L.V→IsOpen (J '' W))
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill T.L=filledJuliaSet d a)
    {A B P Q:ℝ} (hG:NextGap (landingAngles d hd c x) A B)
    (hAP:(phaseAngle A)^(d^(n*q))=phaseAngle A)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→n*q≤j)
    (hPQ:NextGap (landingAngles d hd a (J x)) P Q) (hQ1:Q<P+1)
    (hSel:J '' (littleFill T.L∩gapSector hd c x A B)=filledJuliaSet d a∩gapSector hd a (J x) P Q)
    (hPP:(phaseAngle P)^(d^q)=phaseAngle P)
    (hPM:∀j:ℕ,0<j→(phaseAngle P)^(d^j)=phaseAngle P→q≤j)
    (hOrb:∀j:ℕ,((criticalIter d a)^[q])^[j] a∈gapSector hd a (J x) P Q) :
    ∃N:TrackedReturn d hd c (n*q),
      littleFill N.L⊆littleFill T.L∧x∈littleFill N.L∧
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
  refine ⟨Tnew,hNest,hxN,?_⟩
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

end GeneralMultibrot.ActualPairedSatelliteLift
