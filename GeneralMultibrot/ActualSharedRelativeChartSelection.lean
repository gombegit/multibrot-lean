/-
Stronger symmetric eventual-mark paired satellite return: the next proposed
dividing mark and full physical characteristic pair correspond. The
two straightened maps have exactly the same next value-recurrence
test; either the next actual polynomial-like restrictions exist at
both parameters or the first failure time is identical. A successful
step preserves all higher-period physical mark incidences needed for
the next recursion, without a symbolic tuning assumption.
-/
module
public import GeneralMultibrot.ActualRelativeProtectedMarkPiece
public import GeneralMultibrot.ActualPairedSatelliteStep
public import GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
public import GeneralMultibrot.ActualSuppliedChartCommonCharacteristic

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
namespace GeneralMultibrot.ActualSharedRelativeChartSelection
set_option maxHeartbeats 4000000




/-- Verified shared true old-relative dividing chart data, with
complete actual source phase correspondence. Retained to transfer
future protected marks throughout ALL normalized puzzle depths. -/
structure SharedRelativeCharts {d n:ℕ} {hd:2≤d} {a b:ℂ} (S:StrongPairedReturn d hd a b n) where
  Ca : ModelChart S.base.left
  Cb : ModelChart S.base.right
  x : ℂ
  y : ℂ
  q : ℕ
  hq : 2≤q
  hxK : x∈littleFill S.base.left.L
  hyK : y∈littleFill S.base.right.L
  hxP : ExactPeriodicPoint d a x n
  hyP : ExactPeriodicPoint d b y n
  hxMod : ExactPeriodicPoint d Ca.a (Ca.J x) 1
  hyMod : ExactPeriodicPoint d Cb.a (Cb.J y) 1
  hDivA : ∃u∈actualLandedPhases d hd Ca.a (Ca.J x),∃v∈actualLandedPhases d hd Ca.a (Ca.J x),u≠v
  hDivB : ∃u∈actualLandedPhases d hd Cb.a (Cb.J y),∃v∈actualLandedPhases d hd Cb.a (Cb.J y),u≠v
  hΘ : actualLandedPhases d hd a x=actualLandedPhases d hd b y
  hPer : ∀u∈actualLandedPhases d hd a x,u^(d^(n*q))=u
  hTwo : ∃u∈actualLandedPhases d hd a x,∃v∈actualLandedPhases d hd a x,u≠v
  Ha : ℂ→ℂ
  Hb : ℂ→ℂ
  hBijA : BijOn Ha (actualLandedPhases d hd a x) (actualLandedPhases d hd Ca.a (Ca.J x))
  hBijB : BijOn Hb (actualLandedPhases d hd b y) (actualLandedPhases d hd Cb.a (Cb.J y))
  hLimA : ∀u∈actualLandedPhases d hd a x,
    Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J (rayPt (fun p=>globalChi d hd p.1 p.2) a u t))) (𝓝[>] 0) (𝓝 (Ha u))
  hLimB : ∀u∈actualLandedPhases d hd b y,
    Tendsto (fun t=>globalPhi d hd Cb.a (Cb.J (rayPt (fun p=>globalChi d hd p.1 p.2) b u t))) (𝓝[>] 0) (𝓝 (Hb u))

theorem actual_shared_relative_charts_exists {d n:ℕ} (hd:2≤d)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    (Sfull:StrongPairedReturn d hd a b n):Nonempty (SharedRelativeCharts Sfull):=by
  classical
  let S:=Sfull.base
  let La:=S.left.L
  let Lb:=S.right.L
  obtain ⟨a',ha',Ja,Va,hJa0,hJac,hJai,hVao,hKaVa,hVaU,hConja,hImga,hOpena⟩:=
    actual_repellingInfinite_little_return_straightens hd S.hn ha La
      S.left.hU S.left.hVc S.left.hVb S.left.hVf S.left.hSkip S.left.h0
  obtain ⟨b',hb',Jb,Vb,hJb0,hJbc,hJbi,hVbo,hKbVb,hVbU,hConjb,hImgb,hOpenb⟩:=
    actual_repellingInfinite_little_return_straightens hd S.hn hb Lb
      S.right.hU S.right.hVc S.right.hVb S.right.hVf S.right.hSkip S.right.h0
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
    fun u hu=>(hPhase u hu).2,fun u hu=>(hPhase' u hu).2⟩⟩

/-- Complete actual normalized depth-m puzzle marking from the shared
chart data; its same physical index set is nonempty. -/
theorem actual_shared_relative_puzzle_marking {d n:ℕ} (hd:2≤d) {a b:ℂ}
    (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    {S:StrongPairedReturn d hd a b n} (C:SharedRelativeCharts S) (m:ℕ):
    ∃M:PairedPuzzleMarking S C.Ca C.Cb C.x C.y m,M.X.Nonempty:=by
  obtain ⟨M⟩:=actual_complete_relative_puzzle_marking hd (by have := C.hq;omega:0<C.q) ha hb hCut S C.Ca C.Cb
    C.hxK C.hyK C.hxP C.hyP C.hΘ C.hPer C.hTwo C.Ha C.Hb C.hBijA C.hBijB C.hLimA C.hLimB m
  obtain ⟨u,hu,v,hv,hne⟩:=C.hTwo
  have hFx:(criticalIter d a)^[n] C.x=C.x:=C.hxP.periodic.2
  have hRetx(j:ℕ):((criticalIter d a)^[n])^[j] C.x=C.x:=by
    induction j with
    | zero=>rfl
    | succ j ih=>rw [iterate_succ_apply',ih,hFx]
  have hPow:u^(d^(n*m))∈actualLandedPhases d hd a C.x:=by
    refine ⟨by simp [norm_pow,hu.1],?_⟩
    have e:=image_ray_lands hd (globalChart d hd) ha.1 hu.1 (n*m) hu.2
    have he:orbitPoint d a C.x (n*m)=C.x:=by rw [orbitPoint,iterate_mul];exact hRetx m
    rwa [he] at e
  have huX:u∈physicalFullPulledPhases S.base.left m C.x:=mem_iUnion₂.mpr
    ⟨u^(d^(n*m)),hPow,hu.1,rfl,C.x,C.hxK,hRetx m,hu.2⟩
  exact ⟨M,u,M.Xleft.symm ▸ huX⟩

/-- All critical-pair component relations of these SAME charts, at
independent cap heights. -/
theorem actual_shared_relative_chart_tableau {d n:ℕ} (hd:2≤d) {a b:ℂ}
    (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    {S:StrongPairedReturn d hd a b n} (C:SharedRelativeCharts S) (m i j:ℕ) {R R':ℝ} (hR:0<R) (hR':0<R'):
    criticalOrbit d C.Ca.a j∈connectedComponentIn (puzzleRegion hd C.Ca.a
      (pulledPhases d m (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x))) R) (criticalOrbit d C.Ca.a i)↔
    criticalOrbit d C.Cb.a j∈connectedComponentIn (puzzleRegion hd C.Cb.a
      (pulledPhases d m (actualLandedPhases d hd C.Cb.a (C.Cb.J C.y))) R') (criticalOrbit d C.Cb.a i):=by
  obtain ⟨M,hM⟩:=actual_shared_relative_puzzle_marking hd ha hb hCut C m
  exact (actual_normalized_critical_puzzle_height hd C.Ca.ha C.hxMod m i j hR one_pos).trans
    ((actual_paired_relative_slit_components hd (by have := C.hq;omega:0<C.q) ha hb hCut M C.hPer hM i j).trans
    (actual_normalized_critical_puzzle_height hd C.Cb.ha C.hyMod m i j one_pos hR'))

/-- Protected eventual mark relative incidence in these SAME
normalized charts, every depth and arbitrary positive caps. -/
theorem actual_shared_relative_chart_protected_mark {d n h r k p:ℕ} (hd:2≤d) (hr:0<r)
    {a b z w u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    {S:StrongPairedReturn d hd a b n} (C:SharedRelativeCharts S)
    (hu:u∈eventualPhaseSet d h r) (hzP:ExactPeriodicPoint d a (orbitPoint d a z k) p) (hnp:n<p)
    (hz:z∈littleFill S.base.left.L) (hw:w∈littleFill S.base.right.L)
    (hzL:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>] 0) (𝓝 z))
    (hwL:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 w))
    (m:ℕ) {R R':ℝ} (hR:0<R) (hR':0<R'):
    C.Ca.J z∈connectedComponentIn (puzzleRegion hd C.Ca.a (pulledPhases d m (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x))) R) 0↔
    C.Cb.J w∈connectedComponentIn (puzzleRegion hd C.Cb.a (pulledPhases d m (actualLandedPhases d hd C.Cb.a (C.Cb.J C.y))) R') 0:=by
  obtain ⟨M,hM⟩:=actual_shared_relative_puzzle_marking hd ha hb hCut C m
  exact actual_protected_mark_relative_piece_membership hd (by have := C.hq;omega:0<C.q) hr
    ha hb hCut M hM C.hPer C.hxP hu hzP hnp hz hw hzL hwL hR hR'

end GeneralMultibrot.ActualSharedRelativeChartSelection
