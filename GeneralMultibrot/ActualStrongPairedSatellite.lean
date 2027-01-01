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
namespace GeneralMultibrot.ActualStrongPairedSatellite
set_option maxHeartbeats 4000000


/-- The same genuine tracked pair, with exact bidirectional
membership transfer for ALL protected eventual marks. -/
structure StrongPairedReturn (d:ℕ) (hd:2≤d) (a b:ℂ) (n:ℕ) where
  base : PairedReturn d hd a b n
  forward : EventualMarkTransfer (n:=n) hd a b (littleFill base.left.L) (littleFill base.right.L)
  backward : EventualMarkTransfer (n:=n) hd b a (littleFill base.right.L) (littleFill base.left.L)

/-- Initialization of actual paired tracked returns in the genuine
common immediate-satellite branch, or the exact same first failure. -/
theorem actual_initial_strong_paired_satellite_or_escape {d:ℕ} (hd:2≤d) {a b:ℂ}
    (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b) :
    ∃x y:ℂ,∃q:ℕ,2≤q∧ExactPeriodicPoint d a x 1∧ExactPeriodicPoint d b y 1∧
      ∃A B:ℝ,NextGap (landingAngles d hd a x) A B∧NextGap (landingAngles d hd b y) A B∧B<A+1∧
      (phaseAngle A)^(d^q)=phaseAngle A∧
      (∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→q≤j)∧
      ((∃T:StrongPairedReturn d hd a b q,x∈littleFill T.base.left.L∧y∈littleFill T.base.right.L)∨
       ∃l:ℕ,0<l∧(∀j<l,((criticalIter d a)^[q])^[j] a∈gapSector hd a x A B∧
         ((criticalIter d b)^[q])^[j] b∈gapSector hd b y A B)∧
         ((criticalIter d a)^[q])^[l] a∉gapSector hd a x A B∧
         ((criticalIter d b)^[q])^[l] b∉gapSector hd b y A B) :=by
  classical
  obtain ⟨x,y,q,hq,hx,hy,A,B,hG,hG',hB1,hAP,hAM,hA,hB,haS,hbS,hIt⟩:=actual_common_initial_same_characteristic hd ha hb hCut
  refine ⟨x,y,q,hq,hx,hy,A,B,hG,hG',hB1,hAP,hAM,?_⟩
  by_cases hOrb:∀j:ℕ,((criticalIter d a)^[q])^[j] a∈gapSector hd a x A B
  · have hOrbB(j:ℕ):((criticalIter d b)^[q])^[j] b∈gapSector hd b y A B:=(hIt j).1 (hOrb j)
    obtain ⟨La,hU,hC,hBd,hF,hSkip,h0,hX,hMarks,_,hSa⟩:=
      actual_initial_satellite_return_marked_survivors hd hq ha.1 hx.periodic.2 (ha.2.1 x 1 hx.periodic)
        one_pos hG hB1 hAP hAM hOrb
    obtain ⟨Lb,hU',hC',hBd',hF',hSkip',h0',hY,hMarks',_,hSb⟩:=
      actual_initial_satellite_return_marked_survivors hd hq hb.1 hy.periodic.2 (hb.2.1 y 1 hy.periodic)
        one_pos hG' hB1 hAP hAM hOrbB
    let Ta:TrackedReturn d hd a q:=⟨La,hU,hC,hBd,hF,hSkip,h0,hMarks⟩
    let Tb:TrackedReturn d hd b q:=⟨Lb,hU',hC',hBd',hF',hSkip',h0',hMarks'⟩
    have hIter(c z:ℂ)(j:ℕ):((criticalIter d c)^[q])^[j] (criticalIter d c z)=orbitPoint d c z (1+1*q*j):=by
      rw [←iterate_mul,orbitPoint,Nat.one_mul,Nat.add_comm,iterate_add_apply,iterate_one]
    have hSa':∀z∈filledJuliaSet d a,(∀j:ℕ,orbitPoint d a z (1+1*q*j)≠x)→
      (z∈littleFill La↔∀j:ℕ,orbitPoint d a z (1+1*q*j)∈gapSector hd a x A B):=by
      intro z hz hAvoid
      simpa only [hIter] using hSa z hz (fun j=>by rw [hIter];exact hAvoid j)
    have hSb':∀w∈filledJuliaSet d b,(∀j:ℕ,orbitPoint d b w (1+1*q*j)≠y)→
      (w∈littleFill Lb↔∀j:ℕ,orbitPoint d b w (1+1*q*j)∈gapSector hd b y A B):=by
      intro w hw hAvoid
      simpa only [hIter] using hSb w hw (fun j=>by rw [hIter];exact hAvoid j)
    have hA':phaseAngle A∈eventualPhaseSet d 0 (1*q):=by simpa using hA
    have hB':phaseAngle B∈eventualPhaseSet d 0 (1*q):=by simpa using hB
    have hFor:EventualMarkTransfer (n:=q) hd a b (littleFill La) (littleFill Lb):=by
      intro m r k p hr hmk hp u z w hu hz hza hwb hK
      exact actual_next_eventualMarkTransfer hd one_pos hq ha hb hCut
        (actual_global_filled_eventualMarkTransfer hd hb) (tracked_fill_subset_global (by omega:0<q) Ta)
        hx hy hG.2.2.1 hB1 hG.1 hG.2.1 hG'.1 hG'.2.1 hA' hB' hSa' hSb' hr hmk (by simpa using hp) hu hz hza hwb hK
    have hBack:EventualMarkTransfer (n:=q) hd b a (littleFill Lb) (littleFill La):=by
      intro m r k p hr hmk hp u z w hu hz hza hwb hK
      exact actual_next_eventualMarkTransfer hd one_pos hq hb ha (indistinguishable_symm hCut)
        (actual_global_filled_eventualMarkTransfer hd ha) (tracked_fill_subset_global (by omega:0<q) Tb)
        hy hx hG'.2.2.1 hB1 hG'.1 hG'.2.1 hG.1 hG.2.1 hA' hB' hSb' hSa' hr hmk (by simpa using hp) hu hz hza hwb hK
    let T:PairedReturn d hd a b q:=⟨by omega,Ta,Tb,eventualMarkTransfer_periodic hFor⟩
    exact Or.inl ⟨⟨T,hFor,hBack⟩,hX,hY⟩
  · let l:=Nat.find (not_forall.mp hOrb)
    have hl:((criticalIter d a)^[q])^[l] a∉gapSector hd a x A B:=Nat.find_spec (not_forall.mp hOrb)
    have hl0:0<l:=by
      by_contra! h
      have he:l=0:=by omega
      rw [he,iterate_zero,id_eq] at hl
      exact hl haS
    refine Or.inr ⟨l,hl0,?_,hl,fun h=>hl ((hIt l).2 h)⟩
    intro j hj
    have he:((criticalIter d a)^[q])^[j] a∈gapSector hd a x A B:=by
      by_contra h
      exact (not_le_of_gt hj) (Nat.find_min' (not_forall.mp hOrb) h)
    exact ⟨he,(hIt j).1 he⟩


/-- The genuine simultaneous next satellite choice at every existing
actual tracked pair, or genuine first common primitive/noncentral
departure. The latter is not itself a rigidity theorem. -/
theorem actual_strong_paired_relative_satellite_or_escape {d n:ℕ} (hd:2≤d)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    (Sfull:StrongPairedReturn d hd a b n) :
    ∃x∈littleFill Sfull.base.left.L,∃y∈littleFill Sfull.base.right.L,∃q:ℕ,2≤q∧
      ExactPeriodicPoint d a x n∧ExactPeriodicPoint d b y n∧
      ∃A B:ℝ,NextGap (landingAngles d hd a x) A B∧NextGap (landingAngles d hd b y) A B∧B<A+1∧
      (phaseAngle A)^(d^(n*q))=phaseAngle A∧
      (∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→n*q≤j)∧
      (criticalIter d a)^[n] 0∈gapSector hd a x A B∧
      (criticalIter d b)^[n] 0∈gapSector hd b y A B∧
      ((criticalIter d a)^[n])^[q] 0∈gapSector hd a x B (A+1)∧
      ((criticalIter d b)^[n])^[q] 0∈gapSector hd b y B (A+1)∧
      ((∃T:StrongPairedReturn d hd a b (n*q),
        littleFill T.base.left.L⊆littleFill Sfull.base.left.L∧littleFill T.base.right.L⊆littleFill Sfull.base.right.L∧
        x∈littleFill T.base.left.L∧y∈littleFill T.base.right.L)∨
       ∃l:ℕ,0<l∧
         (∀j<l,((criticalIter d a)^[n])^[q*j+1] 0∈gapSector hd a x A B∧
          ((criticalIter d b)^[n])^[q*j+1] 0∈gapSector hd b y A B)∧
          ((criticalIter d a)^[n])^[q*l+1] 0∉gapSector hd a x A B∧
          ((criticalIter d b)^[n])^[q*l+1] 0∉gapSector hd b y A B) :=by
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
  have hIt(j:ℕ):((criticalIter d a)^[n])^[q*j+1] 0∈gapSector hd a x A B↔
    ((criticalIter d b)^[n])^[q*j+1] 0∈gapSector hd b y A B:=hSide _
  have hModelA(j:ℕ):((criticalIter d a)^[n])^[q*j+1] 0∈gapSector hd a x A B↔
    ((criticalIter d a')^[q])^[j] a'∈gapSector hd a' (Ja x) P Q:=by
    simpa only [←iterate_mul] using hRec (q*j)
  have hModelB(j:ℕ):((criticalIter d b)^[n])^[q*j+1] 0∈gapSector hd b y A B↔
    ((criticalIter d b')^[q])^[j] b'∈gapSector hd b' (Jb y) P' Q':=by
    simpa only [←iterate_mul] using hRec' (q*j)
  refine ⟨x,hxK,y,hyK,q,hq,hx,hy,A,B,hG,hG',hB1,hAP,hAM,hCrit,hCritB,hOpp,hOppB,?_⟩
  let R(j:ℕ):Prop:=((criticalIter d a)^[n])^[q*j+1] 0∈gapSector hd a x A B
  by_cases hOrb:∀j:ℕ,R j
  · have hOrbA(j:ℕ):((criticalIter d a')^[q])^[j] a'∈gapSector hd a' (Ja x) P Q:=(hModelA j).1 (hOrb j)
    have hOrbB(j:ℕ):((criticalIter d b')^[q])^[j] b'∈gapSector hd b' (Jb y) P' Q':=(hModelB j).1 ((hIt j).1 (hOrb j))
    obtain ⟨Ta,hNestA,hxA,hSa⟩:=actual_lift_selected_tracked_satellite hd S.hn hq ha ha' S.left hxK hx
      hJa0 hJac hJai hVao hKaVa hVaU hOpena hConja hImga hG hAP hAM hPQ hQ1 hSel Pper Pmin hOrbA
    obtain ⟨Tb,hNestB,hyB,hSb⟩:=actual_lift_selected_tracked_satellite hd S.hn hq hb hb' S.right hyK hy
      hJb0 hJbc hJbi hVbo hKbVb hVbU hOpenb hConjb hImgb hG' hAP hAM hPQ' hQ1' hSel' Pper' Pmin' hOrbB
    have hFor:EventualMarkTransfer (n:=n*q) hd a b (littleFill Ta.L) (littleFill Tb.L):=
      actual_next_eventualMarkTransfer hd S.hn hq ha hb hCut Sfull.forward hNestA hx hy
        hG.2.2.1 hB1 hG.1 hG.2.1 hG'.1 hG'.2.1 hA hB hSa hSb
    have hBack:EventualMarkTransfer (n:=n*q) hd b a (littleFill Tb.L) (littleFill Ta.L):=
      actual_next_eventualMarkTransfer hd S.hn hq hb ha (indistinguishable_symm hCut) Sfull.backward hNestB hy hx
        hG'.2.2.1 hB1 hG'.1 hG'.2.1 hG.1 hG.2.1 hA hB hSb hSa
    let T:PairedReturn d hd a b (n*q):=⟨hnq,Ta,Tb,eventualMarkTransfer_periodic hFor⟩
    exact Or.inl ⟨⟨T,hFor,hBack⟩,hNestA,hNestB,hxA,hyB⟩
  · let l:=Nat.find (not_forall.mp hOrb)
    have hl:¬R l:=Nat.find_spec (not_forall.mp hOrb)
    have hl0:0<l:=by
      by_contra! h
      have he:l=0:=by omega
      apply hl
      simpa only [he,mul_zero,zero_add,iterate_one,R] using hCrit
    refine Or.inr ⟨l,hl0,?_,hl,fun h=>hl ((hIt l).2 h)⟩
    intro j hj
    have he:R j:=by
      by_contra h
      exact (not_le_of_gt hj) (Nat.find_min' (not_forall.mp hOrb) h)
    exact ⟨he,(hIt j).1 he⟩


end GeneralMultibrot.ActualStrongPairedSatellite
