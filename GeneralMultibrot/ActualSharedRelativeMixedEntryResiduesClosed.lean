/- Same genuine shared-chart mixed-entry construction, strengthened to retain the exact selected physical global satellite ray pair and its full minimal period; no erased-tag period inference. -/
module
public import GeneralMultibrot.ActualSharedRelativeMixedEntryMarked
public import GeneralMultibrot.ActualRelativePhysicalPuzzleTransfer
public import GeneralMultibrot.ActualSatelliteModelResidue
public import GeneralMultibrot.ActualSatelliteSelectedLiftClosed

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
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualPairedPrimitiveNest
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualCommonFirstKingdomItinerary
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPrimitiveFirstKingdomCompact
open GeneralMultibrot.ActualFixedSatelliteOrbitCriterion GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary
open GeneralMultibrot.ActualSharedRelativeMixedEntryMarked
open GeneralMultibrot.ActualRelativePhysicalPuzzleTransfer GeneralMultibrot.ActualSatelliteModelResidue
open GeneralMultibrot.ActualSatelliteSelectedLiftClosed
namespace GeneralMultibrot.ActualSharedRelativeMixedEntryResiduesClosed
set_option maxHeartbeats 5000000

/-- In the SAME automatically selected true charts, either a genuine
next marked satellite return exists, or both models have a common
minimal noncentral kingdom entering an actual shielded primitive
principal nest. No omitted finite orbit branch. -/
theorem actual_shared_relative_satellite_or_primitive_entry_residues_closed {d n:ℕ} (hd:2≤d)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    {Sfull:StrongPairedReturn d hd a b n} (C:SharedRelativeCharts Sfull)
    {R R':ℝ} (hR:0 < R) (hR':0 < R'):
    (∃q:ℕ,2≤q∧∃T:StrongPairedReturn d hd a b (n*q),
        littleFill T.base.left.L⊆littleFill Sfull.base.left.L∧littleFill T.base.right.L⊆littleFill Sfull.base.right.L∧
        C.x∈littleFill T.base.left.L∧C.y∈littleFill T.base.right.L∧
        ∃ A B:ℝ,NextGap (landingAngles d hd a C.x) A B∧NextGap (landingAngles d hd b C.y) A B∧B<A+1∧
          (phaseAngle A)^(d^(n*q))=phaseAngle A∧
          (∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→n*q≤j)∧
          (criticalIter d a)^[n] 0∈gapSector hd a C.x A B∧
          (criticalIter d b)^[n] 0∈gapSector hd b C.y A B∧
          ((criticalIter d a)^[n])^[q] 0∈gapSector hd a C.x B (A+1)∧
          ((criticalIter d b)^[n])^[q] 0∈gapSector hd b C.y B (A+1)∧
          (((criticalIter d a)^[n]) '' littleFill T.base.left.L)⊆closure (gapSector hd a C.x A B)∧
          (((criticalIter d b)^[n]) '' littleFill T.base.right.L)⊆closure (gapSector hd b C.y A B)∧
          (∀z∈littleFill Sfull.base.left.L,(∀j:ℕ,orbitPoint d a z (n+n*q*j)≠C.x)→
            (z∈littleFill T.base.left.L↔∀j:ℕ,orbitPoint d a z (n+n*q*j)∈gapSector hd a C.x A B))∧
          (∀z∈littleFill Sfull.base.right.L,(∀j:ℕ,orbitPoint d b z (n+n*q*j)≠C.y)→
            (z∈littleFill T.base.right.L↔∀j:ℕ,orbitPoint d b z (n+n*q*j)∈gapSector hd b C.y A B))∧
          ∃X:Set ℂ,X.Finite∧X⊆pulledPhases d 0 (actualLandedPhases d hd a C.x)∧
            ∀j:ℕ,¬q∣j → criticalOrbit d a (n*j)∉connectedComponentIn (puzzleRegion hd a X 1) 0)∨
      ∃r:ℕ,0 < r∧NoncentralHit hd C.Ca.a (C.Ca.J C.x) R r∧NoncentralHit hd C.Cb.a (C.Cb.J C.y) R' r∧
        (∀j < r,¬NoncentralHit hd C.Ca.a (C.Ca.J C.x) R j∧¬NoncentralHit hd C.Cb.a (C.Cb.J C.y) R' j)∧
        NoncentralKingdomData hd C.Ca.a (C.Ca.J C.x) R r∧NoncentralKingdomData hd C.Cb.a (C.Cb.J C.y) R' r∧
        Nonempty (PrimitiveNestPair hd C.Ca.a C.Cb.a (C.Ca.J C.x) (C.Cb.J C.y) R R' r)∧
        Nonempty (ModelSatelliteTestFailure C):=by
  classical
  let S:=Sfull.base
  let La:=S.left.L
  let Lb:=S.right.L
  let a':=C.Ca.a
  let b':=C.Cb.a
  let Ja:=C.Ca.J
  let Jb:=C.Cb.J
  let Va:=C.Ca.V0
  let Vb:=C.Cb.V0
  let x:=C.x
  let y:=C.y
  have ha':a'∈RepellingInfinite d:=C.Ca.ha
  have hb':b'∈RepellingInfinite d:=C.Cb.ha
  have hxK:x∈littleFill La:=C.hxK
  have hyK:y∈littleFill Lb:=C.hyK
  have hx:ExactPeriodicPoint d a x n:=C.hxP
  have hy:ExactPeriodicPoint d b y n:=C.hyP
  have hJa0:=C.Ca.J0
  have hJb0:=C.Cb.J0
  have hJac:=C.Ca.Jc
  have hJbc:=C.Cb.Jc
  have hJai:=C.Ca.Ji
  have hJbi:=C.Cb.Ji
  have hVao:=C.Ca.Vo
  have hVbo:=C.Cb.Vo
  have hKaVa:=C.Ca.KV
  have hKbVb:=C.Cb.KV
  have hVaU:=C.Ca.VU
  have hVbU:=C.Cb.VU
  have hConja:=C.Ca.Conj
  have hConjb:=C.Cb.Conj
  have hImga:=C.Ca.Img
  have hImgb:=C.Cb.Img
  have hOpena:=C.Ca.OpenJ
  have hOpenb:=C.Cb.OpenJ
  have hJx:Ja x≠0:=by
    intro he
    have hFix:criticalIter d a' (Ja x)=Ja x:=C.hxMod.periodic.2
    rw [he] at hFix
    have h0:(criticalOrbit d a' 1)=(criticalOrbit d a' 0):=by simpa [criticalOrbit] using hFix
    have e:=ha'.2.2 h0
    omega
  have hDiv:=C.hDivA
  have hAvoidA:=actual_return_orbit_avoids_periodic ha hx.periodic
  obtain ⟨q,hq,Ha,A,B,P,Q,hBij,hPhase,hG,hB1,hAP,hAM,hCrit,hPQ,hQ1,hEnds,hSel,ha'S,hRep,Pper,Pmin,hRec,hOpp⟩:=
    actual_intrinsic_divider_selects_characteristic hd S.hn ha.1 ha'.1 La S.left.h0 hxK
      hx (ha.2.1 x n hx.periodic) hJa0 hJac hJai hOpena hImga hVao hKaVa hVaU hConja hJx hDiv hAvoidA
  have hnq:0 < n*q:=Nat.mul_pos S.hn (by omega)
  have hA:phaseAngle A∈eventualPhaseSet d 0 (n*q):=⟨norm_phaseAngle A,by simpa using hAP⟩
  have hBP:(phaseAngle B)^(d^(n*q))=phaseAngle B:=
    periodic_anchor_forces_every_landing_phase hd ha.1 hx (norm_ne_zero_iff.1 ((zero_lt_one.trans (ha.2.1 x n hx.periodic)).ne'))
      hnq (norm_phaseAngle A) (norm_phaseAngle B) hG.1 hG.2.1 hAP
  have hB:phaseAngle B∈eventualPhaseSet d 0 (n*q):=⟨norm_phaseAngle B,by simpa using hBP⟩
  have hPortrait:landingAngles d hd a x=landingAngles d hd b y:=by
    ext θ
    constructor
    · intro h
      exact (C.hΘ ▸ (show phaseAngle θ∈actualLandedPhases d hd a x from ⟨norm_phaseAngle θ,h⟩) :
        phaseAngle θ∈actualLandedPhases d hd b y).2
    · intro h
      exact (C.hΘ.symm ▸ (show phaseAngle θ∈actualLandedPhases d hd b y from ⟨norm_phaseAngle θ,h⟩) :
        phaseAngle θ∈actualLandedPhases d hd a x).2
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
    (actual_shared_ray_pair_returnOrbit_side hd hnq ha hb hCut hB1 (by linarith [hG.2.2.1]:A+1 < B+1)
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
  let Test(j:ℕ):Prop:=((criticalIter d a)^[n])^[q*j+1] 0∈gapSector hd a x A B
  by_cases hOrb:∀j:ℕ,Test j
  · have hOrbA(j:ℕ):((criticalIter d a')^[q])^[j] a'∈gapSector hd a' (Ja x) P Q:=(hModelA j).1 (hOrb j)
    have hOrbB(j:ℕ):((criticalIter d b')^[q])^[j] b'∈gapSector hd b' (Jb y) P' Q':=(hModelB j).1 ((hIt j).1 (hOrb j))
    obtain ⟨Ta,hNestA,hxA,hClA,hSa⟩:=actual_lift_selected_tracked_satellite_closed hd S.hn hq ha ha' S.left hxK hx
      hJa0 hJac hJai hVao hKaVa hVaU hOpena hConja hImga hG hB1 hAP hAM hPQ hQ1 hSel Pper Pmin hOrbA
    obtain ⟨Tb,hNestB,hyB,hClB,hSb⟩:=actual_lift_selected_tracked_satellite_closed hd S.hn hq hb hb' S.right hyK hy
      hJb0 hJbc hJbi hVbo hKbVb hVbU hOpenb hConjb hImgb hG' hB1 hAP hAM hPQ' hQ1' hSel' Pper' Pmin' hOrbB
    have hFor:EventualMarkTransfer (n:=n*q) hd a b (littleFill Ta.L) (littleFill Tb.L):=
      actual_next_eventualMarkTransfer hd S.hn hq ha hb hCut Sfull.forward hNestA hx hy
        hG.2.2.1 hB1 hG.1 hG.2.1 hG'.1 hG'.2.1 hA hB hSa hSb
    have hBack:EventualMarkTransfer (n:=n*q) hd b a (littleFill Tb.L) (littleFill Ta.L):=
      actual_next_eventualMarkTransfer hd S.hn hq hb ha (indistinguishable_symm hCut) Sfull.backward hNestB hy hx
        hG'.2.2.1 hB1 hG'.1 hG'.2.1 hG.1 hG.2.1 hA hB hSb hSa
    let T:PairedReturn d hd a b (n*q):=⟨hnq,Ta,Tb,eventualMarkTransfer_periodic hFor⟩
    have hEx:=actual_satellite_nonmultiple_residue_outside_central_piece hd hq ha'.1 C.hxMod.periodic.2
      hRep hPQ hQ1 ha'S Pper Pmin hOrbA hR
    obtain ⟨X,hX,hEq,hIt⟩:=actual_shared_relative_physical_itinerary hd ha hb hCut C 0 hR
    have hSub:X⊆pulledPhases d 0 (actualLandedPhases d hd a C.x):=by
      intro u hu
      rw [hEq] at hu
      obtain ⟨v,hv,hunit,hpow,_⟩:=mem_iUnion₂.1 hu
      have hp:u=v:=by simpa only [Nat.mul_zero,pow_zero,pow_one] using hpow
      exact ⟨hunit,by simpa only [pow_zero,pow_one,hp] using hv⟩
    have hResidue:∀j:ℕ,¬q∣j→criticalOrbit d a (n*j)∉connectedComponentIn (puzzleRegion hd a X 1) 0:=by
      intro j hj h
      have hm:=(hIt 0 j).1 (by simpa only [Nat.mul_zero,criticalOrbit_zero] using h)
      exact hEx j hj (by simpa only [centralPiece,Nat.mul_zero,criticalOrbit_zero,pow_zero,div_one] using hm)
    exact Or.inl ⟨q,hq,⟨T,hFor,hBack⟩,hNestA,hNestB,hxA,hyB,A,B,hG,hG',hB1,hAP,hAM,hCrit,hCritB,hOpp,hOppB,
      hClA,hClB,hSa,hSb,X,hX,hSub,hResidue⟩
  · have hNo:¬∀j:ℕ,((criticalIter d a')^[q])^[j] a'∈gapSector hd a' (Ja x) P Q:=by
      intro horb
      exact hOrb (fun j=>(hModelA j).2 (horb j))
    have hNoB:¬∀j:ℕ,((criticalIter d b')^[q])^[j] b'∈gapSector hd b' (Jb y) P' Q':=by
      intro horb
      exact hOrb (fun j=>(hIt j).2 ((hModelB j).2 (horb j)))
    have hFix:criticalIter d a' (Ja x)=Ja x:=C.hxMod.periodic.2
    obtain ⟨U,W,hUW,hW1,h0U,_,_,k,_,_,hk0,hk1⟩:=
      actual_first_value_escape_in_critical_depth_zero hd hq ha'.1 hFix hRep hR hPQ hQ1 ha'S Pper Pmin hNo
    have hTheta0:pulledPhases d 0 (actualLandedPhases d hd a' (Ja x))=actualLandedPhases d hd a' (Ja x):=by
      ext u
      simp only [pulledPhases,mem_setOf_eq,pow_zero,pow_one]
      exact ⟨fun h=>h.2,fun h=>⟨h.1,h⟩⟩
    have hDepth0:centralPiece hd a' (Ja x) R 0=sectorBelow hd a' U W R (Ja x):=by
      rw [centralPiece,hTheta0,pow_zero,div_one]
      exact actual_central_depth_zero_eq_critical_gap hd ha'.1 hR hUW hW1 h0U
    have hDepth1:centralPiece hd a' (Ja x) R 1=criticalIter d a' ⁻¹' sectorBelow hd a' P Q R (Ja x):=by
      rw [centralPiece,pow_one]
      exact actual_central_depth_one_full_preimage hd ha'.1 hR hPQ hQ1 ha'S
    have hex:∃r:ℕ,NoncentralHit hd a' (Ja x) R r:=by
      refine ⟨q*(k+1),?_⟩
      have hK:criticalOrbit d a' (q*(k+1))∈filledJuliaSet d a':=criticalOrbit_in_filled_of_connected hd ha'.1 _
      rw [NoncentralHit,hDepth0,hDepth1]
      refine ⟨⟨hk0,?_⟩,hk1⟩
      change greenPotential d a' (criticalOrbit d a' (q*(k+1))) < R
      rw [greenPotential_zero_of_mem_filled hd hK]
      exact hR
    let r:=Nat.find hex
    have hrA:NoncentralHit hd a' (Ja x) R r:=Nat.find_spec hex
    have hT(m k l:ℕ):
        criticalOrbit d a' l∈connectedComponentIn (puzzleRegion hd a'
          (pulledPhases d m (actualLandedPhases d hd a' (Ja x))) (R/(d:ℝ)^m)) (criticalOrbit d a' k)↔
        criticalOrbit d b' l∈connectedComponentIn (puzzleRegion hd b'
          (pulledPhases d m (actualLandedPhases d hd b' (Jb y))) (R'/(d:ℝ)^m)) (criticalOrbit d b' k):=
      actual_shared_relative_chart_tableau hd ha hb hCut C m k l (by positivity) (by positivity)
    have hTab(m j:ℕ):criticalOrbit d a' j∈centralPiece hd a' (Ja x) R m↔
        criticalOrbit d b' j∈centralPiece hd b' (Jb y) R' m:=by
      simpa only [centralPiece,criticalOrbit_zero] using hT m 0 j
    have hCommon(j:ℕ):NoncentralHit hd a' (Ja x) R j↔NoncentralHit hd b' (Jb y) R' j:=by
      simp only [NoncentralHit,hTab 0 j,hTab 1 j]
    have hrB:NoncentralHit hd b' (Jb y) R' r:=(hCommon r).1 hrA
    have hr:0 < r:=by
      by_contra! h0
      have he:r=0:=by omega
      rw [he] at hrA
      apply hrA.2
      rw [criticalOrbit_zero]
      exact mem_connectedComponentIn (by simpa only [centralPiece,criticalOrbit_zero] using
        actual_criticalOrbit_avoids_fixed_depth_cut hd ha' C.hxMod.periodic.2 hR 0 1)
    have hFirstA(j:ℕ)(hj:j < r):¬NoncentralHit hd a' (Ja x) R j:=fun he=>
      (not_le_of_gt hj) (Nat.find_min' hex he)
    have hFirstB(j:ℕ)(hj:j < r):¬NoncentralHit hd b' (Jb y) R' j:=fun he=>hFirstA j hj ((hCommon j).2 he)
    have hDataA:=actual_minimal_noncentral_kingdom hd hr ha' C.hxMod C.hDivA hR hrA hFirstA
    have hDataB:=actual_minimal_noncentral_kingdom hd hr hb' C.hyMod C.hDivB hR' hrB hFirstB
    have hShieldA:Disjoint (closure (centralPiece hd a' (Ja x) R (r+1)))
      (completeRaySet hd a' (pulledPhases d r (actualLandedPhases d hd a' (Ja x)))):=by
      have e:=actual_first_kingdom_eq_critical_piece hd ha' C.hxMod.periodic.2 hR r
      have he:firstKingdom hd a' (Ja x) R r=centralPiece hd a' (Ja x) R (r+1):=by
        simpa only [centralPiece,Nat.add_comm 1 r] using e
      rw [←he]
      exact hDataA.2.2.2.2.2.1
    have hShieldB:Disjoint (closure (centralPiece hd b' (Jb y) R' (r+1)))
      (completeRaySet hd b' (pulledPhases d r (actualLandedPhases d hd b' (Jb y)))):=by
      have e:=actual_first_kingdom_eq_critical_piece hd hb' C.hyMod.periodic.2 hR' r
      have he:firstKingdom hd b' (Jb y) R' r=centralPiece hd b' (Jb y) R' (r+1):=by
        simpa only [centralPiece,Nat.add_comm 1 r] using e
      rw [←he]
      exact hDataB.2.2.2.2.2.1
    exact Or.inr ⟨r,hr,hrA,hrB,fun j hj=>⟨hFirstA j hj,hFirstB j hj⟩,hDataA,hDataB,
      ⟨⟨ha',hb',C.hxMod,C.hyMod,hR,hR',hT,hShieldA,hShieldB⟩⟩,
      ⟨⟨q,hq,P,Q,P',Q',hPQ,hQ1,ha'S,Pper,Pmin,hNo,hPQ',hQ1',hb'S,Pper',Pmin',hNoB⟩⟩⟩

end GeneralMultibrot.ActualSharedRelativeMixedEntryResiduesClosed
