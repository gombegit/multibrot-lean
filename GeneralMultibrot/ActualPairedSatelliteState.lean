/-
Actual tracked paired returns. All state is genuine polynomial-like
domain and survivor data; no combinatorial tuning or universality
hypothesis. Higher-period membership transfer is an invariant that can
be initialized and propagated using actual marked-cut itineraries.
-/
module
public import GeneralMultibrot.ActualLiftSatelliteModelSurvivors
public import GeneralMultibrot.ActualPeriodicLandingSurvivorTransfer
public import GeneralMultibrot.ActualInitialSatelliteSurvivorData
public import GeneralMultibrot.ActualCommonRayPairOrbitTransfer
public import GeneralMultibrot.ActualCommonSatelliteInitialChoice
public import GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
public import GeneralMultibrot.ActualHybridChildSurvivorCharacterization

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
namespace GeneralMultibrot.ActualPairedSatelliteState
set_option maxHeartbeats 3000000

structure TrackedReturn (d:ℕ) (hd:2≤d) (c:ℂ) (n:ℕ) where
  L : LittleReturn d c n
  hU : L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0
  hVc : IsPreconnected L.V
  hVb : Bornology.IsBounded L.V
  hVf : IsPreconnected L.Vᶜ
  hSkip : ∀ z∈L.U, ∀ i:ℕ, 0 < i → i < n →(criticalIter d c)^[i] z≠0
  h0 : (0:ℂ)∈littleFill L
  hMarks : markedIntersectionInvariant hd c n (littleFill L)

structure PairedReturn (d:ℕ) (hd:2≤d) (a b:ℂ) (n:ℕ) where
  hn : 0<n
  left : TrackedReturn d hd a n
  right : TrackedReturn d hd b n
  higherMarkTransfer : ∀ {r p:ℕ},0<r → n≤p → ∀ {u z w:ℂ},
    u∈eventualPhaseSet d 0 r → ExactPeriodicPoint d a z p →
    Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>] 0) (𝓝 z) →
    Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 w) →
    z∈littleFill left.L → w∈littleFill right.L

/-- True exact landing periods and entire physical angle portraits
are common, not merely the chosen two rays. -/
theorem actual_common_full_periodic_portrait {d r p:ℕ} (hd:2≤d) (hr:0<r)
    {a b x y u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    (hx:ExactPeriodicPoint d a x p) (hu:u∈eventualPhaseSet d 0 r)
    (hLu:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>] 0) (𝓝 x))
    (hRu:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 y)) :
    ExactPeriodicPoint d b y p ∧ landingAngles d hd a x=landingAngles d hd b y ∧
      actualLandedPhases d hd a x⊆eventualPhaseSet d 0 r ∧
      actualLandedPhases d hd b y⊆eventualPhaseSet d 0 r := by
  have hy:=actual_common_periodic_landing_exact_period hd hr ha hb hCut hu hLu hRu hx
  have huP:u^(d^r)=u:=by simpa using hu.2
  have hμA:=norm_ne_zero_iff.1 ((zero_lt_one.trans (ha.2.1 x p hx.periodic)).ne')
  have hμB:=norm_ne_zero_iff.1 ((zero_lt_one.trans (hb.2.1 y p hy.periodic)).ne')
  have hA(v:ℂ)(hv:v∈actualLandedPhases d hd a x):v∈eventualPhaseSet d 0 r:=
    ⟨hv.1,by simpa using periodic_anchor_forces_every_landing_phase hd ha.1 hx hμA hr hu.1 hv.1 hLu hv.2 huP⟩
  have hB(v:ℂ)(hv:v∈actualLandedPhases d hd b y):v∈eventualPhaseSet d 0 r:=
    ⟨hv.1,by simpa using periodic_anchor_forces_every_landing_phase hd hb.1 hy hμB hr hu.1 hv.1 hRu hv.2 huP⟩
  refine ⟨hy,?_,hA,hB⟩
  ext θ
  constructor
  · intro hθ
    have hE:=hA (phaseAngle θ) ⟨norm_phaseAngle θ,hθ⟩
    obtain ⟨z,hzu,hzθ⟩:ActualColand d hd b u (phaseAngle θ):=
      (actual_eventual_lamination_of_indistinguishable hd hr hu hE ha hb hCut).1 ⟨x,hLu,hθ⟩
    exact (tendsto_nhds_unique hzu hRu) ▸ hzθ
  · intro hθ
    have hE:=hB (phaseAngle θ) ⟨norm_phaseAngle θ,hθ⟩
    obtain ⟨z,hzu,hzθ⟩:ActualColand d hd a u (phaseAngle θ):=
      (actual_eventual_lamination_of_indistinguishable hd hr hu hE ha hb hCut).2 ⟨y,hRu,hθ⟩
    exact (tendsto_nhds_unique hzu hLu) ▸ hzθ

theorem tracked_fill_subset_global {d n:ℕ} {hd:2≤d} {c:ℂ} (hn:0<n)
    (T:TrackedReturn d hd c n):littleFill T.L⊆filledJuliaSet d c:=by
  intro z hz
  exact littleCycle_subset_filled hn T.L (mem_littleCycle.2 ⟨0,hn,z,hz,rfl⟩)

/-- For a pair whose higher-period marks already transfer to the old
parent, exact new survivor-side characterizations give next transfer.
No diameter, symbolic rule, or model rotation is assumed. -/
theorem actual_next_higher_mark_transfer {d n q:ℕ} (hd:2≤d) (hq:2≤q)
    {a b x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    (S:PairedReturn d hd a b n)
    (hx:ExactPeriodicPoint d a x n) (hy:ExactPeriodicPoint d b y n)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hAa:A∈landingAngles d hd a x) (hBa:B∈landingAngles d hd a x)
    (hAb:A∈landingAngles d hd b y) (hBb:B∈landingAngles d hd b y)
    (hA:phaseAngle A∈eventualPhaseSet d 0 (n*q))
    (hB:phaseAngle B∈eventualPhaseSet d 0 (n*q))
    (Ta:TrackedReturn d hd a (n*q)) (Tb:TrackedReturn d hd b (n*q))
    (hNestA:littleFill Ta.L⊆littleFill S.left.L)
    (hNestB:littleFill Tb.L⊆littleFill S.right.L)
    (hSurvA:∀z∈littleFill S.left.L,
      (∀j:ℕ,orbitPoint d a z (n+n*q*j)≠x)→
        (z∈littleFill Ta.L↔∀j:ℕ,orbitPoint d a z (n+n*q*j)∈gapSector hd a x A B))
    (hSurvB:∀w∈littleFill S.right.L,
      (∀j:ℕ,orbitPoint d b w (n+n*q*j)≠y)→
        (w∈littleFill Tb.L↔∀j:ℕ,orbitPoint d b w (n+n*q*j)∈gapSector hd b y A B)) :
    ∀ {r p:ℕ},0<r→n*q≤p→∀ {u z w:ℂ},u∈eventualPhaseSet d 0 r→ExactPeriodicPoint d a z p→
      Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>] 0) (𝓝 z) →
      Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 w) →
      z∈littleFill Ta.L→w∈littleFill Tb.L:=by
  intro r p hr hnp u z w hu hzp hza hwb hz
  have hnp0:0<n*q:=Nat.mul_pos S.hn (by omega)
  have hnp1:n<n*q:=by
    have h:=Nat.mul_le_mul_left n hq
    omega
  have hp:n<p:=hnp1.trans_le hnp
  have hwOld:=S.higherMarkTransfer hr hp.le hu hzp hza hwb (hNestA hz)
  have hwp:=actual_common_periodic_landing_exact_period hd hr ha hb hCut hu hza hwb hzp
  have hAvoidA(j:ℕ):orbitPoint d a z (n+n*q*j)≠x:=
    actual_distinct_exact_period_orbit_avoids_mark hzp hx hp.ne' _
  have hAvoidB(j:ℕ):orbitPoint d b w (n+n*q*j)≠y:=
    actual_distinct_exact_period_orbit_avoids_mark hwp hy hp.ne' _
  have hSideA:∀j:ℕ,orbitPoint d a z (n+n*q*j)∈gapSector hd a x A B:=
    (hSurvA z (hNestA hz) hAvoidA).1 hz
  apply (hSurvB w hwOld hAvoidB).2
  intro j
  exact (actual_periodic_higher_mark_ancestor_side_equiv hd hr hnp0 ha hb hCut hu hzp hx hp
    hza hwb hAB hB1 hAa hBa hAb hBb hA hB _).1 (hSideA j)

/-- Genuine common first characteristic portrait, with IDENTICAL real
angular gap and all actual critical orbit side memberships. -/
theorem actual_common_initial_same_characteristic {d:ℕ} (hd:2≤d) {a b:ℂ}
    (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b) :
    ∃x y:ℂ,∃q:ℕ,2≤q∧ExactPeriodicPoint d a x 1∧ExactPeriodicPoint d b y 1∧
      ∃A B:ℝ,NextGap (landingAngles d hd a x) A B∧NextGap (landingAngles d hd b y) A B∧B<A+1∧
      (phaseAngle A)^(d^q)=phaseAngle A∧
      (∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→q≤j)∧
      phaseAngle A∈eventualPhaseSet d 0 q∧phaseAngle B∈eventualPhaseSet d 0 q∧
      a∈gapSector hd a x A B∧b∈gapSector hd b y A B∧
      ∀j:ℕ,((criticalIter d a)^[q])^[j] a∈gapSector hd a x A B↔
        ((criticalIter d b)^[q])^[j] b∈gapSector hd b y A B:=by
  obtain ⟨x,y,q,hq,hx,hy,hRx,hRy,u,hu,huN,huP,huM,hEq,hSub⟩:=actual_common_dividing_fixed_portrait hd ha hb hCut
  obtain ⟨A,B,hG,hB1,hAP,hAM,haS⟩:=actual_fixed_characteristic_from_anchor hd hq ha hx hu huN huP huM
  have hAL:∀θ∈landingAngles d hd a x,θ∈landingAngles d hd b y:=by
    intro θ hθ
    have hU:phaseAngle θ∈actualLandedPhases d hd a x:=⟨norm_phaseAngle θ,hθ⟩
    exact (hEq ▸ hU : phaseAngle θ∈actualLandedPhases d hd b y).2
  have hAR:∀θ∈landingAngles d hd b y,θ∈landingAngles d hd a x:=by
    intro θ hθ
    have hU:phaseAngle θ∈actualLandedPhases d hd b y:=⟨norm_phaseAngle θ,hθ⟩
    exact (hEq.symm ▸ hU : phaseAngle θ∈actualLandedPhases d hd a x).2
  have hG':NextGap (landingAngles d hd b y) A B:=⟨hAL A hG.1,hAL B hG.2.1,hG.2.2.1,hG.2.2.2.1,
    fun t ht he=>hG.2.2.2.2 t (hAR t ht) he⟩
  have hA:=hSub (show phaseAngle A∈actualLandedPhases d hd a x from ⟨norm_phaseAngle A,hG.1⟩)
  have hB:=hSub (show phaseAngle B∈actualLandedPhases d hd a x from ⟨norm_phaseAngle B,hG.2.1⟩)
  have hSide(j:ℕ):criticalOrbit d a j∈gapSector hd a x A B↔criticalOrbit d b j∈gapSector hd b y A B:=
    actual_shared_ray_pair_criticalOrbit_side hd (by omega) ha hb hCut hG.2.2.1 hB1 hG.1 hG.2.1 hG'.1 hG'.2.1 hA hB j
  have hbS:b∈gapSector hd b y A B:=by
    have h:=hSide 1
    simpa only [criticalOrbit_one_of_pos (by omega : 0<d)] using h.1 (by simpa only [criticalOrbit_one_of_pos (by omega : 0<d)] using haS)
  refine ⟨x,y,q,hq,hx,hy,A,B,hG,hG',hB1,hAP,hAM,hA,hB,haS,hbS,?_⟩
  intro j
  have he(c:ℂ):((criticalIter d c)^[q])^[j] c=criticalOrbit d c (1+q*j):=by
    have hc1:(criticalIter d c)^[1] 0=c:=criticalOrbit_one_of_pos (by omega) c
    calc
      ((criticalIter d c)^[q])^[j] c = ((criticalIter d c)^[q])^[j] ((criticalIter d c)^[1] 0):=congrArg _ hc1.symm
      _ = criticalOrbit d c (1+q*j):=by rw [←iterate_mul,criticalOrbit,Nat.add_comm,iterate_add_apply]
  rw [he a,he b]
  exact hSide _

/-- Initialization of actual paired tracked returns in the genuine
common immediate-satellite branch, or the exact same first failure. -/
theorem actual_initial_paired_satellite_or_escape {d:ℕ} (hd:2≤d) {a b:ℂ}
    (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b) :
    ∃x y:ℂ,∃q:ℕ,2≤q∧ExactPeriodicPoint d a x 1∧ExactPeriodicPoint d b y 1∧
      ∃A B:ℝ,NextGap (landingAngles d hd a x) A B∧NextGap (landingAngles d hd b y) A B∧B<A+1∧
      (phaseAngle A)^(d^q)=phaseAngle A∧
      (∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→q≤j)∧
      ((∃T:PairedReturn d hd a b q,x∈littleFill T.left.L∧y∈littleFill T.right.L)∨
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
    refine Or.inl ⟨⟨by omega,Ta,Tb,?_⟩,hX,hY⟩
    intro r p hr hqp u z w hu hz hza hwb hzL
    have hp:1<p:=by omega
    have hw:=actual_common_periodic_landing_exact_period hd hr ha hb hCut hu hza hwb hz
    have hzK:=tracked_fill_subset_global (by omega:0<q) Ta hzL
    have hwK:=actual_eventual_landingPoint_in_filled hd hr hb.1 hu
    rw [landingPoint_eq hwb] at hwK
    have hIter(c v:ℂ)(j:ℕ):((criticalIter d c)^[q])^[j] (criticalIter d c v)=orbitPoint d c v (q*j+1):=by
      rw [←iterate_mul,orbitPoint,iterate_add_apply,iterate_one]
    have hAvoidA(j:ℕ):((criticalIter d a)^[q])^[j] (criticalIter d a z)≠x:=by
      rw [hIter]
      exact actual_distinct_exact_period_orbit_avoids_mark hz hx hp.ne' _
    have hAvoidB(j:ℕ):((criticalIter d b)^[q])^[j] (criticalIter d b w)≠y:=by
      rw [hIter]
      exact actual_distinct_exact_period_orbit_avoids_mark hw hy hp.ne' _
    apply (hSb w hwK hAvoidB).2
    intro j
    rw [hIter]
    apply (actual_periodic_higher_mark_ancestor_side_equiv hd hr (by omega:0<q)
      ha hb hCut hu hz hx hp hza hwb hG.2.2.1 hB1 hG.1 hG.2.1 hG'.1 hG'.2.1 hA hB _).1
    rw [←hIter]
    exact (hSa z hzK hAvoidA).1 hzL j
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

end GeneralMultibrot.ActualPairedSatelliteState
