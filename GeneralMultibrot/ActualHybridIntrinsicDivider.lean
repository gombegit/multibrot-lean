/-
Private general-degree Multibrot. Actual intrinsic dividing fixed
points supply noncollapse of the phase transfer themselves, before
any next renormalization is constructed. Shared older little-phase
intersections with fixed-return exterior access cannot be such marks.
-/
module
public import GeneralMultibrot.ActualHybridSatellitePhaseBijection
public import GeneralMultibrot.ActualFixedRayUniqueness
public import GeneralMultibrot.RepellingAccessFinish

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleReturnStraightening
open GeneralMultibrot.ActualHybridPhaseEquivariance GeneralMultibrot.ActualHybridPhaseOnto
open GeneralMultibrot.ActualHybridContiguousFibers GeneralMultibrot.ActualHybridAccessSeparation
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualSatelliteAllPhaseCard
open GeneralMultibrot.ActualSatellitePhaseMapInjective GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualFixedRayUniqueness GeneralMultibrot.RepellingAccessibility
open GeneralMultibrot.ActualLandingPhasePeriod
noncomputable section
namespace GeneralMultibrot.ActualHybridIntrinsicDivider
set_option maxHeartbeats 2400000

/-- Distinct actual landed model phases cannot both be fixed under its
degree map. This is the genuine higher-degree fixed-ray uniqueness,
not a count of possible symbolic angles in a binary alphabet. -/
theorem actual_model_two_phases_not_both_fixed {d:ℕ} (hd:2≤d) {a x:ℂ}
    (ha:a∈multibrotSet d) (hx:x≠0) {v w:ℂ}
    (hv:v∈actualLandedPhases d hd a x) (hw:w∈actualLandedPhases d hd a x)
    (hNe:v≠w) (hvp:v^d=v) (hwp:w^d=w) : False := by
  obtain ⟨A,hA⟩:=exists_real_angle hv.1
  obtain ⟨B,hB⟩:=exists_real_angle hw.1
  have hAL:A∈landingAngles d hd a x:=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle A)) _ _
    rw [hA];exact hv.2
  have hBL:B∈landingAngles d hd a x:=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle B)) _ _
    rw [hB];exact hw.2
  have e:=one_fixed_landing_phase hd ha hx hAL hBL (by rwa [hA]) (by rwa [hB])
  exact hNe (hA.symm.trans (e.trans hB))

/-- Any physical fixed-return access in a genuine old little chart
forces its intrinsic fixed point to be nondividing. -/
theorem actual_intrinsic_divider_has_no_fixed_return_access {d n:ℕ} (hd:2≤d) (hn:0<n)
    {c a b:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
    (L:LittleReturn d c n) {J:ℂ→ℂ} {V0:Set ℂ}
    (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    (hb:b∈littleFill L) (hFix:(criticalIter d c)^[n] b=b) (hJb:J b≠0)
    (hDiv:∃v∈actualLandedPhases d hd a (J b),∃w∈actualLandedPhases d hd a (J b),v≠w) :
    ¬(markedPhases d n 1 hd c b).Nonempty := by
  rintro ⟨u0,hu0⟩
  obtain ⟨H,hH,hOnto⟩:=actual_marked_phase_onto hd hn one_pos hc ha L hJc hJi hVo hKV hVU hConj hImg hb hFix hu0
  obtain ⟨v,hv,w,hw,hvw⟩:=hDiv
  obtain ⟨u,hu,he⟩:=hOnto v hv.1 hv.2
  obtain ⟨t,ht,he'⟩:=hOnto w hw.1 hw.2
  have hvp:v^d=v:=by
    rw [←he]
    simpa only [pow_one] using (hH u hu).2.1
  have hwp:w^d=w:=by
    rw [←he']
    simpa only [pow_one] using (hH t ht).2.1
  exact actual_model_two_phases_not_both_fixed hd ha hJb hv hw hvw hvp hwp

/-- Every intersection of the critical little phase with a distinct
old phase is assumed to have the actual fixed-return marked access,
as supplied by their actual satellite intersection geometry. An
intrinsic dividing fixed point then has EXACT physical period n;
it cannot be an earlier shared attachment mark. -/
theorem actual_intrinsic_divider_exact_global_period {d n:ℕ} (hd:2≤d) (hn:0<n)
    {c a b:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
    (L:LittleReturn d c n) {J:ℂ→ℂ} {V0:Set ℂ}
    (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    (hb:b∈littleFill L) (hFix:(criticalIter d c)^[n] b=b) (hJb:J b≠0)
    (hDiv:∃v∈actualLandedPhases d hd a (J b),∃w∈actualLandedPhases d hd a (J b),v≠w)
    (hMeet:∀i:ℕ, 0 < i → i < n → ∀x∈littleFill L∩((criticalIter d c)^[i] '' littleFill L),
      (markedPhases d n 1 hd c x).Nonempty) :
    ExactPeriodicPoint d c b n := by
  let f:=criticalIter d c
  let p:=minimalPeriod f b
  have hPeriod:IsPeriodicPt f n b:=hFix
  have hp0:0<p:=hPeriod.minimalPeriod_pos hn
  have hpn:p≤n:=hPeriod.minimalPeriod_le hn
  have hpb:f^[p] b=b:=isPeriodicPt_minimalPeriod f b
  have hN:¬(markedPhases d n 1 hd c b).Nonempty:=
    actual_intrinsic_divider_has_no_fixed_return_access hd hn hc ha L hJc hJi hVo hKV hVU hConj hImg hb hFix hJb hDiv
  have he:p=n:=by
    by_contra! h
    have hp:n>p:=lt_of_le_of_ne hpn h
    exact hN (hMeet p hp0 hp b ⟨hb,⟨b,hb,hpb⟩⟩)
  exact ⟨hn,he⟩

/-- Once the existing actual chart has an intrinsic dividing fixed
point, the complete physical/intrinsic phase bijection follows from
one real repelling physical access, exact physical period and actual
contiguous-fiber geometry. No NEXT child or touching piece is assumed. -/
theorem actual_hybrid_intrinsic_divider_phase_bijection {d n:ℕ} (hd:2≤d) (hn:0<n)
    {c a b:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
    (L:LittleReturn d c n) {J:ℂ→ℂ} {V0:Set ℂ}
    (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hOpen:∀W:Set ℂ,IsOpen W→W⊆L.V→IsOpen (J '' W))
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    (hb:b∈littleFill L) (hPer:ExactPeriodicPoint d c b n) (hRep:1<‖cycleMultiplier d c b n‖)
    (hJb:J b≠0)
    (hDiv:∃v∈actualLandedPhases d hd a (J b),∃w∈actualLandedPhases d hd a (J b),v≠w) :
    ∃ q:ℕ,2≤q ∧ ∃ H:ℂ→ℂ,
      BijOn H (actualLandedPhases d hd c b) (actualLandedPhases d hd a (J b)) ∧
      Nat.card (actualLandedPhases d hd c b)=q ∧ Nat.card (actualLandedPhases d hd a (J b))=q ∧
      (∀u∈actualLandedPhases d hd c b,
        H (u^(d^n))=(H u)^d ∧
        (u^(d^(n*q))=u ∧ ∀m:ℕ,0<m→u^(d^m)=u→n*q≤m) ∧
        Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 (H u))) := by
  classical
  have hFix:(criticalIter d c)^[n] b=b:=hPer.periodic.2
  have hμ:=norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')
  obtain ⟨u0,hu0,⟨m,hm,hmp⟩,hLand⟩:=
    repelling_periodic_ray_accessible hd hn (globalChart d hd) hc hPer.periodic.2 hRep
  have hE:∃m:ℕ,0<m∧u0^(d^m)=u0:=⟨m,hm,hmp⟩
  let N:=Nat.find hE
  have hN0:0<N:=(Nat.find_spec hE).1
  have hNP:u0^(d^N)=u0:=(Nat.find_spec hE).2
  have hNM:∀m:ℕ,0<m→u0^(d^m)=u0→N≤m:=fun m hm he=>Nat.find_min' hE ⟨hm,he⟩
  have hNFix:orbitPoint d c b N=b:=by
    have h:=image_ray_lands hd (globalChart d hd) hc hu0 N hLand
    rw [hNP] at h
    exact tendsto_nhds_unique h hLand
  obtain ⟨q,hN⟩:=(show IsPeriodicPt (criticalIter d c) N b from hNFix).minimalPeriod_dvd
  rw [hPer.2] at hN
  have hq:0<q:=by
    apply Nat.pos_of_ne_zero
    intro he
    exact hN0.ne' (by simpa [he] using hN)
  have hU0:u0∈markedPhases d n q hd c b:=⟨hu0,by rwa [←hN],hLand⟩
  obtain ⟨H,hH,hOnto⟩:=actual_marked_phase_onto hd hn hq hc ha L hJc hJi hVo hKV hVU hConj hImg hb hFix hU0
  obtain ⟨v,hv,w,hw,hvw⟩:=hDiv
  obtain ⟨s,hs,hsE⟩:=hOnto v hv.1 hv.2
  obtain ⟨t,ht,htE⟩:=hOnto w hw.1 hw.2
  have hq2:2≤q:=by
    by_contra! h
    have he:q=1:=by omega
    have hvp:v^d=v:=by rw [←hsE];simpa only [he,pow_one] using (hH s hs).2.1
    have hwp:w^d=w:=by rw [←htE];simpa only [he,pow_one] using (hH t ht).2.1
    exact actual_model_two_phases_not_both_fixed hd ha hJb hv hw hvw hvp hwp
  obtain ⟨A,hAeq⟩:=exists_real_angle hu0
  have hA:A∈landingAngles d hd c b:=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle A)) _ _
    rw [hAeq];exact hLand
  have hAP:(phaseAngle A)^(d^(n*q))=phaseAngle A:=by rwa [hAeq,←hN]
  have hAM:∀m:ℕ,0<m→(phaseAngle A)^(d^m)=phaseAngle A→n*q≤m:=by
    rw [hAeq,←hN];exact hNM
  have hSetEq:markedPhases d n q hd c b=actualLandedPhases d hd c b:=by
    ext u;constructor
    · intro hu;exact ⟨hu.1,hu.2.2⟩
    · intro hu
      obtain ⟨r,hr⟩:=exists_real_angle hu.1
      have hrL:r∈landingAngles d hd c b:=by
        change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle r)) _ _
        rw [hr];exact hu.2
      have e:=(actual_orbit_angle_exact_period hd hc hPer hμ (Nat.mul_pos hn hq) hA hAP hAM 0 hrL).1
      rw [hr] at e
      exact ⟨hu.1,e,hu.2⟩
  rw [hSetEq] at hH hOnto hs ht
  have hNonconst:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,H u≠H v:=
    ⟨s,hs,t,ht,by rw [hsE,htE];exact hvw⟩
  have hBex:∃ u∈actualLandedPhases d hd c b,u≠u0:=by
    by_cases he:s=u0
    · refine ⟨t,ht,?_⟩
      intro h
      apply hvw
      rw [←hsE,←htE,he,h]
    · exact ⟨s,hs,he⟩
  obtain ⟨uB,hBu,hBne⟩:=hBex
  obtain ⟨B,hBeq⟩:=exists_real_angle hBu.1
  have hB:B∈landingAngles d hd c b:=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle B)) _ _
    rw [hBeq];exact hBu.2
  have hAB:phaseAngle A≠phaseAngle B:=by rw [hAeq,hBeq];exact hBne.symm
  have hUV:L.U⊆L.V:=subset_closure.trans L.closureIn
  have hKVL:littleFill L⊆L.V:=(littleFill_subset_U L).trans hUV
  have hKG:littleFill L⊆filledJuliaSet d c:=by
    intro z hz
    exact littleCycle_subset_filled hn L (mem_littleCycle.2 ⟨0,hn,z,hz,rfl⟩)
  have hSPhase (r:ℝ) (hr:r∈landingAngles d hd c b):phaseAngle r∈actualLandedPhases d hd c b:=⟨norm_phaseAngle r,hr⟩
  have hSland (r:ℝ) (hr:r∈landingAngles d hd c b):Tendsto (fun t=>physicalStrip hd c (t,r)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hr
  have hSLim (r:ℝ) (hr:r∈landingAngles d hd c b):Tendsto
      (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,r)))) (𝓝[>] 0) (𝓝 (H (phaseAngle r))) := by
    simp only [physicalStrip_eq_angle_ray];exact (hH _ (hSPhase r hr)).2.2.1
  have hContig:∀r∈landingAngles d hd c b,∀t∈landingAngles d hd c b,r<t→t<r+1→H (phaseAngle r)=H (phaseAngle t)→
      (∀z∈landingAngles d hd c b,z∈Ioo r t→H (phaseAngle z)=H (phaseAngle r)) ∨
      (∀z∈landingAngles d hd c b,z∈Ioo t (r+1)→H (phaseAngle z)=H (phaseAngle r)):=by
    intro r hr t ht hrt ht1 he
    by_cases hL:∀z∈landingAngles d hd c b,z∈Ioo r t→H (phaseAngle z)=H (phaseAngle r)
    · exact Or.inl hL
    · right
      push_neg at hL
      obtain ⟨u,hu,huI,huNe⟩:=hL
      intro v hv hvI
      by_contra hvNe
      have hTlim:=hSLim t ht
      rw [←he] at hTlim
      exact same_phase_pair_no_opposite_noncollapsed_rays hd hc ha hrt ht1 huI hvI
        (hSland r hr) (hSland t ht) (hSland u hu) (hSland v hv)
        (littleFill_isCompact L) hb hKG L.Vopen hKVL hJc hJi hOpen hImg
        (hH _ (hSPhase r hr)).1 (hH _ (hSPhase u hu)).1 (hH _ (hSPhase v hv)).1 huNe hvNe
        (hSLim r hr) hTlim (hSLim u hu) (hSLim v hv)
  have hInj:=actual_satellite_contiguous_phase_map_injective hd hq2 hc hPer hRep hA hB hAB hAP hAM
    (fun u hu=>(hH u hu).2.2.2.2) hContig hNonconst
  have hMap:MapsTo H (actualLandedPhases d hd c b) (actualLandedPhases d hd a (J b)):=
    fun u hu=>⟨(hH u hu).1,(hH u hu).2.2.2.1⟩
  have hSurj:SurjOn H (actualLandedPhases d hd c b) (actualLandedPhases d hd a (J b)):=by
    intro w hw;exact hOnto w hw.1 hw.2
  let E:actualLandedPhases d hd c b→actualLandedPhases d hd a (J b):=fun u=>⟨H u,hMap u.2⟩
  have hEI:Injective E:=fun u v he=>Subtype.ext (hInj u.2 v.2 (congrArg Subtype.val he))
  have hES:Surjective E:=by intro v;obtain ⟨u,hu,he⟩:=hSurj v.2;exact ⟨⟨u,hu⟩,Subtype.ext he⟩
  have hCard:Nat.card (actualLandedPhases d hd c b)=q:=actual_satellite_orbit_phase_count hd hq2 hc hPer hRep hA hB hAB hAP hAM 0
  have hCardA:Nat.card (actualLandedPhases d hd a (J b))=q:=(Nat.card_congr (Equiv.ofBijective E ⟨hEI,hES⟩)).symm.trans hCard
  refine ⟨q,hq2,H,⟨hMap,hInj,hSurj⟩,hCard,hCardA,?_⟩
  intro u hu
  obtain ⟨r,hr⟩:=exists_real_angle hu.1
  have hrL:r∈landingAngles d hd c b:=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle r)) _ _
    rw [hr];exact hu.2
  have hExact:=actual_orbit_angle_exact_period hd hc hPer hμ (Nat.mul_pos hn hq) hA hAP hAM 0 hrL
  rw [hr] at hExact
  exact ⟨(hH u hu).2.2.2.2,hExact,(hH u hu).2.2.1⟩

end GeneralMultibrot.ActualHybridIntrinsicDivider
