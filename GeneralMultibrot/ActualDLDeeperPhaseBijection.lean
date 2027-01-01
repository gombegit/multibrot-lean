/-
The exact relative portrait bijection through an older hybrid chart
for a deeper (not necessarily fixed) physical periodic divider.
Equal finite actual ray counts and true two-sided material force
onto; no assumption of transitivity for a non-fixed model point.
-/
module
public import GeneralMultibrot.ActualDLValueChartPhaseBijection
public import GeneralMultibrot.ActualSatelliteAllPhaseCard
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualDLValueChartPhaseBijection GeneralMultibrot.ActualGRModelPhaseTransport
open GeneralMultibrot.ActualHybridPeriodicAccess GeneralMultibrot.ActualHybridPreperiodicAccess
open GeneralMultibrot.ActualSatelliteAllPhaseCard GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualChildReturnGapAssignment GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualDynamicalSectorSeparation
namespace GeneralMultibrot.ActualDLDeeperPhaseBijection
set_option maxHeartbeats 2100000

/-- Full actual centered-phase transport for a true higher-period
satellite child inside an older normalized return. The actual target
period, noncollapse and equal ray counts are derived internally. -/
theorem actual_deeper_zero_phase_bijection {d n m q:ℕ}(hd:2≤d)(hn:0<n)(hm:0<m)(hq:2≤q)
    {c a b:ℂ}(hc:c∈RepellingInfinite d)(ha:a∈RepellingInfinite d)
    (P:MarkedReturnData d n c)(Old:MarkedReturnData d (n*m) c)(Child:MarkedReturnData d ((n*m)*q) c)
    (hOld:littleFill Old.L⊆littleFill P.L)(hChild:littleFill Child.L⊆littleFill Old.L)
    (hb:b∈littleFill Child.L)(hp:ExactPeriodicPoint d c b (n*m))
    {A B:ℝ}(hA:A∈landingAngles d hd c b)(hB:B∈landingAngles d hd c b)
    (hAB:phaseAngle A≠phaseAngle B)(hAP:(phaseAngle A)^(d^((n*m)*q))=phaseAngle A)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→(n*m)*q≤j)
    (J:ℂ≃ₜℂ)(hConj:∀z∈P.L.U,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J ''littleFill P.L=filledJuliaSet d a):
    ∃H:ℂ→ℂ,BijOn H (actualLandedPhases d hd c b) (actualLandedPhases d hd a (J b)) ∧
      ∀u∈actualLandedPhases d hd c b,
      Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun w=>globalChi d hd w.1 w.2) c u t))) (𝓝[>] 0) (𝓝 (H u)):=by
  classical
  let K:=littleFill P.L
  let X:=actualLandedPhases d hd c b
  let Y:=actualLandedPhases d hd a (J b)
  have hbK:b∈K:=hOld (hChild hb)
  have hKV:K⊆P.L.V:=(littleFill_subset_U P.L).trans (subset_closure.trans P.L.closureIn)
  have hKG:K⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled hn P.L
    (mem_littleCycle.2 ⟨0,hn,z,hz,by simp⟩)
  have hRep:1<‖cycleMultiplier d c b (n*m)‖:=hc.2.1 b _ hp.periodic
  have hMu:cycleMultiplier d c b (n*m)≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')
  have hN:0<(n*m)*q:=Nat.mul_pos (Nat.mul_pos hn hm) (by omega)
  have hMq:0<m*q:=Nat.mul_pos hm (by omega)
  have hAdj₀:= (actual_child_return_assigns_all_gaps_and_two_sides hd hq hc.1 hp hRep Old.L Child.L
    Child.component Child.connected Child.bounded Child.full Child.skip Child.zero
    (show b∈(criticalIter d c)^[0] ''littleFill Child.L by simpa using hb)
    (show (criticalIter d c)^[0] ''littleFill Child.L⊆littleFill Old.L by simpa using hChild) hA hAP hAM).2
  have hAdj:∀U V:ℝ,NextGap (landingAngles d hd c b) U V→V<U+1→b∈closure (K∩inside hd c b U V):=by
    intro U V hG hV;exact closure_mono (inter_subset_inter_left _ hOld) (hAdj₀ U V hG hV).1
  have hExist:∀u∈X,∃v:ℂ,v∈Y ∧ Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun w=>globalChi d hd w.1 w.2) c u t))) (𝓝[>] 0) (𝓝 v):=by
    intro u hu
    have hUper:u^(d^(n*(m*q)))=u:=by
      rw[←Nat.mul_assoc]
      exact periodic_anchor_forces_every_landing_phase hd hc.1 hp hMu hN
        (norm_phaseAngle A) hu.1 hA hu.2 hAP
    obtain ⟨v,hv,_,hLim,hLand⟩:=hybrid_periodic_ray_transfer hd hn hMq hc.1 ha.1 P.L
      J.continuous.continuousOn J.injective.injOn P.L.Uopen (littleFill_subset_U P.L) (subset_refl _) hConj hImg hbK hu.1 hUper hu.2
    exact ⟨v,⟨hv,hLand⟩,hLim⟩
  let H:ℂ→ℂ:=fun u=>if h:u∈X then Classical.choose (hExist u h) else 0
  have hData:∀u∈X,H u∈Y ∧ Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun w=>globalChi d hd w.1 w.2) c u t))) (𝓝[>] 0) (𝓝 (H u)):=by
    intro u hu;simpa only[H,dif_pos hu] using Classical.choose_spec (hExist u hu)
  have hInj:InjOn H X:=by
    intro u hu v hv he
    by_contra hne
    exact actual_model_phase_pair_injective hd hc.1 ha.1 hp hMu hN hA hAP
      (littleFill_isCompact P.L) hbK hKG P.L.Vopen hKV J hImg hAdj
      hu.1 hv.1 hne (hData u hu).1.1 (hData v hv).1.1 hu.2 hv.2
      (hData u hu).1.2 (hData u hu).2 (hData v hv).2 he
  have hCardX:Nat.card X=q:=by
    simpa only[orbitPoint_zero] using actual_satellite_orbit_phase_count hd hq hc.1 hp hRep hA hB hAB hAP hAM 0
  obtain ⟨hP,C,D,hC,hD,hCD,hCP,hCM⟩:=actual_relative_satellite_phase_pair hd hn hm hq hc ha.1 P Old Child hOld hChild hb hp hA hB hAB hAP hAM J hConj hImg
  have hRepM:1<‖cycleMultiplier d a (J b) m‖:=ha.2.1 (J b) m hP.periodic
  have hCardY:Nat.card Y=q:=by
    simpa only[orbitPoint_zero] using actual_satellite_orbit_phase_count hd hq ha.1 hP hRepM hC hD hCD hCP hCM 0
  letI:Finite X:=Nat.finite_of_card_ne_zero (by rw[hCardX];omega)
  letI:Finite Y:=Nat.finite_of_card_ne_zero (by rw[hCardY];omega)
  letI:Fintype X:=Fintype.ofFinite X
  letI:Fintype Y:=Fintype.ofFinite Y
  have hCard:Fintype.card X=Fintype.card Y:=by
    rw[←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,hCardX,hCardY]
  let e:X≃Y:=Fintype.equivOfCardEq hCard
  let k:X→Y:=fun u=>⟨H u,(hData u u.2).1⟩
  have hk:Injective k:=fun u v h=>Subtype.ext (hInj u.2 v.2 (congrArg Subtype.val h))
  have hSurj:Surjective (e.symm∘k):=Finite.surjective_of_injective (e.symm.injective.comp hk)
  refine ⟨H,⟨fun u hu=>(hData u hu).1,hInj,?_⟩,fun u hu=>(hData u hu).2⟩
  intro v hv
  obtain ⟨u,hu⟩:=hSurj (e.symm ⟨v,hv⟩)
  have hu':k u=⟨v,hv⟩:=e.symm.injective hu
  exact ⟨u,u.2,congrArg Subtype.val hu'⟩

end GeneralMultibrot.ActualDLDeeperPhaseBijection
