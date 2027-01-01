/-
Complete actual landed-phase bijection on the positive old
value-phase chart. The polynomial tail carries every global
phase onto its actual shifted phase; the normalized hybrid chart
then preserves the complete relative satellite portrait.
-/
module
public import GeneralMultibrot.ActualGRModelPhaseTransport
public import GeneralMultibrot.ActualHybridPhaseOnto
public import GeneralMultibrot.ActualHybridPositivePhaseChart
public import GeneralMultibrot.ActualHybridRegularLift
public import GeneralMultibrot.ActualExactPreimageRayPhase
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualGRModelPhaseTransport GeneralMultibrot.ActualHybridPhaseOnto
open GeneralMultibrot.ActualHybridPhaseEquivariance GeneralMultibrot.ActualHybridPositivePhaseChart
open GeneralMultibrot.ActualHybridRegularLift GeneralMultibrot.ActualExactPreimageRayPhase
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualRawStripNesting GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualDLValueChartPhaseBijection
set_option maxHeartbeats 2200000

/-- The genuine ray power of a regular polynomial iterate bijects
the complete two endpoint portraits, not only selected rays. -/
theorem actual_regular_portrait_shift_bijOn {d v:ℕ}(hd:2≤d){c y b:ℂ}
    (hc:c∈multibrotSet d)(hb:(criticalIter d c)^[v] y=b)
    (hMu:cycleMultiplier d c y v≠0):
    BijOn (fun u:ℂ=>u^(d^v)) (actualLandedPhases d hd c y) (actualLandedPhases d hd c b):=by
  refine ⟨?_,?_,?_⟩
  · intro u hu
    refine ⟨by simp[norm_pow,hu.1],?_⟩
    have h:=image_ray_lands hd (globalChart d hd) hc hu.1 v hu.2
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u^(d^v))) (𝓝[>] 0) (𝓝 ((criticalIter d c)^[v] y)) at h
    rwa[hb] at h
  · intro u hu w hw h
    exact landing_power_injective hd (globalChart d hd) hc hMu hu.1 hw.1 hu.2 hw.2 h
  · intro u hu
    obtain ⟨A,hA⟩:=exists_real_angle hu.1
    have hAL:A∈landingAngles d hd c b:=by change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle A)) _ _;rw[hA];exact hu.2
    obtain ⟨B,hBL,hPow⟩:=iterate_preimage_of_landing_ray_exact_phase hd hc hAL hb
    exact ⟨phaseAngle B,⟨norm_phaseAngle _,hBL⟩,hPow.trans hA⟩

/-- Positive old phase actual relative satellite ray
bijection under the true tail conjugacy. All adjacency occupancy
is the actual material in the old zero-phase little set. -/
theorem actual_value_chart_phase_bijection {d p q:ℕ}(hd:2≤d)(hp:0<p)(hq:2≤q)
    {c a y:ℂ}(hc:c∈RepellingInfinite d)(ha:a∈multibrotSet d)
    (L:LittleReturn d c p)(J:ℂ≃ₜℂ)
    (hConj:∀z∈L.U,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hImg:J ''littleFill L=filledJuliaSet d a)
    (hy:y∈criticalIter d c ''littleFill L)(hYPer:ExactPeriodicPoint d c y p)
    {A:ℝ}(hA:A∈landingAngles d hd c y)(hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k)
    (hAdj:∀U V:ℝ,NextGap (landingAngles d hd c ((criticalIter d c)^[p-1] y)) U V→V<U+1→
      (criticalIter d c)^[p-1] y∈closure (littleFill L∩inside hd c ((criticalIter d c)^[p-1] y) U V)):
    let H:=J∘((criticalIter d c)^[p-1])
    ∃G:ℂ→ℂ,BijOn G (actualLandedPhases d hd c y) (actualLandedPhases d hd a (H y)) ∧
      ∀u∈actualLandedPhases d hd c y,G (u^(d^p))=(G u)^d∧
        Tendsto (fun t=>globalPhi d hd a (H (rayPt (fun w=>globalChi d hd w.1 w.2) c u t))) (𝓝[>] 0) (𝓝 (G u)):=by
  let f:=criticalIter d c
  let v:=p-1
  let b:=f^[v] y
  let K:=littleFill L
  have hb:b∈K:=by
    obtain ⟨z,hz,he⟩:=hy
    change f^[v] y∈K
    rw[←he,←iterate_succ_apply,show v.succ=p by dsimp[v];omega]
    exact littleFill_return_invariant L hz
  have hbP:ExactPeriodicPoint d c b p:=exact_periodic_shift hYPer v
  have hbFix:f^[p] b=b:=hbP.periodic.2
  have hmu:cycleMultiplier d c y p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 y p hYPer.periodic)).ne')
  have hmuB:cycleMultiplier d c b p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 b p hbP.periodic)).ne')
  have hKglob:K⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled hp L (mem_littleCycle.2 ⟨0,hp,z,hz,rfl⟩)
  have hKVL:K⊆L.V:=(littleFill_subset_U L).trans (subset_closure.trans L.closureIn)
  have hN:0<p*q:=Nat.mul_pos hp (by omega)
  let A0:ℝ:=(d:ℝ)^v*A
  have hA0:A0∈landingAngles d hd c b:=actual_ray_shift_lands hd hc.1 hA
  have hA0P:(phaseAngle A0)^(d^(p*q))=phaseAngle A0:=by
    have h:=actual_orbit_angle_exact_period hd hc.1 hYPer hmu hN hA hAP hAM v hA0
    exact h.1
  have hAvoid:∀k:ℕ,0<k→f^[k] 0≠b:=by
    intro k _
    exact critical_orbit_cannot_meet_preperiodic hc (m:=0) hp (by rw[orbitPoint_zero];exact hbFix) k
  have hTailMu:cycleMultiplier d c y v≠0:=regular_fiber_of_no_critical_orbit hd hAvoid rfl
  have hShift:=actual_regular_portrait_shift_bijOn hd hc.1 (show f^[v] y=b from rfl) hTailMu
  have hMarkedEq:markedPhases d p q hd c b=actualLandedPhases d hd c b:=by
    ext u;constructor
    · rintro ⟨hu,_,hl⟩;exact ⟨hu,hl⟩
    · intro hu
      refine ⟨hu.1,?_,hu.2⟩
      exact periodic_anchor_forces_every_landing_phase hd hc.1 hbP hmuB hN
        (norm_phaseAngle A0) hu.1 hA0 hu.2 hA0P
  obtain ⟨G,hG,hOnto⟩:=actual_marked_phase_onto hd hp (by omega:0<q) hc.1 ha L
    J.continuous.continuousOn J.injective.injOn L.Uopen (littleFill_subset_U L) (subset_refl _) hConj hImg
    hb hbFix (show phaseAngle A0∈markedPhases d p q hd c b from ⟨norm_phaseAngle _,hA0P,hA0⟩)
  rw[hMarkedEq] at hG hOnto
  have hGBij:BijOn G (actualLandedPhases d hd c b) (actualLandedPhases d hd a (J b)):=by
    refine ⟨fun u hu=>⟨(hG u hu).1,(hG u hu).2.2.2.1⟩,?_,?_⟩
    · intro u hu w hw he
      by_contra hne
      exact actual_model_phase_pair_injective hd hc.1 ha hbP hmuB hN hA0 hA0P (littleFill_isCompact L)
        hb hKglob L.Vopen hKVL J hImg hAdj hu.1 hw.1 hne (hG u hu).1 (hG w hw).1
        hu.2 hw.2 (hG u hu).2.2.2.1 (hG u hu).2.2.1 (hG w hw).2.2.1 he
    · intro u hu;exact hOnto u hu.1 hu.2
  let H:=J∘f^[v]
  let G':ℂ→ℂ:=fun u=>G (u^(d^v))
  refine ⟨G',hGBij.comp hShift,?_⟩
  intro u hu
  have hU:=hShift.mapsTo hu
  have hEq:G' (u^(d^p))=(G' u)^d:=by
    dsimp[G'];rw[←pow_mul,Nat.mul_comm (d^p) (d^v),pow_mul]
    exact (hG _ hU).2.2.2.2
  obtain ⟨θ,hθ⟩:=exists_real_angle hu.1
  have hΘ:phaseAngle ((d:ℝ)^v*θ)=u^(d^v):=by
    rw[show (d:ℝ)^v=((d^v:ℕ):ℝ) by simp,phaseAngle_pow,hθ]
  have hLim:= (hG _ hU).2.2.1
  have hShiftLim:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,(d:ℝ)^v*θ)))) (𝓝[>] 0) (𝓝 (G' u)):=by
    simpa only[physicalStrip_eq_angle_ray,hΘ,G'] using hLim
  have hL: Tendsto (fun t=>globalPhi d hd a (H (physicalStrip hd c (t,θ)))) (𝓝[>] 0) (𝓝 (G' u)):=
    (actual_shifted_phase_limit_iff (k:=v) hd hc.1 J θ).2 hShiftLim
  exact ⟨hEq,by simpa only[physicalStrip_eq_angle_ray,hθ] using hL⟩

end GeneralMultibrot.ActualDLValueChartPhaseBijection
