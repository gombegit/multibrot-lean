/-
Full actual physical-to-intrinsic satellite phase bijection from a true
polynomial-like return and one actual separating pair of little-filled
pieces. Genuine straightening/open chart, exact source q count,
intrinsic onto, actual contiguous-fiber separation, and cyclic collapse
propagation jointly discharge any assumed intrinsic ray count or
symbolic tuning marking.
-/
module
public import GeneralMultibrot.ActualSatellitePhaseMapInjective
public import GeneralMultibrot.ActualHybridPhaseOnto
public import GeneralMultibrot.ActualHybridContiguousFibers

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
noncomputable section
namespace GeneralMultibrot.ActualHybridSatellitePhaseBijection
set_option maxHeartbeats 2400000

/-- Construct the genuine hybrid chart and exact bijection of all
physical satellite landed phases at b with all intrinsic actual
landed phases at the model point χ(b). The sole extra separation
input is that one actual pair divides the old little filled continuum
into two nonempty sector pieces. This does not assume intrinsic q
cardinality or order, nor a noncollapse/marking principle. -/
theorem actual_hybrid_satellite_phase_bijection_chart {d n q:ℕ} (hd:2≤d) (hn:0<n) (hq:2≤q)
    {c b:ℂ} (hc:c∈multibrotSet d) (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip : ∀ z∈L.U, ∀ i : ℕ, 0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L) (hb:b∈littleFill L)
    (hPer:ExactPeriodicPoint d c b n) (hRep:1<‖cycleMultiplier d c b n‖)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b)
    (hAP:(phaseAngle A)^(d^(n*q))=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n*q≤k)
    (hSides:
      let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
      let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
      let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
      (littleFill L∩U).Nonempty ∧ (littleFill L∩W).Nonempty) :
    ∃ a:ℂ,∃ χ:littleFill L ≃ₜ filledJuliaSet d a, ∃ J H:ℂ→ℂ,
      a∈multibrotSet d ∧ (χ ⟨0,h0⟩:ℂ)=0 ∧ (∀z:littleFill L,(χ z:ℂ)=J z) ∧
      BijOn H (actualLandedPhases d hd c b) (actualLandedPhases d hd a (J b)) ∧
      Nat.card (actualLandedPhases d hd a (J b))=q ∧
      (∀u∈actualLandedPhases d hd c b,
        H (u^(d^n))=(H u)^d ∧
        Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 (H u))) ∧
      ContinuousOn J L.V ∧ InjOn J L.V ∧
      (∀ W:Set ℂ,IsOpen W→W⊆L.V→IsOpen (J '' W)) ∧
      J '' littleFill L=filledJuliaSet d a ∧
      ∃ V0:Set ℂ,IsOpen V0 ∧ littleFill L⊆V0 ∧ V0⊆L.U ∧
        ∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z) := by
  have hμ:=norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')
  have hnq:0<n*q := Nat.mul_pos hn (by omega)
  have hFix:(criticalIter d c)^[n] b=b := hPer.periodic.2
  obtain ⟨a,χ,ha,hχ0,J,V0,hJc,hJi,hVo,hKV,hVU,hConj,hχ,hAE,hOpen,hJV,hFactor⟩ :=
    actual_little_return_straightening_open hd hn L hU hVc hVb hVf hSkip h0
  have hUV:L.U⊆L.V := subset_closure.trans L.closureIn
  have hKVL:littleFill L⊆L.V := (littleFill_subset_U L).trans hUV
  have hKG:littleFill L⊆filledJuliaSet d c := by
    intro z hz
    exact littleCycle_subset_filled hn L (mem_littleCycle.2 ⟨0,hn,z,hz,rfl⟩)
  have hImg:J '' littleFill L=filledJuliaSet d a := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (hχ ⟨z,hz⟩) ▸ (χ ⟨z,hz⟩).2
    · intro hw
      let z:=χ.symm ⟨w,hw⟩
      refine ⟨z,z.2,?_⟩
      rw [←hχ z]
      exact congrArg Subtype.val (χ.apply_symm_apply ⟨w,hw⟩)
  have hu0:phaseAngle A∈markedPhases d n q hd c b := ⟨norm_phaseAngle A,hAP,hA⟩
  obtain ⟨H,hH,hOnto⟩:=actual_marked_phase_onto hd hn (by omega:0<q) hc ha L hJc hJi hVo hKV hVU hConj hImg hb hFix hu0
  have hSetEq:markedPhases d n q hd c b=actualLandedPhases d hd c b := by
    ext u
    constructor
    · intro hu
      exact ⟨hu.1,hu.2.2⟩
    · intro hu
      obtain ⟨s,hs⟩:=exists_real_angle hu.1
      have hsL:s∈landingAngles d hd c b := by change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle s)) (𝓝[>] 0) (𝓝 b);rw [hs];exact hu.2
      have he:=(actual_orbit_angle_exact_period hd hc hPer hμ hnq hA hAP hAM 0 hsL).1
      rw [hs] at he
      exact ⟨hu.1,he,hu.2⟩
  rw [hSetEq] at hH hOnto
  have hSPhase (s:ℝ) (hs:s∈landingAngles d hd c b):phaseAngle s∈actualLandedPhases d hd c b := ⟨norm_phaseAngle s,hs⟩
  have hSland (s:ℝ) (hs:s∈landingAngles d hd c b):Tendsto (fun t=>physicalStrip hd c (t,s)) (𝓝[>] 0) (𝓝 b) := by
    simp only [physicalStrip_eq_angle_ray];exact hs
  have hSLim (s:ℝ) (hs:s∈landingAngles d hd c b):Tendsto
      (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,s)))) (𝓝[>] 0) (𝓝 (H (phaseAngle s))) := by
    simp only [physicalStrip_eq_angle_ray]
    exact (hH _ (hSPhase s hs)).2.2.1
  have hAprops:=hH _ (hSPhase A hA)
  have hBprops:=hH _ (hSPhase B hB)
  have hNe:H (phaseAngle A)≠H (phaseAngle B) :=
    transferred_phases_distinct_of_two_sides hd hc ha hAB hB1 (hSland A hA) (hSland B hB)
      (littleFill_isCompact L) hb hKG L.Vopen hKVL hJc hJi hOpen hImg
      hAprops.1 hBprops.1 hAprops.2.2.2.1 (hSLim A hA) (hSLim B hB) hSides
  have hContig:∀s∈landingAngles d hd c b,∀t∈landingAngles d hd c b,s<t→t<s+1→H (phaseAngle s)=H (phaseAngle t)→
      (∀z∈landingAngles d hd c b,z∈Ioo s t→H (phaseAngle z)=H (phaseAngle s)) ∨
      (∀z∈landingAngles d hd c b,z∈Ioo t (s+1)→H (phaseAngle z)=H (phaseAngle s)) := by
    intro s hs t ht hst ht1 he
    classical
    by_cases hL:∀z∈landingAngles d hd c b,z∈Ioo s t→H (phaseAngle z)=H (phaseAngle s)
    · exact Or.inl hL
    · right
      push_neg at hL
      obtain ⟨u,hu,huI,huNe⟩:=hL
      intro v hv hvI
      by_contra hvNe
      have hTlim:=hSLim t ht
      rw [←he] at hTlim
      exact same_phase_pair_no_opposite_noncollapsed_rays hd hc ha hst ht1 huI hvI
        (hSland s hs) (hSland t ht) (hSland u hu) (hSland v hv)
        (littleFill_isCompact L) hb hKG L.Vopen hKVL hJc hJi hOpen hImg
        (hH _ (hSPhase s hs)).1 (hH _ (hSPhase u hu)).1 (hH _ (hSPhase v hv)).1 huNe hvNe
        (hSLim s hs) hTlim (hSLim u hu) (hSLim v hv)
  have hInj := actual_satellite_contiguous_phase_map_injective hd hq hc hPer hRep hA hB
    (phaseAngle_ne_of_strict_turn hAB hB1) hAP hAM (fun u hu=>(hH u hu).2.2.2.2) hContig
    ⟨phaseAngle A,hSPhase A hA,phaseAngle B,hSPhase B hB,hNe⟩
  have hMap:MapsTo H (actualLandedPhases d hd c b) (actualLandedPhases d hd a (J b)) := fun u hu=>⟨(hH u hu).1,(hH u hu).2.2.2.1⟩
  have hSurj:SurjOn H (actualLandedPhases d hd c b) (actualLandedPhases d hd a (J b)) := by
    intro v hv
    obtain ⟨u,hu,he⟩:=hOnto v hv.1 hv.2
    exact ⟨u,hu,he⟩
  let E:actualLandedPhases d hd c b→actualLandedPhases d hd a (J b):=fun u=>⟨H u,hMap u.2⟩
  have hEI:Injective E := fun u v he=>Subtype.ext (hInj u.2 v.2 (congrArg Subtype.val he))
  have hES:Surjective E := by intro v;obtain ⟨u,hu,he⟩:=hSurj v.2;exact ⟨⟨u,hu⟩,Subtype.ext he⟩
  have hCard:Nat.card (actualLandedPhases d hd c b)=q := actual_satellite_orbit_phase_count hd hq hc hPer hRep hA hB
    (phaseAngle_ne_of_strict_turn hAB hB1) hAP hAM 0
  have hCardA:Nat.card (actualLandedPhases d hd a (J b))=q := (Nat.card_congr (Equiv.ofBijective E ⟨hEI,hES⟩)).symm.trans hCard
  exact ⟨a,χ,J,H,ha,hχ0,hχ,⟨hMap,hInj,hSurj⟩,hCardA,(fun u hu=>⟨(hH u hu).2.2.2.2,(hH u hu).2.2.1⟩),
    hJc,hJi,hOpen,hImg,V0,hVo,hKV,hVU,hConj⟩

/-- Stable original phase-bijection API, obtained directly from the
actual open-chart version. -/
theorem actual_hybrid_satellite_phase_bijection_of_two_sides {d n q:ℕ} (hd:2≤d) (hn:0<n) (hq:2≤q)
    {c b:ℂ} (hc:c∈multibrotSet d) (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip : ∀ z∈L.U, ∀ i : ℕ, 0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L) (hb:b∈littleFill L)
    (hPer:ExactPeriodicPoint d c b n) (hRep:1<‖cycleMultiplier d c b n‖)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b)
    (hAP:(phaseAngle A)^(d^(n*q))=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n*q≤k)
    (hSides:
      let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
      let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
      let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
      (littleFill L∩U).Nonempty ∧ (littleFill L∩W).Nonempty) :
    ∃ a:ℂ,∃ χ:littleFill L ≃ₜ filledJuliaSet d a, ∃ J H:ℂ→ℂ,
      a∈multibrotSet d ∧ (χ ⟨0,h0⟩:ℂ)=0 ∧ (∀z:littleFill L,(χ z:ℂ)=J z) ∧
      BijOn H (actualLandedPhases d hd c b) (actualLandedPhases d hd a (J b)) ∧
      Nat.card (actualLandedPhases d hd a (J b))=q ∧
      ∀u∈actualLandedPhases d hd c b,
        H (u^(d^n))=(H u)^d ∧
        Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 (H u)) := by
  obtain ⟨a,χ,J,H,ha,hχ0,hχ,hBij,hCard,hPhase,_,_,_,_,_⟩ :=
    actual_hybrid_satellite_phase_bijection_chart hd hn hq hc L hU hVc hVb hVf hSkip h0 hb hPer hRep hAB hB1 hA hB hAP hAM hSides
  exact ⟨a,χ,J,H,ha,hχ0,hχ,hBij,hCard,hPhase⟩

end GeneralMultibrot.ActualHybridSatellitePhaseBijection
