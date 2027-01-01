/- Model QC conjugacy with exact exterior ray correspondence (not
assuming model-parameter frontier or equality) transfers to the real
physical little return and all satellite touching cycle phases. -/
module
public import GeneralMultibrot.ActualAKLSOuterGeometryBundle
public import GeneralMultibrot.ActualAKLSPhysicalModelEquality
public import GeneralMultibrot.ActualAKLSContactModelAlignment
public import GeneralMultibrot.RigidityGlobalTransfer

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualAKLSModelRotation GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.ActualAKLSPhysicalModelEquality GeneralMultibrot.ActualAKLSContactModelAlignment
open GeneralMultibrot.ActualAKLSWholeLittleCycleComparison
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder
namespace GeneralMultibrot.ActualAKLSPhysicalModelQC
set_option maxHeartbeats 5000000

/-- Actual global QC comparison extending the aligned hybrid return
conjugacy on an open neighborhood of the entire physical little fill.
Its marked-point conclusion quantifies every finite physical pulled
portrait, not merely the old dividing vertex. -/
theorem actual_physical_return_comparison_of_model_QC {d n:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    {bA bB:NoWanderingDomains.BeltramiCoeff}
    (hA:NoWanderingDomains.IsQCAnalytic C.Ca.J bA)
    (hB:NoWanderingDomains.IsQCAnalytic C.Cb.J bB)
    {M:ℂ→ℂ}{bM:NoWanderingDomains.BeltramiCoeff}
    (hM:NoWanderingDomains.IsQCAnalytic M bM)(hM0:M 0=0)
    (hMC:∀z:ℂ,M (criticalIter d C.Ca.a z)=criticalIter d C.Cb.a (M z))
    {ω:ℂ}(hRay:∀w:ℂ,‖w‖=1→∀t>0,
      M (rayPt (fun p=>globalChi d hd p.1 p.2) C.Ca.a w t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a (ω*w) t)
    (hLabels:∀m w,w∈physicalFullPulledPhases S.base.left m C.x→P.Hb m w=ω*P.Ha m w):
    ∃H:ℂ→ℂ,∃bH:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H bH∧H 0=0∧
      H '' littleFill S.base.left.L=littleFill S.base.right.L∧
      (∀z:ℂ,C.Cb.J (H z)=M (C.Ca.J z))∧
      (∃U:Set ℂ,IsOpen U∧littleFill S.base.left.L⊆U∧
        ∀z∈U,(criticalIter d b)^[n] (H z)=H ((criticalIter d a)^[n] z))∧
      ∀m w,w∈physicalFullPulledPhases S.base.left m C.x→
        ∃z∈littleFill S.base.left.L,
        Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a w) (𝓝[>] 0) (𝓝 z)∧
        Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b w) (𝓝[>] 0) (𝓝 (H z)):=by
  let EB:=hB.1.1.homeomorph C.Cb.J
  let H:ℂ→ℂ:=fun z=>EB.symm (M (C.Ca.J z))
  let EM:=hM.1.1.homeomorph M
  have hMI:M '' filledJuliaSet d C.Ca.a=filledJuliaSet d C.Cb.a:=
    GeneralMultibrot.RigidityGlobalTransfer.filledJulia_image_conjugacy (H:=EM) hMC
  obtain ⟨bI,hI,_⟩:=actual_qc_inversion_K hB
  obtain ⟨bRA,hRA⟩:=qc_comp hM hA
  obtain ⟨bH,hH⟩:=qc_comp hI hRA
  have hH':NoWanderingDomains.IsQCAnalytic H bH:=by simpa only [H,Function.comp_def,EB] using hH
  have hEq(z:ℂ):C.Cb.J (H z)=M (C.Ca.J z):=EB.apply_symm_apply _
  have hH0:H 0=0:=hB.1.1.injective (by rw [hEq,C.Ca.J0,C.Cb.J0,hM0])
  have hImg:H '' littleFill S.base.left.L=littleFill S.base.right.L:=by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hAz:C.Ca.J z∈filledJuliaSet d C.Ca.a:=C.Ca.Img ▸ mem_image_of_mem C.Ca.J hz
      have hBz:C.Cb.J (H z)∈filledJuliaSet d C.Cb.a:=by
        rw [hEq,←hMI]
        exact mem_image_of_mem M hAz
      rw [←C.Cb.Img] at hBz
      obtain ⟨v,hv,he⟩:=hBz
      exact (hB.1.1.injective he) ▸ hv
    · intro hy
      obtain ⟨z,rfl⟩:=hH'.1.1.surjective y
      have hBz:C.Cb.J (H z)∈filledJuliaSet d C.Cb.a:=C.Cb.Img ▸ mem_image_of_mem C.Cb.J hy
      rw [hEq,←hMI] at hBz
      obtain ⟨w,hw,he⟩:=hBz
      have hAz: C.Ca.J z∈filledJuliaSet d C.Ca.a:=hM.1.1.injective he ▸ hw
      rw [←C.Ca.Img] at hAz
      obtain ⟨v,hv,he⟩:=hAz
      exact mem_image_of_mem H ((hA.1.1.injective he) ▸ hv)
  let U:=C.Ca.V0∩H⁻¹' C.Cb.V0
  have hU:IsOpen U:=C.Ca.Vo.inter (C.Cb.Vo.preimage hH'.1.1.continuous)
  have hKU:littleFill S.base.left.L⊆U:=fun z hz=>⟨C.Ca.KV hz,C.Cb.KV (hImg ▸ mem_image_of_mem H hz)⟩
  have hConj(z:ℂ)(hz:z∈U):(criticalIter d b)^[n] (H z)=H ((criticalIter d a)^[n] z):=by
    apply hB.1.1.injective
    rw [C.Cb.Conj (H z) hz.2,hEq,hEq,C.Ca.Conj z hz.1]
    exact (hMC _).symm
  refine ⟨H,bH,hH',hH0,hImg,hEq,⟨U,hU,hKU,hConj⟩,?_⟩
  intro m w hw
  obtain ⟨z,hz,y,hy,hAland,hBland,hModA,hModB⟩:=actual_phasefamily_model_landings hd ha hb C P m hw
  have hNorm:‖P.Ha m w‖=1:=((P.HaBij m).mapsTo hw).1
  have hModR:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a (P.Hb m w))
      (𝓝[>] 0) (𝓝 (M (C.Ca.J z))):=by
    refine (hM.1.1.continuous.continuousAt.tendsto.comp hModA).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht':0<t:=ht
    rw [hLabels m w hw]
    exact hRay _ hNorm t ht' 
  have hyEq:C.Cb.J y=M (C.Ca.J z):=tendsto_nhds_unique hModB hModR
  have he:y=H z:=hB.1.1.injective (hyEq.trans (hEq z).symm)
  exact ⟨z,hz,hAland,he ▸ hBland⟩


theorem actual_satellite_aligned_whole_cycle_of_model_QC {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hx:ExactPeriodicPoint d a x p)(hy:ExactPeriodicPoint d b y p)
    (Pa:TrackedReturn d hd a p)(Pb:TrackedReturn d hd b p)
    {S:StrongPairedReturn d hd a b (p*q)}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hNestA:littleFill S.base.left.L⊆littleFill Pa.L)
    (hNestB:littleFill S.base.right.L⊆littleFill Pb.L)
    (hxK:x∈littleFill S.base.left.L)(hyK:y∈littleFill S.base.right.L)
    {A:ℝ}(hA:A∈landingAngles d hd a x)(hB:A∈landingAngles d hd b y)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j:ℕ,0 < j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)
    {bA bB:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic C.Ca.J bA)
    (hQB:NoWanderingDomains.IsQCAnalytic C.Cb.J bB)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    {M:ℂ→ℂ}{bM:NoWanderingDomains.BeltramiCoeff}
    (hM:NoWanderingDomains.IsQCAnalytic M bM)(hM0:M 0=0)
    (hMC:∀z:ℂ,M (criticalIter d C.Ca.a z)=criticalIter d C.Cb.a (M z))
    {ω:ℂ}(hRay:∀w:ℂ,‖w‖=1→∀t>0,
      M (rayPt (fun p=>globalChi d hd p.1 p.2) C.Ca.a w t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a (ω*w) t)
    (hLabels:∀m w,w∈physicalFullPulledPhases S.base.left m C.x→P.Hb m w=ω*P.Ha m w):
    ∃H:ℂ→ℂ,∃bH:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H bH∧H 0=0∧H x=y∧
      H '' littleFill S.base.left.L=littleFill S.base.right.L ∧
      ∃Q:ℂ→ℂ,ContinuousOn Q (littleCycle S.base.left.L)∧
        BijOn Q (littleCycle S.base.left.L) (littleCycle S.base.right.L)∧
        EqOn Q H (littleFill S.base.left.L)∧
        (∀z∈littleCycle S.base.left.L,Q (criticalIter d a z)=criticalIter d b (Q z))∧
        ∀j:ℕ,Q (criticalOrbit d a j)=criticalOrbit d b j:=by
  obtain ⟨H,bH,hH,hH0,hImg,hEq,⟨U,hU,hUK,hConj⟩,hMark⟩:=
    actual_physical_return_comparison_of_model_QC hd ha hb C P hQA hQB hM hM0 hMC hRay hLabels
  have hpn:p<p*q:=by have e:=Nat.mul_le_mul_left p hq;have := hx.1;omega
  have hxNe:x≠C.x:=by
    intro he
    rw [he] at hx
    exact hpn.ne (hx.2.symm.trans C.hxP.2)
  have hyNe:y≠C.y:=by
    intro he
    rw [he] at hy
    exact hpn.ne (hy.2.symm.trans C.hyP.2)
  have hxFix:(criticalIter d a)^[p*q] x=x:=by
    rw [iterate_mul]
    exact Function.iterate_fixed hx.periodic.2 q
  have hyFix:(criticalIter d b)^[p*q] y=y:=by
    rw [iterate_mul]
    exact Function.iterate_fixed hy.periodic.2 q
  obtain ⟨v,w,hv,hw,hVW,hVLand,hWLand⟩:=
    actual_contact_model_phase_rotation hd ha hb C P hQA.1.1 hQB.1.1 hα hβ hInf hInG hLabels
      hxK hyK hxFix hyFix hxNe hyNe (norm_phaseAngle A) hAP hA hB
  have hW':Tendsto (rayPt (fun z=>globalChi d hd z.1 z.2) C.Cb.a w) (𝓝[>]0) (𝓝 (M (C.Ca.J x))):=by
    refine (hM.1.1.continuous.continuousAt.tendsto.comp hVLand).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht':0<t:=ht
    rw [hVW]
    exact hRay _ hv t ht' 
  have hXY:C.Cb.J y=M (C.Ca.J x):=tendsto_nhds_unique hWLand hW'
  have hHx:H x=y:=hQB.1.1.injective ((hEq x).trans hXY.symm)
  obtain ⟨Q,hQC,hQB',hQH,hDynamic,hOrbit⟩:=
    actual_satellite_little_cycle_comparison hd hq ha hb hx hy Pa Pb S.base.left S.base.right
      hNestA hNestB hxK hyK hA hB hAP hAM hH hH0 hHx hImg
      (fun z hz=>hConj z (hUK hz))
  exact ⟨H,bH,hH,hH0,hHx,hImg,Q,hQC,hQB',hQH,hDynamic,hOrbit⟩


end GeneralMultibrot.ActualAKLSPhysicalModelQC
