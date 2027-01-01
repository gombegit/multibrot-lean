/- Actual finite-prefix return conjugacy from equality of the two
normalized models up to their verified common (d−1)-root phase
rotation. Every genuine physical pulled mark is transported by the
same global QC homeomorphism, not by an independent branch choice. -/
module
public import GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
public import GeneralMultibrot.ActualAKLSModelRotation
public import GeneralMultibrot.ActualAKLSQCLocalDistortion

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualAKLSModelRotation GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualAKLSQCLocalDistortion
namespace GeneralMultibrot.ActualAKLSPhysicalModelEquality
set_option maxHeartbeats 4400000

/-- The chosen all-depth model label retains the actual radial landing,
by uniqueness of that label, not just of an angle order. -/
theorem actual_phasefamily_model_landings {d n:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (m:ℕ){w:ℂ}(hw:w∈physicalFullPulledPhases S.base.left m C.x):
    ∃z∈littleFill S.base.left.L,∃y∈littleFill S.base.right.L,
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a w) (𝓝[>] 0) (𝓝 z) ∧
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b w) (𝓝[>] 0) (𝓝 y) ∧
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) C.Ca.a (P.Ha m w)) (𝓝[>] 0) (𝓝 (C.Ca.J z)) ∧
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a (P.Hb m w)) (𝓝[>] 0) (𝓝 (C.Cb.J y)):=by
  have hq:0<C.q:=by have:=C.hq;omega
  have hwB:w∈physicalFullPulledPhases S.base.right m C.y:=P.Xcommon m ▸ hw
  obtain ⟨_,z,hz,hzF,hzRay⟩:=(full_pulled_phases_membership ha.1 S.base.left m).1 hw
  obtain ⟨_,y,hy,hyF,hyRay⟩:=(full_pulled_phases_membership hb.1 S.base.right m).1 hwB
  obtain ⟨F,_,hF⟩:=actual_full_lift_labeling hd S.base.hn hq ha S.base.left C.Ca C.hxK C.hxP
    C.Ha C.hBijA C.hPer C.hLimA m
  obtain ⟨G,_,hG⟩:=actual_full_lift_labeling hd S.base.hn hq hb S.base.right C.Cb C.hyK C.hyP
    C.Hb C.hBijB (fun v hv=>C.hPer v (C.hΘ.symm ▸ hv)) C.hLimB m
  have hFphase:F w=P.Ha m w:=tendsto_nhds_unique (hF w hw).2.1 (P.HaLim m w hw)
  have hGphase:G w=P.Hb m w:=tendsto_nhds_unique (hG w hwB).2.1 (P.HbLim m w hw)
  exact ⟨z,hz,y,hy,hzRay,hyRay,hFphase ▸ (hF w hw).2.2 z hz hzF hzRay,
    hGphase ▸ (hG w hwB).2.2 y hy hyF hyRay⟩

/-- Actual global QC comparison extending the aligned hybrid return
conjugacy on an open neighborhood of the entire physical little fill.
Its marked-point conclusion quantifies every finite physical pulled
portrait, not merely the old dividing vertex. -/
theorem actual_physical_return_comparison_of_model_equality {d n:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    {bA bB:NoWanderingDomains.BeltramiCoeff}
    (hA:NoWanderingDomains.IsQCAnalytic C.Ca.J bA)
    (hB:NoWanderingDomains.IsQCAnalytic C.Cb.J bB)
    {ω:ℂ}(hω:ω^(d-1)=1)(hModel:C.Cb.a=ω*C.Ca.a)
    (hLabels:∀m w,w∈physicalFullPulledPhases S.base.left m C.x→P.Hb m w=ω*P.Ha m w):
    ∃H:ℂ→ℂ,∃bH:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H bH∧H 0=0∧
      H '' littleFill S.base.left.L=littleFill S.base.right.L∧
      (∀z:ℂ,C.Cb.J (H z)=ω*C.Ca.J z)∧
      (∃U:Set ℂ,IsOpen U∧littleFill S.base.left.L⊆U∧
        ∀z∈U,(criticalIter d b)^[n] (H z)=H ((criticalIter d a)^[n] z))∧
      ∀m w,w∈physicalFullPulledPhases S.base.left m C.x→
        ∃z∈littleFill S.base.left.L,
        Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a w) (𝓝[>] 0) (𝓝 z)∧
        Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b w) (𝓝[>] 0) (𝓝 (H z)):=by
  let EB:=hB.1.1.homeomorph C.Cb.J
  let H:ℂ→ℂ:=fun z=>EB.symm (ω*C.Ca.J z)
  have hω0:ω≠0:=norm_ne_zero_iff.1 ((Complex.norm_eq_one_of_pow_eq_one hω (by omega)).trans_ne one_ne_zero)
  obtain ⟨bI,hI,_⟩:=actual_qc_inversion_K hB
  obtain ⟨bR,hR⟩:=qc_affine hω0 0
  have hR':NoWanderingDomains.IsQCAnalytic (fun z:ℂ=>ω*z) bR:=by simpa using hR
  obtain ⟨bRA,hRA⟩:=qc_comp hR' hA
  obtain ⟨bH,hH⟩:=qc_comp hI hRA
  have hH':NoWanderingDomains.IsQCAnalytic H bH:=by simpa only [H,Function.comp_def,EB] using hH
  have hEq(z:ℂ):C.Cb.J (H z)=ω*C.Ca.J z:=EB.apply_symm_apply _
  have hH0:H 0=0:=hB.1.1.injective (by rw [hEq,C.Ca.J0,C.Cb.J0,mul_zero])
  have hImg:H '' littleFill S.base.left.L=littleFill S.base.right.L:=by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hAz:C.Ca.J z∈filledJuliaSet d C.Ca.a:=C.Ca.Img ▸ mem_image_of_mem C.Ca.J hz
      have hBz:C.Cb.J (H z)∈filledJuliaSet d C.Cb.a:=by
        rw [hEq,hModel]
        exact (actual_filled_rotation_iff hd hω C.Ca.a (C.Ca.J z)).2 hAz
      rw [←C.Cb.Img] at hBz
      obtain ⟨v,hv,he⟩:=hBz
      exact (hB.1.1.injective he) ▸ hv
    · intro hy
      obtain ⟨z,rfl⟩:=hH'.1.1.surjective y
      have hBz:C.Cb.J (H z)∈filledJuliaSet d C.Cb.a:=C.Cb.Img ▸ mem_image_of_mem C.Cb.J hy
      rw [hEq,hModel] at hBz
      have hAz: C.Ca.J z∈filledJuliaSet d C.Ca.a:=(actual_filled_rotation_iff hd hω C.Ca.a (C.Ca.J z)).1 hBz
      rw [←C.Ca.Img] at hAz
      obtain ⟨v,hv,he⟩:=hAz
      exact mem_image_of_mem H ((hA.1.1.injective he) ▸ hv)
  let U:=C.Ca.V0∩H⁻¹' C.Cb.V0
  have hU:IsOpen U:=C.Ca.Vo.inter (C.Cb.Vo.preimage hH'.1.1.continuous)
  have hKU:littleFill S.base.left.L⊆U:=fun z hz=>⟨C.Ca.KV hz,C.Cb.KV (hImg ▸ mem_image_of_mem H hz)⟩
  have hConj(z:ℂ)(hz:z∈U):(criticalIter d b)^[n] (H z)=H ((criticalIter d a)^[n] z):=by
    apply hB.1.1.injective
    rw [C.Cb.Conj (H z) hz.2,hEq,hEq,C.Ca.Conj z hz.1,hModel]
    exact orbitPoint_rotation hd hω C.Ca.a (C.Ca.J z) 1
  refine ⟨H,bH,hH',hH0,hImg,hEq,⟨U,hU,hKU,hConj⟩,?_⟩
  intro m w hw
  obtain ⟨z,hz,y,hy,hAland,hBland,hModA,hModB⟩:=actual_phasefamily_model_landings hd ha hb C P m hw
  have hNorm:‖P.Ha m w‖=1:=((P.HaBij m).mapsTo hw).1
  have hModR:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a (P.Hb m w))
      (𝓝[>] 0) (𝓝 (ω*C.Ca.J z)):=by
    refine (hModA.const_mul ω).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht':0<t:=ht
    rw [hModel,hLabels m w hw,actual_model_ray_rotation hd hω C.Ca.ha.1 hNorm ht']
  have hyEq:C.Cb.J y=ω*C.Ca.J z:=tendsto_nhds_unique hModB hModR
  have he:y=H z:=hB.1.1.injective (hyEq.trans (hEq z).symm)
  exact ⟨z,hz,hAland,he ▸ hBland⟩

end GeneralMultibrot.ActualAKLSPhysicalModelEquality
