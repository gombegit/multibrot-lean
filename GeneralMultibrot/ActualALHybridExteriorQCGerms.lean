/- The genuine ordinary external coordinates of the original
and hybrid-model compact continua carry the actual global QC
comparison to a boundedly distorted local QC exterior map.
All uniform low-norm approach and local QC germs are conclusions.
The compact continua are not assumed locally connected. -/
module
public import GeneralMultibrot.ActualAKLSContactBoundaryBundle
public import GeneralMultibrot.CanonicalOrdinaryInnerCollar

@[expose] public section
open Set Filter Topology Complex Function Metric MeasureTheory
open scoped Real
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.ActualAKLSDiskLocalQCSandwich GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.ActualAKLSLocalQCGlobal GeneralMultibrot.RigidityBeltrami
noncomputable section
namespace GeneralMultibrot.ActualALHybridExteriorQCGerms
set_option maxHeartbeats 2600000

theorem actual_hybrid_exterior_QC_data {K L:Set ℂ}{φ θ ψ ξ:ℂ→ℂ}
    (A:ExteriorPair K φ θ)(B:ExteriorPair L ψ ξ)
    (hK:IsCompact K)(hL:IsCompact L)
    {J:ℂ≃ₜℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (hJ:NoWanderingDomains.IsQCAnalytic J b)(hImg:J '' K=L):
    let G:=ξ∘J∘φ
    MapsTo G exterior exterior∧
    (∀ε>0,∃R>1,∀w∈exterior,‖w‖<R→‖G w‖<Real.exp ε)∧
    (∀ᵐ z:ℂ,z∈exterior→‖beltrami G z‖≤(b.K-1)/(b.K+1))∧
    ∀z∈exterior,∃g:ℂ→ℂ,∃b':NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic g b'∧g=ᶠ[𝓝 z]G:=by
  intro G
  have hA:MapsTo (J∘φ) exterior Lᶜ:=by
    intro z hz he
    obtain ⟨w,hw,hwe⟩:=hImg.symm ▸ he
    exact A.phi_maps hz (J.injective hwe ▸ hw)
  have hG:MapsTo G exterior exterior:=B.theta_maps.comp hA
  have hLow:∀ε>0,∃R>1,∀w∈exterior,‖w‖<R→‖G w‖<Real.exp ε:=by
    intro ε hε
    let Bad:={z:ℂ|z∈Lᶜ∧Real.exp ε≤‖ξ z‖}
    let O:=(closure Bad)ᶜ
    have hOo:IsOpen O:=isClosed_closure.isOpen_compl
    have hLO:L⊆O:=by
      intro z hz hBad
      haveI:NeBot (𝓝[Bad] z):=mem_closure_iff_nhdsWithin_neBot.mp hBad
      have hNear:=B.near hz (Real.one_lt_exp_iff.mpr hε)
      obtain ⟨w,hw,hw'⟩:=((show ∀ᶠ w in 𝓝[Bad] z,w∈Bad from self_mem_nhdsWithin).and (nhdsWithin_le_nhds hNear)).exists
      exact (not_lt_of_ge hw.2) (hw' hw.1)
    have hPre:IsOpen (J ⁻¹' O):=hOo.preimage J.continuous
    have hPreK:K⊆J ⁻¹' O:=fun z hz=>hLO (hImg ▸ mem_image_of_mem _ hz)
    obtain ⟨δ,hδ,hD⟩:=A.low hPre hPreK
    refine ⟨Real.exp δ,Real.one_lt_exp_iff.mpr hδ,fun w hw hwδ=>?_⟩
    have hNot:J (φ w)∉closure Bad:=hD w hw hwδ
    exact lt_of_not_ge (fun h=>hNot (subset_closure ⟨hA hw,h⟩))
  have hEo:IsOpen exterior:=isOpen_lt continuous_const continuous_norm
  have hJφ:ContinuousOn (J∘φ) exterior:=J.continuous.comp_continuousOn A.phi_diff.continuousOn
  have hRatioJ:∀ᵐ z:ℂ,z∈(univ:Set ℂ)→ ratio J z≤(b.K-1)/(b.K+1):=
    (local_qc_ae_ratio hJ b.one_le_K le_rfl).mono fun z hz _=>hz.2.2
  have hBi:InjOn ξ Lᶜ:=fun z hz w hw he=>by rw[←B.right z hz,he,B.right w hw]
  have hLoc(z:ℂ)(hz:z∈exterior):
    ∃V:Set ℂ,IsOpen V∧z∈V∧V⊆exterior∧
      (∃g:ℂ→ℂ,∃bg:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic g bg∧g=ᶠ[𝓝 z]G)∧
      (∀ᵐ w:ℂ,w∈V→‖beltrami G w‖≤(b.K-1)/(b.K+1)):=by
    obtain ⟨a,ha,haL⟩:=Metric.isOpen_iff.mp hL.isClosed.isOpen_compl _ (hA hz)
    let V₀:=ball (J (φ z)) a
    have hV₀j:TauCeti.IsJordanDomain V₀:=TauCeti.isJordanDomain_ball _ ha
    have hN:IsOpen (exterior∩(J∘φ)⁻¹'V₀):=hJφ.isOpen_inter_preimage hEo isOpen_ball
    have hzN:z∈exterior∩(J∘φ)⁻¹'V₀:=⟨hz,mem_ball_self ha⟩
    obtain ⟨r,hr,hrN⟩:=Metric.isOpen_iff.mp hN _ hzN
    let V:=ball z r
    have hVj:TauCeti.IsJordanDomain V:=TauCeti.isJordanDomain_ball _ hr
    have hVe:V⊆exterior:=hrN.trans inter_subset_left
    have hQφ:MapsTo (J∘φ) V V₀:=fun w hw=>(hrN hw).2
    obtain ⟨hGerm,hRatio⟩:=actual_holomorphic_QC_sandwich_germs hVj hV₀j
      (A.phi_diff.mono hVe) (A.phi_inj.mono hVe) (B.theta_diff.mono haL) (hBi.mono haL)
      hJ (mapsTo_univ φ V) hQφ (show EqOn G (ξ∘J∘φ) V from fun _ _=>rfl) b.one_le_K hRatioJ
    exact ⟨V,isOpen_ball,mem_ball_self hr,hVe,hGerm z (mem_ball_self hr),hRatio.mono fun w hw hwV=>(hw hwV).2.2⟩
  refine ⟨hG,hLow,?_,fun z hz=>?_⟩
  · rw[ae_iff]
    let Bad:={z:ℂ|¬(z∈exterior→‖beltrami G z‖≤(b.K-1)/(b.K+1))}
    apply measure_null_of_locally_null Bad
    intro z hz
    have hzE:z∈exterior:=by by_contra hn;exact hz (fun he=>(hn he).elim)
    obtain ⟨V,hVo,hzV,hVe,_,hA⟩:=hLoc z hzE
    refine ⟨Bad∩V,inter_mem_nhdsWithin Bad (hVo.mem_nhds hzV),?_⟩
    refine measure_mono_null ?_ (ae_iff.mp hA)
    intro w hw he
    exact hw.1 (fun _=>he hw.2)
  · obtain ⟨V,_,_,_,hG,_⟩:=hLoc z hz
    exact hG

end GeneralMultibrot.ActualALHybridExteriorQCGerms
