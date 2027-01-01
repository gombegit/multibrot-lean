/- Genuine degree-independent exterior mating of normalized unicritical
models. Based on the exterior transport in Kurik MLC/LyB.lean (pinned
1927e00, Apache-2.0), using existing actual MRMT and local QC sandwiches.
The new coefficient is zero on the actual target filled Julia set;
the physical exterior coordinate becomes holomorphic. No hybrid
lamination or transversality theorem is assumed. -/
module
public import GeneralMultibrot.ActualAKLSContactBoundaryBundle
public import GeneralMultibrot.ActualFilledCollarStraightening
public import GeneralMultibrot.RigidityExteriorNormalization
public import GeneralMultibrot.ActualUniformGRPrincipal
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open GeneralMultibrot
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualAKLSLocalQCGlobal GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.ActualAKLSDiskLocalQCSandwich GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.ActualFilledCollarStraightening GeneralMultibrot.ActualUniformGRPrincipal
namespace GeneralMultibrot.ActualPrimitiveExteriorMating
set_option maxHeartbeats 2800000

def cross (d:ℕ)(hd:2≤d)(a b:ℂ)(z:ℂ):ℂ:=globalChi d hd b (globalPhi d hd a z)

theorem cross_green_inverse {d:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d):
    ∀z∉filledJuliaSet d a,
      cross d hd a b z∉filledJuliaSet d b∧
      greenPotential d b (cross d hd a b z)=greenPotential d a z∧
      cross d hd b a (cross d hd a b z)=z:=by
  intro z hz
  have hGa:=greenPotential_zero_of_mem hd ha
  have hGb:=greenPotential_zero_of_mem hd hb
  have hG:=greenPotential_pos_of_not_mem_filled hd hz
  have hdom:(a,z)∈dynamicalDomain d:=by change greenPotential d a 0<greenPotential d a z;rw [hGa];exact hG
  have hNorm:‖globalPhi d hd a z‖=Real.exp (greenPotential d a z):=(globalChart d hd).phi_norm (a,z) hdom
  have hround:(b,globalPhi d hd a z)∈dynamicalRound d:=by
    change Real.exp (greenPotential d b 0)<‖globalPhi d hd a z‖
    rw [hGb,hNorm];exact Real.exp_lt_exp.mpr hG
  have hDom':(b,cross d hd a b z)∈dynamicalDomain d:=(globalChart d hd).chi_maps (b,globalPhi d hd a z) hround
  have hPhi:globalPhi d hd b (cross d hd a b z)=globalPhi d hd a z:=(globalChart d hd).phi_chi _ hround
  have hNorm':‖globalPhi d hd b (cross d hd a b z)‖=Real.exp (greenPotential d b (cross d hd a b z)):=
    (globalChart d hd).phi_norm _ hDom'
  rw [hPhi,hNorm] at hNorm'
  have hG':greenPotential d b (cross d hd a b z)=greenPotential d a z:=(Real.exp_injective hNorm').symm
  refine ⟨?_,hG',?_⟩
  · intro h
    have he:=greenPotential_zero_of_mem_filled hd h
    rw [hG'] at he
    exact hG.ne' he
  · change globalChi d hd a (globalPhi d hd b (cross d hd a b z))=z
    rw [hPhi];exact (globalChart d hd).chi_phi _ hdom

/-- A global QC map composed with the actual conformal exterior
transport has literal global QC comparison germs with one uniform
bound on its local Beltrami ratio. Its values inside the model
filled set are immaterial. -/
theorem actual_cross_local_QC {d:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {H:ℂ → ℂ}{β:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H β):
    let N:=(filledJuliaSet d a)ᶜ
    let G:=H∘cross d hd a b
    (∀z∈N,∃g:ℂ → ℂ,∃γ:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic g γ∧g=ᶠ[𝓝 z]G)∧
    (∀ᵐ z:ℂ,z∈N → DifferentiableAt ℝ G z∧dz G z≠0∧ratio G z≤(β.K-1)/(β.K+1)):=by
  intro N G
  have hNo:IsOpen N:=(isClosed_filledJuliaSet hd a).isOpen_compl
  have hCross:=actual_exterior_conjugacy d hd ha hb
  have hA:DifferentiableOn ℂ (cross d hd a b) N:=hCross.2.1
  have hAi:InjOn (cross d hd a b) N:=hCross.1
  have hGc:ContinuousOn G N:=hH.1.1.continuous.comp_continuousOn hA.continuousOn
  have hBound:∀ᵐ z:ℂ,z∈(univ:Set ℂ) → ratio H z≤(β.K-1)/(β.K+1):=
    (local_qc_ae_ratio hH β.one_le_K le_rfl).mono fun z hz _=>hz.2.2
  let Q(z:ℂ):Prop:=DifferentiableAt ℝ G z∧dz G z≠0∧ratio G z≤(β.K-1)/(β.K+1)
  have hLoc(z:ℂ)(hz:z∈N):
      ∃U:Set ℂ,IsOpen U∧z∈U∧U⊆N∧
        (∃g:ℂ → ℂ,∃γ:NoWanderingDomains.BeltramiCoeff,
          NoWanderingDomains.IsQCAnalytic g γ∧g=ᶠ[𝓝 z]G)∧
        (∀ᵐ w:ℂ,w∈U → Q w):=by
    let V:=ball (G z) 1
    have hVo:IsOpen V:=isOpen_ball
    have hN':IsOpen (N∩G⁻¹'V):=hGc.isOpen_inter_preimage hNo hVo
    have hzN:z∈N∩G⁻¹'V:=⟨hz,mem_ball_self one_pos⟩
    obtain ⟨r,hr,hR⟩:=Metric.isOpen_iff.mp hN' z hzN
    let U:=ball z r
    have hUN:U⊆N:=hR.trans inter_subset_left
    have hU:=TauCeti.isJordanDomain_ball z hr
    have hV:=TauCeti.isJordanDomain_ball (G z) (one_pos:0<(1:ℝ))
    obtain ⟨hGerm,hRatio⟩:=actual_holomorphic_QC_sandwich_germs hU hV
      (hA.mono hUN) (hAi.mono hUN) (differentiableOn_id: DifferentiableOn ℂ id V)
      (injective_id.injOn) hH (mapsTo_univ _ _) (fun w hw=>(hR hw).2)
      (show EqOn G (id∘H∘cross d hd a b) U from fun _ _=>rfl) β.one_le_K hBound
    exact ⟨U,isOpen_ball,mem_ball_self hr,hUN,hGerm z (mem_ball_self hr),hRatio⟩
  refine ⟨fun z hz=>?_,?_⟩
  · obtain ⟨U,_,_,_,hG,_⟩:=hLoc z hz
    exact hG
  · change ∀ᵐ z:ℂ,z∈N → Q z
    rw [ae_iff]
    let Bad:={z:ℂ|¬(z∈N → Q z)}
    apply measure_null_of_locally_null Bad
    intro z hz
    have hzN:z∈N:=by by_contra h;exact hz (fun h'=>False.elim (h h'))
    obtain ⟨U,hU,hzU,_,_,hAE⟩:=hLoc z hzN
    refine ⟨Bad∩U,inter_mem_nhdsWithin Bad (hU.mem_nhds hzU),?_⟩
    refine measure_mono_null ?_ (ae_iff.mp hAE)
    intro w hw h
    exact hw.1 (fun _=>h hw.2)

/-- Actual exterior mating by a genuine, uniformly bounded Beltrami
solution, with the coefficient identically zero on the new connected
unicritical filled set. The compactum can be nonlocally connected. -/
theorem actual_exterior_mating {d:ℕ}(hd:2≤d){a a':ℂ}
    (ha:a∈multibrotSet d)(ha':a'∈multibrotSet d)
    {H:ℂ≃ₜℂ}{β:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H β):
    ∃D:ℂ≃ₜℂ,∃γ:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic D γ∧γ.K≤β.K∧
      (∀z∈filledJuliaSet d a',γ.μ z=0)∧
      DifferentiableOn ℂ (D∘cross d hd a a'∘H) (H⁻¹'(filledJuliaSet d a)ᶜ):=by
  let N:=(filledJuliaSet d a')ᶜ
  let G:ℂ → ℂ:=H.symm∘cross d hd a' a
  obtain ⟨βI,hI,hIK⟩:=actual_qc_inversion_K hH
  have hE:hH.1.1.homeomorph (⇑H)=H:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  rw [hE] at hI
  obtain ⟨hGerm,hRatio⟩:=actual_cross_local_QC hd ha' ha hI
  have hNo:IsOpen N:=(isClosed_filledJuliaSet hd a').isOpen_compl
  let μ:ℂ → ℂ:=N.indicator (beltrami G)
  let k:ℝ:=(βI.K-1)/(βI.K+1)
  have hk₀:0≤k:=div_nonneg (sub_nonneg.mpr βI.one_le_K) (by linarith [βI.one_le_K])
  have hk₁:k<1:=(div_lt_one (by linarith [βI.one_le_K])).2 (by linarith)
  have hμ:Measurable μ:=(measurable_beltrami G).indicator hNo.measurableSet
  have hμB:∀ᵐ z:ℂ,‖μ z‖≤k:=by
    filter_upwards [hRatio] with z hz
    by_cases h:z∈N
    · rw [show μ z=beltrami G z from indicator_of_mem h _]
      exact (hz h).2.2
    · rw [show μ z=0 from indicator_of_notMem h _ ,norm_zero]
      exact hk₀
  obtain ⟨γ,hγ⟩:=GeneralMultibrot.RigidityMRMT.exists_beltramiCoeff hμ hk₁ hμB
  have hγK:γ.K≤βI.K:=K_le_of_normInf βI.one_le_K (normInf_le_of_ae hk₀ (hγ.symm ▸ hμB))
  obtain ⟨e,he⟩:=NoWanderingDomains.mrmt_exists γ
  let D:=he.1.1.homeomorph e
  have hDe:(⇑D:ℂ → ℂ)=e:=funext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  have hD:NoWanderingDomains.IsQCAnalytic D γ:=hDe.symm ▸ he
  have hQ:DifferentiableOn ℂ (G∘D.symm) (D '' N):=by
    rintro w ⟨z,hz,rfl⟩
    obtain ⟨g,δ,hg,hEq⟩:=hGerm z hz
    obtain ⟨O,hEqO,hOo,hzO⟩:=_root_.mem_nhds_iff.mp hEq
    let U:=O∩N
    have hU:IsOpen U:=hOo.inter hNo
    have hzU:z∈U:=⟨hzO,hz⟩
    have hSame:∀ᵐ v:ℂ,v∈U → δ.μ v=γ.μ v:=by
      filter_upwards [hg.2.2,local_qc_ae_ratio hg δ.one_le_K le_rfl] with v hv hv' hV
      have hVeq:g=ᶠ[𝓝 v]G:=Filter.eventually_of_mem (hOo.mem_nhds hV.1) hEqO
      have hFD:=hVeq.fderiv_eq (𝕜:=ℝ)
      have hdz:dz g v=dz G v:=by unfold dz;rw [hFD]
      have hdb:dzbar g v=dzbar G v:=by unfold dzbar;rw [hFD]
      rw [hγ,show μ v=beltrami G v from indicator_of_mem hV.2 _]
      unfold beltrami
      have heq:dzbar g v=δ.μ v*dz g v:=hv
      rw [←hdz,←hdb,heq,mul_div_cancel_right₀ _ hv'.2.1]
    have hHol:=actual_local_QC_quotient_holomorphic hg hD hU hSame
    have hAt:=hHol.differentiableAt ((D.isOpenMap _ hU).mem_nhds (mem_image_of_mem D hzU))
    have hEq':g∘D.symm=ᶠ[𝓝 (D z)]G∘D.symm:=
      hEq.comp_tendsto (by simpa using D.symm.continuous.continuousAt.tendsto (x:=D z))
    exact (hAt.congr_of_eventuallyEq hEq'.symm).differentiableWithinAt
  have hCross:=actual_exterior_conjugacy d hd ha' ha
  have hQi:InjOn (G∘D.symm) (D '' N):=by
    rintro w₁ ⟨z,hz,rfl⟩ w₂ ⟨v,hv,rfl⟩ h
    simp only [Function.comp_apply,D.symm_apply_apply,G] at h
    exact congrArg D (hCross.1 hz hv (H.symm.injective h))
  let I:ℂ → ℂ:=D∘cross d hd a a'∘H
  let V:=H⁻¹'(filledJuliaSet d a)ᶜ
  have hVo:IsOpen V:=(isClosed_filledJuliaSet hd a).isOpen_compl.preimage H.continuous
  have hMap:MapsTo I V (D '' N):=fun z hz=>mem_image_of_mem D (cross_green_inverse hd ha ha' (H z) hz).1
  have hInv:∀z∈V,(G∘D.symm) (I z)=z:=by
    intro z hz
    dsimp [G,I]
    rw [D.symm_apply_apply,(cross_green_inverse hd ha ha' (H z) hz).2.2,H.symm_apply_apply]
  have hIc:ContinuousOn I V:=D.continuous.comp_continuousOn
    ((actual_exterior_conjugacy d hd ha ha').2.1.continuousOn.comp H.continuous.continuousOn (fun _ hz=>hz))
  have hIh:DifferentiableOn ℂ I V:=by
    intro z hz
    have hOpen:IsOpen (D '' N):=D.isOpenMap _ hNo
    have hDz:deriv (G∘D.symm) (I z)≠0:=ProperExterior.deriv_ne_zero_of_injOn hOpen hQ hQi (hMap hz)
    have hAn:AnalyticAt ℂ (G∘D.symm) (I z):=hQ.analyticAt (hOpen.mem_nhds (hMap hz))
    let F:=hAn.hasStrictDerivAt
    let L:=F.localInverse (G∘D.symm) _ _ hDz
    have hLd:DifferentiableAt ℂ L z:=by rw [←hInv z hz];exact (F.to_localInverse hDz).hasDerivAt.differentiableAt
    have hNear:∀ᶠ u in 𝓝 z,L ((G∘D.symm) (I u))=I u:=
      (hIc.continuousAt (hVo.mem_nhds hz)).tendsto.eventually (F.eventually_left_inverse hDz)
    have hEq:L=ᶠ[𝓝 z]I:=by
      filter_upwards [hNear,hVo.mem_nhds hz] with u hu huV
      rwa [hInv u huV] at hu
    exact (hLd.congr_of_eventuallyEq hEq.symm).differentiableWithinAt
  exact ⟨D,γ,hD,hγK.trans hIK,fun z hz=>by rw [hγ];exact indicator_of_notMem (show z∉N from fun h=>h hz) _,hIh⟩

end GeneralMultibrot.ActualPrimitiveExteriorMating
