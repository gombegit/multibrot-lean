/- Actual moving-label reference sequence for an existing boundary
projection. The raw global QC limit is retained as raw: only its
literal filled set, actual local return and exterior identification
with the old hybrid H are used. Distinct labels need not have
homeomorphic filled sets. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryMateExternalFrame
public import GeneralMultibrot.ActualPrimitiveProjectionBoundaryMates
public import GeneralMultibrot.ActualPrimitiveUniformMatedGreenSupport
public import GeneralMultibrot.ActualPrimitiveFixedConformalSeedTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveBoundaryMateExternalFrame
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualPrimitiveExternalAnnulusConjugacy
open GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveUniformMatedGreenSupport
open GeneralMultibrot.ActualPrimitiveFixedConformalSeedTransfer
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualUniformGRPrincipal GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualPrimitiveBoundaryProjectionReferenceSequence
set_option autoImplicit false
set_option maxHeartbeats 6500000

theorem actual_same_filled_exterior_green
    {d:ℕ}(hd:2≤d){y:ℂ}{H G:ℂ≃ₜℂ}
    (hFill:G '' filledJuliaSet d y=H '' filledJuliaSet d y)
    (hExt:∀z∉filledJuliaSet d y,G z=H z):
    ∀z,matedGreen d y G z=matedGreen d y H z:=by
  intro z
  by_cases hz:z∈H '' filledJuliaSet d y
  · have hzG:z∈G ''filledJuliaSet d y:=hFill.symm ▸ hz
    obtain ⟨w,hw,he⟩:=hz
    obtain ⟨v,hv,hve⟩:=hzG
    change greenPotential d y (G.symm z)=greenPotential d y (H.symm z)
    rw[←hve,G.symm_apply_apply,greenPotential_zero_of_mem_filled hd hv,hve,←he,H.symm_apply_apply,
      greenPotential_zero_of_mem_filled hd hw]
  · have hw:H.symm z∉filledJuliaSet d y:=fun he=>hz ⟨_,he,H.apply_symm_apply z⟩
    have he:G (H.symm z)=z:=(hExt _ hw).trans (H.apply_symm_apply z)
    change greenPotential d y (G.symm z)=greenPotential d y (H.symm z)
    rw[←he,G.symm_apply_apply,he]

theorem actual_boundary_projection_reference_sequence
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈frontier (multibrotSet d)){H:ℂ≃ₜℂ}{βH:BeltramiCoeff}
    (hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hHybrid:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {X:Set ℂ}{q₀:Tan d X}(hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    {c ξ:ℝ}(hc:0<c)(hcξ:c<ξ)(hCap:cap d y H ξ⊆X)
    {labels:ℕ→ℂ}(hl:∀j,labels j∈multibrotSet d)(hlNe:∀j,labels j≠y)
    (hlLim:Tendsto labels atTop (𝓝 y)):
    ∃φ:ℕ→ℕ,StrictMono φ∧∃R:ℕ→ℂ≃ₜℂ,∃βR:ℕ→BeltramiCoeff,
      ∃G:ℂ≃ₜℂ,∃B:ℝ,0<B∧
      (∀z,Joint (fun j=>⇑(R j)) G z)∧(∀z,Joint (fun j=>⇑((R j).symm)) G.symm z)∧
      G 0=0∧(∀z,matedGreen d y G z=matedGreen d y H z)∧
      (∀z∉filledJuliaSet d y,G z=H z)∧
      EqOn (conjugateIter d y G) (conjugateIter d y H) (cap d y H ξ)∧
      (∀j,IsQCAnalytic (R j) (βR j)∧R j 0=0∧
        (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels (φ j))→DifferentiableAt ℂ (R j) z)∧
        DifferentiableOn ℂ (conjugateIter d (labels (φ j)) (R j))
          {z|matedGreen d (labels (φ j)) (R j) z<ξ}∧
        DifferentiableOn ℂ (R j∘cross d hd y (labels (φ j))∘H.symm)
          (H.symm⁻¹'(filledJuliaSet d y)ᶜ)∧
        InjOn (R j∘cross d hd y (labels (φ j))∘H.symm) (H.symm⁻¹'(filledJuliaSet d y)ᶜ)∧
        ∀z,matedGreen d (labels (φ j)) (R j) z≤c→‖z‖≤B):=by
  let K:=H '' filledJuliaSet d y
  let O:=cap d y H ξ
  let U:=cap d y H ((c+ξ)/2)
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset hy
  have hξ:0<ξ:=hc.trans hcξ
  have hα:0<(c+ξ)/2:=by linarith
  have hAX:(c+ξ)/2<ξ:=by linarith
  obtain ⟨hUo,hUs,hUb,hUk,hUcl,hUz⟩:=actual_mated_open_cap hd hyM H hα
  obtain ⟨hOo,hOs,hOb,hOk,hOcl,hOz⟩:=actual_mated_open_cap hd hyM H hξ
  have hU0:(0:ℂ)∈U:=hH0 ▸ hUz
  have hK:IsCompact K:=(isCompact_filledJuliaSet hd y).image H.continuous
  have hKU:K⊆U:=by rintro _ ⟨w,hw,rfl⟩;simpa[U,cap,matedGreen,greenPotential_zero_of_mem_filled hd hw] using hα
  have hUO:closure U⊆O:=fun z hz=>(hUcl hz).trans_lt hAX
  have hUX:U⊆X:=subset_closure.trans (hUO.trans hCap)
  have hHome:hH.1.1.homeomorph (⇑H)=H:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨γ,hI⟩:=hH.inverse_isQCAnalytic
  rw[hHome] at hI
  obtain ⟨δ,hδ,_⟩:=actual_affine_K_one (a:=1) one_ne_zero 0
  have hId:IsQCAnalytic (Homeomorph.refl ℂ) δ:=by simpa using! hδ
  have hIhy:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ H.symm z:=by
    simpa[K] using actual_globalized_hybrid_comparison_ae hH hId hHybrid
      (Eventually.of_forall fun _ _=>differentiableAt_id)
  have hI0:H.symm 0=0:=by rw[←hH0,H.symm_apply_apply,hH0]
  have hIK:H.symm ''K=filledJuliaSet d y:=by rw[show K=H ''filledJuliaSet d y from rfl,image_image];simp
  have hHol:DifferentiableOn ℂ (conjugateIter d y H) O:=
    ((fn_diff q₀).1.mono hCap).congr (fun z hz=>(hBase (hCap hz)).symm)
  have hConj:∀z∈O,H.symm (conjugateIter d y H z)=criticalIter d y (H.symm z):=by
    intro z hz;simp[conjugateIter]
  have hCollar:{w|greenPotential d y w<ξ}⊆H.symm ''O:=by
    intro z hz
    exact ⟨H z,by simpa[O,cap,matedGreen] using hz,H.symm_apply_apply z⟩
  have hRoom:closure U⊆O∩H.symm⁻¹'{z|greenPotential d y z<ξ}:=fun z hz=>⟨hUO hz,hUO hz⟩
  let p:=tanRestrict hUX q₀
  have hp:EqOn (fn p) (conjugateIter d y H) (closure U):=fun z hz=>
    (fn_tanRestrict_eq hUX q₀ hz).trans (hBase (hCap (hUO hz)))
  obtain ⟨φ,hφ,f,R,G,hRJ,hRI,hG0,hGFill,hGext,hGret,hf,hMarks,hExt,hRHol,hRNorm,hData⟩:=
    actual_boundary_mate_external_frame_sequence hd hy hK hOo hUo hKU subset_rfl
      hUo hUb hKU hU0 hI hI0 hIK hIhy hHol hConj hξ hCollar hRoom p hp hl hlNe hlLim
  choose βR hR using hData
  have hSameGreen:=actual_same_filled_exterior_green hd hGFill hGext
  obtain ⟨B,hB,hBcof⟩:=actual_uniform_mated_green_support hd
    (fun j=>hl (φ j)) hRJ c
  obtain ⟨N,hN⟩:=eventually_atTop.1 hBcof
  let η(j:ℕ):ℕ:=j+N
  have hη:StrictMono η:=fun i j hij=>by dsimp[η];omega
  have hR'j:∀z,Joint (fun j=>⇑(R (η j))) G z:=fun z=>
    (hRJ z).at (hη.tendsto_atTop.comp tendsto_fst) tendsto_snd
  have hR'i:∀z,Joint (fun j=>⇑((R (η j)).symm)) G.symm z:=fun z=>
    (hRI z).at (hη.tendsto_atTop.comp tendsto_fst) tendsto_snd
  have hPre:H.symm⁻¹'(filledJuliaSet d y)ᶜ=Kᶜ:=by
    ext z;constructor
    · intro hz hk
      obtain ⟨w,hw,rfl⟩:=hk
      exact hz (by simpa using hw)
    · intro hz hk
      exact hz ⟨H.symm z,hk,H.apply_symm_apply z⟩
  refine ⟨φ∘η,hφ.comp hη,R∘η,βR∘η,G,B,hB,hR'j,hR'i,hG0,hSameGreen,hGext,
    fun z hz=>hGret ⟨hz,hz⟩,?_⟩
  intro j
  obtain ⟨hRqc,hR0,hKj,hRy,hEq⟩:=hR (η j)
  have hEd:DifferentiableOn ℂ (R (η j)∘cross d hd y (labels (φ (η j)))∘H.symm)
      (H.symm⁻¹'(filledJuliaSet d y)ᶜ):=by rw[hPre];exact hExt (η j)
  obtain ⟨_,_,_,_,_,_,hEI,_,_,_⟩:=actual_fixed_mate_inverse hd hyM (hl (φ (η j))) hI hRqc hEd
  have hV:{z:ℂ|matedGreen d (labels (φ (η j))) (R (η j)) z<ξ}=
      R (η j) '' {z|greenPotential d (labels (φ (η j))) z<ξ}:=by
    ext z;constructor
    · intro hz;exact ⟨(R (η j)).symm z,hz,(R (η j)).apply_symm_apply z⟩
    · rintro ⟨w,hw,rfl⟩;simpa[matedGreen] using hw
  refine ⟨hRqc,hR0,hRy,?_,hEd,hEI,fun z hz=>hN (η j) (by dsimp[η];omega) z hz⟩
  simp only [Function.comp_apply];rw[hV];exact hRHol (η j)
end GeneralMultibrot.ActualPrimitiveBoundaryProjectionReferenceSequence
