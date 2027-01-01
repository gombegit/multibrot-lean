/- True normalized mates of a fixed off-base projection output on its
literal fixed Banach slice. For every approaching distinct connected
label sequence, retain one subsequence, actual global hybrid mates,
their full Green cap holomorphy, exact conformal high-exterior inverse,
and convergence of their exterior marks and Tan functions.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveProjectionFullCapReturn
public import GeneralMultibrot.ActualPrimitiveBoundaryMateExternalTan
public import GeneralMultibrot.ActualPrimitiveExternalAnnulusConjugacy
public import GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveProjectionFullCapReturn
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveBoundaryMateExternalTan
open GeneralMultibrot.ActualPrimitiveExternalAnnulusConjugacy
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
open GeneralMultibrot.ActualUniformGRPrincipal GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualPrimitiveProjectionBoundaryMates
set_option autoImplicit false
set_option maxHeartbeats 350000

theorem actual_projection_boundary_mates
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈frontier (multibrotSet d)){H:ℂ≃ₜℂ}(hH0:H 0=0)
    {X:Set ℂ}(hX:IsOpen X){q₀:Tan d X}
    (hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    {ξ a' a h b c e:ℝ}(ha':0<a')(haa:a'<a)(hah:a<h)
    (hhb:h<b)(hbc:b<c)(hcξ:c<ξ)(had:a<c/(d:ℝ))
    (hce:c/(d:ℝ)<e)(heh:e<h)(hCap:cap d y H ξ⊆X)
    {χ:ℂ→ℝ}(hPlateau:∀z,matedGreen d y H z∈Icc a b→χ z=1)
    (hHigh:∀z,c≤matedGreen d y H z→χ z=0)
    (P:Projection d y H X q₀ a' a h b c e χ)
    {q:Tan d X}(hq:q∈ball q₀ P.ε)
    {labels:ℕ→ℂ}(hl:∀j,labels j∈multibrotSet d)(hlNe:∀j,labels j≠y)
    (hlLim:Tendsto labels atTop (𝓝 y)):
    let W:=cap d y H e
    ∃φ:ℕ→ℕ,StrictMono φ∧∃f:ℕ→Tan d W,∃R:ℕ→ℂ≃ₜℂ,∃β:ℕ→BeltramiCoeff,
      Tendsto f atTop (𝓝 (P.proj q))∧
      (∀z∉filledJuliaSet d y,Tendsto (fun j=>R j z) atTop (𝓝 (P.J q z)))∧
      (∀j,IsQCAnalytic (R j) (β j)∧R j 0=0∧
        (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels (φ j))→DifferentiableAt ℂ (R j) z)∧
        DifferentiableOn ℂ (conjugateIter d (labels (φ j)) (R j))
          (R j '' {z|greenPotential d (labels (φ j)) z<h})∧
        Nrm d (conjugateIter d (labels (φ j)) (R j))∧
        EqOn (fn (f j)) (conjugateIter d (labels (φ j)) (R j)) (closure W)∧
        DifferentiableOn ℂ (P.J q∘cross d hd (labels (φ j)) y∘(R j).symm)
          (R j '' (filledJuliaSet d (labels (φ j)))ᶜ)):=by
  let W:=cap d y H e
  let J:=P.J q
  let K:=J '' filledJuliaSet d y
  let O:=J '' {z:ℂ|greenPotential d y z<h}
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset hy
  have hh:0<h:=ha'.trans (haa.trans hah)
  have hc0:0<c:=hh.trans (hhb.trans hbc)
  have he:0<e:=(div_pos hc0 (by positivity:(0:ℝ)<d)).trans hce
  have hs:0<(c/(d:ℝ)):=div_pos hc0 (by positivity)
  obtain ⟨hWo,hWs,hWb,hWk,hWcl,hWz⟩:=actual_mated_open_cap hd hyM H he
  have hW0:(0:ℂ)∈W:=hH0 ▸ hWz
  have hK:IsCompact K:=(isCompact_filledJuliaSet hd y).image J.continuous
  have hKW:K⊆W:=by
    apply subset_trans _ (P.inner q hq)
    apply image_mono
    intro z hz
    change greenPotential d y z ≤ (c/(d:ℝ)+e)/2
    rw[greenPotential_zero_of_mem_filled hd hz]
    exact le_of_lt (by positivity)
  have hg:Continuous (greenPotential d y):=by
    have pair:=(show Continuous (fun _ : ℂ => y) from continuous_const).prodMk (show Continuous (@id ℂ) from continuous_id)
    have hg:=(continuous_greenPotential d hd).comp pair
    exact hg
  have hOo:IsOpen O:=J.isOpenMap _ (isOpen_lt hg continuous_const)
  have hJQ:=P.Jqc q hq
  have hJhome:hJQ.1.1.homeomorph (⇑J)=J:=
    Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨γ,hI⟩:=hJQ.inverse_isQCAnalytic
  rw[hJhome] at hI
  obtain ⟨δ,hδ,_⟩:=actual_affine_K_one (a:=1) one_ne_zero 0
  have hId:IsQCAnalytic (Homeomorph.refl ℂ) δ:=by
    change IsQCAnalytic (fun z : ℂ => z) δ
    simpa using hδ
  have hIhy:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ J.symm z:=by
    simpa[K] using actual_globalized_hybrid_comparison_ae hJQ hId (P.hybrid q hq)
      (Eventually.of_forall fun _ _=>differentiableAt_id)
  have hI0:J.symm 0=0:=by apply J.injective;rw [J.apply_symm_apply];exact (P.Jzero q hq).symm
  have hIK:J.symm ''K=filledJuliaSet d y:=by rw[show K=J ''filledJuliaSet d y from rfl,image_image];simp
  have hHol:DifferentiableOn ℂ (conjugateIter d y J) O:=
    actual_projection_full_cap_return hd hyM hX hBase ha' haa hah hhb hbc hcξ had hce heh hCap
      hPlateau hHigh P hq
  have hConj:∀z∈O,J.symm (conjugateIter d y J z)=criticalIter d y (J.symm z):=by
    intro z hz;simp[conjugateIter]
  have hCollar:{w|greenPotential d y w<h}⊆J.symm ''O:=by
    intro z hz;exact ⟨J z,mem_image_of_mem J hz,J.symm_apply_apply z⟩
  have hRoom:closure W⊆O∩J.symm⁻¹'{z|greenPotential d y z<h}:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=P.outer q hq hz
    have hh':(e+h)/2<h:=by linarith
    exact ⟨mem_image_of_mem J (hw.trans hh'),by simpa [J] using hw.trans hh'⟩
  obtain ⟨φ,hφ,f,R,hf,hMark,hExt,hRet,hNrm,hData⟩:=actual_boundary_mate_external_tan_sequence
    hd hy hK hOo hWo hKW subset_rfl hWo hWb hKW hW0 hI hI0 hIK hIhy
    hHol hConj hh hCollar hRoom (P.proj q) (P.ret q hq) hl hlNe hlLim
  choose β hR using hData
  refine ⟨φ,hφ,f,R,β,hf,hMark,?_⟩
  intro j
  obtain ⟨hRqc,hR0,hKj,hRy,hEq⟩:=hR j
  have hPre:J.symm⁻¹'(filledJuliaSet d y)ᶜ=Kᶜ:=by
    ext z;constructor
    · intro hz hk
      obtain ⟨w,hw,rfl⟩:=hk
      exact hz (by simpa using hw)
    · intro hz hk
      exact hz ⟨J.symm z,hk,J.apply_symm_apply z⟩
  have hExt':DifferentiableOn ℂ (R j∘cross d hd y (labels (φ j))∘J.symm)
      (J.symm⁻¹'(filledJuliaSet d y)ᶜ):=by rw[hPre];exact hExt j
  obtain ⟨_,_,_,_,_,_,_,hInverse,_,_⟩:=actual_fixed_mate_inverse hd hyM (hl (φ j)) hI hRqc hExt'
  exact ⟨hRqc,hR0,hRy,hRet j,hNrm j,hEq,hInverse⟩
end GeneralMultibrot.ActualPrimitiveProjectionBoundaryMates
