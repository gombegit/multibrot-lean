/- Actual nearby distinct boundary-label normalized Tan models on
the SAME fixed outer physical domain, with every true model fill
contained in the prescribed smaller return cap. The input canonical
chart is oriented model→physical, and its inverse hybrid property
is derived by genuine QC inverse null transport. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryMatingBanachInnerDistinct
public import GeneralMultibrot.ActualPrimitiveDistinctBoundaryLabelActual
public import GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
public import GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveBoundaryMatingBanachInnerDistinct
open GeneralMultibrot.ActualPrimitiveDistinctBoundaryLabelActual
open GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
open GeneralMultibrot.ActualUniformGRPrincipal GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualPrimitiveBoundaryNearbyDistinctModels
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem actual_boundary_nearby_distinct_models
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈frontier (multibrotSet d))
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hHy:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {O X V:Set ℂ}(hO:IsOpen O)(hX:IsOpen X)(hXb:Bornology.IsBounded X)
    (hX0:(0:ℂ)∈X)(hV:IsOpen V)(hVX:V⊆X)
    (hKV:H ''filledJuliaSet d y⊆V)
    {ξ:ℝ}(hξ:0<ξ)(hCap:cap d y H ξ⊆O)
    (hRoom:closure X⊆cap d y H ξ)
    (hHol:DifferentiableOn ℂ (conjugateIter d y H) O)
    (q₀:Tan d X)(hBase:EqOn (fn q₀) (conjugateIter d y H) (closure X)):
    ∃c:ℕ→ℂ,∃q:ℕ→Tan d X,∃J:ℕ→ℂ≃ₜℂ,∃β:ℕ→BeltramiCoeff,
      (∀j,c j∈multibrotSet d)∧(∀j,c j≠y)∧Tendsto c atTop (𝓝 y)∧
      Tendsto q atTop (𝓝 q₀)∧
      ∀j,IsQCAnalytic (J j) (β j)∧J j 0=0∧J j ''filledJuliaSet d (c j)⊆V∧
        (∀ᵐ z:ℂ,z∈filledJuliaSet d (c j)→DifferentiableAt ℂ (J j) z)∧
        (∀z,J j z∈V→fn (q j) (J j z)=J j (criticalIter d (c j) z)):=by
  let K:=H ''filledJuliaSet d y
  have hK:IsCompact K:=(isCompact_filledJuliaSet hd y).image H.continuous
  have hHhome:hH.1.1.homeomorph (⇑H)=H:=
    Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨γ,hI⟩:=hH.inverse_isQCAnalytic
  rw[hHhome] at hI
  obtain ⟨δ,hδ,_⟩:=actual_affine_K_one (a:=1) one_ne_zero 0
  have hId:IsQCAnalytic (Homeomorph.refl ℂ) δ:=by simpa using! hδ
  have hIhy:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ H.symm z:=by
    simpa [K] using actual_globalized_hybrid_comparison_ae hH hId hHy
      (Eventually.of_forall fun _ _=>differentiableAt_id)
  have hI0:H.symm 0=0:=by rw[←hH0,H.symm_apply_apply,hH0]
  have hIK:H.symm ''K=filledJuliaSet d y:=by rw[show K=H ''filledJuliaSet d y from rfl,image_image];simp
  have hConj:∀z∈O,H.symm (conjugateIter d y H z)=criticalIter d y (H.symm z):=by
    intro z hz
    simp[conjugateIter]
  have hCollar:{w|greenPotential d y w<ξ}⊆H.symm ''O:=by
    intro z hz
    refine ⟨H z,hCap ?_,H.symm_apply_apply z⟩
    simpa[cap,matedGreen] using hz
  have hXroom:closure X⊆O∩H.symm⁻¹'{z|greenPotential d y z<ξ}:=
    fun z hz=>⟨hCap (hRoom hz),hRoom hz⟩
  obtain ⟨c,hc,hcNe,hcLim⟩:=actual_distinct_boundary_label_actual hd hy
  have hcM:∀j,c j∈multibrotSet d:=fun j=>(isClosed_multibrotSet d).closure_eq ▸ (hc j).1
  obtain ⟨φ,hφ,q,J,hq,hData⟩:=actual_boundary_mating_inner_distinct_tan_sequence hd hy
    hK hO hV hKV hVX hX hXb (hKV.trans hVX) hX0 hI hI0 hIK hIhy
    hHol hConj hξ hCollar hXroom q₀ hBase hcM hcNe hcLim
  choose β hData' using hData
  refine ⟨c∘φ,q,J,β,fun j=>hcM _,fun j=>hcNe _,hcLim.comp hφ.tendsto_atTop,hq,?_⟩
  intro j
  obtain ⟨hQ,hJ0,hKJ,hHyJ,hEq⟩:=hData' j
  refine ⟨hQ,hJ0,hKJ,hHyJ,?_⟩
  intro z hz
  rw[hEq (subset_closure (hVX hz)),conjugateIter,(J j).symm_apply_apply,Function.comp_apply]
end GeneralMultibrot.ActualPrimitiveBoundaryNearbyDistinctModels
