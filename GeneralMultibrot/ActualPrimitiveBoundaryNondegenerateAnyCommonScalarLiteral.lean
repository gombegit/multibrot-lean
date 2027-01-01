/- Actual boundary-label analytic scalar on a literal constructed
nested physical cap. The noncenter references, common proper-frame
bounds, multiplier sampling, alignment cap, four projectors and
moving Γ rank are all selected in the needed order. In particular
the smaller scalar-chord argument uses only the extended-direction
closed image, not Density of the arbitrary smaller Tan.
SOURCE ONLY, not yet kernel verified. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryNoncenterDistinct
public import GeneralMultibrot.ActualPrimitiveBoundaryProjectionReferenceUniformTan
public import GeneralMultibrot.ActualPrimitiveMovingReferenceRankSetup
public import GeneralMultibrot.ActualPrimitiveConstructedTripleLargeRankProjection
public import GeneralMultibrot.ActualPrimitiveBoundaryProjectionMovingFamilyFromReference
public import GeneralMultibrot.ActualPrimitiveBoundaryScalarFromMovingRankAnyCommonLiteral
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveBoundaryNoncenterDistinct GeneralMultibrot.ActualPrimitiveBoundaryProjectionReferenceUniformTan
open GeneralMultibrot.ActualPrimitiveMovingReferenceRankSetup GeneralMultibrot.ActualPrimitiveConstructedTripleLargeRankProjection
open GeneralMultibrot.ActualPrimitiveBoundaryProjectionMovingFamilyFromReference GeneralMultibrot.ActualPrimitiveBoundaryScalarFromMovingRankAnyCommonLiteral
namespace GeneralMultibrot.ActualPrimitiveBoundaryNondegenerateAnyCommonScalarLiteral
set_option autoImplicit false
set_option maxHeartbeats 10000000

theorem actual_boundary_nondegenerate_any_common_scalar_literal
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈frontier (multibrotSet d))
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hHybrid:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {X:Set ℂ}(hX:IsOpen X)(hXb:Bornology.IsBounded X)(hX0:(0:ℂ)∈X)
    {ξ ξext:ℝ}(hξ:0<ξ)(hξext:ξ<ξext)(hCap:cap d y H ξ⊆X)
    (hRoomX:closure X⊆cap d y H ξext)
    (hHolExt:DifferentiableOn ℂ (conjugateIter d y H) (cap d y H ξext))
    (q₀:Tan d X)(hBase:EqOn (fn q₀) (conjugateIter d y H) (closure X))
    (hJet:iteratedDeriv d (conjugateIter d y H) (H 0)=(d.factorial:ℂ)):
    ∃e h b c:Fin 3→ℝ,∃a' a:ℝ,∃χ:Fin 3→ℂ→ℝ,
      (∀i,0<e i)∧e 2<e 1∧e 1<e 0∧e 0<ξ∧
      0<a'∧a'<a∧
      (∀i,a<h i∧e i<h i∧h i<b i∧b i<c i∧a<c i/(d:ℝ)∧c i/(d:ℝ)<e i)∧
      c 0<ξ∧c 1<e 0∧c 2<e 1∧
      (∀i,ContDiff ℝ 1 (χ i)∧(∀z,χ i z∈Icc (0:ℝ) 1)∧
        (∀z,matedGreen d y H z≤a'→χ i z=0)∧
        (∀z,matedGreen d y H z∈Icc a (b i)→χ i z=1)∧
        (∀z,c i≤matedGreen d y H z→χ i z=0))∧
      ∃A:Projection d y H X q₀ a' a (h 0) (b 0) (c 0) (e 0) (χ 0),
      ∃B:Projection d y H (cap d y H (e 0)) (tanRestrict A.sub q₀)
        a' a (h 1) (b 1) (c 1) (e 1) (χ 1),
      ∃C:Projection d y H (cap d y H (e 1)) (tanRestrict B.sub (tanRestrict A.sub q₀))
        a' a (h 2) (b 2) (c 2) (e 2) (χ 2),
      ∃Γ:Projection d y H X q₀ a' a (h 2) (b 2) (c 2) (e 2) (χ 2),
      let ρ₀:=tanRestrict (d:=d) A.sub
      let ρ₁:=tanRestrict (d:=d) B.sub
      let ρ₂:=tanRestrict (d:=d) C.sub
      (∀ᶠ q in 𝓝 q₀,B.proj (ρ₀ q)=ρ₁ (A.proj q))∧
      (∀ᶠ q in 𝓝 q₀,B.proj (A.proj q)=ρ₁ (A.proj q))∧
      (∀ᶠ q in 𝓝 (ρ₀ q₀),C.proj (ρ₁ q)=ρ₂ (B.proj q))∧
      (∀ᶠ q in 𝓝 (ρ₀ q₀),C.proj (B.proj q)=ρ₂ (B.proj q))∧
      ∃Ψ:Tan d (cap d y H (e 0))→ℂ,
        AnalyticAt ℂ Ψ (ρ₀ q₀)∧Ψ (ρ₀ q₀)=0∧fderiv ℂ Ψ (ρ₀ q₀)≠0∧(fderiv ℂ Ψ (ρ₀ q₀)).comp ρ₀≠0∧
        (∃α:Tan d (cap d y H (e 1))→L[ℂ]ℂ,(∀q,Ψ q=α (ρ₁ q-B.proj q))∧fderiv ℂ Ψ (ρ₀ q₀)=α.comp ρ₁)∧
        (∀{Z:Set ℂ},Bornology.IsBounded Z→∀hWZ:cap d y H (e 0)⊆Z,
          (fderiv ℂ Ψ (ρ₀ q₀)).comp (tanRestrict hWZ)≠0)∧
        ∀ᶠ q in 𝓝 (ρ₀ q₀),Ψ q=0↔B.proj q=ρ₁ q:=by
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset hy
  have hBaseX:=hBase.mono (subset_closure : X⊆closure X)
  obtain ⟨hy0,labels,p,w,hLabels,hLabelsNe,hLabels0,hLabelsLim,hPer,hAtt,hMul0⟩:=
    actual_boundary_noncenter_distinct hd hy
  let cmax:=ξ/2
  have hcmax:0<cmax:=half_pos hξ
  have hcmaxξ:cmax<ξ:=half_lt_self hξ
  obtain ⟨φ,hφ,R,βR,G,Bound,Δ,q,hBound,hΔ,hRGeo,hq,hRJ,hRI,hG0,hGreen,hGExt,hGret,hData⟩:=
    actual_boundary_projection_reference_uniform_tan hd hy hH hH0 hHybrid hX hXb hX0 hBaseX
      hcmax hcmaxξ hξext hCap hRoomX hHolExt hLabels hLabelsNe hLabelsLim
  obtain ⟨N,μ,s,hs,hμ,hAlign⟩:=actual_moving_reference_rank_setup hd hyM hy0
    (fun j=>hLabels (φ j)) (fun j=>hLabels0 (φ j)) (hLabelsLim.comp hφ.tendsto_atTop)
    (fun j=>hPer (φ j)) (fun j=>hAtt (φ j)) (fun j=>hMul0 (φ j)) hH0 hΔ hRGeo
    (fun j=>(hData j).1) (fun j=>(hData j).2.1) (fun j=>(hData j).2.2.1)
    hRJ hRI hGreen hX hX0 hXb hξ hCap q hq hBaseX
    (fun j=>(hData j).2.2.2.2.1.mono subset_closure)
  let ν(j:ℕ):ℕ:=j+N
  have hν:StrictMono ν:=fun j k hjk=>by dsimp[ν];omega
  let ξsmall:=min cmax s
  have hξsmall:0<ξsmall:=lt_min hcmax hs
  have hsmallξ:ξsmall<ξ:=(min_le_left _ _).trans_lt hcmaxξ
  have hSmallCap:cap d y H ξsmall⊆X:=fun z hz=>hCap (hz.trans hsmallξ)
  obtain ⟨e,h,b,c,a',a,χ,he,he21,he10,he0,ha',haa,hOrd,hc0,hc1,hc2,hχ,A,B,C,Γ,
    hComp₀,hRet₀,hComp₁,hRet₁⟩:=
    actual_constructed_triple_large_rank_projection hd hyM hH hH0 hHybrid hX hX0 q₀ hBaseX hJet
      hξsmall hSmallCap
  have hc2max:c 2<cmax:=
    hc2.trans (he10.trans (he0.trans_le (min_le_left _ _)))
  have he2s:e 2<s:=he21.trans (he10.trans (he0.trans_le (min_le_right _ _)))
  have hχ₂:=hχ 2
  have hO₂:=hOrd 2
  have hjR:∀z,Joint (fun j=>⇑(R (ν j))) G z:=fun z=>(hRJ z).at (hν.tendsto_atTop.comp tendsto_fst) tendsto_snd
  have hjI:∀z,Joint (fun j=>⇑((R (ν j)).symm)) G.symm z:=fun z=>(hRI z).at (hν.tendsto_atTop.comp tendsto_fst) tendsto_snd
  have hjData:∀j,IsQCAnalytic (R (ν j)) (βR (ν j))∧R (ν j) 0=0∧
        (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels (φ (ν j)))→DifferentiableAt ℂ (R (ν j)) z)∧
        DifferentiableOn ℂ (conjugateIter d (labels (φ (ν j))) (R (ν j)))
          {z|matedGreen d (labels (φ (ν j))) (R (ν j)) z<ξext}∧
        EqOn (fn (q (ν j))) (conjugateIter d (labels (φ (ν j))) (R (ν j))) (closure X)∧
        DifferentiableOn ℂ (R (ν j)∘GeneralMultibrot.ActualPrimitiveExteriorMating.cross d hd y (labels (φ (ν j)))∘H.symm)
          (H.symm⁻¹'(filledJuliaSet d y)ᶜ)∧
        InjOn (R (ν j)∘GeneralMultibrot.ActualPrimitiveExteriorMating.cross d hd y (labels (φ (ν j)))∘H.symm)
          (H.symm⁻¹'(filledJuliaSet d y)ᶜ)∧
        ∀z,matedGreen d (labels (φ (ν j))) (R (ν j)) z≤c 2→‖z‖≤Bound:=by
    intro j
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩:=hData (ν j)
    exact ⟨h1,h2,h3,h4,h5,h6,h7,fun z hz=>h8 z (hz.trans hc2max.le)⟩
  obtain ⟨η,hη,Dmov,u,hpb,hFR,hFI,hG0',hExt',hAgain,hDsmall,hU,r,hr,Bd,hBd,hrΓ,g,hGD,hGB,hGP,hChart⟩:=
    actual_boundary_projection_common_moving_family_from_reference hd hy hH hH0 hHybrid
      hX hX0 hXb hBaseX hJet ha' haa hO₂.1 hO₂.2.2.1 hO₂.2.2.2.1
      (hc2max.trans hcmaxξ) hO₂.2.2.2.2.1 hO₂.2.2.2.2.2 hO₂.2.1 hCap
      hξext hRoomX hHolExt hχ₂.1 hχ₂.2.1 hχ₂.2.2.1 hχ₂.2.2.2.1 hχ₂.2.2.2.2 Γ
      hLabels hLabelsNe hLabelsLim (φ∘ν) (hφ.comp hν) (R∘ν) (βR∘ν) G Bound (q∘ν)
      hBound (hq.comp hν.tendsto_atTop) hjR hjI hG0 hGreen hGExt hGret hjData
  let lab:=labels∘φ∘ν∘η
  let qb:=q∘ν∘η
  let RR:=R∘ν∘η
  have hLabLim:Tendsto lab atTop (𝓝 y):=hLabelsLim.comp ((hφ.comp hν).comp hη).tendsto_atTop
  have hAlign':∀ᶠ j in atTop,∀q':ℕ→Tan d X,Tendsto q' atTop (𝓝 (qb j))→
      (∀n,q' n∈ball q₀ r∧μ (η j) (q' n)=μ (η j) (qb j))→
      ∃s':ℕ→ℕ,StrictMono s'∧∃l:Ultrafilter ℕ,l≤(atTop:Filter ℕ)∧
        ∃J:ℕ→ℂ≃ₜℂ,∃β:ℕ→BeltramiCoeff,
          (∀ᶠ n in l,IsQCAnalytic (J n) (β n)∧J n 0=0∧
            (∀ᵐ z:ℂ,z∈filledJuliaSet d (lab j)→DifferentiableAt ℂ (J n) z)∧
            ∀z,J n z∈cap d y H (e 2)→fn (q' (s' n)) (J n z)=J n (criticalIter d (lab j) z))∧
          (∀z:ℂ,Tendsto (fun v:ℕ × ℂ=>J v.1 v.2) ((l:Filter ℕ)×ˢ𝓝 z) (𝓝 (RR j z)))∧
          (∀z:ℂ,Tendsto (fun v:ℕ × ℂ=>(J v.1).symm v.2) ((l:Filter ℕ)×ˢ𝓝 z) (𝓝 ((RR j).symm z))):=
    hη.tendsto_atTop.eventually (hAlign (he 2) he2s Γ.sub (r:=r))
  have hCharts':∀j q',q'∈ball q₀ r→∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,∃L:ℂ→ℂ,
      IsQCAnalytic J β∧J 0=0∧
      (∀z,J z=u (j,q')*(Dmov (j,q') (RR j z)-Dmov (j,q') (RR j 0)))∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d (lab j)→DifferentiableAt ℂ J z)∧
      EqOn (fn (g j q')) (conjugateIter d (lab j) J) (closure (cap d y H (e 2)))∧
      (∀z,c 2/(d:ℝ)<greenPotential d (lab j) z→L (J z)=Γ.Φ q'
        (H (GeneralMultibrot.ActualPrimitiveExteriorMating.cross d hd (lab j) y z)))∧
      DifferentiableOn ℂ L (J '' {z|c 2/(d:ℝ)<greenPotential d (lab j) z}):=by
    intro j q' hq'
    obtain ⟨J,β,L,hJ,hJ0,hEq,hAE,hHol,hNrm,hRet,hL,hLhol,hLinj⟩:=hChart j q' hq'
    exact ⟨J,β,L,hJ,hJ0,hEq,hAE,hRet,hL,hLhol⟩
  let ℓ:ℝ:=(c 2/(d:ℝ)+e 2)/2
  have hℓ:c 2/(d:ℝ)<ℓ:=by dsimp[ℓ];linarith[hO₂.2.2.2.2.2]
  have hℓE:ℓ<e 2:=by dsimp[ℓ];linarith[hO₂.2.2.2.2.2]
  have hOext:IsOpen (cap d y H ξext):=(actual_mated_open_cap hd hyM H (hξ.trans hξext)).1
  have hOrd1:=hOrd 1
  have hc0Pos:0<c 0:=(he 0).trans ((hOrd 0).2.1.trans ((hOrd 0).2.2.1.trans (hOrd 0).2.2.2.1))
  obtain ⟨Ψ,hΨ,hΨ0,hΨN,hΨPull,hLiteral,hAny,hΨEq⟩:=actual_boundary_scalar_from_moving_rank_any_common_literal hd hy hH hH0 hHybrid
    hOext hX hXb hX0 (hξ.trans hξext) (fun _ hz=>hz) hRoomX hHolExt q₀ hBase
    he hc0Pos
    ha' haa hOrd1.1 hOrd1.2.2.1 hOrd1.2.2.2.1 hc1 hOrd1.2.2.2.2.1 hOrd1.2.2.2.2.2
    hOrd1.2.1 (hχ 1).2.2.2.1 (hχ 1).2.2.2.2
    hO₂.2.2.2.2.1 hO₂.2.2.2.1 hO₂.2.2.2.2.2 (hO₂.2.1.trans hO₂.2.2.1)
    hχ₂.2.2.1 hχ₂.2.2.2.1 hO₂.1 hχ₂.2.2.2.2
    A B C hComp₀ hRet₀ hComp₁ hRet₁ Γ hℓ hℓE
    (fun j=>hLabels (φ (ν (η j)))) hLabLim hpb hFR hFI hG0' hExt' hDsmall hU hr hBd.le hrΓ
    g hGD hGB hGP hCharts' (μ∘η) (Eventually.of_forall fun j=>hμ (η j)) hAlign'
  exact ⟨e,h,b,c,a',a,χ,he,he21,he10,he0.trans hsmallξ,ha',haa,hOrd,hc0.trans hsmallξ,hc1,hc2,hχ,
    A,B,C,Γ,hComp₀,hRet₀,hComp₁,hRet₁,Ψ,hΨ,hΨ0,hΨN,hΨPull,hLiteral,hAny,hΨEq⟩
end GeneralMultibrot.ActualPrimitiveBoundaryNondegenerateAnyCommonScalarLiteral
