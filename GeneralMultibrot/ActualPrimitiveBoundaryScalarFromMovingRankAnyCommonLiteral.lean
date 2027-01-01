/- Fixed boundary-label scalar reduction with actual materiality.
The actual moving Γ family and same-multiplier aligned charts
produce the rank-at-most-one limit on the original large operating Tan. This does not
claim the global weak-chart label eligibility/census theorem.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryScalarFromLargeRankAnyCommonLiteral
public import GeneralMultibrot.ActualPrimitiveBoundaryRankFullDataSubseq
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory Metric
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveNestedProjectorRankLimit
open GeneralMultibrot.ActualPrimitiveBoundaryScalarFromLargeRankAnyCommonLiteral
open GeneralMultibrot.ActualPrimitiveBoundaryRankFullDataSubseq
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualPrimitiveBoundaryNearbyDistinctModels
open GeneralMultibrot.RigidityGlobalTransfer (conjugateIter)
namespace GeneralMultibrot.ActualPrimitiveBoundaryScalarFromMovingRankAnyCommonLiteral
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_boundary_scalar_from_moving_rank_any_common_literal
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈frontier (multibrotSet d))
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hHy:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {O X:Set ℂ}(hO:IsOpen O)(hX:IsOpen X)(hXb:Bornology.IsBounded X)(hX0:(0:ℂ)∈X)
    {ξ:ℝ}(hξ:0<ξ)(hCap:cap d y H ξ⊆O)(hRoom:closure X⊆cap d y H ξ)
    (hHol:DifferentiableOn ℂ (conjugateIter d y H) O)
    (q₀:Tan d X)(hBase:EqOn (fn q₀) (conjugateIter d y H) (closure X))
    {e h b c:Fin 3→ℝ}{a' a:ℝ}{χ:Fin 3→ℂ→ℝ}
    (he:∀i,0<e i)(hc:0<c 0)
    (ha':0<a')(haa:a'<a)(hah:a<h 1)
    (hhb:h 1<b 1)(hbc:b 1<c 1)(hcE:c 1<e 0)(had:a<c 1/(d:ℝ))
    (hce:c 1/(d:ℝ)<e 1)(heh:e 1<h 1)
    (hPlateau:∀z,matedGreen d y H z∈Icc a (b 1)→χ 1 z=1)
    (hHigh:∀z,c 1≤matedGreen d y H z→χ 1 z=0)
    (hac₂:a<c 2/(d:ℝ))(hbc₂:b 2<c 2)(hce₂:c 2/(d:ℝ)<e 2)(heb₂:e 2<b 2)
    (hLow₂:∀z,matedGreen d y H z≤a'→χ 2 z=0)
    (hPlateau₂:∀z,matedGreen d y H z∈Icc a (b 2)→χ 2 z=1)
    (hah₂:a<h 2)
    (hHigh₂:∀z,c 2≤matedGreen d y H z→χ 2 z=0)
    (A:Projection d y H X q₀ a' a (h 0) (b 0) (c 0) (e 0) (χ 0))
    (B:Projection d y H (cap d y H (e 0)) (tanRestrict A.sub q₀)
      a' a (h 1) (b 1) (c 1) (e 1) (χ 1))
    (C:Projection d y H (cap d y H (e 1)) (tanRestrict B.sub (tanRestrict A.sub q₀))
      a' a (h 2) (b 2) (c 2) (e 2) (χ 2))
    (hComp₀:∀ᶠ q in 𝓝 q₀,B.proj (tanRestrict A.sub q)=tanRestrict B.sub (A.proj q))
    (hRet₀:∀ᶠ q in 𝓝 q₀,B.proj (A.proj q)=tanRestrict B.sub (A.proj q))
    (hComp₁:∀ᶠ q in 𝓝 (tanRestrict A.sub q₀),
      C.proj (tanRestrict B.sub q)=tanRestrict C.sub (B.proj q))
    (hRet₁:∀ᶠ q in 𝓝 (tanRestrict A.sub q₀),
      C.proj (B.proj q)=tanRestrict C.sub (B.proj q))
    (Γ:Projection d y H X q₀ a' a (h 2) (b 2) (c 2) (e 2) (χ 2))
    {ℓ:ℝ}(hℓ:c 2/(d:ℝ)<ℓ)(hℓE:ℓ<e 2)
    {labels:ℕ→ℂ}(hLabels:∀j,labels j∈multibrotSet d)(hLim:Tendsto labels atTop (𝓝 y))
    {pbase:ℕ→Tan d X}(hPbase:Tendsto pbase atTop (𝓝 q₀))
    {R:ℕ→ℂ≃ₜℂ}{G:ℂ≃ₜℂ}
    (hRJ:∀z,Joint (fun j=>⇑(R j)) G z)
    (hRI:∀z,Joint (fun j=>⇑((R j).symm)) G.symm z)
    (hG0:G 0=0)(hExt:∀z∉filledJuliaSet d y,G z=H z)
    {Dmov:(ℕ×Tan d X)→ℂ≃ₜℂ}{u:(ℕ×Tan d X)→ℂ}
    (hDsmall:∀ε>0,∀ᶠ i in atTop×ˢ𝓝 q₀,∀z,dist (Dmov i z) z<ε)
    (hU:Tendsto u (atTop×ˢ𝓝 q₀) (𝓝 1))
    {r Bound:ℝ}(hr:0<r)(hBound:0≤Bound)(hrP:ball q₀ r⊆ball q₀ Γ.ε)
    (g:ℕ→Tan d X→Tan d (cap d y H (e 2)))
    (hGD:∀j,DifferentiableOn ℂ (g j) (ball q₀ r))
    (hGB:∀j,∀q∈ball q₀ r,‖g j q‖≤Bound)
    (hGP:∀q∈ball q₀ r,Tendsto (fun j=>g j q) atTop (𝓝 (Γ.proj q)))
    (hCharts:∀j q,q∈ball q₀ r→∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,∃L:ℂ→ℂ,
      IsQCAnalytic J β∧J 0=0∧
      (∀z,J z=u (j,q)*(Dmov (j,q) (R j z)-Dmov (j,q) (R j 0)))∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ J z)∧
      EqOn (fn (g j q)) (conjugateIter d (labels j) J) (closure (cap d y H (e 2)))∧
      (∀z,c 2/(d:ℝ)<greenPotential d (labels j) z→L (J z)=Γ.Φ q
        (H (cross d hd (labels j) y z)))∧
      DifferentiableOn ℂ L (J '' {z|c 2/(d:ℝ)<greenPotential d (labels j) z}))
    (μ:ℕ→Tan d X→ℂ)
    (hμ:∀ᶠ j in atTop,AnalyticAt ℂ (μ j) (pbase j)∧
      ∃v:Tan d X,fderiv ℂ (μ j) (pbase j) v≠0)
    (hAlign:∀ᶠ j in atTop,∀q:ℕ→Tan d X,Tendsto q atTop (𝓝 (pbase j))→
      (∀n,q n∈ball q₀ r∧μ j (q n)=μ j (pbase j))→
      ∃s:ℕ→ℕ,StrictMono s∧∃l:Ultrafilter ℕ,l≤(atTop:Filter ℕ)∧
        ∃J:ℕ→ℂ≃ₜℂ,∃β:ℕ→BeltramiCoeff,
          (∀ᶠ n in l,IsQCAnalytic (J n) (β n)∧J n 0=0∧
            (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ (J n) z)∧
            ∀z,J n z∈cap d y H (e 2)→fn (q (s n)) (J n z)=J n (criticalIter d (labels j) z))∧
          (∀z:ℂ,Tendsto (fun v:ℕ × ℂ=>J v.1 v.2) ((l:Filter ℕ)×ˢ𝓝 z) (𝓝 (R j z)))∧
          (∀z:ℂ,Tendsto (fun v:ℕ × ℂ=>(J v.1).symm v.2) ((l:Filter ℕ)×ˢ𝓝 z) (𝓝 ((R j).symm z)))):
    let p₁:=tanRestrict A.sub q₀
    ∃Ψ:Tan d (cap d y H (e 0))→ℂ,
      AnalyticAt ℂ Ψ p₁∧Ψ p₁=0∧fderiv ℂ Ψ p₁≠0∧(fderiv ℂ Ψ p₁).comp (tanRestrict A.sub)≠0∧
      (∃α:Tan d (cap d y H (e 1))→L[ℂ]ℂ,(∀q,Ψ q=α (tanRestrict B.sub q-B.proj q))∧fderiv ℂ Ψ (tanRestrict A.sub q₀)=α.comp (tanRestrict B.sub))∧
      (∀{Z:Set ℂ},Bornology.IsBounded Z→∀hWZ:cap d y H (e 0)⊆Z,
        (fderiv ℂ Ψ p₁).comp (tanRestrict hWZ)≠0)∧
      ∀ᶠ p in 𝓝 p₁,Ψ p=0↔B.proj p=tanRestrict B.sub p:=by
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).closure_eq ▸ hy.1
  have hRD:=actual_boundary_rank_full_data_subseq hd hyM hH hH0 hX hX0 (hBase.mono subset_closure)
    ha' haa hah₂ hbc₂ hac₂ hℓ hℓE (hℓE.trans heb₂) hLow₂ hPlateau₂ hHigh₂ Γ
    hLabels hLim hPbase hRJ hRI hG0 hExt hDsmall hU hr hBound hrP g hGD hGB hGP hCharts μ hμ hAlign
  have hRank:∃m:Tan d X→L[ℂ]ℂ,∃w:Tan d (cap d y H (e 2)),
      fderiv ℂ (fun p=>tanRestrict Γ.sub p-Γ.proj p) q₀=m.smulRight w:=by
    rcases hRD with hZ|⟨m,v,w,_,_,h⟩
    · exact ⟨0,0,by rw[hZ];simp⟩
    · exact ⟨m,w,h⟩
  exact actual_boundary_scalar_from_large_rank_any_common_literal hd hy hH hH0 hHy hO hX hXb hX0
    hξ hCap hRoom hHol q₀ hBase he hc
    ha' haa hah hhb hbc hcE had hce heh hPlateau hHigh hac₂ hbc₂ hce₂ heb₂ hLow₂ hHigh₂
    A B C hComp₀ hRet₀ hComp₁ hRet₁ Γ hRank
end GeneralMultibrot.ActualPrimitiveBoundaryScalarFromMovingRankAnyCommonLiteral
