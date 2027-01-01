/- Fixed boundary-label scalar reduction with actual materiality.
The only remaining analytic hypothesis for this local scalar
statement is the rank-at-most-one limit from actual noncenter
approximants on the ORIGINAL larger operating Tan slice. This does not
claim the global weak-chart label eligibility/census theorem.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveScalarFromExtendedTripleAnyCommonLiteral
public import GeneralMultibrot.ActualPrimitiveSameBandProjectionRestriction
public import GeneralMultibrot.ActualPrimitiveBoundaryNearbyDistinctModels
@[expose] public section
noncomputable section
open Metric Set Filter Topology Function Complex MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveNestedProjectorRankLimit
open GeneralMultibrot.ActualPrimitiveScalarFromExtendedTripleAnyCommonLiteral
open GeneralMultibrot.ActualPrimitiveSameBandProjectionRestriction
open GeneralMultibrot.ActualPrimitiveBoundaryNearbyDistinctModels
open GeneralMultibrot.RigidityGlobalTransfer (conjugateIter)
namespace GeneralMultibrot.ActualPrimitiveBoundaryScalarFromLargeRankAnyCommonLiteral
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_boundary_scalar_from_large_rank_any_common_literal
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
    (D:Projection d y H X q₀ a' a (h 2) (b 2) (c 2) (e 2) (χ 2))
    (hRank:∃α:Tan d X→L[ℂ]ℂ,∃w:Tan d (cap d y H (e 2)),
      fderiv ℂ (fun p=>tanRestrict D.sub p-D.proj p) q₀=α.smulRight w):
    let p₁:=tanRestrict A.sub q₀
    ∃Ψ:Tan d (cap d y H (e 0))→ℂ,
      AnalyticAt ℂ Ψ p₁∧Ψ p₁=0∧fderiv ℂ Ψ p₁≠0∧(fderiv ℂ Ψ p₁).comp (tanRestrict A.sub)≠0∧
      (∃α:Tan d (cap d y H (e 1))→L[ℂ]ℂ,(∀q,Ψ q=α (tanRestrict B.sub q-B.proj q))∧fderiv ℂ Ψ (tanRestrict A.sub q₀)=α.comp (tanRestrict B.sub))∧
      (∀{Z:Set ℂ},Bornology.IsBounded Z→∀hWZ:cap d y H (e 0)⊆Z,
        (fderiv ℂ Ψ p₁).comp (tanRestrict hWZ)≠0)∧
      ∀ᶠ p in 𝓝 p₁,Ψ p=0↔B.proj p=tanRestrict B.sub p:=by
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).closure_eq ▸ hy.1
  obtain ⟨hV,hVs,hVb,hVk,hVcl,hV0⟩:=actual_mated_open_cap hd hyM H (he 0)
  have hKV:H ''filledJuliaSet d y⊆cap d y H (e 0):=by
    have hSmall:filledJuliaSet d y⊆{z|greenPotential d y z≤(c 0/(d:ℝ)+e 0)/2}:=by
      intro z hz
      change greenPotential d y z≤(c 0/(d:ℝ)+e 0)/2
      rw[greenPotential_zero_of_mem_filled hd hz]
      have hP:0<c 0/(d:ℝ):=div_pos hc (by positivity)
      linarith[he 0]
    have hIn:=A.inner q₀ (mem_ball_self A.εpos)
    rw[A.baseJ] at hIn
    exact (image_mono hSmall).trans hIn
  obtain ⟨c',q,J,β,hc',hcNe,hcT,hT,hNearby⟩:=
    actual_boundary_nearby_distinct_models hd hy hH hH0 hHy hO hX hXb hX0 hV
      A.sub hKV hξ hCap hRoom hHol q₀ hBase
  let W₁:=cap d y H (e 1)
  let W₂:=cap d y H (e 2)
  let ρ:=tanRestrict (d:=d) (B.sub.trans A.sub)
  let p₂:=tanRestrict B.sub (tanRestrict A.sub q₀)
  have hq₂:p₂=ρ q₀:=congrFun (congrArg DFunLike.coe (tanRestrict_comp B.sub A.sub)) q₀
  have hSame:=actual_same_band_projection_restriction hd hyM hH hH0 (B.sub.trans A.sub)
    ha' haa hac₂ hbc₂ hce₂ heb₂ hLow₂ hHigh₂ D hq₂ C
  have hD:DifferentiableAt ℂ D.proj q₀:=
    D.projDiff.differentiableAt (ball_mem_nhds q₀ D.εpos)
  have hC:DifferentiableAt ℂ C.proj (ρ q₀):=
    by rw[←hq₂];exact C.projDiff.differentiableAt (ball_mem_nhds p₂ C.εpos)
  have hDer:=actual_same_band_residual_derivative (B.sub.trans A.sub) C.sub D.proj C.proj hD hC hSame
  have hRank':∃α:Tan d X→L[ℂ]ℂ,∃w:Tan d W₂,
      (fderiv ℂ (fun p=>tanRestrict C.sub p-C.proj p) p₂).comp ρ=α.smulRight w:=by
    rw[hq₂,hDer]
    exact hRank
  exact actual_scalar_from_extended_triple_any_common_literal hd hy hH0 hXb (hBase.mono subset_closure) he hc
    ha' haa hah hhb hbc hcE had hce heh hPlateau hHigh A B C
    hComp₀ hRet₀ hComp₁ hRet₁ hT hc' hcNe hcT (Eventually.of_forall hNearby) hRank'
end GeneralMultibrot.ActualPrimitiveBoundaryScalarFromLargeRankAnyCommonLiteral
