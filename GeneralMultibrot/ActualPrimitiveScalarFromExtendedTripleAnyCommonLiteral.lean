/- Final scalar equation from the literal constructed triple of
nested fixed-label projectors. Actual nearby different model labels
give the nontrivial outer residual; rank-at-most-one at last
derivative is needed only on the closed image of restriction from
the large operating Tan; actual middle residuals extend and lie there. No independent materiality or nonzero
rank premise remains. SOURCE ONLY. -/
module
public import GeneralMultibrot.BanachAnalytic
public import GeneralMultibrot.ActualPrimitiveConstructedTriple
public import GeneralMultibrot.ActualPrimitiveOuterResidualMateriality
public import GeneralMultibrot.ActualPrimitiveThreeNestedScalarPullbackFactorLiteral
public import GeneralMultibrot.ActualPrimitiveExtendedRestrictionRank
public import GeneralMultibrot.ActualPrimitiveExtendedDerivativeAnyOperatingSlice
public import GeneralMultibrot.ActualPrimitiveProjectionResidualExtendedDirection
public import GeneralMultibrot.ActualPrimitiveNestedProjectorRankLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveThreeNestedScalarPullbackFactorLiteral
open GeneralMultibrot.ActualPrimitiveExtendedRestrictionRank
open GeneralMultibrot.ActualPrimitiveExtendedDerivativeAnyOperatingSlice
open GeneralMultibrot.ActualPrimitiveProjectionResidualExtendedDirection
open GeneralMultibrot.ActualPrimitiveMatedCapExtendedDirection
open GeneralMultibrot.ActualPrimitiveOuterResidualMateriality
open GeneralMultibrot.ActualPrimitiveNestedProjectorRankLimit
open GeneralMultibrot.RigidityGlobalTransfer (conjugateIter)
namespace GeneralMultibrot.ActualPrimitiveScalarFromExtendedTripleAnyCommonLiteral
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_scalar_from_extended_triple_any_common_literal
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈frontier (multibrotSet d))
    {H:ℂ≃ₜℂ}(hH0:H 0=0)
    {X:Set ℂ}(hX:Bornology.IsBounded X){q₀:Tan d X}
    (hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    {e h b c:Fin 3→ℝ}{a' a:ℝ}{χ:Fin 3→ℂ→ℝ}
    (he:∀i,0<e i)(hc:0<c 0)
    (ha':0<a')(haa:a'<a)(hah:a<h 1)
    (hhb:h 1<b 1)(hbc:b 1<c 1)(hcE:c 1<e 0)(had:a<c 1/(d:ℝ))
    (hce:c 1/(d:ℝ)<e 1)(heh:e 1<h 1)
    (hPlateau:∀z,matedGreen d y H z∈Icc a (b 1)→χ 1 z=1)
    (hHigh:∀z,c 1≤matedGreen d y H z→χ 1 z=0)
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
    {q:ℕ→Tan d X}(hT:Tendsto q atTop (𝓝 q₀))
    {c':ℕ→ℂ}(hc':∀j,c' j∈multibrotSet d)(hcNe:∀j,c' j≠y)
    (hcT:Tendsto c' atTop (𝓝 y))
    {J:ℕ→ℂ≃ₜℂ}{βJ:ℕ→BeltramiCoeff}
    (hNearby:∀ᶠ j in atTop,IsQCAnalytic (J j) (βJ j)∧J j 0=0∧
      J j ''filledJuliaSet d (c' j)⊆cap d y H (e 0)∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d (c' j)→DifferentiableAt ℂ (J j) z)∧
      (∀z,J j z∈cap d y H (e 0)→fn (q j) (J j z)=J j (criticalIter d (c' j) z)))
    (hRank:∃m:Tan d X→L[ℂ]ℂ,∃w:Tan d (cap d y H (e 2)),
      (fderiv ℂ (fun p=>tanRestrict C.sub p-C.proj p)
        (tanRestrict B.sub (tanRestrict A.sub q₀))).comp
          (tanRestrict (B.sub.trans A.sub))=m.smulRight w):
    let p₁:=tanRestrict A.sub q₀
    ∃Ψ:Tan d (cap d y H (e 0))→ℂ,
      AnalyticAt ℂ Ψ p₁∧Ψ p₁=0∧fderiv ℂ Ψ p₁≠0∧(fderiv ℂ Ψ p₁).comp (tanRestrict A.sub)≠0∧
      (∃α:Tan d (cap d y H (e 1))→L[ℂ]ℂ,(∀q,Ψ q=α (tanRestrict B.sub q-B.proj q))∧fderiv ℂ Ψ (tanRestrict A.sub q₀)=α.comp (tanRestrict B.sub))∧
      (∀{Z:Set ℂ},Bornology.IsBounded Z→∀hWZ:cap d y H (e 0)⊆Z,
        (fderiv ℂ Ψ p₁).comp (tanRestrict hWZ)≠0)∧
      ∀ᶠ p in 𝓝 p₁,Ψ p=0↔B.proj p=tanRestrict B.sub p:=by
  dsimp only
  let W₀:=cap d y H (e 0)
  let W₁:=cap d y H (e 1)
  let W₂:=cap d y H (e 2)
  let ρ₀:=tanRestrict (d:=d) A.sub
  let ρ₁:=tanRestrict (d:=d) B.sub
  let ρ₂:=tanRestrict (d:=d) C.sub
  let p₁:=ρ₀ q₀
  let p₂:=ρ₁ p₁
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).closure_eq ▸ hy.1
  obtain ⟨hW₀,hW₀s,hW₀b,hW₀k,hW₀cl,hW₀0⟩:=actual_mated_open_cap hd hyM H (he 0)
  obtain ⟨hW₁,hW₁s,hW₁b,hW₁k,hW₁cl,hW₁0⟩:=actual_mated_open_cap hd hyM H (he 1)
  obtain ⟨hW₂,hW₂s,hW₂b,hW₂k,hW₂cl,hW₂0⟩:=actual_mated_open_cap hd hyM H (he 2)
  letI:CompleteSpace (Tan d W₀):=complete (by omega) hW₀ (hH0 ▸ hW₀0)
  letI:CompleteSpace (Tan d W₁):=complete (by omega) hW₁ (hH0 ▸ hW₁0)
  letI:CompleteSpace (Tan d W₂):=complete (by omega) hW₂ (hH0 ▸ hW₂0)
  have hρ₁:Injective ρ₁:=tanRestrict_injective hW₀ hW₀s.isPathConnected.isConnected.isPreconnected
    hW₁ ⟨0,hH0 ▸ hW₁0⟩ B.sub
  have hρ₂:Injective ρ₂:=tanRestrict_injective hW₁ hW₁s.isPathConnected.isConnected.isPreconnected
    hW₂ ⟨0,hH0 ▸ hW₂0⟩ C.sub
  have hP₀:AnalyticAt ℂ A.proj q₀:=GeneralMultibrot.BanachAnalytic.analytic_of_diff isOpen_ball A.projDiff q₀ (mem_ball_self A.εpos)
  have hP₁:AnalyticAt ℂ B.proj p₁:=GeneralMultibrot.BanachAnalytic.analytic_of_diff isOpen_ball B.projDiff p₁ (mem_ball_self B.εpos)
  have hP₂:AnalyticAt ℂ C.proj p₂:=GeneralMultibrot.BanachAnalytic.analytic_of_diff isOpen_ball C.projDiff p₂ (mem_ball_self C.εpos)
  have hAData:∀ᶠ j in atTop,IsQCAnalytic (A.J (q j)) (A.κ (q j))∧A.J (q j) 0=0∧
      A.J (q j) ''filledJuliaSet d y⊆W₀∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (A.J (q j)) z)∧
      (∀z,A.J (q j) z∈W₀→fn (A.proj (q j)) (A.J (q j) z)=A.J (q j) (criticalIter d y z)):=by
    filter_upwards[hT.eventually_mem (ball_mem_nhds q₀ A.εpos)] with j hj
    have hRoom:filledJuliaSet d y⊆{z|greenPotential d y z≤(c 0/(d:ℝ)+e 0)/2}:=by
      intro z hz
      change greenPotential d y z ≤ (c 0/(d:ℝ)+e 0)/2
      rw[greenPotential_zero_of_mem_filled hd hz]
      have hcPos:0<c 0/(d:ℝ):=div_pos hc (by positivity)
      linarith[he 0]
    refine ⟨A.Jqc _ hj,A.Jzero _ hj,(image_mono hRoom).trans (A.inner _ hj),A.hybrid _ hj,?_⟩
    intro z hz
    rw[A.ret _ hj _ (subset_closure hz),(A.J (q j)).symm_apply_apply]
  have hNon:¬∀ᶠ q in 𝓝 q₀,ρ₀ q-A.proj q=0:=
    actual_outer_residual_materiality hd hy hW₀ hW₀b A.sub hT hc' hcNe hcT hAData hNearby
  let ρ:=tanRestrict (d:=d) (B.sub.trans A.sub)
  let D₂:=fderiv ℂ (fun p=>ρ₂ p-C.proj p) p₂
  have hE₁:e 1<e 0:=heh.trans (hhb.trans (hbc.trans hcE))
  have hBase₁:EqOn (fn p₁) (conjugateIter d y H) W₀:=by
    intro z hz
    rw[show fn p₁ z=fn q₀ z from fn_tanRestrict_eq A.sub q₀ (subset_closure hz),
      hBase (A.sub hz)]
  have hDirections:∀v:Tan d W₀,ρ₁ v∈closure (range ρ):=by
    intro v
    exact actual_mated_cap_restricted_direction hd hyM H hH0 (he 1) hE₁ hX (B.sub.trans A.sub) v
  have hResidual:∀ᶠ q in 𝓝 p₁,ρ₁ q-B.proj q∈closure (range ρ):=by
    filter_upwards[ball_mem_nhds p₁ B.εpos] with q hq
    exact actual_projection_residual_extended_direction hd hyM hH0 (he 0) hBase₁
      ha' haa hah hhb hbc hcE had hce heh hPlateau hHigh B hX (B.sub.trans A.sub) q hq
  have hChord:∀v:Tan d W₀,D₂ (ρ₁ v)≠0→
      ∃ℓ:Tan d W₂→L[ℂ]ℂ,ℓ (D₂ (ρ₁ v))≠0∧
        ∀ᶠ q in 𝓝 p₁,ℓ (D₂ (ρ₁ q-B.proj q))=0→D₂ (ρ₁ q-B.proj q)=0:=by
    intro v hv
    obtain ⟨ℓ,hℓ,hWeak⟩:=actual_extended_restriction_rank_chord ρ hRank (hDirections v) hv
    refine ⟨ℓ,hℓ,?_⟩
    filter_upwards[hResidual] with q hq
    exact hWeak _ hq
  have hClosure:∀v:Tan d W₀,ρ₁ v∈closure (range (ρ₁.comp ρ₀)):=by
    intro v
    rw[show ρ₁.comp ρ₀=ρ from tanRestrict_comp B.sub A.sub]
    exact hDirections v
  obtain ⟨Ψ,hΨ,hΨ0,hΨN,hΨPull,hFac,hΨEq⟩:=actual_three_nested_scalar_pullback_factor_literal ρ₀ ρ₁ ρ₂ hρ₁ hρ₂ A.proj B.proj C.proj
    hP₀ hP₁ hP₂ A.base B.base C.base hComp₀ hRet₀ hComp₁ hRet₁ hNon hClosure hChord
  obtain ⟨α,hLiteral,hDα⟩:=hFac
  exact ⟨Ψ,hΨ,hΨ0,hΨN,hΨPull,⟨α,hLiteral,hDα⟩,
    actual_extended_derivative_any_operating_slice hd hyM H hH0 (he 1) hE₁ hΨN ⟨α,hDα⟩,hΨEq⟩
end GeneralMultibrot.ActualPrimitiveScalarFromExtendedTripleAnyCommonLiteral
