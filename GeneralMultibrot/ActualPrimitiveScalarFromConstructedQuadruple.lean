/- Final scalar equation from the literal constructed triple of
nested fixed-label projectors. Actual nearby different model labels
give the nontrivial outer residual; rank-at-most-one at the last
derivative must come from true noncenter approximants on the SAME
fixed operating Tan slices. No independent materiality or nonzero
rank premise remains. SOURCE ONLY. -/
module
public import GeneralMultibrot.BanachAnalytic
public import GeneralMultibrot.ActualPrimitiveConstructedQuadruple
public import GeneralMultibrot.ActualPrimitiveNestedScalarExtendedDirection
public import GeneralMultibrot.ActualPrimitiveMatedCapRungeTransversality
public import GeneralMultibrot.ActualPrimitiveThreeNestedLiteralScalar
public import GeneralMultibrot.ActualPrimitiveOuterResidualMateriality
public import GeneralMultibrot.ActualPrimitiveThreeNestedScalarEquivalence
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
open GeneralMultibrot.ActualPrimitiveThreeNestedLiteralScalar
open GeneralMultibrot.ActualPrimitiveNestedScalarExtendedDirection
open GeneralMultibrot.ActualPrimitiveMatedCapRungeTransversality
open GeneralMultibrot.ActualPrimitiveOuterResidualMateriality
open GeneralMultibrot.ActualPrimitiveNestedProjectorRankLimit
namespace GeneralMultibrot.ActualPrimitiveScalarFromConstructedQuadruple
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_scalar_from_constructed_quadruple
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈frontier (multibrotSet d))
    {H:ℂ≃ₜℂ}(hH0:H 0=0)
    {X:Set ℂ}{q₀:Tan d X}
    {e h b c:Fin 4→ℝ}{a' a:ℝ}{χ:Fin 4→ℂ→ℝ}
    (he:∀i,0<e i)(he10:e 1<e 0)(hc:0<c 0)
    (A:Projection d y H X q₀ a' a (h 0) (b 0) (c 0) (e 0) (χ 0))
    (B:Projection d y H (cap d y H (e 0)) (tanRestrict A.sub q₀)
      a' a (h 1) (b 1) (c 1) (e 1) (χ 1))
    (C:Projection d y H (cap d y H (e 1)) (tanRestrict B.sub (tanRestrict A.sub q₀))
      a' a (h 2) (b 2) (c 2) (e 2) (χ 2))
    (D:Projection d y H (cap d y H (e 2))
      (tanRestrict C.sub (tanRestrict B.sub (tanRestrict A.sub q₀)))
      a' a (h 3) (b 3) (c 3) (e 3) (χ 3))
    (hComp₀:∀ᶠ q in 𝓝 q₀,B.proj (tanRestrict A.sub q)=tanRestrict B.sub (A.proj q))
    (hRet₀:∀ᶠ q in 𝓝 q₀,B.proj (A.proj q)=tanRestrict B.sub (A.proj q))
    (hComp₁:∀ᶠ q in 𝓝 (tanRestrict A.sub q₀),
      C.proj (tanRestrict B.sub q)=tanRestrict C.sub (B.proj q))
    (hRet₁:∀ᶠ q in 𝓝 (tanRestrict A.sub q₀),
      C.proj (B.proj q)=tanRestrict C.sub (B.proj q))
    (hComp₂:∀ᶠ q in 𝓝 (tanRestrict B.sub (tanRestrict A.sub q₀)),
      D.proj (tanRestrict C.sub q)=tanRestrict D.sub (C.proj q))
    (hRet₂:∀ᶠ q in 𝓝 (tanRestrict B.sub (tanRestrict A.sub q₀)),
      D.proj (C.proj q)=tanRestrict D.sub (C.proj q))
    {q:ℕ→Tan d X}(hT:Tendsto q atTop (𝓝 q₀))
    {c':ℕ→ℂ}(hc':∀j,c' j∈multibrotSet d)(hcNe:∀j,c' j≠y)
    (hcT:Tendsto c' atTop (𝓝 y))
    {J:ℕ→ℂ≃ₜℂ}{βJ:ℕ→BeltramiCoeff}
    (hNearby:∀ᶠ j in atTop,IsQCAnalytic (J j) (βJ j)∧J j 0=0∧
      J j ''filledJuliaSet d (c' j)⊆cap d y H (e 0)∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d (c' j)→DifferentiableAt ℂ (J j) z)∧
      (∀z,J j z∈cap d y H (e 0)→fn (q j) (J j z)=J j (criticalIter d (c' j) z)))
    {L:ℕ→Tan d (cap d y H (e 2))→L[ℂ]Tan d (cap d y H (e 3))}
    (hRank:∀j,∃α:Tan d (cap d y H (e 2))→L[ℂ]ℂ,
      ∃w:Tan d (cap d y H (e 3)),L j=α.smulRight w)
    (hLim:∀v:Tan d (cap d y H (e 2)),∀z:closure (cap d y H (e 3)),
      Tendsto (fun j=>ev z (L j v)) atTop
        (𝓝 (ev z ((fderiv ℂ (fun p=>tanRestrict D.sub p-D.proj p)
          (tanRestrict C.sub (tanRestrict B.sub (tanRestrict A.sub q₀)))) v)))):
    let p₂:=tanRestrict B.sub (tanRestrict A.sub q₀)
    ∃Ψ:Tan d (cap d y H (e 1))→ℂ,
      AnalyticAt ℂ Ψ p₂∧Ψ p₂=0∧fderiv ℂ Ψ p₂≠0∧
      (∀ᶠ p in 𝓝 p₂,Ψ p=0↔C.proj p=tanRestrict C.sub p)∧
      (∀(Z:Set ℂ)(hZ:Bornology.IsBounded Z)(hVZ:cap d y H (e 1)⊆Z),
        (fderiv ℂ Ψ p₂).comp (tanRestrict hVZ)≠0):=by
  dsimp only
  let W₀:=cap d y H (e 0)
  let W₁:=cap d y H (e 1)
  let W₂:=cap d y H (e 2)
  let W₃:=cap d y H (e 3)
  let ρ₀:=tanRestrict (d:=d) A.sub
  let ρ₁:=tanRestrict (d:=d) B.sub
  let ρ₂:=tanRestrict (d:=d) C.sub
  let ρ₃:=tanRestrict (d:=d) D.sub
  let p₁:=ρ₀ q₀
  let p₂:=ρ₁ p₁
  let p₃:=ρ₂ p₂
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).closure_eq ▸ hy.1
  obtain ⟨hW₀,hW₀s,hW₀b,hW₀k,hW₀cl,hW₀0⟩:=actual_mated_open_cap hd hyM H (he 0)
  obtain ⟨hW₁,hW₁s,hW₁b,hW₁k,hW₁cl,hW₁0⟩:=actual_mated_open_cap hd hyM H (he 1)
  obtain ⟨hW₂,hW₂s,hW₂b,hW₂k,hW₂cl,hW₂0⟩:=actual_mated_open_cap hd hyM H (he 2)
  obtain ⟨hW₃,hW₃s,hW₃b,hW₃k,hW₃cl,hW₃0⟩:=actual_mated_open_cap hd hyM H (he 3)
  letI:CompleteSpace (Tan d W₀):=complete (by omega) hW₀ (hH0 ▸ hW₀0)
  letI:CompleteSpace (Tan d W₁):=complete (by omega) hW₁ (hH0 ▸ hW₁0)
  letI:CompleteSpace (Tan d W₂):=complete (by omega) hW₂ (hH0 ▸ hW₂0)
  letI:CompleteSpace (Tan d W₃):=complete (by omega) hW₃ (hH0 ▸ hW₃0)
  have hρ₁:Injective ρ₁:=tanRestrict_injective hW₀ hW₀s.isPathConnected.isConnected.isPreconnected
    hW₁ ⟨0,hH0 ▸ hW₁0⟩ B.sub
  have hρ₂:Injective ρ₂:=tanRestrict_injective hW₁ hW₁s.isPathConnected.isConnected.isPreconnected
    hW₂ ⟨0,hH0 ▸ hW₂0⟩ C.sub
  have hρ₃:Injective ρ₃:=tanRestrict_injective hW₂ hW₂s.isPathConnected.isConnected.isPreconnected
    hW₃ ⟨0,hH0 ▸ hW₃0⟩ D.sub
  have hP₀:AnalyticAt ℂ A.proj q₀:=GeneralMultibrot.BanachAnalytic.analytic_of_diff isOpen_ball A.projDiff q₀ (mem_ball_self A.εpos)
  have hP₁:AnalyticAt ℂ B.proj p₁:=GeneralMultibrot.BanachAnalytic.analytic_of_diff isOpen_ball B.projDiff p₁ (mem_ball_self B.εpos)
  have hP₂:AnalyticAt ℂ C.proj p₂:=GeneralMultibrot.BanachAnalytic.analytic_of_diff isOpen_ball C.projDiff p₂ (mem_ball_self C.εpos)
  have hP₃:AnalyticAt ℂ D.proj p₃:=GeneralMultibrot.BanachAnalytic.analytic_of_diff isOpen_ball D.projDiff _ (mem_ball_self D.εpos)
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
  have hDB:fderiv ℂ (fun q=>ρ₁ q-B.proj q) p₁≠0:=
    actual_upstream_residual_derivative_nonzero ρ₀ ρ₁ hρ₁ A.proj B.proj hP₀ hP₁ A.base hComp₀ hRet₀ hNon
  have hNonB:¬∀ᶠ q in 𝓝 p₁,ρ₁ q-B.proj q=0:=by
    intro heq;apply hDB
    exact ((hasFDerivAt_const (𝕜:=ℂ) (0:Tan d W₁) p₁).congr_of_eventuallyEq heq).fderiv
  have hDich:=actual_nested_rank_one_or_zero_limit hRank hLim
  have hRank₃:∃α:Tan d W₂→L[ℂ]ℂ,∃w:Tan d W₃,
      fderiv ℂ (fun p=>ρ₃ p-D.proj p) p₃=α.smulRight w:=by
    rcases hDich with hz|⟨α,v,w,_,_,h⟩
    · refine ⟨0,0,?_⟩
      rw[hz]
      ext x
      simp
    · exact ⟨α,w,h⟩
  obtain ⟨α,w,hRankA,hΨ,hΨ0,hΨN,hClass⟩:=
    actual_three_nested_scalar_literal_equivalence ρ₁ ρ₂ ρ₃ hρ₂ hρ₃ B.proj C.proj D.proj
      hP₁ hP₂ hP₃ B.base C.base D.base hComp₁ hRet₁ hComp₂ hRet₂ hNonB hRank₃
  let Ψ:Tan d W₁→ℂ:=fun q=>α (ρ₂ q-C.proj q)
  obtain ⟨v,hv⟩:=actual_nested_scalar_extended_nonzero ρ₁ ρ₂ ρ₃ hρ₂ hρ₃ B.proj C.proj D.proj
    hP₁ hP₂ hP₃ C.base hComp₁ hComp₂ hRet₂ hDB hRankA
  refine ⟨Ψ,hΨ,hΨ0,hΨN,hClass,?_⟩
  intro Z hZ hVZ
  exact actual_nested_mated_cap_nonzero_common_restriction hd hyM H hH0 (he 1) he10 hZ hVZ v
    (fderiv ℂ Ψ p₂) hv
end GeneralMultibrot.ActualPrimitiveScalarFromConstructedQuadruple
