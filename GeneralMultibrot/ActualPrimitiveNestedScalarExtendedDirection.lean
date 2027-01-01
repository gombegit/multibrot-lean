/- A fourth actual upstream projector supplies a direction on which
the local scalar derivative is nonzero and which is holomorphic on
an honest neighborhood of the scalar's whole closed physical slice.
The direction then admits exact-jet polynomial approximation. -/
module
public import GeneralMultibrot.ActualPrimitiveNestedResidualNonzero
public import GeneralMultibrot.ActualPrimitiveNontrivialResidualAnalyticLine

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveNestedResidualNonzero
open GeneralMultibrot.ActualPrimitiveNontrivialResidualAnalyticLine
namespace GeneralMultibrot.ActualPrimitiveNestedScalarExtendedDirection
set_option autoImplicit false
set_option maxHeartbeats 5000000
variable {Epre E₀ E₁ E₂ E₃:Type*}
  [NormedAddCommGroup Epre][NormedSpace ℂ Epre]
  [NormedAddCommGroup E₀][NormedSpace ℂ E₀]
  [NormedAddCommGroup E₁][NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂][NormedSpace ℂ E₂]
  [NormedAddCommGroup E₃][NormedSpace ℂ E₃]

/-- An actual larger nontrivial projector residual forces the
subsequent smaller residual derivative to be nonzero. -/
theorem actual_upstream_residual_derivative_nonzero [CompleteSpace E₀]
    (ρpre:Epre→L[ℂ]E₀)(ρ₀:E₀→L[ℂ]E₁)(hρ₀:Injective ρ₀)
    {ppre:Epre}(Ppre:Epre→E₀)(P₀:E₀→E₁)
    (hPpre:AnalyticAt ℂ Ppre ppre)(hP₀:AnalyticAt ℂ P₀ (ρpre ppre))
    (hBasepre:Ppre ppre=ρpre ppre)
    (hComppre:∀ᶠ q in 𝓝 ppre,P₀ (ρpre q)=ρ₀ (Ppre q))
    (hRetpre:∀ᶠ q in 𝓝 ppre,P₀ (Ppre q)=ρ₀ (Ppre q))
    (hNon:¬∀ᶠ q in 𝓝 ppre,ρpre q-Ppre q=0):
    fderiv ℂ (fun q=>ρ₀ q-P₀ q) (ρpre ppre)≠0:=by
  let p₀:=ρpre ppre
  let Bpre:Epre→E₀:=fun x=>ρpre x-Ppre x
  let B₀:E₀→E₁:=fun x=>ρ₀ x-P₀ x
  have hBpre:AnalyticAt ℂ Bpre ppre:=(ρpre.analyticAt _).sub hPpre
  have hB₀:AnalyticAt ℂ B₀ p₀:=(ρ₀.analyticAt _).sub hP₀
  obtain ⟨v,hv,hvN⟩:=actual_analytic_nontrivial_germ_has_line hBpre hNon
  let q:ℂ→Epre:=fun t=>ppre+t•v
  have hq:Tendsto q (𝓝 0) (𝓝 ppre):=by
    have h:Continuous q:=continuous_const.add (continuous_id.smul continuous_const)
    simpa[q] using h.continuousAt.tendsto (x:=(0:ℂ))
  have hU:Tendsto (fun t=>ρpre (q t)) (𝓝 0) (𝓝 p₀):=ρpre.continuous.continuousAt.tendsto.comp hq
  have hV:Tendsto (fun t=>Ppre (q t)) (𝓝 0) (𝓝 p₀):=by
    change Tendsto (fun t=>Ppre (q t)) (𝓝 0) (𝓝 (ρpre ppre))
    rw [←hBasepre]
    exact hPpre.continuousAt.tendsto.comp hq
  have hC:∀ᶠ t:ℂ in 𝓝 0,B₀ (ρpre (q t))=ρ₀ (ρpre (q t)-Ppre (q t)):=by
    filter_upwards[hq.eventually hComppre] with t ht
    simp[B₀,ht,map_sub]
  have hR:∀ᶠ t:ℂ in 𝓝 0,B₀ (Ppre (q t))=0:=by
    filter_upwards[hq.eventually hRetpre] with t ht
    simp[B₀,ht]
  exact actual_nested_residual_derivative_nonzero_of_curve ρ₀ hρ₀ hB₀ hU hV hv hvN hC hR

/-- The exact smaller rank functional detects a direction that is the
literal restriction of an upstream actual analytic direction. Unlike
mere nonzero derivative on E₁, this is strong enough for Runge on its
whole closure. -/
theorem actual_nested_scalar_extended_nonzero
    (ρ₀:E₀→L[ℂ]E₁)(ρ₁:E₁→L[ℂ]E₂)(ρ₂:E₂→L[ℂ]E₃)
    (hρ₁:Injective ρ₁)(hρ₂:Injective ρ₂)
    {p₀:E₀}(P₀:E₀→E₁)(P₁:E₁→E₂)(P₂:E₂→E₃)
    (hP₀:AnalyticAt ℂ P₀ p₀)(hP₁:AnalyticAt ℂ P₁ (ρ₀ p₀))
    (hP₂:AnalyticAt ℂ P₂ (ρ₁ (ρ₀ p₀)))
    (hBase₁:P₁ (ρ₀ p₀)=ρ₁ (ρ₀ p₀))
    (hComp₀:∀ᶠ q in 𝓝 p₀,P₁ (ρ₀ q)=ρ₁ (P₀ q))
    (hComp₁:∀ᶠ q in 𝓝 (ρ₀ p₀),P₂ (ρ₁ q)=ρ₂ (P₁ q))
    (hRet₁:∀ᶠ q in 𝓝 (ρ₀ p₀),P₂ (P₁ q)=ρ₂ (P₁ q))
    (hD₀:fderiv ℂ (fun q=>ρ₀ q-P₀ q) p₀≠0)
    {α:E₂→L[ℂ]ℂ}{w:E₃}
    (hRank:fderiv ℂ (fun q=>ρ₂ q-P₂ q) (ρ₁ (ρ₀ p₀))=α.smulRight w):
    ∃v:E₀,fderiv ℂ (fun q=>α (ρ₁ q-P₁ q)) (ρ₀ p₀) (ρ₀ v)≠0:=by
  let p₁:=ρ₀ p₀
  let p₂:=ρ₁ p₁
  let B₀:E₀→E₁:=fun q=>ρ₀ q-P₀ q
  let B₁:E₁→E₂:=fun q=>ρ₁ q-P₁ q
  let B₂:E₂→E₃:=fun q=>ρ₂ q-P₂ q
  let D₀:=fderiv ℂ B₀ p₀
  let D₁:=fderiv ℂ B₁ p₁
  let D₂:=fderiv ℂ B₂ p₂
  have hB₀:AnalyticAt ℂ B₀ p₀:=(ρ₀.analyticAt _).sub hP₀
  have hB₁:AnalyticAt ℂ B₁ p₁:=(ρ₁.analyticAt _).sub hP₁
  have hB₂:AnalyticAt ℂ B₂ p₂:=(ρ₂.analyticAt _).sub hP₂
  have hC₀:∀ᶠ q in 𝓝 p₀,(B₁∘ρ₀) q=(ρ₁∘B₀) q:=by
    filter_upwards[hComp₀] with q hq
    simp[B₁,B₀,hq,map_sub]
  have hC₁:∀ᶠ q in 𝓝 p₁,(B₂∘ρ₁) q=(ρ₂∘B₁) q:=by
    filter_upwards[hComp₁] with q hq
    simp[B₂,B₁,hq,map_sub]
  have hChain₀:D₁.comp ρ₀=ρ₁.comp D₀:=by
    have hL:HasFDerivAt (B₁∘ρ₀) (D₁.comp ρ₀) p₀:=
      hB₁.differentiableAt.hasFDerivAt.comp _ ρ₀.hasFDerivAt
    have hR:HasFDerivAt (ρ₁∘B₀) (ρ₁.comp D₀) p₀:=
      ρ₁.hasFDerivAt.comp _ hB₀.differentiableAt.hasFDerivAt
    exact hL.unique (hR.congr_of_eventuallyEq hC₀)
  have hChain₁:D₂.comp ρ₁=ρ₂.comp D₁:=by
    have hL:HasFDerivAt (B₂∘ρ₁) (D₂.comp ρ₁) p₁:=
      hB₂.differentiableAt.hasFDerivAt.comp _ ρ₁.hasFDerivAt
    have hR:HasFDerivAt (ρ₂∘B₁) (ρ₂.comp D₁) p₁:=
      ρ₂.hasFDerivAt.comp _ hB₁.differentiableAt.hasFDerivAt
    exact hL.unique (hR.congr_of_eventuallyEq hC₁)
  have hR₁:∀ᶠ q in 𝓝 p₁,(B₂∘P₁) q=0:=by
    filter_upwards[hRet₁] with q hq
    simp[B₂,hq]
  have hDP:D₂.comp (fderiv ℂ P₁ p₁)=0:=by
    have h₂:HasFDerivAt B₂ D₂ (P₁ p₁):=hBase₁.symm ▸ hB₂.differentiableAt.hasFDerivAt
    have h:=h₂.comp p₁ hP₁.differentiableAt.hasFDerivAt
    exact h.unique ((hasFDerivAt_const (0:E₃) p₁).congr_of_eventuallyEq hR₁)
  have hDB:D₁=ρ₁-fderiv ℂ P₁ p₁:=(ρ₁.hasFDerivAt.sub hP₁.differentiableAt.hasFDerivAt).fderiv
  obtain ⟨v,hv⟩:∃v:E₀,D₀ v≠0:=by
    by_contra! he;apply hD₀;ext v;exact he v
  have hChainV:D₁ (ρ₀ v)=ρ₁ (D₀ v):=congrArg (fun Q:E₀→L[ℂ]E₂=>Q v) hChain₀
  have hv₁:D₁ (ρ₀ v)≠0:=by
    rw[hChainV];intro he;apply hv;exact hρ₁ (he.trans (map_zero ρ₁).symm)
  have hOnResidual:D₂ (D₁ (ρ₀ v))=ρ₂ (D₁ (ρ₀ v)):=by
    have hC:=congrArg (fun Q:E₁→L[ℂ]E₃=>Q (ρ₀ v)) hChain₁
    have hZ:=congrArg (fun Q:E₁→L[ℂ]E₃=>Q (ρ₀ v)) hDP
    change D₂ (ρ₁ (ρ₀ v))=ρ₂ (D₁ (ρ₀ v)) at hC
    change D₂ ((fderiv ℂ P₁ p₁) (ρ₀ v))=0 at hZ
    conv_lhs => rw[hDB]
    change D₂ (ρ₁ (ρ₀ v) - (fderiv ℂ P₁ p₁) (ρ₀ v)) = _
    rw[map_sub,hZ,sub_zero]
    exact hC
  have hα:α (D₁ (ρ₀ v))≠0:=by
    intro he
    rw[show D₂=α.smulRight w from hRank,ContinuousLinearMap.smulRight_apply,he,zero_smul] at hOnResidual
    exact hv₁ (hρ₂ (hOnResidual.symm.trans (map_zero ρ₂).symm))
  refine ⟨v,?_⟩
  change fderiv ℂ (α∘B₁) p₁ (ρ₀ v)≠0
  rw[(α.hasFDerivAt.comp _ hB₁.differentiableAt.hasFDerivAt).fderiv]
  exact hα

end GeneralMultibrot.ActualPrimitiveNestedScalarExtendedDirection
