/- Actual same-core one-way fixed leaf inclusion gives an analytic unit
on the WHOLE common operating Banach germ. The two marked base charts must have the SAME physical
filled core and return on an actual common neighborhood. A strict
physical nesting of output caps permits direct transport of the
first own-label chart to the second and true fixed-label idempotence.
No inclusion of local scalar zero sets is assumed. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveSameCoreFixedLeafInclusion
public import GeneralMultibrot.ActualPrimitiveBanachAnalyticOneWayDivision
public import GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveSameCoreFixedLeafInclusion
open GeneralMultibrot.ActualPrimitiveBanachAnalyticOneWayDivision
namespace GeneralMultibrot.ActualPrimitiveSameCoreScalarUnitCommon
set_option autoImplicit false
set_option maxHeartbeats 6500000

theorem actual_same_core_scalar_unit_common
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H₁ H₂:ℂ≃ₜℂ}{β₁ β₂:BeltramiCoeff}
    (hH₁:IsQCAnalytic H₁ β₁)(hH₂:IsQCAnalytic H₂ β₂)
    (hH₁0:H₁ 0=0)(hH₂0:H₂ 0=0)
    (hAE₁:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₁ z)
    (hAE₂:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₂ z)
    (hCore:H₁ ''filledJuliaSet d y=H₂ ''filledJuliaSet d y)
    {X U V O:Set ℂ}(hUX:U⊆X)(hVX:V⊆X)(hO:IsOpen O)
    (hX:IsOpen X)(hX0:(0:ℂ)∈X)
    {q₀:Tan d X}
    (hBase:EqOn (conjugateIter d y H₁) (conjugateIter d y H₂) O)
    (hBase₂:EqOn (fn (tanRestrict hVX q₀)) (conjugateIter d y H₂) V)
    {a₁' a₁ h₁ b₁ c₁ E₁:ℝ}{χ₁:ℂ→ℝ}
    (P₁:Projection d y H₁ U (tanRestrict hUX q₀) a₁' a₁ h₁ b₁ c₁ E₁ χ₁)
    {a' a h b c e E:ℝ}(ha':0<a')(haa:a'<a)(hac:a<c/(d:ℝ))
    (hbc:b<c)(hce:c/(d:ℝ)<e)(heE:e<E)(heb:e<b)
    {χ:ℂ→ℝ}(hLow:∀z,matedGreen d y H₂ z≤a'→χ z=0)
    (hPlateau:∀z,matedGreen d y H₂ z∈Icc a b→χ z=1)
    (hHigh:∀z,c≤matedGreen d y H₂ z→χ z=0)
    (P₂:Projection d y H₂ V (tanRestrict hVX q₀) a' a h b c E χ)
    (hWO:closure (cap d y H₂ E)⊆O)(hWW:cap d y H₂ E⊆cap d y H₁ E₁)
    {Ψ₁:Tan d U→ℂ}{Ψ₂:Tan d V→ℂ}
    (hΨ₁:AnalyticAt ℂ Ψ₁ (tanRestrict hUX q₀))
    (hΨ₂:AnalyticAt ℂ Ψ₂ (tanRestrict hVX q₀))
    (hΨ₁0:Ψ₁ (tanRestrict hUX q₀)=0)
    (hΨ₁D:(fderiv ℂ Ψ₁ (tanRestrict hUX q₀)).comp (tanRestrict hUX)≠0)
    (hΨ₂D:(fderiv ℂ Ψ₂ (tanRestrict hVX q₀)).comp (tanRestrict hVX)≠0)
    (hClass₁:∀ᶠ q in 𝓝 (tanRestrict hUX q₀),Ψ₁ q=0↔P₁.proj q=tanRestrict P₁.sub q)
    (hClass₂:∀ᶠ q in 𝓝 (tanRestrict hVX q₀),Ψ₂ q=0↔P₂.proj q=tanRestrict P₂.sub q):
    ∃u:Tan d X→ℂ,AnalyticAt ℂ u q₀∧u q₀≠0∧
      ∀ᶠ q in 𝓝 q₀,Ψ₂ (tanRestrict hVX q)=u q*Ψ₁ (tanRestrict hUX q):=by
  letI:CompleteSpace (Tan d X):=complete (by omega) hX hX0
  let ρ:=tanRestrict (d:=d) hUX
  let σ:=tanRestrict (d:=d) hVX
  let F:=Ψ₁∘ρ
  let G:=Ψ₂∘σ
  have hF:AnalyticAt ℂ F q₀:=hΨ₁.comp (ρ.analyticAt _)
  have hG:AnalyticAt ℂ G q₀:=hΨ₂.comp (σ.analyticAt _)
  have hDF:fderiv ℂ F q₀≠0:=by
    rw[(hΨ₁.differentiableAt.hasFDerivAt.comp _ ρ.hasFDerivAt).fderiv]
    exact hΨ₁D
  have hDG:fderiv ℂ G q₀≠0:=by
    rw[(hΨ₂.differentiableAt.hasFDerivAt.comp _ σ.hasFDerivAt).fderiv]
    exact hΨ₂D
  have hLeaf:=actual_same_core_fixed_leaf_inclusion hd hy hH₁ hH₂ hH₁0 hH₂0
    hAE₁ hAE₂ hCore hUX hVX hO hBase hBase₂ P₁ ha' haa hac hbc hce heE heb
    hLow hPlateau hHigh P₂ hWO hWW
  have hClass:∀ᶠ q in 𝓝 q₀,F q=0→G q=0:=by
    filter_upwards[ρ.continuous.continuousAt.tendsto.eventually hClass₁,
      σ.continuous.continuousAt.tendsto.eventually hClass₂,hLeaf] with q h₁ h₂ hq hc
    exact h₂.2 (hq (h₁.1 hc))
  exact actual_banach_analytic_one_way_unit hF hG hΨ₁0 hDF hDG hClass

end GeneralMultibrot.ActualPrimitiveSameCoreScalarUnitCommon
