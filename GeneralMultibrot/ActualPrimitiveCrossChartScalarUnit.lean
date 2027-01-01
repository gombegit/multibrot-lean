/- Genuine cross-frame local scalar analytic unit. Two different
physical reference hybrids at the SAME actual coefficient/root
are compared to a third narrow fixed-label chart, chosen in the
common survivor neighborhood. Every scalar is transverse after
its literal restriction from a common bounded physical Tan domain
(as proved by the actual quadruple/Runge theorem). One-way class
inclusions suffice; no mutual Green-cap comparability or projected
vector identity across unrelated globalizations is assumed. -/
module
public import GeneralMultibrot.ActualPrimitiveCrossChartFixedInclusion
public import GeneralMultibrot.ActualPrimitiveCommonSliceAnalyticUnit
public import GeneralMultibrot.ActualPrimitiveCrossChartNarrowCap
public import GeneralMultibrot.ActualPrimitiveScalarFromConstructedQuadruple

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveCrossChartFixedInclusion
open GeneralMultibrot.ActualPrimitiveCommonSliceAnalyticUnit
open GeneralMultibrot.RigidityGlobalTransfer (conjugateIter)
namespace GeneralMultibrot.ActualPrimitiveCrossChartScalarUnit
set_option autoImplicit false
set_option maxHeartbeats 8000000

theorem actual_cross_chart_local_scalar_unit
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H₁ H₂:ℂ≃ₜℂ}{β₁ β₂:BeltramiCoeff}
    (hH₁:IsQCAnalytic H₁ β₁)(hH₂:IsQCAnalytic H₂ β₂)
    (hH₁0:H₁ 0=0)(hH₂0:H₂ 0=0)
    (hHy₁:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₁ z)
    (hHy₂:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₂ z)
    {Z V₁ V₂ V₃ W:Set ℂ}{q₀:Tan d Z}
    (hZ:IsOpen Z)(hZ0:(0:ℂ)∈Z)
    (hV₁:V₁⊆Z)(hV₂:V₂⊆Z)(hV₃:V₃⊆Z)
    (hWo:IsOpen W)(hWb:Bornology.IsBounded W)
    (hK₁:H₁ ''filledJuliaSet d y⊆W)(hK₂:H₂ ''filledJuliaSet d y⊆W)
    (hConj₁:∀z,H₁ z∈W→fn q₀ (H₁ z)=H₁ (criticalIter d y z))
    (hConj₂:∀z,H₂ z∈W→fn q₀ (H₂ z)=H₂ (criticalIter d y z))
    {l₁ a₁ h₁ b₁ c₁ e₁ l₂ a₂ h₂ b₂ c₂ e₂ l₃ a₃ h₃ b₃ c₃ e₃:ℝ}
    {χ₁ χ₂ χ₃:ℂ→ℝ}
    (he₃:0<e₃)(hl₃:0<l₃)(hla₃:l₃<a₃)(hac₃:a₃<c₃/(d:ℝ))
    (hbc₃:b₃<c₃)(hce₃:c₃/(d:ℝ)<e₃)(heb₃:e₃<b₃)
    (hLow₃:∀z,matedGreen d y H₁ z≤l₃→χ₃ z=0)
    (hPlateau₃:∀z,matedGreen d y H₁ z∈Icc a₃ b₃→χ₃ z=1)
    (hHigh₃:∀z,c₃≤matedGreen d y H₁ z→χ₃ z=0)
    (hW₃W:closure (cap d y H₁ e₃)⊆W)
    (hW₃₁:cap d y H₁ e₃⊆cap d y H₁ e₁)
    (hW₃₂:cap d y H₁ e₃⊆cap d y H₂ e₂)
    (hBase₃:EqOn (fn (tanRestrict hV₃ q₀)) (conjugateIter d y H₁) V₃)
    (A₁:Projection d y H₁ V₁ (tanRestrict hV₁ q₀) l₁ a₁ h₁ b₁ c₁ e₁ χ₁)
    (A₂:Projection d y H₂ V₂ (tanRestrict hV₂ q₀) l₂ a₂ h₂ b₂ c₂ e₂ χ₂)
    (A₃:Projection d y H₁ V₃ (tanRestrict hV₃ q₀) l₃ a₃ h₃ b₃ c₃ e₃ χ₃)
    {Ψ₁:Tan d V₁→ℂ}{Ψ₂:Tan d V₂→ℂ}{Ψ₃:Tan d V₃→ℂ}
    (hA₁:AnalyticAt ℂ Ψ₁ (tanRestrict hV₁ q₀))
    (hA₂:AnalyticAt ℂ Ψ₂ (tanRestrict hV₂ q₀))
    (hA₃:AnalyticAt ℂ Ψ₃ (tanRestrict hV₃ q₀))
    (h0₁:Ψ₁ (tanRestrict hV₁ q₀)=0)(h0₂:Ψ₂ (tanRestrict hV₂ q₀)=0)
    (h0₃:Ψ₃ (tanRestrict hV₃ q₀)=0)
    (hT₁:(fderiv ℂ Ψ₁ (tanRestrict hV₁ q₀)).comp (tanRestrict hV₁)≠0)
    (hT₂:(fderiv ℂ Ψ₂ (tanRestrict hV₂ q₀)).comp (tanRestrict hV₂)≠0)
    (hT₃:(fderiv ℂ Ψ₃ (tanRestrict hV₃ q₀)).comp (tanRestrict hV₃)≠0)
    (hClass₁:∀ᶠ p in 𝓝 (tanRestrict hV₁ q₀),Ψ₁ p=0↔A₁.proj p=tanRestrict A₁.sub p)
    (hClass₂:∀ᶠ p in 𝓝 (tanRestrict hV₂ q₀),Ψ₂ p=0↔A₂.proj p=tanRestrict A₂.sub p)
    (hClass₃:∀ᶠ p in 𝓝 (tanRestrict hV₃ q₀),Ψ₃ p=0↔A₃.proj p=tanRestrict A₃.sub p)
    {c:ℂ}{q:ℂ→Tan d Z}(hq:AnalyticAt ℂ q c)(hq0:q c=q₀)
    (hNon:¬∀ᶠ t in 𝓝 c,Ψ₁ (tanRestrict hV₁ (q t))=0):
    ∃u:ℂ→ℂ,AnalyticAt ℂ u c∧u c≠0∧
      ∀ᶠ t in 𝓝 c,Ψ₂ (tanRestrict hV₂ (q t))=u t*Ψ₁ (tanRestrict hV₁ (q t)):=by
  letI:CompleteSpace (Tan d Z):=complete (by omega) hZ hZ0
  let ρ₁:=tanRestrict (d:=d) hV₁
  let ρ₂:=tanRestrict (d:=d) hV₂
  let ρ₃:=tanRestrict (d:=d) hV₃
  let F₁:=Ψ₁∘ρ₁
  let F₂:=Ψ₂∘ρ₂
  let F₃:=Ψ₃∘ρ₃
  have hFa₁:AnalyticAt ℂ F₁ q₀:=hA₁.comp (ρ₁.analyticAt _)
  have hFa₂:AnalyticAt ℂ F₂ q₀:=hA₂.comp (ρ₂.analyticAt _)
  have hFa₃:AnalyticAt ℂ F₃ q₀:=hA₃.comp (ρ₃.analyticAt _)
  have hF0₁:F₁ q₀=0:=h0₁
  have hF0₂:F₂ q₀=0:=h0₂
  have hF0₃:F₃ q₀=0:=h0₃
  have hDF₁:fderiv ℂ F₁ q₀≠0:=by rw[(hA₁.differentiableAt.hasFDerivAt.comp _ ρ₁.hasFDerivAt).fderiv];exact hT₁
  have hDF₂:fderiv ℂ F₂ q₀≠0:=by rw[(hA₂.differentiableAt.hasFDerivAt.comp _ ρ₂.hasFDerivAt).fderiv];exact hT₂
  have hDF₃:fderiv ℂ F₃ q₀≠0:=by rw[(hA₃.differentiableAt.hasFDerivAt.comp _ ρ₃.hasFDerivAt).fderiv];exact hT₃
  have hIncl₁:=actual_cross_chart_fixed_class_inclusion hd hy hH₁ hH₁ hH₁0 hH₁0 hHy₁ hHy₁
    hV₁ hV₃ hWo hWb hK₁ hK₁ hConj₁ hConj₁ he₃ hl₃ hla₃ hac₃ hbc₃ hce₃ heb₃
    hLow₃ hPlateau₃ hHigh₃ hW₃W hW₃₁ hBase₃ A₁ A₃
  have hIncl₂:=actual_cross_chart_fixed_class_inclusion hd hy hH₂ hH₁ hH₂0 hH₁0 hHy₂ hHy₁
    hV₂ hV₃ hWo hWb hK₂ hK₁ hConj₂ hConj₁ he₃ hl₃ hla₃ hac₃ hbc₃ hce₃ heb₃
    hLow₃ hPlateau₃ hHigh₃ hW₃W hW₃₂ hBase₃ A₂ A₃
  have hLoc₁:∀ᶠ p in 𝓝 q₀,F₁ p=0→F₃ p=0:=by
    filter_upwards[ρ₁.continuous.continuousAt.tendsto.eventually hClass₁,
      ρ₃.continuous.continuousAt.tendsto.eventually hClass₃,hIncl₁] with p hp hq hr hp0
    exact hq.2 (hr (hp.1 hp0))
  have hLoc₂:∀ᶠ p in 𝓝 q₀,F₂ p=0→F₃ p=0:=by
    filter_upwards[ρ₂.continuous.continuousAt.tendsto.eventually hClass₂,
      ρ₃.continuous.continuousAt.tendsto.eventually hClass₃,hIncl₂] with p hp hq hr hp0
    exact hq.2 (hr (hp.1 hp0))
  obtain ⟨u₁,hu₁,hu₁0,hEq₁⟩:=actual_common_slice_submersion_unit hFa₁ hFa₃ hF0₁ hF0₃
    hDF₁ hDF₃ hLoc₁ hq hq0 hNon
  have hqT:Tendsto q (𝓝 c) (𝓝 q₀):=hq0 ▸ hq.continuousAt.tendsto
  have hNon₂:¬∀ᶠ t in 𝓝 c,F₂ (q t)=0:=by
    intro he;apply hNon
    filter_upwards[he,hqT.eventually hLoc₂,hEq₁,hu₁.continuousAt.eventually_ne hu₁0] with t ht hLoc hEq hne
    rw[hEq] at hLoc
    exact (mul_eq_zero.1 (hLoc ht)).resolve_left hne
  obtain ⟨u₂,hu₂,hu₂0,hEq₂⟩:=actual_common_slice_submersion_unit hFa₂ hFa₃ hF0₂ hF0₃
    hDF₂ hDF₃ hLoc₂ hq hq0 hNon₂
  let u:ℂ→ℂ:=fun t=>u₁ t/u₂ t
  refine ⟨u,hu₁.div hu₂ hu₂0,div_ne_zero hu₁0 hu₂0,?_⟩
  filter_upwards[hEq₁,hEq₂,hu₂.continuousAt.eventually_ne hu₂0] with t h1 h2 hne
  change F₂ (q t)=u t*F₁ (q t)
  have hEq:u₂ t*F₂ (q t)=u₁ t*F₁ (q t):=h2.symm.trans h1
  apply mul_left_cancel₀ hne
  rw[hEq]
  dsimp[u];field_simp
  <;> ring

end GeneralMultibrot.ActualPrimitiveCrossChartScalarUnit
