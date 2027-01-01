/- At a recovered true common-frame weak limit, a tiny canonical zero
germ gives a genuine quantitatively re-sewn larger frame. Both old
reverse-radius charts accept this exact same physical K and return.
Their preselected scalar germs are related by an analytic unit at the
nonbase weak limit, without re-centering the old projectors or any
high-star identity. -/
module
public import GeneralMultibrot.ActualPrimitiveTinyFixedLargerFrameRoom
public import GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
public import GeneralMultibrot.ActualPrimitiveCommonAnalyticUnitsTrans
public import GeneralMultibrot.ActualPrimitiveBanachAnalyticOneWayDivision
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
open GeneralMultibrot.ActualPrimitiveTinyFixedLargerFrameRoom
open GeneralMultibrot.ActualPrimitiveBanachAnalyticOneWayDivision
open GeneralMultibrot.ActualPrimitiveCommonAnalyticUnitsTrans
namespace GeneralMultibrot.ActualPrimitiveTinyClassOppositeScalarUnit
set_option autoImplicit false
set_option maxHeartbeats 5000000

/-- The exact reverse-radius property with positive slack at the
weak-limit base. This is D1613 applied at a strictly larger threshold
than the elected chart radius. -/
def ReverseAt {d:ℕ}{hd:2≤d}{X:CopyCorridorRoomChart d hd}
    (D:BoundaryScalarDatum X)(Δ ξ R:ℝ):Prop:=
    ∀{F:ℂ→ℂ}{K:Set ℂ},IsPreconnected K→(0:ℂ)∈K→K⊆X.model.Q→MapsTo F K K→
      (∀z∈closure X.model.W,dist (F z) (X.G z)≤R)→
      ∀{J:ℂ≃ₜℂ}{β:BeltramiCoeff},IsQCAnalytic J β→β.K≤Δ→J 0=0→
      J ''K=filledJuliaSet d X.a→(∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ J z)→
      (∀z,greenPotential d X.a (J z)<ξ→J (F z)=criticalIter d X.a (J z))→
      ∀q:Tan d (cap d X.a X.J.symm D.e),
        EqOn (fn q) F (closure (cap d X.a X.J.symm D.e))→
        D.P.proj q=tanRestrict D.P.sub q

theorem actual_tiny_class_opposite_scalar_unit
    {d:ℕ}(hd:2≤d){X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)
    (X₁ X₂:CopyCorridorRoomChart d hd)(D₁:BoundaryScalarDatum X₁)(D₂:BoundaryScalarDatum X₂)
    {y:ℂ}(hy₁:X₁.a=y)(hy₂:X₂.a=y)
    {Δ ξ R₁ R₂:ℝ}(hRev₁:ReverseAt D₁ Δ ξ R₁)(hRev₂:ReverseAt D₂ Δ ξ R₂)
    (hR₁:X₁.model.R<R₁)(hR₂:X₂.model.R<R₂)
    (hW₁:closure X₁.model.W⊆closure X)(hW₂:closure X₂.model.W⊆closure X)
    (hV₁:cap d X₁.a X₁.J.symm D₁.e⊆X)(hV₂:cap d X₂.a X₂.J.symm D₂.e⊆X)
    {p₀:Tan d X}
    (hClose₁:∀z∈closure X₁.model.W,dist (fn p₀ z) (X₁.G z)≤X₁.model.R)
    (hClose₂:∀z∈closure X₂.model.W,dist (fn p₀ z) (X₂.G z)≤X₂.model.R)
    (hAna₁:AnalyticAt ℂ D₁.Ψ (tanRestrict hV₁ p₀))
    (hAna₂:AnalyticAt ℂ D₂.Ψ (tanRestrict hV₂ p₀))
    (hD₁:(fderiv ℂ D₁.Ψ (tanRestrict hV₁ p₀)).comp (tanRestrict hV₁)≠0)
    (hD₂:(fderiv ℂ D₂.Ψ (tanRestrict hV₂ p₀)).comp (tanRestrict hV₂)≠0)
    {F:Tan d X→ℂ}(hF:AnalyticAt ℂ F p₀)(hF0:F p₀=0)(hDF:fderiv ℂ F p₀≠0)
    (hTiny:∀ᶠ q in 𝓝 p₀,F q=0→
      ∃K:Set ℂ,IsPreconnected K∧(0:ℂ)∈K∧K⊆X₁.model.Q∧K⊆X₂.model.Q∧
        MapsTo (fn q) K K∧
        ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
          J ''K=filledJuliaSet d y∧
          (∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ J z)∧
          (∀z,greenPotential d y (J z)<ξ→J (fn q z)=criticalIter d y (J z))):
    let f₁:Tan d X→ℂ:=D₁.Ψ∘tanRestrict hV₁
    let f₂:Tan d X→ℂ:=D₂.Ψ∘tanRestrict hV₂
    ∃u:Tan d X→ℂ,AnalyticAt ℂ u p₀∧u p₀≠0∧
      (∀ᶠ q in 𝓝 p₀,f₂ q=u q*f₁ q):=by
  letI:=ActualPrimitiveBanachSlice.complete (by omega:0<d) hX hX0
  let ρ₁:=tanRestrict (d:=d) hV₁
  let ρ₂:=tanRestrict (d:=d) hV₂
  let f₁:=D₁.Ψ∘ρ₁
  let f₂:=D₂.Ψ∘ρ₂
  have hf₁:AnalyticAt ℂ f₁ p₀:=hAna₁.comp (ρ₁.analyticAt p₀)
  have hf₂:AnalyticAt ℂ f₂ p₀:=hAna₂.comp (ρ₂.analyticAt p₀)
  have hDf₁:fderiv ℂ f₁ p₀≠0:=by
    rw[fderiv_comp p₀ hAna₁.differentiableAt ρ₁.differentiableAt,ρ₁.fderiv]
    exact hD₁
  have hDf₂:fderiv ℂ f₂ p₀≠0:=by
    rw[fderiv_comp p₀ hAna₂.differentiableAt ρ₂.differentiableAt,ρ₂.fderiv]
    exact hD₂
  have hRoom₁:∀ᶠ q in 𝓝 p₀,∀z∈closure X₁.model.W,dist (fn q z) (X₁.G z)≤R₁:=by
    filter_upwards[ball_mem_nhds p₀ (sub_pos.2 hR₁)] with q hq z hz
    calc _≤dist (fn q z) (fn p₀ z)+dist (fn p₀ z) (X₁.G z):=dist_triangle _ _ _
      _≤‖q-p₀‖+X₁.model.R:=add_le_add (by rw[dist_eq_norm];exact fn_sub_le q p₀ (hW₁ hz)) (hClose₁ z hz)
      _≤R₁:=by
        have he:‖q-p₀‖<R₁-X₁.model.R:=by simpa only[mem_ball,dist_eq_norm] using hq
        linarith
  have hRoom₂:∀ᶠ q in 𝓝 p₀,∀z∈closure X₂.model.W,dist (fn q z) (X₂.G z)≤R₂:=by
    filter_upwards[ball_mem_nhds p₀ (sub_pos.2 hR₂)] with q hq z hz
    calc _≤dist (fn q z) (fn p₀ z)+dist (fn p₀ z) (X₂.G z):=dist_triangle _ _ _
      _≤‖q-p₀‖+X₂.model.R:=add_le_add (by rw[dist_eq_norm];exact fn_sub_le q p₀ (hW₂ hz)) (hClose₂ z hz)
      _≤R₂:=by
        have he:‖q-p₀‖<R₂-X₂.model.R:=by simpa only[mem_ball,dist_eq_norm] using hq
        linarith
  have hInc:∀ᶠ q in 𝓝 p₀,F q=0→f₁ q=0∧f₂ q=0:=by
    filter_upwards[hTiny,hRoom₁,hRoom₂] with q hq hR₁' hR₂'
    intro hz
    obtain ⟨K,hK,hK0,hK₁,hK₂,hInv,J,β,hJ,hJK,hJ0,hMap,hAE,hConj⟩:=hq hz
    have hFix₁:=hRev₁ hK hK0 hK₁ hInv hR₁' hJ hJK hJ0 (hy₁.symm ▸ hMap)
      hAE (hy₁.symm ▸ hConj) (ρ₁ q) (fn_tanRestrict_eq hV₁ q)
    have hFix₂:=hRev₂ hK hK0 hK₂ hInv hR₂' hJ hJK hJ0 (hy₂.symm ▸ hMap)
      hAE (hy₂.symm ▸ hConj) (ρ₂ q) (fn_tanRestrict_eq hV₂ q)
    refine ⟨?_,?_⟩
    · change D₁.Ψ (ρ₁ q)=0
      rw[D₁.literal,hFix₁,sub_self,map_zero]
    · change D₂.Ψ (ρ₂ q)=0
      rw[D₂.literal,hFix₂,sub_self,map_zero]
  obtain ⟨u₁,hU₁,hU₁0,hU₁Eq⟩:=actual_banach_analytic_one_way_unit hF hf₁ hF0 hDF hDf₁
    (hInc.mono fun q hq hz=>(hq hz).1)
  obtain ⟨u₂,hU₂,hU₂0,hU₂Eq⟩:=actual_banach_analytic_one_way_unit hF hf₂ hF0 hDF hDf₂
    (hInc.mono fun q hq hz=>(hq hz).2)
  let u:=fun q=>u₂ q/u₁ q
  refine ⟨u,hU₂.div hU₁ hU₁0,div_ne_zero hU₂0 hU₁0,?_⟩
  filter_upwards[hU₁Eq,hU₂Eq,hU₁.continuousAt.eventually_ne hU₁0] with q h₁ h₂ hne
  change f₂ q = u q * f₁ q
  rw[h₁,h₂]
  dsimp[u]
  field_simp
  <;> ring
end GeneralMultibrot.ActualPrimitiveTinyClassOppositeScalarUnit
