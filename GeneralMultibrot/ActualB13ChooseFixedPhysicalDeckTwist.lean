/- The calibrated physical exterior twist requires no extra
chart hypothesis: extend the actual genuine high Böttcher
inverse holomorphically at infinity by the checked global QC
analytic-germ extension, and use exactly that chart. -/
module
public import GeneralMultibrot.ActualB13FixedPhysicalExteriorDeckTwist
public import GeneralMultibrot.ActualB13ExteriorQCFragment
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualCanonicalExteriorPair GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

theorem actual_choose_fixed_physical_deck_twist {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {Extra:Set ℂ}(hExtra:IsCompact Extra):
    ∃r R:ℝ,1<r∧r<R∧∀k:ℤ,
      ∃T:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic T β∧
      EqOn T id (filledJuliaSet d c∪Extra)∧
      ∃M:ℂ→ℂ,Continuous M∧(∀z,(M z).re=z.re)∧
        (∀z:ℂ,0<z.re→T (globalChi d hd c (exp z))=globalChi d hd c (exp (M z)))∧
        (∀z,‖exp z‖≤r→M z=z-(k:ℂ)*angularDeck)∧
        (∀z,R≤‖exp z‖→M z=z):=by
  let E:=actual_global_exterior_pair hd hc
  have hs:{z:ℂ|(2:ℝ)<‖z‖}⊆exterior:=by
    intro z hz
    change 1<‖z‖
    exact (show (1:ℝ)<2 from one_lt_two).trans hz
  have hD:DifferentiableOn ℂ (globalChi d hd c) {z:ℂ|(2:ℝ)<‖z‖}:=E.phi_diff.mono hs
  have hI:InjOn (globalChi d hd c) {z:ℂ|(2:ℝ)<‖z‖}:=by
    intro z hz w hw he
    have H:=congrArg (globalPhi d hd c) he
    rwa[E.left _ (hs hz),E.left _ (hs hw)] at H
  have hN(z:ℂ)(hz:(2:ℝ)<‖z‖):globalChi d hd c z≠0:=by
    intro he
    exact E.phi_maps (hs hz) (he.symm ▸ hc)
  have hRatio:Tendsto (fun z:ℂ=>globalChi d hd c z/z) (cobounded ℂ) (𝓝 1):=by
    have h:=(globalChi_principal_normalization d hd hc).mul
      (show Tendsto (fun z:ℂ=>z⁻¹) (cobounded ℂ) (𝓝 0) from tendsto_inv₀_cobounded)
    have H:Tendsto (fun z:ℂ=>1+(globalChi d hd c z-z)*z⁻¹) (cobounded ℂ) (𝓝 1):=by
      simpa using h.const_add 1
    refine H.congr' ?_
    filter_upwards [Bornology.eventually_ne_cobounded (0:ℂ)] with z hz
    field_simp [hz]
    <;> ring
  obtain ⟨X,β,hX,Q,hQ,hχ⟩:=actual_analytic_exterior_QC_extension (R:=2) (by norm_num) hD hI hN one_ne_zero hRatio
  let Xh:=hX.1.1.homeomorph X
  exact actual_fixed_physical_exterior_deck_twist hd hc Xh hX hχ hExtra

end GeneralMultibrot.ActualNormalizedFilledEnd
