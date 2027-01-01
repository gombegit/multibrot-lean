/- The continuous logarithm calibrated by the principal slope,
now in the literal physical/model Böttcher coordinates of a
globally extended genuine hybrid homeomorphism. -/
module
public import GeneralMultibrot.ActualB13ContinuousExteriorCommonLog
public import GeneralMultibrot.ActualCanonicalExteriorPair
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RigidityExteriorNormalization GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualCanonicalExteriorPair
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1900000

theorem actual_hybrid_common_exterior_log {d:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d)(ha:a∈multibrotSet d)
    {K:Set ℂ}(hK:K⊆filledJuliaSet d c)(J:ℂ≃ₜℂ)(hImg:J '' K=filledJuliaSet d a)
    {α:ℂ}(hα:α≠0)(hInf:Tendsto (fun z:ℂ=>J z/z) (cobounded ℂ) (𝓝 α)):
    ∃L:ℂ→ℂ,∃b:ℂ,ContinuousOn L exteriorLogHalf∧
      (∀z∈exteriorLogHalf,exp (L z)=globalPhi d hd a (J (globalChi d hd c (exp z))))∧
      (∀z∈exteriorLogHalf,L (z+2*(Real.pi:ℂ)*I)=L z+2*(Real.pi:ℂ)*I)∧
      (∀z∈exteriorLogHalf,0<(L z).re)∧
      Tendsto (fun z=>L z-z) (comap re atTop) (𝓝 b):=by
  let G:=actual_global_exterior_pair hd hc
  let A:=actual_global_exterior_pair hd ha
  let X:ℂ→ℂ:=fun z=>globalChi d hd c (exp z)
  let Y:ℂ→ℂ:=J∘X
  let F:ℂ→ℂ:=fun z=>globalPhi d hd a (Y z)
  have hE(z:ℂ)(hz:z∈exteriorLogHalf):exp z∈exterior:=by
    change 1<‖exp z‖
    rw[norm_exp,Real.one_lt_exp_iff]
    exact hz
  have hX(z:ℂ)(hz:z∈exteriorLogHalf):X z∈(filledJuliaSet d c)ᶜ:=G.phi_maps (hE z hz)
  have hY:MapsTo Y exteriorLogHalf (filledJuliaSet d a)ᶜ:=by
    intro z hz hz'
    obtain ⟨w,hw,he⟩:=(hImg.symm ▸ hz' : Y z∈J '' K)
    exact hX z hz (J.injective he ▸ hK hw)
  have hFc:ContinuousOn F exteriorLogHalf:=A.theta_diff.continuousOn.comp
    (J.continuous.comp_continuousOn (G.phi_diff.continuousOn.comp
      continuous_exp.continuousOn hE)) hY
  have hNorm(z:ℂ)(hz:z∈exteriorLogHalf):1<‖F z‖:=A.theta_maps (hY hz)
  have hPeriod:∀z∈exteriorLogHalf,F (z+2*(Real.pi:ℂ)*I)=F z:=by
    intro z hz
    have he:exp (2*(Real.pi:ℂ)*I)=1:=exp_eq_one_iff.2 ⟨1,by ring⟩
    simp only[F,Y,X,Function.comp_def,exp_add,he,mul_one]
  have hEt:Tendsto exp (comap re atTop) (cobounded ℂ):=by
    rw[←tendsto_norm_atTop_iff_cobounded]
    exact (Real.tendsto_exp_atTop.comp tendsto_comap).congr
      (fun z=>(norm_exp z).symm)
  have hXt:Tendsto X (comap re atTop) (cobounded ℂ):=G.phi_far.comp hEt
  have hYt:Tendsto Y (comap re atTop) (cobounded ℂ):=(tendsto_homeomorph_cobounded J).comp hXt
  have hXR:Tendsto (fun z=>X z/exp z) (comap re atTop) (𝓝 1):=by
    have HH:=(globalChi_principal_normalization d hd hc).mul
      (show Tendsto (fun z:ℂ=>z⁻¹) (cobounded ℂ) (𝓝 0) from tendsto_inv₀_cobounded)
    have H':Tendsto (fun z:ℂ=>1+(globalChi d hd c z-z)*z⁻¹) (cobounded ℂ) (𝓝 1):=by
      simpa using HH.const_add 1
    have HR:Tendsto (fun z=>globalChi d hd c z/z) (cobounded ℂ) (𝓝 1):=by
      refine H'.congr' ?_
      filter_upwards[eventually_ne_zero_cobounded] with z hz
      field_simp
      <;> ring
    exact HR.comp hEt
  have hRatio:Tendsto (fun z=>F z/exp z) (comap re atTop) (𝓝 α):=by
    have HH:=((global_ratio_normalization d hd a).comp hYt).mul (hInf.comp hXt)
    have H':=HH.mul hXR
    rw[one_mul,mul_one] at H'
    refine H'.congr' ?_
    filter_upwards[hXt.eventually eventually_ne_zero_cobounded,hYt.eventually eventually_ne_zero_cobounded]
      with z hz hz'
    change globalPhi d hd a (Y z)/Y z*(J (X z)/X z)*(X z/exp z)=F z/exp z
    change Y z≠0 at hz'
    change X z≠0 at hz
    have he:Y z=J (X z):=rfl
    rw[←he]
    dsimp only[F]
    field_simp
  obtain ⟨L,b,hL,hExp,hDeck,hFar⟩:=actual_continuous_exterior_common_log hFc
    (fun z hz=>norm_ne_zero_iff.1 (zero_lt_one.trans (hNorm z hz)).ne') hPeriod hα hRatio
  refine ⟨L,b,hL,hExp,hDeck,?_,hFar⟩
  intro z hz
  have H:=hNorm z hz
  rw[←hExp z hz,norm_exp,Real.one_lt_exp_iff] at H
  exact H

end GeneralMultibrot.ActualNormalizedFilledEnd
