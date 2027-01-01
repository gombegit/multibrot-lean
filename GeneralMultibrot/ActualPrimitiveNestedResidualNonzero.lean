/- Abstract nested retraction transversality. This does not assert a
dynamical projector exists or has the required identities. Rather,
once those exact identities and a nontrivial analytic physical germ
direction have been independently constructed, zero derivative of
the smaller residual is impossible. No density of the restriction
from the larger Banach space is required. -/
module
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped NNReal
namespace GeneralMultibrot.ActualPrimitiveNestedResidualNonzero
set_option maxHeartbeats 1700000
variable {F G:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The exact two nested projector identities are evaluated on one
actual analytic germ direction. Here u(t)=ρ(q(t)), v(t)=P_y(q(t)),
τ is the true injective restriction from the middle to inner disk,
and R is the smaller residual. Analytic nontriviality of u-v is
a separate necessary hypothesis: the theorem does not manufacture it. -/
theorem actual_nested_residual_derivative_nonzero_of_curve
    {p:F}{u v:ℂ→F}{R:F→G}(τ:F→L[ℂ]G)(hτ:Injective τ)
    (hR:AnalyticAt ℂ R p)
    (hu:Tendsto u (𝓝 (0:ℂ)) (𝓝 p))(hv:Tendsto v (𝓝 (0:ℂ)) (𝓝 p))
    (hCurve:AnalyticAt ℂ (fun t=>u t-v t) 0)
    (hNon:¬∀ᶠ t:ℂ in 𝓝 0,u t-v t=0)
    (hComp:∀ᶠ t:ℂ in 𝓝 0,R (u t)=τ (u t-v t))
    (hRet:∀ᶠ t:ℂ in 𝓝 0,R (v t)=0):
    fderiv ℂ R p≠0:=by
  let B(t:ℂ):F:=u t-v t
  have hAn:AnalyticAt ℂ B 0:=hCurve
  have hOrd:analyticOrderAt B 0≠⊤:=fun h=>hNon (analyticOrderAt_eq_top.1 h)
  obtain ⟨w,hw,hw0,hFactor⟩:=hAn.analyticOrderAt_ne_top.1 hOrd
  let n:=analyticOrderNatAt B 0
  have hWτ:τ (w 0)≠0:=fun he=>hw0 (hτ (he.trans (map_zero τ).symm))
  have hWpos:0<‖w 0‖:=norm_pos_iff.2 hw0
  have hτpos:0<‖τ (w 0)‖:=norm_pos_iff.2 hWτ
  let ε:ℝ≥0:=⟨‖τ (w 0)‖/(2*‖w 0‖),by positivity⟩
  have hε:0<(ε:ℝ):=by
    dsimp [ε]
    exact div_pos hτpos (mul_pos (by norm_num) hWpos)
  intro hZero
  have hStrict:HasStrictFDerivAt R (0:F→L[ℂ]G) p:=hZero ▸ hR.hasStrictFDerivAt
  obtain ⟨S,hS,hLip⟩:=hStrict.exists_lipschitzOnWith_of_nnNorm_lt ε (by simpa using hε)
  have hDiff:∀ᶠ t:ℂ in 𝓝 0,‖τ (B t)‖≤(ε:ℝ)*‖B t‖:=by
    filter_upwards[hu.eventually hS,hv.eventually hS,hComp,hRet] with t htU htV htC htR
    have he:‖R (u t)-R (v t)‖≤(ε:ℝ)*‖u t-v t‖:=
      lipschitzOnWith_iff_norm_sub_le.1 hLip htU htV
    rw[htC,htR,sub_zero] at he
    exact he
  have hWbound:∀ᶠ t:ℂ in 𝓝[≠] 0,‖τ (w t)‖≤(ε:ℝ)*‖w t‖:=by
    filter_upwards[hDiff.filter_mono nhdsWithin_le_nhds,
      hFactor.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hfac hne
    change t≠0 at hne
    have htpos:0<‖t‖^n:=pow_pos (norm_pos_iff.2 hne) _
    change B t=(t-0)^n • w t at hfac
    rw[sub_zero] at hfac
    simp only [hfac,map_smul,norm_smul,norm_pow] at ht
    have hMul:‖t‖^n * ‖τ (w t)‖ ≤ ‖t‖^n * ((ε:ℝ) * ‖w t‖):=by
      calc
        ‖t‖^n * ‖τ (w t)‖ ≤ (ε:ℝ) * (‖t‖^n * ‖w t‖) := ht
        _ = ‖t‖^n * ((ε:ℝ) * ‖w t‖) := by ring
    exact (mul_le_mul_iff_right₀ htpos).1 hMul
  have hWLim:Tendsto w (𝓝[≠] (0:ℂ)) (𝓝 (w 0)):=
    hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hτLim:Tendsto (fun t=>‖τ (w t)‖) (𝓝[≠] (0:ℂ)) (𝓝 ‖τ (w 0)‖):=
    (τ.continuous.continuousAt.tendsto.comp hWLim).norm
  have hBound:‖τ (w 0)‖≤(ε:ℝ)*‖w 0‖:=
    le_of_tendsto_of_tendsto hτLim (hWLim.norm.const_mul (ε:ℝ)) hWbound
  have hHalf:(ε:ℝ)*‖w 0‖=‖τ (w 0)‖/2:=by
    change (‖τ (w 0)‖ / (2 * ‖w 0‖)) * ‖w 0‖ = ‖τ (w 0)‖ / 2
    field_simp [hWpos.ne'] <;> ring
  rw[hHalf] at hBound
  linarith

end GeneralMultibrot.ActualPrimitiveNestedResidualNonzero
