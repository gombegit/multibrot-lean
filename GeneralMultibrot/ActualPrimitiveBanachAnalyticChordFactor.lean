/- Analytic integral factorization for an entire Banach germ, not a
single parameter curve. Integral of the true Fréchet derivative along
the real chord gives an analytic parameter map by the existing
parametric-path integral theorem. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingCauchyAnalytic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Interval
open GeneralMultibrot.ActualPrimitiveMovingCauchyAnalytic
namespace GeneralMultibrot.ActualPrimitiveBanachAnalyticChordFactor
set_option autoImplicit false
set_option maxHeartbeats 4500000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]

theorem actual_banach_analytic_chord_factor {p:E}{F:E→ℂ}
    (hF:AnalyticAt ℂ F p){σ:E→ℂ}(hσ:AnalyticAt ℂ σ p)(hσ0:σ p=0)
    (v:E):
    ∃L:E→ℂ,AnalyticAt ℂ L p∧L p=fderiv ℂ F p v∧
      ∀ᶠ x in 𝓝 p,F (x+σ x•v)-F x=σ x*L x:=by
  let S:(E × ℂ) → E:=fun q=>q.1+(q.2*σ q.1)•v
  let O:Set (E × ℂ):={q|AnalyticAt ℂ σ q.1∧AnalyticAt ℂ F (S q)}
  let D:(E × ℂ) → ℂ:=fun q=>fderiv ℂ F (S q) v
  have hD:AnalyticOnNhd ℂ D O:=by
    intro q hq
    have hS:AnalyticAt ℂ S q:=analyticAt_fst.add
      ((analyticAt_snd.mul (hq.1.comp analyticAt_fst)).smul analyticAt_const)
    exact ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (hq.2.fderiv.comp hS)
  have hFit:∀ᶠ x in 𝓝 p,∀t∈Icc (0:ℝ) 1,(x,(t:ℂ))∈O:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have h1:Tendsto (fun u:E × ℝ=>σ u.1) (𝓝 p×ˢ𝓝 t) (𝓝 0):=
      hσ0 ▸ (hσ.continuousAt.tendsto.comp tendsto_fst)
    have h2:Tendsto (fun u:E × ℝ=>(u.2:ℂ)) (𝓝 p×ˢ𝓝 t) (𝓝 (t:ℂ)):=
      Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_snd
    have hS:Tendsto (fun u:E × ℝ=>S (u.1,(u.2:ℂ))) (𝓝 p×ˢ𝓝 t) (𝓝 p):=by
      simpa[S] using (tendsto_fst.add ((h2.mul h1).smul tendsto_const_nhds) :
        Tendsto (fun u:E × ℝ=>u.1+((u.2:ℂ)*σ u.1)•v) (𝓝 p×ˢ𝓝 t) (𝓝 (p+((t:ℂ)*0)•v)))
    rw[nhds_prod_eq]
    exact (tendsto_fst.eventually hσ.eventually_analyticAt).and (hS.eventually hF.eventually_analyticAt)
  obtain ⟨r,hr,hV⟩:=Metric.mem_nhds_iff.1 hFit
  let V:=ball p r
  let L:E→ℂ:=fun x=>∫ t in (0:ℝ)..1,D (x,(t:ℂ))
  have hLa:AnalyticOnNhd ℂ L V:=by
    simpa[L] using actual_parametric_path_integral isOpen_ball hD (by norm_num:(0:ℝ)≤1)
      (fun t:ℝ=>(t:ℂ)) (fun _=> (1:ℂ))
      Complex.continuous_ofReal.continuousOn continuousOn_const
      (fun x hx t ht=>hV hx t ht)
  have hLp:L p=fderiv ℂ F p v:=by
    simp[L,D,S,hσ0]
  refine ⟨L,hLa p (mem_ball_self hr),hLp,?_⟩
  filter_upwards[ball_mem_nhds p hr] with x hx
  let γ:ℝ→E:=fun t=>S (x,(t:ℂ))
  letI : NormedSpace ℝ E:=NormedSpace.restrictScalars ℝ ℂ E
  have hDγ:∀t:ℝ,HasDerivAt γ (σ x•v) t:=by
    intro t
    have he:γ=(fun t:ℝ=>x+t•(σ x•v)):=by
      funext t
      dsimp[γ,S]
      congr 1
      change ((t:ℂ)*σ x) • v = (t:ℂ) • (σ x • v)
      rw[mul_smul]
    rw[he]
    simpa only[id_eq,one_smul] using ((hasDerivAt_id t).smul_const (σ x•v)).const_add x
  have hDer:∀t∈uIcc (0:ℝ) 1,
      HasDerivAt (F∘γ) (σ x*D (x,(t:ℂ))) t:=by
    intro t ht
    have ht':t∈Icc (0:ℝ) 1:=by rwa[uIcc_of_le (by norm_num:(0:ℝ)≤1)] at ht
    have hA:AnalyticAt ℂ F (γ t):=(hV hx t ht').2
    have he:=((hA.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hDγ t))
    simpa[D,γ,smul_eq_mul] using he
  have hDC:ContinuousOn (fun t:ℝ=>D (x,(t:ℂ))) (uIcc (0:ℝ) 1):=by
    apply hD.continuousOn.comp
      (continuous_const.prodMk Complex.continuous_ofReal).continuousOn
    intro t ht
    exact hV hx t (by rwa[uIcc_of_le (by norm_num:(0:ℝ)≤1)] at ht)
  have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt hDer
    (hDC.const_mul (σ x)).intervalIntegrable
  rw[intervalIntegral.integral_const_mul] at hFTC
  simpa[L,γ,S,Function.comp_def] using hFTC.symm

end GeneralMultibrot.ActualPrimitiveBanachAnalyticChordFactor
