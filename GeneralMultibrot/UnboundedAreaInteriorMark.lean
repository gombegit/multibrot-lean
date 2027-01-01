/- Actual old repelling vertex and its external ray across the entire
child component disk; no assumption of a large prior denominator. -/
module
public import GeneralMultibrot.ActualHyperbolicCycleRayMotion
public import GeneralMultibrot.UnboundedMovingMarkedLog
public import GeneralMultibrot.RationalRayLanding
public import GeneralMultibrot.UnboundedParameterChart
public import GeneralMultibrot.UnboundedCenterOmission
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.ActualOrbitHighRayMotion GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.UnboundedMovingMarkedLog GeneralMultibrot.UnboundedParameterChart
open GeneralMultibrot.UnboundedCenterOmission
namespace GeneralMultibrot.UnboundedAreaInteriorMark
set_option maxHeartbeats 1800000

theorem actual_old_interior_mark {d p k:ℕ}(hd:2≤d)(hk:2≤k){c:ℂ}
    (A:HyperbolicMultiplierChart d (p*k) c)
    {z:ℂ}(hz:ExactPeriodicPoint d A.center z p)(hRep:1<‖cycleMultiplier d A.center z p‖)
    {u:ℂ}(hu:‖u‖=1)(hU:u^(d^(p*k))=u)
    (hL:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) A.center u) (𝓝[>] (0:ℝ)) (𝓝 z)):
    ∃ W:ℂ→ℂ,AnalyticOnNhd ℂ W (ball 0 1)∧W 0=z∧
      (∀μ∈ball (0:ℂ) 1,ExactPeriodicPoint d (A.ψ μ) (W μ) p∧
        1<‖cycleMultiplier d (A.ψ μ) (W μ) p‖)∧
      ∀μ∈ball (0:ℂ) 1,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) (A.ψ μ) u) (𝓝[>] (0:ℝ)) (𝓝 (W μ)):=by
  let n:=p*k
  have hp:=hz.1
  have hn:0<n:=Nat.mul_pos hp (by omega)
  have hpN:p<n:=by dsimp[n];nlinarith
  have hz0:ExactPeriodicPoint d (A.ψ 0) z p:=A.ψ_zero.symm ▸ hz
  obtain ⟨W,hWa,hW0,hWP⟩:=actual_periodic_branch_on_component_chart hd A (mem_ball_self one_pos) hz0
  have hWR(μ:ℂ)(hμ:μ∈ball (0:ℂ) 1):1<‖cycleMultiplier d (A.ψ μ) (W μ) p‖:=
    old_cycle_repelling hd hpN (by
      have hCenter:A.center∈attractingPeriodLocus d n:=⟨0,A.center_exact,by rw [A.center_exact.multiplier_zero hd,norm_zero];norm_num⟩
      exact attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) A.center_mem hCenter (A.ψ_maps hμ)) (hWP μ hμ)
  obtain ⟨Z,M,hZa,hZ0,hPer,hMark,hRay⟩:=actual_hyperbolic_cycle_ray_motion hd A
  let Y:=fun μ=>M.H μ z
  have hYa:AnalyticOnNhd ℂ Y (ball 0 1):=(M.hol z).analyticOnNhd isOpen_ball
  have hY0:Y 0=z:=M.start z
  have huExp:exp ((arg u:ℂ)*I)=u:=by
    have h:=norm_mul_exp_arg_mul_I u
    rwa [hu,ofReal_one,one_mul] at h
  have hLog(a:ℂ)(t:ℝ):logRay d hd a ((t:ℂ)+(arg u:ℂ)*I)=
      rayPt (fun p=>globalChi d hd p.1 p.2) a u t:=by
    unfold logRay rayPt
    rw [Complex.exp_add,←Complex.ofReal_exp,huExp]
  have hYL(μ:ℂ)(hμ:μ∈ball (0:ℂ) 1):Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) (A.ψ μ) u)
      (𝓝[>] (0:ℝ)) (𝓝 (Y μ)):=by
    apply ((M.H μ).continuous.continuousAt.tendsto.comp hL).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h:=hRay μ hμ ((t:ℂ)+(arg u:ℂ)*I) (by simpa [add_re,mul_re] using ht)
    simpa only [Function.comp_apply,hLog] using h
  have hYP(μ:ℂ)(hμ:μ∈ball (0:ℂ) 1):orbitPoint d (A.ψ μ) (Y μ) n=Y μ:=by
    have hM:A.ψ μ∈multibrotSet d:=attracting_mem_multibrotSet hd (connectedComponentIn_subset _ _ (A.ψ_maps hμ))
    obtain ⟨w,hw,_,he⟩:=RationalRayLanding.periodic_ray_lands hd (globalChart d hd) hM hu hn hU
    have hEq:w=Y μ:=tendsto_nhds_unique he (hYL μ hμ)
    exact hEq ▸ hw
  have hWn(μ:ℂ)(hμ:μ∈ball (0:ℂ) 1):orbitPoint d (A.ψ μ) (W μ) n=W μ:=
    (show IsPeriodicPt (criticalIter d (A.ψ μ)) p (W μ) from (hWP μ hμ).periodic.2).mul_const k
  have hNe:cycleMultiplier d (A.ψ 0) z n≠1:=by
    have hR:1<‖cycleMultiplier d (A.ψ 0) z n‖:=by
      rw [A.ψ_zero,cycleMultiplier_multiple hz.periodic,norm_pow]
      exact one_lt_pow₀ hRep (by omega)
    intro h;rw [h,norm_one] at hR;exact (lt_irrefl _ hR)
  have hEq:EqOn Y W (ball 0 1):=by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hYa hWa (convex_ball _ _).isPreconnected (mem_ball_self one_pos)
    have hP:=((A.ψ_analytic 0 (mem_ball_self one_pos)).continuousAt.tendsto.prodMk_nhds
      ((hYa 0 (mem_ball_self one_pos)).continuousAt.tendsto.prodMk_nhds (hWa 0 (mem_ball_self one_pos)).continuousAt.tendsto))
    rw [hY0,hW0] at hP
    filter_upwards [hP.eventually (simplePeriodic_unique_near hNe),isOpen_ball.mem_nhds (mem_ball_self one_pos)] with μ he hμ
    exact he (hYP μ hμ) (hWn μ hμ)
  exact ⟨W,hWa,hW0,fun μ hμ=>⟨hWP μ hμ,hWR μ hμ⟩,fun μ hμ=>hEq hμ ▸ hYL μ hμ⟩
end GeneralMultibrot.UnboundedAreaInteriorMark
