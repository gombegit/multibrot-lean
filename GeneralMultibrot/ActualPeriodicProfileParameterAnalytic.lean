/-
At each fixed positive height the genuine allowed periodic external
ray profile is holomorphic in the parameter, even below its critical
Green height. Raise the height through a finite true return, use the
actual high-coordinate holomorphic inverse, and pull it back with
the genuine regular polynomial parameter-target inverse germ.
-/
module
public import GeneralMultibrot.ActualPeriodicLandingJointEndpoint
public import GeneralMultibrot.ActualEscapingRayStep
public import GeneralMultibrot.ActualRootRayLogHeight
public import GeneralMultibrot.ActualLogRayAnalytic
public import GeneralMultibrot.MovingOrbitInverse

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualEscapingRayStep GeneralMultibrot.ActualLogRayAnalytic
open GeneralMultibrot.ActualMotionQuasisymmetry GeneralMultibrot.MovingOrbitInverse
open GeneralMultibrot.PeriodicParameterExclusion
namespace GeneralMultibrot.ActualPeriodicProfileParameterAnalytic
set_option maxHeartbeats 2000000

theorem analytic_actual_periodic_profile_height {d n:ℕ}(hd:2≤d)(hn:0<n)
    {u:ℂ}(hu:‖u‖=1)(hP:u^(d^n)=u)
    {U:Set ℂ}(hUo:IsOpen U)
    (hAllowed:∀c∈U,PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c u)
    {t:ℝ}(ht:0<t):
    AnalyticOnNhd ℂ (fun c=>actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u n t) U:=by
  let φ:=fun p:ℂ × ℂ=>globalPhi d hd p.1 p.2
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let R:ℂ→ℂ:=fun c=>actualPeriodicRay d χ c u n t
  have hR:ContinuousOn R U:=by
    apply continuousOn_iff_continuous_domRestrict.2
    apply continuous_iff_continuousAt.2
    intro c
    have h:=actualPeriodicRay_joint_continuousAt_subtype hd (globalChart d hd) hu hn hP hAllowed (c₀:=c) ht
    exact ContinuousAt.comp (f:=fun z:U=>(z,t))
      (g:=fun v:U×ℝ=>actualPeriodicRay d χ v.1 u n v.2) (x:=c) h
      (continuous_id.prodMk continuous_const).continuousAt
  intro c₀ hc₀
  let z₀:=R c₀
  obtain ⟨i,hi⟩:=pow_unbounded_of_one_lt (greenPotential d c₀ 0/t)
    (by exact_mod_cast (show 1<d by omega):1<(d:ℝ))
  let T:ℝ:=(d:ℝ)^i*t
  let v:=u^(d^i)
  have hT:0<T:=by dsimp [T];positivity
  have hv:‖v‖=1:=by simp [v,norm_pow,hu]
  have hHigh:greenPotential d c₀ 0<T:=by simpa [T] using (div_lt_iff₀ ht).1 hi
  let Y:ℂ→ℂ:=fun c=>rayPt χ c v T
  let V: Set ℂ:= U∩{c|greenPotential d c 0<T}
  have hVo:IsOpen V:=hUo.inter (isOpen_lt ((continuous_greenPotential d hd).comp (continuous_id.prodMk continuous_const)) continuous_const)
  have hV:c₀∈V:=⟨hc₀,hHigh⟩
  have hYa:AnalyticAt ℂ Y c₀:=by
    have h:=logRay_analyticAt_of_analyticOn hd hVo (c:=id) (ζ:=fun _=>actualRayLog v T)
      differentiableOn_id (differentiableOn_const (actualRayLog v T)) (fun c hc=>by rw [actualRayLog_re];exact hc.2) hV
    exact h.congr (Eventually.of_forall fun c=>(actual_rayPt_logRay hd hv c T).symm)
  have hEq(c:ℂ)(hc:c∈V):orbitPoint d c (R c) i=Y c:=by
    dsimp [R,Y]
    rw [actualPeriodicRay_step_iterate hd (globalChart d hd) hu hn hP (hAllowed c hc.1) ht i]
    exact actualPeriodicRay_eq_high hd (globalChart d hd) hv hn (phasePeriod_pow hP i) (phaseAllowed_pow (hAllowed c hc.1) i) hc.2
  have hReg:cycleMultiplier d c₀ z₀ i≠0:=by
    intro he
    obtain ⟨j,hj,hzero⟩:=(cycleMultiplier_eq_zero_iff hd c₀ z₀ i).1 he
    let w:=u^(d^j)
    let H:ℝ:=(d:ℝ)^j*t
    have hw:‖w‖=1:=by simp [w,norm_pow,hu]
    have hH:0<H:=by dsimp [H];positivity
    have heq:=actualPeriodicRay_step_iterate hd (globalChart d hd) hu hn hP (hAllowed c₀ hc₀) ht j
    change orbitPoint d c₀ z₀ j=actualPeriodicRay d χ c₀ w n H at heq
    rw [hzero] at heq
    by_cases hM:c₀∈multibrotSet d
    · have hG:=actualPeriodicRay_green hd (globalChart d hd) hw hn (phasePeriod_pow hP j)
        (phaseAllowed_pow (hAllowed c₀ hc₀) j) hH
      rw [←heq,greenPotential_zero_of_mem hd hM] at hG
      exact hH.ne' hG.symm
    · exact actualPeriodicRay_avoids_critical hd (globalChart d hd) hM hw hn (phasePeriod_pow hP j)
        (phaseAllowed_pow (hAllowed c₀ hc₀) j) hH heq.symm
  obtain ⟨G,hG0,hGa,hG⟩:=exists_analytic_moving_inverse hReg
  have hEnd:orbitPoint d c₀ z₀ i=Y c₀:=hEq c₀ hV
  rw [hEnd] at hG0 hGa hG
  let S:ℂ→ℂ:=fun c=>G (c,Y c)
  have hPair:AnalyticAt ℂ (fun c:ℂ=>(c,Y c)) c₀:=analyticAt_id.prod hYa
  have hSa:AnalyticAt ℂ S c₀:=AnalyticAt.comp (f:=fun c:ℂ=>(c,Y c)) hGa hPair
  have hS0:S c₀=z₀:=hG0
  have hSc:ContinuousAt S c₀:=hSa.continuousAt
  have hRc:ContinuousAt R c₀:=hR.continuousAt (hUo.mem_nhds hc₀)
  obtain ⟨η,hη,r,hr,hInj⟩:=moving_orbit_locally_injective hReg
  have hEv:R=ᶠ[𝓝 c₀] S:=by
    have hp:=((continuousAt_id.prodMk hYa.continuousAt).tendsto.eventually hG)
    have hrR:∀ᶠ c in 𝓝 c₀,R c∈ball z₀ r:=hRc.tendsto.eventually (ball_mem_nhds z₀ hr)
    have hrS:∀ᶠ c in 𝓝 c₀,S c∈ball z₀ r:=hSc.tendsto.eventually (hS0.symm ▸ ball_mem_nhds z₀ hr)
    filter_upwards [hp,hrR,hrS,ball_mem_nhds c₀ hη,hVo.mem_nhds hV] with c hc hRr hSr hηc hVc
    exact hInj c hηc (ball_subset_closedBall hRr) (ball_subset_closedBall hSr) ((hEq c hVc).trans hc.symm)
  exact hSa.congr hEv.symm

end GeneralMultibrot.ActualPeriodicProfileParameterAnalytic
