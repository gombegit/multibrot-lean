/-
Actual simple parent branch identical to the local multiplier
logarithm throughout a uniform inward child disk cap. A single
physical contact match near the attachment fixes the identity on the
whole connected cap; no uniform local extension of the branch is
postulated.
-/
module
public import GeneralMultibrot.UnboundedCenterOmission

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedParameterChart GeneralMultibrot.UnboundedCenterOmission
namespace GeneralMultibrot.UnboundedCenterCapMarkIdentity
set_option maxHeartbeats 2200000

theorem actual_positive_child_cap_mark_identity {d p n k:ℕ} (hd:2≤d)
    {c r ξ:ℂ} (A:HyperbolicMultiplierChart d n c)
    {Y γ P Z:ℂ→ℂ}
    (hY:AnalyticOnNhd ℂ Y (ball 0 1))
    (hYper:∀w∈ball (0:ℂ) 1,ExactPeriodicPoint d (A.ψ w) (Y w) p)
    (hγ:AnalyticAt ℂ γ r) (hγF:∀ᶠ a in 𝓝 r,orbitPoint d a (γ a) p=γ a)
    {η β s:ℝ} (hη:0<η) (hβ:0<β) (hs:0<s)
    (hP:AnalyticOnNhd ℂ P (ball 1 η)) (hZ:AnalyticOnNhd ℂ Z (ball 1 η))
    (hβpow:∀w∈ball (1:ℂ) β,w^(d-1)∈ball 1 η)
    (hPEq:EqOn (fun w:ℂ=>P (w^(d-1))) A.ψ (ball 1 s∩ball 0 1))
    (hLocal:∀ᶠ μ in 𝓝 (1:ℂ),cycleMultiplier d (P μ) (γ (P μ)) p=ξ*exp (Z μ/(k:ℂ)^2))
    {ι:Type*} {𝒰:Ultrafilter ι} {w a:ι→ℂ}
    (hw:Tendsto w 𝒰 (𝓝 1)) (ha:Tendsto a 𝒰 (𝓝 r))
    (hMatch:∀ᶠ t in 𝒰,w t∈ball (0:ℂ) 1 ∧ A.ψ (w t)=a t ∧ Y (w t)=γ (a t)):
    EqOn (fun w=>cycleMultiplier d (A.ψ w) (Y w) p)
      (fun w=>ξ*exp (Z (w^(d-1))/(k:ℂ)^2)) (ball 1 β∩ball 0 1):=by
  let V:=ball (1:ℂ) β∩ball 0 1
  have hV:Convex ℝ V:=(convex_ball _ _).inter (convex_ball _ _)
  let g:=fun w=>cycleMultiplier d (A.ψ w) (Y w) p
  let f:=fun w=>ξ*exp (Z (w^(d-1))/(k:ℂ)^2)
  have hg:AnalyticOnNhd ℂ g V:=fun w hw=>AnalyticAt.comp_of_eq
    (g:=fun v:ℂ × ℂ=>cycleMultiplier d v.1 v.2 p) (analyticAt_cycleMultiplier_joint d p (A.ψ w,Y w))
    ((A.ψ_analytic w hw.2).prod (hY w hw.2)) rfl
  have hf:AnalyticOnNhd ℂ f V:=by
    intro w hw
    have hPow:AnalyticAt ℂ (fun z:ℂ=>z^(d-1)) w:=analyticAt_id.fun_pow _
    have hh:AnalyticAt ℂ (fun u:ℂ=>Z (u^(d-1))) w :=
      AnalyticAt.comp_of_eq (g:=Z) (hZ (w^(d-1)) (hβpow w hw.1)) hPow rfl
    have hdv:AnalyticAt ℂ (fun u:ℂ=>Z (u^(d-1))/(k:ℂ)^2) w:=hh.div_const
    exact analyticAt_const.mul hdv.cexp
  obtain ⟨Oγ,hOg,hOgo,hOr⟩:=_root_.eventually_nhds_iff.mp (hγ.eventually_analyticAt.and hγF)
  obtain ⟨Oμ,hOμ,hOμo,hOμ1⟩:=_root_.eventually_nhds_iff.mp hLocal
  have hPowT:Tendsto (fun t=>w t^(d-1)) 𝒰 (𝓝 1):=by simpa using hw.pow (d-1)
  have hwβ:∀ᶠ t in 𝒰,w t∈ball (1:ℂ) β:=hw.eventually (ball_mem_nhds _ hβ)
  have hws:∀ᶠ t in 𝒰,w t∈ball (1:ℂ) s:=hw.eventually (ball_mem_nhds _ hs)
  obtain ⟨t,⟨⟨⟨hM,hwβ'⟩,hws'⟩,haO⟩,hwO⟩:=
    ((((hMatch.and hwβ).and hws).and (ha.eventually (hOgo.mem_nhds hOr))).and
      (hPowT.eventually (hOμo.mem_nhds hOμ1))).exists
  let w₀:=w t
  have hw₀V:w₀∈V:=⟨hwβ',hM.1⟩
  have hψ0:A.ψ w₀=a t:=hM.2.1
  have hY0:Y w₀=γ (a t):=hM.2.2
  have hAt:AnalyticAt ℂ γ (A.ψ w₀):=hψ0.symm ▸ (hOg (a t) haO).1
  have hψT:Tendsto A.ψ (𝓝 w₀) (𝓝 (a t)):=hψ0 ▸ (A.ψ_analytic _ hM.1).continuousAt.tendsto
  have hγT:Tendsto (fun w=>γ (A.ψ w)) (𝓝 w₀) (𝓝 (Y w₀)):=hY0.symm ▸
    ((hOg (a t) haO).1.continuousAt.tendsto.comp hψT)
  have hMne:cycleMultiplier d (A.ψ w₀) (Y w₀) p≠1:=by
    intro he
    exact no_unit_multiplier_on_hyperbolic hd (connectedComponentIn_subset _ _ (A.ψ_maps hM.1))
      (hYper w₀ hM.1).periodic (by rw [he,norm_one])
  have hLoc:∀ᶠ u in 𝓝 w₀,orbitPoint d (A.ψ u) (Y u) p=Y u→
      orbitPoint d (A.ψ u) (γ (A.ψ u)) p=γ (A.ψ u)→Y u=γ (A.ψ u):=
    ((A.ψ_analytic _ hM.1).continuousAt.tendsto.prodMk_nhds
      ((hY _ hM.1).continuousAt.tendsto.prodMk_nhds hγT)).eventually (simplePeriodic_unique_near hMne)
  have hEq:∀ᶠ u in 𝓝 w₀,Y u=γ (A.ψ u):=by
    filter_upwards [hLoc,isOpen_ball.eventually_mem hM.1,hψT.eventually (hOgo.mem_nhds haO)] with u hu huB huG
    exact hu (hYper u huB).periodic.2 (hOg _ huG).2
  have hμT:Tendsto (fun u:ℂ=>u^(d-1)) (𝓝 w₀) (𝓝 (w₀^(d-1))) :=
    (continuous_id.pow _).continuousAt.tendsto
  have hGF:g=ᶠ[𝓝 w₀] f:=by
    filter_upwards [hEq,isOpen_ball.eventually_mem hws',isOpen_ball.eventually_mem hM.1,
      hμT.eventually (hOμo.mem_nhds hwO)] with u hu huS huB huμ
    unfold g f
    rw [hu,←hPEq ⟨huS,huB⟩]
    exact hOμ _ huμ
  exact hg.eqOn_of_preconnected_of_eventuallyEq hf hV.isPreconnected hw₀V hGF

end GeneralMultibrot.UnboundedCenterCapMarkIdentity
