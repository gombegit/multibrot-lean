/- Filled normalized-chart local mark graphs. An inactive primitive
co-root is crossed in the multiplier variable; only the actual satellite
root can drop the exact period. -/
module
public import GeneralMultibrot.UnboundedInactiveCorootGerm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedParameterChart GeneralMultibrot.UnboundedMarkedMultiplierCover
open GeneralMultibrot.UnboundedMovingGoodMark GeneralMultibrot.UnboundedInactiveCorootGerm
namespace GeneralMultibrot.UnboundedFilledMarkLocal
set_option maxHeartbeats 2000000

def GoodLocus (d n:ℕ)(Ψ:ℂ→ℂ)(U:Set ℂ):Set (ℂ × ℂ):=
  {v| v.1∈U∧GoodMark d n Ψ v.1 v.2}

lemma simple_local_graph {d n:ℕ}{Ψ:ℂ→ℂ}{x z:ℂ}
    (hΨ:AnalyticAt ℂ Ψ x)(hz:ExactPeriodicPoint d (Ψ x) z n)
    (hm:cycleMultiplier d (Ψ x) z n≠1):
    ∃ G:ℂ→ℂ,G x=z∧AnalyticAt ℂ G x∧
      (∀ᶠ w in 𝓝 x,ExactPeriodicPoint d (Ψ w) (G w) n)∧
      (∀ᶠ v : ℂ × ℂ in 𝓝 (x,z),orbitPoint d (Ψ v.1) v.2 n=v.2→v.2=G v.1):=by
  obtain ⟨γ,hγ0,hγ,hfix⟩:=exists_analytic_periodic_branch hz.periodic.2 hm
  let G:=γ∘Ψ
  have hG0:G x=z:=hγ0
  have hG:AnalyticAt ℂ G x:=hγ.comp hΨ
  have hPer:∀ᶠ w in 𝓝 x,orbitPoint d (Ψ w) (G w) n=G w:=hΨ.continuousAt.tendsto.eventually hfix
  have hP:=ParabolicMultiplicity.exact_period_eventually hz hΨ.continuousAt.tendsto (hG0 ▸ hG.continuousAt.tendsto) hPer
  have hC:Tendsto (fun v : ℂ × ℂ=>Ψ v.1) (𝓝 (x,z)) (𝓝 (Ψ x)):=hΨ.continuousAt.tendsto.comp continuous_fst.continuousAt.tendsto
  have hY:Tendsto (Prod.snd:ℂ × ℂ→ℂ) (𝓝 (x,z)) (𝓝 z):=continuous_snd.continuousAt.tendsto
  have hZ:Tendsto (fun v : ℂ × ℂ=>G v.1) (𝓝 (x,z)) (𝓝 z):=(hG0 ▸ hG.continuousAt.tendsto).comp continuous_fst.continuousAt.tendsto
  have hU:∀ᶠ v : ℂ × ℂ in 𝓝 (x,z),orbitPoint d (Ψ v.1) v.2 n=v.2→
      orbitPoint d (Ψ v.1) (G v.1) n=G v.1→v.2=G v.1:=(hC.prodMk_nhds (hY.prodMk_nhds hZ)).eventually (simplePeriodic_unique_near hm)
  refine ⟨G,hG0,hG,hP,?_⟩
  filter_upwards [hU,hC.eventually hfix] with v hv hf hvP
  exact hv hvP hf

/-- Actual GoodMark locally covers every nearby exact periodic solution
with the same normalized multiplier. Includes exact primitive parabolic
marks via the point-coordinate inverse. -/
theorem good_mark_local_graph {d n:ℕ}(hd:2≤d){Ψ:ℂ→ℂ}{x z:ℂ}
    (hΨ:AnalyticAt ℂ Ψ x)(hGood:GoodMark d n Ψ x z):
    ∃ G:ℂ→ℂ,G x=z∧AnalyticAt ℂ G x∧
      (∀ᶠ w in 𝓝 x,GoodMark d n Ψ w (G w))∧
      (∀ᶠ v : ℂ × ℂ in 𝓝 (x,z),GoodMark d n Ψ v.1 v.2→v.2=G v.1):=by
  obtain ⟨G,hG,hG0,hM⟩:=hGood
  have hGG:∀ᶠ w in 𝓝 x,GoodMark d n Ψ w (G w):=by
    filter_upwards [hG.eventually_analyticAt,eventually_eventually_nhds.2 hM] with w hw hM'
    exact ⟨G,hw,rfl,hM'⟩
  refine ⟨G,hG0,hG,hGG,?_⟩
  have hP:ExactPeriodicPoint d (Ψ x) z n∧cycleMultiplier d (Ψ x) z n=x^(d-1):=by simpa [hG0] using hM.self_of_nhds
  have hC:Tendsto (fun v : ℂ × ℂ=>Ψ v.1) (𝓝 (x,z)) (𝓝 (Ψ x)):=hΨ.continuousAt.tendsto.comp continuous_fst.continuousAt.tendsto
  have hY:Tendsto (Prod.snd:ℂ × ℂ→ℂ) (𝓝 (x,z)) (𝓝 z):=continuous_snd.continuousAt.tendsto
  have hZ:Tendsto (fun v : ℂ × ℂ=>G v.1) (𝓝 (x,z)) (𝓝 z):=(hG0 ▸ hG.continuousAt.tendsto).comp continuous_fst.continuousAt.tendsto
  have hM':∀ᶠ v : ℂ × ℂ in 𝓝 (x,z),ExactPeriodicPoint d (Ψ v.1) (G v.1) n∧cycleMultiplier d (Ψ v.1) (G v.1) n=v.1^(d-1):=(show Tendsto (Prod.fst:ℂ × ℂ→ℂ) (𝓝 (x,z)) (𝓝 x) from continuous_fst.continuousAt.tendsto).eventually hM
  by_cases hm:cycleMultiplier d (Ψ x) z n=1
  · obtain ⟨C,Y,_,_,_,_,_,he⟩:=actual_parabolic_inverse_pair hd hP.1 hm
    filter_upwards [(hC.prodMk_nhds hY).eventually he,(hC.prodMk_nhds hZ).eventually he,hM'] with v hv hy hM hg
    have h:=hg.mark
    have h1: Y (v.1^(d-1))=v.2:=h.2 ▸ (hv h.1.periodic.2).2
    have h2:Y (v.1^(d-1))=G v.1:=hM.2 ▸ (hy hM.1.periodic.2).2
    exact h1.symm.trans h2
  · have he:∀ᶠ v : ℂ × ℂ in 𝓝 (x,z),orbitPoint d (Ψ v.1) v.2 n=v.2→
        orbitPoint d (Ψ v.1) (G v.1) n=G v.1→v.2=G v.1:=(hC.prodMk_nhds (hY.prodMk_nhds hZ)).eventually (simplePeriodic_unique_near hm)
    filter_upwards [he,hM'] with v hv hG' hg
    exact hv hg.mark.1.periodic.2 hG'.1.periodic.2

/-- Analytic GoodMark relation is closed relative to any normalized
domain where the only possible μ=1 limits are true primitive marks
of the SAME chart. -/
theorem good_locus_relative_closed {d n:ℕ}(hd:2≤d)(hn:0<n){Ψ:ℂ→ℂ}{U:Set ℂ}
    (hU:IsOpen U)(hΨ:AnalyticOnNhd ℂ Ψ U)
    (hAtOne:∀x∈U,x^(d-1)=1→∀z,PeriodicPointOfPeriod d (Ψ x) z n→cycleMultiplier d (Ψ x) z n=1→GoodMark d n Ψ x z)
    {v:ℂ × ℂ}(hv:v∈closure (GoodLocus d n Ψ U))(hx:v.1∈U):
    v∈GoodLocus d n Ψ U:=by
  let x:=v.1
  let z:=v.2
  let L:=𝓝[GoodLocus d n Ψ U] v
  have hL:L.NeBot:=mem_closure_iff_nhdsWithin_neBot.1 hv
  have hE:∀ᶠ u : ℂ × ℂ in L,u∈GoodLocus d n Ψ U:=self_mem_nhdsWithin
  have hc:Tendsto (fun u : ℂ × ℂ=>Ψ u.1) L (𝓝 (Ψ x)):=((hΨ _ hx).continuousAt.tendsto.comp continuous_fst.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hz:Tendsto (Prod.snd:ℂ × ℂ→ℂ) L (𝓝 z):=continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hμ:Tendsto (fun u : ℂ × ℂ=>u.1^(d-1)) L (𝓝 (x^(d-1))):=((continuous_fst.pow _).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hPair:=hc.prodMk_nhds hz
  have hp:orbitPoint d (Ψ x) z n=z:=tendsto_nhds_unique
    (((continuous_orbitPoint_joint d n).continuousAt.tendsto.comp hPair).congr'
      (hE.mono fun u hu=>hu.2.mark.1.periodic.2)) hz
  have hm:cycleMultiplier d (Ψ x) z n=x^(d-1):=tendsto_nhds_unique
    (((continuous_cycleMultiplier_joint d n).continuousAt.tendsto.comp hPair).congr'
      (hE.mono fun u hu=>hu.2.mark.2)) hμ
  refine ⟨hx,?_⟩
  by_cases hOne:x^(d-1)=1
  · exact hAtOne x hx hOne z ⟨hn,hp⟩ (hm.trans hOne)
  have hne:cycleMultiplier d (Ψ x) z n≠1:=hm ▸ hOne
  have hzP:=exactPeriod_limit_nonparabolic hc hz (hE.mono fun u hu=>hu.2.mark.1) ⟨hn,hp⟩ hne
  obtain ⟨G,hG0,hG,hP,hLocal⟩:=simple_local_graph (hΨ _ hx) hzP hne
  have hXa:∀ᶠ w in 𝓝 x,AnalyticAt ℂ Ψ w:=(hΨ _ hx).eventually_analyticAt
  obtain ⟨r,hr,hBall⟩:=Metric.eventually_nhds_iff_ball.1
    (hG.eventually_analyticAt.and (hXa.and hP))
  obtain ⟨s,hs,hBox⟩:=Metric.eventually_nhds_iff_ball.1 hLocal
  let ρ:=min r s/2
  have hρ:0<ρ:=by positivity
  obtain ⟨u,hu,huV⟩:=Metric.mem_closure_iff.1 hv ρ hρ
  have huρ:‖u-v‖<ρ:=by simpa [dist_eq_norm,norm_sub_rev] using huV
  have huS:u∈ball v s:=mem_ball_iff_norm.2 (huρ.trans_le (by dsimp [ρ];have:=min_le_right r s;linarith))
  have huR:u.1∈ball x r:=by
    apply mem_ball_iff_norm.2
    have hle:‖u.1-x‖≤‖u-v‖:=by change ‖(u-v).1‖≤‖u-v‖;exact _root_.norm_fst_le (u-v)
    exact hle.trans_lt (huρ.trans_le (by dsimp [ρ];have:=min_le_left r s;linarith))
  have huG:u.2=G u.1:=hBox _ huS hu.2.mark.1.periodic.2
  obtain ⟨Y,hY,hY0,hYM⟩:=hu.2
  have hXY:Tendsto (fun w : ℂ=>(w,Y w)) (𝓝 u.1) (𝓝 u):=by
    have he:(u.1,Y u.1)=u:=Prod.ext rfl hY0
    rw [←he]
    exact continuousAt_id.tendsto.prodMk_nhds hY.continuousAt.tendsto
  have hEq:G=ᶠ[𝓝 u.1] Y:=by
    filter_upwards [hXY.eventually (isOpen_ball.mem_nhds huS),hYM] with w hw hM'
    exact (hBox _ hw hM'.1.periodic.2).symm
  let M:=fun w=>cycleMultiplier d (Ψ w) (G w) n
  have hMA:AnalyticOnNhd ℂ M (ball x r):=fun w hw=>AnalyticAt.comp (f:=fun a:ℂ=>(Ψ a,G a)) (analyticAt_cycleMultiplier_joint d n (Ψ w,G w)) ((hBall w hw).2.1.prod (hBall w hw).1)
  have hME:M=ᶠ[𝓝 u.1] (fun w=>w^(d-1)):=by
    filter_upwards [hEq,hYM] with w hw h
    change cycleMultiplier d (Ψ w) (G w) n=w^(d-1)
    rw [hw];exact h.2
  have hAll:=hMA.eqOn_of_preconnected_of_eventuallyEq (fun w _=>analyticAt_id.fun_pow _) isPreconnected_ball huR hME
  refine ⟨G,hG,hG0,?_⟩
  filter_upwards [ball_mem_nhds x hr] with w hw
  exact ⟨(hBall w hw).2.2,hAll hw⟩

end GeneralMultibrot.UnboundedFilledMarkLocal
