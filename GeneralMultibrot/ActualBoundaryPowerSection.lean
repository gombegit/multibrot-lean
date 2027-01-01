/- The actual locally ramified coordinate of a satellite root can
be selected on any simply connected parameter side avoiding the
root, even if the intersection with a small disk is disconnected. -/
module
public import GeneralMultibrot.TauCeti.Analysis.Complex.BranchLogRoot
public import GeneralMultibrot.UnboundedSatelliteDescent
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
namespace GeneralMultibrot.ActualBoundaryPowerSection

theorem actual_boundary_power_section {U:Set ℂ}(hUo:IsOpen U)(hUs:IsSimplyConnected U)
    {r:ℂ}(hr:r∉U){k:ℕ}(hk:0<k){A:ℂ→ℂ}(hA:AnalyticAt ℂ A r)
    (hA0:A r=0)(hAd:deriv A r≠0):
    ∃ ε>0,∃ S:ℂ→ℂ,ContinuousOn S (U∩ball r ε)∧
      Tendsto S (𝓝[U]r) (𝓝 0)∧
      ∀c∈U∩ball r ε,S c^k=A c∧S c≠0:=by
  let B:=dslope A r
  have hBa:AnalyticAt ℂ B r:=by
    obtain ⟨p,hp⟩:=hA
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  have hB0:B r≠0:=by
    change dslope A r r≠0
    rwa [dslope_same]
  obtain ⟨ρ,hρ,hρs⟩:=Metric.eventually_nhds_iff_ball.1
    (hBa.eventually_analyticAt.and (hBa.continuousAt.eventually_ne hB0))
  have hsc:IsSimplyConnected (ball r ρ):=by
    have :ContractibleSpace (ball r ρ):=Metric.contractibleSpace_ball hρ
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L,hLd,hLeq⟩:=TauCeti.exists_differentiableOn_pow_eq hsc isOpen_ball
    (fun c hc=>(hρs c hc).1.differentiableAt.differentiableWithinAt)
    (by rintro ⟨c,hc,he⟩;exact (hρs c hc).2 he) hk.ne'
  have hLa:AnalyticAt ℂ L r:=hLd.analyticAt (ball_mem_nhds r hρ)
  have hL:∀ᶠ c in 𝓝 r,L c^k=B c:=(show ∀ᶠ c in 𝓝 r,c∈ball r ρ from ball_mem_nhds r hρ).mono fun c hc=>hLeq hc
  obtain ⟨G,hGd,hG⟩:=TauCeti.exists_differentiableOn_pow_eq hUs hUo
    (differentiableOn_id.sub_const r)
    (by rintro ⟨c,hc,he⟩;exact hr ((sub_eq_zero.1 he) ▸ hc)) hk.ne'
  let S:=fun c=>G c*L c
  have hBnear:∀ᶠ c in 𝓝 r,B c≠0:=hBa.continuousAt.eventually_ne hB0
  obtain ⟨ε,hε,hNear⟩:=Metric.eventually_nhds_iff_ball.1
    (hL.and (hBnear.and hLa.eventually_analyticAt))
  have hGlim:Tendsto G (𝓝[U]r) (𝓝 0):=by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
      (ball_mem_nhds r (pow_pos hδ k))] with c hc hcd
    have h:G c^k=c-r:=hG hc
    have hN:‖G c‖^k<δ^k:=by
      rw [←norm_pow,h,←dist_eq_norm]
      exact hcd
    rw [dist_zero_right]
    exact lt_of_pow_lt_pow_left₀ k hδ.le hN
  have hLlim:Tendsto L (𝓝[U]r) (𝓝 (L r)):=
    hLa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨ε,hε,S,?_,?_,?_⟩
  · exact (hGd.continuousOn.mono inter_subset_left).mul
      (fun c hc=>(hNear c hc.2).2.2.continuousAt.continuousWithinAt)
  · simpa [S] using hGlim.mul hLlim
  · intro c hc
    have hC:c≠r:=fun h=>hr (h ▸ hc.1)
    have hG':G c^k=c-r:=hG hc.1
    have hL':L c^k=B c:=(hNear c hc.2).1
    have hFact:(c-r)*B c=A c:=by
      change (c-r)*dslope A r c=A c
      have h:=sub_smul_dslope A r c
      rwa [smul_eq_mul,hA0,sub_zero] at h
    have hAne:A c≠0:=hFact ▸ mul_ne_zero (sub_ne_zero.2 hC) (hNear c hc.2).2.1
    have hS:S c^k=A c:=by
      change (G c*L c)^k=A c
      rw [mul_pow,hG',hL',hFact]
    exact ⟨hS,fun h=>hAne (by rw [←hS,h,zero_pow hk.ne'])⟩

end GeneralMultibrot.ActualBoundaryPowerSection
