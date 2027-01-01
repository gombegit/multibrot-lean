/- The periodic marked branch on a true one-sided parameter wake has
a unique limit at the common landing. Finiteness of the polynomial
periodic fiber and Schoenflies suffice; no MLC or parameter LC. -/
module
public import GeneralMultibrot.ActualWakeConnectedApproach
public import GeneralMultibrot.ActualWakeRepellingGap
public import GeneralMultibrot.RationalRayLanding
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualWakeConnectedApproach
open RouteSf
set_option maxHeartbeats 1900000

theorem periodic_side_limit {d n:ℕ}(hd:2≤d)(hn:0<n)
    (k:ℂ ≃ₜ ℂ){r:ℂ}(hk:k 0=r)
    {R:ℝ}(hR:0<R){Y:ℂ→ℂ}
    (hC:ContinuousOn Y (k '' Hp∩ball r R))
    (hP:∀ c∈k '' Hp∩ball r R,PeriodicPointOfPeriod d c (Y c) n):
    ∃ b:ℂ,PeriodicPointOfPeriod d r b n∧Tendsto Y (𝓝[k '' Hp] r) (𝓝 b) := by
  let W:=k '' Hp
  let U:=W∩ball r R
  have hWcl:r∈closure W:=by
    have h:=mem_closure_image k.continuous.continuousAt (show (0:ℂ)∈closure Hp by simpa using real_cl_p 0)
    simpa [W,hk] using h
  have hApp:TauCeti.IsPreconnectedApproachAt W r:=by
    have h:=(convex_halfSpace_im_gt 0).isPreconnectedApproachAt (0:ℂ)
    have e:=h.image k.continuous.continuousAt k.continuous.continuousOn
      k.symm.continuous.continuousAt (k.symm_apply_apply _) (fun z _=>k.symm_apply_apply z)
    simpa [W,hk,Hp] using e
  have hN:ball r R∈𝓝 r:=ball_mem_nhds r hR
  have hFilt:𝓝[U] r=𝓝[W] r:=nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hN)
  have hUcl:r∈closure U:=mem_closure_iff_nhdsWithin_neBot.2 (hFilt.symm ▸ mem_closure_iff_nhdsWithin_neBot.1 hWcl)
  have hUApp:TauCeti.IsPreconnectedApproachAt U r:=by
    rw [TauCeti.isPreconnectedApproachAt_def] at hApp ⊢
    intro s hs
    obtain ⟨t,ht,hts,hpre⟩:=hApp (s∩ball r R) (inter_mem hs hN)
    refine ⟨t,ht,hts.trans inter_subset_left,?_⟩
    have he:U∩t=W∩t:=by
      ext z;constructor
      · rintro ⟨⟨hw,_⟩,htz⟩;exact ⟨hw,htz⟩
      · rintro ⟨hw,htz⟩;exact ⟨⟨hw,(hts htz).2⟩,htz⟩
    rw [he];exact hpre
  let K:=closedBall (0:ℂ) (max 2 (‖r‖+R))
  have hK:IsCompact K:=isCompact_closedBall _ _
  have hMap:MapsTo Y U K:=by
    intro c hc
    apply mem_closedBall_zero_iff.2
    have hN:=norm_periodicPoint_le_max hd (hP c hc)
    have hcc:‖c‖≤‖r‖+R:=by
      have h:=norm_add_le (c-r) r
      rw [sub_add_cancel] at h
      linarith [mem_ball_iff_norm.1 hc.2]
    exact hN.trans (max_le_max_left _ hcc)
  let S: Set ℂ:={b|orbitPoint d r b n=b}
  have hS:S.Finite:=RationalRayLanding.finite_fixed_iterate hd r hn
  have hCl:TauCeti.clusterSetOn Y U r⊆S:=by
    intro b hb
    obtain ⟨u,hu,hLim⟩:=mapClusterPt_iff_ultrafilter.mp (TauCeti.mem_clusterSetOn_iff.mp hb)
    have hParam:Tendsto id (u:Filter ℂ) (𝓝 r):=tendsto_id'.2 (hu.trans nhdsWithin_le_nhds)
    have hForb:Tendsto (fun c=>orbitPoint d c (Y c) n) (u:Filter ℂ) (𝓝 (orbitPoint d r b n)):=
      (continuous_orbitPoint_joint d n).continuousAt.tendsto.comp (hParam.prodMk_nhds hLim)
    have hUev:∀ᶠ c in (u:Filter ℂ),c∈U:=hu self_mem_nhdsWithin
    have hEv:(fun c=>orbitPoint d c (Y c) n)=ᶠ[(u:Filter ℂ)] Y:=
      hUev.mono fun c hc=>(hP c hc).2
    exact tendsto_nhds_unique hForb (hLim.congr' hEv.symm)
  have hPre:=TauCeti.isPreconnected_clusterSetOn hK hMap hC hUApp
  have hSub:(TauCeti.clusterSetOn Y U r).Subsingleton:=
    hPre.isDiscrete_iff_subsingleton.mp ((hS.subset hCl).isDiscrete)
  obtain ⟨b,hb⟩:=TauCeti.exists_tendsto_of_clusterSetOn_subsingleton hK hMap hUcl hSub
  haveI : (𝓝[U] r).NeBot:=mem_closure_iff_nhdsWithin_neBot.1 hUcl
  refine ⟨b,⟨hn,hCl (TauCeti.mem_clusterSetOn_iff.mpr hb.mapClusterPt)⟩,?_⟩
  rwa [hFilt] at hb

end GeneralMultibrot.ActualWakeConnectedApproach
