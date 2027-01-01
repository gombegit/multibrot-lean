/- Genuine periodic short phase cannot change landing membership
along a connected family in which every periodic cycle is repelling.
This elementary local stability argument does not assume nonzero
rotation and serves primitive newborn branch selection. -/
module
public import GeneralMultibrot.ActualPeriodicRayBranchLocus
public import GeneralMultibrot.ActualWakeHyperbolicSupport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualRepellingPairPersistence
open GeneralMultibrot.ActualPeriodicRayBranchLocus GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.RepellingRayContinuation GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.ActualWakeHyperbolicSupport
namespace GeneralMultibrot.ActualRepellingShortPhaseConst
set_option maxHeartbeats 1800000

theorem actual_short_phase_const_on_all_repelling_branch {d n:ℕ}(hd:2 ≤ d)(hn:0 < n)
    {K:Set ℂ}(hK:IsPreconnected K)(hKM:K⊆multibrotSet d)
    (hRep:∀c∈K,∀z:ℂ,∀k:ℕ,PeriodicPointOfPeriod d c z k→1<‖cycleMultiplier d c z k‖)
    {X:ℂ→ℂ}(hX:∀c∈K,ContinuousAt X c)
    (hE:∀c∈K,ExactPeriodicPoint d c (X c) n)
    (hFix:∀c∈K,∀ᶠ t in 𝓝 c,orbitPoint d t (X t) n=X t)
    {u:ℂ}(hu:‖u‖=1)(huP:u^(d^n)=u)
    {a b:ℂ}(ha:a∈K)(hb:b∈K):
    Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>]0) (𝓝 (X a))↔
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u) (𝓝[>]0) (𝓝 (X b)):=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let L(c:ℂ):Prop:=Tendsto (rayPt χ c u) (𝓝[>]0) (𝓝 (X c))
  change L a↔L b
  refine hK.induction₂ (fun a b=>L a↔L b) (fun c hc=>?_) (fun _ _ _ _ _ _ h h'=>h.trans h')
    (fun _ _ _ _ h=>h.symm) ha hb
  by_cases hC:L c
  · have h:=eventually_unbroken_ray_lands_on_repelling_branch hd (hKM hc) hu hn huP
      (hE c hc).periodic.2 (hRep c hc _ _ (hE c hc).periodic) hC (hX c hc) rfl (hFix c hc)
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds h] with t ht hT
    refine ⟨fun _=>?_,fun _=>hC⟩
    have hL:=hT.2
    have he:actualPeriodicRay d χ t u n=rayPt χ t u:=by
      funext s;rw [actualPeriodicRay,dif_pos (hKM ht)]
    rwa [he] at hL
  · obtain ⟨z,hz,_,hzL⟩:=periodic_ray_lands hd (globalChart d hd) (hKM hc) hu hn huP
    have hzR:=hRep c hc z n ⟨hn,hz⟩
    have hzNe:z≠X c:=by
      intro he
      apply hC
      change Tendsto (rayPt χ c u) (𝓝[>]0) (𝓝 (X c))
      rwa [←he]
    obtain ⟨ψ,hψ0,hψ,hψfix⟩:=exists_periodic_branch hz (by
      intro he;rw [he,norm_one] at hzR;exact lt_irrefl _ hzR)
    have hL:=eventually_unbroken_ray_lands_on_repelling_branch hd (hKM hc) hu hn huP hz hzR hzL hψ hψ0 hψfix
    have hNe:∀ᶠ t in 𝓝 c,ψ t≠X t:=by
      have hψt:Tendsto ψ (𝓝 c) (𝓝 z):=hψ0 ▸ hψ.tendsto
      exact (hψt.prodMk_nhds (hX c hc).tendsto).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds (show (z,X c)∈(diagonal ℂ)ᶜ from hzNe))
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hL,nhdsWithin_le_nhds hNe] with t ht htL htNe
    refine ⟨fun he=>False.elim (hC he),fun htX=>False.elim ?_⟩
    have hW:=htL.2
    rw [show actualPeriodicRay d χ t u n=rayPt χ t u from by funext s;rw [actualPeriodicRay,dif_pos (hKM ht)]] at hW
    exact htNe (tendsto_nhds_unique hW htX)

end GeneralMultibrot.ActualRepellingShortPhaseConst
