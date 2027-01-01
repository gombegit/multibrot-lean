/- Actual near-neutral periodic external rays cannot turn into a
repelling ray at the root. Uniform genuine Böttcher tail persistence
suffices; no limiting Fatou-boundary extension is assumed. -/
module
public import GeneralMultibrot.RepellingRayContinuation
public import GeneralMultibrot.LevinUniqueCycle
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualSlowRayLimit
open DynamicalBoettcherGlobal DynamicalRays RepellingRayContinuation ActualDynamicalBoettcher
open RationalRayLanding ActualPeriodicParameterLanding
set_option maxHeartbeats 1800000

theorem actual_slow_ray_root {d n:ℕ} (hd:2≤d) (hn:0<n) {c u:ℂ}
    (hc:c∈multibrotSet d) (hu:‖u‖=1) (hPhase:u^(d^n)=u)
    {X:Type*} (C Z:X→ℂ) (hCM:∀ x,C x∈multibrotSet d)
    (hRay:∀ x,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) (C x) u) (𝓝[>]0) (𝓝 (Z x)))
    (hSlow:∀ ε δ:ℝ,0<ε→0<δ→∃ x,dist (C x) c<δ ∧ ‖cycleMultiplier d (C x) (Z x) n‖<1+ε):
    ∃ z,PeriodicPointOfPeriod d c z n∧‖cycleMultiplier d c z n‖=1∧
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 z):=by
  let G:=globalChart d hd
  obtain ⟨z,hFix,hJ,hLand⟩:=periodic_ray_lands hd G hc hu hn hPhase
  have hPr:PeriodicPointOfPeriod d c z n:=⟨hn,hFix⟩
  have hLo:1≤‖cycleMultiplier d c z n‖:=by
    by_contra! hlt
    exact Set.disjoint_left.mp disjoint_interior_frontier (attracting_point_interior_filled hd hPr hlt) hJ
  have hHi:‖cycleMultiplier d c z n‖≤1:=by
    by_contra! hRep
    let ε:ℝ:=(‖cycleMultiplier d c z n‖-1)/2
    have hε:0<ε:=by dsimp [ε];linarith
    have hε':1+ε<‖cycleMultiplier d c z n‖:=by dsimp [ε];linarith
    have hM:∀ᶠ p in 𝓝 (c,z),1+ε<‖cycleMultiplier d p.1 p.2 n‖:=
      (continuous_cycleMultiplier_joint d n).norm.continuousAt.eventually (Ioi_mem_nhds hε')
    obtain ⟨r,hr,hM'⟩:=Metric.mem_nhds_iff.1 hM
    obtain ⟨T,hT,hN⟩:=periodic_ray_persistent_tail hd G hc hu hn hPhase hFix hRep hLand (r/2) (half_pos hr)
    obtain ⟨b,hb,hB⟩:=Metric.mem_nhds_iff.1 hN
    obtain ⟨x,hx,hxSlow⟩:=hSlow ε (min r b) hε (lt_min hr hb)
    have hXr:dist (C x) c<r:=hx.trans_le (min_le_left _ _)
    have hXb:C x∈ball c b:=mem_ball.2 (hx.trans_le (min_le_right _ _))
    have hTail:=hB hXb
    change ∀t∈Ioc (greenPotential d (C x) 0) T,‖rayPt (fun p=>globalChi d hd p.1 p.2) (C x) u t-z‖<r/2 at hTail
    rw [greenPotential_zero_of_mem hd (hCM x)] at hTail
    have hEv:∀ᶠ t : ℝ in 𝓝[>]0,rayPt (fun p=>globalChi d hd p.1 p.2) (C x) u t∈closedBall z (r/2):=by
      filter_upwards [Ioc_mem_nhdsGT hT] with t ht
      exact mem_closedBall_iff_norm.2 (hTail t ht).le
    have hZr:dist (Z x) z≤r/2:=mem_closedBall.1 (isClosed_closedBall.mem_of_tendsto (hRay x) hEv)
    have hPair:(C x,Z x)∈ball (c,z) r:=by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨hXr,hZr.trans_lt (by linarith)⟩
    exact (not_lt_of_ge (hM' hPair).le) hxSlow
  exact ⟨z,hPr,le_antisymm hHi hLo,hLand⟩

end GeneralMultibrot.UnboundedActualSlowRayLimit
