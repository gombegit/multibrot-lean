/- Relative smallness of all connected repelling-cycle pieces near
an irrational unit multiplier. The global PLY fan, angular
rotation, orbit persistence, and small-disk numerics are actual
verified results, in arbitrary fixed degree d≥2. -/
module
public import GeneralMultibrot.ActualPeriodicRayBranchLocus
public import GeneralMultibrot.IrrationalPLYDiskNumerics

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualOrderedReturnRayOrbit GeneralMultibrot.ActualPeriodicRayBranchLocus
open GeneralMultibrot.UnboundedPLYActualRays GeneralMultibrot.ActualGlobalPLY
open GeneralMultibrot.IrrationalPLYDiskNumerics GeneralMultibrot.RepellingAccessibility
namespace GeneralMultibrot.ActualNeutralRepellingSmall
set_option maxHeartbeats 2500000

/-- If one multiplier in a connected repelling branch is sufficiently
near an irrational unit multiplier, every multiplier in the branch
is uniformly close. This is unconditional all-degree PLY + actual
ray persistence. The branch need not avoid parabolic points of other
cycles. -/
theorem actual_near_irrational_connected_branch_small {d n:ℕ} (hd:2≤d) (hn:0<n)
    {lam:ℂ} (hl:‖lam‖=1) (hirr:∀k:ℕ,0<k→lam^k≠1) {ε:ℝ} (hε:0<ε):
    ∃δ>0,∀ (K:Set ℂ),IsPreconnected K→K⊆multibrotSet d→∀(x:ℂ→ℂ),
      (∀c∈K,ContinuousAt x c)→
      (∀c∈K,ExactPeriodicPoint d c (x c) n)→
      (∀c∈K,1<‖cycleMultiplier d c (x c) n‖)→
      (∀c∈K,∀ᶠ t in 𝓝 c,orbitPoint d t (x t) n=x t)→
      (∃a∈K,‖cycleMultiplier d a (x a) n-lam‖<δ)→
      ∀c∈K,‖cycleMultiplier d c (x c) n-lam‖<ε:=by
  let D:ℝ:=2*((n:ℝ)*Real.log d)
  have hD:0<D:=mul_pos (by norm_num) (mul_pos (by exact_mod_cast hn) (Real.log_pos (by exact_mod_cast (show 1<d by omega))))
  obtain ⟨δ,hδ,hDisk⟩:=irrational_disk_small hD hl hirr hε
  refine ⟨δ,hδ,?_⟩
  intro K hK hKM x hX hE hRep hFix hnear
  obtain ⟨a,ha,hmnear⟩:=hnear
  obtain ⟨u,hu,⟨m,hm,hAP⟩,huL⟩:=repelling_periodic_ray_accessible hd hn (globalChart d hd) (hKM ha) (hE a ha).periodic.2 (hRep a ha)
  obtain ⟨A,hA⟩:=exists_real_angle hu
  have hAL:A∈landingAngles d hd a (x a):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle A)) (𝓝[>] 0) (𝓝 (x a))
    rwa [hA]
  let q:=Function.minimalPeriod (fun z:ℂ=>z^(d^n)) (phaseAngle A)
  have hq:0<q:=relative_phase_period_pos hm (by rwa [hA])
  have hμ:cycleMultiplier d a (x a) n≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (hRep a ha)).ne')
  obtain ⟨r,θ,hcop,hθ,hLand,hPhases⟩:=actual_ordered_return_orbit hd hq (hKM ha) (hE a ha).periodic.2 hμ hAL (show Function.minimalPeriod (fun z:ℂ=>z^(d^n)) (phaseAngle A)=q from rfl)
  have hFilled(c:ℂ)(hc:c∈K):x c∈filledJuliaSet d c:=by
    have h:=frontier_subset_closure (repelling_point_frontier hd hn (hE c hc).periodic.2 (hRep c hc))
    rwa [(isClosed_filledJuliaSet hd c).closure_eq] at h
  obtain ⟨Λ,hΛ,hΛDisk⟩:=actual_global_PLY_disk hd hn (hKM ha) (hE a ha).periodic.2 (hRep a ha) (hFilled a ha) hq hcop hθ hLand
  obtain ⟨hq2,hS⟩:=hDisk r q hq ⟨Λ,by rwa [hΛ],hΛDisk⟩
  have hLandAll(c:ℂ)(hc:c∈K):A∈landingAngles d hd c (x c):=
    actual_lands_const_on_branch hd hq2 hK hKM hX hE hRep hFix ha hAL rfl c hc
  intro c hc
  have hLandOrbit(j:ℤ):θ j∈landingAngles d hd c (x c):=by
    obtain ⟨i,hi⟩:=hPhases j
    have hL:=phase_lands_iterate hd (hKM hc) (hLandAll c hc) (n*i.val)
    have hIt:orbitPoint d c (x c) (n*i.val)=x c:=
      (show IsPeriodicPt (criticalIter d c) n (x c) from (hE c hc).periodic.2).mul_const i.val
    rw [hIt] at hL
    have hp:phaseAngle ((d:ℝ)^(n*i.val)*A)=phaseAngle (θ j):=by
      rw [show (d:ℝ)^(n*i.val)=((d^(n*i.val):ℕ):ℝ) by push_cast;rfl,phaseAngle_pow,hi]
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle ((d:ℝ)^(n*i.val)*A))) (𝓝[>] 0) (𝓝 (x c)) at hL
    rw [hp] at hL
    exact hL
  obtain ⟨L,hL,hLDisk⟩:=actual_global_PLY_disk hd hn (hKM hc) (hE c hc).periodic.2 (hRep c hc) (hFilled c hc) hq hcop hθ hLandOrbit
  have he:=hS L hLDisk
  rwa [hL] at he

end GeneralMultibrot.ActualNeutralRepellingSmall
