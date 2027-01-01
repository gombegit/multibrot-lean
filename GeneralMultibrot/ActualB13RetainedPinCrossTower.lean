/- SOURCE ONLY. A new B8Cross family can use the actual pin maps
instead of the unrelated earlier minimizing midpoint shifts.
The numerical bound is uniform before any phase or ray. For each
literal outer index its desired ray at the actual divider has a
true lifted predecessor at phase zero; one B10 round for that
predecessor simultaneously retains G0 and every absolute phase.
No equality with the old X.cross.G or X.shift is claimed. -/
module
public import GeneralMultibrot.ActualB13ActualTuplePinSquaresGerm
public import GeneralMultibrot.ActualNarrowPhysicalChain
public import GeneralMultibrot.ActualB8LocalStripsAssembly
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalBoettcher 
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualLandingLiftSurjective
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5000000
local notation "𝔻" => ball (0:ℂ) 1

/-- Replacing an outer index by another *proved same-ray* index
only changes the exact translate, and leaves the existing G
unchanged. The ray-lift equality is pinned at the actual landing
limit inside the universal disk. -/
theorem actual_B13_reindex_germ_same_ray
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C Hlink C' Cx:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n))
    (u v:Fin (T.q (n+1)))
    {G:ℂ→ℂ}{ell:ℤ}
    (hPhase:phaseAngle ((V.full (n+1) (T.child n i j)).data.outer.Θ u)=
      phaseAngle ((V.full (n+1) (T.child n i j)).data.outer.Θ v))
    (hGerm:∀z∈S ((V.W n i).childH j),G (((V.W n i).g j).T' z)=
      ((V.full (n+1) (T.child n i j)).data.outer.l u) ((X.link n i j).ξ (z+ell))):
    ∃ell':ℤ,∀z∈S ((V.W n i).childH j),G (((V.W n i).g j).T' z)=
      ((V.full (n+1) (T.child n i j)).data.outer.l v) ((X.link n i j).ξ (z+ell')):=by
  let M:=(V.full (n+1) (T.child n i j)).data.outer
  let J:=X.link n i j
  let N:=V.W (n+1) (T.child n i j)
  let x:=(criticalIter d c)^[(T.child n i j).val] (T.cell (n+2)).y
  let κ:=M.D.ψ∘M.B.H∘landedPhysicalRay hd c x (M.Θ v)
  have hu:OuterAccessLift M.p M.ring.P M.ring.h (κ∘id) (M.l u):=by
    change OuterAccessLift M.p M.ring.P M.ring.h
      (M.D.ψ∘M.B.H∘landedPhysicalRay hd c x (M.Θ v)∘id) (M.l u)
    simp only[comp_id]
    rw[←actual_landed_physical_ray_same_phase hd (c:=c) (a:=x) hPhase]
    exact M.hAcs u
  obtain ⟨k,hEq⟩:=actual_outer_access_lifts_translate N.cover M.ring.chart.af M.ring.fibers
    (tendsto_id: Tendsto id (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ))) (M.hAcs v) hu
  refine ⟨ell+k,?_⟩
  intro z hz
  rw[hGerm _ hz]
  change M.l u (J.ξ (z+ell))=M.l v (J.ξ (z+(ell+k:ℤ)))
  have hArg:z+((ell+k:ℤ):ℂ)=z+ell+k:=by push_cast;ring
  rw[hEq _ (J.maps (add_mem hz ell)),hArg,ActualDLRealAttachment.actual_nested_lift_period_int J.period (z+ell) (add_mem hz ell) k]

theorem actual_B13_pin_cross_tower
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C Hlink C' Cx:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (hm:0<m)(hH:0<H)(hC:0≤C):
    ∃Cpin:ℝ,0≤Cpin∧∃X':RetainedB8Cross V Hlink C' Cpin,
      X'.link=X.link∧X'.cross.τ=X.cross.τ:=by
  classical
  obtain ⟨Emax,hE,hRound⟩:=actual_retained_B10_pin_tuple X hm hH hC
  let Cpin:=Emax+Emax+2*(max C C')+Real.pi*(d:ℝ)/m
  have hCmax:0≤max C C':=hC.trans (le_max_left _ _)
  have hCpin:0≤Cpin:=by dsimp[Cpin];positivity
  have hAll:∀n i j u,∃ell:ℤ,∃G:ℂ→ℂ,
      DifferentiableOn ℂ G 𝔻∧MapsTo G 𝔻 𝔻∧dd 0 (G 0)≤Cpin∧
      (∀z∈𝔻,(V.W (n+1) (T.child n i j)).Φ (G z)=(V.W n i).Φ z)∧
      (∀z∈S ((V.W n i).childH j),G (((V.W n i).g j).T' z)=
        ((V.full (n+1) (T.child n i j)).data.outer.l u) ((X.link n i j).ξ (z+ell)))∧
      (∀z∈S ((V.W n i).childH j),(V.W (n+1) (T.child n i j)).p (G (((V.W n i).g j).T' z))=
        (V.W (n+1) (T.child n i j)).R.P ((X.cross.τ n i j).T z)):=by
    intro n i j u
    let k:=T.child n i j
    let M:=(V.full (n+1) k).data.outer
    let y:=(T.cell (n+2)).y
    let x:=(criticalIter d c)^[k.val] y
    have hRay:M.Θ u∈landingAngles d hd c x:=M.hΘ u
    obtain ⟨v,hv,hPow,hLand⟩:=actual_landing_lift_surjective hd hc.1
      (norm_phaseAngle (M.Θ u)) hRay (show (criticalIter d c)^[k.val] y=x from rfl)
    obtain ⟨ϑ,hϑ⟩:=exists_real_angle hv
    have hϑland:ϑ∈landingAngles d hd c y:=by
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle ϑ)) (𝓝[>]0) (𝓝 y)
      rw[hϑ];exact hLand
    obtain ⟨R⟩:=hRound n ϑ hϑland
    obtain ⟨G₀,_,_,_,_,_,_,hAll⟩:=actual_B13_squares_sheet_germ_of_retained_tuple X R
    obtain ⟨J,J',G,_,_,_,_,_,_,hGd,hGm,hGN,hSheet,hGphys,_,u',ell,hPhase,hGerm⟩:=hAll i j
    have hα:phaseAngle R.α=v:=R.phase.trans hϑ
    have hEq:((d:ℝ)^i.val)*((d:ℝ)^(T.p n*j.val)*R.α)=(d:ℝ)^k.val*R.α:=by
      rw[←mul_assoc,←pow_add]
      have hk:k.val=j.val*T.p n+i.val:=rfl
      rw[hk,Nat.mul_comm j.val,Nat.add_comm (T.p n*j.val)]
    have hTarget:phaseAngle ((d:ℝ)^i.val*((d:ℝ)^(T.p n*j.val)*R.α))=phaseAngle (M.Θ u):=by
      rw[hEq,show (d:ℝ)^k.val=((d^k.val:ℕ):ℝ) from by push_cast;rfl,phaseAngle_pow,hα,hPow]
    obtain ⟨ell',hGerm'⟩:=actual_B13_reindex_germ_same_ray X n i j u' u (hPhase.symm.trans hTarget) hGerm
    exact ⟨ell',G,hGd,hGm,hGN,hGphys,hGerm',hSheet⟩
  choose ell G hGd hGm hGN hGphys hGerm hSheet using hAll
  let C:B8CrossData V.W Cpin:=⟨X.cross.τ,G,hGd,hGm,hGN,hSheet⟩
  exact ⟨Cpin,hCpin,⟨X.link,C,ell,hGphys,hGerm⟩,rfl,rfl⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
