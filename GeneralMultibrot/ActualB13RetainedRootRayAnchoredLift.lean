/- Actual root normalized own-ring lift anchored at a chosen
genuine registered physical ray. The base point is literally
the retained full tower axis p(0), NOT an arbitrary point of
the outer ring. The same g0 is supplied to the prescribed-root
ordinary pin provider, and its finite norm enters Cref. -/
module
public import GeneralMultibrot.ActualB13B8RetainedPhaseProvider
public import GeneralMultibrot.ActualB13ModelTowerOldCellSlit
public import GeneralMultibrot.ActualPhysicalNormalizedOuterAccess
public import GeneralMultibrot.ActualOuterAccessLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 4600000

theorem actual_retained_own_ring_access_at_registered_ray
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    (V:RetainedB8Tower T hc Hphys m H C)(n:ℕ)(i:Fin (T.p n))
    {A:ℝ}(hA:A∈landingAngles d hd c ((criticalIter d c)^[i.val] (T.cell (n+1)).y)):
    let W:=V.W n i
    let x:ℂ:=(criticalIter d c)^[i.val] (T.cell (n+1)).y
    ∃g:ℂ→ℂ,OuterAccessLift W.p W.R.P W.A.h
      (W.D.ψ∘W.A.H∘landedPhysicalRay hd c x A) g:=by
  intro W x
  have hx:x∈T.K n i:=(actual_state_next_flowers hd (T.qBound n).1 hc (T.yPeriod n)
    (show (0:ℝ)<1 by norm_num) (T.L n) (T.L (n+1)) (T.G n) (T.G (n+1))
    (T.cell n) (T.cell (n+1)) (T.nest n) i).2.2.1
  have hK:T.K n i⊆filledJuliaSet d c:=actual_tower_terminal_flower_subset_filled T n i
  let γ:=W.D.ψ∘W.A.H∘landedPhysicalRay hd c x A
  obtain ⟨ε,hε,hγc,hγ0,hγm⟩:=actual_normalized_physical_outer_access hd hc.1 W.A hK hx W.D hA
  have hp0:W.p 0=W.D.ψ (W.A.H x):=(V.full n i).data.hp0
  have hXc:IsCompact W.X:=W.A.Ccompact.image_of_continuousOn (W.D.ψd.continuousOn.mono W.A.CD)
  have hXo:IsOpen (𝔻\W.X):=isOpen_ball.sdiff hXc.isClosed
  have hXΩ:𝔻\W.X⊆W.Ω:=by
    intro z hz
    refine ⟨hz.1,?_⟩
    intro he
    obtain ⟨j,hj⟩:=mem_iUnion.1 he
    exact hz.2 (W.Z_X hc j hj)
  have hγX:MapsTo γ (Ioo 0 ε) (𝔻\W.X):=by
    intro t ht
    change γ t∈𝔻\(W.D.ψ '' W.A.C)
    rw[←W.A.HC]
    exact hγm ht
  have hγY:MapsTo γ (Ico 0 ε) W.Ω:=by
    intro t ht
    rcases ht.1.eq_or_lt with he|he
    · rw[←he, show γ 0 = W.p 0 from hγ0.trans hp0.symm]
      exact W.cover.maps (mem_ball_self one_pos)
    · exact hXΩ (hγX ⟨he,ht.2⟩)
  have hG:∃g,OuterAccessLift W.p W.R.P W.R.h γ g:=
    actual_outer_access_lift_exists W.cover (W.Ω_open hc) hXo hXΩ W.R.chart.af
      hε hγc hγY hγX (hp0.trans hγ0.symm)
  simpa only[W.hR] using hG

/-- At each initial bush one common selected genuine ray is
retained. All later same-bush root access labels use this ONE
lift, not individually selected lifts at distinct rays. -/
theorem actual_retained_root_registered_lift_family
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    (V:RetainedB8Tower T hc Hphys m H C)
    (A:Fin (T.p 0)→ℝ)
    (hA:∀i,A i∈landingAngles d hd c ((criticalIter d c)^[i.val] (T.cell 1).y)):
    ∃g₀:∀i:Fin (T.p 0),ℂ→ℂ,
      ∀i,OuterAccessLift (V.W 0 i).p (V.W 0 i).R.P (V.W 0 i).A.h
        ((V.W 0 i).D.ψ∘(V.W 0 i).A.H∘landedPhysicalRay hd c
          ((criticalIter d c)^[i.val] (T.cell 1).y) (A i)) (g₀ i):=by
  choose g hG using (fun i=>actual_retained_own_ring_access_at_registered_ray V 0 i (hA i))
  exact ⟨g,hG⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
