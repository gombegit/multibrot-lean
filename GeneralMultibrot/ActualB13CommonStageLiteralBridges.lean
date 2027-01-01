/-  At every absolute phase, a selected common-angle native
step projects a full genuinely positive-orbit-avoiding bridge.
The initial divider is the true old residue by periodicity,
not a selected arbitrary point in an old cell. -/
module
public import GeneralMultibrot.ActualB13CommonAngleNativeRankFamily
public import GeneralMultibrot.ActualB13BranchedLiteralReferenceCmp
public import GeneralMultibrot.ActualB13FullOrbitAvoidance
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualCircleEnergySeparation (childPhase)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 4500000

theorem actual_raw_rectangle_heq_alpha
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax:ℝ}{n:ℕ}{A A':ℝ}
    (R:RetainedActualB10PinRectangle X n A Emax)
    (R':RetainedActualB10PinRectangle X n A' Emax)
    (hA:A=A')(hR:HEq R R'):R.base.α=R'.base.α:=by
  subst A'
  rw[eq_of_heq hR]

theorem actual_common_stage_literal_bridge
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{n:ℕ}{A:ℝ}(R:CommonAngleNativeRankStage X Emax Kshift n A)
    (i:Fin (T.p n))(j:Fin (T.q n)):
    let v:=T.child n i j
    let D:=R.step i j
    let β:=(criticalIter d c)^[v.val]∘actual_rank_partial_bridge R.census R.rank
      (T.cell (n+2)).y R.rectangle.base.α (1/(d:ℝ)^(T.p (n+1)))
    FullPath (positivePostcritical d c)ᶜ (phaseDivider T n i) (phaseDivider T (n+1) v) β ∧
      EqOn ((V.W (n+1) v).Φ∘D.path) β I₁:=by
  intro v D β
  let f:=criticalIter d c
  let W:=V.W (n+1) v
  have hR:D.rectangle.base.α=R.rectangle.base.α:=
    actual_raw_rectangle_heq_alpha D.rectangle R.rectangle (R.sameAngle i j) (R.sameRectangle i j)
  have hProj:EqOn (W.Φ∘D.path) β I₁:=by
    simpa only[β,W,D,R.sameCensus i j,R.sameRank i j,hR] using D.pathPhysical
  have hCov:GeneralMultibrot.CanonicalHyperbolic.Univ W.Ω W.p:=
    ⟨W.cover.diff,W.cover.maps,W.cover.deriv_ne,W.cover.lift⟩
  obtain ⟨hPd,_⟩:=actual_filled_projection_regular W.A W.D hCov sdiff_subset
  have hPeriod:= (actual_next_state_anchor hd (T.qBound n).1 (T.yPeriod n)
    (T.L n) (T.L (n+1)) (T.cell n) (T.cell (n+1))).1
  have hm:v.val%T.p n=i.val:=by
    simp[v,Tower.child,childPhase,Nat.add_mod,Nat.mod_eq_of_lt i.isLt]
  have hStart:f^[v.val] (T.cell (n+1)).y=phaseDivider T n i:=by
    change f^[v.val] (T.cell (n+1)).y=f^[i.val] (T.cell (n+1)).y
    rw[←hm]
    exact ((show IsPeriodicPt f (T.p n) (T.cell (n+1)).y from hPeriod.periodic.2).iterate_mod_apply v.val).symm
  have hPath:FullPath (positivePostcritical d c)ᶜ
      (phaseDivider T n i) (phaseDivider T (n+1) v) β:=by
    refine ⟨(hPd.continuousOn.comp D.pathDisk.1 D.pathDisk.2.1).congr hProj.symm,?_,?_,?_⟩
    · intro s hs
      rw[←hProj hs]
      exact actual_B8_projection_avoids_full_positive_orbit hc W (D.pathDisk.2.1 hs)
    · simp[β,actual_rank_partial_bridge,join_zero,actual_cap_chain_start,hStart,f]
    · simp[β,actual_rank_partial_bridge,join_one,directPhysicalRankCap,phaseDivider]
  exact ⟨hPath,hProj⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
