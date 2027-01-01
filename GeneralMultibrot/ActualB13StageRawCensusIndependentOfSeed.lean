/-  A selected terminal native rotation may change the chosen
partial rank, but cannot change the complete ordered raw rank
census or the physical endpoints at that stage. This lets one
finite original global dictionary serve all native rotations
and the independently chosen unrotated terminal seed. -/
module
public import GeneralMultibrot.ActualB13PairedRawCensusIntegerAlignment
public import GeneralMultibrot.ActualB13CommonAngleNativeRankFamily
public import GeneralMultibrot.ActualB13StageRawRankCensus
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4600000

theorem actual_raw_rank_complete_census_independent
    {d n:ℕ}(hd:2≤d)(hn:0<n){c x:ℂ}(hc:c∈RepellingInfinite d)
    (hx:(criticalIter d c)^[n] x=x){A B H H':ℝ}{Q W W':Set ℂ}
    (R:RawRankCensus hd c n x A B H Q W)(R':RawRankCensus hd c n x A B H' Q W')
    (hAB:A<B)(hBA:B<A+1):
    (∀i,R.Uall i=R'.Uall i∧R.Vall i=R'.Vall i)∧
    ∀i,R.v i=R'.v i∧R.w i=R'.w i:=by
  have hRight:∀i:Fin d,∃j:Fin d,R.Uall i∈landingAngles d hd c (R'.v j):=by
    intro i
    have hv:R.v i∈range R'.v:=by rw[R'.vFiber,←R.vFiber];exact mem_range_self i
    obtain ⟨j,hj⟩:=hv
    exact ⟨j,hj.symm ▸ R.vLand i⟩
  obtain ⟨z,hA,hB,hRanks⟩:=actual_paired_raw_census_repelling_target hd hn hc hx R R'
    hBA hBA hAB hAB rfl rfl hRight
  have hzReal:(z:ℝ)=0:=by linarith
  have he:∀i:Fin d,R.Uall i=R'.Uall i∧R.Vall i=R'.Vall i:=by
    intro i;obtain ⟨hU,hV⟩:=hRanks i;rw[hzReal,add_zero] at hU hV
    exact ⟨hU.symm,hV.symm⟩
  refine ⟨he,?_⟩
  intro i
  have hU: R.Uall i=R'.Uall i:=(he i).1
  have hV: R.Vall i=R'.Vall i:=(he i).2
  exact ⟨tendsto_nhds_unique (R.vLand i) (hU.symm ▸ R'.vLand i),
    tendsto_nhds_unique (R.wLand i) (hV.symm ▸ R'.wLand i)⟩

theorem actual_stage_raw_census_independent_of_native_seed
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c bound B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift Emax' Kshift' α β:ℝ}(n:ℕ)
    (R:CommonAngleNativeRankStage X Emax Kshift n α)
    (R':CommonAngleNativeRankStage X Emax' Kshift' n β):
    (∀i,R.census.Uall i=R'.census.Uall i∧R.census.Vall i=R'.census.Vall i)∧
    ∀i,R.census.v i=R'.census.v i∧R.census.w i=R'.census.w i:=by
  obtain ⟨hP,_⟩:=actual_next_state_anchor hd (T.qBound n).1
    (T.yPeriod n) (T.L n) (T.L (n+1)) (T.cell n) (T.cell (n+1))
  have hx:(criticalIter d c)^[T.p (n+1)] (T.cell (n+1)).y=(T.cell (n+1)).y:=by
    change (criticalIter d c)^[T.p n*T.q n] (T.cell (n+1)).y=_
    rw[iterate_mul]
    exact Function.iterate_fixed hP.periodic.2 (T.q n)
  exact actual_raw_rank_complete_census_independent hd (T.p_pos (n+1)) hc hx R.census R'.census
    (T.cell (n+1)).gap.2.2.1 (T.cell (n+1)).gapWidth

end GeneralMultibrot.ActualNormalizedFilledEnd
