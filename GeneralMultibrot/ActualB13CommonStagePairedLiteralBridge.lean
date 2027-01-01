/-  Compare the actual native-selected bridges from the very same
common stage metadata, at any matching absolute child residue.
Both full selected prefixes and the final partial cap are included.
The one F dictionary is not chosen by a stage or a mark. -/
module
public import GeneralMultibrot.ActualB13CommonStageLiteralBridges
public import GeneralMultibrot.ActualB13PairedRawPartialTwoPeriods
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5000000

theorem actual_common_stage_rank_metadata
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{n:ℕ}{A:ℝ}(R:CommonAngleNativeRankStage X Emax Kshift n A)
    (i:Fin (T.p n))(j:Fin (T.q n)):
    (∀k,R.census.w k=R.census.v (rankSuccessor hd k)) ∧
      R.census.Uall R.rank<R.rectangle.base.α ∧ R.rectangle.base.α<R.census.Vall R.rank∧
      R.rectangle.base.α∈landingAngles d hd c (T.cell (n+2)).y:=by
  let D:=R.step i j
  have he:D.rectangle.base.α=R.rectangle.base.α:=
    actual_raw_rectangle_heq_alpha D.rectangle R.rectangle (R.sameAngle i j) (R.sameRectangle i j)
  refine ⟨?_,?_,?_,?_⟩
  · simpa only[D,R.sameCensus i j] using D.cyc
  · simpa only[D,R.sameCensus i j,R.sameRank i j,he] using D.rankLo
  · simpa only[D,R.sameCensus i j,R.sameRank i j,he] using D.rankHi
  · have h:=D.angleLand
    rw[R.sameAngle i j] at h
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle R.rectangle.base.α)) _ _
    rw[R.rectangle.base.phase]
    exact h

theorem actual_common_stage_paired_literal_bridge_one_dictionary
    {d N:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb Hphys m H C Hlink C' Cx:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}{ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    {XA:RetainedB8Cross Va Hlink C' Cx}{XB:RetainedB8Cross Vb Hlink C' Cx}
    {EmaxA KshiftA EmaxB KshiftB:ℝ}{n:ℕ}{Aa Ab:ℝ}
    (RA:CommonAngleNativeRankStage XA EmaxA KshiftA n Aa)
    (RB:CommonAngleNativeRankStage XB EmaxB KshiftB n Ab)
    (i:Fin (Ta.p n))(j:Fin (Ta.q n))(i':Fin (Tb.p n))(j':Fin (Tb.q n))
    (hAbs:(Ta.child n i j).val=(Tb.child n i' j').val)
    (hPhase:phaseAngle Aa=phaseAngle Ab)
    (z:ℤ)
    (hA:(Tb.cell (n+1)).A=(Ta.cell (n+1)).A+z)
    (hB:(Tb.cell (n+1)).B=(Ta.cell (n+1)).B+z)
    (hRanks:∀k,RB.census.Uall k=RA.census.Uall k+z∧RB.census.Vall k=RA.census.Vall k+z)
    {δ:ℝ}(hδ:0<δ)(F:ℂ≃ₜℂ)
    (hF:MapsTo F (finitePostcritical d a N)ᶜ (finitePostcritical d b N)ᶜ)
    (hOuter:∀t≥δ,∀θ:ℝ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    {ι:Type}(X Y:ι→ℂ)(Θ:ι→ℝ)(L R:Fin d→ι)(u:ι)
    (hLeft:∀k,X (L k)=(criticalIter d a)^[(Ta.child n i j).val] (RA.census.v k)∧
      Y (L k)=(criticalIter d b)^[(Tb.child n i' j').val] (RB.census.v k)∧
      phaseAngle ((d:ℝ)^((Ta.child n i j).val)*RA.census.Uall k)=phaseAngle (Θ (L k)))
    (hRight:∀k,X (R k)=(criticalIter d a)^[(Ta.child n i j).val] (RA.census.w k)∧
      Y (R k)=(criticalIter d b)^[(Tb.child n i' j').val] (RB.census.w k)∧
      phaseAngle ((d:ℝ)^((Ta.child n i j).val)*RA.census.Vall k)=phaseAngle (Θ (R k)))
    (hSeed:X u=(criticalIter d a)^[(Ta.child n i j).val] (Ta.cell (n+2)).y∧
      Y u=(criticalIter d b)^[(Tb.child n i' j').val] (Tb.cell (n+2)).y∧
      phaseAngle ((d:ℝ)^((Ta.child n i j).val)*Aa)=phaseAngle (Θ u))
    (hArm:∀v:ι,∀θ:ℝ,phaseAngle θ=phaseAngle (Θ v)→
      Lnd (finitePostcritical d b N)ᶜ (F∘highPhysicalArm hd a (X v) δ 0 θ)
        (highPhysicalArm hd b (Y v) δ 0 θ)):
    let e:=(Ta.child n i j).val
    let β:=(criticalIter d a)^[e]∘actual_rank_partial_bridge RA.census RA.rank
      (Ta.cell (n+2)).y RA.rectangle.base.α (1/(d:ℝ)^(Ta.p (n+1)))
    let β':=(criticalIter d b)^[(Tb.child n i' j').val]∘actual_rank_partial_bridge RB.census RB.rank
      (Tb.cell (n+2)).y RB.rectangle.base.α (1/(d:ℝ)^(Tb.p (n+1)))
    Lnd (finitePostcritical d b N)ᶜ (F∘β) β':=by
  intro e β β'
  obtain ⟨hCa,hLoA,hHiA,hα⟩:=actual_common_stage_rank_metadata RA i j
  obtain ⟨hCb,hLoB,hHiB,hα'⟩:=actual_common_stage_rank_metadata RB i' j'
  have hPhase':phaseAngle RA.rectangle.base.α=phaseAngle RB.rectangle.base.α:=by
    rw[RA.rectangle.base.phase,RB.rectangle.base.phase,hPhase]
  obtain ⟨hk,_,hαI,hα'I⟩:=actual_selected_rotated_ranks_match_two_periods
    RA.census RB.census z hA hB (Ta.cell (n+1)).gapWidth hRanks
    RA.rank RB.rank ⟨hLoA,hHiA⟩ ⟨hLoB,hHiB⟩ hPhase'
  have hPerA:=(actual_next_state_anchor hd (Ta.qBound n).1 (Ta.yPeriod n)
    (Ta.L n) (Ta.L (n+1)) (Ta.cell n) (Ta.cell (n+1))).1
  have hPerB:=(actual_next_state_anchor hd (Tb.qBound n).1 (Tb.yPeriod n)
    (Tb.L n) (Tb.L (n+1)) (Tb.cell n) (Tb.cell (n+1))).1
  -- The divider period at level n is p(n) and hence also p(n+1).
  have hPa:(criticalIter d a)^[Ta.p (n+1)] (Ta.cell (n+1)).y=(Ta.cell (n+1)).y:=by
    change (criticalIter d a)^[Ta.p n*Ta.q n] _=_
    exact (show IsPeriodicPt (criticalIter d a) (Ta.p n) (Ta.cell (n+1)).y from hPerA.periodic.2).mul_const _
  have hPb:(criticalIter d b)^[Tb.p (n+1)] (Tb.cell (n+1)).y=(Tb.cell (n+1)).y:=by
    change (criticalIter d b)^[Tb.p n*Tb.q n] _=_
    exact (show IsPeriodicPt (criticalIter d b) (Tb.p n) (Tb.cell (n+1)).y from hPerB.periodic.2).mul_const _
  have hx:(criticalIter d a)^[e] (Ta.cell (n+2)).y∉positivePostcritical d a:=
    by
      have hp := (actual_common_stage_literal_bridge RA i j).1
      have h := hp.2.1 oI
      rw [hp.2.2.2] at h
      exact h
  have hy:(criticalIter d b)^[e] (Tb.cell (n+2)).y∉positivePostcritical d b:=by
    dsimp only [e]
    rw[hAbs]
    have hp := (actual_common_stage_literal_bridge RB i' j').1
    have h := hp.2.1 oI
    rw [hp.2.2.2] at h
    exact h
  have hSeed':X u=(criticalIter d a)^[e] (Ta.cell (n+2)).y∧
      Y u=(criticalIter d b)^[e] (Tb.cell (n+2)).y∧
      phaseAngle ((d:ℝ)^e*RA.rectangle.base.α)=phaseAngle (Θ u):=by
    refine ⟨hSeed.1,by simpa only[e,hAbs] using hSeed.2.1,?_⟩
    have hpow:((d:ℝ)^e)=((d^e:ℕ):ℝ):=by norm_cast
    rw[hpow,phaseAngle_pow,RA.rectangle.base.phase,←phaseAngle_pow,←hpow]
    exact hSeed.2.2
  have hLeft':∀k,X (L k)=(criticalIter d a)^[e] (RA.census.v k)∧
      Y (L k)=(criticalIter d b)^[e] (RB.census.v k)∧
      phaseAngle ((d:ℝ)^e*RA.census.Uall k)=phaseAngle (Θ (L k)):=by
    intro k
    simpa only[e,hAbs] using hLeft k
  have hRight':∀k,X (R k)=(criticalIter d a)^[e] (RA.census.w k)∧
      Y (R k)=(criticalIter d b)^[e] (RB.census.w k)∧
      phaseAngle ((d:ℝ)^e*RA.census.Vall k)=phaseAngle (Θ (R k)):=by
    intro k
    simpa only[e,hAbs] using hRight k
  have H:=actual_paired_forward_raw_partial_one_registry_two_periods ha hb
    (Ta.p_pos (n+1)) (Tb.p_pos (n+1)) hPa hPb RA.census RB.census hCa hCb z hA hB
    (Ta.cell (n+1)).gapWidth hRanks RA.rank hα hα' hαI hα'I hPhase'
    (show 0<1/(d:ℝ)^(Ta.p (n+1)) by positivity)
    (show 0<1/(d:ℝ)^(Tb.p (n+1)) by positivity) e hx hy hδ F hF hOuter
    X Y Θ L R u hLeft' hRight' hSeed' hArm
  simpa only[β,β',e,hAbs,hk] using H

end GeneralMultibrot.ActualNormalizedFilledEnd
