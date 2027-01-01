/-  A fixed terminal's complete rank table is already present
in the one full dictionary for all rotated native access stages.
Only the unrotated seed occurrence (also used by true E) is
additionally selected. No second F, Q or rectangle registry. -/
module
public import GeneralMultibrot.ActualB13StageRawCensusIndependentOfSeed
public import GeneralMultibrot.ActualB13LiteralEauxRegistryAtAllHorizons
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4300000

theorem actual_terminal_rank_dictionary_from_complete_native_ranks
    {d J:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb Hphys m H C Hlink C' Cx:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}{ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    {XA:RetainedB8Cross Va Hlink C' Cx}{XB:RetainedB8Cross Vb Hlink C' Cx}
    {EmaxA KshiftA EmaxB KshiftB:ℝ}
    (Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb)
    (Aa Ab:ℕ→ℕ→ℝ)
    (RA:∀n κ,CommonAngleNativeRankStage XA EmaxA KshiftA n (Aa n κ))
    (RB:∀n κ,CommonAngleNativeRankStage XB EmaxB KshiftB n (Ab n κ))
    (TA:∀n,CommonAngleNativeRankStage XA EmaxA KshiftA n (Sa.seedAngle n))
    (TB:∀n,CommonAngleNativeRankStage XB EmaxB KshiftB n (Sb.seedAngle n))
    {ι:Type}(X Y:ι→ℂ)(Θ:ι→ℝ)
    (hPhase:∀n,phaseAngle (Sa.seedAngle n)=phaseAngle (Sb.seedAngle n))
    (hSeed:∀n≤J,∀k<Ta.p (n+1),∃u:ι,
      X u=(criticalIter d a)^[k] (Ta.cell (n+2)).y∧
      Y u=(criticalIter d b)^[k] (Tb.cell (n+2)).y∧
      phaseAngle ((d:ℝ)^k*Sa.seedAngle n)=phaseAngle (Θ u))
    (hRank:∀n≤J,∀κ<Ta.p (n+2),
      let e:=κ%Ta.p (n+1)
      ∃z:ℤ,(Tb.cell (n+1)).A=(Ta.cell (n+1)).A+z∧
        (Tb.cell (n+1)).B=(Ta.cell (n+1)).B+z∧
        (∀q,(RB n κ).census.Uall q=(RA n κ).census.Uall q+z∧
          (RB n κ).census.Vall q=(RA n κ).census.Vall q+z)∧
        ∃L R:Fin d→ι,
        (∀q,X (L q)=(criticalIter d a)^[e] ((RA n κ).census.v q)∧
          Y (L q)=(criticalIter d b)^[e] ((RB n κ).census.v q)∧
          phaseAngle ((d:ℝ)^e*(RA n κ).census.Uall q)=phaseAngle (Θ (L q)))∧
        (∀q,X (R q)=(criticalIter d a)^[e] ((RA n κ).census.w q)∧
          Y (R q)=(criticalIter d b)^[e] ((RB n κ).census.w q)∧
          phaseAngle ((d:ℝ)^e*(RA n κ).census.Vall q)=phaseAngle (Θ (R q)))):
    ∀n≤J,∀k<Ta.p (n+1),
      ∃z:ℤ,(Tb.cell (n+1)).A=(Ta.cell (n+1)).A+z∧
        (Tb.cell (n+1)).B=(Ta.cell (n+1)).B+z∧
        phaseAngle (Sa.seedAngle n)=phaseAngle (Sb.seedAngle n)∧
        (∀q,(TB n).census.Uall q=(TA n).census.Uall q+z∧
          (TB n).census.Vall q=(TA n).census.Vall q+z)∧
        ∃L R:Fin d→ι,∃u:ι,
        (∀q,X (L q)=(criticalIter d a)^[k] ((TA n).census.v q)∧
          Y (L q)=(criticalIter d b)^[k] ((TB n).census.v q)∧
          phaseAngle ((d:ℝ)^k*(TA n).census.Uall q)=phaseAngle (Θ (L q)))∧
        (∀q,X (R q)=(criticalIter d a)^[k] ((TA n).census.w q)∧
          Y (R q)=(criticalIter d b)^[k] ((TB n).census.w q)∧
          phaseAngle ((d:ℝ)^k*(TA n).census.Vall q)=phaseAngle (Θ (R q)))∧
        X u=(criticalIter d a)^[k] (Ta.cell (n+2)).y∧
        Y u=(criticalIter d b)^[k] (Tb.cell (n+2)).y∧
        phaseAngle ((d:ℝ)^k*Sa.seedAngle n)=phaseAngle (Θ u):=by
  intro n hn k hk
  obtain ⟨z,hA,hB,hUV,L,R,hL,hR⟩:=hRank n hn k (hk.trans_le (actual_terminal_period_mono Ta (by omega)))
  obtain ⟨u,hX,hY,hTheta⟩:=hSeed n hn k hk
  obtain ⟨hUa,hVa⟩:=actual_stage_raw_census_independent_of_native_seed n (RA n k) (TA n)
  obtain ⟨hUb,hVb⟩:=actual_stage_raw_census_independent_of_native_seed n (RB n k) (TB n)
  refine ⟨z,hA,hB,hPhase n,?_,L,R,u,?_,?_,hX,hY,hTheta⟩
  · intro q
    simpa only[(hUa q).1,(hUa q).2,(hUb q).1,(hUb q).2] using hUV q
  · intro q
    simpa only[Nat.mod_eq_of_lt hk,(hVa q).1,(hVb q).1,(hUa q).1] using hL q
  · intro q
    simpa only[Nat.mod_eq_of_lt hk,(hVa q).2,(hVb q).2,(hUa q).2] using hR q

end GeneralMultibrot.ActualNormalizedFilledEnd
