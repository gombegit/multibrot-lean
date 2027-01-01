/-  Register the complete actual d-rank census ONCE per fine
stage, at each actual forward residue of that stage. Every
native seed rotation uses identical canonical rank labels.
Thus one finite original dictionary covers all access choices
and the unrotated terminal without additional physical cuts. -/
module
public import GeneralMultibrot.ActualB13TerminalDictionaryFromCompleteRanks
public import GeneralMultibrot.ActualB13CommonFiniteDictionaryForAllAccesses
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4200000

theorem actual_canonical_raw_dictionary_all_native_rotations
    {d J:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb Hphys m H C Hlink C' Cx:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}{ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    {XA:RetainedB8Cross Va Hlink C' Cx}{XB:RetainedB8Cross Vb Hlink C' Cx}
    {EmaxA KshiftA EmaxB KshiftB:ℝ}(Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb)
    (Aa Ab:ℕ→ℕ→ℝ)
    (RA:∀n κ,CommonAngleNativeRankStage XA EmaxA KshiftA n (Aa n κ))
    (RB:∀n κ,CommonAngleNativeRankStage XB EmaxB KshiftB n (Ab n κ))
    (TA:∀n,CommonAngleNativeRankStage XA EmaxA KshiftA n (Sa.seedAngle n))
    (TB:∀n,CommonAngleNativeRankStage XB EmaxB KshiftB n (Sb.seedAngle n))
    {ι:Type}(X Y:ι→ℂ)(Θ:ι→ℝ)
    (hRank:∀n≤J,∀e<Ta.p (n+1),
      ∃z:ℤ,(Tb.cell (n+1)).A=(Ta.cell (n+1)).A+z∧
        (Tb.cell (n+1)).B=(Ta.cell (n+1)).B+z∧
        (∀q,(TB n).census.Uall q=(TA n).census.Uall q+z∧
          (TB n).census.Vall q=(TA n).census.Vall q+z)∧
        ∃L R:Fin d→ι,
        (∀q,X (L q)=(criticalIter d a)^[e] ((TA n).census.v q)∧
          Y (L q)=(criticalIter d b)^[e] ((TB n).census.v q)∧
          phaseAngle ((d:ℝ)^e*(TA n).census.Uall q)=phaseAngle (Θ (L q)))∧
        (∀q,X (R q)=(criticalIter d a)^[e] ((TA n).census.w q)∧
          Y (R q)=(criticalIter d b)^[e] ((TB n).census.w q)∧
          phaseAngle ((d:ℝ)^e*(TA n).census.Vall q)=phaseAngle (Θ (R q)))):
    ∀n≤J,∀κ:ℕ,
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
          phaseAngle ((d:ℝ)^e*(RA n κ).census.Vall q)=phaseAngle (Θ (R q))):=by
  intro n hn κ e
  obtain ⟨z,hA,hB,hUV,L,R,hL,hR⟩:=hRank n hn e (Nat.mod_lt _ (Ta.p_pos _))
  obtain ⟨hUa,hVa⟩:=actual_stage_raw_census_independent_of_native_seed n (TA n) (RA n κ)
  obtain ⟨hUb,hVb⟩:=actual_stage_raw_census_independent_of_native_seed n (TB n) (RB n κ)
  refine ⟨z,hA,hB,?_,L,R,?_,?_⟩
  · intro q
    simpa only[(hUa q).1,(hUa q).2,(hUb q).1,(hUb q).2] using hUV q
  · intro q
    simpa only[(hVa q).1,(hVb q).1,(hUa q).1] using hL q
  · intro q
    simpa only[(hVa q).2,(hVb q).2,(hUa q).2] using hR q

end GeneralMultibrot.ActualNormalizedFilledEnd
