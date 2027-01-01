/-  Glue the actual complete rank table and the unrotated common
seed table from ONE finite original registry into the exact
hReg table used by ActualB13PairedAllDepthAuxiliaryReference.
The fixed E uses the unrotated seed table verbatim. -/
module
public import GeneralMultibrot.ActualB13RotatedNativeSeedSameRegistry
public import GeneralMultibrot.ActualB13PairedAllAccessAuxiliaryReference
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4500000

theorem actual_same_finite_dictionary_for_fixed_and_ALL_access_auxiliary_references
    {d J:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb Hphys m H C Hlink C' Cx:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}{ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    {XA:RetainedB8Cross Va Hlink C' Cx}{XB:RetainedB8Cross Vb Hlink C' Cx}
    {EmaxA KshiftA EmaxB KshiftB:ℝ}
    (pEq:∀n,Ta.p n=Tb.p n)
    (qEq:∀n,Ta.q n=Tb.q n)
    (S T:ℕ→ℝ)(hPhase:∀n,phaseAngle (S n)=phaseAngle (T n))
    (v:∀n,ℕ→Fin (Ta.q (n+1)))
    (RA:∀n κ,CommonAngleNativeRankStage XA EmaxA KshiftA n (rotatedCommonSeed Ta S n (v n κ)))
    (RB:∀n κ,CommonAngleNativeRankStage XB EmaxB KshiftB n
      (rotatedCommonSeed Tb T n (Fin.cast (qEq (n+1)) (v n κ))))
    {ι:Type}(X Y:ι→ℂ)(Θ:ι→ℝ)
    (hSeed:∀n<J,∀e<Ta.p (n+2),∃u:ι,
      X u=(criticalIter d a)^[e] (Ta.cell (n+2)).y∧
      Y u=(criticalIter d b)^[e] (Tb.cell (n+2)).y∧
      phaseAngle ((d:ℝ)^e*S n)=phaseAngle (Θ u))
    (hDeepSeed:∀e<Ta.p (J+1),∃u:ι,
      X u=(criticalIter d a)^[e] (Ta.cell (J+2)).y∧
      Y u=(criticalIter d b)^[e] (Tb.cell (J+2)).y∧
      phaseAngle ((d:ℝ)^e*S J)=phaseAngle (Θ u))
    (hRank:∀n<J,∀κ<Ta.p (n+2),
      let e:=κ%Ta.p (n+1)
      ∃z:ℤ,(Tb.cell (n+1)).A=(Ta.cell (n+1)).A+z∧
        (Tb.cell (n+1)).B=(Ta.cell (n+1)).B+z∧
        (∀k,(RB n κ).census.Uall k=(RA n κ).census.Uall k+z∧
          (RB n κ).census.Vall k=(RA n κ).census.Vall k+z)∧
        ∃L R:Fin d→ι,
        (∀k,X (L k)=(criticalIter d a)^[e] ((RA n κ).census.v k)∧
          Y (L k)=(criticalIter d b)^[e] ((RB n κ).census.v k)∧
          phaseAngle ((d:ℝ)^e*(RA n κ).census.Uall k)=phaseAngle (Θ (L k)))∧
        (∀k,X (R k)=(criticalIter d a)^[e] ((RA n κ).census.w k)∧
          Y (R k)=(criticalIter d b)^[e] ((RB n κ).census.w k)∧
          phaseAngle ((d:ℝ)^e*(RA n κ).census.Vall k)=phaseAngle (Θ (R k)))):
    (∀n≤J,∀e<Ta.p (n+1),∃u:ι,
      X u=(criticalIter d a)^[e] (Ta.cell (n+2)).y∧
      Y u=(criticalIter d b)^[e] (Tb.cell (n+2)).y∧phaseAngle ((d:ℝ)^e*S n)=phaseAngle (Θ u))∧
    ∀n<J,∀κ<Ta.p (n+2),
      let e:=κ%Ta.p (n+1)
      ∃z:ℤ,(Tb.cell (n+1)).A=(Ta.cell (n+1)).A+z∧
        (Tb.cell (n+1)).B=(Ta.cell (n+1)).B+z∧
        phaseAngle (rotatedCommonSeed Ta S n (v n κ))=
          phaseAngle (rotatedCommonSeed Tb T n (Fin.cast (qEq (n+1)) (v n κ)))∧
        (∀k,(RB n κ).census.Uall k=(RA n κ).census.Uall k+z∧
          (RB n κ).census.Vall k=(RA n κ).census.Vall k+z)∧
        ∃L R:Fin d→ι,∃u:ι,
        (∀k,X (L k)=(criticalIter d a)^[e] ((RA n κ).census.v k)∧
          Y (L k)=(criticalIter d b)^[e] ((RB n κ).census.v k)∧
          phaseAngle ((d:ℝ)^e*(RA n κ).census.Uall k)=phaseAngle (Θ (L k)))∧
        (∀k,X (R k)=(criticalIter d a)^[e] ((RA n κ).census.w k)∧
          Y (R k)=(criticalIter d b)^[e] ((RB n κ).census.w k)∧
          phaseAngle ((d:ℝ)^e*(RA n κ).census.Vall k)=phaseAngle (Θ (R k)))∧
        X u=(criticalIter d a)^[e] (Ta.cell (n+2)).y∧
        Y u=(criticalIter d b)^[e] (Tb.cell (n+2)).y∧
        phaseAngle ((d:ℝ)^e*rotatedCommonSeed Ta S n (v n κ))=phaseAngle (Θ u):=by
  refine ⟨?_,?_⟩
  · intro n hn e he
    by_cases h:n=J
    · subst n; exact hDeepSeed e he
    · exact hSeed n (lt_of_le_of_ne hn h) e (he.trans_le (actual_terminal_period_mono Ta (by omega)))
  · intro n hn κ hκ
    obtain ⟨z,hA,hB,hRanks,L,R,hL,hR⟩:=hRank n hn κ hκ
    have hPa:=(actual_next_state_anchor hd (Ta.qBound (n+1)).1 (Ta.yPeriod (n+1))
      (Ta.L (n+1)) (Ta.L (n+2)) (Ta.cell (n+1)) (Ta.cell (n+2))).1.periodic.2
    have hPb:=(actual_next_state_anchor hd (Tb.qBound (n+1)).1 (Tb.yPeriod (n+1))
      (Tb.L (n+1)) (Tb.L (n+2)) (Tb.cell (n+1)) (Tb.cell (n+2))).1.periodic.2
    have hPb':(criticalIter d b)^[Ta.p (n+1)] (Tb.cell (n+2)).y=(Tb.cell (n+2)).y:=by
      rw[pEq (n+1)]
      exact hPb
    have H:=actual_common_rotated_phase_pair (hd := hd) (Ta.p_pos (n+1)) hPa hPb' (hPhase n)
      X Y Θ (hSeed n hn) ⟨κ%Ta.p (n+1),Nat.mod_lt _ (Ta.p_pos _)⟩ (v n κ)
    obtain ⟨u,hX,hY,hΘ⟩:=H.2
    refine ⟨z,hA,hB,?_,hRanks,L,R,u,hL,hR,hX,hY,?_⟩
    · simpa only[rotatedCommonSeed,Fin.val_cast,←pEq (n+1)] using H.1
    · simpa only[rotatedCommonSeed] using hΘ

end GeneralMultibrot.ActualNormalizedFilledEnd
