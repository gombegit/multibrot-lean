/-  The terminal seed of stage j is chosen from the actual first
raw band of stage j+1, matched to the already fixed model seed
before Q is drawn. The next-stage grid is NOT added at the
deepest horizon; only its chosen original seed is retained. -/
module
public import GeneralMultibrot.ActualB13SingletonMatchAndPortraitFromStage
public import GeneralMultibrot.ActualB13ForwardSeedFromActualFirstBand
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.ActualShortestPortraitSector (exact_periodic_shift)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4700000

theorem actual_seed_before_Q_from_next_original_first_band
    {d N M:ℕ}(hd:2≤d)(hN:0<N){a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInfA:Tendsto (fun z:ℂ=>Ja z/z) (cobounded ℂ) (𝓝 α))
    (hInfB:Tendsto (fun z:ℂ=>Jb z/z) (cobounded ℂ) (𝓝 β))
    {ι:Type}[Finite ι](Band:ι→OriginalRawRankBand hd a S.base.left.L)
    (Next:OriginalRawRankBand hd a S.base.left.L){M':ℕ}(Mate:OriginalRankBandMate S.base.right.L Next M')
    (ht:Mate.t=N-1)
    (hRa:∃j:Fin d,Next.R.x j=(criticalIter d a)^[N-1] Next.y)
    (hRb:∃j:Fin d,Mate.R.x j=(criticalIter d b)^[N-1] Mate.y)
    (hYPer:ExactPeriodicPoint d b Mate.y Next.p)
    {XA XB YA YB:Set ℂ}
    (hMA:TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J XA YA)
    (hMB:TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J XB YB)
    {u v:ℂ}
    (hx:(criticalIter d a)^[N-1] Next.y∈XA)
    (hy:(criticalIter d b)^[N-1] Mate.y∈XB)
    (hu:u∈YA)(hv:v∈YB)
    (hU:Ja ((criticalIter d a)^[N-1] Next.y)=u)
    (hV:Jb ((criticalIter d b)^[N-1] Mate.y)=v)
    {A:ℝ}(hA:A∈landingAngles d hd C.Ca.a u):
    ∃Seed:OriginalForwardRankSeed hd a S.base.left.L,∃x':ℂ,
      x'=(criticalIter d b)^[N-1] Mate.y∧x'∈littleFill S.base.right.L∧
      Seed.A∈landingAngles d hd b x'∧
      Ja Seed.x=u∧Jb x'=v∧
      (Tendsto (fun t=>globalPhi d hd C.Ca.a (Ja
        (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle Seed.A) t))) (𝓝[>]0) (𝓝 (phaseAngle A)))∧
      (Tendsto (fun t=>globalPhi d hd C.Cb.a (Jb
        (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle Seed.A) t))) (𝓝[>]0) (𝓝 (phaseAngle A))) :=by
  obtain ⟨Seed,hq,hxSeed,hSeedAngle,hyFill,hLandB⟩:=
    actual_forward_rank_seed_from_first_band hd hN ha hb Next Mate ht hRa hRb
  let y:ℂ:=(criticalIter d b)^[N-1] Mate.y
  have hExact:ExactPeriodicPoint d a Seed.x Next.p:=hxSeed.symm ▸ exact_periodic_shift Next.hy (N-1)
  have hExactB:ExactPeriodicPoint d b y Next.p:=exact_periodic_shift hYPer (N-1)
  have hPortrait:=actual_anchor_portrait_from_fixed_common_phase hd (Nat.mul_pos hN Seed.hq)
    ha hb hCut hExact hExactB Seed.hA hLandB Seed.hFix
  have hJu:Ja Seed.x=u:=hxSeed ▸ hU
  have hSv:Seed.x∈XA:=hxSeed ▸ hx
  have hJiA:InjOn C.Ca.J XA:=fun z _ w _ he=>Ja.injective (by rwa[hJa,hJa])
  have hJiB:InjOn C.Cb.J XB:=fun z _ w _ he=>Jb.injective (by rwa[hJb,hJb])
  have hSingA:=actual_singleton_global_match_of_actual_member hd hJiA hSv hu
    ((hJa _).symm.trans hJu) hMA
  have hSingB:=actual_singleton_global_match_of_actual_member hd hJiB hy hv
    ((hJb _).symm.trans hV) hMB
  obtain ⟨Seed',_,hX,hL,hLimA,hLimB,_⟩:=
    actual_fixed_paired_seed_and_complete_grid_before_Q (M:=M) hd hN ha hb C P hAligned Ja Jb hJa hJb
      hα hβ hInfA hInfB Band Seed hExact hyFill hJu hV hSingA hSingB hPortrait hA
  exact ⟨Seed',y,rfl,hyFill,hL,hX ▸ hJu,hV,hLimA,hLimB⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
