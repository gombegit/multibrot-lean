/-  Choose the original antecedent of the already fixed model
seed phase before constructing Q. The same true original
portrait and pre-Q aligned model phase dictionaries guarantee
the same chosen model phase on the paired side. Rebuild the
original complete ray grid at this seed, without changing raw
bands. This avoids a Q/seed choice circularity. -/
module
public import GeneralMultibrot.ActualB13OriginalSeedExactModelPhase
public import GeneralMultibrot.ActualB13FixedCommonSeedModelPhase
public import GeneralMultibrot.ActualB13OriginalGridWithFullRawCuts
@[expose] public section
noncomputable section
open Bornology GeneralMultibrot.DynamicalRays
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalBoettcher (globalChi globalPhi)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.ActualSatellitePortraitCard (actualLandedPhases)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4600000

theorem actual_fixed_paired_seed_and_complete_grid_before_Q
    {d N M p:ℕ}(hd:2≤d)(hN:0<N){a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInfA:Tendsto (fun z:ℂ=>Ja z/z) (cobounded ℂ) (𝓝 α))
    (hInfB:Tendsto (fun z:ℂ=>Jb z/z) (cobounded ℂ) (𝓝 β))
    {ι:Type}[Finite ι](Band:ι→OriginalRawRankBand hd a S.base.left.L)
    (Seed:OriginalForwardRankSeed hd a S.base.left.L)(hExact:ExactPeriodicPoint d a Seed.x p)
    {y x₀ y₀:ℂ}(hy:y∈littleFill S.base.right.L)
    (hX:Ja Seed.x=x₀)(hY:Jb y=y₀)
    (hMatchA:TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J {Seed.x} {x₀})
    (hMatchB:TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J {y} {y₀})
    (hPortrait:actualLandedPhases d hd a Seed.x=actualLandedPhases d hd b y)
    {A:ℝ}(hA:A∈landingAngles d hd C.Ca.a x₀):
    ∃Seed':OriginalForwardRankSeed hd a S.base.left.L,
      Seed'.q=Seed.q∧Seed'.x=Seed.x∧Seed'.A∈landingAngles d hd b y∧
      (Tendsto (fun t=>globalPhi d hd C.Ca.a (Ja
        (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle Seed'.A) t))) (𝓝[>]0) (𝓝 (phaseAngle A)))∧
      (Tendsto (fun t=>globalPhi d hd C.Cb.a (Jb
        (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle Seed'.A) t))) (𝓝[>]0) (𝓝 (phaseAngle A)))∧
      ∃G:OriginalGridRegistry Band Seed' M,∃L:OriginalFullGrid Band Seed' M G,
        Finite (OriginalGridIndex Band M)∧Finite (OriginalFullGridIndex Band M):=by
  classical
  have hXa:C.Ca.J Seed.x=x₀:=(hJa _).symm.trans hX
  have hYb:C.Cb.J y=y₀:=(hJb _).symm.trans hY
  obtain ⟨Seed',hq,hx,hLandB,hLimA⟩:=actual_original_seed_exact_chosen_model_phase hd hN ha Seed hExact
    hXa hMatchA hPortrait hA
  have hLandA:Seed'.A∈landingAngles d hd a Seed.x:=hx ▸ Seed'.hA
  have hJAf:(Ja:ℂ→ℂ)=C.Ca.J:=funext hJa
  have hJBf:(Jb:ℂ→ℂ)=C.Cb.J:=funext hJb
  have hJa':IsHomeomorph C.Ca.J:=hJAf ▸ Ja.isHomeomorph
  have hJb':IsHomeomorph C.Cb.J:=hJBf ▸ Jb.isHomeomorph
  obtain ⟨A',hLA,hLB,hLimA',hLimB⟩:=actual_fixed_common_seed_model_phase hd ha hb C P hAligned hJa' hJb' hα hβ
    (by simpa only[hJa] using hInfA) (by simpa only[hJb] using hInfB)
    (X:={Seed.x}) (Y:={y}) (by simpa using Seed.hx) (by simpa using hy)
    (mem_singleton _) (mem_singleton _) hLandA hLandB hMatchA hMatchB
  have hPhase:phaseAngle A'=phaseAngle A:=tendsto_nhds_unique hLimA' hLimA
  rw[hPhase] at hLimB
  obtain ⟨hG,⟨G⟩⟩:=actual_complete_original_grid_registry hd hN ha S.base.left.L Band Seed' M
  letI:Finite (OriginalGridIndex Band M):=hG
  obtain ⟨hL,⟨L⟩⟩:=actual_original_registry_with_full_raw_cuts hd hN ha S.base.left.L Band Seed' G
  exact ⟨Seed',hq,hx,hLandB,by simpa only[hJa] using hLimA,by simpa only[hJb] using hLimB,G,L,hG,hL⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
