/-  Literal physical tower + its SAME two fixed AL model towers + exact shifted metric width towers yield normalized parameter rigidity, with no original Stage-origin or finite-comparison assumptions. -/
module
public import GeneralMultibrot.ActualB13RigidityFromExactShiftedOriginalStageOrigins
public import GeneralMultibrot.ActualB13OriginStagesFromActualALSource
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 15000000

theorem actual_bounded_retained_rigidity_from_actual_AL_source
    {d N:ℕ}(hd:2≤d)(hN:0<N)
    (Ext:ExteriorData d)(hExt:∀c,Ext.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hCut:Indistinguishable d a b)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    {βa βb:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic Ja βa)(hQB:NoWanderingDomains.IsQCAnalytic Jb βb)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInfA:Tendsto (fun z:ℂ=>Ja z/z) (cobounded ℂ) (𝓝 α))
    (hInfB:Tendsto (fun z:ℂ=>Jb z/z) (cobounded ℂ) (𝓝 β))
    {Ccap:ℝ}(hCcap:1≤Ccap)(Control:FixedRankPatchControl hd a b C.Ca.a C.Cb.a Ja Jb Ccap)
    {bound:ℕ}{Ba Bb:ℝ}
    (T:PhysicalTower d hd Ext a b N)
    (Ua:BoundedTower hd Ext C.Ca.a bound)(Ub:BoundedTower hd Ext C.Cb.a bound)
    (Ta:Tower hd C.Ca.a bound Ba)(Tb:Tower hd C.Cb.a bound Bb)
    (hpA:∀j,Ta.p j=towerPeriod 1 T.q (j+1))(hpB:∀j,Tb.p j=towerPeriod 1 T.q (j+1))
    (hqA:∀j,Ta.q j=T.q (j+1))(hqB:∀j,Tb.q j=T.q (j+1))
    (hUaP:Ua.period=towerPeriod 1 T.q)(hUbP:Ub.period=towerPeriod 1 T.q)
    (hUaQ:Ua.relative=T.q)(hUbQ:Ub.relative=T.q)
    (hModelA:∀j,littleFill (Ta.L j)=Ua.zero j)(hModelB:∀j,littleFill (Tb.L j)=Ub.zero j)
    (hImageA:∀j,Ua.zero j=C.Ca.J ''stageZeroSurvivor (T.stage j).S a)
    (hImageB:∀j,Ub.zero j=C.Cb.J ''stageZeroSurvivor (T.stage j).S b)
    (Ra:∀j,TrackedReturn d hd a (towerPeriod N T.q j))
    (Rb:∀j,TrackedReturn d hd b (towerPeriod N T.q j))
    (hA0:littleFill (Ra 0).L=littleFill S.base.left.L)(hB0:littleFill (Rb 0).L=littleFill S.base.right.L)
    (hNestA:∀j,littleFill (Ra (j+1)).L⊆littleFill (Ra j).L)
    (hNestB:∀j,littleFill (Rb (j+1)).L⊆littleFill (Rb j).L)
    (hRa:∀j,stageZeroSurvivor (T.stage j).S a=littleFill (Ra (j+1)).L)
    (hRb:∀j,stageZeroSurvivor (T.stage j).S b=littleFill (Rb (j+1)).L)
    (hX0A:Ta.X₀={(Ta.cell 0).y})(hX0B:Tb.X₀={(Tb.cell 0).y})
    (hYA:∀n,Ta.y n=(Ta.cell (n+1)).y)(hYB:∀n,Tb.y n=(Tb.cell (n+1)).y)
    (haB:C.Ca.a∈frontier (multibrotSet d))
    (hBA:0<Ba)(hBB:0<Bb){Ls:ℝ}(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls):
    C.Ca.a=C.Cb.a:=by

  classical
  obtain ⟨O⟩:=actual_shifted_origin_stages_from_actual_AL_source (Ca:=C.Ca) (Cb:=C.Cb)
    T Ua Ub Ta Tb hpA hpB hqA hUaP hUbP hUaQ hUbQ hModelA hModelB hImageA hImageB
    Ra Rb hA0 hB0 hNestA hNestB hRa hRb
  exact actual_bounded_retained_rigidity_from_exact_shifted_original_stages hd hN Ext hExt ha hb C P hCut hAligned
    Ja Jb hJa hJb hQA hQB hα hβ hInfA hInfB hCcap Control Ta Tb
    (fun n=>(hpA n).trans (hpB n).symm) (fun n=>(hqA n).trans (hqB n).symm)
    O hX0A hX0B hYA hYB haB hBA hBB hLs0 hLs

end GeneralMultibrot.ActualNormalizedFilledEnd
