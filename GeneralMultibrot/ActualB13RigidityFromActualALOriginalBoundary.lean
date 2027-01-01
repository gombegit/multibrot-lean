/-  Model frontier is now a consequence of the original all-repelling boundary plus the actual hub-chart AE hybrid property and true finite satellite-contact census. The full grand-orbit null exceptional set is removed. The original-return transfer is retained separately. -/
module
public import GeneralMultibrot.ActualB13RigidityFromActualALSource
public import GeneralMultibrot.ActualB13TrackedGrandContactModelFrontier
public import GeneralMultibrot.ActualAKLSSharedNormalizedChartsExactAE
public import GeneralMultibrot.ActualAKLSPhysicalModelEquality
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology MeasureTheory
open GeneralMultibrot.ActualAKLSPhysicalModelEquality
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

theorem actual_bounded_retained_rigidity_from_actual_AL_original_boundary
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
    (haB:a∈frontier (multibrotSet d))
    (hHybridA:∀ᵐ z:ℂ,z∈littleFill S.base.left.L→DifferentiableAt ℂ Ja z)
    (hBA:0<Ba)(hBB:0<Bb){Ls:ℝ}(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls):
    C.Ca.a=C.Cb.a:=by

  classical
  have hModelBoundary: C.Ca.a∈frontier (multibrotSet d):=
    (actual_tracked_grand_contact_model_frontier hd hN ha haB S.base.left C.Ca Ja hJa hQA hHybridA).1
  exact actual_bounded_retained_rigidity_from_actual_AL_source hd hN Ext hExt ha hb C P hCut hAligned
    Ja Jb hJa hJb hQA hQB hα hβ hInfA hInfB hCcap Control T Ua Ub Ta Tb hpA hpB hqA hqB
    hUaP hUbP hUaQ hUbQ hModelA hModelB hImageA hImageB Ra Rb hA0 hB0 hNestA hNestB hRa hRb
    hX0A hX0B hYA hYB hModelBoundary hBA hBB hLs0 hLs

/-- The equality of normalized parameters produces an ACTUAL original
return-neighborhood QC conjugacy and all original pulled-ray labels.
This conclusion is intentionally distinct from original full-cycle
rigidity; the latter requires its physical whole-cycle extension. -/
theorem actual_bounded_model_equality_original_return_comparison
    {d N:ℕ}(hd:2≤d){a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    {βa βb:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic C.Ca.J βa)(hQB:NoWanderingDomains.IsQCAnalytic C.Cb.J βb)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (hEq:C.Ca.a=C.Cb.a):
    ∃H:ℂ→ℂ,∃βH:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H βH∧H 0=0∧
      H ''littleFill S.base.left.L=littleFill S.base.right.L∧
      (∀z:ℂ,C.Cb.J (H z)=C.Ca.J z)∧
      (∃U:Set ℂ,IsOpen U∧littleFill S.base.left.L⊆U∧
        ∀z∈U,(criticalIter d b)^[N] (H z)=H ((criticalIter d a)^[N] z))∧
      ∀m w,w∈physicalFullPulledPhases S.base.left m C.x→
        ∃z∈littleFill S.base.left.L,
          Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a w) (𝓝[>]0) (𝓝 z)∧
          Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b w) (𝓝[>]0) (𝓝 (H z)):=by
  simpa only[one_mul] using actual_physical_return_comparison_of_model_equality hd ha hb C P hQA hQB
    (ω:=(1:ℂ)) (by simp) (by simpa using hEq.symm)
    (fun m w hw=>by simpa only[one_mul] using (hAligned m w hw).symm)

end GeneralMultibrot.ActualNormalizedFilledEnd
