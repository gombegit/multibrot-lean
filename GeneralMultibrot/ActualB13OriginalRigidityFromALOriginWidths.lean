/-  Consume the actual marked width families of ONE retained
raw-tail ALOrigin. The exact selected normalized charts are
used throughout model comparison and final original-plane
pullback. The only analytic input here is the actual width
bound on these same marked systems; no geometric or rank data
are reselected. -/
module
public import GeneralMultibrot.ActualB13BoundedALOriginFromGivenPhysicalTower
public import GeneralMultibrot.ActualB13RigidityFromActualALOriginalBoundary
public import GeneralMultibrot.ActualB13AlignedMainIdentityHybridCharts
public import GeneralMultibrot.ActualB13FixedRankPatchControl
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualStrongPairedSatelliteCensus GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 7000000

theorem actual_original_rigidity_from_AL_origin_widths {d bound:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(haB:a∈frontier (multibrotSet d))
    (hCut:Indistinguishable d a b)
    (s:ℕ→PairState d hd a b)(hs:∀i,ActualSatelliteStep hd (s i) (s (i+1)))
    (j:ℕ)(C:SharedRelativeCharts (s (j+1)).2)(P:PhaseFamily C)
    (hAligned:∀n w,w∈physicalFullPulledPhases (s (j+1)).2.base.left n C.x→P.Ha n w=P.Hb n w)
    (Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    {βa βb:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic Ja βa)(hQB:NoWanderingDomains.IsQCAnalytic Jb βb)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInfA:Tendsto (fun z:ℂ=>Ja z/z) (Bornology.cobounded ℂ) (𝓝 α))
    (hInfB:Tendsto (fun z:ℂ=>Jb z/z) (Bornology.cobounded ℂ) (𝓝 β))
    (hHybrid:∀ᵐ z:ℂ,z∈littleFill (s (j+1)).2.base.left.L→DifferentiableAt ℂ Ja z)
    (O:ActualBoundedRawTailALOrigin (bound:=bound) (E:=E) s j C)
    {Ba Bb:ℝ}(hBa:0<Ba)(hBb:0<Bb)
    (MA:∀n,MarkedSystem {z:ℂ|greenPotential d C.Ca.a z<1}
      (actualFlower (p:=towerPeriod 1 O.Ua.relative (n+1)) (q:=O.Ua.relative (n+1)) (O.Sa (n+1)).P.L))
    (MB:∀n,MarkedSystem {z:ℂ|greenPotential d C.Cb.a z<1}
      (actualFlower (p:=towerPeriod 1 O.Ub.relative (n+1)) (q:=O.Ub.relative (n+1)) (O.Sb (n+1)).P.L))
    (hWidthA:∀n,((MA n).h (some ⟨towerPeriod 1 O.Ua.relative (n+1)-1,
      by have h:0<towerPeriod 1 O.Ua.relative (n+1):=(O.Aa (n+1)).per.1;omega⟩))⁻¹≤Ba)
    (hWidthB:∀n,((MB n).h (some ⟨towerPeriod 1 O.Ub.relative (n+1)-1,
      by have h:0<towerPeriod 1 O.Ub.relative (n+1):=(O.Ab (n+1)).per.1;omega⟩))⁻¹≤Bb):a=b:=by
  classical
  obtain ⟨Ta,hPa,hqa,hXa,hX0a,hyA,_,hFillA,hCellA,hpa,_⟩:=
    actual_metric_tower_from_same_AL_stages_exact_anchor O.Ua hE O.Sa O.Aa O.baseA O.anchorA O.nextA MA hWidthA
  obtain ⟨Tb,hPb,hqb,hXb,hX0b,hyB,_,hFillB,hCellB,hpb,_⟩:=
    actual_metric_tower_from_same_AL_stages_exact_anchor O.Ub hE O.Sb O.Ab O.baseB O.anchorB O.nextB MB hWidthB
  have hpA(n:ℕ):Ta.p n=towerPeriod 1 O.T.q (n+1):=by rw[hpa,O.relativeA]
  have hpB(n:ℕ):Tb.p n=towerPeriod 1 O.T.q (n+1):=by rw[hpb,O.relativeB]
  have hqA(n:ℕ):Ta.q n=O.T.q (n+1):=by rw[hqa,O.relativeA]
  have hqB(n:ℕ):Tb.q n=O.T.q (n+1):=by rw[hqb,O.relativeB]
  obtain ⟨Control⟩:=actual_fixed_rank_patch_control hd ha.1 hb.1 C.Ca.ha.1 C.Cb.ha.1 Ja Jb 1
  obtain ⟨Ls,hLs⟩:=Real.smoothTransition.exists_forall_norm_deriv_le
  have hLs0:0≤Ls:=(norm_nonneg _).trans (hLs 0)
  have hEq:C.Ca.a=C.Cb.a:=actual_bounded_retained_rigidity_from_actual_AL_original_boundary
    hd (s (j+1)).2.base.hn E hE ha hb C P hCut hAligned Ja Jb hJa hJb hQA hQB hα hβ hInfA hInfB
    le_rfl Control O.T O.Ua O.Ub Ta Tb hpA hpB hqA hqB O.periodA O.periodB O.relativeA O.relativeB
    hFillA hFillB O.imageA O.imageB O.Ra O.Rb O.rootFillA O.rootFillB O.nestA O.nestB O.physicalFillA O.physicalFillB
    hX0a hX0b hyA hyB haB hHybrid hBa hBb hLs0 hLs
  have hQA':NoWanderingDomains.IsQCAnalytic C.Ca.J βa:=by simpa only [show (Ja : ℂ → ℂ) = C.Ca.J from funext hJa] using hQA
  have hQB':NoWanderingDomains.IsQCAnalytic C.Cb.J βb:=by simpa only [show (Jb : ℂ → ℂ) = C.Cb.J from funext hJb] using hQB
  have hInfA':Tendsto (fun z:ℂ=>C.Ca.J z/z) (Bornology.cobounded ℂ) (𝓝 α):=by simpa only[hJa] using hInfA
  have hInfB':Tendsto (fun z:ℂ=>C.Cb.J z/z) (Bornology.cobounded ℂ) (𝓝 β):=by simpa only[hJb] using hInfB
  exact actual_original_rigidity_from_equal_models_in_raw_tower hd ha hb hCut haB s hs j C P
    hQA' hQB' hα hβ hInfA' hInfB' hAligned hEq

end GeneralMultibrot.ActualNormalizedFilledEnd
