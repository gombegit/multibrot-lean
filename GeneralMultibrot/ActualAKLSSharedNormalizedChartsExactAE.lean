/- Actual shared relative charts using the genuinely globally
normalized straightening witnesses. The existing common-part
construction is preserved, rather than guessing new chart labels. -/
module
public import GeneralMultibrot.ActualAKLSSharedNormalizedCharts
public import GeneralMultibrot.ActualAKLSGlobalHybridChartExactAE
public import GeneralMultibrot.ActualSharedRelativeChartSelection
public import GeneralMultibrot.ActualAKLSGlobalHybridChart

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCommonInitialPortrait GeneralMultibrot.ActualCommonSatelliteInitialChoice
open GeneralMultibrot.ActualCommonRayPairOrbitTransfer GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.ActualPeriodicLandingSurvivorTransfer GeneralMultibrot.ActualInitialSatelliteSurvivorData
open GeneralMultibrot.ActualSatelliteMarkedIntersections GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
open GeneralMultibrot.ActualHybridChildSurvivorCharacterization
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualIntrinsicDividerCharacteristic GeneralMultibrot.ActualHybridIntrinsicDivider
open GeneralMultibrot.ActualLiftSatelliteModelSurvivors GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualPairedSatelliteLift GeneralMultibrot.ActualSuppliedChartCommonCharacteristic
open GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualRelativeSlitGraph
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRelativeProtectedMarkPiece GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSGlobalHybridChart
open Bornology
namespace GeneralMultibrot.ActualAKLSSharedNormalizedCharts
set_option maxHeartbeats 4000000

theorem actual_shared_global_normalized_hybrid_charts_exists {d n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (S:StrongPairedReturn d hd a b n):
    ∃C:SharedRelativeCharts S,
      ∃bA bB:NoWanderingDomains.BeltramiCoeff,∃α β:ℂ,
      NoWanderingDomains.IsQCAnalytic C.Ca.J bA∧NoWanderingDomains.IsQCAnalytic C.Cb.J bB∧
      α≠0∧β≠0∧Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α)∧
      Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β)∧
      (∀ᵐ z:ℂ,z∈littleFill S.base.left.L→DifferentiableAt ℂ C.Ca.J z)∧
      (∀ᵐ z:ℂ,z∈littleFill S.base.right.L→DifferentiableAt ℂ C.Cb.J z):=by
  obtain ⟨Ca,bA,α,hCa,hα,hαInf,hHybridA⟩:=actual_global_normalized_model_chart_hybrid_exists hd S.base.hn ha S.base.left
  obtain ⟨Cb,bB,β,hCb,hβ,hβInf,hHybridB⟩:=actual_global_normalized_model_chart_hybrid_exists hd S.base.hn hb S.base.right
  obtain ⟨C,hC1,hC2⟩:=actual_shared_relative_charts_of_supplied_models hd ha hb hCut S Ca Cb
  exact ⟨C,bA,bB,α,β,hC1.symm ▸ hCa,hC2.symm ▸ hCb,hα,hβ,hC1.symm ▸ hαInf,hC2.symm ▸ hβInf,hC1.symm ▸ hHybridA,hC2.symm ▸ hHybridB⟩

end GeneralMultibrot.ActualAKLSSharedNormalizedCharts
