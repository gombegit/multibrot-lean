/-
Direct bounded pure satellite tail rigidity using ONLY the independently
derived homogeneous marked width. No mixed full-K modulus, Cheraghi
statement, record-gain hypothesis or final MLC assertion is imported.
The actual two coherent model profiles and their uniform metric towers
are supplied to the verified-shape fixed-origin QC rigidity consumer.
-/
module
public import GeneralMultibrot.ActualB13OriginalRigidityFromALOriginWidths
public import GeneralMultibrot.ActualH4BalancedWidthStandalone
public import GeneralMultibrot.ActualB13CoherentRecordPhysicalProfiles
public import GeneralMultibrot.PreperiodicParameterLanding
public import GeneralMultibrot.ActualB13BoundedALOriginWithModelPhysicalTowers
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualStrongPairedSatelliteCensus GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualGlobalMixedCensus GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualGRStageSemicontinuity (stageZeroSurvivor)
open GeneralMultibrot.ActualALBoundedModelCellTower
open GeneralMultibrot.PreperiodicParameterLanding (canonicalExteriorData canonicalExteriorData_eq)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 6500000

theorem actual_bounded_exact_raw_tail_rigidity_from_balanced_only {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (haB:a∈frontier (multibrotSet d))(hCut:Indistinguishable d a b)
    (V:ℕ→MixedState d hd a b)
    (N:ℕ)(T:PhysicalTower d hd (canonicalExteriorData d hd) a b (V N).1)
    (hRaw:∀i,ActualSatelliteStep hd (V (N+i)) (V (N+i+1)))
    (hPer:∀i,towerPeriod (V N).1 T.q i=(V (N+i)).1)
    (hFillA:∀i,stageZeroSurvivor (T.stage i).S a=littleFill (V (N+i+1)).2.base.left.L)
    (hFillB:∀i,stageZeroSurvivor (T.stage i).S b=littleFill (V (N+i+1)).2.base.right.L)
    (hBound:∃bound:ℕ,∀i,T.q i≤bound):a=b:=by
  classical
  obtain ⟨bound,hBound⟩:=hBound
  let E:=canonicalExteriorData d hd
  have hE:=canonicalExteriorData_eq d hd
  let s:ℕ→PairState d hd a b:=fun i=>V (N+i)
  have hs:∀i,ActualSatelliteStep hd (s i) (s (i+1)):=by
    intro i
    change ActualSatelliteStep hd (V (N+i)) (V (N+(i+1)))
    rw [show N+(i+1)=N+i+1 by omega]
    exact hRaw i
  have hPer':∀i,towerPeriod (s 0).1 T.q i=(s i).1:=by
    intro i
    change towerPeriod (V N).1 T.q i=(V (N+i)).1
    exact hPer i
  have hFillA':∀i,stageZeroSurvivor (T.stage i).S a=littleFill (s (i+1)).2.base.left.L:=by
    intro i
    change stageZeroSurvivor (T.stage i).S a=littleFill (V (N+(i+1))).2.base.left.L
    rw [show N+(i+1)=N+i+1 by omega]
    exact hFillA i
  have hFillB':∀i,stageZeroSurvivor (T.stage i).S b=littleFill (s (i+1)).2.base.right.L:=by
    intro i
    change stageZeroSurvivor (T.stage i).S b=littleFill (V (N+(i+1))).2.base.right.L
    rw [show N+(i+1)=N+i+1 by omega]
    exact hFillB i
  obtain ⟨C,P,_,hAligned,bA,bB,α,β,hAQ,hBQ,hα,hβ,hAi,hBi,hHA,hHB⟩:=
    actual_main_identity_aligned_hybrid_charts hd ha hb hCut (s (0+1))
  let Ja:=hAQ.1.1.homeomorph C.Ca.J
  let Jb:=hBQ.1.1.homeomorph C.Cb.J
  have hJa(z:ℂ):Ja z=C.Ca.J z:=IsHomeomorph.homeomorph_apply _ _ _
  have hJb(z:ℂ):Jb z=C.Cb.J z:=IsHomeomorph.homeomorph_apply _ _ _
  have hQA:NoWanderingDomains.IsQCAnalytic Ja bA:=hAQ
  have hQB:NoWanderingDomains.IsQCAnalytic Jb bB:=hBQ
  have hAi':Tendsto (fun z:ℂ=>Ja z/z) (cobounded ℂ) (𝓝 α):=by simpa only[hJa] using hAi
  have hBi':Tendsto (fun z:ℂ=>Jb z/z) (cobounded ℂ) (𝓝 β):=by simpa only[hJb] using hBi
  have hHA':∀ᵐ z:ℂ,z∈littleFill (s (0+1)).2.base.left.L→DifferentiableAt ℂ Ja z:=by
    have he:(Ja:ℂ→ℂ)=C.Ca.J:=funext hJa
    simpa only[he] using hHA
  let T':PhysicalTower d hd E a b (s 0).1:=by simpa only[s,Nat.add_zero,E] using T
  obtain ⟨O,Ta,Tb,hTqa,hTqb,hTsa,hTsb⟩:=actual_bounded_raw_tail_AL_origin_with_model_physical_towers hd E hE ha hb hCut s hs
    0 C Ja Jb hJa hJb T' hPer' hFillA' hFillB' hBound
  let MA:=actualChooseShiftedModelMarkedSystems O.Ua hE C.Ca.ha O.Sa O.Aa O.nextA
  let MB:=actualChooseShiftedModelMarkedSystems O.Ub hE C.Cb.ha O.Sb O.Ab O.nextB
  have hba:∀k,Ta.q k≤bound:=by
    intro k;rw[hTqa];exact (O.Ua.bound k).2
  have hbb:∀k,Tb.q k≤bound:=by
    intro k;rw[hTqb];exact (O.Ub.bound k).2
  obtain ⟨Xa⟩:=actual_coherent_record_physical_profile O.Ua hE C.Ca.ha Ta hTqa hTsa O.Sa O.Aa O.nextA MA
  obtain ⟨Xb⟩:=actual_coherent_record_physical_profile O.Ub hE C.Cb.ha Tb hTqb hTsb O.Sb O.Ab O.nextB MB
  have hBound₂:2≤bound:=(O.Ua.bound 0).1.trans (O.Ua.bound 0).2
  obtain ⟨B,hB,hWidth⟩:=actual_H4_uniform_balanced_width_cap_direct hd hBound₂ E hE
  have hBa:0<B:=hB
  have hBb:0<B:=hB
  have hWa:=hWidth C.Ca.ha O.Ua Ta hba O.Sa MA Xa
  have hWb:=hWidth C.Cb.ha O.Ub Tb hbb O.Sb MB Xb
  exact actual_original_rigidity_from_AL_origin_widths hd E hE ha hb haB hCut s hs 0 C P hAligned
    Ja Jb hJa hJb hQA hQB hα hβ hAi' hBi' hHA' O hBa hBb MA MB
    (by simpa only[actualShiftedModelWidth,actualShiftedModelCentralIndex] using hWa)
    (by simpa only[actualShiftedModelWidth,actualShiftedModelCentralIndex] using hWb)

end GeneralMultibrot.ActualNormalizedFilledEnd
