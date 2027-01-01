/-
Direct standalone final dispatcher. No periodic-impression callback,
old conditional H4 dispatcher, mixed full-roof width, or additional
rigidity hypothesis. See the repository verification scripts for the dependency audit.
-/
module
public import GeneralMultibrot.ActualB13MixedTailRetainsPrimitiveWitness
public import GeneralMultibrot.ActualH4BalancedRawTailDirectRigidity
public import GeneralMultibrot.ActualPrimitiveStandaloneActualGeneratorRigidity
public import GeneralMultibrot.ActualAKLSRecurrentOriginalPlane
public import GeneralMultibrot.ActualFinitePrefixParameterRigidity
public import GeneralMultibrot.ActualUnboundedTailCopyShrinkage
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualRepellingBoundaryPairReduction GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualGlobalMixedCensus GeneralMultibrot.ActualMarkedMixedPhysicalTower
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualSharedRelativeMixedEntryMarked GeneralMultibrot.PreperiodicParameterLanding
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualMarkedMixedDividingCensus GeneralMultibrot.ActualFinitePrefixParameterRigidity
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualUnboundedTailCopyShrinkage GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDensity
open GeneralMultibrot.ActualAKLSIdentityDividingCensus
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualStrongPairedSatelliteCensus
open GeneralMultibrot.ActualAKLSRecurrentOriginalPlane
open GeneralMultibrot.ActualPrimitiveStandaloneActualGeneratorRigidity
namespace GeneralMultibrot.ActualGeneralMultibrotLocalConnectedDirect

/-- Local connectivity for the genuine bounded critical orbit locus.
Finite nonreturn, recurrent principal, unbounded satellite, bounded
satellite, and actual infinitely marked primitive branches are all
dispatched on the SAME endpoint-preserving physical generator. -/
theorem multibrot_locallyConnected_of_two_le {d:ℕ}(hd:2≤d):
    LocallyConnectedSpace (multibrotSet d):=by
  apply actual_multibrot_lc_of_boundary_repelling_pair_separation hd
  intro a b ha hb haB hbB hCut
  let E:=canonicalExteriorData d hd
  have hE:=canonicalExteriorData_eq d hd
  obtain ⟨V,hV,hA,hB,hEndpoint,hCase⟩:=
    actual_generator_stop_or_finite_primitive_or_rigid hd ha hb hCut
  rcases hCase with ⟨m,hStep,hStop⟩|⟨hNext,hGrowth,hTail⟩
  · obtain ⟨C,hMain,bA,bB,α,β,hAQ,hBQ,hα,hβ,hαInf,hβInf,T,hEntry,hTest,hStop⟩:=hStop
    rcases hStop with ⟨j,W,hW,hWNext,hNo⟩|⟨W,hW,hWNext,hG⟩
    · exact actual_finite_prefix_terminal_nonreturn_pair_eq hd E hE ha hb hCut V hV m hStep (W j) one_pos hNo
    · exact actual_recurrent_principal_original_parameter_rigidity hd ha hb haB hbB hCut V hV hA hB m hStep C hMain
        bA bB α β hAQ hBQ hα hβ hαInf hβInf T hEntry hTest W hW hWNext hG
  · rcases hTail with ⟨N₀,hFinite⟩|hRigid
    · rcases actual_marked_mixed_infinite_marked_primitive_or_exact_raw_physical_tower hd E hE ha hb hCut V
        (fun i=>(hNext i).1) hGrowth with ⟨hMany,hDA,hDB⟩|⟨N,T,hRaw,hPer,hFillA,hFillB⟩
      · obtain ⟨n,hn,hPrim⟩:=hMany N₀
        exact False.elim (hFinite n hn hPrim)
      · by_cases hUnbounded:∀B:ℕ,∃j:ℕ,B<T.q j
        · have hSingleton:=actual_unbounded_satellite_tower_singleton hd T hUnbounded
          have hbIn:b∈⋂i:ℕ,(T.stage i).S.copy:=mem_iInter.2 T.member_right
          rw[hSingleton,mem_singleton_iff] at hbIn
          exact hbIn.symm
        · push Not at hUnbounded
          exact actual_bounded_exact_raw_tail_rigidity_from_balanced_only hd ha hb haB hCut V N T
            hRaw hPer hFillA hFillB hUnbounded
    · exact hRigid

end GeneralMultibrot.ActualGeneralMultibrotLocalConnectedDirect
