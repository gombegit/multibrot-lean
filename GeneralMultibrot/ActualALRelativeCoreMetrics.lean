/- Recovery reconstruction: exact local omitted-end source metric
on every same relative sewn original core and selected thin disk.
The degree uses the real local sheet count, not d^(s*p). All
finite outgoing support tests are those chosen before the contour. -/
module
public import GeneralMultibrot.ActualALRelativeAllTestTrim
public import GeneralMultibrot.ActualALSewnCoreMetricSeeds
public import GeneralMultibrot.ActualALSewnPhysicalDiskLabels
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal BigOperators
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRArbitraryBaseTower GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnRelativePaletteGeometry GeneralMultibrot.ActualALSewnRelativeThin
open GeneralMultibrot.ActualALRelativeAllTestTrim GeneralMultibrot.ActualALEscapeAllEndTests
open GeneralMultibrot.ActualALSewnCoreMetricSeeds GeneralMultibrot.ActualALSewnPhysicalDiskLabels
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.CanonicalPeriodicGapArea GeneralMultibrot.ActualPrimitiveEndMetricPhysicalCoordinate
open GeneralMultibrot.ActualPrimitiveMarkedGapLength (TargetLiftMetricControl)
namespace GeneralMultibrot.ActualALRelativeCoreMetrics
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
variable {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
variable {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N level:ℕ}(A:PhysicalLagContext G V A₀ N)
variable {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A level T')
variable (s:ℕ)(U:RelativeFineTimeData A M (s*(towerPeriod 1 T'.relative (level+1))))
variable [NeZero (towerPeriod 1 T'.relative (level+1))]
variable (B:PaletteGeometry A M s U)(w₀:target U.R)
variable (L:LowSystem (M.marked.B.S).S)
variable {w Wout:ℝ}(Ar:Arcs (towerPeriod 1 T'.relative (level+1)) 1 w Wout 53)
variable (arc:Ar.Arc→Arc (M.marked.B.S).P (M.marked.B.S).h)
variable (Z:AllTestTrim A M s U B w₀ L Ar arc)
local notation "p₀"=>towerPeriod 1 T'.relative (level+1)

include B in
theorem actual_original_target_regular:(physicalDomain (A.time.A 0).D (targetPalette A M))⊆target U.R:=by
  intro z hz
  exact ⟨hz.1,fun h=>hz.2 (B.punctureSub h)⟩
include B in
theorem actual_original_source_regular:(physicalDomain (A.time.A (s*p₀)).D (sourcePalette A M s U))⊆source U.R:=by
  intro z hz
  exact ⟨hz.1,actual_original_target_regular A M s U B (U.f hz)⟩
theorem actual_original_source_open:IsOpen (physicalDomain (A.time.A (s*p₀)).D (sourcePalette A M s U)):=by
  apply (A.time.A (s*p₀)).Dopen.sdiff
  exact isClosed_iUnion_of_finite fun j=>((U.P.compact j).image (A.time.A (s*p₀)).H.continuous).isClosed

theorem actual_thin_puncture_count(i:ZMod p₀):
    (punctures U.R∩(Z.thin.thin.M).V i).encard≤s:=by
  have hSub:punctures U.R∩(Z.thin.thin.M).V i⊆punctures U.R∩(targetPalette A M) (phase i):=by
    intro z hz
    refine ⟨hz.1,?_⟩
    rw[Z.thin.thin.hV] at hz
    rcases hz.2 with h|⟨v,hv,rfl⟩
    · exact h
    · have hM:(M.marked.B.S).P (some (phase i)) v∈(physicalDomain (A.time.A 0).D (targetPalette A M)):=
        ((M.marked.B.S).S.af (some (phase i))).maps
          (S_mono ((Z.thin.thin.hR i).2.1.le.trans (half_le_self ((M.marked.B.S).S.pos _).le)) hv)
      exact False.elim (hM.2 (B.punctureSub hz.1))
  exact (Set.encard_le_encard hSub).trans (B.punctureCount (phase i))

theorem actual_relative_core_degree(j:Fin U.P.m):
    (U.L j).e.toNat≤deg B.D w₀ (Z.thin.thin.M) (Z.thin.F j):=by
  let I:=Z.thin.F j
  let i:=ov B.D w₀ (Z.thin.thin.M) I
  let a:=diskRep B.D w₀ (Z.thin.thin.M) I
  have hi:U.P.index j=phase i:=by
    change U.P.index j=phase (ov B.D w₀ (Z.thin.thin.M) (Z.thin.F j))
    rw[Z.thin.phaseLabel]
    exact ((ZMod.finEquiv p₀).symm_apply_apply _).symm
  have hCore:(sourcePalette A M s U) j⊆openDisk B.D w₀ (Z.thin.thin.M) (dk B.D w₀ (Z.thin.thin.M) i a):=by
    dsimp[i,a]
    rw[diskRep_spec]
    exact Z.thin.coreInside j
  have hMove : ∀ k, U.P.index j = k →
      ∃ Cov:MarkedCoverIso (U.S.P (some j)) ((M.marked.B.S).P (some k)) U.R.G
        (U.S.h (some j)) ((M.marked.B.S).h (some k)), Cov.e=(U.L j).e ∧ Cov.R=(U.L j).R := by
    intro k hk
    subst k
    exact ⟨U.L j, rfl, rfl⟩
  obtain ⟨Cov,hCov,hCovR⟩ := hMove (phase i) hi
  have hD:=actual_marked_core_degree_bound B.D w₀ (Z.thin.thin.M) hd Z.thin.thin.hJ Z.thin.thin.hJV Z.thin.thin.hReg
    (U.S.S.af (some j)) ((M.marked.B.S).S.af (some (phase i))) Cov
    (actual_original_source_regular A M s U B) (actual_original_target_regular A M s U B)
    i a (actual_thin_puncture_count A M s U B w₀ L Ar arc Z i) hCore
  rw[hCov,diskRep_spec] at hD
  exact hD

/-- One actual metric for each original source core and arbitrary
finite selected orientation test, exactly at the preselected
source/target strip coordinates. -/
theorem actual_relative_core_metric(j:Fin U.P.m)(tag:Tag Ar)
    (hTag:phase tag.1=U.P.index j):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧
      (∫⁻z,ρ z^2)≤ENNReal.ofReal (deg B.D w₀ (Z.thin.thin.M) (Z.thin.F j)*(ActualALEscapeAllEndTests.B Ar tag+1))∧
      TargetLiftMetricControl (U.S.P (some j)) (U.L j).R ((M.marked.B.S).h (some (U.P.index j))) (Z.test tag).ε
        ((·/((M.marked.B.S).h (some (U.P.index j)))) '' Cm (fun u=> -(Z.test tag).r u) (fun u=> -(Z.test tag).l u)) ρ:=by
  have hMove : ∀ k, U.P.index j = k →
      ∃ Cov:MarkedCoverIso (U.S.P (some j)) ((M.marked.B.S).P (some k)) U.R.G
        (U.S.h (some j)) ((M.marked.B.S).h (some k)), Cov.e=(U.L j).e ∧ Cov.R=(U.L j).R := by
    intro k hk
    subst k
    exact ⟨U.L j, rfl, rfl⟩
  obtain ⟨Cov,hCov,hCovR⟩ := hMove (phase tag.1) hTag.symm
  have hD:Cov.e.toNat≤deg B.D w₀ (Z.thin.thin.M) (Z.thin.F j):=by rw[hCov];exact actual_relative_core_degree A M s U B w₀ L Ar arc Z j
  obtain ⟨ρ,hρ,hArea,hTest⟩:=actual_end_test_source_metric Ar arc tag (Z.test tag) (U.S.S.af (some j))
    (actual_original_source_open A M s U) Cov hD ((M.marked.B.S).S.pos _)
  refine ⟨ρ,hρ,hArea,?_⟩
  change TargetLiftMetricControl (U.S.P (some j)) (U.L j).R ((M.marked.B.S).h (some (U.P.index j))) _ _ _
  rw [hCovR] at hTest
  simp only [ActualALEscapeAllEndTests.K,hTag] at hTest
  exact @hTest
end GeneralMultibrot.ActualALRelativeCoreMetrics
