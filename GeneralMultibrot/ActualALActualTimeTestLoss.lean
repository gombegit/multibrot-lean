/- Finite true measured arbitrary-time masks. Convert exact
unique real selected tag into unique actual cross-island
physical gap; none retains the actual lower-lower compact
island. This is precisely the hypothesis of the genuine S5
fixed-label one-piece exclusion at its chosen rotation time,
and later the H4 literal middle gap. Source-only. -/
module
public import GeneralMultibrot.ActualALActualTimeTestProvider
public import GeneralMultibrot.ActualALRotationUniqueLiteralGap
public import GeneralMultibrot.ActualALOriginalStarTimeVisit
public import GeneralMultibrot.ActualALGlobalCanonicalStarDictionary
public import GeneralMultibrot.ActualALRelativePartialPhysicalS4Atlas
public import GeneralMultibrot.ActualALActualFirstOtherMetricRoute
public import GeneralMultibrot.ActualALOrientedPrimaryAuxiliaryTests
public import GeneralMultibrot.ActualALFirstOtherStarGap
public import GeneralMultibrot.ActualALGlobalOuterSeparatorMetric
public import GeneralMultibrot.ActualALZeroTimeDistinctPrimary
public import GeneralMultibrot.ActualALOldStarHostCapacity
public import GeneralMultibrot.ActualALInnerFixedStarHost
public import GeneralMultibrot.ActualALRelativePalettePrimary
public import GeneralMultibrot.ActualDLH4PhysicalRingTransports
public import GeneralMultibrot.ActualALModelSeparatorVisit
public import GeneralMultibrot.ActualALFixedRegistryLiteralMetricRoute
public import GeneralMultibrot.ActualALMeasuredH1GapDispatch
public import GeneralMultibrot.ActualALMeasuredOrientedLiteralIdentity
public import GeneralMultibrot.ActualALFixedCanonicalStarRegistry
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex unitInterval MeasureTheory
open scoped ENNReal BigOperators
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.ActualALWideSheetMiddleLines GeneralMultibrot.ActualALWideSheetEndCensus
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualALClassType GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualALWideSheetAtlas GeneralMultibrot.ActualALPhysicalCornerMass
open GeneralMultibrot.ActualALCoherentEscapeInitialData
open GeneralMultibrot.ActualALLiteralDepthMetricTests
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualALModelSeparatorVisit
open GeneralMultibrot.ActualALModelInverseStarGeometry GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualSeparatorPullback GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualCutCellSetup
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarPathClassification
open GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualALInnerFixedStarHost GeneralMultibrot.ActualALSheetMetricAggregate
open GeneralMultibrot.ActualPhaseAStarVisits GeneralMultibrot.ActualPhaseAOrbitCellIncidence
open GeneralMultibrot.ActualOuterCellSeparators GeneralMultibrot.ActualALFirstOtherStarGap
open GeneralMultibrot.ActualALPrimaryAuxiliaryTestAssembly GeneralMultibrot.ActualALStarWeightCapacity
open GeneralMultibrot.ActualALMeasuredStarSelection GeneralMultibrot.ActualALFullMeasuredLiftFlow
open GeneralMultibrot.ActualALIncidentAuxiliaryMetric
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4100000
local notation "Ipar" => Ioo (0:ℝ) 1

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)(Z:CoarseMarkAtlas A M P)(B:ActualCoarseAtlas A M P Z)
    (U:RelativeFineTimeData A M 1)(C₁:ArbitraryTimeFineMarkAtlas A M P 1 U)
    (hp:3≤towerPeriod 1 T'.relative (i+1))
    {l m:ℕ}{a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h}
    (D:MeasuredCanonicalFamily M.marked.B.S.S a)
    (Mrect:∀k,FullMarkedFlower M.marked.B.S.S (a k))
    (time:ℕ)
local notation "p₀" => towerPeriod 1 T'.relative (i+1)
local notation "t" => time
local notation "P₀" => M.marked.B.S.P
local notation "h₀" => M.marked.B.S.h
local notation "B₀" => A.time.A 0
local notation "Bₛ" => A.time.A t
local notation "B_l" => A.time.A l
local notation "K_b" => relativeCoarsePhysical A M
variable [NeZero (towerPeriod 1 T'.relative (i+1))]
variable (ht:(time)≤l)
    (Q₂:HorizontalInitialData (A.time.A l) (A.time.A 0) (A.time.incAt 0 l (Nat.zero_le _))
      (relativeCoarsePhysical A M) (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q))
    (R:∀w:Fin (l+1),AllTimePieceReturn A M l w.val)
    (H1:MeasuredActualH1Family A M P Z B U C₁ hp D Q₂.Lift R)
variable (Good:Set (Fin m×ℝ))
    (Leaf:∀ell:Good,CompleteTimeGoodLeaf A M P Z B D Q₂.Lift R ell.val)
    (Wset:Finset (Fin m))

local notation "Xm" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.X (M.Z i))
local notation "St" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.cell (M.Z i))

variable (GC:GlobalCanonicalStarDictionary A M P Z B U C₁ hp D Q₂ R H1 Wset)
variable (x:↥((M.Z i).X))
local notation "J" => globalStarClasses A M P Z B U C₁ hp D Q₂ R H1 Wset GC x
local notation "J₀" => Finset.image (fun k:Wset=>k.val) J
local notation "W" => starWeight D J₀
local notation "Gs" => Set.inter Good (starLeaves D J₀)
local notation "Initial" => HorizontalInitialData Bₛ B₀ (A.time.incAt 0 t (Nat.zero_le _)) K_b
  (fun k=>CanonicalIdeal.Arc.e (a k)) (fun k=>CanonicalIdeal.Arc.f (a k)) (X:=D.X) (q:=D.q)


variable {u:ℕ}(Tst:ActualTimeTestPacket A M P Z B U C₁ hp D Mrect (time) ht Q₂ R H1 Good Leaf Wset GC x u)
local notation "Reg" => restrictedTimeRegistry A M P Z B U C₁ hp D Mrect t ht Tst.initial Q₂ R H1 Tst.S Good Leaf
  Wset Tst.Bsheet Tst.At Tst.Mid Tst.Ends Tst.Tag GC x
local notation "L" => Tst.initial.Lift
local notation "Tag" => Tst.Tag
local notation "At" => Tst.At
local notation "S" => Tst.S
local notation "Kf" => fun j:Fin Tst.S.P.m=>actualSewnFineHole A M t S j
local notation "Bad" => Tst.Test.corner
local notation "Two" => twice L Gs Reg x.val
local notation "Other" => excursion L Gs Reg x.val

/-- The unique selected measured actual gap is genuinely the
unique cross-island gap of the literal earlier path; the same
physical compact name is retained on all other contacts. -/
theorem actual_AL_time_test_unique_cross_gap
    {ell:Fin m×ℝ}(he:ell∈Gs)(hB:ell∉Bad)(hT:ell∉Two)(hE:ell∉Other):
    let v:=actualSelectedDepthPath A ht (Leaf ⟨ell,he.1⟩).γ (Leaf ⟨ell,he.1⟩).γmem
    ∃st∈actualContactGaps (v⁻¹'(⋃j,Kf j)),
      (Tst.Tag).reg.tag ell (realGap st)=some x.val∧
      (∀st'∈actualContactGaps (v⁻¹'(⋃j,Kf j)),
        (¬∃j,v st'.1∈Kf j∧v st'.2∈Kf j)→st'=st):=by
  intro v
  obtain ⟨g,hg,hTag,hUni⟩:=actual_unique_essential_gap L Gs Reg x.val Tst.Test ell he hB hT hE
  have hG:g∈(Tst.At).Reg0.gaps ell:=by
    change g∈(Tst.Tag).reg.gaps ell at hg
    rw [(Tst.Tag).gaps] at hg
    exact hg
  rw [(Tst.At).gapExact ell he.1] at hG
  obtain ⟨st,hst,rfl⟩:=hG
  have hAt:(Tst.At).γ ell=v:=(Tst.At).pathEq ⟨ell,he.1⟩
  refine ⟨st, hAt ▸ hst,hTag,?_⟩
  intro st' hst' hCross
  by_contra hne
  have hG':realGap st'∈(Reg).gaps ell:=by
    change realGap st'∈(Tst.Tag).reg.gaps ell
    rw [(Tst.Tag).gaps,(Tst.At).gapExact ell he.1,hAt]
    exact ⟨st',hst',rfl⟩
  have hNone:=hUni _ hG' (fun he=>hne (realGap_injective he))
  have hNo:ell∉cornerBadOriented (X:=actualSewnFineDomain A M t S) (F:=(Tst.S).R.G) a D Mrect Wset L Good (Tst.At).Reg0:=by
    rw [←Tst.cornerEq]
    exact hB
  have hSpec:=(Tst.Tag).spec ell ⟨he.1,hNo⟩ st' (hAt.symm ▸ hst')
  change (Tst.Tag).reg.tag ell (realGap st')=none at hNone
  rw [hNone] at hSpec
  obtain ⟨k,h0,h1,_⟩:=hSpec
  exact hCross ⟨k,hAt ▸ h0,hAt ▸ h1⟩

/-- Exact same-flow bound on the union of actual corner,
two-visit and first-other masks at the selected time. The
loss on this entire common star uses the SAME W denominator.
No independently chosen scalar transverse family. -/
theorem actual_AL_time_test_loss_bound
    {«λ» θ C:ℝ}(hW:0≤W)(hLambdaArg:0≤«λ»)(hθ:0<θ)(hθ1:θ≤1)(hC:0≤C)
    (hDef:W-(lm D.X).real Gs≤«λ»*W)
    (hCorner:(lm D.X).real Bad≤«λ»*W)
    (hLocal:32*(d:ℝ)*(b:ℝ)*(d:ℝ)^u≤C):
    (lm D.X).real (Bad∪(Two∪Other))≤(3*«λ»+2*«λ»/θ+θ*C/2)*W:=by
  have hD:=actual_depth_measured_defects L Gs Reg x.val Tst.Test
    (actual_star_leaves_meas a D J₀) inter_subset_right hW (by positivity) hθ
  have hTwo:(lm D.X).real Two≤2*«λ»*W:=by linarith[hD.1]
  have hE:2*θ*(lm D.X).real Other≤(4*«λ»+θ^2*C)*W:=by
    have hB:=mul_le_mul_of_nonneg_left hCorner (by positivity:0≤1+2*θ)
    have h1:=mul_le_mul_of_nonneg_right hθ1 (mul_nonneg hLambdaArg hW)
    have h2:=mul_le_mul_of_nonneg_left hLocal (mul_nonneg (sq_nonneg θ) hW)
    linarith only [hD.2, hDef, hB, h1, h2]
  have hOther:(lm D.X).real Other≤(2*«λ»/θ+θ*C/2)*W:=by
    apply (le_of_mul_le_mul_left ?_ (by positivity:0<2*θ))
    have he:2*θ*((2*«λ»/θ+θ*C/2)*W)=(4*«λ»+θ^2*C)*W:=by field_simp [hθ.ne'] <;> ring
    rwa [he]
  have hCover:=GeneralMultibrot.FoliatedRectangleFlow.Flow.actual_real_mass_cover (μ:=lm D.X)
    (show Bad∪(Two∪Other)⊆Bad∪(Two∪Other) from subset_rfl)
  have hCover':=GeneralMultibrot.FoliatedRectangleFlow.Flow.actual_real_mass_cover (μ:=lm D.X)
    (show Two∪Other⊆Two∪Other from subset_rfl)
  exact (hCover.trans (add_le_add hCorner (hCover'.trans (add_le_add hTwo hOther)))).trans_eq (by ring)

end GeneralMultibrot.ActualALMeasuredSelection
