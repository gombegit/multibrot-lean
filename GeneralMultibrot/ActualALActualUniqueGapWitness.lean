/- Actual literal selected middle and all other proper lower-lower gaps. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualALActualTimeTestLoss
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


variable (ell:Good)
local notation "v" => actualSelectedDepthPath A ht (GeneralMultibrot.ActualALMeasuredSelection.CompleteTimeGoodLeaf.γ (Leaf ell)) (GeneralMultibrot.ActualALMeasuredSelection.CompleteTimeGoodLeaf.γmem (Leaf ell))
local notation "Contacts" => actualContactGaps (v⁻¹'(⋃j,Kf j))

/-- The same literal complete earlier path: a unique genuine
cross-island gap, and actual lower-lower proper representatives
throughout every other gap. Lower-lower winding is NOT erased.
This provides H4's actual prefix/suffix collar labels. -/
structure ActualTimeUniqueGap where
  st:I×I
  contact:st∈Contacts
  tag:(Tst.Tag).reg.tag ell.val (realGap st)=some x.val
  lo:Fin (Tst.S).P.m
  hi:Fin (Tst.S).P.m
  distinct:lo≠hi
  at0:v st.1∈Kf lo
  at1:v st.2∈Kf hi
  uniqueCross:∀r∈Contacts,(¬∃j,v r.1∈Kf j∧v r.2∈Kf j) → r=st
  other:∀r∈Contacts,r≠st→∃j:Fin (Tst.S).P.m,
    v r.1∈Kf j∧v r.2∈Kf j∧
    ∃β:ProperIdealPath ((Tst.S).S.h (some j)) 0 0 univ univ,
      ∀τ∈Ioo (0:I) 1,(literalGap v r) τ=(Tst.S).S.P (some j) (β.path τ)

theorem actual_AL_time_unique_gap_witness
    (he:ell.val∈Gs)(hB:ell.val∉Bad)(hT:ell.val∉Two)(hE:ell.val∉Other):
    Nonempty (ActualTimeUniqueGap A M P Z B U C₁ hp D Mrect t ht Q₂ R H1 Good Leaf Wset GC x Tst ell):=by
  obtain ⟨g,hg,hTag,hUni⟩:=actual_unique_essential_gap L Gs Reg x.val Tst.Test ell.val he hB hT hE
  have hv:(Tst.At).γ ell.val=v:=(Tst.At).pathEq ell
  have hG:g∈(Tst.At).Reg0.gaps ell.val:=by
    change g∈(Tst.Tag).reg.gaps ell.val at hg
    rwa [(Tst.Tag).gaps] at hg
  rw [(Tst.At).gapExact ell.val ell.property] at hG
  obtain ⟨st,hst,rfl⟩:=hG
  have hNo:ell.val∉cornerBadOriented (X:=actualSewnFineDomain A M t S) (F:=(Tst.S).R.G) a D Mrect Wset L Good (Tst.At).Reg0:=by
    rw [←Tst.cornerEq];exact hB
  have hST:=(Tst.Tag).spec ell.val ⟨ell.property,hNo⟩ st hst
  change (Tst.Tag).reg.tag ell.val (realGap st)=some x.val at hTag
  rw [hTag] at hST
  obtain ⟨k,j,_,_,i₀,i₁,hne,h0,h1,_⟩:=hST
  have hTriv:∀r∈Contacts,r≠st→∃j:Fin (Tst.S).P.m,v r.1∈Kf j∧v r.2∈Kf j∧
      ∃β:ProperIdealPath ((Tst.S).S.h (some j)) 0 0 univ univ,
        ∀τ∈Ioo (0:I) 1,(literalGap v r) τ=(Tst.S).S.P (some j) (β.path τ):=by
    intro r hr hr'
    have hR:realGap r∈(Reg).gaps ell.val:=by
      change realGap r∈(Tst.Tag).reg.gaps ell.val
      rw [(Tst.Tag).gaps,(Tst.At).gapExact ell.val ell.property,hv]
      exact ⟨r,hr,rfl⟩
    have hNone:=hUni _ hR (fun h=>hr' (realGap_injective h))
    have hSpec:=(Tst.Tag).spec ell.val ⟨ell.property,hNo⟩ r (hv.symm ▸ hr)
    change (Tst.Tag).reg.tag ell.val (realGap r)=none at hNone
    rw [hNone] at hSpec
    rw [←hv]
    exact hSpec
  refine ⟨⟨st,hv ▸ hst,hTag,i₀,i₁,hne,hv ▸ h0,hv ▸ h1,?_,hTriv⟩⟩
  intro r hr hx'
  by_contra hNe
  obtain ⟨j,hj₀,hj₁,_⟩:=hTriv r hr hNe
  exact hx' ⟨j,hj₀,hj₁⟩

end GeneralMultibrot.ActualALMeasuredSelection
