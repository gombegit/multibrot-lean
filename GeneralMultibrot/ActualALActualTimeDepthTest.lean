/- Construct actual primary/auxiliary DepthTest at any true
selected tested time t<=u*p from the genuine physical wide
sheet atlas, exact class-to-star dictionary, fixed inner
center and original literal complete labels. No assumed
scalar visit/endpoint route; all length gains derived on that
same actual leaf. Source-only pending integrated verification. -/
module
public import GeneralMultibrot.ActualALRotatedFirstOtherMetricRoute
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
    (Q₁:HorizontalInitialData (A.time.A (time)) (A.time.A 0) (A.time.incAt 0 (time) (Nat.zero_le _))
      (relativeCoarsePhysical A M) (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q))
    (Q₂:HorizontalInitialData (A.time.A l) (A.time.A 0) (A.time.incAt 0 l (Nat.zero_le _))
      (relativeCoarsePhysical A M) (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q))
    (R:∀w:Fin (l+1),AllTimePieceReturn A M l w.val)
    (H1:MeasuredActualH1Family A M P Z B U C₁ hp D Q₂.Lift R)
    (S:RelativeFineTimeData A M (time))
local notation "Xf" => actualSewnFineDomain A M t S
local notation "Kf" => fun j:Fin S.P.m=>actualSewnFineHole A M t S j

variable (Good:Set (Fin m×ℝ))
    (Leaf:∀ell:Good,CompleteTimeGoodLeaf A M P Z B D Q₂.Lift R ell.val)
    (Wset:Finset (Fin m))(hw:∀k:Wset,5<(Mrect k.val).M.R.W)
    (hW:∀k:Fin m,5<(Mrect k).M.R.W→k∈Wset)
    (Bsheet:WideSheetFamily (X:=(actualSewnFineDomain A M (time) S)) (F:=S.R.G) (e:=d^(time)) a Mrect Wset)

variable (At:DepthClassAtlas A M P Z B U C₁ hp D Mrect (time) ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet)
  (Mid:∀k:Wset,MiddleLines (Mrect k.val))
  (Ends:SheetEndLabels a Mrect Wset Bsheet Mid (fun j:Fin S.P.m=>actualSewnFineHole A M (time) S j) S.P.index)
local notation "Mod" => A.support.J∘(GeneralMultibrot.ActualFilledEndData.FilledEnd.Q Bₛ)
local notation "Corner" => cornerBadOriented (X:=Xf) (F:=S.R.G) a D Mrect Wset Q₁.Lift Good At.Reg0




local notation "Xm" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.X (M.Z i))
local notation "St" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.cell (M.Z i))
local notation "Disk" => actualStarDisk St H1.C


local notation "Bmodel" => actualFlower (GeneralMultibrot.ActualGRLocalReturnShrink.MarkedReturnData.L (GeneralMultibrot.ActualALBoundedModelCellTower.ControlledStage.P (M.S (i+1))))





variable (Tag:ActualDepthTaggedFamily A M P Z B U C₁ hp D Mrect (time) ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends)
variable (Pr:PrimaryTimePalette A M (time) S)
variable (GC:GlobalCanonicalStarDictionary A M P Z B U C₁ hp D Q₂ R H1 Wset)
variable (x:↥((M.Z i).X))(jx:Fin (towerPeriod 1 T'.relative (i+1)))(hx:x.val=(criticalIter d A.support.a)^[jx.val] ((M.Z i).cell).y)(hFix:(criticalIter d A.support.a)^[(time)] x.val=x.val)
local notation "J" => globalStarClasses A M P Z B U C₁ hp D Q₂ R H1 Wset GC x
local notation "J₀" => Finset.image (fun k:Wset=>k.val) J
local notation "W" => starWeight D J₀
local notation "Gstar" => Set.inter Good (starLeaves D J₀)
local notation "Primary" => centerSheets A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At x.val
local notation "Incident" => primaryTimeIncident A M t S Pr x

/-- Literal same-gap registry restricted to the actual labels
of the chosen main star, with exact same heights and tags. -/
def restrictedTimeRegistry:LiteralGaps (Star:=ℂ) Q₁.Lift Gstar:=
  ⟨fun ell he=>Tag.reg.complete ell he.1,Tag.reg.gaps,
    fun ell he=>Tag.reg.bounds ell he.1,fun ell he=>Tag.reg.disjoint ell he.1,Tag.reg.tag⟩

/-- Actual reference for any original retained label of the
same global main star, from one fixed class dictionary. -/
theorem actual_AL_time_main_original_ref {ell:Fin m×ℝ}(he:ell∈Gstar):
    ∃Q:OriginalWholeStar A M P Z B U C₁ hp D Q₂ R H1 ell.1,Q.x=x:=by
  classical
  rcases ell with ⟨ko,ro⟩
  obtain ⟨k,hk,hE⟩:=Finset.mem_image.1 he.2.1
  obtain ⟨j,hj,hStar⟩:=(Finset.mem_filter.1 hk).2
  have hk0:j.val.val=ko:=(congrArg Subtype.val hj).trans hE
  subst ko
  let ell:Fin m×ℝ:=(j.val.val,ro)
  let F:CanonicalStarReference A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.C a ell.1:=
    (GC.ref j).ref
  let Q:OriginalWholeStar A M P Z B U C₁ hp D Q₂ R H1 ell.1:=
    ⟨F.near,F.far,F.nearEq,F.farEq,F.distinct,F.x,F.host0,F.host1,F.ξm,F.model0,F.model1,F.star⟩
  exact ⟨Q,hStar⟩

include hx hFix Pr in
/-- Complete actual main/auxiliary local depth test. u is
the caller's bounded-relative-cycle degree cap, and t may
be the actual S5 rotation time, not a multiple of p. -/
theorem actual_AL_actual_time_depth_test
    (Lt:LagEmbeddedDisk A t)
    (hR:∀k,D.R k=(Mrect k).M.R)
    (hw:∀k:Wset,5<(Mrect k.val).M.R.W)
    (hl:18*m*b^2+3*(p₀+1)*b^2≤l)
    (u:ℕ)(hTime:t≤u*p₀)
    (EndsCount:ActualEndpointCensus a D (physicalSheetAtlas a D Mrect hR Wset hw Bsheet)
      Ends.lo Ends.hi S.P.index (d^u))
    (Flow₀:ActualOriginalFlow Q₁.Lift)
    {K:ℝ}(hK:0<K)(hW:K/(16*(d:ℝ))≤W)
    (hScale:∀j:Fin p₀,1/h₀ (some j)≤2*K)
    (hInc:∀e,∑k,incid a k e*D.X k≤1/h₀ e):
    ∃Test:DepthTest Q₁.Lift Gstar (restrictedTimeRegistry A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S
      Good Leaf Wset Bsheet At Mid Ends Tag GC x) x.val W (32*(d:ℝ)*(b:ℝ)*(d:ℝ)^u),
      Test.corner=Corner:=by
  classical
  let B₁:=physicalSheetAtlas a D Mrect hR Wset hw Bsheet
  let Reg:=restrictedTimeRegistry A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends Tag GC x
  have hPrimary:∀r∈Primary,r.1∈J:=by
    intro r hr
    obtain ⟨k,hk,hC⟩:=actual_AL_center_sheet_class A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At hr
    have hX:(At.ref k).x=x:=Subtype.ext (hC.symm.trans hFix)
    exact hk ▸ hX ▸ actual_AL_tested_classes_global A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet GC At k
  have hOne:∀k:Fin m,((Primary).filter fun j=>B₁.label j=k).card≤1:=
    fun k=>actual_AL_center_sheet_one A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Lt x.val k
  have hRef(ell:Fin m×ℝ)(he:ell∈Gstar):∃Q:OriginalWholeStar A M P Z B U C₁ hp D Q₂ R H1 ell.1,
      Q.x=x∧Q.x.val=(criticalIter d A.support.a)^[Q.near.val] (M.Z i).cell.y:=by
    obtain ⟨Q,hQ⟩:=actual_AL_time_main_original_ref A M P Z B U C₁ hp D Q₂ R H1 Good Wset GC x he
    obtain ⟨j,hj⟩:=Q.host0
    have hFr:x.val∈frontier (cell d hd A.support.a Xm (lagModelHeight A) ((M.Z i).cell.sample Q.near)):=
      hQ ▸ (hj ▸ ((H1.C Q.near).b j).2.2)
    exact ⟨Q,hQ,hQ.symm ▸ actual_AL_inner_star_all_incident St A.support.ha jx Q.near hx ⟨x.property,hFr⟩⟩
  have hMain:∀ell∈Gstar\Corner,∃g∈Reg.gaps ell,Reg.tag ell g=some x.val:=by
    intro ell he
    obtain ⟨Q,hQ,_⟩:=hRef ell he.1
    obtain ⟨st,hst,hTag,_⟩:=actual_AL_original_star_inner_visit_at_time A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends
      Tag ⟨he.1.1,he.2⟩ Q hR hl (hQ.symm ▸ hFix)
    refine ⟨realGap st,?_,hQ ▸ hTag⟩
    change realGap st∈Tag.reg.gaps ell
    rw [Tag.gaps,At.gapExact ell he.1.1]
    exact ⟨st,hst,rfl⟩
  have hMainRoute:∀ell∈Gstar\Corner,∀g∈Reg.gaps ell,Reg.tag ell g=some x.val→
      ∃r∈Primary,gapUnit Q₁.Lift (B₁.ρ r) ell g:=by
    intro ell he g hg hTag
    change g∈Tag.reg.gaps ell at hg
    rw [Tag.gaps,At.gapExact ell he.1.1] at hg
    obtain ⟨st,hst,rfl⟩:=hg
    have hSpec:=Tag.spec ell ⟨he.1.1,he.2⟩ st hst
    change Tag.reg.tag ell (realGap st)=some x.val at hTag
    rw [hTag] at hSpec
    obtain ⟨k,l,hz,hGain,_⟩:=hSpec
    exact ⟨(k.val,l),Finset.mem_filter.2 ⟨Finset.mem_univ _,k,rfl,hz.symm⟩,hGain⟩
  have hOther:∀ell∈excursion Q₁.Lift Gstar Reg x.val\Corner,
      ∃g∈Reg.gaps ell,Reg.tag ell g≠none∧Reg.tag ell g≠some x.val∧
        ∃r:Wset×Fin (d^t),(Ends.lo r∈Incident∨Ends.hi r∈Incident)∧r∉Primary∧gapUnit Q₁.Lift (B₁.ρ r) ell g:=by
    intro ell he
    obtain ⟨Q,hQ,hX⟩:=hRef ell he.1.1
    have hO:∃g∈Tag.reg.gaps ell,Tag.reg.tag ell g≠none∧Tag.reg.tag ell g≠some Q.x.val:=by
      obtain ⟨g,hg,hn,hX⟩:=he.1.2
      exact ⟨g,hg,hn,hQ.symm ▸ hX⟩
    have hV:=actual_AL_first_other_rotated_sheet_gain A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends
      Tag Pr ⟨he.1.1.1,he.2⟩ Q hX (hQ.symm ▸ hFix) hR hl hO
    simp only [hQ] at hV
    exact hV
  exact actual_depth_test_of_oriented_sheet_routes a D Wset B₁ (fun _=>rfl) J
    Ends.lo Ends.hi S.P.index EndsCount Q₁.Lift Gstar Reg x.val Flow₀ Primary Incident hd
    (actual_AL_primary_time_incident_card A M t S Pr x) (le_refl _) hK hW (fun j _=>hScale (S.P.index j))
    hInc hPrimary hOne Corner hMain hMainRoute hOther

end GeneralMultibrot.ActualALMeasuredSelection
