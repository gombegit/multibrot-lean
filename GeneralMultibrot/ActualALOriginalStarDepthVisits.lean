/- Actual outer many-visit and inner fixed-visit guarantees on
the same earlier completed leaf with the same fixed tag atlas.
Outer centers may return to DIFFERENT old star labels. Every
counted visit is a distinct literal gap on the original leaf.
Source only. -/
module
public import GeneralMultibrot.ActualALOriginalWholeStarEndpoints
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
open scoped ENNReal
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
    (s:ℕ)
local notation "p₀" => towerPeriod 1 T'.relative (i+1)
local notation "t" => s*p₀
local notation "P₀" => M.marked.B.S.P
local notation "h₀" => M.marked.B.S.h
local notation "B₀" => A.time.A 0
local notation "Bₛ" => A.time.A t
local notation "B_l" => A.time.A l
local notation "K_b" => relativeCoarsePhysical A M
variable [NeZero (towerPeriod 1 T'.relative (i+1))]
variable (ht:(s*(towerPeriod 1 T'.relative (i+1)))≤l)
    (Q₁:HorizontalInitialData (A.time.A (s*(towerPeriod 1 T'.relative (i+1)))) (A.time.A 0) (A.time.incAt 0 (s*(towerPeriod 1 T'.relative (i+1))) (Nat.zero_le _))
      (relativeCoarsePhysical A M) (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q))
    (Q₂:HorizontalInitialData (A.time.A l) (A.time.A 0) (A.time.incAt 0 l (Nat.zero_le _))
      (relativeCoarsePhysical A M) (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q))
    (R:∀w:Fin (l+1),AllTimePieceReturn A M l w.val)
    (H1:MeasuredActualH1Family A M P Z B U C₁ hp D Q₂.Lift R)
    (S:RelativeFineTimeData A M (s*(towerPeriod 1 T'.relative (i+1))))
local notation "Xf" => actualSewnFineDomain A M t S
local notation "Kf" => fun j:Fin S.P.m=>actualSewnFineHole A M t S j

variable (Good:Set (Fin m×ℝ))
    (Leaf:∀ell:Good,CompleteTimeGoodLeaf A M P Z B D Q₂.Lift R ell.val)
    (Wset:Finset (Fin m))(hw:∀k:Wset,5<(Mrect k.val).M.R.W)
    (hW:∀k:Fin m,5<(Mrect k).M.R.W→k∈Wset)
    (Bsheet:WideSheetFamily (X:=(actualSewnFineDomain A M (s*(towerPeriod 1 T'.relative (i+1))) S)) (F:=S.R.G) (e:=d^(s*(towerPeriod 1 T'.relative (i+1)))) a Mrect Wset)

variable (At:DepthClassAtlas A M P Z B U C₁ hp D Mrect (s*(towerPeriod 1 T'.relative (i+1))) ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet)
  (Mid:∀k:Wset,MiddleLines (Mrect k.val))
  (Ends:SheetEndLabels a Mrect Wset Bsheet Mid (fun j:Fin S.P.m=>actualSewnFineHole A M (s*(towerPeriod 1 T'.relative (i+1))) S j) S.P.index)
local notation "Mod" => A.support.J∘(GeneralMultibrot.ActualFilledEndData.FilledEnd.Q Bₛ)
local notation "Corner" => cornerBadOriented (X:=Xf) (F:=S.R.G) a D Mrect Wset Q₁.Lift Good At.Reg0



local notation "g" => criticalIter d A.support.a
local notation "Xm" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.X (M.Z i))
local notation "St" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.cell (M.Z i))
local notation "Disk" => actualStarDisk St H1.C


local notation "Bmodel" => actualFlower (GeneralMultibrot.ActualGRLocalReturnShrink.MarkedReturnData.L (GeneralMultibrot.ActualALBoundedModelCellTower.ControlledStage.P (M.S (i+1))))


variable (Tag:ActualDepthTaggedFamily A M P Z B U C₁ hp D Mrect (s*(towerPeriod 1 T'.relative (i+1))) ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends)
local notation "Ctr" => (((g^[t])⁻¹'Xm) : Type _)

theorem actual_AL_original_star_outer_visits
    {ell:Fin m×ℝ}(he:ell∈Good\Corner)
    (Q:OriginalWholeStar A M P Z B U C₁ hp D Q₂ R H1 ell.1)
    (hR:∀k,D.R k=(Mrect k).M.R)
    (hl:18*m*b^2+3*(p₀+1)*b^2≤l)
    (hx:Q.x.val≠g^[Q.near.val] (M.Z i).cell.y):
    ∃Y:Finset ℂ,Y.card=s+1∧∀v∈Y,
      g^[t] v∈Xm∧∃st∈actualContactGaps ((At.γ ell)⁻¹'(⋃k,Kf k)),
      Tag.reg.tag ell (realGap st)=some v∧∃k:At.Used,∃l:Fin (d^t),
      v=Mod ((At.fixed k).z l)∧gapUnit Q₁.Lift (Bsheet.ρ k.val l) ell (realGap st):=by
  classical
  obtain ⟨γm,hγm,hNames,hContact⟩:=actual_AL_depth_model_leaf A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At he.1
  obtain ⟨h0,h1,l₀,l₁,_,_,_,_,hC0,hC1⟩:=actual_AL_original_whole_model_endpoints
    A M P Z B U C₁ hp D Mrect s ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At he.1 Q hR hl γm hγm
  obtain ⟨j,hj⟩:=Q.host0
  obtain ⟨k,hk⟩:=Q.host1
  have hFr0:Q.x.val∈frontier (cell d hd A.support.a Xm (lagModelHeight A) ((M.Z i).cell.sample Q.near)):=hj ▸ ((H1.C Q.near).b j).2.2
  have hFr1:Q.x.val∈frontier (cell d hd A.support.a Xm (lagModelHeight A) ((M.Z i).cell.sample Q.far)):=hk ▸ ((H1.C Q.far).b k).2.2
  obtain ⟨Y,hCount,hSep⟩:=actual_AL_outer_model_separating_centers hd (T'.bound (i+1)).1
    A.support.ha (M.Z (i+1)).per (lagModelHeight_pos A) (M.S i).P.L (M.S (i+1)).P.L
    (M.S i).geom (M.S (i+1)).geom St M.New M.sub Q.near Q.far Q.distinct
    ⟨Q.x.property,hFr0⟩ hFr1 hx s
  refine ⟨Y,hCount,?_⟩
  intro v hv
  obtain ⟨hV,hSep'⟩:=hSep v hv
  let q:Ctr:=⟨v,hV⟩
  have hModel0:γm 0∈⋃k,S.P.L k:=mem_iUnion.2 ⟨l₀,(hNames _ _).2 hC0⟩
  have hModel1:γm 1∈⋃k,S.P.L k:=mem_iUnion.2 ⟨l₁,(hNames _ _).2 hC1⟩
  exact ⟨hV,actual_AL_literal_model_separator_route A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S
    Good Leaf Wset Bsheet At Mid Ends Tag he γm hNames hContact hModel0 hModel1 q
    (raySeparates_symm hd (hSep' _ h1 _ h0))⟩

/-- A single fixed inner center separates the same original
physical endpoints, and is an actual selected gap tag in
every noncorner tested leaf. -/
theorem actual_AL_original_star_inner_visit
    {ell:Fin m×ℝ}(he:ell∈Good\Corner)
    (Q:OriginalWholeStar A M P Z B U C₁ hp D Q₂ R H1 ell.1)
    (hR:∀k,D.R k=(Mrect k).M.R)
    (hl:18*m*b^2+3*(p₀+1)*b^2≤l):
    ∃st∈actualContactGaps ((At.γ ell)⁻¹'(⋃k,Kf k)),
      Tag.reg.tag ell (realGap st)=some Q.x.val∧∃k:At.Used,∃l:Fin (d^t),
      Q.x.val=Mod ((At.fixed k).z l)∧gapUnit Q₁.Lift (Bsheet.ρ k.val l) ell (realGap st):=by
  obtain ⟨γm,hγm,hNames,hContact⟩:=actual_AL_depth_model_leaf A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At he.1
  obtain ⟨h0,h1,l₀,l₁,_,_,_,_,hC0,hC1⟩:=actual_AL_original_whole_model_endpoints
    A M P Z B U C₁ hp D Mrect s ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At he.1 Q hR hl γm hγm
  have hOld(v:ℂ)(hv:v∈Xm):∃n,ExactPeriodicPoint d A.support.a v n∧1<‖cycleMultiplier d A.support.a v n‖:=by
    obtain ⟨n,hn,hP⟩:=(M.Z i).cell.oldPeriods v hv
    exact ⟨n,hP,A.support.ha.2.1 _ _ hP.periodic⟩
  obtain ⟨n,hn,hP⟩:=(M.Z i).cell.oldPeriods Q.x.val Q.x.property
  have hxK:= (actual_new_mark_orbit_permutation hd hP).2.1 ⟨⟨0,hP.1⟩,rfl⟩
  obtain ⟨A₁,B₁,hA,hB,hNe⟩:=(M.Z i).cell.oldDividing Q.x.val Q.x.property
  have hDiv:DividingMark hd A.support.a Q.x.val:=⟨p₀,lt_of_lt_of_le (by decide:0<2) M.pPos,A₁,B₁,hA,hB,hNe,((M.Z i).cell.oldFullReturn _ Q.x.property).2 A₁ hA⟩
  obtain ⟨j,hj⟩:=Q.host0
  obtain ⟨k,hk⟩:=Q.host1
  have hFr0:Q.x.val∈frontier (cell d hd A.support.a Xm (lagModelHeight A) ((M.Z i).cell.sample Q.near)):=hj ▸ ((H1.C Q.near).b j).2.2
  have hFr1:Q.x.val∈frontier (cell d hd A.support.a Xm (lagModelHeight A) ((M.Z i).cell.sample Q.far)):=hk ▸ ((H1.C Q.far).b k).2.2
  obtain ⟨a₀,b₀,hAB,hB1,hAl,hBl,hU,hV⟩:=actual_adjacent_cells_separated_at_common_center hd A.support.ha.1
    (lagModelHeight_pos A) (M.Z i).cell.oldFinite hOld hDiv Q.x.property hxK
    (mem_connectedComponentIn ((M.Z i).cell.sampleFree Q.near)) (mem_connectedComponentIn ((M.Z i).cell.sampleFree Q.far))
    ((M.Z i).cell.disjoint Q.distinct) (frontier_subset_closure hFr0) (frontier_subset_closure hFr1)
  have hGeo:=actual_state_next_flowers hd (T'.bound (i+1)).1 A.support.ha
    (M.Z (i+1)).per (lagModelHeight_pos A) (M.S i).P.L (M.S (i+1)).P.L
    (M.S i).geom (M.S (i+1)).geom St M.New M.sub
  have hSep:RaySeparates hd A.support.a Q.x.val (γm 0) (γm 1):=
    ⟨a₀,b₀,hAB,hB1,hAl,hBl,hU ((hGeo _).2.2.2.2.2.2 h0),hV ((hGeo _).2.2.2.2.2.2 h1)⟩
  have hFixAux:∀r:ℕ,(g^[p₀])^[r] Q.x.val=Q.x.val:=by
    intro r
    induction r with
    | zero=>rfl
    | succ r ih=>rw [iterate_succ_apply',ih,((M.Z i).cell.oldFullReturn _ Q.x.property).1]
  have hFix:g^[t] Q.x.val=Q.x.val:=by rw [Nat.mul_comm,iterate_mul,hFixAux]
  let v:Ctr:=⟨Q.x.val,by change g^[t] Q.x.val∈Xm; rw[hFix]; exact Q.x.property⟩
  exact actual_AL_literal_model_separator_route A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S
    Good Leaf Wset Bsheet At Mid Ends Tag he γm hNames hContact
    (mem_iUnion.2 ⟨l₀,(hNames _ _).2 hC0⟩) (mem_iUnion.2 ⟨l₁,(hNames _ _).2 hC1⟩) v hSep

end GeneralMultibrot.ActualALMeasuredSelection
