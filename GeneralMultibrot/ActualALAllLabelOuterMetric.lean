/- Exact simultaneous original-class center selection and
outer mass. The actual set of s+1 physical separating centers
is fixed ONCE per original canonical class, prior to considering
any individual vertical label. Union over at most 14p classes;
different centers may return to different old stars.
All actual metrics use the same fixed analytic S4 atlas.
Source-only, fresh integrated check pending. -/
module
public import GeneralMultibrot.ActualALActualPrimaryDepthRoutes
public import GeneralMultibrot.ActualALGlobalOuterSeparatorMetric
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
open GeneralMultibrot.ActualALGlobalOuterSeparatorMetric GeneralMultibrot.ActualALStarWeightCapacity
open GeneralMultibrot.ActualALFullMeasuredLiftFlow GeneralMultibrot.ActualALMeasuredStarSelection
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

/-- One true H1 old star per ORIGINAL whole canonical class
having any retained horizontal label. -/
structure OriginalClassStarFamily where
  Active:Finset (Fin m)
  active:∀ell∈Good,ell.1∈Active
  ref:∀k:Active,OriginalWholeStar A M P Z B U C₁ hp D Q₂ R H1 k.val

include Leaf in
theorem actual_AL_original_class_star_family
    (hR:∀k,D.R k=(Mrect k).M.R)
    (hl:18*m*b^2+3*(p₀+1)*b^2≤l)
    (hHor:∀ell∈Good,horizontal (fun k=>(a k).e) (fun k=>(a k).f) ell.1):
    Nonempty (OriginalClassStarFamily A M P Z B U C₁ hp D Q₂ R H1 Good):=by
  classical
  let Active:=Finset.univ.filter (fun k:Fin m=>∃r:ℝ,(k,r)∈Good)
  have hRef(k:Active):Nonempty (OriginalWholeStar A M P Z B U C₁ hp D Q₂ R H1 k.val):=by
    obtain ⟨r,hr⟩:=(Finset.mem_filter.1 k.property).2
    obtain ⟨Q,_,_⟩:=actual_AL_original_whole_star_of_leaf A M P Z B U C₁ hp D Mrect Q₂ R H1 Good Leaf hR hl hr (hHor _ hr)
    exact ⟨Q⟩
  exact ⟨⟨Active,fun ell he=>Finset.mem_filter.2 ⟨Finset.mem_univ _,ell.2,he⟩,
    fun k=>Classical.choice (hRef k)⟩⟩

variable (C:OriginalClassStarFamily A M P Z B U C₁ hp D Q₂ R H1 Good)

def IsOuter (k:C.Active):Prop:=(C.ref k).x.val≠g^[(C.ref k).near.val] (M.Z i).cell.y

local notation "OuterLabel" => Set.ofPred (fun ell:Fin m×ℝ=>ell∈Good\Corner∧∃k:C.Active,k.val=Prod.fst ell∧IsOuter A M P Z B U C₁ hp D Q₂ R H1 Good C k)

/-- The complete finite outer-center set, fixed independently
of the individual tested leaves, with TRUE separation of the
two entire original flowers and the exact return into Xm. -/
structure OuterCenterFamily where
  sep:Fin m→Finset ℂ
  valid:∀k,∀v∈sep k,g^[t] v∈Xm
  count:∀k,(sep k).card≤s+1
  outer:∀k:C.Active,IsOuter A M P Z B U C₁ hp D Q₂ R H1 Good C k→
    (sep k.val).card=s+1∧∀v∈sep k.val,
    ∀z∈Bmodel (C.ref k).near,∀w∈Bmodel (C.ref k).far,RaySeparates hd A.support.a v z w

theorem actual_AL_outer_center_family:
    Nonempty (OuterCenterFamily A M P Z B U C₁ hp D s Q₂ R H1 Good C):=by
  classical
  have hSep(k:C.Active)(hk:IsOuter A M P Z B U C₁ hp D Q₂ R H1 Good C k):
      ∃Y:Finset ℂ,Y.card=s+1∧∀v∈Y,g^[t] v∈Xm∧
        ∀z∈Bmodel (C.ref k).near,∀w∈Bmodel (C.ref k).far,RaySeparates hd A.support.a v z w:=by
    let Q:=C.ref k
    obtain ⟨j,hj⟩:=Q.host0
    obtain ⟨r,hr⟩:=Q.host1
    have hFr0:Q.x.val∈frontier (cell d hd A.support.a Xm (lagModelHeight A) ((M.Z i).cell.sample Q.near)):=hj ▸ ((H1.C Q.near).b j).2.2
    have hFr1:Q.x.val∈frontier (cell d hd A.support.a Xm (lagModelHeight A) ((M.Z i).cell.sample Q.far)):=hr ▸ ((H1.C Q.far).b r).2.2
    obtain ⟨Y,hCard,hS⟩:=actual_AL_outer_model_separating_centers hd (T'.bound (i+1)).1
      A.support.ha (M.Z (i+1)).per (lagModelHeight_pos A) (M.S i).P.L (M.S (i+1)).P.L
      (M.S i).geom (M.S (i+1)).geom St M.New M.sub Q.near Q.far Q.distinct
      ⟨Q.x.property,hFr0⟩ hFr1 hk s
    exact ⟨Y,hCard,fun v hv=>⟨(hS v hv).1,fun z hz w hw=>raySeparates_symm hd ((hS v hv).2 w hw z hz)⟩⟩
  let sep:Fin m→Finset ℂ:=fun k=>if hk:k∈C.Active then
    if hO:IsOuter A M P Z B U C₁ hp D Q₂ R H1 Good C ⟨k,hk⟩ then Classical.choose (hSep ⟨k,hk⟩ hO) else ∅
    else ∅
  have hValid:∀k,∀v∈sep k,g^[t] v∈Xm:=by
    intro k v hv
    unfold sep at hv
    split at hv
    next hk=>
      split at hv
      next hO=>exact ((Classical.choose_spec (hSep ⟨k,hk⟩ hO)).2 v hv).1
      next _=>simp at hv
    next _=>simp at hv
  have hCount:∀k,(sep k).card≤s+1:=by
    intro k
    unfold sep
    split
    next hk=>
      split
      next hO=>rw [(Classical.choose_spec (hSep ⟨k,hk⟩ hO)).1]
      next _=>simp
    next _=>simp
  refine ⟨⟨sep,hValid,hCount,?_⟩⟩
  intro k hk
  have h:=Classical.choose_spec (hSep k hk)
  refine ⟨?_,?_⟩
  · simpa [sep,k.property,hk] using h.1
  · intro v hv z hz w hw
    have hv':v∈Classical.choose (hSep k hk):=by simpa [sep,k.property,hk] using hv
    exact (h.2 v hv').2 z hz w hw

variable (F:OuterCenterFamily A M P Z B U C₁ hp D s Q₂ R H1 Good C)
local notation "Centers" => centers F.sep
local notation "Qsheet" => Wset×Fin (d^t)
local notation "Pr" => fun z:Centers=>centerSheets A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At z.val

/-- Every actual outer label encounters every one of the fixed
selected separating centers of its actual ORIGINAL class. The
width-bearing sheet belongs to the actual global center metric. -/
theorem actual_AL_outer_fixed_metric_visits
    (hR:∀k,D.R k=(Mrect k).M.R)
    (hl:18*m*b^2+3*(p₀+1)*b^2≤l)
    {ell:Fin m×ℝ}(he:ell∈OuterLabel):
    ∃u:Fin (s+1)→(ℝ×ℝ),Injective u∧(∀j,u j∈Tag.reg.gaps ell)∧
      ∀j,∃z:Centers,∃r∈Pr z,gapUnit Q₁.Lift (Bsheet.ρ r.1 r.2) ell (u j):=by
  classical
  obtain ⟨hGood,k,hk,hOut⟩:=he
  rcases ell with ⟨ko,ro⟩
  change k.val=ko at hk
  subst ko
  let ell:Fin m×ℝ:=(k.val,ro)
  let Q:=C.ref k
  obtain ⟨γm,hγm,hNames,hContact⟩:=actual_AL_depth_model_leaf A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At hGood.1
  obtain ⟨h0,h1,l₀,l₁,_,_,_,_,hZ0,hZ1⟩:=actual_AL_original_whole_model_endpoints
    A M P Z B U C₁ hp D Mrect s ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At hGood.1 Q hR hl γm hγm
  have hSep:=F.outer k hOut
  have hVisit(v:↥(F.sep k.val)):=actual_AL_literal_model_separator_route A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S
    Good Leaf Wset Bsheet At Mid Ends Tag hGood γm hNames hContact
    (mem_iUnion.2 ⟨l₀,(hNames _ _).2 hZ0⟩) (mem_iUnion.2 ⟨l₁,(hNames _ _).2 hZ1⟩)
    ⟨v.val,F.valid _ _ v.property⟩ (hSep.2 _ v.property _ h0 _ h1)
  choose st hst hTag idx r hz hGain using hVisit
  let e:Fin (s+1)≃↥(F.sep k.val):=(Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hSep.1])).symm
  let u:Fin (s+1)→ℝ×ℝ:=fun a=>realGap (st (e a))
  have hu:Injective u:=by
    intro a b he
    have h:st (e a)=st (e b):=realGap_injective he
    apply e.injective
    apply Subtype.ext
    exact Option.some.inj ((hTag (e a)).symm.trans (h ▸ hTag (e b)))
  refine ⟨u,hu,?_,?_⟩
  · intro j
    rw [Tag.gaps,At.gapExact ell hGood.1]
    exact ⟨st (e j),hst (e j),rfl⟩
  · intro j
    let v:=e j
    have hv:v.val∈Centers:=Finset.mem_biUnion.2 ⟨k.val,Finset.mem_univ _,v.property⟩
    let z:Centers:=⟨v.val,hv⟩
    let r₀:Qsheet:=((idx v).val,r v)
    have hPr:r₀∈Pr z:=Finset.mem_filter.2 ⟨Finset.mem_univ _,idx v,rfl,(hz v).symm⟩
    exact ⟨z,r₀,hPr,hGain v⟩


/-- Actual target star for every member of the finite global
selected-center union, even if its original class has a
different starting old star. -/
def outerCenterTarget (z:Centers):↥Xm:=⟨g^[t] z.val,by
  obtain ⟨k,_,hk⟩:=Finset.mem_biUnion.1 z.property
  exact F.valid k z.val hk⟩

include F Tag in
/-- Complete actual linear global area estimate on the very
same original physical flow. All upper metric support and
route requirements are derived from the fixed true class
dictionary, bounded genuine old host incidence, and actual
literal separator gaps, not a scalar visitor hypothesis. -/
theorem actual_AL_outer_fixed_family_mass
    (Lt:LagEmbeddedDisk A t)
    (hR:∀k,D.R k=(Mrect k).M.R)
    (hw:∀k:Wset,5<(Mrect k.val).M.R.W)
    (hl:18*m*b^2+3*(p₀+1)*b^2≤l)
    (Flow₀:ActualOriginalFlow Q₁.Lift)
    (hm:m≤14*p₀){K:ℝ}(hK:0<K)
    (hScale:∀j:Fin p₀,1/h₀ (some j)≤2*K)
    (hInc:∀j,∑k,incid a k j*D.X k≤1/h₀ j):
    (lm D.X).real OuterLabel≤(14*(b:ℝ))*((p₀:ℝ)*K)/((s+1:ℕ):ℝ):=by
  classical
  let B₁:=physicalSheetAtlas a D Mrect hR Wset hw Bsheet
  let Tar:=outerCenterTarget A M P Z B U C₁ hp D s Q₂ R H1 Good C F
  let Ar:Centers→Finset (Fin m):=fun z=>
    (centerClasses A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At (Tar z)).image Subtype.val
  let Holes:Centers→Finset (Fin p₀):=fun z=>centerHosts A M (Tar z)
  have hHol:∀z:Centers,(Holes z).card≤b:=fun z=>actual_AL_center_hosts_card A M (Tar z)
  have hEnds:∀z:Centers,∀k∈Ar z,∃i∈Holes z,∃j∈Holes z,(a k).e=some i∧(a k).f=some j:=by
    intro z k hk
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.1 hk
    exact actual_AL_center_class_hosts A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At (Tar z) hu
  have hPr:∀z:Centers,∀j∈Pr z,B₁.label j∈Ar z:=by
    intro z j hj
    obtain ⟨k,hk,hEq⟩:=actual_AL_center_sheet_class A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S Good Leaf
      Wset Bsheet At hj
    have hx:(At.ref k).x=Tar z:=Subtype.ext hEq.symm
    exact Finset.mem_image.2 ⟨j.1,Finset.mem_filter.2 ⟨Finset.mem_attach _ _,k,hk,hx⟩,rfl⟩
  have hOne:∀z:Centers,∀k∈Ar z,((Pr z).filter (fun j=>B₁.label j=k)).card≤1:=by
    intro z k hk
    exact actual_AL_center_sheet_one A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Lt z.val k
  have hSub:OuterLabel⊆Good:=fun _ he=>he.1.1
  have hVisit:∀ell∈OuterLabel,∃u:Fin (s+1)→ℝ×ℝ,Injective u∧(∀j,u j∈Tag.reg.gaps ell)∧
      ∀j,∃z:Centers,∃r∈Pr z,gapUnit Q₁.Lift (B₁.ρ r) ell (u j):=
    fun ell he=>actual_AL_outer_fixed_metric_visits A M P Z B U C₁ hp D Mrect s ht Q₁ Q₂ R H1 S Good Leaf
      Wset Bsheet At Mid Ends Tag C F hR hl he
  exact actual_global_outer_separator_mass a D Wset B₁ F.sep Pr Ar Holes Q₁.Lift Good Tag.reg Flow₀
    (r:=s+1) (b:=b) (by omega) hm F.count hK hScale hInc hHol hEnds hPr hOne hSub hVisit

end GeneralMultibrot.ActualALMeasuredSelection
