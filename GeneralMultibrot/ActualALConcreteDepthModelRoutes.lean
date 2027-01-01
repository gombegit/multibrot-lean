/- Actual normalized projection of the very same complete
selected early-depth leaf, preserving EVERY named fine compact
contact, and genuine finite last-old-star separator visits.
No injectivity of projection on the whole sewn domain.
Source-only; integrated kernel verification pending. -/
module
public import GeneralMultibrot.ActualALConcreteDepthTags
public import GeneralMultibrot.ActualDLH4PhysicalRingTransports
public import GeneralMultibrot.ActualALModelSeparatorVisit
public import GeneralMultibrot.ActualALFixedRegistryLiteralMetricRoute
public import GeneralMultibrot.ActualALMeasuredH1GapDispatch
public import GeneralMultibrot.ActualALMeasuredOrientedLiteralIdentity
public import GeneralMultibrot.ActualALFixedCanonicalStarRegistry
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex unitInterval MeasureTheory
open scoped ENNReal Classical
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

variable (At:DepthClassAtlas A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet)
  (Mid:∀k:Wset,MiddleLines (Mrect k.val))
  (Ends:SheetEndLabels a Mrect Wset Bsheet Mid (fun j:Fin S.P.m=>actualSewnFineHole A M (time) S j) S.P.index)
local notation "Mod" => A.support.J∘(GeneralMultibrot.ActualFilledEndData.FilledEnd.Q Bₛ)
local notation "Corner" => cornerBadOriented (X:=Xf) (F:=S.R.G) a D Mrect Wset Q₁.Lift Good At.Reg0


/-- Exact selected physical cap versus old exterior at every
depth. No boundary extension or local connectivity is needed. -/
theorem actual_depth_exterior_disjoint (k:ℕ):Disjoint (G.Y V k) (G.K k):=by
  refine disjoint_left.2 ?_
  intro w hw hz
  unfold StageCyclicData.K ActualPeriodicPhysicalFullTower.depthFlower at hz
  have h:=connectedComponentIn_subset _ _ hz
  exact hw.2 (mem_iUnion.2 ⟨_,h⟩)

/-- Preserve the complete literal physical contact set and
every named compact label under the normalized model projection. -/
theorem actual_AL_depth_model_leaf {ell:Fin m×ℝ}(he:ell∈Good):
    ∃γm:C(I,ℂ),(∀r,γm r=Mod (At.γ ell r))∧
      (∀k:Fin S.P.m,∀r:I,γm r∈S.P.L k↔At.γ ell r∈Kf k)∧
      γm⁻¹'(⋃k,S.P.L k)=(At.γ ell)⁻¹'(⋃k,Kf k):=by
  have hMem:∀r,At.γ ell r∈(A.time.A t).D:=by
    rw [At.pathEq ⟨ell,he⟩]
    exact actual_AL_selected_depth_path_mem A ht (Leaf ⟨ell,he⟩).γ (Leaf ⟨ell,he⟩).γmem
  have hCont:Continuous (Mod∘At.γ ell):=
    A.support.J.continuous.comp
      ((A.time.A t).Qdiff.continuousOn.comp_continuous (At.γ ell).continuous hMem)
  let γm:C(I,ℂ):=⟨Mod∘At.γ ell,hCont⟩
  have hContact(k:Fin S.P.m)(r:I):γm r∈S.P.L k↔At.γ ell r∈Kf k:=by
    rw [←S.P.image k]
    change A.support.J ((A.time.A t).Q (At.γ ell r))∈A.support.J '' S.P.D k↔_
    rw [A.support.J.injective.mem_set_image]
    have hEq:=actual_H4_filled_subcompact_preimage Bₛ
      (actual_depth_exterior_disjoint (G:=G) (V:=V) t) (S.P.sub k)
    constructor
    · intro hr
      exact hEq.le (show At.γ ell r∈(A.time.A t).D∩(A.time.A t).Q⁻¹'(S.P.D k) from ⟨hMem r,hr⟩)
    · intro hr
      exact (hEq.ge hr).2
  refine ⟨γm,fun _=>rfl,hContact,?_⟩
  ext r
  simp only [mem_preimage,mem_iUnion,hContact]

local notation "g" => criticalIter d A.support.a
local notation "Bmodel" => actualFlower (GeneralMultibrot.ActualGRLocalReturnShrink.MarkedReturnData.L (GeneralMultibrot.ActualALBoundedModelCellTower.ControlledStage.P (M.S (i+1))))
local notation "St" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.cell (M.Z i))
local notation "Xm" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.X (M.Z i))
local notation "Disk" => actualStarDisk St H1.C
local notation "Ctr" => (((g^[t])⁻¹'Xm) : Type _)

variable (Tag:ActualDepthTaggedFamily A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends)

/-- Select the same optional physical tag through the actual
polynomial center fiber, not a new assignment of star classes. -/
def modelDepthTag (ell:Fin m×ℝ)(st:I×I):Option Ctr:=
  match Tag.reg.tag ell (realGap st) with
  | none=>none
  | some z=>if hz:(g^[t]) z∈Xm then some ⟨z,hz⟩ else none

/-- True tagged model center belongs to the exact model fiber. -/
theorem actual_AL_depth_tag_center {ell:Fin m×ℝ}(he:ell∈Good\Corner)
    {st:I×I}(hst:st∈actualContactGaps ((At.γ ell)⁻¹'(⋃k,Kf k)))
    {z:ℂ}(hz:Tag.reg.tag ell (realGap st)=some z):g^[t] z∈Xm:=by
  have h:=Tag.spec ell he st hst
  rw [hz] at h
  obtain ⟨k,l,hz',_⟩:=h
  rw [hz',((At.fixed k).geometry l).2.2.2.2.2]
  exact (At.ref k).x.property

/-- Apply the real model separation lemma to the same early
physical path. Every forced visit yields the SAME selected
physical metric sheet from the original real gap registry. -/
theorem actual_AL_literal_model_separator_route
    {ell:Fin m×ℝ}(he:ell∈Good\Corner)
    (γm:C(I,ℂ))(hNames:∀k:Fin S.P.m,∀r:I,γm r∈S.P.L k↔At.γ ell r∈Kf k)
    (hContacts:γm⁻¹'(⋃k,S.P.L k)=(At.γ ell)⁻¹'(⋃k,Kf k))
    (h0:γm 0∈⋃k,S.P.L k)(h1:γm 1∈⋃k,S.P.L k)
    (v:Ctr)(hSep:RaySeparates hd A.support.a v.1 (γm 0) (γm 1)):
    ∃st∈actualContactGaps ((At.γ ell)⁻¹'(⋃k,Kf k)),
      Tag.reg.tag ell (realGap st)=some v.1∧∃k:At.Used,∃l:Fin (d^t),
      v.1=Mod ((At.fixed k).z l)∧gapUnit Q₁.Lift (Bsheet.ρ k.val l) ell (realGap st):=by
  classical
  let f:=g^[t]
  let K:=fun k:Fin S.P.m=>connectedComponentIn (f⁻¹'Bmodel (S.P.index k)) (S.P.z k)
  have hK:∀k,S.P.L k=K k:=by
    intro k
    unfold K
    rw [←M.packet.Cimg]
    exact (S.P.modelComp k).2
  have hUnion:(⋃k,S.P.L k)=⋃k,K k:=iUnion_congr hK
  have hSeed:∀k,f (S.P.z k)∈Bmodel (S.P.index k):=fun k=>(M.packet.Cimg _).le (S.P.modelComp k).1
  have hGeo:=actual_state_next_flowers hd (T'.bound (i+1)).1 A.support.ha
    (M.Z (i+1)).per (lagModelHeight_pos A) (M.S i).P.L (M.S (i+1)).P.L
    (M.S i).geom (M.S (i+1)).geom St M.New M.sub
  have hMiss:∀k,Disjoint (oldCuts d hd A.support.a Xm) (Bmodel k):=by
    intro k
    refine disjoint_left.2 ?_
    intro w hw hw'
    exact connectedComponentIn_subset _ _ ((hGeo k).2.2.2.2.2.2 hw') (Or.inl hw)
  obtain ⟨hD,hDis⟩:=actual_AL_stage_star_domains hd (T'.bound (i+1)).1 A.support.ha
    (M.Z (i+1)).per (lagModelHeight_pos A) (M.S i).P.L (M.S (i+1)).P.L
    (M.S i).geom (M.S (i+1)).geom St M.New M.sub H1.C t
  have hClosed:IsClosed (⋃k,K k):=by
    rw [←hUnion]
    exact (isCompact_iUnion fun k=>S.P.image k ▸ (S.P.compact k).image A.support.J.continuous).isClosed
  have hType:∀st∈actualContactGaps (γm⁻¹'(⋃k,K k)),
      match modelDepthTag A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends Tag ell st with
      | none=>∃k,γm st.1∈K k∧γm st.2∈K k
      | some w=>∃k j,∃β:C(I,ℂ),γm st.1∈K k∧γm st.2∈K j∧β 0∈K k∧β 1∈K j∧
        (∀r∈Ioo (0:I) 1,β r∈modelInverseStar A.support.a Xm Disk w):=by
    intro st hs
    rw [←hUnion,hContacts] at hs
    have hSpec:=Tag.spec ell he st hs
    unfold modelDepthTag
    cases hz:Tag.reg.tag ell (realGap st) with
    | none=>
      rw [hz] at hSpec
      obtain ⟨k,h0,h1,_⟩:=hSpec
      exact ⟨k,hK k ▸ (hNames k st.1).2 h0,hK k ▸ (hNames k st.2).2 h1⟩
    | some z=>
      rw [hz] at hSpec
      have hValid:=actual_AL_depth_tag_center A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends Tag he hs hz
      simp only [dif_pos hValid]
      obtain ⟨k,l,hz',hGain,k₀,k₁,hne,hB0,hB1,_,β,hβ0,hβ1,hβ⟩:=hSpec
      refine ⟨k₀,k₁,β,hK _ ▸ (hNames _ _).2 hB0,hK _ ▸ (hNames _ _).2 hB1,hK _ ▸ hβ0,hK _ ▸ hβ1,?_⟩
      have hC:(⟨f z,hValid⟩:↥Xm)=(At.ref k).x:=Subtype.ext
        ((congrArg f hz').trans ((At.fixed k).geometry l).2.2.2.2.2)
      intro r hr
      unfold modelInverseStar
      rw [hC]
      exact hβ r hr
  obtain ⟨st,hst,hTag⟩:=actual_AL_model_separator_visit hd A.support.ha.1 (lagModelHeight_pos A) Disk hD hDis
    Bmodel S.P.index S.P.z hMiss hSeed γm
    (modelDepthTag A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends Tag ell) v
    hClosed (hUnion ▸ h0) (hUnion ▸ h1) hSep (by
      intro st hst
      have hh:=hType st hst
      cases htag:modelDepthTag A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends Tag ell st <;>
        rw [htag] at hh <;> exact hh)
  rw [←hUnion,hContacts] at hst
  have hTag':Tag.reg.tag ell (realGap st)=some v.1:=by
    unfold modelDepthTag at hTag
    cases hz:Tag.reg.tag ell (realGap st) with
    | none=>simp [hz] at hTag
    | some z=>
      have hv:=actual_AL_depth_tag_center A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends Tag he hst hz
      simp only [hz,dif_pos hv,Option.some.injEq] at hTag
      exact congrArg some (congrArg Subtype.val hTag)
  have hSpec:=Tag.spec ell he st hst
  rw [hTag'] at hSpec
  obtain ⟨k,l,hz,hGain,_⟩:=hSpec
  exact ⟨st,hst,hTag',k,l,hz,hGain⟩

end GeneralMultibrot.ActualALMeasuredSelection
