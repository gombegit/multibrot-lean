/- True first-other gap route of the SAME noncorner selected
completed physical leaf. All previous none gaps preserve their
actual compact name, including genuine lower-lower peripheral
winding. All previous main gaps preserve the selected finite
primary incident palette. The first other gap uses one of
those true local compact ends and a non-primary same sheet.
Source only. -/
module
public import GeneralMultibrot.ActualALActualPrimaryDepthRoutes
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




local notation "Xm" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.X (M.Z i))
local notation "St" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.cell (M.Z i))
local notation "Disk" => actualStarDisk St H1.C


local notation "Bmodel" => actualFlower (GeneralMultibrot.ActualGRLocalReturnShrink.MarkedReturnData.L (GeneralMultibrot.ActualALBoundedModelCellTower.ControlledStage.P (M.S (i+1))))




variable (Tag:ActualDepthTaggedFamily A M P Z B U C₁ hp D Mrect (s*(towerPeriod 1 T'.relative (i+1))) ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends)
variable (Pr:PrimaryDepthPalette A M s S)
local notation "Qsheet" => Wset×Fin (d^t)
local notation "Prim" => fun z=>centerSheets A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At z
local notation "Incident" => fun x=>primaryIncident A M s S Pr x

theorem actual_AL_main_same_sheet_gain (x:↥Xm)
    {ell:Fin m×ℝ}(he:ell∈Good\Corner)
    {g:ℝ×ℝ}(hg:g∈Tag.reg.gaps ell)(hz:Tag.reg.tag ell g=some x.val):
    ∃r∈Prim x.val,gapUnit Q₁.Lift (Bsheet.ρ r.1 r.2) ell g:=by
  rw [Tag.gaps,At.gapExact ell he.1] at hg
  obtain ⟨st,hst,rfl⟩:=hg
  have hp:=Tag.spec ell he st hst
  rw [hz] at hp
  obtain ⟨k,l,hEq,hGain,_⟩:=hp
  exact ⟨(k.val,l),Finset.mem_filter.2 ⟨Finset.mem_univ _,k,rfl,hEq.symm⟩,hGain⟩

/-- Actual first OTHER star has an endpoint in a real primary
incident physical island. The same noncorner selected sheet
provides the metric gain; no count of later distant sheets. -/
theorem actual_AL_first_other_same_sheet_gain
    {ell:Fin m×ℝ}(he:ell∈Good\Corner)
    (Q:OriginalWholeStar A M P Z B U C₁ hp D Q₂ R H1 ell.1)
    (hx:Q.x.val=(criticalIter d A.support.a)^[Q.near.val] (M.Z i).cell.y)
    (hR:∀k,D.R k=(Mrect k).M.R)
    (hl:18*m*b^2+3*(p₀+1)*b^2≤l)
    (hOther:∃g∈Tag.reg.gaps ell,Tag.reg.tag ell g≠none∧Tag.reg.tag ell g≠some Q.x.val):
    ∃g∈Tag.reg.gaps ell,Tag.reg.tag ell g≠none∧Tag.reg.tag ell g≠some Q.x.val∧
      ∃r:Qsheet,(Ends.lo r∈Incident Q.x∨Ends.hi r∈Incident Q.x)∧r∉Prim Q.x.val∧
        gapUnit Q₁.Lift (Bsheet.ρ r.1 r.2) ell g:=by
  classical
  let x:=Q.x
  let ν:I×I→Option ℂ:=fun st=>Tag.reg.tag ell (realGap st)
  obtain ⟨γm,hγm,_,_⟩:=actual_AL_depth_model_leaf A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S
    Good Leaf Wset Bsheet At he.1
  obtain ⟨_,_,l₀,l₁,hl₀,hl₁,hSub0,hSub1,h0,h1⟩:=actual_AL_original_whole_model_endpoints
    A M P Z B U C₁ hp D Mrect s ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At he.1 Q hR hl γm hγm
  have hName:l₀=Pr.pri Q.near:=actual_AL_primary_name_unique A M s S Pr hSub0
  obtain ⟨k,hk⟩:=Q.host0
  have hStart:∃l∈Incident x,At.γ ell 0∈Kf l:=by
    refine ⟨l₀,?_,h0⟩
    exact Finset.mem_image.2 ⟨Q.near,Finset.mem_filter.2 ⟨Finset.mem_univ _,hk ▸ ((H1.C Q.near).b k).2.2⟩,hName.symm⟩
  have hK:∀l:Fin S.P.m,IsCompact (Kf l):=fun l=>(S.P.compact l).image (A.time.A t).H.continuous
  have hDis:Pairwise (Disjoint on Kf):=fun i j hne=>Set.disjoint_image_of_injective (A.time.A t).H.injective (S.P.disjoint hne)
  have hTriv:∀st∈actualContactGaps ((At.γ ell)⁻¹'(⋃k,Kf k)),ν st=none→
      ∃k:Fin S.P.m,∃β:ProperIdealPath (S.S.h (some k)) 0 0 univ univ,
        ∀r∈Ioo (0:I) 1,(literalGap (At.γ ell) st) r=S.S.P (some k) (β.path r):=by
    intro st hst hν
    have h:=Tag.spec ell he st hst
    change Tag.reg.tag ell (realGap st)=none at hν
    rw [hν] at h
    obtain ⟨k,_,_,β,hβ⟩:=h
    exact ⟨k,β,hβ⟩
  have hMain:∀st∈actualContactGaps ((At.γ ell)⁻¹'(⋃k,Kf k)),ν st=some x.val→
      ∃j∈Incident x,At.γ ell st.2∈Kf j:=by
    intro st hst hz
    exact (actual_AL_main_tag_primary_endpoints A M P Z B U C₁ hp D Mrect s ht Q₁ Q₂ R H1 S Good Leaf
      Wset Bsheet At Mid Ends Tag Pr x Q.near hx he hst hz).2
  have hOther':(Other Kf (At.γ ell) ν x.val).Nonempty:=by
    obtain ⟨g,hg,hn,hx⟩:=hOther
    rw [Tag.gaps,At.gapExact ell he.1] at hg
    obtain ⟨st,hst,rfl⟩:=hg
    exact ⟨st,hst,hn,hx⟩
  obtain ⟨st,hst,_,j,hj,hJ⟩:=actual_first_other_gap Kf hK hDis (fun k=>S.S.S.af (some k))
    (At.γ ell) (Incident x) ν x.val hStart (Tag.finite ell he) hTriv hMain hOther'
  have hSpec:=Tag.spec ell he st hst.1
  cases hν:ν st with
  | none=>exact (hst.2.1 hν).elim
  | some w=>
    change Tag.reg.tag ell (realGap st)=some w at hν
    rw [hν] at hSpec
    obtain ⟨k,r,hw,hGain,k₀,k₁,hne,hK0,hK1,hEnds,_⟩:=hSpec
    have hName:k₀=j:=by
      by_contra hn
      exact disjoint_left.1 (hDis hn) hK0 hJ
    let idx:Qsheet:=(k.val,r)
    have hIncident:Ends.lo idx∈Incident x∨Ends.hi idx∈Incident x:=by
      rcases hEnds with h|h
      · left
        change Ends.lo (k.val,r)∈Incident x
        rw [h.1,hName];exact hj
      · right
        change Ends.hi (k.val,r)∈Incident x
        rw [h.1,hName];exact hj
    have hNo:idx∉Prim x.val:=by
      intro hM
      obtain ⟨k',hk',hz⟩:=(Finset.mem_filter.1 hM).2
      have hEq:k'=k:=Subtype.ext hk'
      subst k'
      have hW:w=x.val:=hw.trans hz
      exact hst.2.2 (hν.trans (congrArg some hW))
    have hG:realGap st∈Tag.reg.gaps ell:=by
      rw [Tag.gaps,At.gapExact ell he.1]
      exact ⟨st,hst.1,rfl⟩
    exact ⟨realGap st,hG,hst.2.1,hst.2.2,idx,hIncident,hNo,hGain⟩

end GeneralMultibrot.ActualALMeasuredSelection
