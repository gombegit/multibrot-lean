/- Same actual ORIGINAL whole-class star and named endpoints,
at every selected full-period early tested depth. The normalized
projection of each completed earlier leaf begins/ends in the
actual original compact flowers, not merely their larger inverse
components. Source-only; pending integrated check. -/
module
public import GeneralMultibrot.ActualALDepthFixedCenterMetric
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

structure OriginalWholeStar (k:Fin m) where
  near:Fin p₀
  far:Fin p₀
  nearEq:(a k).e=some near
  farEq:(a k).f=some far
  distinct:near≠far
  x:↥Xm
  host0:∃j:Fin (H1.C near).m,((H1.C near).b j:ℂ)=x.val
  host1:∃j:Fin (H1.C far).m,((H1.C far).b j:ℂ)=x.val
  ξ:C(I,ℂ)
  mem0:ξ 0∈Bmodel near
  mem1:ξ 1∈Bmodel far
  star:∀r∈Ioo (0:I) 1,ξ r∈Disk x

/-- Actual original horizontal complete leaf selects a genuine
H1 old-star reference with the SAME two named endpoints. -/
theorem actual_AL_original_whole_star_of_leaf
    (hR:∀k,D.R k=(Mrect k).M.R)
    (hl:18*m*b^2+3*(p₀+1)*b^2≤l)
    {ell:Fin m×ℝ}(he:ell∈Good)
    (hHor:horizontal (fun k=>(a k).e) (fun k=>(a k).f) ell.1):
    ∃Q:OriginalWholeStar A M P Z B U C₁ hp D Q₂ R H1 ell.1,
      (Leaf ⟨ell,he⟩).γ 0∈(A.time.A l).H '' K_b Q.near∧
      (Leaf ⟨ell,he⟩).γ 1∈(A.time.A l).H '' K_b Q.far:=by
  let k₀:=nearPhase (fun k=>(a k).e) ell.1
  let k₁:=farPhase (fun k=>(a k).f) ell.1
  have he0:(a ell.1).e=some k₀:=actual_near_phase _ _ _ hHor
  have he1:(a ell.1).f=some k₁:=actual_far_phase _ _ _ hHor
  obtain ⟨hNe,_,_,hγ0,hγ1,Dsrc,hdsrc,hE,hF,_,⟨Ref⟩⟩:=
    actual_AL_zero_time_whole_H1_distinct A M P Z B D Q₂.Lift R (Leaf ⟨ell,he⟩) (Mrect ell.1) (hR ell.1)
      k₀ k₁ he0 he1 H1.F
      (fun st hst=>H1.early ⟨0,by omega⟩ (by simpa using hl) ell (Leaf ⟨ell,he⟩) st hst)
      U C₁ H1.L₀ H1.L₁ H1.J H1.W H1.C H1.ref
  have hEnds0:Ref.D.arc.e=k₀:=Option.some.inj ((congrArg (fun d=>d.arc.e) Ref.src).trans hE)
  have hEnds1:Ref.D.arc.f=k₁:=Option.some.inj ((congrArg (fun d=>d.arc.f) Ref.src).trans hF)
  exact ⟨⟨k₀,k₁,he0,he1,hNe,Ref.x,hEnds0 ▸ Ref.host0,hEnds1 ▸ Ref.host1,
    Ref.ξm,hEnds0 ▸ Ref.model0,hEnds1 ▸ Ref.model1,Ref.star⟩,hγ0,hγ1⟩

/-- Any two selected true whole representatives on the SAME
original class have the same genuine old model star. -/
theorem actual_AL_original_whole_star_unique {k:Fin m}
    (Q R₀:OriginalWholeStar A M P Z B U C₁ hp D Q₂ R H1 k):Q.x=R₀.x:=by
  have he:Q.near=R₀.near:=Option.some.inj (Q.nearEq.symm.trans R₀.nearEq)
  have hf:Q.far=R₀.far:=Option.some.inj (Q.farEq.symm.trans R₀.farEq)
  exact (GeneralMultibrot.ActualPhaseAStarClassUniqueness.actual_state_two_flower_star_unique hd (T'.bound (i+1)).1 A.support.ha
    (M.Z (i+1)).per (lagModelHeight_pos A) (M.S i).P.L (M.S (i+1)).P.L
    (M.S i).geom (M.S (i+1)).geom St M.New M.sub H1.C Q.distinct Q.host0 Q.host1
    R₀.ξ (he.symm ▸ R₀.mem0) (hf.symm ▸ R₀.mem1) R₀.star).symm

/-- Exact endpoint transfer through the earlier inclusion on
the unchanged literal complete leaf. Its normalized physical
point is in the ORIGINAL Bmodel, not an arbitrary inverse
component. This is stronger than merely a primary name. -/
theorem actual_AL_original_whole_model_endpoints {ell:Fin m×ℝ}(he:ell∈Good)
    (Q:OriginalWholeStar A M P Z B U C₁ hp D Q₂ R H1 ell.1)
    (hR:∀k,D.R k=(Mrect k).M.R)
    (hl:18*m*b^2+3*(p₀+1)*b^2≤l)
    (γm:C(I,ℂ))(hγm:∀r,γm r=Mod (At.γ ell r)):
    γm 0∈Bmodel Q.near∧γm 1∈Bmodel Q.far∧
    ∃l₀ l₁:Fin S.P.m,S.P.index l₀=Q.near∧S.P.index l₁=Q.far∧
      relativeCoarsePhysical A M Q.near⊆S.P.D l₀∧relativeCoarsePhysical A M Q.far⊆S.P.D l₁∧
      At.γ ell 0∈Kf l₀∧At.γ ell 1∈Kf l₁:=by
  obtain ⟨hNe,_,_,h0,h1⟩:=MeasuredActualH1Family.whole_distinct A M P Z B U C₁ hp D Q₂.Lift R H1 hl (Leaf ⟨ell,he⟩) (Mrect ell.1) (hR ell.1)
    Q.near Q.far Q.nearEq Q.farEq
  have hCap(k:Fin p₀)(r:I)(hr:(Leaf ⟨ell,he⟩).γ r∈(A.time.A l).H '' K_b k):At.γ ell r∈(A.time.A t).H '' K_b k:=by
    obtain ⟨z,hz,hEq⟩:=hr
    let Inc:=A.time.incAt t l ht
    have hO:z∈Inc.O:=Inc.KO (G.nested_caps (Nat.zero_le _) (M.marked.coarseSub k hz))
    refine ⟨z,hz,?_⟩
    rw [At.pathEq ⟨ell,he⟩]
    change (A.time.A t).H z=Inc.G ((Leaf ⟨ell,he⟩).γ r)
    rw [←hEq,Inc.phys z hO]
  have hModel(k:Fin p₀)(r:I)(hr:At.γ ell r∈(A.time.A t).H ''K_b k):γm r∈Bmodel k:=by
    obtain ⟨z,hz,he'⟩:=hr
    rw [hγm,←he']
    change A.support.J ((A.time.A t).Q ((A.time.A t).H z))∈Bmodel k
    have hQ:(A.time.A t).Q ((A.time.A t).H z)=z:=
      (A.time.A t).QH ((A.time.A t).KV (G.nested_caps (Nat.zero_le _) (M.marked.coarseSub k hz)))
    rw [hQ]
    exact (M.packet.Cimg k).le (mem_image_of_mem _ hz)
  have hr0:=hCap Q.near 0 h0
  have hr1:=hCap Q.far 1 h1
  obtain ⟨_,hPr⟩:=actual_AL_relative_palette_onto_primary A M s S.P
  obtain ⟨l₀,hl₀,hK₀⟩:=hPr Q.near
  obtain ⟨l₁,hl₁,hK₁⟩:=hPr Q.far
  exact ⟨hModel _ _ hr0,hModel _ _ hr1,l₀,l₁,hl₀,hl₁,hK₀,hK₁,image_mono hK₀ hr0,image_mono hK₁ hr1⟩

end GeneralMultibrot.ActualALMeasuredSelection
