/-
One actual physical pre-corner registry over all selected
surviving labels at a fixed tested depth; choose each
literal gap once and each used canonical whole-class
analytic star registry once. Source-only.
-/
module
public import GeneralMultibrot.ActualALConcreteDepthClassChoice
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
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualALClassType GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualALWideSheetAtlas GeneralMultibrot.ActualALPhysicalCornerMass
open GeneralMultibrot.ActualALCoherentEscapeInitialData
open GeneralMultibrot.ActualALLiteralDepthMetricTests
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
    (hW:∀k:Fin m,5<(Mrect k).M.R.W→(a k).e≠none→(a k).f≠none→k∈Wset)
    (Bsheet:WideSheetFamily (X:=(actualSewnFineDomain A M (time) S)) (F:=S.R.G) (e:=d^(time)) a Mrect Wset)

def depthEarlierPath (ell:Good):C(I,ℂ):=actualSelectedDepthPath A ht (Leaf ell).γ (Leaf ell).γmem

def depthActualContacts (ell:Good):Set (I×I):=
  actualContactGaps ((depthEarlierPath A M P Z B D time ht Q₂ R Good Leaf ell)⁻¹'(⋃j,Kf j))

abbrev DepthGapIndex:=Σell:Good,↥(depthActualContacts A M P Z B D time ht Q₂ R S Good Leaf ell)

local notation "GI" => DepthGapIndex A M P Z B D time ht Q₂ R S Good Leaf

abbrev DepthCase (x:GI):=ConcreteDepthGapChoice A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S (Leaf x.1) x.2.val

/-- The actual occurring whole class, if this exact chosen
literal gap is a cross-island upper/lower class. -/
def concreteDepthCaseClass (x:GI)(C:DepthCase A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf x):Option (Fin m):=
  match C.kind with
  | Sum.inl _=>none
  | Sum.inr G=>some G.2.k

/-- The entire actual early-depth family of contact gaps,
with the fixed class-level star and sheet dictionary shared
by all subsequent tests. This includes a literal class
choice for every exact gap, before discarding corner labels. -/
structure DepthClassAtlas where
  γ:Fin m×ℝ→C(I,ℂ)
  pathEq:∀ell:Good,γ ell.val=depthEarlierPath A M P Z B D time ht Q₂ R Good Leaf ell
  Reg0:LiteralGaps (Star:=ℂ) Q₁.Lift Good
  gapExact:∀ell∈Good,Reg0.gaps ell=realGap ''actualContactGaps ((γ ell)⁻¹'(⋃j,Kf j))
  Choice:∀x:GI,DepthCase A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf x
  Used:Finset Wset
  used:∀x:GI,∀k:Fin m,concreteDepthCaseClass A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf x (Choice x)=some k→
    ∃k':Used,k'.val.val=k
  occurs:∀k:Used,∃x:GI,concreteDepthCaseClass A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf x (Choice x)=some k.val.val
  ref:∀k:Used,CanonicalStarReference A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.C a k.val.val
  fixed:∀k:Used,FixedClassSheetRegistry A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.C a Mrect Wset t S Bsheet k.val (ref k)

include hw hW in
theorem actual_AL_depth_class_atlas
    (Lt:LagEmbeddedDisk A t)
    (hEarly:t+(18*m*b^2+3*(p₀+1)*b^2)≤l)
    (hComplete:∀a':Arc P₀ h₀,2<a'.wid→∃k,a'.Rel M.marked.B.S.S.pos (a k))
    (hHor:∀ell∈Good,horizontal (fun k=>(a k).e) (fun k=>(a k).f) ell.1):
    Nonempty (DepthClassAtlas A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet):=by
  classical
  let γ:Fin m×ℝ→C(I,ℂ):=fun ell=>if he:ell∈Good then depthEarlierPath A M P Z B D time ht Q₂ R Good Leaf ⟨ell,he⟩ else ContinuousMap.const I 0
  have hγ:∀ell:Good,γ ell.val=depthEarlierPath A M P Z B D time ht Q₂ R Good Leaf ell:=by
    intro ell
    simp only [γ,dif_pos ell.property,Subtype.coe_eta]
  have hGood:∀ell∈Good,∀r∈Ipar,linePt ell.2 r∈(Q₁.Lift ell.1).Good:=by
    intro ell he
    exact (actual_AL_measured_horizontal_oriented_literal_identity A M P Z B D R ht Q₁ Q₂ (Leaf ⟨ell,he⟩)
      (hHor ell he) (0,1) (by norm_num) false).1
  let Reg0:LiteralGaps (Star:=ℂ) Q₁.Lift Good:=
    actual_literal_contact_registry Q₁.Lift Good γ (⋃j,Kf j) hGood (fun _ _=>none)
  have hCase(x:GI):Nonempty (DepthCase A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf x):=by
    let K:=relativeTimeObstacle A M t
    have hTimes:(Leaf x.1).γ⁻¹'((A.time.A l).H ''K)=(depthEarlierPath A M P Z B D time ht Q₂ R Good Leaf x.1)⁻¹'((A.time.A t).H ''K):=
      GeneralMultibrot.ActualNestedTimePieceGapTransport.actual_nested_contact_times B_l Bₛ (A.time.incAt t l ht) K inter_subset_left (Leaf x.1).γ (Leaf x.1).γmem
    have hst:x.2.val∈actualContactGaps ((Leaf x.1).γ⁻¹'((A.time.A l).H ''K)):=by
      rw [hTimes,←show (⋃j,Kf j)=(A.time.A t).H '' K from S.P.sewnUnion]
      exact x.2.property
    exact actual_AL_concrete_depth_gap_choice A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S
      (Leaf x.1) x.2.val hEarly hComplete (hHor x.1.val x.1.property) hst
  let Choice:∀x:GI,DepthCase A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf x:=fun x=>Classical.choice (hCase x)
  let cl:GI→Option (Fin m):=fun x=>concreteDepthCaseClass A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf x (Choice x)
  have hWide:∀x:GI,∀k:Fin m,cl x=some k→k∈Wset:=by
    intro x k hk
    unfold cl concreteDepthCaseClass at hk
    cases h:(Choice x).kind with
    | inl T=>simp [h] at hk
    | inr Q=>
      have he:Q.2.k=k:=Option.some.inj (by simpa only [h] using hk)
      rw [←he]
      exact hW _ Q.2.wide (by rw [Q.2.e_eq];simp) (by rw [Q.2.f_eq];simp)
  let Used:Finset Wset:=Wset.attach.filter (fun k=>∃x:GI,cl x=some k.val)
  have hUsed:∀x:GI,∀k:Fin m,cl x=some k→∃k':Used,k'.val.val=k:=by
    intro x k hk
    let u:Wset:=⟨k,hWide x k hk⟩
    refine ⟨⟨u,Finset.mem_filter.2 ⟨Finset.mem_attach _ _,x,hk⟩⟩,rfl⟩
  have hRef:∀k∈Used,Nonempty (CanonicalStarReference A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.C a k.val):=by
    intro k hk
    obtain ⟨x,hx⟩:=(Finset.mem_filter.1 hk).2
    unfold cl concreteDepthCaseClass at hx
    cases h:(Choice x).kind with
    | inl T=>simp [h] at hx
    | inr Q=>
      have he:Q.2.k=k.val:=Option.some.inj (by simpa only [h] using hx)
      obtain ⟨F,hF⟩:=actual_AL_canonical_reference_of_occurrence A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.W H1.C a Mrect Q.2 (Choice x).full
      exact ⟨he ▸ F⟩
  obtain ⟨Ref,hFixed⟩:=actual_AL_all_fixed_sheet_registries A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.C a Mrect Wset
    t S Bsheet Lt hw Used hRef
  exact ⟨⟨γ,hγ,Reg0,fun _ _=>rfl,Choice,Used,hUsed,fun k=>(Finset.mem_filter.1 k.property).2,Ref,fun k=>Classical.choice (hFixed k)⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
