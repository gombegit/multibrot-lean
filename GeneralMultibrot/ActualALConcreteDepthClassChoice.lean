/-
Concrete pre-corner class choice for every literal tested
gap of every actual complete surviving original label.
The same chosen full time invariant F, actual earlier
inclusion, actual complete source path, and canonical
source class are retained. Lower-lower includes genuine
nonhop peripheral classes and retains its proper witness.

Source-only pending kernel revalidation.
-/
module
public import GeneralMultibrot.ActualALConcreteContactRegistry
public import GeneralMultibrot.ActualALMeasuredH1GapDispatch
public import GeneralMultibrot.ActualALMeasuredOrientedLiteralIdentity
public import GeneralMultibrot.ActualALFixedCanonicalStarRegistry
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.CanonicalQuadCore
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

variable {ell:Fin m×ℝ}(g:CompleteTimeGoodLeaf A M P Z B D Q₂.Lift R ell)(st:I×I)
local notation "v" => actualSelectedDepthPath A ht g.γ g.γmem
local notation "β" => literalGap v st

structure ConcreteDepthGapChoice where
  exactGap:st∈actualContactGaps (v⁻¹'(⋃j,Kf j))
  full:∀r,β r∈(A.time.A t).D
  inside:∀r∈Ioo (0:I) 1,β r∈Xf
  lo:Fin S.P.m
  hi:Fin S.P.m
  at0:β 0∈Kf lo
  at1:β 1∈Kf hi
  kind:LagLowerLowerGap A M t S β lo hi⊕
    (Σq:{q:Quotient (actualSideSetoid P₀ h₀ b)//Sum.inl q∈H1.F},
      LagCanonicalGap A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.C a Mrect t S q.val β lo hi)
  complete:∀r∈Ipar,linePt ell.2 r∈(Q₁.Lift ell.1).Good
  affine:∀rev:Bool,∀r∈Ioo (0:I) 1,
    actualALOrientPath rev β r=orientedLiteralGap D Q₁.Lift ell (realGap st) rev (r:ℝ)

/-- This is the chosen actual class, not a free per-gap
membership or scalar test. Every literal real affine
coordinate is synchronized with the actual earlier lift. -/
theorem actual_AL_concrete_depth_gap_choice
    (hEarly:t+(18*m*b^2+3*(p₀+1)*b^2)≤l)
    (hComplete:∀a':Arc P₀ h₀,2<a'.wid→∃k,a'.Rel M.marked.B.S.S.pos (a k))
    (hHor:horizontal (fun k=>(a k).e) (fun k=>(a k).f) ell.1)
    (hst:st∈actualContactGaps (g.γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M t))):
    Nonempty (ConcreteDepthGapChoice A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S g st):=by
  classical
  let t₀:Fin (l+1):=⟨t,by omega⟩
  obtain ⟨hst',hFull,hInt,i₀,i₁,hi₀,hi₁,hClass⟩:=
    actual_AL_measured_H1_gap_dispatch A M P Z B U C₁ hp D Q₂.Lift R H1 Mrect hComplete g t₀ ht hEarly S st hst
  have hG:st∈actualContactGaps (v⁻¹'(⋃j,Kf j)):=by rw [S.P.sewnUnion];exact hst'
  have hAff(rev:Bool):∀r∈Ioo (0:I) 1,actualALOrientPath rev β r=
      orientedLiteralGap D Q₁.Lift ell (realGap st) rev (r:ℝ):=
    (actual_AL_measured_horizontal_oriented_literal_identity A M P Z B D R ht Q₁ Q₂ g hHor st hst.2.2.1 rev).2
  have hComplete':∀r∈Ipar,linePt ell.2 r∈(Q₁.Lift ell.1).Good:=
    (actual_AL_measured_horizontal_oriented_literal_identity A M P Z B D R ht Q₁ Q₂ g hHor st hst.2.2.1 false).1
  let F:LagLowerLowerGap A M t S β i₀ i₁⊕
      (Σq:{q:Quotient (actualSideSetoid P₀ h₀ b)//Sum.inl q∈H1.F},
        LagCanonicalGap A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.C a Mrect t S q.val β i₀ i₁):=by
    apply Classical.choice
    rcases hClass with hLow | ⟨q,hq,hHigh⟩
    · exact ⟨Sum.inl (Classical.choice hLow)⟩
    · exact ⟨Sum.inr ⟨⟨q,hq⟩,Classical.choice hHigh⟩⟩
  exact ⟨⟨hG,hFull,hInt,i₀,i₁,hi₀,hi₁,F,hComplete',hAff⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
