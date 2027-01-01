/- Global actual star grouping: exact oriented original F
class for every surviving original label, and at most b²
actual canonical whole classes per real old star. Ordered
actual host pairs count the classes, not an assumed abstract
star-valence constant. Source-only. -/
module
public import GeneralMultibrot.ActualALOldStarHostCapacity
public import GeneralMultibrot.ActualALGlobalCanonicalStarDictionary
public import GeneralMultibrot.ActualALZeroTimeWholeOrientedClass
public import GeneralMultibrot.ActualALLagH1SameStarPair
public import GeneralMultibrot.ActualALCanonicalPairOrientation
public import GeneralMultibrot.ActualALSameHostStarExclusion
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
open GeneralMultibrot.CanonicalActualPaddedSideMarks (paddedHi paddedLo)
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


local notation "Xm" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.X (M.Z i))
local notation "H₀" => M.marked.B.S.S
local notation "l₀" => paddedLo (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r)
local notation "u₀" => paddedHi (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r)


variable (GC:GlobalCanonicalStarDictionary A M P Z B U C₁ hp D Q₂ R H1 Wset)
local notation "St" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.cell (M.Z i))

include Leaf in
theorem actual_AL_global_original_class_membership
    (hR:∀k,D.R k=(Mrect k).M.R)
    (hWset:∀k:Fin m,5<(Mrect k).M.R.W→(a k).e≠none→(a k).f≠none→k∈Wset)
    (hComplete:∀a':Arc P₀ h₀,2<a'.wid→∃k,a'.Rel (M.marked.B.S.S).pos (a k))
    (hl:18*m*b^2+3*(p₀+1)*b^2≤l)
    {ell:Fin m×ℝ}(he:ell∈Good)
    (hHor:horizontal (fun k=>(a k).e) (fun k=>(a k).f) ell.1):
    ∃k:GC.Active,k.val.val=ell.1∧
      ∃src:SideDatum P₀ h₀ b,Sum.inl (Quotient.mk (actualSideSetoid P₀ h₀ b) src)∈H1.F∧
        src.arc.Eqv (a ell.1)∧∃Ref:LagH1SourceReference A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.C src,
        Ref.x=(GC.ref k).ref.x∧(a ell.1).e=some Ref.Dmod.arc.e∧(a ell.1).f=some Ref.Dmod.arc.f:=by
  let k₀:=nearPhase (fun k=>(a k).e) ell.1
  let k₁:=farPhase (fun k=>(a k).f) ell.1
  have hE:(a ell.1).e=some k₀:=actual_near_phase _ _ _ hHor
  have hF:(a ell.1).f=some k₁:=actual_far_phase _ _ _ hHor
  obtain ⟨src,hMem,he₀,hf₀,hEqv,hWide,_⟩:=
    actual_AL_zero_time_whole_invariant_side_eqv A M P Z B D Q₂.Lift R (Leaf ⟨ell,he⟩) Mrect (hR ell.1)
      k₀ k₁ hE hF H1.F H1.wide hComplete (fun st hst=>H1.early ⟨0,by omega⟩ (by simpa using hl) ell (Leaf ⟨ell,he⟩) st hst)
  let w:Wset:=⟨ell.1,hWset _ hWide (by rw [hE];simp) (by rw [hF];simp)⟩
  have hAct:=GC.cover w src hMem (Or.inl hEqv)
  let k:GC.Active:=⟨w,hAct⟩
  obtain ⟨F,hSrc⟩:=actual_AL_global_canonical_class_reference_for_source A M P Z B U C₁ hp D Q₂ R H1 Wset w src hMem (Or.inl hEqv)
  subst src
  have hx:=actual_AL_canonical_star_unique A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.C a F.ref (GC.ref k).ref
  have heR:F.src.arc.e=some F.oldRef.Dmod.arc.e:=by
    rw [F.oldRef.modE]
    exact congrArg (fun p=>p.arc.e) F.oldRef.src.symm
  have hfR:F.src.arc.f=some F.oldRef.Dmod.arc.f:=by
    rw [F.oldRef.modF]
    exact congrArg (fun p=>p.arc.f) F.oldRef.src.symm
  exact ⟨k,rfl,F.src,hMem,hEqv,F.oldRef,F.same.symm.trans hx,hE.trans (he₀.symm.trans heR),hF.trans (hf₀.symm.trans hfR)⟩

/-- The true finite star class weight contains ALL F
occurrences, but at most one canonical class per ordered pair
of actual old host cells adjacent to this same center. -/
theorem actual_AL_global_star_class_capacity
    (hNe:∀k l,k≠l→¬(a k).Rel (M.marked.B.S.S).pos (a l))(x:↥Xm):
    (globalStarClasses A M P Z B U C₁ hp D Q₂ R H1 Wset GC x).card≤b^2:=by
  classical
  let J:=globalStarClasses A M P Z B U C₁ hp D Q₂ R H1 Wset GC x
  let Hosts:={j:Fin p₀|x.val∈frontier (ActualOldStarCells.cell d hd A.support.a Xm (lagModelHeight A) ((M.Z i).cell.sample j))}
  have hPick(k:J):∃j:GC.Active,j.val=k.val∧(GC.ref j).ref.x=x:=(Finset.mem_filter.1 k.property).2
  choose index hIndex hStar using hPick
  have hOldStar(k:J):(GC.ref (index k)).oldRef.x=x:=(GC.ref (index k)).same.symm.trans (hStar k)
  let near(k:J):Fin p₀:=(GC.ref (index k)).oldRef.Dmod.arc.e
  let far(k:J):Fin p₀:=(GC.ref (index k)).oldRef.Dmod.arc.f
  have hN(k:J):near k∈Hosts:=by
    let R:=(GC.ref (index k)).oldRef
    obtain ⟨r,hr⟩:=R.host0
    have hh:R.x.val∈frontier (ActualOldStarCells.cell d hd A.support.a Xm (lagModelHeight A) ((M.Z i).cell.sample R.D.arc.e)):=hr ▸ ((H1.C R.D.arc.e).b r).2.2
    change x.val∈frontier (ActualOldStarCells.cell d hd A.support.a Xm (lagModelHeight A) ((M.Z i).cell.sample R.Dmod.arc.e))
    rw [←show R.x=x from hOldStar k,R.modE]
    exact hh
  have hF(k:J):far k∈Hosts:=by
    let R:=(GC.ref (index k)).oldRef
    obtain ⟨r,hr⟩:=R.host1
    have hh:R.x.val∈frontier (ActualOldStarCells.cell d hd A.support.a Xm (lagModelHeight A) ((M.Z i).cell.sample R.D.arc.f)):=hr ▸ ((H1.C R.D.arc.f).b r).2.2
    change x.val∈frontier (ActualOldStarCells.cell d hd A.support.a Xm (lagModelHeight A) ((M.Z i).cell.sample R.Dmod.arc.f))
    rw [←show R.x=x from hOldStar k,R.modF]
    exact hh
  let f:J→Hosts×Hosts:=fun k=>⟨⟨near k,hN k⟩,⟨far k,hF k⟩⟩
  have hInj:Injective f:=by
    intro k l he
    have he₀:near l=near k:=congrArg (fun u:Hosts×Hosts=>u.1.val) he.symm
    have he₁:far l=far k:=congrArg (fun u:Hosts×Hosts=>u.2.val) he.symm
    have hRel₀:(GC.ref (index k)).src.arc.Rel (M.marked.B.S.S).pos (a k.val.val):=hIndex k ▸ (GC.ref (index k)).rel
    have hRel₁:(GC.ref (index l)).src.arc.Rel (M.marked.B.S.S).pos (a l.val.val):=hIndex l ▸ (GC.ref (index l)).rel
    have h:=actual_AL_lag_H1_canonical_star_pair_injective A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.C hp H1.W
      (GC.ref (index k)).oldRef (GC.ref (index l)).oldRef (near k)
      ((hOldStar k).trans (hOldStar l).symm) he₀ he₁ a hNe k.val.val l.val.val hRel₀ hRel₁
    exact Subtype.ext (Subtype.ext h)
  have hC:Nat.card Hosts≤b:=actual_AL_old_star_incident_capacity A M x
  have h:=Nat.card_le_card_of_injective f hInj
  rw [Nat.card_prod] at h
  rw [←Fintype.card_coe J,←Nat.card_eq_fintype_card]
  exact h.trans (by rw [pow_two];exact Nat.mul_le_mul hC hC)

end GeneralMultibrot.ActualALMeasuredSelection
