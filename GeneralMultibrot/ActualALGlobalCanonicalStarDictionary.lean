/- One physical star dictionary for ALL whole canonical classes
occurring in the actual finite invariant F, including classes
which have NO original surviving transverse labels but appear
at later tested times. This is necessary for the primary metric
area denominator W and finite disjoint original star allocation.
Source-only pending integrated checking. -/
module
public import GeneralMultibrot.ActualALConcreteDepthClassAtlas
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
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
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

structure GlobalCanonicalClass (k:Wset) where
  src:SideDatum P₀ h₀ b
  inF:Sum.inl (Quotient.mk (actualSideSetoid P₀ h₀ b) src)∈H1.F
  rel:src.arc.Rel (M.marked.B.S.S).pos (a k.val)
  oldRef:LagH1SourceReference A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.C src
  ref:CanonicalStarReference A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.C a k.val
  same:ref.x=oldRef.x

/-- Rebase the genuine H1 proper reference onto the SAME
prescribed canonical whole Arc. No literal tested occurrence
is needed here: actual F already supplies the proper reference. -/
theorem actual_AL_global_canonical_class_reference_for_source
    (k:Wset)(src:SideDatum P₀ h₀ b)
    (hF:Sum.inl (Quotient.mk (actualSideSetoid P₀ h₀ b) src)∈H1.F)
    (hRel:src.arc.Rel (M.marked.B.S.S).pos (a k.val)):
    ∃F:GlobalCanonicalClass A M P Z B U C₁ hp D Q₂ R H1 Wset k,F.src=src:=by
  obtain ⟨Ref⟩:=H1.ref src hF
  have hSrc:src.arc.e=some Ref.D.arc.e:=congrArg (fun a=>a.arc.e) Ref.src.symm
  have hFar:src.arc.f=some Ref.D.arc.f:=congrArg (fun a=>a.arc.f) Ref.src.symm
  have hNe':src.arc.e≠src.arc.f:=
    actual_AL_H1_source_reference_distinct_physical_ends A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.W H1.C Ref
  have hNe:Ref.D.arc.e≠Ref.D.arc.f:=fun he=>hNe' (hSrc.trans ((congrArg some he).trans hFar.symm))
  obtain ⟨rev,_,ζ,he,hf,_,hζ⟩:=actual_AL_canonical_pair_orientation_ends H₀ hRel Ref.ζs Ref.ζs Ref.ξs Ref.ξs
    (fun r hr=>(Ref.trace r hr).2) (fun r hr=>(Ref.trace r hr).2)
  let near:Fin p₀:=if rev then Ref.D.arc.f else Ref.D.arc.e
  let far:Fin p₀:=if rev then Ref.D.arc.e else Ref.D.arc.f
  have he':(a k.val).e=some near:=by rw [he,hSrc,hFar];cases rev <;> rfl
  have hf':(a k.val).f=some far:=by rw [hf,hSrc,hFar];cases rev <;> rfl
  have hDistinct:near≠far:=by
    cases h:rev
    · simpa [near,far,h] using hNe
    · simpa [near,far,h] using hNe.symm
  let ξm:=actualALOrientPath rev Ref.ξm
  let ξs:=actualALOrientPath rev Ref.ξs
  have h0:ξm 0∈actualFlower (M.S (i+1)).P.L near:=by
    cases h:rev
    · simpa [ξm,near,h,actualALOrientPath,actualALOrientTime] using Ref.model0
    · simpa [ξm,near,h,actualALOrientPath,actualALOrientTime] using Ref.model1
  have h1:ξm 1∈actualFlower (M.S (i+1)).P.L far:=by
    cases h:rev
    · simpa [ξm,far,h,actualALOrientPath,actualALOrientTime] using Ref.model1
    · simpa [ξm,far,h,actualALOrientPath,actualALOrientTime] using Ref.model0
  have hHost0:∃j:Fin (H1.C near).m,((H1.C near).b j:ℂ)=Ref.x.val:=by
    cases h:rev
    · rw [show near=Ref.D.arc.e by simp [near,h]]; exact Ref.host0
    · rw [show near=Ref.D.arc.f by simp [near,h]]; exact Ref.host1
  have hHost1:∃j:Fin (H1.C far).m,((H1.C far).b j:ℂ)=Ref.x.val:=by
    cases h:rev
    · rw [show far=Ref.D.arc.f by simp [far,h]]; exact Ref.host1
    · rw [show far=Ref.D.arc.e by simp [far,h]]; exact Ref.host0
  let RR:CanonicalStarReference A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.C a k.val:=
    ⟨near,far,he',hf',hDistinct,Ref.x,hHost0,hHost1,ζ,ξm,ξs,h0,h1,
      fun r=>(Ref.geom (actualALOrientTime rev r)).2.2.2.1,
      fun r hr=>Ref.star _ (actual_AL_orient_time_interior rev hr),
      fun r _=>((Ref.geom (actualALOrientTime rev r)).2.2.1).trans (congrArg H1.J.D₀.emb (Ref.geom _).1),
      hζ⟩
  exact ⟨⟨src,hF,hRel,Ref,RR,rfl⟩,rfl⟩

theorem actual_AL_global_canonical_class_reference
    (k:Wset)(src:SideDatum P₀ h₀ b)
    (hF:Sum.inl (Quotient.mk (actualSideSetoid P₀ h₀ b) src)∈H1.F)
    (hRel:src.arc.Rel (M.marked.B.S.S).pos (a k.val)):
    Nonempty (GlobalCanonicalClass A M P Z B U C₁ hp D Q₂ R H1 Wset k):=by
  obtain ⟨F,_⟩:=actual_AL_global_canonical_class_reference_for_source A M P Z B U C₁ hp D Q₂ R H1 Wset k src hF hRel
  exact ⟨F⟩

structure GlobalCanonicalStarDictionary where
  Active:Finset Wset
  ref:∀k:Active,GlobalCanonicalClass A M P Z B U C₁ hp D Q₂ R H1 Wset k.val
  cover:∀k:Wset,∀src:SideDatum P₀ h₀ b,Sum.inl (Quotient.mk (actualSideSetoid P₀ h₀ b) src)∈H1.F→
    src.arc.Rel (M.marked.B.S.S).pos (a k.val)→k∈Active

theorem actual_AL_global_canonical_star_dictionary:
    Nonempty (GlobalCanonicalStarDictionary A M P Z B U C₁ hp D Q₂ R H1 Wset):=by
  classical
  let Active:=Wset.attach.filter (fun k=>∃src:SideDatum P₀ h₀ b,
    Sum.inl (Quotient.mk (actualSideSetoid P₀ h₀ b) src)∈H1.F∧src.arc.Rel (M.marked.B.S.S).pos (a k.val))
  have h(k:Active):Nonempty (GlobalCanonicalClass A M P Z B U C₁ hp D Q₂ R H1 Wset k.val):=by
    obtain ⟨src,hF,hRel⟩:=(Finset.mem_filter.1 k.property).2
    exact actual_AL_global_canonical_class_reference A M P Z B U C₁ hp D Q₂ R H1 Wset k.val src hF hRel
  exact ⟨⟨Active,fun k=>Classical.choice (h k),fun k src hF hRel=>Finset.mem_filter.2 ⟨Finset.mem_attach _ _,src,hF,hRel⟩⟩⟩

variable (GC:GlobalCanonicalStarDictionary A M P Z B U C₁ hp D Q₂ R H1 Wset)
def globalStarClasses (x:↥Xm):Finset Wset:=
  GC.Active.filter (fun k=>∃j:GC.Active,j.val=k∧(GC.ref j).ref.x=x)

theorem actual_AL_global_star_class_disjoint:
    Pairwise (Disjoint on (globalStarClasses A M P Z B U C₁ hp D Q₂ R H1 Wset GC)):=by
  intro x y hne
  refine Finset.disjoint_left.2 ?_
  intro k hx hy
  obtain ⟨i,hi,hxi⟩:=(Finset.mem_filter.1 hx).2
  obtain ⟨j,hj,hyj⟩:=(Finset.mem_filter.1 hy).2
  have he:i=j:=Subtype.ext (hi.trans hj.symm)
  subst j
  exact hne (hxi.symm.trans hyj)

/-- All occurring tested classes lie in the same fixed global
dictionary, and their actual old-star label agrees. This uses
the backwards occurrence field of the actual class atlas. -/
theorem actual_AL_tested_classes_global (At:DepthClassAtlas A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet):
    ∀k:At.Used,k.val∈globalStarClasses A M P Z B U C₁ hp D Q₂ R H1 Wset GC (At.ref k).x:=by
  intro k
  obtain ⟨u,hu⟩:=At.occurs k
  unfold concreteDepthCaseClass at hu
  cases he:(At.Choice u).kind with
  | inl L=>simp [he] at hu
  | inr G=>
    have hK:G.2.k=k.val.val:=Option.some.inj (by simpa only [he] using hu)
    have hF:Sum.inl (Quotient.mk (actualSideSetoid P₀ h₀ b) G.2.src)∈H1.F:=G.2.key.symm ▸ G.1.property
    have hRel:G.2.src.arc.Rel (M.marked.B.S.S).pos (a k.val.val):=hK ▸ G.2.wholeRel
    have hAct:=GC.cover k.val G.2.src hF hRel
    let j:GC.Active:=⟨k.val,hAct⟩
    have hSame:=actual_AL_canonical_star_unique A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.C a (GC.ref j).ref (At.ref k)
    exact Finset.mem_filter.2 ⟨hAct,j,rfl,hSame⟩

end GeneralMultibrot.ActualALMeasuredSelection
