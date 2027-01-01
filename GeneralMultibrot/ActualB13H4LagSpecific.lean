/- At a selected full-period depth, the returned actual essential
gap lies in the SAME original canonical whole class. Use the
literal jointRoute of the pre-measurement tag: its genuine model
center returns to the fixed selected newest star, and the primary
physical endpoint indices return to themselves. Exact H1
star-pair uniqueness (including reversal) therefore identifies the
whole canonical class. Its orientation is then forced by the
distinct actual endpoints. No arbitrary returned class assumption. -/
module
public import GeneralMultibrot.ActualB13H4CommonSelectedStarCenterPin
public import GeneralMultibrot.ActualB13H4SelectedReferenceInputs
public import GeneralMultibrot.ActualB13H4ArbitraryLagEmbeddedInclusion
public import GeneralMultibrot.ActualDLH4NativeMeasuredCenter
public import GeneralMultibrot.ActualB13H4CommonFineArcFromProperSquares
public import GeneralMultibrot.ActualB13H4LagH1UnorderedStarPair
public import GeneralMultibrot.ActualALConcreteDepthTags
public import GeneralMultibrot.ActualALDepthFixedCenterMetric
public import GeneralMultibrot.ActualB13H4SameSheetProperSlide
public import GeneralMultibrot.ParameterRaysCore
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualALRetainedTransverseMass
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualALPhysicalCornerMass
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.ActualALWideSheetAtlas
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
open GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualPhaseAStarPathClassification GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5600000

variable {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    {X:ActualRecordPhysicalProfile T M}{j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}
    (Sel:ActualFixedLagSelectedRecord X j i Par)
local notation "R" => Sel.selection
local notation "p" => towerPeriod 1 Sel.T'.relative (i+1)
local notation "l" => Par.S*p
local notation "k" => Sel.selection.selected.k
local notation "TL" => transverse Sel.selection.selected.Ret k

variable [NeZero (towerPeriod 1 Sel.T'.relative (i+1))]
variable (s:ℕ)(ht:s*(towerPeriod 1 Sel.T'.relative (i+1))≤(Par.S*(towerPeriod 1 Sel.T'.relative (i+1))))
    (Tst:ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s*(towerPeriod 1 Sel.T'.relative (i+1))) ht (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x s)
    (Gap:∀x:(transverse Sel.selection.selected.Ret Sel.selection.selected.k),ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s*(towerPeriod 1 Sel.T'.relative (i+1))) ht (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x Tst
        ⟨((Sel.selection.selected.k),x.val),((Sel.selection).selected.sub x.property).1.1⟩)
local notation "b₀" => Sel.selection.a k
local notation "P₀" => Tst.S.S.P
local notation "h₀" => Tst.S.S.h
local notation "Q₀" => Sel.Rel.marked.B.S.P
local notation "k₀" => Sel.Rel.marked.B.S.h
local notation "Fret" => Tst.S.R.G
local notation "Inc" => GeneralMultibrot.ActualNestedFilledEndInclusion.NestedInclusion.G (Sel.A.time.incAt 0 (s*p) (Nat.zero_le _))
local notation "Xf" => actualSewnFineDomain Sel.A Sel.Rel (s*p) Tst.S

/-- The one actual arc, the one selected fixed physical metric
sheet, and all its original leaf representatives. The analytic
old target star section is pinned to that very sheet. -/
structure ActualH4LagSpecific where
  Lt:LagEmbeddedDisk Sel.A (s*p)
  a:Arc P₀ h₀
  lo:Fin Tst.S.P.m
  hi:Fin Tst.S.P.m
  ae:a.e=some lo
  af:a.f=some hi
  labels:∀x:TL,(Gap x).lo=lo∧(Gap x).hi=hi
  Cnear:MarkedCoverIso (P₀ a.e) (Q₀ (b₀).e) Fret (h₀ a.e) (k₀ (b₀).e)
  Cfar:MarkedCoverIso (P₀ a.f) (Q₀ (b₀).f) Fret (h₀ a.f) (k₀ (b₀).f)
  square:∀z∈CanonicalQuadCore.S (h₀ a.e),(b₀).T (Cnear.T z)=Cfar.T (a.T z)
  α:∀x:TL,ProperIdealPath (h₀ a.e) 0 (h₀ a.e) univ a.J
  raw:∀x:TL,∀r∈Ioo (0:I) 1,P₀ a.e ((α x).path r)=
    (literalGap (actualSelectedDepthPath Sel.A ht
      ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γ
      ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γmem) (Gap x).st) r
  v:Tst.At.Used
  sheet:Fin (d^(s*p))
  key:v.val.val=k
  center:(R).x.val=(Sel.A.support.J∘(Sel.A.time.A (s*p)).Q) ((Tst.At.fixed v).z sheet)
  refX:(Tst.At.ref v).x=(R).x
  β:C(I,ℂ)
  βD:∀r,β r∈(Sel.A.time.A (s*p)).D
  βX:∀r∈Ioo (0:I) 1,β r∈Xf
  βW:∀r∈Ioo (0:I) 1,β r∈(Tst.At.fixed v).W sheet
  βG:∀r:I,Fret (β r)=(Tst.At.ref v).ξs r
  ζ:ProperIdealPath (k₀ (b₀).e) 0 (k₀ (b₀).e) univ (b₀).J
  ζRet:∀r∈Ioo (0:I) 1,Q₀ (b₀).e (ζ.path r)=Fret (β r)
  βa:ProperIdealPath (h₀ a.e) 0 (h₀ a.e) univ a.J
  βaRet:∀r∈Ioo (0:I) 1,Cnear.T (βa.path r)=ζ.path r
  βaPhys:∀r∈Ioo (0:I) 1,P₀ a.e (βa.path r)=β r
  Lstar:ℂ→ℂ
  LstarD:DifferentiableOn ℂ Lstar
    ((R).H1.J.D₀.emb ''(Sel.A.support.J.symm ''actualStarDisk (Sel.Rel.Z i).cell (R).H1.C (R).x))
  LstarM:MapsTo Lstar
    ((R).H1.J.D₀.emb ''(Sel.A.support.J.symm ''actualStarDisk (Sel.Rel.Z i).cell (R).H1.C (R).x))
    (CanonicalQuadCore.S (k₀ (b₀).e))
  LstarProj:∀z∈(R).H1.J.D₀.emb ''(Sel.A.support.J.symm ''actualStarDisk (Sel.Rel.Z i).cell (R).H1.C (R).x),
    Q₀ (b₀).e (Lstar z)=z
  LstarRef:∀r∈Ioo (0:I) 1,Lstar ((Tst.At.ref v).ξs r)=ζ.path r
  centerPin:P₀ a.e (Cnear.R (Lstar ((R).H1.J.D₀.emb (Sel.A.support.J.symm (R).x.val))))=(Tst.At.fixed v).z sheet
  inclusionPin:Inc ((Tst.At.fixed v).z sheet)=(R).H1.J.D₀.emb (Sel.A.support.J.symm (R).x.val)

theorem actual_H4_lag_specific_exists (hNo:∀x:TL,(k,x.val)∉Tst.Test.corner)
    (hδ:0<δ)(hδ':δ<1):Nonempty (ActualH4LagSpecific Sel s ht Tst Gap):=by
  classical
  obtain ⟨hNon,⟨Lt⟩⟩:=actual_H4_selected_reference_inputs Sel hδ hδ' (s*p)
  obtain ⟨a,lo,hi,he,hf,hLabels,Cnear,Cfar,hSq,v,e,hk,hz,β,hβD,hβX,hβW,hβG,hβJ,
    ζ,hζ,βa,hRet,hPhys,hRaw⟩:=actual_H4_actual_common_fine_arc_from_selected_reference Sel s ht Tst Gap hNo Lt hNon
  choose α hα using hRaw
  have hFix:((criticalIter d Sel.A.support.a)^[s*p]) (R).x.val=(R).x.val:=by
    have hP:((criticalIter d Sel.A.support.a)^[p]) (R).x.val=(R).x.val:=((Sel.Rel.Z i).cell.oldFullReturn _ (R).x.property).1
    have hA:∀v:ℕ,(((criticalIter d Sel.A.support.a)^[p])^[v]) (R).x.val=(R).x.val:=by
      intro v
      induction v with
      | zero=>rfl
      | succ v ih=>rw[iterate_succ_apply',ih,hP]
    rw[Nat.mul_comm,iterate_mul,hA]
  have hRefX:(Tst.At.ref v).x=(R).x:=by
    apply Subtype.ext
    have h:=((Tst.At.fixed v).geometry e).2.2.2.2.2
    rw[←hz,hFix] at h
    exact h.symm
  obtain ⟨Lstar,Ld,Lm,Le,LRef,hPin,hInc⟩:=actual_H4_common_selected_star_center_pin Sel s ht Tst Lt v e hk hz
    a Cnear β hβW hβG ζ hζ βa hRet hPhys
  exact ⟨⟨Lt,a,lo,hi,he,hf,hLabels,Cnear,Cfar,hSq,α,hα,v,e,hk,hz,hRefX,
    β,hβD,hβX,hβW,hβG,ζ,hζ,βa,hRet,hPhys,Lstar,
    by simpa only[hRefX] using Ld,by simpa only[hRefX] using Lm,
    by simpa only[hRefX] using Le,LRef,by simpa only[hRefX] using hPin,by simpa only[hRefX] using hInc⟩⟩

namespace ActualH4LagSpecific
variable (L:ActualH4LagSpecific Sel s ht Tst Gap)

local notation "RefT" => CanonicalStarReference Sel.A Sel.Rel Sel.P Sel.U₁ Sel.Z Sel.C₁
  Sel.selection.H1.L₀ Sel.selection.H1.L₁ Sel.selection.H1.J Sel.selection.H1.C Sel.selection.a

/-- Exact cast of the stored canonical reference, followed by
retention of its already selected marked ζ coordinate. No new
reference physical path is chosen. -/
def canonicalRef:RefT k:=by
  let Ref:RefT k:=L.key ▸ Tst.At.ref L.v
  have hPhys:∀r:I,Ref.ξs r=(Tst.At.ref L.v).ξs r:=by
    have he:{idx₀ idx₁:Fin (R).m}→(h:idx₀=idx₁)→(A:RefT idx₀)→∀r:I,(h ▸ A : RefT idx₁).ξs r=A.ξs r:=by
      intro _ _ h A r;cases h;rfl
    exact he L.key (Tst.At.ref L.v)
  have hNear:Ref.near=(R).selected.Ref.ref.Dmod.arc.e:=Option.some.inj (Ref.nearEq.symm.trans (R).selected.Ref.near)
  have hFar:Ref.far=(R).selected.Ref.ref.Dmod.arc.f:=Option.some.inj (Ref.farEq.symm.trans (R).selected.Ref.far)
  have hX:Ref.x=(R).x:=by
    have h:{idx₀ idx₁:Fin (R).m}→(he:idx₀=idx₁)→(A:RefT idx₀)→(he ▸ A : RefT idx₁).x=A.x:=by
      intro _ _ he A;cases he;rfl
    exact (h L.key (Tst.At.ref L.v)).trans L.refX
  exact ⟨(R).selected.Ref.ref.Dmod.arc.e,(R).selected.Ref.ref.Dmod.arc.f,(R).selected.Ref.near,(R).selected.Ref.far,
    by simpa only[hNear,hFar] using Ref.distinct,(R).x,
    by rw [←hNear]; exact Ref.host0.imp (fun _ hr => hr.trans (congrArg Subtype.val hX)),
    by rw [←hFar]; exact Ref.host1.imp (fun _ hr => hr.trans (congrArg Subtype.val hX)),
    L.ζ,Ref.ξm,Ref.ξs,by simpa only[hNear] using Ref.model0,by simpa only[hFar] using Ref.model1,
    Ref.mem,by simpa only[hX] using Ref.star,Ref.embed,
    fun r hr=>(L.ζRet r hr).trans ((L.βG r).trans (hPhys r).symm)⟩

theorem canonicalRef_x:(L.canonicalRef Sel s ht Tst Gap).x=(R).x:=rfl

theorem canonicalRef_source(r:I):(L.canonicalRef Sel s ht Tst Gap).ξs r=(Tst.At.ref L.v).ξs r:=by
  have h:{idx₀ idx₁:Fin (R).m}→(h:idx₀=idx₁)→(A:RefT idx₀)→∀r:I,(h ▸ A : RefT idx₁).ξs r=A.ξs r:=by
    intro _ _ h A r;cases h;rfl
  exact h L.key (Tst.At.ref L.v) r

theorem canonicalRef_ζ:(L.canonicalRef Sel s ht Tst Gap).ζ=L.ζ:=rfl

theorem canonicalRef_near:(L.canonicalRef Sel s ht Tst Gap).near=(R).selected.Ref.ref.Dmod.arc.e:=
  Option.some.inj ((L.canonicalRef Sel s ht Tst Gap).nearEq.symm.trans (R).selected.Ref.near)

theorem canonicalRef_far:(L.canonicalRef Sel s ht Tst Gap).far=(R).selected.Ref.ref.Dmod.arc.f:=
  Option.some.inj ((L.canonicalRef Sel s ht Tst Gap).farEq.symm.trans (R).selected.Ref.far)

end ActualH4LagSpecific

end GeneralMultibrot.ActualNormalizedFilledEnd
