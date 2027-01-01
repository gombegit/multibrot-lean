/-  At a selected full-period depth, the returned actual essential
gap lies in the SAME original canonical whole class. Use the
literal jointRoute of the pre-measurement tag: its genuine model
center returns to the fixed selected newest star, and the primary
physical endpoint indices return to themselves. Exact H1
star-pair uniqueness (including reversal) therefore identifies the
whole canonical class. Its orientation is then forced by the
distinct actual endpoints. No arbitrary returned class assumption. -/
module
public import GeneralMultibrot.ActualB13H4LiteralReturnedSelectedRoute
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
local instance literalCommonSelectedReferencePeriodNonzero : NeZero (towerPeriod 1 Sel.T'.relative (i+1)) :=
  ⟨by have := Sel.hp; omega⟩
local notation "l" => Par.S*p
local notation "k" => Sel.selection.selected.k
local notation "TL" => transverse Sel.selection.selected.Ret k

theorem actual_H4_literal_common_selected_reference
    (s:ℕ)(ht:s*p≤l)
    (Tst:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect (s*p) ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x s)
    (Gap:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ∀x:TL,ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect (s*p) ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x Tst
          ⟨(k,x.val),((R).selected.sub x.property).1.1⟩)
    (hNo:∀x:TL,(k,x.val)∉Tst.Test.corner)
    (Lt:LagEmbeddedDisk Sel.A (s*p))(hNon:(TL).Nonempty):
    letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
    let a:=(R).a k
    ∃v:Tst.At.Used,∃e:Fin (d^(s*p)),v.val.val=k∧
      (R).x.val=(Sel.A.support.J∘(Sel.A.time.A (s*p)).Q) ((Tst.At.fixed v).z e)∧
      ∃β:C(I,ℂ),(∀r,β r∈(Sel.A.time.A (s*p)).D)∧
      (∀r∈Ioo (0:I) 1,β r∈actualSewnFineDomain Sel.A Sel.Rel (s*p) Tst.S)∧
      (∀r∈Ioo (0:I) 1,β r∈(Tst.At.fixed v).W e)∧
      (∀r:I,Tst.S.R.G (β r)=(Tst.At.ref v).ξs r)∧
      (∀r:↥(Ioo (0:ℝ) 1),β ⟨r.val,r.property.1.le,r.property.2.le⟩=((Tst.At.fixed v).βstar e r:ℂ))∧
      ∀x:TL,
        β 0∈actualSewnFineHole Sel.A Sel.Rel (s*p) Tst.S (Gap x).lo∧
        β 1∈actualSewnFineHole Sel.A Sel.Rel (s*p) Tst.S (Gap x).hi∧
        (∃H:I×↥(Ioo (0:ℝ) 1)→actualSewnFineDomain Sel.A Sel.Rel (s*p) Tst.S,
          IsProperMap H∧(∀r:↥(Ioo (0:ℝ) 1),(H (0,r):ℂ)=
            (literalGap (actualSelectedDepthPath Sel.A ht
              ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γ
              ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γmem) (Gap x).st)
                ⟨r.val,r.property.1.le,r.property.2.le⟩)∧
          ∀r:↥(Ioo (0:ℝ) 1),(H (1,r):ℂ)=β ⟨r.val,r.property.1.le,r.property.2.le⟩)∧
      ∃α:ProperIdealPath (Sel.Rel.marked.B.S.h a.e) 0 (Sel.Rel.marked.B.S.h a.e) univ a.J,
      ∀r∈Ioo (0:I) 1,Sel.Rel.marked.B.S.P a.e (α.path r)=
        Tst.S.R.G ((literalGap (actualSelectedDepthPath Sel.A ht
          ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γ
          ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γmem) (Gap x).st) r):=by
  classical
  letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
  intro a
  have hRoutes:=actual_H4_literal_returned_selected_route Sel s ht Tst Gap hNo
  obtain ⟨x₀,hx₀⟩:=hNon
  obtain ⟨v,e,hk,hz,β,hβD,hβ₀,hβ₁,hβX,hβW,hβG,hβJ,H,α,hα⟩:=hRoutes ⟨x₀,hx₀⟩
  refine ⟨v,e,hk,hz,β,hβD,hβX,hβW,hβG,hβJ,fun x=>?_⟩
  obtain ⟨v',e',hk',hz',β',hβD',hβ₀',hβ₁',hβX',hβW',hβG',hβJ',H',α',hα'⟩:=hRoutes x
  have hv:v'=v:=Subtype.ext (Subtype.ext (hk'.trans hk.symm))
  subst v'
  have he:e'=e:=actual_AL_fixed_class_center_injective Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
    (R).D (R).Mrect (s*p) ht Tst.initial (R).initial (R).returns (R).H1 Tst.S (R).Good (R).Leaf (R).Wset Tst.Bsheet Tst.At Lt v
    (hz'.symm.trans hz)
  subst e'
  have hβ:β'=β:=by
    apply ContinuousMap.ext
    intro r
    have hc:IsClosed {r:I|β' r=β r}:=isClosed_eq β'.continuous β.continuous
    have hSub:Ioo (0:I) 1⊆{r:I|β' r=β r}:=by
      intro r hr
      exact (hβJ' ⟨r.val,hr⟩).trans (hβJ ⟨r.val,hr⟩).symm
    have hr:r∈closure (Ioo (0:I) 1):=by
      rw[closure_Ioo zero_ne_one]
      exact ⟨r.property.1,r.property.2⟩
    exact closure_minimal hSub hc hr
  subst β'
  exact ⟨hβ₀',hβ₁',H',α',hα'⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
