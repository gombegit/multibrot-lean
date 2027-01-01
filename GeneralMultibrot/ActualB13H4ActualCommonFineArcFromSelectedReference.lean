/-  At a selected full-period depth, the returned actual essential
gap lies in the SAME original canonical whole class. Use the
literal jointRoute of the pre-measurement tag: its genuine model
center returns to the fixed selected newest star, and the primary
physical endpoint indices return to themselves. Exact H1
star-pair uniqueness (including reversal) therefore identifies the
whole canonical class. Its orientation is then forced by the
distinct actual endpoints. No arbitrary returned class assumption. -/
module
public import GeneralMultibrot.ActualB13H4LiteralCommonSelectedReference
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
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualPhaseAStarPathClassification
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
local instance actualCommonFineArcFromSelectedReferencePeriodNonzero : NeZero (towerPeriod 1 Sel.T'.relative (i+1)) :=
  ⟨by have := Sel.hp; omega⟩
local notation "l" => Par.S*p
local notation "k" => Sel.selection.selected.k
local notation "TL" => transverse Sel.selection.selected.Ret k

theorem actual_H4_actual_common_fine_arc_from_selected_reference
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
    let b:=(R).a k
    let F:=Tst.S.R.G
    let P:=Tst.S.S.P
    let h:=Tst.S.S.h
    let Q:=Sel.Rel.marked.B.S.P
    let H:=Sel.Rel.marked.B.S.h
    ∃a:Arc P h,∃lo hi:Fin Tst.S.P.m,a.e=some lo∧a.f=some hi∧
      (∀x:TL,(Gap x).lo=lo∧(Gap x).hi=hi)∧
      ∃C₁:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (H b.e),
      ∃C₂:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (H b.f),
      (∀z∈CanonicalQuadCore.S (h a.e),b.T (C₁.T z)=C₂.T (a.T z))∧
      ∃v:Tst.At.Used,∃e:Fin (d^(s*p)),v.val.val=k∧
      (R).x.val=(Sel.A.support.J∘(Sel.A.time.A (s*p)).Q) ((Tst.At.fixed v).z e)∧
      ∃β:C(I,ℂ), (∀r,β r∈(Sel.A.time.A (s*p)).D)∧
      (∀r∈Ioo (0:I) 1,β r∈actualSewnFineDomain Sel.A Sel.Rel (s*p) Tst.S)∧
      (∀r∈Ioo (0:I) 1,β r∈(Tst.At.fixed v).W e)∧
      (∀r:I,F (β r)=(Tst.At.ref v).ξs r)∧
      (∀r:↥(Ioo (0:ℝ) 1),β ⟨r.val,r.property.1.le,r.property.2.le⟩=((Tst.At.fixed v).βstar e r:ℂ))∧
      ∃ζ:ProperIdealPath (H b.e) 0 (H b.e) univ b.J,
      (∀r∈Ioo (0:I) 1,Q b.e (ζ.path r)=F (β r))∧
      ∃βa:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
      (∀r∈Ioo (0:I) 1,C₁.T (βa.path r)=ζ.path r)∧
      (∀r∈Ioo (0:I) 1,P a.e (βa.path r)=β r)∧
      ∀x:TL,∃αa:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
        ∀r∈Ioo (0:I) 1,P a.e (αa.path r)=
          (literalGap (actualSelectedDepthPath Sel.A ht
            ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γ
            ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γmem) (Gap x).st) r:=by
  classical
  letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
  intro b F P h Q H
  obtain ⟨lo,hi,hSublo,hSubhi,hRotlo,hRothi,hPrimary⟩:=
    actual_selected_record_primary_fine_gaps Sel (s*p) ht Tst Gap
  obtain ⟨x₀,hx₀⟩:=hNon
  let z₀:TL:=⟨x₀,hx₀⟩
  have hNe:lo≠hi:=fun he=>(Gap z₀).distinct ((hPrimary z₀).1.trans (he.trans (hPrimary z₀).2.1.symm))
  have he₀:Tst.S.P.index lo=(R).selected.Ref.ref.Dmod.arc.e:=by
    apply Fin.ext
    rw[hRotlo,actual_AL_rotation_index_formula Sel.A Sel.Rel]
    simp[Nat.add_mod,Nat.mod_eq_of_lt (R).selected.Ref.ref.Dmod.arc.e.isLt]
  have he₁:Tst.S.P.index hi=(R).selected.Ref.ref.Dmod.arc.f:=by
    apply Fin.ext
    rw[hRothi,actual_AL_rotation_index_formula Sel.A Sel.Rel]
    simp[Nat.add_mod,Nat.mod_eq_of_lt (R).selected.Ref.ref.Dmod.arc.f.isLt]
  have hEnd₀:b.e=some (Tst.S.P.index lo):=(R).selected.Ref.near.trans (congrArg some he₀.symm)
  have hEnd₁:b.f=some (Tst.S.P.index hi):=(R).selected.Ref.far.trans (congrArg some he₁.symm)
  let C₁:MarkedCoverIso (P (some lo)) (Q b.e) F (h (some lo)) (H b.e):=hEnd₀.symm ▸ Tst.S.L lo
  let C₂:MarkedCoverIso (P (some hi)) (Q b.f) F (h (some hi)) (H b.f):=hEnd₁.symm ▸ Tst.S.L hi
  obtain ⟨v,e,hk,hz,β,hβD,hβX,hβW,hβG,hβJ,hLeaf⟩:=
    actual_H4_literal_common_selected_reference Sel s ht Tst Gap hNo Lt ⟨x₀,hx₀⟩
  obtain ⟨hβ0,hβ1,_,_,_⟩:=hLeaf z₀
  let A:=(R).a v.val.val
  have hArc:A=b:=congrArg (R).a hk
  have hCast:∀{D E:Arc Q H},D=E→
      ∀δ:ProperIdealPath (H D.e) 0 (H D.e) univ D.J,
      ∃ε:ProperIdealPath (H E.e) 0 (H E.e) univ E.J,
        ∀r,ε.path r=δ.path r:=by
    intro D E he δ
    cases he
    exact ⟨δ,fun _=>rfl⟩
  obtain ⟨ζ,hζ⟩:=hCast hArc (Tst.At.ref v).ζ
  have hζF:∀r∈Ioo (0:I) 1,F (β r)=Q b.e (ζ.path r):=by
    intro r hr
    change Tst.S.R.G (β r)=Q b.e (ζ.path r)
    rw [hβG r,hζ r,←hArc]
    exact ((Tst.At.ref v).trace r hr).symm
  let K:Option (Fin Tst.S.P.m)→Set ℂ:=fun q=>q.elim ∅ (actualSewnFineHole Sel.A Sel.Rel (s*p) Tst.S)
  let γ:TL→C(I,ℂ):=fun x=>literalGap (actualSelectedDepthPath Sel.A ht
    ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γ
    ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γmem) (Gap x).st
  have hγ0:∀x,γ x 0∈K (some lo):=by
    intro x
    simpa [γ,K,literalGap,actualContactSubpath,Icc.convexComb_zero,(hPrimary x).1] using (Gap x).at0
  have hγ1:∀x,γ x 1∈K (some hi):=by
    intro x
    simpa [γ,K,literalGap,actualContactSubpath,Icc.convexComb_one,(hPrimary x).2.1] using (Gap x).at1
  have hγ:∀x,∀r∈Ioo (0:I) 1,γ x r∈actualSewnFineDomain Sel.A Sel.Rel (s*p) Tst.S:=by
    intro x r hr
    obtain ⟨L,_,hL0,_⟩:=(hLeaf x).2.2.1
    let q:↥(Ioo (0:ℝ) 1):=⟨r.val,hr⟩
    have hpt:(L (0,q):ℂ)=γ x r:=hL0 q
    rw [←hpt]
    exact (L (0,q)).property
  have hα:∀x,∃α:ProperIdealPath (H b.e) 0 (H b.e) univ b.J,
      ∀r∈Ioo (0:I) 1,F (γ x r)=Q b.e (α.path r):=by
    intro x
    obtain ⟨_,_,_,α,hα⟩:=hLeaf x
    exact ⟨α,fun r hr=>(hα r hr).symm⟩
  have hSquares:∀x,∃L:I×↥(Ioo (0:ℝ) 1)→actualSewnFineDomain Sel.A Sel.Rel (s*p) Tst.S,
      IsProperMap L∧(∀r:↥(Ioo (0:ℝ) 1),(L (0,r):ℂ)=γ x ⟨r.val,r.property.1.le,r.property.2.le⟩)∧
      ∀r:↥(Ioo (0:ℝ) 1),(L (1,r):ℂ)=β ⟨r.val,r.property.1.le,r.property.2.le⟩:=fun x=>(hLeaf x).2.2.1
  let holes:=actual_AL_selected_fine_physical_holes Sel.A Sel.Rel (s*p) Tst.S
  obtain ⟨LS⟩:=actual_low_system holes Tst.S.S.S Tst.S.S.exhaust
  obtain ⟨a,hae,haf,La,Ma,hLM,βa,hβReturn,hβa,hαa⟩:=actual_H4_common_fine_arc_from_proper_squares
    Tst.S.S.S LS holes.openDomain Sel.Rel.marked.B.S.S b (some lo) (some hi) (fun he=>hNe (Option.some.inj he))
      (Tst.S.S.Uend lo) (Tst.S.S.Uend hi) C₁ C₂ Tst.S.f Tst.S.cover
      β ((hPrimary z₀).1 ▸ hβ0) ((hPrimary z₀).2.1 ▸ hβ1) hβX ζ hζF
      γ hγ0 hγ1 hγ hα hSquares
  exact ⟨a,lo,hi,hae,haf,fun x=>⟨(hPrimary x).1,(hPrimary x).2.1⟩,
    La,Ma,hLM,v,e,hk,hz,β,hβD,hβX,hβW,hβG,hβJ,ζ,fun r hr=>(hζF r hr).symm,βa,hβReturn,hβa,hαa⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
