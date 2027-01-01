/-  At a selected full-period depth, the returned actual essential
gap lies in the SAME original canonical whole class. Use the
literal jointRoute of the pre-measurement tag: its genuine model
center returns to the fixed selected newest star, and the primary
physical endpoint indices return to themselves. Exact H1
star-pair uniqueness (including reversal) therefore identifies the
whole canonical class. Its orientation is then forced by the
distinct actual endpoints. No arbitrary returned class assumption. -/
module
public import GeneralMultibrot.ActualB13H4ActualCommonFineArcFromSelectedReference
public import GeneralMultibrot.ActualB13H4ArbitraryLagEmbeddedInclusion
public import GeneralMultibrot.ActualDLH4PeriodicFineWholeHost
public import GeneralMultibrot.ActualB13SelectedRecordLiteralPrefix
public import GeneralMultibrot.ActualB13H4RawPinViaAllContactWords
public import GeneralMultibrot.ActualB13H4ActualSelectedContactWords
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
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
open GeneralMultibrot.CanonicalJointOpenLift (linePt)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5600000

variable {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    {X:ActualRecordPhysicalProfile T M}{j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}
    (Sel:ActualFixedLagSelectedRecord X j i Par)
attribute [local instance] selectedPeriodNonzero
local notation "R" => Sel.selection
local notation "p" => towerPeriod 1 Sel.T'.relative (i+1)
local notation "l" => Par.S*p
local notation "k" => Sel.selection.selected.k
local notation "TL" => transverse Sel.selection.selected.Ret k

theorem actual_H4_selected_raw_family_inclusion_pin
    (s:ℕ)(ht:s*p≤l)
    (Tst:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect (s*p) ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x s)
    (Gap:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ∀x:TL,ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect (s*p) ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x Tst
          ⟨(k,x.val),((R).selected.sub x.property).1.1⟩)
    (Lt:LagEmbeddedDisk Sel.A (s*p))
    (a:Arc Tst.S.S.P Tst.S.S.h)(lo hi:Fin Tst.S.P.m)
    (he:a.e=some lo)(hf:a.f=some hi)
    (hLabels:∀x:TL,(Gap x).lo=lo∧(Gap x).hi=hi)
    (α:∀x:TL,ProperIdealPath (Tst.S.S.h a.e) 0 (Tst.S.S.h a.e) univ a.J)
    (hα:∀x:TL,∀r∈Ioo (0:I) 1,Tst.S.S.P a.e ((α x).path r)=
      (literalGap (actualSelectedDepthPath Sel.A ht
        ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γ
        ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γmem) (Gap x).st) r)
    {Jg:ℂ→ℂ}(Jc:ContinuousOn Jg (CanonicalQuadCore.S (Tst.S.S.h a.e)))
    (Jm:MapsTo Jg (CanonicalQuadCore.S (Tst.S.S.h a.e))
      (CanonicalQuadCore.S (Sel.Rel.marked.B.S.h ((R).a k).e)))
    (Je:∀z∈CanonicalQuadCore.S (Tst.S.S.h a.e),Sel.Rel.marked.B.S.P ((R).a k).e (Jg z)=
      (Sel.A.time.incAt 0 (s*p) (Nat.zero_le _)).G (Tst.S.S.P a.e z))
    (B₀:RingCoordinates
      ((R).H1.J.D₀.emb '' (Sel.A.support.J.symm ''cell d hd Sel.A.support.a (Sel.Rel.Z i).X
        (lagModelHeight Sel.A) ((Sel.Rel.Z i).cell.sample (R).selected.Ref.ref.Dmod.arc.e)))
      ((Sel.A.time.A 0).H ''relativeCoarsePhysical Sel.A Sel.Rel (R).selected.Ref.ref.Dmod.arc.e))
    (B₁:RingCoordinates
      ((R).H1.J.D₀.emb '' (Sel.A.support.J.symm ''cell d hd Sel.A.support.a (Sel.Rel.Z i).X
        (lagModelHeight Sel.A) ((Sel.Rel.Z i).cell.sample (R).selected.Ref.ref.Dmod.arc.f)))
      ((Sel.A.time.A 0).H ''relativeCoarsePhysical Sel.A Sel.Rel (R).selected.Ref.ref.Dmod.arc.f))
    (T₀:EndTransport B₀.P (Sel.Rel.marked.B.S.P ((R).a k).e) id B₀.h (Sel.Rel.marked.B.S.h ((R).a k).e))
    (T₁:EndTransport B₁.P (Sel.Rel.marked.B.S.P ((R).a k).f) id B₁.h (Sel.Rel.marked.B.S.h ((R).a k).f))
    {r₀ r₁:ℝ}
    (hr₀:r₀∈Ioo 0 (Tst.S.S.h a.e))(hr₁:r₁∈Ioo 0 (Tst.S.S.h a.f))
    (hLow₀:∀z∈CanonicalQuadCore.S r₀,Jg z∈T₀.T '' CanonicalQuadCore.S B₀.h)
    (hLow₁:∀z∈CanonicalQuadCore.S r₁,Jg (a.T' z)∈(((R).a k).T'∘T₁.T) '' CanonicalQuadCore.S B₁.h)
    (hTails:∀π:ProperIdealPath (Tst.S.S.h a.e) 0 (Tst.S.S.h a.e) univ a.J,
      (∀ᶠ r in 𝓝[>] (0:ℝ),Jg ((actualProperPath π).extend r)∈T₀.T '' CanonicalQuadCore.S B₀.h)∧
      (∀ᶠ r in 𝓝[<] (1:ℝ),Jg ((actualProperPath π).extend r)∈(((R).a k).T'∘T₁.T) '' CanonicalQuadCore.S B₁.h)):
    ∀x:TL,∀r∈Ioo (0:I) 1,Jg ((α x).path r)=
      ((R).Mrect k).M.R.Φ (linePt x.val (((Gap x).st.1:ℝ)+(r:ℝ)*(((Gap x).st.2:ℝ)-((Gap x).st.1:ℝ)))+1):=by
  classical
  letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
  intro x r hr
  let b:=(R).a k
  let M0:=((R).Mrect k).M
  let P:=Tst.S.S.P
  let Q:=Sel.Rel.marked.B.S.P
  let B:=Sel.A.time.A 0
  let e₀:=(R).selected.Ref.ref.Dmod.arc.e
  let e₁:=(R).selected.Ref.ref.Dmod.arc.f
  let O₀:=(R).H1.J.D₀.emb ''(Sel.A.support.J.symm ''cell d hd Sel.A.support.a (Sel.Rel.Z i).X
        (lagModelHeight Sel.A) ((Sel.Rel.Z i).cell.sample e₀))
  let O₁:=(R).H1.J.D₀.emb ''(Sel.A.support.J.symm ''cell d hd Sel.A.support.a (Sel.Rel.Z i).X
        (lagModelHeight Sel.A) ((Sel.Rel.Z i).cell.sample e₁))
  let K₀:=B.H ''relativeCoarsePhysical Sel.A Sel.Rel e₀
  let K₁:=B.H ''relativeCoarsePhysical Sel.A Sel.Rel e₁
  let W₀:=O₀\K₀
  let W₁:=O₁\K₁
  let Inc:=(Sel.A.time.incAt 0 (s*p) (Nat.zero_le _)).G
  let γ:=actualSelectedDepthPath Sel.A ht
    ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γ
    ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γmem
  let st:=(Gap x).st
  let K:=fun r:Fin Tst.S.P.m=>actualSewnFineHole Sel.A Sel.Rel (s*p) Tst.S r
  let C:=γ⁻¹'(⋃r,K r)
  obtain ⟨hC,h0,h1,hContact₀,hContact₁,hOther₀,hOther₁⟩:=
    actual_H4_actual_selected_contact_words Sel s ht Tst Gap Lt x
  have hWidth:0<M0.R.W-2:=by
    have hMem:x.val∈Ioo 0 ((R).D.X k):=((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).leafMem
    have hm:0<(R).D.X k:=hMem.1.trans hMem.2
    have hEq:=(R).D.width_eq k
    rw[(R).rectEq k] at hEq
    by_contra hn
    rw[max_eq_left (le_of_not_gt hn)] at hEq
    exact hm.ne' hEq
  have hx0:x.val∈Ioo 0 ((R).D.X k):=((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).leafMem
  have hx:x.val+1∈Ioo 0 M0.R.W:=by
    have hEq:=(R).D.width_eq k
    rw[(R).rectEq k,max_eq_right hWidth.le] at hEq
    exact ⟨by linarith[hx0.1],by dsimp[M0];linarith[hx0.2,hEq]⟩
  obtain ⟨χ,ω,hχ,hω,hωm,hω1⟩:=actual_H4_original_vertical_both_ordinary Sel.Rel.marked.B.S.S b M0 hx
  obtain ⟨_,_,hProj,_,_⟩:=actual_selected_record_raw_earlier_family Sel (s*p) ht Tst Gap
  have hVert(u:I)(hu:u∈Ioo (0:I) 1):χ.path u=M0.R.Φ (linePt x.val u.val+1):=by
    rw[hχ u hu]
    congr 1
    unfold linePt
    push_cast
    ring
  have hγ:∀u∈Ioo (0:I) 1,Q b.e (χ.path u)=Inc (γ u):=by
    intro u hu
    dsimp only [Q, b]
    rw[hVert _ hu,←(R).rectEq k,←(R).D.chart_eq k]
    have hx:=hProj x u.val hu
    change Inc (γ (Set.projIcc 0 1 zero_le_one u.val))=(R).D.q k (linePt x.val u.val) at hx
    rw[show Set.projIcc 0 1 zero_le_one u.val=u from projIcc_of_mem _ u.property] at hx
    exact hx.symm
  obtain ⟨hO₀,_,_,hK₀O,hW₀Y,_,_,_⟩:=actual_H4_selected_embedded_host Sel.A Sel.Rel Sel.P Sel.U₁ Sel.Z Sel.C₁
    (R).H1.L₀ (R).H1.L₁ (R).H1.J e₀
  obtain ⟨hO₁,_,_,hK₁O,hW₁Y,_,_,_⟩:=actual_H4_selected_embedded_host Sel.A Sel.Rel Sel.P Sel.U₁ Sel.Z Sel.C₁
    (R).H1.L₀ (R).H1.L₁ (R).H1.J e₁
  have hY₀:W₀⊆physicalDomain B.D (fun idx=>B.H ''relativeCoarsePhysical Sel.A Sel.Rel idx):=by
    rw[actual_AL_lag_H1_target_domain_eq Sel.A Sel.Rel]
    exact hW₀Y
  have hY₁:W₁⊆physicalDomain B.D (fun idx=>B.H ''relativeCoarsePhysical Sel.A Sel.Rel idx):=by
    rw[actual_AL_lag_H1_target_domain_eq Sel.A Sel.Rel]
    exact hW₁Y
  have hW₀o:IsOpen W₀:=hO₀.sdiff ((Sel.Rel.marked.coarse.compact e₀).image B.H.continuous).isClosed
  have hW₁o:IsOpen W₁:=hO₁.sdiff ((Sel.Rel.marked.coarse.compact e₁).image B.H.continuous).isClosed
  have hN₀:physicalF B.D (fun idx=>B.H ''relativeCoarsePhysical Sel.A Sel.Rel idx) b.e=𝓝ˢ K₀:=by
    rw[(R).selected.Ref.near];rfl
  have hN₁:physicalF B.D (fun idx=>B.H ''relativeCoarsePhysical Sel.A Sel.Rel idx) b.f=𝓝ˢ K₁:=by
    rw[(R).selected.Ref.far];rfl
  have hYK₀:physicalDomain B.D (fun idx=>B.H ''relativeCoarsePhysical Sel.A Sel.Rel idx)⊆K₀ᶜ:=
    fun z hz h=>hz.2 (mem_iUnion.2 ⟨e₀,h⟩)
  have hYK₁:physicalDomain B.D (fun idx=>B.H ''relativeCoarsePhysical Sel.A Sel.Rel idx)⊆K₁ᶜ:=
    fun z hz h=>hz.2 (mem_iUnion.2 ⟨e₁,h⟩)
  have hOther₀':∀u∈actualContactGaps C,u.2≤st.1→∃β:ProperIdealPath (Tst.S.S.h a.e) 0 0 univ univ,
      ∀v∈Ioo (0:I) 1,(literalGap γ u) v=P a.e (β.path v):=by
    rw[he,←(hLabels x).1];exact hOther₀
  have hOther₁':∀u∈actualContactGaps C,st.2≤u.1→∃β:ProperIdealPath (Tst.S.S.h a.f) 0 0 univ univ,
      ∀v∈Ioo (0:I) 1,(literalGap γ u) v=P a.f (β.path v):=by
    rw[hf,←(hLabels x).2];exact hOther₁
  have hPin:=actual_H4_raw_pin_via_all_contact_words Tst.S.S.S Sel.Rel.marked.B.S.S a b B₀ B₁ T₀ T₁
    hN₀ hN₁ hO₀ hO₁ hK₀O hK₁O hW₀o hW₁o hY₀ hY₁ hYK₀ hYK₁ Jc Jm Je hr₀ hr₁ hLow₀ hLow₁
    (α x) (hTails (α x)).1 (hTails (α x)).2 γ χ.path ω χ.interior hωm χ.start.2 hω1 hω hγ
    hC h0 h1 (Gap x).contact.2.2.1 (Gap x).contact.1 (Gap x).contact.2.1
    hContact₀ hContact₁ hOther₀' hOther₁' (hα x)
  rw[hPin _ hr]
  have hp:=actual_contact_affine_mem_open (Gap x).contact.2.2.1 hr
  have hInt:Icc.convexComb st.1 st.2 r∈Ioo (0:I) 1:=
    ⟨st.1.property.1.trans_lt hp.1,hp.2.trans_le st.2.property.2⟩
  change χ.path (Icc.convexComb st.1 st.2 r)=_
  rw[hVert _ hInt]
  have he:((Icc.convexComb st.1 st.2 r:I):ℝ)=(st.1:ℝ)+(r:ℝ)*((st.2:ℝ)-(st.1:ℝ)):=by
    rw[Icc.coe_convexComb];ring
  rw[he]

end GeneralMultibrot.ActualNormalizedFilledEnd
