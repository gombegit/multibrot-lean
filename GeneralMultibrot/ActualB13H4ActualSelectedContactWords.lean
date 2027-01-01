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
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
open GeneralMultibrot.CanonicalJointOpenLift (linePt)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5600000

variable {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    {X:ActualRecordPhysicalProfile T M}{j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}
    (Sel:ActualFixedLagSelectedRecord X j i Par)
local notation "R" => Sel.selection
local notation "p" => towerPeriod 1 Sel.T'.relative (i+1)
local instance actualSelectedContactWordsPeriodNonzero : NeZero (towerPeriod 1 Sel.T'.relative (i+1)) :=
  ⟨by have := Sel.hp; omega⟩
local notation "l" => Par.S*p
local notation "k" => Sel.selection.selected.k
local notation "TL" => transverse Sel.selection.selected.Ret k

theorem actual_H4_actual_primary_contact_in_old_host
    (s:ℕ)(Tst:RelativeFineTimeData Sel.A Sel.Rel (s*p))
    (Lt:LagEmbeddedDisk Sel.A (s*p))(j:Fin p)(r:Fin Tst.P.m)
    (hE:relativeCoarsePhysical Sel.A Sel.Rel j⊆Tst.P.D r)(hIdx:Tst.P.index r=j)
    {z:ℂ}(hz:z∈actualSewnFineHole Sel.A Sel.Rel (s*p) Tst r)
    (hIncY:(Sel.A.time.incAt 0 (s*p) (Nat.zero_le _)).G z∈
      physicalDomain (Sel.A.time.A 0).D (fun j=>(Sel.A.time.A 0).H ''relativeCoarsePhysical Sel.A Sel.Rel j)):
    (Sel.A.time.incAt 0 (s*p) (Nat.zero_le _)).G z∈
      ((R).H1.J.D₀.emb ''(Sel.A.support.J.symm ''cell d hd Sel.A.support.a (Sel.Rel.Z i).X
        (lagModelHeight Sel.A) ((Sel.Rel.Z i).cell.sample j)))\((Sel.A.time.A 0).H ''relativeCoarsePhysical Sel.A Sel.Rel j):=by
  letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
  let Bt:=Sel.A.time.A (s*p)
  let B:=Sel.A.time.A 0
  let Inc:=Sel.A.time.incAt 0 (s*p) (Nat.zero_le _)
  let Ω:=Sel.A.support.J.symm ''cell d hd Sel.A.support.a (Sel.Rel.Z i).X
        (lagModelHeight Sel.A) ((Sel.Rel.Z i).cell.sample j)
  have hHost:Tst.P.D r⊆Ω:=actual_H4_periodic_fine_whole_host Sel.A Sel.Rel s Tst j r hE hIdx
  obtain ⟨u,hu,rfl⟩:=hz
  have huK:=Tst.P.sub r hu
  have huC:Bt.H u∈Bt.C:=Bt.HC ▸ mem_image_of_mem _ huK
  have huLt:Bt.H u∈Lt.O Sel.A:=Lt.cap huC
  have huD:Bt.H u∈Bt.D:=Bt.CD huC
  have huO:Inc.G (Bt.H u)∈(R).H1.L₀.O Sel.A:=
    (actual_H4_arbitrary_lag_embedded_inclusion Sel.A (s*p) (R).H1.L₀ Lt).1 huLt
  have hQ:B.Q (Inc.G (Bt.H u))=u:=(Inc.rel _ huD).trans (Bt.QH (Bt.KV huK))
  have huV:u∈lagPhysicalDisk Sel.A 0:=hQ ▸ (R).H1.L₀.bij.mapsTo huO
  have hEmbO:(R).H1.J.D₀.emb u∈(R).H1.L₀.O Sel.A:=by
    rw[←(R).H1.J.D₀.target]
    exact (R).H1.J.D₀.emb.map_source ((R).H1.J.D₀.source.symm ▸ huV)
  have he:Inc.G (Bt.H u)=(R).H1.J.D₀.emb u:=(R).H1.L₀.bij.injOn huO hEmbO
    (hQ.trans ((R).H1.J.D₀.rel _ huV).symm)
  exact ⟨he.symm ▸ mem_image_of_mem (R).H1.J.D₀.emb (hHost hu),
    fun hz=>hIncY.2 (mem_iUnion.2 ⟨j,hz⟩)⟩

/-- Raw contact set and all nonessential gaps of the original
measured vertical at a selected depth. The primary fine labels
are forced by the actual unique essential gap and complete
original endpoint geometry, so before/after skipped gaps are
the actual same-end proper paths, not arbitrary closed curves. -/
theorem actual_H4_actual_selected_contact_words
    (s:ℕ)(ht:s*p≤l)
    (Tst:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect (s*p) ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x s)
    (Gap:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ∀x:TL,ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect (s*p) ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x Tst
          ⟨(k,x.val),((R).selected.sub x.property).1.1⟩)
    (Lt:LagEmbeddedDisk Sel.A (s*p))(x:TL):
    letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
    let γ:=actualSelectedDepthPath Sel.A ht
      ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γ
      ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γmem
    let K:=fun r:Fin Tst.S.P.m=>actualSewnFineHole Sel.A Sel.Rel (s*p) Tst.S r
    let C:=γ⁻¹'(⋃r,K r)
    let st:=(Gap x).st
    let lo:=(Gap x).lo
    let hi:=(Gap x).hi
    let P:=Tst.S.S.P
    let h:=Tst.S.S.h
    let Inc:=(Sel.A.time.incAt 0 (s*p) (Nat.zero_le _)).G
    let W₀:=((R).H1.J.D₀.emb ''(Sel.A.support.J.symm ''cell d hd Sel.A.support.a (Sel.Rel.Z i).X
        (lagModelHeight Sel.A) ((Sel.Rel.Z i).cell.sample (R).selected.Ref.ref.Dmod.arc.e))) \
      ((Sel.A.time.A 0).H ''relativeCoarsePhysical Sel.A Sel.Rel (R).selected.Ref.ref.Dmod.arc.e)
    let W₁:=((R).H1.J.D₀.emb ''(Sel.A.support.J.symm ''cell d hd Sel.A.support.a (Sel.Rel.Z i).X
        (lagModelHeight Sel.A) ((Sel.Rel.Z i).cell.sample (R).selected.Ref.ref.Dmod.arc.f))) \
      ((Sel.A.time.A 0).H ''relativeCoarsePhysical Sel.A Sel.Rel (R).selected.Ref.ref.Dmod.arc.f)
    IsClosed C∧(0:I)∈C∧(1:I)∈C∧
    (∀r∈C∩Iic st.1,0<r→Inc (γ r)∈W₀)∧
    (∀r∈C∩Ici st.2,r<1→Inc (γ r)∈W₁)∧
    (∀u∈actualContactGaps C,u.2≤st.1→
      ∃β:ProperIdealPath (h (some lo)) 0 0 univ univ,
        ∀r∈Ioo (0:I) 1,(literalGap γ u) r=P (some lo) (β.path r))∧
    (∀u∈actualContactGaps C,st.2≤u.1→
      ∃β:ProperIdealPath (h (some hi)) 0 0 univ univ,
        ∀r∈Ioo (0:I) 1,(literalGap γ u) r=P (some hi) (β.path r)):=by
  classical
  letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
  intro γ K C st lo hi P h Inc W₀ W₁
  obtain ⟨l₀,l₁,hSub₀,hSub₁,hRot₀,hRot₁,hPrimary⟩:=
    actual_selected_record_primary_fine_gaps Sel (s*p) ht Tst Gap
  have hL:lo=l₀:=(hPrimary x).1
  have hH:hi=l₁:=(hPrimary x).2.1
  have hIdx₀:Tst.S.P.index lo=(R).selected.Ref.ref.Dmod.arc.e:=by
    rw[hL]
    apply Fin.ext
    rw[hRot₀,actual_AL_rotation_index_formula Sel.A Sel.Rel]
    simp[Nat.add_mod,Nat.mod_eq_of_lt (R).selected.Ref.ref.Dmod.arc.e.isLt]
  have hIdx₁:Tst.S.P.index hi=(R).selected.Ref.ref.Dmod.arc.f:=by
    rw[hH]
    apply Fin.ext
    rw[hRot₁,actual_AL_rotation_index_formula Sel.A Sel.Rel]
    simp[Nat.add_mod,Nat.mod_eq_of_lt (R).selected.Ref.ref.Dmod.arc.f.isLt]
  have hDis:Pairwise (Disjoint on K):=fun u v hne=>
    Set.disjoint_image_of_injective (Sel.A.time.A (s*p)).H.injective (Tst.S.P.disjoint hne)
  have hClosed:IsClosed C:=(isCompact_iUnion fun r=>(Tst.S.P.compact r).image (Sel.A.time.A (s*p)).H.continuous).isClosed.preimage γ.continuous
  obtain ⟨_,_,hProj,hEnds,_⟩:=actual_selected_record_raw_earlier_family Sel (s*p) ht Tst Gap
  obtain ⟨u₀,hu₀,u₁,hu₁,hEnd₀,hEnd₁⟩:=hEnds x
  have hAt0:γ 0∈K lo:=by
    rw[hL]
    have he:γ 0=(Sel.A.time.A (s*p)).H u₀:=by simpa using hEnd₀
    rw[he]
    exact mem_image_of_mem _ (hSub₀ hu₀)
  have hAt1:γ 1∈K hi:=by
    rw[hH]
    have he:γ 1=(Sel.A.time.A (s*p)).H u₁:=by simpa using hEnd₁
    rw[he]
    exact mem_image_of_mem _ (hSub₁ hu₁)
  have hTarget(r:I)(hr:r∈Ioo (0:I) 1):Inc (γ r)∈physicalDomain (Sel.A.time.A 0).D
      (fun j=>(Sel.A.time.A 0).H ''relativeCoarsePhysical Sel.A Sel.Rel j):=by
    have he:=hProj x r.val hr
    change Inc (γ (Set.projIcc 0 1 zero_le_one r.val))=(R).D.q k (linePt x.val r.val) at he
    rw[show Set.projIcc 0 1 zero_le_one r.val=r from projIcc_of_mem _ r.property] at he
    rw[he]
    exact (R).D.rect.maps k (CanonicalQuadCore.bx_pt
      ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).leafMem hr)
  refine ⟨hClosed,mem_iUnion.2 ⟨lo,hAt0⟩,mem_iUnion.2 ⟨hi,hAt1⟩,?_,?_,?_,?_⟩
  · intro r hr hp
    have hr1:r<1:=hr.2.trans_lt ((Gap x).contact.2.2.1.trans_le st.2.property.2)
    have hz:γ r∈K lo:=by rw[hL];exact (hPrimary x).2.2.1 r hr.2 hr.1
    exact actual_H4_actual_primary_contact_in_old_host Sel s Tst.S Lt _ lo (hL.symm ▸ hSub₀) hIdx₀ hz (hTarget r ⟨hp,hr1⟩)
  · intro r hr hp
    have hr0:0<r:=(st.1.property.1.trans_lt (Gap x).contact.2.2.1).trans_le hr.2
    have hz:γ r∈K hi:=by rw[hH];exact (hPrimary x).2.2.2 r hr.2 hr.1
    exact actual_H4_actual_primary_contact_in_old_host Sel s Tst.S Lt _ hi (hH.symm ▸ hSub₁) hIdx₁ hz (hTarget r ⟨hr0,hp⟩)
  · intro u hu hOrder
    have hne:u≠st:=by intro he;subst u;exact not_lt_of_ge hOrder (Gap x).contact.2.2.1
    obtain ⟨n,h₀,h₁,β,hβ⟩:=(Gap x).other u hu hne
    have hn:n=lo:=by
      by_contra h
      have hz:γ u.2∈K lo:=by rw[hL];exact (hPrimary x).2.2.1 _ hOrder hu.2.1
      exact disjoint_left.1 (hDis h) h₁ hz
    subst n
    exact ⟨β,hβ⟩
  · intro u hu hOrder
    have hne:u≠st:=by intro he;subst u;exact not_lt_of_ge hOrder (Gap x).contact.2.2.1
    obtain ⟨n,h₀,h₁,β,hβ⟩:=(Gap x).other u hu hne
    have hn:n=hi:=by
      by_contra h
      have hz:γ u.1∈K hi:=by rw[hH];exact (hPrimary x).2.2.2 _ hOrder hu.1
      exact disjoint_left.1 (hDis h) h₀ hz
    subst n
    exact ⟨β,hβ⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
