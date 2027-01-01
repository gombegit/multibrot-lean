/-  At a genuine selected full-period depth, the same original
retained leaves all cross from one actual primary low fine hole
to one actual primary far fine hole. The whole compact
attachment, not just the periodic labels, is preserved before
and after the unique cross gap. This isolates the physical
endpoints needed by the common H4 fine arc and collar pin. -/
module
public import GeneralMultibrot.ActualB13SelectedRecordLiteralPrefix
public import GeneralMultibrot.ActualALRotationUniqueLiteralGap
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualALRetainedTransverseMass
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.CanonicalActualUniqueGapPrefix GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3300000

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
local notation "Kb" => relativeCoarsePhysical Sel.A Sel.Rel

theorem actual_selected_record_primary_fine_gaps
    (t:ℕ)(ht:t≤l){u:ℕ}
    (Tst:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect t ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x u)
    (Gap:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ∀x:TL,ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect t ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x Tst
          ⟨(k,x.val),((R).selected.sub x.property).1.1⟩):
    letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
    let a:=(R).selected.Ref.ref.Dmod.arc.e
    let b₁:=(R).selected.Ref.ref.Dmod.arc.f
    let γ:=fun x:TL=>actualSelectedDepthPath Sel.A ht
      ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γ
      ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γmem
    let K:=fun v:Fin Tst.S.P.m=>actualSewnFineHole Sel.A Sel.Rel t Tst.S v
    ∃lo hi:Fin Tst.S.P.m,Kb a⊆Tst.S.P.D lo∧Kb b₁⊆Tst.S.P.D hi∧
      Tst.S.P.index lo=((finRotate p:Fin p→Fin p)^[t]) a∧
      Tst.S.P.index hi=((finRotate p:Fin p→Fin p)^[t]) b₁∧
      ∀x:TL,(Gap x).lo=lo∧(Gap x).hi=hi∧
        (∀v≤(Gap x).st.1,γ x v∈⋃w,K w→γ x v∈K lo)∧
        (∀v≥(Gap x).st.2,γ x v∈⋃w,K w→γ x v∈K hi):=by
  classical
  letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
  intro a b₁ γ K
  obtain ⟨lo,hlo,hSublo⟩:=actual_AL_arbitrary_time_primary_palette Sel.A Sel.Rel t Tst.S a
  obtain ⟨hi,hhi,hSubhi⟩:=actual_AL_arbitrary_time_primary_palette Sel.A Sel.Rel t Tst.S b₁
  refine ⟨lo,hi,hSublo,hSubhi,hlo,hhi,fun x=>?_⟩
  have hOne:=
    actual_AL_raw_selected_earlier_leaf Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (R).D (R).Mrect t ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf
      ⟨(k,x.val),((R).selected.sub x.property).1.1⟩ (R).rectEq
      (actual_selected_record_whole_reserve Sel) a b₁ (R).selected.Ref.near (R).selected.Ref.far
  obtain ⟨p₀,hp₀,p₁,hp₁,h0,h1⟩:=hOne.2.2.2
  have hStart:γ x 0∈K lo:=by rw[h0];exact mem_image_of_mem _ (hSublo hp₀)
  have hEnd:γ x 1∈K hi:=by rw[h1];exact mem_image_of_mem _ (hSubhi hp₁)
  have hClosed(v:Fin Tst.S.P.m):IsClosed (K v):=
    ((Tst.S.P.compact v).image (Sel.A.time.A t).H.continuous).isClosed
  have hDis:Pairwise (Disjoint on K):=fun v w hne=>
    Set.disjoint_image_of_injective (Sel.A.time.A t).H.injective (Tst.S.P.disjoint hne)
  obtain ⟨hPre,hPost,hs,ht'⟩:=actual_unique_nontrivial_gap_prefix_suffix K hClosed hDis
    (γ x) hStart hEnd (Gap x).contact (Gap x).uniqueCross
  have he₀:(Gap x).lo=lo:=by
    by_contra hne
    exact disjoint_left.1 (hDis hne) (Gap x).at0 hs
  have he₁:(Gap x).hi=hi:=by
    by_contra hne
    exact disjoint_left.1 (hDis hne) (Gap x).at1 ht'
  exact ⟨he₀,he₁,hPre,hPost⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
