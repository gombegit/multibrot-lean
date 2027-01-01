/- The actual new broad collar disks are genuine closed Jordan disks;
   every connector homotopy takes place in its literal broad disk. -/
module
public import GeneralMultibrot.ActualPrimitiveFilledConcGeometry
public import GeneralMultibrot.ActualPrimitiveRawConcDeform
public import GeneralMultibrot.ActualPrimitiveOuterStubGlue
@[expose] public section
noncomputable section
open Set Topology Function Metric AffineMap unitInterval
open GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveConcJoinClass
open GeneralMultibrot.ActualPrimitiveBroadConcReplacement
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveFilledConcGeometry
namespace GeneralMultibrot.ActualPrimitiveFilledConcJoin
set_option maxHeartbeats 4500000
variable {ι:Type*}[Finite ι](E:ι→ℂ≃ₜℂ)(B:ι→ℝ)(Old:Set ι)
variable (hB:∀i,1<B i)(hD:Pairwise (Disjoint on broad E B))
include hD in
theorem actual_broad_join:JoinFact (newBroad E B Old):=by
  intro e e' he he' h0 h1
  obtain ⟨i,hi⟩:=mem_iUnion.1 (he 0)
  let Bb(j:New Old):Set ℂ:=broad E B j.val
  have hBc:∀j,IsClosed (Bb j):=fun j=>broad_closed E B j.val
  have hBd:Pairwise (Disjoint on Bb):=fun _ _ h=>hD (fun e=>h (Subtype.ext e))
  have hI:=actual_connected_join_in_disk Bb hBc hBd e he i hi
  have hI':∀t,e' t∈Bb i:=actual_connected_join_in_disk Bb hBc hBd e' he' i (h0 ▸ hi)
  let l(t:I):ℂ:=(E i.val).symm (e t)
  let r(t:I):ℂ:=(E i.val).symm (e' t)
  have hl(t:I):l t∈closedBall (0:ℂ) (B i.val):=by
    obtain ⟨x,hx,hxe⟩:=hI t
    dsimp [l];rw [←hxe,Homeomorph.symm_apply_apply];exact hx
  have hr(t:I):r t∈closedBall (0:ℂ) (B i.val):=by
    obtain ⟨x,hx,hxe⟩:=hI' t
    dsimp [r];rw [←hxe,Homeomorph.symm_apply_apply];exact hx
  let A(z:I×I):ℂ:=lineMap (l z.2) (r z.2) (z.1:ℝ)
  have hAc:Continuous A:=by unfold A l r;fun_prop
  let H:C(I×I,ℂ):=⟨fun z=>E i.val (A z),(E i.val).continuous.comp hAc⟩
  have hlr0:l 0=r 0:=congrArg (E i.val).symm h0
  have hlr1:l 1=r 1:=congrArg (E i.val).symm h1
  refine ⟨H,?_,?_,?_,?_,?_⟩
  · intro t;change E i.val (A (0,t))=e t;simp [A,l]
  · intro t;change E i.val (A (1,t))=e' t;simp [A,r]
  · intro s;change E i.val (A (s,0))=e 0;rw [show A (s,0)=l 0 by simp [A,hlr0]];simp [l]
  · intro s;change E i.val (A (s,1))=e 1;rw [show A (s,1)=l 1 by simp [A,hlr1]];simp [l]
  · intro z
    exact mem_iUnion.2 ⟨i,A z,(convex_closedBall (0:ℂ) (B i.val)).segment_subset
      (hl z.2) (hr z.2) (lineMap_mem_segment ℝ _ _ z.1.property),rfl⟩

theorem disk_pathConnected(i:ι):PathConnectedSpace (disk E i):=by
  apply isPathConnected_iff_pathConnectedSpace.mp
  exact ((convex_closedBall (0:ℂ) 1).isPathConnected (nonempty_closedBall.mpr zero_le_one)).image (E i).continuous

theorem conc_mono {J J':Set ℂ}{L:List C(I,ℂ)}{w:C(I,ℂ)}(h:Conc J L w)(hSub:J⊆J'):Conc J' L w:=by
  induction h with
  | single a=>exact Conc.single _
  | cons a e b L h1 h2 he hb ih=>exact Conc.cons _ _ _ _ h1 h2 (fun t=>hSub (he t)) ih

include hB hD in
theorem actual_broad_to_new_core {L:List C(I,ℂ)}{c:C(I,ℂ)}
    (hC:Conc (newBroad E B Old) L c)(hPr:Proper (oldCore E Old) c)
    (hP:∀a∈L,Proper (fineCore E) a):
    ∃w:C(I,ℂ),Conc (newCore E Old) L w∧Hom (oldCore E Old) c w:=by
  let Bb(i:New Old):Set ℂ:=broad E B i.val
  let Dd(i:New Old):Set ℂ:=disk E i.val
  have hBc:∀i,IsClosed (Bb i):=fun i=>broad_closed E B i.val
  have hBd:Pairwise (Disjoint on Bb):=fun _ _ h=>hD (fun e=>h (Subtype.ext e))
  have hDB:∀i,Dd i⊆Bb i:=fun i=>disk_broad_sub E B hB i.val
  have hPC:∀i,PathConnectedSpace (Dd i):=fun i=>disk_pathConnected E i.val
  have hDis:=newBroad_oldCore_disjoint E B Old hB hD
  have hEnds:∀a∈L,a 0∈oldCore E Old∪⋃i,Dd i∧a 1∈oldCore E Old∪⋃i,Dd i:=by
    intro a ha
    have h:=hP a ha
    change a 0∈oldCore E Old∪newCore E Old∧a 1∈oldCore E Old∪newCore E Old
    rw [←fineCore_split E Old]
    exact ⟨h.1,h.2.1⟩
  obtain ⟨w,hw,_,_⟩:=actual_broad_to_disk_conc Bb Dd hBc hBd hDB hPC hDis hC hEnds
  have hwB:Conc (newBroad E B Old) L w:=conc_mono hw (newCore_sub_newBroad E B Old hB)
  exact ⟨w,hw,actual_concat_same_list_hom hDis (oldCore_sub E Old) (actual_broad_join E B Old hD) hC hwB hPr hP⟩
end GeneralMultibrot.ActualPrimitiveFilledConcJoin
#print axioms GeneralMultibrot.ActualPrimitiveFilledConcJoin.actual_broad_to_new_core
