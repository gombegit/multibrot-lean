/- Identical ordered fine proper classes determine the same older
compact class through the same actual newly filled center disks.
This is the same-walk coarsening adapter: both literal fine lists
arise by the checked physical cut, and the proof uses true
Conc.congr plus a physical same-disk connector homotopy. -/
module
public import GeneralMultibrot.ActualPrimitiveFilledConcJoin
public import GeneralMultibrot.ActualPrimitiveRawProperClassAdapter
public import GeneralMultibrot.ActualPrimitiveCompactKahnClass
@[expose] public section
noncomputable section
open Set Function Topology Metric unitInterval
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveFilledConcGeometry
open GeneralMultibrot.ActualPrimitiveConcJoinClass
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
namespace GeneralMultibrot.ActualPrimitiveCoarseSameClass
set_option maxHeartbeats 3500000
variable {ι:Type*}[Finite ι](E:ι→ℂ≃ₜℂ)(B:ι→ℝ)(Old:Set ι)
variable (hB:∀i,1<B i)(hD:Pairwise (Disjoint on broad E B))
theorem old_closed:IsClosed (oldCore E Old):=isClosed_iUnion_of_finite fun i=>
  ((isCompact_closedBall (0:ℂ) 1).image (E i.val).continuous).isClosed
theorem new_closed:IsClosed (newCore E Old):=isClosed_iUnion_of_finite fun i=>
  ((isCompact_closedBall (0:ℂ) 1).image (E i.val).continuous).isClosed
include hB hD in
theorem new_disjoint_old:Disjoint (newCore E Old) (oldCore E Old):=
  (newBroad_oldCore_disjoint E B Old hB hD).mono_left (newCore_sub_newBroad E B Old hB)
include hB hD in
theorem actual_new_disk_join:JoinFact (newCore E Old):=by
  let D(i:New Old):Set ℂ:=disk E i.val
  have hc:∀i,IsClosed (D i):=fun i=>((isCompact_closedBall (0:ℂ) 1).image (E i.val).continuous).isClosed
  have hd:Pairwise (Disjoint on D):=fun i j he=>
    (hD (fun hij=>he (Subtype.ext hij))).mono (disk_broad_sub E B hB _) (disk_broad_sub E B hB _)
  exact actual_closed_disk_join_homotopy D hc hd (fun i=>(E i.val).image (closedBall (0:ℂ) 1))
theorem forall₂_right_proper {F:Set ℂ}{L L':List C(I,ℂ)}(h:List.Forall₂ (Hom F) L L'):
    ∀a∈L',Proper F a:=by
  induction h with
  | nil=>intro a ha;simp at ha
  | cons h hs ih=>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact h.right
    · exact ih a ha
include hB hD in
theorem actual_coarse_same_class {L L':List C(I,ℂ)}{a a' b b':C(I,ℂ)}
    (hC:Conc (newCore E Old) L b)(hH:Hom (oldCore E Old) b a)
    (hC':Conc (newCore E Old) L' b')(hH':Hom (oldCore E Old) b' a')
    (hSame:List.Forall₂ (Hom (fineCore E)) L L'):
    Hom (oldCore E Old) a a':=by
  have hd:=new_disjoint_old E B Old hB hD
  have he:fineCore E=newCore E Old∪oldCore E Old:=(fineCore_split E Old).trans (union_comm _ _)
  obtain ⟨c,hc,hh⟩:=Conc.congr (new_closed E Old) (old_closed E Old) hd he hSame hC hH.left
  have hPr:∀x∈L',Proper (fineCore E) x:=forall₂_right_proper hSame
  have hcb:=actual_concat_same_list_hom hd (oldCore_sub E Old) (actual_new_disk_join E B Old hB hD) hc hC' hh.right hPr
  exact hH.symm.trans (hh.trans (hcb.trans hH'))
end GeneralMultibrot.ActualPrimitiveCoarseSameClass
#print axioms GeneralMultibrot.ActualPrimitiveCoarseSameClass.actual_coarse_same_class
