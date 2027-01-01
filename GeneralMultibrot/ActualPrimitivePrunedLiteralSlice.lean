/- Source-only: pruning uses the actual nontrivial coarse compact
class, then compares the ordered actual retained fine sublist by
indices, not by path/arc equality. Repeated homotopic pieces cannot
be discarded, merged, or reordered by this result. -/
module
public import GeneralMultibrot.ActualPrimitiveConcPruneTrivial
public import GeneralMultibrot.ActualPrimitiveFilledConcGeometry
public import GeneralMultibrot.ActualPrimitiveAllCrossingsFamily
@[expose] public section
noncomputable section
open Set Metric Topology Function unitInterval
open scoped Classical
open GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveFilledConcGeometry
open GeneralMultibrot.ActualPrimitiveConcPruneTrivial
namespace GeneralMultibrot.ActualPrimitivePrunedLiteralSlice
variable {ι η:Type}[Finite ι][Finite η]
variable (E:ι→ℂ≃ₜℂ)(F:η→ℂ≃ₜℂ)(B:η→ℝ)(Old:Set η)
variable (hOld:oldCore F Old=fineCore E)
variable (hB:∀i,1<B i)(hD:Pairwise (Disjoint on broad F B))
variable (L:List C(I,ℂ))(a c:C(I,ℂ))
variable (hConc:Conc (newCore F Old) L c)(hHom:Hom (fineCore E) c a)
variable (hA:¬Trivial (fineCore E) a)
variable (hPr:∀b∈L,Proper (fineCore F) b)
include hOld hB hD hConc hHom hA hPr in
theorem actual_pruned_center_slice:
    ∃w:C(I,ℂ),Conc (newCore F Old)
      (L.filter (fun b=>decide (¬Trivial (fineCore F) b))) w∧Hom (fineCore E) w a:=by
  have hSplit:fineCore F=fineCore E∪newCore F Old:=by
    rw [fineCore_split F Old,hOld]
  have hClosedE:IsClosed (fineCore E):=
    isClosed_iUnion_of_finite fun i=>((isCompact_closedBall (0:ℂ) 1).image (E i).continuous).isClosed
  have hClosedN:IsClosed (newCore F Old):=
    isClosed_iUnion_of_finite fun i=>((isCompact_closedBall (0:ℂ) 1).image (F i.val).continuous).isClosed
  have hSep:Disjoint (fineCore E) (newCore F Old):=by
    rw[←hOld]
    exact ((newBroad_oldCore_disjoint F B Old hB hD).mono_left
      (newCore_sub_newBroad F B Old hB)).symm
  have hC:¬Trivial (fineCore E) c:=fun hc=>hA (triv_congr hHom.symm hc)
  have hPr':∀b∈L,Proper (fineCore E∪newCore F Old) b:=by
    simpa only [←hSplit] using hPr
  obtain ⟨w,hw,hcw⟩:=actual_prune_trivial hClosedE hClosedN hSep hConc hHom.left hC hPr'
  rw[←hSplit] at hw
  exact ⟨w,hw,hcw.symm.trans hHom⟩
section indices
variable {n r k:ℕ}(s:Fin r↪o Fin n)(j:Fin k↪o Fin n)
variable (keep:Fin n→Prop)[DecidablePred keep]
variable (hKeep:∀i:Fin n,i∈range j↔keep i)
variable {A:Type}(a:Fin n→A)
include hKeep in
theorem actual_slice_filter_order:
    (((List.finRange k).map j).filter (fun i=>decide (i∈range s))).map a=
      (((List.finRange r).map s).filter (fun i=>decide (keep i))).map a:=by
  classical
  congr 1
  apply List.Pairwise.eq_of_mem_iff (r:=(·<·))
  · apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange _).imp (fun h=>j.strictMono h)
  · apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange _).imp (fun h=>s.strictMono h)
  · intro i
    simp only [List.mem_filter,List.mem_map,List.mem_finRange,true_and,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
      exact ⟨⟨v,hv⟩,(hKeep i).1 ⟨u,hu⟩⟩
    · rintro ⟨⟨v,hv⟩,h⟩
      exact ⟨(hKeep i).2 h,⟨v,hv⟩⟩
end indices
end GeneralMultibrot.ActualPrimitivePrunedLiteralSlice
