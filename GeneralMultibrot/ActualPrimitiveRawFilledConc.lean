/- The same finite ordered raw block, expanded into the same fine compact
representatives and with exactly the retained old holes, yields a genuine
old proper class represented by a Conc through the actual newly filled
fine disks, not merely through large collar neighborhoods. -/
module
public import GeneralMultibrot.ActualPrimitiveFilledConcJoin
@[expose] public section
noncomputable section
open Set Function Metric unitInterval
open GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
open GeneralMultibrot.ActualPrimitiveRawConcDeform
open GeneralMultibrot.ActualPrimitiveFilledConcGeometry
open GeneralMultibrot.ActualPrimitiveFilledConcJoin
namespace GeneralMultibrot.ActualPrimitiveRawFilledConc
set_option maxHeartbeats 4200000
variable {ι:Type*}[Finite ι](E:ι→ℂ≃ₜℂ)(B:ι→ℝ)(Old:Set ι)
variable (hB:∀i,1<B i)(hD:Pairwise (Disjoint on GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery.broad E B))
include hB hD in
theorem actual_raw_filled_conc (L:List (Piece (S:=ℂ)))(b:C(I,ℂ))
    (hConc:Conc (newBroad E B Old) (L.map Piece.raw) b)
    (hProper:∀p∈L,Proper (fineCore E) p.a)
    (hEnds:∀p∈L,(∀t∈Icc (0:I) p.l,p.a t∈allBroad E B)∧(∀t∈Icc p.r (1:I),p.a t∈allBroad E B))
    {first last:Piece (S:=ℂ)}(he₀:L.head?=some first)(he₁:L.getLast?=some last)
    (hF₀:first.a 0∈oldCore E Old)(hF₁:last.a 1∈oldCore E Old)
    (hJoin₀:restrictPath first.a 0 first.l 1=b 0)
    (hJoin₁:b 1=restrictPath last.a last.r 1 0):
    ∃w:C(I,ℂ),Conc (newCore E Old) (L.map Piece.a) w∧
      Hom (oldCore E Old) (glue (restrictPath first.a 0 first.l) b (restrictPath last.a last.r 1) hJoin₀ hJoin₁) w:=by
  have hDiff:IsClosed (allBroad E B\newBroad E B Old):=by
    rw [actual_broad_difference E B Old hD]
    exact oldBroad_closed E B Old
  obtain ⟨c,hC,hHom⟩:=actual_raw_conc_deform (oldCore_sub E Old) (newBroad_closed E B Old) hDiff
    (newBroad_oldCore_disjoint E B Old hB hD) L b hConc hProper hEnds he₀ he₁ hF₀ hF₁ hJoin₀ hJoin₁
  have hPs:∀a∈L.map Piece.a,Proper (fineCore E) a:=by
    intro a ha;obtain ⟨q,hq,rfl⟩:=List.mem_map.mp ha;exact hProper q hq
  obtain ⟨w,hw,hcw⟩:=actual_broad_to_new_core E B Old hB hD hC hHom.right hPs
  exact ⟨w,hw,hHom.trans hcw⟩
end GeneralMultibrot.ActualPrimitiveRawFilledConc
#print axioms GeneralMultibrot.ActualPrimitiveRawFilledConc.actual_raw_filled_conc
