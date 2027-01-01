/- Exact projected whole-Arc width support alternative, on the
actual complete oriented canonical base diagram. A projected small
canonical rectangle is the explicit zero-support alternative; a
large one has the actual selected marked proper class, not just a
scalar width. This feeds the retained RawMeasuredSegments.project. -/
module
public import GeneralMultibrot.ActualPrimitiveCanonicalHomotopyIff
public import GeneralMultibrot.ActualPrimitiveProjectedStripArc
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualPrimitiveCanonicalHomotopyIff
open GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitiveProjectedSupportClass
set_option maxHeartbeats 2200000
variable {ι η α:Type}{Z:Set ℂ}{M:Option η→Filter ℂ}{P:Option η→ℂ→ℂ}{h:Option η→ℝ}
variable (H:Sys Z M P h)(ref:α→Arc P h)(X:α→ℝ)
variable (refPath:∀u:α,MarkedPath (Y:=Z) (ref u))
variable (hComplete:∀c:Arc P h,c.e≠none→c.f≠none→2<c.wid→∃u,c.Eqv (ref u)∧X u=c.wid-2)
variable (hComp:∀C:Set Z,IsCompact C→∀e,(Subtype.val ''C)ᶜ∈M e)
variable (b:Arc P h)(B:MarkedPath (Y:=Z) b)(he:b.e≠none)(hf:b.f≠none)
variable {κ w:ℝ}(hκ:0≤κ)(hW:0<max 0 (w-2))(hBound:w≤κ*b.wid)
include H hComplete hComp he hf hκ hW hBound in
theorem actual_projected_support_class:
    (∃u:α,PHom B.path (refPath u).path∧max 0 (w-2)+2≤κ*(X u+2))∨
      max 0 (w-2)+2≤κ*2:=by
  have hW':0<w-2:=by
    by_contra! hn
    rw [max_eq_left hn] at hW
    exact lt_irrefl _ hW
  have heq:max 0 (w-2)+2=w:=by rw [max_eq_right hW'.le];ring
  rw [heq]
  by_cases hSmall:b.wid≤2
  · exact Or.inr (hBound.trans (mul_le_mul_of_nonneg_left hSmall hκ))
  · obtain ⟨u,hu,hXu⟩:=hComplete b he hf (not_le.1 hSmall)
    refine Or.inl ⟨u,actual_eval_eqv_phom H B (refPath u) hComp hu,?_⟩
    rw [hXu,sub_add_cancel];exact hBound
end GeneralMultibrot.ActualPrimitiveProjectedSupportClass
#print axioms GeneralMultibrot.ActualPrimitiveProjectedSupportClass.actual_projected_support_class
