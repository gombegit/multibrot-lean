/- Equality of the actual directed genuine source segment quotient
preserves both raw end indices and yields the actual same compact
center proper class. Pair-local compactness radii are enlarged only
for the proof, never changing the literal marked paths or metric. -/
module
public import GeneralMultibrot.ActualPrimitivePairLocalClassLabels
public import GeneralMultibrot.ActualPrimitiveSegmentClassCoreRecovery
@[expose] public section
noncomputable section
open Set Function Topology Metric Filter
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery (Y)
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveRawRadiusMonotone
open GeneralMultibrot.ActualPrimitivePhysicalRawData
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses
namespace GeneralMultibrot.ActualPrimitiveSameRawCompact
set_option maxHeartbeats 3500000
variable {K X:Set ℂ}{η:Type*}[Finite η](O:ℂ≃ₜℂ){R R':ℝ}
variable (T:↥(Y O (K:=K))≃ₜX)(E:η→ℂ≃ₜℂ)(B:η→ℝ)(M:↥(Kᶜ)≃ₜext E)(hX:X⊆Y O (K:=K))
variable (hR:0<R)(hR1:R<1)(hR2:R'<1)(hCore:K⊆O ''ball 0 R)
variable (hB:∀i,1<B i)(hD:Pairwise (Disjoint on broad E B))
variable (A:η→ℂ≃ₜℂ)(r:η→ℝ)(hS:∀i,A i ''sphere 0 (r i)⊆X)
variable (hSh:∀i,∀z:X,‖(A i).symm (z:ℂ)‖<r i→(markRaw O E M hX z:ℂ)∈broad E B i)
variable {i j:η}(p:RawData O R T E B M hX i j (A i) (A j) (r i) (r j))
variable (q:RawData O R' T E B M hX i j (A i) (A j) (r i) (r j))
variable (a b:C(I₀,ℂ))(ha:Proper (⋃u,disk E u) a)(hb:Proper (⋃u,disk E u) b)
variable (ha0:a 0∈disk E i)(ha1:a 1∈disk E j)
variable (hPA:PHom (markPath O E M p.chosen.path) (actualGap E a ha))
variable (hQB:PHom (markPath O E M q.chosen.path) (actualGap E b hb))
include hR hR1 hR2 hCore hB hD hS hSh ha0 ha1 hPA hQB in
theorem actual_same_raw_center_class(h:PHom p.path q.path):Hom (⋃u,disk E u) a b:=by
  let s:=max R R'
  let p':=enlargeRaw O T E B M hX (le_max_left R R') p
  let q':=enlargeRaw O T E B M hX (le_max_right R R') q
  have hs:0<s:=hR.trans_le (le_max_left _ _)
  have hs1:s<1:=max_lt hR1 hR2
  have hKs:K⊆O ''ball (0:ℂ) s:=hCore.trans (image_mono (ball_subset_ball (le_max_left _ _)))
  exact (actual_raw_compact_class_iff O s hs hs1 hKs T E B M hX hB hD i j (A i) (A j) (r i) (r j)
    (hS i) (hS j) (hSh i) (hSh j) p' q' a b ha hb ha0 ha1 hPA hQB).1 h

variable {D:Type}{N:Option D→Filter ℂ}{Ps:Option D→ℂ→ℂ}{hs:Option D→ℝ}
variable (Hs:Sys X N Ps hs)(Ls:LowSystem Hs)(s s':GenuineSegment Hs Ls)
variable (hp:s.path=p.path)(hq:s'.path=q.path)
include hR hR1 hR2 hCore hB hD hS hSh ha0 ha1 hPA hQB hp hq in
theorem actual_same_seg_center_class(h:mk Hs Ls s=mk Hs Ls s'):Hom (⋃u,disk E u) a b:=by
  have hP:PHom s.path s'.path:=Quotient.exact h
  rw [hp,hq] at hP
  exact actual_same_raw_center_class O T E B M hX hR hR1 hR2 hCore hB hD A r hS hSh p q a b ha hb ha0 ha1 hPA hQB hP
end GeneralMultibrot.ActualPrimitiveSameRawCompact
#print axioms GeneralMultibrot.ActualPrimitiveSameRawCompact.actual_same_seg_center_class
