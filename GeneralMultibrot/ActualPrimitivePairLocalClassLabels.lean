/- Outer containment radius of a physical RawData certificate is
pair-local only. Enlarging it changes no physical path, trim map,
canonical class, endpoint labels, or metric. An arbitrary pair can use
max of their radii, without postulating a uniform compact range over
all measured leaves. -/
module
public import GeneralMultibrot.ActualPrimitiveRawRadiusMonotone
@[expose] public section
noncomputable section
open Set Topology Metric Function
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery (Y)
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitiveCompactEndLabels
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveRawRadiusMonotone
open GeneralMultibrot.ActualPrimitiveRawReversal
open GeneralMultibrot.ActualPrimitivePhysicalRawData
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
namespace GeneralMultibrot.ActualPrimitivePairLocalClassLabels
set_option maxHeartbeats 3500000
variable {K X:Set ℂ}{κ:Type*}(O:ℂ≃ₜℂ){R R':ℝ}
variable (T:↥(Y O (K:=K))≃ₜX)(E:κ→ℂ≃ₜℂ)(B:κ→ℝ)
variable (M:↥(Kᶜ)≃ₜext E)(hX:X⊆Y O (K:=K))
variable {i j:κ}
variable [Finite κ]
variable (hR0:0<R)(hR1:R<1)(hR1':R'<1)(hCore:K⊆O ''ball (0:ℂ) R)
variable (hB:∀j,1<B j)(hD:Pairwise (Disjoint on broad E B))
variable (A:κ→ℂ≃ₜℂ)(r:κ→ℝ)
variable (hS:∀i,A i ''sphere 0 (r i)⊆X)
variable (hSh:∀i,∀z:X,‖(A i).symm (z:ℂ)‖<r i→(markRaw O E M hX z:ℂ)∈broad E B i)
variable {i' j':κ}
variable (p:RawData O R T E B M hX i j (A i) (A j) (r i) (r j))
variable (q:RawData O R' T E B M hX i' j' (A i') (A j') (r i') (r j'))
variable (a b:C(I₀,ℂ))(ha:Proper (⋃u,disk E u) a)(hb:Proper (⋃u,disk E u) b)
variable (ha0:a 0∈disk E i)(ha1:a 1∈disk E j)(hb0:b 0∈disk E i')(hb1:b 1∈disk E j')
variable (hPA:PHom (markPath O E M p.chosen.path) (actualGap E a ha))
variable (hQB:PHom (markPath O E M q.chosen.path) (actualGap E b hb))
include hR0 hR1 hR1' hCore hB hD hS hSh ha0 ha1 hb0 hb1 hPA hQB in
theorem actual_pair_local_HomU_labelled_test(h:HomU (⋃u,disk E u) a b):
    (i=i'∧j=j'∧PHom p.path q.path)∨(i=j'∧j=i'∧PHom p.path (q.path∘revJ)):=by
  let s:=max R R'
  let p':=enlargeRaw O T E B M hX (le_max_left R R') p
  let q':=enlargeRaw O T E B M hX (le_max_right R R') q
  have hs:0<s:=hR0.trans_le (le_max_left _ _)
  have hs1:s<1:=max_lt hR1 hR1'
  have hKs:K⊆O ''ball (0:ℂ) s:=hCore.trans (image_mono (ball_subset_ball (le_max_left _ _)))
  rcases h with h|h
  · have hi:=actual_hom_endpoint_label E B hB hD a b h 0 (Or.inl rfl) ha0 hb0
    have hj:=actual_hom_endpoint_label E B hB hD a b h 1 (Or.inr rfl) ha1 hb1
    subst i';subst j'
    exact Or.inl ⟨rfl,rfl,(actual_raw_compact_class_iff O s hs hs1 hKs T E B M hX hB hD i j (A i) (A j) (r i) (r j)
      (hS i) (hS j) (hSh i) (hSh j) p' q' a b ha hb ha0 ha1 hPA hQB).2 h⟩
  · have hbr:=actual_reverse_gap E b hb
    have hb0':revp b 0∈disk E j':=by simpa [revp] using hb1
    have hb1':revp b 1∈disk E i':=by simpa [revp] using hb0
    have hi:=actual_hom_endpoint_label E B hB hD a (revp b) h 0 (Or.inl rfl) ha0 hb0'
    have hj:=actual_hom_endpoint_label E B hB hD a (revp b) h 1 (Or.inr rfl) ha1 hb1'
    subst j';subst i'
    let q'':=reverseRawData O s T E B M hX j i (A j) (A i) (r j) (r i) q'
    have hQ':PHom (markPath O E M q''.chosen.path) (actualGap E (revp b) hbr):=by
      rw [actual_gap_rev];exact phom_rev hQB
    exact Or.inr ⟨rfl,rfl,(actual_raw_compact_class_iff O s hs hs1 hKs T E B M hX hB hD i j (A i) (A j) (r i) (r j)
      (hS i) (hS j) (hSh i) (hSh j) p' q'' a (revp b) ha hbr ha0 ha1 hPA hQ').2 h⟩
end GeneralMultibrot.ActualPrimitivePairLocalClassLabels
#print axioms GeneralMultibrot.ActualPrimitivePairLocalClassLabels.actual_pair_local_HomU_labelled_test
