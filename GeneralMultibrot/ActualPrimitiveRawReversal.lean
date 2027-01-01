/- Literal orientation reversal of the same physical raw gap and both
of its attachments. This is necessary for the unoriented HomU metric
class tests: the reverse representative uses the same physical source
path, not an artificial second class. -/
module
public import GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
public import GeneralMultibrot.ActualPrimitiveCompactKahnClass
@[expose] public section
noncomputable section
open Set Function Topology Metric unitInterval
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery (Y)
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
namespace GeneralMultibrot.ActualPrimitiveRawReversal
set_option maxHeartbeats 4200000
@[simp] theorem revJ_revJ(t:J):revJ (revJ t)=t:=Subtype.ext (by change 1-(1-(t:ℝ))=t;ring)
def revHomeo : J≃ₜJ where
  toFun:=revJ
  invFun:=revJ
  left_inv:=revJ_revJ
  right_inv:=revJ_revJ
  continuous_toFun:=revJ_cont
  continuous_invFun:=revJ_cont
theorem phom_rev {Z:Type}[TopologicalSpace Z]{u v:J→Z}(h:PHom u v):PHom (u∘revJ) (v∘revJ):=by
  obtain ⟨H,hH,h0,h1⟩:=h
  let R:I₀×J≃ₜI₀×J:=(Homeomorph.refl I₀).prodCongr revHomeo
  exact ⟨H∘R,hH.comp R.isProperMap,fun t=>h0 (revJ t),fun t=>h1 (revJ t)⟩
theorem middleAt_rev(t:J):revJ (middleAt (clos t))=middleAt (clos (revJ t)):=
  Subtype.ext (by change 1-(1+(t:ℝ))/3=(1+(1-(t:ℝ)))/3;ring)
theorem clos_rev(t:J):clos (revJ t)=unitInterval.symm (clos t):=Subtype.ext rfl
variable {K X:Set ℂ}{ι:Type*}
variable (O:ℂ≃ₜℂ)(R:ℝ)(T:↥(Y O (K:=K))≃ₜX)(E:ι→ℂ≃ₜℂ)(B:ι→ℝ)
variable (M:↥(Kᶜ)≃ₜext E)(hX:X⊆Y O (K:=K))(i j:ι)
variable {v:J→X}(P:Attachment O R E B M hX i j v)
def reverseAttachment:Attachment O R E B M hX j i (v∘revJ) where
  path:=P.path∘revJ
  cont:=P.cont.comp revJ_cont
  rangeSmall:=fun t=>P.rangeSmall (revJ t)
  raw:=by intro t;change markPath O E M P.path (revJ (middleAt (clos t)))=markRaw O E M hX (v (revJ t));rw [middleAt_rev];exact P.raw (revJ t)
  left:=fun t ht=>P.right (revJ t) (by change 2/3≤1-(t:ℝ);linarith)
  right:=fun t ht=>P.left (revJ t) (by change 1-(t:ℝ)≤1/3;linarith)
  low:=by
    intro ε hε
    obtain ⟨δ,hδ,hP⟩:=P.high ε hε
    exact ⟨δ,hδ,fun t ht=>hP t ht⟩
  high:=by
    intro ε hε
    obtain ⟨δ,hδ,hP⟩:=P.low ε hε
    refine ⟨δ,hδ,fun t ht=>?_⟩
    change ‖(E i).symm (markPath O E M P.path (revJ (revJ t)):ℂ)‖<1+ε
    rw [revJ_revJ];exact hP t ht
variable (A₀ A₁:ℂ≃ₜℂ)(r₀ r₁:ℝ)
variable (D:RawData O R T E B M hX i j A₀ A₁ r₀ r₁)
def reverseRawData:RawData O R T E B M hX j i A₁ A₀ r₁ r₀ where
  raw:=revp D.raw
  path:=D.path∘revJ
  proper:=D.proper.comp (revHomeo.isProperMap)
  exactPath:=by intro t;change (D.path (revJ t):ℂ)=D.raw (unitInterval.symm (clos t));rw [←clos_rev];exact D.exactPath (revJ t)
  start:=by simpa [revp] using D.finish
  finish:=by simpa [revp] using D.start
  chosen:=reverseAttachment O R E B M hX i j D.chosen
  canonical:=reverseAttachment O R E B M hX i j D.canonical
  trimClass:=phom_rev D.trimClass

theorem actual_reverse_gap (a:C(I₀,ℂ))(ha:Proper (⋃u,disk E u) a):Proper (⋃u,disk E u) (revp a):=by
  refine ⟨by simpa [revp] using ha.2.1,by simpa [revp] using ha.1,?_⟩
  intro t h0 h1
  change a (unitInterval.symm t)∉⋃u,disk E u
  apply ha.2.2
  · intro he;exact h1 (by simpa using congrArg unitInterval.symm he)
  · intro he;exact h0 (by simpa using congrArg unitInterval.symm he)
theorem actual_gap_rev (a:C(I₀,ℂ))(ha:Proper (⋃u,disk E u) a):
    actualGap E (revp a) (actual_reverse_gap E a ha)=actualGap E a ha∘revJ:=by
  funext t;apply Subtype.ext;change a (unitInterval.symm (clos t))=a (clos (revJ t));rw [clos_rev]
end GeneralMultibrot.ActualPrimitiveRawReversal
#print axioms GeneralMultibrot.ActualPrimitiveRawReversal.reverseRawData
#print axioms GeneralMultibrot.ActualPrimitiveRawReversal.actual_gap_rev
