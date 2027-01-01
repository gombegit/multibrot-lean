/- Exact two-way physical raw / marked attached class correspondence.
Each canonical attachment is produced by the true radial trim
construction, with the same literal raw middle and original low
ends. Comparing it with the chosen attached representative is
derived from a reflexive raw PHom and actual physical shell control,
not postulated. This is the topology needed by both measured
same-class and reverse metric-test directions. -/
module
public import GeneralMultibrot.ActualPrimitiveRawProperClassAdapter
public import GeneralMultibrot.ActualPrimitiveTrimClassReflection
public import GeneralMultibrot.ActualPrimitiveCanonicalAttachmentEnds
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveRawProperClassAdapter
open GeneralMultibrot.ActualPrimitiveTrimClassReflection
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
namespace GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
set_option maxHeartbeats 5000000
variable {K X:Set ℂ}{ι:Type*}
variable (O:ℂ≃ₜℂ)(R:ℝ)(hR:0<R)(hR₁:R<1)
variable (hCore:K⊆O ''ball (0:ℂ) R)
variable (T:↥(Y O (K:=K))≃ₜX)(E:ι→ℂ≃ₜℂ)(B:ι→ℝ)
variable (M:↥(Kᶜ)≃ₜext E)(hX:X⊆Y O (K:=K))
variable (hB:∀k,1<B k)(hD:Pairwise (Disjoint on broad E B))(i j:ι)
def includeRaw(x:X):↥(Y O (K:=K)):=⟨x,hX x.property⟩
def markRaw(x:X):ext E:=M (fullIncl O (includeRaw O hX x))
theorem markRaw_cont:Continuous (markRaw O E M hX):=M.continuous.comp
  ((continuous_subtype_val.subtype_mk _).comp (continuous_subtype_val.subtype_mk _))
def markPath(p:J→Y O (K:=K)):J→ext E:=M∘fullIncl O∘p
structure Attachment(v:J→X) where
  path:J→Y O (K:=K)
  cont:Continuous path
  rangeSmall:∀t:J,‖O.symm (path t:ℂ)‖<R
  raw:∀t:J,markPath O E M path (middleAt (clos t))=markRaw O E M hX (v t)
  left:∀t:J,(t:ℝ)≤1/3→(markPath O E M path t:ℂ)∈broad E B i
  right:∀t:J,2/3≤(t:ℝ)→(markPath O E M path t:ℂ)∈broad E B j
  low:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E (markPath O E M path) i t‖<1+ε
  high:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E (markPath O E M path) j t‖<1+ε
variable (A₀ A₁:ℂ≃ₜℂ)(r₀ r₁:ℝ)
variable (hS₀:A₀ ''sphere 0 r₀⊆X)(hS₁:A₁ ''sphere 0 r₁⊆X)
variable (hSh₀:∀z:X,‖A₀.symm (z:ℂ)‖<r₀→(markRaw O E M hX z:ℂ)∈broad E B i)
variable (hSh₁:∀z:X,‖A₁.symm (z:ℂ)‖<r₁→(markRaw O E M hX z:ℂ)∈broad E B j)
structure RawData where
  raw:C(I₀,ℂ)
  path:J→X
  proper:IsProperMap path
  exactPath:∀t:J,(path t:ℂ)=raw (clos t)
  start:‖A₀.symm (raw 0)‖<r₀
  finish:‖A₁.symm (raw 1)‖<r₁
  chosen:Attachment O R E B M hX i j path
  canonical:Attachment O R E B M hX i j path
  trimClass:PHom (T∘canonical.path) path
theorem marked_cont {v:J→X}(D:Attachment O R E B M hX i j v):Continuous (markPath O E M D.path):=
 M.continuous.comp ((continuous_subtype_val.subtype_mk _).comp D.cont)
include hB hD hS₀ hS₁ hSh₀ hSh₁ in
theorem actual_attachment_pair {v w:J→X}
    (γ:C(I₀,ℂ))(hγ:∀t:J,(v t:ℂ)=γ (clos t))(hγ₀:‖A₀.symm (γ 0)‖<r₀)(hγ₁:‖A₁.symm (γ 1)‖<r₁)
    (p:Attachment O R E B M hX i j v)(q:Attachment O R E B M hX i j w)
    (h:PHom v w):PHom (markPath O E M p.path) (markPath O E M q.path):=
  actual_raw_proper_class_adapter E B hB hD i j (markRaw O E M hX) (markRaw_cont O E M hX)
    A₀ A₁ r₀ r₁ hS₀ hS₁ hSh₀ hSh₁ γ hγ₀ hγ₁ v w hγ h
    (markPath O E M p.path) (markPath O E M q.path) (marked_cont O R E B M hX i j p) (marked_cont O R E B M hX i j q)
    p.raw q.raw p.left p.right q.left q.right p.low p.high q.low q.high
include hR hR₁ hCore hB hD hS₀ hS₁ hSh₀ hSh₁ in
theorem actual_raw_marked_class_iff
    (p q:RawData O R T E B M hX i j A₀ A₁ r₀ r₁):
    PHom p.path q.path↔PHom (markPath O E M p.chosen.path) (markPath O E M q.chosen.path):=by
  constructor
  · intro h
    exact actual_attachment_pair O R E B M hX hB hD i j A₀ A₁ r₀ r₁ hS₀ hS₁ hSh₀ hSh₁ p.raw p.exactPath p.start p.finish p.chosen q.chosen h
  · intro h
    have hP:=actual_attachment_pair O R E B M hX hB hD i j A₀ A₁ r₀ r₁ hS₀ hS₁ hSh₀ hSh₁ p.raw p.exactPath p.start p.finish
      p.chosen p.canonical (phom_refl p.proper)
    have hQ:=actual_attachment_pair O R E B M hX hB hD i j A₀ A₁ r₀ r₁ hS₀ hS₁ hSh₀ hSh₁ q.raw q.exactPath q.start q.finish
      q.chosen q.canonical (phom_refl q.proper)
    exact actual_marked_to_raw_reflection O R hR hR₁ hCore T p.chosen.path q.chosen.path p.chosen.rangeSmall q.chosen.rangeSmall M
      p.canonical.path q.canonical.path p.canonical.rangeSmall q.canonical.rangeSmall p.path q.path h hP hQ p.trimClass q.trimClass
end GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
#print axioms GeneralMultibrot.ActualPrimitiveRawMarkedClassIff.actual_raw_marked_class_iff
