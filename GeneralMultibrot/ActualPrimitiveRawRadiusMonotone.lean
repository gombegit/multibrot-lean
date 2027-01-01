/- Outer containment radius of a physical RawData certificate is
pair-local only. Enlarging it changes no physical path, trim map,
canonical class, endpoint labels, or metric. An arbitrary pair can use
max of their radii, without postulating a uniform compact range over
all measured leaves. -/
module
public import GeneralMultibrot.ActualPrimitiveCompactEndLabels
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
namespace GeneralMultibrot.ActualPrimitiveRawRadiusMonotone
set_option maxHeartbeats 2800000
variable {K X:Set ℂ}{κ:Type*}(O:ℂ≃ₜℂ){R R':ℝ}
variable (T:↥(Y O (K:=K))≃ₜX)(E:κ→ℂ≃ₜℂ)(B:κ→ℝ)
variable (M:↥(Kᶜ)≃ₜext E)(hX:X⊆Y O (K:=K))
variable {i j:κ}{v:J→X}(hR:R≤R')
def enlargeAttachment (A:Attachment O R E B M hX i j v):Attachment O R' E B M hX i j v where
  path:=A.path
  cont:=A.cont
  rangeSmall:=fun t=>(A.rangeSmall t).trans_le hR
  raw:=A.raw
  left:=A.left
  right:=A.right
  low:=A.low
  high:=A.high
variable {A₀ A₁:ℂ≃ₜℂ}{r₀ r₁:ℝ}
def enlargeRaw (Q:RawData O R T E B M hX i j A₀ A₁ r₀ r₁):RawData O R' T E B M hX i j A₀ A₁ r₀ r₁ where
  raw:=Q.raw
  path:=Q.path
  proper:=Q.proper
  exactPath:=Q.exactPath
  start:=Q.start
  finish:=Q.finish
  chosen:=enlargeAttachment O E B M hX hR Q.chosen
  canonical:=enlargeAttachment O E B M hX hR Q.canonical
  trimClass:=Q.trimClass
variable (Q:RawData O R T E B M hX i j A₀ A₁ r₀ r₁)
@[simp] theorem enlargeRaw_exact:
    (enlargeRaw O T E B M hX hR Q).raw=Q.raw∧(enlargeRaw O T E B M hX hR Q).path=Q.path∧
    (enlargeRaw O T E B M hX hR Q).chosen.path=Q.chosen.path∧
    (enlargeRaw O T E B M hX hR Q).canonical.path=Q.canonical.path:=⟨rfl,rfl,rfl,rfl⟩
section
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
theorem actual_pair_local_HomU_test(h:HomU (⋃u,disk E u) a b):PHom p.path q.path∨PHom p.path (q.path∘revJ):=by
  let s:=max R R'
  let p':=enlargeRaw O T E B M hX (le_max_left R R') p
  let q':=enlargeRaw O T E B M hX (le_max_right R R') q
  have hs:0<s:=hR0.trans_le (le_max_left _ _)
  have hs1:s<1:=max_lt hR1 hR1'
  have hKs:K⊆O ''ball (0:ℂ) s:=hCore.trans (image_mono (ball_subset_ball (le_max_left _ _)))
  exact actual_HomU_raw_test E B hB hD O s hs hs1 hKs T M hX A r hS hSh p' q' a b ha hb ha0 ha1 hb0 hb1 hPA hQB h
end
end GeneralMultibrot.ActualPrimitiveRawRadiusMonotone
#print axioms GeneralMultibrot.ActualPrimitiveRawRadiusMonotone.actual_pair_local_HomU_test
