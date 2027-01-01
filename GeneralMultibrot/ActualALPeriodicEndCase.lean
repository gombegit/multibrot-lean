/- Private general-degree AL6.3. Actual periodic source endpoint
alternative: whole inverse regular island is the original
periodic flower, or it is the genuine critical flower plus
its d−1 actual attached marked fans. In either case any new
same marked fine-side completed representative remains periodic. -/
module
public import GeneralMultibrot.ActualALPeriodicFineCompletedSide

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.ActualALRelativeFanPresetMark GeneralMultibrot.ActualALPeriodicFineCompletedSide
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
noncomputable section
namespace GeneralMultibrot.ActualALPeriodicEndCase
set_option maxHeartbeats 1100000

/-- The only physical possibilities for a periodic-ended fine
island, retaining the actual pre-existing ordinary coordinate. -/
def ActualPeriodicEndCase {d:ℕ}(hd:2≤d)(c:ℂ)(K A M W:Set ℂ)(η:ℝ→ℂ)
    {ψ ξ P:ℂ→ℂ}{h:ℝ}(R:ReflectedOrdinaryEnd ξ P h)(p:ℂ):Prop:=
  A=K∨∃F:Fin (d-1)→Set ℂ,∃tip:Fin (d-1)→ℂ,
    Nonempty (RelativeFanMarkedConfiguration hd c K A M W F tip η (ψ:=ψ) R)∧
    ∀i,p≠tip i

theorem actual_periodic_replacement_endpoint {d:ℕ}{hd:2≤d}{c:ℂ}{K A M W:Set ℂ}{η:ℝ→ℂ}
    {ψ ξ P:ℂ→ℂ}{h e f:ℝ}{R:ReflectedOrdinaryEnd ξ P h}
    (E:ExteriorPair A ψ ξ){Y:Set ℂ}(B:AF Y (𝓝ˢ A) P h)(hYA:Y⊆Aᶜ)
    {J L J' L':Set ℝ}(α:ProperIdealPath h 0 e J L)(β:ProperIdealPath h 0 f J' L')
    {p q p' q':ℂ}(old:Path p q)(new:Path p' q')
    (hOld:∀v∈Ioo (0:I) 1,old v=P (α.path v))(hNew:∀v∈Ioo (0:I) 1,new v=P (β.path v))
    (hp:p∈K)(hp':p'∈A)(hCase:ActualPeriodicEndCase hd c K A M W η (ψ:=ψ) R p)
    {l u:ℝ}(hFree:Disjoint (actualRealRayMarks hd c M R) (Ioo l u))
    (hx:(α.path 0).re∈Ioo l u)(hy:(β.path 0).re∈Ioo l u):p'∈K:=by
  rcases hCase with he|⟨F,tip,⟨G⟩,hNe⟩
  · exact he ▸ hp'
  · exact actual_periodic_completed_same_fine_side G E B hYA α β old new hOld hNew hp hp' hNe hFree hx hy

end GeneralMultibrot.ActualALPeriodicEndCase
