/- Actual local AL6.3 gap selection from the genuine finite
invariant registry. If the original gap is side-trivial/hop
itself, no inverse essential choice is made. Otherwise the
literal target image belongs to the surviving set, whose chosen
avoiding representative is lifted with its actual near/far
source marked pair. This is the common gap interface for ALL
first/internal/last/no-contact replacements. -/
module
public import GeneralMultibrot.ActualALSelectedEssentialGap

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualPaddedSideMarks
open GeneralMultibrot.ActualALSelectedEssentialGap
noncomputable section
namespace GeneralMultibrot.ActualALGapRegistrySelection
set_option maxHeartbeats 2100000

/-- All actual complete inner-end/ordinary mark data needed to
choose an inverse representative of a declared invariant
target class. Positive height and actual covering geometry
come from the already verified marked end systems. -/
structure Registry {d:ℕ}(hd:2≤d)(c:ℂ)
    {ι κ:Type*}{Y Y':Set ℂ}{K M:ι→Set ℂ}{K' M':κ→Set ℂ}
    {θ:ι→ℂ→ℂ}{θ':κ→ℂ→ℂ}
    (P:ι→ℂ→ℂ)(Q:κ→ℂ→ℂ)(h:ι→ℝ)(k:κ→ℝ)
    (R:∀i,ReflectedOrdinaryEnd (θ i) (P i) (h i))(R':∀j,ReflectedOrdinaryEnd (θ' j) (Q j) (k j))
    (F:ℂ→ℂ) where
  HS:Sys Y (fun i=>𝓝ˢ (K i)) P h
  HT:Sys Y' (fun j=>𝓝ˢ (K' j)) Q k
  compact:∀i,IsCompact (K i)
  targetCompact:∀j,IsCompact (K' j)
  targetDisjoint:Pairwise (Disjoint on K')
  phaseMap:ι→κ
  phaseMaps:∀i,MapsTo F (K i) (K' (phaseMap i))
  cover:∀i,MarkedCoverIso (P i) (Q (phaseMap i)) F (h i) (k (phaseMap i))
  marks:∀i x,x∈actualRealRayMarks hd c (M i) (R i)↔
    (cover i).b x∈actualRealRayMarks hd c (M' (phaseMap i)) (R' (phaseMap i))
  num:ι→ℕ
  r:ι→ℕ→ℝ
  targetNum:κ→ℕ
  targetR:κ→ℕ→ℝ
  lt:∀(i:ι)(j:ℕ),j<num i → r i j<r i (j+1)
  per:∀i,r i (num i)=r i 0+1
  targetLt:∀(j:κ)(s:ℕ),s<targetNum j → targetR j s<targetR j (s+1)
  targetPer:∀j,targetR j (targetNum j)=targetR j 0+1
  allMarks:∀i x,x∈actualRealRayMarks hd c (M i) (R i)↔∃j:Fin (num i),∃n:ℤ,x=r i j+n
  allTargetMarks:∀i x,x∈actualRealRayMarks hd c (M' i) (R' i)↔∃j:Fin (targetNum i),∃n:ℤ,x=targetR i j+n

/-- A genuine selected physical inverse, not merely an existential
path in an unspecified target class. Its actual target curve
avoids the chosen forbidden vertical and both endpoint cusp sets.
-/
def ActualAvoidingChoice {ι:Type*}{P:ι→ℂ→ℂ}{h:ι→ℝ}{b:ℕ}
    (l u:ι→Fin b→ℝ)(M:ι→Set ℝ)(F:ℂ→ℂ)
    (g:C(I,ℂ))(Bad Cusp:Set ℂ):Prop:=
  actualTrivialOrHopRep (P:=P) (h:=h) l u g∨
    ∃δ:C(I,ℂ),Nonempty (Selection P h M F g δ)∧δ 0∉Cusp∧δ 1∉Cusp∧∀t∈Ioo (0:I) 1,δ t∉Bad

theorem actual_AL_registry_choose_gap {d:ℕ}(hd:2≤d){c:ℂ}
    {ι κ:Type*}{Y Y':Set ℂ}{K M:ι→Set ℂ}{K' M':κ→Set ℂ}
    {θ:ι→ℂ→ℂ}{θ':κ→ℂ→ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    {R:∀i,ReflectedOrdinaryEnd (θ i) (P i) (h i)}{R':∀j,ReflectedOrdinaryEnd (θ' j) (Q j) (k j)}
    {F:ℂ→ℂ}(A:Registry hd c (Y:=Y) (Y':=Y') (K:=K) (M:=M) (K':=K') (M':=M') P Q h k R R' F)
    {bs bt:ℕ}(X:Finset (IntrinsicClass Q k bt))
    (g g':C(I,ℂ))(hg':∀v:I,g' v=F (g v))
    (hSource:actualTrivialOrHopRep (P:=P) (h:=h) (b:=bs) (paddedLo A.num A.r) (paddedHi A.num A.r) g∨
      ∃a:IntrinsicClass P h bs,actualIntrinsicPathRep (paddedLo A.num A.r) (paddedHi A.num A.r) a g)
    (hRealizes:actualTrivialOrHopRep (P:=P) (h:=h) (b:=bs) (paddedLo A.num A.r) (paddedHi A.num A.r) g∨
      ∃b∈X,actualIntrinsicPathRep (paddedLo A.targetNum A.targetR) (paddedHi A.targetNum A.targetR) b g')
    {Bad Cusp:Set ℂ}(hRep:∀b∈X,∃δ:C(I,ℂ),
      actualIntrinsicPathRep (paddedLo A.targetNum A.targetR) (paddedHi A.targetNum A.targetR) b δ∧
        δ 0∉Cusp∧δ 1∉Cusp∧∀t∈Ioo (0:I) 1,δ t∉Bad):
    ActualAvoidingChoice (P:=P) (h:=h) (b:=bs) (paddedLo A.num A.r) (paddedHi A.num A.r)
      (fun i=>actualRealRayMarks hd c (M i) (R i)) F g Bad Cusp:=by
  rcases hRealizes with h|⟨b,hb,hbRep⟩
  · exact Or.inl h
  rcases hSource with h|⟨a,ha⟩
  · exact Or.inl h
  obtain ⟨δ,hδ,hδ₀,hδ₁,hAvoid⟩:=hRep b hb
  have hSel:=actual_AL_select_essential_gap hd A.compact A.targetCompact A.targetDisjoint A.HS A.HT R R'
    A.phaseMap A.phaseMaps A.cover A.marks A.num A.r A.targetNum A.targetR A.lt A.per A.targetLt A.targetPer
    A.allMarks A.allTargetMarks g g' hg' a b ha hbRep δ hδ
  exact Or.inr ⟨δ,hSel,hδ₀,hδ₁,hAvoid⟩

end GeneralMultibrot.ActualALGapRegistrySelection
