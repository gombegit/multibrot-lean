/- Exact genuine one-step return reflects true trivial/hop classes.
The complete source/target ordinary mark dictionaries and the SAME
literal proper path force the lower-lower boundary type and both
actual consecutive mark intervals. No injectivity of the physical
proper return, nor any independently chosen deck, is required.
Source reconstructed; pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALSewnReturnMarkIff
public import GeneralMultibrot.ActualALInnerTimeClass
public import GeneralMultibrot.CanonicalActualALAlignedPeripheralInverse
public import GeneralMultibrot.CanonicalActualConsecutivePaddedMarks

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualPaddedSideMarks
open GeneralMultibrot.CanonicalActualALClassType GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.CanonicalActualALAlignedCover GeneralMultibrot.CanonicalActualALAlignedPeripheralInverse
open GeneralMultibrot.CanonicalActualConsecutivePaddedMarks GeneralMultibrot.CanonicalActualIntrinsicClassUniqueness
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2800000

theorem actual_AL_far_return_cannot_hop {ι κ:Type*}{Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (A:Sys Y N P h)(B:Sys Y' N' Q k){i:ι}{j:κ}{F:ℂ→ℂ}
    (L:MarkedCoverIso (P i) (Q j) F (h i) (k j))
    (γ δ:C(I,ℂ))(hδ:∀t∈Ioo (0:I) 1,δ t=F (γ t))
    (α:ProperIdealPath (h i) 0 (h i) univ univ)
    (hα:∀t∈Ioo (0:I) 1,P i (α.path t)=γ t)
    {b:ℕ}(l u:κ→Fin b→ℝ)
    (hHop:actualTrivialOrHopRep (P:=Q) (h:=k) l u δ):False:=by
  obtain ⟨r,a,b',n,m,β,hβ₀,hβ₁,hβ,hHop'⟩:=hHop
  have hEq:∀t∈Ioo (0:I) 1,Q r (β.path t)=F (P i (α.path t)):=by
    intro t ht;rw [hβ t ht,hδ t ht,hα t ht]
  obtain ⟨he,hf⟩:=actual_AL_cover_terminal_type B (A.pos i) L α β (Or.inr rfl) (Or.inl rfl) hEq
  exact (A.pos i).ne' (hf.mpr rfl)

theorem actual_AL_peripheral_return_reflects_hop
    {ι κ:Type*}{Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (B:Sys Y' N' Q k){i:ι}{j:κ}{F:ℂ→ℂ}
    (L:MarkedCoverIso (P i) (Q j) F (h i) (k j))
    {b b':ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)(num':κ→ℕ)(r':κ→ℕ→ℝ)
    (hr:∀e l,l<num e → r e l<r e (l+1))(hper:∀e,r e (num e)=r e 0+1)
    (hr':∀e l,l<num' e → r' e l<r' e (l+1))(hper':∀e,r' e (num' e)=r' e 0+1)
    (M:ι→Set ℝ)(M':κ→Set ℝ)
    (hM:∀e x,x∈M e↔∃v:Fin (num e),∃n:ℤ,x=r e v+n)
    (hM':∀e x,x∈M' e↔∃v:Fin (num' e),∃n:ℤ,x=r' e v+n)
    (hMarks:∀x:ℝ,x∈M i↔L.b x∈M' j)
    (γ δ:C(I,ℂ))(hδ:∀t∈Ioo (0:I) 1,δ t=F (γ t))
    (α:ProperIdealPath (h i) 0 0 univ univ)
    (hα:∀t∈Ioo (0:I) 1,P i (α.path t)=γ t)
    (a a':Fin b)(n m:ℤ)
    (hα₀:(α.path 0).re∈Ioo (paddedLo num r i a+n) (paddedHi num r i a+n))
    (hα₁:(α.path 1).re∈Ioo (paddedLo num r i a'+m) (paddedHi num r i a'+m))
    (hHop:actualTrivialOrHopRep (P:=Q) (h:=k)
      (paddedLo (b:=b') num' r') (paddedHi num' r') δ):
    actualTrivialOrHopRep (P:=P) (h:=h) (paddedLo (b:=b) num r) (paddedHi num r) γ:=by
  obtain ⟨j',u,v,s,t,β,hβ₀,hβ₁,hβ,hEither⟩:=hHop
  have hPhys:∀t∈Ioo (0:I) 1,Q j' (β.path t)=F (P i (α.path t)):=by
    intro t ht;rw [hβ t ht,hδ t ht,hα t ht]
  obtain ⟨he,_⟩:=actual_AL_pin_initial_class B L α β hPhys
  subst j'
  obtain ⟨l,C,hC,hC₀,hC₁⟩:=actual_AL_aligned_peripheral_iso (B.af j) L α β hPhys
  have hMark(x:ℝ):x∈M i↔C.b x∈M' j:=by
    rw [hC];change x∈M i↔L.b x+l∈M' j
    exact (hMarks x).trans (actual_padded_mark_set_periodic num' r' M' hM' j _ l)
  have hI₀:=actual_padded_interval_consecutive num r hr hper hM hα₀
  have hI₁:=actual_padded_interval_consecutive num r hr hper hM hα₁
  have hJ₀:=actual_padded_interval_consecutive num' r' hr' hper' hM' hβ₀
  have hJ₁:=actual_padded_interval_consecutive num' r' hr' hper' hM' hβ₁
  obtain ⟨hL₀,hU₀⟩:=actual_AL_pinned_interval C.bm C.ba hMark hI₀.1 hI₀.2.1 hJ₀.1 hJ₀.2.1
    hI₀.2.2 hJ₀.2.2 hα₀ (hC₀.symm ▸ hβ₀)
  obtain ⟨hL₁,hU₁⟩:=actual_AL_pinned_interval C.bm C.ba hMark hI₁.1 hI₁.2.1 hJ₁.1 hJ₁.2.1
    hI₁.2.2 hJ₁.2.2 hα₁ (hC₁.symm ▸ hβ₁)
  refine ⟨i,a,a',n,m,α,hα₀,hα₁,hα,?_⟩
  rcases hEither with ⟨hL,hU⟩|hE|hE
  · exact Or.inl ⟨C.bm.injective (by rw [hL₀,hL₁,hL]),C.bm.injective (by rw [hU₀,hU₁,hU])⟩
  · exact Or.inr (Or.inl (C.bm.injective (by rw [hU₀,hL₁,hE])))
  · exact Or.inr (Or.inr (C.bm.injective (by rw [hU₁,hL₀,hE])))

/-- An essential separated peripheral class cannot also be
trivial or a hop on the same completed literal path. -/
theorem actual_AL_essential_path_not_hop {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){b:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)
    (hr:∀e j,j<num e → r e j<r e (j+1))(hper:∀e,r e (num e)=r e 0+1)
    (γ:C(I,ℂ))(x:IntrinsicClass P h b)(hEss:EssentialMarkedPair num r x)
    (hRep:actualIntrinsicPathRep (paddedLo num r) (paddedHi num r) x γ)
    (hHop:actualTrivialOrHopRep (P:=P) (h:=h) (paddedLo (b:=b) num r) (paddedHi num r) γ):False:=by
  obtain ⟨e,j,k,n,m,β,hβ₀,hβ₁,hβ,hAdj⟩:=hHop
  let D:PeripheralDatum ι b:=⟨e,j,k,m-n⟩
  have hHopRep:actualIntrinsicPathRep (P:=P) (h:=h) (paddedLo num r) (paddedHi num r) (Sum.inr D) γ:=by
    refine ⟨n,β,hβ₀,?_,hβ⟩
    change (β.path 1).re∈Ioo (paddedLo num r e k+(n+(m-n):ℤ)) (paddedHi num r e k+(n+(m-n):ℤ))
    rwa [show n+(m-n)=m by omega]
  have hEq:=actual_intrinsic_rep_unique_sorted H num r hr hper γ hRep hHopRep
  rw [hEq] at hEss
  change paddedHi num r e j<paddedLo num r e k+(m-n:ℤ)∨
    paddedHi num r e k+(m-n:ℤ)<paddedLo num r e j at hEss
  push_cast at hEss
  rcases hAdj with ⟨hL,hU⟩|hA|hA <;> rcases hEss with he|he <;>
    linarith [hβ₀.1,hβ₀.2,hβ₁.1,hβ₁.2]

end GeneralMultibrot.ActualALMeasuredSelection
