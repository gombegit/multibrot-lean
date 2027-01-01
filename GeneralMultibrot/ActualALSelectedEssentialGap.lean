/- AL6.3 actual class-preserving chosen inverse representative.
Extract and retain both original and new literal proper paths,
their genuine exact near/far consecutive real intervals (including
integer turns), and their terminal strip transition. Handles all
source/target exact class types; mismatches are ruled out by true
physical covering. This is shared by first/last endpoint and
internal-gap replacement, not an independent inverse choice. -/
module
public import GeneralMultibrot.ActualALInvariantEssentialClassDispatch
public import GeneralMultibrot.CanonicalActualIntrinsicWideRealization

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.CanonicalActualALClassType
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualPaddedSideMarks
open GeneralMultibrot.CanonicalActualConsecutivePaddedMarks GeneralMultibrot.CanonicalActualIntrinsicEndIndices
open GeneralMultibrot.CanonicalActualALAlignedIntrinsicInverse GeneralMultibrot.CanonicalActualALAlignedPeripheralInverse
open GeneralMultibrot.CanonicalActualIntrinsicWideRealization GeneralMultibrot.CanonicalActualHopMarkCount
noncomputable section
namespace GeneralMultibrot.ActualALSelectedEssentialGap
set_option maxHeartbeats 4200000

structure Selection {ι:Type*}(P:ι→ℂ→ℂ)(h:ι→ℝ)(M:ι→Set ℝ)(F:ℂ→ℂ)
    (g δ:C(I,ℂ)) where
  near:ι
  far:ι
  height:ℝ
  T:ℂ→ℂ
  T':ℂ→ℂ
  lift:Lift (P near) (P far) (h near) (h far) T T'
  kind:(near=far∧height=0∧T=id∧T'=id)∨(height=h near∧Nt (h near) (h far) T)
  α:ProperIdealPath (h near) 0 height univ univ
  β:ProperIdealPath (h near) 0 height univ univ
  lo:ℝ
  hi:ℝ
  lo':ℝ
  hi':ℝ
  nearMarked:ConsecutiveRealMarked (M near) lo hi
  farMarked:ConsecutiveRealMarked (M far) lo' hi'
  αnear:(α.path 0).re∈Ioo lo hi
  βnear:(β.path 0).re∈Ioo lo hi
  x:ℝ
  y:ℝ
  xFar:x∈Ioo lo' hi'
  yFar:y∈Ioo lo' hi'
  αfar:Tendsto (T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝[S (h far)] (x:ℂ))
  βfar:Tendsto (T∘(actualProperPath β).extend) (𝓝[<] (1:ℝ)) (𝓝[S (h far)] (y:ℂ))
  physicalOrig:∀v∈Ioo (0:I) 1,P near (α.path v)=g v
  physicalNew:∀v∈Ioo (0:I) 1,F (P near (β.path v))=δ v

/-- Genuine selected inverse proper class from the literal original
source gap and its literal target image, and a representative of
the surviving target class. No endpoint chart or deck is re-chosen.
-/
theorem actual_AL_select_essential_gap {d:ℕ}(hd:2≤d){c:ℂ}
    {ι κ:Type*}{Y Y':Set ℂ}{K M:ι→Set ℂ}{K' M':κ→Set ℂ}
    (hK:∀i,IsCompact (K i))(hK':∀j,IsCompact (K' j))(hDis:Pairwise (Disjoint on K'))
    {θ:ι→ℂ→ℂ}{θ':κ→ℂ→ℂ}{P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y (fun i=>𝓝ˢ (K i)) P h)(HT:Sys Y' (fun j=>𝓝ˢ (K' j)) Q k)
    (R:∀i,ReflectedOrdinaryEnd (θ i) (P i) (h i))(R':∀j,ReflectedOrdinaryEnd (θ' j) (Q j) (k j))
    {F:ℂ→ℂ}(phaseMap:ι→κ)(hF:∀i,MapsTo F (K i) (K' (phaseMap i)))
    (C:∀i,MarkedCoverIso (P i) (Q (phaseMap i)) F (h i) (k (phaseMap i)))
    (hC:∀i x,x∈actualRealRayMarks hd c (M i) (R i)↔
      (C i).b x∈actualRealRayMarks hd c (M' (phaseMap i)) (R' (phaseMap i)))
    {bs bt:ℕ}(m:ι→ℕ)(r:ι→ℕ→ℝ)(m':κ→ℕ)(r':κ→ℕ→ℝ)
    (hr:∀(i:ι)(j:ℕ),j<m i → r i j<r i (j+1))(hp:∀i,r i (m i)=r i 0+1)
    (hr':∀(i:κ)(j:ℕ),j<m' i → r' i j<r' i (j+1))(hp':∀i,r' i (m' i)=r' i 0+1)
    (hMarks:∀i x,x∈actualRealRayMarks hd c (M i) (R i)↔∃j:Fin (m i),∃n:ℤ,x=r i j+n)
    (hMarks':∀i x,x∈actualRealRayMarks hd c (M' i) (R' i)↔∃j:Fin (m' i),∃n:ℤ,x=r' i j+n)
    (g g':C(I,ℂ))(hg':∀v:I,g' v=F (g v))
    (a:IntrinsicClass P h bs)(b:IntrinsicClass Q k bt)
    (ha:actualIntrinsicPathRep (paddedLo m r) (paddedHi m r) a g)
    (hb:actualIntrinsicPathRep (paddedLo m' r') (paddedHi m' r') b g')
    (δ:C(I,ℂ))(hRep:actualIntrinsicPathRep (paddedLo m' r') (paddedHi m' r') b δ):
    Nonempty (Selection P h (fun i=>actualRealRayMarks hd c (M i) (R i)) F g δ):=by
  have hIso (i:ι)(j:κ)(he:phaseMap i=j):∃L:MarkedCoverIso (P i) (Q j) F (h i) (k j),
      ∀x,x∈actualRealRayMarks hd c (M i) (R i)↔L.b x∈actualRealRayMarks hd c (M' j) (R' j):=by
    subst j;exact ⟨C i,hC i⟩
  have hPeriod:=actual_padded_mark_set_periodic m' r' (fun i=>actualRealRayMarks hd c (M' i) (R' i)) hMarks'
  have hPhys {i:ι}{j:κ}{f f':ℝ}{J L J' L':Set ℝ}
      (α:ProperIdealPath (h i) 0 f J L)(τ:ProperIdealPath (k j) 0 f' J' L')
      (hα:∀v∈Ioo (0:I) 1,P i (α.path v)=g v)
      (hτ:∀v∈Ioo (0:I) 1,Q j (τ.path v)=g' v):
      ∀v∈Ioo (0:I) 1,Q j (τ.path v)=F (P i (α.path v)):=fun v hv=>by rw[hτ v hv,hg',hα v hv]
  cases a with
  | inl a₀=>
    obtain ⟨D,hD,α,hα0,hα,x,hx,hαFar⟩:=ha
    have h0:=actual_literal_gap_start_mem (hK D.arc.e) (HS.af D.arc.e) α g hα
    have h1:=actual_literal_gap_finish_mem (hK D.arc.f) (HS.af D.arc.f) α g D.arc.T
      (fun v hv=>(D.arc.L.c _ (α.interior v hv)).trans (hα v hv)) hαFar
    have h0':g' 0∈K' (phaseMap D.arc.e):=by rw[hg'];exact hF D.arc.e h0
    have h1':g' 1∈K' (phaseMap D.arc.f):=by rw[hg'];exact hF D.arc.f h1
    cases b with
    | inl b₀=>
      have hefs:=actual_intrinsic_rep_end_indices hK' hDis HT (paddedLo m' r') (paddedHi m' r') g' hb h0' h1'
      obtain ⟨A,hA,τ,hτ0,hτ,y,hy,hτFar⟩:=hb
      obtain ⟨he,hf⟩:=hefs A hA
      obtain ⟨L,hL⟩:=hIso D.arc.e A.arc.e he.symm
      obtain ⟨L',hL'⟩:=hIso D.arc.f A.arc.f hf.symm
      have hRep':actualIntrinsicPathRep (paddedLo m' r') (paddedHi m' r')
          (Sum.inl (Quotient.mk (actualSideSetoid Q k bt) A)) δ:=by rw[hA];exact hRep
      have hN:=actual_padded_interval_consecutive m r hr hp hMarks hα0
      have hF₀:=actual_padded_interval_consecutive m r hr hp hMarks hx
      have hN':=actual_padded_interval_consecutive m' r' hr' hp' hMarks' hτ0
      have hF':=actual_padded_interval_consecutive m' r' hr' hp' hMarks' hy
      have hLim:=hαFar.comp (actual_AL_terminal_strip_limit α)
      have hLim':=hτFar.comp (actual_AL_terminal_strip_limit τ)
      obtain ⟨β,hβ₀,⟨z,hz,hβ₁⟩,hβ,_⟩:=actual_AL_aligned_intrinsic_nontrivial_inverse HS HT D.arc
        (paddedLo m' r') (paddedHi m' r') A L L' hL hL' (hPeriod _) (hPeriod _) hN hF₀ hN' hF'
        α τ (hPhys α τ hα hτ) hα0 hτ0 hx hy hLim hLim' δ hRep' (Bad:=∅) (by simp)
      exact ⟨{
        near := D.arc.e
        far := D.arc.f
        height := h D.arc.e
        T := D.arc.T
        T' := D.arc.T'
        lift := D.arc.L
        kind := Or.inr ⟨rfl,D.arc.N⟩
        α := α
        β := β
        lo := paddedLo m r D.arc.e D.left+D.lx
        hi := paddedHi m r D.arc.e D.left+D.lx
        lo' := paddedLo m r D.arc.f D.right+D.rx
        hi' := paddedHi m r D.arc.f D.right+D.rx
        nearMarked := hN
        farMarked := hF₀
        αnear := hα0
        βnear := hβ₀
        x := x
        y := z
        xFar := hx
        yFar := hz
        αfar := hLim
        βfar := hβ₁
        physicalOrig := hα
        physicalNew := hβ}⟩
    | inr A=>
      obtain ⟨n,τ,hτ0,hτ1,hτ⟩:=hb
      have hType:=actual_AL_cover_terminal_type HT (HS.pos D.arc.e) (C D.arc.e) α τ
        (Or.inr rfl) (Or.inl rfl) (hPhys α τ hα hτ)
      exact False.elim ((HS.pos D.arc.e).ne' (hType.2.mpr rfl))
  | inr D=>
    obtain ⟨aₙ,α,hα0,hα1,hα⟩:=ha
    have h0:=actual_literal_gap_start_mem (hK D.endId) (HS.af D.endId) α g hα
    have h1:=actual_literal_peripheral_gap_finish_mem (hK D.endId) (HS.af D.endId) α g hα
    have h0':g' 0∈K' (phaseMap D.endId):=by rw[hg'];exact hF D.endId h0
    have h1':g' 1∈K' (phaseMap D.endId):=by rw[hg'];exact hF D.endId h1
    cases b with
    | inl b₀=>
      obtain ⟨A,hA,τ,hτ0,hτ,y,hy,hτFar⟩:=hb
      have hType:=actual_AL_cover_terminal_type HT (HS.pos D.endId) (C D.endId) α τ
        (Or.inl rfl) (Or.inr rfl) (hPhys α τ hα hτ)
      exact False.elim ((HT.pos A.arc.e).ne' (hType.2.mp rfl))
    | inr A=>
      have he:A.endId=phaseMap D.endId:=(actual_intrinsic_rep_end_indices hK' hDis HT
        (paddedLo m' r') (paddedHi m' r') g' hb h0' h1').1
      obtain ⟨n,τ,hτ0,hτ1,hτ⟩:=hb
      obtain ⟨L,hL⟩:=hIso D.endId A.endId he.symm
      have hN:=actual_padded_interval_consecutive m r hr hp hMarks hα0
      have hF₀:=actual_padded_interval_consecutive m r hr hp hMarks hα1
      have hN':=actual_padded_interval_consecutive m' r' hr' hp' hMarks' hτ0
      have hF':=actual_padded_interval_consecutive m' r' hr' hp' hMarks' hτ1
      obtain ⟨β,hβ₀,hβ₁,hβ,_⟩:=actual_AL_aligned_intrinsic_peripheral_inverse (N':=fun j=>𝓝ˢ (K' j))
        (paddedLo m' r') (paddedHi m' r') A (HT.af A.endId) L hL (hPeriod _) hN hF₀ n hN' hF'
        α τ (hPhys α τ hα hτ) hα0 hα1 hτ0 hτ1 δ hRep (Bad:=∅) (by simp)
      exact ⟨{
        near := D.endId
        far := D.endId
        height := 0
        T := id
        T' := id
        lift := identityEndLift _ _
        kind := Or.inl ⟨rfl,rfl,rfl,rfl⟩
        α := α
        β := β
        lo := paddedLo m r D.endId D.left+aₙ
        hi := paddedHi m r D.endId D.left+aₙ
        lo' := paddedLo m r D.endId D.right+(aₙ+D.turn:ℤ)
        hi' := paddedHi m r D.endId D.right+(aₙ+D.turn:ℤ)
        nearMarked := hN
        farMarked := hF₀
        αnear := hα0
        βnear := hβ₀
        x := (α.path 1).re
        y := (β.path 1).re
        xFar := hα1
        yFar := hβ₁
        αfar := by simpa only [id_comp] using actual_proper_lower_finish_limit α
        βfar := by simpa only [id_comp] using actual_proper_lower_finish_limit β
        physicalOrig := hα
        physicalNew := hβ}⟩

end GeneralMultibrot.ActualALSelectedEssentialGap
