/- Private general-degree AL6.3. Actual internal essential gap
dispatch: complete original physical source/target intrinsic
representatives, whole marked cover family, and a chosen
avoiding representative of the same target class suffice.
All four lower-upper/lower-lower combinations are handled,
with mismatches ruled out by the true covering. Endpoint hole
and side/turn calibrations are deduced, never supplied. -/
module
public import GeneralMultibrot.CanonicalActualIntrinsicEndIndices
public import GeneralMultibrot.CanonicalActualConsecutivePaddedMarks
public import GeneralMultibrot.CanonicalActualALInvariantEssentialGap
public import GeneralMultibrot.CanonicalActualALInvariantPeripheralGap

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.CanonicalActualALClassType
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualPaddedSideMarks
open GeneralMultibrot.CanonicalActualConsecutivePaddedMarks GeneralMultibrot.CanonicalActualIntrinsicEndIndices
open GeneralMultibrot.CanonicalActualALInvariantEssentialGap GeneralMultibrot.CanonicalActualALInvariantPeripheralGap
open GeneralMultibrot.CanonicalActualALAlignedIntrinsicInverse GeneralMultibrot.CanonicalActualHopMarkCount
noncomputable section
namespace GeneralMultibrot.ActualALInvariantEssentialClassDispatch
set_option maxHeartbeats 3600000

theorem actual_AL_essential_internal_class_dispatch {d:ℕ}(hd:2≤d){c:ℂ}
    {ι κ:Type*}{Y Y' Z:Set ℂ}{K M:ι→Set ℂ}{K' M':κ→Set ℂ}
    (hK:∀i,IsCompact (K i))(hK':∀j,IsCompact (K' j))(hDis:Pairwise (Disjoint on K'))
    (hKF:∀i,K i⊆filledJuliaSet d c)(hYK:∀i,Y⊆(K i)ᶜ)
    {φ θ:ι→ℂ→ℂ}{θ':κ→ℂ→ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y (fun i=>𝓝ˢ (K i)) P h)(HT:Sys Y' (fun j=>𝓝ˢ (K' j)) Q k)
    (E:∀i,ExteriorPair (K i) (φ i) (θ i))
    (R:∀i,ReflectedOrdinaryEnd (θ i) (P i) (h i))
    (R':∀j,ReflectedOrdinaryEnd (θ' j) (Q j) (k j))
    {F:ℂ→ℂ}(phaseMap:ι→κ)(hF:∀i,MapsTo F (K i) (K' (phaseMap i)))
    (C:∀i,MarkedCoverIso (P i) (Q (phaseMap i)) F (h i) (k (phaseMap i)))
    (hC:∀i x,x∈actualRealRayMarks hd c (M i) (R i)↔
      (C i).b x∈actualRealRayMarks hd c (M' (phaseMap i)) (R' (phaseMap i)))
    {bs bt:ℕ}(m:ι→ℕ)(r:ι→ℕ→ℝ)(m':κ→ℕ)(r':κ→ℕ→ℝ)
    (hr:∀ (i:ι) (j:ℕ),j < m i → r i j < r i (j+1))(hp:∀i,r i (m i)=r i 0+1)
    (hr':∀ (i:κ) (j:ℕ),j < m' i → r' i j < r' i (j+1))(hp':∀i,r' i (m' i)=r' i 0+1)
    (hMarks:∀i x,x∈actualRealRayMarks hd c (M i) (R i)↔∃j:Fin (m i),∃n:ℤ,x=r i j+n)
    (hMarks':∀i x,x∈actualRealRayMarks hd c (M' i) (R' i)↔∃j:Fin (m' i),∃n:ℤ,x=r' i j+n)
    (hZ:IsOpen Z)(hYZ:Y⊆Z){N₀:Filter ℂ}{P₀:ℂ→ℂ}{k₀:ℝ}(B:AF Z N₀ P₀ k₀)
    {s t:S k₀}(γ:Path s t)(g g':C(I,ℂ))
    (hg:∀v:I,g v=P₀ (γ v))(hg':∀v:I,g' v=F (g v))
    (a:IntrinsicClass P h bs)(b:IntrinsicClass Q k bt)
    (ha:actualIntrinsicPathRep (paddedLo m r) (paddedHi m r) a g)
    (hb:actualIntrinsicPathRep (paddedLo m' r') (paddedHi m' r') b g')
    {BadPre Bad:Set ℂ}(hBadPre:IsClosed BadPre)(hSafe:MapsTo F (Y∩BadPre) Bad)
    (hContact:∀i,(g 0)∈K i→ActualEssentialContactNeighborhood hd c (K i) (M i) (Z\BadPre) (φ:=φ i) (R i) (P₀ s))
    (hContact':∀i,(g 1)∈K i→ActualEssentialContactNeighborhood hd c (K i) (M i) (Z\BadPre) (φ:=φ i) (R i) (P₀ t))
    (δ:C(I,ℂ))(hRep:actualIntrinsicPathRep (paddedLo m' r') (paddedHi m' r') b δ)
    (hAvoid:∀v∈Ioo (0:I) 1,δ v∉Bad):
    ∃η:Path ((B.maps.restrict:S k₀→Z) s) ((B.maps.restrict:S k₀→Z) t),
      (∀v,(η v:ℂ)∈Z\BadPre)∧(γ.map (B.actual_cover hZ).continuous).Homotopic η:=by
  have hIso (i:ι)(j:κ)(he:phaseMap i=j):∃L:MarkedCoverIso (P i) (Q j) F (h i) (k j),
      ∀x,x∈actualRealRayMarks hd c (M i) (R i)↔L.b x∈actualRealRayMarks hd c (M' j) (R' j):=by
    subst j
    exact ⟨C i,hC i⟩
  have hPeriod:=actual_padded_mark_set_periodic m' r' (fun i=>actualRealRayMarks hd c (M' i) (R' i)) hMarks'
  have hOrig {i:ι}{f:ℝ}{J L:Set ℝ}(α:ProperIdealPath (h i) 0 f J L)
      (hP:∀v∈Ioo (0:I) 1,P i (α.path v)=g v):
      ∀v∈Ioo (0:I) 1,P i (α.path v)=P₀ (γ v):=fun v hv=>(hP v hv).trans (hg v)
  have hPhys {i:ι}{j:κ}{f f':ℝ}{J L J' L':Set ℝ}
      (α:ProperIdealPath (h i) 0 f J L)(τ:ProperIdealPath (k j) 0 f' J' L')
      (hα:∀v∈Ioo (0:I) 1,P i (α.path v)=g v)
      (hτ:∀v∈Ioo (0:I) 1,Q j (τ.path v)=g' v):
      ∀v∈Ioo (0:I) 1,Q j (τ.path v)=F (P i (α.path v)):=fun v hv=>by
    rw [hτ v hv,hg',hα v hv]
  cases a with
  | inl a₀=>
    obtain ⟨D,hD,α,hα0,hα,x,hx,hαFar⟩:=ha
    have h0:=actual_literal_gap_start_mem (hK D.arc.e) (HS.af D.arc.e) α g hα
    have h1:=actual_literal_gap_finish_mem (hK D.arc.f) (HS.af D.arc.f) α g D.arc.T
      (fun v hv=>(D.arc.L.c _ (α.interior v hv)).trans (hα v hv)) hαFar
    have h0':g' 0∈K' (phaseMap D.arc.e):=by rw [hg'];exact hF D.arc.e h0
    have h1':g' 1∈K' (phaseMap D.arc.f):=by rw [hg'];exact hF D.arc.f h1
    cases b with
    | inl b₀=>
      have hefs:=actual_intrinsic_rep_end_indices hK' hDis HT (paddedLo m' r') (paddedHi m' r') g' hb h0' h1'
      obtain ⟨A,hA,τ,hτ0,hτ,y,hy,hτFar⟩:=hb
      obtain ⟨he,hf⟩:=hefs A hA
      obtain ⟨L,hL⟩:=hIso D.arc.e A.arc.e he.symm
      obtain ⟨L',hL'⟩:=hIso D.arc.f A.arc.f hf.symm
      have hRep':actualIntrinsicPathRep (paddedLo m' r') (paddedHi m' r')
          (Sum.inl (Quotient.mk (actualSideSetoid Q k bt) A)) δ:=by rw [hA];exact hRep
      exact actual_AL_invariant_nontrivial_gap_fixed_end hd HS HT D.arc (paddedLo m' r') (paddedHi m' r') A
        hZ hYZ (hKF _) (hKF _) (hYK _) (hYK _) (E _) (E _) (HS.af _) (HS.af _) (R _) (R _) B
        L L' hL hL' (hPeriod _) (hPeriod _)
        (actual_padded_interval_consecutive m r hr hp hMarks hα0)
        (actual_padded_interval_consecutive m r hr hp hMarks hx)
        (actual_padded_interval_consecutive m' r' hr' hp' hMarks' hτ0)
        (actual_padded_interval_consecutive m' r' hr' hp' hMarks' hy)
        α τ γ (hOrig α hα) (hPhys α τ hα hτ) hα0 hτ0 hx hy
        (hαFar.comp (actual_AL_terminal_strip_limit α)) (hτFar.comp (actual_AL_terminal_strip_limit τ))
        hBadPre hSafe (hContact _ h0) (hContact' _ h1) δ hRep' hAvoid
    | inr A=>
      obtain ⟨n,τ,hτ0,hτ1,hτ⟩:=hb
      have hType:=actual_AL_cover_terminal_type HT (HS.pos D.arc.e) (C D.arc.e) α τ
        (Or.inr rfl) (Or.inl rfl) (hPhys α τ hα hτ)
      exact False.elim ((HS.pos D.arc.e).ne' (hType.2.mpr rfl))
  | inr D=>
    obtain ⟨aₙ,α,hα0,hα1,hα⟩:=ha
    have h0:=actual_literal_gap_start_mem (hK D.endId) (HS.af D.endId) α g hα
    have h1:=actual_literal_peripheral_gap_finish_mem (hK D.endId) (HS.af D.endId) α g hα
    have h0':g' 0∈K' (phaseMap D.endId):=by rw [hg'];exact hF D.endId h0
    have h1':g' 1∈K' (phaseMap D.endId):=by rw [hg'];exact hF D.endId h1
    cases b with
    | inl b₀=>
      obtain ⟨A,hA,τ,hτ0,hτ,y,hy,hτFar⟩:=hb
      have hType:=actual_AL_cover_terminal_type HT (HS.pos D.endId) (C D.endId) α τ
        (Or.inl rfl) (Or.inr rfl) (hPhys α τ hα hτ)
      exact False.elim ((HT.pos A.arc.e).ne' (hType.2.mp rfl))
    | inr A=>
      have he: A.endId=phaseMap D.endId:=(actual_intrinsic_rep_end_indices hK' hDis HT
        (paddedLo m' r') (paddedHi m' r') g' hb h0' h1').1
      obtain ⟨n,τ,hτ0,hτ1,hτ⟩:=hb
      obtain ⟨L,hL⟩:=hIso D.endId A.endId he.symm
      exact actual_AL_invariant_peripheral_gap_fixed_end hd (N':=fun j=>𝓝ˢ (K' j)) (paddedLo m' r') (paddedHi m' r') A
        hZ hYZ (hKF _) (hYK _) (E _) (HS.af _) (HT.af _) (R _) B L hL (hPeriod _)
        (actual_padded_interval_consecutive m r hr hp hMarks hα0)
        (actual_padded_interval_consecutive m r hr hp hMarks hα1)
        n (actual_padded_interval_consecutive m' r' hr' hp' hMarks' hτ0)
        (actual_padded_interval_consecutive m' r' hr' hp' hMarks' hτ1)
        α τ γ (hOrig α hα) (hPhys α τ hα hτ) hα0 hα1 hτ0 hτ1
        hBadPre hSafe (hContact _ h0) (hContact' _ h1) δ hRep hAvoid

end GeneralMultibrot.ActualALInvariantEssentialClassDispatch
