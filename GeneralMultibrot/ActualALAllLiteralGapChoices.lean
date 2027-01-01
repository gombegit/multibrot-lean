/- Convert the genuine global invariant registry relation to
actual selected avoiding inverse representatives for EVERY
literal original fine gap, using the full physical marked
dictionary and exact physical return of the affine parameter
path. No extra source-class selection hypothesis. -/
module
public import GeneralMultibrot.ActualALPhysicalGapAssignment
public import GeneralMultibrot.ActualALContactGapTiming

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualALGapRegistrySelection GeneralMultibrot.ActualALPhysicalGapAssignment
open GeneralMultibrot.ActualALContactGapTiming
noncomputable section
namespace GeneralMultibrot.ActualALAllLiteralGapChoices
set_option maxHeartbeats 2500000

theorem actual_AL_all_literal_gap_choices {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {ι κ:Type*}{Y Y' V Obst Cusp₀ Cusp₁ Bad:Set ℂ}{K M:ι→Set ℂ}{K' M':κ→Set ℂ}
    {φ θ:ι→ℂ→ℂ}{θ':κ→ℂ→ℂ}{P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    {R:∀i,ReflectedOrdinaryEnd (θ i) (P i) (h i)}{R':∀j,ReflectedOrdinaryEnd (θ' j) (Q j) (k j)}
    (A:Registry hd c (Y:=Y) (Y':=Y') (K:=K) (M:=M) (K':=K') (M':=M') P Q h k R R' (criticalIter d c))
    (hY:IsOpen Y)(hObst:Obst=⋃i,K i)(hDom:Y=V\Obst)
    (E:∀i,ExteriorPair (K i) (φ i) (θ i))(hKF:∀i,K i⊆filledJuliaSet d c)(hMK:∀i,M i⊆K i)
    (hCusp:∀i,M i⊆Cusp₀)
    {bs bt:ℕ}(hBound:∀i,A.num i≤bs)(hNum:∀i,0<A.num i)
    (X:Finset (IntrinsicClass Q k bt))(γ:C(I,ℂ))(hγ:∀t:I,γ t∈V)(hNo:∀t:I,γ t∉Cusp₀)
    (hRealizes:∀st∈actualContactGaps (γ ⁻¹'Obst),
      actualTrivialOrHopRep (P:=P) (h:=h) (b:=bs) (paddedLo A.num A.r) (paddedHi A.num A.r) (literalGap γ st)∨
      ∃b∈X,actualIntrinsicPathRep (paddedLo A.targetNum A.targetR) (paddedHi A.targetNum A.targetR) b
        ⟨criticalIter d c∘literalGap γ st,(show Continuous (criticalIter d c) from by unfold criticalIter;fun_prop).comp (literalGap γ st).continuous⟩)
    (hRep:∀b∈X,∃δ:C(I,ℂ),actualIntrinsicPathRep (paddedLo A.targetNum A.targetR) (paddedHi A.targetNum A.targetR) b δ∧
      δ 0∉Cusp₁∧δ 1∉Cusp₁∧∀t∈Ioo (0:I) 1,δ t∉Bad):
    ∀st∈actualContactGaps (γ ⁻¹'Obst),ActualAvoidingChoice (P:=P) (h:=h) (b:=bs)
      (paddedLo A.num A.r) (paddedHi A.num A.r) (fun i=>actualRealRayMarks hd c (M i) (R i))
      (criticalIter d c) (literalGap γ st) Bad Cusp₁:=by
  intro st hst
  have hS:γ st.1∈⋃i,K i:=hObst ▸ hst.1
  have hT:γ st.2∈⋃i,K i:=hObst ▸ hst.2.1
  have hSNo:γ st.1∉⋃i,M i:=by
    intro hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz;exact hNo _ (hCusp i hi)
  have hTNo:γ st.2∉⋃i,M i:=by
    intro hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz;exact hNo _ (hCusp i hi)
  have hGap(t:I)(ht:t∈Ioo (0:I) 1):actualContactSubpath γ st t∈Y:=by
    rw[hDom]
    change γ (Icc.convexComb st.1 st.2 t)∈V\Obst
    exact ⟨hγ _,hst.2.2.2 _ (actual_contact_affine_mem_open hst.2.2.1 ht)⟩
  have hYK(i:ι):Y⊆(K i)ᶜ:=by
    rw[hDom,hObst]
    exact fun z hz h=>hz.2 (mem_iUnion.2 ⟨i,h⟩)
  have hSource:=actual_AL_literal_physical_gap_assignment hd hc A.compact hKF hMK A.HS hY E hYK R
    A.num A.r hBound hNum A.lt A.per A.allMarks (actualContactSubpath γ st) hS hSNo hT hTNo hGap
  exact actual_AL_registry_choose_gap hd A X (literalGap γ st)
    ⟨criticalIter d c∘literalGap γ st,(show Continuous (criticalIter d c) from by unfold criticalIter;fun_prop).comp (literalGap γ st).continuous⟩
    (fun _=>rfl) hSource (hRealizes st hst) hRep

end GeneralMultibrot.ActualALAllLiteralGapChoices
