/- The AL6.1 finite invariant realization survives compression
to the genuine embedded physical small PL pair. Literal source
paths are lifted back to the small chart and every successor
uses the SAME exact global class dictionary. No width is
claimed to survive topological compression. -/
module
public import GeneralMultibrot.ActualALPhysicalInvariantTransport
public import GeneralMultibrot.ActualALReflectEmbeddedIntrinsic
public import GeneralMultibrot.ActualALReflectEmbeddedSideTrivial
@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.ActualALTopologicalClassDictionary GeneralMultibrot.ActualALReflectEmbeddedIntrinsic
open GeneralMultibrot.ActualALPhysicalInvariantTransport GeneralMultibrot.ActualALReflectEmbeddedHop
open GeneralMultibrot.ActualALReflectEmbeddedSideTrivial
open GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualNestedTimePieceGapTransport
noncomputable section
namespace GeneralMultibrot.ActualALPhysicalInvariantReflection
set_option maxHeartbeats 2600000

theorem actual_reflect_physical_invariant_path {ι κ:Type*}{Y Y' Z Z':Set ℂ}
    {N N':ι→Filter ℂ}{M M':κ→Filter ℂ}
    {P P':ι→ℂ→ℂ}{Q Q':κ→ℂ→ℂ}{h h':ι→ℝ}{k k':κ→ℝ}
    {J₀ J₁:ℂ→ℂ}(hY:IsOpen Y)(hZ:IsOpen Z)
    (H:Sys Y N P h)(H':Sys Y' N' P' h')(K:Sys Z M Q k)(K':Sys Z' M' Q' k')
    (E:∀i,EndTransport (P i) (P' i) J₀ (h i) (h' i))
    (E':∀i,EndTransport (Q i) (Q' i) J₁ (k i) (k' i))
    (hJ₀:InjOn J₀ Y)(hJ₁:InjOn J₁ Z)
    (hTi:∀i,InjOn (E i).T (S (h i)))(hTi':∀i,InjOn (E' i).T (S (k i)))
    {b m:ℕ}(l u l₀ u₀:ι→Fin b→ℝ)(l' u' l₁ u₁:κ→Fin m→ℝ)
    (hL:∀i j,(E i).k (l i j)=l₀ i j)(hU:∀i j,(E i).k (u i j)=u₀ i j)
    (hL':∀i j,(E' i).k (l' i j)=l₁ i j)(hU':∀i j,(E' i).k (u' i j)=u₁ i j)
    {U:Set ℂ}{F:ℂ→ℂ}(hF:ContinuousOn F U)
    {C Zc Cusp:Set ℂ}
    (γ:C(I,ℂ))(hγ:∀t,γ t∈U)
    (h0:γ 0∈C)(h1:γ 1∈C)(hNo:∀t,γ t∉Cusp)(hOut:∀t∈Ioo (0:I) 1,γ t∉C)
    (hγY:∀t∈Ioo (0:I) 1,γ t∈Y)
    (hγZ:∀st∈actualContactGaps (γ ⁻¹'Zc),∀t∈Ioo (0:I) 1,literalGap γ st t∈Z)
    (hFY:∀st∈actualContactGaps (γ ⁻¹'Zc),∀t∈Ioo (0:I) 1,F (literalGap γ st t)∈Y)
    {V₁ V₀ B₁ B₀:Set ℂ}(A₁:FilledEnd V₁ B₁)(A₀:FilledEnd V₀ B₀)
    (W:NestedInclusion A₁ A₀){f:ℂ→ℂ}{deg:ℕ}(R:MarkedReturn A₁ A₀ f deg)
    (δ:C(I,ℂ))(hδ:∀t,δ t∈A₁.D)
    (hPhysical:∀t,δ t=J₁ (γ t))
    (hNested:∀t,W.G (δ t)=J₀ (γ t))
    (hReturn:∀t,R.G (δ t)=J₀ (F (γ t)))
    {Zg:Set ℂ}(hContact:δ ⁻¹'Zg=γ ⁻¹'Zc)
    (x:IntrinsicClass P' h' b)(X:Set (IntrinsicClass P' h' b))
    (hRep:actualIntrinsicPathRep l₀ u₀ x (actual_nested_path A₁ A₀ W δ hδ))
    (hFin:{st:I×I|st∈actualContactGaps (δ ⁻¹'Zg)∧¬actualSideTrivialRep (P:=Q') (h:=k') l₁ u₁ (literalGap δ st)}.Finite)
    (hEach:∀st∈actualContactGaps (δ ⁻¹'Zg),
      actualTrivialOrHopRep (P:=Q') (h:=k') l₁ u₁ (literalGap δ st)∨
      ∃c∈X,actualIntrinsicPathRep l₀ u₀ c (actualReturnPath A₁ A₀ R (literalGap δ st)
        (fun t=>hδ (Icc.convexComb st.1 st.2 t)))):
    let V:=fun i=>analyticTopologicalEndTransport (E i)
    let hf:=fun i z hz w hw (_:P i z=P i w) he=>hTi i hz hw he
    let map:=actualIntrinsicImage H H' V hf
    ∃x':IntrinsicClass P h b,map x'=x∧PhysicalALRealizes (P:=P) (h:=h) (Q:=Q) (k:=k) l u l' u' hF C Zc Cusp x' (map⁻¹'X):=by
  intro V hf map
  have hδ0:∀t∈Ioo (0:I) 1,J₀ (γ t)=(actual_nested_path A₁ A₀ W δ hδ) t:=
    fun t _=>(hNested t).symm
  obtain ⟨x',hx',hr⟩:=actual_reflect_embedded_intrinsic hY H H' E hJ₀ hTi l u l₀ u₀ hL hU
    γ (actual_nested_path A₁ A₀ W δ hδ) hγY hδ0 x hRep
  have hGap(st:I×I)(t:I):J₁ (literalGap γ st t)=literalGap δ st t:=(hPhysical _).symm
  refine ⟨x',hx',γ,hγ,h0,h1,hOut,hNo,hr,?_,?_⟩
  · apply hFin.subset
    intro st hst
    refine ⟨hContact.symm ▸ hst.1,?_⟩
    intro he
    exact hst.2 (actual_reflect_embedded_side_trivial hZ K K' E' hJ₁ hTi' l' u' l₁ u₁ hL' hU'
      (literalGap γ st) (literalGap δ st) (hγZ st hst.1) (fun t _=>hGap st t) he)
  · intro st hst
    rcases hEach st (hContact.symm▸hst) with ht|⟨c,hc,hs⟩
    · exact Or.inl (actual_reflect_embedded_hop hZ K K' E' hJ₁ hTi' l' u' l₁ u₁ hL' hU'
        (literalGap γ st) (literalGap δ st) (hγZ st hst) (fun t _=>hGap st t) ht)
    · let α:=physicalMappedPath hF (literalGap γ st) (fun t=>hγ (Icc.convexComb st.1 st.2 t))
      let β:=actualReturnPath A₁ A₀ R (literalGap δ st) (fun t=>hδ (Icc.convexComb st.1 st.2 t))
      have hEq:∀t∈Ioo (0:I) 1,J₀ (α t)=β t:=(fun t _=>(hReturn (Icc.convexComb st.1 st.2 t)).symm)
      obtain ⟨c',he,hc'⟩:=actual_reflect_embedded_intrinsic hY H H' E hJ₀ hTi l u l₀ u₀ hL hU
        α β (hFY st hst) hEq c hs
      have hh:map c'=c:=he
      exact Or.inr ⟨c',by change map c'∈X;rw[hh];exact hc,hc'⟩

end GeneralMultibrot.ActualALPhysicalInvariantReflection
