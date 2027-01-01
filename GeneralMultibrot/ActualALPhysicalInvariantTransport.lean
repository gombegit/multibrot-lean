/- Literal physical invariant realizations through the normalized
hybrid chart. The compressed path is in a genuine embedded
small PL restriction, so this part uses actual physical contacts
and the true one-step polynomial in the target. Entire side
class, finite contact census, and successor relation transfer. -/
module
public import GeneralMultibrot.ActualALTopologicalClassPath
public import GeneralMultibrot.CanonicalActualALRealizationStep
@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualALTopologicalClassDictionary GeneralMultibrot.ActualALTopologicalClassPath
open GeneralMultibrot.ActualALTopologicalProperPath GeneralMultibrot.ActualALTopologicalEndTransport
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualALRealizationStep
noncomputable section
namespace GeneralMultibrot.ActualALPhysicalInvariantTransport
set_option maxHeartbeats 2400000

theorem actual_topological_side_trivial_image {ι:Type*}{P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}
    (E:∀i,TopologicalEndTransport (P i) (Q i) J (h i) (k i))
    {b:ℕ}(l u l' u':ι→Fin b→ℝ)(hL:∀e j,(E e).b (l e j)=l' e j)
    (hU:∀e j,(E e).b (u e j)=u' e j)
    (γ δ:C(I,ℂ))(hδ:∀t∈Ioo (0:I) 1,δ t=J (γ t))
    (hRep:actualSideTrivialRep (P:=P) (h:=h) l u γ):
    actualSideTrivialRep (P:=Q) (h:=k) l' u' δ:=by
  obtain ⟨e,a,n,β,hx,hy,hβ⟩:=hRep
  obtain ⟨ξ,h0,h1,hξ⟩:=actual_topological_proper_same_end (E e) β
  have hL':(E e).b (l e a+n)=l' e a+n:=by rw[topological_end_real_int_period,hL]
  have hU':(E e).b (u e a+n)=u' e a+n:=by rw[topological_end_real_int_period,hU]
  refine ⟨e,a,n,ξ,?_,?_,?_⟩
  · rw[h0,ofReal_re];exact ⟨hL'▸(E e).bm hx.1,hU'▸(E e).bm hx.2⟩
  · rw[h1,ofReal_re];exact ⟨hL'▸(E e).bm hy.1,hU'▸(E e).bm hy.2⟩
  · intro t ht;rw[hξ t ht,hβ t ht,←hδ t ht]

def physicalMappedPath {U:Set ℂ}{F:ℂ→ℂ}(hF:ContinuousOn F U)(γ:C(I,ℂ))(hγ:∀t,γ t∈U):C(I,ℂ):=
  ⟨F∘γ,continuousOn_univ.mp (hF.comp γ.continuous.continuousOn (fun _ _=>hγ _))⟩

def PhysicalALRealizes {ι κ:Type*}{P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}{b b':ℕ}
    (l u:ι→Fin b→ℝ)(l' u':κ→Fin b'→ℝ)
    {U:Set ℂ}{F:ℂ→ℂ}(hF:ContinuousOn F U)(C Z Cusp:Set ℂ)
    (x:IntrinsicClass P h b)(X:Set (IntrinsicClass P h b)):Prop:=
  ∃δ:C(I,ℂ),∃hδ:∀t,δ t∈U,
    δ 0∈C∧δ 1∈C∧(∀t∈Ioo (0:I) 1,δ t∉C)∧(∀t,δ t∉Cusp)∧
    actualIntrinsicPathRep l u x δ∧
    {st:I×I|st∈actualContactGaps (δ ⁻¹'Z)∧¬actualSideTrivialRep (P:=Q) (h:=k) l' u' (literalGap δ st)}.Finite∧
    ∀st∈actualContactGaps (δ ⁻¹'Z),actualTrivialOrHopRep (P:=Q) (h:=k) l' u' (literalGap δ st)∨
      ∃c∈X,actualIntrinsicPathRep l u c (physicalMappedPath hF (literalGap δ st)
        (fun t=>hδ (Icc.convexComb st.1 st.2 t)))

theorem actual_physical_invariant_model_image {ι κ:Type*}{Y Y' Z Z':Set ℂ}{N N':ι→Filter ℂ}{M M':κ→Filter ℂ}
    {P P':ι→ℂ→ℂ}{Q Q':κ→ℂ→ℂ}{h h':ι→ℝ}{k k':κ→ℝ}{J:ℂ≃ₜℂ}
    (A:Sys Y N P h)(A':Sys Y' N' P' h')(B:Sys Z M Q k)(B':Sys Z' M' Q' k')
    (E:∀i,TopologicalEndTransport (P i) (P' i) J (h i) (h' i))
    (E':∀i,TopologicalEndTransport (Q i) (Q' i) J (k i) (k' i))
    (hfib:∀i z,z∈S (h i)→∀w∈S (h i),P i z=P i w→(E i).T z=(E i).T w→z=w)
    {b m:ℕ}(l u l₀ u₀:ι→Fin b→ℝ)(l' u' l₁ u₁:κ→Fin m→ℝ)
    (hL:∀i j,(E i).b (l i j)=l₀ i j)(hU:∀i j,(E i).b (u i j)=u₀ i j)
    (hL':∀i j,(E' i).b (l' i j)=l₁ i j)(hU':∀i j,(E' i).b (u' i j)=u₁ i j)
    {U U':Set ℂ}{F F':ℂ→ℂ}(hF:ContinuousOn F U)(hF':ContinuousOn F' U')
    (hUU:MapsTo J U U')(hConj:∀z∈U,J (F z)=F' (J z))
    {C Zc Cusp C' Zc' Cusp':Set ℂ}
    (hC:J '' C=C')(hZ:J '' Zc=Zc')(hCusp:J '' Cusp=Cusp')
    {x:IntrinsicClass P h b}{X:Set (IntrinsicClass P h b)}
    (hx:PhysicalALRealizes (P:=P) (h:=h) (Q:=Q) (k:=k) l u l' u' hF C Zc Cusp x X):
    let map:=actualIntrinsicImage A A' E hfib
    PhysicalALRealizes (P:=P') (h:=h') (Q:=Q') (k:=k') l₀ u₀ l₁ u₁ hF' C' Zc' Cusp' (map x) (map '' X):=by
  intro map
  obtain ⟨γ,hγ,h0,h1,hOut,hNo,hRep,hFin,hChoice⟩:=hx
  let δ:C(I,ℂ):=⟨J∘γ,J.continuous.comp γ.continuous⟩
  have hδ:∀t,δ t∈U':=fun t=>hUU (hγ t)
  have hI(S T:Set ℂ)(he:J '' S=T)(z:ℂ):J z∈T↔z∈S:=by
    rw[←he];constructor
    · rintro ⟨w,hw,h⟩;exact J.injective h ▸ hw
    · exact mem_image_of_mem J
  have hContact:δ ⁻¹'Zc'=γ ⁻¹'Zc:=by ext t;exact hI _ _ hZ _
  have hGap(st:I×I)(t:I):literalGap δ st t=J (literalGap γ st t):=rfl
  refine ⟨δ,hδ,(hI _ _ hC _).mpr h0,(hI _ _ hC _).mpr h1,
    fun t ht he=>hOut t ht ((hI _ _ hC _).mp he),fun t he=>hNo t ((hI _ _ hCusp _).mp he),?_,?_,?_⟩
  · exact actual_topological_path_class_image A A' E hfib l u l₀ u₀ hL hU γ δ (fun _ _=>rfl) x hRep
  · apply hFin.subset
    intro st hst
    refine ⟨hContact ▸ hst.1,?_⟩
    intro he
    exact hst.2 (actual_topological_side_trivial_image E' l' u' l₁ u₁ hL' hU'
      (literalGap γ st) (literalGap δ st) (fun t _=>hGap st t) he)
  · intro st hst
    rcases hChoice st (hContact▸hst) with ht|⟨c,hc,hs⟩
    · exact Or.inl (actual_topological_trivial_or_hop_image E' l' u' l₁ u₁ hL' hU'
        (literalGap γ st) (literalGap δ st) (fun t _=>hGap st t) ht)
    · refine Or.inr ⟨map c,mem_image_of_mem map hc,?_⟩
      let γ':=physicalMappedPath hF (literalGap γ st) (fun t=>hγ (Icc.convexComb st.1 st.2 t))
      let δ':=physicalMappedPath hF' (literalGap δ st) (fun t=>hδ (Icc.convexComb st.1 st.2 t))
      have hEq:∀t∈Ioo (0:I) 1,δ' t=J (γ' t):=by
        intro t ht
        change F' (J (literalGap γ st t))=J (F (literalGap γ st t))
        exact (hConj _ (hγ (Icc.convexComb st.1 st.2 t))).symm
      exact actual_topological_path_class_image A A' E hfib l u l₀ u₀ hL hU γ' δ' hEq c hs

end GeneralMultibrot.ActualALPhysicalInvariantTransport
