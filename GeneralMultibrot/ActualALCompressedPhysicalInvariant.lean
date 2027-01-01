/- Assemble the exact AL3.0 compression and physical reflection
for the ENTIRE finite global invariant side-class set. The
projection of each compressed path is the same literal genuine
small physical path and its exact fine gap pieces. Every class
has an actual representative; all successor classes are in
one actual finite inverse-image family under the injective
marked dictionary. -/
module
public import GeneralMultibrot.ActualALInvariantModelDictionary
public import GeneralMultibrot.CanonicalActualALCompressedRealization
public import GeneralMultibrot.ActualALCompressedPhysicalPath
@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualALRealizationStep GeneralMultibrot.CanonicalActualALCompressedRealization
open GeneralMultibrot.ActualALPhysicalInvariantReflection GeneralMultibrot.ActualALPhysicalInvariantTransport
open GeneralMultibrot.ActualALInvariantModelDictionary GeneralMultibrot.ActualALReflectEmbeddedIntrinsic
open GeneralMultibrot.ActualALTopologicalClassDictionary GeneralMultibrot.ActualALTopologicalEndTransport
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.CanonicalActualFixedTailHomotopy
noncomputable section
namespace GeneralMultibrot.ActualALCompressedPhysicalInvariant
set_option maxHeartbeats 3700000

theorem actual_reflect_compressed_invariant_family {ι κ:Type*}
    {V₀ V₁ Y₀ Y₁ B₀ B₁ C Z M O:Set ℂ}
    (A₀:FilledEnd Y₀ B₀)(A₁:FilledEnd Y₁ B₁)
    (W:NestedInclusion A₁ A₀){F:ℂ→ℂ}{deg:ℕ}(R:MarkedReturn A₁ A₀ F deg)
    (hCC₀:C⊆B₀)(hCC₁:C⊆B₁)(hZZ:Z⊆B₁)(hMM:M⊆B₁)
    (hCcompact:IsCompact C)(hZcompact:IsCompact Z)
    (hSz:A₁.D∩R.G ⁻¹'(A₀.H '' C)=A₁.H '' Z)
    (A:InjectiveDiskCompression A₁.D A₁.C O)
    (hVo:IsOpen V₀)(hUo:IsOpen V₁)(hSub:V₁⊆V₀)
    (hF:ContinuousOn F V₁)(hFM:MapsTo F V₁ V₀)
    {J₀ J₁:ℂ→ℂ}
    (hPhysicalProjection:∀δ:C(I,ℂ),(∀t,δ t∈O)→
      ∃γ:C(I,ℂ),(∀t,γ t∈V₁∧δ t=J₁ (γ t)∧W.G (δ t)=J₀ (γ t)∧R.G (δ t)=J₀ (F (γ t)))∧
        (∀T⊆B₁,δ ⁻¹'(A₁.H '' T)=γ ⁻¹'T)∧
        (∀T⊆B₀,(R.G∘δ) ⁻¹'(A₀.H '' T)=(F∘γ)⁻¹'T))
    {N N':ι→Filter ℂ}{L L':κ→Filter ℂ}
    {P P':ι→ℂ→ℂ}{Q Q':κ→ℂ→ℂ}{h h':ι→ℝ}{k k':κ→ℝ}
    (H:Sys (V₀\C) N P h)(H':Sys (A₀.D\A₀.H '' C) N' P' h')
    (K:Sys (V₁\Z) L Q k)(K':Sys (A₁.D\A₁.H '' Z) L' Q' k')
    (E:∀i,EndTransport (P i) (P' i) J₀ (h i) (h' i))
    (E':∀i,EndTransport (Q i) (Q' i) J₁ (k i) (k' i))
    (hJi:InjOn J₀ (V₀\C))(hJi':InjOn J₁ (V₁\Z))
    (hTi:∀i,InjOn (E i).T (S (h i)))(hTi':∀i,InjOn (E' i).T (S (k i)))
    {b m:ℕ}(l u l₀ u₀:ι→Fin b→ℝ)(l' u' l₁ u₁:κ→Fin m→ℝ)
    (hL:∀i j,(E i).k (l i j)=l₀ i j)(hU:∀i j,(E i).k (u i j)=u₀ i j)
    (hL':∀i j,(E' i).k (l' i j)=l₁ i j)(hU':∀i j,(E' i).k (u' i j)=u₁ i j)
    (X:Finset (IntrinsicClass P' h' b))
    (hX:∀x∈X,ActualALRealizes (P:=P') (h:=h') (Q:=Q') (k:=k')
      l₀ u₀ l₁ u₁ A₁ A₀ W R (A₁.H '' C) (A₁.H '' Z) (A₁.H '' M) x X):
    let U:=fun i=>analyticTopologicalEndTransport (E i)
    let hf:=fun i z hz w hw (_:P i z=P i w) he=>hTi i hz hw he
    let map:=actualIntrinsicImage H H' U hf
    ∃Y:Finset (IntrinsicClass P h b),
      (Y:Set (IntrinsicClass P h b))=map⁻¹'(X:Set (IntrinsicClass P' h' b))∧
      (∀x∈Y,PhysicalALRealizes (P:=P) (h:=h) (Q:=Q) (k:=k) l u l' u' hF C Z M x Y)∧
      ∀x∈X,∃! y,y∈Y∧map y=x:=by
  intro U hf map
  have hSubC:A₁.H '' C⊆A₁.C:=(image_mono hCC₁).trans A₁.HC.le
  have hSubZ:A₁.H '' Z⊆A₁.C:=(image_mono hZZ).trans A₁.HC.le
  have hSubM:A₁.H '' M⊆A₁.C:=(image_mono hMM).trans A₁.HC.le
  have hCl:IsClosed (A₀.H '' C):=(hCcompact.image A₀.H.continuous).isClosed
  have hZl:IsClosed (A₁.H '' Z):=(hZcompact.image A₁.H.continuous).isClosed
  apply actual_reflected_invariant_family l u l' u' hF C Z M map
    (actual_intrinsic_image_injective H H' U hf) X
  intro x hx
  obtain ⟨δ,hδ,hO,h0,h1,hOut,hNo,hRep,hFin,hEach⟩:=
    actual_AL_realization_in_core_neighborhood l₀ u₀ l₁ u₁ A₁ A₀ W R hSubC hSubZ hSubM
      (W.earlier C hCC₀) hSz hCl hZl H' K' A x X (hX x hx)
  obtain ⟨γ,hγ,hTimes,hRTimes⟩:=hPhysicalProjection δ hO
  have hC0:γ 0∈C:=by
    change (0:I)∈γ⁻¹'C
    rw[←hTimes C hCC₁]
    exact h0
  have hC1:γ 1∈C:=by
    change (1:I)∈γ⁻¹'C
    rw[←hTimes C hCC₁]
    exact h1
  have hOut':∀t∈Ioo (0:I) 1,γ t∉C:=by
    intro t ht
    change t∉γ⁻¹'C
    rw[←hTimes C hCC₁];exact hOut t ht
  have hNo':∀t,γ t∉M:=by
    intro t
    change t∉γ⁻¹'M
    rw[←hTimes M hMM];exact hNo t
  have hγY:∀t∈Ioo (0:I) 1,γ t∈V₀\C:=fun t ht=>⟨hSub (hγ t).1,hOut' t ht⟩
  have hγZ:∀st∈actualContactGaps (γ ⁻¹'Z),∀t∈Ioo (0:I) 1,literalGap γ st t∈V₁\Z:=by
    intro st hs t ht
    change γ (Icc.convexComb st.1 st.2 t)∈V₁\Z
    exact ⟨(hγ _).1,hs.2.2.2 _ (actual_contact_affine_mem_open hs.2.2.1 ht)⟩
  have hFY:∀st∈actualContactGaps (γ ⁻¹'Z),∀t∈Ioo (0:I) 1,F (literalGap γ st t)∈V₀\C:=by
    intro st hs t ht
    let τ:=Icc.convexComb st.1 st.2 t
    have hδout:δ τ∉A₁.H '' Z:=by
      change τ∉δ⁻¹'(A₁.H '' Z)
      rw[hTimes Z hZZ]
      exact (hγZ st hs t ht).2
    have hImage:R.G (δ τ)∉A₀.H '' C:=fun he=>hδout (hSz ▸ (show δ τ∈A₁.D∩R.G ⁻¹'(A₀.H '' C) from ⟨hδ τ,he⟩))
    refine ⟨hFM (hγ τ).1,?_⟩
    intro he
    have hRτ:τ∈(F∘γ)⁻¹'C:=he
    rw[←hRTimes C hCC₀] at hRτ
    exact hImage hRτ
  exact actual_reflect_physical_invariant_path (hVo.sdiff hCcompact.isClosed) (hUo.sdiff hZcompact.isClosed)
    H H' K K' E E' hJi hJi' hTi hTi' l u l₀ u₀ l' u' l₁ u₁ hL hU hL' hU' hF
    γ (fun t=>(hγ t).1) hC0 hC1 hNo' hOut' hγY hγZ hFY A₁ A₀ W R δ hδ
    (fun t=>(hγ t).2.1) (fun t=>(hγ t).2.2.1) (fun t=>(hγ t).2.2.2)
    (hTimes Z hZZ) x X hRep hFin hEach

end GeneralMultibrot.ActualALCompressedPhysicalInvariant
