/- Entire analytic wide oriented family compressed through one
actual embedded physical disk and then mapped to the SAME fixed
normalized model. Both orientations of one genuine class retain
equal physical traces. No QC comparison of widths and no
injectivity of the whole sewn projection are asserted.
Recovery source pending kernel check. -/
module
public import GeneralMultibrot.ActualALWideIntrinsicRepresentatives
public import GeneralMultibrot.ActualALLagMarkedClassDictionary
public import GeneralMultibrot.ActualALCompressedPhysicalInvariant
public import GeneralMultibrot.ActualALInnerSysRestriction

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualCompressionContact GeneralMultibrot.CanonicalActualFixedTailHomotopy
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualALReflectEmbeddedIntrinsic GeneralMultibrot.ActualALTopologicalClassDictionary
open GeneralMultibrot.ActualALTopologicalClassPath GeneralMultibrot.ActualALTopologicalEndTransport
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3600000

/-- Exact common compression, fixed endpoint tails and simple
disjoint-or-equal entire trace family. Both oriented analytic
classes are preserved, not one arbitrarily deduplicated label. -/
theorem actual_AL_simultaneous_compress_project_all_traces {ι κ:Type*}
    {Y K O V T:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}{b:ℕ}
    (A:FilledEnd Y K)(D:InjectiveDiskCompression A.D A.C O)
    (hQ:BijOn A.Q O V)(hT:T⊆A.C)(hTc:IsClosed T)
    (H:Sys (A.D\T) N P h)(l u:ι→Fin b→ℝ)
    (γ:κ→C(I,ℂ))(hγ:∀i t,γ i t∈A.D)
    (hEnds:∀i,γ i 0∈T∧γ i 1∈T)
    (hOut:∀i,∀t∈Ioo (0:I) 1,γ i t∉T)
    (hInj:∀i,InjOn (γ i) (Ioo (0:I) 1))
    (hDis:∀i j,Disjoint (γ i '' Ioo (0:I) 1) (γ j '' Ioo (0:I) 1)∨
      γ i '' Ioo (0:I) 1=γ j '' Ioo (0:I) 1):
    ∃δ ψ:κ→C(I,ℂ),
      (∀i,∀t,δ i t∈O∧δ i t∈A.D∧ψ i t=A.Q (δ i t)∧ψ i t∈V)∧
      (∀i,∀t,δ i t∈T↔γ i t∈T)∧
      (∀i,δ i 0=γ i 0∧δ i 1=γ i 1)∧
      (∀i,∀x:IntrinsicClass P h b,actualIntrinsicPathRep l u x (γ i)→actualIntrinsicPathRep l u x (δ i))∧
      (∀i,InjOn (ψ i) (Ioo (0:I) 1))∧
      ∀i j,Disjoint (ψ i '' Ioo (0:I) 1) (ψ j '' Ioo (0:I) 1)∨
        ψ i '' Ioo (0:I) 1=ψ j '' Ioo (0:I) 1:=by
  let δ:κ→C(I,ℂ):=fun i=>compressedPath D (γ i) (hγ i)
  have hδ(i:κ)(t:I):δ i t∈A.D:=compression_path_mem D (γ i) (hγ i) 1 t
  have hδO(i:κ)(t:I):δ i t∈O:=D.final ⟨γ i t,hγ i t⟩
  let ψ:κ→C(I,ℂ):=fun i=>⟨A.Q∘δ i,A.Qdiff.continuousOn.comp_continuous (δ i).continuous (hδ i)⟩
  have hContact(i:κ)(t:I):δ i t∈T↔γ i t∈T:=actual_compression_contact_iff D hT (γ i) (hγ i) 1 t
  have hFixed(i:κ)(t:I)(ht:γ i t∈T):δ i t=γ i t:=
    congrArg Subtype.val (D.eqOn 1 ⟨γ i t,hγ i t⟩ (D.coversK (hT ht)))
  have hRef(i j:κ)(s t:I)(he:ψ i s=ψ j t):γ i s=γ j t:=by
    have he':δ i s=δ j t:=hQ.injOn (hδO i s) (hδO j t) he
    have hSub:D.H (1,⟨γ i s,hγ i s⟩)=D.H (1,⟨γ j t,hγ j t⟩):=Subtype.ext he'
    exact congrArg Subtype.val (D.inj 1 hSub)
  have hFwd(i j:κ)(s t:I)(he:γ i s=γ j t):ψ i s=ψ j t:=by
    have hSub:(⟨γ i s,hγ i s⟩:A.D)=⟨γ j t,hγ j t⟩:=Subtype.ext he
    exact congrArg (fun z:A.D=>A.Q (D.H (1,z):ℂ)) hSub
  refine ⟨δ,ψ,fun i t=>⟨hδO i t,hδ i t,rfl,hQ.mapsTo (hδO i t)⟩,
    hContact,fun i=>⟨hFixed i 0 (hEnds i).1,hFixed i 1 (hEnds i).2⟩,?_,?_,?_⟩
  · intro i x hx
    let L:=compressedPathHomotopy D (γ i) (hγ i)
    have hLm:∀s:I,∀t∈Ioo (0:I) 1,L (s,t)∈A.D\T:=fun s t ht=>
      ⟨compression_path_mem D (γ i) (hγ i) s t,fun he=>
        hOut i t ht ((actual_compression_contact_iff D hT (γ i) (hγ i) s t).mp he)⟩
    obtain ⟨ε,hε,hF⟩:=actual_compression_fixed_tails D (γ i) (hγ i) (hT (hEnds i).1) (hT (hEnds i).2)
    have hFixed':∃ε>0,∀s t:I,((t:ℝ)<ε∨1-ε<(t:ℝ))→L (s,t)=L (0,t):=
      ⟨ε,hε,fun s t ht=>(hF s t ht).trans (compression_path_zero D (γ i) (hγ i) t).symm⟩
    exact actual_intrinsic_rep_fixed_tail_homotopy H (A.Dopen.sdiff hTc) l u x (γ i) (δ i) L
      (compression_path_zero D (γ i) (hγ i)) (fun _=>rfl) hLm hFixed' hx
  · intro i s hs t ht he
    exact hInj i hs ht (hRef i i s t he)
  · intro i j
    rcases hDis i j with hd|he
    · left
      rw [disjoint_left]
      rintro z ⟨s,hs,rfl⟩ ⟨t,ht,he'⟩
      exact disjoint_left.1 hd ⟨s,hs,rfl⟩ ⟨t,ht,hRef j i t s he'⟩
    · right
      ext z;constructor
      · rintro ⟨s,hs,rfl⟩
        obtain ⟨t,ht,ht'⟩:=show γ i s∈γ j '' Ioo (0:I) 1 from he ▸ mem_image_of_mem (γ i) hs
        exact ⟨t,ht,hFwd j i t s ht'⟩
      · rintro ⟨t,ht,rfl⟩
        obtain ⟨s,hs,hs'⟩:=show γ j t∈γ i '' Ioo (0:I) 1 from he.symm ▸ mem_image_of_mem (γ j) ht
        exact ⟨s,hs,hFwd i j s t hs'⟩

/-- Actual analytic wide family to the normalized model, on the
same marked end transports as the invariant realization reflection.
The model class set is the image of the true small-surface
preimage of F. The original analytic geodesic instances and all
compressed/model representatives retain their exact class. -/
theorem actual_AL_same_model_all_traces {ι:Type*}{Y K O V V':Set ℂ}
    (A:FilledEnd Y K)(D:InjectiveDiskCompression A.D A.C O)
    (hO:A.C⊆O)(hQ:BijOn A.Q O V)
    {K₀:ι→Set ℂ}(hKC:∀i,K₀ i⊆K)(hKc:IsCompact (⋃i,K₀ i))
    {P₀ P₁ P₂:ι→ℂ→ℂ}{h₀ h₁ h₂:ι→ℝ}
    (H₀:Sys (V\⋃i,K₀ i) (fun i=>𝓝ˢ (K₀ i)) P₀ h₀)
    (H₁:Sys (A.D\A.H '' (⋃i,K₀ i)) (fun i=>𝓝ˢ (A.H '' K₀ i)) P₁ h₁)
    {J:ℂ≃ₜℂ}(H₂:Sys (V'\⋃i,J '' K₀ i) (fun i=>𝓝ˢ (J '' K₀ i)) P₂ h₂)
    (j₀:ℂ→ℂ)(hj:InjOn j₀ V)(hjQ:∀z∈O,j₀ (A.Q z)=z)
    (E₁:∀i,EndTransport (P₀ i) (P₁ i) j₀ (h₀ i) (h₁ i))
    (E₂:∀i,TopologicalEndTransport (P₀ i) (P₂ i) J (h₀ i) (h₂ i))
    (hTi:∀i,InjOn (E₁ i).T (S (h₀ i)))(hTi':∀i,InjOn (E₂ i).T (S (h₀ i)))
    {b:ℕ}(l₀ u₀ l₁ u₁ l₂ u₂:ι→Fin b→ℝ)
    (hL₁:∀i j,(E₁ i).k (l₀ i j)=l₁ i j)(hU₁:∀i j,(E₁ i).k (u₀ i j)=u₁ i j)
    (hL₂:∀i j,(E₂ i).b (l₀ i j)=l₂ i j)(hU₂:∀i j,(E₂ i).b (u₀ i j)=u₂ i j)
    (hVo:IsOpen V)(hJV:MapsTo J V V')
    (F:Finset (IntrinsicClass P₁ h₁ b))
    (γ:↥F→C(I,ℂ))(hγ:∀i t,γ i t∈A.D)
    (hEnd:∀i,γ i 0∈A.H '' (⋃i,K₀ i)∧γ i 1∈A.H '' (⋃i,K₀ i))
    (hOut:∀i,∀t∈Ioo (0:I) 1,γ i t∉A.H '' (⋃i,K₀ i))
    (hRep:∀i,actualIntrinsicPathRep l₁ u₁ i.val (γ i))
    (hInj:∀i,InjOn (γ i) (Ioo (0:I) 1))
    (hDis:∀i j,Disjoint (γ i '' Ioo (0:I) 1) (γ j '' Ioo (0:I) 1)∨
      γ i '' Ioo (0:I) 1=γ j '' Ioo (0:I) 1):
    let e₁:=actualIntrinsicImage H₀ H₁ (fun i=>analyticTopologicalEndTransport (E₁ i))
      (fun i z hz w hw (_:P₀ i z=P₀ i w) he=>hTi i hz hw he)
    let e₂:=actualIntrinsicImage H₀ H₂ E₂
      (fun i z hz w hw (_:P₀ i z=P₀ i w) he=>hTi' i hz hw he)
    ∃c:↥F→IntrinsicClass P₀ h₀ b,∃δ ψ χ:↥F→C(I,ℂ),
      (∀i,e₁ (c i)=i.val)∧
      (∀i t,δ i t∈O∧δ i t∈A.D∧ψ i t=A.Q (δ i t)∧ψ i t∈V∧
        δ i t=j₀ (ψ i t)∧χ i t=J (ψ i t)∧χ i t∈V')∧
      (∀i,δ i 0=γ i 0∧δ i 1=γ i 1)∧
      (∀i,actualIntrinsicPathRep l₁ u₁ i.val (δ i))∧
      (∀i,actualIntrinsicPathRep l₀ u₀ (c i) (ψ i))∧
      (∀i,actualIntrinsicPathRep l₂ u₂ (e₂ (c i)) (χ i))∧
      (∀i,χ i 0∈⋃i,J '' K₀ i)∧(∀i,χ i 1∈⋃i,J '' K₀ i)∧
      (∀i t,t∈Ioo (0:I) 1→χ i t∈V'\⋃i,J '' K₀ i)∧
      (∀i,InjOn (χ i) (Ioo (0:I) 1))∧
      ∀i j,Disjoint (χ i '' Ioo (0:I) 1) (χ j '' Ioo (0:I) 1)∨
        χ i '' Ioo (0:I) 1=χ j '' Ioo (0:I) 1:=by
  intro e₁ e₂
  classical
  let U:=⋃i,K₀ i
  let Z:=A.H '' U
  have hUK:U⊆K:=iUnion_subset hKC
  have hZC:Z⊆A.C:=A.HC ▸ image_mono hUK
  have hZo:Z⊆O:=hZC.trans hO
  obtain ⟨δ,ψ,hδ,hContact,hEnds,hClass,hI,hDis'⟩:=
    actual_AL_simultaneous_compress_project_all_traces A D hQ hZC (hKc.image A.H.continuous).isClosed
      H₁ l₁ u₁ γ hγ hEnd hOut hInj hDis
  have hE(z:ℂ)(hz:z∈O):z∈Z↔A.Q z∈U:=by
    constructor
    · rintro ⟨w,hw,rfl⟩
      have he : A.Q (A.H w) = w := A.QH (A.KV (hUK hw))
      rwa [he]
    · intro hw
      have hZ:A.H (A.Q z)∈Z:=mem_image_of_mem _ hw
      have he:A.Q (A.H (A.Q z))=A.Q z:=A.QH (A.KV (hUK hw))
      exact (hQ.injOn (hZo hZ) hz he) ▸ hZ
  have hψ(i:↥F)(t:I)(ht:t∈Ioo (0:I) 1):ψ i t∈V\U:=by
    refine ⟨(hδ i t).2.2.2,?_⟩
    intro he
    exact hOut i t ht ((hContact i t).mp ((hE _ (hδ i t).1).mpr ((hδ i t).2.2.1 ▸ he)))
  have hD(i:↥F):actualIntrinsicPathRep l₁ u₁ i.val (δ i):=hClass i i.val (hRep i)
  have hReflect(i:↥F):∃x:IntrinsicClass P₀ h₀ b,e₁ x=i.val∧actualIntrinsicPathRep l₀ u₀ x (ψ i):=
    actual_reflect_embedded_intrinsic (hVo.sdiff hKc.isClosed) H₀ H₁ E₁ (hj.mono sdiff_subset)
      hTi l₀ u₀ l₁ u₁ hL₁ hU₁ (ψ i) (δ i) (hψ i)
      (fun t ht=>by rw [(hδ i t).2.2.1];exact hjQ _ (hδ i t).1) i.val (hD i)
  choose c hc hpc using hReflect
  let χ:↥F→C(I,ℂ):=fun i=>⟨J∘ψ i,J.continuous.comp (ψ i).continuous⟩
  have hUnion:J '' U=⋃i,J '' K₀ i:=by rw [image_iUnion]
  have hJ(z:ℂ):J z∈⋃i,J '' K₀ i↔z∈U:=by
    rw [←hUnion]
    exact ⟨fun ⟨w,hw,he⟩=>J.injective he ▸ hw,fun hz=>mem_image_of_mem J hz⟩
  have hEndψ(i:↥F)(t:I)(ht:γ i t∈Z):ψ i t∈U:=by
    rw [(hδ i t).2.2.1]
    exact (hE _ (hδ i t).1).mp ((hContact i t).mpr ht)
  refine ⟨c,δ,ψ,χ,hc,?_,hEnds,hD,hpc,?_,?_,?_,?_,?_,?_⟩
  · intro i t
    refine ⟨(hδ i t).1,(hδ i t).2.1,(hδ i t).2.2.1,(hδ i t).2.2.2,?_,rfl,
      hJV (hδ i t).2.2.2⟩
    rw [(hδ i t).2.2.1];exact (hjQ _ (hδ i t).1).symm
  · intro i
    exact actual_topological_path_class_image H₀ H₂ E₂ (fun s z hz w hw he ht=>hTi' s hz hw ht)
      l₀ u₀ l₂ u₂ hL₂ hU₂ (ψ i) (χ i) (fun _ _=>rfl) (c i) (hpc i)
  · intro i
    exact (hJ _).mpr (hEndψ i 0 (hEnd i).1)
  · intro i
    exact (hJ _).mpr (hEndψ i 1 (hEnd i).2)
  · intro i t ht
    exact ⟨hJV (hψ i t ht).1,fun he=>(hψ i t ht).2 ((hJ _).mp he)⟩
  · intro i t ht s hs he
    exact hI i ht hs (J.injective he)
  · intro i j
    rcases hDis' i j with hd|he
    · left
      rw [disjoint_left]
      rintro z ⟨s,hs,rfl⟩ ⟨t,ht,he'⟩
      exact disjoint_left.1 hd ⟨s,hs,rfl⟩ ⟨t,ht,J.injective he'⟩
    · right
      change (J∘ψ i) '' Ioo (0:I) 1=(J∘ψ j) '' Ioo (0:I) 1
      simpa only [image_image,Function.comp_def] using congrArg (Set.image (⇑J)) he

end GeneralMultibrot.ActualALMeasuredSelection
