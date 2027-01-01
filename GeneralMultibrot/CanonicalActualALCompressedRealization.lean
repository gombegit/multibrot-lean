/-
Private all-degree Multibrot AL3.0. Compress the entire actual
invariant realization path into the genuine embedded PL
restriction, without modifying any true coarse/fine contact
time, cusp avoidance, marked class or actual successor
image. The earlier projection and proper return need not be
globally one-to-one; only true exact compact inverse sets
and the fixed-open-neighborhood compression are used.
-/
module
public import GeneralMultibrot.CanonicalActualCompressionContact
public import GeneralMultibrot.ActualALPLRestrictionEmbedding

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualFixedTailHomotopy
open GeneralMultibrot.CanonicalActualCompressionContact
open GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualNestedTimePieceGapTransport
noncomputable section
namespace GeneralMultibrot.CanonicalActualALCompressedRealization
set_option maxHeartbeats 2500000

/-- True physical invariant-class realization inside an arbitrary
specified open neighborhood of the entire source compact core.
The original complete fine gap census and marked side classes
are preserved, including all exact proper-map successor images.
This is the actual topology compression step of AL3.0.
-/
theorem actual_AL_realization_in_core_neighborhood
    {ι κ:Type*}{P:ι→ℂ→ℂ}{h:ι→ℝ}{Q:κ→ℂ→ℂ}{k:κ→ℝ}
    {N:ι→Filter ℂ}{N':κ→Filter ℂ}{b b':ℕ}
    (l u:ι→Fin b→ℝ)(l' u':κ→Fin b'→ℝ)
    {Y₁ Y₀ K₁ K₀:Set ℂ}(B₁:FilledEnd Y₁ K₁)(B₀:FilledEnd Y₀ K₀)
    (W:NestedInclusion B₁ B₀){F:ℂ→ℂ}{d:ℕ}(S:MarkedReturn B₁ B₀ F d)
    {C Z Cusp T O:Set ℂ}(hC:C⊆B₁.C)(hZ:Z⊆B₁.C)(hCusp:Cusp⊆B₁.C)
    (hWc:B₁.D∩W.G ⁻¹'T=C)(hSz:B₁.D∩S.G ⁻¹'T=Z)
    (hTclosed:IsClosed T)(hZclosed:IsClosed Z)
    (H:Sys (B₀.D\T) N P h)(K:Sys (B₁.D\Z) N' Q k)
    (A:InjectiveDiskCompression B₁.D B₁.C O)
    (x:IntrinsicClass P h b)(X:Finset (IntrinsicClass P h b))
    (hx:ActualALRealizes (P:=P) (h:=h) (Q:=Q) (k:=k) l u l' u' B₁ B₀ W S C Z Cusp x X):
    ∃δ:C(I,ℂ),∃hδ:∀t,δ t∈B₁.D,
      (∀t,δ t∈O)∧δ 0∈C∧δ 1∈C∧(∀t∈Ioo (0:I) 1,δ t∉C)∧(∀t,δ t∉Cusp)∧
      actualIntrinsicPathRep (P:=P) (h:=h) l u x (actual_nested_path B₁ B₀ W δ hδ)∧
      {st:I×I|st∈actualContactGaps (δ ⁻¹'Z)∧
        ¬actualSideTrivialRep (P:=Q) (h:=k) l' u' (literalGap δ st)}.Finite∧
      ∀st∈actualContactGaps (δ ⁻¹'Z),
        actualTrivialOrHopRep (P:=Q) (h:=k) l' u' (literalGap δ st)∨
        ∃c∈X,actualIntrinsicPathRep (P:=P) (h:=h) l u c
          (actualReturnPath B₁ B₀ S (literalGap δ st) (fun t=>hδ (Icc.convexComb st.1 st.2 t))):=by
  classical
  obtain ⟨γ,hγ,h0,h1,hIn,hNo,hRep,hFin,hEach⟩:=hx
  let δ:=compressedPath A γ hγ
  have hδ:∀t,δ t∈B₁.D:=fun t=>compression_path_mem A γ hγ 1 t
  have hO:∀t,δ t∈O:=fun t=>A.final ⟨γ t,hγ t⟩
  have hContact:δ ⁻¹'Z=γ ⁻¹'Z:=actual_compression_contact_preimage A hZ γ hγ
  have hCo:∀s t:I,compressedPathHomotopy A γ hγ (s,t)∈C↔γ t∈C:=
    actual_compression_contact_iff A hC γ hγ
  have hNoC:∀s t:I,compressedPathHomotopy A γ hγ (s,t)∉Cusp:=
    fun s t h=>hNo t ((actual_compression_contact_iff A hCusp γ hγ s t).mp h)
  have hWmap(z:ℂ)(hz:z∈B₁.D)(hn:z∉C):W.G z∈B₀.D\T:=by
    refine ⟨W.maps hz,?_⟩
    exact fun he=>hn (hWc ▸ (show z∈B₁.D∩W.G ⁻¹'T from ⟨hz,he⟩))
  have hSmap(z:ℂ)(hz:z∈B₁.D)(hn:z∉Z):S.G z∈B₀.D\T:=by
    refine ⟨S.maps hz,?_⟩
    exact fun he=>hn (hSz ▸ (show z∈B₁.D∩S.G ⁻¹'T from ⟨hz,he⟩))
  have hYO:IsOpen (B₀.D\T):=B₀.Dopen.sdiff hTclosed
  have hYF:IsOpen (B₁.D\Z):=B₁.Dopen.sdiff hZclosed
  obtain ⟨HW,hHW,hHW0,hHW1,hHWfix⟩:=actual_compression_mapped_homotopy A γ hγ
    (hC h0) (hC h1) W.diff.continuousOn
  have hHWmap:∀s:I,∀t∈Ioo (0:I) 1,HW (s,t)∈B₀.D\T:=by
    intro s t ht
    rw [hHW]
    exact hWmap _ (compression_path_mem A γ hγ s t) (fun he=>hIn t ht ((hCo s t).mp he))
  have hRep':actualIntrinsicPathRep (P:=P) (h:=h) l u x (actual_nested_path B₁ B₀ W δ hδ):=
    actual_intrinsic_rep_fixed_tail_homotopy H hYO l u x _ _ HW hHW0 hHW1 hHWmap hHWfix hRep
  have hGapHom(st:I×I)(hst:st∈actualContactGaps (γ ⁻¹'Z)):
      ∃J:C(I×I,ℂ),
        (∀s t,J (s,t)=compressedPathHomotopy A (literalGap γ st)
          (fun r=>hγ (Icc.convexComb st.1 st.2 r)) (s,t))∧
        (∀t,J (0,t)=literalGap γ st t)∧
        (∀t,J (1,t)=literalGap δ st t)∧
        (∀s:I,∀t∈Ioo (0:I) 1,J (s,t)∈B₁.D\Z)∧
        ∃ε>0,∀s t:I,((t:ℝ)<ε∨1-ε<(t:ℝ))→J (s,t)=J (0,t):=by
    have hL:literalGap γ st 0∈Z:=by simpa [literalGap,actualContactSubpath] using hst.1
    have hR:literalGap γ st 1∈Z:=by simpa [literalGap,actualContactSubpath] using hst.2.1
    let g:=literalGap γ st
    have hg:∀t,g t∈B₁.D:=fun t=>hγ (Icc.convexComb st.1 st.2 t)
    obtain ⟨J,hJ,hJ0,hJ1,hFix⟩:=actual_compression_mapped_homotopy A g hg (hZ hL) (hZ hR)
      (G:=id) continuous_id.continuousOn
    refine ⟨J,hJ,hJ0,?_,?_,hFix⟩
    · intro t
      rw [actual_compression_affine_gap A γ hγ st]
      exact hJ1 _
    · intro s t ht
      rw [hJ]
      refine ⟨compression_path_mem A g hg s t,?_⟩
      intro hc
      have hx:γ (Icc.convexComb st.1 st.2 t)∈Z:=
        (actual_compression_contact_iff A hZ g hg s t).mp hc
      exact hst.2.2.2 _ (actual_contact_affine_mem_open hst.2.2.1 ht) hx
  have hFin':{st:I×I|st∈actualContactGaps (δ ⁻¹'Z)∧
      ¬actualSideTrivialRep (P:=Q) (h:=k) l' u' (literalGap δ st)}.Finite:=by
    apply hFin.subset
    intro st hst
    have hold:st∈actualContactGaps (γ ⁻¹'Z):=hContact ▸ hst.1
    refine ⟨hold,?_⟩
    intro he
    obtain ⟨J,hJ,hJ0,hJ1,hJmap,hFix⟩:=hGapHom st hold
    exact hst.2 (actual_trivial_side_fixed_tail_homotopy K hYF l' u' _ _ J hJ0 hJ1 hJmap hFix he)
  refine ⟨δ,hδ,hO,(hCo 1 0).mpr h0,(hCo 1 1).mpr h1,
    fun t ht he=>hIn t ht ((hCo 1 t).mp he),hNoC 1,hRep',hFin',?_⟩
  intro st hst
  have hold:st∈actualContactGaps (γ ⁻¹'Z):=hContact ▸ hst
  obtain ⟨J,hJ,hJ0,hJ1,hJmap,hJfix⟩:=hGapHom st hold
  rcases hEach st hold with ht|⟨a,ha,hImage⟩
  · exact Or.inl (actual_trivial_hop_fixed_tail_homotopy K hYF l' u' _ _ J hJ0 hJ1 hJmap hJfix ht)
  · have hjm : ∀ q : I × I,J q∈B₁.D:=by
      rintro ⟨s,t⟩
      rw [hJ]
      exact compression_path_mem A (literalGap γ st) (fun t=>hγ (Icc.convexComb st.1 st.2 t)) s t
    let L:C(I×I,ℂ):=⟨S.G∘J,S.diff.continuousOn.comp_continuous J.continuous hjm⟩
    have hL0(t:I):L (0,t)=actualReturnPath B₁ B₀ S (literalGap γ st)
        (fun r=>hγ (Icc.convexComb st.1 st.2 r)) t:=congrArg S.G (hJ0 t)
    have hL1(t:I):L (1,t)=actualReturnPath B₁ B₀ S (literalGap δ st)
        (fun r=>hδ (Icc.convexComb st.1 st.2 r)) t:=congrArg S.G (hJ1 t)
    have hLm:∀s:I,∀t∈Ioo (0:I) 1,L (s,t)∈B₀.D\T:=
      fun s t ht=>hSmap _ (hJmap s t ht).1 (hJmap s t ht).2
    obtain ⟨ε,hε,hJf⟩:=hJfix
    have hLf:∃ε>0,∀s t:I,((t:ℝ)<ε∨1-ε<(t:ℝ))→L (s,t)=L (0,t):=
      ⟨ε,hε,fun s t ht=>congrArg S.G (hJf s t ht)⟩
    exact Or.inr ⟨a,ha,actual_intrinsic_rep_fixed_tail_homotopy H hYO l u a _ _ L hL0 hL1 hLm hLf hImage⟩

end GeneralMultibrot.CanonicalActualALCompressedRealization
