/-
A free petal side remains free when measured in the nested
whole-tree ring. The actual three chosen inclusion lifts
compose on the SAME physical projection, and their lower-axis
coordinates compose exactly (without arbitrary integer shift).
-/
module
public import GeneralMultibrot.ActualDLFreeSideExtent
public import GeneralMultibrot.CanonicalActualLocalOrdinaryInverse

@[expose] public section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ExteriorWinding (exterior)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1550000

/-- A source physical free mark of the smaller petal transfers
to a genuine free mark of the intermediate whole-tree ring. -/
theorem actual_nested_free_mark_transfer {U K E T:Set ℂ}(hKE:K⊆E)
    (A:RingCoordinates U K)(B:RingCoordinates U E)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    {J:ℂ→ℂ}(Jm:MapsTo J (S B.h) (S A.h))(Je:∀z∈S B.h,A.P (J z)=B.P z)
    {x y:ℝ}(hJ:Tendsto J (𝓝[S B.h] (y:ℂ)) (𝓝 (x:ℂ)))
    (hFree:RA.axisPhase x∉closure (A.theta ''(T\K))):
    RB.axisPhase y∉closure (B.theta ''(T\E)):=by
  intro h
  obtain ⟨w,hw,hLim⟩:=mem_closure_iff_seq_limit.mp h
  choose z hz hθ using hw
  obtain ⟨ε,hε,G,Gc,G0,_,_,hG⟩:=actual_local_ordinary_mark_inverse B.exteriorPair
    (show U\E⊆Eᶜ from fun _ hz=>hz.2) B.chart.af RB y
  have hGlim:Tendsto G (𝓝 (RB.axisPhase y)) (𝓝 (y:ℂ)):=by
    have he:ContinuousAt G (RB.axisPhase y):=Gc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hε))
    rw [←G0];exact he.tendsto
  have hEv:∀ᶠ n:ℕ in atTop,G (w n)∈S B.h∧B.P (G (w n))=z n:=by
    filter_upwards [hLim.eventually (ball_mem_nhds _ hε)] with n hn
    have hE:w n∈exterior:=by rw [←hθ n];exact B.exteriorPair.theta_maps (hz n).2
    have h:=hG _ hn hE
    refine ⟨h.1,h.2.trans ?_⟩
    rw [←hθ n,B.exteriorPair.right _ (hz n).2]
  have hL:Tendsto (G∘w) atTop (𝓝[S B.h] (y:ℂ)):=
    tendsto_nhdsWithin_iff.mpr ⟨hGlim.comp hLim,hEv.mono fun _ hn=>hn.1⟩
  have hJlim:Tendsto (J∘G∘w) atTop (𝓝[S A.h] (x:ℂ)):=
    tendsto_nhdsWithin_iff.mpr ⟨hJ.comp hL,hEv.mono fun n hn=>Jm hn.1⟩
  have hPhase:= (actual_reflected_general_phase RA x).comp hJlim
  have hMem:∀ᶠ n:ℕ in atTop,((A.theta∘A.P)∘J∘G∘w) n∈A.theta '' (T\K):=by
    filter_upwards [hEv] with n hn
    change A.theta (A.P (J (G (w n))))∈_
    rw [Je _ hn.1,hn.2]
    exact mem_image_of_mem A.theta ⟨(hz n).1,fun hk=>(hz n).2 (hKE hk)⟩
  exact hFree (isClosed_closure.mem_of_tendsto hPhase (hMem.mono fun _ hn=>subset_closure hn))

/-- Exact composition law for actual reflected free-side marks
when the full inclusion is the literal composition of the two
nested physical inclusions. -/
theorem actual_nested_free_mark_compose {h k l:ℝ}(hl:0<l)
    {J₁ J₂:ℂ→ℂ}(J₁m:MapsTo J₁ (S k) (S h))(J₂m:MapsTo J₂ (S l) (S k))
    (Ji:InjOn (J₁∘J₂) (S l))
    {x y z w:ℝ}
    (h₁:Tendsto J₁ (𝓝[S k] (y:ℂ)) (𝓝 (x:ℂ)))
    (h₂:Tendsto J₂ (𝓝[S l] (z:ℂ)) (𝓝 (y:ℂ)))
    (hInv:Tendsto (invFunOn (J₁∘J₂) (S l)) (𝓝[S h] (x:ℂ)) (𝓝 (w:ℂ))):
    z=w:=by
  have hJ₂:Tendsto J₂ (𝓝[S l] (z:ℂ)) (𝓝[S k] (y:ℂ)):=
    tendsto_nhdsWithin_iff.mpr ⟨h₂,eventually_mem_nhdsWithin.mono J₂m⟩
  have hJ:Tendsto (J₁∘J₂) (𝓝[S l] (z:ℂ)) (𝓝[S h] (x:ℂ)):=
    tendsto_nhdsWithin_iff.mpr ⟨h₁.comp hJ₂,eventually_mem_nhdsWithin.mono (J₁m.comp J₂m)⟩
  have hR:=hInv.comp (hJ.comp (actual_lower_strip_radial_tendsto hl z))
  have hL:Tendsto (vert z) (𝓝[>] (0:ℝ)) (𝓝 (z:ℂ)):=
    (actual_lower_strip_radial_tendsto hl z).mono_right nhdsWithin_le_nhds
  have he:((invFunOn (J₁∘J₂) (S l))∘(J₁∘J₂)∘vert z)=ᶠ[𝓝[>] (0:ℝ)] vert z:=by
    filter_upwards [Ioo_mem_nhdsGT hl] with t ht
    exact Ji.leftInvOn_invFunOn (vert_mem ht)
  exact Complex.ofReal_injective (tendsto_nhds_unique hL (hR.congr' he))

/-- The exact physical composition of two chosen degree-one nested
inclusion lifts is again the whole physical preimage inclusion.
This fixes the deck throughout the larger three-ring chart. -/
theorem actual_nested_inclusion_composition {U K E T:Set ℂ}(hET:E⊆T)
    (A:RingCoordinates U K)(B:RingCoordinates U E)(C:RingCoordinates U T)
    {J₁ J₂:ℂ→ℂ}(J₁d:DifferentiableOn ℂ J₁ (S B.h))(J₂d:DifferentiableOn ℂ J₂ (S C.h))
    (J₁m:MapsTo J₁ (S B.h) (S A.h))(J₂m:MapsTo J₂ (S C.h) (S B.h))
    (J₁i:InjOn J₁ (S B.h))(J₂i:InjOn J₂ (S C.h))
    (J₁e:∀z∈S B.h,A.P (J₁ z)=B.P z)(J₂e:∀z∈S C.h,B.P (J₂ z)=C.P z)
    (J₁p:∀z∈S B.h,J₁ (z+1)=J₁ z+1)(J₂p:∀z∈S C.h,J₂ (z+1)=J₂ z+1)
    (J₁Im:J₁ '' S B.h=S A.h∩(A.P ⁻¹'E)ᶜ)
    (J₂Im:J₂ '' S C.h=S B.h∩(B.P ⁻¹'T)ᶜ):
    DifferentiableOn ℂ (J₁∘J₂) (S C.h)∧MapsTo (J₁∘J₂) (S C.h) (S A.h)∧
      InjOn (J₁∘J₂) (S C.h)∧(∀z∈S C.h,A.P ((J₁∘J₂) z)=C.P z)∧
      (∀z∈S C.h,(J₁∘J₂) (z+1)=(J₁∘J₂) z+1)∧
      (J₁∘J₂) '' S C.h=S A.h∩(A.P ⁻¹'T)ᶜ:=by
  have he:∀z∈S C.h,A.P ((J₁∘J₂) z)=C.P z:=fun z hz=>
    (J₁e _ (J₂m hz)).trans (J₂e _ hz)
  refine ⟨J₁d.comp J₂d J₂m,J₁m.comp J₂m,J₁i.comp J₂i J₂m,he,?_ ,subset_antisymm ?_ ?_⟩
  · intro z hz
    change J₁ (J₂ (z+1))=J₁ (J₂ z)+1
    rw [J₂p _ hz,J₁p _ (J₂m hz)]
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨J₁m (J₂m hz),by change A.P ((J₁∘J₂) z)∉T;rw [he _ hz];exact (C.chart.af.maps hz).2⟩
  · intro z hz
    have hz':z∈J₁ '' S B.h:=J₁Im.symm ▸ ⟨hz.1,fun h=>hz.2 (hET h)⟩
    obtain ⟨w,hw,rfl⟩:=hz'
    have hw':w∈J₂ '' S C.h:=by
      rw [J₂Im]
      refine ⟨hw,fun h=>hz.2 ?_⟩
      change A.P (J₁ w)∈T
      rw [J₁e _ hw]
      exact h
    obtain ⟨v,hv,rfl⟩:=hw'
    exact ⟨v,hv,rfl⟩

/-- Whole source-local side, exact intermediate global-tree side,
and exact full-return-side mark correspondence. -/
theorem actual_nested_free_side_two_transitions {U K E T:Set ℂ}
    (hU:IsOpen U)(hEc:IsCompact E)(hTc:IsCompact T)(hTU:T⊆U)(hKE:K⊆E)(hET:E⊆T)
    (A:RingCoordinates U K)(B:RingCoordinates U E)(C:RingCoordinates U T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    {J₁ J₂:ℂ→ℂ}(J₁d:DifferentiableOn ℂ J₁ (S B.h))(J₂d:DifferentiableOn ℂ J₂ (S C.h))
    (J₁m:MapsTo J₁ (S B.h) (S A.h))(J₂m:MapsTo J₂ (S C.h) (S B.h))
    (J₁i:InjOn J₁ (S B.h))(J₂i:InjOn J₂ (S C.h))
    (J₁e:∀z∈S B.h,A.P (J₁ z)=B.P z)(J₂e:∀z∈S C.h,B.P (J₂ z)=C.P z)
    (J₁p:∀z∈S B.h,J₁ (z+1)=J₁ z+1)(J₂p:∀z∈S C.h,J₂ (z+1)=J₂ z+1)
    (J₁Im:J₁ '' S B.h=S A.h∩(A.P ⁻¹'E)ᶜ)
    (J₂Im:J₂ '' S C.h=S B.h∩(B.P ⁻¹'T)ᶜ)
    {a c:ℝ}(hac:a<c)(hSpan:c≤a+1)
    (hFree:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (T\K))):
    ∃b₁ b₂ b₀:ℝ→ℝ,∃u v:ℝ,u<v∧v≤u+1∧
      ContinuousOn b₁ (Ioo a c)∧StrictMonoOn b₁ (Ioo a c)∧b₁ '' Ioo a c=Ioo u v∧
      ContinuousOn b₂ (Ioo u v)∧StrictMonoOn b₂ (Ioo u v)∧
      (∀x∈Ioo a c,b₂ (b₁ x)=b₀ x)∧
      (∀y∈Ioo u v,RB.axisPhase y∉closure (B.theta '' (T\E)))∧
      (∀x∈Ioo a c,Tendsto (invFunOn J₁ (S B.h)) (𝓝[S A.h] (x:ℂ)) (𝓝 (b₁ x:ℂ))∧
        Tendsto J₁ (𝓝[S B.h] (b₁ x:ℂ)) (𝓝 (x:ℂ)))∧
      (∀y∈Ioo u v,Tendsto (invFunOn J₂ (S C.h)) (𝓝[S B.h] (y:ℂ)) (𝓝 (b₂ y:ℂ))∧
        Tendsto J₂ (𝓝[S C.h] (b₂ y:ℂ)) (𝓝 (y:ℂ)))∧
      (∀x∈Ioo a c,Tendsto (invFunOn (J₁∘J₂) (S C.h)) (𝓝[S A.h] (x:ℂ)) (𝓝 (b₀ x:ℂ))∧
        Tendsto (J₁∘J₂) (𝓝[S C.h] (b₀ x:ℂ)) (𝓝 (x:ℂ))):=by
  have hFree₁:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (E\K)):=fun x hx h=>
    hFree x hx (closure_mono (image_mono (sdiff_subset_sdiff_left hET)) h)
  obtain ⟨b₁,u,v,bc₁,bm₁,huv,hvu,hIm₁,hb₁⟩:=actual_nested_free_side_full_extent hU hEc (hET.trans hTU)
    hKE A B RA J₁d J₁i J₁e J₁p J₁Im hac hSpan hFree₁
  have hFree₂:∀y∈Ioo u v,RB.axisPhase y∉closure (B.theta '' (T\E)):=by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=show y∈b₁ '' Ioo a c from hIm₁.symm ▸ hy
    exact actual_nested_free_mark_transfer hKE A B RA RB J₁m J₁e (hb₁ x hx).2 (hFree x hx)
  obtain ⟨b₂,bc₂,bm₂,hb₂⟩:=actual_nested_free_side_transition hU hTc hTU hET B C RB
    J₂d J₂i J₂e J₂Im huv hFree₂
  obtain ⟨J₀d,J₀m,J₀i,J₀e,J₀p,J₀Im⟩:=actual_nested_inclusion_composition hET A B C
    J₁d J₂d J₁m J₂m J₁i J₂i J₁e J₂e J₁p J₂p J₁Im J₂Im
  obtain ⟨b₀,_,_,hb₀⟩:=actual_nested_free_side_transition hU hTc hTU (hKE.trans hET)
    A C RA J₀d J₀i J₀e J₀Im hac hFree
  refine ⟨b₁,b₂,b₀,u,v,huv,hvu,bc₁,bm₁,hIm₁,bc₂,bm₂,?_ ,hFree₂,hb₁,hb₂,hb₀⟩
  intro x hx
  have hy:b₁ x∈Ioo u v:=hIm₁ ▸ mem_image_of_mem b₁ hx
  exact actual_nested_free_mark_compose C.chart.af.h_pos J₁m J₂m J₀i
    (hb₁ x hx).2 (hb₂ _ hy).2 (hb₀ x hx).1

end GeneralMultibrot.ActualDLRealAttachment
