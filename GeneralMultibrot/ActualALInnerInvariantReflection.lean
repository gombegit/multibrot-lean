/- Actual restriction of the finite physical invariant relation
to the inner marked system. A literal gap's first point is
inside the genuine ambient disk, so no complete lower-lower
representative of it can begin at the outer ideal end. This
proves reflection of the trivial/hop alternatives and of the
finite non-side-trivial census, not just reflection of classes.
Reconstructed source pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALInnerClassDictionary
public import GeneralMultibrot.ActualALPhysicalInvariantTransport

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualIntrinsicEndIndices GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualALPhysicalInvariantTransport
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3400000

/-- Any complete continuous physical curve with a proper lift
beginning at the true exterior end of a bounded disk cannot
have its initial point inside that disk. -/
theorem actual_outer_proper_start_not_mem {Y U:Set ℂ}(hU:IsOpen U)
    {P:ℂ→ℂ}{h f:ℝ}(A:AF Y (outerF U) P h)
    {J K:Set ℝ}(β:ProperIdealPath h 0 f J K)(γ:C(I,ℂ))
    (hPhys:∀t∈Ioo (0:I) 1,P (β.path t)=γ t):γ 0∉U:=by
  intro h0
  obtain ⟨C,hCc,hCi,hCU⟩:=exists_compact_subset hU h0
  have hCout:Cᶜ∈outerF U:=⟨C,hCU,hCc,subset_rfl⟩
  obtain ⟨ε,hε,hAvoid⟩:=A.low Cᶜ hCout
  let δ:Path (γ 0) (γ 1):=⟨γ,rfl,rfl⟩
  have hP:Tendsto (P∘(actualProperPath β).extend) (𝓝[>] (0:ℝ)) (𝓝 (γ 0)):=by
    have hp:=δ.continuous_extend.continuousAt.tendsto (x:=(0:ℝ))
    rw [Path.extend_zero] at hp
    refine (hp.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [Function.comp_apply,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (hPhys _ ht).symm
  have hLow:=actual_proper_lower_start_limit β
  have hIm:Tendsto (fun t=>((actualProperPath β).extend t).im) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have ht:=continuous_im.continuousAt.tendsto.comp (hLow.mono_right nhdsWithin_le_nhds)
    simpa [Function.comp_def] using ht
  have hBad:∀ᶠ t in 𝓝[>] (0:ℝ),False:=by
    filter_upwards [hLow.eventually self_mem_nhdsWithin,hIm.eventually (Iio_mem_nhds hε),
      hP.eventually (isOpen_interior.mem_nhds hCi)] with t ht ht' hIn
    exact hAvoid _ ht ht' (interior_subset hIn)
  exact hBad.exists.elim (fun _ h=>h)

variable {p b:ℕ}{U Y:Set ℂ}{K:Fin p→Set ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys Y (physicalF U K) P h)

include H in
theorem actual_full_hop_restrict_inner (hU:IsOpen U)
    (l u:Option (Fin p)→Fin b→ℝ){γ:C(I,ℂ)}(h0:γ 0∈U)
    (hRep:actualTrivialOrHopRep (P:=P) (h:=h) l u γ):
    actualTrivialOrHopRep (P:=fun i=>P (some i)) (h:=fun i=>h (some i))
      (fun i=>l (some i)) (fun i=>u (some i)) γ:=by
  obtain ⟨e,i,j,n,m,β,hx,hy,hPhys,hHop⟩:=hRep
  cases e with
  | none=>exact False.elim (actual_outer_proper_start_not_mem hU (H.af none) β γ hPhys h0)
  | some e=>exact ⟨e,i,j,n,m,β,hx,hy,hPhys,hHop⟩

include H in
theorem actual_full_side_trivial_restrict_inner (hU:IsOpen U)
    (l u:Option (Fin p)→Fin b→ℝ){γ:C(I,ℂ)}(h0:γ 0∈U)
    (hRep:actualSideTrivialRep (P:=P) (h:=h) l u γ):
    actualSideTrivialRep (P:=fun i=>P (some i)) (h:=fun i=>h (some i))
      (fun i=>l (some i)) (fun i=>u (some i)) γ:=by
  obtain ⟨e,i,n,β,hx,hy,hPhys⟩:=hRep
  cases e with
  | none=>exact False.elim (actual_outer_proper_start_not_mem hU (H.af none) β γ hPhys h0)
  | some e=>exact ⟨e,i,n,β,hx,hy,hPhys⟩

/-- Genuine finite inner class list with EXACT image the original
finite horizontal family. No list of all arbitrary windings is
introduced. -/
theorem actual_inner_finset_dictionary {p b:ℕ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (F:Finset (IntrinsicClass P h b))(hInner:∀x∈F,InnerMarkedClass x):
    ∃F':Finset (IntrinsicClass (fun i=>P (some i)) (fun i=>h (some i)) b),
      (∀y,pushInnerClass y∈F↔y∈F')∧
      (∀x∈F,∃y∈F',pushInnerClass y=x):=by
  classical
  have hEx:∀x:↥F,∃y:IntrinsicClass (fun i=>P (some i)) (fun i=>h (some i)) b,pushInnerClass y=x.val:=by
    intro x
    have hx:x.val∈{x|InnerMarkedClass x}:=hInner x.val x.property
    rw [←actual_inner_class_image] at hx
    exact hx
  choose s hs using hEx
  let F':=F.attach.image s
  have hMem:∀y,pushInnerClass y∈F↔y∈F':=by
    intro y
    constructor
    · intro hy
      have he:s ⟨pushInnerClass y,hy⟩=y:=push_inner_class_injective (hs _)
      exact Finset.mem_image.2 ⟨⟨pushInnerClass y,hy⟩,Finset.mem_attach _ _,he⟩
    · intro hy
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.1 hy
      rw [hs]
      exact x.property
  exact ⟨F',hMem,fun x hx=>⟨s ⟨x,hx⟩,(hMem _).1 (by rw [hs];exact hx),hs _⟩⟩

/-- Literal physical invariant realization is reflected into the
exact inner class dictionary, with its original same parameter
path and entire finite contact census. -/
theorem actual_AL_reflect_inner_physical_realization
    {p m b b':ℕ}{V Z₀:Set ℂ}{K':Fin m→Set ℂ}
    {P:Option (Fin p)→ℂ→ℂ}{Q:Option (Fin m)→ℂ→ℂ}
    {h:Option (Fin p)→ℝ}{k:Option (Fin m)→ℝ}
    (HS:Sys Z₀ (physicalF V K') Q k)(hV:IsOpen V)
    (l u:Option (Fin p)→Fin b→ℝ)(l' u':Option (Fin m)→Fin b'→ℝ)
    {f:ℂ→ℂ}(hf:ContinuousOn f V){C Obst Cusp:Set ℂ}
    (F:Finset (IntrinsicClass P h b))
    (F':Finset (IntrinsicClass (fun i=>P (some i)) (fun i=>h (some i)) b))
    (hDict:∀z∈F,∃z'∈F',pushInnerClass z'=z)
    {x:IntrinsicClass (fun i=>P (some i)) (fun i=>h (some i)) b}
    (hx:PhysicalALRealizes (P:=P) (h:=h) (Q:=Q) (k:=k) l u l' u' hf C Obst Cusp
      (pushInnerClass x) (F:Set _)):
    PhysicalALRealizes (P:=fun i=>P (some i)) (h:=fun i=>h (some i))
      (Q:=fun i=>Q (some i)) (k:=fun i=>k (some i))
      (fun i=>l (some i)) (fun i=>u (some i)) (fun i=>l' (some i)) (fun i=>u' (some i))
      hf C Obst Cusp x (F':Set _):=by
  obtain ⟨γ,hγ,h0,h1,hOut,hNo,hRep,hFin,hChoice⟩:=hx
  have hG(st:I×I):(literalGap γ st) 0∈V:=hγ (Icc.convexComb st.1 st.2 0)
  refine ⟨γ,hγ,h0,h1,hOut,hNo,(actual_inner_path_rep_iff l u x γ).2 hRep,?_,?_⟩
  · apply hFin.subset
    intro st hst
    exact ⟨hst.1,fun H=>hst.2 (actual_full_side_trivial_restrict_inner HS hV l' u' (hG st) H)⟩
  · intro st hst
    rcases hChoice st hst with h|⟨z,hz,hzRep⟩
    · exact Or.inl (actual_full_hop_restrict_inner HS hV l' u' (hG st) h)
    · obtain ⟨z',hz',he⟩:=hDict z hz
      refine Or.inr ⟨z',hz',(actual_inner_path_rep_iff l u z' _).2 ?_⟩
      rwa [he]

end GeneralMultibrot.ActualALMeasuredSelection
