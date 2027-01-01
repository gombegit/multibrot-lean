/- Every genuine lifted standard physical line has the
literal completed HP crosscut obtained by pinning its
actual proper Arc at one point on that line. The complete
lifted trace is proved by the actual locally finite
disjoint lifted-line family and physical injectivity of
each line. No unprovided prime-end regularity.
Recovered source awaiting fresh verification. -/
module
public import GeneralMultibrot.ActualALHPProperArcPath
public import GeneralMultibrot.PrimitiveLiftedLines
public import Mathlib.Topology.LocallyFinite

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualStripStandardAvoidance
open GeneralMultibrot.PrimitiveLiftedLines GeneralMultibrot.PrimitiveLineSimultaneous
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3500000

variable {ι κ:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(base:ι)

def actualPlaneProjection (z:ℂ):Y:=
  ⟨P base (actual_plane_canonical_strip (H.pos base) z),
    (H.af base).maps (actual_plane_canonical_strip (H.pos base) z).2⟩

theorem actual_AL_plane_HP_projection (z:upperHP):
    ((actualPlaneProjection H base) ((actual_AL_plane_HP_homeomorph (H.pos base)).symm z):ℂ)=
      physicalHP (P base) (h base) z:=by
  change P base ((actual_plane_canonical_strip (H.pos base))
    ((actual_plane_canonical_strip (H.pos base)).symm ((actual_AL_strip_HP_homeomorph (H.pos base)).symm z)))=_
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem actual_AL_pin_standard_HP_trace
    (ℓ:κ→ℝ→Y)(hℓ:∀i,IsClosedEmbedding (ℓ i))
    (e:LiftIndex (actualPlaneProjection H base) ℓ→(ℂ≃ₜℂ))
    (hProj:∀a (t:ℝ),actualPlaneProjection H base (e a (t:ℂ))=ℓ a.1 t)
    (hDis:∀a b,a≠b→Disjoint (line e a) (line e b))(hLF:LocallyFinite (line e))
    (hUnion:(⋃a,line e a)=(actualPlaneProjection H base) ⁻¹' (⋃i,range (ℓ i)))
    (a:LiftIndex (actualPlaneProjection H base) ℓ)
    (D:Arc P h)(α:ProperIdealPath (h D.e) 0 (h D.e) univ D.J)
    (hTrace:(P D.e∘α.path) '' Ioo (0:I) 1=Subtype.val '' range (ℓ a.1)):
    ∃U U',∃L:Lift (P D.e) (P base) (h D.e) (h base) U U',
      ∃v:ℝ,∃γ:Path (hpEndMark H L (α.path 0).re:ℂ) (hpEndMark H (D.L.symm.trans L) v:ℂ),
      ∃hγ:∀t∈Ioo (0:I) 1,γ t∈upperHP,
      (∀t∈Ioo (0:I) 1,physicalHP (P base) (h base) (γ t)=P D.e (α.path t))∧
      range (fun t:Ioo (0:I) 1=>(actual_AL_plane_HP_homeomorph (H.pos base)).symm
        ⟨γ t,hγ t t.2⟩)=line e a:=by
  classical
  let G:=actual_AL_plane_HP_homeomorph (H.pos base)
  let K:=actual_plane_canonical_strip (H.pos base)
  let w:=K (e a 0)
  have hp: P base w=(ℓ a.1 0:ℂ):=by
    change (actualPlaneProjection H base (e a 0):ℂ)=_
    simpa only [Complex.ofReal_zero] using congrArg Subtype.val (hProj a 0)
  have hHit:(ℓ a.1 0:ℂ)∈(P D.e∘α.path) '' Ioo (0:I) 1:=hTrace.symm ▸ mem_image_of_mem _ (mem_range_self _)
  obtain ⟨t₀,ht₀,he⟩:=hHit
  have hP:P D.e (α.path t₀)=P base w:=he.trans hp.symm
  obtain ⟨U,U',L,hU⟩:=(H.af D.e).exists_lift (H.af base) (α.interior _ ht₀) w.2 hP
  obtain ⟨v,γ,hγ,hγU,hγPhys⟩:=actual_AL_proper_arc_HP_path H D L α
  let f:Ioo (0:I) 1→ℂ:=fun t=>G.symm ⟨γ t,hγ t t.2⟩
  have hc:Continuous f:=G.symm.continuous.comp (show Continuous (fun t:Ioo (0:I) 1=> (⟨γ t,hγ t t.2⟩:upperHP)) from
      (γ.continuous.comp continuous_subtypeVal).subtype_mk _)
  have hPproj(t:Ioo (0:I) 1):((actualPlaneProjection H base) (f t):ℂ)=P D.e (α.path t):=
    (actual_AL_plane_HP_projection H base ⟨γ t,hγ t t.2⟩).trans (hγPhys t t.2)
  have hAll:range f⊆⋃b,line e b:=by
    rw [hUnion]
    rintro _ ⟨t,rfl⟩
    have he:(P D.e∘α.path) t∈Subtype.val '' range (ℓ a.1):=hTrace ▸ mem_image_of_mem _ t.2
    obtain ⟨z,hz,he⟩:=he
    exact mem_iUnion.2 ⟨a.1,by rwa [show actualPlaneProjection H base (f t)=z from Subtype.ext (hPproj t |>.trans he.symm)]⟩
  have hPin:f ⟨t₀,ht₀⟩=e a 0:=by
    apply G.injective
    unfold f
    rw [G.apply_symm_apply]
    apply Subtype.ext
    change γ t₀=se (h base) (K (e a 0))
    rw [hγU t₀ ht₀,hU]
  have :PreconnectedSpace (Ioo (0:I) 1):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hConn:IsPreconnected (range f):=isPreconnected_range hc
  let Other:=⋃b:{b:LiftIndex (actualPlaneProjection H base) ℓ//b≠a},line e b
  have hClosed:IsClosed Other:=(hLF.comp_injective Subtype.val_injective).isClosed_iUnion (fun b=>line_closed e b)
  have hSplit:range f⊆line e a∪Other:=by
    intro z hz
    obtain ⟨b,hb⟩:=mem_iUnion.mp (hAll hz)
    by_cases he:b=a
    · exact Or.inl (he ▸ hb)
    · exact Or.inr (mem_iUnion.2 ⟨⟨b,he⟩,hb⟩)
  have hMeet:(range f∩line e a).Nonempty:=⟨e a 0,⟨⟨t₀,ht₀⟩,hPin⟩,by rw [line_eq_range];exact ⟨0,by simp⟩⟩
  have hSub:range f⊆line e a:=by
    intro z hz
    by_contra he
    have hOther:z∈Other:=(hSplit hz).resolve_left he
    obtain ⟨x,hx,hxa,hxb⟩:=isPreconnected_closed_iff.mp hConn (line e a) Other
      (line_closed e a) hClosed hSplit hMeet ⟨z,hz,hOther⟩
    obtain ⟨b,hb⟩:=mem_iUnion.mp hxb
    exact disjoint_left.1 (hDis a b b.2.symm) hxa hb
  have hEq:range f=line e a:=by
    apply subset_antisymm hSub
    intro z hz
    rw [line_eq_range] at hz
    obtain ⟨s,rfl⟩:=hz
    have he:(ℓ a.1 s:ℂ)∈(P D.e∘α.path) '' Ioo (0:I) 1:=hTrace.symm ▸ mem_image_of_mem _ (mem_range_self s)
    obtain ⟨t,ht,he⟩:=he
    obtain ⟨r,hr⟩:=(show f ⟨t,ht⟩∈range (fun s:ℝ=>e a (s:ℂ)) from
      (line_eq_range e a) ▸ hSub (Set.mem_range_self (f:=f) ⟨t,ht⟩))
    have hE:ℓ a.1 r=ℓ a.1 s:=by
      apply Subtype.ext
      change e a (r:ℂ)=f ⟨t,ht⟩ at hr
      rw [←hProj a r,hr]
      exact (hPproj ⟨t,ht⟩).trans he
    have hr':r=s:=(hℓ a.1).injective hE
    exact ⟨⟨t,ht⟩,hr.symm.trans (by rw [hr'])⟩
  exact ⟨U,U',L,v,γ,hγ,hγPhys,hEq⟩

end GeneralMultibrot.ActualALMeasuredSelection
