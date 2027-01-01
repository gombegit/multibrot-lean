/-
Private general-degree Multibrot AL(S3). A canonical same-class
slide in true universal ideal coordinates projects to a genuine
proper homotopy of physical paths. Compact preimages cannot approach
either ideal boundary, even if no physical Julia-boundary point
extension exists. This supplies exactly the homotopy required by
the actual finite covering sheet transport.
-/
module
public import GeneralMultibrot.CanonicalProperIdealSlides
public import GeneralMultibrot.CanonicalCrossSurfaceFarMarking
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
noncomputable section
namespace GeneralMultibrot.CanonicalActualProperClassHomotopy
set_option maxHeartbeats 1800000
abbrev J:=Ioo (0:ℝ) 1

/-- The true universal-strip proper slide of two paths whose ends are
on the same genuine marked lines induces a proper physical homotopy.
The proof uses the actual compact-hole low filters at both ends;
there is no continuity assumption on the Julia boundary. -/
theorem actual_same_arc_proper_physical_homotopy {ι:Type*}{Y:Set ℂ}{K:ι→Set ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(HS:Sys Y (fun i=>𝓝ˢ (K i)) P h)
    (hKY:∀i,Disjoint (K i) Y)(a:Arc P h)
    (α β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J):
    ∃ F:I×J→Y,IsProperMap F∧(∀t:J,(F (0,t):ℂ)=P a.e (α.path ⟨t.1,t.2.1.le,t.2.2.le⟩))∧
      ∀t:J,(F (1,t):ℂ)=P a.e (β.path ⟨t.1,t.2.1.le,t.2.2.le⟩):=by
  obtain ⟨l,r,_,hJ⟩:=HS.Jv_Ioo a.L a.N
  have hJC:Convex ℝ a.J:=by rw [Arc.J,hJ];exact convex_Ioo _ _
  obtain ⟨H,hH0,hH1,hHi,hHlo,hHhi⟩:=proper_ideal_slide_homotopy convex_univ hJC α β
  let b:J→I:=fun t=>⟨t.1,t.2.1.le,t.2.2.le⟩
  let i:I×J→I×I:=Prod.map id b
  have hb:Topology.IsEmbedding b:=Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    (show Topology.IsEmbedding ((Subtype.val:I→ℝ)∘b) from Topology.IsEmbedding.subtypeVal)
  have hi:Topology.IsEmbedding i:=Topology.IsEmbedding.id.prodMap hb
  have hbInt(t:J):b t∈Ioo (0:I) 1:=t.2
  let F:I×J→Y:=fun q=>⟨P a.e (H (i q)),(HS.af a.e).maps (hHi _ _ (hbInt q.2))⟩
  have hHC:Continuous (fun q:I×J=>H (i q)):=H.continuous.comp hi.continuous
  have hFc:Continuous F:=((HS.af a.e).diff.continuousOn.comp_continuous hHC
    (fun q=>hHi _ _ (hbInt q.2))).subtype_mk _
  refine ⟨F,isProperMap_iff_isCompact_preimage.mpr ⟨hFc,?_⟩,
    fun t=>by change P a.e (H (0,b t))=_;rw [hH0],fun t=>by change P a.e (H (1,b t))=_;rw [hH1]⟩
  intro Z hZ
  let B:Set ℂ:=(Subtype.val :Y→ℂ) '' Z
  have hBc:IsCompact B:=hZ.image continuous_subtype_val
  have hBY:B⊆Y:=by rintro z ⟨v,hv,rfl⟩;exact v.2
  have hN(j:ι):Bᶜ∈𝓝ˢ (K j):=hBc.isClosed.isOpen_compl.mem_nhdsSet.mpr
    (fun z hz hzB=>disjoint_left.mp (hKY j) hz (hBY hzB))
  let A:Set (I×I):={q|q.2∈Ioo (0:I) 1∧P a.e (H q)∈B}
  have hEq:i '' (F ⁻¹' Z)=A:=by
    ext q;constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hbInt v.2,⟨F v,hv,rfl⟩⟩
    · rintro ⟨hq,hqB⟩
      let t:J:=⟨q.2.1,hq⟩
      let v:I×J:=(q.1,t)
      have hv:i v=q:=by apply Prod.ext; rfl; exact Subtype.ext rfl
      obtain ⟨w,hw,hew⟩:=hqB
      have hFw:F v=w:=Subtype.ext (by change P a.e (H (i v))=w.1;rw [hv];exact hew.symm)
      exact ⟨v,by change F v∈Z;rw [hFw];exact hw,hv⟩
  have hNo(q:I×I)(hq:q∈closure A)(hAvoid:∀ᶠ w in 𝓝 q,w∉A):False:=by
    obtain ⟨w,hw,hwA⟩:=mem_closure_iff_nhds.mp hq _ hAvoid
    exact hw hwA
  have hAc:IsClosed A:=by
    apply isClosed_of_closure_subset
    intro q hq
    by_cases hqI:q.2∈Ioo (0:I) 1
    · refine ⟨hqI,?_⟩
      by_contra hqB
      have hPc:ContinuousAt (P a.e ∘ H) q:=((HS.af a.e).diff.continuousOn.continuousAt
        ((isOpen_S _).mem_nhds (hHi _ _ hqI))).comp H.continuous.continuousAt
      exact hNo q hq ((hPc.tendsto.eventually (hBc.isClosed.isOpen_compl.mem_nhds hqB)).mono
        (fun w hw hwA=>hw hwA.2))
    have hEnd:q.2=0∨q.2=1:=by
      rcases eq_or_lt_of_le q.2.2.1 with he|hp
      · exact Or.inl (Subtype.ext he.symm)
      rcases eq_or_lt_of_le q.2.2.2 with he|hp'
      · exact Or.inr (Subtype.ext he)
      exact False.elim (hqI ⟨hp,hp'⟩)
    exfalso
    rcases hEnd with h0|h1
    · obtain ⟨ε,hε,hLow⟩:=(HS.af a.e).low Bᶜ (hN a.e)
      have hqIm:(H q).im=0:=by rw [show q=(q.1,0) from Prod.ext rfl h0];exact (hHlo _).2
      have hNear:∀ᶠ w in 𝓝 q,(H w).im<ε:=(continuous_im.comp H.continuous).continuousAt.tendsto.eventually
        (gt_mem_nhds (by change (H q).im<ε;rw [hqIm];exact hε))
      exact hNo q hq (hNear.mono fun w hw hwA=>hLow _ (hHi _ _ hwA.1) hw hwA.2)
    · obtain ⟨ε,hε,hLow⟩:=(HS.af a.f).low Bᶜ (hN a.f)
      have hqIm:(H q).im=h a.e:=by rw [show q=(q.1,1) from Prod.ext rfl h1];exact (hHhi _).2
      have hqJ:(H q).re∈a.J:=by rw [show q=(q.1,1) from Prod.ext rfl h1];exact (hHhi _).1
      obtain ⟨_,_,_,_,C⟩:=HS.cf a.L a.N
      obtain ⟨y,hy⟩:=C.lim_up a.L.m hqJ
      have hqRep:H q=((H q).re:ℂ)+h a.e*Complex.I:=by apply Complex.ext <;> simp [hqIm]
      rw [←hqRep] at hy
      have hNear:∀ᶠ z in 𝓝[S (h a.e)] (H q),(a.T z).im<ε:=
        (continuous_im.tendsto _).comp hy |>.eventually (gt_mem_nhds (by simpa using hε))
      have hPre:∀ᶠ w in 𝓝 q,H w∈S (h a.e)→(a.T (H w)).im<ε:=
        H.continuous.continuousAt.tendsto.eventually (eventually_nhdsWithin_iff.mp hNear)
      have hAvoid:∀ᶠ w in 𝓝 q,w∉A:=hPre.mono (by
        intro w hw hwA
        have hS:H w∈S (h a.e):=hHi w.1 w.2 hwA.1
        have hp:P a.f (a.T (H w))∉B:=hLow _ (a.L.m hS) (hw hS)
        rw [a.L.c _ hS] at hp
        exact hp hwA.2)
      exact hNo q hq hAvoid
  apply hi.isCompact_iff.mpr
  rw [hEq]
  exact hAc.isCompact

end GeneralMultibrot.CanonicalActualProperClassHomotopy
