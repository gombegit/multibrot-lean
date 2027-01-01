/- AL6.5. Two true local annular vertical representatives with
upper real coordinates in the same lifted physical gate interval
are properly homotopic in the WHOLE punctured flower domain.
The upper sector is required to end on the actual outer cap;
the other upper boundary portions of the local host can lie
inside the global domain and are NOT treated as ideal ends. -/
module
public import GeneralMultibrot.CanonicalProperIdealSlides
public import GeneralMultibrot.CanonicalCrossSurfaceFarMarking
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
noncomputable section
namespace GeneralMultibrot.ActualALSameGateProperHomotopy
set_option maxHeartbeats 2100000
abbrev J:=Ioo (0:ℝ) 1

theorem actual_same_gate_proper_homotopy {K Y Z:Set ℂ}
    (hKY:Disjoint K Z)(hYZ:Y⊆Z)
    {P:ℂ→ℂ}{h:ℝ}(A:AF Y (𝓝ˢ K) P h){Q:ℝ→ℂ}{G:Set ℝ}
    (hG:Convex ℝ G)(hQ:∀x∈G,Q x∉Z)
    (hLim:∀x∈G,Tendsto P (𝓝[S h] ((x:ℂ)+(h:ℂ)*Complex.I)) (𝓝 (Q x)))
    (α β:ProperIdealPath h 0 h univ G):
    ∃ F:I×J→Z,IsProperMap F∧
      (∀t:J,(F (0,t):ℂ)=P (α.path ⟨t.1,t.2.1.le,t.2.2.le⟩))∧
      ∀t:J,(F (1,t):ℂ)=P (β.path ⟨t.1,t.2.1.le,t.2.2.le⟩):=by
  obtain ⟨H,hH0,hH1,hHi,hHlo,hHhi⟩:=proper_ideal_slide_homotopy convex_univ hG α β
  let b:J→I:=fun t=>⟨t.1,t.2.1.le,t.2.2.le⟩
  let i:I×J→I×I:=Prod.map id b
  have hb:Topology.IsEmbedding b:=Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    (show Topology.IsEmbedding ((Subtype.val:I→ℝ)∘b) from Topology.IsEmbedding.subtypeVal)
  have hi:Topology.IsEmbedding i:=Topology.IsEmbedding.id.prodMap hb
  have hbInt(t:J):b t∈Ioo (0:I) 1:=t.2
  let F:I×J→Z:=fun q=>⟨P (H (i q)),hYZ (A.maps (hHi _ _ (hbInt q.2)))⟩
  have hHC:Continuous (fun q:I×J=>H (i q)):=H.continuous.comp hi.continuous
  have hFc:Continuous F:=(A.diff.continuousOn.comp_continuous hHC
    (fun q=>hHi _ _ (hbInt q.2))).subtype_mk _
  refine ⟨F,isProperMap_iff_isCompact_preimage.mpr ⟨hFc,?_⟩,
    fun t=>by change P (H (0,b t))=_;rw [hH0],fun t=>by change P (H (1,b t))=_;rw [hH1]⟩
  intro V hV
  let B:Set ℂ:=(Subtype.val :Z→ℂ) '' V
  have hBc:IsCompact B:=hV.image continuous_subtype_val
  have hBZ:B⊆Z:=by rintro z ⟨v,hv,rfl⟩;exact v.2
  have hN:Bᶜ∈𝓝ˢ K:=hBc.isClosed.isOpen_compl.mem_nhdsSet.mpr
    (fun z hz hzB=>disjoint_left.mp hKY hz (hBZ hzB))
  let C:Set (I×I):={q|q.2∈Ioo (0:I) 1∧P (H q)∈B}
  have hEq:i '' (F ⁻¹' V)=C:=by
    ext q;constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hbInt v.2,⟨F v,hv,rfl⟩⟩
    · rintro ⟨hq,hqB⟩
      let t:J:=⟨q.2.1,hq⟩
      let v:I×J:=(q.1,t)
      have hv:i v=q:=by apply Prod.ext; rfl; exact Subtype.ext rfl
      obtain ⟨w,hw,hew⟩:=hqB
      have hFw:F v=w:=Subtype.ext (by change P (H (i v))=w.1;rw [hv];exact hew.symm)
      exact ⟨v,by change F v∈V;rw [hFw];exact hw,hv⟩
  have hNo(q:I×I)(hq:q∈closure C)(hAvoid:∀ᶠ w in 𝓝 q,w∉C):False:=by
    obtain ⟨w,hw,hwC⟩:=mem_closure_iff_nhds.mp hq _ hAvoid
    exact hw hwC
  have hCc:IsClosed C:=by
    apply isClosed_of_closure_subset
    intro q hq
    by_cases hqI:q.2∈Ioo (0:I) 1
    · refine ⟨hqI,?_⟩
      by_contra hqB
      have hPc:ContinuousAt (P∘H) q:=(A.diff.continuousOn.continuousAt
        ((isOpen_S _).mem_nhds (hHi _ _ hqI))).comp H.continuous.continuousAt
      exact hNo q hq ((hPc.tendsto.eventually (hBc.isClosed.isOpen_compl.mem_nhds hqB)).mono
        (fun w hw hwC=>hw hwC.2))
    have hEnd:q.2=0∨q.2=1:=by
      rcases eq_or_lt_of_le q.2.2.1 with he|hp
      · exact Or.inl (Subtype.ext he.symm)
      rcases eq_or_lt_of_le q.2.2.2 with he|hp'
      · exact Or.inr (Subtype.ext he)
      exact False.elim (hqI ⟨hp,hp'⟩)
    exfalso
    rcases hEnd with h0|h1
    · obtain ⟨ε,hε,hLow⟩:=A.low Bᶜ hN
      have hqIm:(H q).im=0:=by rw [show q=(q.1,0) from Prod.ext rfl h0];exact (hHlo _).2
      have hNear:∀ᶠ w in 𝓝 q,(H w).im<ε:=(continuous_im.comp H.continuous).continuousAt.tendsto.eventually
        (gt_mem_nhds (by change (H q).im<ε;rw [hqIm];exact hε))
      exact hNo q hq (hNear.mono fun w hw hwC=>hLow _ (hHi _ _ hwC.1) hw hwC.2)
    · have hqIm:(H q).im=h:=by rw [show q=(q.1,1) from Prod.ext rfl h1];exact (hHhi _).2
      have hqJ:(H q).re∈G:=by rw [show q=(q.1,1) from Prod.ext rfl h1];exact (hHhi _).1
      have hqRep:H q=((H q).re:ℂ)+h*Complex.I:=by apply Complex.ext <;> simp [hqIm]
      have hUpper:=hLim (H q).re hqJ
      rw [←hqRep] at hUpper
      have hOut:Q (H q).re∉B:=fun he=>hQ _ hqJ (hBZ he)
      have hLocal:∀ᶠ z in 𝓝[S h] (H q),P z∉B:=hUpper.eventually (hBc.isClosed.isOpen_compl.mem_nhds hOut)
      have hPre:∀ᶠ w in 𝓝 q,H w∈S h→P (H w)∉B:=
        H.continuous.continuousAt.tendsto.eventually (eventually_nhdsWithin_iff.mp hLocal)
      exact hNo q hq (hPre.mono fun w hw hwC=>hw (hHi _ _ hwC.1) hwC.2)
  apply hi.isCompact_iff.mpr
  rw [hEq]
  exact hCc.isCompact

end GeneralMultibrot.ActualALSameGateProperHomotopy
