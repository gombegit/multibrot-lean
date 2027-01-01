/- Private general-degree AL6.3. Same-flower essential pullback:
actual original physical lower-lower gap fixes ONE common deck
translation. Its true normalized relative turn remains unchanged.
Both actual marked intervals, not just their circular images,
are recovered before selecting the substitute inverse path. -/
module
public import GeneralMultibrot.CanonicalActualALAlignedIntrinsicInverse

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.CanonicalActualALAlignedCover
open GeneralMultibrot.CanonicalActualALAlignedIntrinsicInverse
open GeneralMultibrot.CanonicalActualIntrinsicInverseAvoidance GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualHopMarkCount
noncomputable section
namespace GeneralMultibrot.CanonicalActualALAlignedPeripheralInverse
set_option maxHeartbeats 1900000

/-- Exact one-shift marked alignment from lower-lower original
physical path, at both ends. -/
theorem actual_AL_aligned_peripheral_iso {Y':Set ℂ}{N':Filter ℂ}{P Q F:ℂ→ℂ}{h k:ℝ}
    (A':AF Y' N' Q k)(L:MarkedCoverIso P Q F h k)
    {J K J' K':Set ℝ}(α:ProperIdealPath h 0 0 J K)(τ:ProperIdealPath k 0 0 J' K')
    (hPhys:∀t∈Ioo (0:I) 1,Q (τ.path t)=F (P (α.path t))):
    ∃n:ℤ,∃L':MarkedCoverIso P Q F h k,L'=shiftedMarkedCoverIso A' L n∧
      L'.b (α.path 0).re=(τ.path 0).re∧L'.b (α.path 1).re=(τ.path 1).re:=by
  have hLow:=actual_AL_low_pair_from_limits ((L.blo _).comp (actual_proper_lower_start_limit α))
    ((actual_proper_lower_start_limit τ).mono_right nhdsWithin_le_nhds) (Ioo_mem_nhdsGT one_pos)
  have hLow':∀ε>0,∃t∈Ioo (0:I) 1,(L.T (α.path t)).im<ε∧(τ.path t).im<ε:=by
    intro ε hε
    obtain ⟨t,ht,ha,hb⟩:=hLow ε hε
    change (L.T ((actualProperPath α).extend t)).im<ε at ha
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩] at ha hb
    exact ⟨⟨t,ht.1.le,ht.2.le⟩,⟨ht.1,ht.2⟩,ha,hb⟩
  obtain ⟨n,hn⟩:=actual_AL_pin_path_deck A'
    (L.Td.continuousOn.comp α.path.continuous.continuousOn α.interior) τ.path.continuous.continuousOn
    (L.Tm.comp α.interior) τ.interior
    (fun t ht=>(L.phys _ (α.interior t ht)).trans (hPhys t ht).symm) hLow'
  let L':=shiftedMarkedCoverIso A' L n
  have h0:Tendsto (L'.T∘(actualProperPath α).extend) (𝓝[>] (0:ℝ)) (𝓝 (L'.b (α.path 0).re:ℂ)):=
    (L'.blo _).comp (actual_proper_lower_start_limit α)
  have h0':Tendsto (actualProperPath τ).extend (𝓝[>] (0:ℝ)) (𝓝 (L'.b (α.path 0).re:ℂ)):=by
    refine h0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    change L'.T ((actualProperPath α).extend t)=(actualProperPath τ).extend t
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (hn ⟨t,ht.1.le,ht.2.le⟩ ht).symm
  have hNear:=tendsto_nhds_unique h0' ((actual_proper_lower_start_limit τ).mono_right nhdsWithin_le_nhds)
  have h1:Tendsto (L'.T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝 (L'.b (α.path 1).re:ℂ)):=
    (L'.blo _).comp (actual_proper_lower_finish_limit α)
  have h1':Tendsto (actualProperPath τ).extend (𝓝[<] (1:ℝ)) (𝓝 (L'.b (α.path 1).re:ℂ)):=by
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    change L'.T ((actualProperPath α).extend t)=(actualProperPath τ).extend t
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (hn ⟨t,ht.1.le,ht.2.le⟩ ht).symm
  have hFar:=tendsto_nhds_unique h1' ((actual_proper_lower_finish_limit τ).mono_right nhdsWithin_le_nhds)
  exact ⟨n,L',rfl,by simpa using congrArg Complex.re hNear,by simpa using congrArg Complex.re hFar⟩

/-- Pull back any chosen actual same-flower intrinsic representative
of the literal target class, with both genuine original fine side
intervals. No endpoint-turn calibration is an extra assumption. -/
theorem actual_AL_aligned_intrinsic_peripheral_inverse
    {κ:Type*}{Y':Set ℂ}{N':κ→Filter ℂ}{Q:κ→ℂ→ℂ}{k:κ→ℝ}{P:ℂ→ℂ}{h:ℝ}{m:ℕ}
    (l u:κ→Fin m→ℝ)(b:PeripheralDatum κ m)(A':AF Y' (N' b.endId) (Q b.endId) (k b.endId))
    {F:ℂ→ℂ}(L:MarkedCoverIso P (Q b.endId) F h (k b.endId))
    {M M':Set ℝ}(hMarks:∀x:ℝ,x∈M↔L.b x∈M')(hPer:∀x:ℝ,∀s:ℤ,x∈M'↔x+s∈M')
    {l₀ u₀ l₁ u₁:ℝ}(hS₀:ConsecutiveRealMarked M l₀ u₀)(hS₁:ConsecutiveRealMarked M l₁ u₁)
    (n:ℤ)
    (hC₀:ConsecutiveRealMarked M' (l b.endId b.left+n) (u b.endId b.left+n))
    (hC₁:ConsecutiveRealMarked M' (l b.endId b.right+(n+b.turn:ℤ)) (u b.endId b.right+(n+b.turn:ℤ)))
    (α:ProperIdealPath h 0 0 univ univ)(τ:ProperIdealPath (k b.endId) 0 0 univ univ)
    (hPhys:∀t∈Ioo (0:I) 1,Q b.endId (τ.path t)=F (P (α.path t)))
    (hNear:(α.path 0).re∈Ioo l₀ u₀)(hFar:(α.path 1).re∈Ioo l₁ u₁)
    (hNear':(τ.path 0).re∈Ioo (l b.endId b.left+n) (u b.endId b.left+n))
    (hFar':(τ.path 1).re∈Ioo (l b.endId b.right+(n+b.turn:ℤ)) (u b.endId b.right+(n+b.turn:ℤ)))
    (γ:C(I,ℂ))(hRep:actualIntrinsicPathRep (P:=Q) (h:=k) l u (Sum.inr b) γ)
    {Bad:Set ℂ}(hAvoid:∀t∈Ioo (0:I) 1,γ t∉Bad):
    ∃β:ProperIdealPath h 0 0 univ univ,(β.path 0).re∈Ioo l₀ u₀∧(β.path 1).re∈Ioo l₁ u₁∧
      (∀t∈Ioo (0:I) 1,F (P (β.path t))=γ t)∧∀t∈Ioo (0:I) 1,P (β.path t)∉F⁻¹'Bad:=by
  obtain ⟨s,L',hL',hL0,hL1⟩:=actual_AL_aligned_peripheral_iso A' L α τ hPhys
  have hMark(z:ℝ):z∈M↔L'.b z∈M':=by
    rw [hL'];change z∈M↔L.b z+s∈M'
    exact (hMarks z).trans (hPer _ s)
  obtain ⟨hLl,hLu⟩:=actual_AL_pinned_interval L'.bm L'.ba hMark
    hS₀.1 hS₀.2.1 hC₀.1 hC₀.2.1 hS₀.2.2 hC₀.2.2 hNear (by rw[hL0];exact hNear')
  obtain ⟨hMl,hMu⟩:=actual_AL_pinned_interval L'.bm L'.ba hMark
    hS₁.1 hS₁.2.1 hC₁.1 hC₁.2.1 hS₁.2.2 hC₁.2.2 hFar (by rw[hL1];exact hFar')
  have hLl':L'.a (l b.endId b.left+n)=l₀:=by rw[←hLl,L'.ab]
  have hLu':L'.a (u b.endId b.left+n)=u₀:=by rw[←hLu,L'.ab]
  have hMl':L'.a (l b.endId b.right+(n+b.turn:ℤ))=l₁:=by rw[←hMl,L'.ab]
  have hMu':L'.a (u b.endId b.right+(n+b.turn:ℤ))=u₁:=by rw[←hMu,L'.ab]
  obtain ⟨β,hβ,hAvoid'⟩:=actual_intrinsic_peripheral_inverse_avoiding l u b A' L'.Rd L'.Rm L'.TR L'.phys L'.am L'.alo γ hRep n hAvoid
  have h0:(β.path 0).re∈Ioo l₀ u₀:=⟨hLl' ▸ β.start.1.1,hLu' ▸ β.start.1.2⟩
  have h1:(β.path 1).re∈Ioo l₁ u₁:=⟨hMl' ▸ β.finish.1.1,hMu' ▸ β.finish.1.2⟩
  let β':ProperIdealPath h 0 0 univ univ:=⟨β.path,β.interior,⟨mem_univ _,β.start.2⟩,⟨mem_univ _,β.finish.2⟩⟩
  exact ⟨β',h0,h1,hβ,hAvoid'⟩

end GeneralMultibrot.CanonicalActualALAlignedPeripheralInverse
