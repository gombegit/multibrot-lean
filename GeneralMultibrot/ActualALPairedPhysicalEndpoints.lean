/- Same proper rank/geometric real ideal endpoints give the
same actual completed physical endpoints. Lower uses the
verified arbitrary-AF shared mark lemma; upper uses the
already pinned true outer ordinary mark of the rank path.
Recovered source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALAnyEndLandingUnique
public import GeneralMultibrot.ActualALPinVerticalFar

@[expose] public section
open Set Filter Topology Complex Function unitInterval Bornology
open GeneralMultibrot GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALClassType
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2500000

theorem actual_AL_paired_vertical_physical_endpoints {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {H₀:ℝ}(hH₀:0<H₀){Y:Set ℂ}(hY:IsBounded Y)
    {N:Filter ℂ}{P Q T T':ℂ→ℂ}{h k:ℝ}(A:AF Y N P h)
    (L:Lift P Q h k T T')(O:OuterGreenMark hd c H₀ Q k)
    {J K J' K':Set ℝ}(α:ProperIdealPath h 0 h J K)(β:ProperIdealPath h 0 h J' K')
    (hStart:α.path 0=β.path 0)(hEnd:α.path 1=β.path 1){y:ℝ}
    (hFar:Tendsto T (𝓝[S h] (α.path 1)) (𝓝[S k] (y:ℂ)))
    {p q p' q':ℂ}(γ:Path p q)(η:Path p' q')
    (hγ:∀t∈Ioo (0:I) 1,γ t=P (α.path t))
    (hη:∀t∈Ioo (0:I) 1,η t=P (β.path t)):
    p=p'∧q=q':=by
  let a:ℝ→ℝ:=fun t=>min (t/2) (1/2)
  have ac:Continuous a:=(continuous_id.div_const _).min continuous_const
  have hPos:∀t>0,a t∈Ioo (0:ℝ) 1:=by
    intro t ht;dsimp[a]
    exact ⟨lt_min (by positivity) (by norm_num),(min_le_right _ _).trans_lt (by norm_num)⟩
  have aL:Tendsto a (𝓝[>] (0:ℝ)) (𝓝[>] 0):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa[a] using ac.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hPos t ht).1
  let g:ℝ→ℂ:=(actualProperPath α).extend∘a
  let g':ℝ→ℂ:=(actualProperPath β).extend∘a
  have gc:Continuous g:=(actualProperPath α).continuous_extend.comp ac
  have gc':Continuous g':=(actualProperPath β).continuous_extend.comp ac
  have gm:∀t>0,g t∈S h:=by
    intro t ht
    have hat:=hPos t ht
    change (actualProperPath α).extend (a t)∈S h
    rw [Path.extend_apply _ ⟨hat.1.le,hat.2.le⟩];exact α.interior _ hat
  have gm':∀t>0,g' t∈S h:=by
    intro t ht
    have hat:=hPos t ht
    change (actualProperPath β).extend (a t)∈S h
    rw [Path.extend_apply _ ⟨hat.1.le,hat.2.le⟩];exact β.interior _ hat
  have gL:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 ((α.path 0).re:ℂ)):=
    ((actual_proper_lower_start_limit α).mono_right nhdsWithin_le_nhds).comp aL
  have gL':Tendsto g' (𝓝[>] (0:ℝ)) (𝓝 ((α.path 0).re:ℂ)):=by
    rw [hStart];exact ((actual_proper_lower_start_limit β).mono_right nhdsWithin_le_nhds).comp aL
  have hp:Tendsto (P∘g) (𝓝[>] (0:ℝ)) (𝓝 p):=by
    have h:Tendsto γ.extend (𝓝[>] (0:ℝ)) (𝓝 p):=by simpa [Path.extend_zero] using
      γ.continuous_extend.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    refine (h.comp aL).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h:=hPos t ht
    change γ.extend (a t)=P ((actualProperPath α).extend (a t))
    rw [Path.extend_apply _ ⟨h.1.le,h.2.le⟩,Path.extend_apply _ ⟨h.1.le,h.2.le⟩]
    exact hγ _ h
  have hp':Tendsto (P∘g') (𝓝[>] (0:ℝ)) (𝓝 p'):=by
    have h:Tendsto η.extend (𝓝[>] (0:ℝ)) (𝓝 p'):=by simpa [Path.extend_zero] using
      η.continuous_extend.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    refine (h.comp aL).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h:=hPos t ht
    change η.extend (a t)=P ((actualProperPath β).extend (a t))
    rw [Path.extend_apply _ ⟨h.1.le,h.2.le⟩,Path.extend_apply _ ⟨h.1.le,h.2.le⟩]
    exact hη _ h
  have hNear:=actual_AL_any_end_shared_mark_landing A hY gc.continuousOn gc'.continuousOn gm gm' gL gL' hp hp'
  have hCap:=actual_AL_outer_mark_physical_limit hd hc hH₀ O y
  have hQ:Tendsto γ.extend (𝓝[<] (1:ℝ)) (𝓝 (physicalStrip hd c (H₀,O.b y))):=by
    refine (hCap.comp (hFar.comp (actual_AL_terminal_strip_limit α))).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    change Q (T ((actualProperPath α).extend t))=γ.extend t
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (L.c _ (α.interior ⟨t,ht.1.le,ht.2.le⟩ ht)).trans (hγ ⟨t,ht.1.le,ht.2.le⟩ ht).symm
  have hQ':Tendsto η.extend (𝓝[<] (1:ℝ)) (𝓝 (physicalStrip hd c (H₀,O.b y))):=by
    have hFar':Tendsto T (𝓝[S h] (β.path 1)) (𝓝[S k] (y:ℂ)):=hEnd ▸ hFar
    refine (hCap.comp (hFar'.comp (actual_AL_terminal_strip_limit β))).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    change Q (T ((actualProperPath β).extend t))=η.extend t
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (L.c _ (β.interior ⟨t,ht.1.le,ht.2.le⟩ ht)).trans (hη ⟨t,ht.1.le,ht.2.le⟩ ht).symm
  have hq:Tendsto γ.extend (𝓝[<] (1:ℝ)) (𝓝 q):=by simpa [Path.extend_one] using
    γ.continuous_extend.continuousAt.tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
  have hq':Tendsto η.extend (𝓝[<] (1:ℝ)) (𝓝 q'):=by simpa [Path.extend_one] using
    η.continuous_extend.continuousAt.tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
  exact ⟨hNear,(tendsto_nhds_unique hq hQ).trans (tendsto_nhds_unique hq' hQ').symm⟩

end GeneralMultibrot.ActualALMeasuredSelection
