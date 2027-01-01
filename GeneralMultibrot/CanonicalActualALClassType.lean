/-
Private general-degree Multibrot AL6.3. Two actual image
representatives starting at the lower end of genuine universal
covers MUST have the same physical end: disjoint true
peripheral filters prevent a common low point of different
ends. The prescribed covering lift preserves both lower and
upper boundary types, so an actual essential flower piece
cannot be misclassified as a same-flower peripheral gap, nor
conversely. Both assertions use the literal physical path.
-/
module
public import GeneralMultibrot.CanonicalActualALCoverPinning

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.CanonicalActualHopMarkCount
noncomputable section
namespace GeneralMultibrot.CanonicalActualALClassType
set_option maxHeartbeats 1600000

/-- Equal physical paths reaching the designated lower collars
of two actual annular covers force their end indices to agree. -/
theorem actual_AL_same_low_path_end {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(K:Sys Y N P h){i j:ι}{a b:I→ℂ}
    (ha:MapsTo a (Ioo (0:I) 1) (S (h i)))(hb:MapsTo b (Ioo (0:I) 1) (S (h j)))
    (hEq:∀t∈Ioo (0:I) 1,P i (a t)=P j (b t))
    (hLow:∀ε>0,∃t∈Ioo (0:I) 1,(a t).im<ε∧(b t).im<ε):
    i=j:=by
  by_contra he
  obtain ⟨U,hU,V,hV,hD⟩:=Filter.disjoint_iff.1 (K.disj i j he)
  obtain ⟨ε,hε,hUa⟩:=(K.af i).low U hU
  obtain ⟨η,hη,hVb⟩:=(K.af j).low V hV
  obtain ⟨t,ht,ht₀,ht₁⟩:=hLow (min ε η) (lt_min hε hη)
  exact disjoint_left.mp hD (hUa _ (ha ht) (ht₀.trans_le (min_le_left _ _)))
    ((hEq t ht).symm ▸ hVb _ (hb ht) (ht₁.trans_le (min_le_right _ _)))

/-- Actual terminal endpoint imaginary coordinate limit of a
completed proper ideal path (any genuine upper or lower axis).
-/
lemma actual_AL_terminal_strip_limit {h e f:ℝ}{J K:Set ℝ}
    (α:ProperIdealPath h e f J K):
    Tendsto (actualProperPath α).extend (𝓝[<] (1:ℝ)) (𝓝[S h] (α.path 1)):=by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have he:=((actualProperPath α).continuous_extend.continuousAt (x:=(1:ℝ))).tendsto.mono_left
      (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    rw [Path.extend_one] at he
    exact he
  · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact α.interior _ ht

/-- Actual original source and target physical path lifts use
the SAME target initial end. Once aligned at the start,
all open parameters have one exact deck shift. -/
theorem actual_AL_pin_initial_class {ι κ:Type*}{Y:Set ℂ}{N:κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (B:Sys Y N Q k){i:ι}{j j':κ}{F:ℂ→ℂ}
    (L:MarkedCoverIso (P i) (Q j) F (h i) (k j))
    {e f:ℝ}{J K J' K':Set ℝ}
    (α:ProperIdealPath (h i) 0 e J K)(β:ProperIdealPath (k j') 0 f J' K')
    (hPhys:∀t∈Ioo (0:I) 1,Q j' (β.path t)=F (P i (α.path t))):
    j=j'∧∃n:ℤ,∀t∈Ioo (0:I) 1,β.path t=L.T (α.path t)+n:=by
  have hStartL: Tendsto (L.T∘(actualProperPath α).extend) (𝓝[>] (0:ℝ)) (𝓝 (L.b (α.path 0).re:ℂ)):=
    (L.blo _).comp (actual_proper_lower_start_limit α)
  have hStartβ: Tendsto (actualProperPath β).extend (𝓝[>] (0:ℝ)) (𝓝 ((β.path 0).re:ℂ)):=
    (actual_proper_lower_start_limit β).mono_right nhdsWithin_le_nhds
  have hLow:=actual_AL_low_pair_from_limits hStartL hStartβ (Ioo_mem_nhdsGT one_pos)
  have hLow':∀ε>0,∃t∈Ioo (0:I) 1,(L.T (α.path t)).im<ε∧(β.path t).im<ε:=by
    intro ε hε
    obtain ⟨t,ht,h₁,h₂⟩:=hLow ε hε
    change (L.T ((actualProperPath α).extend t)).im<ε at h₁
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩] at h₁ h₂
    exact ⟨⟨t,ht.1.le,ht.2.le⟩,⟨ht.1,ht.2⟩,h₁,h₂⟩
  have he:=actual_AL_same_low_path_end B (L.Tm.comp α.interior) β.interior
    (fun t ht=>(L.phys _ (α.interior t ht)).trans (hPhys t ht).symm) hLow'
  refine ⟨he,?_⟩
  subst j'
  exact actual_AL_pin_path_deck (B.af j) (L.Td.continuousOn.comp α.path.continuous.continuousOn α.interior)
    β.path.continuous.continuousOn (L.Tm.comp α.interior) β.interior
    (fun t ht=>(L.phys _ (α.interior t ht)).trans (hPhys t ht).symm) hLow'

/-- The actual return maps a lower-lower original class to a
lower-lower image class and a lower-upper original class to a
lower-upper image class. A nontrivial far-line class is thus
never inadvertently used as a peripheral class. -/
theorem actual_AL_cover_terminal_type {ι κ:Type*}{Y:Set ℂ}{N:κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (B:Sys Y N Q k){i:ι}{j j':κ}{F:ℂ→ℂ}(hh:0<h i)
    (L:MarkedCoverIso (P i) (Q j) F (h i) (k j))
    {e f:ℝ}{J K J' K':Set ℝ}
    (α:ProperIdealPath (h i) 0 e J K)(β:ProperIdealPath (k j') 0 f J' K')
    (he:e=0∨e=h i)(hf:f=0∨f=k j')
    (hPhys:∀t∈Ioo (0:I) 1,Q j' (β.path t)=F (P i (α.path t))):
    j=j'∧(e=0↔f=0):=by
  obtain ⟨hjj,n,hn⟩:=actual_AL_pin_initial_class B L α β hPhys
  refine ⟨hjj,?_⟩
  subst j'
  have haLim:=actual_AL_terminal_strip_limit α
  have hbLim:=actual_AL_terminal_strip_limit β
  have haI:Tendsto (fun t=>((actualProperPath α).extend t).im) (𝓝[<] (1:ℝ)) (𝓝 e):=by
    have ha:=continuous_im.continuousAt.tendsto.comp (haLim.mono_right nhdsWithin_le_nhds)
    simpa [Function.comp_def,α.finish.2] using ha
  have hbI:Tendsto (fun t=>((actualProperPath β).extend t).im) (𝓝[<] (1:ℝ)) (𝓝 f):=by
    have hb:=continuous_im.continuousAt.tendsto.comp (hbLim.mono_right nhdsWithin_le_nhds)
    simpa [Function.comp_def,β.finish.2] using hb
  have hPath:∀t∈Ioo (0:ℝ) 1,((actualProperPath β).extend t).im=(L.T ((actualProperPath α).extend t)).im:=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    change (β.path ⟨t,ht.1.le,ht.2.le⟩).im=(L.T (α.path ⟨t,ht.1.le,ht.2.le⟩)).im
    rw [hn _ ⟨ht.1,ht.2⟩]
    simp
  have hTimes : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ),t∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsLT one_pos
  constructor
  · intro he'
    by_contra hf'
    have hfK:=hf.resolve_left hf'
    have kpos:=B.pos j
    obtain ⟨δ,hδ,hLow⟩:=L.low (k j/2) (half_pos kpos)
    have hALow:∀ᶠ t in 𝓝[<] (1:ℝ),((actualProperPath α).extend t).im<δ:=
      haI.eventually (gt_mem_nhds (by rw [he'];exact hδ))
    have hBHigh:∀ᶠ t in 𝓝[<] (1:ℝ),k j/2<((actualProperPath β).extend t).im:=
      hbI.eventually (lt_mem_nhds (by rw [hfK];exact half_lt_self kpos))
    obtain ⟨t,ht,htS,htL,htH⟩:=(hTimes.and
      ((haLim.eventually self_mem_nhdsWithin).and (hALow.and hBHigh))).exists
    exact (not_lt_of_ge htH.le) ((hPath _ ht).symm ▸ hLow _ htS htL)
  · intro hf'
    by_contra he'
    have heH:=he.resolve_left he'
    have kpos:=B.pos j
    obtain ⟨δ,hδ,hHigh⟩:=actual_peripheral_upper_uniform hh L.ep L.Rd L.Tm L.Rm L.RT L.TR L.per L.rlow
      (k j/2) (half_pos kpos)
    have hAHigh:∀ᶠ t in 𝓝[<] (1:ℝ),h i-δ<((actualProperPath α).extend t).im:=
      haI.eventually (lt_mem_nhds (by rw [heH];linarith))
    have hBLow:∀ᶠ t in 𝓝[<] (1:ℝ),((actualProperPath β).extend t).im<k j/2:=
      hbI.eventually (gt_mem_nhds (by rw [hf'];exact half_pos kpos))
    obtain ⟨t,ht,htS,htH,htL⟩:=(hTimes.and
      ((haLim.eventually self_mem_nhdsWithin).and (hAHigh.and hBLow))).exists
    have hG:=hHigh _ htS htH
    rw [←hPath _ ht] at hG
    linarith

end GeneralMultibrot.CanonicalActualALClassType
