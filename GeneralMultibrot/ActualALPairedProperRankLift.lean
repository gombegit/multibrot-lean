/- The rank representative and the geometric representative
must be lifted in the SAME actual covering sheet. This is not
a claim that independent physical lifts have equal marks.
Pin the forward return using the rank path's literal physical
projection, pull back the other path by that actual adjusted
inverse, and preserve the original fine side and upper endpoint.
Recovered source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.CanonicalActualALAlignedCover
public import GeneralMultibrot.CanonicalActualALClassType
public import GeneralMultibrot.CanonicalActualInversePhysicalCompletion
public import GeneralMultibrot.CanonicalActualProperPeripheralLift

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.CanonicalActualALAlignedCover
open GeneralMultibrot.CanonicalActualALClassType
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3200000

/-- Read both actual ideal limits of a given literal inverse
proper vertical. No physical landing has been presumed. -/
theorem actual_AL_inverse_vertical_exact_ends {P Q F:ℂ→ℂ}{h k:ℝ}
    (L:MarkedCoverIso P Q F h k){J K J' K':Set ℝ}
    (α:ProperIdealPath k 0 k J K)(β:ProperIdealPath h 0 h J' K')
    (hInv:∀t∈Ioo (0:I) 1,β.path t=L.R (α.path t)):
    β.path 0=(L.a (α.path 0).re:ℂ)∧
      ∀v:ℂ,Tendsto L.R (𝓝[S k] (α.path 1)) (𝓝 v)→β.path 1=v:=by
  constructor
  · have hLim: Tendsto (L.R∘(actualProperPath α).extend) (𝓝[>] (0:ℝ)) (𝓝 (L.a (α.path 0).re:ℂ)):=
      (L.alo _).comp (actual_proper_lower_start_limit α)
    have hLim':Tendsto (actualProperPath β).extend (𝓝[>] (0:ℝ)) (𝓝 (L.a (α.path 0).re:ℂ)):=by
      refine hLim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      change L.R ((actualProperPath α).extend t)=(actualProperPath β).extend t
      rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
      exact (hInv _ ht).symm
    have hEnd:=tendsto_nhds_unique hLim'
      ((actualProperPath β).continuous_extend.continuousAt.tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))
    simpa only [Path.extend_zero] using hEnd.symm
  · intro v hv
    have hLim:=hv.comp (actual_AL_terminal_strip_limit α)
    have hLim':Tendsto (actualProperPath β).extend (𝓝[<] (1:ℝ)) (𝓝 v):=by
      refine hLim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      change L.R ((actualProperPath α).extend t)=(actualProperPath β).extend t
      rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
      exact (hInv _ ht).symm
    exact tendsto_nhds_unique ((actual_AL_terminal_strip_limit β).mono_right nhdsWithin_le_nhds) hLim'

/-- Given the already selected rank lift, and another true
representative starting on the same *marked* lower interval
and ending at the exact same upper coordinate, derive the latter's
literal inverse proper path in the selected sheet. The real
mark equation must hold on both full periodic lists. -/
theorem actual_AL_pair_rank_inverse_sheet {Y:Set ℂ}{N:Filter ℂ}{P Q F:ℂ→ℂ}{h k:ℝ}
    (B:AF Y N Q k)(L:MarkedCoverIso P Q F h k)
    {M M':Set ℝ}(hMarks:∀x:ℝ,x∈M↔L.b x∈M')
    (hPer:∀x:ℝ,∀n:ℤ,x∈M'↔x+n∈M')
    {l u a b:ℝ}(hl:l∈M)(hu:u∈M)(ha:a∈M')(hb:b∈M')
    (hFree:Disjoint (Ioo l u) M)(hFree':Disjoint (Ioo a b) M')
    {J K J' K' U V:Set ℝ}
    (α:ProperIdealPath k 0 k J K)(α':ProperIdealPath k 0 k J' K')
    (β:ProperIdealPath h 0 h U V)
    (hPhys:∀t∈Ioo (0:I) 1,Q (α.path t)=F (P (β.path t)))
    (hNear:(β.path 0).re∈Ioo l u)
    (hA:(α.path 0).re∈Ioo a b)(hA':(α'.path 0).re∈Ioo a b)
    (hTop:α.path 1=α'.path 1):
    ∃n:ℤ,∃β':ProperIdealPath h 0 h univ univ,
      (∀t∈Ioo (0:I) 1,β.path t=(shiftedMarkedCoverIso B L n).R (α.path t))∧
      (∀t∈Ioo (0:I) 1,β'.path t=(shiftedMarkedCoverIso B L n).R (α'.path t))∧
      (β'.path 0).re∈Ioo l u∧β'.path 1=β.path 1∧
      (∀t∈Ioo (0:I) 1,F (P (β'.path t))=Q (α'.path t)):=by
  have hLow:=actual_AL_low_pair_from_limits ((L.blo _).comp (actual_proper_lower_start_limit β))
    ((actual_proper_lower_start_limit α).mono_right nhdsWithin_le_nhds) (Ioo_mem_nhdsGT one_pos)
  have hLow':∀ε>0,∃t∈Ioo (0:I) 1,(L.T (β.path t)).im<ε∧(α.path t).im<ε:=by
    intro ε hε
    obtain ⟨t,ht,ha,hb⟩:=hLow ε hε
    change (L.T ((actualProperPath β).extend t)).im<ε at ha
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩] at ha hb
    exact ⟨⟨t,ht.1.le,ht.2.le⟩,⟨ht.1,ht.2⟩,ha,hb⟩
  obtain ⟨n,hn⟩:=actual_AL_pin_path_deck B
    (L.Td.continuousOn.comp β.path.continuous.continuousOn β.interior) α.path.continuous.continuousOn
    (L.Tm.comp β.interior) α.interior
    (fun t ht=>(L.phys _ (β.interior t ht)).trans (hPhys t ht).symm) hLow'
  let L':=shiftedMarkedCoverIso B L n
  have hPin:∀t∈Ioo (0:I) 1,β.path t=L'.R (α.path t):=by
    intro t ht
    rw [hn t ht]
    exact (L'.RT _ (β.interior t ht)).symm
  obtain ⟨β',hβ'⟩:=actual_proper_ideal_inverse_lift L'.Rd L'.Rm (fun y=>⟨L'.a y,L'.alo y⟩) L'.rup α' (0:ℤ)
  have hInv':∀t∈Ioo (0:I) 1,β'.path t=L'.R (α'.path t):=by
    intro t ht;simpa using hβ' t ht
  have hE:=actual_AL_inverse_vertical_exact_ends L' α β hPin
  have hE':=actual_AL_inverse_vertical_exact_ends L' α' β' hInv'
  have hN:L'.b (β.path 0).re=(α.path 0).re:=by
    rw [hE.1,ofReal_re,L'.ba]
  have hMark:∀x:ℝ,x∈M↔L'.b x∈M':=fun x=>(hMarks x).trans (hPer (L.b x) n)
  obtain ⟨hL,hU⟩:=actual_AL_pinned_interval L'.bm L'.ba hMark hl hu ha hb hFree hFree' hNear (hN.symm ▸ hA)
  have hNear':(β'.path 0).re∈Ioo l u:=by
    rw [hE'.1,ofReal_re,←L'.ab l,←L'.ab u,hL,hU]
    exact ⟨L'.am hA'.1,L'.am hA'.2⟩
  have hRe:α.path 1=((α.path 1).re:ℂ)+(k:ℂ)*Complex.I:=by apply Complex.ext <;> simp [α.finish.2]
  obtain ⟨v,hv⟩:=L'.rup (α.path 1).re
  have hLim:Tendsto L'.R (𝓝[S k] (α.path 1)) (𝓝 ((v:ℂ)+(h:ℂ)*Complex.I)):=by rw [hRe];exact hv
  have hTop':β'.path 1=β.path 1:=(hE'.2 _ (hTop ▸ hLim)).trans (hE.2 _ hLim).symm
  refine ⟨n,β',hPin,hInv',hNear',hTop',?_⟩
  intro t ht
  rw [←L'.phys _ (β'.interior t ht),hInv' t ht,L'.TR _ (α'.interior t ht)]

/-- The actual same-sheet proper inverse on the full fine
complement has a completed physical path retaining the named
fine compact start. Completion is by the genuine polynomial
finite fiber, including a critical initial endpoint. -/
theorem actual_AL_complete_inverse_vertical {d:ℕ}(hd:2≤d)(c:ℂ)
    {Y K:Set ℂ}{P Q:ℂ→ℂ}{h k:ℝ}
    (hK:IsCompact K)(A:AF Y (𝓝ˢ K) P h)
    {J L U V:Set ℝ}(α:ProperIdealPath k 0 k J L)(β:ProperIdealPath h 0 h U V)
    {p q:ℂ}(γ:Path p q)(hγ:∀t∈Ioo (0:I) 1,Q (α.path t)=γ t)
    (hInv:∀t∈Ioo (0:I) 1,criticalIter d c (P (β.path t))=Q (α.path t)):
    ∃x∈K,∃y:ℂ,∃η:Path x y,
      (∀t∈Ioo (0:I) 1,η t=P (β.path t))∧
      (∀t:I,criticalIter d c (η t)=γ t)∧
      (Injective γ→Injective η):=by
  let ζ:=P∘(actualProperPath β).extend
  have hMaps:MapsTo (actualProperPath β).extend (Ioo 0 1) (S h):=by
    intro t ht;rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact β.interior _ ht
  have hζ:ContinuousOn ζ (Ioo 0 1):=A.diff.continuousOn.comp (actualProperPath β).continuous_extend.continuousOn hMaps
  have hF:∀t∈Ioo (0:ℝ) 1,criticalIter d c (ζ t)=γ.extend t:=by
    intro t ht
    change criticalIter d c (P ((actualProperPath β).extend t))=γ.extend t
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    let u:I:=⟨t,ht.1.le,ht.2.le⟩
    have hu:u∈Ioo (0:I) 1:=⟨ht.1,ht.2⟩
    change criticalIter d c (P (β.path u))=γ u
    exact (hInv u hu).trans (hγ u hu)
  obtain ⟨x,y,η,_,_,hη,hAll⟩:=actual_complete_given_inverse_gap hd c γ hζ hF
  have hProj(t:I)(ht:t∈Ioo (0:I) 1):η t=P (β.path t):=by
    rw [hη t ht]
    change P ((actualProperPath β).extend (t:ℝ))=P (β.path t)
    rw [Path.extend_apply _ t.2]
    rfl
  have hLim:Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝 x):=by
    refine (show Tendsto η.extend (𝓝[>] (0:ℝ)) (𝓝 x) from by
      simpa [Path.extend_zero] using η.continuous_extend.continuousAt.tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hη _ ht
  have hX:=actual_completed_low_limit_mem_island hK A (x:=((β.path 0).re:ℂ)) (by simp)
    (actual_proper_lower_start_limit β) hLim
  exact ⟨x,hX,y,η,hProj,hAll,fun hI s t he=>hI ((hAll s).symm.trans ((congrArg _ he).trans (hAll t)))⟩

end GeneralMultibrot.ActualALMeasuredSelection
