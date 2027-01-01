/-
Private general-degree Multibrot AL6.3. The actual no-contact
fine same-flower path cannot become a nontrivial returning
coarse flower arc when the fine island contains just that one
old flower. Compress it into an arbitrarily small one-hole
physical O while retaining the actual original positive tails.
The local one-hole coarse lift has both lower endpoints; the
true same-hole inclusion pins it to the original coarse lift
by one integer shift. Hence the old terminal height is ZERO,
not merely on the same physical compact hole. This fills the
extra relative-deck/ideal-line case in the zero-essential branch.
-/
module
public import GeneralMultibrot.CanonicalActualALOneHoleMarkRep
public import GeneralMultibrot.CanonicalActualFineGapCompression
public import GeneralMultibrot.CanonicalActualSmallOneHoleDomain
public import GeneralMultibrot.CanonicalActualOneHoleDeckPath

@[expose] public section
open Set Filter Topology Complex Function unitInterval Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalActualHopMarkCount GeneralMultibrot.CanonicalActualALCoverPinning
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 2000000

/-- Genuine local-to-original same-hole path continuation:
the local lower-lower geometric class forces both original
ideal endpoints into that same lower line. -/
theorem actual_AL_one_hole_path_forces_lower {Y':Set ℂ}{N':Filter ℂ}{P Q:ℂ→ℂ}{h k e:ℝ}
    (G:AF Y' N' Q k)(T:EndTransport P Q id h k)
    {J L J' L':Set ℝ}(α:ProperIdealPath h 0 0 J L)(β:ProperIdealPath k 0 e J' L')
    (hPhys:∀t∈Ioo (0:I) 1,P (α.path t)=Q (β.path t)):e=0:=by
  have hL:Tendsto (T.T∘(actualProperPath α).extend) (𝓝[>] (0:ℝ)) (𝓝 (T.k (α.path 0).re:ℂ)):=
    (T.low _).comp (actual_proper_lower_start_limit α)
  have hB:Tendsto (actualProperPath β).extend (𝓝[>] (0:ℝ)) (𝓝 ((β.path 0).re:ℂ)):=
    (actual_proper_lower_start_limit β).mono_right nhdsWithin_le_nhds
  have hLow:=actual_AL_low_pair_from_limits hL hB (Ioo_mem_nhdsGT one_pos)
  have hLow':∀ε>0,∃t∈Ioo (0:I) 1,(T.T (α.path t)).im<ε∧(β.path t).im<ε:=by
    intro ε hε
    obtain ⟨t,ht,h₁,h₂⟩:=hLow ε hε
    change (T.T ((actualProperPath α).extend t)).im<ε at h₁
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩] at h₁ h₂
    exact ⟨⟨t,ht.1.le,ht.2.le⟩,⟨ht.1,ht.2⟩,h₁,h₂⟩
  obtain ⟨n,hn⟩:=actual_AL_pin_path_deck G (T.d.continuousOn.comp α.path.continuous.continuousOn α.interior)
    β.path.continuous.continuousOn (T.m.comp α.interior) β.interior
    (fun t ht=>(T.c _ (α.interior t ht)).trans (hPhys t ht)) hLow'
  have hR:Tendsto (T.T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝 (T.k (α.path 1).re:ℂ)):=
    (T.low _).comp (actual_proper_lower_finish_limit α)
  have hR':Tendsto (fun t=>T.T ((actualProperPath α).extend t)+(n:ℂ)) (𝓝[<] (1:ℝ))
      (𝓝 ((T.k (α.path 1).re:ℂ)+(n:ℂ))):=hR.add_const (n:ℂ)
  have hEq:(fun t=>T.T ((actualProperPath α).extend t)+(n:ℂ))=ᶠ[𝓝[<] (1:ℝ)](actualProperPath β).extend:=by
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (hn _ ⟨ht.1,ht.2⟩).symm
  have hB':Tendsto (actualProperPath β).extend (𝓝[<] (1:ℝ)) (𝓝 (β.path 1)):=by
    simpa [Path.extend_one] using ((actualProperPath β).continuous_extend.continuousAt (x:=(1:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have he:=tendsto_nhds_unique (hR'.congr' hEq) hB'
  have hIm:=congrArg Complex.im he
  rw [β.finish.2] at hIm
  simpa using hIm.symm

/-- Actual original no-contact path with genuine fine lower-lower
class stays at the one original old flower/ideal line. The two
ordinary coarse phase limits are physical, the terminal one may be
obtained from a completed actual endpoint access (or a far-arc
transition when testing that possibility). A true one-hole O of
the fine obstacle contains no other old holes. -/
theorem actual_AL_no_contact_old_flower_trivial {K A O Y Z:Set ℂ}
    (hK:IsCompact K)(hKn:K.Nonempty)(hKA:K⊆A)(hAO:A⊆O)
    (hO:IsOpen O)(hOs:IsSimplyConnected O)(hOb:IsBounded O)
    (hYK:Y⊆Kᶜ)(hZA:Z⊆Aᶜ)(hZY:Z⊆Y)(hOY:O\K⊆Y)
    {φ θ P Q ξ:ℂ→ℂ}{h k e:ℝ} (EC:ExteriorPair K φ θ)
    (C:UniversalEnd Y (𝓝ˢ K) θ Q k)(F:UniversalEnd Z (𝓝ˢ A) ξ P h)
    (RC:ReflectedOrdinaryEnd θ Q k)
    {J L J' L':Set ℝ}(α:ProperIdealPath h 0 0 J L)(β:ProperIdealPath k 0 e J' L')
    (hPhys:∀t∈Ioo (0:I) 1,P (α.path t)=Q (β.path t))
    {q:ℂ}(hq:‖q‖=1)
    (hTerminal:Tendsto (θ∘Q∘(actualProperPath β).extend) (𝓝[<] (1:ℝ)) (𝓝 q)):
    e=0:=by
  classical
  let v:I:=⟨1/2,by norm_num,by norm_num⟩
  have hv:v∈Ioo (0:I) 1:=by
    change (0:ℝ)<(1/2) ∧ (1/2:ℝ)<1
    constructor <;> norm_num
  obtain ⟨T,Td,Tm,Tp,Tv⟩:=C.af.lift (S h) (isOpen_S h) (convex_S h) P F.af.diff
    (fun z hz=>hZY (F.af.maps hz)) (α.path v) (α.interior v hv) (β.path v) (β.interior v hv) (hPhys v hv).symm
  have hT:∀t∈Ioo (0:I) 1,T (α.path t)=β.path t:=
    C.af.uniq isPreconnected_Ioo (Td.continuousOn.comp α.path.continuous.continuousOn α.interior)
      β.path.continuous.continuousOn (Tm.comp α.interior)
      (fun t ht=>(Tp _ (α.interior t ht)).trans (hPhys t ht)) hv Tv
  obtain ⟨τ,hτ,hLow⟩:=F.af.low O (hO.mem_nhdsSet.mpr hAO)
  let l:=min (α.path 0).re (α.path 1).re-1
  let u:=max (α.path 0).re (α.path 1).re+1
  have hx:(α.path 0).re∈Ioo l u:=⟨by dsimp[l];linarith[min_le_left (α.path 0).re (α.path 1).re],
    by dsimp[u];linarith[le_max_left (α.path 0).re (α.path 1).re]⟩
  have hy:(α.path 1).re∈Ioo l u:=⟨by dsimp[l];linarith[min_le_right (α.path 0).re (α.path 1).re],
    by dsimp[u];linarith[le_max_right (α.path 0).re (α.path 1).re]⟩
  obtain ⟨α',β',ha₀,ha₁,hb₀,hb₁,hRect,hT',_,_,_,hEnd⟩:=actual_fine_gap_pinned_low_rectangle_with_tails
    Td.continuousOn Tm α β hT hτ hx hy
  let g:ℝ→ℂ:=Q∘(actualProperPath β').extend
  have hGm:MapsTo g (Ioo 0 1) (O\K):=by
    intro t ht
    change Q ((actualProperPath β').extend t)∈O\K
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    let t':I:=⟨t,ht.1.le,ht.2.le⟩
    have ht':t'∈Ioo (0:I) 1:=⟨ht.1,ht.2⟩
    change Q (β'.path t')∈O\K
    have heq:Q (β'.path t')=P (α'.path t'):=(congrArg Q (hT' t' ht')).symm.trans (Tp _ (α'.interior t' ht'))
    rw [heq]
    exact ⟨hLow _ (α'.interior t' ht') (hRect t' ht').2.2,
      fun he=>hZA (F.af.maps (α'.interior t' ht')) (hKA he)⟩
  have hGMap:MapsTo (actualProperPath β').extend (Ioo 0 1) (S k):=by
    intro t ht;rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact β'.interior _ ⟨ht.1,ht.2⟩
  have hGc:ContinuousOn g (Ioo 0 1):=C.af.diff.continuousOn.comp (actualProperPath β').continuous_extend.continuousOn hGMap
  have hStart:Tendsto (θ∘g) (𝓝[>] (0:ℝ)) (𝓝 (RC.axisPhase (β'.path 0).re)):=
    (actual_reflected_general_phase RC _).comp (actual_proper_lower_start_limit β')
  have hFinish:Tendsto (θ∘g) (𝓝[<] (1:ℝ)) (𝓝 q):=by
    refine hTerminal.congr' ?_
    filter_upwards [hEnd] with t ht
    exact congrArg (θ∘Q) ht.symm
  obtain ⟨Q₀,k₀,C₀,hFib,⟨RC₀⟩⟩:=actual_one_hole_universal_end EC hK hKn hO hOs hOb (hKA.trans hAO)
  obtain ⟨β₀,_,_,hβP⟩:=actual_one_hole_path_from_physical (hO.sdiff hK.isClosed) EC (fun _ hz=>hz.2)
    C₀.af RC₀ hFib hGc hGm (RC.axisPhase_norm _) hq hStart hFinish
  obtain ⟨DC⟩:=actual_end_transport (Y:=O\K) (J:=id) EC (fun _ hz=>hz.2) hYK C₀ C differentiableOn_id
    (fun _ hz=>hOY hz) (show (univ:Set ℂ)∈𝓝ˢ K from univ_mem) (fun _ _=>rfl)
  have hbPhys:∀t∈Ioo (0:I) 1,Q₀ (β₀.path t)=Q (β'.path t):=by
    intro t ht;rw [hβP t ht];change Q ((actualProperPath β').extend (t:ℝ))=Q (β'.path t)
    rw [Path.extend_apply _ t.2]
    rfl
  exact actual_AL_one_hole_path_forces_lower C.af DC β₀ β' hbPhys

end GeneralMultibrot.CanonicalFullContinuum
