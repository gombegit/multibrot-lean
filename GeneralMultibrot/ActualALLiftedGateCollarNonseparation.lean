/- Actual individual standard line avoidance, in the exact
full universal cover of the requested horizontal whole
Arc. Pin the true standard radial lift, use actual same-
gate Arc equivalence to align the avoiding vertical, and
then compare its actual whole ordinary end intervals.
Consequently the two requested true lifted low collars
are not separated by this literal standard line.
Recovered source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALLiftedStandardHPTrace
public import GeneralMultibrot.ActualALNontrivialWholeIdeal
public import GeneralMultibrot.ActualALHPBoundaryJoin
public import GeneralMultibrot.ActualALWholeArcEqvPin
public import GeneralMultibrot.ActualALExactOuterGeodesicAvoidance

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualStripStandardAvoidance
open GeneralMultibrot.PrimitiveLiftedLines GeneralMultibrot.PrimitiveLineSimultaneous
open GeneralMultibrot.ActualALMarkedGeodesicPromotion GeneralMultibrot.CanonicalActualIntrinsicWideRealization
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 5600000

theorem actual_AL_ordinary_HP_low_collar {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h){base e:ι}
    {T T':ℂ→ℂ}(L:Lift (P e) (P base) (h e) (h base) T T') (x:ℝ)
    {s:ℝ}(hs:0<s):
    ∀ᶠ z in 𝓝[upperHP] (hpEndMark H L x:ℂ),T' (sl (h base) z)∈S s:=by
  let m:=hpEndOrdinaryPoint H L x
  have hLim:=m.inverse_limit
  have hMem:=hLim.eventually self_mem_nhdsWithin
  have hIm:=((continuous_im.continuousAt.tendsto).comp
    (hLim.mono_right nhdsWithin_le_nhds)).eventually (gt_mem_nhds (show (x:ℂ).im<s by simpa))
  filter_upwards [hMem,hIm] with z h₁ h₂
  exact ⟨h₁.1,h₂⟩

theorem actual_AL_lifted_gate_collar_join
    {ι κ:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(C:Arc P h){out:ι}(hCe:C.e≠out)(hCf:C.f≠out)
    (γ:ProperIdealPath (h C.e) 0 (h C.e) univ C.J)
    {τ υ:ℝ}(hτ:0<τ)(hυ:0<υ)
    (ℓ:κ→ℝ→Y)(hℓ:∀i,IsClosedEmbedding (ℓ i))
    (e:LiftIndex (actualPlaneProjection H C.e) ℓ→(ℂ≃ₜℂ))
    (hProj:∀a (t:ℝ),actualPlaneProjection H C.e (e a (t:ℂ))=ℓ a.1 t)
    (hDis:∀a b,a≠b→Disjoint (line e a) (line e b))(hLF:LocallyFinite (line e))
    (hUnion:(⋃a,line e a)=(actualPlaneProjection H C.e) ⁻¹' (⋃i,range (ℓ i)))
    (a:LiftIndex (actualPlaneProjection H C.e) ℓ)
    (D E:Arc P h)(hEq:D.Eqv E)(hD:D.f=out)(hd:D.e≠out)
    (α:ProperIdealPath (h D.e) 0 (h D.e) univ D.J)
    (β:ProperIdealPath (h E.e) 0 (h E.e) univ E.J)
    (hTrace:(P D.e∘α.path) '' Ioo (0:I) 1=Subtype.val '' range (ℓ a.1))
    (hβI:InjOn (P E.e∘β.path) (Ioo (0:I) 1))
    (hAvoid:Disjoint ((P C.e∘γ.path) '' Ioo (0:I) 1) ((P E.e∘β.path) '' Ioo (0:I) 1)):
    let K:=actual_plane_canonical_strip (H.pos C.e)
    ∃u:ℂ,(K u:ℂ)∈S τ∧∃v:ℂ,C.T (K v)∈S υ∧
      JoinedIn (line e a)ᶜ u v:=by
  classical
  let K:=actual_plane_canonical_strip (H.pos C.e)
  let J:=actual_AL_plane_HP_homeomorph (H.pos C.e)
  let H₀:=identityEndLift (P C.e) (h C.e)
  let H₁:=C.L.symm.trans H₀
  obtain ⟨w,ω,hω,hωK,hωP⟩:=actual_AL_proper_arc_HP_path H C H₀ γ
  obtain ⟨T,T',L,v,crosscut,hcrosscut,hcrosscutP,hcrosscutTrace⟩:=actual_AL_pin_standard_HP_trace H C.e ℓ hℓ e hProj hDis hLF hUnion a D α hTrace
  obtain ⟨β',hβ'⟩:=actual_AL_pin_whole_arc_equiv H D E hEq β
  obtain ⟨v',crosscutAlt,hcrosscutAlt,_,hcrosscutAltP⟩:=actual_AL_proper_arc_HP_path H D L β'
  let cStart:=range (hpEndMark H H₀)
  let cEnd:=range (hpEndMark H H₁)
  let U:=range (hpEndMark H L)
  let V:=range (hpEndMark H (D.L.symm.trans L))
  have hII:Disjoint cStart cEnd:=actual_AL_nontrivial_whole_ideal_disjoint H C H₀
  have hUV:Disjoint U V:=actual_AL_nontrivial_whole_ideal_disjoint H D L
  have hIV:Disjoint cStart V:=(actual_AL_whole_ordinary_overlap H H₀ (D.L.symm.trans L)).resolve_right
    (fun h=>hCe (h.1.trans hD))
  have hI'V:Disjoint cEnd V:=(actual_AL_whole_ordinary_overlap H H₁ (D.L.symm.trans L)).resolve_right
    (fun h=>hCf (h.1.trans hD))
  have hIU:Disjoint cStart U∨cStart=U:=(actual_AL_whole_ordinary_overlap H H₀ L).imp id And.right
  have hI'U:Disjoint cEnd U∨cEnd=U:=(actual_AL_whole_ordinary_overlap H H₁ L).imp id And.right
  have hI:=actual_AL_whole_ordinary_open_interval H H₀
  have hI':=actual_AL_whole_ordinary_open_interval H H₁
  have hU:=actual_AL_whole_ordinary_open_interval H L
  have hV:=actual_AL_whole_ordinary_open_interval H (D.L.symm.trans L)
  let ag:=hpEndMark H H₀ (γ.path 0).re
  let bg:=hpEndMark H H₁ w
  let xg:=hpEndMark H L (β'.path 0).re
  let yg:=hpEndMark H (D.L.symm.trans L) v'
  let x:=hpEndMark H L (α.path 0).re
  let y:=hpEndMark H (D.L.symm.trans L) v
  have hxg:xg∈U:=mem_range_self _
  have hyg:yg∈V:=mem_range_self _
  have hx:x∈U:=mem_range_self _
  have hy:y∈V:=mem_range_self _
  have hNe:xg≠yg:=fun he=>disjoint_left.1 hUV (he ▸ hxg) hyg
  have hGeoI:InjOn (physicalHP (P C.e) (h C.e)∘crosscutAlt) (Ioo (0:I) 1):=by
    intro s hs t ht he
    apply hβI hs ht
    change physicalHP (P C.e) (h C.e) (crosscutAlt s)=physicalHP (P C.e) (h C.e) (crosscutAlt t) at he
    rwa [hcrosscutAltP s hs,hcrosscutAltP t ht,hβ' s hs,hβ' t ht] at he
  have hcrosscutI:=actual_AL_simple_HP_from_physical hNe crosscutAlt hcrosscutAlt hGeoI
  have hDA:Disjoint (crosscutAlt '' Ioo (0:I) 1) (ω '' Ioo (0:I) 1):=by
    rw [disjoint_left]
    rintro z ⟨s,hs,he⟩ ⟨t,ht,he'⟩
    have hEq':P E.e (β.path s)=P C.e (γ.path t):=by
      rw [←hβ' s hs,←hcrosscutAltP s hs,←hωP t ht,he,he']
    exact disjoint_left.1 hAvoid ⟨t,ht,rfl⟩ ⟨s,hs,hEq'⟩
  have hNon:HPNonlinked xg yg ag bg:=actual_HP_marked_nonlink_one_simple crosscutAlt ω hcrosscutI hcrosscutAlt hω hDA
  obtain ⟨a',ha',b',hb',haN,hbN,hSame⟩:=actual_AL_whole_interval_nonseparation hI.2 hI'.2 hU.2 hV.2 hU.1 hII hUV hIV hI'V hIU hI'U
    (mem_range_self (γ.path 0).re :ag∈cStart) (mem_range_self w :bg∈cEnd) hxg hyg hx hy hNon
  obtain ⟨s,hs⟩:=ha'
  obtain ⟨t,ht⟩:=hb'
  let UHP:={z:ℂ|sl (h C.e) z∈S τ}
  let VHP:={z:ℂ|C.T (sl (h C.e) z)∈S υ}
  have hAU:∀ᶠ z in 𝓝[upperHP] (a':ℂ),z∈UHP:=by
    rw [←hs]
    exact actual_AL_ordinary_HP_low_collar H H₀ s hτ
  have hBV:∀ᶠ z in 𝓝[upperHP] (b':ℂ),z∈VHP:=by
    rw [←ht]
    exact actual_AL_ordinary_HP_low_collar H H₁ t hυ
  obtain ⟨u,hu,v,hv,η,hη⟩:=actual_AL_HP_same_side_collar_join crosscut hcrosscut haN hbN hSame hAU hBV
  let uHP:upperHP:=⟨u,(η.source ▸ hη 0).1⟩
  let vHP:upperHP:=⟨v,(η.target ▸ hη 1).1⟩
  let ηHP:Path uHP vHP:=⟨⟨fun t=>⟨η t,(hη t).1⟩,η.continuous.subtype_mk _⟩,
    Subtype.ext η.source,Subtype.ext η.target⟩
  let ηPlane:=ηHP.map J.symm.continuous
  refine ⟨J.symm uHP,?_,J.symm vHP,?_,ηPlane,?_⟩
  · change (K (K.symm ((actual_AL_strip_HP_homeomorph (H.pos C.e)).symm uHP)):ℂ)∈S τ
    rw [K.apply_symm_apply];exact hu
  · change C.T (K (K.symm ((actual_AL_strip_HP_homeomorph (H.pos C.e)).symm vHP)))∈S υ
    rw [K.apply_symm_apply];exact hv
  · intro t he
    change J.symm (ηHP t)∈line e a at he
    rw [←hcrosscutTrace] at he
    obtain ⟨r,hr⟩:=he
    have hh:=J.symm.injective hr
    exact (hη t).2 ⟨r,(congrArg Subtype.val hh)⟩

end GeneralMultibrot.ActualALMeasuredSelection
