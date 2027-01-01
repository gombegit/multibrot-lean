/- Reverse the SAME actual selected essential inverse pair with
its exact terminal transition, not a new target-class choice.
This supplies the actual last-end endpoint replacement and both
periodic ends of a no-contact essential class. -/
module
public import GeneralMultibrot.ActualALSelectedEssentialGap
public import GeneralMultibrot.CanonicalActualReverseProperEnd

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualALSelectedEssentialGap GeneralMultibrot.CanonicalActualHopMarkCount
noncomputable section
namespace GeneralMultibrot.ActualALReverseSelectedGap
set_option maxHeartbeats 2100000

def reversePhysical (g:C(I,ℂ)):C(I,ℂ):=⟨g∘unitInterval.symm,g.continuous.comp unitInterval.continuous_symm⟩

theorem actual_reverse_literal_terminal_limit {P P' T U:ℂ→ℂ}{h k e f:ℝ}
    (L:Lift P P' h k T U)
    {J K J' K':Set ℝ}(α:ProperIdealPath h 0 e J K)(β:ProperIdealPath k 0 f J' K')
    (hEq:∀t∈Ioo (0:I) 1,β.path (unitInterval.symm t)=T (α.path t)):
    Tendsto (U∘(actualProperPath β).extend) (𝓝[<] (1:ℝ)) (𝓝[S h] ((α.path 0).re:ℂ)):=by
  have hInv(t:I)(ht:t∈Ioo (0:I) 1):U (β.path t)=α.path (unitInterval.symm t):=by
    have ht':unitInterval.symm t∈Ioo (0:I) 1:=by
      change 0<1-(t:ℝ)∧1-(t:ℝ)<1
      exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    have e':=hEq (unitInterval.symm t) ht'
    rw [unitInterval.symm_symm] at e'
    rw [e',L.l _ (α.interior _ ht')]
  simpa only [id_comp] using (actual_second_end_limit_of_reverse β α hInv (V:=id)
    (show Tendsto (id∘(actualProperPath α).extend) (𝓝[>] (0:ℝ)) (𝓝[S h] ((α.path 0).re:ℂ)) from by
      simpa only [id_comp] using actual_proper_lower_start_limit α))

/-- For either exact selected gap kind, reverse both physical
paths in the same inverse strip chart and retain the original
lower marks as far limits. Every real interval is exactly swapped. -/
theorem actual_AL_reverse_selected_gap {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (HS:Sys Y N P h){M:ι→Set ℝ}{F:ℂ→ℂ}{g δ:C(I,ℂ)}(D:Selection P h M F g δ):
    ∃E:Selection P h M F (reversePhysical g) (reversePhysical δ),
      E.near=D.far∧E.far=D.near∧E.T=D.T'∧E.T'=D.T∧
      E.lo=D.lo'∧E.hi=D.hi'∧E.lo'=D.lo∧E.hi'=D.hi∧
      ∀t∈Ioo (0:I) 1,E.α.path (unitInterval.symm t)=D.T (D.α.path t)∧
        E.β.path (unitInterval.symm t)=D.T (D.β.path t):=by
  have hRevI(t:I)(ht:t∈Ioo (0:I) 1):unitInterval.symm t∈Ioo (0:I) 1:=by
    change 0<1-(t:ℝ)∧1-(t:ℝ)<1
    exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have hR:∃f:ℝ,∃α β:ProperIdealPath (h D.far) 0 f univ univ,
      α.path 0=(D.x:ℂ)∧β.path 0=(D.y:ℂ)∧
      ((D.far=D.near∧f=0∧D.T'=id∧D.T=id)∨(f=h D.far∧Nt (h D.far) (h D.near) D.T'))∧
      (∀t∈Ioo (0:I) 1,α.path (unitInterval.symm t)=D.T (D.α.path t))∧
      (∀t∈Ioo (0:I) 1,β.path (unitInterval.symm t)=D.T (D.β.path t)):=by
    rcases D.kind with ⟨he,hh,hT,hT'⟩|⟨hh,hn⟩
    · have hA:Tendsto (D.T∘(actualProperPath D.α).extend) (𝓝[>] (0:ℝ)) (𝓝[S (h D.far)] ((D.α.path 0).re:ℂ)):=by
        rw[hT,←he,id_comp];exact actual_proper_lower_start_limit D.α
      have hB:Tendsto (D.T∘(actualProperPath D.β).extend) (𝓝[>] (0:ℝ)) (𝓝[S (h D.far)] ((D.β.path 0).re:ℂ)):=by
        rw[hT,←he,id_comp];exact actual_proper_lower_start_limit D.β
      obtain ⟨α,hα0,_,hα,_⟩:=actual_reverse_proper_end D.lift D.α (f:=0) (by simp) hA D.αfar
      obtain ⟨β,hβ0,_,hβ,_⟩:=actual_reverse_proper_end D.lift D.β (f:=0) (by simp) hB D.βfar
      exact ⟨0,α,β,hα0,hβ0,Or.inl ⟨he.symm,rfl,hT',hT⟩,hα,hβ⟩
    · let a:Arc P h:=⟨D.near,D.far,D.T,D.T',D.lift,hn⟩
      let α₀:ProperIdealPath (h D.near) 0 (h D.near) univ univ:=
        ⟨D.α.path,D.α.interior,D.α.start,⟨D.α.finish.1,D.α.finish.2.trans hh⟩⟩
      let β₀:ProperIdealPath (h D.near) 0 (h D.near) univ univ:=
        ⟨D.β.path,D.β.interior,D.β.start,⟨D.β.finish.1,D.β.finish.2.trans hh⟩⟩
      obtain ⟨α,hα0,hα,_⟩:=actual_reverse_nontrivial_proper HS a α₀ D.αfar
      obtain ⟨β,hβ0,hβ,_⟩:=actual_reverse_nontrivial_proper HS a β₀ D.βfar
      exact ⟨h D.far,α,β,hα0,hβ0,Or.inr ⟨rfl,(a.rev HS.pos).N⟩,hα,hβ⟩
  obtain ⟨f,α,β,hα0,hβ0,hKind,hα,hβ⟩:=hR
  have hPhysα(t:I)(ht:t∈Ioo (0:I) 1):P D.far (α.path t)=reversePhysical g t:=by
    have e:=hα (unitInterval.symm t) (hRevI t ht)
    rw[unitInterval.symm_symm] at e
    rw[e,D.lift.c _ (D.α.interior _ (hRevI t ht))]
    exact D.physicalOrig _ (hRevI t ht)
  have hPhysβ(t:I)(ht:t∈Ioo (0:I) 1):F (P D.far (β.path t))=reversePhysical δ t:=by
    have e:=hβ (unitInterval.symm t) (hRevI t ht)
    rw[unitInterval.symm_symm] at e
    rw[e,D.lift.c _ (D.β.interior _ (hRevI t ht))]
    exact D.physicalNew _ (hRevI t ht)
  let E:Selection P h M F (reversePhysical g) (reversePhysical δ):={
    near:=D.far
    far:=D.near
    height:=f
    T:=D.T'
    T':=D.T
    lift:=D.lift.symm
    kind:=hKind
    α:=α
    β:=β
    lo:=D.lo'
    hi:=D.hi'
    lo':=D.lo
    hi':=D.hi
    nearMarked:=D.farMarked
    farMarked:=D.nearMarked
    αnear:=by rw[hα0,ofReal_re];exact D.xFar
    βnear:=by rw[hβ0,ofReal_re];exact D.yFar
    x:=(D.α.path 0).re
    y:=(D.β.path 0).re
    xFar:=D.αnear
    yFar:=D.βnear
    αfar:=actual_reverse_literal_terminal_limit D.lift D.α α hα
    βfar:=actual_reverse_literal_terminal_limit D.lift D.β β hβ
    physicalOrig:=hPhysα
    physicalNew:=hPhysβ}
  exact ⟨E,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun t ht=>⟨hα t ht,hβ t ht⟩⟩

end GeneralMultibrot.ActualALReverseSelectedGap
