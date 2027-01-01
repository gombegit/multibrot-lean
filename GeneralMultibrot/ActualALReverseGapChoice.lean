/- Reverse the SAME literal selected invariant gap. This preserves
the actual translated side pair, reversing a trivial/hop when
appropriate, and the chosen physical avoiding target path. -/
module
public import GeneralMultibrot.ActualALGapRegistrySelection
public import GeneralMultibrot.ActualALReverseSelectedGap

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.ActualALGapRegistrySelection GeneralMultibrot.ActualALReverseSelectedGap
noncomputable section
namespace GeneralMultibrot.ActualALReverseGapChoice
set_option maxHeartbeats 1700000

theorem actual_AL_reverse_gap_choice {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (HS:Sys Y N P h){b:ℕ}(l u:ι→Fin b→ℝ)(M:ι→Set ℝ)(F:ℂ→ℂ)
    (g:C(I,ℂ)){Bad Cusp:Set ℂ}
    (A:ActualAvoidingChoice (P:=P) (h:=h) l u M F g Bad Cusp):
    ActualAvoidingChoice (P:=P) (h:=h) l u M F (reversePhysical g) Bad Cusp:=by
  have hs(t:I)(ht:t∈Ioo (0:I) 1):unitInterval.symm t∈Ioo (0:I) 1:=by
    change 0<1-(t:ℝ)∧1-(t:ℝ)<1
    exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  rcases A with hHop|⟨δ,⟨D⟩,hδ₀,hδ₁,hδ⟩
  · obtain ⟨i,a,k,n,m,α,hx,hy,hPhys,hRel⟩:=hHop
    let β:ProperIdealPath (h i) 0 0 univ univ:=
      ⟨reversePhysical α.path,fun t ht=>α.interior _ (hs t ht),by simpa[reversePhysical] using α.finish,
        by simpa[reversePhysical] using α.start⟩
    refine Or.inl ⟨i,k,a,m,n,β,?_,?_,fun t ht=>hPhys _ (hs t ht),?_⟩
    · simpa[β,reversePhysical] using hy
    · simpa[β,reversePhysical] using hx
    · rcases hRel with ⟨he,he'⟩|he|he
      · exact Or.inl ⟨he.symm,he'.symm⟩
      · exact Or.inr (Or.inr he)
      · exact Or.inr (Or.inl he)
  · obtain ⟨R,_⟩:=actual_AL_reverse_selected_gap HS D
    exact Or.inr ⟨reversePhysical δ,⟨R⟩,by simpa[reversePhysical] using hδ₁,
      by simpa[reversePhysical] using hδ₀,fun t ht=>hδ _ (hs t ht)⟩

end GeneralMultibrot.ActualALReverseGapChoice
