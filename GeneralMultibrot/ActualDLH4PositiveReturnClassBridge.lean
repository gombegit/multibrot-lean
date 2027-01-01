/- Common positive-return proper class, without identifying the inclusion
vertical and the positive return. This is a bridge for the SAME literal
source proper middle, not for independently selected measured records.
Source only. -/
module
public import GeneralMultibrot.ActualDLH4ReferencePinning
public import GeneralMultibrot.ActualDLH4PinnedReturnProperArc
public import GeneralMultibrot.ActualALLinkedReferenceArcEquiv
public import GeneralMultibrot.CanonicalActualGapMarkedClass
@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPathUniqueness
open GeneralMultibrot.ActualALMeasuredSelection
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
local notation "Ipar"=>Ioo (0:ℝ) 1

/-- The actual two-end return square itself gives the positive-return
proper path of the literal retained middle, in the SAME target Arc b.
No premise identifying it with the inclusion vertical line. -/
theorem actual_H4_positive_return_proper_class {ι κ:Type*}{X Y:Set ℂ}{N:ι→Filter ℂ}{M:κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys X N P h)(HT:Sys Y M Q k)(a:Arc P h)(b:Arc Q k)
    {F:ℂ→ℂ}
    (C₁:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (C₂:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    (hSq:∀z∈S (h a.e),b.T (C₁.T z)=C₂.T (a.T z))
    (π:ProperIdealPath (h a.e) 0 (h a.e) univ a.J):
    ∃ζ:ProperIdealPath (k b.e) 0 (k b.e) univ b.J,
      (∀t∈Ioo (0:I) 1,ζ.path t=C₁.T (π.path t))∧
      ∀t∈Ioo (0:I) 1,Q b.e (ζ.path t)=F (P a.e (π.path t)):=by
  obtain ⟨v,hc,hm,hlo,hFar⟩:=actual_H4_proper_marked_limits HS a π
  let p:ℝ→ℂ:=(actualProperPath π).extend
  let q:ℝ→ℂ:=C₁.T∘p
  have hqc:ContinuousOn q Ipar:=C₁.Td.continuousOn.comp hc hm
  have hqm:MapsTo q Ipar (S (k b.e)):=C₁.Tm.comp hm
  have hqlo:Tendsto q (𝓝[>] (0:ℝ)) (𝓝 (C₁.b ((π.path 0).re):ℂ)):=
    (C₁.blo _).comp hlo
  have hqFar:Tendsto (b.T∘q) (𝓝[<] (1:ℝ)) (𝓝[S (k b.f)] (C₂.b v:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · refine ((C₂.blo v).comp hFar).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      exact (hSq _ (hm ht)).symm
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      exact b.L.m (hqm ht)
  obtain ⟨r,_,_,hrJ,hr,_⟩:=actual_far_boundary_both HT b
  have hqhi:Tendsto q (𝓝[<] (1:ℝ)) (𝓝 ((r (C₂.b v):ℂ)+(k b.e:ℂ)*Complex.I)):=by
    refine (((hr (C₂.b v)).mono_right nhdsWithin_le_nhds).comp hqFar).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    exact b.L.l _ (hqm ht)
  obtain ⟨ζ,hζ0,hζ1,hζ⟩:=actual_complete_strip_path (e:=0) (f:=k b.e) hqc hqm hqlo hqhi
    (by simp) (by simp)
  have hJ:(ζ.path 1).re∈b.J:=by rw [hζ1];simpa using hrJ (mem_univ (C₂.b v))
  let ζ':ProperIdealPath (k b.e) 0 (k b.e) univ b.J:=
    ⟨ζ.path,ζ.interior,ζ.start,⟨hJ,ζ.finish.2⟩⟩
  have hExact(t:I)(ht:t∈Ioo (0:I) 1):ζ'.path t=C₁.T (π.path t):=by
    change ζ.path t=_
    rw [hζ t ht]
    change C₁.T ((actualProperPath π).extend (t:ℝ))=_
    rw [Path.extend_apply _ t.2]
    rfl
  exact ⟨ζ',hExact,fun t ht=>(congrArg (Q b.e) (hExact t ht)).trans (C₁.phys _ (π.interior t ht))⟩

/-- If the independently presented AL canonical occurrence is actually
the positive-return projection of the retained DL source middle, then
the two canonical target classes are exactly the same oriented class.
The inclusion Jg and its original vertical chart are not modified. -/
theorem actual_H4_positive_return_AL_class_bridge {ι κ:Type*}{X Y:Set ℂ}{N:ι→Filter ℂ}{M:κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys X N P h)(HT:Sys Y M Q k)(a:Arc P h)(b b':Arc Q k)
    {F:ℂ→ℂ}
    (C₁:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (C₂:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    (hSq:∀z∈S (h a.e),b.T (C₁.T z)=C₂.T (a.T z))
    (π:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (α:ProperIdealPath (k b'.e) 0 (k b'.e) univ b'.J)
    (hSame:∀t∈Ioo (0:I) 1,Q b'.e (α.path t)=F (P a.e (π.path t))):
    ∃ζ:ProperIdealPath (k b.e) 0 (k b.e) univ b.J,
      (∀t∈Ioo (0:I) 1,ζ.path t=C₁.T (π.path t))∧b'.Eqv b:=by
  obtain ⟨ζ,hζ,hPhys⟩:=actual_H4_positive_return_proper_class HS HT a b C₁ C₂ hSq π
  exact ⟨ζ,hζ,actual_AL_same_proper_reference_eqv HT b' b α ζ
    (fun t ht=>(hSame t ht).trans (hPhys t ht).symm)⟩

/-- Exact native deck of the same measured positive-return lift
determines the whole AL star-reference rebase in the original selected DL
target Arc. Not a freely chosen displacement after selection. -/
theorem actual_H4_positive_return_fixed_class_rebase
    {ι κ:Type*}{X Y:Set ℂ}{N:ι→Filter ℂ}{M:κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys X N P h)(HT:Sys Y M Q k)(a:Arc P h)(b b':Arc Q k)
    {F:ℂ→ℂ}
    (C₁:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (C₂:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    (hSq:∀z∈S (h a.e),b.T (C₁.T z)=C₂.T (a.T z))
    (π:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (α ξ:ProperIdealPath (k b'.e) 0 (k b'.e) univ b'.J)
    (hSame:∀t∈Ioo (0:I) 1,Q b'.e (α.path t)=F (P a.e (π.path t))):
    ∃n:ℤ,∃ξ':ProperIdealPath (k b.e) 0 (k b.e) univ b.J,
      (∀t∈Ioo (0:I) 1,C₁.T (π.path t)=α.path t+n)∧
      (∀t:I,ξ'.path t=ξ.path t+n)∧
      (∀t∈Ioo (0:I) 1,Q b.e (ξ'.path t)=Q b'.e (ξ.path t)):=by
  obtain ⟨ζ,hζ,hPhys⟩:=actual_H4_positive_return_proper_class HS HT a b C₁ C₂ hSq π
  have hProj(t:I)(ht:t∈Ioo (0:I) 1):Q b'.e (α.path t)=Q b.e (ζ.path t):=
    (hSame t ht).trans (hPhys t ht).symm
  obtain ⟨_,_,_,_,hα⟩:=actual_H4_proper_marked_limits HT b' α
  obtain ⟨_,_,_,_,hζLim⟩:=actual_H4_proper_marked_limits HT b ζ
  obtain ⟨he,hf,n,m,hStart,_,hArc⟩:=actual_equal_nontrivial_path_decks HT b' b α ζ hProj hα hζLim
  obtain ⟨he',n',hn'⟩:=actual_equal_proper_initial_deck HT α ζ hProj
  have hn:n'=n:=by
    have hReal:=congrArg Complex.re (hn' 0)
    simp only [add_re,intCast_re] at hReal
    exact_mod_cast (add_left_cancel (hReal.symm.trans hStart))
  subst n'
  obtain ⟨ξ',hξ',hProj'⟩:=actual_AL_exact_oriented_reference_rebase HT he hf n m hArc ξ
  exact ⟨n,ξ',fun t ht=>(hζ t ht).symm.trans (hn' t),hξ',hProj'⟩

end GeneralMultibrot.ActualDLRealAttachment
