/- Complete one proper target reference in the original canonical
marked H1 class, using both actual beta half paths. The original
H1 proper star reference fixes both corner lifts on its common
star disk; the new physical halves are lifted there, with exactly
the same interior star pin. No independent far reference or
whole-path deck change. -/
module
public import GeneralMultibrot.ActualDLH4PinnedTwoHalfProperArc
public import GeneralMultibrot.ActualDLH4ProjectedWholeHalfOldLine
@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment

theorem actual_H4_complete_selected_beta_reference {ι:Type*}
    {Y Z W₀ W₁ K₀ K₁ O₀ O₁:Set ℂ}{N:ι→Filter ℂ}{Q:ι→ℂ→ℂ}{k:ι→ℝ}
    (HT:Sys Y N Q k)(b:Arc Q k)
    {P₀ P₁ φ₀ θ₀ φ₁ θ₁:ℂ→ℂ}{r₀ r₁:ℝ}
    (A₀:AF W₀ (𝓝ˢ K₀) P₀ r₀)(A₁:AF W₁ (𝓝ˢ K₁) P₁ r₁)
    (Ext₀:ExteriorPair K₀ φ₀ θ₀)(Ext₁:ExteriorPair K₁ φ₁ θ₁)
    (R₀:ReflectedOrdinaryEnd θ₀ P₀ r₀)(R₁:ReflectedOrdinaryEnd θ₁ P₁ r₁)
    (hW₀:IsOpen W₀)(hW₁:IsOpen W₁)(hWY₀:W₀⊆Y)(hWY₁:W₁⊆Y)
    (hWK₀:W₀⊆K₀ᶜ)(hWK₁:W₁⊆K₁ᶜ)(hK₀:IsCompact K₀)(hK₁:IsCompact K₁)
    (hC₀:IsPreconnected (Z∩W₀))(hC₁:IsPreconnected (Z∩W₁))
    (hFib₀:∀z∈S r₀,∀w∈S r₀,P₀ z=P₀ w→∃n:ℤ,w=z+n)
    (hFib₁:∀z∈S r₁,∀w∈S r₁,P₁ z=P₁ w→∃n:ℤ,w=z+n)
    (E₀:EndTransport P₀ (Q b.e) id r₀ (k b.e))(E₁:EndTransport P₁ (Q b.f) id r₁ (k b.f))
    (hO₀:O₀∈N b.e)(hOW₀:O₀∩Y⊆W₀)(hO₁:O₁∈N b.f)(hOW₁:O₁∩Y⊆W₁)
    (ζold:ProperIdealPath (k b.e) 0 (k b.e) univ b.J)(ξ:C(I,ℂ))
    (hξ:∀t∈Ioo (0:I) 1,ξ t∈Z)
    (hZ:IsOpen Z){L:ℂ→ℂ}(Lc:ContinuousOn L Z)(Lm:MapsTo L Z (S (k b.e)))
    (Lp:∀z∈Z,Q b.e (L z)=z)(hL:∀t∈Ioo (0:I) 1,L (ξ t)=ζold.path t)
    {p₀ p₁ β:ℂ}(hp₀:p₀∈K₀)(hp₁:p₁∈K₁)(hβ:β∈Z)
    (Γ₀:Path p₀ β)(Γ₁:Path p₁ β)
    (hΓ₀:∀t∈Ioo (0:I) 1,Γ₀ t∈W₀)(hΓ₁:∀t∈Ioo (0:I) 1,Γ₁ t∈W₁):
    ∃ζ:ProperIdealPath (k b.e) 0 (k b.e) univ b.J,
      ζ.path (H4half 1)=L β∧
      (∀t:I,0<t→Q b.e (ζ.path (H4half t))=Γ₀ t)∧
      (∀t∈Ioo (0:I) 1,Q b.e (ζ.path ⟨1-(t:ℝ)/2,by linarith [t.2.2],by linarith [t.2.1]⟩)=Γ₁ t):=by
  have hCorners₀:∀z∈Z∩W₀,L z∈E₀.T '' S r₀:=by
    intro z hz
    -- A far witness exists on the SAME original proper path.
    obtain ⟨v,vc,vm,vlo,vhi⟩:=actual_H4_proper_marked_limits HT b ζold
    obtain ⟨τ,hτ,hLow⟩:=actual_H4_canonical_low_in_whole_host HT A₁ E₁ hW₁ hWY₁ hO₁ hOW₁
    have hEv:∀ᶠ t:ℝ in 𝓝[<] 1,(b.T ((actualProperPath ζold).extend t)).im<τ:=
      ((continuous_im.tendsto _).comp (vhi.mono_right nhdsWithin_le_nhds)).eventually
        (gt_mem_nhds (by simpa using hτ.1))
    obtain ⟨t,ht,hτt⟩:=((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT (one_pos : (0:ℝ) < 1))).and hEv).exists
    let u:I:=⟨t,ht.1.le,ht.2.le⟩
    have hm:b.T (ζold.path u)∈S τ:=⟨(b.L.m (ζold.interior u ht)).1,
      by rw [Path.extend_apply _ u.2] at hτt; exact hτt⟩
    obtain ⟨w,hw,he⟩:=hLow _ hm
    have hW:ξ u∈W₁:=by
      rw [←Lp _ (hξ u ht),hL u ht,←b.L.l _ (ζold.interior u ht),←he,b.L.symm.c _ (E₁.m hw),E₁.c _ hw]
      exact A₁.maps hw
    obtain ⟨v,hv,v',hv',_,_,hV,_⟩:=actual_H4_proper_star_corners HT b
      hW₀ hW₁ hWY₀ hWY₁ hC₀ hC₁ A₀ A₁ E₀ E₁ hO₀ hOW₀ hO₁ hOW₁ ζold ξ hξ Lc Lm Lp hL hz ⟨hξ u ht,hW⟩
    exact ⟨v,hv,hV⟩
  have hCorners₁:∀z∈Z∩W₁,b.T (L z)∈E₁.T '' S r₁:=by
    intro z hz
    obtain ⟨v,vc,vm,vlo,vhi⟩:=actual_H4_proper_marked_limits HT b ζold
    obtain ⟨τ,hτ,hLow⟩:=actual_H4_canonical_low_in_whole_host HT A₀ E₀ hW₀ hWY₀ hO₀ hOW₀
    have hEv:∀ᶠ t:ℝ in 𝓝[>] 0,((actualProperPath ζold).extend t).im<τ:=
      ((continuous_im.tendsto _).comp (vlo.mono_right nhdsWithin_le_nhds)).eventually
        (gt_mem_nhds (by simpa using hτ.1))
    obtain ⟨t,ht,hτt⟩:=((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT (one_pos : (0:ℝ) < 1))).and hEv).exists
    let u:I:=⟨t,ht.1.le,ht.2.le⟩
    have hm:ζold.path u∈S τ:=⟨(ζold.interior u ht).1,
      by rw [Path.extend_apply _ u.2] at hτt; exact hτt⟩
    obtain ⟨w,hw,he⟩:=hLow _ hm
    have hW:ξ u∈W₀:=by
      rw [←Lp _ (hξ u ht),hL u ht,←he,E₀.c _ hw]
      exact A₀.maps hw
    obtain ⟨v,hv,v',hv',_,_,_,hV⟩:=actual_H4_proper_star_corners HT b
      hW₀ hW₁ hWY₀ hWY₁ hC₀ hC₁ A₀ A₁ E₀ E₁ hO₀ hOW₀ hO₁ hOW₁ ζold ξ hξ Lc Lm Lp hL ⟨hξ u ht,hW⟩ hz
    exact ⟨v',hv',hV⟩
  let Lfar:=b.T ∘ L
  have Lfc:ContinuousOn Lfar Z:=b.L.d.continuousOn.comp Lc Lm
  have Lfm:MapsTo Lfar Z (S (k b.f)):=b.L.m.comp Lm
  have Lfp:∀z∈Z,Q b.f (Lfar z)=z:=by
    intro z hz
    rw [show Lfar z=b.T (L z) from rfl,b.L.c _ (Lm hz),Lp _ hz]
  obtain ⟨α,hα,hNear,_,_,_⟩:=actual_H4_selected_star_half_lift A₀ (HT.af b.e)
    hW₀ hWK₀ hK₀ Ext₀ R₀ hFib₀ E₀ hZ Lc Lm Lp hp₀ hβ Γ₀ hΓ₀ hCorners₀
  obtain ⟨γ,hγ,hFar,_,_,_⟩:=actual_H4_selected_star_half_lift A₁ (HT.af b.f)
    hW₁ hWK₁ hK₁ Ext₁ R₁ hFib₁ E₁ hZ Lfc Lfm Lfp hp₁ hβ Γ₁ hΓ₁ hCorners₁
  obtain ⟨ζ,hPin,_,hζ₀,hζ₁⟩:=actual_H4_glue_pinned_half_paths HT b (Lm hβ) α γ hα hγ
  have hMid : ζ.path (H4half 1) = L β := by simpa [H4half] using hPin
  refine ⟨ζ,hMid,?_,?_⟩
  · intro t ht
    by_cases h:t=1
    · rw [h,hMid,Γ₀.target,Lp _ hβ]
    · have hI:t∈Ioo (0:I) 1:=⟨ht,lt_of_le_of_ne t.2.2 h⟩
      exact congrArg (Q b.e) (hζ₀ t hI) |>.trans (hNear t hI)
  · intro t ht
    let u:I:=⟨1-(t:ℝ)/2,by linarith [t.2.2],by linarith [t.2.1]⟩
    have hu:u∈Ioo (0:I) 1:=by
      change 0<1-(t:ℝ)/2∧1-(t:ℝ)/2<1
      constructor <;> linarith [t.2.2,show 0<(t:ℝ) from ht.1]
    change Q b.e (ζ.path u) = Γ₁ t
    rw [←b.L.c _ (ζ.interior u hu)]
    exact (congrArg (Q b.f) (hζ₁ t ht)).trans (hFar t ht)

end GeneralMultibrot.ActualDLRealAttachment
