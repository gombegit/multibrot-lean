/- No extra integer-sheet anchor is needed for the H4 star
connectors. A proper canonical target representative through
one selected actual star is already low at both true ends;
the whole-host collar theorem and connected star intersection
choose both literal new finite connector lifts. -/
module
public import GeneralMultibrot.ActualDLReferenceHostCorners
public import GeneralMultibrot.ActualDLReferenceCanonicalHostCollar
@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1600000

theorem actual_H4_proper_star_corners {ι:Type*}{Y Z W₀ W₁ O₀ O₁:Set ℂ}
    {N:ι → Filter ℂ}{Q:ι → ℂ → ℂ}{k:ι → ℝ}(HT:Sys Y N Q k)(b:Arc Q k)
    (hW₀:IsOpen W₀)(hW₁:IsOpen W₁)(hWY₀:W₀⊆Y)(hWY₁:W₁⊆Y)
    (hC₀:IsPreconnected (Z∩W₀))(hC₁:IsPreconnected (Z∩W₁))
    {P₀ P₁:ℂ→ℂ}{r₀ r₁:ℝ}{M₀ M₁:Filter ℂ}
    (A₀:AF W₀ M₀ P₀ r₀)(A₁:AF W₁ M₁ P₁ r₁)
    (E₀:EndTransport P₀ (Q b.e) id r₀ (k b.e))(E₁:EndTransport P₁ (Q b.f) id r₁ (k b.f))
    (hO₀:O₀∈N b.e)(hOW₀:O₀∩Y⊆W₀)(hO₁:O₁∈N b.f)(hOW₁:O₁∩Y⊆W₁)
    (ζ:ProperIdealPath (k b.e) 0 (k b.e) univ b.J)(ξ:C(I,ℂ))
    (hξ:∀t∈Ioo (0:I) 1,ξ t∈Z)
    {L:ℂ→ℂ}(Lc:ContinuousOn L Z)(Lm:MapsTo L Z (S (k b.e)))(Lp:∀z∈Z,Q b.e (L z)=z)
    (hL:∀t∈Ioo (0:I) 1,L (ξ t)=ζ.path t)
    {u₀ u₁:ℂ}(hu₀:u₀∈Z∩W₀)(hu₁:u₁∈Z∩W₁):
    ∃w∈S r₀,∃z∈S r₁,P₀ w=u₀∧P₁ z=u₁∧E₀.T w=L u₀∧E₁.T z=b.T (L u₁):=by
  obtain ⟨t₀,ht₀,hA₀⟩:=actual_H4_canonical_low_in_whole_host HT A₀ E₀ hW₀ hWY₀ hO₀ hOW₀
  obtain ⟨t₁,ht₁,hA₁⟩:=actual_H4_canonical_low_in_whole_host HT A₁ E₁ hW₁ hWY₁ hO₁ hOW₁
  obtain ⟨v,ζc,ζm,ζlo,ζhi⟩:=actual_H4_proper_marked_limits HT b ζ
  have hNear₀:∀ᶠ t:ℝ in 𝓝[>] 0,((actualProperPath ζ).extend t).im<t₀:=
    ((continuous_im.tendsto _).comp (ζlo.mono_right nhdsWithin_le_nhds)).eventually
      (gt_mem_nhds (by simpa using ht₀.1))
  have hNear₁:∀ᶠ t:ℝ in 𝓝[<] 1,(b.T ((actualProperPath ζ).extend t)).im<t₁:=
    ((continuous_im.tendsto _).comp (ζhi.mono_right nhdsWithin_le_nhds)).eventually
      (gt_mem_nhds (by simpa using ht₁.1))
  obtain ⟨u,hu,hut⟩:=((show ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos).and hNear₀).exists
  obtain ⟨z,hz,hzt⟩:=((show ∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ioo 0 1 from Ioo_mem_nhdsLT one_pos).and hNear₁).exists
  let u':I:=⟨u,hu.1.le,hu.2.le⟩
  let z':I:=⟨z,hz.1.le,hz.2.le⟩
  have huS:ζ.path u'∈S t₀:=⟨(ζ.interior u' hu).1,by rw [Path.extend_apply _ ⟨hu.1.le,hu.2.le⟩] at hut; exact hut⟩
  have hzS:b.T (ζ.path z')∈S t₁:=⟨(b.L.m (ζ.interior z' hz)).1,by rw [Path.extend_apply _ ⟨hz.1.le,hz.2.le⟩] at hzt; exact hzt⟩
  have huM:L (ξ u')∈E₀.T ''S r₀:=hL u' hu ▸ hA₀ _ huS
  have hzM:L (ξ z')∈(b.T' ∘ E₁.T) ''S r₁:=by
    obtain ⟨w,hw,he⟩:=hA₁ _ hzS
    refine ⟨w,hw,?_⟩
    change b.T' (E₁.T w)=L (ξ z')
    rw [he,b.L.l _ (ζ.interior z' hz),hL _ hz]
  have huW:ξ u'∈W₀:=by
    obtain ⟨w,hw,he⟩:=huM
    rw [←Lp _ (hξ _ hu),←he,E₀.c _ hw]
    exact A₀.maps hw
  have hzW:ξ z'∈W₁:=by
    obtain ⟨w,hw,he⟩:=hzM
    rw [←Lp _ (hξ _ hz),←he]
    change Q b.e (b.T' (E₁.T w))∈W₁
    rw [b.L.symm.c _ (E₁.m hw),E₁.c _ hw]
    exact A₁.maps hw
  exact actual_H4_reference_host_corners HT b hW₀ hW₁ hWY₀ hWY₁ hC₀ hC₁ A₀ A₁ E₀ E₁ Lc Lm Lp
    ⟨hξ _ hu,huW⟩ ⟨hξ _ hz,hzW⟩ hu₀ hu₁ huM hzM

end GeneralMultibrot.ActualDLRealAttachment
