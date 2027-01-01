/- One genuine actual reference middle, whose old lower/far collar
positions are known physically, selects the fine→coarse universal
cover inclusion for ALL leaves of the same marked fine class.
Actual proper limits and connected physical low collars propagate
that inclusion; the old reference normalization is literal.
-/
module
public import GeneralMultibrot.ActualDLH4CommonInclusion

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2600000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- A true fine-end filter entering a physical neighborhood in the
old complement gives its ENTIRE low collar in that neighborhood. -/
theorem actual_H4_fine_low_physical {Y W O:Set ℂ}{N:Filter ℂ}{P:ℂ→ℂ}{h:ℝ}
    (A:AF Y N P h)(hO:O∈N)(hOW:O∩Y⊆W):
    ∃ε∈Ioo 0 h,∀z∈S ε,P z∈W:=by
  obtain ⟨ε,hε,hLow⟩:=A.low O hO
  let r:=min ε h/2
  have hr:0<r:=half_pos (lt_min hε A.h_pos)
  have hrh:r<h:=(half_lt_self (lt_min hε A.h_pos)).trans_le (min_le_right _ _)
  have hre:r<ε:=(half_lt_self (lt_min hε A.h_pos)).trans_le (min_le_left _ _)
  exact ⟨r,⟨hr,hrh⟩,fun z hz=>hOW ⟨hLow _ (⟨hz.1,hz.2.trans hrh⟩:z∈S h) (hz.2.trans hre),A.maps ⟨hz.1,hz.2.trans hrh⟩⟩⟩

/-- The true reference middle selects the one analytic inclusion
J between the genuine fine and coarse universal covers. Its
actual lower and visible far ends map into the prescribed
attached one-hole collars. Every actual proper fine path in
that same class then uses the SAME old two collars. -/
theorem actual_H4_common_inclusion_from_reference {ι κ:Type*}
    {Y Y' W₀ W₁:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h)(b:Arc Q k)(hYY:Y⊆Y')
    {P₀ P₁ L₀ L₁:ℂ→ℂ}{h₀ h₁:ℝ}{N₀ N₁:Filter ℂ}
    (A₀:AF W₀ N₀ P₀ h₀)(A₁:AF W₁ N₁ P₁ h₁)
    (hW₀:IsOpen W₀)(hW₁:IsOpen W₁)(hWY₀:W₀⊆Y')(hWY₁:W₁⊆Y')
    (L₀d:DifferentiableOn ℂ L₀ (S h₀))(L₀m:MapsTo L₀ (S h₀) (S (k b.e)))
    (L₀e:∀z∈S h₀,Q b.e (L₀ z)=P₀ z)
    (L₁d:DifferentiableOn ℂ L₁ (S h₁))(L₁m:MapsTo L₁ (S h₁) (S (k b.f)))
    (L₁e:∀z∈S h₁,Q b.f (L₁ z)=P₁ z)
    {r₀ r₁:ℝ}(hr₀:r₀∈Ioo 0 (h a.e))(hr₁:r₁∈Ioo 0 (h a.f))
    (hP₀:∀z∈S r₀,P a.e z∈W₀)(hP₁:∀z∈S r₁,P a.f z∈W₁)
    (α:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    {χ:ℝ→ℂ}(χc:ContinuousOn χ Ipar)(χm:MapsTo χ Ipar (S (k b.e)))
    (hRef:∀t∈Ipar,Q b.e (χ t)=P a.e ((actualProperPath α).extend t))
    (hRef₀:∀ᶠ t in 𝓝[>] (0:ℝ),χ t∈L₀ '' S h₀)
    (hRef₁:∀ᶠ t in 𝓝[<] (1:ℝ),χ t∈(b.T' ∘ L₁) '' S h₁):
    ∃J:ℂ→ℂ,DifferentiableOn ℂ J (S (h a.e))∧MapsTo J (S (h a.e)) (S (k b.e))∧
      (∀z∈S (h a.e),Q b.e (J z)=P a.e z)∧
      (∀t∈Ipar,J ((actualProperPath α).extend t)=χ t)∧
      (∀z∈S r₀,J z∈L₀ '' S h₀)∧
      (∀z∈S r₁,J (a.T' z)∈(b.T' ∘ L₁) '' S h₁)∧
      ∀β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
        (∀ᶠ t in 𝓝[>] (0:ℝ),J ((actualProperPath β).extend t)∈L₀ '' S h₀)∧
        (∀ᶠ t in 𝓝[<] (1:ℝ),J ((actualProperPath β).extend t)∈(b.T' ∘ L₁) '' S h₁):=by
  obtain ⟨v,αc,αm,αlo,αhi⟩:=actual_H4_proper_marked_limits HS a α
  let t₀:ℝ:=1/2
  have ht₀:t₀∈Ipar:=by norm_num [t₀]
  let ζ:= (actualProperPath α).extend
  obtain ⟨J,Jd,Jm,Je,J0⟩:=(HT.af b.e).lift (S (h a.e)) (isOpen_S _) (convex_S _)
    (P a.e) (HS.af a.e).diff (fun z hz=>hYY ((HS.af a.e).maps hz))
    (ζ t₀) (αm ht₀) (χ t₀) (χm ht₀) (hRef _ ht₀)
  have hEq:∀t∈Ipar,J (ζ t)=χ t:=(HT.af b.e).uniq isPreconnected_Ioo
    (Jd.continuousOn.comp αc αm) χc (Jm.comp αm)
    (fun t ht=>(Je _ (αm ht)).trans (hRef _ ht).symm) ht₀ J0
  have hSub₀:S r₀⊆S (h a.e):=fun z hz=>⟨hz.1,hz.2.trans hr₀.2⟩
  have hSub₁:S r₁⊆S (h a.f):=fun z hz=>⟨hz.1,hz.2.trans hr₁.2⟩
  have hNear₀:∀ᶠ t in 𝓝[>] (0:ℝ),ζ t∈S r₀:=by
    have hIm:=((continuous_im.tendsto _).comp (αlo.mono_right nhdsWithin_le_nhds)).eventually
      (gt_mem_nhds (show ((α.path 0).re:ℂ).im<r₀ by simpa using hr₀.1))
    filter_upwards [hIm,Ioo_mem_nhdsGT one_pos] with t ht htI
    exact ⟨(αm htI).1,ht⟩
  obtain ⟨u,hu,huz,huRef⟩:=((show ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ipar from Ioo_mem_nhdsGT one_pos).and (hNear₀.and hRef₀)).exists
  have hAll₀:∀z∈S r₀,J z∈L₀ '' S h₀:=actual_H4_low_strip_in_one_collar HT A₀ hW₀ hWY₀
    L₀d.continuousOn L₀m L₀e hr₀.1 (Jd.continuousOn.mono hSub₀) (Jm.mono_left hSub₀)
    (fun z hz=>by rw [Je _ (hSub₀ hz)];exact hP₀ _ hz) huz ((hEq _ hu).symm ▸ huRef)
  let Lfar:=b.T' ∘ L₁
  have Lfard:ContinuousOn Lfar (S h₁):=b.L.d'.continuousOn.comp L₁d.continuousOn L₁m
  have Lfarm:MapsTo Lfar (S h₁) (S (k b.e)):=b.L.m'.comp L₁m
  have Lfare:∀z∈S h₁,Q b.e (Lfar z)=P₁ z:=by
    intro z hz;change Q b.e (b.T' (L₁ z))=P₁ z;rw [b.L.symm.c _ (L₁m hz),L₁e _ hz]
  have hNear₁:∀ᶠ t in 𝓝[<] (1:ℝ),a.T (ζ t)∈S r₁:=by
    have hIm:=((continuous_im.tendsto _).comp (αhi.mono_right nhdsWithin_le_nhds)).eventually
      (gt_mem_nhds (show (v:ℂ).im<r₁ by simpa using hr₁.1))
    filter_upwards [hIm,Ioo_mem_nhdsLT one_pos] with t ht htI
    exact ⟨(a.L.m (αm htI)).1,ht⟩
  obtain ⟨w,hw,hwz,hwRef⟩:=((show ∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ipar from Ioo_mem_nhdsLT one_pos).and (hNear₁.and hRef₁)).exists
  let Jfar:=J∘a.T'
  have Jfarc:ContinuousOn Jfar (S r₁):=Jd.continuousOn.comp (a.L.d'.continuousOn.mono hSub₁) (a.L.m'.mono_left hSub₁)
  have Jfarm:MapsTo Jfar (S r₁) (S (k b.e)):=Jm.comp (a.L.m'.mono_left hSub₁)
  have Jfare:∀z∈S r₁,Q b.e (Jfar z)∈W₁:=by
    intro z hz
    change Q b.e (J (a.T' z))∈W₁
    rw [Je _ (a.L.m' (hSub₁ hz)),a.L.symm.c _ (hSub₁ hz)]
    exact hP₁ _ hz
  have hJw:Jfar (a.T (ζ w))∈Lfar '' S h₁:=by
    change J (a.T' (a.T (ζ w)))∈Lfar '' S h₁
    rw [a.L.l _ (αm hw),hEq _ hw]
    exact hwRef
  have hAll₁:∀z∈S r₁,Jfar z∈Lfar '' S h₁:=actual_H4_low_strip_in_one_collar HT A₁ hW₁ hWY₁
    Lfard Lfarm Lfare hr₁.1 Jfarc Jfarm Jfare hwz hJw
  refine ⟨J,Jd,Jm,Je,hEq,hAll₀,hAll₁,fun β=>?_⟩
  obtain ⟨v',βc,βm,βlo,βhi⟩:=actual_H4_proper_marked_limits HS a β
  refine ⟨?_,?_⟩
  · have hIm:=((continuous_im.tendsto _).comp (βlo.mono_right nhdsWithin_le_nhds)).eventually
      (gt_mem_nhds (show ((β.path 0).re:ℂ).im<r₀ by simpa using hr₀.1))
    filter_upwards [hIm,Ioo_mem_nhdsGT one_pos] with t ht htI
    exact hAll₀ _ ⟨(βm htI).1,ht⟩
  · have hIm:=((continuous_im.tendsto _).comp (βhi.mono_right nhdsWithin_le_nhds)).eventually
      (gt_mem_nhds (show (v':ℂ).im<r₁ by simpa using hr₁.1))
    filter_upwards [hIm,Ioo_mem_nhdsLT one_pos] with t ht htI
    have h:=hAll₁ _ ⟨(a.L.m (βm htI)).1,ht⟩
    change J (a.T' (a.T ((actualProperPath β).extend t)))∈_ at h
    rwa [a.L.l _ (βm htI)] at h

end GeneralMultibrot.ActualDLRealAttachment
