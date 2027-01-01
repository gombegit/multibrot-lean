/-
Private all-degree Multibrot AL1.1 inclusion. Correctly refill only
the SMALLER physical marked component in the already-filled source.
The genuine source collar is transported from the SAME ordinary
physical target exterior map; therefore its marking is not an
assumed global winding of the noninjective source projection.
-/
module
public import GeneralMultibrot.CanonicalOrdinaryInnerCollar

@[expose] public section
open Set Filter Topology Complex Function Metric Bornology
open scoped Real
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ExteriorWinding (exterior)
noncomputable section
namespace GeneralMultibrot.ActualInclusionMarkedCollar
set_option maxHeartbeats 1300000

/-- Actual local physical cap transport. The target ordinary exterior
coordinate pulls back globally through Q on the punctured source,
while the genuine low collar is built from the true injective cap H. -/
theorem actual_same_physical_mark_collar {D C K V Y:Set ℂ}{Q φ θ:ℂ→ℂ}{H:ℂ≃ₜℂ}
    (hK:IsCompact K)(hD:IsOpen D)(hCD:C⊆D)(hV:IsOpen V)
    (hKV:K⊆V)(hVb:IsBounded V)(hHC:H '' K=C)(hHD:H '' V⊆D)
    (hHd:DifferentiableOn ℂ H V)(hQd:DifferentiableOn ℂ Q D)
    (hQH:EqOn (Q∘H) id V)(hQout:MapsTo Q (D\C) Y)
    (hY:Y⊆Kᶜ)(hYb:IsBounded Y)(E:ExteriorPair K φ θ):
    ∃ρ:ℝ,PhysicalCollar (D\C) (𝓝ˢ C) (fun z=>H (φ (exp z))) (θ∘Q) ρ:=by
  let W:=V\K
  have hWb:IsBounded W:=hVb.subset sdiff_subset
  obtain ⟨ρ,A⟩:=physical_inner_collar E (Y:=W) (fun w hw=>hw.2) hWb ⟨V,hV,hKV,subset_rfl⟩
  let g:ℂ→ℂ:=fun z=>φ (exp z)
  have hgm:MapsTo g (vertical ρ) V:=A.maps.mono_right sdiff_subset
  have hHgm:MapsTo (H∘g) (vertical ρ) (D\C):=by
    intro z hz
    have h:=A.maps hz
    exact ⟨hHD (mem_image_of_mem H h.1),fun he=>by
      obtain ⟨w,hw,he'⟩:H (g z)∈H '' K:=hHC.symm ▸ he
      exact h.2 (Eq.mp (congrArg (fun z:ℂ=>z∈K) (H.injective he')) hw)⟩
  have hHd':∀z∈V,deriv H z≠0:=fun z hz=>TauCeti.deriv_ne_zero_of_injOn hHd hV H.injective.injOn hz
  have hDg:DifferentiableOn ℂ (H∘g) (vertical ρ):=hHd.comp A.diff hgm
  refine ⟨ρ,⟨A.rho_pos,hDg,?_,hHgm,?_,(E.theta_diff.comp (hQd.mono sdiff_subset) (fun _ hw=>hY (hQout hw))),?_,?_,?_,?_,?_⟩⟩
  · intro z hz
    have hder:HasDerivAt (H∘g) (deriv H (g z)*deriv g z) z:=
      ((hHd.differentiableAt (hV.mem_nhds (hgm hz))).hasDerivAt).comp z
        ((A.diff.differentiableAt ((vertical_open ρ).mem_nhds hz)).hasDerivAt)
    change deriv (H∘g) z≠0
    rw [hder.deriv]
    exact mul_ne_zero (hHd' _ (hgm hz)) (A.der z hz)
  · intro z hz
    change H (g (z+2*π*I))=H (g z)
    exact congrArg H (A.period z hz)
  · intro w hw
    exact E.theta_maps (hY (hQout hw))
  · obtain ⟨R,hR⟩:=hYb.exists_norm_le
    obtain ⟨B,hB⟩:=E.theta_bdd (R+1)
    exact ⟨B,fun w hw=>hB _ (hY (hQout hw)) (by have:=hR _ (hQout hw);linarith)⟩
  · intro z hz
    change θ (Q (H (g z)))=exp z
    rw [show Q (H (g z))=g z from hQH (hgm hz)]
    exact A.marked z hz
  · intro O hO
    have hPre:H ⁻¹' O∈𝓝ˢ K:=by
      rw [mem_nhdsSet_iff_forall]
      intro w hw
      exact H.continuous.continuousAt (mem_nhdsSet_iff_forall.mp hO _ (hHC ▸ mem_image_of_mem H hw))
    obtain ⟨ε,hε,hg⟩:=A.low _ hPre
    exact ⟨ε,hε,fun z hz h=>hg z hz h⟩
  · intro τ hτ
    obtain ⟨O,hO,hg⟩:=A.onto τ hτ
    let O':Set ℂ:=H '' (O∩V)
    have hO':O'∈𝓝ˢ C:=by
      obtain ⟨O₀,hO₀,hKO₀,hO₀O⟩:=mem_nhdsSet_iff_exists.mp hO
      refine mem_nhdsSet_iff_exists.mpr ⟨H '' (O₀∩V),H.isOpenMap _ (hO₀.inter hV),?_,?_⟩
      · rw [←hHC];exact image_mono (fun z hz=>⟨hKO₀ hz,hKV hz⟩)
      · exact image_mono (fun z hz=>⟨hO₀O hz.1,hz.2⟩)
    refine ⟨O',hO',?_⟩
    rintro w ⟨⟨u,hu,rfl⟩,hw⟩
    have huW:u∈W:=⟨hu.2,fun h=>hw.2 (hHC ▸ mem_image_of_mem H h)⟩
    obtain ⟨ζ,hζ,hζu⟩:=hg ⟨hu.1,huW⟩
    exact ⟨ζ,hζ,congrArg H hζu⟩

end GeneralMultibrot.ActualInclusionMarkedCollar
