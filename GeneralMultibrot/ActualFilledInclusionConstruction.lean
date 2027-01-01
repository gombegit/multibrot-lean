/-
Private all-degree Multibrot AL1.1. Actual nonproper inclusion
between two genuine filled peripheral charts: puncture the already
filled source at the embedded SMALLER physical marked K, build its
true custom end with the target ordinary marking, obtain exact cyclic
fibers, lift with deck +1, and sew. The genuine inclusion is the
common physical identification near K, not an assumed global embedding.
-/
module
public import GeneralMultibrot.ActualInclusionMarkedCollar
public import GeneralMultibrot.ActualCustomOneHoleFibers
public import GeneralMultibrot.ActualSameMarkFilledInclusion

@[expose] public section
open Set Filter Topology Complex Function Metric Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.ActualClosedAnnularQuotient
open GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualInclusionMarkedCollar GeneralMultibrot.ActualCustomOneHoleFibers
open GeneralMultibrot.ActualSameMarkFilledInclusion
noncomputable section
namespace GeneralMultibrot.ActualFilledInclusionConstruction
set_option maxHeartbeats 1600000

/-- Local exact cap identity of the actual lifted inclusion, as soon as
both caps represent the same physical compact set. -/
theorem actual_inclusion_common_cap {D C C' K V V':Set ℂ}{G Q Q':ℂ→ℂ}{H H':ℂ≃ₜℂ}
    (hD:IsOpen D)(hV:IsOpen V)(hV':IsOpen V')(hKV:K⊆V)(hKV':K⊆V')
    (hHC:H '' K=C)(hHC':H' '' K=C')(hHD:H '' V⊆D)
    (hG:ContinuousOn G D)(hGC:MapsTo G C C')
    (hQH:EqOn (Q∘H) id V)(hQH':EqOn (Q'∘H') id V')
    (hRel:∀w∈D,Q' (G w)=Q w):
    ∃W:Set ℂ,IsOpen W∧K⊆W∧W⊆V∧W⊆V'∧∀w∈W,G (H w)=H' w:=by
  let O:=H' '' V'
  have hO:IsOpen O:=H'.isOpenMap _ hV'
  let W:=(V∩V')∩(G∘H) ⁻¹' O
  have hGH:ContinuousOn (G∘H) (V∩V'):=hG.comp H.continuous.continuousOn (fun z hz=>hHD (mem_image_of_mem H hz.1))
  have hWo:IsOpen W:=hGH.isOpen_inter_preimage (hV.inter hV') hO
  have hKW:K⊆W:=fun w hw=>⟨⟨hKV hw,hKV' hw⟩,by
    have hwC:H w∈C:=hHC ▸ mem_image_of_mem H hw
    exact (image_mono hKV') (hHC'.symm ▸ hGC hwC)⟩
  refine ⟨W,hWo,hKW,(fun z hz=>hz.1.1),(fun z hz=>hz.1.2),?_⟩
  intro w hw
  obtain ⟨v,hv,hEq⟩:G (H w)∈H' '' V':=hw.2
  have hEq':v=w:=by
    rw [←show Q' (H' v)=v from hQH' hv,hEq,hRel _ (hHD (mem_image_of_mem H hw.1.1)),show Q (H w)=w from hQH hw.1.1]
  exact hEq.symm.trans (congrArg H' hEq')

/-- AL1.2 exactly: no additional preimages of ANY earlier physical
marked subset A⊆the common compact K under the genuine inclusion. -/
theorem actual_inclusion_exact_earlier_subset {D C C' K V V' Y A:Set ℂ}
    {G Q Q':ℂ→ℂ}{H H':ℂ≃ₜℂ}
    (hCD:C⊆D)(hHC:H '' K=C)(hHC':H' '' K=C')
    (hKV:K⊆V)(hKV':K⊆V')(hAK:A⊆K)
    (hQH:EqOn (Q∘H) id V)(hQH':EqOn (Q'∘H') id V')
    (hQout:MapsTo Q (D\C) Y)(hY:Y⊆Kᶜ)(hGC:MapsTo G C C')
    (hRel:∀w∈D,Q' (G w)=Q w):
    D∩G ⁻¹'(H' '' A)=H '' A:=by
  have hId:∀x∈K,G (H x)=H' x:=by
    intro x hx
    have hxC:H x∈C:=hHC ▸ mem_image_of_mem H hx
    obtain ⟨y,hy,hEq⟩:G (H x)∈H' '' K:=hHC'.symm ▸ hGC hxC
    have he:y=x:=by rw [←show Q' (H' y)=y from hQH' (hKV' hy),hEq,hRel _ (hCD hxC),show Q (H x)=x from hQH (hKV hx)]
    exact hEq.symm.trans (congrArg H' he)
  ext w;constructor
  · rintro ⟨hw,x,hx,hEq⟩
    have hQw:Q w=x:=by rw [←hRel w hw,←hEq,show Q' (H' x)=x from hQH' (hKV' (hAK hx))]
    have hwC:w∈C:=by
      by_contra hn
      exact hY (hQout ⟨hw,hn⟩) (hQw.symm ▸ hAK hx)
    obtain ⟨y,hy,rfl⟩:w∈H '' K:=hHC.symm ▸ hwC
    have he:y=x:=(show Q (H y)=y from hQH (hKV hy)).symm.trans hQw
    exact ⟨x,hx,congrArg H he.symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hCD (hHC ▸ mem_image_of_mem H (hAK hx)),⟨x,hx,(hId x (hAK hx)).symm⟩⟩

/-- Actual nonproper inclusion with complete source annular geometry
and genuine equality in an open common physical neighborhood. The
key physical hypothesis is exact absence of all other target holes
from π_src(D\C), proved separately by ActualNestedBushInverse. -/
theorem actual_filled_inclusion_constructed {D D' C C' K V V' Y:Set ℂ}
    {Q Q' φ θ P' J':ℂ→ℂ}{H H':ℂ≃ₜℂ}{k:ℝ}
    (hD:IsOpen D)(hD':IsOpen D')(hDs:IsSimplyConnected D)(hDb:IsBounded D)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hCD:C⊆D)(hHC:H '' K=C)(hHC':H' '' K=C')(hKV:K⊆V)(hKV':K⊆V')
    (hVo:IsOpen V)(hVb:IsBounded V)(hV'o:IsOpen V')(hHD:H '' V⊆D)(hHD':H' '' V'⊆D')
    (hHd:DifferentiableOn ℂ H V)(hH'D:DifferentiableOn ℂ H' V')
    (hQ:DifferentiableOn ℂ Q D)(hQ':DifferentiableOn ℂ Q' D')
    (hQn:∀w∈D,deriv Q w≠0)(hQH:EqOn (Q∘H) id V)(hQH':EqOn (Q'∘H') id V')
    (hQm:MapsTo Q (D\C) Y)(hY:Y⊆Kᶜ)(hYb:IsBounded Y)(E:ExteriorPair K φ θ)
    (B:UniversalEnd Y (𝓝ˢ K) θ P' k)
    (hJ'd:DifferentiableOn ℂ J' (roundAnnulus k))(hJ'b:BijOn J' (roundAnnulus k) (D'\C'))
    (hJ'Eq:∀z∈verticalStrip k,Q' (J' (annularExp z))=P' (I*z))
    (hTgtLow:∀O∈𝓝ˢ C',∃ε>0,∀z∈verticalStrip k,z.re<ε→J' (annularExp z)∈O):
    ∃G:ℂ→ℂ,DifferentiableOn ℂ G D∧MapsTo G D D'∧MapsTo G C C'∧
      (∀w∈D,Q' (G w)=Q w)∧(∀w∈D,deriv G w≠0)∧
      ∃W:Set ℂ,IsOpen W∧K⊆W∧W⊆V∧W⊆V'∧∀w∈W,G (H w)=H' w:=by
  have hC:IsCompact C:=hHC ▸ hK.image H.continuous
  have hCc:IsPreconnected C:=hHC ▸ hKc.image H H.continuous.continuousOn
  have hCf:IsPreconnected Cᶜ:=by rw [←hHC,←H.image_compl];exact hKf.image H H.continuous.continuousOn
  have hCn:C.Nontrivial:=by
    obtain ⟨u,hu,v,hv,huv⟩:=hKn
    exact ⟨H u,hHC ▸ mem_image_of_mem H hu,H v,hHC ▸ mem_image_of_mem H hv,fun he=>huv (H.injective he)⟩
  let X:=D\C
  have hX:IsOpen X:=hD.sdiff hC.isClosed
  have hXb:IsBounded X:=hDb.subset sdiff_subset
  obtain ⟨φ₀,θ₀,E₀⟩:=exterior_pair_exists hC hCc hCf hCn
  have hXc:=E₀.conn_sdiff hC.isClosed hD hDs.isPathConnected.isConnected.isPreconnected hCD
  obtain ⟨ρ,A₀⟩:=actual_same_physical_mark_collar hK hD hCD hVo hKV hVb hHC hHD hHd hQ hQH hQm hY hYb E
  obtain ⟨p,D₀,_,ps⟩:=bounded_cover hX hXb hXc (A₀.maps (vertical_middle A₀.rho_pos))
  obtain ⟨P,h,A⟩:=exists_universal_end hX D₀ ps A₀
  have hFib:=actual_custom_one_hole_fibers hD hDs hDb hC hCc hCf hCn hCD A
  obtain ⟨G,hGd,hGM,hGC,hRel,hGn⟩:=actual_smaller_hole_filled_inclusion hD hD' hC.isClosed hHC hHC'
    hKV hKV' hVo hV'o hHD hHD' hH'D hQ hQ' hQn hQH hQH' hQm A B hFib hJ'd hJ'b hJ'Eq hTgtLow
  exact ⟨G,hGd,hGM,hGC,hRel,hGn,actual_inclusion_common_cap hD hVo hV'o hKV hKV' hHC hHC' hHD
    hGd.continuousOn hGC hQH hQH' hRel⟩

end GeneralMultibrot.ActualFilledInclusionConstruction
