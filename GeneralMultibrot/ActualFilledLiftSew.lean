/-
Private general-degree Multibrot. Actual extension of a marked
annular lift across its filled inner continuum. The physical inner
coordinates are the actual inverse charts produced by genuine
filled annular sewing; equality on the overlap follows from the
physical local projection injection, even when the outer projection
is many-to-one. Critical points of the physical map are allowed.
-/
module
public import GeneralMultibrot.ActualUniversalEndFilledChart

@[expose] public section
open Set Filter Topology Metric Function Complex
noncomputable section
namespace GeneralMultibrot.ActualFilledLiftSew
set_option maxHeartbeats 1600000

/-- Glue the actual annular lift to the actual physical map on
a marked inner chart. The exact equality on the overlap is
derived, rather than assumed as an extension hypothesis. -/
theorem actual_holomorphic_filled_lift
    {D D' C C' K K' V V':Set ℂ}{Q Q' F T:ℂ→ℂ}{H H':ℂ≃ₜℂ}
    (hDo:IsOpen D)(hD'o:IsOpen D')(hCc:IsClosed C)
    (hHC:H '' K=C)(hHC':H' '' K'=C')
    (hKV:K⊆V)(hKV':K'⊆V')
    (hVo:IsOpen V)(hV'o:IsOpen V')
    (hHD:H '' V⊆D)(hHD':H' '' V'⊆D')
    (hH'D:DifferentiableOn ℂ H' V')
    (hQ:DifferentiableOn ℂ Q D)
    (hQH:EqOn (Q∘H) id V)(hQH':EqOn (Q'∘H') id V')
    (hF:DifferentiableOn ℂ F V)(hFK:MapsTo F K K')
    (hT:DifferentiableOn ℂ T (D\C))(hTm:MapsTo T (D\C) (D'\C'))
    (hRel:∀w∈D\C,Q' (T w)=F (Q w))
    (hLow:∃ W:Set ℂ,IsOpen W∧K⊆W∧W⊆V∧MapsTo F W V'∧
      MapsTo T ((H '' W)\C) (H' '' V')):
    ∃ G:ℂ→ℂ,DifferentiableOn ℂ G D∧MapsTo G D D'∧
      EqOn G T (D\C)∧MapsTo G C C'∧(∀w∈D,Q' (G w)=F (Q w)):=by
  classical
  obtain ⟨W,hWo,hKW,hWV,hFW,hTW⟩:=hLow
  let B:=H '' W
  have hBo:IsOpen B:=H.isOpenMap _ hWo
  have hBD:B⊆D:=(image_mono hWV).trans hHD
  have hCB:C⊆B:=by rw [←hHC];exact image_mono hKW
  let A:=D\C
  have hAo:IsOpen A:=hDo.sdiff hCc
  have hCover:D⊆A∪B:=fun w hw=>by
    by_cases h:w∈C
    · exact Or.inr (hCB h)
    · exact Or.inl ⟨hw,h⟩
  have hQW:MapsTo Q B W:=by
    rintro _ ⟨z,hz,rfl⟩
    change Q (H z)∈W
    rw [show Q (H z)=z from hQH (hWV hz)]
    exact hz
  have hQ'Inv:InjOn Q' (H' '' V'):=by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
    apply congrArg H'
    exact (hQH' hu).symm.trans (he.trans (hQH' hv))
  let L:=H'∘F∘Q
  have hLd:DifferentiableOn ℂ L B:=
    hH'D.comp ((hF.mono hWV).comp (hQ.mono hBD) hQW) (hFW.comp hQW)
  have hLMaps:MapsTo L B D':=fun w hw=>hHD' (mem_image_of_mem _ (hFW (hQW hw)))
  have hOverlap:EqOn T L (B\C):=by
    intro w hw
    apply hQ'Inv (hTW hw) (mem_image_of_mem _ (hFW (hQW hw.1)))
    exact (hRel w ⟨hBD hw.1,hw.2⟩).trans (hQH' (hFW (hQW hw.1))).symm
  let G:ℂ→ℂ:=fun w=>if w∈C then L w else T w
  have hGA:EqOn G T A:=fun w hw=>if_neg hw.2
  have hGB:EqOn G L B:=by
    intro w hw
    by_cases hc:w∈C
    · exact if_pos hc
    · exact (if_neg hc).trans (hOverlap ⟨hw,hc⟩)
  have hG:DifferentiableOn ℂ G D:=by
    intro w hw
    rcases hCover hw with hA|hB
    · exact ((hT.congr hGA).differentiableAt (hAo.mem_nhds hA)).differentiableWithinAt
    · exact ((hLd.congr hGB).differentiableAt (hBo.mem_nhds hB)).differentiableWithinAt
  have hGMaps:MapsTo G D D':=by
    intro w hw
    rcases hCover hw with hA|hB
    · rw [hGA hA];exact (hTm hA).1
    · rw [hGB hB];exact hLMaps hB
  have hGC:MapsTo G C C':=by
    intro w hw
    rw [←hHC] at hw
    obtain ⟨z,hz,rfl⟩:=hw
    have hD:H z∈B:=mem_image_of_mem _ (hKW hz)
    rw [hGB hD]
    change H' (F (Q (H z)))∈C'
    rw [show Q (H z)=z from hQH (hKV hz),←hHC']
    exact mem_image_of_mem _ (hFK hz)
  refine ⟨G,hG,hGMaps,hGA,hGC,fun w hw=>?_⟩
  rcases hCover hw with hA|hB
  · rw [hGA hA];exact hRel w hA
  · rw [hGB hB];exact hQH' (hFW (hQW hB))

end GeneralMultibrot.ActualFilledLiftSew
