/- A literal physical ordinary child collar remains the same
conformal ring inside the actual filled parent. The true marked
peripheral strip of the entire multihole complement therefore has
a uniform positive height. No end rotation or global projection
injectivity is assumed. -/
module
public import GeneralMultibrot.ActualNormalizedFilledEnd
public import GeneralMultibrot.ActualGRPeripheralHeightInclusion
public import GeneralMultibrot.ActualRoundInsideConnected
public import GeneralMultibrot.ActualLittleFillProperties
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualGRPeripheralHeightInclusion
open GeneralMultibrot.AnnularCollarCover
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

theorem actual_filled_child_peripheral_height {T V Y:Set ℂ}
    (hT:IsCompact T)(hTc:IsPreconnected T)(hTn:T.Nonempty)
    {φ θ M:ℂ→ℂ}(E:ExteriorPair T φ θ)
    (hVb:IsBounded V)(hMd:DifferentiableOn ℂ M V)(hMi:InjOn M V)
    {R:ℝ}(hR:1<R)
    (hIn:roundInside T θ R⊆V)
    (hMb:IsBounded (M '' V))
    (hFree:M '' (roundInside T θ R\T)⊆Y)
    {φ' θ' P:ℂ→ℂ}{h:ℝ}
    (E':ExteriorPair (M '' T) φ' θ')
    (A:UniversalEnd Y (𝓝ˢ (M '' T)) θ' P h):
    Real.log R/(2*π)≤h:=by
  let U:=roundInside T θ R
  let C:=M '' T
  let W:=M '' U
  let k:=Real.log R/(2*π)
  have hk:0<k:=div_pos (Real.log_pos hR) (by positivity)
  have hKR:Real.exp (2*π*k)=R:=by
    rw [show 2*π*k=Real.log R by dsimp[k];field_simp,Real.exp_log (zero_lt_one.trans hR)]
  have hTU:T⊆U:=subset_union_left
  have hTV:T⊆V:=hTU.trans hIn
  have hUo:IsOpen U:=actual_round_inside_open hT E hR
  have hUb:IsBounded U:=hVb.subset hIn
  have hUc:IsPreconnected U:=actual_round_inside_preconnected hT hTc hTn E hR
  have hUf:IsPreconnected Uᶜ:=actual_round_inside_full E hR
  have hUs:IsSimplyConnected U:=actual_full_target_simplyConnected hUo hUc hUb hUf (hTn.mono hTU)
  have hWo:IsOpen W:=TauCeti.isOpen_image_of_differentiableOn_of_injOn hUo (hMd.mono hIn) (hMi.mono hIn)
  have hWs:IsSimplyConnected W:=TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn hUo hUs
    (hMd.mono hIn) (hMi.mono hIn)
  have hWb:IsBounded W:=hMb.subset (image_mono hIn)
  have hCc:IsCompact C:=hT.image_of_continuousOn (hMd.continuousOn.mono hTV)
  have hCn:C.Nonempty:=hTn.image _
  have hCW:C⊆W:=image_mono hTU
  have hUeq:φ '' roundAnnulus k=U\T:=by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hwr:‖w‖<R:=by rw [←hKR];exact hw.2
      exact ⟨Or.inr ⟨E.phi_maps hw.1,by rw [E.left w hw.1];exact hwr⟩,E.phi_maps hw.1⟩
    · rintro ⟨hz,hn⟩
      have H:‖θ z‖<R:=by rcases hz with hz|hz;exact (hn hz).elim;exact hz.2
      exact ⟨θ z,⟨E.theta_maps hn,by rwa [hKR]⟩,E.right z hn⟩
  have hWdiff:W\C=M '' (U\T):=by
    ext z
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hn⟩
      exact ⟨x,⟨hx,fun ht=>hn (mem_image_of_mem _ ht)⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨mem_image_of_mem M hx.1,?_⟩
      rintro ⟨w,hw,he⟩
      exact hx.2 ((hMi (hTV hw) (hIn hx.1) he) ▸ hw)
  have hWY:W\C⊆Y:=hWdiff.symm ▸ hFree
  obtain ⟨Q,hQ⟩:=actual_one_hole_height_le_peripheral E' A hCc hCn hWo hWs hWb hCW hWY
  let J:=M∘φ
  have hφM:MapsTo φ (roundAnnulus k) V:=fun z hz=>hIn ((hUeq ▸ mem_image_of_mem φ hz).1)
  have hJd:DifferentiableOn ℂ J (roundAnnulus k):=
    hMd.comp (E.phi_diff.mono (fun z hz=>hz.1)) hφM
  have hJi:InjOn J (roundAnnulus k):=
    hMi.comp (E.phi_inj.mono (fun z hz=>hz.1)) hφM
  have hJimg:J '' roundAnnulus k=W\C:=by dsimp[J];rw [image_comp,hUeq,←hWdiff]
  have hJb:BijOn J (roundAnnulus k) (W\C):=
    ⟨hJimg ▸ mapsTo_image _ _,hJi,fun z hz=>hJimg.symm ▸ hz⟩
  have hEq:=actual_ring_height_of_round_chart Q hWo hCc hk hJd hJb
  change k≤h
  rwa [←hEq]

end GeneralMultibrot.ActualNormalizedFilledEnd
