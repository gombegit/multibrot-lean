/- Transport a genuine chosen physical petal ring by the actual
univalent host chart. The full compact images and the based
peripheral mark are derived, with the literal collar retained. -/
module
public import GeneralMultibrot.ActualB13PrescribedPetalMark
public import GeneralMultibrot.ActualUnivalentImageFullRing
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualJordanRingHeight
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_based_mark_on_normalized_physical_collar
    {Q T W Y:Set ℂ}
    (hQ:IsCompact Q)(hQc:IsPreconnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hT:IsCompact T)(hTc:IsPreconnected T)(hTf:IsPreconnected Tᶜ)(hTn:T.Nontrivial)
    (hTQ:T⊆Q)(hWo:IsOpen W)(hWs:IsSimplyConnected W)(hWb:IsBounded W)(hQW:Q⊆W)
    {g:ℂ→ℂ}(hgd:DifferentiableOn ℂ g W)(hgi:InjOn g W)(hgb:IsBounded (g ''W))
    (hFree:g ''W\g ''T⊆Y)
    {p P θ:ℂ→ℂ}{h:ℝ}(hp:Univ Y p)(E:UniversalEnd Y (𝓝ˢ (g ''T)) θ P h)
    {a:ℂ}(ha:a∈Q\T)(hpa:p 0=g a)(M:BasedPetalMark Y (g ''Q) (g ''T) p P h):
    ∃M':BasedPetalMark Y (g ''Q) (g ''T) p P h,M'.W=g ''W∧
      ∃k:ℤ,∀z∈S h,M.L.T' z=M'.L.T' (z+k):=by
  obtain ⟨A⟩:=actual_ring_coordinates_exists hWo hWs hWb hQ hQc hQf hQn hQW
  obtain ⟨B⟩:=actual_ring_coordinates_exists hWo hWs hWb hT hTc hTf hTn (hTQ.trans hQW)
  obtain ⟨hQc',hQp',hQf',hQn'⟩:=actual_univalent_image_full_ring A hWo hWs hQW hQ hQc hQn hgd hgi hgb
  obtain ⟨hTc',hTp',hTf',hTn'⟩:=actual_univalent_image_full_ring B hWo hWs (hTQ.trans hQW) hT hTc hTn hgd hgi hgb
  have hWo':IsOpen (g ''W):=TauCeti.isOpen_image_of_differentiableOn_of_injOn hWo hgd hgi
  have hWs':IsSimplyConnected (g ''W):=TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn hWo hWs hgd hgi
  have hA:p 0∈g ''Q\g ''T:=by
    rw[hpa]
    refine ⟨mem_image_of_mem _ ha.1,?_⟩
    rintro ⟨x,hx,hxA⟩
    exact ha.2 (hgi (hQW (hTQ hx)) (hQW ha.1) hxA ▸ hx)
  exact actual_based_petal_mark_on_prescribed_host hQc' hQp' hQf' hQn' hTc' hTp' hTf' hTn'
    (image_mono hTQ) hWo' hWs' hgb (image_mono hQW) hFree hp E hA M

end GeneralMultibrot.ActualNormalizedFilledEnd
