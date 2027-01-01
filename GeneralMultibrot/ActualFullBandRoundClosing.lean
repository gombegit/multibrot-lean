/- The closing one-turn estimate uses the SAME full returned
physical band in the actual parent strip, then its single nested
child-ring lift. Both shifted child accesses are calibrated to this
one band, so their winding comparison is literal. -/
module
public import GeneralMultibrot.ActualTwoAccessFullSheetTurn
public import GeneralMultibrot.ActualPhysicalNestedAccessLinkLow
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2600000

theorem actual_full_band_round_closing {d:ℕ}(hd:2≤d){c a:ℂ}(hc:c∈multibrotSet d)
    {Y K X:Set ℂ}(B:FilledEnd Y K)(ha:a∈K)(haJ:a∈filledJuliaSet d c)
    {b:ℂ}(D:DiskCoordinates B.D b)(Q:RingCoordinates (ball (0:ℂ) 1) (D.ψ '' B.C))
    {p':ℂ→ℂ}(hp':Univ X p')(hp'0:p' 0=D.ψ (B.H a))
    {p P:ℂ→ℂ}{h:ℝ}(L:ActualLiftedEnd p P h){R:ℂ→ℂ}
    {ξ:ℂ→ℂ}(hξd:DifferentiableOn ℂ ξ (S h))(hξm:MapsTo ξ (S h) (S Q.h))
    (hξLow:∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(ξ z).im<ε)
    (hRel:∀z∈S h,B.Q (D.φ (Q.P (ξ z)))=R (L.T' z))
    {α β θ₀ θ₁:ℝ}(hSpan:β<α+1)(hθ₀:θ₀∈Icc α β)(hθ₁:θ₁∈Icc α β)
    {u:ℝ×ℝ→ℂ}(huc:ContinuousOn u (Icc α β×ˢIoo 0 1))
    (hum:MapsTo u (Icc α β×ˢIoo 0 1) (ball 0 1))
    (hUphys:∀z∈Icc α β×ˢIoo (0:ℝ) 1,R (u z)=physicalStrip hd c (z.2,z.1))
    (hLow₀:Tendsto (fun s:ℝ=>(L.T (u (θ₀,s))).im) (𝓝[>]0) (𝓝 0))
    (hLow₁:Tendsto (fun s:ℝ=>(L.T (u (θ₁,s))).im) (𝓝[>]0) (𝓝 0))
    {κ₀ κ₁:ℝ→ℂ}{l₀ l₁:ℂ→ℂ}
    (L₀:OuterAccessLift p' Q.P Q.h κ₀ l₀)(L₁:OuterAccessLift p' Q.P Q.h κ₁ l₁)
    (hEnd₀:Tendsto (fun s:ℝ=>l₀ (ξ (L.T (u (θ₀,s))))) (𝓝[>]0) (𝓝 0))
    (hEnd₁:Tendsto (fun s:ℝ=>l₁ (ξ (L.T (u (θ₁,s))))) (𝓝[>]0) (𝓝 0))
    {y₀:ℂ}{N:ℂ→ℂ}(hN:ContinuousOn N (ball 0 1))
    (hNe:∀u∈ball (0:ℂ) 1,exp (N u)=p' u-y₀):
    ∃z∈S h,‖N (l₁ (ξ z))-N (l₀ (ξ z))‖≤2*π:=by
  let C:=Icc α β×ˢIoo (0:ℝ) 1
  let V:ℝ×ℝ→ℂ:=fun z=>ξ (L.T (u z))
  have hVd:ContinuousOn V C:=hξd.continuousOn.comp (L.diff.continuousOn.comp huc hum) (L.maps.comp hum)
  have hVm:MapsTo V C (S Q.h):=hξm.comp (L.maps.comp hum)
  have hVphys:∀z∈C,B.Q (D.φ (Q.P (V z)))=physicalStrip hd c (z.2,z.1):=by
    intro z hz
    change B.Q (D.φ (Q.P (ξ (L.T (u z)))))=_
    rw[hRel _ (L.maps (hum hz)),L.left _ (hum hz),hUphys _ hz]
  have hVlow (θ:ℝ)(hθ:θ∈Icc α β)
      (hLow:Tendsto (fun s:ℝ=>(L.T (u (θ,s))).im) (𝓝[>]0) (𝓝 0)):
      Tendsto (fun s:ℝ=>(V (θ,s)).im) (𝓝[>]0) (𝓝 0):=by
    have hS:∀ᶠ s:ℝ in 𝓝[>]0,L.T (u (θ,s))∈S h:=
      (show ∀ᶠ s:ℝ in 𝓝[>]0,s∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos).mono
        fun _ hs=>L.maps (hum ⟨hθ,hs⟩)
    refine tendsto_order.2 ⟨fun ε hε=>hS.mono (fun _ hs=>hε.trans (hξm hs).1),?_⟩
    intro ε hε
    obtain ⟨δ,hδ,hL⟩:=hξLow ε hε
    filter_upwards[hS,hLow.eventually (Iio_mem_nhds hδ)] with s hs hLS
    exact hL _ hs hLS
  have hpC:GeneralMultibrot.CanonicalHyperbolic.Univ X p':=⟨hp'.diff,hp'.maps,hp'.deriv_ne,hp'.lift⟩
  have hBound:=actual_two_access_full_sheet_turn hd hc B ha haJ D Q hpC hp'0 hSpan hθ₀ hθ₁
    hVd hVm hVphys (hVlow θ₀ hθ₀ hLow₀) (hVlow θ₁ hθ₁ hLow₁) L₀ L₁ hEnd₀ hEnd₁ hN hNe
  have hMin:min θ₀ θ₁∈Icc α β:=⟨le_min hθ₀.1 hθ₁.1,(min_le_left _ _).trans hθ₀.2⟩
  obtain ⟨s,hs,hN'⟩:=((show ∀ᶠ s:ℝ in 𝓝[>]0,s∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos).and hBound).exists
  exact ⟨L.T (u (min θ₀ θ₁,s)),L.maps (hum ⟨hMin,hs⟩),hN'⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
