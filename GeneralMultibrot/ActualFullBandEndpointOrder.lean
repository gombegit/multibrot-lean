/- Calibrate all possible raw channel endpoints in ONE ordinary
ring lift of the full value band. The edge case U=A is handled
without a strict-angle premise, and interior channel U>A has
the literal ideal mark in the one turn from the reference. -/
module
public import GeneralMultibrot.ActualPhysicalBandRingLift
public import GeneralMultibrot.ActualOrdinaryAccessSectorLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrdinaryAccessCommonLog
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

theorem actual_full_band_endpoint_order {d:ℕ}(hd:2≤d){c a v:ℂ}
    (hc:c∈multibrotSet d){W Q:Set ℂ}(hQ:IsCompact Q)(hQG:Q⊆filledJuliaSet d c)
    (A:RingCoordinates W Q)(R:ReflectedOrdinaryEnd A.theta A.P A.h)
    {α β u H:ℝ}(hαβ:α<β)(hβ1:β<α+1)(hu:α≤u∧u≤β)(hH:0<H)
    (hα:α∈landingAngles d hd c a)(hβ:β∈landingAngles d hd c a)(ha:a∈Q)
    (huL:u∈landingAngles d hd c v)(hv:v∈Q)
    {V:ℝ×ℝ→ℂ}(hVc:ContinuousOn V (Icc α β×ˢIoo 0 H))
    (hVm:MapsTo V (Icc α β×ˢIoo 0 H) (S A.h))
    (hVP:∀z∈Icc α β×ˢIoo 0 H,A.P (V z)=physicalStrip hd c (z.2,z.1)):
    ∃x y:ℝ,Tendsto (fun t:ℝ=>V (α,t)) (𝓝[>]0) (𝓝[S A.h] (x:ℂ))∧
      Tendsto (fun t:ℝ=>V (u,t)) (𝓝[>]0) (𝓝[S A.h] (y:ℂ))∧
      y≤x∧x≤y+1:=by
  obtain ⟨L,b,hLd,hLE,hLp,hInf⟩:=actual_ordinary_composite_exterior_log hd hc A.exteriorPair hQ hQG
  obtain ⟨x₀,hX⟩:=actual_common_ordinary_log_ray_limit hd hc A.exteriorPair hQ hQG hLd hLE hα ha
  rcases hu.1.eq_or_lt with h|h
  · subst u
    obtain ⟨b₀,hB⟩:=actual_common_ordinary_log_ray_limit hd hc A.exteriorPair hQ hQG hLd hLE hβ ha
    obtain ⟨x,y,hx,hy,hyx,hxy⟩:=actual_sector_ring_ideal_endpoint_order hd hc hQ hQG A R
      hLd hLE hLp hInf hαβ hβ1 hH hX hB hVc hVm hVP
    exact ⟨x,x,hx,hx,le_rfl,by linarith⟩
  · obtain ⟨u₀,hU⟩:=actual_common_ordinary_log_ray_limit hd hc A.exteriorPair hQ hQG hLd hLE huL hv
    have hSub:Icc α u×ˢIoo 0 H⊆Icc α β×ˢIoo 0 H:=
      fun z hz=>⟨⟨hz.1.1,hz.1.2.trans hu.2⟩,hz.2⟩
    exact actual_sector_ring_ideal_endpoint_order hd hc hQ hQG A R hLd hLE hLp hInf h
      (hu.2.trans_lt hβ1) hH hX hU (hVc.mono hSub) (hVm.mono_left hSub)
      (fun z hz=>hVP z (hSub hz))

end GeneralMultibrot.ActualNormalizedFilledEnd
