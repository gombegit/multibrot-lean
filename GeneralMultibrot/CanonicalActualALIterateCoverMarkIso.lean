/-
Private general-degree Multibrot AL6.3. Genuine actual analytic
cover of physical punctured domains under f^[n] induces BOTH
universal-strip biholomorphic inverses, the strictly positive true
peripheral turn, exact ordinary boundary maps, and the complete
actual physical ray mark iff. This is the precise geometric input
of `actual_AL_replace_far_gap` and `..._peripheral_gap`, independent
of absolute period in all later width estimates.
-/
module
public import GeneralMultibrot.CanonicalActualIterateMarkTransport
public import GeneralMultibrot.CanonicalActualALCoverPinning
public import GeneralMultibrot.CanonicalActualPeripheralCoverLift

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 2100000

theorem actual_AL_iterate_marked_cover_iso {d n:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K K' Y Y' M M':Set ℂ}{φ θ φ' θ' P Q:ℂ→ℂ}{h k:ℝ}
    (E:ExteriorPair K φ θ)(E':ExteriorPair K' φ' θ')
    (hK:IsCompact K)(hK':IsCompact K')(hKF:K⊆filledJuliaSet d c)(hK'F:K'⊆filledJuliaSet d c)
    (hY:IsOpen Y)(hYK:Y⊆Kᶜ)(hY'K:Y'⊆K'ᶜ)
    (hNear:∃O∈𝓝ˢ K,O\K⊆Y)(hNear':∃O∈𝓝ˢ K',O\K'⊆Y')
    (hM:M=K∩((criticalIter d c)^[n])⁻¹' M')(hM':M'⊆K')
    (A:UniversalEnd Y (𝓝ˢ K) θ P h)(B:UniversalEnd Y' (𝓝ˢ K') θ' Q k)
    (R:ReflectedOrdinaryEnd θ P h)(R':ReflectedOrdinaryEnd θ' Q k)
    (FM:MapsTo ((criticalIter d c)^[n]) Y Y')
    (FC:IsCoveringMap FM.restrict)(FReg:∀z∈Y,deriv ((criticalIter d c)^[n]) z≠0)
    (hFK:MapsTo ((criticalIter d c)^[n]) K K'):
    ∃L:MarkedCoverIso P Q ((criticalIter d c)^[n]) h k,
      ∀x:ℝ,x∈actualRealRayMarks hd c M R↔L.b x∈actualRealRayMarks hd c M' R':=by
  have hEnd:=actual_physical_cover_end_approach A.af (return_continuous d c n) hFK
  obtain ⟨T,V,e,he,Td,Vd,Tm,Vm,Tp,Vp,VT,TV,hPer,hLow⟩:=actual_cover_low_peripheral_equiv A.af B hY
    (iterate_holo d c n).differentiableOn FReg FM FC hEnd
  obtain ⟨L,hT,hV,hE⟩:=actual_AL_cover_iso_from_lift A.af.h_pos he Td Vd Tm Vm VT TV Tp hPer hLow
  have hVp:∀w∈S k,((criticalIter d c)^[n]) (P (L.R w))=Q w:=by rwa [hV]
  have hVlim(x:ℝ):Tendsto L.R (𝓝[S k] (L.b x:ℂ)) (𝓝 (x:ℂ)):=by
    simpa [L.ab] using L.alo (L.b x)
  exact ⟨L,actual_iterate_real_ray_marks_cover_iff hd hc E E' hK hK' hKF hK'F hYK hY'K hNear hNear' hM hM'
    A.af B.af R R' L.Tm L.Rm L.phys hVp L.blo hVlim⟩

end GeneralMultibrot.CanonicalFullContinuum
