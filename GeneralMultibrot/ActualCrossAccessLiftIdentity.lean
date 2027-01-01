/- Exact continuation of the outer-side common lift from one
genuine physical seed. The intermediate physical polynomial can
be branched elsewhere. Its local regularity at this composed lift
follows from the genuine unbranched target physical projection. -/
module
public import GeneralMultibrot.ActualFilledReturnCommutation
public import GeneralMultibrot.ActualLiftedEndStrip
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_cross_access_lift_identity {h k:ℝ}
    {B B' Φ G R₀ R₁:ℂ→ℂ}
    (hBd:DifferentiableOn ℂ B (S h))(hBm:MapsTo B (S h) (ball 0 1))
    (hB'd:DifferentiableOn ℂ B' (S k))(hB'm:MapsTo B' (S k) (ball 0 1))
    (hΦd:DifferentiableOn ℂ Φ (S h))(hΦm:MapsTo Φ (S h) (S k))
    (hGd:DifferentiableOn ℂ G (ball 0 1))(hGm:MapsTo G (ball 0 1) (ball 0 1))
    (hR₀:DifferentiableOn ℂ R₀ (ball 0 1))(hR₁:DifferentiableOn ℂ R₁ (ball 0 1))
    (hReg:∀z∈ball (0:ℂ) 1,deriv R₁ z≠0)
    (hRel:∀z∈ball (0:ℂ) 1,R₀ (G z)=R₁ z)
    (hPhys:∀z∈S h,R₀ (B' (Φ z))=R₁ (B z))
    {w:ℂ}(hw:w∈S h)(hPin:B' (Φ w)=G (B w)):
    ∀z∈S h,B' (Φ z)=G (B z):=by
  have hReg₀:∀u∈ball (0:ℂ) 1,deriv R₀ (G u)≠0:=by
    intro u hu
    have H:=((hR₀.differentiableAt (isOpen_ball.mem_nhds (hGm hu))).hasDerivAt.comp u
      ((hGd.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt)).deriv
    have hEq:(R₀ ∘ G)=ᶠ[𝓝 u]R₁:=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hu) hRel
    rw[hEq.deriv_eq] at H
    intro h
    rw[h,zero_mul] at H
    exact hReg u hu H
  have hEq:=local_lift_eq (convex_S _).isPreconnected
    (hGd.comp hBd hBm).continuousOn (hB'd.comp hΦd hΦm).continuousOn
    (q:=R₀)
    (fun z hz=>by
      have hu:=hBm hz
      have hV:=hGm hu
      have hStrict:HasStrictDerivAt R₀ (deriv R₀ (G (B z))) (G (B z)):=
        (hR₀.analyticAt (isOpen_ball.mem_nhds hV)).hasStrictDerivAt
      have hInv:=hStrict.hasStrictFDerivAt_equiv (hReg₀ _ hu)
      exact ⟨_,(hInv.toOpenPartialHomeomorph R₀).open_source,hInv.mem_toOpenPartialHomeomorph_source,
        (hInv.toOpenPartialHomeomorph R₀).injOn⟩)
    (fun z hz=>by change R₀ (G (B z))=R₀ (B' (Φ z));rw[hRel _ (hBm hz),hPhys _ hz])
    hw hPin.symm
  exact fun z hz=>(hEq z hz).symm

end GeneralMultibrot.ActualNormalizedFilledEnd
