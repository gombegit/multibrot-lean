/- The two actual physical sides of a marked annular round have
one common physical projection. The parent and child based
inverse maps commute with the SAME physical F. A common true
seed therefore forces exact analytic second-side compatibility
on the whole actual strip. -/
module
public import GeneralMultibrot.ActualCrossAccessLiftIdentity
public import GeneralMultibrot.ActualBushInversePhysicalIdentity
public import GeneralMultibrot.ActualCrossOuterPhysicalPull
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalStripAutomorphism
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_two_side_rounds_step {h k:ℝ}
    {A A' B B' Φ G G' R R₀ R₁ F:ℂ→ℂ}
    (hA:MapsTo A (S h) (ball 0 1))
    (hBd:DifferentiableOn ℂ B (S h))(hBm:MapsTo B (S h) (ball 0 1))
    (hB'd:DifferentiableOn ℂ B' (S k))(hB'm:MapsTo B' (S k) (ball 0 1))
    (hΦd:DifferentiableOn ℂ Φ (S h))(hΦm:MapsTo Φ (S h) (S k))
    (hG'd:DifferentiableOn ℂ G' (ball 0 1))(hG'm:MapsTo G' (ball 0 1) (ball 0 1))
    (hFd:Differentiable ℂ F)
    (hR₀:DifferentiableOn ℂ R₀ (ball 0 1))(hR₁:DifferentiableOn ℂ R₁ (ball 0 1))
    (hR₁reg:∀z∈ball (0:ℂ) 1,deriv R₁ z≠0)
    (hParent:∀u∈ball (0:ℂ) 1,F (R (G u))=R u)
    (hCross:∀u∈ball (0:ℂ) 1,F (R₀ (G' u))=R₁ u)
    (hRel:∀z∈S h,R (A z)=R₁ (B z))
    (hRel':∀z∈S k,R (A' z)=R₀ (B' z))
    (hEqA:∀z∈S h,A' (Φ z)=G (A z))
    {w:ℂ}(hw:w∈S h)(hPin:B' (Φ w)=G' (B w)):
    ∀z∈S h,B' (Φ z)=G' (B z):=by
  have hFd₀:DifferentiableOn ℂ (F ∘ R₀) (ball 0 1):=
    hFd.differentiableOn.comp hR₀ (mapsTo_univ _ _)
  have hPhys:∀z∈S h,(F ∘ R₀) (B' (Φ z))=R₁ (B z):=by
    intro z hz
    change F (R₀ (B' (Φ z)))=R₁ (B z)
    rw[←hRel' _ (hΦm hz),hEqA _ hz,hParent _ (hA hz),hRel _ hz]
  exact actual_cross_access_lift_identity hBd hBm hB'd hB'm hΦd hΦm hG'd hG'm
    hFd₀ hR₁ hR₁reg hCross hPhys hw hPin

end GeneralMultibrot.ActualNormalizedFilledEnd
