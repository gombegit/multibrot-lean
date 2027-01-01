/- Child-side actual ray calibration retaining both the shifted
outer access and the same nested ring lift ξ. The marked strip's
near point moves by its integer coordinate only; the physical
comparison with the parent remains exact. -/
module
public import GeneralMultibrot.ActualLowRingRayNormalized
public import GeneralMultibrot.ActualDLNestedRingLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2300000

theorem actual_calibrated_child_side_mark {d:ℕ}(hd:2≤d){c a:ℂ}
    {Y K:Set ℂ}(B:FilledEnd Y K)(ha:a∈K){b:ℂ}(D:DiskCoordinates B.D b)
    (Q:RingCoordinates (ball (0:ℂ) 1) (D.ψ '' B.C))
    {θ:ℝ}(hθ:θ∈landingAngles d hd c a)
    {h H C:ℝ}{p l ξ A:ℂ→ℂ}
    (L:OuterAccessLift p Q.P Q.h (D.ψ∘B.H∘landedPhysicalRay hd c a θ) l)
    (hξd:DifferentiableOn ℂ ξ (S h))(hξm:MapsTo ξ (S h) (S Q.h))
    (hξp:∀z∈S h,ξ (z+1)=ξ z+1)
    (hξLow:∀ε>0,∃η>0,∀z∈S h,z.im<η→(ξ z).im<ε)
    (hA:∀z∈S h,A z=l (ξ z))(EA:EmbeddedMarkedStrip h H A)
    {z₀:ℂ}(hz₀:z₀∈S h)(hMid:z₀.im=h/2)(hNear:dd 0 (A z₀)≤C)
    {γ:ℝ→ℂ}{δ:ℝ}(hδ:0<δ)(hγc:ContinuousOn γ (Ioo 0 δ))(hγm:MapsTo γ (Ioo 0 δ) (S h))
    (hγLow:∀ε>0,∀ᶠ t in 𝓝[>]0,(γ t).im<ε)
    {σ:ℝ→ℝ}(hσc:Continuous σ)(hσ:Tendsto σ (𝓝[>]0) (𝓝[>]0))
    (hPhysical:∀ᶠ t in 𝓝[>]0,B.Q (D.φ (Q.P (ξ (γ t))))=physicalStrip hd c (σ t,θ)):
    ∃n:ℤ,
      let l' :=fun z=>l (z+n)
      let A' :=fun z=>A (z+n)
      OuterAccessLift p Q.P Q.h (D.ψ∘B.H∘landedPhysicalRay hd c a θ) l'∧
      Nonempty (EmbeddedMarkedStrip h H A')∧
      (∀z∈S h,A' z=l' (ξ z))∧
      (∃w∈S h,w.im=h/2∧dd 0 (A' w)≤C)∧
      Tendsto (fun t=>A' (γ t)) (𝓝[>]0) (𝓝 0)∧
      ∀z∈S h,p (A' z)=Q.P (ξ z):=by
  obtain ⟨n,hEA,hNear',hEnd,hProj⟩:=actual_nested_physical_ray_access_calibration hd B ha D Q hθ L
    hξd hξm hξp hξLow hA EA hz₀ hMid hNear hδ hγc hγm hγLow hσc hσ hPhysical
  have hξint:=actual_nested_lift_period_int hξp
  refine ⟨n,actual_outer_access_lift_integer_shift Q.chart.af L n,hEA,?_,hNear',hEnd,hProj⟩
  intro z hz
  change A (z+n)=l (ξ z+n)
  rw[hA _ (add_mem hz n),hξint _ hz n]

end GeneralMultibrot.ActualNormalizedFilledEnd
