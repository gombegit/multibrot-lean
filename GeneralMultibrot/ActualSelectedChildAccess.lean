/- Choose the child outer mark from the actual complete finite family
using the physical angle of the selected reverse path. The common
nested ring link is unchanged. Only the integer calibration of the
individual outer access is allowed. -/
module
public import GeneralMultibrot.ActualCalibratedChildSideMark
public import GeneralMultibrot.ActualReverseSelectedPhysicalRays
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

theorem actual_selected_child_access {d r:ℕ}(hd:2≤d){c a:ℂ}
    {Y K:Set ℂ}(B:FilledEnd Y K)(ha:a∈K){b:ℂ}(D:DiskCoordinates B.D b)
    (Q:RingCoordinates (ball (0:ℂ) 1) (D.ψ '' B.C))
    (Θ:Fin r→ℝ)(hCov:∀t∈landingAngles d hd c a,∃j,phaseAngle t=phaseAngle (Θ j))
    {θ:ℝ}(hθ:θ∈landingAngles d hd c a)
    {h H C:ℝ}{p ξ:ℂ→ℂ}(l:Fin r→ℂ→ℂ)
    (L:∀u,OuterAccessLift p Q.P Q.h (D.ψ∘B.H∘landedPhysicalRay hd c a (Θ u)) (l u))
    (hξd:DifferentiableOn ℂ ξ (S h))(hξm:MapsTo ξ (S h) (S Q.h))
    (hξp:∀z∈S h,ξ (z+1)=ξ z+1)
    (hξLow:∀ε>0,∃η>0,∀z∈S h,z.im<η→(ξ z).im<ε)
    (hE:∀u,Nonempty (EmbeddedMarkedStrip h H (l u∘ξ)))
    (hNear:∀u,∃z∈S h,z.im=h/2∧dd 0 (l u (ξ z))≤C)
    {γ:ℝ→ℂ}{δ:ℝ}(hδ:0<δ)(hγc:ContinuousOn γ (Ioo 0 δ))(hγm:MapsTo γ (Ioo 0 δ) (S h))
    (hγLow:∀ε>0,∀ᶠ t in 𝓝[>]0,(γ t).im<ε)
    {σ:ℝ→ℝ}(hσc:Continuous σ)(hσ:Tendsto σ (𝓝[>]0) (𝓝[>]0))
    (hPhysical:∀ᶠ t in 𝓝[>]0,B.Q (D.φ (Q.P (ξ (γ t))))=physicalStrip hd c (σ t,θ)):
    ∃u:Fin r,∃n:ℤ,
      phaseAngle θ=phaseAngle (Θ u)∧
      let l' :=fun z=>l u (z+n)
      let A' :=fun z=>l u (ξ (z+n))
      OuterAccessLift p Q.P Q.h (D.ψ∘B.H∘landedPhysicalRay hd c a θ) l'∧
      Nonempty (EmbeddedMarkedStrip h H A')∧
      (∀z∈S h,A' z=l' (ξ z))∧
      (∃w∈S h,w.im=h/2∧dd 0 (A' w)≤C)∧
      Tendsto (fun t=>A' (γ t)) (𝓝[>]0) (𝓝 0)∧
      ∀z∈S h,p (A' z)=Q.P (ξ z):=by
  obtain ⟨u,hu⟩:=hCov θ hθ
  have e:=actual_landed_physical_ray_same_phase hd (c:=c) (a:=a) hu
  have L':OuterAccessLift p Q.P Q.h (D.ψ∘B.H∘landedPhysicalRay hd c a θ) (l u):=by
    rw[e]
    exact L u
  obtain ⟨E⟩:=hE u
  obtain ⟨w,hw,hwi,hwN⟩:=hNear u
  obtain ⟨n,hL',hEM,hEq,hN,hEnd,hProj⟩:=actual_calibrated_child_side_mark hd B ha D Q hθ L'
    hξd hξm hξp hξLow (fun _ _=>rfl) E hw hwi hwN hδ hγc hγm hγLow hσc hσ hPhysical
  exact ⟨u,n,hu,hL',hEM,hEq,hN,hEnd,hProj⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
