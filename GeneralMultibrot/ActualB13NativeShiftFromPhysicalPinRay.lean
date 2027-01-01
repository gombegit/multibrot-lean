/- Source-only. The retained actual G-alt physical ray landing
in the based point 0 identifies an EXACT native outer strip
label (u,k), not merely an original normalized half ring.
The normalized ray germ is recovered by the actual local
H-coordinate, since D.φ(p(G-alt...)) approaches H(a).
This discharges the normalized arc premise of the retained
landing comparison without assuming global projection inverse. -/
module
public import GeneralMultibrot.ActualB13NativeShiftFromRetainedLanding
public import GeneralMultibrot.ActualNextOuterAxisData
public import GeneralMultibrot.ActualFilledPhysicalSectorLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback (physicalStrip)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4300000
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_native_integer_shift_from_physical_pin_ray
    {d r:ℕ}{hd:2≤d}{c a:ℂ}{Y K:Set ℂ}{T:Fin r→Set ℂ}{δ C mOuter HOuter:ℝ}
    (M:ActualNextOuterAxisData hd c a Y K T δ C mOuter HOuter)(ha:a∈K)
    {h:ℝ}{ξ f:ℂ→ℂ}
    (hξd:DifferentiableOn ℂ ξ (S h))(hξm:MapsTo ξ (S h) (S M.ring.h))
    (hξp:∀z∈S h,ξ (z+1)=ξ z+1)
    (hfd:DifferentiableOn ℂ f (S h))(hfm:MapsTo f (S h) 𝔻)
    (hSheet:∀z∈S h,M.p (f z)=M.ring.P (ξ z))
    {γ:ℝ→ℂ}{σ:ℝ→ℝ}{θ:ℝ}
    (hγ:∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈S h)
    (hσ:Tendsto σ (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)))
    (hRay:∀ᶠ t in 𝓝[>] (0:ℝ),M.B.Q (M.D.φ (M.p (f (γ t))))=physicalStrip hd c (σ t,θ))
    (hθ:θ∈landingAngles d hd c a)
    (h0:Tendsto (fun t=>f (γ t)) (𝓝[>] (0:ℝ)) (𝓝 0)):
    ∃u:Fin r,∃k:ℤ,phaseAngle θ=phaseAngle (M.Θ u)∧
      ∀z∈S h,f z=M.l u (ξ (z+k)):=by
  obtain ⟨u,hu⟩:=M.hCov θ hθ
  let O:=M.B.H '' M.B.V
  have hO:IsOpen O:=M.B.H.isOpenMap _ M.B.Vjordan.isOpen
  have hHa:M.B.H a∈M.B.D:=M.B.HV (mem_image_of_mem _ (M.B.KV ha))
  have hPa:M.p 0∈𝔻:=(M.hp.maps (mem_ball_self one_pos)).1
  have hD0:M.D.φ (M.p 0)=M.B.H a:=by rw[M.hp0,M.D.left _ hHa]
  have hMap:MapsTo (M.D.φ∘M.p) 𝔻 M.B.D:=
    M.D.φb.mapsTo.comp (M.hp.maps.mono_right sdiff_subset)
  have hC:ContinuousOn (M.D.φ∘M.p) 𝔻:=
    M.D.φd.continuousOn.comp M.hp.diff.continuousOn (M.hp.maps.mono_right sdiff_subset)
  have h0':Tendsto (fun t=>M.D.φ (M.p (f (γ t)))) (𝓝[>] (0:ℝ)) (𝓝 (M.B.H a)):=by
    have H:=(hC.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).tendsto.comp h0
    rwa[show (M.D.φ∘M.p) 0=M.B.H a from hD0] at H
  have hNear:∀ᶠ t in 𝓝[>] (0:ℝ),M.D.φ (M.p (f (γ t)))∈O:=
    h0'.eventually (hO.mem_nhds (mem_image_of_mem _ (M.B.KV ha)))
  have hPos:∀ᶠ t in 𝓝[>] (0:ℝ),0<σ t:=hσ.eventually self_mem_nhdsWithin
  have hArc:∀ᶠ t in 𝓝[>] (0:ℝ),M.ring.P (ξ (γ t))=
      (M.D.ψ∘M.B.H∘landedPhysicalRay hd c a (M.Θ u)) (σ t):=by
    filter_upwards[hγ,hRay,hNear,hPos] with t hγt hRt hNt hSt
    obtain ⟨x,hx,hEq⟩:=hNt
    have hxR:x=physicalStrip hd c (σ t,θ):=by
      have H:=show M.B.Q (M.B.H x)=x from M.B.QH hx
      rw[hEq,hRt] at H
      exact H.symm
    have hpM:M.p (f (γ t))∈𝔻:=(M.hp.maps (hfm hγt)).1
    have hNative:physicalStrip hd c (σ t,θ)=landedPhysicalRay hd c a (M.Θ u) (σ t):=by
      rw[landedPhysicalRay,if_neg hSt.ne',physicalStrip_eq_angle_ray,physicalStrip_eq_angle_ray,hu]
    rw[←hSheet _ hγt]
    change M.p (f (γ t))=M.D.ψ (M.B.H (landedPhysicalRay hd c a (M.Θ u) (σ t)))
    rw[←hNative,←hxR,hEq,M.D.right _ hpM]
  obtain ⟨k,hk⟩:=actual_native_integer_shift_from_retained_landing (p:=M.p)
    ⟨M.hp.diff,M.hp.maps,M.hp.deriv_ne,M.hp.lift⟩ M.ring
    hξd hξm hξp (M.hAcs u) hfd hfm hSheet hγ hσ hArc h0
  exact ⟨u,k,hu,hk⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
