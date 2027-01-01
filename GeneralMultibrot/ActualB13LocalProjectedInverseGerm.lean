/- Exact normalized projection of a chosen phase inverse on a
genuine local ring: analytic regularity on the actual branch and
one base pin suffice. No global inverse for the folded projection. -/
module
public import GeneralMultibrot.CanonicalIdealA
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻" => ball (0:ℂ) 1
set_option maxHeartbeats 1800000

theorem actual_inverse_composite_regular {F R P:ℂ→ℂ}
    (hFd:DifferentiableOn ℂ F 𝔻)(hRd:DifferentiableOn ℂ R 𝔻)
    (hRm:MapsTo R 𝔻 𝔻)(hReg:∀z∈𝔻,deriv P z≠0)
    (hEq:∀z∈𝔻,F (R z)=P z):
    ∀z∈𝔻,deriv F (R z)≠0:=by
  intro z hz
  have H:=((hFd.differentiableAt (isOpen_ball.mem_nhds (hRm hz))).hasDerivAt.comp z
    ((hRd.differentiableAt (isOpen_ball.mem_nhds hz))).hasDerivAt).deriv
  have hE:(F∘R)=ᶠ[𝓝 z]P:=Filter.mem_of_superset (isOpen_ball.mem_nhds hz) hEq
  rw[hE.deriv_eq] at H
  intro h0
  rw[h0,zero_mul] at H
  exact hReg z hz H

/-- A folded physical projection F need not be injective. When it
is composed with the actual normalized inverse R and is regular
along it, every continuation in the SAME connected physical ring
satisfying the same projection and base pin has exactly R's
normalized values. -/
theorem actual_local_projected_inverse_germ
    {T:Type*}[TopologicalSpace T]{U:Set T}(hU:IsPreconnected U)
    {F R P:ℂ→ℂ}(hFd:DifferentiableOn ℂ F 𝔻)(hRd:DifferentiableOn ℂ R 𝔻)
    (hRm:MapsTo R 𝔻 𝔻)(hReg:∀z∈𝔻,deriv P z≠0)
    (hEq:∀z∈𝔻,F (R z)=P z)
    {v w:T→ℂ}(hvc:ContinuousOn v U)(hvm:MapsTo v U 𝔻)
    (hwc:ContinuousOn w U)(hProj:∀t∈U,F (w t)=P (v t))
    {t₀:T}(ht₀:t₀∈U)(hPin:R (v t₀)=w t₀):
    EqOn (R∘v) w U:=by
  have hFR:=actual_inverse_composite_regular hFd hRd hRm hReg hEq
  refine local_lift_eq (q:=F) hU (hRd.continuousOn.comp hvc hvm) hwc ?_ ?_ ht₀ hPin
  · intro t ht
    have hIn:=hRm (hvm ht)
    have hStrict:HasStrictDerivAt F (deriv F (R (v t))) (R (v t)):=
      (hFd.analyticAt (isOpen_ball.mem_nhds hIn)).hasStrictDerivAt
    have hInv:=hStrict.hasStrictFDerivAt_equiv (hFR _ (hvm ht))
    exact ⟨_,(hInv.toOpenPartialHomeomorph F).open_source,
      hInv.mem_toOpenPartialHomeomorph_source,(hInv.toOpenPartialHomeomorph F).injOn⟩
  · intro t ht
    change F (R (v t))=F (w t)
    rw[hEq _ (hvm ht),hProj _ ht]

end GeneralMultibrot.ActualNormalizedFilledEnd
