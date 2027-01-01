/- Exact normalization of a full-return inverse on the actual
petal exterior strip. The degree-d bound comes from literal
ordinary-channel winding, not from an assumed basepoint at every
raw preimage. -/
module
public import GeneralMultibrot.ActualOrdinaryReturnDeckCalibration
public import GeneralMultibrot.ActualCrossAccessLiftIdentity
public import GeneralMultibrot.ActualMotionAnalyticLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2400000

/-- Exact full-return inverse equality on a true uniform low strip.
Only one genuine radial-access seed is required; all other raw
preimage channels follow by the actual holomorphic identity. -/
theorem actual_based_inverse_on_uniform_low_strip {U K:Set ℂ}
    (A:RingCoordinates U K){ε:ℝ}(hε:0<ε)(hεh:ε≤A.h)
    {σ R F G T:ℂ→ℂ}
    (hσd:DifferentiableOn ℂ σ (S A.h))(hσm:MapsTo σ (S A.h) (ball 0 1))
    (hσP:∀z∈S A.h,R (σ z)=A.P z)
    (hRd:DifferentiableOn ℂ R (ball 0 1))(hRreg:∀z∈ball (0:ℂ) 1,deriv R z≠0)
    (hFd:Differentiable ℂ F)(hGd:DifferentiableOn ℂ G (ball 0 1))
    (hGm:MapsTo G (ball 0 1) (ball 0 1))(hG0:G 0=0)
    (hBack:∀z∈ball (0:ℂ) 1,F (R (G z))=R z)
    (hTd:DifferentiableOn ℂ T (S ε))(hTm:MapsTo T (S ε) (S A.h))
    (hTP:∀z∈S ε,A.P (T z)=F (A.P z))
    {γ γ':ℝ→ℂ}
    (hγ:∀ᶠ t in 𝓝[>]0,γ t∈S ε)
    (hγ0:Tendsto (σ∘γ) (𝓝[>]0) (𝓝 0))
    (hγ'0:Tendsto (σ∘γ') (𝓝[>]0) (𝓝 0))
    (hTγ:∀ᶠ t in 𝓝[>]0,T (γ t)=γ' t):
    ∀z∈S ε,G (σ (T z))=σ z:=by
  let P:=F∘R
  have hPd:DifferentiableOn ℂ P (ball 0 1):=hFd.differentiableOn.comp hRd (mapsTo_univ _ _)
  have h0:(0:ℂ)∈ball 0 1:=by simp
  have hReg:deriv P 0≠0:=by
    have H:=((hPd.differentiableAt (isOpen_ball.mem_nhds (hGm h0))).hasDerivAt.comp 0
      ((hGd.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt)).deriv
    have he:(P∘G)=ᶠ[𝓝 (0:ℂ)]R:=Filter.mem_of_superset (isOpen_ball.mem_nhds h0) hBack
    rw[he.deriv_eq,hG0] at H
    intro h
    rw[h,zero_mul] at H
    exact hRreg _ h0 H
  obtain ⟨r,hr,hBall,hInj⟩:=ActualMotionBersDifferential.inj_near isOpen_ball hPd h0 hReg
  have hGLim:Tendsto (fun t=>G (σ (γ' t))) (𝓝[>]0) (𝓝 0):=by
    have H:=((hGd.differentiableAt (isOpen_ball.mem_nhds h0)).continuousAt.tendsto.comp hγ'0)
    rwa[hG0] at H
  have hEq:∀z∈S ε,P (σ z)=R (σ (T z)):=by
    intro z hz
    change F (R (σ z))=R (σ (T z))
    rw[hσP _ (S_mono hεh hz),hσP _ (hTm hz),hTP _ hz]
  obtain ⟨t,ht,hT,ha,hb⟩:=
    (hγ.and (hTγ.and ((hγ0.eventually (ball_mem_nhds _ hr)).and
      (hGLim.eventually (ball_mem_nhds _ hr))))).exists
  have hPin:σ (γ t)=G (σ (T (γ t))):=by
    apply hInj ha (hT.symm ▸ hb)
    change P (σ (γ t))=P (G (σ (T (γ t))))
    rw[hEq _ ht]
    exact (hBack _ (hσm (hTm ht))).symm
  have hEqAll:=actual_cross_access_lift_identity
    (hσd.comp hTd hTm) (hσm.comp hTm)
    (hσd.mono (S_mono hεh)) (hσm.mono_left (S_mono hεh))
    differentiableOn_id (mapsTo_id _)
    hGd hGm hPd hRd hRreg hBack
    (fun z hz=>hEq _ hz) ht hPin
  exact fun z hz=>(hEqAll z hz).symm

end GeneralMultibrot.ActualNormalizedFilledEnd
