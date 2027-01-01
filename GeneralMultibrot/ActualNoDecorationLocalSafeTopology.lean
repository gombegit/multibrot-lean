/- Actual local slit topology: a genuinely embedded single parameter
ray is the positive real ray after the proper-line Schoenflies
chart from a real hyperbolic disk chord. The slit ball is
star-convex towards a negative real point. At a two-ray root
the actual wake side is a half-plane in the checked chart. -/
module
public import GeneralMultibrot.ActualNoDecorationSingleRayLine
public import GeneralMultibrot.RouteSfJ
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualNoDecorationSingleRayLine
open GeneralMultibrot.ActualWakeConnectedApproach GeneralMultibrot.RouteSf
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalSectorSeparation (extendLanding)
namespace GeneralMultibrot.ActualNoDecorationLocalSafeTopology
set_option maxHeartbeats 3000000

def posRealRay:Set ℂ:={z|0≤z.re∧z.im=0}

theorem slit_ball_pathConnected {ε:ℝ}(hε:0<ε):
    IsPathConnected (ball (0:ℂ) ε\posRealRay):=by
  let a:ℂ:=((-(ε/2):ℝ):ℂ)
  have haN:‖a‖<ε:=by
    change ‖((-(ε/2):ℝ):ℂ)‖<ε
    rw[Complex.norm_real,Real.norm_of_nonpos (by linarith)]
    linarith
  have haNeg:a.re<0:=by change -(ε/2)<0;linarith
  have haI:a.im=0:=by rfl
  have ha:a∈ball (0:ℂ) ε\posRealRay:=⟨mem_ball_zero_iff.2 haN,fun h=>not_le_of_gt haNeg h.1⟩
  apply StarConvex.isPathConnected ?_ ha
  intro z hz s t hs ht hst
  refine ⟨(convex_ball (0:ℂ) ε) ha.1 hz.1 hs ht hst,?_⟩
  intro h
  have hRe:0≤s*a.re+t*z.re:=by simpa only[Complex.add_re,Complex.smul_re,smul_eq_mul] using h.1
  have hIm:s*a.im+t*z.im=0:=by simpa only[Complex.add_im,Complex.smul_im,smul_eq_mul] using h.2
  rw[haI,mul_zero,zero_add] at hIm
  by_cases ht0:t=0
  · subst t
    have hs1:s=1:=by linarith
    rw[hs1,one_mul,zero_mul,add_zero] at hRe
    exact (not_le_of_gt haNeg) hRe
  · have hZi:z.im=0:=(mul_eq_zero.1 hIm).resolve_left ht0
    have hzR:z.re<0:=by
      by_contra! he
      exact hz.2 ⟨he,hZi⟩
    have hNeg:s*a.re+t*z.re<0:=add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hs haNeg.le)
      (mul_neg_of_pos_of_neg (lt_of_le_of_ne ht (fun he=>ht0 he.symm)) hzR)
    exact (not_lt_of_ge hRe) hNeg

/-- Endpoint flattening for the actual ray using the genuine line
through the actual chosen chord. The coordinate is an ambient
homeomorphism, not a global extension of parameter Böttcher map. -/
theorem actual_positive_ray_flattened {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    {r h:ℂ}{A B:ℝ}(hr:r∈multibrotSet d)(hh:h∈multibrotSet d)(hrh:r≠h)
    (hA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>]0) (𝓝 h))
    (hB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>]0) (𝓝 r))
    (J:Path r h)(hJ:Injective J)(hJM:range J⊆multibrotSet d):
    ∃k:ℂ≃ₜℂ,k h=0∧k '' actualClosedParameterRay E A h=posRealRay:=by
  obtain ⟨L,hL,hPos⟩:=actual_two_distinct_rays_chord_proper_line hd E hr hh hrh hA hB J hJ hJM
  obtain ⟨k,hk⟩:=RouteSf.line_std hL
  have hkh:k h=0:=by
    have he:L 0=h:=by rw[hPos 0 le_rfl];simp[completedParameterRay,extendLanding]
    simpa [he] using hk 0
  refine ⟨k,hkh,?_⟩
  ext z
  constructor
  · rintro ⟨w,⟨t,ht,rfl⟩,rfl⟩
    rw[←hPos t ht,hk]
    exact ⟨by simpa,by simp⟩
  · intro hz
    have he:(z.re:ℂ)=z:=Complex.ext (by simp) (by simp [hz.2])
    exact ⟨completedParameterRay E A h z.re,⟨z.re,hz.1,rfl⟩,by rw[←hPos _ hz.1,hk,he]⟩

/-- Inside any open physical neighborhood of the single ray endpoint,
a smaller open neighborhood exists whose slit complement is path
connected (and all its paths stay inside the original neighborhood). -/
theorem flattened_ray_local_pathConnected {k:ℂ≃ₜℂ}{h:ℂ}{R O:Set ℂ}
    (hk:k h=0)(hR:k '' R=posRealRay)(hO:IsOpen O)(hh:h∈O):
    ∃N:Set ℂ,IsOpen N∧h∈N∧N⊆O∧IsPathConnected (N\R):=by
  have hKO:IsOpen (k '' O):=k.isOpenMap _ hO
  have h0:(0:ℂ)∈k '' O:=⟨h,hh,hk⟩
  obtain ⟨ε,hε,hεO⟩:=Metric.isOpen_iff.1 hKO 0 h0
  let N:=k⁻¹'ball (0:ℂ) ε
  have hN:IsOpen N:=isOpen_ball.preimage k.continuous
  have hNh:h∈N:=by change k h∈ball (0:ℂ) ε;rw[hk];exact mem_ball_self hε
  have hNO:N⊆O:=by
    intro x hx
    obtain ⟨z,hz,hzEq⟩:=hεO hx
    exact (k.injective hzEq) ▸ hz
  have hEq:N\R=k.symm ''(ball (0:ℂ) ε\posRealRay):=by
    ext x
    constructor
    · intro hx
      refine ⟨k x,⟨hx.1,?_⟩,k.symm_apply_apply x⟩
      intro h
      obtain ⟨z,hz,he⟩:=hR.symm ▸ h
      exact hx.2 ((k.injective he) ▸ hz)
    · rintro ⟨z,hz,rfl⟩
      refine ⟨by change k (k.symm z)∈ball (0:ℂ) ε;simpa using hz.1,?_⟩
      intro h
      apply hz.2
      rw[←hR]
      exact ⟨k.symm z,h,k.apply_symm_apply z⟩
  exact ⟨N,hN,hNh,hNO,hEq.symm ▸ (slit_ball_pathConnected hε).image k.symm.continuous⟩

/-- Actual two-ray wake local path-connected approach on its own
physical side. The chart is the checked proper-line half-plane,
so this does NOT assert local connectivity of M. -/
theorem actual_wake_local_pathConnected_side {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    {A B:ℝ}{h x:ℂ}(hAB:A<B)(hB1:B<A+1)
    (hA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>]0) (𝓝 h))
    (hB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>]0) (𝓝 h))
    (hx:x∉actualClosedParameterRay E A h∪actualClosedParameterRay E B h)
    {O:Set ℂ}(hO:IsOpen O)(hh:h∈O):
    ∃N:Set ℂ,IsOpen N∧h∈N∧N⊆O∧IsPathConnected
      (N∩connectedComponentIn (actualClosedParameterRay E A h∪actualClosedParameterRay E B h)ᶜ x):=by
  obtain ⟨k,hk,hSide⟩:=actual_ray_pair_side_half hd E hAB hB1 hA hB hx
  have hOp:IsOpen (k⁻¹' O):=hO.preimage k.continuous
  have h0:(0:ℂ)∈k⁻¹' O:=by change k 0∈O;rwa[hk]
  obtain ⟨ε,hε,hεO⟩:=Metric.isOpen_iff.1 hOp 0 h0
  let N:=k '' ball (0:ℂ) ε
  have hNH: ((ε/2:ℝ):ℂ)*Complex.I∈ball (0:ℂ) ε∩Hp:=by
    constructor
    · rw[mem_ball_zero_iff,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_of_nonneg (half_pos hε).le];linarith
    · change 0<(((ε/2:ℝ):ℂ)*Complex.I).im
      rw[Complex.mul_im];simp;positivity
  have hConn:=((convex_ball (0:ℂ) ε).inter (convex_halfSpace_im_gt 0)).isPathConnected ⟨_,hNH⟩
  have he:N∩connectedComponentIn (actualClosedParameterRay E A h∪actualClosedParameterRay E B h)ᶜ x=
    k ''(ball (0:ℂ) ε∩Hp):=by rw[←hSide];exact (image_inter k.injective).symm
  exact ⟨N,k.isOpenMap _ isOpen_ball,⟨0,mem_ball_self hε,hk⟩,by rintro _ ⟨z,hz,rfl⟩;exact hεO hz,
    he.symm ▸ hConn.image k.continuous⟩

end GeneralMultibrot.ActualNoDecorationLocalSafeTopology
