/- The actual arbitrary-degree Blaschke boundary normalization and
continuous real expansion. All parameter continuity is carried by
the literal Möbius factors and selected boundary phase. -/
module
public import GeneralMultibrot.UnboundedAreaBoundaryModel
public import GeneralMultibrot.UnboundedAreaActualBlaschkeBound
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedAreaBoundaryModel GeneralMultibrot.UnboundedAreaActualBlaschkeBound
open GeneralMultibrot.ActualBasinBlaschke
open GeneralMultibrot.UnboundedSiblingBlaschkePolynomials GeneralMultibrot.UnboundedSiblingBlaschkeModel
namespace GeneralMultibrot.UnboundedAreaModelRational
set_option maxHeartbeats 1800000

def md (a z:ℂ):ℂ:=(1-(starRingEnd ℂ) a*a)/(1-(starRingEnd ℂ) a*z)^2

lemma md_hasDeriv {a z:ℂ}(h:1-(starRingEnd ℂ) a*z≠0):HasDerivAt (m a) (md a z) z:=by
  unfold m md
  have hN:HasDerivAt (fun z:ℂ=>z-a) 1 z:=(hasDerivAt_id z).sub_const a
  have hD:HasDerivAt (fun z:ℂ=>1-(starRingEnd ℂ) a*z) (-(starRingEnd ℂ) a) z:=by
    convert (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).const_mul ((starRingEnd ℂ) a)) using 1 <;> simp <;> rfl
  convert hN.div hD h using 1 <;> ring

lemma m_contAt {α:Type*}[TopologicalSpace α]{a z:α→ℂ}{s:α}
    (ha:ContinuousAt a s)(hz:ContinuousAt z s)(h:1-(starRingEnd ℂ) (a s)*z s≠0):
    ContinuousAt (fun x=>m (a x) (z x)) s:=
  (hz.sub ha).div (continuousAt_const.sub ((continuous_star.continuousAt.comp ha).mul hz)) h

lemma md_contAt {α:Type*}[TopologicalSpace α]{a z:α→ℂ}{s:α}
    (ha:ContinuousAt a s)(hz:ContinuousAt z s)(h:1-(starRingEnd ℂ) (a s)*z s≠0):
    ContinuousAt (fun x=>md (a x) (z x)) s:=
  (continuousAt_const.sub ((continuous_star.continuousAt.comp ha).mul ha)).div
    ((continuousAt_const.sub ((continuous_star.continuousAt.comp ha).mul hz)).pow _) (pow_ne_zero _ h)

def Rot (d:ℕ)(U V X O:ℂ→ℂ)(μ z:ℂ):ℂ:=(O μ)⁻¹*actualB d (U μ) (V μ) (X μ) (O μ*z)

def ExpDer (d:ℕ)(U V X O:ℂ→ℂ)(μ:ℂ):ℂ:=
  md (-V μ) (X μ*(m (U μ) (O μ))^d) *
    (X μ*((d:ℂ)*(m (U μ) (O μ))^(d-1)*md (U μ) (O μ)))

theorem actual_normalized_rational_model {d:ℕ}(hd:2≤d){U V X O:ℂ→ℂ}
    (hU:ContinuousOn U (ball 0 1))(hV:ContinuousOn V (ball 0 1))
    (hX:ContinuousOn X (ball 0 1))(hO:ContinuousOn O (ball 0 1))
    (hData:∀μ∈ball (0:ℂ) 1,‖U μ‖<1∧‖V μ‖<1∧‖X μ‖=1∧-V μ=X μ*(-U μ)^d∧
      ‖O μ‖=1∧actualB d (U μ) (V μ) (X μ) (O μ)=O μ):
    let β:=fun μ=>(ExpDer d U V X O μ).re
    Model (Rot d U V X O) β∧
    ∀μ∈ball (0:ℂ) 1,β μ≤4*(d:ℝ)/(1-‖U μ‖)^2:=by
  intro β
  have hDer (μ:ℂ)(hμ:μ∈ball (0:ℂ) 1): HasDerivAt (actualB d (U μ) (V μ) (X μ)) (ExpDer d U V X O μ) (O μ):=by
    obtain ⟨hu,hv,hχ,hvEq,ho,hFix⟩:=hData μ hμ
    have hD1:=moebius_den_ne hu ho.le
    have hY:‖X μ*(m (U μ) (O μ))^d‖=1:=by
      rw [norm_mul,hχ,one_mul,norm_pow,moebius_circle_norm hu ho,one_pow]
    have hD2:=moebius_den_ne (show ‖-V μ‖<1 by simpa using hv) hY.le
    have hInn:=((md_hasDeriv hD1).fun_pow d).const_mul (X μ)
    have hOut:=md_hasDeriv hD2
    have hComp:=hOut.comp (O μ) hInn
    exact hComp
  have hDerβ (μ:ℂ)(hμ:μ∈ball (0:ℂ) 1):1<β μ∧β μ≤4*(d:ℝ)/(1-‖U μ‖)^2∧
      ExpDer d U V X O μ=(β μ:ℂ):=by
    obtain ⟨hu,hv,hχ,hvEq,ho,hFix⟩:=hData μ hμ
    obtain ⟨b,hb,hbU,hB⟩:=actualB_boundary_fixed_beta hd hu hv hχ hvEq ho hFix
    have he:ExpDer d U V X O μ=(b:ℂ):=(hDer _ hμ).deriv.symm.trans hB.deriv
    have hβ:β μ=b:=by change (ExpDer d U V X O μ).re=b;rw [he,ofReal_re]
    rw [hβ];exact ⟨hb,hbU,he⟩
  have hβC(μ:ℂ)(hμ:μ∈ball (0:ℂ) 1):ContinuousAt β μ:=by
    obtain ⟨hu,hv,hχ,hvEq,ho,hFix⟩:=hData μ hμ
    have huC:=hU.continuousAt (isOpen_ball.mem_nhds hμ)
    have hvC:=hV.continuousAt (isOpen_ball.mem_nhds hμ)
    have hxC:=hX.continuousAt (isOpen_ball.mem_nhds hμ)
    have hoC:=hO.continuousAt (isOpen_ball.mem_nhds hμ)
    have hD1:=moebius_den_ne hu ho.le
    have hMC:=m_contAt huC hoC hD1
    have hMD:=md_contAt huC hoC hD1
    have hY:‖X μ*(m (U μ) (O μ))^d‖=1:=by rw [norm_mul,hχ,one_mul,norm_pow,moebius_circle_norm hu ho,one_pow]
    have hD2:=moebius_den_ne (show ‖-V μ‖<1 by simpa using hv) hY.le
    have hYC:=hxC.mul (hMC.pow d)
    have hD:=md_contAt hvC.neg hYC hD2
    have hPow:ContinuousAt (fun t=>(d:ℂ)*(m (U t) (O t))^(d-1)) μ:=
      continuousAt_const.mul (hMC.pow (d-1))
    have hExpC:ContinuousAt (ExpDer d U V X O) μ:=hD.mul (hxC.mul (hPow.mul hMD))
    change ContinuousAt (fun μ=>(ExpDer d U V X O μ).re) μ
    exact Complex.continuous_re.continuousAt.comp hExpC
  have hR(μ:ℂ)(hμ:μ∈ball (0:ℂ) 1): ∀ᶠ p:ℂ × ℂ in 𝓝 (μ,1),
      ContinuousAt (fun p:ℂ × ℂ=>Rot d U V X O p.1 p.2) p ∧ DifferentiableAt ℂ (Rot d U V X O p.1) p.2:=by
    obtain ⟨hu,hv,hχ,hvEq,ho,hFix⟩:=hData μ hμ
    let a:ℂ × ℂ→ℂ:=fun p=>U p.1
    let v:ℂ × ℂ→ℂ:=fun p=>-V p.1
    let x:ℂ × ℂ→ℂ:=fun p=>X p.1
    let o:ℂ × ℂ→ℂ:=fun p=>O p.1
    let z:ℂ × ℂ→ℂ:=fun p=>o p*p.2
    let y:ℂ × ℂ→ℂ:=fun p=>x p*(m (a p) (z p))^d
    let A( p:ℂ × ℂ):Prop:=1-(starRingEnd ℂ) (a p)*z p≠0
    let B( p:ℂ × ℂ):Prop:=1-(starRingEnd ℂ) (v p)*y p≠0
    have hAC (p:ℂ × ℂ)(hp:p.1∈ball (0:ℂ) 1):ContinuousAt a p:=(hU.continuousAt (isOpen_ball.mem_nhds hp)).comp continuous_fst.continuousAt
    have hVC (p:ℂ × ℂ)(hp:p.1∈ball (0:ℂ) 1):ContinuousAt v p:=((hV.continuousAt (isOpen_ball.mem_nhds hp)).comp continuous_fst.continuousAt).neg
    have hXC (p:ℂ × ℂ)(hp:p.1∈ball (0:ℂ) 1):ContinuousAt x p:=(hX.continuousAt (isOpen_ball.mem_nhds hp)).comp continuous_fst.continuousAt
    have hOC (p:ℂ × ℂ)(hp:p.1∈ball (0:ℂ) 1):ContinuousAt o p:=(hO.continuousAt (isOpen_ball.mem_nhds hp)).comp continuous_fst.continuousAt
    have hZC(p:ℂ × ℂ)(hp:p.1∈ball (0:ℂ) 1):ContinuousAt z p:=(hOC p hp).mul continuous_snd.continuousAt
    have hA0:A (μ,1):=by dsimp [A,a,z,o];rw [mul_one];exact moebius_den_ne hu ho.le
    have hYC(p:ℂ × ℂ)(hp:p.1∈ball (0:ℂ) 1)(hA:A p):ContinuousAt y p:=(hXC p hp).mul ((m_contAt (hAC p hp) (hZC p hp) hA).pow d)
    have hB0:B (μ,1):=by
      dsimp[B,v,y,o,x,a,z];rw [mul_one]
      apply moebius_den_ne (show ‖-V μ‖<1 by simpa using hv)
      rw [norm_mul,hχ,one_mul,norm_pow,moebius_circle_norm hu ho,one_pow]
    have hEv1:∀ᶠ p:ℂ × ℂ in 𝓝 (μ,1),A p:=
      ((continuousAt_const.sub ((continuous_star.continuousAt.comp (hAC (μ,1) hμ)).mul (hZC (μ,1) hμ))).eventually_ne hA0)
    have hEv2:∀ᶠ p:ℂ × ℂ in 𝓝 (μ,1),B p:=
      ((continuousAt_const.sub ((continuous_star.continuousAt.comp (hVC (μ,1) hμ)).mul (hYC (μ,1) hμ hA0))).eventually_ne hB0)
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds hμ),hEv1,hEv2] with p hp hA hB
    have hO0:O p.1≠0:=norm_ne_zero_iff.1 (by rw [(hData _ hp).2.2.2.2.1];norm_num)
    constructor
    · exact ((hOC p hp).inv₀ hO0).mul (m_contAt (hVC p hp) (hYC p hp hA) hB)
    · have hZHas:HasDerivAt (fun w:ℂ=>O p.1*w) (O p.1) p.2:=by simpa using (hasDerivAt_id p.2).const_mul (O p.1)
      have hMo:=md_hasDeriv (a:=U p.1) (z:=O p.1*p.2) hA
      have hMHas:HasDerivAt (fun w:ℂ=>m (U p.1) (O p.1*w)) (md (U p.1) (O p.1*p.2)*O p.1) p.2:=
        hMo.comp p.2 hZHas
      have hYHas:=((hMHas.fun_pow d).const_mul (X p.1))
      have hOut:=md_hasDeriv (a:=-V p.1) (z:=X p.1*(m (U p.1) (O p.1*p.2))^d) hB
      have hRotHas:=((hOut.comp p.2 hYHas).const_mul ((O p.1)⁻¹))
      change DifferentiableAt ℂ (fun w:ℂ=>(O p.1)⁻¹*m (-V p.1) (X p.1*(m (U p.1) (O p.1*w))^d)) p.2
      simpa only [Function.comp_def] using hRotHas.differentiableAt
  refine ⟨⟨?_,?_,fun μ hμ=>(hDerβ μ hμ).1,hβC,?_,hR⟩,fun μ hμ=>(hDerβ μ hμ).2.1⟩
  · intro μ hμ
    obtain ⟨hu,hv,hχ,hvEq,ho,hFix⟩:=hData μ hμ
    have hO0:O μ≠0:=norm_ne_zero_iff.1 (by rw [ho];norm_num)
    unfold Rot;rw [mul_one,hFix,inv_mul_cancel₀ hO0]
  · intro μ hμ
    have hO0:O μ≠0:=norm_ne_zero_iff.1 (by rw [(hData _ hμ).2.2.2.2.1];norm_num)
    have hD:HasDerivAt (fun z:ℂ=>O μ*z) (O μ) 1:=by simpa using (hasDerivAt_id (1:ℂ)).const_mul (O μ)
    have hB:HasDerivAt (actualB d (U μ) (V μ) (X μ)) (β μ:ℂ) (O μ):=by rw [←(hDerβ μ hμ).2.2];exact hDer μ hμ
    have hB1:HasDerivAt (actualB d (U μ) (V μ) (X μ)) (β μ:ℂ) (O μ*1):=by
      simpa only [mul_one] using hB
    have h:=((hB1.comp 1 hD).const_mul ((O μ)⁻¹))
    have h':HasDerivAt (Rot d U V X O μ) ((O μ)⁻¹*((β μ:ℂ)*O μ)) 1:=by
      change HasDerivAt (fun w:ℂ=>(O μ)⁻¹*actualB d (U μ) (V μ) (X μ) (O μ*w))
        ((O μ)⁻¹*((β μ:ℂ)*O μ)) 1
      simpa only [Function.comp_def] using h
    have hCoeff:((O μ)⁻¹*((β μ:ℂ)*O μ))=(β μ:ℂ):=by field_simp [hO0]
    rwa [hCoeff] at h' 
  · intro μ hμ z hz
    obtain ⟨hu,hv,hχ,hvEq,ho,hFix⟩:=hData μ hμ
    have hZ:O μ*z∈ball (0:ℂ) 1:=by rw [mem_ball_zero_iff,norm_mul,ho,one_mul];exact mem_ball_zero_iff.1 hz
    rw [mem_ball_zero_iff,Rot,norm_mul,norm_inv,ho,inv_one,one_mul]
    exact mem_ball_zero_iff.1 (actualB_maps hu hv hχ (by omega) hZ)
end GeneralMultibrot.UnboundedAreaModelRational
