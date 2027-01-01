/- Private all-degree Multibrot research. Actual endpoint hyperbolic distance is at most the physical piecewise smooth loop length in any genuine universal disk cover. The checked complex logarithmic geodesic potential avoids nondifferentiability of the distance at the base point. Adapted local lift derivative proof from the pinned Kurik MLC/ArmLoop.lean, Apache-2.0 1927e00ddc59c199d6968d699b3ab8f20c5e8296. -/
module
public import GeneralMultibrot.UnboundedPLYLoopMetric
public import GeneralMultibrot.UnboundedDiskMetric
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal ComplexConjugate
namespace GeneralMultibrot.ActualContainLoopEndpoint
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedPLYLoopMetric
set_option maxHeartbeats 3500000

/-- A holomorphic real-distance potential: at the marked endpoint b
its real part increases by the exact disk hyperbolic distance from 0. -/
theorem disk_distance_potential {b:ℂ}(hb:‖b‖<1):∃ ξ:ℂ→ℂ,
    DifferentiableOn ℂ ξ (ball 0 1) ∧ (ξ b).re-(ξ 0).re=dd 0 b ∧
      ∀ z∈ball (0:ℂ) 1,‖deriv ξ z‖≤2/(1-‖z‖^2):=by
  by_cases hz:b=0
  · subst b
    refine ⟨fun _=>0,differentiableOn_const _,by simp [dd_self],fun z hz=>?_⟩
    simp only [deriv_const,norm_zero]
    exact div_nonneg (by norm_num) (by have:=mem_ball_zero_iff.1 hz;nlinarith [norm_nonneg z])
  let u:ℂ:=conj b/(‖b‖:ℂ)
  have hb0:0<‖b‖:=norm_pos_iff.2 hz
  have hu:‖u‖=1:=by dsimp [u]; rw [norm_div,RCLike.norm_conj,norm_real,Real.norm_of_nonneg hb0.le,div_self hb0.ne']
  have hub:u*b=(‖b‖:ℂ):=by
    dsimp [u]
    rw [div_mul_eq_mul_div,conj_mul']
    push_cast
    field_simp [ofReal_ne_zero.mpr hb0.ne']
  let ξ:ℂ→ℂ:=fun z=>Complex.log (1+u*z)-Complex.log (1-u*z)
  have hle (z:ℂ)(hz:‖z‖<1):‖u*z‖<1:=by simpa [norm_mul,hu] using hz
  have hp (z:ℂ)(hz:‖z‖<1):0<(1+u*z).re:=by
    have h:=hle z hz;have h1:=abs_re_le_norm (u*z)
    simp only [add_re,one_re];rw [abs_le] at h1;linarith
  have hm (z:ℂ)(hz:‖z‖<1):0<(1-u*z).re:=by
    have h:=hle z hz;have h1:=re_le_norm (u*z)
    simp only [sub_re,one_re];linarith
  have hpoint (z:ℂ)(hz:‖z‖<1):HasDerivAt ξ (2*u/(1-(u*z)^2)) z:=by
    have hP:1+u*z≠0:=fun he=>by have:=hp z hz;rw [he,zero_re] at this;linarith
    have hM:1-u*z≠0:=fun he=>by have:=hm z hz;rw [he,zero_re] at this;linarith
    have h₁:HasDerivAt (fun w:ℂ=>1+u*w) u z:=by simpa using ((hasDerivAt_id z).const_mul u).const_add 1
    have h₂:HasDerivAt (fun w:ℂ=>1-u*w) (-u) z:=by
      change HasDerivAt ((fun _ : ℂ => (1:ℂ)) - (fun w : ℂ => u*w)) (-u) z
      simpa using (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).const_mul u)
    have h:=((Complex.hasDerivAt_log (show 1+u*z∈Complex.slitPlane from Or.inl (hp z hz))).comp z h₁).sub
      ((Complex.hasDerivAt_log (show 1-u*z∈Complex.slitPlane from Or.inl (hm z hz))).comp z h₂)
    apply h.congr_deriv
    rw [show 1-(u*z)^2=(1+u*z)*(1-u*z) by ring]
    field_simp [hP,hM]
    <;> ring
  refine ⟨ξ,fun z hz=>(hpoint z (mem_ball_zero_iff.1 hz)).differentiableAt.differentiableWithinAt,?_,?_⟩
  · dsimp only [ξ]
    rw [mul_zero,add_zero,sub_zero,sub_self,zero_re,sub_zero,hub,sub_re,Complex.log_re,Complex.log_re,dd,pd_zero]
    rw [show (1:ℂ)+(‖b‖:ℂ)=((1+‖b‖:ℝ):ℂ) by push_cast;rfl,show (1:ℂ)-(‖b‖:ℂ)=((1-‖b‖:ℝ):ℂ) by push_cast;rfl]
    rw [norm_real,norm_real,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by linarith)]
    rw [Real.log_div (by positivity) (by linarith)]
  · intro z hz
    have hz':=mem_ball_zero_iff.1 hz
    have hden:0<1-‖z‖^2:=by nlinarith [norm_nonneg z]
    have hD:1-‖z‖^2≤‖1-(u*z)^2‖:=by
      have h:=norm_sub_norm_le (1:ℂ) ((u*z)^2)
      simpa [norm_pow,norm_mul,hu] using h
    rw [(hpoint z hz').deriv,norm_div,norm_mul,norm_ofNat,hu,mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) hden hD

/-- Exact endpoint distance estimate for a genuine cover lift based at 0. -/
theorem actual_loop_endpoint_le_len {Y:Set ℂ}{P:ℂ→ℂ}(hP:Univ Y P)(hY:IsOpen Y)
    {γ δ:ℝ→ℂ}(hγ:PwSmooth γ)(hδc:ContinuousOn δ (Icc 0 1))
    (hδm:∀t∈Icc (0:ℝ) 1,‖δ t‖<1)(hδ:∀t∈Icc (0:ℝ) 1,P (δ t)=γ t)(hδ0:δ 0=0):
    ENNReal.ofReal (dd 0 (δ 1))≤len Y γ:=by
  obtain ⟨ξ,hξ,hξe,hξD⟩:=disk_distance_potential (hδm 1 (right_mem_Icc.2 zero_le_one))
  have hφ:ContinuousOn (fun t=>(ξ (δ t)).re) (Icc 0 1) :=
    continuous_re.comp_continuousOn (hξ.continuousOn.comp hδc fun t ht=>mem_ball_zero_iff.mpr (hδm t ht))
  obtain ⟨hγc,T,hT⟩ := hγ
  have hI := sub_le_lintegral hφ (g:=fun t=>lam Y (γ t)*‖deriv γ t‖)
    (fun t=>by positivity [lam_nonneg Y (γ t)]) T (fun a b ha hab hb hd=>by
      have k1:ContDiffOn ℝ 1 γ (Ioo a b):=(hT a b ha hab hb hd).mono Ioo_subset_Icc_self
      have hsub:Ioo a b⊆Icc 0 1:=fun t ht=>⟨ha.trans ht.1.le,ht.2.le.trans hb⟩
      refine ⟨?_,fun t ht=>?_⟩
      · have e1:ContinuousOn (fun t=>lam Y (γ t)) (Ioo a b):=fun t ht=>by
          have h4:ContinuousAt (lam Y) (P (δ t)):=(hP.lam_cont hY (mem_ball_zero_iff.mpr (hδm t (hsub ht)))).1
          rw [hδ t (hsub ht)] at h4
          exact (ContinuousAt.comp (g:=lam Y) h4 (k1.continuousOn.continuousAt (Ioo_mem_nhds ht.1 ht.2))).continuousWithinAt
        exact e1.mul (k1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).norm
      · have ht':=hsub ht
        have hdt:=mem_ball_zero_iff.mpr (hδm t ht')
        have g1:HasDerivAt γ (deriv γ t) t:=((k1.differentiableOn one_ne_zero).differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
        have g2:=(hP.diff.analyticAt (isOpen_ball.mem_nhds hdt)).hasStrictDerivAt
        have g0:=hP.deriv_ne _ hdt
        have g3:=(g2.to_localInverse g0).hasDerivAt
        rw [hδ t ht'] at g3
        have hδat : ContinuousAt δ t := (hδc.mono hsub).continuousAt (Ioo_mem_nhds ht.1 ht.2)
        have hδder:HasDerivAt δ ((deriv P (δ t))⁻¹*deriv γ t) t:=by
          refine (HasDerivAt.comp t g3 g1).congr_of_eventuallyEq ?_
          filter_upwards [hδat.eventually (g2.hasStrictFDerivAt_equiv g0).eventually_left_inverse,Ioo_mem_nhds ht.1 ht.2] with s hs hs'
          rw [hδ s (hsub hs')] at hs
          exact hs.symm
        let w':= (deriv P (δ t))⁻¹*deriv γ t
        have hξder:HasDerivAt (fun s=>ξ (δ s)) (deriv ξ (δ t)*w') t:=
          ((hξ.differentiableAt (isOpen_ball.mem_nhds hdt)).hasDerivAt).comp t hδder
        refine ⟨_,reCLM.hasFDerivAt.comp_hasDerivAt t hξder,?_⟩
        have h8:=hP.lam_mul hY hdt
        rw [hδ t ht'] at h8
        have h9:lam Y (γ t)*‖deriv γ t‖=2/(1-‖δ t‖^2)*‖w'‖:=by
          rw [←h8,norm_mul,norm_inv]
          have hnorm:=norm_ne_zero_iff.2 g0
          field_simp
        rw [h9]
        calc (deriv ξ (δ t)*w').re≤‖deriv ξ (δ t)*w'‖:=re_le_norm _
          _=‖deriv ξ (δ t)‖*‖w'‖:=norm_mul _ _
          _≤(2/(1-‖δ t‖^2))*‖w'‖:=mul_le_mul_of_nonneg_right (hξD _ hdt) (norm_nonneg _))
  rw [hδ0,hξe] at hI
  exact hI

end GeneralMultibrot.ActualContainLoopEndpoint
