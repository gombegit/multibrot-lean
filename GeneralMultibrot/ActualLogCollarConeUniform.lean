/-
Private general-degree Multibrot. Uniform actual quasiconformal
differential estimates of the explicit filled log-cone, from
a genuine analytic periodic collar in a slightly larger strip.
The derivative on compact collar fundamental domain controls
both infinite radial cone tails. No globally bounded analytic
derivative is assumed.
-/
module
public import GeneralMultibrot.ActualLogCollarConeDistortion
public import GeneralMultibrot.ActualLogAnnularQuotientGlobal

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.ActualLogCollarCone
open GeneralMultibrot.RigidityBeltrami
set_option maxHeartbeats 1800000

theorem analytic_strip_deriv_period {A B:ℝ}{F:ℂ→ℂ}
    (hf:DifferentiableOn ℂ F {z:ℂ|z.re∈Ioo A B})
    (hp:∀z,z.re∈Ioo A B→F (z+I)=F z+I)
    {z:ℂ}(hz:z.re∈Ioo A B):
    deriv F (z+I)=deriv F z := by
  let O:Set ℂ:={z|z.re∈Ioo A B}
  have hO:IsOpen O:=isOpen_Ioo.preimage continuous_re
  have hz':z+I∈O:=by change (z+I).re∈Ioo A B;simpa
  have h1:=((hf.differentiableAt (hO.mem_nhds hz')).hasDerivAt.comp z
    ((hasDerivAt_id z).add_const I))
  have h2:=((hf.differentiableAt (hO.mem_nhds hz)).hasDerivAt.add_const I)
  have hEq:(fun w=>F (w+I))=ᶠ[𝓝 z] fun w=>F w+I :=
    Filter.eventually_of_mem (hO.mem_nhds hz) fun w hw=>hp w hw
  have he:= (h1.congr_of_eventuallyEq hEq.symm).unique h2
  simpa using he

theorem analytic_strip_deriv_period_int {A B:ℝ}{F:ℂ→ℂ}
    (hf:DifferentiableOn ℂ F {z:ℂ|z.re∈Ioo A B})
    (hp:∀z,z.re∈Ioo A B→F (z+I)=F z+I)
    {z:ℂ}(hz:z.re∈Ioo A B)(n:ℤ):
    deriv F (z+(n:ℂ)*I)=deriv F z:=by
  have hN (w:ℂ)(hw:w.re∈Ioo A B)(k:ℕ):
      deriv F (w+(k:ℂ)*I)=deriv F w:=by
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [show w+((k+1:ℕ):ℂ)*I=(w+(k:ℂ)*I)+I by push_cast;ring,
        analytic_strip_deriv_period hf hp (by simpa using hw),ih]
  cases n with
  | ofNat k=>exact_mod_cast hN z hz k
  | negSucc k=>
    have he:=hN (z+(Int.negSucc k:ℂ)*I) (by simpa using hz) (k+1)
    rw [show z+(Int.negSucc k:ℂ)*I+((k+1:ℕ):ℂ)*I=z by push_cast;ring] at he
    exact he.symm

/-- Actual uniform compact derivative bound and strict ratio
of both cone sides, reduced to a single true fundamental
analytic collar turn. -/
theorem LogCollar.actual_compact_trace_distortion {A a b B:ℝ}{F:ℂ→ℂ}
    (C:LogCollar a b F)(hA:A<a)(hB:b<B)
    (hf:DifferentiableOn ℂ F {z:ℂ|z.re∈Ioo A B})
    (hp:∀z,z.re∈Ioo A B→F (z+I)=F z+I)
    (hPos:∀z,z.re∈Icc a b→0<(deriv F z).re) :
    ∃ M≥0,∃ k∈Ico (0:ℝ) 1,∀z,z.re∈Icc a b→
      ‖deriv F z‖≤M∧‖1-deriv F z‖≤k*‖1+deriv F z‖ := by
  let O:Set ℂ:={z|z.re∈Ioo A B}
  have hO:IsOpen O:=isOpen_Ioo.preimage continuous_re
  let Q:Set ℂ:=(fun p:ℝ×ℝ=>pt p.1 p.2) '' (Icc a b×ˢIcc (0:ℝ) 1)
  have hQ:IsCompact Q:=(isCompact_Icc.prod isCompact_Icc).image pt_continuous
  have hQn:Q.Nonempty:=⟨pt a 0,⟨(a,0),⟨⟨le_rfl,C.hab.le⟩,by simp⟩,rfl⟩⟩
  have hQc:∀z∈Q,z.re∈Icc a b:=by rintro _ ⟨p,hp,rfl⟩;simpa using hp.1
  have hQO:Q⊆O:=fun z hz=>⟨hA.trans_le (hQc z hz).1,(hQc z hz).2.trans_lt hB⟩
  have hD:ContinuousOn (deriv F) Q:=(hf.deriv hO).continuousOn.mono hQO
  have hDn(z:ℂ)(hz:z∈Q):1+deriv F z≠0:=by
    intro he
    have h := congrArg Complex.re he
    simp only [add_re,one_re,zero_re] at h
    linarith [hPos z (hQc z hz)]
  let K:=fun z:ℂ=>‖1-deriv F z‖/‖1+deriv F z‖
  have hK:ContinuousOn K Q:=
    ((continuousOn_const.sub hD).norm).div (continuousOn_const.add hD).norm
      (fun z hz=>norm_ne_zero_iff.mpr (hDn z hz))
  have hLt(z:ℂ)(hz:z∈Q):‖1-deriv F z‖<‖1+deriv F z‖ := by
    have he:‖1+deriv F z‖^2-‖1-deriv F z‖^2=4*(deriv F z).re:=by
      rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
      simp [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,one_re,one_im] <;> ring
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith [he,hPos z (hQc z hz)])
  obtain ⟨w,hw,hmax⟩:=hQ.exists_isMaxOn hQn hK
  obtain ⟨M,hM⟩:=(hQ.image_of_continuousOn hD.norm).bddAbove
  have hk0:0≤K w:=div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hk1:K w<1:=(div_lt_one (norm_pos_iff.mpr (hDn w hw))).mpr (hLt w hw)
  have hDall (z:ℂ) (hz:z.re∈Icc a b):∃ v∈Q,deriv F z=deriv F v:=by
    let n:ℤ:=⌊z.im⌋
    let v:=z-(n:ℂ)*I
    have hvR:v.re=z.re:=by simp [v]
    have hvI:v.im=z.im-(n:ℝ):=by simp [v]
    have hv:v∈Q:=by
      refine ⟨(v.re,v.im),⟨by rw [hvR];exact hz,?_⟩,pt_self v⟩
      rw [hvI]
      exact ⟨sub_nonneg.mpr (Int.floor_le _),(Int.fract_lt_one _).le⟩
    have hvO:v.re∈Ioo A B:=hQO hv
    refine ⟨v,hv,?_⟩
    have he:=analytic_strip_deriv_period_int hf hp hvO n
    rw [show v+(n:ℂ)*I=z by dsimp [v];ring] at he
    exact he
  refine ⟨max M 0,le_max_right _ _,K w,⟨hk0,hk1⟩,fun z hz=>?_⟩
  obtain ⟨v,hv,hD'⟩:=hDall z hz
  rw [hD']
  refine ⟨(hM (mem_image_of_mem _ hv)).trans (le_max_left _ _),?_⟩
  exact (div_le_iff₀ (norm_pos_iff.mpr (hDn v hv))).mp (hmax hv)

/-- Exact uniform analytic distortion and actual operator norm
bound of the whole global log-cone, except its two genuine
seam lines. -/
theorem LogCollar.actual_logCone_uniform_derivative {A a b B:ℝ}{F:ℂ→ℂ}
    (C:LogCollar a b F)(hA:A<a)(hB:b<B)
    (hf:DifferentiableOn ℂ F {z:ℂ|z.re∈Ioo A B})
    (hp:∀z,z.re∈Ioo A B→F (z+I)=F z+I)
    (hPos:∀z,z.re∈Icc a b→0<(deriv F z).re) :
    ∃ M≥0,∃ k∈Ico (0:ℝ) 1, ∀z:ℂ,z.re≠a→z.re≠b→
      DifferentiableAt ℝ (extend a b F) z∧‖fderiv ℝ (extend a b F) z‖≤M∧
      dz (extend a b F) z≠0∧‖dzbar (extend a b F) z‖≤k*‖dz (extend a b F) z‖ := by
  obtain ⟨M,hM,k,hk,hU⟩:=C.actual_compact_trace_distortion hA hB hf hp hPos
  let O:Set ℂ:={z|z.re∈Ioo A B}
  have hO:IsOpen O:=isOpen_Ioo.preimage continuous_re
  let H:=extend a b F
  have hCone (c:ℝ)(hc:c∈Icc a b)(z:ℂ)(he:H=ᶠ[𝓝 z] cone c F):
      DifferentiableAt ℝ H z∧‖fderiv ℝ H z‖≤1+M∧
      dz H z≠0∧‖dzbar H z‖≤k*‖dz H z‖:=by
    have hzC:(pt c z.im).re∈Icc a b:=by simpa
    have hzO:pt c z.im∈O:=⟨hA.trans_le hzC.1,hzC.2.trans_lt hB⟩
    have hFd:HasDerivAt F (deriv F (pt c z.im)) (pt c z.im):=
      (hf.differentiableAt (hO.mem_nhds hzO)).hasDerivAt
    obtain ⟨hd,hdR,hdL,_,_⟩:=cone_wirtinger hFd
    have hn:1+deriv F (pt c z.im)≠0:=by
      intro e
      have hh:=congrArg Complex.re e
      simp only [add_re,one_re,zero_re] at hh
      linarith [hPos _ hzC]
    -- Identical true differential on the local same branch.
    have hEq':fderiv ℝ H z=fderiv ℝ (cone c F) z:=
      (hd.hasFDerivAt.congr_of_eventuallyEq he).fderiv
    have hEqR:dz H z=dz (cone c F) z:=by unfold dz;rw [hEq']
    have hEqL:dzbar H z=dzbar (cone c F) z:=by unfold dzbar;rw [hEq']
    refine ⟨hd.congr_of_eventuallyEq he,?_,?_,?_⟩
    · rw [hEq']
      exact (cone_derivative_norm_le hFd).trans (by linarith [(hU _ hzC).1])
    · rw [hEqR,hdR];exact div_ne_zero hn (by norm_num)
    · rw [hEqR,hEqL,hdR,hdL,norm_div,norm_div]
      have hh:‖(2:ℂ)‖=(2:ℝ):=by norm_num
      rw [hh,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (hU _ hzC).2 (by norm_num)
  refine ⟨1+M,by positivity,k,hk,fun z hzA hzB=>?_⟩
  by_cases hz₁:z.re<a
  · have he:H=ᶠ[𝓝 z] cone a F:=by
      filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hz₁] with w hw
      change extend a b F w=cone a F w
      rw [extend,clamp_le_left C.hab.le hw.le]
      rfl
    exact hCone a ⟨le_rfl,C.hab.le⟩ z he
  by_cases hz₂:b<z.re
  · have he:H=ᶠ[𝓝 z] cone b F:=by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz₂] with w hw
      change extend a b F w=cone b F w
      rw [extend,clamp_ge_right C.hab.le hw.le]
      rfl
    exact hCone b ⟨C.hab.le,le_rfl⟩ z he
  have hZA:a<z.re:=lt_of_le_of_ne (le_of_not_gt hz₁) (Ne.symm hzA)
  have hZB:z.re<b:=lt_of_le_of_ne (le_of_not_gt hz₂) hzB
  have hzC:z.re∈Icc a b:=⟨hZA.le,hZB.le⟩
  have hzO:z∈O:=⟨hA.trans hZA,hZB.trans hB⟩
  have he:H=ᶠ[𝓝 z] F:=by
    filter_upwards [(isOpen_Ioo.preimage continuous_re).mem_nhds (show z.re∈Ioo a b from ⟨hZA,hZB⟩)] with w hw
    exact C.extend_eq ⟨hw.1.le,hw.2.le⟩
  have hdF:=hf.differentiableAt (hO.mem_nhds hzO)
  have hdH:DifferentiableAt ℂ H z:=hdF.congr_of_eventuallyEq he
  have hEq:deriv H z=deriv F z:=(hdF.hasDerivAt.congr_of_eventuallyEq he).deriv
  have hr:‖fderiv ℝ H z‖=‖deriv H z‖:=by
    rw [hdH.hasFDerivAt.restrictScalars ℝ |>.fderiv,ContinuousLinearMap.norm_restrictScalars,←norm_deriv_eq_norm_fderiv]
  refine ⟨hdH.restrictScalars ℝ,?_,?_,?_⟩
  · rw [hr,hEq];linarith [(hU z hzC).1]
  · rw [dz_eq_deriv_of_differentiableAt_complex hdH,hEq]
    exact fun e=>by have hh:=hPos z hzC;rw [e,zero_re] at hh;exact lt_irrefl _ hh
  · rw [dzbar_eq_zero_of_differentiableAt_complex hdH,norm_zero]
    exact mul_nonneg hk.1 (norm_nonneg _)

end GeneralMultibrot.ActualLogCollarCone
