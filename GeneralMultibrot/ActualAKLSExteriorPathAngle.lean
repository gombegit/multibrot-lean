/- Exact logarithmic lift and angular representatives of a genuine
proper path in the round exterior. The outer limit fixes the correct
integer deck choice and the inner phase is its actual limit. -/
module
public import GeneralMultibrot.ActualAKLSExteriorArcOrder
public import GeneralMultibrot.ActualCoLandingPeriod

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ArcOrder GeneralMultibrot.ActualAKLSExteriorArcOrder
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualAKLSExteriorPathAngle
set_option maxHeartbeats 3000000

theorem actual_exterior_path_log_with_outer_angle {W:ℝ→ℂ}
    (hW:Continuous W)(hPos:∀s,1<‖W s‖)
    {u:ℂ}(hu:‖u‖=1)(hLow:Tendsto W atBot (𝓝 u))
    (hHigh:Tendsto (fun s=>‖W s‖) atTop atTop)
    {A:ℝ}(hTop:Tendsto (fun s=>W s/(‖W s‖:ℂ)) atTop (𝓝 (phaseAngle A))):
    ∃L:ℝ→ℂ,∃B:ℝ,
      Continuous L∧(∀s,exp (L s)=W s)∧(∀s,0<(L s).re)∧
      Tendsto (fun s=>(L s).re) atBot (𝓝 0)∧Tendsto (fun s=>(L s).re) atTop atTop∧
      Tendsto (fun s=>(L s).im) atBot (𝓝 (2*Real.pi*B))∧
      Tendsto (fun s=>(L s).im) atTop (𝓝 (2*Real.pi*A))∧phaseAngle B=u:=by
  obtain ⟨L,hL,hE⟩:=exists_log1 hW (fun s=>norm_ne_zero_iff.1 ((zero_lt_one.trans (hPos s)).ne'))
  have hRe(s:ℝ):(L s).re=Real.log ‖W s‖:=by rw [←hE,norm_exp,Real.log_exp]
  have hReP(s:ℝ):0<(L s).re:=by rw [hRe];exact Real.log_pos (hPos s)
  have hNB:Tendsto (fun s=>‖W s‖) atBot (𝓝 1):=by simpa only [hu] using hLow.norm
  have hRB:Tendsto (fun s=>(L s).re) atBot (𝓝 0):=by
    have h:=((Real.continuousAt_log one_ne_zero).tendsto.comp hNB)
    rw [Real.log_one] at h
    exact h.congr (fun s=>(hRe s).symm)
  have hRT:Tendsto (fun s=>(L s).re) atTop atTop:=
    (Real.tendsto_log_atTop.comp hHigh).congr (fun s=>(hRe s).symm)
  let M:ℝ→ℂ:=fun s=>((L s).im:ℂ)*I
  have hM:Continuous M:=(continuous_ofReal.comp (continuous_im.comp hL)).mul continuous_const
  have hME(s:ℝ):exp (M s)=W s/(‖W s‖:ℂ):=by
    have h:exp ((L s).re:ℂ)*exp (M s)=exp (L s):=by
      rw [←exp_add]
      exact congrArg exp (re_add_im (L s))
    rw [←ofReal_exp,←norm_exp,hE] at h
    exact (eq_div_iff (by exact_mod_cast (zero_lt_one.trans (hPos s)).ne')).2 (by rw [mul_comm];exact h)
  have hNC:Tendsto (fun s=>(‖W s‖:ℂ)) atBot (𝓝 1):=by
    simpa only [Function.comp_def,ofReal_one] using continuous_ofReal.continuousAt.tendsto.comp hNB
  have hMB:Tendsto (fun s=>exp (M s)) atBot (𝓝 u):=by
    have h:=hLow.div hNC one_ne_zero
    rw [div_one] at h
    exact h.congr (fun s=>(hME s).symm)
  have hMT:Tendsto (fun s=>exp (M s)) atTop (𝓝 (phaseAngle A)):=
    hTop.congr (fun s=>(hME s).symm)
  obtain ⟨m,hm,hmT⟩:=log_tendsto hM (norm_ne_zero_iff.1 ((norm_phaseAngle A).trans_ne one_ne_zero)) hMT
  obtain ⟨l,hl,hlT⟩:=log_tendsto (hM.comp continuous_neg)
    (norm_ne_zero_iff.1 (hu.trans_ne one_ne_zero)) (hMB.comp tendsto_neg_atTop_atBot)
  have hlB:Tendsto M atBot (𝓝 l):=by
    have h:=hlT.comp tendsto_neg_atBot_atTop
    simpa only [Function.comp_def,neg_neg] using h
  have hmr:m.re=0:=by
    have h:Tendsto (fun s:ℝ=>(M s).re) atTop (𝓝 m.re):=continuous_re.continuousAt.tendsto.comp hmT
    have h0:Tendsto (fun s:ℝ=>(M s).re) atTop (𝓝 (0:ℝ)):=by
      simpa [M] using (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(0:ℝ)) atTop (𝓝 0))
    exact tendsto_nhds_unique h h0
  have hlr:l.re=0:=by
    have h:Tendsto (fun s:ℝ=>(M s).re) atBot (𝓝 l.re):=continuous_re.continuousAt.tendsto.comp hlB
    have h0:Tendsto (fun s:ℝ=>(M s).re) atBot (𝓝 (0:ℝ)):=by
      simpa [M] using (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(0:ℝ)) atBot (𝓝 0))
    exact tendsto_nhds_unique h h0
  have hmEq:exp m=exp (((2*Real.pi*A:ℝ):ℂ)*I):=hm
  obtain ⟨k,hk⟩:=exp_eq_exp_iff_exists_int.1 hmEq
  let T:ℂ:=(k:ℂ)*(2*(Real.pi:ℂ)*I)
  have hT:exp T=1:=exp_eq_one_iff.2 ⟨k,rfl⟩
  have hTR:T.re=0:=by simp [T,mul_im,mul_re]
  have hTM:T.im=(k:ℝ)*(2*Real.pi):=by simp [T,mul_im,mul_re]
  let L':ℝ→ℂ:=fun s=>L s-T
  let B:ℝ:=(l.im-T.im)/(2*Real.pi)
  have hL'R(s:ℝ):(L' s).re=(L s).re:=by simp [L',sub_re,hTR]
  have hMIm(s:ℝ):(M s).im=(L s).im:=by simp [M]
  have hLT:Tendsto (fun s=>(L s).im) atTop (𝓝 m.im):=
    (continuous_im.continuousAt.tendsto.comp hmT).congr hMIm
  have hLB:Tendsto (fun s=>(L s).im) atBot (𝓝 l.im):=
    (continuous_im.continuousAt.tendsto.comp hlB).congr hMIm
  have hAB:m.im-T.im=2*Real.pi*A:=by
    have hi:=congrArg Complex.im hk
    change m.im=((((2*Real.pi*A:ℝ):ℂ)*I)+T).im at hi
    simp [add_im,mul_im,mul_re] at hi
    linarith
  have hBB:l.im-T.im=2*Real.pi*B:=by
    dsimp [B]
    field_simp [Real.two_pi_pos.ne'] <;> ring
  have hBphase:phaseAngle B=u:=by
    have he:(((2*Real.pi*B:ℝ):ℂ)*I)=l-T:=by
      apply Complex.ext
      · simp [sub_re,hlr,hTR]
      · simp only [sub_im,mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,mul_zero,add_zero]
        exact hBB.symm
    change exp (((2*Real.pi*B:ℝ):ℂ)*I)=u
    rw [he,exp_sub,hl,hT,div_one]
  refine ⟨L',B,hL.sub continuous_const,?_,?_,?_,?_,?_,?_,hBphase⟩
  · intro s;change exp (L s-T)=W s;rw [exp_sub,hT,div_one,hE]
  · intro s;rw [hL'R];exact hReP s
  · exact hRB.congr (fun s=>(hL'R s).symm)
  · exact hRT.congr (fun s=>(hL'R s).symm)
  · simpa only [L',sub_im,hBB] using hLB.sub_const T.im
  · simpa only [L',sub_im,hAB] using hLT.sub_const T.im

end GeneralMultibrot.ActualAKLSExteriorPathAngle
