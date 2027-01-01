/- Private all-degree Multibrot research. True constant-speed projected hyperbolic geodesic loop, smooth with exact physical length and in the genuine marked free homotopy class of the original continuous loop. No simple-loop hypothesis: a loop's marked class, not just winding numbers, is maintained. -/
module
public import GeneralMultibrot.UnboundedPLYLoopMetric
public import GeneralMultibrot.SatelliteCoverGeodesic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
namespace GeneralMultibrot.ActualContainLoopEndpoint
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedPLYLoopMetric
open GeneralMultibrot.UnboundedOuterBoundaryBalls GeneralMultibrot.SatelliteCoverGeodesic
set_option maxHeartbeats 3500000

lemma abs_rr_lt (x:ℝ):|rr x|<1:=by
  rw [rr,abs_div,abs_of_pos (by positivity : 0<Real.exp x+1),div_lt_one (by positivity),abs_lt]
  constructor <;> linarith [Real.exp_pos x]

/-- A continuous loop's lift from basepoint 0 is projected to a true smooth
hyperbolic geodesic with the same endpoints and entire physical free homotopy class. -/
theorem actual_smooth_projected_loop {Y:Set ℂ}{P:ℂ→ℂ}(hP:Univ Y P)(hY:IsOpen Y)
    {γ δ:ℝ→ℂ}(hγ0:γ 0=γ 1)(hδc:ContinuousOn δ (Icc 0 1))
    (hδm:∀t∈Icc (0:ℝ) 1,‖δ t‖<1)(hδ:∀t∈Icc (0:ℝ) 1,P (δ t)=γ t)(hδ0:δ 0=0):
    ∃ β:ℝ→ℂ,PwSmooth β∧β 0=β 1∧FreeHtpy Y γ β∧
      len Y β=ENNReal.ofReal (dd 0 (δ 1)):=by
  have h0:(0:ℝ)∈Icc 0 1:=left_mem_Icc.2 zero_le_one
  have h1:(1:ℝ)∈Icc 0 1:=right_mem_Icc.2 zero_le_one
  let b:=δ 1
  have hb:‖b‖<1:=hδm 1 h1
  let D:=dd 0 b
  have hD:0≤D:=dd_nonneg (by simp) hb
  have hRD:‖b‖=rr D:=(dd_eq_iff hb D).1 rfl
  let w:ℂ:=if b=0 then 1 else b/(‖b‖:ℂ)
  have hw:‖w‖=1:=by
    unfold w;split_ifs with h
    · simp
    · rw [norm_div,norm_real,Real.norm_of_nonneg (norm_nonneg b),div_self (norm_ne_zero_iff.2 h)]
  have hbw:((rr D:ℝ):ℂ)*w=b:=by
    rw [←hRD]
    unfold w;split_ifs with h
    · simp [h]
    · field_simp [show (‖b‖:ℂ)≠0 by exact_mod_cast (norm_ne_zero_iff.2 h)]
  let g:ℝ→ℂ:=fun t=>(rr (D*t):ℝ)*w
  have hgc:ContDiff ℝ 1 g:=((Complex.ofRealCLM.contDiff.comp (rr_contDiff.comp (by fun_prop)))).mul contDiff_const
  have hg:∀t,g t∈ball (0:ℂ) 1:=by
    intro t;rw [mem_ball_zero_iff];unfold g
    rw [norm_mul,hw,mul_one,norm_real,Real.norm_eq_abs]
    exact abs_rr_lt _
  have hg0:g 0=0:=by simp [g,rr]
  have hg1:g 1=b:=by simpa [g] using hbw
  let β:ℝ→ℂ:=fun t=>P (g t)
  have hβ:ContDiff ℝ 1 β:=by
    rw [contDiff_iff_contDiffAt]
    intro t
    have hPAt:AnalyticAt ℝ P (g t):=(hP.diff.analyticAt (isOpen_ball.mem_nhds (hg t))).restrictScalars
    exact hPAt.contDiffAt.comp t hgc.contDiffAt
  have hβ0:β 0=γ 0:=by dsimp [β];rw [hg0,←hδ0,hδ 0 h0]
  have hβ1:β 1=γ 1:=by dsimp [β];rw [hg1];exact hδ 1 h1
  have hF (z:ℂ)(hz:z∈Icc (0:ℝ) 1 ×ℂ Icc 0 1):
      ((1-z.re:ℝ):ℂ)*δ z.im+(z.re:ℂ)*g z.im∈ball (0:ℂ) 1:=by
    have he:=(convex_ball (0:ℂ) 1) (mem_ball_zero_iff.2 (hδm _ hz.2)) (hg z.im)
      (sub_nonneg.2 hz.1.2) hz.1.1 (by ring)
    simpa [Complex.real_smul] using he
  have hHt:FreeHtpy Y γ β:=by
    refine ⟨fun z=>P (((1-z.re:ℝ):ℂ)*δ z.im+(z.re:ℂ)*g z.im),?_,fun z hz=>hP.maps (hF z hz),?_,?_,?_⟩
    · have him:MapsTo Complex.im (Icc (0:ℝ) 1 ×ℂ Icc 0 1) (Icc 0 1):=fun _ hz=>hz.2
      have hδim:=hδc.comp continuous_im.continuousOn him
      have hgim:Continuous (fun z:ℂ=>g z.im):=hgc.continuous.comp continuous_im
      exact hP.diff.continuousOn.comp
        (((by fun_prop:Continuous (fun z:ℂ=>((1-z.re:ℝ):ℂ))).continuousOn.mul hδim).add
        ((by fun_prop:Continuous (fun z:ℂ=>(z.re:ℂ))).continuousOn.mul hgim.continuousOn)) hF
    · intro t ht;simpa using hδ t ht
    · intro t ht;simp [β]
    · intro s hs
      simp only [add_re,ofReal_re,I_re,add_zero,add_im,ofReal_im,I_im,zero_add,hδ0,hg0,mul_zero,add_zero]
      rw [hg1,show δ 1=b from rfl,show ((1-s:ℝ):ℂ)*b+(s:ℂ)*b=b by push_cast;ring]
      exact (hδ 1 h1).trans (hγ0.symm.trans (by rw [←hδ 0 h0,hδ0]))
  refine ⟨β,⟨hβ.continuous.continuousOn,∅,fun a b ha hab hb _=>hβ.contDiffOn⟩,hβ0.trans (hγ0.trans hβ1.symm),hHt,?_⟩
  have hNorm (t:ℝ)(ht:t∈Icc (0:ℝ) 1):‖g t‖=rr (D*t):=by
    unfold g;rw [norm_mul,hw,mul_one,norm_real,Real.norm_of_nonneg (rr_nonneg (mul_nonneg hD ht.1))]
  have hDer (t:ℝ):HasDerivAt g (((D*(1-rr (D*t)^2)/2:ℝ):ℂ)*w) t:=by
    have hbase:HasDerivAt (fun r:ℝ=>D*r) D t:=by simpa using ((hasDerivAt_id t).const_mul D)
    have h2:=(((rr_deriv (D*t)).comp t hbase).ofReal_comp).mul_const w
    refine h2.congr_deriv ?_
    push_cast;ring
  unfold len
  calc
    _=∫⁻ t in Icc (0:ℝ) 1,ENNReal.ofReal D:=by
      refine setLIntegral_congr_fun measurableSet_Icc (fun t ht=>?_)
      have h2:HasDerivAt β ((((D*(1-rr (D*t)^2)/2:ℝ):ℂ)*w) • deriv P (g t)) t:=
        (hP.diff.differentiableAt (isOpen_ball.mem_nhds (hg t))).hasDerivAt.scomp t (hDer t)
      have h3:=hP.lam_mul hY (hg t)
      have h4:0<1-rr (D*t)^2:=by nlinarith [rr_lt (D*t),rr_nonneg (mul_nonneg hD ht.1)]
      rw [hNorm t ht] at h3
      rw [h2.deriv,norm_smul,norm_mul,norm_real,hw,mul_one,Real.norm_of_nonneg (by positivity)]
      congr 1
      change lam Y (P (g t))*(D*(1-rr (D*t)^2)/2*‖deriv P (g t)‖)=D
      calc _=(lam Y (P (g t))*‖deriv P (g t)‖)*(D*(1-rr (D*t)^2)/2):=by ring
        _=D:=by rw [h3];field_simp
    _=ENNReal.ofReal (dd 0 (δ 1)):=by rw [setLIntegral_const,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,mul_one]

end GeneralMultibrot.ActualContainLoopEndpoint
