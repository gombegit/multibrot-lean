/- Genuine radial finite-shell cutoff and its exact Laplacian.
A fixed inward step and a moving outward step have equal polar
kernel mass 2π; the outer error can be made small using only
uniform convergence of the density ratio at the ideal boundary. -/
module
public import GeneralMultibrot.UnboundedPuncturedArea

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory Function
open scoped Real ComplexConjugate ContDiff
namespace GeneralMultibrot.ActualRadialOuterCutoff
open GeneralMultibrot.CanonicalGauss
set_option maxHeartbeats 3000000

def step (a b x:ℝ):ℝ:=Real.smoothTransition ((x-a)/b)

theorem step_cd (a b:ℝ):ContDiff ℝ 2 (step a b):=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const b)

theorem step_mem (a b x:ℝ):0≤step a b x∧step a b x≤1:=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem step_zero {a b x:ℝ}(hb:0<b)(hx:x≤a):step a b x=0:=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hb.le)

theorem step_one {a b x:ℝ}(hb:0<b)(hx:a+b≤x):step a b x=1:=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ hb).2 (by linarith))

theorem step_mono {a b:ℝ}(hb:0<b):Monotone (step a b):=
  fun _ _ h=>Real.smoothTransition.monotone (by gcongr)

theorem step_hd (a b x:ℝ):HasDerivAt (step a b) (deriv (step a b) x) x:=
  ((step_cd a b).differentiable two_ne_zero x).hasDerivAt

theorem step_deriv_nonneg {a b:ℝ}(hb:0<b)(x:ℝ):0≤deriv (step a b) x:=(step_mono hb).deriv_nonneg

theorem step_deriv_low {a b x:ℝ}(hb:0<b)(hx:x<a):deriv (step a b) x=0:=by
  have he:step a b=ᶠ[𝓝 x] fun _=>0:=by
    filter_upwards [Iio_mem_nhds hx] with y hy using step_zero hb hy.le
  rw [he.deriv_eq,deriv_const]

theorem step_deriv_high {a b x:ℝ}(hb:0<b)(hx:a+b<x):deriv (step a b) x=0:=by
  have he:step a b=ᶠ[𝓝 x] fun _=>1:=by
    filter_upwards [Ioi_mem_nhds hx] with y hy using step_one hb hy.le
  rw [he.deriv_eq,deriv_const]

def kernel (a b:ℝ)(z:ℂ):ℝ:=deriv (step a b) ‖z‖/‖z‖

theorem kernel_nonneg {a b:ℝ}(hb:0<b)(z:ℂ):0≤kernel a b z:=
  div_nonneg (step_deriv_nonneg hb _) (norm_nonneg _)

theorem kernel_vanish {a b:ℝ}(hb:0<b){z:ℂ}(h:‖z‖<a∨a+b<‖z‖):kernel a b z=0:=by
  rcases h with h|h
  · simp [kernel,step_deriv_low hb h]
  · simp [kernel,step_deriv_high hb h]

theorem kernel_continuous {a b:ℝ}(ha:0<a)(hb:0<b):Continuous (kernel a b):=by
  refine continuous_iff_continuousAt.2 fun z=>?_
  by_cases hz:z=0
  · have he:kernel a b=ᶠ[𝓝 z] fun _=>0:=by
      filter_upwards [ball_mem_nhds z ha] with y hy
      rw [hz,mem_ball_zero_iff] at hy
      exact kernel_vanish hb (Or.inl hy)
    exact continuousAt_const.congr he.symm
  · have hd:Continuous (deriv (step a b)):=((step_cd a b).continuous_deriv (by norm_num))
    exact (hd.continuousAt.comp continuous_norm.continuousAt).div continuous_norm.continuousAt (norm_ne_zero_iff.2 hz)

/-- True polar mass of either shifted radial step. -/
theorem kernel_integral {a b:ℝ}(ha:0<a)(hb:0<b):
    Integrable (kernel a b)∧∫z,kernel a b z=2*Real.pi:=by
  have hlim:Tendsto (step a b) atTop (𝓝 1):=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop (a+b)] with x hx using (step_one hb hx).symm)
  have h1:=integrableOn_Ioi_deriv_of_nonneg' (a:=0) (fun x _=>step_hd a b x)
    (fun x _=>step_deriv_nonneg hb x) hlim
  have h2:=integral_Ioi_of_hasDerivAt_of_nonneg' (a:=0) (fun x _=>step_hd a b x)
    (fun x _=>step_deriv_nonneg hb x) hlim
  rw [step_zero hb ha.le,sub_zero] at h2
  have e:∀y∈Ioi (0:ℝ),y^(Module.finrank ℝ ℂ-1) • (deriv (step a b) y/y)=deriv (step a b) y:=fun y hy=>by
    have hy':y≠0:=(show 0<y from hy).ne'
    simp only [Complex.finrank_real_complex,smul_eq_mul,Nat.add_one_sub_one,pow_one];field_simp
  constructor
  · exact (integrable_fun_norm_addHaar volume (f:=fun y:ℝ=>deriv (step a b) y/y)).2
      (h1.congr_fun (fun y hy=>(e y hy).symm) measurableSet_Ioi)
  · have H:=integral_fun_norm_addHaar (volume:Measure ℂ) (fun y:ℝ=>deriv (step a b) y/y)
    rw [setIntegral_congr_fun measurableSet_Ioi e,h2] at H
    refine H.trans ?_
    rw [Measure.real,Complex.volume_ball,Complex.finrank_real_complex]
    simp

structure Shell where
  a:ℝ
  b:ℝ
  c:ℝ
  e:ℝ
  a_pos:0<a
  b_pos:0<b
  e_pos:0<e
  gap:a+b<c
  outer:c+e<1

namespace Shell
variable (S:Shell)

def g (r:ℝ):ℝ:=(step S.a S.b r-step S.c S.e r)/r

def mass:ℝ:=∫r in (0:ℝ)..1,S.g r

def cut (r:ℝ):ℝ:=1-(∫t in (0:ℝ)..r,S.g t)/S.mass

def physical (z:ℂ):ℝ:=S.cut ‖z‖

theorem c_pos:0<S.c:=by linarith [S.a_pos,S.b_pos,S.gap]

theorem g_zero_low {r:ℝ}(hr:r≤S.a):S.g r=0:=by
  unfold g
  rw [step_zero S.b_pos hr,step_zero S.e_pos (by linarith [S.gap,S.b_pos]),sub_self,zero_div]

theorem g_zero_high {r:ℝ}(hr:S.c+S.e≤r):S.g r=0:=by
  unfold g
  rw [step_one S.e_pos hr,step_one S.b_pos (by linarith [S.gap,S.e_pos]),sub_self,zero_div]

theorem g_nonneg (r:ℝ):0≤S.g r:=by
  by_cases hr:0<r
  · apply div_nonneg _ hr.le
    by_cases hc:r≤S.c
    · rw [step_zero S.e_pos hc,sub_zero];exact (step_mem _ _ _).1
    · push Not at hc
      rw [step_one S.b_pos (by linarith [S.gap])]
      exact sub_nonneg.mpr (step_mem _ _ _).2
  · rw [S.g_zero_low (by linarith [S.a_pos])]

theorem g_cd:ContDiff ℝ 1 S.g:=by
  refine contDiff_iff_contDiffAt.2 fun r=>?_
  by_cases hr:r=0
  · have he:S.g=ᶠ[𝓝 r] fun _=>0:=by
      filter_upwards [Iio_mem_nhds (show r<S.a by simpa [hr] using S.a_pos)] with t ht
      exact S.g_zero_low ht.le
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (((step_cd S.a S.b).of_le one_le_two).sub ((step_cd S.c S.e).of_le one_le_two)).contDiffAt.div
      contDiffAt_id hr

theorem g_eq_middle {r:ℝ}(hl:S.a+S.b≤r)(hr:r≤S.c):S.g r=1/r:=by
  unfold g
  rw [step_one S.b_pos hl,step_zero S.e_pos hr,sub_zero]

theorem mass_lower:S.c-(S.a+S.b)≤S.mass:=by
  have hL:0≤S.a+S.b:=add_nonneg S.a_pos.le S.b_pos.le
  have hc:S.c≤1:=by linarith [S.outer,S.e_pos]
  have hs:S.a+S.b≤S.c:=S.gap.le
  have hh:∀r∈Icc (S.a+S.b) S.c,1≤S.g r:=by
    intro r hr
    rw [S.g_eq_middle hr.1 hr.2,le_div_iff₀ (by linarith [S.a_pos,S.b_pos,hr.1])]
    simpa using hr.2.trans hc
  have h1:∫r in S.a+S.b..S.c,(1:ℝ)≤∫r in S.a+S.b..S.c,S.g r:=
    intervalIntegral.integral_mono_on hs intervalIntegrable_const
      (S.g_cd.continuous.intervalIntegrable _ _) hh
  have h2:0≤∫r in (0:ℝ)..S.a+S.b,S.g r:=
    intervalIntegral.integral_nonneg hL (fun r _=>S.g_nonneg r)
  have h3:0≤∫r in S.c..1,S.g r:=
    intervalIntegral.integral_nonneg hc (fun r _=>S.g_nonneg r)
  have H1:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (S.g_cd.continuous.intervalIntegrable 0 (S.a+S.b))
    (S.g_cd.continuous.intervalIntegrable (S.a+S.b) S.c)
  have H2:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (S.g_cd.continuous.intervalIntegrable 0 S.c)
    (S.g_cd.continuous.intervalIntegrable S.c 1)
  simp at h1
  dsimp [mass]
  linarith

theorem mass_pos:0<S.mass:=(sub_pos.mpr S.gap).trans_le S.mass_lower

theorem cut_hd (r:ℝ):HasDerivAt S.cut (-S.g r/S.mass) r:=by
  have H:=intervalIntegral.integral_hasDerivAt_right
    (S.g_cd.continuous.intervalIntegrable 0 r)
    S.g_cd.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    S.g_cd.continuous.continuousAt
  convert (H.div_const S.mass).const_sub 1 using 1
  · funext x; exact congrArg (fun v:ℝ=>1-v) (div_eq_mul_inv (∫t in (0:ℝ)..x,S.g t) S.mass)
  · ring

theorem cut_cd:ContDiff ℝ 2 S.cut:=by
  rw [show (2:ℕ∞ω)=1+1 by norm_num,contDiff_succ_iff_deriv]
  refine ⟨fun r=>(S.cut_hd r).differentiableAt,by simp,?_⟩
  have he:deriv S.cut=fun r=>-S.g r/S.mass:=funext fun r=>(S.cut_hd r).deriv
  rw [he]
  exact S.g_cd.neg.div_const S.mass

theorem cut_one {r:ℝ}(hr:r≤S.a):S.cut r=1:=by
  have he:∫t in (0:ℝ)..r,S.g t=0:=by
    refine (intervalIntegral.integral_congr (g:=fun _=>0) (fun t ht=>?_)).trans intervalIntegral.integral_zero
    exact S.g_zero_low (ht.2.trans (max_le (by linarith [S.a_pos]) hr))
  simp [cut,he]

theorem cut_zero {r:ℝ}(hr:S.c+S.e≤r):S.cut r=0:=by
  have he:∫t in (0:ℝ)..r,S.g t=S.mass:=by
    have hzero:∫t in r..1,S.g t=0:=by
      refine (intervalIntegral.integral_congr (g:=fun _=>0) (fun t ht=>?_)).trans intervalIntegral.integral_zero
      exact S.g_zero_high ((le_min hr S.outer.le).trans ht.1)
    have H:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (S.g_cd.continuous.intervalIntegrable 0 r)
      (S.g_cd.continuous.intervalIntegrable r 1)
    rw [hzero,add_zero] at H
    exact H
  simp [cut,he,S.mass_pos.ne']

theorem cut_range (r:ℝ):0≤S.cut r∧S.cut r≤1:=by
  by_cases h:r≤S.a
  · rw [S.cut_one h];norm_num
  by_cases h2:S.c+S.e≤r
  · rw [S.cut_zero h2];norm_num
  push Not at h h2
  have hr:0≤r:=by linarith [S.a_pos]
  have hr1:r≤1:=by linarith [S.outer]
  have hI:0≤∫t in (0:ℝ)..r,S.g t:=intervalIntegral.integral_nonneg hr (fun t _=>S.g_nonneg t)
  have hII:∫t in (0:ℝ)..r,S.g t≤S.mass:=by
    have H:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (S.g_cd.continuous.intervalIntegrable 0 r) (S.g_cd.continuous.intervalIntegrable r 1)
    have hRest:0≤∫t in r..1,S.g t:=intervalIntegral.integral_nonneg hr1 (fun t _=>S.g_nonneg t)
    dsimp [mass];linarith
  unfold cut
  exact ⟨sub_nonneg.mpr ((div_le_one S.mass_pos).2 hII),sub_le_self _ (div_nonneg hI S.mass_pos.le)⟩

theorem physical_cd:ContDiff ℝ 2 S.physical:=by
  refine contDiff_iff_contDiffAt.2 fun z=>?_
  by_cases h:z=0
  · have he:S.physical=ᶠ[𝓝 z] fun _=>1:=by
      filter_upwards [ball_mem_nhds z S.a_pos] with w hw
      rw [h,mem_ball_zero_iff] at hw
      exact S.cut_one hw.le
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact S.cut_cd.contDiffAt.comp z (contDiffAt_id.norm ℝ h)

theorem physical_supp:tsupport S.physical⊆closedBall 0 (S.c+S.e):=by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  apply mem_closedBall_zero_iff.2
  by_contra! h
  exact hz (S.cut_zero h.le)

/-- Actual complex gradient of the radial cutoff, expressed solely
in its two step profiles and the true radial mass. -/
theorem W_physical (z:ℂ):
    W S.physical z=-((step S.a S.b ‖z‖-step S.c S.e ‖z‖)/S.mass:ℝ)*z⁻¹:=by
  by_cases h:z=0
  · have he:S.physical=ᶠ[𝓝 z] fun _=>1:=by
      filter_upwards [ball_mem_nhds z S.a_pos] with w hw
      rw [h,mem_ball_zero_iff] at hw
      exact S.cut_one hw.le
    rw [W_congr he,W_const,h]
    simp
  · have hn:0<‖z‖:=norm_pos_iff.2 h
    have hEq:S.physical=ᶠ[𝓝 z] fun x=>S.cut (Real.exp (Real.log ‖x‖)):=by
      filter_upwards [continuous_id.continuousAt.eventually_ne h] with x hx
      rw [Real.exp_log (norm_pos_iff.2 (show x≠0 from hx))]
      rfl
    have hkd:HasDerivAt (fun s=>S.cut (Real.exp s))
        ((-S.g ‖z‖/S.mass)*‖z‖) (Real.log ‖z‖):=by
      have H:=(S.cut_hd (Real.exp (Real.log ‖z‖))).comp _ (Real.hasDerivAt_exp _)
      rwa [Real.exp_log hn] at H
    rw [W_congr hEq,W_real (diff_log_norm (hasDerivAt_id' z) h) hkd,W_log_norm (hasDerivAt_id' z) h]
    simp only [g]
    push_cast
    field_simp [hn.ne',h,S.mass_pos.ne'] <;> ring

def profile (z:ℂ):ℝ:=-(step S.a S.b ‖z‖-step S.c S.e ‖z‖)/S.mass

theorem profile_diff {z:ℂ}(hz:z≠0):DifferentiableAt ℝ S.profile z:=
  (((((step_cd S.a S.b).sub (step_cd S.c S.e)).contDiffAt.comp z
    (contDiffAt_id.norm ℝ hz)).neg.div_const S.mass).differentiableAt two_ne_zero)

theorem W_profile {z:ℂ}(hz:z≠0):
    W S.profile z=
      ((-(deriv (step S.a S.b) ‖z‖-deriv (step S.c S.e) ‖z‖)*‖z‖/S.mass:ℝ):ℂ)*z⁻¹:=by
  have hn:0<‖z‖:=norm_pos_iff.2 hz
  have hEq:S.profile=ᶠ[𝓝 z] fun x=>-(step S.a S.b (Real.exp (Real.log ‖x‖))-
        step S.c S.e (Real.exp (Real.log ‖x‖)))/S.mass:=by
    filter_upwards [continuous_id.continuousAt.eventually_ne hz] with x hx
    rw [Real.exp_log (norm_pos_iff.2 (show x≠0 from hx))]
    rfl
  have hP:HasDerivAt (fun s:ℝ=>-(step S.a S.b (Real.exp s)-step S.c S.e (Real.exp s))/S.mass)
      (-(deriv (step S.a S.b) ‖z‖-deriv (step S.c S.e) ‖z‖)*‖z‖/S.mass) (Real.log ‖z‖):=by
    have h1:=((step_hd S.a S.b (Real.exp (Real.log ‖z‖))).sub
      (step_hd S.c S.e (Real.exp (Real.log ‖z‖)))).neg.comp _ (Real.hasDerivAt_exp _)
    have h2:=h1.div_const S.mass
    rwa [Real.exp_log hn] at h2
  rw [W_congr hEq, W_real (diff_log_norm (hasDerivAt_id' z) hz) hP,W_log_norm (hasDerivAt_id' z) hz]
  simp only [one_div]

/-- True Laplacian of the compact outer cutoff is the difference of
two positive actual polar kernels of exactly equal mass. -/
theorem laplacian_physical (z:ℂ):
    fderiv ℝ (W S.physical) z 1+I*fderiv ℝ (W S.physical) z I=
      ((kernel S.c S.e z-kernel S.a S.b z)/S.mass:ℝ):=by
  by_cases hz:z=0
  · have he:W S.physical=ᶠ[𝓝 z] fun _=>0:=by
      filter_upwards [ball_mem_nhds z S.a_pos] with y hy
      rw [hz,mem_ball_zero_iff] at hy
      rw [S.W_physical,step_zero S.b_pos hy.le,
        step_zero S.e_pos (by linarith [S.gap,S.b_pos]),sub_self,zero_div]
      simp
    rw [he.fderiv_eq,fderiv_fun_const]
    rw [kernel_vanish S.e_pos (Or.inl (by simpa [hz] using S.c_pos)),
      kernel_vanish S.b_pos (Or.inl (by simpa [hz] using S.a_pos))]
    simp
  · have hn:0<‖z‖:=norm_pos_iff.2 hz
    let A:ℂ→ℂ:=fun y=>S.profile y
    have hA:DifferentiableAt ℝ A z:=Complex.ofRealCLM.differentiableAt.comp z (S.profile_diff hz)
    have hInv:HasDerivAt (fun y:ℂ=>y⁻¹) (-(z^2)⁻¹) z:=hasDerivAt_inv hz
    have hB:DifferentiableAt ℝ (fun y:ℂ=>y⁻¹) z:=hInv.differentiableAt.restrictScalars ℝ
    have hEq:W S.physical=fun y=>A y*y⁻¹:=funext fun y=>by
      rw [S.W_physical]
      simp only [A,profile]
      push_cast
      ring
    have hAd (w:ℂ):fderiv ℝ A z w=(fderiv ℝ S.profile z w:ℂ):=by
      rw [show A=Complex.ofRealCLM∘S.profile from rfl,
        (Complex.ofRealCLM.hasFDerivAt.comp z (S.profile_diff hz).hasFDerivAt).fderiv]
      rfl
    have hBd (w:ℂ):fderiv ℝ (fun y:ℂ=>y⁻¹) z w=(-(z^2)⁻¹)*w:=by
      rw [(hInv.hasFDerivAt.restrictScalars ℝ).fderiv]
      simp [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm]
    have hMain:fderiv ℝ (W S.physical) z 1+I*fderiv ℝ (W S.physical) z I=
        conj (W S.profile z)*z⁻¹:=by
      rw [hEq,fderiv_fun_mul hA hB]
      simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,hAd,hBd,W,map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I]
      ring_nf
      simp [Complex.I_sq]
    rw [hMain,S.W_profile hz]
    rw [map_mul,map_inv₀,Complex.conj_ofReal,kernel,kernel]
    have hC:conj z*z=(‖z‖:ℂ)^2:=by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq];push_cast <;> rfl
    push_cast
    field_simp [hz,(map_ne_zero _).2 hz,hn.ne',S.mass_pos.ne']
    rw [←hC]
    ring

end Shell

end GeneralMultibrot.ActualRadialOuterCutoff
