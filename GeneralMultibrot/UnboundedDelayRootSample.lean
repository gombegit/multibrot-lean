/- An actual inward-parent multiplier sample near every satellite
root, with uniform chart distance and radial deficit e/k².
This is the physical Section 8.3 near-root sampling lemma. -/
module
public import GeneralMultibrot.UnboundedActualMarkedStrip
public import GeneralMultibrot.UnboundedAnnularNoncriticality
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedParentChildStrip GeneralMultibrot.UnboundedParameterChart
open GeneralMultibrot.UnboundedMarkedMultiplierCover
namespace GeneralMultibrot.UnboundedDelayRootSample
set_option maxHeartbeats 2000000

/-- Uniform small target preimages for marked holomorphic Z with
Z(1)=0, Z'(1)=-1 and common disk bound. -/
lemma uniform_Z_preimage {η C ε:ℝ} (hη:0<η) (hC:0<C) (hε:0<ε):
    ∃ r:ℝ,0<r∧r<ε∧r<η∧∀ Z:ℂ→ℂ,
      AnalyticOnNhd ℂ Z (ball 1 η)→Z 1=0→deriv Z 1= -1→
      (∀ μ∈ball (1:ℂ) η,‖Z μ‖≤C*‖μ-1‖)→
      ∀ w:ℂ,‖w‖<r/4→∃ μ:ℂ,‖μ-1‖≤r∧Z μ=w:=by
  let K:=(C+1)/η
  have hK:0<K:=by dsimp [K];positivity
  let r:=min (min (η/2) (ε/2)) (1/(4*K))
  have hr:0<r:=lt_min (lt_min (half_pos hη) (half_pos hε)) (by positivity)
  have hrη:r<η:=(min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hrε:r<ε:=(min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hKr:r*K≤1/4:=by
    apply (le_div_iff₀ hK).1
    convert min_le_right (min (η/2) (ε/2)) (1/(4*K)) using 1
    field_simp
  refine ⟨r,hr,hrε,hrη,?_⟩
  intro Z hZ hZ0 hZd hZB w hw
  let F:ℂ→ℂ:=fun x=>Z (1+x)
  have hFm:MapsTo (fun x:ℂ=>1+x) (ball 0 η) (ball 1 η):=by
    intro x hx
    rwa [mem_ball_iff_norm,add_sub_cancel_left,←mem_ball_zero_iff]
  have hFd:DifferentiableOn ℂ F (ball 0 η):=hZ.differentiableOn.comp (by fun_prop) hFm
  have hF0:F 0=0:=by simp [F,hZ0]
  have hFder:deriv F 0= -1:=by
    have hh:HasDerivAt Z (-1) (1:ℂ):=by
      rw [←hZd]
      exact (hZ 1 (mem_ball_self hη)).differentiableAt.hasDerivAt
    have he:HasDerivAt (fun x:ℂ=>1+x) 1 0:=(hasDerivAt_id (0:ℂ)).const_add 1
    have hh':HasDerivAt Z (-1) ((fun x:ℂ=>1+x) 0):=by simpa using hh
    simpa [F,Function.comp_def] using (hh'.comp 0 he).deriv
  have hFB:∀ x∈ball (0:ℂ) η,‖F x‖≤C*η:=by
    intro x hx
    have hh:=hZB (1+x) (hFm hx)
    rw [add_sub_cancel_left] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hx).le hC.le)
  have hRemainder:∀ x∈ball (0:ℂ) η,‖F x+x‖≤K*‖x‖^2:=by
    intro x hx
    have hh:=holomorphic_quadratic_remainder hη hFd hF0 hFder hFB hx
    apply hh.trans
    have he:(C*η+η)/η^2=K:=by dsimp [K];field_simp <;> ring
    rw [he]
  have hLow:∀ x∈closedBall (0:ℂ) r,‖x‖/2≤‖F x‖:=by
    intro x hx
    have hxN:=mem_closedBall_zero_iff.1 hx
    have hh:=hRemainder x (mem_ball_zero_iff.2 (hxN.trans_lt hrη))
    have htri:=norm_sub_le (F x+x) (F x)
    rw [add_sub_cancel_left] at htri
    have hq:K*‖x‖≤1/4:=(mul_le_mul_of_nonneg_left hxN hK.le).trans (by nlinarith [hKr])
    have hQ:K*‖x‖^2≤‖x‖/4:=by nlinarith [mul_le_mul_of_nonneg_right hq (norm_nonneg x)]
    linarith [norm_nonneg x]
  have hCont:DiffContOnCl ℂ F (ball 0 r):=by
    refine hFd.diffContOnCl_ball ?_
    intro z hz
    exact closedBall_subset_ball hrη hz
  have hImg:=hCont.ball_subset_image_closedBall hr (ε:=r/2)
    (fun z hz=>by rw [hF0,sub_zero];have hh:=hLow z (sphere_subset_closedBall hz);rwa [mem_sphere_zero_iff_norm.1 hz] at hh)
    (by
      refine Eventually.frequently (f:=𝓝[≠](0:ℂ)) ?_ |>.filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (closedBall_mem_nhds (0:ℂ) hr)] with z hz hzb he
      have hge:=hLow z hzb
      rw [he,hF0,norm_zero] at hge
      exact (not_le_of_gt (half_pos (norm_pos_iff.2 hz))) hge)
  have hwB:w∈ball (F 0) (r/2/2):=by rw [hF0,mem_ball_zero_iff];linarith
  obtain ⟨x,hx,hxEq⟩:=hImg hwB
  exact ⟨1+x,by simpa [add_sub_cancel_left] using mem_closedBall_zero_iff.1 hx,hxEq⟩

lemma abs_log_sub_one {x:ℝ} (hx:0≤x) (hx1:x≤1/2):|Real.log (1-x)|≤2*x:=by
  have h2:=Real.one_sub_inv_le_log_of_pos (show 0<1-x by linarith)
  have h3:=Real.log_nonpos (show 0≤1-x by linarith) (by linarith)
  rw [abs_of_nonpos h3]
  have h4:(1-x)⁻¹≤1+2*x:=by
    rw [inv_le_iff_one_le_mul₀ (show 0<1-x by linarith)]
    nlinarith
  linarith

/-- A true parent attracting multiplier at radial distance e/k² from
the root, realized by the actual analytic child chart at a point
within any prescribed fixed collar of its marked root ζ=1. -/
theorem actual_near_root_attracting_sample {d:ℕ} (hd:2≤d)
    {ε δ₀:ℝ} (hε:0<ε) (hδ₀:0<δ₀):
    ∃ e:ℝ,0<e∧e≤1/2∧∀ p k:ℕ,2≤k→∀ cPar cChild:ℂ,
      cPar∈attractingPeriodLocus d p→cChild∈attractingPeriodLocus d (p*k)→
      ∀ APar:HyperbolicMultiplierChart d p cPar,
      ∀ AChild:HyperbolicMultiplierChart d (p*k) cChild,
      ∀ FPar FChild:ℂ→ℂ,
      ContinuousOn FPar (closedBall (0:ℂ) 1)→EqOn FPar APar.ψ (ball 0 1)→
      ContinuousOn FChild (closedBall (0:ℂ) 1)→EqOn FChild AChild.ψ (ball 0 1)→
      ∀ ξ:ℂ,‖ξ‖=1→IsPrimitiveRoot (ξ^(d-1)) k→FChild 1=FPar ξ→
      ∀ ΨChild:ℂ→ℂ,AnalyticOnNhd ℂ ΨChild (ball (0:ℂ) (1+ε))→
      EqOn ΨChild AChild.ψ (ball (0:ℂ) 1)→
      ∃ w z:ℂ,‖w-1‖≤δ₀∧ExactPeriodicPoint d (ΨChild w) z p∧
        1-‖cycleMultiplier d (ΨChild w) z p‖=e/(k:ℝ)^2:=by
  classical
  obtain ⟨R,B,η,C,hR,hB,hη,hC,hStrip⟩:=actual_uniform_satellite_parameter_strip_marked hd
    (GeneralMultibrot.UnboundedA2.actual_uniform_annular_noncriticality hd)
  let m:=d-1
  have hm:0<m:=by dsimp [m];omega
  let K:ℝ:=(m:ℝ)*2^m
  have hK:0<K:=by dsimp [K];positivity
  let δ:=min (min (ε/2) (δ₀/2)) (min (1/2:ℝ) (η/(2*K)))
  have hδ:0<δ:=lt_min (lt_min (half_pos hε) (half_pos hδ₀)) (lt_min (by norm_num) (by positivity))
  have hδε:δ<ε:=(min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hδ₀':δ<δ₀:=(min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hδ1:δ≤1/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hδη:δ≤η/(2*K):=(min_le_right _ _).trans (min_le_right _ _)
  let W:ℂ→ℂ:=fun μ=>Complex.exp (Complex.log μ/(m:ℂ))
  have hmC:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
  have hW0:W 1=1:=by simp [W]
  have hWc:ContinuousAt W 1:=by
    exact Complex.continuous_exp.continuousAt.comp (((Complex.differentiableAt_log Complex.one_mem_slitPlane).continuousAt).div_const _)
  obtain ⟨α,hα,hαW⟩:=Metric.continuousAt_iff.1 hWc δ hδ
  obtain ⟨r,hr,hrα,hrη,hPre⟩:=uniform_Z_preimage hη hC (lt_min hα (by norm_num:0<(1/2:ℝ)))
  let e:=min (1/4:ℝ) (r/64)
  have he:0<e:=lt_min (by norm_num) (by positivity)
  have he4:e≤1/4:=min_le_left _ _
  have her:e≤r/64:=min_le_right _ _
  refine ⟨e,he,by linarith,?_⟩
  intro p k hk cPar cChild hcPar hcChild APar AChild FPar FChild hFPar hEqPar hFChild hEqChild ξ hξ hPrim hAttach ΨChild hΨChild hΨEq
  obtain ⟨Ψ,P,I,Z,hΨ0,hP1,hEqΨ,hP,hZ,hZ0,hZd,hZB,hStripB,hΨa,hI0,hIc,s,hs,hPEq⟩:=
    hStrip p k hk cPar cChild hcPar hcChild APar AChild FPar FChild hFPar hEqPar hFChild hEqChild ξ hξ hPrim hAttach
  have hkR:(2:ℝ)≤k:=by exact_mod_cast hk
  let x:=e/(k:ℝ)^2
  have hx:0<x:=by dsimp [x];positivity
  have hx2:x≤1/2:=by dsimp [x];rw [div_le_iff₀ (by positivity)];nlinarith
  have hx1:x<1:=by linarith
  let b:ℝ:=(k:ℝ)^2*Real.log (1-x)
  have hbNeg:b<0:=by dsimp [b];exact mul_neg_of_pos_of_neg (by positivity) (Real.log_neg (by linarith) (by linarith))
  have hb:‖(b:ℂ)‖<r/4:=by
    rw [norm_real,Real.norm_eq_abs,show b=(k:ℝ)^2*Real.log (1-x) from rfl,abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤(k:ℝ)^2)]
    calc
      _≤(k:ℝ)^2*(2*x):=mul_le_mul_of_nonneg_left (abs_log_sub_one hx.le hx2) (by positivity)
      _=2*e:=by dsimp [x];field_simp
      _<r/4:=by linarith
  obtain ⟨μ,hμ,hμZ⟩:=hPre Z hZ hZ0 hZd (fun w hw=>(hZB w hw).2.2.1) (b:ℂ) hb
  have hμη:μ∈ball (1:ℂ) η:=mem_ball_iff_norm.2 (hμ.trans_lt hrη)
  have hμα:dist μ 1<α:=by
    rw [dist_eq_norm]
    exact hμ.trans_lt (hrα.trans_le (min_le_left _ _))
  have hμnear:‖μ-1‖<1/2:=hμ.trans_lt (hrα.trans_le (min_le_right _ _))
  have hμ0:μ≠0:=by intro he;rw [he,zero_sub,norm_neg,norm_one] at hμnear;linarith
  let w:=W μ
  have hw:‖w-1‖<δ:=by
    have hh:=hαW hμα
    rwa [dist_eq_norm,hW0] at hh
  have hwP:w^m=μ:=by
    dsimp only [w,W]
    rw [←Complex.exp_nat_mul,mul_div_cancel₀ _ hmC,Complex.exp_log hμ0]
  let U:=ball (1:ℂ) δ
  have hPow:MapsTo (fun z:ℂ=>z^m) U (ball 1 η):=by
    intro z hz
    have hzN:‖z-1‖<δ:=mem_ball_iff_norm.1 hz
    have hz2:‖z‖≤2:=by
      have hh:=norm_add_le (z-1) (1:ℂ)
      rw [sub_add_cancel,norm_one] at hh
      linarith
    have hh:=norm_pow_sub_pow_le_two hz2 (by norm_num:‖(1:ℂ)‖≤2) m
    rw [one_pow] at hh
    apply mem_ball_iff_norm.2
    refine hh.trans_lt ?_
    calc
      _<K*δ:=mul_lt_mul_of_pos_left hzN hK
      _≤K*(η/(2*K)):=mul_le_mul_of_nonneg_left hδη hK.le
      _=η/2:=by field_simp
      _<η:=by linarith
  have hUS:U⊆ball (0:ℂ) (1+ε):=by
    intro z hz
    have hh:=norm_add_le (z-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at hh
    exact mem_ball_zero_iff.2 (by linarith [mem_ball_iff_norm.1 hz])
  have hPcomp:AnalyticOnNhd ℂ (fun z:ℂ=>P (z^m)) U:=fun z hz=>
    (hP _ (hPow hz)).comp_of_eq (analyticAt_id.fun_pow m) rfl
  have hSeed:EqOn (fun z:ℂ=>P (z^m)) ΨChild (ball (1:ℂ) s∩ball 0 1):=fun z hz=>(hPEq hz).trans (hΨEq hz.2).symm
  let t:=min (min s δ) (1/2:ℝ)/2
  have ht:0<t:=by dsimp [t];positivity
  let z₀:ℂ:=((1-t:ℝ):ℂ)
  have htS:t<s:=by dsimp [t];linarith [min_le_left s δ,min_le_left (min s δ) (1/2:ℝ)]
  have htδ:t<δ:=by dsimp [t];linarith [min_le_right s δ,min_le_left (min s δ) (1/2:ℝ)]
  have ht1:t<1:=by dsimp [t];linarith [min_le_right (min s δ) (1/2:ℝ)]
  have hz₀dist:‖z₀-1‖=t:=by
    change ‖((1-t:ℝ):ℂ)-1‖=t
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,norm_real,Real.norm_eq_abs]
    rw [show (1-t)-1= -t by ring,abs_neg,abs_of_pos ht]
  have hz₀S:z₀∈ball (1:ℂ) s:=mem_ball_iff_norm.2 (hz₀dist.symm ▸ htS)
  have hz₀U:z₀∈U:=mem_ball_iff_norm.2 (hz₀dist.symm ▸ htδ)
  have hz₀1:z₀∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (by dsimp [z₀];rw [norm_real,Real.norm_of_nonneg (by linarith)];linarith)
  have hSame:EqOn (fun z:ℂ=>P (z^m)) ΨChild U:=
    hPcomp.eqOn_of_preconnected_of_eventuallyEq (hΨChild.mono hUS) (convex_ball _ _).isPreconnected hz₀U
      (((isOpen_ball.inter isOpen_ball).eventually_mem ⟨hz₀S,hz₀1⟩).mono hSeed)
  have hwB:w∈U:=mem_ball_iff_norm.2 hw
  have hwEq:ΨChild w=P μ:=by rw [←hSame hwB]; change P (w^m)=P μ;rw [hwP]
  let v:=I (P μ)
  have hZeq:=congrArg Complex.re hμZ
  rw [(hZB μ hμη).2.2.2,Complex.ofReal_re] at hZeq
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  change (m:ℝ)*(k:ℝ)^2*Real.log ‖v‖=(k:ℝ)^2*Real.log (1-x) at hZeq
  have hLog:(m:ℝ)*Real.log ‖v‖=Real.log (1-x):=by
    have hk2:(k:ℝ)^2≠0:=by positivity
    apply mul_right_cancel₀ hk2
    convert hZeq using 1 <;> ring
  have hv0:‖v‖≠0:=by
    intro hv
    rw [hv,Real.log_zero,mul_zero] at hLog
    exact (Real.log_neg (by linarith : 0<1-x) (by linarith : 1-x<1)).ne hLog.symm
  have hv:‖v‖<1:=by
    by_contra! h
    have hh:=Real.log_nonneg h
    linarith [mul_nonneg hmR.le hh,Real.log_neg (by linarith : 0<1-x) (by linarith : 1-x<1)]
  have hvPow:‖v‖^m=1-x:=by
    apply Real.log_injOn_pos
    · exact show (0:ℝ)<‖v‖^m from pow_pos (lt_of_le_of_ne (norm_nonneg _) hv0.symm) _
    · exact show (0:ℝ)<1-x from by linarith
    · rw [Real.log_pow,hLog]
  have hvD:v∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 hv
  have hPar:ΨChild w=APar.ψ v:=by
    rw [hwEq,←(hZB μ hμη).1,hEqΨ hvD]
  have hcpH:cPar∈hyperbolicLocus d:=by obtain ⟨z,hz,hm⟩:=hcPar;exact ⟨p,z,hz.periodic,hm⟩
  have hPeriod:=attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) (mem_connectedComponentIn hcpH) hcPar
  obtain ⟨z,hz,hmul⟩:=hPeriod (APar.ψ_maps hvD)
  have hMul:cycleMultiplier d (APar.ψ v) z p=v^m:=
    (attractingMultiplier_eq_of_exact_attracting hd hz hmul).symm.trans (APar.normalize v hvD)
  refine ⟨w,z,hw.le.trans hδ₀'.le,by rwa [hPar],?_⟩
  rw [hPar,hMul,norm_pow,hvPow]
  dsimp [x];ring

end GeneralMultibrot.UnboundedDelayRootSample
