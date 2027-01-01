/- All-phase center spacing (source Lemma 6.1(a)_all). The true cusp
frame provides the analytic derivative ratio; no Euclidean separation
hypothesis on arbitrary phases is inserted. -/
module
public import GeneralMultibrot.UnboundedActualCenterFrame
public import GeneralMultibrot.UnboundedCenterHeights
public import GeneralMultibrot.UnboundedPunctureCharts
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualCenterFrame
open GeneralMultibrot.UnboundedCenterGeometry GeneralMultibrot.UnboundedCenterGeometry.Data
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedActualCuspPeriod
open GeneralMultibrot.UnboundedPhysicalCuspGerm
open GeneralMultibrot.UnboundedActualCuspCorrection (K)
open Function.Periodic (qParam)
namespace GeneralMultibrot.UnboundedFrameAllPhaseSpacing
set_option maxHeartbeats 1600000
variable [Deg:CuspDegree]

lemma Frame.actual_internal_cusp_relation {C:ℝ} (F:Frame C) (i:ℤ):
    ∀ t∈ball (0:ℂ) 1,F.F i t=F.pe i (F.ξ i*(t*exp (K*F.τ i t))):=by
  intro t ht
  by_cases h:t=0
  · subst t
    simp [F.F_zero,(F.pe_chart i).zero]
  · let z:=Function.Periodic.invQParam (1:ℝ) t
    have hz:z∈U:=by
      change 0<(Function.Periodic.invQParam (1:ℝ) t).im
      rw [Function.Periodic.im_invQParam]
      have hL:=Real.log_neg (norm_pos_iff.2 h) (mem_ball_zero_iff.1 ht)
      exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by norm_num) (by positivity) : -(1:ℝ)/(2*π)<0) hL
    have hq:qParam 1 z=t:=Function.Periodic.qParam_right_inv one_ne_zero h
    have hφ:=φ_mem (F.τ_im i) hz
    have he:=F.whole_arm i z hz
    rw [F.cusp_identity i _ hφ,φ,mul_add,exp_add] at he
    have hExp:qParam 1 z=exp (K*z):=by unfold qParam K;norm_num
    rw [←hExp,hq] at he
    exact he.symm

lemma Frame.actual_internal_cusp_derivative {C:ℝ} (F:Frame C) (i:ℤ):
    deriv (F.F i) 0=deriv (F.pe i) 0*(F.ξ i*exp (K*F.τ i 0)):=by
  let g:ℂ→ℂ:=fun t=>F.ξ i*(t*exp (K*F.τ i t))
  have h0:g 0=0:=by simp [g]
  have hτ:HasDerivAt (F.τ i) (deriv (F.τ i) 0) (0:ℂ):=
    ((F.τ_diff i).differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have he:HasDerivAt (fun t=>exp (K*F.τ i t))
      (exp (K*F.τ i 0)*(K*deriv (F.τ i) 0)) (0:ℂ):=(hτ.const_mul K).cexp
  have hg:HasDerivAt g (F.ξ i*exp (K*F.τ i 0)) 0:=by
    simpa [g] using (((hasDerivAt_id (0:ℂ)).fun_mul he).const_mul (F.ξ i))
  have hpe:HasDerivAt (F.pe i) (deriv (F.pe i) 0) (g 0):=by
    rw [h0]
    exact (((F.pe_chart i).diff).differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have hEq:(F.pe i ∘ g)=ᶠ[𝓝 (0:ℂ)] F.F i:=
    (isOpen_ball.eventually_mem (mem_ball_self one_pos)).mono
      (fun t ht=>(Frame.actual_internal_cusp_relation F i t ht).symm)
  exact ((hpe.comp 0 hg).congr_of_eventuallyEq hEq.symm).deriv

/-- Uniform actual normalized cusp correction at each phase. The
already checked geometric cusp heights supply its numerical bound. -/
theorem uniform_frame_tau_zero {C:ℝ} (hC:1≤C):
    ∃ Q:ℝ,0<Q∧∀ F:Frame C,∀ i:ℤ,‖F.τ i 0‖≤Q:=by
  obtain ⟨C',hCC',hData⟩:=data_of_frame hC
  obtain ⟨C₈,hC₈,hH⟩:=lemma_6_8 (hC.trans hCC')
  let B:=256*(Deg.d:ℝ)*(1+C₈)
  refine ⟨4*(B+2)+1,by dsimp [B];positivity,?_⟩
  intro F i
  obtain ⟨D,A,hk,_,_,_,_,hη,hy,hτ,_,_⟩:=hData F
  have hY:D.y i≤C₈:=((hH D A).2.2 i).2.trans (by
    apply div_le_self (by linarith)
    exact_mod_cast (show 1≤D.k from (by norm_num:1≤2).trans D.two_le))
  have hZ:=A.Z_bound i hY
  have hτhalf:‖A.τ i (1/2)‖≤B+1:=by
    have he:A.τ i (1/2)=A.Z i-Complex.I*(Real.log 2/(2*π):ℝ):=by rw [CuspData.Z];ring
    rw [he]
    have hh:=norm_sub_le (A.Z i) (Complex.I*(Real.log 2/(2*π):ℝ))
    rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_of_nonneg (by linarith [CuspData.s₀_bounds.1])] at hh
    dsimp [B]
    linarith [CuspData.s₀_bounds.2]
  have ht:=CuspData.harnack_im (A.τ_diff i) (A.τ_im i) one_pos
    (u:=0) (v:=1/2) (by simp) (by norm_num)
  have hφ:‖UnboundedCenterPick.φ (1/2:ℂ) 0‖=1/2:=by
    norm_num [UnboundedCenterPick.φ,Complex.norm_real]
  rw [hφ] at ht
  norm_num at ht
  rw [←hτ]
  linarith

/-- Actual all-phase nearest postcritical mark estimate and fixed
physical half-internal-radius disk containment. -/
theorem actual_frame_all_phase_spacing {C:ℝ} (hC:1≤C):
    ∃ A:ℝ,1≤A∧∀ F:Frame C,∀ i:ℤ,
      spacing (F.S:Set ℂ) (F.w i)≤A*‖deriv (F.F i) 0‖∧
      ball (F.w i) (spacing (F.S:Set ℂ) (F.w i)/(8*A))⊆F.F i '' ball 0 (1/2):=by
  obtain ⟨Q,hQ,hτ⟩:=uniform_frame_tau_zero hC
  let A:=Real.exp (2*π*Q)
  have hA:1≤A:=Real.one_le_exp (by positivity)
  refine ⟨A,hA,?_⟩
  intro F i
  have hCusp:spacing (F.S:Set ℂ) (F.w i)≤‖deriv (F.pe i) 0‖:=by
    have h:= (lemma_2_1_a UnboundedPuncturedArea.actual_Uniformization
      F.S.finite_toSet F.n_ntriv (F.w_mem i)).1
    rw [(F.pe_chart i).rad_eq (F.w_mem i)] at h
    exact h
  have hD:=congrArg norm (Frame.actual_internal_cusp_derivative F i)
  rw [norm_mul,norm_mul,F.ξ_norm,one_mul,Complex.norm_exp] at hD
  have hExp:(K*F.τ i 0).re= -(2*Real.pi*(F.τ i 0).im):=by
    unfold K
    simp [Complex.mul_re,Complex.mul_im]
  rw [hExp] at hD
  have hIm:(F.τ i 0).im≤Q:=(le_abs_self _).trans ((abs_im_le_norm _).trans (hτ F i))
  have hMul:1≤A*Real.exp (-(2*π*(F.τ i 0).im)):=by
    dsimp [A]
    rw [←Real.exp_add]
    apply Real.one_le_exp
    nlinarith [mul_le_mul_of_nonneg_left hIm (show 0≤2*Real.pi by positivity)]
  have hS:spacing (F.S:Set ℂ) (F.w i)≤A*‖deriv (F.F i) 0‖:=hCusp.trans (by
    rw [hD]
    nlinarith [mul_le_mul_of_nonneg_right hMul (norm_nonneg (deriv (F.pe i) 0))])
  refine ⟨hS,?_⟩
  have hQ:=KoebeQuarter.quarter' (by norm_num:0<(1/2:ℝ)) ((F.F_diff i).mono (ball_subset_ball (by norm_num)))
    ((F.F_inj i).mono (ball_subset_ball (by norm_num)))
  rw [F.F_zero] at hQ
  apply (ball_subset_ball _).trans hQ
  rw [div_le_iff₀ (by positivity)]
  convert hS using 1 <;> ring

end GeneralMultibrot.UnboundedFrameAllPhaseSpacing
