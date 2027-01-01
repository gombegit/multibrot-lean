/- True degree-d normalized conformal radial path over the multiplier
radius parameter. Every branch is physical and converges to its named
boundary point; the ramification at the center is explicit. -/
module
public import GeneralMultibrot.UnboundedActualSlowPortraitRays
public import GeneralMultibrot.HyperbolicBoundaryAttachment
public import GeneralMultibrot.HyperbolicBoundaryJordan
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualSiblingRadialPath
open CriticalValueBlaschkeMotion ActualDynamicalRayOrder ActualCoLandingPeriod
set_option maxHeartbeats 2200000

theorem actual_positive_radial_path {k p q:ℕ}(hk:0<k)(hp:2≤p)(hq:2≤q)
    {c:ℂ}(hc:IsCenter (k+1) c p)(A:HyperbolicMultiplierChart (k+1) p c)
    {F:ℂ→ℂ}(hF:ContinuousOn F (closedBall 0 1))(hEq:EqOn F A.ψ (ball 0 1))
    {η:ℂ}(hη:‖η‖=1)(hηP:η^k=phaseAngle (1/(q:ℝ))):
    let H:=connectedComponentIn (hyperbolicLocus (k+1)) c
    ∃ M:Family (k+1) p H,∃ C:Ico (0:ℝ) 1→H,Continuous C ∧
      (C ⟨0,by norm_num⟩:ℂ)=c ∧
      (∀s:Ico (0:ℝ) 1,cycleMultiplier (k+1) (C s:ℂ) (M.a (C s)) p=(s:ℝ)*phaseAngle (1/(q:ℝ)))∧
      (∀δ>0,∃τ>0,∀s:Ico (0:ℝ) 1,1-τ<(s:ℝ)→dist (C s:ℂ) (F η)<δ):=by
  have hd:2≤k+1:=by omega
  let H:=connectedComponentIn (hyperbolicLocus (k+1)) c
  have hcP: c∈attractingPeriodLocus (k+1) p:=⟨0,hc,by rw [hc.multiplier_zero hd,norm_zero];norm_num⟩
  have hcH:c∈H:=mem_connectedComponentIn (hc.hasAttractingCycle hd)
  have hH:H⊆attractingPeriodLocus (k+1) p:=attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) hcH hcP
  obtain ⟨M⟩:=CriticalValueBlaschkeMotion.exists_family hd hH
  let r:ℝ→ℝ:=fun s=>s^(1/(k:ℝ))
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have hrP:0<1/(k:ℝ):=one_div_pos.2 hkR
  have hrC:Continuous r:=Real.continuous_rpow_const hrP.le
  let T:ℝ→ℂ:=fun s=>(r s:ℂ)*η
  have hTC:Continuous T:=(Complex.continuous_ofReal.comp hrC).mul continuous_const
  have hr0:r 0=0:=Real.zero_rpow hrP.ne'
  have hr1:r 1=1:=Real.one_rpow _
  have hT(s:ℝ)(hs:s∈Icc 0 1):T s∈closedBall (0:ℂ) 1:=by
    rw [mem_closedBall_zero_iff,norm_mul,hη,mul_one,norm_real,Real.norm_of_nonneg (Real.rpow_nonneg hs.1 _)]
    exact Real.rpow_le_one hs.1 hs.2 hrP.le
  have hTi(s:Ico (0:ℝ) 1):T s∈ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff,norm_mul,hη,mul_one,norm_real,Real.norm_of_nonneg (Real.rpow_nonneg s.2.1 _)]
    exact Real.rpow_lt_one s.2.1 s.2.2 hrP
  have hTP(s:Ico (0:ℝ) 1):T s ^ k=(s:ℝ)*phaseAngle (1/(q:ℝ)):=by
    have hrS:(r s)^k=(s:ℝ):=by
      dsimp [r]
      rw [←Real.rpow_natCast,←Real.rpow_mul s.2.1,div_mul_cancel₀ (1:ℝ) hkR.ne',Real.rpow_one]
    unfold T
    rw [mul_pow,hηP,←ofReal_pow,hrS]
  let C:Ico (0:ℝ) 1→H:=fun s=>⟨A.ψ (T s),A.ψ_maps (hTi s)⟩
  have hC:Continuous C:=Continuous.subtype_mk
    (continuousOn_univ.1 (A.ψ_analytic.continuousOn.comp (hTC.comp continuous_subtype_val).continuousOn (fun s _=>hTi s))) _
  have hCenter:A.center=c:=(A.center_unique hd hcH (by
    rw [attractingMultiplier_eq_of_exact_attracting hd hc (by rw [hc.multiplier_zero hd,norm_zero];norm_num),hc.multiplier_zero hd])).symm
  have hC0:(C ⟨0,by norm_num⟩:ℂ)=c:=by
    change A.ψ (T 0)=c
    rw [show T 0=(0:ℂ) by simp [T,hr0],A.ψ_zero,hCenter]
  have hCmult(s:Ico (0:ℝ) 1):cycleMultiplier (k+1) (C s:ℂ) (M.a (C s)) p=(s:ℝ)*phaseAngle (1/(q:ℝ)):=by
    rw [←attractingMultiplier_eq_of_exact_attracting hd (M.a_spec (C s)).2.1 (M.a_spec (C s)).2.2]
    change attractingMultiplier (k+1) p (A.ψ (T s))=_
    rw [A.normalize _ (hTi s),show k+1-1=k by omega,hTP]
  have hCF:ContinuousOn (fun s:ℝ=>F (T s)) (Icc 0 1):=hF.comp hTC.continuousOn hT
  have hT1:T 1=η:=by simp [T,hr1]
  refine ⟨M,C,hC,hC0,hCmult,?_⟩
  intro δ hδ
  obtain ⟨τ,hτ,hNear⟩:=Metric.continuousWithinAt_iff.1 (hCF 1 (by norm_num)) δ hδ
  refine ⟨τ,hτ,fun s hs=>?_⟩
  have hS: (s:ℝ)∈Icc 0 1:=⟨s.2.1,s.2.2.le⟩
  have hDist:dist (s:ℝ) 1<τ:=by rw [Real.dist_eq,abs_of_nonpos (by linarith [s.2.2])];linarith
  have he:=hNear hS hDist
  change dist (F (T s)) (F (T 1))<δ at he
  rw [hEq (hTi s),hT1] at he
  exact he

end GeneralMultibrot.UnboundedActualSiblingRadialPath
