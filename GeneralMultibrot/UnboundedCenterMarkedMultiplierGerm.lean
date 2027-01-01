/-
Actual parent multiplier germ is independent of the selected
physical phase of the marked parent cycle. This is essential for
matching the center contact to the correct parameter chart.
-/
module
public import GeneralMultibrot.UnboundedParentChildStrip
public import GeneralMultibrot.HyperbolicBoundaryJordan

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedParameterChart GeneralMultibrot.UnboundedParentChildStrip
open GeneralMultibrot.UnboundedSatelliteChildChart
namespace GeneralMultibrot.UnboundedCenterMarkedMultiplierGerm
set_option maxHeartbeats 1800000

theorem actual_parent_multiplier_marked_germ {d p:ℕ} (hd:2≤d)
    {c:ℂ} (hc:c∈attractingPeriodLocus d p) (A:HyperbolicMultiplierChart d p c)
    {F:ℂ→ℂ} (hF:ContinuousOn F (closedBall (0:ℂ) 1))
    (hEq:EqOn F A.ψ (ball 0 1)) {ζ:ℂ} (hζ:‖ζ‖=1) (hζM:ζ^(d-1)≠1)
    {Ψ:ℂ→ℂ} (hΨ:AnalyticAt ℂ Ψ ζ) (hΨEq:EqOn Ψ A.ψ (ball 0 1))
    {γ:ℂ→ℂ} (hγ:AnalyticAt ℂ γ (F ζ))
    (hγP:ExactPeriodicPoint d (F ζ) (γ (F ζ)) p)
    (hγM:cycleMultiplier d (F ζ) (γ (F ζ)) p=ζ^(d-1))
    (hγFix:∀ᶠ a in 𝓝 (F ζ),orbitPoint d a (γ a) p=γ a):
    ∀ᶠ w in 𝓝 ζ,cycleMultiplier d (Ψ w) (γ (Ψ w)) p=w^(d-1):=by
  obtain ⟨z,γ₀,Q,r,hr,hz,hγ₀0,hγ₀,hγ₀P,hLder,hQ0,hQder,hQ,hQμ,hQEq⟩:=
    nonparabolic_boundary_analytic_extension hd hc A hF hEq hζ hζM
  have hμ₀:cycleMultiplier d (F ζ) z p=ζ^(d-1):=by
    have h:=hQμ ζ (mem_ball_self hr)
    rwa [hQ0,hγ₀0] at h
  have hμN:‖ζ^(d-1)‖=1:=by rw [norm_pow,hζ,one_pow]
  obtain ⟨i,hi⟩:=nonrepelling_periodic_iterates_same_orbit hd hz.periodic hγP.periodic
    (by rw [hμ₀,hμN]) (by rw [hγM,hμN])
  let γ₁:=fun a=>orbitPoint d a (γ₀ a) i
  have hγ₁0:γ₁ (F ζ)=γ (F ζ):=by rw [show γ₁ (F ζ)=orbitPoint d (F ζ) (γ₀ (F ζ)) i from rfl,hγ₀0,hi]
  have hγ₁:ContinuousAt γ₁ (F ζ):=(continuous_orbitPoint_joint d i).continuousAt.comp (continuousAt_id.prodMk hγ₀.continuousAt)
  have hγ₁F:∀ᶠ a in 𝓝 (F ζ),orbitPoint d a (γ₁ a) p=γ₁ a:=by
    filter_upwards [hγ₀P] with a ha
    dsimp [γ₁]
    rw [←orbitPoint_add,add_comm p i,orbitPoint_add,ha.periodic.2]
  have hNear:∀ᶠ a in 𝓝 (F ζ),γ a=γ₁ a:=by
    have hγN:cycleMultiplier d (F ζ) (γ (F ζ)) p≠1:=hγM ▸ hζM
    have hT:Tendsto γ₁ (𝓝 (F ζ)) (𝓝 (γ (F ζ))):=hγ₁0 ▸ hγ₁.tendsto
    have hloc:∀ᶠ a in 𝓝 (F ζ),orbitPoint d a (γ a) p=γ a→ orbitPoint d a (γ₁ a) p=γ₁ a→γ a=γ₁ a :=
      (tendsto_id.prodMk_nhds (hγ.continuousAt.tendsto.prodMk_nhds hT)).eventually
      (simplePeriodic_unique_near hγN)
    filter_upwards [hloc,hγFix,hγ₁F] with a ha h1 h2
    exact ha h1 h2
  have hMul:∀ᶠ a in 𝓝 (F ζ),cycleMultiplier d a (γ a) p=cycleMultiplier d a (γ₀ a) p:=by
    filter_upwards [hNear,hγ₀P] with a ha hpa
    rw [ha]
    exact cycleMultiplier_periodic_shift hpa.periodic i
  have hΨQ:Ψ=ᶠ[𝓝 ζ] Q:=boundary_cap_germs_eq hζ hΨ (hQ ζ (mem_ball_self hr)) hr
    (fun w hw=>(hΨEq hw.2).trans (hQEq hw).symm)
  have hΨ0:Ψ ζ=F ζ:=hΨQ.self_of_nhds.trans hQ0
  have hΨT:Tendsto Ψ (𝓝 ζ) (𝓝 (F ζ)):=hΨ0 ▸ hΨ.continuousAt.tendsto
  filter_upwards [hΨT.eventually hMul,hΨQ,isOpen_ball.eventually_mem (mem_ball_self hr)] with w hM hQe hw
  rw [hM,hQe,hQμ w hw]


/-- Exact local scaled parent multiplier logarithm on the true
child root chart, with the actual parent mark germ. -/
theorem actual_child_chart_parent_log_germ {d p k:ℕ} (hd:2≤d) (hk:0<k)
    {ζ:ℂ} (hζ:‖ζ‖=1)
    {Ψ P I Z γ:ℂ→ℂ} {η:ℝ} (hη:0<η)
    (hP:AnalyticOnNhd ℂ P (ball (1:ℂ) η)) (hP1:P 1=Ψ ζ)
    (hI0:I (Ψ ζ)=ζ) (hIc:ContinuousAt I (Ψ ζ))
    (hGerm:∀ᶠ w in 𝓝 ζ,cycleMultiplier d (Ψ w) (γ (Ψ w)) p=w^(d-1))
    (hZ:∀ μ∈ball (1:ℂ) η,
      Ψ (I (P μ))=P μ ∧
      Z μ=((d-1:ℕ):ℂ)*(k:ℂ)^2*Complex.log (I (P μ)/ζ)):
    ∀ᶠ μ in 𝓝 (1:ℂ),
      cycleMultiplier d (P μ) (γ (P μ)) p=ζ^(d-1)*exp (Z μ/(k:ℂ)^2):=by
  have hm:((d-1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.2 (by omega)
  have hkC:(k:ℂ)≠0:=Nat.cast_ne_zero.2 hk.ne'
  have hζ0:ζ≠0:=norm_ne_zero_iff.1 (by rw [hζ];norm_num)
  have hPT:Tendsto P (𝓝 (1:ℂ)) (𝓝 (Ψ ζ)):=hP1 ▸ (hP 1 (mem_ball_self hη)).continuousAt.tendsto
  have hIT:Tendsto (fun μ=>I (P μ)) (𝓝 (1:ℂ)) (𝓝 ζ):=hI0 ▸ hIc.tendsto.comp hPT
  have hIne:∀ᶠ μ in 𝓝 (1:ℂ),I (P μ)≠0:=hIT.eventually (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hζ0)
  filter_upwards [hIT.eventually hGerm,hIne,isOpen_ball.eventually_mem (mem_ball_self hη)] with μ hmG hmI hμ
  obtain ⟨hIP,hZμ⟩:=hZ μ hμ
  rw [hIP] at hmG
  rw [hmG]
  have he: Z μ/(((d-1:ℕ):ℂ)*(k:ℂ)^2)=Complex.log (I (P μ)/ζ):=by
    rw [hZμ]
    exact mul_div_cancel_left₀ _ (mul_ne_zero hm (pow_ne_zero _ hkC))
  have hExp:exp (Z μ/(((d-1:ℕ):ℂ)*(k:ℂ)^2))=I (P μ)/ζ:=by rw [he,exp_log (div_ne_zero hmI hζ0)]
  have hI: I (P μ)=ζ*exp (Z μ/(((d-1:ℕ):ℂ)*(k:ℂ)^2)):=by
    rw [hExp];field_simp
  rw [hI,mul_pow,←exp_nat_mul]
  congr 2
  field_simp [hm,hkC]


end GeneralMultibrot.UnboundedCenterMarkedMultiplierGerm
