/- A single fixed source embedding and fixed physical outside radius
produce the actual fixed-monical-root sewn sequence. In particular the
sewing choice has the exact H_j→H₀ joint property required by the
boundary coefficient compactness theorem. -/
module
public import GeneralMultibrot.ActualAKLSLocalQCGlobal
public import GeneralMultibrot.ActualUniformGRPrincipalJointPower
public import GeneralMultibrot.ActualPrimitiveFixedRootData
public import GeneralMultibrot.ActualGRUniformSewnStraightening
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualUniformGRDiskTubingJoint GeneralMultibrot.ActualUniformGRPrincipalJointPower
open GeneralMultibrot.ActualPrimitiveHyperbolicStraighteningContinuity
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualAKLSLocalQCGlobal
open GeneralMultibrot.ActualGRUniformSewnStraightening GeneralMultibrot.ActualGRExteriorGreenCollar
open GeneralMultibrot.QCPowerInvariantHolomorphy
namespace GeneralMultibrot.ActualPrimitiveFixedRootSewnSequence
set_option maxHeartbeats 4600000

structure SewnFor (d:ℕ)(m:ℂ→ℂ)(s ρ k:ℝ)(ω «λ» α:ℂ) where
  H:ℂ≃ₜℂ
  bH:BeltramiCoeff
  Hqc:IsQCAnalytic H bH
  Hnorm:bH.normInf≤k
  anchor:H.symm 0=m 0
  inside:∀z∈closedBall (0:ℂ) 1,qcPower d H (m z)=ω*((s:ℂ)*z)^d
  outside:∀z:ℂ,ρ≤‖z‖→qcPower d H z=«λ»*z^d
  exit:∀z∉m ''ball 0 1,s^d≤‖qcPower d H z‖
  hol:∀z∈m ''ball 0 1,DifferentiableAt ℂ (qcPower d H) z
  D:Data d H (m ''ball 0 1) ρ k «λ» α
  collar:{w:ℂ|greenPotential d D.c w<4}⊆D.S ''(m ''ball 0 1)

/-- No arbitrary sewing choices across index: Ω(m) is the single
deterministic fixed-cutoff family, and the same exterior power λ and
same chosen root α define every genuine MRMT straightening datum. -/
theorem actual_fixed_root_sewn_sequence {d:ℕ}(hd:2≤d)
    {m₀:ℂ→ℂ}{s r ρ:ℝ}(hs:s∈Ioo (0:ℝ) 1)(hr:1<r)(hρ:0<ρ)(hρs:ρ<s^d)
    (hm₀:DifferentiableOn ℂ m₀ (ball (0:ℂ) r))(hi₀:InjOn m₀ (ball (0:ℂ) r))
    (hmap₀:MapsTo m₀ (ball (0:ℂ) r) (ball 0 ρ))
    {ω:ℂ}(hω:‖ω‖=1):
    ∃ r₁∈Ioo (1:ℝ) r,∃ε>0,∃(k:ℝ)(«λ» α:ℂ),0≤k∧k<1∧α≠0∧α^(d-1)=«λ»∧
      ∀m:ℕ→ℂ→ℂ,
      (∀j,DifferentiableOn ℂ (m j) (ball 0 r))→
      (∀j,InjOn (m j) (ball 0 r))→
      (∀j,MapsTo (m j) (ball 0 r) (ball 0 ρ))→
      (∀j w,w∈closedBall (0:ℂ) r₁→‖m j w-m₀ w‖≤ε∧‖deriv (m j) w-deriv m₀ w‖≤ε)→
      TendstoUniformlyOn m m₀ atTop (closedBall (0:ℂ) r₁)→
      ∃(Q:∀j,SewnFor d (m j) s ρ k ω «λ» α)(Q₀:SewnFor d m₀ s ρ k ω «λ» α),
        (∀z,Joint (fun j=>qcPower d (Q j).H) (qcPower d Q₀.H) z)∧
        Tendsto (fun j=>(Q j).H.symm 0) atTop (𝓝 (Q₀.H.symm 0)):=by
  obtain ⟨t,ht,hLarge,hHeight⟩:=actual_choose_tube_radius hd hs hρ hρs (η:=4) (by norm_num)
  obtain ⟨r₁,hr₁,ε,hε,Δ,hΔ,Ω,hTub,hBound,hBase⟩:=
    actual_local_uniform_analytic_disk_tubing_joint hr ht.1 ht.2 hm₀ hi₀ hmap₀
  let k:ℝ:=(Δ-1)/(Δ+1)
  have hk:0≤k:=div_nonneg (sub_nonneg.2 hΔ) (by linarith)
  have hk1:k<1:=(div_lt_one (by linarith:0<Δ+1)).2 (by linarith)
  let «λ»:ℂ:=ω*((s/t:ℝ):ℂ)^d
  have hLambdaArgN:‖«λ»‖=(s/t)^d:=by rw[show «λ»=ω*((s/t:ℝ):ℂ)^d from rfl,norm_mul,hω,one_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (div_nonneg hs.1.le ht.1.le)]
  have hLambdaArg:«λ»≠0:=norm_ne_zero_iff.1 (by rw[hLambdaArgN];exact (pow_pos (div_pos hs.1 ht.1) _).ne')
  let α:=«λ»^((↑(d-1):ℂ)⁻¹)
  have hαP:α^(d-1)=«λ»:=Complex.cpow_nat_inv_pow _ (by omega:d-1≠0)
  have hα:α≠0:=fun he=>hLambdaArg (by rw[←hαP,he,zero_pow (by omega:d-1≠0)])
  let ξ:ℂ:=ω^((d:ℂ)⁻¹)*((s/t:ℝ):ℂ)
  have hξ:ξ≠0:=by
    have hω0:ω≠0:=norm_ne_zero_iff.1 (by rw[hω];norm_num)
    exact mul_ne_zero (fun h=>hω0 (by rw[←Complex.cpow_nat_inv_pow ω (by omega:d≠0),h,zero_pow (by omega:d≠0)])) (by exact_mod_cast (div_pos hs.1 ht.1).ne')
  have hOne(m:ℂ→ℂ)(hm:DifferentiableOn ℂ m (ball 0 r))(hi:InjOn m (ball 0 r))
      (hmap:MapsTo m (ball 0 r) (ball 0 ρ))
      (hNear:∀w∈closedBall (0:ℂ) r₁,‖m w-m₀ w‖≤ε∧‖deriv m w-deriv m₀ w‖≤ε):
      ∃Q:SewnFor d m s ρ k ω «λ» α,∀z:ℂ,Q.H (Ω m z)=ξ*z:=by
    obtain ⟨bΩ,hΩ,hΩK,hΩL,hΩO⟩:=hTub m hm hNear
    obtain ⟨H,bH,hH,hHK,hH0,hIn,hOut,hExit,hHol,hLiteral⟩:=
      actual_polynomialLike_global_extension_literal_tubing hd hr ht.1 ht.2 hs.1 hρs hω hm hi hmap hΩ hΩL hΩO
    have hBoundH:bH.normInf≤k:=GeneralMultibrot.ActualAKLSLocalQCGlobal.normInf_bound_of_K_le hΔ (hHK.trans hΩK)
    have hAin:m ''ball (0:ℂ) 1⊆ball 0 ρ:=image_subset_iff.2 (fun z hz=>hmap (ball_subset_ball hr.le hz))
    have hA:IsOpen (m ''ball (0:ℂ) 1):=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
      (hm.mono (ball_subset_ball hr.le)) (hi.mono (ball_subset_ball hr.le))
    obtain ⟨D⟩:=actual_data_exists hd hH hA.measurableSet hLambdaArg hAin
      (fun z hz=>hρs.trans_le (hExit z hz)) hHol hOut hk hk1 hBoundH hαP hα
    have hEN:Tendsto (fun z=>D.E z-z) (cobounded ℂ) (𝓝 0):=by
      rw[Metric.cobounded_eq_cocompact]
      exact D.princ.tendsto_sub_id_cocompact
    have hSlope:=actual_straightened_slope hEN D.form
    have hCollar:=actual_sewn_source_green_collar hd hρ hρs (by rwa[hLambdaArgN]) (by norm_num:0<(4:ℝ))
      (by rwa[hLambdaArgN]) hOut hExit D.conjugate D.S.surjective hSlope hα
    exact ⟨⟨H,bH,hH,hBoundH,hH0,hIn,hOut,hExit,hHol,D,hCollar⟩,hLiteral⟩
  refine ⟨r₁,hr₁,ε,hε,k,«λ»,α,hk,hk1,hα,hαP,?_⟩
  intro m hm hi hmap hNear hConv
  obtain ⟨Q₀,hQ₀⟩:=hOne m₀ hm₀ hi₀ hmap₀ (fun z hz=>by simp[hε.le])
  choose Q hQ using fun j=>hOne (m j) (hm j) (hi j) (hmap j) (hNear j)
  obtain ⟨hΩLim,_⟩:=actual_tubing_joint_of_sup hBase hBound hConv
  have hHJoint:=actual_literal_power_chart_joint hξ hΩLim hQ hQ₀
  have hPowJoint:∀z,Joint (fun j=>qcPower d (Q j).H) (qcPower d Q₀.H) z:=by
    intro z
    exact (hHJoint z).pow d
  have hAnchor:Tendsto (fun j=>(Q j).H.symm 0) atTop (𝓝 (Q₀.H.symm 0)):=by
    rw[Q₀.anchor]
    exact (hConv.tendsto_at (mem_closedBall_self (by linarith[hr₁.1]:0≤r₁))).congr (fun j=>(Q j).anchor.symm)
  exact ⟨Q,Q₀,hPowJoint,hAnchor⟩

end GeneralMultibrot.ActualPrimitiveFixedRootSewnSequence
