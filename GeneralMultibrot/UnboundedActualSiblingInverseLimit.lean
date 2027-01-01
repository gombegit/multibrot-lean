/- Iterating genuine inverse branches of the polynomial on the
characteristic slit detects their fixed boundary accesses. In
particular endpoint marking does not assume a local connected
prime-end geometry at the parent parameter. -/
module
public import GeneralMultibrot.UnboundedActualSiblingExternalCode
public import GeneralMultibrot.RayNormalFamily
public import GeneralMultibrot.RationalRayLanding
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualSiblingInverseLimit
open UnboundedActualSiblingSlitBranches UnboundedActualSiblingExternalCode
open CenterPhaseDynamics CenterPhaseJordan CenterContactDynamics
open ActualDynamicalRayOrder ActualDynamicalRaySectors ActualDynamicalSectorSeparation
open ActualRayStripPullback ActualDynamicalBoettcher DynamicalRays
open RationalRayLanding RayNormalFamily LittleCycleDynamics
set_option maxHeartbeats 2500000

/-- Genuine inverse iterates of a polynomial are locally bounded:
any compact target bounds all its inverse iterates by the actual
escape radius. A locally uniform holo limit therefore exists along
any free ultrafilter, including at a fixed boundary-access ray. -/
theorem actual_inverse_iterates_normal {d n:ℕ} {c:ℂ} (hd:2≤d)
    {Ω:Set ℂ} (hΩ:IsOpen Ω) {g:ℂ→ℂ} (hGd:DifferentiableOn ℂ g Ω)
    (hGm:MapsTo g Ω Ω) (hEq:∀ z∈Ω,(criticalIter d c)^[n] (g z)=z)
    (U:Ultrafilter ℕ) :
    ∃ h:ℂ→ℂ,DifferentiableOn ℂ h Ω ∧
      TendstoLocallyUniformlyOn (fun m:ℕ=>g^[m]) h U Ω := by
  have hMaps (m:ℕ):MapsTo (g^[m]) Ω Ω := hGm.iterate m
  have hDiff (m:ℕ):DifferentiableOn ℂ (g^[m]) Ω := by
    induction m with
    | zero=>exact differentiableOn_id
    | succ m ih=>rw [iterate_succ'];exact hGd.comp ih (hMaps m)
  have hRet : ∀ m:ℕ,∀ z∈Ω,(criticalIter d c)^[n*m] ((g^[m]) z)=z := by
    intro m;induction m with
    | zero=>intro z hz;simp
    | succ m ih=>
      intro z hz
      rw [Nat.mul_succ,iterate_add_apply,iterate_succ_apply',hEq _ (hMaps m hz),ih z hz]
  apply montel hΩ
  intro x hx
  obtain ⟨r,hr,hrΩ⟩:=Metric.isOpen_iff.mp hΩ x hx
  let R:=max (2+‖c‖) (‖x‖+r)
  refine ⟨r,hr,R,Eventually.of_forall fun m=>⟨(hDiff m).mono hrΩ,?_⟩⟩
  intro w hw
  apply backward_bound hd (c:=c) (N:=n*m) (le_max_left _ _)
  rw [hRet _ _ (hrΩ hw)]
  apply le_trans _ (le_max_right _ _)
  rw [mem_ball,dist_eq_norm] at hw
  calc ‖w‖=‖w-x+x‖:=by ring_nf
       _≤‖w-x‖+‖x‖:=norm_add_le _ _
       _≤‖x‖+r:=by linarith

/-- Actual repeated inverse branch on its genuine normalized center
radial chart. The limiting internal angle is the fixed angle of
the selected integer digit, including both endpoint directions. -/
theorem actual_internal_inverse_iterates {d n:ℕ} {c:ℂ} (hd:2≤d) (hn:2≤n)
    (G:MarkedPhaseFamily d n c) {g:ℂ→ℂ}
    (j:ℕ) (hj:j<d)
    (hIn:∀ r∈Ioc (0:ℝ) 1,∀ t∈Ioo (0:ℝ) 1,
      g (G.H 1 (((r^d:ℝ):ℂ)*phaseAngle t))=
        G.H 1 ((r:ℂ)*phaseAngle (((j:ℝ)+t)/d))) :
    ∀ s>0,∀ t∈Ioo (0:ℝ) 1,
      Tendsto (fun m:ℕ=>(g^[m]) (G.H 1 ((Real.exp (-s):ℂ)*phaseAngle t))) atTop
        (𝓝 (G.H 1 (phaseAngle ((j:ℝ)/((d:ℝ)-1))))) := by
  intro s hs t ht
  have hdR:(1:ℝ)<d:=by exact_mod_cast (show 1<d by omega)
  have hd0:(0:ℝ)<d:=zero_lt_one.trans hdR
  let u:ℝ:=(j:ℝ)/((d:ℝ)-1)
  have hu0:0≤u:=div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hjR:(j:ℝ)+1≤d:=by exact_mod_cast hj
  have hu1:u≤1:=(div_le_one (by linarith)).2 (by linarith)
  let a:=fun m:ℕ=>u+(t-u)/(d:ℝ)^m
  let r:=fun m:ℕ=>Real.exp (-s/(d:ℝ)^m)
  have hr (m:ℕ):r m∈Ioc (0:ℝ) 1 := ⟨Real.exp_pos _,Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hs.le) (pow_nonneg hd0.le _))⟩
  have hA (m:ℕ):a m∈Ioo 0 1:=by
    have hp:0<(d:ℝ)^m:=pow_pos hd0 _
    have h1:1≤(d:ℝ)^m:=one_le_pow₀ hdR.le
    have he : a m=(u*((d:ℝ)^m-1)+t)/(d:ℝ)^m:=by dsimp [a];field_simp;ring
    rw [he]
    refine ⟨div_pos (add_pos_of_nonneg_of_pos (mul_nonneg hu0 (sub_nonneg.2 h1)) ht.1) hp,(div_lt_one hp).2 ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hu1 (sub_nonneg.2 h1),ht.2]
  have hrStep (m:ℕ):(r (m+1))^d=r m := by
    dsimp [r]
    rw [←Real.exp_nat_mul,pow_succ]
    congr 1
    field_simp
  have haStep (m:ℕ):a (m+1)=((j:ℝ)+a m)/d := by
    dsimp [a,u]
    rw [pow_succ]
    field_simp [ne_of_gt (by linarith : 0<(d:ℝ)-1)]
    ring
  have hSeq (m:ℕ):(g^[m]) (G.H 1 ((Real.exp (-s):ℂ)*phaseAngle t))=
      G.H 1 ((r m:ℂ)*phaseAngle (a m)) := by
    induction m with
    | zero=>simp [r,a]
    | succ m ih=>
      rw [iterate_succ_apply',ih,←hrStep m,hIn _ (hr (m+1)) _ (hA m),←haStep m]
  have hPow : Tendsto (fun m:ℕ=>(d:ℝ)^m) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hdR
  have hrL : Tendsto r atTop (𝓝 1) := by
    have hh := (Real.continuous_exp.continuousAt.tendsto (x:=0)).comp ((show Tendsto (fun _:ℕ=> -s) atTop (𝓝 (-s)) from tendsto_const_nhds).div_atTop hPow)
    rw [Real.exp_zero] at hh
    exact hh.congr (fun m=>rfl)
  have haL : Tendsto a atTop (𝓝 u) := by
    have hh := (show Tendsto (fun _:ℕ=>u) atTop (𝓝 u) from tendsto_const_nhds).add ((show Tendsto (fun _:ℕ=>t-u) atTop (𝓝 (t-u)) from tendsto_const_nhds).div_atTop hPow)
    simpa [a] using hh
  have hU : Tendsto (fun m:ℕ=>(r m:ℂ)*phaseAngle (a m)) atTop (𝓝 (phaseAngle u)) := by
    have he := (Complex.continuous_ofReal.continuousAt.tendsto.comp hrL).mul ((show Continuous phaseAngle by unfold phaseAngle;fun_prop).continuousAt.tendsto.comp haL)
    simpa using he
  obtain ⟨C,hC⟩:=G.chart 1 (by omega)
  have hCont:ContinuousOn (G.H 1) (closedBall 0 1):=hC.symm ▸ C.cont
  have hm : ∀ m,(r m:ℂ)*phaseAngle (a m)∈closedBall 0 1 := by
    intro m
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hr m).1.le,norm_phaseAngle,mul_one]
    exact (hr m).2
  have hLim := (hCont _ (mem_closedBall_zero_iff.2 (by rw [norm_phaseAngle]))).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hU,Eventually.of_forall hm⟩)
  exact hLim.congr (fun m=>(hSeq m).symm)

end GeneralMultibrot.UnboundedActualSiblingInverseLimit
