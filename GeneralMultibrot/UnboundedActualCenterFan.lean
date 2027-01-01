/- Actual degree-d logarithmic ray fan, with genuine dynamic rays
and bounded internal arm paths, not a formal quadratic model. -/
module
public import GeneralMultibrot.ActualCyclicArmFan
public import GeneralMultibrot.ActualRayReturnOrder

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ArcOrder
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.UnboundedActualCenterFan
set_option maxHeartbeats 1800000

/-- The specified ordered degree-d portrait at a true physical
periodic vertex gives the actual full logarithmic fan. The arm
hypotheses are checked separately using coherent marked phase
charts and the actual contact orbit. -/
theorem actual_center_log_fan {d m k:ℕ} (hd:2≤d) (hk:0<k)
    {c v:ℂ} (hc:c∈multibrotSet d)
    (hfix:orbitPoint d c v m=v) (hμ:cycleMultiplier d c v m≠0)
    {ν:ℤ} {θ:ℤ→ℝ}
    (hθm:StrictMono θ) (hθp:∀r,θ (r+k)=θ r+1)
    (hθl:∀r,θ r∈landingAngles d hd c v)
    (hθr:∀r,∃ b:ℤ,(d:ℝ)^m*θ r=θ (r+ν)+b)
    {a:ℤ→ℝ→ℂ} (hac:∀j,Continuous (a j))
    (haK:∀ (j:ℤ) (t:ℝ),a j t∈filledJuliaSet d c)
    (hane:∀j s,a j s≠v)
    (hal:∀j,Tendsto (a j) atBot (𝓝 v))
    (hap:∀j,a (j+k)=a j)
    (had:∀j,∃ e:ℝ,∀s,orbitPoint d c (a j s) m=a (j+1) (s+e)):
    ∃ R:ℤ→ℝ→ℂ,Fan ((criticalIter d c)^[m]) v k ν a R ∧
      ∀r,Lift d hd c v (θ r) (R r):=by
  have h1:∀r,∃ R,Lift d hd c v (θ r) R:=fun r=>exists_lift hd hc (θ r) (hθl r)
  choose R hR using h1
  let f:ℂ→ℂ:=(criticalIter d c)^[m]
  have hfd:Differentiable ℂ f:=(differentiable_criticalIter d c).iterate m
  have hform:∃ρ G,LogForm f v v ρ G:=exists_logForm
    ((hfd.differentiableOn (s:=univ)).analyticAt (isOpen_univ.mem_nhds (mem_univ _))) hfix (by rw [←deriv_iterate_eq_cycleMultiplier]; exact (hfd v).hasDerivAt) hμ
  refine ⟨R,⟨hk,hform,hac,hane,hal,hap,had,fun r=>(hR r).log.arc,?_,?_,?_,?_,?_⟩,hR⟩
  · intro r s
    have he:Lift d hd c v (θ (r+k)) (fun s=>R r s+(2*Real.pi:ℝ)*I):=by
      rw [hθp]
      simpa using (hR r).add 1
    exact congrFun (he.unique (hR (r+k))) s
  · intro r r' hne
    exact (hR r).dis hd hc (hR r') (hθm.injective.ne hne)
  · intro r
    exact (hR r).below hd hc (hR (r+1)) (hθm (lt_add_one r))
  · refine ⟨Real.log ((d:ℝ)^m),fun r s=>?_⟩
    rw [(hR r).log.eq,(hR (r+ν)).log.eq,add_sub_cancel,add_sub_cancel]
    change orbitPoint d c (pr d hd c (θ r) s) m=_
    rw [pr_iterate hd hc]
    obtain ⟨b,hb⟩:=hθr r
    rw [hb,pr_add_int]
  · intro r j s t h
    rw [(hR r).log.eq,sub_left_inj] at h
    exact ray_not_mem_filledJulia hd (globalChart d hd) hc (norm_phaseAngle _) (Real.exp_pos s)
      (by change pr d hd c (θ r) s∈filledJuliaSet d c;rw [h];exact haK j t)

end GeneralMultibrot.UnboundedActualCenterFan
