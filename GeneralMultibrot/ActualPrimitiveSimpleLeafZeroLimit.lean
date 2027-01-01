/- Actual scalar analytic transversality transfer by zero counts.
The approximating scalar equations must be equations of the
SAME nearby hybrid classes, not arbitrary coefficient values.
The one simple center zero and nearby uniform convergence force
a simple limiting zero, by Rouché counting multiplicities.
This proves the analytic transfer implication, not existence
of those Banach hybrid hypersurface equations. SOURCE ONLY. -/
module
public import GeneralMultibrot.CenterTransversality
public import GeneralMultibrot.Parameters
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Rouche
public import GeneralMultibrot.TauCeti.Analysis.Analytic.Order
public import GeneralMultibrot.TauCeti.Analysis.Complex.IsolatedZero
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function TauCeti
open scoped Classical
open GeneralMultibrot GeneralMultibrot.CenterTransversality
namespace GeneralMultibrot.ActualPrimitiveSimpleLeafZeroLimit
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_only_zero_order_sum {f:ℂ→ℂ}{x c:ℂ}{r:ℝ}
    (hx:x∈ball c r)(hOnly:∀z∈ball c r,f z=0→z=x):
    (∑ᶠ z∈ball c r,analyticOrderNatAt f z)=analyticOrderNatAt f x:=by
  simp_rw [finsum_eq_indicator_apply]
  rw[finsum_eq_single _ x]
  · exact indicator_of_mem hx _
  · intro z hz
    by_cases hzB:z∈ball c r
    · rw[indicator_of_mem hzB]
      by_contra hn
      exact hz (hOnly z hzB (apply_eq_zero_of_analyticOrderNatAt_ne_zero hn))
    · exact indicator_of_notMem hzB _

/-- On a fixed small parameter disk, nearby scalar hybrid equations
with exactly one simple zero cannot converge to a multiple zero.
The uniqueness requirement is literal on the disk, and Rouché
retains multiplicities, not just the existence of a root. -/
theorem actual_simple_leaf_zero_limit {f:ℂ→ℂ}{F:ℕ→ℂ→ℂ}{c:ℂ}{r:ℝ}
    (hr:0<r)(hf:AnalyticOnNhd ℂ f (closedBall c r))
    (hf0:f c=0)(hfOnly:∀z∈closedBall c r,f z=0→z=c)
    (hConv:TendstoUniformlyOn F f atTop (sphere c r))
    (hSimple:∀ᶠ j in atTop,AnalyticOnNhd ℂ (F j) (closedBall c r)∧
      ∃x∈ball c r,F j x=0∧deriv (F j) x≠0∧
        ∀z∈ball c r,F j z=0→z=x):deriv f c≠0:=by
  have hNe:∀z∈sphere c r,f z≠0:=by
    intro z hz he
    exact ne_of_mem_sphere hz hr.ne' (hfOnly z (sphere_subset_closedBall hz) he)
  obtain ⟨δ,hδ,hδmin⟩:=TauCeti.exists_pos_le_norm_of_mem_sphere
    (hf.continuousOn.mono sphere_subset_closedBall) hNe
  obtain ⟨j,hj,⟨hFa,x,hx,hFx,hDx,hOnly⟩⟩:=
    (((Metric.tendstoUniformlyOn_iff.1 hConv) δ hδ).and hSimple).exists
  have hR:∀z∈sphere c r,‖f z-F j z‖<‖f z‖:=fun z hz=>
    (show ‖f z-F j z‖<δ by simpa[dist_eq_norm] using hj z hz).trans_le (hδmin z hz)
  have hCount:=TauCeti.rouche hf hFa hR
  have hForder:analyticOrderNatAt (F j) x=1:=by
    have hh:analyticOrderAt (F j) x=1:=
      (hFa x (ball_subset_closedBall hx)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hFx hDx
    simp[analyticOrderNatAt,hh]
  rw[actual_only_zero_order_sum (mem_ball_self hr)
      (fun z hz=>hfOnly z (ball_subset_closedBall hz)),
    actual_only_zero_order_sum hx hOnly,hForder] at hCount
  have hTop:analyticOrderAt f c≠⊤:=by
    intro ht
    simp[analyticOrderNatAt,ht] at hCount
  have hOrd:analyticOrderAt f c=1:=by
    have he:=Nat.cast_analyticOrderNatAt hTop
    rw[hCount] at he
    simpa using he.symm
  have hA:=hf c (mem_closedBall_self hr.le)
  apply hA.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero.1
  simpa[hf0] using hOrd

/-- Actual original parameter center equation after a nondegenerate
holomorphic scalar factor has a simple zero in EVERY degree.
A class equation at a superattracting model may use this fact only
AFTER its local unit factor relation is verified. -/
theorem actual_center_unit_factor_simple {d n:ℕ}(hd:2≤d)(hn:1≤n)
    {c:ℂ}(hc:criticalOrbit d c n=0){A Ψ:ℂ→ℂ}
    (hA:DifferentiableAt ℂ A c)(hA0:A c≠0)
    (hEq:Ψ=ᶠ[𝓝 c] fun z=>A z*criticalOrbit d z n):
    Ψ c=0∧deriv Ψ c≠0:=by
  have hP: DifferentiableAt ℂ (fun z=>criticalOrbit d z n) c:=
    (differentiable_criticalOrbit d n) c
  have hD:deriv (fun z=>criticalOrbit d z n) c≠0:=
    deriv_criticalOrbit_ne_zero_of_center hd hn c hc
  refine ⟨by simp only [hEq.self_of_nhds, hc, mul_zero],?_⟩
  rw[hEq.deriv_eq,deriv_fun_mul hA hP,hc,mul_zero,zero_add]
  exact mul_ne_zero hA0 hD

end GeneralMultibrot.ActualPrimitiveSimpleLeafZeroLimit
