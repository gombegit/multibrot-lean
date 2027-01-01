/- Genuine inactive co-root filling on the actual satellite component
normalized conformal collar. Designated root 1 is still punctured. -/
module
public import GeneralMultibrot.UnboundedFilledMarkCover
public import GeneralMultibrot.UnboundedMovingNavigation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedParameterChart GeneralMultibrot.UnboundedMovingGoodMark
open GeneralMultibrot.UnboundedInactiveCorootGerm GeneralMultibrot.UnboundedFilledMarkCover
open GeneralMultibrot.UnboundedMovingNavigation
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.UnboundedActualFilledStep
set_option maxHeartbeats 1200000

/-- Equality on the true closed conformal chart and all primitive co-root
compatibility fields required by the normalized marked-cycle covering,
with no new uniform co-root chart assumption. -/
theorem actual_filled_coroot_compatibility {d p k:ℕ}(hd:2≤d)(hk:2≤k)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){c b:ℂ}(hc:IsCenter d c (p*k))
    (A:HyperbolicMultiplierChart d (p*k) c){F Ψ:ℂ→ℂ}
    (hF:ContinuousOn F (closedBall (0:ℂ) 1))(hEq:EqOn F A.ψ (ball 0 1))
    (hInj:InjOn F (closedBall (0:ℂ) 1))
    (hRoot:F 1∈closure (connectedComponentIn (hyperbolicLocus d) c))
    (hb:ExactPeriodicPoint d (F 1) b p)(hPrim:IsPrimitiveRoot (cycleMultiplier d (F 1) b p) k)
    {e:ℝ}(he:0<e)(hΨ:AnalyticOnNhd ℂ Ψ (ball 0 (1+e)))(hΨEq:EqOn Ψ A.ψ (ball 0 1)):
    (∀x∈Om 1 e,x^(d-1)=1→∀z,PeriodicPointOfPeriod d (Ψ x) z (p*k)→
      cycleMultiplier d (Ψ x) z (p*k)=1→GoodMark d (p*k) Ψ x z) ∧
    ∀ {W:Set ℂ},IsOpen W→Convex ℝ W→∀φ:ℂ→ℂ,AnalyticOnNhd ℂ φ W→MapsTo φ W (Om 1 e)→
      ∀t0∈W,∀z0,GoodMark d (p*k) Ψ (φ t0) z0→
      ∃Y:ℂ→ℂ,AnalyticOnNhd ℂ Y W∧Y t0=z0∧∀t∈W,GoodMark d (p*k) Ψ (φ t) (Y t):=by
  have hFΨ:EqOn F Ψ (closedBall (0:ℂ) 1):=by
    intro w hw
    have hW:w∈closure (ball (0:ℂ) 1):=by rwa [closure_ball _ one_ne_zero]
    have hC:ContinuousOn (fun u=>‖F u-Ψ u‖) (closure (ball 0 1)):=by
      rw [closure_ball _ one_ne_zero];exact (hF.sub (hΨ.continuousOn.mono (closedBall_subset_ball (by linarith)))).norm
    have h:=le_on_closure (f:=fun u=>‖F u-Ψ u‖) (g:=fun _=>(0:ℝ))
      (fun u hu=>by rw [hEq hu,hΨEq hu,sub_self,norm_zero]) hC continuousOn_const hW
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h (norm_nonneg _)))
  have hAtOne:∀x∈Om 1 e,x^(d-1)=1→∀z,PeriodicPointOfPeriod d (Ψ x) z (p*k)→
      cycleMultiplier d (Ψ x) z (p*k)=1→GoodMark d (p*k) Ψ x z:=by
    intro x hx hxP z hz hm
    have hxN:=Complex.norm_eq_one_of_pow_eq_one hxP (show d-1≠0 by omega)
    have hxne:x≠1:=by simpa using hx.2.2
    have hA:=hΨ x (mem_ball_zero_iff.2 hx.1)
    have hMatch:Ψ x=F x:=(hFΨ (mem_closedBall_zero_iff.2 hxN.le)).symm
    exact actual_inactive_coroot_good_mark hd hk E hE hc A hF hEq hInj hRoot hb hPrim hxN hxP hxne hA hΨEq hMatch hz hm
  refine ⟨hAtOne,?_⟩
  intro W hWo hWcv φ hφ hMap t0 ht0 z0 h0
  exact actual_filled_good_step hd hc.1 (isOpen_Om (by norm_num) e)
    (hΨ.mono (fun _ hw=>mem_ball_zero_iff.2 hw.1)) hAtOne hWo hWcv hφ hMap ht0 h0

end GeneralMultibrot.UnboundedActualFilledStep
