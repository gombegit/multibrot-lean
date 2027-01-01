/- Reuse the already checked global exact-center multiplier order.
A literal normalized physical attracting branch has the same germ
as the actual original polynomial's attracting multiplier. -/
module
public import GeneralMultibrot.MultiplierCenterOrder
public import GeneralMultibrot.ActualPrimitivePhysicalMultiplierBranchOverlap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitivePhysicalMultiplierBranchOverlap
namespace GeneralMultibrot.ActualPrimitiveNormalizedCenterMultiplierExisting
set_option maxHeartbeats 2100000

theorem actual_normalized_center_multiplier_order_existing {d p:ℕ}(hd:2≤d){a:ℂ}
    (ha:IsCenter d a p){A:ℂ→ℂ}(hA:AnalyticAt ℂ A a)(hA0:A a≠0)
    {V:Set ℂ}(hV:IsOpen V)(q:ℂ→Tan d V)(hq:AnalyticAt ℂ q a)
    (ξ μ:Tan d V→ℂ)(hξ:AnalyticAt ℂ ξ (q a))(hξ0:ξ (q a)=0)
    (hRet:∀ᶠ c in 𝓝 a,EqOn (fn (q c)) (normalizedReturn d p A c) (closure V))
    (hFixed:∀ᶠ c in 𝓝 a,ξ (q c)∈V∧fn (q c) (ξ (q c))=ξ (q c)∧
      μ (q c)=deriv (fn (q c)) (ξ (q c))):
    analyticOrderAt (fun c=>μ (q c)) a=(d-1:ℕ):=by
  let x(c:ℂ):ℂ:=ξ (q c)/A c
  have hx:AnalyticAt ℂ x a:=(hξ.comp hq).div hA hA0
  have hx0:x a=0:=by simp[x,hξ0]
  have hP:=actual_normalized_physical_fixed_multiplier hV q ξ μ hRet
    (hA.continuousAt.eventually_ne hA0) hFixed
  have hμA:AnalyticAt ℂ (fun c=>cycleMultiplier d c (x c) p) a:=
    analyticAt_branch_multiplier hx
  have hμ0:cycleMultiplier d a (x a) p=0:=by rw[hx0,ha.multiplier_zero hd]
  have hμAt:∀ᶠ c in 𝓝 a,‖cycleMultiplier d c (x c) p‖<1:=by
    exact hμA.continuousAt.norm.tendsto.eventually (gt_mem_nhds (show ‖cycleMultiplier d a (x a) p‖ < 1 by rw[hμ0,norm_zero]; norm_num))
  have haL:a∈attractingPeriodLocus d p:=
    ⟨0,ha,by rw[ha.multiplier_zero hd,norm_zero];norm_num⟩
  have he:(fun c=>μ (q c))=ᶠ[𝓝 a]attractingMultiplier d p:=by
    filter_upwards[hP,hμAt,(isOpen_attractingPeriodLocus d p).mem_nhds haL] with c hc hAtt hL
    rw[hc.2]
    exact (attractingMultiplier_eq_of_attracting hd hL ⟨ha.1,hc.1⟩ hAtt).symm
  rw[analyticOrderAt_congr he]
  exact analyticOrderAt_attractingMultiplier_center hd ha

end GeneralMultibrot.ActualPrimitiveNormalizedCenterMultiplierExisting
