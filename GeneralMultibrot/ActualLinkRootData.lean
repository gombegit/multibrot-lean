/- Recover the real common root, both actual component closures, and
the child chart normalized at that root from any genuine satellite
link. This preserves its actual primitive multiplier, not a model. -/
module
public import GeneralMultibrot.UnboundedSiblingChildChart
public import GeneralMultibrot.UnboundedActualDelayChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualNormalizedAttachmentMark
open UnboundedActualDelayChain
open UnboundedSiblingChildChart
set_option maxHeartbeats 1300000

theorem actual_link_root_data {d p k:ℕ}{a c:ℂ}(lk:Link d p k a c) :
    ∃ r z:ℂ,r∈closure (connectedComponentIn (hyperbolicLocus d) a)∧
      r∈closure (connectedComponentIn (hyperbolicLocus d) c)∧
      ExactPeriodicPoint d r z p∧IsPrimitiveRoot (cycleMultiplier d r z p) k:=by
  obtain ⟨a₀,c₀,ha₀,hc₀,A,B,F,G,ζ,z,hA0,hB0,hF,hFE,hG,hGE,hζ,hPrim,hAttach,hCl,hZ,hμ⟩:=lk.mark
  have hComp:connectedComponentIn (hyperbolicLocus d) a₀=connectedComponentIn (hyperbolicLocus d) a:=
    connectedComponentIn_eq (hA0 ▸ A.center_mem)
  have hParCl:G 1∈closure (connectedComponentIn (hyperbolicLocus d) a):=by
    rw [hAttach,←hComp]
    have hCont:ContinuousOn F (closure (ball (0:ℂ) 1)):=by
      rw [closure_ball _ (by norm_num:(1:ℝ)≠0)];exact hF
    have hζcl:ζ∈closure (ball (0:ℂ) 1):=by
      rw [closure_ball _ (by norm_num:(1:ℝ)≠0)]
      exact mem_closedBall_zero_iff.2 hζ.le
    apply closure_mono _ (hCont.image_closure ⟨ζ,hζcl,rfl⟩)
    rintro w ⟨v,hv,rfl⟩
    rw [hFE hv]
    exact A.ψ_maps hv
  exact ⟨G 1,z,hParCl,hCl,hZ,hμ.symm ▸ hPrim⟩

theorem actual_link_normalized_child_chart {d p k:ℕ}(hd:2≤d){a c:ℂ}(lk:Link d p k a c):
    ∃ (A:HyperbolicMultiplierChart d (p*k) c) (F:ℂ→ℂ),
    A.ψ 0=c∧ ContinuousOn F (closedBall 0 1)∧EqOn F A.ψ (ball 0 1)∧
    InjOn F (closedBall 0 1)∧F '' closedBall 0 1=closure (connectedComponentIn (hyperbolicLocus d) c)∧
    F 1∈closure (connectedComponentIn (hyperbolicLocus d) a)∧
    (∃ z,ExactPeriodicPoint d (F 1) z p∧IsPrimitiveRoot (cycleMultiplier d (F 1) z p) k):=by
  obtain ⟨r,z,hra,hrc,hz,hμ⟩:=actual_link_root_data lk
  obtain ⟨A,F,hA0,hF,hEq,hInj,hF1,hImg,hRel⟩:=actual_child_root_chart hd lk.hk lk.hb hrc hz hμ
  exact ⟨A,F,hA0,hF,hEq,hInj,hImg,hF1.symm ▸ hra,⟨z,hF1.symm ▸ hz,hF1.symm ▸ hμ⟩⟩

end GeneralMultibrot.ActualNormalizedAttachmentMark
