/- Restrict the entire genuine OO chart to the actual physical
center component. Its closure is compact inside the same component,
with no extra artificial frontier: a strict cap margin excludes
the parameter sublevel boundary. -/
module
public import GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
public import GeneralMultibrot.ActualPrimitiveCopyChartDomainContainment
public import GeneralMultibrot.ActualPrimitiveOOOpen
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveCopyChartDomainContainment
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveOOOpen
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry (coeffScale coeff_scale_continuous)
namespace GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
set_option maxHeartbeats 3500000

theorem actual_closure_inter_component_subset {S V:Set ℂ}{a:ℂ}
    (ha:a∈V)(hS:closure S⊆V):
    closure (S∩connectedComponentIn V a)⊆connectedComponentIn V a:=by
  intro c hc
  have hcV:c∈V:=hS (closure_mono inter_subset_left hc)
  let C:=connectedComponent (⟨a,ha⟩:V)
  have hEq:connectedComponentIn V a=Subtype.val '' C:=connectedComponentIn_eq_image ha
  have hcCl:c∈closure (Subtype.val '' C):=by
    rw[←hEq]
    exact closure_mono inter_subset_right hc
  have hcC:(⟨c,hcV⟩:V)∈C:=by
    apply isClosed_connectedComponent.closure_eq.subset
    exact closure_subtype.2 hcCl
  rw[hEq]
  exact ⟨⟨c,hcV⟩,hcC,rfl⟩

def physicalOO {d n:ℕ}{hd:2≤d}(X:JetChart d hd)(σ a:ℂ)(L:ℝ):Set ℂ:=
    X.model.openClass d (n+1) (coeffScale d n σ) X.cap X.Up a∩
      domain (normalizedCriticalPolynomial d n σ) L a

theorem actual_physicalOO_geometry {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    (X:JetChart d hd)(σ a:ℂ){L:ℝ}(hCap:X.cap/2<L)
    (ha:‖(normalizedCriticalPolynomial d n σ).eval a‖<L)
    (hU:IsOpen (domain (normalizedCriticalPolynomial d n σ) L a)):
    let O:=physicalOO (n:=n) X σ a L
    IsOpen O∧IsCompact (closure O)∧
    closure O⊆domain (normalizedCriticalPolynomial d n σ) L a∧
    (∀c∈closure O,(scalePolynomial d n σ).eval c≠0∧‖c‖≤4∧
      ∀z∈closure X.Up,‖actualReturn d n σ c z‖≤X.cap/2)∧
    (∀c∈frontier O,c∈frontier (X.model.openClass d (n+1) (coeffScale d n σ) X.cap X.Up a)):=by
  let S:=X.model.openClass d (n+1) (coeffScale d n σ) X.cap X.Up a
  let U:=domain (normalizedCriticalPolynomial d n σ) L a
  let O:=S∩U
  have hSo:IsOpen S:=actual_model_openClass_isOpen X.model d (n+1) (coeffScale d n σ)
    (coeff_scale_continuous _ _ _) X.cap X.Up X.Upcompact a
  have hCl:closure O⊆closure S:=closure_mono inter_subset_left
  have h0:(0:ℂ)∈closure X.Up:=subset_closure (X.Wsub (subset_closure (X.model.HW (subset_closure X.model.zero))))
  have hH:closure S⊆(normalizedCriticalPolynomial d n σ).eval ⁻¹' ball 0 L:=by
    intro c hc
    exact mem_ball_zero_iff.2 ((actual_copy_closed_OO_parameter_value_cap hd hp X.model σ h0 a c hc).trans_lt hCap)
  have hOU:closure O⊆U:=actual_closure_inter_component_subset (mem_ball_zero_iff.2 ha) hH
  have hData:∀c∈closure O,(scalePolynomial d n σ).eval c≠0∧‖c‖≤4∧
      ∀z∈closure X.Up,‖actualReturn d n σ c z‖≤X.cap/2:=by
    intro c hc
    obtain ⟨W⟩:=actual_model_chart_weak_of_closure hd hp X.model (coeffScale d n σ)
      (coeff_scale_continuous _ _ _) X.cap X.Up (hCl hc)
    exact ⟨W.scale,W.param.le,W.bound⟩
  have hCompact:IsCompact (closure O):=(isCompact_closedBall (0:ℂ) 4).of_isClosed_subset isClosed_closure
    (fun c hc=>mem_closedBall_zero_iff.2 (hData c hc).2.1)
  refine ⟨hSo.inter hU,hCompact,hOU,hData,?_⟩
  intro c hc
  have hcl:=frontier_subset_closure hc
  rw[hSo.frontier_eq]
  refine ⟨hCl hcl,?_⟩
  intro hcS
  have hOmem:c∈O:=⟨hcS,hOU hcl⟩
  exact ((hSo.inter hU).frontier_eq ▸ hc).2 hOmem
end GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
