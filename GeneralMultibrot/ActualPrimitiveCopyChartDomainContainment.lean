/- An actual finite atlas may have a chart cap larger than the
initial copy-value cap. Enlarge the final normalized lemniscate
level after the finite atlas is fixed. The closure of a true
connected selected OO subdomain meeting the actual copy then
remains inside the SAME normalized center component; other
parameter roots and components are not substituted. Source only. -/
module
public import GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
public import GeneralMultibrot.ActualPrimitiveWeakModelChart
public import GeneralMultibrot.ActualPrimitiveParameterDomain
public import GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveCenterRadius
namespace GeneralMultibrot.ActualPrimitiveCopyChartDomainContainment
set_option maxHeartbeats 2200000

/-- The actual zero evaluation on the weak closure of a selected
OO chart is controlled by its literal cap, not just an abstract
rectangle coordinate. -/
theorem actual_copy_closed_OO_parameter_value_cap {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {G:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart G K U)(σ:ℂ)
    {cap:ℝ}{Up:Set ℂ}(h0:(0:ℂ)∈closure Up)(a:ℂ):
    ∀c∈closure (X.openClass d (n+1) (coeffScale d n σ) cap Up a),
      ‖(normalizedCriticalPolynomial d n σ).eval c‖≤cap/2:=by
  intro c hc
  obtain ⟨W⟩:=actual_model_chart_weak_of_closure hd hp X (coeffScale d n σ)
    (GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry.coeff_scale_continuous d n σ) cap Up hc
  have h:=W.bound 0 h0
  change ‖actualReturn d n σ c 0‖≤cap/2 at h
  rwa[actual_return_at_zero] at h

/-- Closure in the correct physical parameter component follows
from connectedness and the strict sublevel margin. The selected
component may be only a connected piece of the whole OO chart. -/
theorem actual_copy_OO_component_closure_inside_domain {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {G:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart G K U)(σ:ℂ)
    {cap L:ℝ}(hCap:cap/2<L){Up:Set ℂ}(h0:(0:ℂ)∈closure Up)
    (a center:ℂ){S:Set ℂ}(hS:IsPreconnected S)
    (hSub:S⊆closure (X.openClass d (n+1) (coeffScale d n σ) cap Up a))
    (hMeet:(S∩domain (normalizedCriticalPolynomial d n σ) L center).Nonempty):
    closure S⊆domain (normalizedCriticalPolynomial d n σ) L center:=by
  let P:=normalizedCriticalPolynomial d n σ
  let V:=P.eval ⁻¹' ball (0:ℂ) L
  have hClose:closure S⊆closure (X.openClass d (n+1) (coeffScale d n σ) cap Up a):=
    closure_minimal hSub isClosed_closure
  have hV:closure S⊆V:=by
    intro z hz
    change P.eval z∈ball (0:ℂ) L
    exact mem_ball_zero_iff.2 ((actual_copy_closed_OO_parameter_value_cap hd hp X σ h0 a z (hClose hz)).trans_lt hCap)
  obtain ⟨z,hzS,hzD⟩:=hMeet
  have hC:closure S⊆connectedComponentIn V z:=
    hS.closure.subset_connectedComponentIn (subset_closure hzS) hV
  have he:connectedComponentIn V z=connectedComponentIn V center:=(connectedComponentIn_eq hzD).symm
  rw [he] at hC
  exact hC

/-- A connected component is closed relative to the ambient
sublevel, even though the component is open in the plane. Thus
restricting a compact chart graph to the chosen physical component
does not lose compactness when the whole graph has a strict cap
margin inside that sublevel. -/
theorem actual_compact_graph_restrict_component {Y:Type*}[TopologicalSpace Y]
    {Γ:Set (ℂ×Y)}(hΓ:IsCompact Γ){V:Set ℂ}{center:ℂ}(hc:center∈V)
    (hV:∀q∈Γ,q.1∈V):
    IsCompact (Γ∩Prod.fst ⁻¹' connectedComponentIn V center):=by
  letI:CompactSpace Γ:=isCompact_iff_compactSpace.1 hΓ
  let f:Γ→V:=fun q=>⟨q.val.1,hV q q.property⟩
  have hf:Continuous f:=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  let C:=connectedComponent (⟨center,hc⟩:V)
  have hClosed:IsClosed (f ⁻¹' C):=isClosed_connectedComponent.preimage hf
  have hCompact:IsCompact (f ⁻¹' C):=hClosed.isCompact
  have hMem(q:Γ):f q∈C↔q.val.1∈connectedComponentIn V center:=by
    rw[connectedComponentIn_eq_image hc]
    exact Subtype.val_injective.mem_set_image.symm
  have he:Subtype.val '' (f ⁻¹' C)=Γ∩Prod.fst ⁻¹' connectedComponentIn V center:=by
    ext q
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,(hMem x).1 hx⟩
    · intro hq
      let x:Γ:=⟨q,hq.1⟩
      exact ⟨x,(hMem x).2 hq.2,rfl⟩
  rw[←he]
  exact hCompact.image continuous_subtype_val

/-- Literal chart-graph restriction inside the same parameter
domain. The source of the margin is only actual weak-closure
zero evaluation; no root multiplicity hypothesis is used. -/
theorem actual_copy_compact_chart_graph_restrict_domain {Y:Type*}[TopologicalSpace Y]
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {G:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart G K U)(σ:ℂ)
    {cap L:ℝ}(hCap:cap/2<L){Up:Set ℂ}(h0:(0:ℂ)∈closure Up)
    (a center:ℂ)(hCenter:‖(normalizedCriticalPolynomial d n σ).eval center‖<L)
    {Γ:Set (ℂ×Y)}(hΓ:IsCompact Γ)
    (hSub:∀q∈Γ,q.1∈closure (X.openClass d (n+1) (coeffScale d n σ) cap Up a)):
    IsCompact (Γ∩Prod.fst ⁻¹' domain (normalizedCriticalPolynomial d n σ) L center):=by
  let P:=normalizedCriticalPolynomial d n σ
  let V:=P.eval ⁻¹' ball (0:ℂ) L
  have hc:center∈V:=mem_ball_zero_iff.2 hCenter
  have hV:∀q∈Γ,q.1∈V:=by
    intro q hq
    exact mem_ball_zero_iff.2 ((actual_copy_closed_OO_parameter_value_cap hd hp X σ h0 a q.1
      (hSub q hq)).trans_lt hCap)
  exact actual_compact_graph_restrict_component hΓ hc hV

end GeneralMultibrot.ActualPrimitiveCopyChartDomainContainment
