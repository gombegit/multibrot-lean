/- Exact count consumer: the truly linked center fiber controls
all local scalar chart multiplicities across the compact preconnected
model, if the actual chart zero graph is eligible and compatible. -/
module
public import GeneralMultibrot.ActualPrimitiveLinkedCenterKernelCensus
public import GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex TauCeti
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveLinkedCenterKernelCensus
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveCenterRotationCensus
namespace GeneralMultibrot.ActualPrimitiveCompactLinkedModelCensus
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem actual_compact_linked_model_degree_census
    {Y:Type*}[TopologicalSpace Y][T2Space Y][PreconnectedSpace Y]
    {d p:ℕ}(hd:2≤d){a:ℂ}(ha:IsCenter d a p)
    {G:Set (Y × ℂ)}(hG:IsCompact G){m:Y→ℂ→ℕ}(y₀:Y)
    (hLocal:∀y z,z∈Fiber G y→Nonempty (LocalResidual G m y z))
    (hCenter:∀c∈Fiber G y₀,IsCenter d c p∧∃V:Set ℂ,Linked d p c V a∧
      Nonempty (ℂ≃ₜ↥V)∧0∈V∧∀i:Fin p,0 < i.val → criticalOrbit d c i.val∉V)
    (hSimple:∀c∈Fiber G y₀,m y₀ c=1)
    (hPositive:∀y c,c∈Fiber G y→0<m y c):
    ∀y:Y,(Fiber G y).Finite∧(Fiber G y).ncard≤d-1∧
      (∑ᶠ c∈Fiber G y,m y c)≤d-1:=by
  have hLoc:=actual_local_residual_conservation hLocal
  have hFinite:∀y,(Fiber G y).Finite:=by
    intro y
    apply actual_compact_graph_fiber_finite G hG
    intro z hz
    obtain ⟨r,hr,hIso,_⟩:=hLoc y z hz
    exact ⟨r,hr,hIso⟩
  obtain ⟨hFin0,hCard0⟩:=actual_linked_center_finite_census hd ha hCenter
  have hM0:(∑ᶠ c∈Fiber G y₀,m y₀ c)=(Fiber G y₀).ncard:=by
    rw[finsum_mem_congr rfl hSimple,finsum_one]
  intro y
  have hM:(∑ᶠ c∈Fiber G y,m y c)≤d-1:=by
    rw[actual_compact_residual_degree_constant hG hLocal y y₀,hM0]
    exact hCard0
  refine ⟨hFinite y,?_,hM⟩
  apply le_trans ?_ hM
  let C:Finset ℂ:=(hFinite y).toFinset
  have hC:(↑C:Set ℂ)=Fiber G y:=(hFinite y).coe_toFinset
  rw[←hC,Set.ncard_coe_finset,finsum_mem_eq_finite_toFinset_sum _ (Finset.finite_toSet C)]
  rw [show (Finset.finite_toSet C).toFinset = C from Finset.coe_injective (Finset.finite_toSet C).coe_toFinset]
  calc
    C.card=∑c∈C,(1:ℕ):=by simp
    _≤∑c∈C,m y c:=Finset.sum_le_sum (fun c hc=>
      hPositive y c (hC ▸ (show c∈(↑C:Set ℂ) from hc)))



/-- Positivity is automatic from the literal isolated analytic root,
rather than a separate geometric census assumption. -/
theorem actual_local_residual_positive
    {Y:Type*}[TopologicalSpace Y][T2Space Y]{G:Set (Y × ℂ)}{m:Y→ℂ→ℕ}
    {y:Y}{z:ℂ}(A:LocalResidual G m y z):0<m y z:=by
  have hA:AnalyticAt ℂ (A.F y) z:=A.ana z (mem_closedBall_self A.rpos.le)
  have hn0:analyticOrderAt (A.F y) z≠0:=hA.analyticOrderAt_ne_zero.2 A.root
  have hnt:analyticOrderAt (A.F y) z≠⊤:=
    analyticOrderAt_ne_top_of_forall_ne_zero A.rpos
      (fun w hw hne he=>hne (A.sole w (ball_subset_closedBall hw) he))
  rw[←A.modelOrder]
  exact ENat.toNat_pos hn0 hnt

/-- Simplicity at the true zero-model fiber follows from the literal
local unit-factor identity with the actual critical orbit polynomial.
No simplicity of arbitrary scalar chart zeros is assumed. -/
theorem actual_compact_linked_model_census_of_center_factor
    {Y:Type*}[TopologicalSpace Y][T2Space Y][PreconnectedSpace Y]
    {d p:ℕ}(hd:2≤d){a:ℂ}(ha:IsCenter d a p)
    {G:Set (Y × ℂ)}(hG:IsCompact G){m:Y→ℂ→ℕ}(y₀:Y)
    (hLocal:∀y z,z∈Fiber G y→Nonempty (LocalResidual G m y z))
    (hCenter:∀c∈Fiber G y₀,IsCenter d c p∧∃V:Set ℂ,Linked d p c V a∧
      Nonempty (ℂ≃ₜ↥V)∧0∈V∧∀i:Fin p,0 < i.val → criticalOrbit d c i.val∉V)
    (hFactor:∀c∈Fiber G y₀,∃A:LocalResidual G m y₀ c,∃g:ℂ→ℂ,
      DifferentiableAt ℂ g c∧g c≠0∧
      A.F y₀=ᶠ[𝓝 c] fun z=>g z*criticalOrbit d z p):
    ∀y:Y,(Fiber G y).Finite∧(Fiber G y).ncard≤d-1∧
      (∑ᶠ c∈Fiber G y,m y c)≤d-1:=by
  apply actual_compact_linked_model_degree_census hd ha hG y₀ hLocal hCenter
  · intro c hc
    obtain ⟨A,g,hg,hg0,hEq⟩:=hFactor c hc
    have hp:0<p:=ha.periodic.1
    have hcP:criticalOrbit d c p=0:=(hCenter c hc).1.periodic.2
    have hDer:=actual_center_residual_simple_of_unit_factor hd hp hcP hg hg0 hEq
    have hA:AnalyticAt ℂ (A.F y₀) c:=A.ana c (mem_closedBall_self A.rpos.le)
    have hOrd:=hA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero A.root hDer
    rw[←A.modelOrder]
    simp[analyticOrderNatAt,hOrd]
  · intro y c hc
    obtain ⟨A⟩:=hLocal y c hc
    exact actual_local_residual_positive A

end GeneralMultibrot.ActualPrimitiveCompactLinkedModelCensus
