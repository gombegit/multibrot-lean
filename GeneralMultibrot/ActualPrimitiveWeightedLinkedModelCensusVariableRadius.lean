/- The unmarked model eligibility graph is rotation-invariant.
The true center multiplier vanishes to order d−1, not order one.
The center fiber still has at most d−1 physical centers, hence
the conserved total local multiplicity is bounded by (d−1)^2. -/
module
public import GeneralMultibrot.ActualPrimitiveSequentialLocalMultiplicityVariableRadius
public import GeneralMultibrot.ActualPrimitiveLinkedCenterKernelCensus
public import GeneralMultibrot.ActualPrimitiveEligibleGraphCenterFiber
public import GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveEligibleGraphCenterFiber
open GeneralMultibrot.ActualPrimitiveLinkedCenterKernelCensus
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
open GeneralMultibrot.ActualPrimitiveSequentialLocalMultiplicityVariableRadius
open scoped BigOperators
namespace GeneralMultibrot.ActualPrimitiveWeightedLinkedModelCensusVariableRadius
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_weighted_linked_model_census_variable_radius
    {Y:Type*}[TopologicalSpace Y][T2Space Y][PreconnectedSpace Y]
    {d p:ℕ}(hd:2≤d){a:ℂ}(ha:IsCenter d a p)
    {G:Set (Y × ℂ)}(hG:IsCompact G){m:Y→ℂ→ℕ}(y₀:Y)
    (hLoc:LocalConservation G m)
    (hCenter:∀c∈Fiber G y₀,IsCenter d c p∧∃V:Set ℂ,Linked d p c V a∧
      Nonempty (ℂ≃ₜ↥V)∧0∈V∧∀i:Fin p,0 < i.val → criticalOrbit d c i.val∉V)
    (hWeight0:∀c∈Fiber G y₀,m y₀ c=d-1)
    (hPositive:∀y c,c∈Fiber G y→0<m y c):
    ∀y:Y,(Fiber G y).Finite∧(Fiber G y).ncard≤(d-1)^2∧
      (∑ᶠ c∈Fiber G y,m y c)≤(d-1)^2:=by
  have hFinite:∀y,(Fiber G y).Finite:=by
    intro y
    apply actual_compact_graph_fiber_finite G hG
    intro z hz
    obtain ⟨r,hr,hIso,_⟩:=hLoc y z hz
    exact ⟨r,hr,hIso⟩
  obtain ⟨hFin0,hCard0⟩:=actual_linked_center_finite_census hd ha hCenter
  have hM0:(∑ᶠ c∈Fiber G y₀,m y₀ c)=(Fiber G y₀).ncard*(d-1):=by
    rw[finsum_mem_congr rfl hWeight0,finsum_mem_eq_finite_toFinset_sum _ hFin0,
      Finset.sum_const,←Set.ncard_eq_toFinset_card _ hFin0,nsmul_eq_mul,Nat.cast_id]
  intro y
  have hBound:(∑ᶠ c∈Fiber G y,m y c)≤(d-1)^2:=by
    rw[actual_compact_local_degree_constant hG hLoc y y₀,hM0,pow_two]
    exact Nat.mul_le_mul_right _ hCard0
  refine ⟨hFinite y,?_,hBound⟩
  apply le_trans ?_ hBound
  let C:Finset ℂ:=(hFinite y).toFinset
  have hC:(↑C:Set ℂ)=Fiber G y:=(hFinite y).coe_toFinset
  rw[←hC,Set.ncard_coe_finset,finsum_mem_coe_finset]
  calc
    C.card=∑c∈C,(1:ℕ):=by simp
    _≤∑c∈C,m y c:=Finset.sum_le_sum (fun c hc=>hPositive y c (hC ▸ (show c∈(↑C:Set ℂ) from hc)))

/-- Whole actual compact boundary/attracting-center corridor. Its
weight is determined from fixed-label scalars and literal overlap
units; sequences provide the real moving family. The bounded census
requires no global tuning/homeomorphism or hyperbolicity density. -/
theorem actual_eligible_corridor_weighted_census_variable_radius
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {ν:ℝ}(hν:0<ν)(hHeight:CorrectedMeasuredHeightBound d ν)
    {g:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart g K U)
    (σ:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(L:ℝ)(Up:Set ℂ)
    (a:ℂ)(ha:IsCenter d a (n+1))
    {Y:Set ℂ}(hY:IsCompact Y)(hYc:IsPreconnected Y)(hY0:(0:ℂ)∈Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1):
    let Γ:=ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y
    let G:=modelFirstGraph Γ Y
    let y₀:Y:=⟨0,hY0⟩
    ∀(Good:∀y z,FixedResidual G y z→Prop)
      (hLocal:∀y z,z∈Fiber G y→∃A:FixedResidual G y z,Good y z A)
      (hUnit:∀y z,z∈Fiber G y→∀A B:FixedResidual G y z,
        Good y z A→Good y z B→∃v:ℂ→ℂ,AnalyticAt ℂ v z∧v z≠0∧B.F=ᶠ[𝓝 z]fun t=>v t*A.F t)
      (hCenter:∀c∈Fiber G y₀,∃A:FixedResidual G y₀ c,Good y₀ c A∧analyticOrderNatAt A.F c=d-1)
      (hMoving:∀m:Y→ℂ→ℕ,
        (∀y z,z∈Fiber G y→∀A:FixedResidual G y z,Good y z A→analyticOrderNatAt A.F z=m y z)→
        ∀y z,z∈Fiber G y→∃A:FixedResidual G y z,Good y z A∧
          ∀u:ℕ→Y,Tendsto u atTop (𝓝 y)→
          ∃φ:ℕ→ℕ,StrictMono φ∧∃r>0,r≤A.r∧∃F:ℕ→ℂ→ℂ,
            TendstoUniformlyOn F A.F atTop (closedBall z r)∧
            ∀ᶠ j in atTop,AnalyticOnNhd ℂ (F j) (closedBall z r)∧
              (∀w∈closedBall z r,F j w=0↔w∈Fiber G (u (φ j)))∧
              ∀w∈closedBall z r,w∈Fiber G (u (φ j))→analyticOrderNatAt (F j) w=m (u (φ j)) w),
    ∃m:Y→ℂ→ℕ,∀y:Y,(Fiber G y).Finite∧(Fiber G y).ncard≤(d-1)^2∧
      (∑ᶠ c∈Fiber G y,m y c)≤(d-1)^2:=by
  dsimp only
  intro Good hLocal hUnit hCenter hMoving
  let Γ:=ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y
  let G:=modelFirstGraph Γ Y
  let y₀:Y:=⟨0,hY0⟩
  letI:PreconnectedSpace Y:=isPreconnected_iff_preconnectedSpace.1 hYc
  have hΓ:IsCompact Γ:=actual_eligible_graph_compact hd hp hν hHeight X σ hσ L Up a hY hYM hClass
  have hG:IsCompact G:=actual_model_first_graph_compact hΓ (fun q hq=>hq.1)
  obtain ⟨m,hPos,hOrd⟩:=actual_fixed_label_multiplicity Good hLocal hUnit
  have hLoc:LocalConservation G m:=by
    apply actual_sequential_local_conservation_variable_radius hG
    intro y z hz
    obtain ⟨A,hA,hSeq⟩:=hMoving m hOrd y z hz
    exact ⟨A,hOrd y z hz A hA,hSeq⟩
  have hCenterLinked:∀c∈Fiber G y₀,IsCenter d c (n+1)∧∃V:Set ℂ,
      Linked d (n+1) c V a∧Nonempty (ℂ≃ₜ↥V)∧0∈V∧∀i:Fin (n+1),0 < i.val → criticalOrbit d c i.val∉V:=
    fun c hc=>actual_zero_model_eligible_center_linked hd X σ L Up a Y hc
  have hWeight:∀c∈Fiber G y₀,m y₀ c=d-1:=by
    intro c hc
    obtain ⟨A,hA,hOrd0⟩:=hCenter c hc
    exact (hOrd y₀ c hc A hA).symm.trans hOrd0
  exact ⟨m,actual_weighted_linked_model_census_variable_radius hd ha hG y₀ hLoc hCenterLinked hWeight hPos⟩
end GeneralMultibrot.ActualPrimitiveWeightedLinkedModelCensusVariableRadius
