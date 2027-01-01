/- The literal actual compact eligible corridor, with canonical fixed
scalars and finite-sample moving comparison. The center weight is
d−1, yielding the degree-only (d−1)^2 upper count. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedBoundaryMovingBrackets
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedChartsExist
public import GeneralMultibrot.ActualPrimitiveLinkedCenterExactRigidity
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedGoodWeights
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedAttractingMoving
public import GeneralMultibrot.ActualPrimitiveSequentialWeightedBracketing
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped BigOperators
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveEligibleGraphCenterFiber
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
open GeneralMultibrot.ActualPrimitiveSequentialWeightedBracketing
open GeneralMultibrot.ActualPrimitiveGenericModelRoomStrictEligible
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveCenterRadius
open Polynomial
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGoodWeights
open GeneralMultibrot.ActualPrimitiveGlobalLinkedAttractingMoving
open GeneralMultibrot.ActualPrimitiveAttractingResidualGerm
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGraph
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGraphCompact
open GeneralMultibrot.ActualPrimitiveGlobalLinkedChartsExist
open GeneralMultibrot.ActualPrimitiveLinkedCenterExactRigidity
open GeneralMultibrot.ActualPrimitiveGlobalLinkedBoundaryMovingBrackets
open GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
namespace GeneralMultibrot.ActualPrimitiveGlobalLinkedExactCensus
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_global_linked_exact_census
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    (σ:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(a:ℂ)(hFrames:FixedCenterFrameProvider d n a)(ha:IsCenter d a (n+1))
    {Y:Set ℂ}(hY:IsCompact Y)(hYc:IsPreconnected Y)(hY0:(0:ℂ)∈Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1):
    let Γ:=GlobalLinkedGraph d (n+1) a Y
    let G:=modelFirstGraph Γ Y
    let y₀:Y:=⟨0,hY0⟩
    ∃m:Y→ℂ→ℕ,
      (∀y z,z∈Fiber G y→∀A:FixedResidual G y z,GlobalGood d n σ y z A→analyticOrderNatAt A.F z=m y z)∧
      (∀y c,c∈Fiber G y→0<m y c)∧
      (∀y:Y,(Fiber G y).Finite∧(Fiber G y).ncard≤d-1∧
        (∑ᶠ c∈Fiber G y,m y c)≤d-1)∧
      ((a,0)∈Γ→∀y:Y,(∑ᶠ c∈Fiber G y,m y c)=d-1):=by
  dsimp only
  let Γ:=GlobalLinkedGraph d (n+1) a Y
  let G:=modelFirstGraph Γ Y
  let y₀:Y:=⟨0,hY0⟩
  letI:PreconnectedSpace Y:=isPreconnected_iff_preconnectedSpace.1 hYc
  have hΓ:=actual_global_linked_graph_compact hd (by omega:2≤n+1) σ hσ a hFrames hY hYM hClass
  have hG:IsCompact G:=actual_model_first_graph_compact hΓ (fun q hq=>hq.1)
  obtain ⟨hLocal,hUnit,hCenter⟩:=actual_global_linked_good_weights hd hp σ hσ a hFrames hY hYM hY0 hClass
  obtain ⟨m,hPos,hOrd⟩:=actual_fixed_label_multiplicity (GlobalGood d n σ) hLocal hUnit
  have hFixed:∀y z,z∈Fiber G y→∃A:FixedResidual G y z,analyticOrderNatAt A.F z=m y z:=by
    intro y z hz
    obtain ⟨A,hA⟩:=hLocal y z hz
    exact ⟨A,hOrd y z hz A hA⟩
  have hAttMove (y:Y)(z:ℂ)(hz:z∈Fiber G y)
      (hy:∃w:ℂ,criticalIter d y.val w=w∧‖(d:ℂ)*w^(d-1)‖<1):
      ∃A:FixedResidual G y z,Nonempty (AttractingResidual d (n+1) y.val z A.F)∧
        ∀u:ℕ→Y,Tendsto u atTop (𝓝 y)→
        ∃r>0,r≤A.r∧∃F:ℕ→ℂ→ℂ,
          TendstoUniformlyOn F A.F atTop (closedBall z r)∧
          ∀ᶠ j in atTop,AnalyticOnNhd ℂ (F j) (closedBall z r)∧
            (∀w∈closedBall z r,F j w=0↔w∈Fiber G (u j))∧
            ∀w∈closedBall z r,w∈Fiber G (u j)→analyticOrderNatAt (F j) w=m (u j) w:=
    by
      obtain ⟨w,hw,hwa⟩:=hy
      exact actual_global_linked_attracting_moving_weights hd hp σ hσ a hFrames hY hYM hClass hz hw hwa m
        (fun v z hz A hA=>hOrd v z hz A (Or.inr hA))
  have hLower:
      ∀y z,z∈Fiber G y→∀u:ℕ→Y,Tendsto u atTop (𝓝 y)→
        ∃φ:ℕ→ℕ,StrictMono φ∧∃r>0,∃f:ℂ→ℂ,∃F:ℕ→ℂ→ℂ,
          AnalyticOnNhd ℂ f (closedBall z r)∧
          (∀w∈closedBall z r,f w=0→w=z)∧analyticOrderNatAt f z=m y z∧
          TendstoUniformlyOn F f atTop (closedBall z r)∧
          ∀ᶠ j in atTop,AnalyticOnNhd ℂ (F j) (closedBall z r)∧
            ∀w∈closedBall z r,F j w=0→w∈Fiber G (u (φ j))∧analyticOrderNatAt (F j) w=m (u (φ j)) w:=by
    intro y z hz u hu
    rcases hClass y.val y.property with hy|hy
    · exact (actual_global_linked_boundary_moving_brackets hd hp σ hσ a hFrames hY hYM hY0 hClass m hOrd y z hz hy u hu).1
    · obtain ⟨A,hA,hMove⟩:=hAttMove y z hz hy
      obtain ⟨r,hr,hrA,F,hF,hMoving⟩:=hMove u hu
      refine ⟨id,strictMono_id,r,hr,A.F,F,A.ana.mono (closedBall_subset_closedBall hrA),
        fun w hw=>A.sole w (closedBall_subset_closedBall hrA hw),hOrd y z hz A (Or.inr hA),hF,?_⟩
      filter_upwards[hMoving] with j hj
      refine ⟨hj.1,?_⟩
      intro w hw he
      have hMem: w∈Fiber G (u j):=(hj.2.1 w hw).1 he
      exact ⟨hMem,hj.2.2 w hw hMem⟩
  have hUpper:
      ∀y z,z∈Fiber G y→∀u:ℕ→Y,Tendsto u atTop (𝓝 y)→
        ∀N:ℕ,∀w:ℕ→Fin N→ℂ,(∀i,Tendsto (fun j=>w j i) atTop (𝓝 z))→
        (∀j,Function.Injective (w j))→(∀j i,w j i∈Fiber G (u j))→
        ∃φ:ℕ→ℕ,StrictMono φ∧∃r>0,∃f:ℂ→ℂ,∃F:ℕ→ℂ→ℂ,
          AnalyticOnNhd ℂ f (closedBall z r)∧
          (∀x∈closedBall z r,f x=0→x=z)∧analyticOrderNatAt f z=m y z∧
          TendstoUniformlyOn F f atTop (closedBall z r)∧
          ∀ᶠ j in atTop,AnalyticOnNhd ℂ (F j) (closedBall z r)∧
            ∀i,analyticOrderNatAt (F j) (w (φ j) i)=m (u (φ j)) (w (φ j) i):=by
    intro y z hz u hu N w hw hInj hMem
    rcases hClass y.val y.property with hy|hy
    · exact (actual_global_linked_boundary_moving_brackets hd hp σ hσ a hFrames hY hYM hY0 hClass m hOrd y z hz hy u hu).2 N w hw hInj hMem
    · obtain ⟨A,hA,hMove⟩:=hAttMove y z hz hy
      obtain ⟨r,hr,hrA,F,hF,hMoving⟩:=hMove u hu
      have hAll:∀ᶠ j in atTop,∀i,w j i∈closedBall z r:=
        Filter.eventually_all.2 (fun i=>(hw i).eventually (closedBall_mem_nhds z hr))
      refine ⟨id,strictMono_id,r,hr,A.F,F,A.ana.mono (closedBall_subset_closedBall hrA),
        fun w hw=>A.sole w (closedBall_subset_closedBall hrA hw),hOrd y z hz A (Or.inr hA),hF,?_⟩
      filter_upwards[hMoving,hAll] with j hj hAj
      exact ⟨hj.1,fun i=>hj.2.2 _ (hAj i) (hMem j i)⟩
  have hLoc:=actual_sequential_weighted_bracketing hG hPos hFixed hLower hUpper
  have hCenterLinked:∀c∈Fiber G y₀,IsCenter d c (n+1)∧∃V:Set ℂ,
      Linked d (n+1) c V a∧Nonempty (ℂ≃ₜ↥V)∧0∈V∧∀i:Fin (n+1),0 < i.val → criticalOrbit d c i.val∉V:=
    by
      intro c hc
      have hcΓ:(c,0)∈Γ:=hc
      obtain ⟨g,hg,K,U,X,Up,L,hUp,hStrict,hEligible,hGerm⟩:=
        actual_global_linked_graph_member_strict_chart hd hp σ hσ a hFrames hY hYM hClass hcΓ
      exact actual_zero_model_eligible_center_linked hd X σ L Up a Y hEligible
  have hWeight:∀c∈Fiber G y₀,m y₀ c=d-1:=by
    intro c hc
    obtain ⟨A,hA,hOrd0⟩:=hCenter c hc
    exact (hOrd y₀ c hc A hA).symm.trans hOrd0
  have hOnly:Fiber G y₀⊆{a}:=by
    intro c hc
    obtain ⟨hcP,V,hLink,⟨E⟩,h0,hAvoid⟩:=hCenterLinked c hc
    exact mem_singleton_iff.2 (actual_linked_center_exact_rigidity hd ha hcP hLink E h0 hAvoid)
  have hFinite:∀y:Y,(Fiber G y).Finite:=by
    intro y
    apply actual_compact_graph_fiber_finite G hG
    intro z hz
    obtain ⟨r,hr,hIso,_⟩:=hLoc y z hz
    exact ⟨r,hr,hIso⟩
  have hCard0:(Fiber G y₀).ncard≤1:=by
    simpa using Set.ncard_le_ncard hOnly (Set.finite_singleton a)
  have hM0:(∑ᶠ c∈Fiber G y₀,m y₀ c)=(Fiber G y₀).ncard*(d-1):=by
    rw[finsum_mem_congr rfl hWeight,finsum_mem_eq_finite_toFinset_sum _ (hFinite y₀),
      Finset.sum_const,←Set.ncard_eq_toFinset_card _ (hFinite y₀),nsmul_eq_mul,Nat.cast_id]
  have hBound(y:Y):(∑ᶠ c∈Fiber G y,m y c)≤d-1:=by
    rw[actual_compact_local_degree_constant hG hLoc y y₀,hM0]
    exact (Nat.mul_le_mul_right _ hCard0).trans (by simp)
  have hCard(y:Y):(Fiber G y).ncard≤d-1:=by
    apply le_trans ?_ (hBound y)
    let C:Finset ℂ:=(hFinite y).toFinset
    have hC:(↑C:Set ℂ)=Fiber G y:=(hFinite y).coe_toFinset
    rw[←hC,Set.ncard_coe_finset,finsum_mem_coe_finset]
    calc
      C.card=∑c∈C,(1:ℕ):=by simp
      _≤∑c∈C,m y c:=Finset.sum_le_sum (fun c hc=>
        hPos y c (hC ▸ (show c∈(↑C:Set ℂ) from hc)))
  refine ⟨m,hOrd,hPos,fun y=>⟨hFinite y,hCard y,hBound y⟩,?_⟩
  intro haΓ y
  have haG:a∈Fiber G y₀:=haΓ
  have hExact:Fiber G y₀={a}:=subset_antisymm hOnly (singleton_subset_iff.2 haG)
  rw[actual_compact_local_degree_constant hG hLoc y y₀,hM0,hExact]
  simp


end GeneralMultibrot.ActualPrimitiveGlobalLinkedExactCensus
