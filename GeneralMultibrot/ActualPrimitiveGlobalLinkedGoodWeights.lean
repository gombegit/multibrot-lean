/- Canonical positive fixed-label weights on the entire compact
global linked graph. The boundary equation is supplied by actual
normalized returns, corrected incoming branches, and the local chart
germ; no finite atlas or own-copy classification enters. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
public import GeneralMultibrot.ActualPrimitiveCompactLocalAnalyticFiberNonidentity
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedBoundaryWeight
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedAttractingFixed
public import GeneralMultibrot.ActualPrimitiveSharedRestrictedResidualUnit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCompactLocalAnalyticFiberNonidentity
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGraph
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGraphCompact
open GeneralMultibrot.ActualPrimitiveGlobalLinkedBoundaryWeight
open GeneralMultibrot.ActualPrimitiveGlobalLinkedAttractingFixed
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveBoundaryPhysicalWeight
open GeneralMultibrot.ActualPrimitiveAttractingResidualGerm
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
open GeneralMultibrot.ActualPrimitiveEligibleGraphCenterFiber
open GeneralMultibrot.ActualPrimitiveSharedRestrictedResidualUnit
open GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
namespace GeneralMultibrot.ActualPrimitiveGlobalLinkedGoodWeights
set_option maxHeartbeats 6500000
set_option autoImplicit false

def GlobalGood {Y:Set ℂ}{G:Set (Y × ℂ)}(d n:ℕ)(σ:ℂ)
    (y:Y)(z:ℂ)(A:FixedResidual G y z):Prop:=
  (y.val∈frontier (multibrotSet d)∧∃W:BoundaryPhysicalWeight d n σ z y.val,
    W.weight=analyticOrderNatAt A.F z)∨Nonempty (AttractingResidual d (n+1) y.val z A.F)

theorem actual_globalGood_unit {d n:ℕ}(hd:2≤d)(hp:3≤n+1){σ:ℂ}
    (hσ:σ^(d-1)=(d:ℂ)^n){Y:Set ℂ}{G:Set (Y × ℂ)}{y:Y}{z:ℂ}
    (A B:FixedResidual G y z)(hA:GlobalGood d n σ y z A)(hB:GlobalGood d n σ y z B):
    ∃v:ℂ→ℂ,AnalyticAt ℂ v z∧v z≠0∧B.F=ᶠ[𝓝 z]fun t=>v t*A.F t:=by
  have hInt (F:ℂ→ℂ)(W:AttractingResidual d (n+1) y.val z F):y.val∈interior (multibrotSet d):=
    attracting_mem_interior_multibrotSet hd ⟨1,W.ζ y.val,W.model.1,W.model.2.1 ▸ W.model.2.2⟩
  rcases hA with ⟨hy,WA,hWA⟩|⟨WA⟩ <;> rcases hB with ⟨hy',WB,hWB⟩|⟨WB⟩
  · have hOrder:analyticOrderNatAt A.F z=analyticOrderNatAt B.F z:=
      hWA.symm.trans ((actual_boundary_physical_weight_unique hd hp hσ hy WA WB).symm.trans hWB)
    have hAf:analyticOrderAt A.F z≠⊤:=
      TauCeti.analyticOrderAt_ne_top_of_forall_ne_zero A.rpos (fun w hw hne hzero=>hne (A.sole w (ball_subset_closedBall hw) hzero))
    have hBf:analyticOrderAt B.F z≠⊤:=
      TauCeti.analyticOrderAt_ne_top_of_forall_ne_zero B.rpos (fun w hw hne hzero=>hne (B.sole w (ball_subset_closedBall hw) hzero))
    exact actual_equal_order_scalar_unit (A.ana z (mem_closedBall_self A.rpos.le)) (B.ana z (mem_closedBall_self B.rpos.le))
      hAf ((Nat.cast_analyticOrderNatAt hAf).symm.trans ((congrArg (fun k:ℕ=>(k:ℕ∞)) hOrder).trans (Nat.cast_analyticOrderNatAt hBf)))
  · exact False.elim (Set.disjoint_left.1 disjoint_interior_frontier (hInt _ (Classical.choice WB)) hy)
  · exact False.elim (Set.disjoint_left.1 disjoint_interior_frontier (hInt _ (Classical.choice WA)) hy')
  · exact actual_attracting_residual_unit hd (Classical.choice WA) (Classical.choice WB)

theorem actual_global_linked_good_weights
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    (σ:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(a:ℂ)(hFrames:FixedCenterFrameProvider d n a)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)(hY0:(0:ℂ)∈Y)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1):
    let G:=modelFirstGraph (GlobalLinkedGraph d (n+1) a Y) Y
    let y₀:Y:=⟨0,hY0⟩
    (∀y z,z∈Fiber G y→∃A:FixedResidual G y z,GlobalGood d n σ y z A)∧
    (∀y z,z∈Fiber G y→∀A B:FixedResidual G y z,GlobalGood d n σ y z A→GlobalGood d n σ y z B→
      ∃v:ℂ→ℂ,AnalyticAt ℂ v z∧v z≠0∧B.F=ᶠ[𝓝 z]fun t=>v t*A.F t)∧
    (∀c∈Fiber G y₀,∃A:FixedResidual G y₀ c,GlobalGood d n σ y₀ c A∧analyticOrderNatAt A.F c=d-1):=by
  dsimp only
  let Γ:=GlobalLinkedGraph d (n+1) a Y
  let G:=modelFirstGraph Γ Y
  let y₀:Y:=⟨0,hY0⟩
  have hΓ:=actual_global_linked_graph_compact hd (by omega:2≤n+1) σ hσ a hFrames hY hYM hClass
  have hG:IsCompact G:=actual_model_first_graph_compact hΓ (fun q hq=>hq.1)
  have hZeroInt:(0:ℂ)∈interior (multibrotSet d):=
    attracting_mem_interior_multibrotSet hd ⟨1,0,⟨by omega,by simp[criticalOrbit,orbitPoint,criticalIter,zero_pow (by omega:d≠0)]⟩,
      by simp[cycleMultiplier,orbitPoint,zero_pow (by omega:d-1≠0)]⟩
  have hB0 {y:Y}(hy:y.val∈frontier (multibrotSet d)):y.val≠0:=by
    intro he
    exact Set.disjoint_left.1 disjoint_interior_frontier (he.symm ▸ hZeroInt) hy
  have hBWeight (y:Y)(z:ℂ)(hz:z∈Fiber G y)(hy:y.val∈frontier (multibrotSet d)):
      ∃W:BoundaryPhysicalWeight d n σ z y.val,AnalyticAt ℂ (W.scalar.eval∘W.q) z∧
        (W.scalar.eval∘W.q) z=0∧
        ∀ᶠ c in 𝓝 z,(W.scalar.eval∘W.q) c=0↔c∈Fiber G y:=by
    obtain ⟨W,hA,hZero,hClass'⟩:=actual_global_linked_boundary_weight hd hp σ a hσ hFrames
      hY hYM hClass (hB0 hy) hy hz
    exact ⟨W,hA,hZero,hClass'.mono (fun _ h=>h.symm)⟩
  have hAFixed (y:Y)(z:ℂ)(hz:z∈Fiber G y)
      (hAtt:∃w:ℂ,criticalIter d y.val w=w∧‖(d:ℂ)*w^(d-1)‖<1):
      ∃A:FixedResidual G y z,Nonempty (AttractingResidual d (n+1) y.val z A.F)∧
        (y.val=0→analyticOrderNatAt A.F z=d-1):=by
    obtain ⟨w,hw,hwa⟩:=hAtt
    exact actual_global_linked_attracting_fixed hd hp σ hσ a hFrames hY hYM hClass hz hw hwa
  have hLoc (y:Y):∀z∈Fiber G y,∃f:ℂ→ℂ,AnalyticAt ℂ f z∧∀ᶠ w in 𝓝 z,f w=0↔w∈Fiber G y:=by
    intro z hz
    rcases hClass y.val y.property with hy|hy
    · obtain ⟨W,hA,hZ,hEq⟩:=hBWeight y z hz hy
      exact ⟨W.scalar.eval∘W.q,hA,hEq⟩
    · obtain ⟨A,hA,hZ⟩:=hAFixed y z hz hy
      exact ⟨A.F,A.ana z (mem_closedBall_self A.rpos.le),
        (Filter.eventually_mem_set.mpr (closedBall_mem_nhds _ A.rpos)).mono fun w hw=>A.valid w hw⟩
  refine ⟨?_,fun y z hz A B hA hB=>actual_globalGood_unit hd hp hσ A B hA hB,?_⟩
  · intro y z hz
    rcases hClass y.val y.property with hy|hy
    · obtain ⟨W,hA,hZero,hEq⟩:=hBWeight y z hz hy
      have hNon:¬∀ᶠ w in 𝓝 z,(W.scalar.eval∘W.q) w=0:=
        (actual_compact_local_analytic_fiber_nonidentity (actual_compact_graph_fiber G hG y) (hLoc y)).2
          z hz _ hEq
      obtain ⟨A,hF⟩:=actual_fixed_residual_of_attracting_germ hA hZero hNon hEq
      exact ⟨A,Or.inl ⟨hy,W,by rw[hF];rfl⟩⟩
    · obtain ⟨A,hA,hZ⟩:=hAFixed y z hz hy
      exact ⟨A,Or.inr hA⟩
  · intro c hc
    have hAtt:∃w:ℂ,criticalIter d y₀.val w=w∧‖(d:ℂ)*w^(d-1)‖<1:=
      ⟨0,by simp[y₀,criticalIter,zero_pow (by omega:d≠0)],by simp[y₀,zero_pow (by omega:d-1≠0)]⟩
    obtain ⟨A,hA,hW⟩:=hAFixed y₀ c hc hAtt
    exact ⟨A,Or.inr hA,hW rfl⟩


end GeneralMultibrot.ActualPrimitiveGlobalLinkedGoodWeights
