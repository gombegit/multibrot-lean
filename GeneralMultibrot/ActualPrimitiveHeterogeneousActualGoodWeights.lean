/- The actual heterogeneous compact graph carries canonical fixed
weights at every model label (boundary or attracting, zero included).
No finite-fiber assumption enters the construction; local analyticity
and whole-fiber compactness rule out identically zero boundary germs. -/
module
public import GeneralMultibrot.ActualPrimitiveCompactLocalAnalyticFiberNonidentity
public import GeneralMultibrot.ActualPrimitiveHeterogeneousBoundaryWeightProvider
public import GeneralMultibrot.ActualPrimitiveHeterogeneousAttractingFixedResidual
public import GeneralMultibrot.ActualPrimitiveHeterogeneousRoomBracketingCensus
public import GeneralMultibrot.ActualPrimitiveSharedRestrictedResidualUnit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCompactLocalAnalyticFiberNonidentity
open GeneralMultibrot.ActualPrimitiveHeterogeneousBoundaryWeightProvider
open GeneralMultibrot.ActualPrimitiveHeterogeneousAttractingFixedResidual
open GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
open GeneralMultibrot.ActualPrimitiveGenericModelRoomStrictEligible
open GeneralMultibrot.ActualPrimitiveBoundaryScalarPhysicalFiber
open GeneralMultibrot.ActualPrimitiveBoundaryPhysicalWeight
open GeneralMultibrot.ActualPrimitiveAttractingResidualGerm
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
open GeneralMultibrot.ActualPrimitiveEligibleGraphCenterFiber
open GeneralMultibrot.ActualPrimitiveSharedRestrictedResidualUnit
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveParameterDomain
namespace GeneralMultibrot.ActualPrimitiveHeterogeneousActualGoodWeights
set_option maxHeartbeats 6500000

def ActualRoomGood {Y:Set ℂ}{G:Set (Y × ℂ)}(d n:ℕ)(σ:ℂ)
    (y:Y)(z:ℂ)(A:FixedResidual G y z):Prop:=
  (y.val∈frontier (multibrotSet d)∧∃W:BoundaryPhysicalWeight d n σ z y.val,
    W.weight=analyticOrderNatAt A.F z)∨Nonempty (AttractingResidual d (n+1) y.val z A.F)

theorem actual_roomGood_unit {d n:ℕ}(hd:2≤d)(hp:3≤n+1){σ:ℂ}
    (hσ:σ^(d-1)=(d:ℂ)^n){Y:Set ℂ}{G:Set (Y × ℂ)}{y:Y}{z:ℂ}
    (A B:FixedResidual G y z)(hA:ActualRoomGood d n σ y z A)(hB:ActualRoomGood d n σ y z B):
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

theorem actual_heterogeneous_room_good_weights
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1){I:Type*}[Finite I](S:I→RoomEntry)
    {b B C ρ:ℝ}(hFactory:CopyLinkedFrameFactory hd b B C ρ)
    (σ:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(a:ℂ)(L:ℝ)(Copy:PrimitiveCopyMember (p:=n+1) hd a)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)(hY0:(0:ℂ)∈Y)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    (hCover:∀T:CorridorFrame d Y b B C ρ,∃i,ModelRoomFits T.L (S i).X (S i).Up (S i).cap)
    (hCap:∀i,(S i).cap/2<L)(haL:‖(normalizedCriticalPolynomial d n σ).eval a‖<L)
    (hU:IsOpen (domain (normalizedCriticalPolynomial d n σ) L a)):
    let G:=modelFirstGraph (roomAtlasGraph d n S σ a L Y) Y
    let y₀:Y:=⟨0,hY0⟩
    (∀y z,z∈Fiber G y→∃A:FixedResidual G y z,ActualRoomGood d n σ y z A)∧
    (∀y z,z∈Fiber G y→∀A B:FixedResidual G y z,ActualRoomGood d n σ y z A→ActualRoomGood d n σ y z B→
      ∃v:ℂ→ℂ,AnalyticAt ℂ v z∧v z≠0∧B.F=ᶠ[𝓝 z]fun t=>v t*A.F t)∧
    (∀c∈Fiber G y₀,∃A:FixedResidual G y₀ c,ActualRoomGood d n σ y₀ c A∧analyticOrderNatAt A.F c=d-1):=by
  dsimp only
  let Γ:=roomAtlasGraph d n S σ a L Y
  let G:=modelFirstGraph Γ Y
  let y₀:Y:=⟨0,hY0⟩
  obtain ⟨hΓ,hStrict⟩:=actual_heterogeneous_room_atlas_union hd hp S hFactory hY hYM hClass hCover σ a hσ Copy L hCap haL
  have hG:IsCompact G:=actual_model_first_graph_compact hΓ (by
    intro q hq
    obtain ⟨i,hi⟩:=mem_iUnion.1 hq
    exact hi.1.1)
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
    obtain ⟨i,hI,hYi⟩:=hStrict z y.val hz
    obtain ⟨W,_,_,hA,hZero,hClass'⟩:=actual_heterogeneous_boundary_weight_provider hd hp S σ a L hσ Copy
      hY hYM hClass (hCap i) haL hU (hB0 hy) hy hI hYi
    exact ⟨W,hA,hZero,hClass'.mono (fun _ h=>h.symm)⟩
  have hAFixed (y:Y)(z:ℂ)(hz:z∈Fiber G y)
      (hAtt:∃w:ℂ,criticalIter d y.val w=w∧‖(d:ℂ)*w^(d-1)‖<1):
      ∃A:FixedResidual G y z,Nonempty (AttractingResidual d (n+1) y.val z A.F)∧
        (y.val=0→analyticOrderNatAt A.F z=d-1):=by
    obtain ⟨i,hI,hYi⟩:=hStrict z y.val hz
    obtain ⟨w,hw,hwa⟩:=hAtt
    exact actual_heterogeneous_attracting_fixed_residual hd hp S σ hσ a L hU hYM i hYi hI hw hwa
  have hLoc (y:Y):∀z∈Fiber G y,∃f:ℂ→ℂ,AnalyticAt ℂ f z∧∀ᶠ w in 𝓝 z,f w=0↔w∈Fiber G y:=by
    intro z hz
    rcases hClass y.val y.property with hy|hy
    · obtain ⟨W,hA,hZ,hEq⟩:=hBWeight y z hz hy
      exact ⟨W.scalar.eval∘W.q,hA,hEq⟩
    · obtain ⟨A,hA,hZ⟩:=hAFixed y z hz hy
      exact ⟨A.F,A.ana z (mem_closedBall_self A.rpos.le),
        (Filter.eventually_mem_set.mpr (closedBall_mem_nhds _ A.rpos)).mono fun w hw=>A.valid w hw⟩
  refine ⟨?_,fun y z hz A B hA hB=>actual_roomGood_unit hd hp hσ A B hA hB,?_⟩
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

end GeneralMultibrot.ActualPrimitiveHeterogeneousActualGoodWeights
