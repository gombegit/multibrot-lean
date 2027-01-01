/- The literal actual compact eligible corridor, with canonical fixed
scalars and finite-sample moving comparison. The center weight is
d−1, yielding the degree-only (d−1)^2 upper count. -/
module
public import GeneralMultibrot.ActualPrimitiveHeterogeneousActualGoodWeights
public import GeneralMultibrot.ActualPrimitiveHeterogeneousAttractingMovingWeights
public import GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
public import GeneralMultibrot.ActualPrimitiveWeightedLinkedModelCensusVariableRadius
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
open GeneralMultibrot.ActualPrimitiveWeightedLinkedModelCensusVariableRadius
open GeneralMultibrot.ActualPrimitiveSequentialWeightedBracketing
open GeneralMultibrot.ActualPrimitiveWeakCopyCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
open GeneralMultibrot.ActualPrimitiveGenericModelRoomStrictEligible
open GeneralMultibrot.ActualPrimitiveBoundaryScalarPhysicalFiber
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveCenterRadius
open Polynomial
open GeneralMultibrot.ActualPrimitiveHeterogeneousActualGoodWeights
open GeneralMultibrot.ActualPrimitiveHeterogeneousAttractingMovingWeights
open GeneralMultibrot.ActualPrimitiveAttractingResidualGerm
namespace GeneralMultibrot.ActualPrimitiveHeterogeneousBoundaryOnlyMovingCensus
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_heterogeneous_boundary_only_moving_census
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {I:Type*}[Finite I](S:I→RoomEntry)
    {b B C ρ:ℝ}(hFactory:CopyLinkedFrameFactory hd b B C ρ)
    (σ:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(L:ℝ)
    (a:ℂ)(ha:IsCenter d a (n+1))(Copy:PrimitiveCopyMember (p:=n+1) hd a)
    {Y:Set ℂ}(hY:IsCompact Y)(hYc:IsPreconnected Y)(hY0:(0:ℂ)∈Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    (hCover:∀T:CorridorFrame d Y b B C ρ,∃i,ModelRoomFits T.L (S i).X (S i).Up (S i).cap)
    (hCap:∀i,(S i).cap/2<L)
    (haL:‖(normalizedCriticalPolynomial d n σ).eval a‖<L)
    (hU:IsOpen (domain (normalizedCriticalPolynomial d n σ) L a)):
    let Γ:=roomAtlasGraph d n S σ a L Y
    let G:=modelFirstGraph Γ Y
    let y₀:Y:=⟨0,hY0⟩
    ∀      (hLower:∀m:Y→ℂ→ℕ,
        (∀y z,z∈Fiber G y→∀A:FixedResidual G y z,ActualRoomGood d n σ y z A→analyticOrderNatAt A.F z=m y z)→
        ∀y z,z∈Fiber G y→y.val∈frontier (multibrotSet d)→∀u:ℕ→Y,Tendsto u atTop (𝓝 y)→
          ∃φ:ℕ→ℕ,StrictMono φ∧∃r>0,∃f:ℂ→ℂ,∃F:ℕ→ℂ→ℂ,
            AnalyticOnNhd ℂ f (closedBall z r)∧
            (∀w∈closedBall z r,f w=0→w=z)∧analyticOrderNatAt f z=m y z∧
            TendstoUniformlyOn F f atTop (closedBall z r)∧
            ∀ᶠ j in atTop,AnalyticOnNhd ℂ (F j) (closedBall z r)∧
              ∀w∈closedBall z r,F j w=0→w∈Fiber G (u (φ j))∧
                analyticOrderNatAt (F j) w=m (u (φ j)) w)
      (hUpper:∀m:Y→ℂ→ℕ,
        (∀y z,z∈Fiber G y→∀A:FixedResidual G y z,ActualRoomGood d n σ y z A→analyticOrderNatAt A.F z=m y z)→
        ∀y z,z∈Fiber G y→y.val∈frontier (multibrotSet d)→∀u:ℕ→Y,Tendsto u atTop (𝓝 y)→
          ∀N:ℕ,∀w:ℕ→Fin N→ℂ,(∀i,Tendsto (fun j=>w j i) atTop (𝓝 z))→
          (∀j,Function.Injective (w j))→(∀j i,w j i∈Fiber G (u j))→
          ∃φ:ℕ→ℕ,StrictMono φ∧∃r>0,∃f:ℂ→ℂ,∃F:ℕ→ℂ→ℂ,
            AnalyticOnNhd ℂ f (closedBall z r)∧
            (∀x∈closedBall z r,f x=0→x=z)∧analyticOrderNatAt f z=m y z∧
            TendstoUniformlyOn F f atTop (closedBall z r)∧
            ∀ᶠ j in atTop,AnalyticOnNhd ℂ (F j) (closedBall z r)∧
              ∀i,analyticOrderNatAt (F j) (w (φ j) i)=m (u (φ j)) (w (φ j) i)),
    ∃m:Y→ℂ→ℕ,
      (∀y z,z∈Fiber G y→∀A:FixedResidual G y z,ActualRoomGood d n σ y z A→analyticOrderNatAt A.F z=m y z)∧
      ∀y:Y,(Fiber G y).Finite∧(Fiber G y).ncard≤(d-1)^2∧
      (∑ᶠ c∈Fiber G y,m y c)≤(d-1)^2:=by
  dsimp only
  intro hBL hBU
  let Γ:=roomAtlasGraph d n S σ a L Y
  let G:=modelFirstGraph Γ Y
  let y₀:Y:=⟨0,hY0⟩
  letI:PreconnectedSpace Y:=isPreconnected_iff_preconnectedSpace.1 hYc
  obtain ⟨hΓ,hStrict⟩:=actual_heterogeneous_room_atlas_union hd hp S hFactory hY hYM hClass hCover σ a hσ Copy L hCap haL
  have hG:IsCompact G:=actual_model_first_graph_compact hΓ (by
    intro q hq
    obtain ⟨i,hi⟩:=mem_iUnion.1 hq
    exact hi.1.1)
  obtain ⟨hLocal,hUnit,hCenter⟩:=actual_heterogeneous_room_good_weights hd hp S hFactory σ hσ a L Copy
    hY hYM hY0 hClass hCover hCap haL hU
  obtain ⟨m,hPos,hOrd⟩:=actual_fixed_label_multiplicity (ActualRoomGood d n σ) hLocal hUnit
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
      obtain ⟨i,hI,hYi⟩:=hStrict z y.val hz
      obtain ⟨w,hw,hwa⟩:=hy
      exact actual_heterogeneous_attracting_moving_weights hd hp S σ hσ a L hU hYM i hYi hI hw hwa m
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
    · exact hBL m hOrd y z hz hy u hu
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
    · exact hBU m hOrd y z hz hy u hu N w hw hInj hMem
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
      change (c,0)∈Γ at hc
      obtain ⟨i,hi⟩:=mem_iUnion.1 hc
      exact actual_zero_model_eligible_center_linked hd (S i).X σ (S i).cap (S i).Up a Y hi.1
  have hWeight:∀c∈Fiber G y₀,m y₀ c=d-1:=by
    intro c hc
    obtain ⟨A,hA,hOrd0⟩:=hCenter c hc
    exact (hOrd y₀ c hc A hA).symm.trans hOrd0
  exact ⟨m,hOrd,actual_weighted_linked_model_census_variable_radius hd ha hG y₀ hLoc hCenterLinked hWeight hPos⟩
end GeneralMultibrot.ActualPrimitiveHeterogeneousBoundaryOnlyMovingCensus
