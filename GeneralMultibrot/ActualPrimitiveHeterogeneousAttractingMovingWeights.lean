/- True moving residual family and exact weights at ALL roots in a
fixed closed physical disk, including the coalescence of d−1
branches at a physical center. Only the direct actual attracting
multiplier germs occur here. -/
module
public import GeneralMultibrot.ActualPrimitiveHeterogeneousAttractingFixedResidual
public import GeneralMultibrot.ActualPrimitiveAttractingResidualNontrivial
public import GeneralMultibrot.ActualPrimitiveAttractingScalarMovingContinuity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
open GeneralMultibrot.ActualPrimitiveHeterogeneousAttractingScalarAll
open GeneralMultibrot.ActualPrimitiveAttractingResidualGerm
open GeneralMultibrot.ActualPrimitiveAttractingResidualNontrivial
open GeneralMultibrot.ActualPrimitiveAttractingScalarMovingContinuity
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveRawResidualMultiplicity
open GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
open GeneralMultibrot.ActualPrimitiveEligibleGraphCenterFiber
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph (ActualEligibleGraph)
namespace GeneralMultibrot.ActualPrimitiveHeterogeneousAttractingMovingWeights
set_option maxHeartbeats 4200000

theorem actual_heterogeneous_attracting_moving_weights
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {I:Type*}(S:I→RoomEntry)(σ:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(a:ℂ)(L:ℝ)
    (hDomain:IsOpen (domain (normalizedCriticalPolynomial d n σ) L a))
    {Y:Set ℂ}(hYM:Y⊆multibrotSet d){c₀:ℂ}{y:Y}{w:ℂ}
    (i:I)(hΓ:(c₀,y.val)∈ActualEligibleGraph (d:=d) (n:=n) (S i).X σ (S i).cap (S i).Up a Y)
    (hStrict:c₀∈roomOO d n (S i) σ a L)
    (hw:criticalIter d y.val w=w)(hAtt:‖(d:ℂ)*w^(d-1)‖<1)
    (m:Y→ℂ→ℕ):
    let G:=modelFirstGraph (roomAtlasGraph d n S σ a L Y) Y
    (∀v z,z∈Fiber G v→∀A:FixedResidual G v z,
      Nonempty (AttractingResidual d (n+1) v.val z A.F)→analyticOrderNatAt A.F z=m v z)→
    ∃A:FixedResidual G y c₀,Nonempty (AttractingResidual d (n+1) y.val c₀ A.F)∧
      ∀u:ℕ→Y,Tendsto u atTop (𝓝 y)→
      ∃r>0,r≤A.r∧∃F:ℕ→ℂ→ℂ,
        TendstoUniformlyOn F A.F atTop (closedBall c₀ r)∧
        ∀ᶠ j in atTop,AnalyticOnNhd ℂ (F j) (closedBall c₀ r)∧
          (∀z∈closedBall c₀ r,F j z=0↔z∈Fiber G (u j))∧
          ∀z∈closedBall c₀ r,z∈Fiber G (u j)→analyticOrderNatAt (F j) z=m (u j) z:=by
  dsimp only
  let G:=modelFirstGraph (roomAtlasGraph d n S σ a L Y) Y
  intro hWeight
  obtain ⟨M,«λ»,x,ζ,hM,hLambdaArg,hVal,hx,hζ,hP,hModel,hNon,hClass,hCenter⟩:=
    actual_heterogeneous_attracting_local_scalar_all hd hp S σ hσ a L hDomain hYM i hΓ hStrict hw hAtt
  let f:ℂ→ℂ:=fun c=>M c-«λ» y.val
  have hf:AnalyticAt ℂ f c₀:=hM.sub analyticAt_const
  have hZero:f c₀=0:=sub_eq_zero.2 hVal
  have hFixed:∀ᶠ c in 𝓝 c₀,f c=0↔c∈Fiber G y:=by
    have hT:Tendsto (fun c:ℂ=>(y.val,c)) (𝓝 c₀) ((𝓝 y.val)×ˢ𝓝 c₀):=
      tendsto_const_nhds.prodMk tendsto_id
    filter_upwards[hT.eventually hClass] with c hc
    exact (hc y.property).symm
  obtain ⟨A,hA⟩:=actual_fixed_residual_of_attracting_germ hf hZero hNon hFixed
  have hMd:=hModel.self_of_nhds
  have hGood:Nonempty (AttractingResidual d (n+1) y.val c₀ A.F):=
    ⟨⟨M,«λ»,x,ζ,hP,hMd,by rw[hA]⟩⟩
  refine ⟨A,hGood,?_⟩
  intro u hu
  obtain ⟨T,hT,U,hU,hTU⟩:=eventually_prod_iff.1 hClass
  obtain ⟨δ,hδ,hδP⟩:=Metric.mem_nhds_iff.1 (hU.and (hP.and hM.eventually_analyticAt))
  let r:=min A.r (δ/2)
  have hr:0<r:=lt_min A.rpos (half_pos hδ)
  have hR:r≤A.r:=min_le_left _ _
  have hRδ:r<δ:=(min_le_right _ _).trans_lt (half_lt_self hδ)
  let F(j:ℕ)(z:ℂ):ℂ:=M z-«λ» ((u j):ℂ)
  have hLambdaArgU:ContinuousAt (fun v:Y=>«λ» v.val) y:=hLambdaArg.continuousAt.comp continuous_subtype_val.continuousAt
  have hUniform:TendstoUniformlyOn F A.F atTop (closedBall c₀ r):=by
    rw[hA]
    exact actual_attracting_scalar_moving_uniform u hu M (fun v:Y=>«λ» v.val) hLambdaArgU _
  have hLabel:Tendsto (fun j=>(u j).val) atTop (𝓝 y.val):=continuous_subtype_val.continuousAt.tendsto.comp hu
  have hNear:∀ᶠ j in atTop,T (u j).val:=hLabel.eventually hT
  have hMnear:∀ᶠ j in atTop,PeriodicPointOfPeriod d (u j).val (ζ (u j).val) 1∧
        «λ» (u j).val=cycleMultiplier d (u j).val (ζ (u j).val) 1∧‖«λ» (u j).val‖<1:=
    hLabel.eventually hModel
  refine ⟨r,hr,hR,F,hUniform,?_⟩
  filter_upwards[hNear,hMnear] with j hj hjM
  have hValid:∀z∈ball c₀ δ,F j z=0↔z∈Fiber G (u j):=by
    intro z hz
    have he:=hTU hj (hδP hz).1
    exact (he (u j).property).symm
  have hF:AnalyticOnNhd ℂ (F j) (closedBall c₀ r):=fun z hz=>
    (hδP (closedBall_subset_ball hRδ hz)).2.2.sub analyticAt_const
  refine ⟨hF,fun z hz=>hValid z (closedBall_subset_ball hRδ hz),?_⟩
  intro z hz hzG
  have hzδ:z∈ball c₀ δ:=closedBall_subset_ball hRδ hz
  have hz0:F j z=0:=(hValid z hzδ).2 hzG
  have hAt:AttractingResidual d (n+1) (u j).val z (F j):=
    ⟨M,«λ»,x,ζ,(Filter.eventually_mem_set.mpr (isOpen_ball.mem_nhds hzδ)).mono (fun t ht=>(hδP ht).2.1),hjM,
      Eventually.of_forall (fun _=>rfl)⟩
  have hLocal:∀ᶠ t in 𝓝 z,F j t=0↔t∈Fiber G (u j):=
    (Filter.eventually_mem_set.mpr (isOpen_ball.mem_nhds hzδ)).mono fun t ht=>hValid t ht
  obtain ⟨B,hB⟩:=actual_fixed_residual_of_attracting_germ (hF z hz) hz0
    (actual_attracting_residual_nontrivial hd (by omega:0<n+1) hAt) hLocal
  have hBgood:Nonempty (AttractingResidual d (n+1) (u j).val z B.F):=by rw[hB];exact ⟨hAt⟩
  have hW:=hWeight (u j) z hzG B hBgood
  rwa[hB] at hW

end GeneralMultibrot.ActualPrimitiveHeterogeneousAttractingMovingWeights
