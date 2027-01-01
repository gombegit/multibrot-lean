/- Actual fixed-residual datum on the model-first heterogeneous
atlas graph, using the strict chart coverage already established.
At a center the exact local weight d−1 is preserved. -/
module
public import GeneralMultibrot.ActualPrimitiveAttractingResidualGerm
public import GeneralMultibrot.ActualPrimitiveEligibleGraphCenterFiber
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
open GeneralMultibrot.ActualPrimitiveHeterogeneousAttractingScalarAll
open GeneralMultibrot.ActualPrimitiveAttractingResidualGerm
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveRawResidualMultiplicity
open GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
open GeneralMultibrot.ActualPrimitiveEligibleGraphCenterFiber
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph (ActualEligibleGraph)
namespace GeneralMultibrot.ActualPrimitiveHeterogeneousAttractingFixedResidual
set_option maxHeartbeats 3000000

theorem actual_heterogeneous_attracting_fixed_residual
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {I:Type*}(S:I→RoomEntry)(σ:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(a:ℂ)(L:ℝ)
    (hDomain:IsOpen (domain (normalizedCriticalPolynomial d n σ) L a))
    {Y:Set ℂ}(hYM:Y⊆multibrotSet d){c₀:ℂ}{y:Y}{w:ℂ}
    (i:I)(hΓ:(c₀,y.val)∈ActualEligibleGraph (d:=d) (n:=n) (S i).X σ (S i).cap (S i).Up a Y)
    (hStrict:c₀∈roomOO d n (S i) σ a L)
    (hw:criticalIter d y.val w=w)(hAtt:‖(d:ℂ)*w^(d-1)‖<1):
    let G:=modelFirstGraph (roomAtlasGraph d n S σ a L Y) Y
    ∃A:FixedResidual G y c₀,Nonempty (AttractingResidual d (n+1) y.val c₀ A.F)∧
      (y.val=0→analyticOrderNatAt A.F c₀=d-1):=by
  dsimp only
  let G:=modelFirstGraph (roomAtlasGraph d n S σ a L Y) Y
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
  refine ⟨A,⟨⟨M,«λ»,x,ζ,hP,hMd,?_⟩⟩,?_⟩
  · rw[hA]
  · intro hy
    rw[hA]
    change (analyticOrderAt f c₀).toNat=d-1
    rw[hCenter hy]
    simp [ENat.toNat_sub (show (1 : ENat) ≠ ⊤ by simp)]
end GeneralMultibrot.ActualPrimitiveHeterogeneousAttractingFixedResidual
