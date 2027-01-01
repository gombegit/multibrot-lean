/- Actual fixed-residual datum on the model-first heterogeneous
atlas graph, using the strict chart coverage already established.
At a center the exact local weight d−1 is preserved. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
public import GeneralMultibrot.ActualPrimitiveAttractingResidualGerm
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedAttractingScalar
public import GeneralMultibrot.ActualPrimitiveEligibleGraphCenterFiber
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGraph
open GeneralMultibrot.ActualPrimitiveGlobalLinkedAttractingScalar
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveAttractingResidualGerm
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveRawResidualMultiplicity
open GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
open GeneralMultibrot.ActualPrimitiveEligibleGraphCenterFiber
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
namespace GeneralMultibrot.ActualPrimitiveGlobalLinkedAttractingFixed
set_option maxHeartbeats 3000000

theorem actual_global_linked_attracting_fixed
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    (σ:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(a:ℂ)(hFrames:FixedCenterFrameProvider d n a)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {c₀:ℂ}{y:Y}{w:ℂ}(hΓ:(c₀,y.val)∈GlobalLinkedGraph d (n+1) a Y)
    (hw:criticalIter d y.val w=w)(hAtt:‖(d:ℂ)*w^(d-1)‖<1):
    let G:=modelFirstGraph (GlobalLinkedGraph d (n+1) a Y) Y
    ∃A:FixedResidual G y c₀,Nonempty (AttractingResidual d (n+1) y.val c₀ A.F)∧
      (y.val=0→analyticOrderNatAt A.F c₀=d-1):=by
  dsimp only
  let G:=modelFirstGraph (GlobalLinkedGraph d (n+1) a Y) Y
  obtain ⟨M,«λ»,x,ζ,hM,hLambdaArg,hVal,hx,hζ,hP,hModel,hNon,hClass,hCenter⟩:=
    actual_global_linked_attracting_local_scalar hd hp σ hσ a hFrames hY hYM hClass hΓ hw hAtt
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
end GeneralMultibrot.ActualPrimitiveGlobalLinkedAttractingFixed
