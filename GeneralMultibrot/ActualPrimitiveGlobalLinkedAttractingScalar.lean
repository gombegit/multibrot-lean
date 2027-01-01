/- Global genuine linked graph, attracting model labels including
zero. Local chart equality is transported on a true product
neighborhood; the actual physical multiplier germ is unchanged. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedChartsExist
public import GeneralMultibrot.ActualPrimitiveEligibleAttractingScalarAllFull
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGraph
open GeneralMultibrot.ActualPrimitiveGlobalLinkedChartsExist
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveEligibleAttractingScalarAllFull
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
namespace GeneralMultibrot.ActualPrimitiveGlobalLinkedAttractingScalar
set_option autoImplicit false
set_option maxHeartbeats 4200000
theorem actual_global_linked_attracting_local_scalar
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    (σ:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(a:ℂ)(hFrames:FixedCenterFrameProvider d n a)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {c₀ y w:ℂ}(hΓ:(c₀,y)∈GlobalLinkedGraph d (n+1) a Y)
    (hw:criticalIter d y w=w)(hAtt:‖(d:ℂ)*w^(d-1)‖<1):
    ∃M «λ» x ζ:ℂ→ℂ,AnalyticAt ℂ M c₀∧AnalyticAt ℂ «λ» y∧M c₀=«λ» y∧
      AnalyticAt ℂ x c₀∧AnalyticAt ℂ ζ y∧
      (∀ᶠ c in 𝓝 c₀,PeriodicPointOfPeriod d c (x c) (n+1)∧
        M c=cycleMultiplier d c (x c) (n+1)∧‖M c‖<1)∧
      (∀ᶠ t in 𝓝 y,PeriodicPointOfPeriod d t (ζ t) 1∧
        «λ» t=cycleMultiplier d t (ζ t) 1∧‖«λ» t‖<1)∧
      (¬∀ᶠ c in 𝓝 c₀,M c-«λ» y=0)∧
      (∀ᶠ t in (𝓝 y)×ˢ𝓝 c₀,t.1∈Y→
        ((t.2,t.1)∈GlobalLinkedGraph d (n+1) a Y↔M t.2-«λ» t.1=0))∧
      (y=0→analyticOrderAt (fun c=>M c-«λ» y) c₀=(d-1:ℕ)):=by
  obtain ⟨g,hg,K,U,X,Up,L,hUp,hStrict,hLocal,hGerm⟩:=
    actual_global_linked_graph_member_strict_chart hd hp σ hσ a hFrames hY hYM hClass hΓ
  obtain ⟨M,«λ»,x,ζ,hM,hLambdaArg,hVal,hx,hζ,hP,hModel,hNon,hClass',hCenter⟩:=
    actual_eligible_attracting_local_scalar_all_full hd hp X σ hσ L Up hUp a hYM hLocal hStrict hw hAtt
  refine ⟨M,«λ»,x,ζ,hM,hLambdaArg,hVal,hx,hζ,hP,hModel,hNon,?_,hCenter⟩
  have hSwap:Tendsto (fun q:ℂ × ℂ=>(q.2,q.1)) ((𝓝 y)×ˢ𝓝 c₀) (𝓝 (c₀,y)):=by
    rw[nhds_prod_eq]
    exact tendsto_snd.prodMk tendsto_fst
  filter_upwards[hClass',hSwap.eventually hGerm] with q hq hEq hqy
  exact hEq.trans (hq hqy)

end GeneralMultibrot.ActualPrimitiveGlobalLinkedAttractingScalar
