/- Exact local scalar on the WHOLE heterogeneous finite atlas graph
at any attracting fixed-model point, including model zero. The
actual graph point has one strict chart from coverage; the lower
implication uses that chart, and the upper implication is valid for
every other chart by uniqueness of the original attracting return
multiplier. -/
module
public import GeneralMultibrot.ActualPrimitiveEligibleAttractingScalarAllFull
public import GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveEligibleAttractingScalarAllFull
open GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
open GeneralMultibrot.ActualPrimitiveHyperbolicGraphMultiplier
open GeneralMultibrot.ActualPrimitiveOOOpen
open GeneralMultibrot.ActualPrimitiveWeakModelChart GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveParameterDomain
namespace GeneralMultibrot.ActualPrimitiveHeterogeneousAttractingScalarAll
set_option maxHeartbeats 2800000

theorem actual_heterogeneous_attracting_local_scalar_all
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {I:Type*}(S:I→RoomEntry)(σ:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(a:ℂ)(L:ℝ)
    (hDomain:IsOpen (domain (normalizedCriticalPolynomial d n σ) L a))
    {Y:Set ℂ}(hYM:Y⊆multibrotSet d){c₀ y w:ℂ}
    (i:I)(hΓ:(c₀,y)∈ActualEligibleGraph (d:=d) (n:=n) (S i).X σ (S i).cap (S i).Up a Y)
    (hStrict:c₀∈roomOO d n (S i) σ a L)
    (hw:criticalIter d y w=w)(hAtt:‖(d:ℂ)*w^(d-1)‖<1):
    ∃M «λ» x ζ:ℂ→ℂ,AnalyticAt ℂ M c₀∧AnalyticAt ℂ «λ» y∧M c₀=«λ» y∧
      AnalyticAt ℂ x c₀∧AnalyticAt ℂ ζ y∧
      (∀ᶠ c in 𝓝 c₀,PeriodicPointOfPeriod d c (x c) (n+1)∧
        M c=cycleMultiplier d c (x c) (n+1)∧‖M c‖<1)∧
      (∀ᶠ t in 𝓝 y,PeriodicPointOfPeriod d t (ζ t) 1∧
        «λ» t=cycleMultiplier d t (ζ t) 1∧‖«λ» t‖<1)∧
      (¬∀ᶠ c in 𝓝 c₀,M c-«λ» y=0)∧
      (∀ᶠ t in (𝓝 y)×ˢ𝓝 c₀,t.1∈Y→
        ((t.2,t.1)∈roomAtlasGraph d n S σ a L Y↔M t.2-«λ» t.1=0))∧
      (y=0→analyticOrderAt (fun c=>M c-«λ» y) c₀=(d-1:ℕ)):=by
  obtain ⟨M,«λ»,x,ζ,hM,hLambdaArg,hVal,hx,hζ,hP,hModel,hNontriv,hLocal,hCenter⟩:=
    actual_eligible_attracting_local_scalar_all_full hd hp (S i).X σ hσ (S i).cap (S i).Up
      (S i).upCompact a hYM hΓ hStrict.1 hw hAtt
  have hOpen:IsOpen (roomOO d n (S i) σ a L):=
    (actual_model_openClass_isOpen (S i).X d (n+1) (coeffScale d n σ)
      (coeff_scale_continuous d n σ) (S i).cap (S i).Up (S i).upCompact a).inter hDomain
  refine ⟨M,«λ»,x,ζ,hM,hLambdaArg,hVal,hx,hζ,hP,hModel,hNontriv,?_,hCenter⟩
  filter_upwards[hLocal,tendsto_snd.eventually (hOpen.mem_nhds hStrict),
    tendsto_snd.eventually hP,tendsto_fst.eventually hModel] with t ht hRoom hPhys hMod hY
  constructor
  · intro hA
    obtain ⟨j,hj⟩:=mem_iUnion.1 hA
    have hΓj:(t.2,t.1)∈ActualEligibleGraph (d:=d) (n:=n) (S j).X σ (S j).cap (S j).Up a Y:=hj.1
    have hFix:criticalIter d t.1 (ζ t.1)=ζ t.1:=by simpa [orbitPoint] using hMod.1.2
    have hAtt:‖(d:ℂ)*(ζ t.1)^(d-1)‖<1:=by
      rw[←cycleMultiplier_one,←hMod.2.1]
      exact hMod.2.2
    have hAttP:‖deriv ((criticalIter d t.2)^[n+1]) (x t.2)‖<1:=by
      rw[deriv_iterate_eq_cycleMultiplier,←hPhys.2.1]
      exact hPhys.2.2
    have hE:=actual_eligible_hyperbolic_multiplier_eq hd (S j).X σ (S j).cap (S j).Up a t.2
      hΓj hFix hAtt hPhys.1.2 hAttP
    rw[deriv_iterate_eq_cycleMultiplier,←hPhys.2.1,←cycleMultiplier_one,←hMod.2.1] at hE
    exact sub_eq_zero.2 hE
  · intro hz
    have hΓi:=(ht hY).2 hz
    exact mem_iUnion.2 ⟨i,hΓi,subset_closure hRoom⟩
end GeneralMultibrot.ActualPrimitiveHeterogeneousAttractingScalarAll
