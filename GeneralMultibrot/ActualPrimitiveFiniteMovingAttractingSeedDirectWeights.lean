/- Simultaneous eventual canonical-seed weight comparison on all
finitely many moving attracting branches. The actual common
normalized parameter family is used at their own moving roots,
not just at the boundary-limit parameter. -/
module
public import GeneralMultibrot.ActualPrimitiveAttractingSeedDirectComparison
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveFiniteAttractingCanonicalSeedWeights
open GeneralMultibrot.ActualPrimitiveAttractingSeedDirectComparison
open GeneralMultibrot.ActualPrimitiveAttractingResidualGerm
open GeneralMultibrot.ActualPrimitiveRawResidualMultiplicity
namespace GeneralMultibrot.ActualPrimitiveFiniteMovingAttractingSeedDirectWeights
set_option maxHeartbeats 2200000

theorem actual_finite_moving_attracting_seed_direct_weights
    {I:Type*}[Finite I]{d p:ℕ}(hd:2≤d)(hp:0<p)
    {V O:Set ℂ}{c₀:ℂ}{A:ℂ→ℂ}{q:ℂ→Tan d V}(hq:AnalyticAt ℂ q c₀)
    (hRet:∀ᶠ t in 𝓝 c₀,EqOn (fn (q t)) (normalizedReturn d p A t) (closure V))
    (hScale:∀ᶠ t in 𝓝 c₀,A t≠0)
    {labels w:ℕ→ℂ}(hy:∀j,labels j∈multibrotSet d)
    (hw:∀j,criticalIter d (labels j) (w j)=w j)
    (hAtt:∀j,‖(d:ℂ)*(w j)^(d-1)‖<1)
    (c:I→ℕ→ℂ)(hc:∀i,Tendsto (c i) atTop (𝓝 c₀))
    {m:I→ℕ→ℕ}
    (hDirect:∀ᶠ j in atTop,∀i:I,∃f:ℂ→ℂ,
      Nonempty (AttractingResidual d p (labels j) (c i j) f)∧
      analyticOrderNatAt f (c i j)=m i j):
    ∀ᶠ j in atTop,∀i:I,∀F:Tan d V→ℂ,
      AttractingSeedWitness (O:=O) (labels j) (w j) (q (c i j)) F→
      analyticOrderNatAt (F∘q) (c i j)=m i j:=by
  classical
  letI:Fintype I:=Fintype.ofFinite I
  have hGerm(i:I):∀ᶠ j in atTop,ContinuousAt q (c i j)∧
      (∀ᶠ t in 𝓝 (c i j),EqOn (fn (q t)) (normalizedReturn d p A t) (closure V))∧
      (∀ᶠ t in 𝓝 (c i j),A t≠0):=by
    filter_upwards[(hc i).eventually hq.eventually_continuousAt,
      (hc i).eventually (eventually_eventually_nhds.2 hRet),
      (hc i).eventually (eventually_eventually_nhds.2 hScale)] with j ha hr hs
    exact ⟨ha,hr,hs⟩
  have hAll:∀ᶠ j in atTop,∀i,ContinuousAt q (c i j)∧
      (∀ᶠ t in 𝓝 (c i j),EqOn (fn (q t)) (normalizedReturn d p A t) (closure V))∧
      (∀ᶠ t in 𝓝 (c i j),A t≠0):=eventually_all.2 hGerm
  filter_upwards[hAll,hDirect] with j hj hD i F hWitness
  obtain ⟨f,⟨hA⟩,hW⟩:=hD i
  exact (actual_attracting_seed_direct_weight hd hp (hy j) (hw j) (hAtt j)
    (hj i).1 (hj i).2.1 (hj i).2.2 hWitness hA).trans hW

end GeneralMultibrot.ActualPrimitiveFiniteMovingAttractingSeedDirectWeights
