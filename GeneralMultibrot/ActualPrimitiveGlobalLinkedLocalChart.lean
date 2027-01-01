/- Actual global linked graph and the existing local scalar chart have
the SAME germ at any genuine strict chart point. The global->local
direction first uses compactness plus same-core uniqueness to force
all nearby actual graph cores into the chart target. It then
constructs the actual selected chart return from invariance, and
transports the same physical hybrid label by exact core equality.
No claim of tuning injectivity, own-copy membership, or MLC is needed.
The local->global direction is literal witness restriction.

Jaswal, The size of primitive copies of the Multibrot sets and local
connectivity, DOI 10.5281/zenodo.25428419, Lemma 4.2. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedGraphUpperCore
public import GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
public import GeneralMultibrot.ActualPrimitiveWeakActualConnectedReturn
public import GeneralMultibrot.ActualPrimitiveOOOpen
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGraph GeneralMultibrot.ActualPrimitiveGlobalLinkedGraphUpperCore
open GeneralMultibrot.ActualPrimitiveMarkedSameCoreFromHybrid
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph GeneralMultibrot.ActualPrimitiveWeakActualConnectedReturn
open GeneralMultibrot.ActualPrimitiveWeakModelChart GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry GeneralMultibrot.ActualPrimitiveOOOpen
open GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
namespace GeneralMultibrot.ActualPrimitiveGlobalLinkedLocalChart
set_option autoImplicit false
set_option maxHeartbeats 4800000

theorem actual_local_eligible_graph_in_global {d n:ℕ}{g:ℂ→ℂ}{K U:Set ℂ}
    (X:ModelChart g K U)(σ:ℂ)(L:ℝ)(Up:Set ℂ)(a:ℂ)(Y:Set ℂ):
    ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y⊆GlobalLinkedGraph d (n+1) a Y:=by
  intro q hq
  obtain ⟨hy,_,W,R,_,_,hc,hSep,hLink,J,β,hJ,hJ0,hImg,O,hO,hKO,hConj,hAE⟩:=hq
  exact ⟨hy,hc,R,hSep,hLink,J,β,hJ,hJ0,hImg,O,hO,hKO,hConj,hAE⟩

theorem actual_global_witness_in_strict_fitted_chart {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {g:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart g K U)(σ:ℂ)(L:ℝ)(Up:Set ℂ)(a:ℂ)
    {Y:Set ℂ}(hYM:Y⊆multibrotSet d){q:ℂ × ℂ}
    (hq:q∈GlobalLinkedGraph d (n+1) a Y)
    (hStrict:q.1∈X.openClass d (n+1) (coeffScale d n σ) L Up a)
    (R:MarkedReturnData d (n+1) q.1)(hR:GlobalLinkedWitness (a:=a) q R)
    (hFit:(fun z:ℂ=>coeffScale d n σ q.1*z) ''littleFill R.L⊆X.Q):
    q∈ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y:=by
  let A:=coeffScale d n σ
  obtain ⟨W⟩:=actual_model_chart_weak_of_closure hd hp X A
    (coeff_scale_continuous d n σ) L Up (subset_closure hStrict)
  obtain ⟨hSep,hLink,J,β,hJ,hJ0,hImg,O,hO,hKO,hConj,hAE⟩:=hR
  let Kphys:=littleFill R.L
  let C:=(fun z:ℂ=>A q.1*z) ''Kphys
  have hGeom:=actual_little_fill_geometry hd (by omega:0<n+1) R.L
    R.component R.bounded R.full R.skip R.zero
  have hCc:IsPreconnected C:=hGeom.2.1.image _ (continuous_const.mul continuous_id).continuousOn
  have hC0:(0:ℂ)∈C:=⟨0,R.zero,by simp⟩
  have hInv:MapsTo (normalizedReturn d (n+1) A q.1) C C:=by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨((criticalIter d q.1)^[n+1]) z,littleFill_return_invariant R.L hz,?_⟩
    unfold normalizedReturn
    rw[show A q.1*z/A q.1=z by field_simp[W.scale]]
  obtain ⟨R',hRU,hRV,hMc,hPh,hLinked⟩:=actual_weak_connected_core_gives_true_linked_return
    hd (by omega:0<n+1) X A W hCc hC0 hFit hInv
  have hSame:=actual_same_marked_core_from_one_hybrid hd (by omega:0<n+1) hq.2.1
    (hYM hq.1) R R' J hImg hO hKO hConj
  exact ⟨hq.1,subset_closure hStrict,W,R',hRU,hRV,hMc,hPh,hLinked,J,β,hJ,hJ0,
    hSame ▸ hImg,O,hO,hSame ▸ hKO,hConj,hSame ▸ hAE⟩

theorem actual_global_linked_graph_local_chart_germ {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    (σ:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(a:ℂ)(hFrames:FixedCenterFrameProvider d n a)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {g:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart g K U)(L:ℝ)(Up:Set ℂ)
    (hUp:IsCompact (closure Up))
    {q₀:ℂ × ℂ}(hq₀:q₀∈GlobalLinkedGraph d (n+1) a Y)
    (hStrict:q₀.1∈X.openClass d (n+1) (coeffScale d n σ) L Up a)
    (R₀:MarkedReturnData d (n+1) q₀.1)
    (hFit:(fun z:ℂ=>coeffScale d n σ q₀.1*z) ''littleFill R₀.L⊆X.Q):
    ∀ᶠ q in 𝓝 q₀,q∈GlobalLinkedGraph d (n+1) a Y↔
      q∈ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y:=by
  have hOpen:=actual_model_openClass_isOpen X d (n+1) (coeffScale d n σ)
    (coeff_scale_continuous d n σ) L Up hUp a
  have hOO:∀ᶠ q in 𝓝 q₀,q.1∈X.openClass d (n+1) (coeffScale d n σ) L Up a:=
    continuous_fst.continuousAt.tendsto.eventually (hOpen.mem_nhds hStrict)
  have hUpper:=actual_global_linked_core_upper_local hd (by omega:2≤n+1) σ hσ a hFrames hY hYM hClass hq₀ R₀ X.Qopen hFit
  filter_upwards[hOO,hUpper] with q hqOO hLocal
  constructor
  · intro hq
    obtain ⟨hy,hMc,R,hR⟩:=hq
    exact actual_global_witness_in_strict_fitted_chart hd hp X σ L Up a hYM
      ⟨hy,hMc,R,hR⟩ hqOO R hR (hLocal ⟨hy,hMc,R,hR⟩ R hR)
  · exact fun hq=>actual_local_eligible_graph_in_global X σ L Up a Y hq

end GeneralMultibrot.ActualPrimitiveGlobalLinkedLocalChart
