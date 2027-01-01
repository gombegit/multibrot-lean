/- Upper weighted bracket for finitely many real incoming roots with
boundary model labels different from the base. Select the canonical
chart only after all their corrected limits. Every prescribed
physical root order then agrees with the chosen scalar. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
public import GeneralMultibrot.ActualPrimitiveFiniteIncomingBranchesFromGlobalLinked
public import GeneralMultibrot.ActualPrimitiveFiniteBoundaryUpperEngine
public import GeneralMultibrot.ActualPrimitiveBoundaryBaseCanonicalTransfer
public import GeneralMultibrot.ActualPrimitiveFiniteAttractingCanonicalSeedWeightsEventually
public import GeneralMultibrot.ActualPrimitiveFiniteMovingAttractingSeedDirectWeights
public import GeneralMultibrot.ActualPrimitiveMovedPhysicalScalarDisc
public import GeneralMultibrot.ActualPrimitiveBoundaryNormalizedJet
@[expose] public section
noncomputable section
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveBoundaryNormalizedJet
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveFiniteIncomingBranchesFromGlobalLinked
open GeneralMultibrot.ActualPrimitiveFiniteBoundaryUpperEngine
open GeneralMultibrot.ActualPrimitiveBoundaryBaseCanonicalTransfer
open GeneralMultibrot.ActualPrimitiveBoundaryPhysicalWeight
open GeneralMultibrot.ActualPrimitiveFiniteAttractingCanonicalSeedWeightsEventually
open GeneralMultibrot.ActualPrimitiveFiniteMovingAttractingSeedDirectWeights
open GeneralMultibrot.ActualPrimitiveAttractingResidualGerm
open GeneralMultibrot.ActualPrimitiveMovedPhysicalScalarDisc
open GeneralMultibrot.ActualPrimitiveCommonMovedScalarData
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGraph
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
namespace GeneralMultibrot.ActualPrimitiveGlobalLinkedAttractingMovedUpperSequence
set_option autoImplicit false
set_option maxHeartbeats 7000000

theorem actual_global_linked_attracting_moved_upper_sequence
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1){J:Type*}[Finite J]
    {g:ℂ→ℂ}{K U:Set ℂ}(Xmodel:ModelChart g K U)(σ a:ℂ)(L:ℝ)(Up:Set ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)
    (hFrames:FixedCenterFrameProvider d n a)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {c₀ y:ℂ}(hy0:y≠0)(hy:y∈frontier (multibrotSet d))
    (hBaseChart:(c₀,y)∈ActualEligibleGraph (d:=d) (n:=n) Xmodel σ L Up a Y)
    (hGerm:∀ᶠ q in 𝓝 (c₀,y),q∈GlobalLinkedGraph d (n+1) a Y↔
      q∈ActualEligibleGraph (d:=d) (n:=n) Xmodel σ L Up a Y)
    (W:BoundaryPhysicalWeight d n σ c₀ y)
    (hO:W.scalar.O=W.X)(hXQ:W.X⊆Xmodel.Q)
    (hWeak:∀ᶠ c in 𝓝 c₀,c∈closure (Xmodel.openClass d (n+1)
      (coeffScale d n σ) L Up a))
    (hIso:∀ᶠ c in 𝓝 c₀,W.scalar.eval (W.q c)=0→c=c₀)
    {labels:ℕ→ℂ}(hl:∀j,labels j∈multibrotSet d)(hlNe:∀j,labels j≠y)(hl0:∀j,labels j≠0)
    {b:ℕ→ℂ}(hb:∀j,criticalIter d (labels j) (b j)=b j)(hb0:∀j,b j≠0)
    (hbAtt:∀j,‖(d:ℂ)*(b j)^(d-1)‖<1)
    (hll:Tendsto labels atTop (𝓝 y))
    {c:J→ℕ→ℂ}(hc:∀i,Tendsto (c i) atTop (𝓝 c₀))
    (hΓ:∀i j,(c i j,labels j)∈GlobalLinkedGraph d (n+1) a Y)
    (m:ℂ→ℂ→ℕ)(hm:W.weight=m y c₀)
    (V:∀j i,∃f:ℂ→ℂ,Nonempty (AttractingResidual d (n+1) (labels j) (c i j) f)∧
      analyticOrderNatAt f (c i j)=m (labels j) (c i j)):
    ∃φ:ℕ→ℕ,StrictMono φ∧∃r>0,∃f:ℂ→ℂ,∃F:ℕ→ℂ→ℂ,
      AnalyticOnNhd ℂ f (closedBall c₀ r)∧
      (∀z∈closedBall c₀ r,f z=0→z=c₀)∧analyticOrderNatAt f c₀=m y c₀∧
      TendstoUniformlyOn F f atTop (closedBall c₀ r)∧
      ∀ᶠ j in atTop,AnalyticOnNhd ℂ (F j) (closedBall c₀ r)∧
        ∀i,analyticOrderNatAt (F j) (c i (φ j))=m (labels (φ j)) (c i (φ j)):=by
  classical
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset hy
  have hX:IsOpen W.X:=hO ▸ W.scalar.Oopen
  have hKX:W.scalar.H ''filledJuliaSet d y⊆W.X:=by simpa only [hO] using W.scalar.core
  have hX0:(0:ℂ)∈W.X:=hKX (W.scalar.zero ▸ mem_image_of_mem W.scalar.H
    ((mem_multibrotSet_iff_zero_mem_filled d y).1 hyM))
  have hBase:EqOn (fn (W.q c₀)) (conjugateIter d y W.scalar.H) W.X:=by simpa only [hO] using W.scalar.conj
  have hConj:∀z,W.scalar.H z∈W.X→GeneralMultibrot.ActualPrimitiveWeakFixedTrap.normalizedReturn d (n+1) (coeffScale d n σ) c₀ (W.scalar.H z)=
      W.scalar.H (criticalIter d y z):=by
    intro z hz
    rw[←W.actual.self_of_nhds (subset_closure hz),hBase hz,conjugateIter,W.scalar.H.symm_apply_apply]
  have hJet:iteratedDeriv d (conjugateIter d y W.scalar.H) (W.scalar.H 0)=(d.factorial:ℂ):=by
    rw[W.scalar.zero]
    have hEq:(fn (W.q c₀))=ᶠ[𝓝 (0:ℂ)]conjugateIter d y W.scalar.H:=(Filter.eventually_mem_set.mpr (hX.mem_nhds hX0)).mono hBase
    rw[←hEq.iteratedDeriv_eq d]
    exact actual_boundary_normalized_jet (by omega) ((fn_diff (W.q c₀)).1.analyticAt (hX.mem_nhds hX0))
      (fn_nrm (by omega) hX hX0 (W.q c₀))
  have hRet:∀ᶠ j in atTop,∀i:J,EqOn (fn (W.q (c i j)))
      (GeneralMultibrot.ActualPrimitiveWeakFixedTrap.normalizedReturn d (n+1) (coeffScale d n σ) (c i j)) W.X:=
    eventually_all.2 fun i=>(hc i).eventually (W.actual.mono fun z hz=>hz.mono subset_closure)
  obtain ⟨N,hN⟩:=eventually_atTop.1 hRet
  let τ:ℕ→ℕ:=fun j=>j+N
  have hτ:StrictMono τ:=fun i j hij=>Nat.add_lt_add_right hij _
  obtain ⟨θ,hθ,hT⟩:=actual_finite_incoming_branches_from_global_linked hd hp Xmodel σ a L Up hσ hFrames
    hY hYM hClass hy0 (fun i=>(hc i).comp hτ.tendsto_atTop) (hll.comp hτ.tendsto_atTop)
    (fun i j=>hΓ i (τ j)) hBaseChart hGerm W.R W.core hX hKX W.scalar.qc W.scalar.zero rfl hConj W.scalar.ae
    (fun i j=>hN _ (by dsimp[τ];omega) i)
  let ν:=τ∘θ
  have hν:StrictMono ν:=hτ.comp hθ
  let T := fun i => Classical.choice (hT i)
  obtain ⟨S,ψ,hψ,M,hDiag,hSeed⟩:=actual_finite_boundary_upper_engine hd hy
    (fun j=>hl (ν j)) (fun j=>hlNe (ν j))
    (hll.comp hν.tendsto_atTop) W.scalar.qc W.scalar.zero W.scalar.ae hX hX0 W.bounded
    hBase hJet hKX (fun i=>W.analytic.continuousAt.tendsto.comp ((hc i).comp hν.tendsto_atTop)) T
  let φ:=ν∘ψ
  have hφ:StrictMono φ:=hν.comp hψ
  let q:ℂ→Tan d (cap d y W.scalar.H S.s):=fun z=>tanRestrict S.sub (W.q z)
  have hq:AnalyticAt ℂ q c₀:=((tanRestrict (d:=d) S.sub).analyticAt _).comp W.analytic
  have hRq:∀ᶠ z in 𝓝 c₀,EqOn (fn (q z)) (GeneralMultibrot.ActualPrimitiveWeakFixedTrap.normalizedReturn d (n+1) (coeffScale d n σ) z)
      (closure (cap d y W.scalar.H S.s)):=by
    filter_upwards[W.actual] with z hz u hu
    rw[fn_tanRestrict_eq S.sub (W.q z) hu]
    exact hz (closure_mono S.sub hu)
  obtain ⟨hOrder,hOnly⟩:=actual_boundary_base_canonical_transfer hd hy W hO hX0 hIso S
  obtain ⟨r,hr,_,hf,hOnlyDisc,hFa,hConv⟩:=actual_moved_physical_scalar_disc hd hyM W.scalar.zero M hq rfl
    hOnly M.rPos le_rfl (P:=fun _=>True) (Eventually.of_forall fun _=>True.intro)
  have hW':∀ᶠ j in atTop,∀k:J,c k (φ j)∈closure (Xmodel.openClass d (n+1)
      (coeffScale d n σ) L Up a):=by
    apply eventually_all.2
    intro k
    exact ((hc k).comp hφ.tendsto_atTop).eventually hWeak
  have hScale:∀ᶠ z in 𝓝 c₀,coeffScale d n σ z≠0:=
    (isOpen_ne_fun (coeff_scale_continuous d n σ) continuous_const).mem_nhds W.scale
  have hDirect:∀ᶠ j in atTop,∀k:J,∃f:ℂ→ℂ,
      Nonempty (AttractingResidual d (n+1) (labels (φ j)) (c k (φ j)) f)∧
      analyticOrderNatAt f (c k (φ j))=m (labels (φ j)) (c k (φ j)):=
    Eventually.of_forall fun j k=>V (φ j) k
  have hCmp:=actual_finite_moving_attracting_seed_direct_weights hd (by omega:0<n+1)
    hq hRq hScale (fun j=>hl (φ j)) (fun j=>hb (φ j)) (fun j=>hbAtt (φ j))
    (fun k j=>c k (φ j)) (fun k=>(hc k).comp hφ.tendsto_atTop)
    (O:=cap d y W.scalar.H S.e) hDirect
  have hCompare:=actual_finite_attracting_canonical_seed_weights_eventually hd hyM W.scalar.qc W.scalar.zero
    (fun j=>hl (φ j)) (fun j=>hl0 (φ j)) (fun j=>hb (φ j)) (fun j=>hb0 (φ j))
    (fun j=>hbAtt (φ j)) (hll.comp hφ.tendsto_atTop) M hq rfl
    (fun k=>(hc k).comp hφ.tendsto_atTop) (hDiag.mono fun j hj k=>(hj k).2) hCmp
  refine ⟨φ,hφ,r,hr,S.Ψ∘q,(fun j z=>moved_scalar M j (q z)),hf,hOnlyDisc,hOrder.trans hm,hConv,?_⟩
  filter_upwards[hCompare] with j hj
  exact ⟨hFa j,hj⟩
end GeneralMultibrot.ActualPrimitiveGlobalLinkedAttractingMovedUpperSequence
