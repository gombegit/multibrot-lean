/- Lower weighted bracket for an arbitrary sequence of distinct
(non-base) boundary model labels. The entire moved scalar-zero set
is retained in the actual heterogeneous graph, with exact weights. -/
module
public import GeneralMultibrot.ActualPrimitiveHeterogeneousBoundaryUpperSequence
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedAttractingMovedLowerOrders
public import GeneralMultibrot.ActualPrimitiveCommonMovedSeedAttractingVector
public import GeneralMultibrot.ActualPrimitiveBoundaryNormalizedJet
@[expose] public section
noncomputable section
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveBoundaryNormalizedJet
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveBoundaryPhysicalWeight
open GeneralMultibrot.ActualPrimitiveAttractingResidualGerm
open GeneralMultibrot.ActualPrimitiveBoundaryBaseCanonicalTransfer
open GeneralMultibrot.ActualPrimitiveFiniteBoundaryUpperEngine
open GeneralMultibrot.ActualPrimitiveCommonMovedSeedAttractingVector
open GeneralMultibrot.ActualPrimitiveCommonMovedScalarData
open GeneralMultibrot.ActualPrimitiveMovedPhysicalScalarDisc
open GeneralMultibrot.ActualPrimitiveGlobalLinkedAttractingMovedLowerOrders
open GeneralMultibrot.ActualPrimitiveGlobalLinkedVectorZeros
open GeneralMultibrot.ActualPrimitiveOOOpen
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGraph
open GeneralMultibrot.ActualPrimitiveWeakModelChart
namespace GeneralMultibrot.ActualPrimitiveGlobalLinkedAttractingMovedLowerSequence
set_option autoImplicit false
set_option maxHeartbeats 7000000

theorem actual_global_linked_attracting_moved_lower_sequence
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {g:ℂ→ℂ}{K U:Set ℂ}(Xmodel:ModelChart g K U)(σ a:ℂ)(L:ℝ)(Up:Set ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)
    {Y:Set ℂ}(hUp:IsCompact (closure Up))
    {c₀ y:ℂ}(hy:y∈frontier (multibrotSet d))
    (W:BoundaryPhysicalWeight d n σ c₀ y)
    (hO:W.scalar.O=W.X)(hXQ:W.X⊆Xmodel.Q)
    (hStrict:c₀∈Xmodel.openClass d (n+1) (coeffScale d n σ) L Up a)
    (hIso:∀ᶠ c in 𝓝 c₀,W.scalar.eval (W.q c)=0→c=c₀)
    {labels:ℕ→ℂ}(hl:∀j,labels j∈multibrotSet d)(hlNe:∀j,labels j≠y)(hl0:∀j,labels j≠0)
    {b:ℕ→ℂ}(hb:∀j,criticalIter d (labels j) (b j)=b j)(hb0:∀j,b j≠0)
    (hbAtt:∀j,‖(d:ℂ)*(b j)^(d-1)‖<1)
    (hY:∀j,labels j∈Y)(hll:Tendsto labels atTop (𝓝 y))
    (m:ℂ→ℂ→ℕ)(hm:W.weight=m y c₀)
    (V:∀j c,(c,labels j)∈GlobalLinkedGraph d (n+1) a Y→
      ∃f:ℂ→ℂ,Nonempty (AttractingResidual d (n+1) (labels j) c f)∧analyticOrderNatAt f c=m (labels j) c):
    ∃φ:ℕ→ℕ,StrictMono φ∧∃r>0,∃f:ℂ→ℂ,∃F:ℕ→ℂ→ℂ,
      AnalyticOnNhd ℂ f (closedBall c₀ r)∧
      (∀z∈closedBall c₀ r,f z=0→z=c₀)∧analyticOrderNatAt f c₀=m y c₀∧
      TendstoUniformlyOn F f atTop (closedBall c₀ r)∧
      ∀ᶠ j in atTop,AnalyticOnNhd ℂ (F j) (closedBall c₀ r)∧
        ∀c∈closedBall c₀ r,F j c=0→(c,labels (φ j))∈GlobalLinkedGraph d (n+1) a Y∧
          analyticOrderNatAt (F j) c=m (labels (φ j)) c:=by
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset hy
  have hX:IsOpen W.X:=hO ▸ W.scalar.Oopen
  have hKX:W.scalar.H ''filledJuliaSet d y⊆W.X:=by simpa only [hO] using W.scalar.core
  have hX0:(0:ℂ)∈W.X:=hKX (W.scalar.zero ▸ mem_image_of_mem W.scalar.H
    ((mem_multibrotSet_iff_zero_mem_filled d y).1 hyM))
  have hBase:EqOn (fn (W.q c₀)) (conjugateIter d y W.scalar.H) W.X:=by simpa only [hO] using W.scalar.conj
  have hJet:iteratedDeriv d (conjugateIter d y W.scalar.H) (W.scalar.H 0)=(d.factorial:ℂ):=by
    rw[W.scalar.zero]
    have hEq:(fn (W.q c₀))=ᶠ[𝓝 (0:ℂ)]conjugateIter d y W.scalar.H:=(Filter.eventually_mem_set.mpr (hX.mem_nhds hX0)).mono hBase
    rw[←hEq.iteratedDeriv_eq d]
    exact actual_boundary_normalized_jet (by omega) ((fn_diff (W.q c₀)).1.analyticAt (hX.mem_nhds hX0))
      (fn_nrm (by omega) hX hX0 (W.q c₀))
  obtain ⟨S,φ,hφ,M,hDiag,hSeed⟩:=actual_finite_boundary_upper_engine hd hy
    hl hlNe hll
    W.scalar.qc W.scalar.zero W.scalar.ae hX hX0 W.bounded hBase hJet hKX
    (I:=Empty) (q:=fun i=>Empty.elim i) (fun i=>Empty.elim i) (fun i=>Empty.elim i)
  let q:ℂ→Tan d (cap d y W.scalar.H S.s):=fun z=>tanRestrict S.sub (W.q z)
  have hq:AnalyticAt ℂ q c₀:=((tanRestrict (d:=d) S.sub).analyticAt _).comp W.analytic
  have hRq:∀ᶠ z in 𝓝 c₀,EqOn (fn (q z)) (GeneralMultibrot.ActualPrimitiveWeakFixedTrap.normalizedReturn d (n+1) (coeffScale d n σ) z)
      (closure (cap d y W.scalar.H S.s)):=by
    filter_upwards[W.actual] with z hz u hu
    rw[fn_tanRestrict_eq S.sub (W.q z) hu]
    exact hz (closure_mono S.sub hu)
  obtain ⟨ρ,hρ,hρr,hVec⟩:=actual_common_moved_seed_attracting_vector hd hyM W.scalar.qc W.scalar.zero
    (fun j=>hl (φ j)) (fun j=>hl0 (φ j)) (fun j=>hb (φ j)) (fun j=>hb0 (φ j))
    (fun j=>hbAtt (φ j)) (hll.comp hφ.tendsto_atTop) M hSeed
  obtain ⟨hOrder,hOnly⟩:=actual_boundary_base_canonical_transfer hd hy W hO hX0 hIso S
  obtain ⟨r,hr,hRoom,hf,hOnlyDisc,hFa,hConv⟩:=actual_moved_physical_scalar_disc hd hyM W.scalar.zero M hq rfl
    hOnly hρ hρr (P:=fun _=>True) (Eventually.of_forall fun _=>True.intro)
  have hElig:=actual_moved_vector_zeros_in_global_linked_graph hd hp Xmodel σ a L Up hUp hyM hStrict
    (fun j=>hY (φ j)) (fun j=>hl (φ j))
    (hll.comp hφ.tendsto_atTop) M hXQ q hq.continuousAt rfl hRq
  have hWeak:∀ᶠ z in 𝓝 c₀,z∈closure (Xmodel.openClass d (n+1)
      (coeffScale d n σ) L Up a):=
    (Filter.eventually_mem_set.mpr ((actual_model_openClass_isOpen Xmodel d (n+1) (coeffScale d n σ)
      (coeff_scale_continuous d n σ) L Up hUp a).mem_nhds hStrict)).mono
      fun z hz=>subset_closure hz
  have hScale:∀ᶠ z in 𝓝 c₀,coeffScale d n σ z≠0:=
    (isOpen_ne_fun (coeff_scale_continuous d n σ) continuous_const).mem_nhds W.scale
  have hLower:=actual_global_linked_attracting_moved_lower_orders hd hp Xmodel σ a L Up hσ hyM W.scalar.qc W.scalar.zero
    (fun j=>hl (φ j)) (fun j=>hl0 (φ j)) (fun j=>hb (φ j)) (fun j=>hb0 (φ j))
    (fun j=>hbAtt (φ j)) (hll.comp hφ.tendsto_atTop) M hXQ hq rfl hRq hρr
    (fun z hz=>(hRoom z hz).1) hf.continuousOn hOnlyDisc hConv hVec hElig hScale m
    (fun j z hz=>V (φ j) z hz)
  refine ⟨φ,hφ,r,hr,S.Ψ∘q,(fun j z=>moved_scalar M j (q z)),hf,hOnlyDisc,hOrder.trans hm,hConv,?_⟩
  filter_upwards[hLower] with j hj
  exact ⟨hFa j,hj⟩
end GeneralMultibrot.ActualPrimitiveGlobalLinkedAttractingMovedLowerSequence
