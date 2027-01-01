/- Every actual heterogeneous atlas point at a boundary model label
has its genuine marked physical canonical scalar. This scalar has
the exact local fixed-label fiber as its zero set; its order does
not depend on the chosen strict representative. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
public import GeneralMultibrot.ActualPrimitiveEligibleNormalizedHybridRoomFull
public import GeneralMultibrot.ActualPrimitiveProjectorZeroEligibleGraph
public import GeneralMultibrot.ActualPrimitiveIncomingBranchFromGlobalLinkedGraph
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedChartsExist
public import GeneralMultibrot.ActualPrimitiveCanonicalBoundaryIncomingZeros
public import GeneralMultibrot.ActualPrimitiveBoundaryPhysicalWeight
public import GeneralMultibrot.ActualPrimitiveBoundaryNormalizedJet
@[expose] public section
noncomputable section
open GeneralMultibrot.ActualPrimitiveBoundaryNormalizedJet
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveBoundaryScalarWithCore
open GeneralMultibrot.ActualPrimitiveBoundaryPhysicalWeight
open GeneralMultibrot.ActualPrimitiveEligibleNormalizedHybridRoomFull
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveOriginalBanachFamily
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGraph
open GeneralMultibrot.ActualPrimitiveGlobalLinkedChartsExist
open GeneralMultibrot.ActualPrimitiveGlobalLinkedLocalChart
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveIncomingBranchFromGlobalLinkedGraph
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryIncomingZeros
open GeneralMultibrot.ActualPrimitiveProjectorZeroEligibleGraph
open GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
namespace GeneralMultibrot.ActualPrimitiveGlobalLinkedBoundaryWeight
set_option autoImplicit false
set_option maxHeartbeats 7000000

theorem actual_global_linked_boundary_weight_with_chart
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    (σ a:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(hFrames:FixedCenterFrameProvider d n a)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {c₀ y:ℂ}(hy0:y≠0)(hy:y∈frontier (multibrotSet d))
    (hΓ:(c₀,y)∈GlobalLinkedGraph d (n+1) a Y):
    ∃g:ℂ→ℂ,∃K U:Set ℂ,∃X:ModelChart g K U,∃Up:Set ℂ,∃L:ℝ,
      IsCompact (closure Up)∧c₀∈X.openClass d (n+1) (coeffScale d n σ) L Up a∧
      (c₀,y)∈ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y∧
      (∀ᶠ q in 𝓝 (c₀,y),q∈GlobalLinkedGraph d (n+1) a Y↔
        q∈ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y)∧
      ∃W:BoundaryPhysicalWeight d n σ c₀ y,W.scalar.O=W.X∧W.X⊆X.Q∧
      AnalyticAt ℂ (W.scalar.eval∘W.q) c₀∧W.scalar.eval (W.q c₀)=0∧
      ∀ᶠ c in 𝓝 c₀,((c,y)∈GlobalLinkedGraph d (n+1) a Y↔W.scalar.eval (W.q c)=0):=by
  obtain ⟨g,hg,K,U,X,Up,L,hUp,hStrict,hLocal,hGerm⟩:=
    actual_global_linked_graph_member_strict_chart hd hp σ hσ a hFrames hY hYM hClass hΓ
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset hy
  obtain ⟨hA,H,β,hH,hH0,hAE,V,hV,hVb,hV0,hVQ,s,hs,hCapV,hConj,R,hM,hScaled,hKV⟩:=
    actual_eligible_normalized_hybrid_room_full hd X σ L Up a hyM hLocal
  let Ω:Set ℂ:={z|coeffScale d n σ z≠0}
  have hΩ:IsOpen Ω:=isOpen_ne_fun (coeff_scale_continuous d n σ) continuous_const
  have hcΩ:c₀∈Ω:=hA
  obtain ⟨q,hq,hRet⟩:=actual_original_normalized_Banach_family hd σ hσ (U:=Ω) (V:=V)
    hVb (fun z hz=>hz)
  have hRet':∀ᶠ z in 𝓝 c₀,EqOn (fn (q z))
      (GeneralMultibrot.ActualPrimitiveWeakFixedTrap.normalizedReturn d (n+1) (coeffScale d n σ) z) (closure V):=
    (Filter.eventually_mem_set.mpr (hΩ.mem_nhds hcΩ)).mono fun z hz=>hRet z hz
  have hRetV:∀ᶠ z in 𝓝 c₀,EqOn (fn (q z))
      (GeneralMultibrot.ActualPrimitiveWeakFixedTrap.normalizedReturn d (n+1) (coeffScale d n σ) z) V:=
    hRet'.mono fun z hz=>hz.mono subset_closure
  have hBase:EqOn (fn (q c₀)) (conjugateIter d y H) V:=fun z hz=>
    (hRet _ hcΩ (subset_closure hz)).trans (hConj (subset_closure hz))
  have hJet:iteratedDeriv d (conjugateIter d y H) (H 0)=(d.factorial:ℂ):=by
    rw[hH0]
    have hEq:(fn (q c₀))=ᶠ[𝓝 (0:ℂ)]conjugateIter d y H:=(Filter.eventually_mem_set.mpr (hV.mem_nhds hV0)).mono hBase
    rw[←hEq.iteratedDeriv_eq d]
    exact actual_boundary_normalized_jet (by omega) ((fn_diff (q c₀)).1.analyticAt (hV.mem_nhds hV0))
      (fn_nrm (by omega) hV hV0 (q c₀))
  obtain ⟨C,_⟩:=actual_canonical_boundary_chart_after_finite_limits hd hy hH hH0 hAE
    hV hV0 hVb hBase hJet hKV (I:=Empty) (labels:=fun _:ℕ=>y)
    (q:=fun i=>Empty.elim i) (fun i=>Empty.elim i)
  let B:=canonical_boundary_scalar hd hH hH0 hAE hV hKV hBase C
  let W:BoundaryPhysicalWeight d n σ c₀ y:={X:=V,bounded:=hVb,q:=q, analytic:=hq _ hcΩ,actual:=hRet',scalar:=B,R:=R,memM:=hM,scale:=hA,core:=hScaled}
  have hRev:∀ᶠ c in 𝓝 c₀,(c,y)∈GlobalLinkedGraph d (n+1) a Y→C.Ψ (tanRestrict C.sub (q c))=0:=by
    by_contra hn
    have hFreq:∃ᶠ c in 𝓝 c₀,(c,y)∈GlobalLinkedGraph d (n+1) a Y∧
        C.Ψ (tanRestrict C.sub (q c))≠0:=by
      simpa only[Filter.not_eventually,not_imp] using hn
    obtain ⟨c,hc,hBad⟩:=exists_seq_forall_of_frequently (hFreq.and_eventually hRetV)
    obtain ⟨φ,hφ,⟨T⟩⟩:=actual_incoming_branch_from_global_linked_graph hd hp X σ a L Up hσ
      hFrames hY hYM hClass hy0 hc tendsto_const_nhds (fun j=>(hBad j).1.1) hLocal hGerm
      R hScaled hV hKV hH hH0 rfl
      (fun z hz=>by simpa[conjugateIter] using hConj (subset_closure hz)) hAE (fun j=>(hBad j).2)
    have hqφ:=(hq _ hcΩ).continuousAt.tendsto.comp (hc.comp hφ.tendsto_atTop)
    obtain ⟨ψ,hψ,hZero⟩:=actual_canonical_boundary_incoming_zeros hd hy hH hH0 hAE
      hV hV0 hVb hKV hBase hJet C hqφ T
    have hFalse:∀ᶠ j in atTop,False:=hZero.mono fun j hj=>(hBad (φ (ψ j))).1.2 hj
    exact hFalse.exists.choose_spec
  let r:ℂ→Tan d (GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData.cap d y H C.s):=fun c=>tanRestrict C.sub (q c)
  have hr:ContinuousAt r c₀:=(tanRestrict C.sub).continuous.continuousAt.comp (hq _ hcΩ).continuousAt
  have hc:0<C.c:=C.aPos.trans (C.lower.trans (C.aH.trans (C.hB.trans C.bC)))
  have he:0<C.e:=(div_pos hc (by positivity)).trans C.cde
  have hRetR:∀ᶠ c in 𝓝 c₀,EqOn (fn (r c))
      (GeneralMultibrot.ActualPrimitiveWeakFixedTrap.normalizedReturn d (n+1) (coeffScale d n σ) c) (closure (GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData.cap d y H C.s)):=by
    filter_upwards[hRetV] with c hA'
    intro z hz
    rw[show fn (r c) z=fn (q c) z from fn_tanRestrict_eq C.sub (q c) hz]
    exact hA' (C.closureSub hz)
  have hFwd:=actual_local_projector_zeros_eligible hd hp X σ L Up hUp a c₀ hStrict
    hΓ.1 hyM r hr hc he C.P (C.sub.trans (subset_closure.trans hVQ)) hRetR
  refine ⟨g,K,U,X,Up,L,hUp,hStrict,hLocal,hGerm,W,rfl,subset_closure.trans hVQ,(C.scalar.comp ((tanRestrict (d:=d) C.sub).analyticAt (q c₀))).comp (hq _ hcΩ),C.scalar0,?_⟩
  filter_upwards[hRev,hFwd,hr.tendsto.eventually C.fixed] with c hR hF hFixed
  exact ⟨hR,fun hZ=>actual_local_eligible_graph_in_global X σ L Up a Y (hF (hFixed.1 hZ))⟩

theorem actual_global_linked_boundary_weight
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    (σ a:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(hFrames:FixedCenterFrameProvider d n a)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {c₀ y:ℂ}(hy0:y≠0)(hy:y∈frontier (multibrotSet d))
    (hΓ:(c₀,y)∈GlobalLinkedGraph d (n+1) a Y):
    ∃W:BoundaryPhysicalWeight d n σ c₀ y,
      AnalyticAt ℂ (W.scalar.eval∘W.q) c₀∧W.scalar.eval (W.q c₀)=0∧
      ∀ᶠ c in 𝓝 c₀,((c,y)∈GlobalLinkedGraph d (n+1) a Y↔W.scalar.eval (W.q c)=0):=by
  obtain ⟨g,K,U,X,Up,L,hUp,hStrict,hLoc,hGerm,W,hWO,hWQ,hA,hZ,hEq⟩:=
    actual_global_linked_boundary_weight_with_chart hd hp σ a hσ hFrames hY hYM hClass hy0 hy hΓ
  exact ⟨W,hA,hZ,hEq⟩

end GeneralMultibrot.ActualPrimitiveGlobalLinkedBoundaryWeight
