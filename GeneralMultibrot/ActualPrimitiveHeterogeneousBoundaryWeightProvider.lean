/- Every actual heterogeneous atlas point at a boundary model label
has its genuine marked physical canonical scalar. This scalar has
the exact local fixed-label fiber as its zero set; its order does
not depend on the chosen strict representative. -/
module
public import GeneralMultibrot.ActualPrimitiveEligibleNormalizedHybridRoomFull
public import GeneralMultibrot.ActualPrimitiveHeterogeneousFixedBoundaryScalarForward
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
open GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
open GeneralMultibrot.ActualPrimitiveHeterogeneousFixedBoundaryScalarForward
open GeneralMultibrot.ActualPrimitiveHeterogeneousFixedBoundaryScalarReverse
open GeneralMultibrot.ActualPrimitiveBoundaryScalarWithCore
open GeneralMultibrot.ActualPrimitiveBoundaryPhysicalWeight
open GeneralMultibrot.ActualPrimitiveEligibleNormalizedHybridRoomFull
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveOriginalBanachFamily
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
namespace GeneralMultibrot.ActualPrimitiveHeterogeneousBoundaryWeightProvider
set_option autoImplicit false
set_option maxHeartbeats 7000000

theorem actual_heterogeneous_boundary_weight_provider
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1){I:Type*}[Finite I]
    (A:I→RoomEntry)(σ a:ℂ)(L:ℝ)(hσ:σ^(d-1)=(d:ℂ)^n)
    (Copy:PrimitiveCopyMember (p:=n+1) hd a)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {i:I}(hCap:(A i).cap/2<L)(ha:‖(normalizedCriticalPolynomial d n σ).eval a‖<L)
    (hU:IsOpen (domain (normalizedCriticalPolynomial d n σ) L a))
    {c₀ y:ℂ}(hy0:y≠0)(hy:y∈frontier (multibrotSet d))
    (hStrict:c₀∈roomOO d n (A i) σ a L)
    (hΓ:(c₀,y)∈ActualEligibleGraph (d:=d) (n:=n) (A i).X σ (A i).cap (A i).Up a Y):
    ∃W:BoundaryPhysicalWeight d n σ c₀ y,
      W.scalar.O=W.X∧W.X⊆(A i).X.Q∧
      AnalyticAt ℂ (W.scalar.eval∘W.q) c₀∧W.scalar.eval (W.q c₀)=0∧
      ∀ᶠ c in 𝓝 c₀,((c,y)∈roomAtlasGraph d n A σ a L Y↔W.scalar.eval (W.q c)=0):=by
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset hy
  obtain ⟨hA,H,β,hH,hH0,hAE,V,hV,hVb,hV0,hVQ,s,hs,hCapV,hConj,R,hM,hScaled,hKV⟩:=
    actual_eligible_normalized_hybrid_room_full hd (A i).X σ (A i).cap (A i).Up a hyM hΓ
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
  have hRev:=actual_heterogeneous_fixed_boundary_scalar_reverse hd hp A σ a L hσ Copy hY hYM hClass
    hy0 hy R hScaled hV hKV hH hH0 rfl
    (fun z hz=>by simpa[conjugateIter] using hConj (subset_closure hz)) hAE
    hV hV0 hVb hKV (hq _ hcΩ).continuousAt hRetV hBase hJet C
  have hFwd:=actual_heterogeneous_fixed_boundary_scalar_forward hd hp A σ a L hCap ha hU hΓ.1 hyM
    hStrict (hq _ hcΩ).continuousAt hRetV (subset_closure.trans hVQ) C
  refine ⟨W,rfl,subset_closure.trans hVQ,(C.scalar.comp ((tanRestrict (d:=d) C.sub).analyticAt (q c₀))).comp (hq _ hcΩ),C.scalar0,?_⟩
  filter_upwards[hRev,hFwd] with z hR hF
  exact ⟨hR,hF⟩
end GeneralMultibrot.ActualPrimitiveHeterogeneousBoundaryWeightProvider
