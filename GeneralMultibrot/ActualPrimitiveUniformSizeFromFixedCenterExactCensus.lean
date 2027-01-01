/- Uniform physical diameter of the actual primitive narrow copy,
using the GLOBAL linked-census upper bound d−1 rather than any
recognition of every eligible scalar root as belonging to the copy.
The fixed defining center's genuine primitive Copy supplies the
width/frame factory; all candidate roots themselves remain merely
genuine separated, same-linked-center actual returns.
The finite physical atlas and strict scalar patch theorem are the
existing degree-only Jaswal-type diameter mechanism. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedBoundaryDirectCensusLocalPatchM
public import GeneralMultibrot.ActualPrimitiveBoundaryLabelNonzero
public import GeneralMultibrot.ActualPrimitiveBoundaryFixedModelCorridor
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedExactCensus
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedBoundaryOrder
public import GeneralMultibrot.ActualPrimitiveStrictPhysicalWeightFromTrueGraph
public import GeneralMultibrot.ActualPrimitiveFixedCenterGenuineLinkedProvider
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial MeasureTheory
open scoped BigOperators
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGraph
open GeneralMultibrot.ActualPrimitiveGlobalLinkedLocalChart
open GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
open GeneralMultibrot.ActualPrimitiveFixedCenterGenuineLinkedProvider
open GeneralMultibrot.ActualPrimitiveGlobalLinkedExactCensus
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGoodWeights
open GeneralMultibrot.ActualPrimitiveGlobalLinkedBoundaryOrder
open GeneralMultibrot.ActualPrimitiveStrictPhysicalWeightFromTrueGraph
open GeneralMultibrot.ActualPrimitiveBoundaryPhysicalWeight
open GeneralMultibrot.ActualPrimitiveBoundaryFixedModelCorridor
open GeneralMultibrot.ActualPrimitiveAdjoinedBoundaryRoomAtlas
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveEligibleGraphCenterFiber
open GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
open GeneralMultibrot.ActualPrimitiveElectedPhysicalScalarPackets
open GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveCommonDegreeRobustPerturbationAtlas
open GeneralMultibrot.ActualPrimitiveFixedBoundaryDirectCensusLocalPatchM
open GeneralMultibrot.ActualPrimitiveBoundaryLabelNonzero
open GeneralMultibrot.ActualPrimitiveCopySizeAfterVariableCapPatches
namespace GeneralMultibrot.ActualPrimitiveUniformSizeFromFixedCenterExactCensus
set_option maxHeartbeats 7000000
set_option autoImplicit false

private theorem weight_label_cast {d n:ℕ}{σ z u v:ℂ}
    (h:u=v)(W:BoundaryPhysicalWeight d n σ z u):
    (h ▸ W : BoundaryPhysicalWeight d n σ z v).weight=W.weight:=by
  cases h
  rfl

theorem actual_primitive_uniform_size_from_fixed_center_exact_census {d:ℕ}(hd:2≤d)
:
    ∃K>0,∀{n:ℕ}(hp:3≤n+1){c σ:ℂ}(H:HyperbolicMultiplierChart d (n+1) c)
      (hσ:σ^(d-1)=(d:ℂ)^n)(W:PrimitiveCopyMember (p:=n+1) hd H.center),
      Metric.diam (actualNarrowCopy hd W.E (n+1) W.A W.B W.r)≤K*‖deriv H.ψ 0‖:=by
  classical
  let m:ℕ:=d-1
  obtain ⟨b,B,C,ρ,floor,hb,hB,hC,hρ,hρ1,hfloor,Δ,ξ,hΔ,hξ,hFactory,hHybrid,⟨R⟩,
    hRooms,hMarked,hAtlas⟩:=actual_common_degree_robust_perturbation_atlas hd
  obtain ⟨Y,hY,hYc,hY0,hBY,hYM,hClass₀⟩:=actual_boundary_fixed_model_corridor hd
  have hClass:∀v∈Y,v∈frontier (multibrotSet d)∨∃u:ℂ,criticalIter d v u=u∧‖(d:ℂ)*u^(d-1)‖<1:=by
    intro v hv
    rcases hClass₀ v hv with h|⟨u,hp,hm⟩
    · exact Or.inl h
    · have hfix:criticalIter d v u=u:=by simpa[orbitPoint] using hp.2
      exact Or.inr ⟨u,hfix,by rwa[cycleMultiplier_one] at hm⟩
  obtain ⟨S,hFloor,hCover⟩:=hRooms hY hYM hClass
  apply actual_primitive_copy_size_after_variable_cap_patches hd
  intro y hy
  have hy0:=actual_boundary_model_parameter_nonzero hd hy
  obtain ⟨η,hη,A,hFit,hRecover⟩:=hAtlas hY hYM hClass y hy0 hy
  refine actual_fixed_boundary_direct_census_local_patch_m hd hy hy0 hb hB hC.le hρ hρ1 hΔ hξ
    R hY hYM hBY hClass hHybrid hFactory hMarked hη S A hFit hRecover m ?_
  dsimp only
  intro n hp σ a hs ha Copy L hCap haL hU D P
  let rooms:=adjoinedRooms S A Subtype.val
  let T:↥rooms→RoomEntry:=fun j=>j.val
  let G:=modelFirstGraph (roomAtlasGraph d n T σ a L Y) Y
  let Γ':=GlobalLinkedGraph d (n+1) a Y
  let G':=modelFirstGraph Γ' Y
  let y':Y:=⟨y,hBY hy⟩
  obtain ⟨Rcenter,hCenterSep⟩:=actual_primitive_copy_member_return hd (by omega:2≤n+1) ha Copy
  have hFrames:=actual_fixed_center_frame_provider_of_separated_center_return hd ha Rcenter hCenterSep
  obtain ⟨m',hOrd,hPos,hCensus,hTotal⟩:=actual_global_linked_exact_census hd hp σ hs a hFrames ha hY hYc hY0 hYM hClass
  obtain ⟨hLocal,_,_⟩:=actual_global_linked_good_weights hd hp σ hs a hFrames hY hYM hY0 hClass
  obtain ⟨hF',hCard',hWeight'⟩:=hCensus y'
  have hSubGraph:roomAtlasGraph d n T σ a L Y⊆Γ':=by
    intro q hq
    obtain ⟨i,hi⟩:=mem_iUnion.1 hq
    exact actual_local_eligible_graph_in_global (T i).X σ (T i).cap (T i).Up a Y hi.1
  have hSub:Fiber G y'⊆Fiber G' y':=fun z hz=>hSubGraph hz
  have hF:(Fiber G y').Finite:=hF'.subset hSub
  have hCard:(Fiber G y').ncard≤m:=(Set.ncard_le_ncard hSub hF').trans hCard'
  refine ⟨hF,hCard,?_⟩
  intro i z hz hz0
  obtain ⟨W,hW⟩:=actual_strict_physical_weight_from_true_graph hd hp i.val.val (D i) hρ1 R hFactory
    σ a hs Copy L hYM (P i) hz hz0
  have hLabel:i.val.val.a=y:=i.val.property.1
  have hGraph:=actual_adjoined_jet_chart_graph_subset (n:=n) S A Subtype.val i.property σ a L Y
    (((P i).exactFiber z (subset_closure hz)).1 hz0)
  have hFiber:z∈Fiber G y':=by
    change (z,y)∈roomAtlasGraph d n T σ a L Y
    exact hLabel ▸ hGraph
  have hFiber':z∈Fiber G' y':=hSub hFiber
  let W':BoundaryPhysicalWeight d n σ z y:=hLabel ▸ W
  have h' : W'.weight=analyticOrderNatAt (P i).Ψ z:=(weight_label_cast hLabel W).trans hW
  have hNat:analyticOrderNatAt (P i).Ψ z=m' y' z:=
    h'.symm.trans (actual_global_linked_boundary_order hd hp hs m' hLocal hOrd hFiber' hy W')
  have hNTop:analyticOrderAt (P i).Ψ z≠⊤:=by
    intro he
    have hP:=hPos y' z hFiber'
    rw[←hNat] at hP
    simpa[analyticOrderNatAt,he] using hP
  have hSingle:m' y' z≤∑ᶠ c∈Fiber G' y',m' y' c:=by
    rw[finsum_mem_eq_finite_toFinset_sum _ hF']
    exact Finset.single_le_sum (fun c hc=>Nat.zero_le _) (hF'.mem_toFinset.2 hFiber')
  refine ⟨m' y' z,?_,hSingle.trans hWeight'⟩
  rw[←hNat]
  exact (Nat.cast_analyticOrderNatAt hNTop).symm

end GeneralMultibrot.ActualPrimitiveUniformSizeFromFixedCenterExactCensus
