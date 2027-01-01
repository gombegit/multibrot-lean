/- Literal regular physical points remain in the same true normalized
parameter disk for every sufficiently large cap. No monotonicity of
independently selected conformal coordinates is asserted. -/
module
public import GeneralMultibrot.ActualPrimitiveTrueCopyRegularVariableBoundarySize
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveTrueNarrowCopyCap
open GeneralMultibrot.ActualPrimitiveRegularCopyBoundaryLabel
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualPrimitiveBoundaryCoverPhysicalDiameter
namespace GeneralMultibrot.ActualPrimitiveRegularPhysicalSampleDomain

theorem actual_regular_physical_sample_domain {d:ℕ}(hd:2≤d):
    ∃L₀>0,∀{n:ℕ}(hp:2≤n+1){c σ:ℂ}
      (H:HyperbolicMultiplierChart d (n+1) c)
      (hσ:σ^(d-1)=(d:ℂ)^n)
      (W:PrimitiveCopyMember (p:=n+1) hd H.center)
      {L:ℝ}(hL:L₀≤L),
      let N:=actualNarrowCopy hd W.E (n+1) W.A W.B W.r
      let U:=domain (normalizedCriticalPolynomial d n σ) L H.center
      IsOpen U∧Nonempty (DiskCoordinates U H.center)∧
      ‖(normalizedCriticalPolynomial d n σ).eval H.center‖<L∧
      N⊆U∧frontier N⊆multibrotSet d∧frontier N⊆U:=by
  obtain ⟨L₀,hL₀,hCap⟩:=actual_true_primitive_copy_cap hd
  refine ⟨L₀,hL₀,?_⟩
  intro n hp c σ H hσ W L hL N U
  have hG:= (actual_primitive_copy_member_geometry hd hp H.center_exact W).2
  have hCap':∀z∈N,‖(normalizedCriticalPolynomial d n σ).eval z‖<L:=
    fun z hz=>(hCap hp H.center_exact hσ W z hz).trans_le hL
  have hNU:N⊆U:=connected_copy_sub_normalized_domain hG.2.1.isPreconnected W.member hCap'
  have hFN:frontier N⊆N:=frontier_subset_closure.trans hG.1.isClosed.closure_eq.subset
  obtain ⟨hOpen,hDisk⟩:=actual_normalized_parameter_domain hd H hσ (hL₀.trans_le hL)
  exact ⟨hOpen,hDisk,hCap' H.center W.member,hNU,fun z hz=>(hFN hz).1,hFN.trans hNU⟩

end GeneralMultibrot.ActualPrimitiveRegularPhysicalSampleDomain
