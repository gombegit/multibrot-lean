/- The final common cap is chosen after a finite cover of the model
boundary. Every local patch was proved simultaneously for all
admissible actual copies and all sufficiently large caps. The
actual disk and regular label packets used by the diameter consumer
are therefore the same literal data used by the local patches. -/
module
public import GeneralMultibrot.ActualPrimitiveCommonCapAfterLocalCover
public import GeneralMultibrot.ActualPrimitiveRegularPhysicalSampleDomain
public import GeneralMultibrot.ActualPrimitiveTrueCopyRegularVariableBoundarySize
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveRegularCopyBoundaryLabel
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualPrimitiveBoundaryCoverPhysicalDiameter
open GeneralMultibrot.ActualPrimitiveTrueCopyRegularVariableBoundarySize
open GeneralMultibrot.ActualPrimitiveCommonCapAfterLocalCover
open GeneralMultibrot.UnboundedDiskMetric.Pick
open GeneralMultibrot.ActualRepellingColandingLocus (parabolicReturnParameters)
namespace GeneralMultibrot.ActualPrimitiveCopySizeAfterVariableCapPatches

def AllActualRegularPatches {d:ℕ}(hd:2≤d)(L:ℝ)(V:Set ℂ)(m:ℕ):Prop:=
  ∀{n:ℕ}(hp:3≤n+1){c σ:ℂ}(H:HyperbolicMultiplierChart d (n+1) c)
    (hσ:σ^(d-1)=(d:ℂ)^n)(W:PrimitiveCopyMember (p:=n+1) hd H.center),
    let N:=actualNarrowCopy hd W.E (n+1) W.A W.B W.r
    let U:=domain (normalizedCriticalPolynomial d n σ) L H.center
    (D:DiskCoordinates U H.center)→
    (P:∀z:↥(frontier N\parabolicReturnParameters d (n+1)),
      ActualRegularCopyLabelPacket (c:=(z:ℂ)) hd W)→
    ∃C:Finset ℂ,C.card≤m∧(∀v∈C,v∈U)∧
      ∀z:↥(frontier N\parabolicReturnParameters d (n+1)),
        (P z).model.a∈V→∃v∈C,‖φ (D.ψ v) (D.ψ z)‖≤1/2

theorem actual_primitive_copy_size_after_variable_cap_patches {d:ℕ}(hd:2≤d)
    (hLocal:∀y∈frontier (multibrotSet d),∃V:Set ℂ,∃m:ℕ,∃Ly:ℝ,
      IsOpen V∧y∈V∧∀L≥Ly,AllActualRegularPatches hd L V m):
    ∃K>0,∀{n:ℕ}(hp:3≤n+1){c σ:ℂ}(H:HyperbolicMultiplierChart d (n+1) c)
      (hσ:σ^(d-1)=(d:ℂ)^n)(W:PrimitiveCopyMember (p:=n+1) hd H.center),
      Metric.diam (actualNarrowCopy hd W.E (n+1) W.A W.B W.r)≤K*‖deriv H.ψ 0‖:=by
  classical
  obtain ⟨L₀,hL₀,hSize⟩:=actual_primitive_copy_size_from_regular_boundary_patches hd
  have hB:IsCompact (frontier (multibrotSet d)):=(isCompact_multibrotSet_of_two_le hd).of_isClosed_subset isClosed_frontier (isClosed_multibrotSet d).frontier_subset
  obtain ⟨L,hL,hPatch⟩:=actual_common_cap_after_local_cover hB L₀ (AllActualRegularPatches hd) hLocal
  -- Use the explicit dependent sample packet to retain every literal supplied W.
  let S:Type:=Σ n:ℕ,Σ c:ℂ,Σ σ:ℂ,Σ H:HyperbolicMultiplierChart d (n+1) c,
    {W:PrimitiveCopyMember (p:=n+1) hd H.center // 3≤n+1∧σ^(d-1)=(d:ℂ)^n}
  let n:S→ℕ:=fun i=>i.1
  let c:S→ℂ:=fun i=>i.2.1
  let σ:S→ℂ:=fun i=>i.2.2.1
  let H:∀i,HyperbolicMultiplierChart d (n i+1) (c i):=fun i=>i.2.2.2.1
  let W:∀i,PrimitiveCopyMember (p:=n i+1) hd (H i).center:=fun i=>i.2.2.2.2.val
  have hp:∀i:S,3≤n i+1:=fun i=>i.2.2.2.2.property.1
  have hs:∀i:S,(σ i)^(d-1)=(d:ℂ)^(n i):=fun i=>i.2.2.2.2.property.2
  obtain ⟨D,P,hD⟩:=hSize L hL n (fun i=>(show 2≤3 by omega).trans (hp i)) c σ H hs W
  obtain ⟨K,hK,hKbound⟩:=hD (by
    intro y hy
    obtain ⟨V,m,hV,hyV,hVP⟩:=hPatch y hy
    refine ⟨V,m,1/2,by norm_num,by norm_num,hV,hyV,?_⟩
    intro i
    exact hVP (hp i) (H i) (hs i) (W i) (D i) (P i))
  refine ⟨K,hK,?_⟩
  intro k hk c' σ' H' hσ' W'
  let i:S:=⟨k,c',σ',H',⟨W',hk,hσ'⟩⟩
  exact hKbound i

end GeneralMultibrot.ActualPrimitiveCopySizeAfterVariableCapPatches
