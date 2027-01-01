/- Literal primitive copy size consumer for the actual normalized
critical-value parameter polynomial domain. The same defining
hyperbolic center, absolute period, root, conformal disk and
physical boundary labels are retained. The compact boundary
patch budget yields Euclidean size proportional to the actual
defining component's center radius, which is the natural
shrinking quantity. No global tuning homeomorphism is used. -/
module
public import GeneralMultibrot.ActualPrimitiveRegularCopyBoundaryLabel
public import GeneralMultibrot.ActualPrimitiveFullyVariableRegularBoundaryPatchBudget
public import GeneralMultibrot.ActualPrimitiveTrueNarrowCopyCap
public import GeneralMultibrot.ActualPrimitiveCopySizeRigidity
public import GeneralMultibrot.ActualPrimitiveParameterDomain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveBoundaryCoverPhysicalDiameter
open GeneralMultibrot.ActualPrimitiveFullyVariableRegularBoundaryPatchBudget
open GeneralMultibrot.ActualPrimitiveTrueNarrowCopyCap
open GeneralMultibrot.ActualPrimitiveRegularCopyBoundaryLabel
open GeneralMultibrot.ActualPrimitiveCopySizeRigidity
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.PolynomialCovering GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.UnboundedDiskMetric.Pick
open GeneralMultibrot.ActualWakeHyperbolicSupport (hyperbolic_not_parabolicReturn)
namespace GeneralMultibrot.ActualPrimitiveTrueCopyRegularVariableBoundarySize
set_option maxHeartbeats 4000000

theorem actual_true_copy_size_from_variable_regular_label_budget
    {d:ℕ}(hd:2≤d){I:Type*}(n:I→ℕ)(c σ:I→ℂ)
    (H:∀i,HyperbolicMultiplierChart d (n i+1) (c i))
    (hσ:∀i,σ i^(d-1)=(d:ℂ)^(n i))
    {L:ℝ}(hL:0<L)
    (N:I→Set ℂ)(E:I→Set ℂ)(hE:∀i,(E i).Countable)
    (hN:∀i,IsCompact (N i))(hNc:∀i,IsPreconnected (N i))(hNon:∀i,(N i).Nontrivial)
    (hCent:∀i,(H i).center∈N i)
    (hCap:∀i z,z∈N i→‖(normalizedCriticalPolynomial d (n i) (σ i)).eval z‖<L)
    (D:∀i,DiskCoordinates (domain (normalizedCriticalPolynomial d (n i) (σ i)) L (H i).center) (H i).center)
    {Y:Type*}[TopologicalSpace Y]{B:Set Y}(hB:IsCompact B)
    (label:∀i,↥(frontier (N i)\E i)→Y)(hLabel:∀i z,label i z∈B)
    (hLocal:∀y∈B,∃V:Set Y,∃m:ℕ,∃t:ℝ,0<t∧t<1∧IsOpen V∧y∈V∧
      ∀i:I,∃C:Finset ℂ,C.card≤m∧
      (∀v∈C,v∈domain (normalizedCriticalPolynomial d (n i) (σ i)) L (H i).center)∧
      (∀z:↥(frontier (N i)\E i),label i z∈V→
        ∃v∈C,‖φ ((D i).ψ v) ((D i).ψ z)‖≤t)):
    ∃K>0,∀i,Metric.diam (N i)≤K*‖deriv (H i).ψ 0‖:=by
  classical
  let Ω i:=domain (normalizedCriticalPolynomial d (n i) (σ i)) L (H i).center
  have hNO:∀i,N i⊆Ω i:=fun i=>connected_copy_sub_normalized_domain (hNc i) (hCent i) (hCap i)
  have hOo:∀i,IsOpen (Ω i):=fun i=>(actual_normalized_parameter_domain hd (H i) (hσ i) hL).1
  let A i:=(D i).ψ ''N i
  let Er i:=(D i).ψ '' E i
  have hA:∀i,IsCompact (A i):=fun i=>(hN i).image_of_continuousOn ((D i).ψd.continuousOn.mono (hNO i))
  have hAc:∀i,IsPreconnected (A i):=fun i=>(hNc i).image _ ((D i).ψd.continuousOn.mono (hNO i))
  have hAn:∀i,(A i).Nontrivial:=by
    intro i
    obtain ⟨x,hx,y,hy,hne⟩:=hNon i
    exact ⟨(D i).ψ x,mem_image_of_mem _ hx,(D i).ψ y,mem_image_of_mem _ hy,
      fun he=>hne ((D i).ψb.injOn (hNO i hx) (hNO i hy) he)⟩
  have hAD:∀i,A i⊆ball (0:ℂ) 1:=fun i=>image_subset_iff.2 fun x hx=>(D i).ψb.mapsTo (hNO i hx)
  have h0:∀i,(0:ℂ)∈A i:=fun i=>⟨(H i).center,hCent i,(D i).ψ0⟩
  have hF:∀i,frontier (A i)=(D i).ψ ''frontier (N i):=fun i=>
    actual_conformal_compact_frontier_image (hOo i) (hN i) (hNO i) (D i).ψd (D i).ψb.injOn
  have hFrontN:∀i,frontier (N i)⊆N i:=fun i=>frontier_subset_closure.trans (hN i).isClosed.closure_eq.subset
  have hPh:∀i z,z∈frontier (A i)\Er i→(D i).φ z∈frontier (N i)\E i:=by
    intro i z hz
    obtain ⟨w,hw,he⟩:=hF i ▸ hz.1
    have hzw:(D i).φ z=w:=by rw[←he,(D i).left w (hNO i (hFrontN i hw))]
    refine ⟨hzw.symm ▸ hw,?_⟩
    intro hEw
    have hzD:z∈ball (0:ℂ) 1:=hAD i (frontier_subset_closure.trans (hA i).isClosed.closure_eq.subset hz.1)
    exact hz.2 ⟨(D i).φ z,hEw,(D i).right z hzD⟩
  let label' (i:I)(z:↥(frontier (A i)\Er i)):Y:=label i ⟨(D i).φ z,hPh i z z.2⟩
  have hLabel':∀i z,label' i z∈B:=fun i z=>hLabel i _
  have hLocal':∀y∈B,∃V:Set Y,∃m:ℕ,∃t:ℝ,0<t∧t<1∧IsOpen V∧y∈V∧
      ∀i:I,∃C:Finset ℂ,C.card≤m∧(∀v∈C,‖v‖<1)∧
        (∀z:↥(frontier (A i)\Er i),label' i z∈V→∃v∈C,‖φ v z‖≤t):=by
    intro y hy
    obtain ⟨V,m,t,ht,ht1,hVo,hyV,hCV⟩:=hLocal y hy
    refine ⟨V,m,t,ht,ht1,hVo,hyV,?_⟩
    intro i
    obtain ⟨C,hCm,hCO,hCover⟩:=hCV i
    let C':=C.image (D i).ψ
    refine ⟨C',(Finset.card_image_le).trans hCm,?_,?_⟩
    · intro z hz
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.1 hz
      exact mem_ball_zero_iff.1 ((D i).ψb.mapsTo (hCO v hv))
    · intro z hz
      let z':↥(frontier (N i)\E i):=⟨(D i).φ z,hPh i z z.2⟩
      obtain ⟨v,hv,hclose⟩:=hCover z' hz
      have hzD:(z:ℂ)∈ball (0:ℂ) 1:=hAD i
        (frontier_subset_closure.trans (hA i).isClosed.closure_eq.subset z.2.1)
      refine ⟨(D i).ψ v,Finset.mem_image_of_mem _ hv,?_⟩
      change ‖φ ((D i).ψ v) ((D i).ψ ((D i).φ (z:ℂ)))‖≤t at hclose
      rwa[(D i).right _ hzD] at hclose
  obtain ⟨K,hK,hDiam⟩:=actual_uniform_physical_diameter_from_compact_fully_variable_regular_boundary_budget
    hB A Er (fun i=>(hE i).image _) hA hAc hAn hAD h0 label' hLabel' hLocal'
    (fun i=>(D i).φ) (fun i=>(D i).φd) (fun i=>(D i).φb.injOn)
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  refine ⟨K*((d:ℝ)*L),by positivity,?_⟩
  intro i
  have hIm:(D i).φ ''A i=N i:=by
    apply subset_antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      rwa[(D i).left x (hNO i hx)]
    · intro z hz
      exact ⟨(D i).ψ z,mem_image_of_mem _ hz,(D i).left z (hNO i hz)⟩
  have hRadius:=actual_normalized_parameter_radius_le hd (H i) (hσ i) hL (D i)
  rw[←hIm]
  exact (hDiam i).trans ((mul_le_mul_of_nonneg_left hRadius hK.le).trans_eq (by ring))


/-- Intrinsic diameter endpoint: the labels are the literal same
regular boundary returns, not an externally assumed label map.
They belong to the true compact frontier of M_d. Only the local
finite physical parameter budget remains. -/
theorem actual_primitive_copy_size_from_regular_boundary_patches {d:ℕ}(hd:2≤d):
    ∃L₀>0,∀L≥L₀,∀{I:Type*}(n:I→ℕ)(hp:∀i,2≤n i+1)(c σ:I→ℂ)
      (H:∀i,HyperbolicMultiplierChart d (n i+1) (c i))
      (hσ:∀i,σ i^(d-1)=(d:ℂ)^(n i))
      (Copy:∀i,PrimitiveCopyMember (p:=n i+1) hd (H i).center),
      let N i:=actualNarrowCopy hd (Copy i).E (n i+1) (Copy i).A (Copy i).B (Copy i).r
      let U i:=domain (normalizedCriticalPolynomial d (n i) (σ i)) L (H i).center
      let E i:=parabolicReturnParameters d (n i+1)
      ∃D:∀i,DiskCoordinates (U i) (H i).center,
      ∃P:∀i,(z:↥(frontier (N i)\E i))→ActualRegularCopyLabelPacket (c:=(z:ℂ)) hd (Copy i),
        (∀y∈frontier (multibrotSet d),∃V:Set ℂ,∃m:ℕ,∃t:ℝ,0<t∧t<1∧IsOpen V∧y∈V∧
          ∀i:I,∃C:Finset ℂ,C.card≤m∧(∀v∈C,v∈U i)∧
          ∀z:↥(frontier (N i)\E i),(P i z).model.a∈V→
            ∃v∈C,‖φ ((D i).ψ v) ((D i).ψ z)‖≤t)→
        ∃K>0,∀i,Metric.diam (N i)≤K*‖deriv (H i).ψ 0‖:=by
  classical
  obtain ⟨L₀,hL₀,hCap⟩:=actual_true_primitive_copy_cap hd
  refine ⟨L₀,hL₀,?_⟩
  intro L hLL I n hp c σ H hσ Copy N U E
  have hL:0<L:=hL₀.trans_le hLL
  have hD:∀i,Nonempty (DiskCoordinates (U i) (H i).center):=fun i=>
    (actual_normalized_parameter_domain hd (H i) (hσ i) hL).2
  let D(i:I):DiskCoordinates (U i) (H i).center:=Classical.choice (hD i)
  let P(i:I)(z:↥(frontier (N i)\E i)):ActualRegularCopyLabelPacket (c:=(z:ℂ)) hd (Copy i):=
    Classical.choice (actual_regular_copy_label_packet hd (hp i) (H i).center_exact (Copy i) z.property)
  refine ⟨D,P,?_⟩
  intro hLocal
  have hGeom(i:I):IsCompact (N i)∧IsConnected (N i)∧IsConnected (N i\{(Copy i).r}):=
    (actual_primitive_copy_member_geometry hd (hp i) (H i).center_exact (Copy i)).2
  have hEF(i:I):(E i).Countable:=(parabolicReturnParameters_finite hd (by have:=hp i;omega)).countable
  have hNon(i:I):(N i).Nontrivial:=by
    have hr:=actual_narrow_copy_root_frontier hd (Copy i)
    have hNe:(H i).center≠(Copy i).r:=by
      intro he
      exact hyperbolic_not_parabolicReturn hd ((H i).center_exact.hasAttractingCycle hd)
        (show (H i).center∈parabolicReturnParameters d (n i+1) from he.symm ▸ (Copy i).rootPar)
    exact ⟨(H i).center,(Copy i).member,(Copy i).r,
      (hGeom i).1.isClosed.closure_eq ▸ frontier_subset_closure hr,hNe⟩
  have hB:IsCompact (frontier (multibrotSet d)):=(isCompact_multibrotSet_of_two_le hd).of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans (isCompact_multibrotSet_of_two_le hd).isClosed.closure_subset)
  exact actual_true_copy_size_from_variable_regular_label_budget hd n c σ H hσ hL N E hEF
    (fun i=>(hGeom i).1) (fun i=>(hGeom i).2.1.isPreconnected) hNon
    (fun i=>(Copy i).member) (fun i z hz=>(hCap (hp i) (H i).center_exact (hσ i) (Copy i) z hz).trans_le hLL)
    D hB (fun i z=>(P i z).model.a) (fun i z=>(P i z).boundary) hLocal


/-- Actual deep primitive endpoint with intrinsic fixed-label
boundary packets and actual normalized parameter disks. The sole
remaining analytic input is the local finite candidate budget
on those packets. -/
theorem actual_common_primitive_copy_rigidity_from_regular_patches {d:ℕ}(hd:2≤d):
    ∃L₀>0,∀L≥L₀,∀(n:ℕ→ℕ)(hn:Injective n)(hp:∀i,2≤n i+1)(c σ:ℕ→ℂ)
      (H:∀i,HyperbolicMultiplierChart d (n i+1) (c i))
      (hσ:∀i,σ i^(d-1)=(d:ℂ)^(n i))
      (Copy:∀i,PrimitiveCopyMember (p:=n i+1) hd (H i).center),
      let N i:=actualNarrowCopy hd (Copy i).E (n i+1) (Copy i).A (Copy i).B (Copy i).r
      let U i:=domain (normalizedCriticalPolynomial d (n i) (σ i)) L (H i).center
      let E i:=parabolicReturnParameters d (n i+1)
      ∀{a b:ℂ}(ha:∀i,a∈N i)(hb:∀i,b∈N i),
      ∃D:∀i,DiskCoordinates (U i) (H i).center,
      ∃P:∀i,(z:↥(frontier (N i)\E i))→ActualRegularCopyLabelPacket (c:=(z:ℂ)) hd (Copy i),
        (∀y∈frontier (multibrotSet d),∃V:Set ℂ,∃m:ℕ,∃t:ℝ,0<t∧t<1∧IsOpen V∧y∈V∧
          ∀i:ℕ,∃C:Finset ℂ,C.card≤m∧(∀v∈C,v∈U i)∧
          ∀z:↥(frontier (N i)\E i),(P i z).model.a∈V→
            ∃v∈C,‖φ ((D i).ψ v) ((D i).ψ z)‖≤t)→a=b:=by
  obtain ⟨L₀,hL₀,hSize⟩:=actual_primitive_copy_size_from_regular_boundary_patches hd
  refine ⟨L₀,hL₀,?_⟩
  intro L hLL n hn hp c σ H hσ Copy N U E a b ha hb
  obtain ⟨D,P,hD⟩:=hSize L hLL n hp c σ H hσ Copy
  refine ⟨D,P,?_⟩
  intro hLocal
  obtain ⟨K,hK,hSizes⟩:=hD hLocal
  exact actual_common_primitive_copy_rigidity_from_uniform_size hd hn hp H Copy ha hb hK hSizes

end GeneralMultibrot.ActualPrimitiveTrueCopyRegularVariableBoundarySize
