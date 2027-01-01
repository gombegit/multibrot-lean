/- Actual normalized compact-family output in the literal closed
complex Banach slice Tan d W, with parameter Fréchet derivative
in that slice (not only evaluation-point differentiability).
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveNormalizedInteriorFamily
public import GeneralMultibrot.ActualPrimitiveJointCompactHolomorphic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.ContinuousMap.Compact
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Asymptotics
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveJointCompactHolomorphic
namespace GeneralMultibrot.ActualPrimitiveNormalizedTanFamily
set_option autoImplicit false
set_option maxHeartbeats 6500000
variable {E B:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
  [NormedAddCommGroup B][NormedSpace ℂ B]

/-- A derivative into the ambient space of a map locally taking
values in a closed submodule already has range in that submodule.
The line slope avoids an unproved complemented-subspace assumption. -/
theorem actual_closed_submodule_derivative_range
    (M:Submodule ℂ B)(hM:IsClosed (M:Set B))
    {P:Set E}(hP:IsOpen P){p:E}(hp:p∈P){f:E→B}
    (hf:∀q∈P,f q∈M){L:E→L[ℂ]B}(hL:HasFDerivAt f L p):
    ∀v:E,L v∈M:=by
  intro v
  let g:ℂ→B:=fun t=>f (p+t•v)
  have hLine:HasDerivAt (fun t:ℂ=>p+t•v) v 0:=by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const v).const_add p
  have hg:HasDerivAt g (L v) 0:=by
    have hF:HasFDerivAt f L (p+(0:ℂ)•v):=by simpa using hL
    exact hF.comp_hasDerivAt 0 hLine
  have hMem:∀ᶠ t in 𝓝[≠] (0:ℂ),t⁻¹•(g (0+t)-g 0)∈M:=by
    have hc:ContinuousAt (fun t:ℂ=>p+t•v) 0:=hLine.continuousAt
    have hh:∀ᶠ t in 𝓝 (0:ℂ),p+t•v∈P:=
      hc.tendsto.eventually_mem (hP.mem_nhds (by simpa using hp))
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with t ht
    simp only[g,zero_add,zero_smul,add_zero]
    exact M.smul_mem _ (M.sub_mem (hf _ ht) (hf _ hp))
  exact hM.mem_of_tendsto hg.tendsto_slope_zero hMem

/-- Genuine Banach differentiability of a map with values in a
closed, possibly non-complemented submodule. -/
theorem actual_closed_submodule_family
    (M:Submodule ℂ B)(hM:IsClosed (M:Set B))
    {P:Set E}(hP:IsOpen P){f:E→B}(hf:DifferentiableOn ℂ f P)
    (hMem:∀p∈P,f p∈M):
    ∃g:E→M,DifferentiableOn ℂ g P∧∀p∈P,(g p:B)=f p:=by
  classical
  let g(p:E):M:=if hp:p∈P then ⟨f p,hMem p hp⟩ else 0
  have he(p:E)(hp:p∈P):(g p:B)=f p:=by simp[g,hp]
  refine ⟨g,?_,he⟩
  intro p hp
  let L:=fderiv ℂ f p
  have hL:HasFDerivAt f L p:=(hf p hp).differentiableAt (hP.mem_nhds hp) |>.hasFDerivAt
  let J:E→L[ℂ]M:=L.codRestrict M (actual_closed_submodule_derivative_range M hM hP hp hMem hL)
  have hLittle:(fun q=>g q-g p-J (q-p))=o[𝓝 p] fun q=>q-p:=by
    apply Asymptotics.isLittleO_norm_left.1
    apply hL.isLittleO.norm_left.congr'
    · filter_upwards [hP.mem_nhds hp] with q hq
      change ‖f q-f p-L (q-p)‖=‖(g q:B)-(g p:B)-(J (q-p):B)‖
      rw[he q hq,he p hp]
      rfl
    · exact EventuallyEq.rfl
  exact (HasFDerivAt.of_isLittleO hLittle).differentiableAt.differentiableWithinAt

/-- Actual normalized holomorphic family on a fixed bounded
physical W. Its output fn is the same literal normalized return on
closure W; z^d is subtracted once, not fitted from samples. -/
theorem actual_normalized_tan_family
    {P:Set E}{U W:Set ℂ}{d:ℕ}(hd:0<d)
    (hP:IsOpen P)(hU:IsOpen U)(hW:IsOpen W)(hWb:Bornology.IsBounded W)
    (h0:(0:ℂ)∈W)(hWU:closure W⊆U)
    {F:E × ℂ→ℂ}(hF:AnalyticOnNhd ℂ F (P×ˢU))
    (hN:∀p∈P,Nrm d (fun z=>F (p,z))):
    ∃g:E→Tan d W,DifferentiableOn ℂ g P∧
      ∀p∈P,∀z∈closure W,fn (g p) z=F (p,z):=by
  let K:=closure W
  have hK:IsCompact K:=hWb.isCompact_closure
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  obtain ⟨G,hG,hGE⟩:=actual_joint_holomorphic_compact_family hP hU hK hWU hF
  let CPow:C(K,ℂ):=⟨fun z=>(z:ℂ)^d,continuous_subtype_val.pow d⟩
  let A₀:C(K,ℂ)→ₗ[ℂ]BoundedContinuousFunction K ℂ:=
    { toFun:=BoundedContinuousFunction.mkOfCompact
      map_add':=BoundedContinuousFunction.mkOfCompact_add
      map_smul':=fun c f=>by ext z;rfl}
  let A:C(K,ℂ)→L[ℂ]BoundedContinuousFunction K ℂ:=
    A₀.mkContinuous 1 (fun f=>by
      change ‖BoundedContinuousFunction.mkOfCompact f‖≤1*‖f‖
      rw[BoundedContinuousFunction.norm_mkOfCompact,one_mul])
  let H(p:E):BoundedContinuousFunction K ℂ:=A (G p-CPow)
  have hH:DifferentiableOn ℂ H P:=A.differentiable.comp_differentiableOn (hG.sub_const CPow)
  have hM(p:E)(hp:p∈P):H p∈Tan d W:=by
    let L(z:ℂ):ℂ:=F (p,z)-z^d
    have hL:AnalyticOnNhd ℂ L U:=fun z hz=>
      ((hF (p,z) ⟨hp,hz⟩).comp (analyticAt_const.prod analyticAt_id)).sub (analyticAt_id.pow d)
    have hD:DiffContOnCl ℂ L W:=⟨hL.differentiableOn.mono (subset_closure.trans hWU),hL.continuousOn.mono hWU⟩
    have hN':(fun z=>L z-L 0)=O[𝓝 0] fun z:ℂ=>z^(d+1):=by
      refine (hN p hp).congr_left ?_
      intro z
      simp only[L,zero_pow hd.ne',sub_zero];ring
    exact ⟨L,hD,fun z=>by
      change G p z-(z:ℂ)^d=_
      rw[hGE p hp z],hN'⟩
  letI:CompleteSpace (Tan d W):=GeneralMultibrot.ActualPrimitiveBanachSlice.complete hd hW h0
  have hClosed:IsClosed (Tan d W:Set (BoundedContinuousFunction K ℂ)):=
    (completeSpace_coe_iff_isComplete.1 (inferInstance:CompleteSpace (Tan d W))).isClosed
  obtain ⟨g,hg,hgE⟩:=actual_closed_submodule_family (Tan d W) hClosed hP hH hM
  refine ⟨g,hg,?_⟩
  intro p hp z hz
  rw[fn_of _ hz]
  have he:=congrArg (fun h:BoundedContinuousFunction K ℂ=>h ⟨z,hz⟩) (hgE p hp)
  rw[he]
  change G p ⟨z,hz⟩-z^d+z^d=F (p,z)
  rw[hGE p hp ⟨z,hz⟩]
  ring
end GeneralMultibrot.ActualPrimitiveNormalizedTanFamily
