/- Joint holomorphic dependence of the ACTUAL principal solution
outside its fixed compact coefficient support. Use the existing
literal Cauchy formula, holomorphic inverse in C(K,ℂ), and a
bounded linear zero extension to L2. Thus no separate-variable
Hartogs assertion or evaluation on the fill is used. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedReferencePrincipal
public import Mathlib.Topology.ContinuousMap.Units
public import GeneralMultibrot.SeveralVariables
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped ENNReal NNReal
open NoWanderingDomains GeneralMultibrot.ActualMRMTL2Operators
open GeneralMultibrot.ActualMRMTHolomorphicCollar
open GeneralMultibrot.ActualMRMTCompactHolomorphicCollar
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
namespace GeneralMultibrot.ActualPrimitivePrincipalJointExterior
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem compactSeedBound {K : Set ℂ} [CompactSpace K] (g:C(K,ℂ))(z:ℂ):‖seedExt g z‖≤‖g‖*‖K.indicator (fun _=>(1:ℂ)) z‖:=by
    by_cases hz:z∈K
    · change ‖seedExt g (⟨z,hz⟩:K)‖≤_
      rw[seedExt_mem,indicator_of_mem hz,norm_one,mul_one]
      exact g.norm_coe_le_norm _
    · simp[seedExt_out _ hz,indicator_of_notMem hz]

theorem compactSeedMemLp {K : Set ℂ} [CompactSpace K] (hK : IsCompact K) (g:C(K,ℂ)):MemLp (seedExt g) 2 volume:=by
    have hInd:MemLp (K.indicator (fun _=>(1:ℂ))) 2 volume:=by
      rw[memLp_indicator_iff_restrict hK.isClosed.measurableSet.nullMeasurableSet]
      letI:IsFiniteMeasure (volume.restrict K):=⟨by
        rw[Measure.restrict_apply_univ];exact hK.measure_lt_top⟩
      exact memLp_const _
    exact hInd.of_le_mul (seedExt_measurable hK g).aestronglyMeasurable (.of_forall (compactSeedBound g))

/-- Continuous functions on the literal compact support, extended by
zero, give a bounded complex-linear map into global L². -/
def compactSeedToL2 {K:Set ℂ}(hK:IsCompact K):
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    C(K,ℂ)→L[ℂ]L2:=by
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  let Q(g:C(K,ℂ)):L2:=(compactSeedMemLp hK g).toLp (seedExt g)
  have hQ(g:C(K,ℂ)):(Q g:ℂ→ℂ)=ᵐ[volume] seedExt g:=MemLp.coeFn_toLp (compactSeedMemLp hK g)
  let L:C(K,ℂ)→ₗ[ℂ]L2:=
    {toFun:=Q
     map_add':=by
      intro g h;apply Lp.ext
      filter_upwards[hQ (g+h),hQ g,hQ h,Lp.coeFn_add (Q g) (Q h)] with z h1 h2 h3 h4
      simp only[Pi.add_apply] at h4
      change Q (g+h) z=(Q g+Q h) z
      rw[h4,h1,h2,h3,seedExt_add];rfl
     map_smul':=by
      intro c g;apply Lp.ext
      filter_upwards[hQ (c•g),hQ g,Lp.coeFn_smul c (Q g)] with z h1 h2 h3
      change Q (c•g) z=(c•Q g) z
      rw[h1,h3,seedExt_smul];simp only[Pi.smul_apply,h2] }
  refine L.mkContinuous ‖indicator2 K hK‖ (fun g=>?_ )
  change ‖Q g‖≤‖indicator2 K hK‖*‖g‖
  rw[mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards[hQ g,indicator2_ae K hK] with z h1 h2
  rw[h1,h2]
  exact compactSeedBound g z

theorem compactSeedToL2_ae {K:Set ℂ}(hK:IsCompact K):
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    ∀g:C(K,ℂ),(compactSeedToL2 hK g:ℂ→ℂ)=ᵐ[volume] seedExt g:=by
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  intro g
  exact MemLp.coeFn_toLp (compactSeedMemLp hK g)

/-- Holomorphic dependence of the physical Cauchy kernel on its
evaluation point, as an L² vector on the actual fixed support. -/
theorem actual_holomorphic_cauchy_kernel {K:Set ℂ}(hK:IsCompact K):
    ∃B:ℂ→L2,DifferentiableOn ℂ B Kᶜ∧
      ∀z(hz:z∉K),B z=kernel2 hK hz:=by
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  let D:C(K,ℂ):=⟨Subtype.val,continuous_subtypeVal⟩
  let CC:ℂ→ₗ[ℂ]C(K,ℂ):=
    {toFun:=fun z=>ContinuousMap.const K z
     map_add':=by intro x y;ext a;rfl
     map_smul':=by intro a x;ext y;rfl}
  let C:ℂ→L[ℂ]C(K,ℂ):=CC.mkContinuous 1 (fun z=>by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro w;change ‖z‖≤1*‖z‖;simp)
  let J(z:ℂ):C(K,ℂ):=D-C z
  have hJ:Differentiable ℂ J:=(differentiable_const D).sub C.differentiable
  have hUnit:∀z∈Kᶜ,IsUnit (J z):=by
    intro z hz
    apply (ContinuousMap.isUnit_iff_forall_ne_zero _).2
    intro w
    change (w:ℂ)-z≠0
    exact sub_ne_zero.2 (fun h=>hz (h ▸ w.2))
  let I(z:ℂ):C(K,ℂ):=Ring.inverse (J z)
  have hI:DifferentiableOn ℂ I Kᶜ:=hJ.differentiableOn.inverse hUnit
  have hIEq:∀z∈Kᶜ,∀w:K,I z w=((w:ℂ)-z)⁻¹:=by
    intro z hz w
    have he:=congrArg (fun f:C(K,ℂ)=>f w) (Ring.mul_inverse_cancel (J z) (hUnit z hz))
    change ((w:ℂ)-z)*I z w=1 at he
    rw[←one_div]
    have hne : (w:ℂ)-z ≠ 0 := sub_ne_zero.2 (fun h=>hz (h ▸ w.2))
    apply (eq_div_iff hne).2
    simpa only[mul_comm] using he
  let B(z:ℂ):L2:=compactSeedToL2 hK (I z)
  refine ⟨B,(compactSeedToL2 hK).differentiable.comp_differentiableOn hI,?_⟩
  intro z hz
  apply Lp.ext
  filter_upwards[compactSeedToL2_ae hK (I z),kernel2_ae hK hz] with w h1 h2
  change B z w=kernel2 hK hz w
  rw[h1,h2]
  by_cases hw:w∈K
  · change seedExt (I z) (⟨w,hw⟩:K)=collarKernel K z w
    rw[seedExt_mem,hIEq z hz];simp[collarKernel,hw]
  · simp[seedExt_out _ hw,collarKernel,hw]

/-- Joint holomorphic principal map on parameter ball times the
complement of a fixed compact support, WITH actual principal solution
identity. No value at critical orbit inside K is assumed analytic. -/
theorem actual_principal_joint_exterior {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    {P:Set E}(hP:IsOpen P)(b:E→BeltramiCoeff)(F:E→ℂ→ℂ)
    (hF:∀p∈P,IsPrincipalSolution (b p) (F p))
    (hb:DifferentiableOn ℂ (fun p=>coeffInf (b p)) P)
    {K:Set ℂ}(hK:IsCompact K)(hSupp:∀p∈P,∀z∉K,(b p).μ z=0):
    AnalyticOnNhd ℂ (fun q:E × ℂ=>F q.1 q.2) (P×ˢKᶜ):=by
  obtain ⟨B,hB,hBker⟩:=actual_holomorphic_cauchy_kernel hK
  let S(p:E):L2:=solveField K hK (coeffInf (b p))
  have hS:DifferentiableOn ℂ S P:=solveField_differentiableOn hb
    (fun p _=>(coeffInf_norm (b p)).trans_lt (b p).normInf_lt_one) K hK
  let G(q:E × ℂ):ℂ:=q.2-(1/(Real.pi:ℂ))*cauchyPair (S q.1) (B q.2)
  have hG:DifferentiableOn ℂ G (P×ˢKᶜ):=by
    have h1:DifferentiableOn ℂ (fun q:E × ℂ=>cauchyPair (S q.1)) (P×ˢKᶜ):=
      cauchyPair.differentiable.comp_differentiableOn (hS.comp differentiableOn_fst (fun q hq=>hq.1))
    have h2:DifferentiableOn ℂ (fun q:E × ℂ=>B q.2) (P×ˢKᶜ):=
      hB.comp differentiableOn_snd (fun q hq=>hq.2)
    exact differentiableOn_snd.sub ((differentiableOn_const _).mul (h1.clm_apply h2))
  have hEq:EqOn G (fun q:E × ℂ=>F q.1 q.2) (P×ˢKᶜ):=by
    intro q hq
    have he:=actual_principal_collar_formula (hF q.1 hq.1) hK (hSupp q.1 hq.1) hq.2
    change G q = F q.1 q.2
    rw[he]
    dsimp[G]
    rw[hBker q.2 hq.2]
    change q.2-(1/(Real.pi:ℂ))*cauchyPair (S q.1) (kernel2 hK hq.2)=
      q.2+(-(1/(Real.pi:ℂ)))*cauchyPair (S q.1) (kernel2 hK hq.2)
    ring
  have hD : DifferentiableOn ℂ (fun q:E × ℂ=>F q.1 q.2) (P×ˢKᶜ) :=
    hG.congr (fun q hq=>(hEq hq).symm)
  exact GeneralMultibrot.SeveralVariables.analytic_of_diff (hP.prod hK.isClosed.isOpen_compl) hD

end GeneralMultibrot.ActualPrimitivePrincipalJointExterior
