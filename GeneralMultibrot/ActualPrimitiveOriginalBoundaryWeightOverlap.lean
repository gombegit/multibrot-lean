/- Physical parameter residual orders for two independent actual
normalized polynomial Banach families, using their literal common
larger source. Domain differences do not alter their multiplicity. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryScalarActualCore
public import GeneralMultibrot.ActualPrimitiveOriginalBanachFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveBoundaryScalarWithCore
open GeneralMultibrot.ActualPrimitiveBoundaryScalarBiggerSource
open GeneralMultibrot.ActualPrimitiveOriginalBanachFamily
open GeneralMultibrot.ActualPrimitiveMarkedCrossChartCommon
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveCenterRadius
namespace GeneralMultibrot.ActualPrimitiveOriginalBoundaryWeightOverlap
set_option autoImplicit false
set_option maxHeartbeats 6000000

private theorem actual_boundary_transport_eval {d:ℕ}{y:ℂ}{X:Set ℂ}{p r:Tan d X}
    (h:p=r)(S:BoundaryScalar d y X p):
    (h ▸ S:BoundaryScalar d y X r).eval=S.eval:=by subst r;rfl

private theorem actual_boundary_transport_H {d:ℕ}{y:ℂ}{X:Set ℂ}{p r:Tan d X}
    (h:p=r)(S:BoundaryScalar d y X p):
    (h ▸ S:BoundaryScalar d y X r).H=S.H:=by subst r;rfl

theorem actual_original_boundary_weight_overlap
    {d n:ℕ}(hd:2≤d){σ c y:ℂ}(hy:y∈frontier (multibrotSet d))
    (hσ:σ^(d-1)=(d:ℂ)^n)(hA:coeffScale d n σ c≠0)
    {U V:Set ℂ}(hUb:IsBounded U)(hVb:IsBounded V)
    {q₁:ℂ→Tan d U}{q₂:ℂ→Tan d V}
    (hRet₁:∀ᶠ z in 𝓝 c,EqOn (fn (q₁ z))
      (GeneralMultibrot.ActualPrimitiveWeakFixedTrap.normalizedReturn d (n+1) (coeffScale d n σ) z) (closure U))
    (hRet₂:∀ᶠ z in 𝓝 c,EqOn (fn (q₂ z))
      (GeneralMultibrot.ActualPrimitiveWeakFixedTrap.normalizedReturn d (n+1) (coeffScale d n σ) z) (closure V))
    (S:BoundaryScalar d y U (q₁ c))(T:BoundaryScalar d y V (q₂ c))
    (hCore:S.H ''filledJuliaSet d y=T.H ''filledJuliaSet d y):
    analyticOrderNatAt (T.eval∘q₂) c=analyticOrderNatAt (S.eval∘q₁) c:=by
  obtain ⟨r,hr⟩:=(hUb.union hVb).subset_ball (0:ℂ)
  let Z:=ball (0:ℂ) (max r 1)
  have hUZ:U⊆Z:=subset_union_left.trans (hr.trans (ball_subset_ball (le_max_left _ _)))
  have hVZ:V⊆Z:=subset_union_right.trans (hr.trans (ball_subset_ball (le_max_left _ _)))
  have hZ0:(0:ℂ)∈Z:=mem_ball_self ((by norm_num:(0:ℝ)<1).trans_le (le_max_right _ _))
  let Ω:Set ℂ:={z|coeffScale d n σ z≠0}
  have hΩ:IsOpen Ω:=isOpen_ne_fun (coeff_scale_continuous d n σ) continuous_const
  have hcΩ:c∈Ω:=hA
  obtain ⟨q,hq,hRet⟩:=actual_original_normalized_Banach_family hd σ hσ (U:=Ω) (V:=Z)
    isBounded_ball (fun z hz=>hz)
  have hRetZ:∀ᶠ z in 𝓝 c,EqOn (fn (q z))
      (GeneralMultibrot.ActualPrimitiveWeakFixedTrap.normalizedReturn d (n+1) (coeffScale d n σ) z) (closure Z):=
    (Filter.eventually_mem_set.mpr (hΩ.mem_nhds hcΩ)).mono fun z hz=>hRet z hz
  have hEq₁:∀ᶠ z in 𝓝 c,q₁ z=tanRestrict hUZ (q z):=by
    filter_upwards[hRetZ,hRet₁] with z hz h1
    exact (actual_original_tan_restriction_eq hUZ hz h1).symm
  have hEq₂:∀ᶠ z in 𝓝 c,q₂ z=tanRestrict hVZ (q z):=by
    filter_upwards[hRetZ,hRet₂] with z hz h2
    exact (actual_original_tan_restriction_eq hVZ hz h2).symm
  let S':BoundaryScalar d y U (tanRestrict hUZ (q c)):=hEq₁.self_of_nhds ▸ S
  let T':BoundaryScalar d y V (tanRestrict hVZ (q c)):=hEq₂.self_of_nhds ▸ T
  have hS':S'.eval=S.eval:=actual_boundary_transport_eval hEq₁.self_of_nhds S
  have hT':T'.eval=T.eval:=actual_boundary_transport_eval hEq₂.self_of_nhds T
  have hSH:S'.H=S.H:=actual_boundary_transport_H hEq₁.self_of_nhds S
  have hTH:T'.H=T.H:=actual_boundary_transport_H hEq₂.self_of_nhds T
  have hCore':S'.H ''filledJuliaSet d y=T'.H ''filledJuliaSet d y:=by
    rwa[hSH,hTH]
  have hOrder:=actual_boundary_scalar_different_source_order hd hy isOpen_ball hZ0 isBounded_ball
    hUZ hVZ (hq c hcΩ) S' T' hCore'
  have hEqS:(S.eval∘q₁)=ᶠ[𝓝 c]fun z=>S'.eval (tanRestrict hUZ (q z)):=by
    filter_upwards[hEq₁] with z hz
    rw[hS'];exact congrArg S.eval hz
  have hEqT:(T.eval∘q₂)=ᶠ[𝓝 c]fun z=>T'.eval (tanRestrict hVZ (q z)):=by
    filter_upwards[hEq₂] with z hz
    rw[hT'];exact congrArg T.eval hz
  exact (congrArg ENat.toNat (analyticOrderAt_congr hEqT)).trans
    (hOrder.trans (congrArg ENat.toNat (analyticOrderAt_congr hEqS)).symm)
end GeneralMultibrot.ActualPrimitiveOriginalBoundaryWeightOverlap
