/- Every retained boundary scalar whose normalized return is the
actual physical polynomial in a genuine chart has an actual marked
little filled set. This identifies the weight core, not merely an
abstract same-label hybrid model. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryScalarBiggerSource
public import GeneralMultibrot.ActualPrimitiveWeakExactHybridEligibility
public import GeneralMultibrot.ActualPrimitiveNormalizedMarkedSameCore
public import GeneralMultibrot.ActualPrimitiveProjectorZeroEligibleGraph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveBoundaryScalarWithCore
open GeneralMultibrot.ActualPrimitiveBoundaryScalarBiggerSource
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveWeakExactHybridEligibility
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveNormalizedMarkedSameCore
open GeneralMultibrot.ActualPrimitiveFrameUniversalTargetAnchor
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry (coeffScale coeff_scale_continuous)
namespace GeneralMultibrot.ActualPrimitiveBoundaryScalarActualCore
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem actual_boundary_scalar_actual_core
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {g:ℂ→ℂ}{K U:Set ℂ}(A:ModelChart g K U)
    (σ:ℂ)(L:ℝ)(Up:Set ℂ)(a c:ℂ)
    (hWeak:c∈closure (A.openClass d (n+1) (coeffScale d n σ) L Up a))
    {y:ℂ}(hy:y∈multibrotSet d)
    {X:Set ℂ}{q₀:Tan d X}
    (hRet:EqOn (fn q₀) (normalizedReturn d (n+1) (coeffScale d n σ) c) X)
    (S:BoundaryScalar d y X q₀)
    (hKQ:S.H ''filledJuliaSet d y⊆A.Q):
    ∃R:MarkedReturnData d (n+1) c,c∈multibrotSet d∧
      (fun z:ℂ=>coeffScale d n σ c*z) ''littleFill R.L=S.H ''filledJuliaSet d y:=by
  let F:=S.H ''filledJuliaSet d y
  have hF:IsCompact F:=(isCompact_filledJuliaSet hd y).image S.H.continuous
  have hFc:IsPreconnected F:=(connected_filledJulia_and_boundary hd hy).1.isPreconnected.image _
    S.H.continuous.continuousOn
  have hFf:IsPreconnected Fᶜ:=by
    rw[show Fᶜ=S.H ''(filledJuliaSet d y)ᶜ from (S.H.image_compl _).symm]
    exact (filledJuliaSet_compl_connected hd y).isPreconnected.image _ S.H.continuous.continuousOn
  have h0:(0:ℂ)∈filledJuliaSet d y:=(mem_multibrotSet_iff_zero_mem_filled d y).1 hy
  obtain ⟨z,hz,hn⟩:=actual_model_uniform_filled_anchor hd hy
  have hn0:z≠0:=norm_ne_zero_iff.1 (ne_of_gt ((by norm_num:0<(1/4:ℝ)).trans_le hn))
  have hFn:F.Nontrivial:=⟨S.H 0,mem_image_of_mem _ h0,S.H z,mem_image_of_mem _ hz,
    fun he=>hn0 (S.H.injective he).symm⟩
  have hF0:(0:ℂ)∈F:=S.zero ▸ mem_image_of_mem S.H h0
  obtain ⟨γ,hInv,hInvAE⟩:=GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs.actual_inverse_hybrid_AE_full_core S.qc
    (rfl:S.H ''filledJuliaSet d y=F) S.ae
  have hInv0:S.H.symm 0=0:=S.H.injective (by rw[S.H.apply_symm_apply,S.zero])
  have hImg:S.H.symm ''F=filledJuliaSet d y:=by
    change S.H.symm '' (S.H ''filledJuliaSet d y)=_
    rw[image_image];simp
  have hC:∀z∈S.O,S.H.symm (normalizedReturn d (n+1) (coeffScale d n σ) c z)=
      criticalIter d y (S.H.symm z):=by
    intro z hz
    apply S.H.injective
    rw[S.H.apply_symm_apply,←hRet (S.Osub hz),S.conj hz,conjugateIter]
  obtain ⟨W⟩:=actual_model_chart_weak_of_closure hd hp A (coeffScale d n σ)
    (coeff_scale_continuous d n σ) L Up hWeak
  obtain ⟨R,_,_,hM,hExact,_⟩:=actual_weak_exact_hybrid_eligibility hd (by omega:0<n+1)
    A (coeffScale d n σ) W hF hFc hFf hFn hF0 hKQ hInv hInv0 hImg S.Oopen S.core hC hInvAE
  exact ⟨R,hM,hExact⟩

theorem actual_boundary_scalar_actual_core_equal
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {σ c y:ℂ}(hy:y∈multibrotSet d)(hc:c∈multibrotSet d)
    (hA:coeffScale d n σ c≠0)
    {X V:Set ℂ}{q₀:Tan d X}{r₀:Tan d V}
    (hRet:EqOn (fn q₀) (normalizedReturn d (n+1) (coeffScale d n σ) c) X)
    (S:BoundaryScalar d y X q₀)(T:BoundaryScalar d y V r₀)
    (R₁ R₂:MarkedReturnData d (n+1) c)
    (hR₁:(fun z:ℂ=>coeffScale d n σ c*z) ''littleFill R₁.L=S.H ''filledJuliaSet d y)
    (hR₂:(fun z:ℂ=>coeffScale d n σ c*z) ''littleFill R₂.L=T.H ''filledJuliaSet d y):
    S.H ''filledJuliaSet d y=T.H ''filledJuliaSet d y:=by
  have hMap:S.H.symm ''(S.H ''filledJuliaSet d y)=filledJuliaSet d y:=by
    rw[image_image];simp
  have hC:∀z∈S.O,S.H.symm (normalizedReturn d (n+1) (coeffScale d n σ) c z)=
      criticalIter d y (S.H.symm z):=by
    intro z hz
    apply S.H.injective
    rw[S.H.apply_symm_apply,←hRet (S.Osub hz),S.conj hz,conjugateIter]
  exact actual_normalized_marked_same_core hd (by omega:0<n+1) hc hy R₁ R₂ hA
    hR₁ hR₂ S.H.symm hMap S.Oopen S.core hC
end GeneralMultibrot.ActualPrimitiveBoundaryScalarActualCore
