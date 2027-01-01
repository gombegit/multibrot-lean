/- The exact fixed-vector implication is valid for independently
moving model labels on the actual common physical target, provided
the actual projector's normalized hybrid core is in the output cap.
The uniform room theorem supplies that condition jointly. -/
module
public import GeneralMultibrot.ActualPrimitiveProjectorZeroEligibleGraph
public import GeneralMultibrot.ActualPrimitiveMovingNormalizedFilledRoom
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveWeakExactHybridEligibility GeneralMultibrot.ActualPrimitiveFrameUniversalTargetAnchor
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveOOWeakClosure GeneralMultibrot.ActualPrimitiveOOOpen
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveMovingNormalizedFilledRoom
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.RigidityGlobalTransfer (conjugateIter)
namespace GeneralMultibrot.ActualPrimitiveMovingVectorZeroEligible
set_option maxHeartbeats 4500000
set_option autoImplicit false

theorem actual_moving_vector_zero_is_eligible {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {g₀:ℂ→ℂ}{M U:Set ℂ}(X:ModelChart g₀ M U)
    (σ:ℂ)(L:ℝ)(Up:Set ℂ)(a c:ℂ)
    (hStrict:c∈X.openClass d (n+1) (coeffScale d n σ) L Up a)
    {Y:Set ℂ}{y:ℂ}(hY:y∈Y)(hy:y∈multibrotSet d)
    {V O:Set ℂ}(hO:IsOpen O)(hOV:O⊆V)(hV:V⊆X.Q)
    {q:Tan d V}{g:Tan d O}
    (hReturn:EqOn (fn q) (normalizedReturn d (n+1) (coeffScale d n σ) c) (closure V))
    {J:ℂ≃ₜℂ}{β:BeltramiCoeff}(hJ:IsQCAnalytic J β)(hJ0:J 0=0)
    (hHybrid:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ J z)
    (hKO:J ''filledJuliaSet d y⊆O)
    (hRet:EqOn (fn g) (conjugateIter d y J) (closure O))
    (hFixed:g=tanRestrict hOV q):
    (c,y)∈ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y:=by
  let K:=J ''filledJuliaSet d y
  have hK:IsCompact K:=(isCompact_filledJuliaSet hd y).image J.continuous
  have hKc:IsPreconnected K:=(connected_filledJulia_and_boundary hd hy).1.isPreconnected.image _ J.continuous.continuousOn
  have hKf:IsPreconnected Kᶜ:=by
    rw[show Kᶜ=J ''(filledJuliaSet d y)ᶜ from (J.image_compl _).symm]
    exact (filledJuliaSet_compl_connected hd y).isPreconnected.image _ J.continuous.continuousOn
  have hZero:(0:ℂ)∈filledJuliaSet d y:=(mem_multibrotSet_iff_zero_mem_filled d y).1 hy
  obtain ⟨z,hz,hn⟩:=actual_model_uniform_filled_anchor hd hy
  have hn0:z≠0:=norm_ne_zero_iff.1 (ne_of_gt ((by norm_num:0<(1/4:ℝ)).trans_le hn))
  have hKn:K.Nontrivial:=⟨J 0,mem_image_of_mem _ hZero,J z,mem_image_of_mem _ hz,
    fun he=>hn0 (J.injective he).symm⟩
  have hK0:(0:ℂ)∈K:=hJ0 ▸ mem_image_of_mem J hZero
  have hKQ:K⊆X.Q:=hKO.trans (hOV.trans hV)
  obtain ⟨γ,hJinvQC,hJinvAE⟩:=actual_inverse_hybrid_AE_full_core hJ
    (rfl: J ''filledJuliaSet d y=K) hHybrid
  have hJinv0:J.symm 0=0:=J.injective (by rw[J.apply_symm_apply,hJ0])
  have hImg:J.symm ''K=filledJuliaSet d y:=by
    change J.symm ''(J ''filledJuliaSet d y)=_
    rw[image_image];simp
  have hC:∀z∈O,J.symm (normalizedReturn d (n+1) (coeffScale d n σ) c z)=
      criticalIter d y (J.symm z):=by
    intro z hz
    apply J.injective
    rw[J.apply_symm_apply,←hReturn (subset_closure (hOV hz)),
      ←fn_tanRestrict_eq hOV q (subset_closure hz),←hFixed,hRet (subset_closure hz),conjugateIter]
  obtain ⟨W⟩:=actual_model_chart_weak_of_closure hd hp X (coeffScale d n σ)
    (coeff_scale_continuous d n σ) L Up (subset_closure hStrict)
  obtain ⟨R,hRU,hRV,hM,hExact,hSep,hLink,Jphys,βphys,hQphys,hZeroPhys,hImgPhys,Ophys,hOphys,hKOphys,hConjPhys,hAEphys⟩:=
    actual_weak_exact_hybrid_eligibility hd (by omega:0<n+1) X (coeffScale d n σ) W
      hK hKc hKf hKn hK0 hKQ hJinvQC hJinv0 hImg hO hKO hC hJinvAE
  exact ⟨hY,subset_closure hStrict,W,R,hRU,hRV,hM,hSep,hLink,
    Jphys,βphys,hQphys,hZeroPhys,hImgPhys,Ophys,hOphys,hKOphys,hConjPhys,hAEphys⟩

/-- Joint local inclusion for the moving projector's exact vector
zeros, on the SAME strict OO chart and SAME parameter map; all true
model caps are contained in the output by the literal principal
normalization estimates. -/
theorem actual_moving_vector_zeros_eligible_joint {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {g₀:ℂ→ℂ}{M U:Set ℂ}(X:ModelChart g₀ M U)
    (σ:ℂ)(L:ℝ)(Up:Set ℂ)(hUp:IsCompact (closure Up))(a c₀:ℂ)
    (hStrict:c₀∈X.openClass d (n+1) (coeffScale d n σ) L Up a)
    {Y:Set ℂ}{y:ℂ}{labels:ℕ→ℂ}
    (hY:∀j,labels j∈Y)(hLabels:∀j,labels j∈multibrotSet d)
    (hLim:Tendsto labels atTop (𝓝 y))
    {V O:Set ℂ}(hO:IsOpen O)(hOV:O⊆V)(hV:V⊆X.Q)
    (q:ℂ→Tan d V)(hq:ContinuousAt q c₀)
    (g:ℕ→Tan d V→Tan d O)
    (hReturn:∀ᶠ c in 𝓝 c₀,EqOn (fn (q c))
       (normalizedReturn d (n+1) (coeffScale d n σ) c) (closure V))
    {R:ℕ→ℂ≃ₜℂ}{G H:ℂ≃ₜℂ}
    (hR:∀z,Joint (fun j=>⇑(R j)) G z)
    (hExt:∀z∉filledJuliaSet d y,G z=H z)
    {D:(ℕ×Tan d V)→ℂ≃ₜℂ}{u:(ℕ×Tan d V)→ℂ}
    (hD:∀ε>0,∀ᶠ i in atTop×ˢ𝓝 (q c₀),∀z,dist (D i z) z<ε)
    (hAnchor:Tendsto (fun i:ℕ×Tan d V=>D i (R i.1 0)) (atTop×ˢ𝓝 (q c₀)) (𝓝 0))
    (hu:Tendsto u (atTop×ˢ𝓝 (q c₀)) (𝓝 1))
    (hBaseRoom:H ''filledJuliaSet d y⊆O)
    (hCharts:∀ᶠ i in atTop×ˢ𝓝 (q c₀),∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,
      IsQCAnalytic J β∧J 0=0∧
      (∀z,J z=u i*(D i (R i.1 z)-D i (R i.1 0)))∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels i.1)→DifferentiableAt ℂ J z)∧
      EqOn (fn (g i.1 i.2)) (conjugateIter d (labels i.1) J) (closure O)):
    ∀ᶠ i in atTop×ˢ𝓝 c₀,g i.1 (q i.2)=tanRestrict hOV (q i.2)→
      (i.2,labels i.1)∈ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y:=by
  let F:Filter (ℕ × ℂ):=atTop×ˢ𝓝 c₀
  let Q:ℕ × ℂ→ℕ×Tan d V:=fun i=>(i.1,q i.2)
  have hQ:Tendsto Q F (atTop×ˢ𝓝 (q c₀)):=
    tendsto_fst.prodMk (hq.tendsto.comp tendsto_snd)
  have hRoom:=actual_moving_normalized_filled_room hd hLim hR hExt hD hAnchor hu hO hBaseRoom
  have hOpen:=actual_model_openClass_isOpen X d (n+1) (coeffScale d n σ)
    (coeff_scale_continuous d n σ) L Up hUp a
  filter_upwards[tendsto_snd.eventually (hOpen.mem_nhds hStrict),
    tendsto_snd.eventually hReturn,hQ.eventually hRoom,hQ.eventually hCharts] with i hi hRet hRoom' hCharts' hFix
  obtain ⟨J,β,hJ,hJ0,hEq,hAE,hConj⟩:=hCharts'
  have hCore:J ''filledJuliaSet d (labels i.1)⊆O:=by
    rw [image_congr (fun z hz=>hEq z)]
    exact hRoom'
  exact actual_moving_vector_zero_is_eligible hd hp X σ L Up a i.2 hi
    (hY i.1) (hLabels i.1) hO hOV hV hRet hJ hJ0 hAE hCore hConj hFix

end GeneralMultibrot.ActualPrimitiveMovingVectorZeroEligible
