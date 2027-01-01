/- The other local direction of the compact graph proof: an exact
residual-vector zero of the actual constructed projector on a common
physical subcap is an ACTUAL marked primitive original return in the
same strict atlas chart. No assumed scalar-zero eligibility. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
public import GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
public import GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
public import GeneralMultibrot.ActualPrimitiveOOOpen
public import GeneralMultibrot.ActualPrimitiveFrameUniversalTargetAnchor
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveWeakExactHybridEligibility GeneralMultibrot.ActualPrimitiveFrameUniversalTargetAnchor
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveOOWeakClosure GeneralMultibrot.ActualPrimitiveOOOpen
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
namespace GeneralMultibrot.ActualPrimitiveProjectorZeroEligibleGraph
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_projector_fixed_zero_is_eligible {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {g₀:ℂ→ℂ}{M U:Set ℂ}(X:ModelChart g₀ M U)
    (σ:ℂ)(L:ℝ)(Up:Set ℂ)(a c:ℂ)
    (hStrict:c∈X.openClass d (n+1) (coeffScale d n σ) L Up a)
    {Y:Set ℂ}{y:ℂ}(hY:y∈Y)(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{V:Set ℂ}{q₀:Tan d V}
    {s' s h b k e:ℝ}(hk:0<k)(he:0<e)
    {χ:ℂ→ℝ}(P:Projection d y H V q₀ s' s h b k e χ)
    (hV:V⊆X.Q)
    {q:Tan d V}(hq:q∈ball q₀ P.ε)
    (hReturn:EqOn (fn q) (normalizedReturn d (n+1) (coeffScale d n σ) c) (closure V))
    (hFixed:P.proj q=tanRestrict P.sub q):
    (c,y)∈ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y:=by
  let J:=P.J q
  let O:=cap d y H e
  let K:=J ''filledJuliaSet d y
  have hO:IsOpen O:=isOpen_lt (matedGreen_continuous hd y H) continuous_const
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
  have hJ0:J 0=0:=P.Jzero _ hq
  have hK0:(0:ℂ)∈K:=hJ0 ▸ mem_image_of_mem J hZero
  have hdpos:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hHeight:0<(k/(d:ℝ)+e)/2:=by positivity
  have hKO:K⊆O:=by
    apply (image_mono ?_).trans (P.inner _ hq)
    intro z hz
    change greenPotential d y z ≤ (k/(d:ℝ)+e)/2
    rw[greenPotential_zero_of_mem_filled hd hz]
    exact hHeight.le
  have hKQ:K⊆X.Q:=hKO.trans (P.sub.trans hV)
  obtain ⟨γ,hJinvQC,hJinvAE⟩:=actual_inverse_hybrid_AE_full_core
    (P.Jqc _ hq) (rfl: J ''filledJuliaSet d y=K) (P.hybrid _ hq)
  have hJinv0:J.symm 0=0:=J.injective (by rw[J.apply_symm_apply,hJ0])
  have hImg:J.symm ''K=filledJuliaSet d y:=by
    change J.symm '' (J ''filledJuliaSet d y)=_
    rw[image_image]
    simp
  have hC:∀z∈O,J.symm (normalizedReturn d (n+1) (coeffScale d n σ) c z)=
      criticalIter d y (J.symm z):=by
    intro z hz
    apply J.injective
    rw[J.apply_symm_apply]
    rw[←hReturn (subset_closure (P.sub hz)),
      ←fn_tanRestrict_eq P.sub q (subset_closure hz),←hFixed,P.ret _ hq _ (subset_closure hz)]
  obtain ⟨W⟩:=actual_model_chart_weak_of_closure hd hp X (coeffScale d n σ)
    (coeff_scale_continuous d n σ) L Up (subset_closure hStrict)
  obtain ⟨R,hRU,hRV,hM,hExact,hSep,hLink,Jphys,βphys,hQphys,hZeroPhys,hImgPhys,Ophys,hOphys,hKOphys,hConjPhys,hAEphys⟩:=
    actual_weak_exact_hybrid_eligibility hd (by omega:0<n+1) X (coeffScale d n σ) W
      hK hKc hKf hKn hK0 hKQ hJinvQC hJinv0 hImg hO hKO hC hJinvAE
  exact ⟨hY,subset_closure hStrict,W,R,hRU,hRV,hM,hSep,hLink,
    Jphys,βphys,hQphys,hZeroPhys,hImgPhys,Ophys,hOphys,hKOphys,hConjPhys,hAEphys⟩

/-- Strict OO persistence yields the genuine local graph inclusion for
all exact fixed residual vectors near the chosen physical parameter. -/
theorem actual_local_projector_zeros_eligible {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {g₀:ℂ→ℂ}{M U:Set ℂ}(X:ModelChart g₀ M U)
    (σ:ℂ)(L:ℝ)(Up:Set ℂ)(hUp:IsCompact (closure Up))(a c₀:ℂ)
    (hStrict:c₀∈X.openClass d (n+1) (coeffScale d n σ) L Up a)
    {Y:Set ℂ}{y:ℂ}(hY:y∈Y)(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{V:Set ℂ}(q:ℂ→Tan d V)(hq:ContinuousAt q c₀)
    {s' s h b k e:ℝ}(hk:0<k)(he:0<e)
    {χ:ℂ→ℝ}(P:Projection d y H V (q c₀) s' s h b k e χ)
    (hV:V⊆X.Q)
    (hReturn:∀ᶠ c in 𝓝 c₀,EqOn (fn (q c))
       (normalizedReturn d (n+1) (coeffScale d n σ) c) (closure V)):
    ∀ᶠ c in 𝓝 c₀,P.proj (q c)=tanRestrict P.sub (q c)→
      (c,y)∈ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y:=by
  have hOpen:=actual_model_openClass_isOpen X d (n+1) (coeffScale d n σ)
    (coeff_scale_continuous d n σ) L Up hUp a
  have hNear:∀ᶠ c in 𝓝 c₀,q c∈ball (q c₀) P.ε:=
    hq.tendsto.eventually_mem (ball_mem_nhds _ P.εpos)
  filter_upwards[hOpen.mem_nhds hStrict,hNear,hReturn] with c hc hq' hr hFixed
  exact actual_projector_fixed_zero_is_eligible hd hp X σ L Up a c hc hY hy hk he P hV hq' hr hFixed
end GeneralMultibrot.ActualPrimitiveProjectorZeroEligibleGraph
