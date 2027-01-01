/- The nonzero attracting fixed-point part of the actual eligible
graph has an exact multiplier criterion, without any moving
external-class projector. Forward implication uses a genuine
nearby connected proper return and exact rotation of its
straightening. Reverse implication uses the uniqueness of the
original polynomial's attracting orbit, so no boundary theorem
or straightening continuity is needed. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingVectorZeroEligible
public import GeneralMultibrot.ActualPrimitiveFixedMultiplierLabelRotation
public import GeneralMultibrot.ActualPrimitiveMarkedHybridMultiplier
public import GeneralMultibrot.HyperbolicComponents
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveWeakExactHybridEligibility GeneralMultibrot.ActualPrimitiveFrameUniversalTargetAnchor
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveFixedMultiplierLabelRotation
open GeneralMultibrot.ActualPrimitiveMarkedHybridMultiplier
open GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPeriodicParameterLanding (attracting_point_interior_filled)
open GeneralMultibrot.LittleCycleDynamics (iterate_holo)
namespace GeneralMultibrot.ActualPrimitiveHyperbolicGraphMultiplier
set_option maxHeartbeats 4500000

/-- A true normalized hybrid chart whose complete core is inside the
strict selected OO target gives literal eligibility, even when the
chart was not produced by an exterior-class projection. -/
theorem actual_strict_normalized_hybrid_eligible {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {g₀:ℂ→ℂ}{M U:Set ℂ}(X:ModelChart g₀ M U)
    (σ:ℂ)(L:ℝ)(Up:Set ℂ)(a c:ℂ)
    (hStrict:c∈X.openClass d (n+1) (coeffScale d n σ) L Up a)
    {Y:Set ℂ}{y:ℂ}(hY:y∈Y)(hy:y∈multibrotSet d)
    {K N:Set ℂ}(hKQ:K⊆X.Q)(hN:IsOpen N)(hKN:K⊆N)
    {J:ℂ≃ₜℂ}{β:BeltramiCoeff}(hJ:IsQCAnalytic J β)(hJ0:J 0=0)
    (hMap:J ''K=filledJuliaSet d y)
    (hConj:∀z∈N,J (normalizedReturn d (n+1) (coeffScale d n σ) c z)=criticalIter d y (J z))
    (hHybrid:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ J z):
    (c,y)∈ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y:=by
  have hEq:K=J.symm ''filledJuliaSet d y:=by rw[←hMap,image_image];simp
  have hK:IsCompact K:=hEq.symm ▸ (isCompact_filledJuliaSet hd y).image J.symm.continuous
  have hKc:IsPreconnected K:=hEq.symm ▸ ((connected_filledJulia_and_boundary hd hy).1.isPreconnected.image
      _ J.symm.continuous.continuousOn)
  have hKf:IsPreconnected Kᶜ:=by
    rw[hEq,←J.symm.image_compl]
    exact (filledJuliaSet_compl_connected hd y).isPreconnected.image _ J.symm.continuous.continuousOn
  have hZero:(0:ℂ)∈filledJuliaSet d y:=(mem_multibrotSet_iff_zero_mem_filled d y).1 hy
  have hJinv0:J.symm 0=0:=J.injective (by rw[J.apply_symm_apply,hJ0])
  have hK0:(0:ℂ)∈K:=hEq.symm ▸ (hJinv0 ▸ mem_image_of_mem J.symm hZero)
  obtain ⟨z,hz,hn⟩:=actual_model_uniform_filled_anchor hd hy
  have hn0:z≠0:=norm_ne_zero_iff.1 (ne_of_gt ((by norm_num:0<(1/4:ℝ)).trans_le hn))
  have hKn:K.Nontrivial:=hEq.symm ▸
    ⟨J.symm 0,mem_image_of_mem _ hZero,J.symm z,mem_image_of_mem _ hz,
      fun he=>hn0 (J.symm.injective he).symm⟩
  obtain ⟨W⟩:=actual_model_chart_weak_of_closure hd hp X (coeffScale d n σ)
    (coeff_scale_continuous d n σ) L Up (subset_closure hStrict)
  obtain ⟨R,hRU,hRV,hM,hExact,hSep,hLink,Jphys,βphys,hQphys,hZeroPhys,hImgPhys,Ophys,hOphys,hKOphys,hConjPhys,hAEphys⟩:=
    actual_weak_exact_hybrid_eligibility hd (by omega:0<n+1) X (coeffScale d n σ) W
      hK hKc hKf hKn hK0 hKQ hJ hJ0 hMap hN hKN hConj hHybrid
  exact ⟨hY,subset_closure hStrict,W,R,hRU,hRV,hM,hSep,hLink,
    Jphys,βphys,hQphys,hZeroPhys,hImgPhys,Ophys,hOphys,hKOphys,hConjPhys,hAEphys⟩

/-- Same fixed multiplier of the nearby true straightening and the
desired attracting model is already sufficient for the exact eligible
graph; the rotation does not change the physical filled core. -/
theorem actual_hyperbolic_multiplier_zero_eligible {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {g₀:ℂ→ℂ}{M U:Set ℂ}(X:ModelChart g₀ M U)
    (σ:ℂ)(L:ℝ)(Up:Set ℂ)(a c:ℂ)
    (hStrict:c∈X.openClass d (n+1) (coeffScale d n σ) L Up a)
    {Y:Set ℂ}{y b w z:ℂ}(hY:y∈Y)(hy:y∈multibrotSet d)
    (hw:criticalIter d y w=w)(hz:criticalIter d b z=z)
    (hz0:z≠0)(hMul:(d:ℂ)*w^(d-1)=(d:ℂ)*z^(d-1))
    {K N:Set ℂ}(hKQ:K⊆X.Q)(hN:IsOpen N)(hKN:K⊆N)
    {J:ℂ≃ₜℂ}{β:BeltramiCoeff}(hJ:IsQCAnalytic J β)(hJ0:J 0=0)
    (hMap:J ''K=filledJuliaSet d b)
    (hConj:∀u∈N,J (normalizedReturn d (n+1) (coeffScale d n σ) c u)=criticalIter d b (J u))
    (hHybrid:∀ᵐ u:ℂ,u∈K→DifferentiableAt ℂ J u):
    (c,y)∈ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y:=by
  obtain ⟨H,γ,hH,hH0,hHM,hHC,hHH⟩:=actual_same_fixed_multiplier_align_hybrid hd hw hz hz0 hMul
    hJ hJ0 hMap hConj hHybrid
  exact actual_strict_normalized_hybrid_eligible hd hp X σ L Up a c hStrict hY hy
    hKQ hN hKN hH hH0 hHM hHC hHH

/-- Any two attracting periodic points of the *same* actual
polynomial and same (not necessarily minimal) period have identical
return multipliers. -/
theorem actual_attracting_return_multiplier_unique {d p:ℕ}(hd:2≤d){c x z:ℂ}
    (hx:PeriodicPointOfPeriod d c x p)(hz:PeriodicPointOfPeriod d c z p)
    (hxA:‖cycleMultiplier d c x p‖<1)(hzA:‖cycleMultiplier d c z p‖<1):
    cycleMultiplier d c x p=cycleMultiplier d c z p:=by
  obtain ⟨i,hi⟩:=attracting_cycles_same_orbit hd hx hz hxA hzA
  rw [←hi,cycleMultiplier_periodic_shift hx]

/-- A moving label in the actual eligible graph forces the model
fixed-point multiplier to equal that of the actual original
normalized polynomial return. No a priori core equality between
independent chart choices is needed for this implication. -/
theorem actual_eligible_hyperbolic_multiplier_eq {d n:ℕ}(hd:2≤d)
    {g₀:ℂ→ℂ}{M U:Set ℂ}(X:ModelChart g₀ M U)
    (σ:ℂ)(L:ℝ)(Up:Set ℂ)(a c:ℂ)
    {Y:Set ℂ}{y w x:ℂ}
    (hΓ:(c,y)∈ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y)
    (hw:criticalIter d y w=w)(hAtt:‖(d:ℂ)*w^(d-1)‖<1)
    (hx:(criticalIter d c)^[n+1] x=x)
    (hxA:‖deriv ((criticalIter d c)^[n+1]) x‖<1):
    deriv ((criticalIter d c)^[n+1]) x=(d:ℂ)*w^(d-1):=by
  obtain ⟨_,_,W,R,_,_,hc,hSep,hLink,J,β,hJ,hJ0,hMap,N,hN,hKN,hConj,hAE⟩:=hΓ
  let z:=J.symm w
  have hwA:‖cycleMultiplier d y w 1‖<1:=by
    simpa[cycleMultiplier_succ,cycleMultiplier_zero,orbitPoint_zero] using hAtt
  have hwI:w∈interior (filledJuliaSet d y):=
    attracting_point_interior_filled hd
      ⟨by omega,by simpa only[orbitPoint,Function.iterate_one] using hw⟩ hwA
  have hzI:z∈interior (littleFill R.L):=by
    have hh:w∈J ''interior (littleFill R.L):=by rwa[J.image_interior,hMap]
    obtain ⟨v,hv,he⟩:=hh
    have he':v=z:=J.injective (he.trans (J.apply_symm_apply w).symm)
    exact he' ▸ hv
  have hzN:z∈N:=hKN (interior_subset hzI)
  have hzFix:(criticalIter d c)^[n+1] z=z:=by
    apply J.injective
    rw[hConj _ hzN,show J z=w from J.apply_symm_apply _,hw]
  have hD:=actual_marked_hybrid_multiplier_eq hN hJ hAE
    (iterate_holo d c (n+1)).differentiableOn hConj (p:=1) hzI
    (fun i hi=>by
      have he:i=0:=by omega
      subst i
      simpa using hzN)
    (by simpa only[Function.iterate_one] using hzFix)
    (by simpa only[Function.iterate_one] using differentiable_iterate d c (n+1) z)
    (by simpa only[Function.iterate_one] using differentiable_iterate d y 1 (J z))
  have hDz:deriv ((criticalIter d c)^[n+1]) z=(d:ℂ)*w^(d-1):=by
    simp only [Function.iterate_one,show J z=w from J.apply_symm_apply _] at hD
    rw[hD]
    simpa [cycleMultiplier_succ,cycleMultiplier_zero,orbitPoint_zero] using deriv_iterate_eq_cycleMultiplier d y w 1
  have hMulZ:‖cycleMultiplier d c z (n+1)‖<1:=by rw[←deriv_iterate_eq_cycleMultiplier,hDz];exact hAtt
  have hMulX:‖cycleMultiplier d c x (n+1)‖<1:=by rwa[←deriv_iterate_eq_cycleMultiplier]
  have hEq:=actual_attracting_return_multiplier_unique hd
    (show PeriodicPointOfPeriod d c x (n+1) from ⟨by omega,hx⟩)
    (show PeriodicPointOfPeriod d c z (n+1) from ⟨by omega,hzFix⟩) hMulX hMulZ
  simp only[←deriv_iterate_eq_cycleMultiplier,hDz] at hEq
  exact hEq
end GeneralMultibrot.ActualPrimitiveHyperbolicGraphMultiplier
