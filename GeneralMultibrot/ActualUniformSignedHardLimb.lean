/-
Private actual uniform hard-record whole-limb theorem, both signs.
The positive theorem applied to the reflected physical chain uses
the SAME coefficient and denominator cutoff. Exact root uniqueness
and equality of normalized anchored closed charts put both signs
on ONE and the SAME actual chart, including its conformal radius.
-/
module
public import GeneralMultibrot.ActualSatelliteLinkConjugation
public import GeneralMultibrot.ActualUniformPositiveHardLimb
public import GeneralMultibrot.ActualBasinRadialInvariant
public import GeneralMultibrot.ActualRootDoubleRayUnique

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualSatelliteConjugation GeneralMultibrot.ActualSatelliteLinkConjugation
open GeneralMultibrot.ActualSatelliteClosedLimb GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.UnboundedActualDelayChain
open GeneralMultibrot.ActualRootDoubleRayUnique GeneralMultibrot.SatelliteTwoParameterRays
open GeneralMultibrot.ActualParamRayExterior
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open scoped Real ComplexConjugate
noncomputable section
namespace GeneralMultibrot.ActualSibling21
set_option maxHeartbeats 2400000

/-- Any two physical closed multiplier charts of the same satellite
center, based at the actual marked parent-root boundary point, are
literally identical on the closed disk. Their open-chart derivatives
at the center are also identical. The chosen real parent-root is
identified from the exact periodic two-ray boundary census. -/
theorem actual_marked_closed_multiplier_chart_unique {d p k:ℕ}(hd:2≤d)(hk:2≤k)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c b:ℂ}(hc:IsCenter d c (p*k))
    (A:HyperbolicMultiplierChart d (p*k) c)(B:HyperbolicMultiplierChart d (p*k) b)
    (hComp:connectedComponentIn (hyperbolicLocus d) b=connectedComponentIn (hyperbolicLocus d) c)
    (F G:ℂ→ℂ)(hA0:A.ψ 0=c)(hB0:B.ψ 0=c)
    (hF:ContinuousOn F (closedBall 0 1))(hG:ContinuousOn G (closedBall 0 1))
    (hFE:EqOn F A.ψ (ball 0 1))(hGE:EqOn G B.ψ (ball 0 1))
    (hFI:InjOn F (closedBall 0 1))(hGI:InjOn G (closedBall 0 1))
    (hFImg:F '' closedBall 0 1=closure (connectedComponentIn (hyperbolicLocus d) c))
    (hGImg:G '' closedBall 0 1=closure (connectedComponentIn (hyperbolicLocus d) c))
    (hFM:∃ z:ℂ,ExactPeriodicPoint d (F 1) z p∧IsPrimitiveRoot (cycleMultiplier d (F 1) z p) k)
    (hGM:∃ z:ℂ,ExactPeriodicPoint d (G 1) z p∧IsPrimitiveRoot (cycleMultiplier d (G 1) z p) k):
    EqOn F G (closedBall 0 1)∧deriv A.ψ 0=deriv B.ψ 0 := by
  let H:=connectedComponentIn (hyperbolicLocus d) c
  have hOne:(1:ℂ)∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 (by simp)
  have hZero:(0:ℂ)∈ball (0:ℂ) 1:=mem_ball_self one_pos
  have hFcl:F 1∈closure H:=hFImg ▸ mem_image_of_mem F hOne
  have hGcl:G 1∈closure H:=hGImg ▸ mem_image_of_mem G hOne
  have hPar {r:ℂ}(hM:∃ z:ℂ,ExactPeriodicPoint d r z p∧IsPrimitiveRoot (cycleMultiplier d r z p) k):
      ∃ z:ℂ,PeriodicPointOfPeriod d r z (p*k)∧cycleMultiplier d r z (p*k)=1:=by
    obtain ⟨z,hz,hμ⟩:=hM
    refine ⟨z,⟨Nat.mul_pos hz.1 (by omega),(show IsPeriodicPt (criticalIter d r) p z from hz.periodic.2).mul_const k⟩,?_⟩
    rw [cycleMultiplier_multiple hz.periodic,hμ.pow_eq_one]
  have hRays {r:ℂ}(hM:∃ z:ℂ,ExactPeriodicPoint d r z p∧IsPrimitiveRoot (cycleMultiplier d r z p) k):
      ∃u v:ℂ,u≠v∧PeriodicLanded E r u∧PeriodicLanded E r v:=by
    obtain ⟨z,hz,hμ⟩:=hM
    exact satellite_parabolic_has_two_parameter_rays hd hk E hE hz hμ
  have hp:0<p:=hFM.choose_spec.1.1
  have hpk:1<p*k:=by nlinarith
  have hRoot:F 1=G 1:=actual_two_ray_boundary_unique hd (by omega:0<p*k) E hE hc hpk hFcl hGcl
    (hPar hFM) (hPar hGM) (hRays hFM) (hRays hGM)
  have hFJ:JordanChart F:=⟨hF,hFI,(A.ψ_analytic.differentiableOn).congr hFE⟩
  have hGJ:JordanChart G:=⟨hG,hGI,(B.ψ_analytic.differentiableOn).congr hGE⟩
  have hFB:BijOn F (ball 0 1) H:=by
    refine ⟨fun z hz=>by rw [hFE hz];exact A.ψ_maps hz,hFI.mono ball_subset_closedBall,?_⟩
    intro y hy
    exact ⟨A.χ y,A.χ_maps hy,(hFE (A.χ_maps hy)).trans (A.right_inverse hy)⟩
  have hGB:BijOn G (ball 0 1) H:=by
    change BijOn G (ball 0 1) (connectedComponentIn (hyperbolicLocus d) c)
    rw [←hComp]
    refine ⟨fun z hz=>by rw [hGE hz];exact B.ψ_maps hz,hGI.mono ball_subset_closedBall,?_⟩
    intro y hy
    exact ⟨B.χ y,B.χ_maps hy,(hGE (B.χ_maps hy)).trans (B.right_inverse hy)⟩
  have h0:F 0=G 0:=(hFE hZero).trans (hA0.trans (hB0.symm.trans (hGE hZero).symm))
  obtain ⟨ω,hω,hRot⟩:=actual_closed_chart_rotation hFJ hGJ hFB hGB h0
  have hωC:ω∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 hω.le
  have hRot1:F 1=G ω:=by simpa using hRot 1 hOne
  have hω1:ω=1:=hGI hωC hOne (hRot1.symm.trans hRoot)
  have hEq:EqOn F G (closedBall 0 1):=fun z hz=>by simpa [hω1] using hRot z hz
  have hDer:A.ψ=ᶠ[𝓝 (0:ℂ)] B.ψ:=by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
    exact (hFE hz).symm.trans ((hEq (ball_subset_closedBall hz)).trans (hGE hz))
  exact ⟨hEq,hDer.deriv_eq⟩

variable [Deg:CuspDegree]
set_option linter.concreteInstances false

/-- Uniform positive and negative hard root-near branches together.
The actual normalized marked component chart is chosen ONCE, then
the bound holds for all nonzero real τ with |τ|≤Q^(−θ).
No rotation to a different co-root is permitted. -/
theorem actual_uniform_signed_hard_limbs (E:ExteriorData Deg.d)
    (hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {Φ:ℂ→ℂ}(hΦ:ExtMap Deg.hd Φ){θ:ℝ}(hθ:0<θ)(hθ1:θ<1):
    ∃ C:ℝ,0<C ∧ ∃ Qmin:ℕ,∀ Q p k:ℕ,Qmin≤Q→k≤Q→
      let q:=⌊(Q:ℝ)^(θ/2)⌋₊
      q^2≤k→∀ a c:ℂ,Chain Deg.d Q p a→Link Deg.d p k a c→
      ∃ (A:HyperbolicMultiplierChart Deg.d (p*k) c) (F:ℂ→ℂ),
      A.ψ 0=c∧ContinuousOn F (closedBall (0:ℂ) 1)∧EqOn F A.ψ (ball 0 1)∧
      InjOn F (closedBall (0:ℂ) 1)∧
      F '' closedBall 0 1=closure (connectedComponentIn (hyperbolicLocus Deg.d) c)∧
      F 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) a)∧
      (∃ z:ℂ,ExactPeriodicPoint Deg.d (F 1) z p∧IsPrimitiveRoot (cycleMultiplier Deg.d (F 1) z p) k)∧
      ∀ τ:ℝ,τ≠0→|τ|≤(Q:ℝ)^(-θ)→∀ m:ℕ,2≤m→∀ c':ℂ,IsCenter Deg.d c' (p*k*m)→
        let r:=F (phaseAngle (τ/((Deg.d-1:ℕ):ℝ)))
        ∀ z:ℂ,ExactPeriodicPoint Deg.d r z (p*k)→
        IsPrimitiveRoot (cycleMultiplier Deg.d r z (p*k)) m→
        r∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c')→
        ∃ α β:ℝ,α<β∧β<α+1∧PeriodicLanded E r (phaseAngle α)∧PeriodicLanded E r (phaseAngle β)∧
        c'∈Wake E α β r (parameterStrip E (1,(α+β)/2))∧
        let N:=Limb E α β r (parameterStrip E (1,(α+β)/2))
        ∀ x∈N,∀ y∈N,‖x-y‖≤C*‖deriv A.ψ 0‖/(q:ℝ):=by
  obtain ⟨C,hC,Qmin,hAll⟩:=actual_uniform_positive_hard_limbs E hE hΦ hθ hθ1
  refine ⟨C,hC,Qmin,?_⟩
  intro Q p k hQ hkQ q hqk a c hChain hLink
  obtain ⟨A,F,hA0,hF,hFE,hFI,hFImg,hAnc,hFM,hPos⟩:=hAll Q p k hQ hkQ hqk a c hChain hLink
  obtain ⟨A',F',hA'0,hF',hF'E,hF'I,hF'Img,hAnc',hF'M,hNeg⟩:=
    hAll Q p k hQ hkQ hqk (conj a) (conj c) (actual_chain_reflect Deg.hd hChain) (actual_link_reflect Deg.hd hLink)
  have hc':conj c∈attractingPeriodLocus Deg.d (p*k):=actual_center_mem_locus Deg.hd (center_reflect hLink.hb)
  let B:=reflectedMultiplierChart Deg.hd hc' A'
  let G:=reflectMap F'
  have hB0:B.ψ 0=c:=by change conj (A'.ψ (conj 0))=c;rw [map_zero,hA'0,conj_conj]
  have hG:ContinuousOn G (closedBall 0 1):=reflect_closed_disk_continuity hF'
  have hGE:EqOn G B.ψ (ball 0 1):=reflect_closed_disk_agreement hF'E
  have hGI:InjOn G (closedBall 0 1):=by
    intro z hz w hw he
    exact isometry_conj.injective (hF'I (conj_mem_closedBall_zero.2 hz) (conj_mem_closedBall_zero.2 hw) (isometry_conj.injective he))
  have hGImg:G '' closedBall 0 1=closure (connectedComponentIn (hyperbolicLocus Deg.d) c):=by
    have hSet:G '' closedBall (0:ℂ) 1=conj '' (F' '' closedBall (0:ℂ) 1):=by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨F' (conj w),⟨conj w,conj_mem_closedBall_zero.2 hw,rfl⟩,rfl⟩
      · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
        exact ⟨conj w,conj_mem_closedBall_zero.2 hw,by simp [G]⟩
    rw [hSet,hF'Img,hyperbolic_component_closure_reflect,conj_conj]
  have hGM:∃ z:ℂ,ExactPeriodicPoint Deg.d (G 1) z p∧IsPrimitiveRoot (cycleMultiplier Deg.d (G 1) z p) k:=by
    obtain ⟨z,hz,hμ⟩:=hF'M
    refine ⟨conj z,?_,?_⟩
    · simpa [G] using exact_period_reflect hz
    · simpa [G,cycleMultiplier_reflect] using primitive_root_reflect hμ
  have hComp:connectedComponentIn (hyperbolicLocus Deg.d) (conj (conj c))=
      connectedComponentIn (hyperbolicLocus Deg.d) c:=by rw [conj_conj]
  obtain ⟨hEq,hDer⟩:=actual_marked_closed_multiplier_chart_unique Deg.hd hLink.hk E hE hLink.hb A B hComp
    F G hA0 hB0 hF hG hFE hGE hFI hGI hFImg hGImg hFM hGM
  have hRadius:‖deriv A.ψ 0‖=‖deriv A'.ψ 0‖:=(congrArg norm hDer).trans (reflected_chart_center_radius Deg.hd hc' A')
  refine ⟨A,F,hA0,hF,hFE,hFI,hFImg,hAnc,hFM,?_⟩
  intro τ hτ hAbs m hm c' hc0 r z hz hPrim hr
  rcases lt_or_gt_of_ne hτ with hτn|hτp
  · let D:=((Deg.d-1:ℕ):ℝ)
    let ξ:=phaseAngle (τ/D)
    let ξ':=phaseAngle ((-τ)/D)
    have hξ:ξ∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 (norm_phaseAngle _).le
    have hξE:conj ξ=ξ':=by
      dsimp [ξ,ξ']
      rw [neg_div,phaseAngle_reflect]
    have hrE:F' ξ'=conj r:=by
      have h:=hEq hξ
      change r=conj (F' (conj ξ)) at h
      rw [hξE] at h
      simpa using (congrArg conj h).symm
    have hr':F' ξ'∈closure (connectedComponentIn (hyperbolicLocus Deg.d) (conj c')):=by
      rw [hrE,←hyperbolic_component_closure_reflect]
      exact mem_image_of_mem conj hr
    have hz':ExactPeriodicPoint Deg.d (F' ξ') (conj z) (p*k):=hrE.symm ▸ exact_period_reflect hz
    have hPrim':IsPrimitiveRoot (cycleMultiplier Deg.d (F' ξ') (conj z) (p*k)) m:=by
      rw [hrE,cycleMultiplier_reflect]
      exact primitive_root_reflect hPrim
    obtain ⟨α,β,hAB,hB1,hAL,hBL,hInside,hDiam⟩:=hNeg (-τ) (neg_pos.2 hτn)
      (by simpa [abs_of_neg hτn] using hAbs) m hm (conj c') (center_reflect hc0) (conj z) hz' hPrim' hr'
    change PeriodicLanded E (F' ξ') (phaseAngle α) at hAL
    change PeriodicLanded E (F' ξ') (phaseAngle β) at hBL
    change conj c'∈Wake E α β (F' ξ') (parameterStrip E (1,(α+β)/2)) at hInside
    let Npos:=Limb E α β (conj r) (parameterStrip E (1,(α+β)/2))
    change ∀x∈Limb E α β (F' ξ') (parameterStrip E (1,(α+β)/2)),∀y∈Limb E α β (F' ξ') (parameterStrip E (1,(α+β)/2)),
      ‖x-y‖≤C*‖deriv A'.ψ 0‖/(q:ℝ) at hDiam
    rw [hrE] at hAL hBL hInside hDiam
    have hMid:conj (parameterStrip E (1,(α+β)/2))=parameterStrip E (1,(-β+(-α))/2):=by
      rw [show (-β+(-α))/2= -((α+β)/2) by ring,parameterStrip_reflect Deg.hd E hE one_pos]
    have hWake:=actual_wake_reflect Deg.hd E hE α β (conj r) (parameterStrip E (1,(α+β)/2))
    rw [conj_conj,hMid] at hWake
    have hInside':c'∈Wake E (-β) (-α) r (parameterStrip E (1,(-β+(-α))/2)):=by
      rw [←hWake]
      exact ⟨conj c',hInside,conj_conj c'⟩
    have hAL':PeriodicLanded E r (phaseAngle (-α)):=by
      simpa [phaseAngle_reflect] using parameter_periodic_landing_reflect Deg.hd E hE hAL
    have hBL':PeriodicLanded E r (phaseAngle (-β)):=by
      simpa [phaseAngle_reflect] using parameter_periodic_landing_reflect Deg.hd E hE hBL
    have hLimb:=actual_limb_reflect Deg.hd E hE α β (conj r) (parameterStrip E (1,(α+β)/2))
    rw [conj_conj,hMid] at hLimb
    refine ⟨-β,-α,by linarith,by linarith,hBL',hAL',hInside',?_⟩
    change ∀x∈Limb E (-β) (-α) r (parameterStrip E (1,(-β+(-α))/2)),
      ∀y∈Limb E (-β) (-α) r (parameterStrip E (1,(-β+(-α))/2)),‖x-y‖≤C*‖deriv A.ψ 0‖/(q:ℝ)
    intro x hx y hy
    obtain ⟨u,hu,huE⟩:∃u∈Npos,conj u=x:=by
      have hx':x∈conj '' Npos:=by
        change x∈conj '' Limb E α β (conj r) (parameterStrip E (1,(α+β)/2))
        rw [hLimb]
        exact hx
      exact hx'
    obtain ⟨v,hv,hvE⟩:∃v∈Npos,conj v=y:=by
      have hy':y∈conj '' Npos:=by
        change y∈conj '' Limb E α β (conj r) (parameterStrip E (1,(α+β)/2))
        rw [hLimb]
        exact hy
      exact hy'
    rw [←huE,←hvE,←map_sub,norm_conj,hRadius]
    exact hDiam u hu v hv
  · exact hPos τ hτp (by simpa [abs_of_pos hτp] using hAbs) m hm c' hc0 z hz hPrim hr

end GeneralMultibrot.ActualSibling21
