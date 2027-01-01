/-
Private actual uniform hard-record whole-limb theorem for fixed-base
satellite tails, both signs. The reflected tail starts at the conjugate
base center, so we take the maximum of the two constants/cutoffs. Exact root uniqueness
and equality of normalized anchored closed charts put both signs
on ONE and the SAME actual chart, including its conformal radius.
-/
module
public import GeneralMultibrot.ActualUniformSignedHardLimb
public import GeneralMultibrot.ActualUniformPositiveHardTailLimb

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualSatelliteConjugation GeneralMultibrot.ActualSatelliteLinkConjugation
open GeneralMultibrot.ActualSatelliteClosedLimb GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.UnboundedActualTailDelay
open GeneralMultibrot.ActualRootDoubleRayUnique GeneralMultibrot.SatelliteTwoParameterRays
open GeneralMultibrot.ActualParamRayExterior
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open scoped Real ComplexConjugate
noncomputable section
namespace GeneralMultibrot.ActualSibling21
set_option maxHeartbeats 2400000

/-- Complex conjugation carries the entire genuine tail, including its
fixed starting center, to the reflected actual tail. -/
theorem actual_tail_reflect {d Q n pBase:ℕ}(hd:2≤d){a cBase:ℂ}(H:Tail d Q pBase cBase n a):
    Tail d Q pBase (conj cBase) n (conj a):=by
  induction H with
  | base h=>exact Tail.base (center_reflect h)
  | sat _ L hk ih=>exact Tail.sat ih (actual_link_reflect hd L) hk

variable [Deg:CuspDegree]
set_option linter.concreteInstances false

/-- Uniform positive and negative hard root-near branches together.
The actual normalized marked component chart is chosen ONCE, then
the bound holds for all nonzero real τ with |τ|≤Q^(−θ).
No rotation to a different co-root is permitted. -/
theorem actual_uniform_signed_hard_tail_limbs {pBase:ℕ}{cBase:ℂ}(hcBase:IsCenter Deg.d cBase pBase) (E:ExteriorData Deg.d)
    (hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {Φ:ℂ→ℂ}(hΦ:ExtMap Deg.hd Φ){θ:ℝ}(hθ:0<θ)(hθ1:θ<1):
    ∃ C:ℝ,0<C ∧ ∃ Qmin:ℕ,∀ Q p k:ℕ,Qmin≤Q→k≤Q→
      let q:=⌊(Q:ℝ)^(θ/2)⌋₊
      q^2≤k→∀ a c:ℂ,Tail Deg.d Q pBase cBase p a→Link Deg.d p k a c→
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
  obtain ⟨Cp,hCp,Qp,hAllp⟩:=actual_uniform_positive_hard_tail_limbs hcBase E hE hΦ hθ hθ1
  obtain ⟨Cn,hCn,Qn,hAlln⟩:=actual_uniform_positive_hard_tail_limbs (center_reflect hcBase) E hE hΦ hθ hθ1
  let C:=max Cp Cn
  refine ⟨C,hCp.trans_le (le_max_left _ _),max Qp Qn,?_⟩
  intro Q p k hQ hkQ q hqk a c hTail hLink
  obtain ⟨A,F,hA0,hF,hFE,hFI,hFImg,hAnc,hFM,hPos⟩:=hAllp Q p k ((le_max_left _ _).trans hQ) hkQ hqk a c hTail hLink
  obtain ⟨A',F',hA'0,hF',hF'E,hF'I,hF'Img,hAnc',hF'M,hNeg⟩:=
    hAlln Q p k ((le_max_right _ _).trans hQ) hkQ hqk (conj a) (conj c) (actual_tail_reflect Deg.hd hTail) (actual_link_reflect Deg.hd hLink)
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
      ‖x-y‖≤Cn*‖deriv A'.ψ 0‖/(q:ℝ) at hDiam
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
    exact (hDiam u hu v hv).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right Cp Cn) (norm_nonneg _)) (by positivity))
  · obtain ⟨α,β,hAB,hB1,hAL,hBL,hInside,hDiam⟩:=hPos τ hτp (by simpa [abs_of_pos hτp] using hAbs) m hm c' hc0 z hz hPrim hr
    refine ⟨α,β,hAB,hB1,hAL,hBL,hInside,?_⟩
    change ∀x∈Limb E α β r (parameterStrip E (1,(α+β)/2)),
      ∀y∈Limb E α β r (parameterStrip E (1,(α+β)/2)),‖x-y‖≤C*‖deriv A.ψ 0‖/(q:ℝ)
    intro x hx y hy
    exact (hDiam x hx y hy).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left Cp Cn) (norm_nonneg _)) (by positivity))

end GeneralMultibrot.ActualSibling21
