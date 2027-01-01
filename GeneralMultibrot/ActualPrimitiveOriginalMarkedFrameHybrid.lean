/- The uniform frame and the global hybrid are built on one literal
retained phase-safe restriction, not independently chosen returns. -/
module
public import GeneralMultibrot.ActualPrimitiveOriginalUniformTaylorRings
public import GeneralMultibrot.ActualPrimitiveUniformGlobalHybridChart
public import GeneralMultibrot.ActualPrimitiveMarkedModelBoundary
public import GeneralMultibrot.ActualPrimitiveFrameRadialBounds
public import GeneralMultibrot.ActualPrimitiveSmallQCCompactness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial Bornology MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveReturnScale GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualPrimitiveOriginalUniformTaylorRings
open GeneralMultibrot.ActualPrimitiveUniformGlobalHybridChart GeneralMultibrot.ActualPrimitiveFrameRadialBounds
open GeneralMultibrot.ActualPrimitiveGivenChartMarkNormalize GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique
open GeneralMultibrot.ActualPrimitiveMarkedModelBoundary
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualUniformGRTubingQC GeneralMultibrot.ActualPrimitiveSmallQCCompactness
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.ActualUniformGRPrincipal GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualLandingPhasePeriod (image_ray_lands)
namespace GeneralMultibrot.ActualPrimitiveOriginalMarkedFrameHybrid
set_option maxHeartbeats 4200000

theorem actual_uniform_original_marked_boundary_frames_hybrid {d:ℕ}(hd:2≤d)
    {ν:ℝ}(hν:0<ν)(hWidth:CorrectedMeasuredHeightBound d ν):
    ∃b B C ρ r bK CK Δ ξ:ℝ,0<b∧1≤B∧0<C∧ρ<1∧0<r∧r<1∧0<bK∧0<CK∧1≤Δ∧0<ξ∧
    ∀{n:ℕ}(hp:2≤n+1){c a σ y:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)(hc:c∈multibrotSet d)
    (R:MarkedReturnData d (n+1) c)
    (hSep:∀i<n+1,∀j<n+1,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
      ((criticalIter d c)^[j] ''littleFill R.L))
    (hLink:∀U:Set ℂ,IsOpen U→littleFill R.L⊆U→Linked d (n+1) c U a)
    (hy:y∈criticalIter d c ''littleFill R.L)(hRep:1<‖cycleMultiplier d c y (n+1)‖)
    {A:ℝ}(hA:A∈landingAngles d hd c y)(hAP:(phaseAngle A)^(d^(n+1))=phaseAngle A)
    (M:GlobalMarkedModel (y:=y) hd R A)(hM:M.a∈frontier (multibrotSet d)),
    ∃f g:ℂ→ℂ,∃ω a':ℂ,∃J:ℂ≃ₜℂ,∃βJ:BeltramiCoeff,∃R':MarkedReturnData d (n+1) c,
      let α:=(scalePolynomial d n σ).eval c
      let K:=(fun z:ℂ=>α*z) ''littleFill R.L
      let P:ℂ→ℂ:=fun z=>α*(criticalIter d c)^[n+1] (z/α)
      α≠0∧
      (DifferentiableOn ℂ f (ball 0 1)∧InjOn f (ball 0 1)∧‖f 0‖≤C∧b≤‖deriv f 0‖∧‖deriv f 0‖≤B)∧
      (DifferentiableOn ℂ g (ball 0 1)∧InjOn g (ball 0 1)∧‖g 0‖≤C∧b≤‖deriv g 0‖∧‖deriv g 0‖≤B)∧
      f ''ball 0 1⊆g ''closedBall 0 ρ∧f 0=0∧‖ω‖=1∧(deriv f 0)^d=ω*deriv g 0∧
      (∀z∈ball (0:ℂ) 1,P (f z)=g (ω*z^d))∧
      a'∈frontier (multibrotSet d)∧IsQCGeometric J Δ∧IsQCAnalytic J βJ∧J 0=0∧
      J ''K=filledJuliaSet d a'∧K⊆closedBall (0:ℂ) CK∧(∃z∈K,bK≤‖z‖)∧
      {z:ℂ|greenPotential d a' (J z)<ξ}⊆f ''ball 0 1∧
      (∀z,greenPotential d a' (J z)<ξ→J (P z)=criticalIter d a' (J z))∧
      littleFill R'.L=littleFill R.L∧f ''ball 0 1=(fun z:ℂ=>α*z) ''R'.L.U∧
      g ''ball 0 1=(fun z:ℂ=>α*z) ''R'.L.V∧R'.L.V⊆ball (0:ℂ) 8∧
      (∀i,0 < i → i<n+1→Disjoint ((criticalIter d c)^[i] ''R'.L.U) R'.L.V)∧
      K⊆f ''closedBall 0 r∧(∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ J z):=by
  obtain ⟨s,B₀,C₀,ρ,r,hs,hB₀,hC₀,hρ,hρ1,hr,hr1,hFrame⟩:=
    actual_uniform_original_Taylor_frames_with_rings hd hν hWidth
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  let m:=s/(d:ℝ)
  let m':=s*((d:ℝ)-1)*Real.exp (-(2*(d:ℝ)/s))/(2*(d:ℝ))
  have hm:0<m:=div_pos hs hdR
  have hms:m≤s:=div_le_self hs.le (by exact_mod_cast (show 1≤d by omega))
  have hm':0<m':=by
    dsimp [m']
    have hd1:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
    exact div_pos (mul_pos (mul_pos hs (sub_pos.2 hd1)) (Real.exp_pos _)) (by positivity)
  obtain ⟨Δ,hΔ,hHybrid⟩:=actual_uniform_global_primitive_hybrid hd hm hms hm' (by norm_num:0<(1:ℝ))
  obtain ⟨b₀,C₁,hb₀,hC₁,hRadius⟩:=actual_compactum_radius_interval hm hms
  have hBpos:0<B₀:=zero_lt_one.trans_le hB₀
  let b:ℝ:=min B₀⁻¹ ((B₀⁻¹)^d)
  let B:ℝ:=max B₀ (B₀^d)
  let C:ℝ:=C₀*B₀
  let bK:ℝ:=b₀*B₀⁻¹
  let CK:ℝ:=C₁*B₀
  refine ⟨b,B,C,ρ,r,bK,CK,Δ,1/(d:ℝ),lt_min (inv_pos.mpr hBpos) (pow_pos (inv_pos.mpr hBpos) _),
    hB₀.trans (le_max_left _ _),mul_pos hC₀ hBpos,hρ1,hr,hr1,mul_pos hb₀ (inv_pos.mpr hBpos),
    mul_pos hC₁ hBpos,hΔ,div_pos one_pos hdR,?_⟩
  intro n hp c a σ y hσ hc R hSep hLink hy hRep A hA hAP M hM
  let p:=n+1
  obtain ⟨R',D₁,D₂,ω,A₀,A₁,A₂,hA₀,hA₁,hA₂,hFill,hVb,hPhase,hω,hα,hfd,hfi,hf0,hfL,hfH,
    hgd,hgi,hg0,hgL,hgH,hJet,hfI,hgI,hNest,hCore,hPow⟩:=hFrame hp hσ hc R hSep hLink
  let α:=(scalePolynomial d n σ).eval c
  change α ≠ 0 at hα
  let f:ℂ→ℂ:=fun z=>α*D₁.φ z
  change f 0 = 0 at hf0
  let g:ℂ→ℂ:=fun z=>α*D₂.φ z
  let K:=(fun z:ℂ=>α*z) ''littleFill R.L
  let P:ℂ→ℂ:=fun z=>α*(criticalIter d c)^[p] (z/α)
  obtain ⟨hK,hKc,hKf,hKn⟩:=actual_little_fill_geometry hd (by omega:p>0) R.L R.component R.bounded R.full R.skip R.zero
  have hK':IsCompact (littleFill R'.L):=hFill.symm ▸ hK
  have hKc':IsPreconnected (littleFill R'.L):=hFill.symm ▸ hKc
  obtain ⟨u,hu,O,hOo,hKO,hOU,H,β,hH,hHK,hH0,hMap,hConj,hAE,hCollar⟩:=
    hHybrid (by omega:p>0) R' hKc' A₀ A₁ A₂ hA₀.ge (hA₀.trans_le hms) (hms.trans hA₁.ge) hA₁.le hA₂
  have hy':y∈criticalIter d c ''littleFill R'.L:=hFill.symm ▸ hy
  let z₀:=((criticalIter d c)^[p-1]) y
  have hzK:z₀∈littleFill R'.L:=by
    obtain ⟨z,hz,he⟩:=hy'
    change ((criticalIter d c)^[p-1]) y∈littleFill R'.L
    rw[←he,←iterate_succ_apply,show (p-1).succ=p by omega]
    exact littleFill_return_invariant R'.L hz
  have hRayLim:Tendsto (rayPt (fun q=>globalChi d hd q.1 q.2) c ((phaseAngle A)^(d^(p-1)))) (𝓝[>]0) (𝓝 z₀):=
    image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle A) (p-1) hA
  obtain ⟨ε,hε,hRay⟩:=(nhdsGT_basis (0:ℝ)).eventually_iff.1 (hRayLim.eventually (hOo.mem_nhds (hKO hzK)))
  obtain ⟨v,L,hv,hvP,hLc,hLL,hL,hFc,hOut,hPowL,M',hM'⟩:=
    actual_given_chart_mark_normalization hd (by omega:p>0) hc hu R' hy' hA hAP hH hH0 hOo
      hKO hOU hConj hMap hAE hε hRay
  have hEq:=actual_DH_same_raw_fill_models_unique hd (by omega:p>0) R R' hy hRep hA hA hFill.symm M M'
  have hv0:v≠0:=norm_ne_zero_iff.1 (by rw[hv];norm_num)
  have huRot:u=v*M.a:=by rw[hEq.1,hM'];field_simp
  have hub:u∈frontier (multibrotSet d):=huRot.symm ▸ (actual_rotation_multibrot_frontier hv0 hvP M.a).2 hM
  let S:=Homeomorph.mulLeft₀ α hα
  let J:=S.symm.trans H
  have hS(z:ℂ):S z=α*z:=rfl
  have hSi(z:ℂ):S.symm z=z/α:=by
    apply S.injective
    rw[S.apply_symm_apply,hS]
    field_simp
  have hJ(z:ℂ):J z=H (z/α):=by change H (S.symm z)=_;rw[hSi]
  obtain ⟨βS,hβS,hβSK⟩:=actual_affine_K_one (inv_ne_zero hα) 0
  have hSq:IsQCAnalytic S.symm βS:=by
    convert hβS using 1
    funext z
    rw[hSi,div_eq_mul_inv,mul_comm,add_zero]
  obtain ⟨βJ,hJq,hJK⟩:=actual_qc_comp_bound hH hSq
  have hJq':IsQCAnalytic J βJ:=hJq
  have hJG:IsQCGeometric J Δ:=actual_geom_QC_mono (geom_of_analytic hJq')
    (hJK.trans (by rw[hβSK,mul_one];exact hHK))
  have hJ0:J 0=0:=by rw[hJ,zero_div,hH0]
  have hIm:J ''K=filledJuliaSet d u:=by
    change J ''(S ''littleFill R.L)=_
    rw[←image_comp]
    have he:J∘S=H:=by funext z;change H (S.symm (S z))=H z;rw[S.symm_apply_apply]
    rw[he,←hFill,hMap]
  obtain ⟨hLower,hUpper⟩:=hRadius R'.L.Uopen
    (R'.L.compactClosure.isBounded.subset subset_closure) hK' hKc' (littleFill_subset_U R'.L)
    R'.zero A₀ D₁ hA₀.ge (hA₀.trans_le hms)
  have hfD:deriv f 0=α*deriv D₁.φ 0:=((D₁.φd.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt.const_mul α).deriv
  have hBound:K⊆closedBall (0:ℂ) CK:=by
    rintro _ ⟨z,hz,rfl⟩
    have hz':z∈littleFill R'.L:=hFill.symm ▸ hz
    have h:=hUpper z hz'
    rw[sub_zero] at h
    rw[mem_closedBall_zero_iff,norm_mul]
    calc ‖α‖*‖z‖≤‖α‖*(C₁*‖deriv D₁.φ 0‖):=mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _=C₁*‖deriv f 0‖:=by rw[hfD,norm_mul];ring
      _≤CK:=mul_le_mul_of_nonneg_left hfH hC₁.le
  have hLarge:∃z∈K,bK≤‖z‖:=by
    obtain ⟨z,hz,hzL⟩:=hLower
    refine ⟨α*z,⟨z,hFill ▸ hz,rfl⟩,?_⟩
    rw[sub_zero] at hzL
    calc bK≤b₀*‖deriv f 0‖:=mul_le_mul_of_nonneg_left hfL hb₀.le
      _=‖α‖*(b₀*‖deriv D₁.φ 0‖):=by rw[hfD,norm_mul];ring
      _≤‖α*z‖:=by rw[norm_mul];exact mul_le_mul_of_nonneg_left hzL (norm_nonneg _)
  have hLoc:∀z,greenPotential d u (J z)<1/(d:ℝ)→z/α∈O:=by
    intro z hz
    rw[hJ] at hz
    obtain ⟨w,hw,he⟩:=hCollar hz
    exact H.injective he ▸ hw
  refine ⟨f,g,ω,u,J,βJ,R',hα,⟨hfd,hfi,by rw[hf0,norm_zero];exact mul_nonneg hC₀.le hBpos.le,
    (min_le_left _ _).trans hfL,hfH.trans (le_max_left _ _)⟩,
    ⟨hgd,hgi,hg0,(min_le_right _ _).trans hgL,hgH.trans (le_max_right _ _)⟩,
    hNest,hf0,hω,hJet,hPow,hub,hJG,hJq',hJ0,hIm,hBound,hLarge,?_,?_,hFill,hfI,hgI,hVb,hPhase,hCore,?_⟩
  · intro z hz
    rw[hfI]
    exact ⟨z/α,hOU (hLoc z hz),by change α*(z/α)=z;field_simp⟩
  · intro z hz
    rw[hJ,hJ]
    change H ((α*(criticalIter d c)^[p] (z/α))/α)=criticalIter d u (H (z/α))
    rw[show (α*(criticalIter d c)^[p] (z/α))/α=(criticalIter d c)^[p] (z/α) by field_simp]
    exact hConj _ (hLoc z hz)
  · filter_upwards[actual_qc_ae_pull hSq hAE] with z hz hzK
    have hSrc:z/α∈littleFill R'.L:=by
      obtain ⟨w,hw,he⟩:=hzK
      rw[←he,show α*w/α=w by field_simp]
      exact hFill.symm ▸ hw
    have hHd:=hz (by rw[hSi];exact hSrc)
    rw[hSi] at hHd
    exact (hHd.comp z ((differentiableAt_id.div_const α))).congr_of_eventuallyEq (Eventually.of_forall hJ)
end GeneralMultibrot.ActualPrimitiveOriginalMarkedFrameHybrid
