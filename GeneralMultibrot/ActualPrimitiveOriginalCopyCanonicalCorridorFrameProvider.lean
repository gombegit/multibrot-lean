/- Literal original physical frames as elements of the universal
same-class atlas type. The finite atlas can now be chosen with common
constants enlarged to include recovered-frame bounds before any
physical samples are selected. -/
module
public import GeneralMultibrot.ActualPrimitiveCorridorFrameData
public import GeneralMultibrot.ActualPrimitivePhysicalFrameAdapter
public import GeneralMultibrot.ActualPrimitiveOriginalCopyUniformTaylorRings
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas GeneralMultibrot.ActualPrimitivePhysicalFrameAdapter
open GeneralMultibrot.ActualPrimitiveOriginalCopyUniformTaylorRings
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualUniformGRPrincipal GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
namespace GeneralMultibrot.ActualPrimitiveOriginalCopyCanonicalCorridorFrameProvider
set_option maxHeartbeats 3500000

theorem actual_uniform_original_copy_canonical_corridor_frames {d:ℕ}(hd:2≤d):
    ∃b B C ρ:ℝ,0<b∧0<B∧0<C∧0≤ρ∧ρ<1∧
      ∀{b' B' C' ρ':ℝ}(hb':b'≤b)(hB':B≤B')(hC':C≤C')(hρ':ρ≤ρ'),
      ∀{Ymodel:Set ℂ}{n:ℕ}(hp:2≤n+1){c a σ y:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)(hc:c∈multibrotSet d)
      (R:MarkedReturnData d (n+1) c)
      (hSep:∀i<n+1,∀j<n+1,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
        ((criticalIter d c)^[j] ''littleFill R.L))
      (hLink:∀U:Set ℂ,IsOpen U→littleFill R.L⊆U→Linked d (n+1) c U a)
      (Copy:PrimitiveCopyMember (p:=n+1) hd a)
      (hy:y∈criticalIter d c ''littleFill R.L)(hRep:1<‖cycleMultiplier d c y (n+1)‖)
      {A:ℝ}(hA:A∈landingAngles d hd c y)(hAP:(phaseAngle A)^(d^(n+1))=phaseAngle A)
      (M:GlobalMarkedModel (y:=y) hd R A)(hM:M.a∈Ymodel),
      ∃T:CorridorFrame d Ymodel b' B' C' ρ',∃R':MarkedReturnData d (n+1) c,
        let α:=(scalePolynomial d n σ).eval c
        α≠0∧T.P=actualReturn d n σ c∧T.a=M.a∧
        T.L.U=(fun z:ℂ=>α*z) ''R'.L.U∧T.L.V=(fun z:ℂ=>α*z) ''R'.L.V∧
        fill T.L=(fun z:ℂ=>α*z) ''littleFill R'.L∧littleFill R'.L=littleFill R.L∧
        R'.L.V⊆ball (0:ℂ) 8∧
        (∀i,0 < i → i<n+1→Disjoint ((criticalIter d c)^[i] ''R'.L.U) R'.L.V)∧
        (∀U:Set ℂ,IsOpen U→littleFill R'.L⊆U→Linked d (n+1) c U a):=by
  obtain ⟨s,B₀,C₀,ρ,r,hs,hB₀,hC₀,hρ,hρ1,hr,hr1,hFrame⟩:=
    actual_uniform_original_copy_Taylor_frames_with_rings hd
  have hBpos:0<B₀:=zero_lt_one.trans_le hB₀
  let b:=min B₀⁻¹ ((B₀⁻¹)^d)
  let B:=max B₀ (B₀^d)
  let C:=C₀*B₀
  refine ⟨b,B,C,ρ,lt_min (inv_pos.mpr hBpos) (pow_pos (inv_pos.mpr hBpos) _),
    hBpos.trans_le (le_max_left _ _),mul_pos hC₀ hBpos,hρ.le,hρ1,?_⟩
  intro b' B' C' ρ' hb' hB' hC' hρ' Ymodel n hp c a σ y hσ hc R hSep hLink Copy hy hRep A hA hAP M hM
  obtain ⟨R',D₁,D₂,ω,A₀,A₁,A₂,hA₀,hA₁,hA₂,hFill,hV,hPhase,hω,hα,hfd,hfi,hf0,hfL,hfH,
    hgd,hgi,hg0,hgL,hgH,hJet,hfI,hgI,hNest,hCore,hPow⟩:=hFrame hp hσ hc R hSep hLink Copy
  let α:=(scalePolynomial d n σ).eval c
  change α ≠ 0 at hα
  let f:ℂ→ℂ:=fun z=>α*D₁.φ z
  let g:ℂ→ℂ:=fun z=>α*D₂.φ z
  let P:=actualReturn d n σ c
  obtain ⟨L,hLf,hLg,hLω,hLU,hLV,hLK⟩:=actual_scaled_physical_frame hα R' hfd hfi hf0 hgd hgi hfI hgI hω hPow (by omega:0<d)
  have h0:(0:ℂ)∈fill L:=by rw[hLK];exact ⟨0,R'.zero,mul_zero _⟩
  let S:=Homeomorph.mulLeft₀ α hα
  let J:=S.symm.trans M.G
  have hS(z:ℂ):S z=α*z:=rfl
  have hSi(z:ℂ):S.symm z=z/α:=by apply S.injective;rw[S.apply_symm_apply,hS];field_simp
  have hJ(z:ℂ):J z=M.G (z/α):=by change M.G (S.symm z)=_;rw[hSi]
  obtain ⟨βS,hβS,_⟩:=actual_affine_K_one (inv_ne_zero hα) 0
  have hSq:IsQCAnalytic S.symm βS:=by
    convert hβS using 1
    funext z
    rw[hSi,div_eq_mul_inv,mul_comm,add_zero]
  obtain ⟨β,hJq⟩:=qc_comp M.Gqc hSq
  have hJq':IsQCAnalytic J β:=hJq
  have hJ0:J 0=0:=by rw[hJ,zero_div,M.agreement (M.fillU R.zero),M.J0]
  have hMap':J ''fill L=filledJuliaSet d M.a:=by
    rw[hLK,hFill]
    change J ''(S ''littleFill R.L)=_
    rw[image_image,←M.filled_image]
    apply image_congr
    intro z hz
    change M.G (S.symm (S z))=M.J z
    rw[S.symm_apply_apply,M.agreement (M.fillU hz)]
  let T₀:ℂ→ℂ:=(criticalIter d c)^[n+1]
  let O₀:=M.V0∩M.U∩T₀⁻¹' M.U
  have hO₀:IsOpen O₀:=(M.V0open.inter M.Uopen).inter
    (M.Uopen.preimage (GeneralMultibrot.LittleCycleDynamics.iterate_holo d c (n+1)).continuous)
  have hKO₀:littleFill R.L⊆O₀:=fun z hz=>⟨⟨M.fillV0 hz,M.fillU hz⟩,
    M.fillU (littleFill_return_invariant R.L hz)⟩
  let O:=S ''O₀
  have hO:IsOpen O:=S.isOpenMap _ hO₀
  have hKO:fill L⊆O:=by rw[hLK,hFill];exact image_mono hKO₀
  have hConj':∀z∈O,J (P z)=criticalIter d M.a (J z):=by
    rintro _ ⟨w,hw,rfl⟩
    rw[hJ,hJ]
    change M.G ((α*T₀ (α*w/α))/α)=criticalIter d M.a (M.G (α*w/α))
    rw[show α*w/α=w by field_simp,show α*T₀ w/α=T₀ w by field_simp,
      M.agreement hw.2,M.agreement hw.1.2]
    exact M.conjugacy w hw.1.1
  have hMhy:∀ᵐ z:ℂ,z∈littleFill R.L→DifferentiableAt ℂ M.G z:=by
    filter_upwards[M.ae_holo] with z hz hzK
    exact (hz hzK).congr_of_eventuallyEq (Filter.eventually_of_mem (M.Uopen.mem_nhds (M.fillU hzK)) M.agreement)
  have hAE':∀ᵐ z:ℂ,z∈fill L→DifferentiableAt ℂ J z:=by
    filter_upwards[actual_qc_ae_pull hSq hMhy] with z hz hzK
    have hSrc:z/α∈littleFill R.L:=by
      rw[hLK,hFill] at hzK
      obtain ⟨w,hw,he⟩:=hzK
      rw[←he,show α*w/α=w by field_simp]
      exact hw
    have hHd:=hz (by rw[hSi];exact hSrc)
    rw[hSi] at hHd
    exact (hHd.comp z (differentiableAt_id.div_const α)).congr_of_eventuallyEq (Eventually.of_forall hJ)
  have hNest':L.U⊆L.target.φ ''closedBall (0:ℂ) ρ':=by
    rw[←L.source.φb.image_eq,hLf,hLg]
    exact hNest.trans (image_mono (closedBall_subset_closedBall hρ'))
  let T:CorridorFrame d Ymodel b' B' C' ρ':=⟨P,L,h0,
    by rw[hLf];exact (hb'.trans (min_le_left _ _)).trans hfL,
    by rw[hLf];exact (hfH.trans (le_max_left _ _)).trans hB',
    by rw[hLg];exact (hb'.trans (min_le_right _ _)).trans hgL,
    by rw[hLg];exact (hgH.trans (le_max_right _ _)).trans hB',
    by rw[←(show L.target.φ 0=P 0 from L.target.φ0),hLg];exact hg0.trans hC',
    hNest',by rw[hLf,hLg,hLω];exact hJet,
    M.a,hM,J,β,hJq',hJ0,hMap',O,hO,hKO,hConj',hAE'⟩
  exact ⟨T,R',hα,rfl,rfl,hLU,hLV,hLK,hFill,hV,hPhase,
    fun U hU hKU=>hLink U hU (hFill ▸ hKU)⟩
end GeneralMultibrot.ActualPrimitiveOriginalCopyCanonicalCorridorFrameProvider
