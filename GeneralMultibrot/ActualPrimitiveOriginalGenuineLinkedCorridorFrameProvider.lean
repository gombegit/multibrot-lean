/- Literal original physical frames as elements of the universal
same-class atlas type. The finite atlas can now be chosen with common
constants enlarged to include recovered-frame bounds before any
physical samples are selected. -/
module
public import GeneralMultibrot.ActualPrimitiveCorridorFrameData
public import GeneralMultibrot.ActualPrimitivePhysicalFrameAdapter
public import GeneralMultibrot.ActualPrimitiveOriginalUniformTaylorRingsLinkedHeight
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas GeneralMultibrot.ActualPrimitivePhysicalFrameAdapter
open GeneralMultibrot.ActualPrimitiveOriginalUniformTaylorRingsLinkedHeight
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualUniformGRPrincipal GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.ActualPrimitiveOriginalGenuineLinkedCorridorFrameProvider
set_option maxHeartbeats 3500000

theorem actual_uniform_original_genuine_linked_corridor_frames {d:ℕ}(hd:2≤d):
    ∃b B C ρ:ℝ,0<b∧0<B∧0<C∧0≤ρ∧ρ<1∧
      ∀{b' B' C' ρ':ℝ}(hb':b'≤b)(hB':B≤B')(hC':C≤C')(hρ':ρ≤ρ'),
      ∀{Ymodel:Set ℂ}{n:ℕ}(hp:2≤n+1){c a σ:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)(hc:c∈multibrotSet d)
      (R:MarkedReturnData d (n+1) c)
      (hSep:∀i<n+1,∀j<n+1,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
        ((criticalIter d c)^[j] ''littleFill R.L))
      (hLink:∀U:Set ℂ,IsOpen U→littleFill R.L⊆U→Linked d (n+1) c U a)
      (hDis:∀i:ℕ,i<n+1→∀j:ℕ,j<n+1→i≠j→Disjoint
        (closure (CenterPrimitiveHull.U d a i)) (closure (CenterPrimitiveHull.U d a j)))
      {m:ℂ}(hm:m∈Ymodel)
      (H:ℂ≃ₜℂ)(βH:BeltramiCoeff)(hH:IsQCAnalytic H βH)(hH0:H 0=0)
      (hHmap:H ''littleFill R.L=filledJuliaSet d m)
      {U:Set ℂ}(hU:IsOpen U)(hKU:littleFill R.L⊆U)
      (hHconj:∀z∈U,H ((criticalIter d c)^[n+1] z)=criticalIter d m (H z))
      (hHhy:∀ᵐ z:ℂ,z∈littleFill R.L→DifferentiableAt ℂ H z),
      ∃T:CorridorFrame d Ymodel b' B' C' ρ',∃R':MarkedReturnData d (n+1) c,
        let α:=(scalePolynomial d n σ).eval c
        α≠0∧T.P=actualReturn d n σ c∧T.a=m∧
        T.L.U=(fun z:ℂ=>α*z) ''R'.L.U∧T.L.V=(fun z:ℂ=>α*z) ''R'.L.V∧
        fill T.L=(fun z:ℂ=>α*z) ''littleFill R'.L∧littleFill R'.L=littleFill R.L∧
        R'.L.V⊆ball (0:ℂ) 8∧
        (∀i,0 < i → i<n+1→Disjoint ((criticalIter d c)^[i] ''R'.L.U) R'.L.V)∧
        (∀U:Set ℂ,IsOpen U→littleFill R'.L⊆U→Linked d (n+1) c U a):=by
  obtain ⟨s,B₀,C₀,ρ,r,hs,hB₀,hC₀,hρ,hρ1,hr,hr1,hFrame⟩:=
    actual_uniform_original_Taylor_frames_with_linked_rings hd
  have hBpos:0<B₀:=zero_lt_one.trans_le hB₀
  let b:=min B₀⁻¹ ((B₀⁻¹)^d)
  let B:=max B₀ (B₀^d)
  let C:=C₀*B₀
  refine ⟨b,B,C,ρ,lt_min (inv_pos.mpr hBpos) (pow_pos (inv_pos.mpr hBpos) _),
    hBpos.trans_le (le_max_left _ _),mul_pos hC₀ hBpos,hρ.le,hρ1,?_⟩
  intro b' B' C' ρ' hb' hB' hC' hρ' Ymodel n hp c a σ hσ hc R hSep hLink hDis m hm H βH hH hH0 hHmap U hU hKU hHconj hHhy
  obtain ⟨R',D₁,D₂,ω,A₀,A₁,A₂,hA₀,hA₁,hA₂,hFill,hV,hPhase,hω,hα,hfd,hfi,hf0,hfL,hfH,
    hgd,hgi,hg0,hgL,hgH,hJet,hfI,hgI,hNest,hCore,hPow⟩:=hFrame hp hσ hc R hSep hLink hDis
  let α:=(scalePolynomial d n σ).eval c
  change α ≠ 0 at hα
  let f:ℂ→ℂ:=fun z=>α*D₁.φ z
  let g:ℂ→ℂ:=fun z=>α*D₂.φ z
  let P:=actualReturn d n σ c
  obtain ⟨L,hLf,hLg,hLω,hLU,hLV,hLK⟩:=actual_scaled_physical_frame hα R' hfd hfi hf0 hgd hgi hfI hgI hω hPow (by omega:0<d)
  have h0:(0:ℂ)∈fill L:=by rw[hLK];exact ⟨0,R'.zero,mul_zero _⟩
  let S:=Homeomorph.mulLeft₀ α hα
  let J:=S.symm.trans H
  have hS(z:ℂ):S z=α*z:=rfl
  have hSi(z:ℂ):S.symm z=z/α:=by apply S.injective;rw[S.apply_symm_apply,hS];field_simp
  have hJ(z:ℂ):J z=H (z/α):=by change H (S.symm z)=_;rw[hSi]
  obtain ⟨βS,hβS,_⟩:=actual_affine_K_one (inv_ne_zero hα) 0
  have hSq:IsQCAnalytic S.symm βS:=by
    convert hβS using 1
    funext z
    rw[hSi,div_eq_mul_inv,mul_comm,add_zero]
  obtain ⟨β,hJq⟩:=qc_comp hH hSq
  have hJq':IsQCAnalytic J β:=hJq
  have hJ0:J 0=0:=by rw[hJ,zero_div,hH0]
  have hMap':J ''fill L=filledJuliaSet d m:=by
    rw[hLK,hFill]
    change J ''(S ''littleFill R.L)=_
    rw[image_image,←hHmap]
    apply image_congr
    intro z hz
    change H (S.symm (S z))=H z
    rw[S.symm_apply_apply]
  let T₀:ℂ→ℂ:=(criticalIter d c)^[n+1]
  let O:=S ''U
  have hO:IsOpen O:=S.isOpenMap _ hU
  have hKO:fill L⊆O:=by rw[hLK,hFill];exact image_mono hKU
  have hConj':∀z∈O,J (P z)=criticalIter d m (J z):=by
    rintro _ ⟨w,hw,rfl⟩
    rw[hJ,hJ]
    change H ((α*T₀ (α*w/α))/α)=criticalIter d m (H (α*w/α))
    rw[show α*w/α=w by field_simp,show α*T₀ w/α=T₀ w by field_simp]
    exact hHconj w hw
  have hAE':∀ᵐ z:ℂ,z∈fill L→DifferentiableAt ℂ J z:=by
    filter_upwards[actual_qc_ae_pull hSq hHhy] with z hz hzK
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
    m,hm,J,β,hJq',hJ0,hMap',O,hO,hKO,hConj',hAE'⟩
  exact ⟨T,R',hα,rfl,rfl,hLU,hLV,hLK,hFill,hV,hPhase,
    fun U hU hKU=>hLink U hU (hFill ▸ hKU)⟩
end GeneralMultibrot.ActualPrimitiveOriginalGenuineLinkedCorridorFrameProvider
