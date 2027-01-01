/-
Global linked primitive parameter/model eligibility graph, with NO
selected weak chart or raw-copy classifier. The physical endpoint
of a raw normalized frame limit includes the genuine hybrid
conjugacy, not just the same normalized model's coefficient.

Jaswal, The size of primitive copies of the Multibrot sets and local
connectivity, DOI 10.5281/zenodo.25428419, Lemma 4.2.
-/
module
public import GeneralMultibrot.ActualPrimitiveGlobalFrameLimitGraph
public import GeneralMultibrot.ActualPrimitiveFrameChangeReturn
public import GeneralMultibrot.ActualAKLSQCLocalDistortion
public import GeneralMultibrot.ActualUniformGRPrincipal
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveOriginalPhaseLimits
open GeneralMultibrot.ActualPrimitiveGlobalFrameLimitGraph
open GeneralMultibrot.ActualPrimitiveFrameChangeReturn
open GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.ActualUniformGRPrincipal
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.ActualPrimitiveGlobalLinkedGraph
set_option autoImplicit false
set_option maxHeartbeats 4400000

def GlobalLinkedGraph (d p:ℕ)(a:ℂ)(Y:Set ℂ):Set (ℂ × ℂ):=
  {q|q.2∈Y∧q.1∈multibrotSet d∧
    ∃R:MarkedReturnData d p q.1,
      (∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d q.1)^[i] ''littleFill R.L)
        ((criticalIter d q.1)^[j] ''littleFill R.L))∧
      (∀V:Set ℂ,IsOpen V→littleFill R.L⊆V→Linked d p q.1 V a)∧
      ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧J 0=0∧
        J ''littleFill R.L=filledJuliaSet d q.2∧
        ∃O:Set ℂ,IsOpen O∧littleFill R.L⊆O∧
          (∀z∈O,J ((criticalIter d q.1)^[p] z)=criticalIter d q.2 (J z))∧
          (∀ᵐ z:ℂ,z∈littleFill R.L→DifferentiableAt ℂ J z)}

theorem actual_raw_normalized_frame_limit_global_witness
    {ι:Type*}{l:Filter ι}[NeBot l]{d p:ℕ}(hd:2≤d)(hp:0<p)
    {a c₀ y:ℂ}{c:ι→ℂ}(hc:Tendsto c l (𝓝 c₀))
    {Y:Set ℂ}(hy:y∈Y)
    (A:ℂ→ℂ)(hA:Continuous A)(hA₀:A c₀≠0)
    (R:∀j,MarkedReturnData d p (c j))
    (hLinked:∀j V,IsOpen V→littleFill (R j).L⊆V→Linked d p (c j) V a)
    {u v:ι→ℂ→ℂ}
    (hvd:∀j,DifferentiableOn ℂ (v j) (ball (0:ℂ) 1))
    (hvi:∀j,InjOn (v j) (ball (0:ℂ) 1))
    (hPhase:∀ᶠ j in l,∀i,0 < i → i<p→
      Disjoint (phase d i (c j) (A (c j)) '' (u j '' ball (0:ℂ) 1))
        (v j '' ball (0:ℂ) 1))
    {G:ℂ→ℂ}(L:Frame d G)(hEq:EqOn G (phase d p c₀ (A c₀)) L.U)
    (hu:TendstoLocallyUniformlyOn u L.source.φ l (ball (0:ℂ) 1))
    (hv:TendstoLocallyUniformlyOn v L.target.φ l (ball (0:ℂ) 1))
    (h0:(0:ℂ)∈fill L)
    {r₀:ℝ}(hr₀:0≤r₀)(hr₀1:r₀<1)
    (hCore:fill L⊆L.source.φ ''closedBall (0:ℂ) r₀)
    (hUpper:∀Q:Set ℂ,IsOpen Q→fill L⊆Q→
      ∀ᶠ j in l,(fun z:ℂ=>A (c j)*z) ''littleFill (R j).L⊆Q)
    (H:ℂ≃ₜℂ)(βH:BeltramiCoeff)(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hImg:H ''fill L=filledJuliaSet d y)
    {O:Set ℂ}(hO:IsOpen O)(hKO:fill L⊆O)(hOU:O⊆L.U)
    (hConj:∀z∈O,H (G z)=criticalIter d y (H z))
    (hAE:∀ᵐ z:ℂ,z∈fill L→DifferentiableAt ℂ H z):
    ∃R₀:MarkedReturnData d p c₀,
      (fun z:ℂ=>A c₀*z) ''littleFill R₀.L=fill L∧
      ((c₀,y)∈GlobalLinkedGraph d p a Y)∧
      (∀Q:Set ℂ,IsOpen Q→(fun z:ℂ=>A c₀*z) ''littleFill R₀.L⊆Q→
        ∀ᶠ j in l,(fun z:ℂ=>A (c j)*z) ''littleFill (R j).L⊆Q):=by
  let α:=A c₀
  let S:ℂ≃ₜℂ:=Homeomorph.mulLeft₀ α hA₀
  have hS(z:ℂ):S z=α*z:=rfl
  obtain ⟨L',hU,hV,hf,hf',hg,hg',hω,hFill⟩:=
    actual_frame_change_return L hEq (fill_sub_source L h0)
  have hu':TendstoLocallyUniformlyOn u L'.source.φ l (ball (0:ℂ) 1):=by rwa[hf]
  have hv':TendstoLocallyUniformlyOn v L'.target.φ l (ball (0:ℂ) 1):=by rwa[hg]
  have hCore':fill L'⊆L'.source.φ ''closedBall (0:ℂ) r₀:=by rwa[hFill,hf]
  obtain ⟨R₀,hScaleFill,hM,hDis,hLink⟩:=actual_global_linked_limit_frame_recovers_original
    hd hp hc A hA hA₀ R hLinked hvd hvi hPhase L' hu' hv' (hFill.symm ▸ h0)
      hr₀ hr₀1 hCore' (fun Q hQ hK=>hUpper Q hQ (hFill ▸ hK))
  have hExact:S ''littleFill R₀.L=fill L:=hScaleFill.trans hFill
  let J:=S.trans H
  have hJ(z:ℂ):J z=H (α*z):=rfl
  have hJ0:J 0=0:=by rw[hJ,mul_zero,hH0]
  have hJImg:J ''littleFill R₀.L=filledJuliaSet d y:=by
    change (H∘S) ''littleFill R₀.L=_
    rw[Set.image_comp,hExact,hImg]
  obtain ⟨βS,hSQC,_⟩:=actual_affine_K_one hA₀ 0
  have hSQC':IsQCAnalytic S βS:=by
    convert hSQC using 1
    funext z
    rw[hS,add_zero]
  obtain ⟨β,hJQC⟩:=qc_comp hH hSQC'
  let Ophys:=S⁻¹' O
  have hOphys:IsOpen Ophys:=hO.preimage S.continuous
  have hKOphys:littleFill R₀.L⊆Ophys:=by
    intro z hz
    exact hKO (hExact ▸ mem_image_of_mem S hz)
  have hConjphys:∀z∈Ophys,J ((criticalIter d c₀)^[p] z)=criticalIter d y (J z):=by
    intro z hz
    rw[hJ,hJ]
    have hEqz:=hEq (hOU hz)
    have h:=hConj (S z) hz
    rw[hEqz] at h
    change H (α*orbitPoint d c₀ (α*z/α) p)=criticalIter d y (H (α*z)) at h
    rwa[show α*z/α=z from mul_div_cancel_left₀ _ hA₀] at h
  have hAEphys:∀ᵐ z:ℂ,z∈littleFill R₀.L→DifferentiableAt ℂ J z:=by
    filter_upwards[actual_qc_ae_pull hSQC' hAE] with z hz hzK
    have hSK:S z∈fill L:=hExact ▸ mem_image_of_mem S hzK
    have hHd:=hz hSK
    rw[hS] at hHd
    exact (hHd.comp z (differentiableAt_id.const_mul α)).congr_of_eventuallyEq
      (Eventually.of_forall hJ)
  exact ⟨R₀,hScaleFill.trans hFill,
    ⟨hy,hM,R₀,hDis,hLink,J,β,hJQC,hJ0,hJImg,Ophys,hOphys,hKOphys,hConjphys,hAEphys⟩,
    fun Q hQ hK=>hUpper Q hQ ((hScaleFill.trans hFill) ▸ hK)⟩

theorem actual_raw_normalized_frame_limit_in_global_graph
    {ι:Type*}{l:Filter ι}[NeBot l]{d p:ℕ}(hd:2≤d)(hp:0<p)
    {a c₀ y:ℂ}{c:ι→ℂ}(hc:Tendsto c l (𝓝 c₀))
    {Y:Set ℂ}(hy:y∈Y)
    (A:ℂ→ℂ)(hA:Continuous A)(hA₀:A c₀≠0)
    (R:∀j,MarkedReturnData d p (c j))
    (hLinked:∀j V,IsOpen V→littleFill (R j).L⊆V→Linked d p (c j) V a)
    {u v:ι→ℂ→ℂ}
    (hvd:∀j,DifferentiableOn ℂ (v j) (ball (0:ℂ) 1))
    (hvi:∀j,InjOn (v j) (ball (0:ℂ) 1))
    (hPhase:∀ᶠ j in l,∀i,0 < i → i<p→
      Disjoint (phase d i (c j) (A (c j)) '' (u j '' ball (0:ℂ) 1))
        (v j '' ball (0:ℂ) 1))
    {G:ℂ→ℂ}(L:Frame d G)(hEq:EqOn G (phase d p c₀ (A c₀)) L.U)
    (hu:TendstoLocallyUniformlyOn u L.source.φ l (ball (0:ℂ) 1))
    (hv:TendstoLocallyUniformlyOn v L.target.φ l (ball (0:ℂ) 1))
    (h0:(0:ℂ)∈fill L)
    {r₀:ℝ}(hr₀:0≤r₀)(hr₀1:r₀<1)
    (hCore:fill L⊆L.source.φ ''closedBall (0:ℂ) r₀)
    (hUpper:∀Q:Set ℂ,IsOpen Q→fill L⊆Q→
      ∀ᶠ j in l,(fun z:ℂ=>A (c j)*z) ''littleFill (R j).L⊆Q)
    (H:ℂ≃ₜℂ)(βH:BeltramiCoeff)(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hImg:H ''fill L=filledJuliaSet d y)
    {O:Set ℂ}(hO:IsOpen O)(hKO:fill L⊆O)(hOU:O⊆L.U)
    (hConj:∀z∈O,H (G z)=criticalIter d y (H z))
    (hAE:∀ᵐ z:ℂ,z∈fill L→DifferentiableAt ℂ H z):
    (c₀,y)∈GlobalLinkedGraph d p a Y:=by
  obtain ⟨R₀,_,hG,_⟩:=actual_raw_normalized_frame_limit_global_witness hd hp hc hy A hA hA₀ R hLinked
    hvd hvi hPhase L hEq hu hv h0 hr₀ hr₀1 hCore hUpper H βH hH hH0 hImg hO hKO hOU hConj hAE
  exact hG

end GeneralMultibrot.ActualPrimitiveGlobalLinkedGraph
