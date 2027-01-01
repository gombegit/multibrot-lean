/- Exact scalar-zero eligibility geometric endpoint. A true normalized
local hybrid core on a Weak chart target is the whole original return
fill of one genuine same-center primitive marked return. The actual
normalized model and its hybrid coordinates are retained exactly. -/
module
public import GeneralMultibrot.ActualUniformGRPrincipal
public import GeneralMultibrot.ActualPrimitiveLinkedHybridCoreEquality
public import GeneralMultibrot.ActualPrimitiveWeakActualConnectedReturn
public import GeneralMultibrot.ActualAKLSQCLocalDistortion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveWeakActualConnectedReturn GeneralMultibrot.ActualPrimitiveLinkedHybridCoreEquality
open GeneralMultibrot.ActualAKLSQCLocalDistortion GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.ActualUniformGRPrincipal GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.ActualPrimitiveWeakExactHybridEligibility
set_option maxHeartbeats 3400000

theorem actual_weak_exact_hybrid_eligibility {d p:ℕ}(hd:2≤d)(hp:0<p)
    {g:ℂ→ℂ}{M U:Set ℂ}(X:ModelChart g M U)
    (A:ℂ→ℂ){Lcap:ℝ}{Up:Set ℂ}{a c:ℂ}
    (W:Weak d p A (X.nr d p A) X.R Lcap Up X.Q X.H (closure X.W) a c)
    {K:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)
    (hKn:K.Nontrivial)(hK0:(0:ℂ)∈K)(hKQ:K⊆X.Q)
    {y:ℂ}{H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hImg:H ''K=filledJuliaSet d y)
    {O:Set ℂ}(hO:IsOpen O)(hKO:K⊆O)
    (hConj:∀z∈O,H (normalizedReturn d p A c z)=criticalIter d y (H z))
    (hAE:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ H z):
    ∃R:MarkedReturnData d p c,R.L.U=W.source.E∧R.L.V=W.source.V∧c∈multibrotSet d∧
      ((fun z:ℂ=>A c*z) ''littleFill R.L)=K∧
      (∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
        ((criticalIter d c)^[j] ''littleFill R.L))∧
      (∀V:Set ℂ,IsOpen V→littleFill R.L⊆V→Linked d p c V a)∧
      ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧J 0=0∧
        J ''littleFill R.L=filledJuliaSet d y∧
      ∃Ophys:Set ℂ,IsOpen Ophys∧littleFill R.L⊆Ophys∧
        (∀z∈Ophys,J ((criticalIter d c)^[p] z)=criticalIter d y (J z))∧
        (∀ᵐ z:ℂ,z∈littleFill R.L→DifferentiableAt ℂ J z):=by
  let α:=A c
  let F:ℂ→ℂ:=(criticalIter d c)^[p]
  let P:=normalizedReturn d p A c
  have hα:α≠0:=W.scale
  have hInv:MapsTo P K K:=by
    intro z hz
    have hHz:H z∈filledJuliaSet d y:=hImg ▸ mem_image_of_mem _ hz
    have hHp:H (P z)∈filledJuliaSet d y:=by
      rw[hConj _ (hKO hz)]
      change H z∈(criticalIter d y)⁻¹'filledJuliaSet d y
      rw[preimage_filledJuliaSet hd]
      exact hHz
    obtain ⟨w,hw,he⟩:=hImg.symm ▸ hHp
    exact H.injective he ▸ hw
  obtain ⟨R,hRU,hRV,hM,hPhase,hLink⟩:=actual_weak_connected_core_gives_true_linked_return hd hp X A W
    hKc hK0 hKQ hInv
  let S:=Homeomorph.mulLeft₀ α hα
  have hS(z:ℂ):S z=α*z:=rfl
  have hSi(z:ℂ):S.symm z=z/α:=by
    apply S.injective
    rw[S.apply_symm_apply,hS]
    field_simp
  let Kphys:=S.symm ''K
  have hKP:IsCompact Kphys:=hK.image S.symm.continuous
  have hKPc:IsPreconnected Kphys:=hKc.image _ S.symm.continuous.continuousOn
  have hKPf:IsPreconnected Kphysᶜ:=by rw[show Kphysᶜ=S.symm ''Kᶜ from (S.symm.image_compl K).symm];exact hKf.image _ S.symm.continuous.continuousOn
  have hKPn:Kphys.Nontrivial:=hKn.image S.symm.injective
  have hKP0:(0:ℂ)∈Kphys:=⟨0,hK0,by rw[hSi,zero_div]⟩
  have hKPv:Kphys⊆W.source.V:=by
    rintro _ ⟨z,hz,rfl⟩
    rw[W.targetEq]
    change α*S.symm z∈X.Q
    rw[←hS,S.apply_symm_apply]
    exact hKQ hz
  have hKPInv:MapsTo F Kphys Kphys:=by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨P w,hInv hw,?_⟩
    rw[hSi,hSi]
    change α*F (w/α)/α=F (w/α)
    field_simp
  have hKPU:Kphys⊆R.L.U:=by
    rw[hRU,W.component]
    exact hKPc.subset_connectedComponentIn hKP0 (fun z hz=>hKPv (hKPInv hz))
  let J:=S.trans H
  have hJ(z:ℂ):J z=H (α*z):=rfl
  have hJ0:J 0=0:=by rw[hJ,mul_zero,hH0]
  have hJImg:J ''Kphys=filledJuliaSet d y:=by
    change (H∘S) ''(S.symm ''K)=_
    rw[image_comp]
    have he:S ''(S.symm ''K)=K:=by
      rw[←image_comp]
      have h:S∘S.symm=id:=by funext z;exact S.apply_symm_apply _
      rw[h,image_id]
    rw[he,hImg]
  obtain ⟨βS,hSQC,_⟩:=actual_affine_K_one hα 0
  have hSQC':IsQCAnalytic S βS:=by
    convert hSQC using 1
    funext z
    rw[hS,add_zero]
  obtain ⟨β,hJQC⟩:=qc_comp hH hSQC'
  have hJQC':IsQCAnalytic J β:=hJQC
  let Ophys:=S⁻¹' O
  have hOphys:IsOpen Ophys:=hO.preimage S.continuous
  have hKOphys:Kphys⊆Ophys:=by
    rintro _ ⟨z,hz,rfl⟩
    change S (S.symm z)∈O
    rw[S.apply_symm_apply]
    exact hKO hz
  have hConjphys:∀z∈Ophys,J (F z)=criticalIter d y (J z):=by
    intro z hz
    rw[hJ,hJ]
    have h:=hConj (S z) hz
    change H (α*F (α*z/α))=criticalIter d y (H (α*z)) at h
    rwa[show α*z/α=z by field_simp] at h
  have hAEphys:∀ᵐ z:ℂ,z∈Kphys→DifferentiableAt ℂ J z:=by
    filter_upwards[actual_qc_ae_pull hSQC' hAE] with z hz hzK
    have hSK:S z∈K:=by obtain ⟨w,hw,rfl⟩:=hzK;simpa only[S.apply_symm_apply] using hw
    have hHd:=hz hSK
    rw[hS] at hHd
    exact (hHd.comp z ((differentiableAt_id.const_mul α))).congr_of_eventuallyEq (Eventually.of_forall hJ)
  have hFill:=actual_little_fill_eq_from_hybrid_core hd hp R hKP hKPc hKPf hKPn hKP0 hKPU J hJ0 hJImg
    (fun z hz=>hConjphys z (hKOphys hz))
  refine ⟨R,hRU,hRV,hM,?_,hPhase,hLink,J,β,hJQC',hJ0,?_,Ophys,hOphys,?_,hConjphys,?_⟩
  · rw[hFill]
    change S ''(S.symm ''K)=K
    rw[image_image]
    simp[Function.comp_def]
  · rw[hFill]
    exact hJImg
  · rw[hFill]
    exact hKOphys
  · rw[hFill]
    exact hAEphys
end GeneralMultibrot.ActualPrimitiveWeakExactHybridEligibility
