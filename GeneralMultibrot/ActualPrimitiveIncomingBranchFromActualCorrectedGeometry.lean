/- Convert an actual retained physical→model hybrid limit and its
varying actual charts into the exact model→physical incoming branch
needed by the finite recenter comparator. The corrected core
centralizer comes from two true MarkedReturnData at the SAME physical
parameter, not from an independently imposed same-class identity. -/
module
public import GeneralMultibrot.ActualPrimitiveFiniteIncomingRecenterBranches
public import GeneralMultibrot.ActualPrimitiveMarkedCoreCentralizer
public import GeneralMultibrot.ActualPrimitiveMovingCentralizerProvider
public import GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
public import GeneralMultibrot.ActualB14PieceQcFiniteCollarAmbient
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveFiniteIncomingRecenterBranches
open GeneralMultibrot.ActualPrimitiveMarkedCoreCentralizer
open GeneralMultibrot.ActualPrimitiveMovingCentralizerProvider
open GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
open GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualPrimitiveIncomingBranchFromActualCorrectedGeometry
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_incoming_branch_from_corrected_geometry
    {d p:ℕ}(hd:2≤d)(hp:0<p){c₀ y:ℂ}(hc₀:c₀∈multibrotSet d)
    (hy:y∈multibrotSet d)(hy0:y≠0)
    {labels c:ℕ→ℂ}(hl:∀j,labels j∈multibrotSet d)
    {A:ℂ→ℂ}(hA:A c₀≠0)
    (R₁ R₂:MarkedReturnData d p c₀)
    {K₁ K₂ N₁ N₂:Set ℂ}
    (hScaled₁:(fun z:ℂ=>A c₀*z) ''littleFill R₁.L=K₁)
    (hScaled₂:(fun z:ℂ=>A c₀*z) ''littleFill R₂.L=K₂)
    (hN₁:IsOpen N₁)(hN₂:IsOpen N₂)(hKN₁:K₁⊆N₁)(hKN₂:K₂⊆N₂)
    {H₁ H:ℂ≃ₜℂ}{β₁ βH:BeltramiCoeff}
    (hH₁:IsQCAnalytic H₁ β₁)(hH:IsQCAnalytic H βH)
    (h10:H₁ 0=0)(hH0:H 0=0)
    (hMap₁:H₁ ''K₁=filledJuliaSet d y)(hMapH:H ''filledJuliaSet d y=K₂)
    (hConj₁:∀z∈N₁,H₁ (normalizedReturn d p A c₀ z)=criticalIter d y (H₁ z))
    (hConjH:∀z,H z∈N₂→normalizedReturn d p A c₀ (H z)=H (criticalIter d y z))
    (hAE₁:∀ᵐ z:ℂ,z∈K₁→DifferentiableAt ℂ H₁ z)
    (hAEH:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {J:ℕ→ℂ≃ₜℂ}{β:ℕ→BeltramiCoeff}{L ξ:ℝ}(hL:1≤L)(hξ:0<ξ)
    {Kphys:ℕ→Set ℂ}
    (hJ:∀j,IsQCAnalytic (J j) (β j))(hJK:∀j,(β j).K≤L)
    (hJ0:∀j,J j 0=0)(hJcore:∀j,J j ''Kphys j=filledJuliaSet d (labels j))
    (hJhy:∀j,∀ᵐ z:ℂ,z∈Kphys j→DifferentiableAt ℂ (J j) z)
    (hJconj:∀j z,greenPotential d (labels j) (J j z)<ξ→
      J j (normalizedReturn d p A (c j) z)=criticalIter d (labels j) (J j z))
    {Jraw:ℂ≃ₜℂ}
    (hRawExt:EqOn H₁ Jraw K₁ᶜ)
    (hJraw:∀z,Joint (fun j=>⇑(J j)) Jraw z)
    (hJrawI:∀z,Joint (fun j=>⇑((J j).symm)) Jraw.symm z)
    {X:Set ℂ}{q:ℕ→Tan d X}
    (hq:∀j,EqOn (fn (q j)) (normalizedReturn d p A (c j)) X):
    Nonempty (IncomingBranch d hd y labels H X q):=by
  obtain ⟨hSame,C,γ,η,hη,hC,hC0,hCore,hAlign,hCHy,hComm⟩:=
    actual_marked_core_centralizer hd hp hc₀ hy R₁ R₂ hA hScaled₁ hScaled₂ hN₁ hN₂ hKN₁ hKN₂
      hH₁ hH h10 hH0 hMap₁ hMapH hConj₁ hConjH hAE₁ hAEH
  obtain ⟨t,ht,K,hK,B,βB,hB,hBK,hBId,hBhy,hFormula,hBComm⟩:=
    actual_moving_centralizer_provider hd hy hy0 hC hC0 hCore hCHy hη hComm hl
  have hInvQC(j:ℕ):∃βi:BeltramiCoeff,IsQCAnalytic (J j).symm βi∧βi.K≤L:=by
    obtain ⟨βi,hβi,hβiK⟩:=actual_qc_inversion_K (hJ j)
    have he:(hJ j).1.1.homeomorph (⇑(J j))=J j:=by ext z;exact IsHomeomorph.homeomorph_apply _ _ _
    rw[he] at hβi
    exact ⟨βi,hβi,hβiK.trans (hJK j)⟩
  choose βi hIQ hIK using hInvQC
  have hIhy(j:ℕ):∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ (J j).symm z:=by
    obtain ⟨_,_,hHy⟩:=actual_inverse_hybrid_AE_full_core (hJ j) (hJcore j) (hJhy j)
    exact hHy
  have hIcore(j:ℕ):(J j).symm ''filledJuliaSet d (labels j)=Kphys j:=by
    rw[←hJcore j,image_image];simp
  have hI0(j:ℕ):(J j).symm 0=0:=by
    apply (J j).injective
    rw[(J j).apply_symm_apply,hJ0 j]
  have hRawMap:Jraw ''K₁=filledJuliaSet d y:=by
    have he:H₁ ''K₁ᶜ=Jraw ''K₁ᶜ:=image_congr hRawExt
    rw[H₁.image_compl,Jraw.image_compl,hMap₁] at he
    exact (compl_injective he).symm
  have hRawIcore:Jraw.symm ''filledJuliaSet d y=H₁.symm ''filledJuliaSet d y:=by
    have h1:Jraw.symm ''filledJuliaSet d y=K₁:=by rw[←hRawMap,image_image];simp
    have h2:H₁.symm ''filledJuliaSet d y=K₁:=by rw[←hMap₁,image_image];simp
    exact h1.trans h2.symm
  have hRawIext:∀z∉filledJuliaSet d y,Jraw.symm z=H₁.symm z:=by
    intro z hz
    have hOut:H₁.symm z∉K₁:=by
      intro hmem
      exact hz (hMap₁ ▸ (show z∈H₁ ''K₁ from ⟨H₁.symm z,hmem,H₁.apply_symm_apply z⟩))
    apply Jraw.injective
    rw[Jraw.apply_symm_apply,←hRawExt hOut,H₁.apply_symm_apply]
  have hConj(j:ℕ)(z:ℂ)(hz:(J j).symm z∈X)(hh:greenPotential d (labels j) z<ξ):
      fn (q j) ((J j).symm z)=(J j).symm (criticalIter d (labels j) z):=by
    apply (J j).injective
    rw[hq j hz,(J j).apply_symm_apply]
    have he:=hJconj j ((J j).symm z) (by rwa[(J j).apply_symm_apply])
    simpa using he
  exact ⟨{
    C:=C,H₁:=H₁.symm,core:=hCore,align:=hAlign,B:=B,J:=fun j=>(J j).symm,
    βB:=βB,βJ:=βi,K:=K,L:=L,t:=t,ξ:=ξ,Kpos:=hK,Lpos:=hL,tpos:=ht,ξpos:=hξ,
    Bqc:=hB,BK:=hBK,Jqc:=hIQ,JK:=hIK,BId:=hBId,Bhy:=hBhy,Jhy:=hIhy,J0:=hI0,
    Kphys:=Kphys,Jcore:=hIcore,formula:=hFormula,R₁:=Jraw.symm,Jraw:=hJrawI,JrawI:=by simpa using hJraw,
    R₁ext:=hRawIext,R₁core:=hRawIcore,comm:=hBComm,conj:=hConj}⟩
end GeneralMultibrot.ActualPrimitiveIncomingBranchFromActualCorrectedGeometry
