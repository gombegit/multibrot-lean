/- Compose the actual transported model centralizer with the
actual eligible hybrid input; retain the same true filled core,
uniform QC bound, critical anchor, hybrid AE, and BOTH directional
exterior limits. Local conjugacy is on its actual Green collar. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingCentralizerInverseExterior
public import GeneralMultibrot.ActualPrimitiveCrossBaseHybridTransport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMovingCentralizerExteriorJoint
open GeneralMultibrot.ActualPrimitiveMovingCentralizerInverseExterior
open GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityMRMT
open GeneralMultibrot.ActualDynamicalBoettcher (globalChi globalPhi)
namespace GeneralMultibrot.ActualPrimitiveMovingRecenterCandidate
set_option autoImplicit false

theorem actual_moving_recenter_candidate
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {a:ℕ→ℂ}(ha:∀j,a j∈multibrotSet d)(haLim:Tendsto a atTop (𝓝 y))
    {C H₁ H₂:ℂ≃ₜℂ}(hCore:C '' filledJuliaSet d y=filledJuliaSet d y)
    (hCH:∀z,H₁ (C z)=H₂ z)
    {B J:ℕ→ℂ≃ₜℂ}{βB βJ:ℕ→BeltramiCoeff}{K L t:ℝ}
    (hB:∀j,IsQCAnalytic (B j) (βB j))(hBK:∀j,(βB j).K≤K)
    (hJ:∀j,IsQCAnalytic (J j) (βJ j))(hJK:∀j,(βJ j).K≤L)
    (hBId:∀j,EqOn (B j) id (filledJuliaSet d (a j)))
    (hBhy:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (a j)→DifferentiableAt ℂ (B j) z)
    (hJhy:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (a j)→DifferentiableAt ℂ (J j) z)
    (hJ0:∀j,J j 0=0)
    {P:ℕ→Set ℂ}(hJcore:∀j,J j ''filledJuliaSet d (a j)=P j)
    (hFormula:∀j,∀z∉filledJuliaSet d (a j),
      B j z=globalChi d hd (a j)
        (globalPhi d hd y (C (globalChi d hd y (globalPhi d hd (a j) z)))))
    (hJext:∀z∉filledJuliaSet d y,Joint (fun j=>⇑(J j)) H₁ z)
    (hJinv:∀z∉filledJuliaSet d y,Joint (fun j=>⇑((J j).symm)) H₁.symm (H₁ z))
    (hComm:∀j z,Real.exp (greenPotential d (a j) z)≤t→
      criticalIter d (a j) (B j z)=B j (criticalIter d (a j) z))
    {q:ℕ→ℂ→ℂ}{V:ℕ→Set ℂ}
    (hConj:∀j z,J j z∈V j→q j (J j z)=J j (criticalIter d (a j) z)):
    ∃E:ℕ→ℂ≃ₜℂ,∃γ:ℕ→BeltramiCoeff,
      (∀j,E j=(B j).trans (J j))∧
      (∀j,IsQCAnalytic (E j) (γ j)∧(γ j).K≤L*K∧E j 0=0∧
        E j ''filledJuliaSet d (a j)=P j)∧
      (∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (a j)→DifferentiableAt ℂ (E j) z)∧
      (∀z∉filledJuliaSet d y,Joint (fun j=>⇑(E j)) H₂ z)∧
      (∀z∉filledJuliaSet d y,Joint (fun j=>⇑((E j).symm)) H₂.symm (H₂ z))∧
      ∀j z,E j z∈V j→Real.exp (greenPotential d (a j) z)≤t→
        q j (E j z)=E j (criticalIter d (a j) z):=by
  let E(j:ℕ):ℂ≃ₜℂ:=(B j).trans (J j)
  have hE(j:ℕ):∃γ:BeltramiCoeff,IsQCAnalytic (E j) γ∧γ.K≤L*K:=by
    obtain ⟨γ,hγ,hγK⟩:=GeneralMultibrot.ActualUniformGRTubingQC.actual_qc_comp_bound (hJ j) (hB j)
    exact ⟨γ,hγ,hγK.trans (mul_le_mul (hJK j) (hBK j)
      (zero_le_one.trans (βB j).one_le_K) ((zero_le_one.trans (βJ j).one_le_K).trans (hJK j)))⟩
  choose γ hγ hγK using hE
  have hBim(j:ℕ):B j ''filledJuliaSet d (a j)=filledJuliaSet d (a j):=by
    rw[image_congr (hBId j),image_id]
  refine ⟨E,γ,fun _=>rfl,?_,?_,?_,?_,?_⟩
  · intro j
    refine ⟨hγ j,hγK j,?_,?_⟩
    · change J j (B j 0)=0
      rw[hBId j ((mem_multibrotSet_iff_zero_mem_filled d _).1 (ha j)),id_eq,hJ0]
    · change (J j∘B j) ''filledJuliaSet d (a j)=P j
      rw[Set.image_comp,hBim,hJcore]
  · intro j
    have hHome:(hB j).1.1.homeomorph (⇑(B j))=B j:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
    obtain ⟨δ,hI⟩:=(hB j).inverse_isQCAnalytic
    rw[hHome] at hI
    have hPull:=ae_inverse_of_null_image (B j).symm (qc_image_null hI) (hJhy j)
    filter_upwards[hBhy j,hPull] with z hz hJz hzK
    have hzB:B j z∈filledJuliaSet d (a j):=hBim j ▸ mem_image_of_mem _ hzK
    have hj:DifferentiableAt ℂ (J j) (B j z):=by simpa using hJz hzB
    exact hj.comp z (hz hzK)
  · exact actual_recenter_candidate_exterior_joint hd hy ha haLim hCore hCH hFormula hJext
  · intro z hz
    have hCz:C z∉filledJuliaSet d y:=by
      have he:C ''(filledJuliaSet d y)ᶜ=(filledJuliaSet d y)ᶜ:=by rw[C.image_compl,hCore]
      change C z∈(filledJuliaSet d y)ᶜ
      rw[←he]
      exact mem_image_of_mem C hz
    have hI:=actual_transported_centralizer_inverse_joint hd hy ha haLim hCore hFormula (C z) hCz
    have hJ' := hJinv (C z) hCz
    have hJ'' : Tendsto (fun q:ℕ × ℂ=>(J q.1).symm q.2) (atTop×ˢ𝓝 (H₂ z)) (𝓝 (C z)):=by
      unfold Joint at hJ'
      rwa[H₁.symm_apply_apply,hCH z] at hJ'
    have h:=hI.at tendsto_fst hJ''
    unfold Joint
    change Tendsto (fun q:ℕ × ℂ=>(B q.1).symm ((J q.1).symm q.2))
      (atTop×ˢ𝓝 (H₂ z)) (𝓝 (H₂.symm (H₂ z)))
    simpa[C.symm_apply_apply,H₂.symm_apply_apply] using h
  · intro j z hz ht
    change q j (J j (B j z))=J j (B j (criticalIter d (a j) z))
    rw[hConj j (B j z) hz,hComm j z ht]
end GeneralMultibrot.ActualPrimitiveMovingRecenterCandidate
