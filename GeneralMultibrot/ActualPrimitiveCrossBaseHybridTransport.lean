/- Re-center actual near-class marked hybrid inputs at another
reference globalization of the SAME physical analytic return and
same model coefficient. The fixed centralizer is derived from the
actual common-core conjugacies, not postulated. The transported
sequence meets the exact same-base projector idempotence inputs on
all points of any sufficiently narrow compactly contained chart. -/
module
public import GeneralMultibrot.ActualPrimitiveSameMarkedReturnCore
public import GeneralMultibrot.ActualPrimitiveSameMarkedReturnLabel
public import GeneralMultibrot.ActualPrimitiveMatingJointLimits

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.ActualUniformGRPrincipal
open GeneralMultibrot.ActualUniformGRTubingQC GeneralMultibrot.ActualPrimitiveSameMarkedReturnCore
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.RigidityLocalQC (qc_comp)
namespace GeneralMultibrot.ActualPrimitiveCrossBaseHybridTransport
set_option autoImplicit false
set_option maxHeartbeats 5000000

/-- Actual common bounded reference domain forces equality of both
physical survivor cores; its domain preimage supplies a true open
region on which the base-change centralizer commutes with f_y. -/
theorem actual_same_base_hybrid_centralizer {d:ℕ}(hd:2≤d){y:ℂ}
    {g:ℂ→ℂ}{H₁ H₂:ℂ≃ₜℂ}{β₁ β₂:BeltramiCoeff}
    (hH₁:IsQCAnalytic H₁ β₁)(hH₂:IsQCAnalytic H₂ β₂)
    (hH₁0:H₁ 0=0)(hH₂0:H₂ 0=0)
    (hHy₁:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₁ z)
    (hHy₂:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₂ z)
    {W:Set ℂ}(hWo:IsOpen W)(hWb:Bornology.IsBounded W)
    (hK₁:H₁ ''filledJuliaSet d y⊆W)(hK₂:H₂ ''filledJuliaSet d y⊆W)
    (hConj₁:∀z,H₁ z∈W→ g (H₁ z)=H₁ (criticalIter d y z))
    (hConj₂:∀z,H₂ z∈W→ g (H₂ z)=H₂ (criticalIter d y z)):
    let C:=H₂.trans H₁.symm
    ∃βC:BeltramiCoeff,IsQCAnalytic C βC∧C 0=0∧
      C ''filledJuliaSet d y=filledJuliaSet d y∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ C z)∧
      (∀z,H₂ z∈W→criticalIter d y (C z)=C (criticalIter d y z)):=by
  dsimp only
  let K:=filledJuliaSet d y
  let C:=H₂.trans H₁.symm
  have hSame:H₁ ''K=H₂ ''K:=
    (actual_marked_core_eq_survivor hd hWb hK₁ hConj₁).trans
      (actual_marked_core_eq_survivor hd hWb hK₂ hConj₂).symm
  have hH₁e:hH₁.1.1.homeomorph (⇑H₁)=H₁:=
    Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  have hH₂e:hH₂.1.1.homeomorph (⇑H₂)=H₂:=
    Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨γ₁,hI₁⟩:=hH₁.inverse_isQCAnalytic
  rw[hH₁e] at hI₁
  obtain ⟨γ₂,hI₂⟩:=hH₂.inverse_isQCAnalytic
  rw[hH₂e] at hI₂
  obtain ⟨β,hC⟩:=qc_comp hI₁ hH₂
  have hC0:C 0=0:=by
    change H₁.symm (H₂ 0)=0
    rw[hH₂0,←hH₁0,H₁.symm_apply_apply,hH₁0]
  have hIm:C ''K=K:=by
    rw[show ⇑C=(⇑H₁.symm)∘(⇑H₂) from rfl,Set.image_comp,←hSame]
    ext z;constructor
    · rintro ⟨w,⟨v,hv,rfl⟩,rfl⟩;simpa using hv
    · intro hz
      exact ⟨H₁ z,mem_image_of_mem H₁ hz,H₁.symm_apply_apply z⟩
  have hIdQC:∃β:BeltramiCoeff,IsQCAnalytic (Homeomorph.refl ℂ) β:=by
    obtain ⟨β,hβ,_⟩:=actual_affine_K_one (a:=1) one_ne_zero 0
    exact ⟨β,by simpa using! hβ⟩
  obtain ⟨βid,hβid⟩:=hIdQC
  have hI₁hy:∀ᵐ z:ℂ,z∈H₁ ''K→DifferentiableAt ℂ H₁.symm z:=by
    have h:=GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique.actual_globalized_hybrid_comparison_ae hH₁ hβid hHy₁
      (Eventually.of_forall fun _ _=>differentiableAt_id)
    simpa using h
  have hInvPull:=ae_inverse_of_null_image H₂.symm
    (GeneralMultibrot.RigidityMRMT.qc_image_null hI₂) hI₁hy
  have hChy:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ C z:=by
    filter_upwards[hHy₂,hInvPull] with z hz₂ hz₁ hzK
    have hImg:H₂ z∈H₁ ''K:=hSame.symm ▸ mem_image_of_mem H₂ hzK
    have hh:DifferentiableAt ℂ H₁.symm (H₂ z):=by simpa using hz₁ hImg
    exact hh.comp z (hz₂ hzK)
  refine ⟨β,hC,hC0,hIm,hChy,?_⟩
  intro z hz
  apply H₁.injective
  change H₁ (criticalIter d y (H₁.symm (H₂ z)))=
    H₁ (H₁.symm (H₂ (criticalIter d y z)))
  rw[H₁.apply_symm_apply,←hConj₂ z hz,
    ←hConj₁ _ (by rw[H₁.apply_symm_apply];exact hz),H₁.apply_symm_apply]

/-- The exact cross-reference transport for a sequence of real
same-class inputs, including both marked inverse limits and uniform
true conjugacy for ALL points of the narrower input chart. -/
theorem actual_recenter_hybrid_sequence {d:ℕ}(hd:2≤d){y:ℂ}
    {g:ℂ→ℂ}{H₁ H₂:ℂ≃ₜℂ}{β₁ β₂:BeltramiCoeff}
    (hH₁:IsQCAnalytic H₁ β₁)(hH₂:IsQCAnalytic H₂ β₂)
    (hH₁0:H₁ 0=0)(hH₂0:H₂ 0=0)
    (hHy₁:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₁ z)
    (hHy₂:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₂ z)
    {W V X:Set ℂ}(hWo:IsOpen W)(hWb:Bornology.IsBounded W)
    (hK₁:H₁ ''filledJuliaSet d y⊆W)(hK₂:H₂ ''filledJuliaSet d y⊆W)
    (hConj₁:∀z,H₁ z∈W→ g (H₁ z)=H₁ (criticalIter d y z))
    (hConj₂:∀z,H₂ z∈W→ g (H₂ z)=H₂ (criticalIter d y z))
    (hX:IsCompact (closure X))(hXW:closure X⊆W)(hXV:X⊆V)
    {f:ℕ→ℂ→ℂ}{J:ℕ→ℂ≃ₜℂ}{βJ:ℕ→BeltramiCoeff}
    (hJ:∀j,IsQCAnalytic (J j) (βJ j))(hJ0:∀j,J j 0=0)
    (hHy:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (J j) z)
    (hJt:∀z,Joint (fun j=>⇑(J j)) H₁ z)
    (hJit:∀z,Joint (fun j=>⇑(J j).symm) H₁.symm z)
    (hF:∀j z,J j z∈V→f j (J j z)=J j (criticalIter d y z)):
    ∃J':ℕ→ℂ≃ₜℂ,∃β':ℕ→BeltramiCoeff,
      (∀j,IsQCAnalytic (J' j) (β' j))∧(∀j,J' j 0=0)∧
      (∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (J' j) z)∧
      (∀z,Joint (fun j=>⇑(J' j)) H₂ z)∧
      (∀z,Joint (fun j=>⇑(J' j).symm) H₂.symm z)∧
      (∀ᶠ j in atTop,∀z,J' j z∈X→f j (J' j z)=J' j (criticalIter d y z)):=by
  let C:=H₂.trans H₁.symm
  obtain ⟨βC,hC,hC0,hIm,hChy,hComm⟩:=actual_same_base_hybrid_centralizer hd hH₁ hH₂ hH₁0 hH₂0
    hHy₁ hHy₂ hWo hWb hK₁ hK₂ hConj₁ hConj₂
  let J':ℕ→ℂ≃ₜℂ:=fun j=>C.trans (J j)
  have hCInvHome:hC.1.1.homeomorph (⇑C)=C:=
    Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨γ,hCI⟩:=hC.inverse_isQCAnalytic
  rw[hCInvHome] at hCI
  have hQ(j:ℕ):∃β',IsQCAnalytic (J' j) β':=qc_comp (f:=J j) (g:=C) (hJ j) hC
  choose β' hβ' using hQ
  have hZero(j:ℕ):J' j 0=0:=by change J j (C 0)=0;rw[hC0,hJ0]
  have hHybrid(j:ℕ):∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (J' j) z:=by
    have hPull:=ae_inverse_of_null_image C.symm
      (GeneralMultibrot.RigidityMRMT.qc_image_null hCI) (hHy j)
    filter_upwards[hChy,hPull] with z hzC hzJ hzK
    have hZ:C z∈filledJuliaSet d y:=hIm ▸ mem_image_of_mem C hzK
    have hj:DifferentiableAt ℂ (J j) (C z):=by simpa using hzJ hZ
    exact hj.comp z (hzC hzK)
  have hT(z:ℂ):Joint (fun j=>⇑(J' j)) H₂ z:=by
    have h:= (hJt (C z)).at tendsto_fst (C.continuous.continuousAt.tendsto.comp tendsto_snd)
    change Tendsto (fun u:ℕ × ℂ=>J u.1 (C u.2)) (atTop×ˢ𝓝 z) (𝓝 (H₁ (C z))) at h
    have hEq:H₁ (C z)=H₂ z:=H₁.apply_symm_apply _
    rw [hEq] at h
    exact h
  have hTi(z:ℂ):Joint (fun j=>⇑(J' j).symm) H₂.symm z:=by
    have h:=C.symm.continuous.continuousAt.tendsto.comp (hJit z)
    change Tendsto (fun u:ℕ × ℂ=>C.symm ((J u.1).symm u.2))
      (atTop×ˢ𝓝 z) (𝓝 (C.symm (H₁.symm z))) at h
    have hEq:C.symm (H₁.symm z)=H₂.symm z:=by
      change H₂.symm (H₁ (H₁.symm z))=H₂.symm z;rw[H₁.apply_symm_apply]
    rw [hEq] at h
    exact h
  have hRoom:∀ᶠ j in atTop,∀x∈closure X,H₂ ((J' j).symm x)∈W:=by
    suffices hall : ∀ᶠ q : ℕ × ℂ in (atTop ×ˢ 𝓝ˢ (closure X)), H₂ ((J' q.1).symm q.2) ∈ W from
      hall.curry.mono fun j hj => fun w hw => hj.self_of_nhdsSet w hw
    rw [hX.prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    intro x hx
    have hT':Tendsto (fun p:ℕ × ℂ=>H₂ ((J' p.1).symm p.2)) (atTop×ˢ𝓝 x) (𝓝 x):=by
      simpa only[H₂.apply_symm_apply] using! H₂.continuous.continuousAt.tendsto.comp (hTi x)
    exact hT'.eventually (hWo.mem_nhds (hXW hx))
  refine ⟨J',β',hβ',hZero,hHybrid,hT,hTi,?_⟩
  filter_upwards[hRoom] with j hj z hz
  have hZ:H₂ z∈W:=by
    have h:=hj (J' j z) (subset_closure hz)
    rwa[(J' j).symm_apply_apply] at h
  change f j (J j (C z))=J j (C (criticalIter d y z))
  exact (hF j (C z) (hXV hz)).trans (congrArg (J j) (hComm z hZ))

end GeneralMultibrot.ActualPrimitiveCrossBaseHybridTransport
