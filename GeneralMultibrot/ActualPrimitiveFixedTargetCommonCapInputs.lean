/- True common scalar-projector input cap for a fixed connected model
class. The literal original frames and same selected hybrid core
supply actual room; the positive Green collar is kept uniform under
joint convergence. All maps are model→physical when passed to the
fixed-label projector, with AE conformality on the full literal core,
not just its interior. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedTargetRawHybridEquality
public import GeneralMultibrot.ActualPrimitiveWeakGreenTrap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityMRMT
open GeneralMultibrot.ActualPrimitiveWeakGreenTrap
namespace GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
set_option maxHeartbeats 3000000

theorem actual_inverse_hybrid_AE_full_core
    {J:ℂ≃ₜℂ}{β:BeltramiCoeff}(hJ:IsQCAnalytic J β)
    {K L:Set ℂ}(hMap:J ''K=L)
    (hAE:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ J z):
    ∃γ:BeltramiCoeff,IsQCAnalytic J.symm γ∧
      (∀ᵐ z:ℂ,z∈L→DifferentiableAt ℂ J.symm z):=by
  have hEq:hJ.1.1.homeomorph (⇑J)=J:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨γ,hI⟩:=hJ.inverse_isQCAnalytic
  rw[hEq] at hI
  have hGood:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ J.symm (J z):=by
    filter_upwards[hAE,qc_good_differential hJ] with z hz hgood hK
    have hD:=hz hK
    have hN:deriv J z≠0:=by
      rw[←dz_eq_deriv_of_differentiableAt_complex hD]
      exact hgood.2.2.1
    have hD':HasDerivAt (⇑J) (deriv J z) (J.symm (J z)):=by simpa using hD.hasDerivAt
    have he:((⇑J)∘(⇑J.symm))=ᶠ[𝓝 (J z)]id:=
      Eventually.of_forall fun w=>J.apply_symm_apply w
    exact (HasDerivAt.of_comp_left J.symm.continuous.continuousAt hD'
      (hasDerivAt_id (J z)) hN he).differentiableAt
  refine ⟨γ,hI,?_⟩
  filter_upwards[ae_inverse_of_null_image J (qc_image_null hJ) hGood] with z hz hZ
  obtain ⟨w,hw,rfl⟩:=hMap.symm ▸ hZ
  simpa only[J.symm_apply_apply] using hz (by simpa only[J.symm_apply_apply] using hw)

theorem actual_fixed_target_common_cap_inputs {ι:Type*}{l:Filter ι}[NeBot l]
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {K:ι→Set ℂ}{K₀ O:Set ℂ}(hO:IsOpen O)(hKO:K₀⊆O)
    {P:ι→ℂ→ℂ}{P₀:ℂ→ℂ}
    {J:ι→ℂ≃ₜℂ}{β:ι→BeltramiCoeff}{H:ℂ≃ₜℂ}{βH:BeltramiCoeff}
    (hJ:∀j,IsQCAnalytic (J j) (β j))(hJ0:∀j,J j 0=0)
    (hMap:∀j,J j ''K j=filledJuliaSet d y)
    (hAE:∀j,∀ᵐ z:ℂ,z∈K j→DifferentiableAt ℂ (J j) z)
    (hH:IsQCAnalytic H βH)(hH0:H 0=0)(hHM:H ''K₀=filledJuliaSet d y)
    (hHAE:∀ᵐ z:ℂ,z∈K₀→DifferentiableAt ℂ H z)
    (hConj₀:∀z∈O,H (P₀ z)=criticalIter d y (H z))
    {ξ:ℝ}(hξ:0<ξ)
    (hConj:∀j z,greenPotential d y (J j z)<ξ→J j (P j z)=criticalIter d y (J j z))
    (hJLim:∀z:ℂ,Tendsto (fun q:ι × ℂ=>J q.1 q.2) (l×ˢ𝓝 z) (𝓝 (H z)))
    (hInvLim:∀z:ℂ,Tendsto (fun q:ι × ℂ=>(J q.1).symm q.2) (l×ˢ𝓝 z) (𝓝 (H.symm z)))
    (hUpper:∀Q:Set ℂ,IsOpen Q→K₀⊆Q→∀ᶠ j in l,K j⊆Q):
    ∃r>0,let Cap:={z:ℂ|greenPotential d y (H z)≤(d:ℝ)*r}
      Cap⊆O∧IsCompact Cap∧
      {z:ℂ|greenPotential d y (H z)<r}⊆Cap∧
      (∀z,H.symm z∈Cap→P₀ (H.symm z)=H.symm (criticalIter d y z))∧
      (∀ᶠ j in l,K j⊆{z:ℂ|greenPotential d y (H z)<r}∧
        ∀z,(J j).symm z∈Cap→P j ((J j).symm z)=(J j).symm (criticalIter d y z))∧
      (∃γH:BeltramiCoeff,IsQCAnalytic H.symm γH∧H.symm 0=0∧
        (∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H.symm z))∧
      ∃γ:ι→BeltramiCoeff,∀j,IsQCAnalytic (J j).symm (γ j)∧(J j).symm 0=0∧
        (∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (J j).symm z):=by
  obtain ⟨s,hs,hRoom⟩:=actual_green_small_closed_cap hd H hHM hO hKO
  have hdpos:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  let r:ℝ:=min s ξ/(2*(d:ℝ))
  have hr:0<r:=div_pos (lt_min hs hξ) (by positivity)
  have hdr:(d:ℝ)*r=min s ξ/2:=by dsimp[r];field_simp
  have hds:(d:ℝ)*r<s:=by rw[hdr];linarith[min_le_left s ξ]
  have hdξ:(d:ℝ)*r<ξ:=by rw[hdr];linarith[min_le_right s ξ]
  let Cap:= {z:ℂ|greenPotential d y (H z)≤(d:ℝ)*r}
  have hCap:Cap⊆O:=by
    intro z hz
    exact hRoom (hz.trans hds.le)
  have hCapK:IsCompact Cap:=actual_green_closed_cap_compact hd y H ((d:ℝ)*r)
  have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  have hSmallCap:{z:ℂ|greenPotential d y (H z)<r}⊆Cap:=by
    intro z hz
    change greenPotential d y (H z)<r at hz
    change greenPotential d y (H z)≤(d:ℝ)*r
    exact hz.le.trans (by nlinarith)
  have hOpenCap:IsOpen {z:ℂ|greenPotential d y (H z)<r}:=
    isOpen_lt ((continuous_greenPotential d hd).comp (continuous_const.prodMk H.continuous)) continuous_const
  have hKsmall:K₀⊆{z:ℂ|greenPotential d y (H z)<r}:=by
    intro z hz
    have hZ:H z∈filledJuliaSet d y:=hHM ▸ mem_image_of_mem _ hz
    change greenPotential d y (H z)<r
    rw[greenPotential_zero_of_mem_filled hd hZ]
    exact hr
  have hMove:∀ᶠ j in l,∀z∈Cap,greenPotential d y (J j z)<ξ:=by
    suffices hall : ∀ᶠ u : ι × ℂ in (l ×ˢ 𝓝ˢ Cap), greenPotential d y (J u.1 u.2)<ξ from
      hall.curry.mono fun j hj => fun w hw => hj.self_of_nhdsSet w hw
    rw [hCapK.prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    intro z hz
    have hGreen:=((continuous_greenPotential d hd).tendsto (y,H z)).comp
      (tendsto_const_nhds.prodMk_nhds (hJLim z))
    exact hGreen.eventually (Iio_mem_nhds (hz.trans_lt hdξ))
  have hBase:∀z,H.symm z∈Cap→P₀ (H.symm z)=H.symm (criticalIter d y z):=by
    intro z hz
    apply H.injective
    simp only [hConj₀ _ (hCap hz),H.apply_symm_apply]
  have hOther:∀ᶠ j in l,K j⊆{z:ℂ|greenPotential d y (H z)<r}∧
        ∀z,(J j).symm z∈Cap→P j ((J j).symm z)=(J j).symm (criticalIter d y z):=by
    filter_upwards[hUpper _ hOpenCap hKsmall,hMove] with j hj hG
    refine ⟨hj,fun z hz=>?_⟩
    apply (J j).injective
    simp only [hConj j _ (hG _ hz),(J j).apply_symm_apply]
  obtain ⟨γH,hHqc,hHhy⟩:=actual_inverse_hybrid_AE_full_core hH hHM hHAE
  have hHinv0:H.symm 0=0:=H.injective (by rw[H.apply_symm_apply,hH0])
  have hEach(j:ι):∃γ:BeltramiCoeff,IsQCAnalytic (J j).symm γ∧(J j).symm 0=0∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (J j).symm z):=by
    obtain ⟨γ,hqc,hhy⟩:=actual_inverse_hybrid_AE_full_core (hJ j) (hMap j) (hAE j)
    exact ⟨γ,hqc,(J j).injective (by rw[(J j).apply_symm_apply,hJ0 j]),hhy⟩
  choose γ hγ hγ0 hγhy using hEach
  exact ⟨r,hr,hCap,hCapK,hSmallCap,hBase,hOther,⟨γH,hHqc,hHinv0,hHhy⟩,γ,
    fun j=>⟨hγ j,hγ0 j,hγhy j⟩⟩
end GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
