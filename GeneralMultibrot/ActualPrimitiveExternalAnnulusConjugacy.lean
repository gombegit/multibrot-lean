/- Exact local annulus conjugacy of the input physical deformation
and its fixed mated reference, via the actual conformal exterior
identification, literal transported coefficients, and local QC
quotients. The input need not have connected filled set; only the
reference exteriors and specified source/target collars occur.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedConformalSeedTransfer
public import GeneralMultibrot.ActualPrimitiveAnalyticPhysicalInterpolationQC
public import GeneralMultibrot.ActualFilledCollarStraightening
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped ComplexConjugate
open NoWanderingDomains hiding dz dzbar
open GeneralMultibrot
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualFilledCollarStraightening
namespace GeneralMultibrot.ActualPrimitiveExternalAnnulusConjugacy
set_option autoImplicit false
set_option maxHeartbeats 5000000

/-- The inverse of the SAME actual exterior identification from
normalized mating. Its holomorphicity and local QC extensions
come from actual base/reference coordinates, not from a new
external model. -/
theorem actual_fixed_mate_inverse {d:ℕ}(hd:2≤d){a y:ℂ}
    (ha:a∈multibrotSet d)(hy:y∈multibrotSet d)
    {H R:ℂ≃ₜℂ}{β γ:BeltramiCoeff}
    (hH:IsQCAnalytic H β)(hR:IsQCAnalytic R γ)
    (hI:DifferentiableOn ℂ (R∘cross d hd a y∘H) (H⁻¹'(filledJuliaSet d a)ᶜ)):
    let U:=H⁻¹'(filledJuliaSet d a)ᶜ
    let I:=R∘cross d hd a y∘H
    let J:=H.symm∘cross d hd y a∘R.symm
    let W:=R '' (filledJuliaSet d y)ᶜ
    IsOpen U ∧ IsOpen W ∧ MapsTo I U W ∧ MapsTo J W U ∧
      (∀z∈U,J (I z)=z) ∧ (∀w∈W,I (J w)=w) ∧
      InjOn I U ∧ DifferentiableOn ℂ J W ∧
      (∀w∈W,deriv I (J w)*deriv J w=1) ∧
      (∀w∈W,∃j:ℂ→ℂ,∃δ:BeltramiCoeff,IsQCAnalytic j δ∧j=ᶠ[𝓝 w]J):=by
  dsimp only
  let U:=H⁻¹'(filledJuliaSet d a)ᶜ
  let W:=R '' (filledJuliaSet d y)ᶜ
  let I:=R∘cross d hd a y∘H
  let J:=H.symm∘cross d hd y a∘R.symm
  have hU:IsOpen U:=(isClosed_filledJuliaSet hd a).isOpen_compl.preimage H.continuous
  have hW:IsOpen W:=R.isOpenMap _ (isClosed_filledJuliaSet hd y).isOpen_compl
  have hWI:∀w∈W,R.symm w∉filledJuliaSet d y:=by
    rintro _ ⟨w,hw,rfl⟩;simpa
  have hIm:MapsTo I U W:=fun z hz=>mem_image_of_mem R
    (cross_green_inverse hd ha hy (H z) hz).1
  have hJm:MapsTo J W U:=by
    intro w hw
    change H (H.symm (cross d hd y a (R.symm w)))∉filledJuliaSet d a
    rw[H.apply_symm_apply]
    exact (cross_green_inverse hd hy ha (R.symm w) (hWI w hw)).1
  have hJI:∀z∈U,J (I z)=z:=by
    intro z hz;dsimp[I,J]
    rw[R.symm_apply_apply,(cross_green_inverse hd ha hy (H z) hz).2.2,H.symm_apply_apply]
  have hIJ:∀w∈W,I (J w)=w:=by
    intro w hw;dsimp[I,J]
    rw[H.apply_symm_apply,(cross_green_inverse hd hy ha (R.symm w) (hWI w hw)).2.2,R.apply_symm_apply]
  have hIi:InjOn I U:=fun z hz w hw he=>by rw[←hJI z hz,←hJI w hw,he]
  have hIW:I '' U=W:=by
    refine subset_antisymm hIm.image_subset ?_
    intro w hw;exact ⟨J w,hJm hw,hIJ w hw⟩
  have hJd:DifferentiableOn ℂ J W:=by
    have hInvD:=DifferentiableOn.invFunOn hI hU hIi
    rw[hIW] at hInvD
    exact hInvD.congr (fun w hw=>by
      change J w=invFunOn I U w
      have hi:=hIi.leftInvOn_invFunOn (hJm hw)
      rw[hIJ w hw] at hi
      exact hi.symm)
  have hDer:∀w∈W,deriv I (J w)*deriv J w=1:=by
    intro w hw
    have he:(I∘J)=ᶠ[𝓝 w]id:=Filter.eventually_of_mem (hW.mem_nhds hw) hIJ
    have hD:=((hI.differentiableAt (hU.mem_nhds (hJm hw))).hasDerivAt.comp w
      (hJd.differentiableAt (hW.mem_nhds hw)).hasDerivAt).deriv
    rw[show deriv (I∘J) w=deriv id w from he.deriv_eq,deriv_id] at hD
    exact hD.symm
  have hHhome:hH.1.1.homeomorph (⇑H)=H:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨βI,hHI⟩:=hH.inverse_isQCAnalytic
  rw[hHhome] at hHI
  have hRhome:hR.1.1.homeomorph (⇑R)=R:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨γI,hRI⟩:=hR.inverse_isQCAnalytic
  rw[hRhome] at hRI
  have hX:∀z∉filledJuliaSet d y,∃j:ℂ→ℂ,∃δ:BeltramiCoeff,
      IsQCAnalytic j δ∧j=ᶠ[𝓝 z](H.symm∘cross d hd y a):=
    (actual_cross_local_QC hd hy ha hHI).1
  refine ⟨hU,hW,hIm,hJm,hJI,hIJ,hIi,hJd,hDer,?_⟩
  intro w hw
  obtain ⟨j,δ,hj,hje⟩:=hX (R.symm w) (hWI w hw)
  obtain ⟨η,hη⟩:=qc_comp hj hRI
  exact ⟨j∘R.symm,η,hη,hje.comp_tendsto (R.symm.continuous.continuousAt.tendsto (x:=w))⟩

/-- General physical QC quotient on a target annular collar: the
coefficient of Φ∘J is precisely the old ratio multiplied by the
actual inverse derivative rotation. Local QC comparison germs
suffice; no global holomorphic extension of J is required. -/
theorem actual_transferred_annulus_quotient
    {V:Set ℂ}(hV:IsOpen V){I J Φ:ℂ→ℂ}{D:ℂ≃ₜℂ}{βΦ βD:BeltramiCoeff}
    (hΦ:IsQCAnalytic Φ βΦ)(hΦd:ContDiff ℝ 1 Φ)(hD:IsQCAnalytic D βD)
    (hJ:DifferentiableOn ℂ J V)
    (hInvDer:∀w∈V,deriv I (J w)*deriv J w=1)
    (hJg:∀w∈V,∃j:ℂ→ℂ,∃δ:BeltramiCoeff,IsQCAnalytic j δ∧j=ᶠ[𝓝 w]J)
    (hSame:∀w∈V,βD.μ w=(deriv I (J w)/conj (deriv I (J w)))*
      (dzbar Φ (J w)/dz Φ (J w))):
    DifferentiableOn ℂ (Φ∘J∘D.symm) (D '' V):=by
  intro x hx
  obtain ⟨w,hw,rfl⟩:=hx
  obtain ⟨j,δ,hj,hje⟩:=hJg w hw
  obtain ⟨η,hG⟩:=qc_comp hΦ hj
  let G:=Φ∘j
  have hEq:G=ᶠ[𝓝 w](Φ∘J):=hje.mono (fun u hu=>congrArg Φ hu)
  obtain ⟨O,hEqO,hOo,hwO⟩:=_root_.mem_nhds_iff.mp hEq
  let W:=O∩V
  have hW:IsOpen W:=hOo.inter hV
  have hwW:w∈W:=⟨hwO,hw⟩
  have hCoeff:∀ᵐ z:ℂ,z∈W→η.μ z=βD.μ z:=by
    let e := hG.1.1.homeomorph G
    have heG : (⇑e : ℂ → ℂ) = G := funext fun _ => IsHomeomorph.homeomorph_apply _ _ _
    have hGe : IsQCAnalytic e η := heG.symm ▸ (show IsQCAnalytic G η from hG)
    have hGood := GeneralMultibrot.RigidityMRMT.qc_good_differential hGe
    rw [heG] at hGood
    filter_upwards[hGood] with z hz hzw
    have he:G=ᶠ[𝓝 z](Φ∘J):=Filter.eventually_of_mem (hOo.mem_nhds hzw.1) hEqO
    have hDz:dz G z=dz (Φ∘J) z:=by unfold dz;rw[he.fderiv_eq]
    have hDb:dzbar G z=dzbar (Φ∘J) z:=by unfold dzbar;rw[he.fderiv_eq]
    have hJz:=hJ.differentiableAt (hV.mem_nhds hzw.2)
    obtain ⟨h1,h2⟩:=wirtinger_comp (F:=Φ) (G:=J) (hΦd.differentiable (by norm_num) (J z)) (hJz.restrictScalars ℝ)
    simp only[dzbar_eq_zero_of_differentiableAt_complex hJz,dz_eq_deriv_of_differentiableAt_complex hJz,
      map_zero,mul_zero,zero_mul,add_zero,zero_add] at h1 h2
    change dz (Φ∘J) z = _ at h1
    change dzbar (Φ∘J) z = _ at h2
    have hNon:dz (Φ∘J) z≠0:=hDz ▸ hz.2.2.1
    have hq:dz Φ (J z)≠0:=fun hv=>hNon (by rw[h1,hv,zero_mul])
    have hI0:deriv I (J z)≠0:=fun hv=>by have hh:=hInvDer z hzw.2;rw[hv,zero_mul] at hh; exact zero_ne_one hh
    have hJ0:deriv J z≠0:=fun hv=>by have hh:=hInvDer z hzw.2;rw[hv,mul_zero] at hh; exact zero_ne_one hh
    have hInv:deriv J z=(deriv I (J z))⁻¹:=by
      rw[←one_div]
      apply (eq_div_iff hI0).2
      simpa only[one_div,mul_comm] using hInvDer z hzw.2
    have hη:η.μ z=dzbar (Φ∘J) z/dz (Φ∘J) z:=by
      have hzEq : dzbar G z = η.μ z * dz G z := hz.2.2.2.2
      have hzN : dz G z ≠ 0 := hz.2.2.1
      rw[←hDb,←hDz,hzEq,mul_div_cancel_right₀ _ hzN]
    rw[hη,h1,h2,hSame z hzw.2,hInv,map_inv₀]
    have hconj:conj (deriv I (J z))≠0:=fun he=>hI0 (by simpa using congrArg conj he)
    field_simp[hq,hI0,hconj] <;> ring
  have hHol:=actual_local_QC_quotient_holomorphic hG hD hW hCoeff
  have hAt:=hHol.differentiableAt ((D.isOpenMap _ hW).mem_nhds (mem_image_of_mem D hwW))
  have he':(G∘D.symm)=ᶠ[𝓝 (D w)] (Φ∘J∘D.symm):=
    hEq.comp_tendsto (by simpa using D.symm.continuous.continuousAt.tendsto (x:=D w))
  exact (hAt.congr_of_eventuallyEq he'.symm).differentiableWithinAt

/-- Literal equality of external dynamics on matching collars;
no requirement of connected input fill or global external map of
the varying input is present. -/
theorem actual_external_collar_dynamics
    {g q f I J Φ:ℂ→ℂ}{D:ℂ≃ₜℂ}{U W:Set ℂ}
    (hWU:W⊆U)(hGU:MapsTo g W U)
    (hJI:∀z∈U,J (I z)=z)
    (hIQ:∀z∈W,I (g z)=q (I z))
    (hMatch:∀z∈W,f (Φ z)=Φ (g z)):
    let L:=Φ∘J∘D.symm
    ∀x∈D '' (I '' W),f (L x)=L ((D∘q∘D.symm) x):=by
  dsimp only
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  simp only[Function.comp_apply,D.symm_apply_apply]
  rw[hJI z (hWU hz),hMatch z hz,←hIQ z hz,hJI (g z) (hGU hz)]

end GeneralMultibrot.ActualPrimitiveExternalAnnulusConjugacy
