/- Strong same-model exterior uniqueness: the global comparison is
EXACTLY the composition of the two actual model charts, not an
arbitrary annular conjugacy. On the whole high exterior it is
holomorphic; literal Green power assures every escaping orbit
crosses that height. Since the lower return cap extends strictly
above the high threshold, each preceding step pulls holomorphy
back by the genuine noncritical local inverse. Hybrid AE then
makes the comparison globally affine. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedCriticalContinuity
public import GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
public import GeneralMultibrot.ActualPrimitiveHybridExteriorAffine
public import GeneralMultibrot.ActualPrimitiveExteriorAffineProductIdentity
public import GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveMatedCriticalContinuity
open GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
open GeneralMultibrot.ActualPrimitiveHybridExteriorAffine
open GeneralMultibrot.ActualPrimitiveExteriorAffineProductIdentity
open GeneralMultibrot.ActualPrimitiveAffineNormalizedRotation
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.RigidityLocalQC (qc_comp)
namespace GeneralMultibrot.ActualPrimitiveSameModelExteriorPullbackAffine
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem actual_same_model_high_exterior_to_affine
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H₁ H₂:ℂ≃ₜℂ}{β₁ β₂:BeltramiCoeff}
    (hQ₁:IsQCAnalytic H₁ β₁)(hQ₂:IsQCAnalytic H₂ β₂)
    (hH₁0:H₁ 0=0)(hH₂0:H₂ 0=0)
    (hHy₁:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₁ z)
    (hHy₂:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₂ z)
    {s h:ℝ}(hsh:s<h)
    (hHol₁:DifferentiableOn ℂ (conjugateIter d y H₁) (H₁ '' {z|greenPotential d y z<h}))
    (hHol₂:DifferentiableOn ℂ (conjugateIter d y H₂) (H₂ '' {z|greenPotential d y z<h}))
    (hHigh:DifferentiableOn ℂ (H₁.symm.trans H₂)
      (H₁ '' {z|s<greenPotential d y z})):
    let J:=H₁.symm.trans H₂
    (DifferentiableOn ℂ J (H₁ ''filledJuliaSet d y)ᶜ)∧
      ∃«λ»:ℂ,«λ»≠0∧∀z,J z=«λ»*z:=by
  dsimp only
  let J:ℂ≃ₜℂ:=H₁.symm.trans H₂
  let F₁:=conjugateIter d y H₁
  let F₂:=conjugateIter d y H₂
  let f:=criticalIter d y
  have hG:Continuous (fun z=>greenPotential d y z):=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hOpen₁:IsOpen (H₁ '' {z:ℂ|greenPotential d y z<h}):=
    H₁.isOpenMap _ (isOpen_lt hG continuous_const)
  have hOpen₂:IsOpen (H₂ '' {z:ℂ|greenPotential d y z<h}):=
    H₂.isOpenMap _ (isOpen_lt hG continuous_const)
  have hOpenHi:IsOpen (H₁ '' {z:ℂ|s<greenPotential d y z}):=
    H₁.isOpenMap _ (isOpen_lt continuous_const hG)
  have hJf:F₂∘J=J∘F₁:=by
    ext z
    simp [F₁,F₂,J,conjugateIter]
  have hJH(z:ℂ):J (H₁ z)=H₂ z:=by simp[J]
  have hF₁(z:ℂ):F₁ (H₁ z)=H₁ (f z):=by simp[F₁,f,conjugateIter]
  have hPull:∀z∉filledJuliaSet d y,greenPotential d y z<h→
      DifferentiableAt ℂ J (H₁ (f z))→DifferentiableAt ℂ J (H₁ z):=by
    intro z hz hzh hNext
    have hx₁:H₁ z∈H₁ ''{w|greenPotential d y w<h}:=mem_image_of_mem H₁ hzh
    have hx₂:H₂ z∈H₂ ''{w|greenPotential d y w<h}:=mem_image_of_mem H₂ hzh
    have hD₁:DifferentiableAt ℂ F₁ (H₁ z):=hHol₁.differentiableAt (hOpen₁.mem_nhds hx₁)
    have hA₂:AnalyticAt ℂ F₂ (H₂ z):=hHol₂.analyticAt (hOpen₂.mem_nhds hx₂)
    have hn₂:deriv F₂ (H₂ z)≠0:=by
      intro hn
      have he:=actual_conjugate_unique_critical hd y H₂ hA₂ hn
      have hz0:=H₂.injective he
      exact hz (hz0.symm ▸ (mem_multibrotSet_iff_zero_mem_filled d y).1 hy)
    have hDF₂:HasDerivAt F₂ (deriv F₂ (H₂ z)) (J (H₁ z)):=by
      rw[hJH]
      exact hA₂.differentiableAt.hasDerivAt
    have hJnext:DifferentiableAt ℂ J (F₁ (H₁ z)):=by rwa[hF₁]
    have hDFcomp:HasDerivAt (J∘F₁) (deriv J (F₁ (H₁ z))*deriv F₁ (H₁ z)) (H₁ z):=
      hJnext.hasDerivAt.comp _ hD₁.hasDerivAt
    exact (HasDerivAt.of_comp_left J.continuous.continuousAt hDF₂ hDFcomp hn₂
      (EventuallyEq.of_eq hJf)).differentiableAt
  have hInd:∀n:ℕ,∀z∉filledJuliaSet d y,
      s<greenPotential d y (f^[n] z)→DifferentiableAt ℂ J (H₁ z):=by
    intro n
    induction n with
    | zero=>
      intro z hz hs
      exact hHigh.differentiableAt (hOpenHi.mem_nhds (mem_image_of_mem H₁ (by simpa using hs)))
    | succ n ih=>
      intro z hz hs
      by_cases hs':s<greenPotential d y z
      · exact hHigh.differentiableAt (hOpenHi.mem_nhds (mem_image_of_mem H₁ hs'))
      · apply hPull z hz ((not_lt.mp hs').trans_lt hsh)
        have hFz:f z∉filledJuliaSet d y:=by
          change z∉f⁻¹'filledJuliaSet d y
          rwa[preimage_filledJuliaSet hd y]
        apply ih _ hFz
        rwa[←iterate_succ_apply]
  have hOut:DifferentiableOn ℂ J (H₁ ''filledJuliaSet d y)ᶜ:=by
    intro x hx
    let z:=H₁.symm x
    have hz:z∉filledJuliaSet d y:=fun he=>hx ⟨z,he,H₁.apply_symm_apply x⟩
    have hPos:0<greenPotential d y z:=greenPotential_pos_of_not_mem_filled hd hz
    have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
    have hT:Tendsto (fun n:ℕ=>(d:ℝ)^n*greenPotential d y z) atTop atTop:=
      (tendsto_pow_atTop_atTop_of_one_lt hdR).atTop_mul_const hPos
    obtain ⟨n,hn⟩:=(hT.eventually_gt_atTop s).exists
    have hn':s<greenPotential d y (f^[n] z):=by
      change s<greenPotential d y ((criticalIter d y)^[n] z)
      rw[greenPotential_iterate d hd]
      exact hn
    have hD:=hInd n z hz hn'
    rw[show H₁ z=x from H₁.apply_symm_apply x] at hD
    exact hD.differentiableWithinAt
  have hH₁eq:hQ₁.1.1.homeomorph (⇑H₁)=H₁:=
    Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨γ,hI⟩:=hQ₁.inverse_isQCAnalytic
  rw[hH₁eq] at hI
  obtain ⟨δ,hJ⟩:=qc_comp hQ₂ hI
  have hJy:∀ᵐ z:ℂ,z∈H₁ ''filledJuliaSet d y→DifferentiableAt ℂ J z:=
    actual_globalized_hybrid_comparison_ae hQ₁ hQ₂ hHy₁ hHy₂
  have hK:IsCompact (H₁ ''filledJuliaSet d y):=(isCompact_filledJuliaSet hd y).image H₁.continuous
  obtain ⟨«λ»,hLambdaArg,hAff⟩:=actual_hybrid_external_glued_affine hK hJ hJ (fun _ _=>rfl) hJy hOut
  have hJ0:J 0=0:=by rw[←hH₁0,hJH,hH₂0,hH₁0]
  exact ⟨hOut,«λ»,hLambdaArg,fun z=>by rw[hAff,hJ0,add_zero]⟩

theorem actual_same_model_normalized_exterior_rotation
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H₁ H₂:ℂ≃ₜℂ}{β₁ β₂:BeltramiCoeff}
    (hQ₁:IsQCAnalytic H₁ β₁)(hQ₂:IsQCAnalytic H₂ β₂)
    (hH₁0:H₁ 0=0)(hH₂0:H₂ 0=0)
    (hHy₁:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₁ z)
    (hHy₂:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₂ z)
    {s h:ℝ}(hsh:s<h)
    (hHol₁:DifferentiableOn ℂ (conjugateIter d y H₁) (H₁ '' {z|greenPotential d y z<h}))
    (hHol₂:DifferentiableOn ℂ (conjugateIter d y H₂) (H₂ '' {z|greenPotential d y z<h}))
    (hHigh:DifferentiableOn ℂ (H₁.symm.trans H₂)
      (H₁ '' {z|s<greenPotential d y z}))
    (hN₁:Nrm d (conjugateIter d y H₁))(hN₂:Nrm d (conjugateIter d y H₂)):
    ∃«λ»:ℂ,«λ»^(d-1)=1∧∀z,(H₁.symm.trans H₂) z=«λ»*z:=by
  obtain ⟨_,«λ»,hLambdaArg,hAff⟩:=actual_same_model_high_exterior_to_affine hd hy hQ₁ hQ₂ hH₁0 hH₂0
    hHy₁ hHy₂ hsh hHol₁ hHol₂ hHigh
  let J:=H₁.symm.trans H₂
  have hEq:∀ᶠ z:ℂ in 𝓝 0,
    conjugateIter d y H₂ («λ»*z)=«λ»*conjugateIter d y H₁ z:=by
    apply Eventually.of_forall
    intro z
    rw[←hAff z,←hAff (conjugateIter d y H₁ z)]
    simp[J,conjugateIter]
  exact ⟨«λ»,actual_normalized_affine_rotation (by omega) hN₁ hN₂ hLambdaArg hEq,hAff⟩
end GeneralMultibrot.ActualPrimitiveSameModelExteriorPullbackAffine
