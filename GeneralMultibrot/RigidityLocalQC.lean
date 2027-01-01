module

public import GeneralMultibrot.RigidityMRMT
public import GeneralMultibrot.SmoothLocalPatch

@[expose] public section

open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal NNReal ComplexConjugate ContDiff
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.RigidityWeyl
open GeneralMultibrot.SmoothLocalPatch

namespace GeneralMultibrot.RigidityLocalQC

/-- A continuous function is locally L², using only finite measure of compacts. -/
theorem continuous_memLpLoc {f : ℂ → ℂ} (hf : Continuous f) :
    NoWanderingDomains.MemLpLocOn f 2 Set.univ := by
  intro K _ hK
  letI : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hK.bddAbove_image hf.norm.continuousOn
  apply (memLp_top_of_bound hf.aestronglyMeasurable C ?_).mono_exponent (by simp)
  refine (ae_restrict_iff' hK.measurableSet).2 ?_
  exact Filter.Eventually.of_forall (fun z hz => hC ⟨z,hz,rfl⟩)

/-- Smooth orientation-preserving homeomorphisms with controlled
    Wirtinger distortion are analytically QC, with the actual weak gradient. -/
theorem isQCAnalytic_of_c1 {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hH : IsHomeomorph f)
    (hD : ∀ z, NoWanderingDomains.dz f z ≠ 0) {k : ℝ} (hk : k < 1) (hk0 : 0 ≤ k)
    (hB : ∀ z, ‖NoWanderingDomains.dzbar f z‖ ≤ k*‖NoWanderingDomains.dz f z‖) :
    ∃ b : NoWanderingDomains.BeltramiCoeff, NoWanderingDomains.IsQCAnalytic f b := by
  let μ : ℂ → ℂ := fun z => NoWanderingDomains.dzbar f z / NoWanderingDomains.dz f z
  have hDf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hdz : Continuous (NoWanderingDomains.dz f) := by
    unfold NoWanderingDomains.dz
    fun_prop
  have hdzb : Continuous (NoWanderingDomains.dzbar f) := by
    unfold NoWanderingDomains.dzbar
    fun_prop
  have hμ : Measurable μ := hdzb.measurable.div hdz.measurable
  have hμnorm : ∀ z, ‖μ z‖ ≤ k := by
    intro z
    change ‖NoWanderingDomains.dzbar f z / NoWanderingDomains.dz f z‖ ≤ k
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hD z))]
    exact hB z
  obtain ⟨b,hb⟩ := RigidityMRMT.exists_beltramiCoeff hμ hk (Filter.Eventually.of_forall hμnorm)
  refine ⟨b,⟨hH,?_⟩,?_,?_⟩
  · filter_upwards with z
    rw [NoWanderingDomains.det_fderiv_eq_wirtinger]
    have hh := hB z
    have hp : 0 < ‖NoWanderingDomains.dz f z‖ := norm_pos_iff.mpr (hD z)
    have hlt : ‖NoWanderingDomains.dzbar f z‖ < ‖NoWanderingDomains.dz f z‖ :=
      hh.trans_lt (by nlinarith)
    nlinarith [norm_nonneg (NoWanderingDomains.dzbar f z)]
  · refine ⟨continuous_memLpLoc hf.continuous, fun z => fderiv ℝ f z 1,
      fun z => fderiv ℝ f z I, ⟨?_,?_⟩, ?_,?_⟩
    · exact NoWanderingDomains.HasWeakDirDeriv.of_contDiffOn isOpen_univ hf.contDiffOn
    · exact NoWanderingDomains.HasWeakDirDeriv.of_contDiffOn isOpen_univ hf.contDiffOn
    · exact continuous_memLpLoc (hDf.clm_apply continuous_const)
    · exact continuous_memLpLoc (hDf.clm_apply continuous_const)
  · filter_upwards with z
    rw [hb]
    change _ = (NoWanderingDomains.dzbar f z/NoWanderingDomains.dz f z)*NoWanderingDomains.dz f z
    exact (div_mul_cancel₀ _ (hD z)).symm

/-- Every actual small smooth perturbation of the identity is QC. -/
theorem qc_smallPerturbation {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g)
    (hsmall : ∀ z, ‖fderiv ℝ g z‖ ≤ 1/4) :
    ∃ b : NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic (fun z : ℂ => z+g z) b := by
  let F : ℂ → ℂ := fun z => z+g z
  have hF : ContDiff ℝ 1 F := contDiff_id.add hg
  have hEq : ∀ z, NoWanderingDomains.dz F z = 1 + NoWanderingDomains.dz g z ∧
      NoWanderingDomains.dzbar F z = NoWanderingDomains.dzbar g z := by
    intro z
    have he := ((hasFDerivAt_id (𝕜 := ℝ) z).add ((hg.differentiable (by norm_num) z).hasFDerivAt)).fderiv
    change fderiv ℝ F z = _ at he
    unfold NoWanderingDomains.dz NoWanderingDomains.dzbar
    rw [he]
    simp only [_root_.add_apply,ContinuousLinearMap.id_apply]
    constructor
    · linear_combination -(1/2 : ℂ)*Complex.I_mul_I
    · linear_combination (1/2 : ℂ)*Complex.I_mul_I
  have hnorm : ∀ z, ‖NoWanderingDomains.dz g z‖ ≤ 1/4 ∧
      ‖NoWanderingDomains.dzbar g z‖ ≤ 1/4 := by
    intro z
    have h1 : ‖fderiv ℝ g z 1‖ ≤ 1/4 := by
      have hh := (fderiv ℝ g z).le_opNorm (1 : ℂ)
      simpa using hh.trans (mul_le_mul_of_nonneg_right (hsmall z) (norm_nonneg (1 : ℂ)))
    have hI : ‖fderiv ℝ g z I‖ ≤ 1/4 := by
      have hh := (fderiv ℝ g z).le_opNorm I
      simpa using hh.trans (mul_le_mul_of_nonneg_right (hsmall z) (norm_nonneg I))
    unfold NoWanderingDomains.dz NoWanderingDomains.dzbar
    constructor
    · rw [norm_mul,show ‖(1/2 : ℂ)‖ = 1/2 by norm_num [norm_div]]
      have hh := norm_sub_le (fderiv ℝ g z 1) (I*fderiv ℝ g z I)
      rw [norm_mul,Complex.norm_I,one_mul] at hh
      linarith
    · rw [norm_mul,show ‖(1/2 : ℂ)‖ = 1/2 by norm_num [norm_div]]
      have hh := norm_add_le (fderiv ℝ g z 1) (I*fderiv ℝ g z I)
      rw [norm_mul,Complex.norm_I,one_mul] at hh
      linarith
  have hlower : ∀ z, 3/4 ≤ ‖NoWanderingDomains.dz F z‖ := by
    intro z
    rw [(hEq z).1]
    have h := norm_sub_le (1+NoWanderingDomains.dz g z) (NoWanderingDomains.dz g z)
    rw [add_sub_cancel_right,norm_one] at h
    linarith [(hnorm z).1]
  refine isQCAnalytic_of_c1 hF (smallPerturbation_isHomeomorph hg hsmall) ?_ (k := 1/3) (by norm_num) (by norm_num) ?_
  · intro z hz
    have h := hlower z
    rw [hz,norm_zero] at h
    norm_num at h
  · intro z
    rw [(hEq z).2]
    linarith [(hnorm z).2,hlower z]

/-- Nonconstant complex affine maps are analytically QC. -/
theorem qc_affine {a : ℂ} (ha : a ≠ 0) (c : ℂ) :
    ∃ b : NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic (fun z : ℂ => a*z+c) b := by
  let F : ℂ → ℂ := fun z => a*z+c
  have hF : ContDiff ℂ 1 F := by dsimp [F]; fun_prop
  have hF' : ∀ z, HasDerivAt F a z := by
    intro z
    simpa [F] using ((hasDerivAt_id z).const_mul a).add_const c
  refine isQCAnalytic_of_c1 (hF.restrict_scalars ℝ)
    (NoWanderingDomains.affineMap_isHomeomorph ha c) ?_ (k := 0) (by norm_num) le_rfl ?_
  · intro z
    change GeneralMultibrot.RigidityBeltrami.dz F z ≠ 0
    rw [GeneralMultibrot.RigidityBeltrami.dz_eq_deriv_of_differentiableAt_complex (hF' z).differentiableAt,
      (hF' z).deriv]
    exact ha
  · intro z
    change ‖GeneralMultibrot.RigidityBeltrami.dzbar F z‖ ≤ _
    rw [GeneralMultibrot.RigidityBeltrami.dzbar_eq_zero_of_differentiableAt_complex (hF' z).differentiableAt]
    simp

/-- Closure under actual global analytic-QC composition, through the
    proven analytic/geometric equivalence. -/
theorem qc_comp {f g : ℂ → ℂ} {b1 b2 : NoWanderingDomains.BeltramiCoeff}
    (hf : NoWanderingDomains.IsQCAnalytic f b1) (hg : NoWanderingDomains.IsQCAnalytic g b2) :
    ∃ b : NoWanderingDomains.BeltramiCoeff, NoWanderingDomains.IsQCAnalytic (f ∘ g) b := by
  have hgeom : ∀ (b : NoWanderingDomains.BeltramiCoeff) {F : ℂ → ℂ},
      NoWanderingDomains.IsQCAnalytic F b → NoWanderingDomains.IsQCGeometric F b.K := by
    intro b F hF
    apply NoWanderingDomains.isQCGeometric_of_isQCAnalytic b.one_le_K ?_ hF
    have hden : 0 < 1-b.normInf := by linarith [b.normInf_lt_one]
    have hsum : 0 < b.K+1 := by linarith [b.one_le_K]
    have hK := (div_mul_cancel₀ (1+b.normInf) hden.ne' :
      (1+b.normInf)/(1-b.normInf)*(1-b.normInf) = 1+b.normInf)
    change b.K*(1-b.normInf) = 1+b.normInf at hK
    rw [le_div_iff₀ hsum]
    nlinarith
  have hcomp := (hgeom b1 hf).comp (hgeom b2 hg)
  obtain ⟨b,_,hb⟩ := NoWanderingDomains.isQCAnalytic_of_isQCGeometric hcomp.1 hcomp
  exact ⟨b,hb⟩

/-- The smooth local patch gives an actual global analytic QC map agreeing
    with the original map in a neighborhood of every noncritical point. -/
theorem qc_extend_holomorphic_germ {f : ℂ → ℂ} {p : ℂ} (hf : ContDiff ℂ 1 f)
    (ha : deriv f p ≠ 0) :
    ∃ (F : ℂ → ℂ) (b : NoWanderingDomains.BeltramiCoeff), NoWanderingDomains.IsQCAnalytic F b ∧
      F =ᶠ[nhds p] f := by
  obtain ⟨r,h,hr,hh,hD,hEq⟩ := exists_holomorphic_germ_patch hf ha
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨bH,hH⟩ := qc_smallPerturbation hh hD
  obtain ⟨bA,hA⟩ := qc_affine (inv_ne_zero hrC) (-(r : ℂ)⁻¹*p)
  obtain ⟨bB,hB⟩ := qc_affine (mul_ne_zero ha hrC) (f p)
  obtain ⟨bHA,hHA⟩ := qc_comp hH hA
  obtain ⟨bF,hF⟩ := qc_comp hB hHA
  refine ⟨_,bF,hF,?_⟩
  filter_upwards [Metric.ball_mem_nhds p hr] with z hz
  have hz' : ‖z-p‖ ≤ r := by rw [Metric.mem_ball,dist_eq_norm] at hz; exact hz.le
  have he := hEq z hz'
  dsimp only [Function.comp_apply]
  have hAeq : (r : ℂ)⁻¹*z + -(r : ℂ)⁻¹*p = (z-p)/(r : ℂ) := by ring
  rw [hAeq]
  linear_combination he

/-- Compact continuous test times a locally integrable complex function
    is globally integrable. -/
theorem integrable_test_mul {φ f : ℂ → ℂ} (hφ : Continuous φ)
    (hcs : HasCompactSupport φ) (hf : LocallyIntegrable f) :
    Integrable (fun z => φ z*f z) volume := by
  have hK : IsCompact (tsupport φ) := hcs
  have hI : IntegrableOn f (tsupport φ) volume := hf.integrableOn_isCompact hK
  have hI' : IntegrableOn (fun z => φ z • f z) (tsupport φ) volume :=
    hI.continuousOn_smul hφ.continuousOn hK
  have hsub : Function.support (fun z => φ z • f z) ⊆ tsupport φ := by
    intro z hz
    apply subset_tsupport φ
    intro hn
    exact hz (by simp [hn])
  exact (integrableOn_iff_integrable_of_support_subset hsub).mp hI'

/-- The actual weak derivative of a QC map is its actual real Fréchet
    derivative in every real direction, with the full complex-test IBP. -/
theorem qc_weakActualGradient {f : ℂ → ℂ} {b : NoWanderingDomains.BeltramiCoeff}
    (hf : NoWanderingDomains.IsQCAnalytic f b) :
    WeakActualGradientOn f Set.univ := by
  have hfloc : LocallyIntegrable f := hf.1.1.continuous.locallyIntegrable
  obtain ⟨_,gx,gy,⟨hxw,hyw⟩,hxm,hym⟩ := hf.2.1
  have hxloc := NoWanderingDomains.locallyIntegrable_of_memLpLocOn_two hxm
  have hyloc := NoWanderingDomains.locallyIntegrable_of_memLpLocOn_two hym
  have hxe := NoWanderingDomains.fderiv_ae_eq_weakDirDeriv hxw
    (locallyIntegrableOn_univ.mpr hxloc) hf.ae_differentiableAt (Or.inl rfl) hfloc
  have hye := NoWanderingDomains.fderiv_ae_eq_weakDirDeriv hyw
    (locallyIntegrableOn_univ.mpr hyloc) hf.ae_differentiableAt (Or.inr rfl) hfloc
  intro φ hφ hcs _ v
  let g : ℂ → ℂ := fun z => v.re • gx z + v.im • gy z
  have hgloc : LocallyIntegrable g := (hxloc.smul v.re).add (hyloc.smul v.im)
  have hv : v.re • (1 : ℂ) + v.im • I = v := by apply Complex.ext <;> simp
  have hgw : NoWanderingDomains.HasWeakDirDeriv v g f Set.univ := by
    have hx := hxw.dir_smul v.re
    have hy := hyw.dir_smul v.im
    have he := hx.dir_add hy (locallyIntegrableOn_univ.mpr hfloc)
      (locallyIntegrableOn_univ.mpr (hxloc.smul v.re))
      (locallyIntegrableOn_univ.mpr (hyloc.smul v.im))
    simpa only [hv] using he
  have hge : (fun z => fderiv ℝ f z v) =ᵐ[volume] g := by
    filter_upwards [hxe,hye] with z hx hy
    conv_lhs => rw [← hv]
    simp only [map_add,map_smul,hx,hy,g]
  have hDF : LocallyIntegrable (fun z => fderiv ℝ f z v) := hgloc.congr hge.symm
  have hIF : Integrable (fun z => fderiv ℝ φ z v * f z) volume :=
    integrable_test_mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hcs.fderiv_apply ℝ v) hfloc
  have hID : Integrable (fun z => φ z * fderiv ℝ f z v) volume :=
    integrable_test_mul hφ.continuous hcs hDF
  refine ⟨hIF,hID,?_⟩
  let ρ : ℂ → ℝ := fun z => (φ z).re
  let σ : ℂ → ℝ := fun z => (φ z).im
  have hρ : ContDiff ℝ ∞ ρ := Complex.reCLM.contDiff.comp hφ
  have hσ : ContDiff ℝ ∞ σ := Complex.imCLM.contDiff.comp hφ
  have hρcs : HasCompactSupport ρ := hcs.comp_left Complex.zero_re
  have hσcs : HasCompactSupport σ := hcs.comp_left Complex.zero_im
  have heρ := hgw ρ hρ hρcs (subset_univ _)
  have heσ := hgw σ hσ hσcs (subset_univ _)
  have hgρ : (∫ z, ρ z • g z) = ∫ z, ρ z • fderiv ℝ f z v := by
    apply integral_congr_ae
    filter_upwards [hge] with z hz
    rw [hz]
  have hgσ : (∫ z, σ z • g z) = ∫ z, σ z • fderiv ℝ f z v := by
    apply integral_congr_ae
    filter_upwards [hge] with z hz
    rw [hz]
  rw [hgρ] at heρ
  rw [hgσ] at heσ
  have hρd : ∀ z, fderiv ℝ ρ z v = (fderiv ℝ φ z v).re := by
    intro z
    exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v)
      ((Complex.reCLM.hasFDerivAt.comp z ((hφ.differentiable (by simp) z).hasFDerivAt)).fderiv)
  have hσd : ∀ z, fderiv ℝ σ z v = (fderiv ℝ φ z v).im := by
    intro z
    exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v)
      ((Complex.imCLM.hasFDerivAt.comp z ((hφ.differentiable (by simp) z).hasFDerivAt)).fderiv)
  have h1 : Integrable (fun z => fderiv ℝ ρ z v • f z) volume := by
    change Integrable (fun z => (↑(fderiv ℝ ρ z v) : ℂ)*f z) volume
    exact integrable_test_mul
      (Complex.continuous_ofReal.comp ((hρ.continuous_fderiv (by simp)).clm_apply continuous_const))
      ((hρcs.fderiv_apply ℝ v).comp_left Complex.ofReal_zero) hfloc
  have h2 : Integrable (fun z => fderiv ℝ σ z v • f z) volume := by
    change Integrable (fun z => (↑(fderiv ℝ σ z v) : ℂ)*f z) volume
    exact integrable_test_mul
      (Complex.continuous_ofReal.comp ((hσ.continuous_fderiv (by simp)).clm_apply continuous_const))
      ((hσcs.fderiv_apply ℝ v).comp_left Complex.ofReal_zero) hfloc
  have h3 : Integrable (fun z => ρ z • fderiv ℝ f z v) volume := by
    change Integrable (fun z => (↑(ρ z):ℂ)*fderiv ℝ f z v) volume
    exact integrable_test_mul (Complex.continuous_ofReal.comp hρ.continuous)
      (hρcs.comp_left Complex.ofReal_zero) hDF
  have h4 : Integrable (fun z => σ z • fderiv ℝ f z v) volume := by
    change Integrable (fun z => (↑(σ z):ℂ)*fderiv ℝ f z v) volume
    exact integrable_test_mul (Complex.continuous_ofReal.comp hσ.continuous)
      (hσcs.comp_left Complex.ofReal_zero) hDF
  have heL : (∫ z, fderiv ℝ φ z v * f z) =
      (∫ z, fderiv ℝ ρ z v • f z) + I*(∫ z, fderiv ℝ σ z v • f z) := by
    rw [← integral_const_mul,← integral_add h1 (h2.const_mul I)]
    apply integral_congr_ae
    filter_upwards with z
    rw [hρd,hσd,Complex.real_smul,Complex.real_smul]
    linear_combination (f z) * (Complex.re_add_im (fderiv ℝ φ z v)).symm
  have heR : (∫ z, φ z*fderiv ℝ f z v) =
      (∫ z, ρ z • fderiv ℝ f z v) + I*(∫ z, σ z • fderiv ℝ f z v) := by
    rw [← integral_const_mul,← integral_add h3 (h4.const_mul I)]
    apply integral_congr_ae
    filter_upwards with z
    rw [Complex.real_smul,Complex.real_smul]
    dsimp [ρ,σ]
    linear_combination (fderiv ℝ f z v) * (Complex.re_add_im (φ z)).symm
  rw [heL,heR,heρ,heσ]
  ring

/-- Actual invariant-coefficient conjugacy is holomorphic off the actual
    critical point: local QC patching supplies the weak gradient without
    assuming regularity of the quotient. -/
theorem qc_invariant_conjugate_holomorphic {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    {E : ℂ ≃ₜ ℂ} {b : NoWanderingDomains.BeltramiCoeff}
    (hE : NoWanderingDomains.IsQCAnalytic E b)
    (hinv : ∀ᵐ z ∂volume, b.μ (criticalIter d c z) * conj ((d : ℂ)*z^(d-1)) =
      b.μ z * ((d : ℂ)*z^(d-1))) :
    DifferentiableOn ℂ (conjugateIter d c E) {E 0}ᶜ := by
  have hae := GeneralMultibrot.RigidityBeltrami.ae_complex_differentiable_invariant_conjugate
    (by omega : 0 < d) (RigidityMRMT.qc_image_null hE) (RigidityMRMT.qc_good_differential hE) hinv
  have hhomeo : hE.1.1.homeomorph (⇑E) = E := by
    ext z
    exact IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨bI,hI⟩ := hE.inverse_isQCAnalytic
  rw [hhomeo] at hI
  intro w hw
  have hw' : w ≠ E 0 := hw
  let p := E.symm w
  have hp : p ≠ 0 := by
    intro hz
    exact hw' (by rw [← hz]; exact (E.apply_symm_apply w).symm)
  have hdp : deriv (criticalIter d c) p ≠ 0 := by
    rw [(hasDerivAt_criticalIter d c p).deriv]
    exact mul_ne_zero (by exact_mod_cast (by omega : d ≠ 0)) (pow_ne_zero _ hp)
  have hfc : ContDiff ℂ 1 (criticalIter d c) := by unfold criticalIter; fun_prop
  obtain ⟨F,bF,hF,hlocal⟩ := qc_extend_holomorphic_germ hfc hdp
  obtain ⟨bFI,hFI⟩ := qc_comp hF hI
  obtain ⟨bH,hH⟩ := qc_comp hE hFI
  let H : ℂ → ℂ := E ∘ F ∘ E.symm
  have hHqc : NoWanderingDomains.IsQCAnalytic H bH := hH
  have ht : Tendsto E.symm (nhds w) (nhds p) := E.symm.continuous.continuousAt
  have hEq : H =ᶠ[nhds w] conjugateIter d c E := by
    filter_upwards [hlocal.comp_tendsto ht] with z hz
    exact congrArg E hz
  obtain ⟨O,hO,hOp,hwO⟩ := mem_nhds_iff.mp hEq
  have hAEH : ∀ᵐ z ∂volume, z ∈ O → DifferentiableAt ℂ H z := by
    filter_upwards [hae] with z hz hzo
    have he : H =ᶠ[nhds z] conjugateIter d c E := Filter.eventually_of_mem (hOp.mem_nhds hzo) hO
    exact hz.congr_of_eventuallyEq he
  have hWeak : WeakActualGradientOn H O := by
    intro φ hφ hcs hsub v
    exact qc_weakActualGradient hHqc φ hφ hcs (subset_univ _) v
  have hhol := holomorphicOn_of_weakGradient_ae_complex hOp hHqc.1.1.continuous.continuousOn hWeak hAEH
  exact ((hhol.differentiableAt (hOp.mem_nhds hwO)).congr_of_eventuallyEq hEq.symm).differentiableWithinAt

/-- Two genuine global QC maps with the same coefficient and principal
    normalization are equal (the transition entire map is affine). -/
theorem qc_principal_unique {E H : ℂ ≃ₜ ℂ} {b : NoWanderingDomains.BeltramiCoeff}
    (hE : NoWanderingDomains.IsQCAnalytic E b) (hH : NoWanderingDomains.IsQCAnalytic H b)
    (hEn : Tendsto (fun z : ℂ => E z-z) (Bornology.cobounded ℂ) (nhds 0))
    (hHn : Tendsto (fun z : ℂ => H z-z) (Bornology.cobounded ℂ) (nhds 0)) :
    E = H := by
  have hhomeo : hE.1.1.homeomorph (⇑E) = E := by
    ext z
    exact IsHomeomorph.homeomorph_apply _ _ _
  have hhol := NoWanderingDomains.differentiable_comp_inverse_of_isQCAnalytic hE hH
  rw [hhomeo] at hhol
  obtain ⟨a,c,ha,hEq⟩ :=
    NoWanderingDomains.eq_affine_of_differentiable_of_injective hhol
      (H.injective.comp E.symm.injective)
  have hEq' : ∀ z : ℂ, H z = a*E z+c := by
    intro z
    have he := congrFun hEq (E z)
    simpa only [Function.comp_apply,E.symm_apply_apply] using he
  have hlim : Tendsto (fun z : ℂ => (a-1)*z+c) (Bornology.cobounded ℂ) (nhds 0) := by
    have hl : Tendsto (fun z : ℂ => (H z-z)-a*(E z-z)) (Bornology.cobounded ℂ) (nhds 0) := by
      simpa using hHn.sub (hEn.const_mul a)
    apply hl.congr'
    filter_upwards with z
    rw [hEq']
    ring
  have ha1 : a = 1 := by
    by_contra hne
    have hden : a-1 ≠ 0 := sub_ne_zero.mpr hne
    have hfar := tendsto_mul_left_cobounded hden
    have h0 : Tendsto (fun z : ℂ => (a-1)*z) (Bornology.cobounded ℂ) (nhds (-c)) := by
      have hcconst : Tendsto (fun _ : ℂ => c) (Bornology.cobounded ℂ) (nhds c) := tendsto_const_nhds
      have hh := hlim.sub hcconst
      simpa only [add_sub_cancel_right,zero_sub] using hh
    have hnorm := (tendsto_norm_atTop_iff_cobounded.mpr hfar)
    have hnorm' := h0.norm
    exact not_tendsto_atTop_of_tendsto_nhds hnorm' hnorm
  have hc : c = 0 := by
    rw [ha1] at hlim
    have hl : Tendsto (fun _ : ℂ => c) (Bornology.cobounded ℂ) (nhds 0) := by simpa using hlim
    exact tendsto_nhds_unique tendsto_const_nhds hl
  ext z
  rw [hEq',ha1,hc,one_mul,add_zero]

/-- General-degree analytic rigidity for actual normalized invariant QC
    conjugacies at the boundary, with no MRMT, local-QC, Weyl or parameter
    deformation theorem left as a hypothesis. The only geometric input is
    the genuine globally normalized quasiconformal conjugacy. -/
theorem qc_invariant_conjugacy_boundary_rigidity (d : ℕ) (hd : 2 ≤ d) {c c' : ℂ}
    (hc : c ∈ frontier (multibrotSet d)) {H : ℂ ≃ₜ ℂ}
    {b : NoWanderingDomains.BeltramiCoeff} {R : ℝ}
    (hH : NoWanderingDomains.IsQCAnalytic H b)
    (hsupp : ∀ z : ℂ, R < ‖z‖ → b.μ z = 0)
    (hHn : Tendsto (fun z : ℂ => H z-z) (Bornology.cobounded ℂ) (nhds 0))
    (hinv : ∀ᵐ z ∂volume, b.μ (criticalIter d c z) * conj ((d : ℂ)*z^(d-1)) =
      b.μ z * ((d : ℂ)*z^(d-1)))
    (hconj : ∀ z : ℂ, H (criticalIter d c z) = criticalIter d c' (H z)) :
    c = c' := by
  obtain ⟨r,E,hr,hinit,hinf,hparam,hprincipal,_,_⟩ :=
    RigidityMRMT.exists_principal_QC_family b hsupp
  have ht1 : (1 : ℂ) ∈ Metric.ball 0 r := by simpa using hr
  have hH1 : E 1 = H := by
    obtain ⟨h1,hsol⟩ := hprincipal 1 ht1
    have hEq : b.scale 1 h1 = b := by
      cases b
      simp [NoWanderingDomains.BeltramiCoeff.scale]
    have hE1 : NoWanderingDomains.IsQCAnalytic (E 1) b := hEq ▸ hsol.isQCAnalytic
    exact qc_principal_unique hE1 hH (hinf 1 ht1) hHn
  refine principal_deformation_endpoint_rigidity d hd hc hr E hinit hinf ?_ hparam ?_
  · intro t ht w hw
    obtain ⟨ht',hsol⟩ := hprincipal t ht
    have hIn : ∀ᵐ z ∂volume, (b.scale t ht').μ (criticalIter d c z) * conj ((d : ℂ)*z^(d-1)) =
      (b.scale t ht').μ z * ((d : ℂ)*z^(d-1)) := by
      filter_upwards [hinv] with z hz
      change (t*b.μ (criticalIter d c z))*conj ((d : ℂ)*z^(d-1)) = (t*b.μ z)*((d : ℂ)*z^(d-1))
      linear_combination t*hz
    exact (qc_invariant_conjugate_holomorphic hd hsol.isQCAnalytic hIn).differentiableAt
      (isClosed_singleton.isOpen_compl.mem_nhds hw)
  · simpa only [hH1] using hconj

end GeneralMultibrot.RigidityLocalQC
