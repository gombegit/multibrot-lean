/-
A smooth variant of the disk obstruction in Kurik MLC/PcA.lean (Apache-2.0),
using the already verified actual global analytic QC calculus.
-/
module

public import GeneralMultibrot.RigidityCoefficientSpread
public import GeneralMultibrot.RigidityExteriorNormalization
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section

open Set Filter Topology Metric Function Complex MeasureTheory
open scoped ComplexConjugate NNReal ENNReal
open GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.RigidityWeyl

namespace GeneralMultibrot.RigidityWanderingDisk

/-- Local quotient of two actual global QC maps with equal coefficients on
    an open set. Global QC composition supplies the actual weak gradient;
    no metric/local quotient theorem is assumed. -/
theorem qc_local_quotient {F : ℂ → ℂ} {E : ℂ ≃ₜ ℂ}
    {bF bE : NoWanderingDomains.BeltramiCoeff}
    (hF : NoWanderingDomains.IsQCAnalytic F bF)
    (hE : NoWanderingDomains.IsQCAnalytic E bE)
    {W : Set ℂ} (hW : IsOpen W)
    (hcoeff : ∀ᵐ z ∂volume, z ∈ W → bF.μ z = bE.μ z) :
    DifferentiableOn ℂ (F ∘ E.symm) (E '' W) := by
  have hhomeo : hE.1.1.homeomorph (⇑E) = E := by
    ext z
    exact IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨bI,hI⟩ := hE.inverse_isQCAnalytic
  rw [hhomeo] at hI
  obtain ⟨bQ,hQ⟩ := qc_comp hF hI
  have hAE : ∀ᵐ z ∂volume, z ∈ W → DifferentiableAt ℂ (F ∘ E.symm) (E z) := by
    filter_upwards [RigidityMRMT.qc_good_differential hE,hF.ae_differentiableAt,hF.2.2,hcoeff] with z h1 h2 h3 h4 hz
    have h5 := h1.2.2.2.2
    exact holomorphic_quotient_at h2 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1
      (by rw [← h4 hz]; exact h3) h5
  have hOn : ∀ᵐ w ∂volume, w ∈ E '' W → DifferentiableAt ℂ (F ∘ E.symm) w := by
    filter_upwards [ae_inverse_of_null_image E (RigidityMRMT.qc_image_null hE) hAE] with w hw hwW
    obtain ⟨z,hz,rfl⟩ := hwW
    simpa only [E.symm_apply_apply] using hw (by simpa using hz)
  have hweak : WeakActualGradientOn (F ∘ E.symm) (E '' W) := by
    intro φ hφ hcs hsub v
    exact qc_weakActualGradient hQ φ hφ hcs (subset_univ _) v
  exact holomorphicOn_of_weakGradient_ae_complex (E.isOpenMap _ hW) hQ.1.1.continuous.continuousOn hweak hOn

/-- A smooth reciprocal regularization: zero on the half disk, the exact
    reciprocal outside the unit disk, with a globally bounded derivative. -/
theorem exists_smooth_reciprocal_patch :
    ∃ (g : ℂ → ℂ) (C : ℝ), ContDiff ℝ 1 g ∧ 0 ≤ C ∧
      (∀ z, ‖z‖ ≤ 1/2 → g z = 0) ∧
      (∀ z, 1 ≤ ‖z‖ → g z = z⁻¹) ∧
      (∀ z, ‖fderiv ℝ g z‖ ≤ C) := by
  let χ : ContDiffBump (0 : ℂ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let g : ℂ → ℂ := fun z => ((1-χ z : ℝ):ℂ)*z⁻¹
  have hχ : ContDiff ℝ 1 χ := χ.contDiff
  have hin : ∀ z, ‖z‖ ≤ 1/2 → g z = 0 := by
    intro z hz
    have he : χ z = 1 := χ.one_of_mem_closedBall (by simpa [χ] using hz)
    simp [g,he]
  have hout : ∀ z, 1 ≤ ‖z‖ → g z = z⁻¹ := by
    intro z hz
    have he : χ z = 0 := χ.zero_of_le_dist (by simpa [χ,dist_zero_right] using hz)
    simp [g,he]
  have hg : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : 0 < (1/2:ℝ))] with w hw
      exact hin w (by rw [mem_ball_zero_iff] at hw; exact hw.le)
    · have hχ' := Complex.ofRealCLM.contDiff.comp ((contDiff_const (c := (1:ℝ))).sub hχ)
      exact hχ'.contDiffAt.mul (contDiffAt_id.inv hz)
  have hD := hg.continuous_fderiv (by norm_num)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) 2).bddAbove_image hD.norm.continuousOn
  let C := max B 1
  refine ⟨g,C,hg,by dsimp [C]; positivity,hin,hout,?_⟩
  intro z
  by_cases hz : ‖z‖ ≤ 2
  · exact (hB ⟨z,(by simpa using hz),rfl⟩).trans (le_max_left _ _)
  · have hgt : 1 < ‖z‖ := by linarith
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have he : g =ᶠ[nhds z] (fun z : ℂ => z⁻¹) := by
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hgt] with w hw
      exact hout w hw.le
    have hdf := (hasDerivAt_inv hz0).hasFDerivAt.restrictScalars ℝ
    have hDe := hdf.congr_of_eventuallyEq he
    rw [hDe.fderiv,ContinuousLinearMap.norm_restrictScalars,
      ← (hasDerivAt_inv hz0).hasFDerivAt.fderiv,← norm_deriv_eq_norm_fderiv]
    rw [(hasDerivAt_inv hz0).deriv,norm_neg,norm_inv,norm_pow]
    exact (inv_le_one_of_one_le₀ (by nlinarith : 1 ≤ ‖z‖^2)).trans (le_max_right _ _)

/-- A genuine smooth QC test map with an exterior Joukowski formula and
    identity on the half disk. Scaling and translation place it in any
    chosen compact disk. -/
theorem exists_disk_test_qc (a : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (A : ℂ → ℂ) (b : NoWanderingDomains.BeltramiCoeff) (ε : ℝ),
      NoWanderingDomains.IsQCAnalytic A b ∧ 0 < ε ∧ ε ≤ 1/100 ∧
      (∀ z, ‖z-a‖ ≤ ρ/2 → A z = z) ∧
      (∀ z, ρ ≤ ‖z-a‖ → A z = z + (ε:ℂ)*(ρ:ℂ)^2/(z-a)) := by
  obtain ⟨g,C,hg,hC,hin,hout,hD⟩ := exists_smooth_reciprocal_patch
  let ε : ℝ := 1/(100*(C+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε' : ε ≤ 1/100 := by
    dsimp [ε]
    apply (div_le_iff₀ (by positivity : 0 < 100*(C+1))).2
    linarith
  let h : ℂ → ℂ := fun z => ε • g z
  have hh : ContDiff ℝ 1 h := hg.const_smul ε
  have hsmall : ∀ z, ‖fderiv ℝ h z‖ ≤ 1/4 := by
    intro z
    change ‖fderiv ℝ (fun z => ε • g z) z‖ ≤ _
    rw [fderiv_fun_const_smul (hg.differentiable (by norm_num) z),norm_smul,Real.norm_eq_abs,abs_of_pos hε]
    apply (mul_le_mul_of_nonneg_left (hD z) hε.le).trans
    dsimp [ε]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 100*(C+1))]
    linarith
  obtain ⟨b0,hb0⟩ := qc_smallPerturbation hh hsmall
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  obtain ⟨b1,hb1⟩ := qc_affine (inv_ne_zero hρC) (-(ρ:ℂ)⁻¹*a)
  obtain ⟨b2,hb2⟩ := qc_affine hρC a
  obtain ⟨b01,hb01⟩ := qc_comp hb0 hb1
  obtain ⟨bA,hbA⟩ := qc_comp hb2 hb01
  let A : ℂ → ℂ := fun z => (ρ:ℂ) * (((ρ:ℂ)⁻¹*z+-(ρ:ℂ)⁻¹*a)+h ((ρ:ℂ)⁻¹*z+-(ρ:ℂ)⁻¹*a))+a
  have hA : NoWanderingDomains.IsQCAnalytic A bA := hbA
  have hform : ∀ z, A z = z+ (ρ:ℂ)*h ((z-a)/(ρ:ℂ)) := by
    intro z
    dsimp [A]
    have he : (ρ:ℂ)⁻¹*z+-(ρ:ℂ)⁻¹*a = (z-a)/(ρ:ℂ) := by ring
    rw [he]
    field_simp
    <;> ring
  refine ⟨A,bA,ε,hA,hε,hε',?_,?_⟩
  · intro z hz
    rw [hform]
    have h1 : ‖(z-a)/(ρ:ℂ)‖ ≤ 1/2 := by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ,div_le_iff₀ hρ]
      linarith
    simp [h,hin _ h1]
  · intro z hz
    rw [hform]
    have h1 : 1 ≤ ‖(z-a)/(ρ:ℂ)‖ := by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ,le_div_iff₀ hρ]
      simpa using hz
    rw [show h ((z-a)/(ρ:ℂ)) = ε • (((z-a)/(ρ:ℂ))⁻¹) by rw [show h ( (z-a)/(ρ:ℂ)) = ε • g ((z-a)/(ρ:ℂ)) from rfl,hout _ h1]]
    rw [Complex.real_smul]
    have hz0 : z-a ≠ 0 := norm_pos_iff.1 (hρ.trans_le hz)
    field_simp
    <;> ring

/-- If a QC map fixes the boundary of W, it cannot share the QC coefficient
    of the smooth disk test on W. The Joukowski critical value yields a
    contradiction with univalence after exact local conformal quotient. -/
theorem no_disk_correction {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {A : ℂ → ℂ} {bA : NoWanderingDomains.BeltramiCoeff} {ε : ℝ}
    (hA : NoWanderingDomains.IsQCAnalytic A bA)
    (hε : 0 < ε) (hε' : ε ≤ 1/100)
    (hin : ∀ z, ‖z-a‖ ≤ ρ/2 → A z = z)
    (hout : ∀ z, ρ ≤ ‖z-a‖ → A z = z + (ε:ℂ)*(ρ:ℂ)^2/(z-a))
    {E : ℂ ≃ₜ ℂ} {bE : NoWanderingDomains.BeltramiCoeff}
    (hE : NoWanderingDomains.IsQCAnalytic E bE) {W : Set ℂ}
    (hW : IsOpen W) (hWb : Bornology.IsBounded W) (hD : closedBall a ρ ⊆ W)
    (hfr : ∀ z ∈ frontier W, E z = z)
    (hcoeff : ∀ᵐ z ∂volume, z ∈ W → bA.μ z = bE.μ z) :
    False := by
  let G : ℂ → ℂ := fun w => A (E.symm w)
  have hG : DifferentiableOn ℂ G (E '' W) := qc_local_quotient hA hE hW hcoeff
  have hOW : IsOpen (E '' W) := E.isOpenMap _ hW
  have hWb' : Bornology.IsBounded (E '' W) := ((hWb.isCompact_closure.image E.continuous).isBounded).subset (image_mono subset_closure)
  have hgc : Continuous G := hA.1.1.continuous.comp E.symm.continuous
  have hKey : ∀ w ∈ E '' W, (G w-w)*(w-a) = (ε:ℂ)*(ρ:ℂ)^2 := by
    have h1 : DiffContOnCl ℂ (fun w => (G w-w)*(w-a)) (E '' W) :=
      ⟨(hG.sub differentiableOn_id).mul (by fun_prop),by fun_prop⟩
    have he := Complex.eqOn_closure_of_eqOn_frontier hWb' h1
      (diffContOnCl_const (c := (ε:ℂ)*(ρ:ℂ)^2)) (fun w hw => by
        rw [← E.image_frontier] at hw
        obtain ⟨z,hz,rfl⟩ := hw
        have hzD : z ∉ closedBall a ρ := fun h => by
          rw [hW.frontier_eq] at hz
          exact hz.2 (hD h)
        have hz' : ρ < ‖z-a‖ := by rwa [mem_closedBall,dist_eq_norm,not_le] at hzD
        have h0 : z-a ≠ 0 := norm_pos_iff.1 (hρ.trans hz')
        change (A (E.symm (E z))-E z)*(E z-a) = _
        rw [E.symm_apply_apply,hfr z hz,hout z hz'.le]
        field_simp
        <;> ring)
    exact fun w hw => he (subset_closure hw)
  let s := Real.sqrt ε * ρ
  have hs : 0 < s := mul_pos (Real.sqrt_pos.2 hε) hρ
  have hs2 : s^2 = ε*ρ^2 := by dsimp [s]; rw [mul_pow,Real.sq_sqrt hε.le]
  have hsle : 2*s ≤ ρ/2 := by
    have hh : Real.sqrt ε ≤ 1/10 := by
      apply (Real.sqrt_le_iff).2
      constructor
      · norm_num
      · linarith
    dsimp [s]
    nlinarith [mul_le_mul_of_nonneg_right hh hρ.le]
  let z0 : ℂ := a+(2*s:ℝ)
  have hzN : ‖z0-a‖ ≤ ρ/2 := by
    dsimp [z0]
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hsle
  have hzA := hin z0 hzN
  have hzW : z0 ∈ W := hD (by rw [mem_closedBall,dist_eq_norm]; exact hzN.trans (by linarith))
  have h3 := hKey (E z0) (mem_image_of_mem E hzW)
  have h4 : G (E z0) = a+2*(s:ℂ) := by
    change A (E.symm (E z0)) = _
    rw [E.symm_apply_apply,hzA]
    simp [z0]
  rw [h4] at h3
  have hsC : (s:ℂ)^2 = (ε:ℂ)*(ρ:ℂ)^2 := by exact_mod_cast hs2
  have h5 : E z0 = a+(s:ℂ) := by
    have hh : (E z0-a-(s:ℂ))^2 = 0 := by linear_combination -h3+hsC
    have hzero := pow_eq_zero_iff two_ne_zero |>.1 hh
    linear_combination hzero
  have hzE : E z0 ∈ E '' W := mem_image_of_mem E hzW
  have h7 : HasDerivAt G (deriv G (E z0)) (E z0) :=
    (hG.differentiableAt (hOW.mem_nhds hzE)).hasDerivAt
  have h8 := (h7.sub (hasDerivAt_id _)).mul ((hasDerivAt_id _).sub_const a)
  have h9 : HasDerivAt (fun w => (G w-w)*(w-a)) 0 (E z0) :=
    (hasDerivAt_const _ ((ε:ℂ)*(ρ:ℂ)^2)).congr_of_eventuallyEq
      (by filter_upwards [hOW.mem_nhds hzE] with w hw using hKey w hw)
  have h10 := h8.unique h9
  change (deriv G (E z0)-1)*(E z0-a)+(G (E z0)-E z0)*1 = 0 at h10
  rw [h4,h5] at h10
  have hsC' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h11 : deriv G (E z0) = 0 := by
    rw [h5]
    have hh : deriv G (a+(s:ℂ))*(s:ℂ) = 0 := by linear_combination h10
    exact (mul_eq_zero.mp hh).resolve_right hsC'
  exact (GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn hOW hG
    (fun u _ v _ h => E.symm.injective (hA.1.1.injective h)) hzE) h11

end GeneralMultibrot.RigidityWanderingDisk
