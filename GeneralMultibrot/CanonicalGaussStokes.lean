/-
Private general-degree Multibrot. Source: Kurik mandelbrot-mlc
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/GaussD.lean integration-by-parts
section, Apache-2.0. Actual Stokes for a compactly supported C1 cutoff.
-/
module
public import GeneralMultibrot.CanonicalGaussCurvature
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
@[expose] public section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal
namespace GeneralMultibrot.CanonicalGauss
/-! ## Integration by parts -/

lemma cont_W {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) : Continuous (W u) := by
  have := hu.continuous_fderiv one_ne_zero
  unfold W; fun_prop

lemma cont_mul {X : Set ℂ} (hX : IsOpen X) {A B : ℂ → ℂ} (hA : Continuous A) (hB : ContinuousOn B X) (hs : tsupport A ⊆ X) : Continuous fun z => A z * B z := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport A
  · exact hA.continuousAt.mul (hB.continuousAt (hX.mem_nhds (hs hz)))
  · refine continuousAt_const.congr (f := fun _ => (0 : ℂ)) ?_
    filter_upwards [(isClosed_tsupport A).isOpen_compl.mem_nhds hz] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

lemma int_mul {X : Set ℂ} (hX : IsOpen X) {A B : ℂ → ℂ} (hA : Continuous A) (hB : ContinuousOn B X) (hc : HasCompactSupport A) (hs : tsupport A ⊆ X) : Integrable fun z => A z * B z :=
  (cont_mul hX hA hB hs).integrable_of_hasCompactSupport hc.mul_right

/-- **Stokes** for a cutoff -/
lemma by_parts {X : Set ℂ} (hX : IsOpen X) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ X) {F : ℂ → ℂ} (hF : ∀ z ∈ X, ContDiffAt ℝ 1 F z) :
    ∫ z, (φ z : ℂ) * (fderiv ℝ F z 1 + I * fderiv ℝ F z I) = - ∫ z, conj (W φ z) * F z := by
  set f : ℂ → ℂ := fun z => φ z
  have hf : ContDiff ℝ 1 f := Complex.ofRealCLM.contDiff.comp hφ
  have hfs : tsupport f = tsupport φ := by
    have : Function.support f = Function.support φ := by ext z; simp [f]
    rw [tsupport, tsupport, this]
  have hfc : HasCompactSupport f := by rw [HasCompactSupport, hfs]; exact hc
  have hfd : ∀ z w, fderiv ℝ f z w = (fderiv ℝ φ z w : ℂ) := fun z w => by
    have := (Complex.ofRealCLM.hasFDerivAt.comp z (hφ.differentiable one_ne_zero z).hasFDerivAt).fderiv
    rw [show f = Complex.ofRealCLM ∘ φ from rfl, this]; rfl
  have hFc : ContinuousOn F X := fun z hz => (hF z hz).continuousAt.continuousWithinAt
  have hFd : ∀ w, ContinuousOn (fun z => fderiv ℝ F z w) X := fun w z hz => (((hF z hz).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  have hdc : ∀ w, Continuous fun z => fderiv ℝ f z w := fun w => (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hds : ∀ w, tsupport (fun z => fderiv ℝ f z w) ⊆ tsupport f := fun w => tsupport_fderiv_apply_subset ℝ w
  have hdk : ∀ w, HasCompactSupport fun z => fderiv ℝ f z w := fun w => hfc.fderiv_apply ℝ w
  have i1 : ∀ w, Integrable fun z => fderiv ℝ f z w * F z := fun w => int_mul hX (hdc w) hFc (hdk w) ((hds w).trans (hfs ▸ hs))
  have i2 : ∀ w, Integrable fun z => f z * fderiv ℝ F z w := fun w => int_mul hX hf.continuous (hFd w) hfc (hfs ▸ hs)
  have key : ∀ w, ∫ z, f z * fderiv ℝ F z w = - ∫ z, fderiv ℝ f z w * F z := fun w =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i1 w) (i2 w) (int_mul hX hf.continuous hFc hfc (hfs ▸ hs)) (fun z _ => hf.differentiable one_ne_zero z)
      fun z hz => (hF z (hs (hfs ▸ hz))).differentiableAt one_ne_zero
  have e1 : ∀ z, (φ z : ℂ) * (fderiv ℝ F z 1 + I * fderiv ℝ F z I) = f z * fderiv ℝ F z 1 + I * (f z * fderiv ℝ F z I) := fun z => by simp only [f]; ring
  have e2 : ∀ z, conj (W φ z) * F z = fderiv ℝ f z 1 * F z + I * (fderiv ℝ f z I * F z) := fun z => by
    rw [W, hfd, hfd, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring
  simp_rw [e1, e2]
  rw [integral_add (i2 1) ((i2 I).const_mul I), integral_add (i1 1) ((i1 I).const_mul I), integral_const_mul, integral_const_mul, key, key]; ring

end GeneralMultibrot.CanonicalGauss
