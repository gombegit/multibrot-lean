/-
General-degree analytic transfer inspired by Kaarel Kurik, mandelbrot-mlc,
MLC/StrH.lean (comp_right, comp_left, null_sq), MLC/TnFG.lean (coeff_inv),
and the ported Wirtinger definitions, commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0).
-/
module

public import GeneralMultibrot.RigidityGlobalTransfer
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-! # Wirtinger and Beltrami identities for the actual family.

The following formulas concern the actual real Fréchet derivative, and
actual critical orbit maps. They do not assume the measurable Riemann
mapping theorem. Almost-everywhere conformality is distinguished from
holomorphy: the latter requires additional QC/Sobolev regularity.
-/

open Set Filter Topology Complex Function MeasureTheory
open GeneralMultibrot.PowerCovering GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.RigidityGlobalTransfer
open scoped ComplexConjugate

namespace GeneralMultibrot.RigidityBeltrami

noncomputable def dz (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1/2 : ℂ) * (fderiv ℝ f z 1 - I * fderiv ℝ f z I)
noncomputable def dzbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1/2 : ℂ) * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)
noncomputable def beltrami (f : ℂ → ℂ) (z : ℂ) : ℂ := dzbar f z / dz f z

/-- Exact decomposition of every real linear complex-to-complex differential. -/
theorem realLinear_decomposition (L : ℂ →L[ℝ] ℂ) (v : ℂ) :
    L v = ((1/2 : ℂ) * (L 1 - I * L I)) * v +
      ((1/2 : ℂ) * (L 1 + I * L I)) * conj v := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
  have hL : L v = (v.re : ℂ) * L 1 + (v.im : ℂ) * L I := by
    conv_lhs => rw [hv]
    rw [map_add,map_smul,map_smul,real_smul,real_smul]
  have hconj : conj v = (v.re : ℂ) - v.im * I := by apply Complex.ext <;> simp
  calc
    L v = (v.re : ℂ) * L 1 + (v.im : ℂ) * L I := hL
    _ = ((1/2 : ℂ) * (L 1 - I * L I)) * ((v.re : ℂ) + v.im * I) +
      ((1/2 : ℂ) * (L 1 + I * L I)) * ((v.re : ℂ) - v.im * I) := by
      linear_combination ((v.im : ℂ) * L I) * Complex.I_mul_I
    _ = _ := by rw [Complex.re_add_im, ← hconj]

theorem fderiv_eq_wirtinger (f : ℂ → ℂ) (z v : ℂ) :
    fderiv ℝ f z v = dz f z * v + dzbar f z * conj v :=
  realLinear_decomposition (fderiv ℝ f z) v

/-- Pointwise complex differentiability from the exact real Cauchy-Riemann condition. -/
theorem differentiableAt_complex_of_dzbar_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hbar : dzbar f z = 0) : DifferentiableAt ℂ f z := by
  have hEq : ((ContinuousLinearMap.toSpanSingleton ℂ (dz f z)).restrictScalars ℝ) = fderiv ℝ f z := by
    ext v
    rw [fderiv_eq_wirtinger f z v, hbar, zero_mul, add_zero]
    simp [mul_comm]
  exact (hasFDerivAt_of_restrictScalars ℝ hf.hasFDerivAt hEq).differentiableAt

/-- For complex holomorphic maps the anti-holomorphic coefficient vanishes. -/
theorem dzbar_eq_zero_of_differentiableAt_complex {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : dzbar f z = 0 := by
  have hd := (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
  unfold dzbar
  rw [hd]
  change (1/2 : ℂ) * (1 * deriv f z + I * (I * deriv f z)) = 0
  linear_combination ((deriv f z)/2) * Complex.I_mul_I

/-- General real-complex chain rule, retaining both Wirtinger coefficients. -/
theorem wirtinger_comp {F G : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℝ F (G z)) (hG : DifferentiableAt ℝ G z) :
    dz (fun w => F (G w)) z = dz F (G z) * dz G z + dzbar F (G z) * conj (dzbar G z) ∧
    dzbar (fun w => F (G w)) z = dz F (G z) * dzbar G z + dzbar F (G z) * conj (dz G z) := by
  let a := dz F (G z) ; let b := dzbar F (G z)
  let p := dz G z ; let q := dzbar G z
  have hD : ∀ v : ℂ, fderiv ℝ (fun w => F (G w)) z v =
      (a*p + b*conj q)*v + (a*q + b*conj p)*conj v := by
    intro v
    have he : fderiv ℝ (fun w => F (G w)) z =
        (fderiv ℝ F (G z)).comp (fderiv ℝ G z) := by
      simpa only [Function.comp_def] using (hF.hasFDerivAt.comp z hG.hasFDerivAt).fderiv
    rw [he,ContinuousLinearMap.comp_apply, fderiv_eq_wirtinger F, fderiv_eq_wirtinger G]
    dsimp only [a,b,p,q]
    simp only [map_add,map_mul,starRingEnd_apply,star_star]
    ring
  constructor
  · change (1/2 : ℂ) * (fderiv ℝ (fun w => F (G w)) z 1 -
      I * fderiv ℝ (fun w => F (G w)) z I) = a*p + b*conj q
    rw [hD,hD]
    simp only [map_one,mul_one,conj_I]
    linear_combination ((a*q+b*conj p)-(a*p+b*conj q))/2 * Complex.I_mul_I
  · change (1/2 : ℂ) * (fderiv ℝ (fun w => F (G w)) z 1 +
      I * fderiv ℝ (fun w => F (G w)) z I) = a*q + b*conj p
    rw [hD,hD]
    simp only [map_one,mul_one,conj_I]
    linear_combination ((a*p+b*conj q)-(a*q+b*conj p))/2 * Complex.I_mul_I

/-- The holomorphic Wirtinger coefficient is the usual complex derivative. -/
theorem dz_eq_deriv_of_differentiableAt_complex {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : dz f z = deriv f z := by
  have hd := (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
  unfold dz
  rw [hd]
  change (1/2 : ℂ) * (1 * deriv f z - I * (I * deriv f z)) = deriv f z
  linear_combination (-(deriv f z)/2) * Complex.I_mul_I

/-- Precomposition by the actual unicritical polynomial transports the
    Beltrami coefficient by the rotation of its actual derivative. -/
theorem wirtinger_precompose_criticalIter (d : ℕ) (c z : ℂ) {H : ℂ → ℂ}
    (hH : DifferentiableAt ℝ H (criticalIter d c z)) :
    dz (fun w => H (criticalIter d c w)) z = dz H (criticalIter d c z) * ((d : ℂ)*z^(d-1)) ∧
    dzbar (fun w => H (criticalIter d c w)) z = dzbar H (criticalIter d c z) * conj ((d : ℂ)*z^(d-1)) := by
  have hF := (hasDerivAt_criticalIter d c z).differentiableAt
  have hD := (hasDerivAt_criticalIter d c z).deriv
  obtain ⟨h1,h2⟩ := wirtinger_comp hH (hF.restrictScalars ℝ)
  simp only [dz_eq_deriv_of_differentiableAt_complex hF,hD,dzbar_eq_zero_of_differentiableAt_complex hF,map_zero,
    mul_zero,add_zero] at h1 h2
  exact ⟨h1, by simpa using h2⟩

/-- Exact invariance of the actual conjugacy's Beltrami coefficient at all
    points at which the two real differentials exist with nonzero ∂H. -/
theorem coefficient_invariant_of_conjugacy {d : ℕ} {c c' : ℂ} {H : ℂ → ℂ} {z : ℂ}
    (h1 : DifferentiableAt ℝ H z) (h2 : DifferentiableAt ℝ H (criticalIter d c z))
    (hn1 : dz H z ≠ 0) (hn2 : dz H (criticalIter d c z) ≠ 0)
    (he : (fun w => H (criticalIter d c w)) =ᶠ[𝓝 z] (fun w => criticalIter d c' (H w))) :
    beltrami H (criticalIter d c z) * conj ((d : ℂ) * z^(d-1)) =
      beltrami H z * ((d : ℂ) * z^(d-1)) := by
  let D := (d : ℂ)*z^(d-1)
  let D' := (d : ℂ)*(H z)^(d-1)
  obtain ⟨p1,p2⟩ := wirtinger_precompose_criticalIter d c z h2
  have hG := (hasDerivAt_criticalIter d c' (H z)).differentiableAt
  have hD' := (hasDerivAt_criticalIter d c' (H z)).deriv
  obtain ⟨q1,q2⟩ := wirtinger_comp (hG.restrictScalars ℝ) h1
  rw [dz_eq_deriv_of_differentiableAt_complex hG,hD',dzbar_eq_zero_of_differentiableAt_complex hG,zero_mul,add_zero] at q1 q2
  have hf : fderiv ℝ (fun w => H (criticalIter d c w)) z = fderiv ℝ (fun w => criticalIter d c' (H w)) z := he.fderiv_eq
  have hlin : dz H (criticalIter d c z) * D = D' * dz H z := by
    rw [← p1,← q1]
    simp only [dz,hf]
  have hanti : dzbar H (criticalIter d c z) * conj D = D' * dzbar H z := by
    rw [← p2,← q2]
    simp only [dzbar,hf]
  change dzbar H (criticalIter d c z) / dz H (criticalIter d c z) * conj D = dzbar H z / dz H z * D
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_div_iff hn2 hn1,hanti]
  linear_combination -(dzbar H z) * hlin

/-- Principal logarithm gives the exact d-th root on either slit plane. -/
theorem exp_log_div_nat_pow {d : ℕ} (hd : 0 < d) {w : ℂ} (hw : w ≠ 0) :
    (Complex.exp (Complex.log w / (d : ℂ))) ^ d = w := by
  rw [← Complex.exp_nat_mul]
  have h : (d : ℂ)*(Complex.log w/(d : ℂ)) = Complex.log w := by
    field_simp [Nat.cast_ne_zero.mpr hd.ne']
  rw [h,Complex.exp_log hw]

set_option maxHeartbeats 1000000 in
/-- The actual degree-d polynomial pulls back every planar Lebesgue null
    set to a null set. The proof uses two slit-plane charts and all d
    root-of-unity rotations, so no degree-two sign choice is used. -/
theorem criticalIter_preimage_null (d : ℕ) (hd : 0 < d) (c : ℂ) {A : Set ℂ}
    (hA : volume A = 0) : volume ((criticalIter d c) ⁻¹' A) = 0 := by
  let U : Set ℂ := {w | w-c ∈ slitPlane}
  let V : Set ℂ := {w | -(w-c) ∈ slitPlane}
  let r : ℂ → ℂ := fun w => Complex.exp (Complex.log (w-c) / (d : ℂ))
  let b : ℂ := (-1 : ℂ) ^ ((d : ℂ)⁻¹)
  let s : ℂ → ℂ := fun w => b * Complex.exp (Complex.log (-(w-c)) / (d : ℂ))
  let T : Set ℂ := {ζ | ζ^d = 1}
  have hb : b^d = -1 := Complex.cpow_nat_inv_pow _ hd.ne'
  have hT : T.Finite := powerFiber_finite d hd 1 one_ne_zero
  have hr : DifferentiableOn ℂ r U :=
    ((((differentiableOn_id.sub (differentiableOn_const c)).clog (fun w hw => hw)).div_const _).cexp)
  have hs : DifferentiableOn ℂ s V := by
    unfold s
    exact (differentiableOn_const b).mul (((((differentiableOn_id.sub (differentiableOn_const c)).neg).clog
      (fun w hw => hw)).div_const _).cexp)
  have hrpow : ∀ w ∈ U, r w ^ d = w-c := by
    intro w hw
    exact exp_log_div_nat_pow hd (slitPlane_ne_zero hw)
  have hspow : ∀ w ∈ V, s w ^ d = w-c := by
    intro w hw
    change (b * Complex.exp (Complex.log (-(w-c)) / (d : ℂ)))^d = _
    rw [mul_pow,hb,exp_log_div_nat_pow hd (slitPlane_ne_zero hw)]
    ring
  have hAU : volume (A ∩ U) = 0 := measure_mono_null inter_subset_left hA
  have hAV : volume (A ∩ V) = 0 := measure_mono_null inter_subset_left hA
  have hnullr : ∀ ζ ∈ T, volume ((fun w => ζ * r w) '' (A∩U)) = 0 := by
    intro ζ hζ
    have hh : DifferentiableOn ℂ (fun w => ζ*r w) (A∩U) := ((differentiableOn_const ζ).mul hr).mono inter_subset_right
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (hh.restrictScalars ℝ) hAU
  have hnulls : ∀ ζ ∈ T, volume ((fun w => ζ * s w) '' (A∩V)) = 0 := by
    intro ζ hζ
    have hh : DifferentiableOn ℂ (fun w => ζ*s w) (A∩V) := ((differentiableOn_const ζ).mul hs).mono inter_subset_right
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (hh.restrictScalars ℝ) hAV
  have h1 : volume (⋃ ζ ∈ T, (fun w => ζ*r w) '' (A∩U)) = 0 :=
    (measure_biUnion_null_iff hT.countable).2 hnullr
  have h2 : volume (⋃ ζ ∈ T, (fun w => ζ*s w) '' (A∩V)) = 0 :=
    (measure_biUnion_null_iff hT.countable).2 hnulls
  have hsub : (criticalIter d c) ⁻¹' A ⊆ {0} ∪ (⋃ ζ ∈ T, (fun w => ζ*r w) '' (A∩U)) ∪
      (⋃ ζ ∈ T, (fun w => ζ*s w) '' (A∩V)) := by
    intro z hz
    by_cases hz0 : z = 0
    · exact Or.inl (Or.inl hz0)
    let w := criticalIter d c z
    have hwA : w ∈ A := hz
    have hwc : w-c = z^d := by simp [w,criticalIter]
    have hw0 : w-c ≠ 0 := by rw [hwc]; exact pow_ne_zero d hz0
    rcases mem_slitPlane_or_neg_mem_slitPlane hw0 with hu | hv
    · have hru : r w ≠ 0 := fun hh => hw0 (by simpa [hh,zero_pow hd.ne'] using (hrpow w hu).symm)
      have he : criticalIter d c z = criticalIter d c (r w) := by
        change w = (r w)^d+c
        rw [hrpow w hu,sub_add_cancel]
      obtain ⟨ζ,hζ,_⟩ := (criticalIter_eq_iff_rotation hru).1 he
      refine Or.inl (Or.inr (mem_iUnion.2 ⟨ζ,mem_iUnion.2 ⟨hζ.1,?_⟩⟩))
      exact ⟨w,⟨hwA,hu⟩,hζ.2.symm⟩
    · have hsv : s w ≠ 0 := fun hh => hw0 (by simpa [hh,zero_pow hd.ne'] using (hspow w hv).symm)
      have he : criticalIter d c z = criticalIter d c (s w) := by
        change w = (s w)^d+c
        rw [hspow w hv,sub_add_cancel]
      obtain ⟨ζ,hζ,_⟩ := (criticalIter_eq_iff_rotation hsv).1 he
      refine Or.inr (mem_iUnion.2 ⟨ζ,mem_iUnion.2 ⟨hζ.1,?_⟩⟩)
      exact ⟨w,⟨hwA,hv⟩,hζ.2.symm⟩
  exact measure_mono_null hsub (measure_union_null (measure_union_null (measure_singleton _) h1) h2)

/-- Hence all almost-everywhere pointwise differential statements pull back
    through the actual unicritical polynomial. -/
theorem ae_criticalIter (d : ℕ) (hd : 0 < d) (c : ℂ) {p : ℂ → Prop}
    (hp : ∀ᵐ z ∂volume, p z) : ∀ᵐ z ∂volume, p (criticalIter d c z) :=
  ae_iff.2 (criticalIter_preimage_null d hd c (ae_iff.1 hp))

theorem measurable_dz (H : ℂ → ℂ) : Measurable (dz H) := by
  unfold dz
  exact measurable_const.mul ((measurable_fderiv_apply_const ℝ H 1).sub
    (measurable_const.mul (measurable_fderiv_apply_const ℝ H I)))

theorem measurable_dzbar (H : ℂ → ℂ) : Measurable (dzbar H) := by
  unfold dzbar
  exact measurable_const.mul ((measurable_fderiv_apply_const ℝ H 1).add
    (measurable_const.mul (measurable_fderiv_apply_const ℝ H I)))

theorem measurable_beltrami (H : ℂ → ℂ) : Measurable (beltrami H) :=
  (measurable_dzbar H).div (measurable_dz H)

/-- The Beltrami coefficient of an actual degree-d conjugacy is invariant
    almost everywhere, given QC's a.e. differentiability and ∂H≠0. -/
theorem ae_beltrami_invariant {d : ℕ} (hd : 0 < d) {c c' : ℂ} {H : ℂ → ℂ}
    (hgood : ∀ᵐ z ∂volume, DifferentiableAt ℝ H z ∧ dz H z ≠ 0)
    (hconj : ∀ z : ℂ, H (criticalIter d c z) = criticalIter d c' (H z)) :
    ∀ᵐ z ∂volume, beltrami H (criticalIter d c z) * conj ((d : ℂ)*z^(d-1)) =
      beltrami H z * ((d : ℂ)*z^(d-1)) := by
  filter_upwards [hgood, ae_criticalIter d hd c hgood] with z h1 h2
  exact coefficient_invariant_of_conjugacy h1.1 h2.1 h1.2 h2.2 (Eventually.of_forall hconj)

/-- Restriction to the filled Julia set preserves both measurability and
    invariance, because the actual filled set is completely invariant. -/
noncomputable def supportedBeltrami (d : ℕ) (c : ℂ) (H : ℂ → ℂ) : ℂ → ℂ :=
  (filledJuliaSet d c).indicator (beltrami H)

theorem measurable_supportedBeltrami {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (H : ℂ → ℂ) :
    Measurable (supportedBeltrami d c H) := (measurable_beltrami H).indicator (isClosed_filledJuliaSet hd c).measurableSet

theorem supportedBeltrami_eq_zero {d : ℕ} {c z : ℂ} {H : ℂ → ℂ} (hz : z ∉ filledJuliaSet d c) :
    supportedBeltrami d c H z = 0 := indicator_of_notMem hz _

theorem ae_supportedBeltrami_invariant {d : ℕ} (hd : 2 ≤ d) {c c' : ℂ} {H : ℂ → ℂ}
    (hgood : ∀ᵐ z ∂volume, DifferentiableAt ℝ H z ∧ dz H z ≠ 0)
    (hconj : ∀ z : ℂ, H (criticalIter d c z) = criticalIter d c' (H z)) :
    ∀ᵐ z ∂volume, supportedBeltrami d c H (criticalIter d c z) * conj ((d : ℂ)*z^(d-1)) =
      supportedBeltrami d c H z * ((d : ℂ)*z^(d-1)) := by
  filter_upwards [ae_beltrami_invariant (by omega) hgood hconj] with z hz
  have he : criticalIter d c z ∈ filledJuliaSet d c ↔ z ∈ filledJuliaSet d c := by
    change z ∈ (criticalIter d c) ⁻¹' filledJuliaSet d c ↔ _
    rw [preimage_filledJuliaSet hd]
  by_cases h : z ∈ filledJuliaSet d c
  · simpa only [supportedBeltrami,indicator_of_mem h,indicator_of_mem (he.2 h)] using hz
  · rw [supportedBeltrami_eq_zero h,supportedBeltrami_eq_zero (fun hh => h (he.1 hh)),zero_mul,zero_mul]

/-- Equal Beltrami coefficients yield a complex differentiable quotient at
    every point where the two maps and the inverse have real derivatives.
    This is an actual pointwise quotient lemma, not a global regularity assumption. -/
theorem holomorphic_quotient_at {F : ℂ → ℂ} {E : ℂ ≃ₜ ℂ} {z μ : ℂ}
    (hF : DifferentiableAt ℝ F z) (hE : DifferentiableAt ℝ E z)
    (hEi : DifferentiableAt ℝ E.symm (E z)) (hE0 : dz E z ≠ 0)
    (hμ : ‖μ‖ < 1) (hFμ : dzbar F z = μ * dz F z) (hEμ : dzbar E z = μ * dz E z) :
    DifferentiableAt ℂ (fun w => F (E.symm w)) (E z) := by
  let Q : ℂ → ℂ := fun w => F (E.symm w)
  have hF' : DifferentiableAt ℝ F (E.symm (E z)) := by simpa using hF
  have hQ : DifferentiableAt ℝ Q (E z) := hF'.comp (E z) hEi
  obtain ⟨hlin,hanti⟩ := wirtinger_comp hQ hE
  have heq : (fun w => Q (E w)) = F := funext fun w => by simp [Q]
  rw [heq,hEμ,map_mul] at hlin
  rw [heq,hEμ,hFμ] at hanti
  have hprod : dzbar Q (E z) * (conj (dz E z) * (1-μ*conj μ)) = 0 := by
    linear_combination μ*hlin - hanti
  have hstar : conj (dz E z) ≠ 0 := by
    intro hh
    apply hE0
    have he := congrArg (starRingEnd ℂ) hh
    simpa using he
  have hmod : 1-μ*conj μ ≠ 0 := by
    intro hh
    have hn := congrArg norm (sub_eq_zero.mp hh)
    rw [norm_one,norm_mul,norm_conj] at hn
    nlinarith [norm_nonneg μ]
  have hzero := (mul_eq_zero.mp hprod).resolve_right (mul_ne_zero hstar hmod)
  exact differentiableAt_complex_of_dzbar_zero hQ hzero

/-- Lusin's null-image property transports a.e. assertions to the inverse
    of a homeomorphism. This property is explicitly required of the QC map. -/
theorem ae_inverse_of_null_image (E : ℂ ≃ₜ ℂ)
    (hN : ∀ A : Set ℂ, volume A = 0 → volume (E '' A) = 0) {p : ℂ → Prop}
    (hp : ∀ᵐ z ∂volume, p z) : ∀ᵐ w ∂volume, p (E.symm w) := by
  apply ae_iff.2
  apply measure_mono_null (t := E '' {z | ¬ p z}) ?_ (hN _ (ae_iff.1 hp))
  intro w hw
  exact ⟨E.symm w,hw,E.apply_symm_apply w⟩

/-- Actual almost-everywhere quotient implication under real differentiability,
    Lusin N and equal Beltrami coefficients. -/
theorem ae_complex_differentiable_quotient {F : ℂ → ℂ} {E : ℂ ≃ₜ ℂ} {μ : ℂ → ℂ}
    (hN : ∀ A : Set ℂ, volume A = 0 → volume (E '' A) = 0)
    (hgood : ∀ᵐ z ∂volume, DifferentiableAt ℝ F z ∧ DifferentiableAt ℝ E z ∧
      DifferentiableAt ℝ E.symm (E z) ∧ dz E z ≠ 0 ∧ ‖μ z‖ < 1 ∧
      dzbar F z = μ z * dz F z ∧ dzbar E z = μ z * dz E z) :
    ∀ᵐ w ∂volume, DifferentiableAt ℂ (fun u => F (E.symm u)) w := by
  filter_upwards [ae_inverse_of_null_image E hN hgood] with w hw
  obtain ⟨hF,hE,hEi,hE0,hμ,hFμ,hEμ⟩ := hw
  simpa only [E.apply_symm_apply] using holomorphic_quotient_at hF hE hEi hE0 hμ hFμ hEμ

/-- Pulling back an invariant coefficient makes the composed actual map
    E∘f have the same coefficient as E at almost every point. -/
theorem ae_comp_criticalIter_same_coefficient {d : ℕ} (hd : 0 < d) {c : ℂ} {E μ : ℂ → ℂ}
    (hgood : ∀ᵐ z ∂volume, DifferentiableAt ℝ E z ∧ dzbar E z = μ z * dz E z)
    (hinv : ∀ᵐ z ∂volume, μ (criticalIter d c z) * conj ((d : ℂ)*z^(d-1)) = μ z * ((d : ℂ)*z^(d-1))) :
    ∀ᵐ z ∂volume, DifferentiableAt ℝ (fun u => E (criticalIter d c u)) z ∧
      dzbar (fun u => E (criticalIter d c u)) z = μ z * dz (fun u => E (criticalIter d c u)) z := by
  filter_upwards [ae_criticalIter d hd c hgood,hinv] with z hz hi
  refine ⟨hz.1.comp z ((hasDerivAt_criticalIter d c z).differentiableAt.restrictScalars ℝ),?_⟩
  obtain ⟨h1,h2⟩ := wirtinger_precompose_criticalIter d c z hz.1
  rw [h1,h2,hz.2]
  linear_combination dz E (criticalIter d c z) * hi

/-- Actual a.e. conformality of a conjugate with invariant Beltrami data.
    The remaining QC inputs are the a.e. real derivatives, strict coefficient
    bound, differentiability of the inverse a.e., and Lusin N. -/
theorem ae_complex_differentiable_invariant_conjugate {d : ℕ} (hd : 0 < d) {c : ℂ}
    {E : ℂ ≃ₜ ℂ} {μ : ℂ → ℂ}
    (hN : ∀ A : Set ℂ, volume A = 0 → volume (E '' A) = 0)
    (hgood : ∀ᵐ z ∂volume, DifferentiableAt ℝ E z ∧ DifferentiableAt ℝ E.symm (E z) ∧
      dz E z ≠ 0 ∧ ‖μ z‖ < 1 ∧ dzbar E z = μ z * dz E z)
    (hinv : ∀ᵐ z ∂volume, μ (criticalIter d c z) * conj ((d : ℂ)*z^(d-1)) = μ z * ((d : ℂ)*z^(d-1))) :
    ∀ᵐ w ∂volume, DifferentiableAt ℂ (conjugateIter d c E) w := by
  have hcomp := ae_comp_criticalIter_same_coefficient hd (hgood.mono fun z hz => ⟨hz.1,hz.2.2.2.2⟩) hinv
  have hgood' : ∀ᵐ z ∂volume,
      DifferentiableAt ℝ (fun u => E (criticalIter d c u)) z ∧ DifferentiableAt ℝ E z ∧
      DifferentiableAt ℝ E.symm (E z) ∧ dz E z ≠ 0 ∧ ‖μ z‖ < 1 ∧
      dzbar (fun u => E (criticalIter d c u)) z = μ z * dz (fun u => E (criticalIter d c u)) z ∧
      dzbar E z = μ z * dz E z := by
    filter_upwards [hgood,hcomp] with z hg hc
    exact ⟨hc.1,hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,hc.2,hg.2.2.2.2⟩
  exact ae_complex_differentiable_quotient hN hgood'

/-- A verified strong-regularity upgrade: C¹ plus a.e. complex derivative
    gives holomorphy on the open domain. This is not asserted for a general
    QC quotient without the separate weak/Sobolev Cauchy-Riemann theorem. -/
theorem holomorphicOn_of_contDiffOn_ae_complex {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) (hae : ∀ᵐ z ∂volume, z ∈ U → DifferentiableAt ℂ F z) :
    DifferentiableOn ℂ F U := by
  have hD := hF.continuousOn_fderiv_of_isOpen hU le_rfl
  have h1 : ContinuousOn (fun z => fderiv ℝ F z 1) U := hD.clm_apply continuousOn_const
  have hI : ContinuousOn (fun z => fderiv ℝ F z I) U := hD.clm_apply continuousOn_const
  have hbar : ContinuousOn (dzbar F) U := by
    unfold dzbar
    exact continuousOn_const.mul (h1.add (continuousOn_const.mul hI))
  have he : dzbar F =ᵐ[volume.restrict U] (fun _ => (0 : ℂ)) :=
    (ae_restrict_iff' hU.measurableSet).2 (hae.mono fun z hz hzu => dzbar_eq_zero_of_differentiableAt_complex (hz hzu))
  have hz := Measure.eqOn_open_of_ae_eq he hU hbar continuousOn_const
  intro z hzu
  exact (differentiableAt_complex_of_dzbar_zero (hF.differentiableOn_one.differentiableAt (hU.mem_nhds hzu))
    (hz hzu)).differentiableWithinAt

end GeneralMultibrot.RigidityBeltrami
