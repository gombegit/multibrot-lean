/- Independent narrow generic real coarea cone for corrected frames; original source/namespace unchanged centrally. -/
/-
SPDX-License-Identifier: Apache-2.0
Actual local coarea and transverse energy for overlapping physical
foliated conformal rectangles. These are the local analytic estimates
behind PrimitiveWalkLossB.Cover.grad_energy/coarea. The projection
metric cancels exactly; no crossing measure or gradient-energy bound
is a hypothesis here.
-/
module
public import GeneralMultibrot.CanonicalRectangleCrossing
public import GeneralMultibrot.HolomorphicImmersionArea

@[expose] public section
open Set MeasureTheory Complex Filter Topology Function
open scoped ENNReal
namespace GeneralMultibrot.ActualPrimitivePseudoPhysicalCoarea
noncomputable section
set_option maxHeartbeats 3000000

/-- Two genuine transverse coordinate functions in a physical conformal chart. -/
def pairCoord (u v : ℂ→ℂ) : ℂ→ℂ :=
  (fun z=>(u z).re • (1:ℂ))+(fun z=>(v z).re • I)

def reD (a : ℂ) : ℂ→L[ℝ] ℝ :=
  reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ)

def pairD (a b : ℂ) : ℂ→L[ℝ] ℂ :=
  (reD a).smulRight (1:ℂ) + (reD b).smulRight I

lemma pairD_apply (a b z : ℂ) :
    pairD a b z=(a*z).re+(b*z).re*I := by
  simp [pairD,reD,mul_comm,smul_eq_mul]

lemma pairD_det (a b : ℂ) :
    (pairD a b).det=a.im*b.re-a.re*b.im := by
  rw [ContinuousLinearMap.det,←LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI,Complex.coe_basisOneI_repr,pairD_apply]
  ring

lemma pairD_det_bound (a b : ℂ) :
    |(pairD a b).det|≤‖a‖*‖b‖ := by
  rw [pairD_det]
  have ha : 0≤‖a‖*‖b‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have he : (‖a‖*‖b‖)^2=(a.re^2+a.im^2)*(b.re^2+b.im^2) := by
    rw [mul_pow,←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply,pow_two]
  have hI : (a.im*b.re-a.re*b.im)^2 ≤ (‖a‖*‖b‖)^2 := by
    rw [he]
    nlinarith [sq_nonneg (a.re*b.re+a.im*b.im)]
  exact (abs_le_of_sq_le_sq hI ha)

lemma pairCoord_deriv {u v : ℂ→ℂ} {a b z : ℂ}
    (hu : HasDerivAt u a z) (hv : HasDerivAt v b z) :
    HasFDerivAt (pairCoord u v) (pairD a b) z := by
  have h₁ : HasFDerivAt (fun w=>(u w).re) (reD a) z :=
    reCLM.hasFDerivAt.comp z (hu.hasFDerivAt.restrictScalars ℝ)
  have h₂ : HasFDerivAt (fun w=>(v w).re) (reD b) z :=
    reCLM.hasFDerivAt.comp z (hv.hasFDerivAt.restrictScalars ℝ)
  simpa only [pairCoord,pairD] using (h₁.smul_const (1:ℂ)).add (h₂.smul_const I)

/-- The actual Lebesgue measure of pairs of transverse coordinates of
intersecting physical leaves. Multiplicity of intersection is harmless:
the general non-injective area inequality applies. -/
theorem chart_pair_coarea {D E : Set ℂ} (hD : IsOpen D) (hE : MeasurableSet E) (hED : E⊆D)
    {u v : ℂ→ℂ} (hu : DifferentiableOn ℂ u D) (hv : DifferentiableOn ℂ v D) :
    volume (pairCoord u v '' E) ≤ ∫⁻ z in E, ENNReal.ofReal ‖deriv u z‖ * ENNReal.ofReal ‖deriv v z‖ := by
  have hder : ∀ z∈E,HasFDerivWithinAt (pairCoord u v) (pairD (deriv u z) (deriv v z)) E z :=
    fun z hz=>(pairCoord_deriv
      ((hu.differentiableAt (hD.mem_nhds (hED hz))).hasDerivAt)
      ((hv.differentiableAt (hD.mem_nhds (hED hz))).hasDerivAt)).hasFDerivWithinAt
  refine (addHaar_image_le_lintegral_abs_det_fderiv volume hE hder).trans ?_
  apply lintegral_mono
  intro z
  change ENNReal.ofReal |(pairD (deriv u z) (deriv v z)).det|≤
    ENNReal.ofReal ‖deriv u z‖*ENNReal.ofReal ‖deriv v z‖
  rw [←ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pairD_det_bound _ _)

/-- Physical products of real transverse coordinates, in product Lebesgue
measure rather than a synthetic planar area notation. -/
theorem chart_pair_real_coarea {D E : Set ℂ} (hD : IsOpen D) (hE : MeasurableSet E) (hED : E⊆D)
    {u v : ℂ→ℂ} (hu : DifferentiableOn ℂ u D) (hv : DifferentiableOn ℂ v D) :
    (volume.prod volume) ((fun z : ℂ=>((u z).re,(v z).re)) '' E) ≤
      ∫⁻ z in E, ENNReal.ofReal ‖deriv u z‖ * ENNReal.ofReal ‖deriv v z‖ := by
  let e := Complex.measurableEquivRealProd
  have he : (fun z : ℂ=>((u z).re,(v z).re)) '' E = e '' (pairCoord u v '' E) := by
    rw [image_image]
    congr 1
    funext z
    simp [pairCoord,e,Pi.add_apply,real_smul]
  rw [he,←Measure.volume_eq_prod]
  rw [show e '' (pairCoord u v '' E)=e.symm ⁻¹' (pairCoord u v '' E) from e.toEquiv.image_eq_preimage_symm _]
  rw [(MeasurePreserving.symm e Complex.volume_preserving_equiv_real_prod).measure_preimage_equiv]
  exact chart_pair_coarea hD hE hED hu hv

lemma pairCoord_image_measure_eq (u v : ℂ→ℂ) (E : Set ℂ) :
    (volume.prod volume) ((fun z : ℂ=>((u z).re,(v z).re)) '' E) =
      volume (pairCoord u v '' E) := by
  let e := Complex.measurableEquivRealProd
  have he : (fun z : ℂ=>((u z).re,(v z).re)) '' E = e '' (pairCoord u v '' E) := by
    rw [image_image]
    congr 1
    funext z
    simp [pairCoord,e,Pi.add_apply,real_smul]
  rw [he,←Measure.volume_eq_prod]
  rw [show e '' (pairCoord u v '' E)=e.symm ⁻¹' (pairCoord u v '' E) from e.toEquiv.image_eq_preimage_symm _]
  rw [(MeasurePreserving.symm e Complex.volume_preserving_equiv_real_prod).measure_preimage_equiv]

/-- The actual area of a holomorphic inverse coordinate image equals
the energy of its transverse derivative in the physical chart. -/
theorem chart_grad_energy {D E : Set ℂ} (hD : IsOpen D) (hE : MeasurableSet E) (hED : E⊆D)
    {u : ℂ→ℂ} (hu : DifferentiableOn ℂ u D) (hi : InjOn u D) (L : Set ℝ)
    (hL : MeasurableSet L) (hLE : u '' E⊆L ×ℂ Ioo 0 1) :
    (∫⁻ z in E, (ENNReal.ofReal ‖deriv u z‖)^2) ≤ volume L := by
  have h := GeneralMultibrot.CanonicalIdeal.area_image hD hu hi hE hED
  calc
    (∫⁻ z in E, (ENNReal.ofReal ‖deriv u z‖)^2) = volume (u '' E) := h
    _ ≤ volume (L ×ℂ Ioo 0 1) := measure_mono hLE
    _ = volume L := by
      rw [show L ×ℂ Ioo (0:ℝ) 1 = Complex.measurableEquivRealProd ⁻¹' (L ×ˢ Ioo (0:ℝ) 1) from rfl,
        Complex.volume_preserving_equiv_real_prod.measure_preimage (hL.prod measurableSet_Ioo).nullMeasurableSet,
        Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo]
      simp

/-- The actual differential of a pair of real transverse coordinate
functions, without requiring conformality (for the smoothed rectangles). -/
def pairRD (A B : ℂ→L[ℝ]ℂ) : ℂ→L[ℝ]ℂ :=
  (reCLM.comp A).smulRight (1:ℂ)+(reCLM.comp B).smulRight I

lemma pairRD_apply (A B : ℂ→L[ℝ]ℂ) (z : ℂ) :
    pairRD A B z=(A z).re+(B z).re*I := by
  simp [pairRD,smul_eq_mul]

lemma pairRD_det (A B : ℂ→L[ℝ]ℂ) :
    (pairRD A B).det=(A 1).re*(B I).re-(A I).re*(B 1).re := by
  rw [ContinuousLinearMap.det,←LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI,Complex.coe_basisOneI_repr,pairRD_apply]

lemma row_norm_le (A : ℂ→L[ℝ]ℂ) :
    (A 1).re^2+(A I).re^2≤‖A‖^2 := by
  let w : ℂ := (A 1).re+(A I).re*I
  have hw : ‖w‖^2=(A 1).re^2+(A I).re^2 := by
    rw [←Complex.normSq_eq_norm_sq]
    simp [w,Complex.normSq_apply,pow_two]
  have hre : (A w).re=(A 1).re^2+(A I).re^2 := by
    rw [show w=(A 1).re • (1:ℂ)+(A I).re • I by simp [w,smul_eq_mul],
      map_add,map_smul,map_smul]
    simp [pow_two]
  have hb : ‖w‖^2≤‖A‖*‖w‖ := calc
    ‖w‖^2=(A w).re := hw.trans hre.symm
    _≤‖A w‖ := Complex.re_le_norm _
    _≤‖A‖*‖w‖ := A.le_opNorm w
  have hn : ‖w‖≤‖A‖ := by
    by_cases hz : ‖w‖=0
    · rw [hz]; exact norm_nonneg _
    · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
      simpa [pow_two] using hb
  rw [←hw]; gcongr

lemma pairRD_det_bound (A B : ℂ→L[ℝ]ℂ) :
    |(pairRD A B).det|≤‖A‖*‖B‖ := by
  rw [pairRD_det]
  apply abs_le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    ((A 1).re*(B I).re-(A I).re*(B 1).re)^2≤
        ((A 1).re^2+(A I).re^2)*((B 1).re^2+(B I).re^2) := by
      nlinarith [sq_nonneg ((A 1).re*(B 1).re+(A I).re*(B I).re)]
    _≤‖A‖^2*‖B‖^2 := mul_le_mul (row_norm_le A) (row_norm_le B) (by positivity) (by positivity)
    _=(‖A‖*‖B‖)^2 := (mul_pow _ _ _).symm

lemma pairCoord_fderiv {u v : ℂ→ℂ} {A B : ℂ→L[ℝ]ℂ} {z : ℂ}
    (hu : HasFDerivAt u A z) (hv : HasFDerivAt v B z) :
    HasFDerivAt (pairCoord u v) (pairRD A B) z := by
  have h₁ : HasFDerivAt (fun w=>(u w).re) (reCLM.comp A) z := reCLM.hasFDerivAt.comp z hu
  have h₂ : HasFDerivAt (fun w=>(v w).re) (reCLM.comp B) z := reCLM.hasFDerivAt.comp z hv
  simpa only [pairCoord,pairRD] using (h₁.smul_const (1:ℂ)).add (h₂.smul_const I)

/-- Noninjective area inequality for two genuine real differentiable
transverse charts. The full differential norms dominate the two
transverse gradient norms. -/
theorem smooth_chart_pair_coarea {D E : Set ℂ} (hD : IsOpen D)
    (hE : MeasurableSet E) (hED : E⊆D) {u v : ℂ→ℂ}
    (hu : DifferentiableOn ℝ u D) (hv : DifferentiableOn ℝ v D) :
    volume (pairCoord u v '' E) ≤ ∫⁻ z in E,ENNReal.ofReal ‖fderiv ℝ u z‖ * ENNReal.ofReal ‖fderiv ℝ v z‖ := by
  have hder : ∀ z∈E,HasFDerivWithinAt (pairCoord u v) (pairRD (fderiv ℝ u z) (fderiv ℝ v z)) E z :=
    fun z hz=>(pairCoord_fderiv
      ((hu.differentiableAt (hD.mem_nhds (hED hz))).hasFDerivAt)
      ((hv.differentiableAt (hD.mem_nhds (hED hz))).hasFDerivAt)).hasFDerivWithinAt
  refine (addHaar_image_le_lintegral_abs_det_fderiv volume hE hder).trans ?_
  apply lintegral_mono
  intro z
  change ENNReal.ofReal |(pairRD (fderiv ℝ u z) (fderiv ℝ v z)).det|≤
    ENNReal.ofReal ‖fderiv ℝ u z‖*ENNReal.ofReal ‖fderiv ℝ v z‖
  rw [←ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pairRD_det_bound _ _)

theorem smooth_chart_pair_real_coarea {D E : Set ℂ} (hD : IsOpen D)
    (hE : MeasurableSet E) (hED : E⊆D) {u v : ℂ→ℂ}
    (hu : DifferentiableOn ℝ u D) (hv : DifferentiableOn ℝ v D) :
    (volume.prod volume) ((fun z : ℂ=>((u z).re,(v z).re)) '' E) ≤
      ∫⁻ z in E,ENNReal.ofReal ‖fderiv ℝ u z‖ * ENNReal.ofReal ‖fderiv ℝ v z‖ := by
  rw [pairCoord_image_measure_eq]
  exact smooth_chart_pair_coarea hD hE hED hu hv

/-- Real differentiable inverse chart energy with its actual dilatation
bound, expressed directly through the differential. The integral
energy is derived, not assumed, and the constant is κ. -/
theorem smooth_chart_grad_energy_area {D E : Set ℂ} (hD : IsOpen D)
    (hE : MeasurableSet E) (hED : E⊆D) {u : ℂ→ℂ}
    (hu : DifferentiableOn ℝ u D) (hi : InjOn u D) {κ : ℝ} (hκ : 0≤κ)
    (hdil : ∀ z∈D,‖fderiv ℝ u z‖^2≤κ*|(fderiv ℝ u z).det|) :
    (∫⁻ z in E,(ENNReal.ofReal ‖fderiv ℝ u z‖)^2) ≤ ENNReal.ofReal κ*volume (u '' E) := by
  have hm : Measurable fun z=>ENNReal.ofReal |(fderiv ℝ u z).det| :=
    (continuous_abs.measurable.comp (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ u))).ennreal_ofReal
  calc
    (∫⁻ z in E,(ENNReal.ofReal ‖fderiv ℝ u z‖)^2)≤
        ∫⁻ z in E,ENNReal.ofReal κ*ENNReal.ofReal |(fderiv ℝ u z).det| := by
      refine setLIntegral_mono' hE (fun z hz=>?_ )
      rw [←ENNReal.ofReal_pow (norm_nonneg _),←ENNReal.ofReal_mul hκ]
      exact ENNReal.ofReal_le_ofReal (hdil z (hED hz))
    _ = ENNReal.ofReal κ*(∫⁻ z in E,ENNReal.ofReal |(fderiv ℝ u z).det|) :=
      lintegral_const_mul _ hm
    _ = ENNReal.ofReal κ*volume (u '' E) := by
      rw [lintegral_abs_det_fderiv_eq_addHaar_image volume hE
          (fun z hz=>((hu.differentiableAt (hD.mem_nhds (hED hz))).hasFDerivAt).hasFDerivWithinAt)
          (hi.mono hED)]


end
end GeneralMultibrot.ActualPrimitivePseudoPhysicalCoarea
