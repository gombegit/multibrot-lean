/-
Private general-degree Multibrot. Exact flat metric on the genuine round
annulus quotient: energy = strip height h, and any smooth lifted path
whose endpoint deck coordinates differ by at least one turn has metric
length at least one. No artificial fundamental-domain factor.
-/
module
public import GeneralMultibrot.CanonicalPeripheralDescent

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.AnnularCollarCover (annularExp roundAnnulus annularExp_image annularExp_maps annularExp_eq_imp_deck annularExp_deriv annularExp_deriv_ne annularExp_period)
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.AnnularMarking (strip_add_int_deck)
open GeneralMultibrot.RectangularTrimming (smoothCurve flatMetric unit_of_coordinate)
open GeneralMultibrot.ParametricWidth (Curve length)

/-- Euclidean flat strip metric transported through normalized annular
exponential. The coefficient is exactly 1/(2π |w|). -/
def peripheralDensity (w : ℂ) : ℝ≥0∞ := ‖(2*π:ℂ)*w‖ₑ⁻¹
lemma peripheralDensity_meas : Measurable peripheralDensity := by
  exact ((continuous_const.mul continuous_id).measurable.enorm).inv

lemma annular_fundamental_image {h : ℝ} (hh : 0<h) :
    annularExp '' (Ioo 0 h ×ℂ Ico (0:ℝ) 1)=roundAnnulus h := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩; exact annularExp_maps hz.1
  · intro w hw
    obtain ⟨z,hz,rfl⟩ : w∈annularExp '' verticalStrip h := by rwa [annularExp_image]
    let n := -⌊z.im⌋
    have hz' : z+(n:ℂ)*I∈verticalStrip h := strip_add_int_deck hz n
    have him : (z+(n:ℂ)*I).im∈Ico (0:ℝ) 1 := by
      have h1 := Int.floor_le z.im
      have h2 := Int.lt_floor_add_one z.im
      change 0≤(z+(n:ℂ)*I).im ∧ (z+(n:ℂ)*I).im<1
      simp [n]; constructor <;> linarith
    have hp : annularExp (z+(n:ℂ)*I)=annularExp z :=
      peripheral_period_int hz (fun z _=>annularExp_period z) n
    exact ⟨_,⟨hz',him⟩,hp⟩

lemma annular_fundamental_inj (h : ℝ) : InjOn annularExp (Ioo 0 h ×ℂ Ico (0:ℝ) 1) := by
  intro z hz w hw he
  obtain ⟨n,hn⟩ := annularExp_eq_imp_deck he
  have e := congrArg im hn
  have hz' : z.im∈Ico (0:ℝ) 1 := hz.2
  have hw' : w.im∈Ico (0:ℝ) 1 := hw.2
  have e' : w.im=z.im+(n:ℝ) := by simpa using e
  have h₁ : -(1:ℝ)<(n:ℝ) := by linarith [hz'.2,hw'.1]
  have h₂ : (n:ℝ)<1 := by linarith [hw'.2,hz'.1]
  have h₁' : (-1:ℤ)<n := by exact_mod_cast h₁
  have h₂' : n<(1:ℤ) := by exact_mod_cast h₂
  have hn0 : n=0 := by omega
  simpa [hn0] using hn.symm


/-- Exact area of the normalized peripheral metric on the whole round
annulus, including the radial seam. A half-open fundamental rectangle is
used, so no arbitrary omission of a positive area is involved. -/
theorem peripheral_metric_area {h : ℝ} (hh : 0<h) :
    ∫⁻ w in roundAnnulus h,(peripheralDensity w)^2=ENNReal.ofReal h := by
  let D := Ioo 0 h ×ℂ Ico (0:ℝ) 1
  have hD : MeasurableSet D := (measurableSet_Ioo.preimage continuous_re.measurable).inter
    (measurableSet_Ico.preimage continuous_im.measurable)
  have hd : ∀ z∈D,HasFDerivWithinAt annularExp
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv annularExp z)).restrictScalars ℝ) D z := fun z _=>
    (((annularExp_deriv z).differentiableAt.hasDerivAt).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [← annular_fundamental_image hh,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD hd (annular_fundamental_inj h)]
  have e : ∀ z∈D,ENNReal.ofReal |((ContinuousLinearMap.toSpanSingleton ℂ (deriv annularExp z)).restrictScalars ℝ).det| *
      (peripheralDensity (annularExp z))^2=1 := by
    intro z hz
    rw [det_smulRight,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,
      (annularExp_deriv z).deriv]
    unfold peripheralDensity
    let x := ‖(2*π:ℂ)*annularExp z‖ₑ
    have x0 : x≠0 := by
      have e := (annularExp_deriv z).deriv ▸ annularExp_deriv_ne z
      dsimp [x]; simpa using e
    have xt : x≠∞ := eNorm_ne_top
    change x^2*(x⁻¹)^2=1
    rw [← mul_pow,ENNReal.mul_inv_cancel x0 xt,one_pow]
  rw [setLIntegral_congr_fun hD e,lintegral_const]
  simp only [one_mul]
  have he : D=Complex.measurableEquivRealProd ⁻¹' (Ioo 0 h ×ˢ Ico (0:ℝ) 1) := by ext z; rfl
  rw [Measure.restrict_apply_univ,he,Complex.volume_preserving_equiv_real_prod.measure_preimage (measurableSet_Ioo.prod measurableSet_Ico).nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ico,sub_zero,sub_zero,ENNReal.ofReal_one,mul_one]

end GeneralMultibrot.CanonicalIdeal
