/-
Private general-degree Multibrot canonical rectangle metric.
Kahn–Lyubich, Annals 169 (2009), Example 4.1: width of vertical paths in
a rectangle equals horizontal measure divided by vertical height.
The actual normalized coordinate uses Lebesgue measure on [0,1] and
its product, multiplied by the physical side lengths. An arbitrary
measurable selection of vertical leaves is included; this is the measure
identity used in trimmed canonical rectangle width accounting.
-/
module
public import GeneralMultibrot.PathModulusSeries
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped ENNReal unitInterval

noncomputable section
namespace GeneralMultibrot.RectangleModulus
open GeneralMultibrot.GaloisModulus

/-- A normalized rectangle parameterized by (x/w,y/h) ∈ [0,1]². -/
abbrev Rectangle := unitInterval × unitInterval

/-- Euclidean area in the normalized rectangle coordinate. -/
def rectangleArea (w h : ℝ≥0∞) : Measure Rectangle :=
  (w*h) • (volume : Measure unitInterval).prod volume

/-- Genuine vertical straight path of height h over normalized abscissa x. -/
def verticalPath (h : ℝ≥0∞) (x : unitInterval) : MeasuredPath Rectangle :=
  ⟨⟨fun t => (x,t),continuous_const.prodMk continuous_id⟩,h • volume⟩

/-- Measurable selection of the actual vertical leaves. -/
def verticalFamily (h : ℝ≥0∞) (S : Set unitInterval) : Set (MeasuredPath Rectangle) :=
  verticalPath h '' S

lemma vertical_length (h : ℝ≥0∞) (x : unitInterval) (ρ : Rectangle → ℝ≥0∞) :
    pathLength (verticalPath h x) ρ =
      h * ∫⁻ t : unitInterval, ρ (x,t) ∂volume := by
  unfold pathLength verticalPath
  rw [lintegral_smul_measure]
  rfl

/-- The integral Cauchy–Schwarz step on an actual unit-length line. -/
theorem vertical_line_cauchy {ρ : unitInterval → ℝ≥0∞}
    (hρ : Measurable ρ) :
    (∫⁻ t, ρ t ∂volume)^2 ≤ ∫⁻ t, (ρ t)^2 ∂volume := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure unitInterval)
    Real.HolderConjugate.two_two hρ.aemeasurable (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  have e2 (x : ℝ≥0∞) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := ENNReal.rpow_natCast x 2
  simp only [Pi.mul_apply,mul_one,lintegral_const,measure_univ,e2] at h
  simp only [one_pow,ENNReal.one_rpow,mul_one] at h
  have hs := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← ENNReal.rpow_mul _ (1/2 : ℝ) 2,
    show (1/ (2:ℝ))*2 = 1 by norm_num, ENNReal.rpow_one,e2] at hs
  exact hs

/-- Exact width of a measured vertical sublamination of a genuine
normalized Euclidean rectangle. In particular S=univ gives w/h. -/
theorem selected_vertical_width (w h : ℝ≥0∞) (hh0 : h ≠ 0) (hht : h ≠ ∞)
    (S : Set unitInterval) (hS : MeasurableSet S) :
    pathModulus (rectangleArea w h) (verticalFamily h S) =
      w * h⁻¹ * volume S := by
  classical
  have hcan := ENNReal.mul_inv_cancel hh0 hht
  apply le_antisymm
  · let ρ : Rectangle → ℝ≥0∞ := fun z => S.indicator (fun _ => h⁻¹) z.1
    have hρ : Measurable ρ := (measurable_const.indicator hS).comp measurable_fst
    have hA : admissible (verticalFamily h S) ρ := by
      refine ⟨hρ,?_⟩
      rintro γ ⟨x,hx,rfl⟩
      rw [vertical_length]
      have H : (fun t : unitInterval => ρ (x,t)) = fun _ => h⁻¹ := by
        funext t
        exact indicator_of_mem hx _
      rw [H,lintegral_const,measure_univ,mul_one,hcan]
    apply (pathModulus_le_area _ hA).trans
    unfold rectangleArea
    rw [lintegral_smul_measure,lintegral_prod _ (hρ.pow_const 2).aemeasurable]
    have H : (fun x : unitInterval => ∫⁻ t : unitInterval, (ρ (x,t))^2 ∂volume) =
        S.indicator (fun _ => h⁻¹^2) := by
      funext x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        have he : (fun t : unitInterval => (ρ (x,t))^2) = fun _ => h⁻¹^2 :=
          funext fun t => congrArg (fun u : ℝ≥0∞ => u^2) (indicator_of_mem hx _)
        rw [he,lintegral_const,measure_univ,mul_one]
      · rw [indicator_of_notMem hx]
        have he : (fun t : unitInterval => (ρ (x,t))^2) = fun _ => 0 :=
          funext fun t => by change (S.indicator (fun _ => h⁻¹) x)^2 = 0; simp [hx]
        rw [he,lintegral_zero]
    rw [H,lintegral_indicator_const hS,pow_two]
    change (w*h)*(h⁻¹*h⁻¹*volume S) ≤ w*h⁻¹*volume S
    calc
      _ = w * ((h*h⁻¹)*h⁻¹) * volume S := by ac_rfl
      _ ≤ _ := by rw [hcan,one_mul]
  · unfold pathModulus
    refine le_iInf fun ρ => ?_
    have hline (x : unitInterval) (hx : x ∈ S) :
        h⁻¹^2 ≤ ∫⁻ t : unitInterval, (ρ.1 (x,t))^2 ∂volume := by
      have hlen := ρ.2.2 (verticalPath h x) ⟨x,hx,rfl⟩
      rw [vertical_length] at hlen
      have hmass : h⁻¹ ≤ ∫⁻ t : unitInterval, ρ.1 (x,t) ∂volume := by
        have H := mul_le_mul' (show h⁻¹ ≤ h⁻¹ from le_rfl) hlen
        rw [mul_one,← mul_assoc,ENNReal.inv_mul_cancel hh0 hht,one_mul] at H
        exact H
      calc
        _ ≤ (∫⁻ t : unitInterval, ρ.1 (x,t) ∂volume)^2 := pow_le_pow_left' hmass _
        _ ≤ _ := vertical_line_cauchy (ρ.2.1.comp (measurable_const.prodMk measurable_id))
    unfold rectangleArea
    rw [lintegral_smul_measure,lintegral_prod _ (ρ.2.1.pow_const 2).aemeasurable]
    have H : ∫⁻ x : unitInterval, S.indicator (fun _ => h⁻¹^2) x ∂volume ≤
        ∫⁻ x : unitInterval, ∫⁻ t : unitInterval, (ρ.1 (x,t))^2 ∂volume := by
      apply lintegral_mono
      intro x
      change S.indicator (fun _ => h⁻¹^2) x ≤ ∫⁻ t : unitInterval, (ρ.1 (x,t))^2 ∂volume
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        exact hline x hx
      · rw [indicator_of_notMem hx]
        exact bot_le
    rw [lintegral_indicator_const hS] at H
    have h' := mul_le_mul' (show w*h ≤ w*h from le_rfl) H
    apply le_trans _ h'
    rw [pow_two]
    calc
      _ = w * ((h*h⁻¹)*h⁻¹) * volume S := by rw [hcan,one_mul]
      _ ≤ _ := by exact le_of_eq (by ac_rfl)

/-- Euclidean full rectangle for all paths whose measured arclength is
at least h, containing all genuine vertical straight segments. This
separates the path's geometric arclength property from the analytic
modulus calculation. -/
theorem rectangle_crossing_width (w h : ℝ≥0∞) (hh0 : h ≠ 0) (hht : h ≠ ∞)
    (Γ : Set (MeasuredPath Rectangle))
    (hinc : verticalFamily h univ ⊆ Γ)
    (hlen : ∀ γ ∈ Γ, h ≤ γ.lengthMeasure univ) :
    pathModulus (rectangleArea w h) Γ = w * h⁻¹ := by
  apply le_antisymm
  · let ρ : Rectangle → ℝ≥0∞ := fun _ => h⁻¹
    have ha : admissible Γ ρ := by
      refine ⟨measurable_const, fun γ hγ => ?_⟩
      unfold pathLength ρ
      rw [lintegral_const]
      have H := mul_le_mul' (show h⁻¹ ≤ h⁻¹ from le_rfl) (hlen γ hγ)
      rwa [ENNReal.inv_mul_cancel hh0 hht] at H
    apply (pathModulus_le_area _ ha).trans
    unfold rectangleArea ρ
    rw [lintegral_smul_measure,lintegral_prod _ (measurable_const.aemeasurable)]
    simp only [lintegral_const,measure_univ,mul_one,pow_two]
    change (w*h)*(h⁻¹*h⁻¹) ≤ w*h⁻¹
    calc
      _ = w*((h*h⁻¹)*h⁻¹) := by ac_rfl
      _ ≤ _ := by rw [ENNReal.mul_inv_cancel hh0 hht,one_mul]
  · rw [← mul_one (w*h⁻¹), ← measure_univ (μ := (volume : Measure unitInterval)),
      ← selected_vertical_width w h hh0 hht univ MeasurableSet.univ]
    unfold pathModulus
    refine le_iInf fun ρ => ?_
    exact pathModulus_le_area _ ⟨ρ.2.1, fun γ hg => ρ.2.2 γ (hinc hg)⟩

/-- Exact additivity of the selected vertical widths across disjoint
measurable transversal portions. This handles actual trimmed leaves
without any independent estimate on their number. -/
theorem vertical_width_disjoint_union (w h : ℝ≥0∞) (hh0 : h ≠ 0) (hht : h ≠ ∞)
    {S T : Set unitInterval} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hd : Disjoint S T) :
    pathModulus (rectangleArea w h) (verticalFamily h (S ∪ T)) =
      pathModulus (rectangleArea w h) (verticalFamily h S) +
        pathModulus (rectangleArea w h) (verticalFamily h T) := by
  rw [selected_vertical_width w h hh0 hht _ (hS.union hT),
    selected_vertical_width w h hh0 hht _ hS, selected_vertical_width w h hh0 hht _ hT,
    measure_union hd hT, mul_add]

end GeneralMultibrot.RectangleModulus
