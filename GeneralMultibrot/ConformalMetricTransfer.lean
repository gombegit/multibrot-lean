/-
Private general-degree Multibrot conformal path-metric transfer.
The normalized actual path models in GaloisModulus and RectangleModulus
are related to holomorphic charts by the true Jacobian change of
variables and a path-length density transformation, not by assuming
conformal invariance of width. The complex determinant lemma is taken
from GeneralMultibrot.LevinMeasure (Kurik reference notices retained).
-/
module
public import GeneralMultibrot.GaloisModulus
public import GeneralMultibrot.LevinMeasure

@[expose] public section

open Set Filter Topology Function MeasureTheory Complex
open scoped ENNReal

noncomputable section
namespace GeneralMultibrot.ConformalMetricTransfer
open GeneralMultibrot.GaloisModulus

variable {A B : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]

/-- Pull a metric back through a chart with its actual conformal length
factor at source points. -/
def pullMetric (φ : A → B) (a : A → ℝ≥0∞) (ρ : B → ℝ≥0∞) : A → ℝ≥0∞ :=
  fun x => a x * ρ (φ x)

/-- The geometrically transported path: compose its continuous curve and
multiply the original arclength measure by the length factor along it. -/
def transportPath (φ : A ≃ₜ B) (a : A → ℝ≥0∞) (γ : MeasuredPath A) : MeasuredPath B :=
  ⟨(⟨φ,φ.continuous⟩ : C(A,B)).comp γ.curve,γ.lengthMeasure.withDensity (a ∘ γ.curve)⟩

theorem transport_length (φ : A ≃ₜ B) {a : A → ℝ≥0∞} (ha : Measurable a)
    (γ : MeasuredPath A) {ρ : B → ℝ≥0∞} (hρ : Measurable ρ) :
    pathLength (transportPath φ a γ) ρ = pathLength γ (pullMetric φ a ρ) := by
  unfold transportPath pathLength
  change ∫⁻ t, ρ (φ (γ.curve t)) ∂(γ.lengthMeasure.withDensity (a ∘ γ.curve)) =
    ∫⁻ t, a (γ.curve t) * ρ (φ (γ.curve t)) ∂γ.lengthMeasure
  exact lintegral_withDensity_eq_lintegral_mul _ (ha.comp γ.curve.continuous.measurable)
    (hρ.comp (φ.continuous.comp γ.curve.continuous).measurable)

theorem transport_admissible (φ : A ≃ₜ B) {a : A → ℝ≥0∞} (ha : Measurable a)
    {Γ : Set (MeasuredPath A)} {ρ : B → ℝ≥0∞} (hρ : Measurable ρ) :
    admissible (transportPath φ a '' Γ) ρ ↔ admissible Γ (pullMetric φ a ρ) := by
  constructor
  · intro h
    refine ⟨ha.mul (hρ.comp φ.continuous.measurable),?_⟩
    intro γ hγ
    rw [← transport_length φ ha γ hρ]
    exact h.2 _ ⟨γ,hγ,rfl⟩
  · intro h
    refine ⟨hρ,?_⟩
    rintro _ ⟨γ,hγ,rfl⟩
    rw [transport_length φ ha γ hρ]
    exact h.2 γ hγ

/-- Conformal width invariant once its true pointwise length factor and
Jacobian area formula hold. The reverse density is constructed explicitly. -/
theorem modulus_coordinate_invariant (φ : A ≃ₜ B) {a : A → ℝ≥0∞}
    (ha : Measurable a) (ha0 : ∀ x, a x ≠ 0) (hat : ∀ x, a x ≠ ∞)
    (νA : Measure A) (νB : Measure B)
    (harea : ∀ ρ : B → ℝ≥0∞, Measurable ρ →
      ∫⁻ x, (pullMetric φ a ρ x)^2 ∂νA = ∫⁻ y, (ρ y)^2 ∂νB)
    (Γ : Set (MeasuredPath A)) :
    pathModulus νA Γ = pathModulus νB (transportPath φ a '' Γ) := by
  classical
  apply le_antisymm
  · unfold pathModulus at ⊢
    refine le_iInf fun ρ => ?_
    have hp := (transport_admissible φ ha ρ.2.1).mp ρ.2
    calc
      _ ≤ ∫⁻ x, (pullMetric φ a ρ.1 x)^2 ∂νA :=
        pathModulus_le_area _ hp
      _ = _ := harea _ ρ.2.1
  · unfold pathModulus at ⊢
    refine le_iInf fun σ => ?_
    let ρ : B → ℝ≥0∞ := fun y => (a (φ.symm y))⁻¹ * σ.1 (φ.symm y)
    have hρ : Measurable ρ :=
      ((ha.comp φ.symm.continuous.measurable).inv).mul (σ.2.1.comp φ.symm.continuous.measurable)
    have hEq : pullMetric φ a ρ = σ.1 := by
      funext x
      simp only [pullMetric,ρ,φ.symm_apply_apply,← mul_assoc,ENNReal.mul_inv_cancel (ha0 x) (hat x),one_mul]
    have hp : admissible Γ (pullMetric φ a ρ) := hEq ▸ σ.2
    have hpa := (transport_admissible φ ha hρ).mpr hp
    calc
      _ ≤ ∫⁻ y, (ρ y)^2 ∂νB := pathModulus_le_area _ hpa
      _ = ∫⁻ x, (pullMetric φ a ρ x)^2 ∂νA := (harea _ hρ).symm
      _ = _ := by rw [hEq]

/-! ## Holomorphic charts: derive the actual Jacobian identity -/

def planarArea (U : Set ℂ) : Measure U := (volume : Measure ℂ).comap Subtype.val

def complexLengthFactor {U : Set ℂ} (D : ℂ → ℂ) : U → ℝ≥0∞ :=
  fun z => ENNReal.ofReal ‖D z‖

/-- Actual chart Jacobian for arbitrary nonnegative density. This is the
real-variable change-of-variables formula, with complex multiplication
determinant |D|². Boundary differentiability outside the chart is not
required. -/
theorem holomorphic_chart_energy {U V : Set ℂ} (hU : MeasurableSet U)
    (hV : MeasurableSet V) (φ : U ≃ₜ V) {f D : ℂ → ℂ}
    (hφ : ∀ z : U, (φ z : ℂ) = f z)
    (hD : ∀ z ∈ U, HasDerivWithinAt f (D z) U z)
    (ρ : V → ℝ≥0∞) :
    ∫⁻ x, (pullMetric φ (complexLengthFactor D) ρ x)^2 ∂planarArea U =
      ∫⁻ y, (ρ y)^2 ∂planarArea V := by
  classical
  have hinj : InjOn f U := by
    intro x hx y hy he
    have h := φ.injective (Subtype.ext ((hφ ⟨x,hx⟩).trans (he.trans (hφ ⟨y,hy⟩).symm)))
    exact congrArg Subtype.val h
  have him : f '' U = V := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [← hφ ⟨x,hx⟩]
      exact (φ ⟨x,hx⟩).2
    · intro hy
      obtain ⟨x,hx⟩ := φ.surjective ⟨y,hy⟩
      exact ⟨x,x.2,(hφ x).symm.trans (congrArg Subtype.val hx)⟩
  let R : ℂ → ℝ≥0∞ := fun z => if hz : z ∈ V then ρ ⟨z,hz⟩ else 0
  have hR (z : V) : R z = ρ z := by simp [R,z.2]
  have hJac (z : ℂ) : |((ContinuousLinearMap.toSpanSingleton ℂ (D z)).restrictScalars ℝ).det| =
      ‖D z‖^2 := GeneralMultibrot.Levin.abs_det_complex_mul _
  have hFD : ∀ z ∈ U,
      HasFDerivWithinAt f ((ContinuousLinearMap.toSpanSingleton ℂ (D z)).restrictScalars ℝ) U z :=
    fun z hz => (hD z hz).hasFDerivWithinAt.restrictScalars ℝ
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU hFD hinj (fun z => (R z)^2)
  rw [him] at hcov
  unfold planarArea
  rw [← lintegral_subtype_comap hV (fun y => (R y)^2)] at hcov
  rw [← lintegral_subtype_comap hU] at hcov
  have heA : (fun z : U => ENNReal.ofReal |((ContinuousLinearMap.toSpanSingleton ℂ (D z)).restrictScalars ℝ).det| *
      (R (f z))^2) = fun z => (pullMetric φ (complexLengthFactor D) ρ z)^2 := by
    funext z
    rw [hJac,ENNReal.ofReal_pow (norm_nonneg _) 2,← hφ z,hR]
    simp [pullMetric,complexLengthFactor,mul_pow]
  have heV : (fun z : V => (R z)^2) = fun z => (ρ z)^2 :=
    funext fun z => by rw [hR]
  rw [heA,heV] at hcov
  exact hcov.symm

/-- Conformal invariance for a true holomorphic unramified chart. The
Jacobian law is derived above. The source-chart derivative is measurable
(e.g. continuous for actual holomorphic maps on open domains), and
physical length measures transform by its norm as in transportPath. -/
theorem holomorphic_chart_modulus {U V : Set ℂ} (hU : MeasurableSet U)
    (hV : MeasurableSet V) (φ : U ≃ₜ V) {f D : ℂ → ℂ}
    (hφ : ∀ z : U, (φ z : ℂ) = f z)
    (hD : ∀ z ∈ U, HasDerivWithinAt f (D z) U z)
    (hDm : Measurable fun z : U => D z) (hDn : ∀ z ∈ U, D z ≠ 0)
    (Γ : Set (MeasuredPath U)) :
    pathModulus (planarArea U) Γ =
      pathModulus (planarArea V) (transportPath φ (complexLengthFactor D) '' Γ) := by
  refine modulus_coordinate_invariant φ ?_ ?_ (fun _ => ENNReal.ofReal_ne_top)
    (planarArea U) (planarArea V) (fun ρ _ => holomorphic_chart_energy hU hV φ hφ hD ρ) Γ
  · simpa only [complexLengthFactor,ofReal_norm] using hDm.eNorm
  · intro z
    exact (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (hDn z z.2))).ne'

end GeneralMultibrot.ConformalMetricTransfer
