/-
Private general-degree Multibrot actual smooth arc-length transfer.
The derivative-norm path measures used by ConformalMetricTransfer are
identified here with arc-length density for a differentiable real
parameterized complex curve, and the chain rule of the actual
holomorphic chart gives the transformed measure.
-/
module
public import GeneralMultibrot.ConformalMetricTransfer
public import Mathlib.MeasureTheory.Constructions.UnitInterval

@[expose] public section

open Set Filter Topology Function MeasureTheory Complex
open scoped ENNReal unitInterval

noncomputable section
namespace GeneralMultibrot.SmoothPathArclength
open GeneralMultibrot.GaloisModulus GeneralMultibrot.ConformalMetricTransfer

/-- The arclength measure of a real-parameterized complex curve with
velocity v, on the actual closed unit interval. -/
def arcMeasure (v : ℝ → ℂ) : Measure unitInterval :=
  (volume : Measure unitInterval).withDensity (fun t => ENNReal.ofReal ‖v t‖)

/-- True complex derivative chain rule for a real-parametrized curve. -/
theorem derivative_chain {f : ℂ → ℂ} {γ : ℝ → ℂ} {D v : ℂ} {t : ℝ}
    (hf : HasDerivAt f D (γ t)) (hg : HasDerivAt γ v t) :
    HasDerivAt (f ∘ γ) (D*v) t :=
  hf.comp t hg

/-- Derivative-norm arclength transforms exactly, not merely up to a
Lipschitz factor. All weights are actual measurable velocity functions. -/
theorem arcMeasure_chain (γ : ℝ → ℂ) (D : ℂ → ℂ) (v : ℝ → ℂ)
    (hD : Measurable fun t : unitInterval => D (γ t))
    (hv : Measurable fun t : unitInterval => v t) :
    arcMeasure (fun t => D (γ t) * v t) =
      (arcMeasure v).withDensity (fun t : unitInterval => ENNReal.ofReal ‖D (γ t)‖) := by
  unfold arcMeasure
  have hvm : Measurable (fun t : unitInterval => ENNReal.ofReal ‖v t‖) := hv.norm.ennreal_ofReal
  have hDm : Measurable (fun t : unitInterval => ENNReal.ofReal ‖D (γ t)‖) := hD.norm.ennreal_ofReal
  rw [← withDensity_mul _ hvm hDm]
  congr 1
  funext t
  rw [norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
  exact mul_comm _ _

/-- An actual continuous curve restricted to a planar chart U. Its
measured path uses the prescribed actual derivative v. -/
def planarSmoothPath {U : Set ℂ} (γ : ℝ → ℂ) (v : ℝ → ℂ)
    (hγ : ContinuousOn γ (Icc 0 1)) (hU : MapsTo γ (Icc 0 1) U) :
    MeasuredPath U :=
  ⟨⟨fun t => ⟨γ t,hU t.2⟩, (continuousOn_iff_continuous_domRestrict.1 hγ).subtype_mk _⟩,
    arcMeasure v⟩

/-- A genuine holomorphic coordinate and genuine differentiable curve give
the transported physical derivative and derivative-arclength measure.
No extra width or curve-length factor is presumed. -/
theorem holomorphic_smooth_transport {U V : Set ℂ} (φ : U ≃ₜ V)
    {f D : ℂ → ℂ} (hφ : ∀ z : U, (φ z : ℂ) = f z)
    (hD : ∀ z ∈ U, HasDerivAt f (D z) z)
    (γ v : ℝ → ℂ) (hγ : ContinuousOn γ (Icc 0 1))
    (hU : MapsTo γ (Icc 0 1) U)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt γ (v t) t)
    (hDm : Measurable fun t : unitInterval => D (γ t))
    (hvm : Measurable fun t : unitInterval => v t) :
    let γ' := transportPath φ (complexLengthFactor D) (planarSmoothPath γ v hγ hU)
    (∀ t : unitInterval, (γ'.curve t : ℂ) = f (γ t)) ∧
      (∀ t : unitInterval, HasDerivAt (f ∘ γ) (D (γ t)*v t) t) ∧
      γ'.lengthMeasure = arcMeasure (fun t => D (γ t)*v t) := by
  refine ⟨?_,?_,?_⟩
  · intro t
    exact hφ ⟨γ t,hU t.2⟩
  · intro t
    exact derivative_chain (hD _ (hU t.2)) (hv t t.2)
  · exact (arcMeasure_chain γ D v hDm hvm).symm

end GeneralMultibrot.SmoothPathArclength
