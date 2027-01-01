/-
Width calculus for paths on an arbitrary genuine parameter space,
in particular the open interval (0,1) for proper curves tending to
ideal boundary components. Endpoints need not lie in the open surface.
-/
module
public import GeneralMultibrot.HolomorphicImmersionArea

@[expose] public section
open Set Filter Topology Function MeasureTheory
open scoped ENNReal
noncomputable section

namespace GeneralMultibrot.ParametricWidth
open GeneralMultibrot.CoverPathWidthTransfer GeneralMultibrot.LocalPathWidthTransfer

variable {J : Type*} [TopologicalSpace J] [MeasurableSpace J] [BorelSpace J]

/-- A continuous physical interior curve with its parameter length
measure; the parameter need not be compact. -/
structure Curve (J X : Type*) [TopologicalSpace J] [MeasurableSpace J] [TopologicalSpace X] where
  path : C(J,X)
  len : Measure J

variable {A B : Type*} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]

def length {X : Type*} [TopologicalSpace X] (γ : Curve J X) (ρ : X→ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t,ρ (γ.path t) ∂γ.len

def admissible {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (Γ : Set (Curve J X)) (ρ : X→ℝ≥0∞) : Prop :=
  Measurable ρ ∧ ∀ γ∈Γ,1≤length γ ρ

def width {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (ν : Measure X) (Γ : Set (Curve J X)) : ℝ≥0∞ :=
  ⨅ ρ : {f : X→ℝ≥0∞ // admissible Γ f},∫⁻ z,(ρ.1 z)^2 ∂ν

theorem width_le_area {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {ν : Measure X} {Γ : Set (Curve J X)} {ρ : X→ℝ≥0∞} (hρ : admissible Γ ρ) :
    width ν Γ≤∫⁻ z,(ρ z)^2 ∂ν := iInf_le _ (⟨ρ,hρ⟩ : {f : X→ℝ≥0∞ // admissible Γ f})

/-- An actual subcurve of a proper curve. -/
def Subcurve {X : Type*} [TopologicalSpace X] (γ β : Curve J X) : Prop :=
  ∃ τ : C(J,J),β.path=γ.path.comp τ ∧ Measure.map τ β.len≤γ.len

theorem subcurve_length_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {γ β : Curve J X} (h : Subcurve γ β) {ρ : X→ℝ≥0∞} (hρ : Measurable ρ) :
    length β ρ≤length γ ρ := by
  obtain ⟨τ,hτ,hm⟩ := h
  unfold length
  rw [hτ]
  change ∫⁻ t,(ρ ∘ γ.path) (τ t) ∂β.len≤_
  rw [←lintegral_map (hρ.comp γ.path.continuous.measurable) τ.continuous.measurable]
  exact lintegral_mono' hm le_rfl

def project {p : A→B} (hp : Continuous p) (β : Curve J A) : Curve J B :=
  ⟨⟨p ∘ β.path,hp.comp β.path.continuous⟩,β.len⟩

/-- Exact W3 for families of proper actual interior curves. -/
theorem overflow {p : A→B} (hp : Continuous p) (hl : locallyInjective p) (ν : Measure B)
    (Γ : Set (Curve J B)) (Γ' : Set (Curve J A))
    (hsub : ∀ γ∈Γ,∃ β∈Γ',Subcurve γ (project hp β)) :
    width ν Γ≤width (localArea hp hl ν) Γ' := by
  unfold width at ⊢
  refine le_iInf fun ρ=>?_
  let f := squarePush p ρ.1
  have hf : Measurable f := ENNReal.continuous_rpow_const.measurable.comp
    (local_fiber_measurable hp hl (ρ.2.1.pow_const 2))
  have ha : admissible Γ f := by
    refine ⟨hf,?_⟩
    intro γ hγ
    obtain ⟨β,hβ,hβγ⟩ := hsub γ hγ
    calc
      1≤length β ρ.1 := ρ.2.2 β hβ
      _≤length (project hp β) f := by
        unfold length project f
        exact lintegral_mono (fun t=>local_le_squarePush ρ.1 (β.path t))
      _≤length γ f := subcurve_length_le hβγ hf
  change width ν Γ≤_
  have harea : (∫⁻ b,(f b)^2 ∂ν) = ∫⁻ a,(ρ.1 a)^2 ∂localArea hp hl ν := by
    simp only [f,squarePush_sq]
    exact local_integral_fiber hp hl ν (ρ.2.1.pow_const 2)
  rw [←harea]
  exact width_le_area ha

/-- Exact W4 for families of proper actual interior curves. -/
theorem projection {p : A→B} (hp : Continuous p) (hl : locallyInjective p) (ν : Measure B)
    (L : ℕ) (hL0 : 0<L) (hL : ∀ b,(p ⁻¹' {b}).encard≤L)
    (Γ' : Set (Curve J A)) :
    width (localArea hp hl ν) Γ'≤(L:ℝ≥0∞)*width ν (project hp '' Γ') := by
  let Γ := project hp '' Γ'
  have hLt : (L:ℝ≥0∞)≠∞ := by simp
  by_cases H : Nonempty {f : B→ℝ≥0∞ // admissible Γ f}
  · let := H
    change width (localArea hp hl ν) Γ'≤(L:ℝ≥0∞)*width ν Γ
    unfold width
    rw [ENNReal.mul_iInf (fun h=>False.elim (hLt h))]
    refine le_iInf fun ρ=>?_
    have ha : admissible Γ' (ρ.1 ∘ p) := by
      refine ⟨ρ.2.1.comp hp.measurable,?_⟩
      intro β hβ; exact ρ.2.2 (project hp β) ⟨β,hβ,rfl⟩
    refine (width_le_area (ν:=localArea hp hl ν) ha).trans ?_
    simp only [Function.comp_apply]
    rw [←lintegral_map (ρ.2.1.pow_const 2) hp.measurable]
    change _≤(L:ℝ≥0∞) • (∫⁻ x,(ρ.1 x)^2 ∂ν)
    rw [←lintegral_smul_measure]
    exact lintegral_mono' (map_localArea_le hp hl ν L hL) le_rfl
  · have hi : IsEmpty {f : B→ℝ≥0∞ // admissible Γ f} := not_nonempty_iff.mp H
    have he : width ν Γ=∞ := by simp [width]
    change width (localArea hp hl ν) Γ'≤(L:ℝ≥0∞)*width ν Γ
    rw [he,ENNReal.mul_top (by exact_mod_cast hL0.ne')]
    exact le_top

/-- Changing a conformal metric weights curve length by the local
scale and area by its square. This handles arbitrary physical curves,
including nonmeasurable selected subfamilies of proper leaves. -/
def scaleCurve {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (w : X→ℝ≥0∞) (γ : Curve J X) : Curve J X :=
  ⟨γ.path,γ.len.withDensity (w ∘ γ.path)⟩

theorem length_scale {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {w ρ : X→ℝ≥0∞} (hw : Measurable w) (hρ : Measurable ρ) (γ : Curve J X) :
    length (scaleCurve w γ) ρ=length γ (fun z=>ρ z*w z) := by
  unfold length scaleCurve
  rw [lintegral_withDensity_eq_lintegral_mul _ (hw.comp γ.path.continuous.measurable)
    (g:=fun t=>ρ (γ.path t)) (hρ.comp γ.path.continuous.measurable)]
  simp only [Pi.mul_apply,Function.comp_apply,mul_comm]

theorem scaled_width {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) {w : X→ℝ≥0∞} (hw : Measurable w)
    (hw0 : ∀ z,w z≠0) (hwt : ∀ z,w z≠∞) (Γ : Set (Curve J X)) :
    width (ν.withDensity fun z=>(w z)^2) (scaleCurve w '' Γ)=width ν Γ := by
  apply le_antisymm
  · unfold width at ⊢
    refine le_iInf fun ρ=>?_
    let σ : X→ℝ≥0∞ := fun z=>ρ.1 z*(w z)⁻¹
    have hσ : Measurable σ := ρ.2.1.mul hw.inv
    have he (z : X) : σ z*w z=ρ.1 z := by
      dsimp [σ]
      rw [mul_assoc,ENNReal.inv_mul_cancel (hw0 z) (hwt z),mul_one]
    have ha : admissible (scaleCurve w '' Γ) σ := by
      refine ⟨hσ,?_⟩
      rintro _ ⟨γ,hγ,rfl⟩
      rw [length_scale hw hσ,funext he]
      exact ρ.2.2 γ hγ
    change width _ _≤_
    refine (width_le_area ha).trans_eq ?_
    rw [lintegral_withDensity_eq_lintegral_mul _ (hw.pow_const 2) (g:=fun z=>(σ z)^2) (hσ.pow_const 2)]
    apply lintegral_congr
    intro z
    exact (show (w z)^2*(σ z)^2=ρ.1 z^2 by rw [mul_comm,←mul_pow,he])
  · unfold width at ⊢
    refine le_iInf fun ρ=>?_
    let σ : X→ℝ≥0∞ := fun z=>ρ.1 z*w z
    have hσ : Measurable σ := ρ.2.1.mul hw
    have ha : admissible Γ σ := by
      refine ⟨hσ,?_⟩
      intro γ hγ
      rw [←length_scale hw ρ.2.1]
      exact ρ.2.2 (scaleCurve w γ) ⟨γ,hγ,rfl⟩
    change width _ _≤_
    refine (width_le_area ha).trans_eq ?_
    rw [lintegral_withDensity_eq_lintegral_mul _ (hw.pow_const 2) (g:=fun z=>(ρ.1 z)^2) (ρ.2.1.pow_const 2)]
    apply lintegral_congr
    intro z
    simp [σ,mul_pow,mul_comm]

end GeneralMultibrot.ParametricWidth
