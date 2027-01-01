/- Width overflow and pullback for genuine coverings. As in the
existing Galois modulus development, lengths and areas upstairs are
measured in the actual pulled-back base conformal coordinate. No
global upper multiplicity is required in the overflow direction. -/
module
public import GeneralMultibrot.PathModulusSeries
public import GeneralMultibrot.RectangleModulus

@[expose] public section
open Set Filter Topology Function MeasureTheory
open scoped ENNReal
noncomputable section

namespace GeneralMultibrot.CoverPathWidthTransfer
open GeneralMultibrot.GaloisModulus GeneralMultibrot.PathModulusSeries GeneralMultibrot.GaloisMeasure

variable {A B : Type*} [TopologicalSpace A] [PolishSpace A]
  [MeasurableSpace A] [BorelSpace A] [TopologicalSpace B] [T2Space B]
  [MeasurableSpace B] [BorelSpace B] {p : A→B}

/-- Physical projection with the same pulled-back coordinate length
measure on the parameter interval. -/
def measuredProject (hp : IsCoveringMap p) (β : MeasuredPath A) : MeasuredPath B :=
  ⟨⟨p ∘ β.curve,hp.continuous.comp β.curve.continuous⟩,β.lengthMeasure⟩

/-- The honest square-summed density on the base. -/
def squarePush (p : A→B) (ρ : A→ℝ≥0∞) (b : B) : ℝ≥0∞ :=
  (fiberMass p (fun a=>(ρ a)^2) b) ^ (1/2:ℝ)

theorem squarePush_measurable (hp : IsCoveringMap p) {ρ : A→ℝ≥0∞}
    (hρ : Measurable ρ) : Measurable (squarePush p ρ) :=
  (ENNReal.continuous_rpow_const.measurable.comp (measurable_fiberMass hp (hρ.pow_const 2)))

theorem squarePush_sq (ρ : A→ℝ≥0∞) (b : B) :
    (squarePush p ρ b)^2=fiberMass p (fun a=>(ρ a)^2) b := by
  unfold squarePush
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

theorem le_squarePush (hp : IsCoveringMap p) (ρ : A→ℝ≥0∞) (a : A) :
    ρ a≤squarePush p ρ (p a) := by
  have h : (ρ a)^2≤fiberMass p (fun a=>(ρ a)^2) (p a) := by
    rw [fiberMass_eq_tsum hp]
    exact ENNReal.le_tsum (f := fun x : p ⁻¹' {p a} => (ρ x)^2) (⟨a,rfl⟩ : p ⁻¹' {p a})
  have h' := ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ)≤1/2)
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul] at h'
  norm_num at h'
  exact h'

theorem squarePush_area (hp : IsCoveringMap p) (ν : Measure B)
    {ρ : A→ℝ≥0∞} (hρ : Measurable ρ) :
    ∫⁻ b,(squarePush p ρ b)^2 ∂ν = ∫⁻ a,(ρ a)^2 ∂coverArea hp ν := by
  simp only [squarePush_sq]
  exact integral_fiberMass hp ν (hρ.pow_const 2)

/-- W3: each actual base path contains the projection of some source
path. Its width cannot exceed the source family width. This allows
infinite-sheet true covers and arbitrary measurable metric densities. -/
theorem overflow_width (hp : IsCoveringMap p) (ν : Measure B)
    (Γ : Set (MeasuredPath B)) (Γ' : Set (MeasuredPath A))
    (hsub : ∀ γ∈Γ,∃ β∈Γ',Subpath γ (measuredProject hp β)) :
    pathModulus ν Γ≤pathModulus (coverArea hp ν) Γ' := by
  unfold pathModulus at ⊢
  refine le_iInf fun ρ=>?_
  let f := squarePush p ρ.1
  have hf : Measurable f := squarePush_measurable hp ρ.2.1
  have ha : admissible Γ f := by
    refine ⟨hf,?_⟩
    intro γ hγ
    obtain ⟨β,hβ,hβγ⟩ := hsub γ hγ
    calc
      1≤pathLength β ρ.1 := ρ.2.2 β hβ
      _≤pathLength (measuredProject hp β) f := by
        unfold pathLength measuredProject f
        exact lintegral_mono (fun t=>le_squarePush hp ρ.1 (β.curve t))
      _≤pathLength γ f := subpath_length_le hβγ hf
  change pathModulus ν Γ≤_
  rw [←squarePush_area hp ν ρ.2.1]
  exact pathModulus_le_area ν ha

/-- W4: an actual finite-degree covering bounds the width of ANY
family by degree times the width of its projected paths. The family
need not consist of all lifts of its projection. -/
theorem projection_width [PathConnectedSpace B] (hp : IsCoveringMap p)
    (ν : Measure B) (Γ' : Set (MeasuredPath A)) (b₀ : B)
    [Finite (p ⁻¹' {b₀})] (a₀ : p ⁻¹' {b₀}) :
    pathModulus (coverArea hp ν) Γ'≤
      (Nat.card (p ⁻¹' {b₀}) : ℝ≥0∞)*pathModulus ν (measuredProject hp '' Γ') := by
  let Γ := measuredProject hp '' Γ'
  let L := Nat.card (p ⁻¹' {b₀})
  have hL0 : (L:ℝ≥0∞)≠0 := by
    have : Nonempty (p ⁻¹' {b₀}) := ⟨a₀⟩
    exact_mod_cast (Nat.card_pos (α:=p ⁻¹' {b₀})).ne'
  have hLtop : (L:ℝ≥0∞)≠∞ := by simp
  by_cases H : Nonempty {f : B→ℝ≥0∞ // admissible Γ f}
  · let := H
    change pathModulus (coverArea hp ν) Γ'≤(L:ℝ≥0∞)*pathModulus ν Γ
    unfold pathModulus
    rw [ENNReal.mul_iInf (fun h=>False.elim (hLtop h))]
    refine le_iInf fun ρ=>?_
    have ha : admissible Γ' (ρ.1 ∘ p) := by
      refine ⟨ρ.2.1.comp hp.continuous.measurable,?_⟩
      intro β hβ
      exact ρ.2.2 (measuredProject hp β) ⟨β,hβ,rfl⟩
    rw [←pulled_density_area hp ν b₀ ρ.2.1]
    exact pathModulus_le_area _ ha
  · have hi : IsEmpty {f : B→ℝ≥0∞ // admissible Γ f} := not_nonempty_iff.mp H
    have htop : pathModulus ν Γ=∞ := by simp [pathModulus]
    change pathModulus (coverArea hp ν) Γ'≤(L:ℝ≥0∞)*pathModulus ν Γ
    rw [htop,ENNReal.mul_top hL0]
    exact le_top

end GeneralMultibrot.CoverPathWidthTransfer
