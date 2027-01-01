module
public import GeneralMultibrot.ParametricWidth
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.LocalDegree

@[expose] public section
open Set Filter Topology Function MeasureTheory Complex
open scoped ENNReal
noncomputable section

namespace GeneralMultibrot.PhysicalHolomorphicWidth
open GeneralMultibrot.HolomorphicImmersionArea GeneralMultibrot.LocalPathWidthTransfer
open GeneralMultibrot.ParametricWidth

variable {J : Type*} [TopologicalSpace J] [MeasurableSpace J] [BorelSpace J]

def scale (g : ℂ→ℂ) (z : ℂ) : ℝ≥0∞ := ‖deriv g z‖ₑ

theorem scale_measurable (g : ℂ→ℂ) : Measurable (scale g) :=
  (measurable_deriv g).eNorm

theorem local_derivative_ne_zero {U : Set ℂ} (hU : IsOpen U)
    {g : ℂ→ℂ} (hG : DifferentiableOn ℂ g U)
    (hl : locallyInjective (fun z : U=>g z)) (z : U) :
    deriv g z≠0 := by
  obtain ⟨V,hV,hI⟩ := hl z
  let W : Set ℂ := Subtype.val '' interior V
  have hW : IsOpen W := hU.isOpenMap_subtype_val _ isOpen_interior
  have hz : (z:ℂ)∈W := ⟨z,mem_interior_iff_mem_nhds.2 hV,rfl⟩
  have hWU : W⊆U := by rintro _ ⟨a,ha,rfl⟩; exact a.2
  have hinj : InjOn g W := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ he
    exact congrArg Subtype.val (hI (interior_subset ha) (interior_subset hb) he)
  exact TauCeti.deriv_ne_zero_of_injOn (hG.mono hWU) hW hinj hz

/-- The sheet-count coordinate and its genuine Euclidean metric yield
the same width for scaled physical curves. -/
theorem width_eq_sheet_coordinate {U : Set ℂ} [PolishSpace U] (hU : IsOpen U)
    {g : ℂ→ℂ} (hG : DifferentiableOn ℂ g U)
    (hp : Continuous (fun z : U=>g z)) (hl : locallyInjective (fun z : U=>g z))
    (Γ : Set (Curve J U)) :
    width (localArea hp hl volume) (scaleCurve (fun z=>scale g z) '' Γ) =
      width (physicalArea U) Γ := by
  rw [sheet_area_eq_jacobian hU hG hp hl]
  apply scaled_width
  · exact (scale_measurable g).comp measurable_subtype_coe
  · intro z
    simpa [scale] using local_derivative_ne_zero hU hG hl z
  · intro z; simp [scale]

/-- Physical W3: no artificial bound on the sheet multiplicity of an
actual locally holomorphic conformal immersion. -/
theorem actual_holomorphic_overflow_width {U : Set ℂ} [PolishSpace U] (hU : IsOpen U)
    {g : ℂ→ℂ} (hG : DifferentiableOn ℂ g U)
    (hp : Continuous (fun z : U=>g z)) (hl : locallyInjective (fun z : U=>g z))
    (Γ : Set (Curve J ℂ)) (Γ' : Set (Curve J U))
    (hsub : ∀ γ∈Γ,∃ β∈Γ',Subcurve γ (project hp (scaleCurve (fun z=>scale g z) β))) :
    width volume Γ≤width (physicalArea U) Γ' := by
  rw [←width_eq_sheet_coordinate hU hG hp hl Γ']
  apply overflow hp hl
  intro γ hγ
  obtain ⟨β,hβ,hpβ⟩ := hsub γ hγ
  exact ⟨_,⟨β,hβ,rfl⟩,hpβ⟩

/-- Physical W4 for a holomorphic immersion with actual multiplicity
bounded by L, with no complete-lift assumption. -/
theorem actual_holomorphic_projection_width {U : Set ℂ} [PolishSpace U] (hU : IsOpen U)
    {g : ℂ→ℂ} (hG : DifferentiableOn ℂ g U)
    (hp : Continuous (fun z : U=>g z)) (hl : locallyInjective (fun z : U=>g z))
    (L : ℕ) (hL0 : 0<L) (hL : ∀ b,((fun z : U=>g z) ⁻¹' {b}).encard≤L)
    (Γ' : Set (Curve J U)) :
    width (physicalArea U) Γ'≤(L:ℝ≥0∞)*
      width volume (project hp '' (scaleCurve (fun z=>scale g z) '' Γ')) := by
  rw [←width_eq_sheet_coordinate hU hG hp hl Γ']
  exact projection hp hl volume L hL0 hL _

end GeneralMultibrot.PhysicalHolomorphicWidth
