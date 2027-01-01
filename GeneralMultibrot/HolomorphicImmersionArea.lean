/-
Degree-neutral physical conformal coordinate. The genuine local
sheet-count area equals the Euclidean Jacobian measure of an actual
holomorphic locally injective map. No properness is required.
-/
module
public import GeneralMultibrot.LocalPathWidthTransfer
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Area

@[expose] public section
open Set Filter Topology Function MeasureTheory Complex
open scoped ENNReal

noncomputable section
namespace GeneralMultibrot.HolomorphicImmersionArea
open GeneralMultibrot.GaloisMeasure GeneralMultibrot.LocalPathWidthTransfer

def physicalArea (U : Set ℂ) : Measure U := volume.comap Subtype.val

/-- The actual Jacobian density of the physical holomorphic chart. -/
def jacobianDensity (g : ℂ→ℂ) (z : ℂ) : ℝ≥0∞ := ‖deriv g z‖ₑ^2

theorem jacobianDensity_measurable (g : ℂ→ℂ) : Measurable (jacobianDensity g) :=
  (measurable_deriv g).enorm.pow_const 2

theorem sheet_area_eq_jacobian {U : Set ℂ} [PolishSpace U] (hU : IsOpen U)
    {g : ℂ→ℂ} (hG : DifferentiableOn ℂ g U)
    (hp : Continuous (fun z : U=>g z))
    (hl : locallyInjective (fun z : U=>g z)) :
    localArea hp hl volume =
      (physicalArea U).withDensity fun z=>jacobianDensity g z := by
  let p : U→ℂ := fun z=>g z
  let D : U→ℝ≥0∞ := fun z=>jacobianDensity g z
  have hD : Measurable D := (jacobianDensity_measurable g).comp measurable_subtype_coe
  ext S hS
  rw [localArea_apply hp hl volume hS,withDensity_apply D hS]
  obtain ⟨T,hT,hdis,hall,hinj⟩ := exists_pieces hl
  have hsT (i : ℕ) : MeasurableSet (S∩T i) := hS.inter (hT i)
  have hJ (i : ℕ) : MeasurableSet (p '' (S∩T i)) :=
    (hsT i).image_of_continuousOn_injOn hp.continuousOn ((hinj i).mono inter_subset_right)
  have hsum : (fun b : ℂ=>((S∩p ⁻¹' {b}).encard:ℝ≥0∞)) =
      fun b=>∑' i,(p '' (S∩T i)).indicator 1 b :=
    funext (encard_eq_tsum hp hT hdis hall hinj hS)
  change (∫⁻ b,((S∩p ⁻¹' {b}).encard:ℝ≥0∞))=∫⁻ z in S,D z ∂physicalArea U
  rw [hsum,lintegral_tsum (fun i=>(measurable_one.indicator (hJ i)).aemeasurable)]
  have hpart : S=⋃ i,S∩T i := by rw [←inter_iUnion,hall,inter_univ]
  have hpair : Pairwise (Disjoint on fun i=>S∩T i) :=
    fun i j hij=>(hdis hij).mono inter_subset_right inter_subset_right
  conv_rhs => rw [hpart,lintegral_iUnion hsT hpair]
  apply tsum_congr
  intro i
  change (∫⁻ b,(p '' (S∩T i)).indicator (fun _=>(1:ℝ≥0∞)) b ∂volume)=_ 
  rw [lintegral_indicator_const (hJ i),one_mul]
  change volume (p '' (S∩T i))=∫⁻ z in S∩T i,jacobianDensity g z ∂(volume.comap Subtype.val)
  rw [setLIntegral_subtype hU.measurableSet]
  let E : Set ℂ := Subtype.val '' (S∩T i)
  have hE : MeasurableSet E := (MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image.2 (hsT i)
  have hEsub : E⊆U := by rintro z ⟨w,hw,rfl⟩; exact w.2
  have he : p '' (S∩T i)=g '' E := by
    change (g ∘ Subtype.val) '' (S∩T i)=g '' (Subtype.val '' (S∩T i))
    rw [Set.image_image]; rfl
  have hinjE : InjOn g E := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    exact congrArg Subtype.val (hinj i hx.2 hy.2 he)
  rw [he]
  exact TauCeti.volume_image_eq_lintegral_enorm_deriv_sq
    (fun z hz=>hG.differentiableAt (hU.mem_nhds (hEsub hz))) hE.nullMeasurableSet hinjE

end GeneralMultibrot.HolomorphicImmersionArea
