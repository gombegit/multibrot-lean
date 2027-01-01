/- Generic compact confinement near a true target continuum.
Exact proof factored from checkpoint. -/
module
public import GeneralMultibrot.Base
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
namespace GeneralMultibrot.ActualPrimitiveConfinedNeighborhood
set_option autoImplicit false
/-- A bounded phase neighborhood whose only inverse points of the
target continuum in its closure lie in the marked source continuum
has genuine uniform confinement for nearby target points. -/
theorem confined_local_preimage {K L W O : Set ℂ} {F : ℂ→ℂ}
    (Fc : Continuous F) (hW : Bornology.IsBounded W)
    (hpre : closure W∩F⁻¹' L⊆K) (hO : O∈𝓝ˢ K) :
    ∃ V∈𝓝ˢ L,∀ z∈W,F z∈V→z∈O := by
  let C := closure W\interior O
  have hC : IsCompact C := hW.isCompact_closure.diff isOpen_interior
  have hKO : K⊆interior O := fun z hz=>mem_interior_iff_mem_nhds.mpr
    (mem_nhdsSet_iff_forall.mp hO z hz)
  let V := (F '' C)ᶜ
  have hVo : IsOpen V := (hC.image Fc).isClosed.isOpen_compl
  have hLV : L⊆V := by
    intro z hz
    rintro ⟨w,hw,rfl⟩
    exact hw.2 (hKO (hpre ⟨hw.1,hz⟩))
  refine ⟨V,hVo.mem_nhdsSet.mpr hLV,fun z hz hF=>?_⟩
  by_contra hn
  exact hF ⟨z,⟨subset_closure hz,fun h=>hn (interior_subset h)⟩,rfl⟩


end GeneralMultibrot.ActualPrimitiveConfinedNeighborhood
