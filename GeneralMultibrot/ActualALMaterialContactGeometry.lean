/- Private general-degree AL6.3. The actual geometric
nonperiodic material in any fine physical island supplies
the genuine essential-contact neighborhood. This is the
single-end counterpart of the complete trivial/hop dispatch. -/
module
public import GeneralMultibrot.ActualALInternalHopAllCases

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualALInternalHopAllCases
open GeneralMultibrot.ActualALRelativeFanPresetMark GeneralMultibrot.ActualALFanContactAssembly
noncomputable section
namespace GeneralMultibrot.ActualALMaterialContactGeometry

/-- Genuine actual fine inverse island classification at its
specified nonperiodic contact, not a preselected coarse lift. -/
def ActualMaterialContact {d:ℕ}(hd:2≤d)(c:ℂ)(E M W D:Set ℂ)(η:ℝ→ℂ)
    {ψ ξ P:ℂ→ℂ}{h:ℝ}(R:ReflectedOrdinaryEnd ξ P h)(z:ℂ):Prop:=
  E⊆D∨∃K:Set ℂ,∃F:Fin (d-1)→Set ℂ,∃tip:Fin (d-1)→ℂ,
    Nonempty (RelativeFanMarkedConfiguration hd c K E M W F tip η (ψ:=ψ) R)∧
    (W\K)\(η '' Icc 0 1)⊆D∧z∈E\K

theorem actual_material_contact_neighborhood {d:ℕ}(hd:2≤d){c:ℂ}
    {E M W D:Set ℂ}{η:ℝ→ℂ}{ψ ξ P:ℂ→ℂ}{h:ℝ}(R:ReflectedOrdinaryEnd ξ P h)
    {z:ℂ}(hz:z∈E)(hCase:ActualMaterialContact hd c E M W D η (ψ:=ψ) R z):
    ActualEssentialContactNeighborhood hd c E M D (φ:=ψ) R z:=by
  rcases hCase with hED|⟨K,F,tip,⟨G⟩,hDW,hz'⟩
  · exact ⟨hz,hED hz,Or.inl hED⟩
  · exact actual_fan_essential_contact G hDW hz'

end GeneralMultibrot.ActualALMaterialContactGeometry
