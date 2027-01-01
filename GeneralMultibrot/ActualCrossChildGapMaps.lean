/- Cross-child actual gap preservation. A point entering a literal
source grandchild under the genuine inclusion would, by exact
physical marked-cap projection, enter its genuine target
grandchild under the marked return. This rules out that point on
the full inverse target gap, including every regular inverse sheet. -/
module
public import GeneralMultibrot.ActualCrossChildInverseMap
public import GeneralMultibrot.ActualMarkedReturnPhysicalGerm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualNestedFilledEndInclusion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

theorem actual_cross_child_normalized_gap_maps {Y Y₀ Y₁ K K₀ K₁:Set ℂ}
    (A:FilledEnd Y K)(B₀:FilledEnd Y₀ K₀)(B₁:FilledEnd Y₁ K₁)
    {F:ℂ→ℂ}{e:ℕ}(R:MarkedReturn A B₁ F e)(J:NestedInclusion A B₀)
    (hK:K₀⊆K){s t:ℕ}(T₀:Fin s→Set ℂ)(T₁:Fin t→Set ℂ)(next:Fin s→Fin t)
    (hT₀:∀i,T₀ i⊆K₀)(hT₁:∀i,T₁ i⊆K₁)
    (hF:∀i,MapsTo F (T₀ i) (T₁ (next i)))
    {a a₀ a₁:ℂ}(D:DiskCoordinates A.D a)(D₀:DiskCoordinates B₀.D a₀)
    (D₁:DiskCoordinates B₁.D a₁):
    let g:=D₁.ψ ∘ R.G ∘ D.φ
    let f:=D₀.ψ ∘ J.G ∘ D.φ
    let X₀:=ball (0:ℂ) 1\⋃i,D₀.ψ '' (B₀.H '' T₀ i)
    let X₁:=ball (0:ℂ) 1\⋃i,D₁.ψ '' (B₁.H '' T₁ i)
    MapsTo f (ball (0:ℂ) 1∩g⁻¹'X₁) X₀:=by
  intro g f X₀ X₁ z hz
  have hzA:=D.φb.mapsTo hz.1
  have hJz:=J.maps hzA
  refine ⟨D₀.ψb.mapsTo hJz,?_⟩
  intro H
  obtain ⟨i,u,⟨w,hw,rfl⟩,he⟩:=mem_iUnion.1 H
  have hwD:B₀.H w∈B₀.D:=B₀.CD (B₀.HC ▸ mem_image_of_mem _ (hT₀ i hw))
  have hEq:B₀.H w=J.G (D.φ z):=D₀.ψb.injOn hwD hJz he
  have hMem:D.φ z∈A.H '' T₀ i:=J.earlier (T₀ i) (hT₀ i) ▸
    (show D.φ z∈A.D∩J.G⁻¹'(B₀.H '' T₀ i) from ⟨hzA,⟨w,hw,hEq⟩⟩)
  obtain ⟨v,hv,hev⟩:=hMem
  have hFv:F v∈T₁ (next i):=hF i hv
  have hRet:=actual_marked_return_cap_point A B₁ R (hK (hT₀ i hv)) (hT₁ (next i) hFv)
  apply hz.2.2
  refine mem_iUnion.2 ⟨next i,B₁.H (F v),?_,?_⟩
  · exact mem_image_of_mem _ hFv
  · change D₁.ψ (B₁.H (F v))=D₁.ψ (R.G (D.φ z))
    rw[←hev,hRet]

end GeneralMultibrot.ActualNormalizedFilledEnd
