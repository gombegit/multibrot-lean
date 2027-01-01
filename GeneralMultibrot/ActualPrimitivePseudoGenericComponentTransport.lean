/- Pure exact topology for the distinguished factor and deck of a
finite corrected Galois frame. The actual specialization is kept
separate to prevent its deeply reducible concrete covering type
from silently aborting declaration elaboration. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoActualArch
@[expose] public section
noncomputable section
open Set Filter Topology Function
open GeneralMultibrot.ActualPrimitivePseudoActualArch
namespace GeneralMultibrot.ActualPrimitivePseudoGenericComponentTransport
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {X Y S:Type}[TopologicalSpace X][TopologicalSpace Y][TopologicalSpace S]
variable {π:Y→X}{G:S→X}{F:S→Y}
variable (hF:Continuous F)(hComm:∀z,π (F z)=G z)
include hF hComm in
/-- Continuous factor sends each true enlarged component into its
same marked downstream enlarged component. -/
theorem actual_factor_component_image {B:Set X}{x z:S}
    (hx:G x∈B)(hz:z∈connectedComponentIn (G⁻¹'B) x):
    F z∈connectedComponentIn (π⁻¹'B) (F x):=by
  have hm:MapsTo F (G⁻¹'B) (π⁻¹'B):=by
    intro w hw
    change π (F w)∈B
    rw[hComm]
    exact hw
  exact connectedComponentIn_mono _ (mapsTo_iff_image_subset.1 hm)
    (hF.continuousOn.mapsTo_connectedComponentIn hx hz)

variable [LocallyPathConnectedSpace X]
variable {ι:Type}(D B:ι→Set X)(hB:∀i,D i⊆B i)
variable (e:S≃ₜS)(hG:∀z,G (e z)=G z)
include hB hG in
/-- The literal deck image of a fine component determines the
literal enlarged image as well. No assumption about closure of
an unmarked leaf or deck transitivity is involved. -/
theorem actual_enlarged_image_from_fine_image (I J:Island (G:=G) D)
    (hLabel:I.1=J.1)(hImg:e '' I.2.val=J.2.val):
    e '' bigIsland D B I=bigIsland D B J:=by
  let x:=point D I
  have he:e '' (G⁻¹'B I.1)=G⁻¹'B I.1:=by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      change G (e w)∈B I.1
      rw[hG]
      exact hw
    · intro hz
      obtain ⟨w,rfl⟩:=e.surjective z
      refine ⟨w,?_,rfl⟩
      change G (e w)∈B I.1 at hz
      rwa[hG] at hz
  have hx:x∈G⁻¹'B I.1:=hB I.1 (point_mem D I)
  have hxI:x∈I.2.val:=by
    change point D I∈I.2.val
    rw[point_component]
    exact mem_connectedComponentIn (point_mem D I)
  have hP:e x∈J.2.val:=hImg ▸ mem_image_of_mem e hxI
  have hP':e x∈connectedComponentIn (G⁻¹'D J.1) (point D J):=
    point_component D J ▸ hP
  have hBig:e x∈bigIsland D B J:=
    connectedComponentIn_mono (point D J) (preimage_mono (hB J.1)) hP'
  change e '' connectedComponentIn (G⁻¹'B I.1) x=bigIsland D B J
  rw[e.image_connectedComponentIn hx,he,hLabel]
  exact (connectedComponentIn_eq hBig).symm
end GeneralMultibrot.ActualPrimitivePseudoGenericComponentTransport
