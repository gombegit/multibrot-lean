/- Fine and enlarged actual components have a literal bijection.
This permits any subsequent retained-walk implementation indexed
by the enlarged actual components to use the same checked fine label,
Arch and Rim, without reselecting any physical inverse island. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoActualArch
@[expose] public section
noncomputable section
open Set Filter Topology Function
open GeneralMultibrot.ActualPrimitivePseudoActualArch
namespace GeneralMultibrot.ActualPrimitivePseudoPhysicalIslandEquiv
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {ι X S:Type}[TopologicalSpace X][LocallyPathConnectedSpace X][TopologicalSpace S]
variable {G:S→X}(D B:ι→Set X)(hCl:∀i,closure (D i)⊆B i)
variable (hReflect:∀i u v,G u∈D i→G v∈D i→v∈connectedComponentIn (G⁻¹'B i) u→
  v∈connectedComponentIn (G⁻¹'D i) u)
variable (hDisj:Pairwise (Disjoint on B))
variable (hMeet:∀i (z:S),G z∈B i→∃a:S,G a∈D i∧a∈connectedComponentIn (G⁻¹'B i) z)

def enlarge (I:Island (G:=G) D):Island (G:=G) B:=
  ⟨I.1,⟨bigIsland D B I,⟨point D I,hCl _ (subset_closure (point_mem D I)),rfl⟩⟩⟩

include hReflect hDisj in
theorem enlarge_inj:Injective (enlarge D B hCl (G:=G)):=by
  intro I J h
  have he:bigIsland D B I=bigIsland D B J:=congrArg (fun a:Island (G:=G) B=>a.2.val) h
  have hx:point D I∈bigIsland D B I:=mem_connectedComponentIn (hCl _ (subset_closure (point_mem D I)))
  exact actual_big_isl_disj D B hCl hReflect hDisj I J hx (he ▸ hx)

include hMeet in
theorem enlarge_surj:Surjective (enlarge D B hCl (G:=G)):=by
  intro J
  obtain ⟨I,hI,hZ⟩:=actual_big_isl_exists D B hCl hMeet (point_mem B J)
  have hJ:J.2.val=connectedComponentIn (G⁻¹'B J.1) (point B J):=point_component B J
  have he:bigIsland D B I=J.2.val:=by
    change connectedComponentIn (G⁻¹'B I.1) (point D I)=J.2.val
    rw[connectedComponentIn_eq (show point B J∈connectedComponentIn (G⁻¹'B I.1) (point D I) from hZ),hI,←hJ]
  rcases I with ⟨i,V⟩
  rcases J with ⟨j,W⟩
  change i=j at hI
  subst j
  exact ⟨⟨i,V⟩,congrArg (fun v=>(⟨i,v⟩:Island (G:=G) B)) (Subtype.ext he)⟩

def exactIslandEquiv:Island (G:=G) D≃Island (G:=G) B:=
  Equiv.ofBijective (enlarge D B hCl) ⟨enlarge_inj D B hCl hReflect hDisj,enlarge_surj D B hCl hMeet⟩
theorem actual_equiv_phase (I:Island (G:=G) D):
    (exactIslandEquiv D B hCl hReflect hDisj hMeet I).1=I.1:=rfl
theorem actual_equiv_physical_region (I:Island (G:=G) D):
    (exactIslandEquiv D B hCl hReflect hDisj hMeet I).2.val=bigIsland D B I:=rfl
end GeneralMultibrot.ActualPrimitivePseudoPhysicalIslandEquiv
