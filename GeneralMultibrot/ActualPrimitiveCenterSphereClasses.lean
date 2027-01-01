/- Transfer exact physical center compact proper classes to the actual
Kahn sphere model, retaining its own polynomial iterate and literal
finite core sets. Conversely same unoriented sphere classes of planar
physical representatives give the planar compact HomU test. -/
module
public import GeneralMultibrot.CenterPrimitiveKahnSource
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitiveAlignedGraph
open GeneralMultibrot.CenterPrimitiveKahnSource GeneralMultibrot.CenterPrimitiveKahnSphereGraph
open GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.PrimitiveSphereHorizontal (Sph inc holes coe_mem_holes)
namespace GeneralMultibrot.ActualPrimitiveCenterSphereClasses
set_option maxHeartbeats 2000000
variable {d p:ℕ}[NeZero p]{c:ℂ}(hd:2≤d)(hc:IsCenter d c p)(M:MarkedCoordinates d p c)
variable (hDis:∀i:ℕ,i<p→∀j:ℕ,j<p→i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))(hp:2≤p)
variable (t:ℕ)(a b:C(unitInterval,ℂ))
theorem actual_plane_to_sphere_class
    (h:Hom (preDiskUnion d p c t) a b):
    Hom ((centerSys hd hc M hDis hp).Fl t) (inc.comp a) (inc.comp b):=by
  rw [actual_Fl hd hc M hDis hp]
  exact Hom.map inc (show Hom (inc ⁻¹' holes (preDiskUnion d p c t)) a b from by
    have he:inc ⁻¹' holes (preDiskUnion d p c t)=preDiskUnion d p c t:=by
      ext z;exact coe_mem_holes
    rw [he];exact h)

theorem actual_sphere_to_plane_class
    (h:Hom ((centerSys hd hc M hDis hp).Fl t) (inc.comp a) (inc.comp b)):
    Hom (preDiskUnion d p c t) a b:=by
  rw [actual_Fl hd hc M hDis hp,sphere_hom_iff] at h
  have hC:=GeneralMultibrot.CenterPrimitiveLevelExterior.level_disks_compact hd hc M t
  obtain ⟨H,h0,h1,hProp⟩:=(GeneralMultibrot.PrimitiveSphereHorizontal.sphere_horizontal_hom_iff hC a b).1 h
  exact hom_iff.2 ⟨H,h0,h1,hProp⟩

theorem actual_sphere_to_plane_class_unoriented
    (h:HomU ((centerSys hd hc M hDis hp).Fl t) (inc.comp a) (inc.comp b)):
    HomU (preDiskUnion d p c t) a b:=by
  rcases h with h|h
  · exact Or.inl (actual_sphere_to_plane_class hd hc M hDis hp t a b h)
  · have he:revp (inc.comp b)=inc.comp (revp b):=rfl
    rw [he] at h
    exact Or.inr (actual_sphere_to_plane_class hd hc M hDis hp t a (revp b) h)

theorem actual_plane_project_to_sphere_class
    (h:Hom (preDiskUnion d p c 0) ((iterMap d c t).comp a) b):
    Hom ((centerSys hd hc M hDis hp).Fl 0) (((centerSys hd hc M hDis hp).it t).comp (inc.comp a)) (inc.comp b):=by
  rw [actual_it hd hc M hDis hp,sphereIterate_plane]
  exact actual_plane_to_sphere_class hd hc M hDis hp 0 ((iterMap d c t).comp a) b h
end GeneralMultibrot.ActualPrimitiveCenterSphereClasses
#print axioms GeneralMultibrot.ActualPrimitiveCenterSphereClasses.actual_plane_project_to_sphere_class
#print axioms GeneralMultibrot.ActualPrimitiveCenterSphereClasses.actual_sphere_to_plane_class_unoriented
